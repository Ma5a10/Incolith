// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Internal LLVM code generation context holding module state, symbol slots, and types.

use std::collections::{HashMap, HashSet};

use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::module::Module;
use inkwell::targets::{CodeModel, RelocMode, Target, TargetData, TargetMachine};
use inkwell::types::{BasicTypeEnum, IntType};
use inkwell::values::{FunctionValue, GlobalValue, PointerValue};
use inkwell::OptimizationLevel;
use incolith_ast::{
    ConstructorDecl, Expr, FunctionDecl, MethodDecl, NodeId, Program, Span, StructDecl,
};
use incolith_diag::FileId;
use incolith_sema::{
    ModuleId, ModuleSema, PointerWidth, Resolution, SemanticModel, SymbolId, SymbolKind, Ty, TyId,
};

use crate::error::CodegenError;
use crate::types::{LoweredType, TypeMapper};
use crate::CodegenOptions;

const DATA_LAYOUT_32: &str = "e-p:32:32-i64:64-n8:16:32";
const DATA_LAYOUT_64: &str = "e-p:64:64-i64:64-n8:16:32:64";

/// Stack `alloca` slot and element type tracked for a local variable or parameter.
#[derive(Debug, Clone, Copy)]
pub(crate) struct LocalSlot<'ctx> {
    pub ptr: PointerValue<'ctx>,
    pub ty: BasicTypeEnum<'ctx>,
}

/// LLVM global variable handle and element type tracked for a module-level variable.
#[derive(Debug, Clone, Copy)]
pub(crate) struct GlobalSlot<'ctx> {
    pub global: GlobalValue<'ctx>,
    pub ty: BasicTypeEnum<'ctx>,
}

/// Active loop branch targets pushed onto the control-flow stack.
#[derive(Debug, Clone)]
pub(crate) struct LoopTarget<'ctx> {
    pub labels: Vec<String>,
    pub continue_bb: BasicBlock<'ctx>,
    pub break_bb: BasicBlock<'ctx>,
    pub break_used: bool,
    pub continue_used: bool,
}

/// Active labeled non-loop break target pushed onto the block-break stack.
#[derive(Debug, Clone)]
pub(crate) struct BlockBreakTarget<'ctx> {
    pub label: String,
    pub break_bb: BasicBlock<'ctx>,
    pub break_used: bool,
}

/// Active LLVM function emission state tracked during Pass 2 body generation.
#[derive(Debug, Clone, Copy)]
#[allow(dead_code)]
pub(crate) struct CurrentFnState<'ctx> {
    pub fn_value: FunctionValue<'ctx>,
    pub ret_ty: TyId,
    pub entry_bb: BasicBlock<'ctx>,
    pub this_slot: Option<(PointerValue<'ctx>, BasicTypeEnum<'ctx>, TyId)>,
}

/// Mutable state shared across LLVM IR declaration and emission passes.
#[allow(dead_code)]
pub(crate) struct CodegenCtx<'ctx, 'a> {
    pub context: &'ctx Context,
    pub module: Module<'ctx>,
    pub builder: Builder<'ctx>,
    pub target_data: TargetData,
    pub program: &'a Program,
    pub model: &'a SemanticModel,
    pub module_id: ModuleId,
    pub file_id: FileId,
    pub options: CodegenOptions,
    pub types: TypeMapper<'ctx, 'a>,
    pub functions: HashMap<SymbolId, FunctionValue<'ctx>>,
    pub fn_decls: HashMap<SymbolId, &'a FunctionDecl>,
    pub struct_decls: HashMap<SymbolId, &'a StructDecl>,
    pub struct_field_defaults: HashMap<SymbolId, &'a Expr>,
    pub struct_ctors: HashMap<SymbolId, (SymbolId, &'a ConstructorDecl)>,
    pub struct_methods: HashMap<SymbolId, (SymbolId, &'a MethodDecl)>,
    pub globals: HashMap<SymbolId, GlobalSlot<'ctx>>,
    pub locals: HashMap<SymbolId, LocalSlot<'ctx>>,
    pub pow_helpers: HashMap<(u32, bool), FunctionValue<'ctx>>,
    pub current_fn: Option<CurrentFnState<'ctx>>,
    pub module_init_fn: Option<FunctionValue<'ctx>>,
    pub module_init_done: Option<GlobalValue<'ctx>>,
    pub loop_stack: Vec<LoopTarget<'ctx>>,
    pub block_break_targets: Vec<BlockBreakTarget<'ctx>>,
}

impl<'ctx, 'a> CodegenCtx<'ctx, 'a> {
    /// Initializes a [`CodegenCtx`] for the entry module of `model` and configures target data layout.
    pub(crate) fn new(
        context: &'ctx Context,
        program: &'a Program,
        model: &'a SemanticModel,
        options: CodegenOptions,
    ) -> Result<Self, CodegenError> {
        let entry = model.entry_module().ok_or_else(|| {
            CodegenError::semantic_inconsistency(
                "semantic model has no entry module for code generation",
                Span::DUMMY,
            )
        })?;
        let module = context.create_module(&options.module_name);
        let builder = context.create_builder();
        let types = TypeMapper::new(context, model, options.pointer_width);
        let target_data = configure_module_target_data(&module, options.pointer_width)?;

        Ok(Self {
            context,
            module,
            builder,
            target_data,
            program,
            model,
            module_id: entry.module_id,
            file_id: entry.file_id,
            options,
            types,
            functions: HashMap::new(),
            fn_decls: HashMap::new(),
            struct_decls: HashMap::new(),
            struct_field_defaults: HashMap::new(),
            struct_ctors: HashMap::new(),
            struct_methods: HashMap::new(),
            globals: HashMap::new(),
            locals: HashMap::new(),
            pow_helpers: HashMap::new(),
            current_fn: None,
            module_init_fn: None,
            module_init_done: None,
            loop_stack: Vec::new(),
            block_break_targets: Vec::new(),
        })
    }

    /// Returns the [`ModuleSema`] side-table for the active entry module.
    #[inline]
    pub(crate) fn entry_module(&self) -> &ModuleSema {
        self.model
            .module(self.module_id)
            .expect("entry module must remain valid in SemanticModel")
    }

    /// Attaches the active [`FileId`] to `err` when it does not already specify one.
    #[inline]
    pub(crate) fn attach_file(&self, mut err: CodegenError) -> CodegenError {
        if err.file_id.is_none() {
            err.file_id = Some(self.file_id);
        }
        err
    }

    /// Allocates a stack slot at the start of the active function's entry block without disturbing `self.builder`.
    pub(crate) fn create_entry_block_alloca(
        &self,
        ty: BasicTypeEnum<'ctx>,
        name: &str,
    ) -> Result<PointerValue<'ctx>, CodegenError> {
        let fn_state = self.current_fn.ok_or_else(|| {
            CodegenError::ir_generation(
                "cannot allocate stack slot outside of an active function",
                Span::DUMMY,
            )
        })?;
        let temp_builder = self.context.create_builder();
        match fn_state.entry_bb.get_first_instruction() {
            Some(first_inst) => temp_builder.position_before(&first_inst),
            None => temp_builder.position_at_end(fn_state.entry_bb),
        }
        temp_builder.build_alloca(ty, name).map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to emit `alloca` for `{name}`: {err}"),
                Span::DUMMY,
            )
        })
    }

    /// Queries the resolved [`TyId`] of `node_id` from the entry module, returning `E6002` if missing.
    pub(crate) fn resolve_node_type(
        &self,
        node_id: NodeId,
        span: Span,
    ) -> Result<TyId, CodegenError> {
        self.entry_module().node_type(node_id).ok_or_else(|| {
            CodegenError::semantic_inconsistency(
                format!("missing semantic type for AST node {}", node_id.as_u32()),
                span,
            )
        })
    }

    /// Queries the resolved [`Resolution`] of `node_id` from the entry module, returning `E6002` if missing.
    pub(crate) fn resolve_node_resolution(
        &self,
        node_id: NodeId,
        span: Span,
    ) -> Result<Resolution, CodegenError> {
        self.entry_module().resolution(node_id).ok_or_else(|| {
            CodegenError::semantic_inconsistency(
                format!(
                    "missing semantic resolution for AST node {}",
                    node_id.as_u32()
                ),
                span,
            )
        })
    }

    /// Queries the [`SymbolId`] recorded at `span`, returning `E6002` if missing.
    pub(crate) fn resolve_span_symbol(
        &self,
        span: Span,
        desc: &str,
    ) -> Result<SymbolId, CodegenError> {
        self.entry_module().span_symbol(span).ok_or_else(|| {
            CodegenError::semantic_inconsistency(
                format!("missing semantic symbol for {desc}"),
                span,
            )
        })
    }

    /// Returns the resolved [`TyId`] attached to `sym_id`, or `E6002` if missing or invalid.
    pub(crate) fn resolve_symbol_type(
        &self,
        sym_id: SymbolId,
        span: Span,
    ) -> Result<TyId, CodegenError> {
        if sym_id.is_dummy() || sym_id.as_usize() >= self.model.symbols.symbol_count() {
            return Err(CodegenError::semantic_inconsistency(
                format!("invalid or dummy `SymbolId` ({})", sym_id.as_u32()),
                span,
            ));
        }
        let sym = self.model.symbols.get(sym_id);
        sym.ty.ok_or_else(|| {
            CodegenError::semantic_inconsistency(
                format!("symbol `{}` has no resolved semantic type", sym.name),
                span,
            )
        })
    }

    /// Unwraps transparent `type` aliases on `ty_id` and returns the canonical [`TyId`].
    pub(crate) fn canonical_ty(&self, ty_id: TyId, span: Span) -> Result<TyId, CodegenError> {
        let mut current = ty_id;
        let mut seen = HashSet::new();
        loop {
            if current.is_dummy() || current.as_usize() >= self.model.types.len() {
                return Err(CodegenError::semantic_inconsistency(
                    format!("invalid or dummy `TyId` ({})", current.as_u32()),
                    span,
                ));
            }
            match self.model.types.get(current) {
                Ty::Named { symbol, type_args } if type_args.is_empty() => {
                    if symbol.is_dummy() || symbol.as_usize() >= self.model.symbols.symbol_count() {
                        return Err(CodegenError::semantic_inconsistency(
                            format!(
                                "invalid or dummy `SymbolId` ({}) in type reference",
                                symbol.as_u32()
                            ),
                            span,
                        ));
                    }
                    let sym = self.model.symbols.get(*symbol);
                    match &sym.kind {
                        SymbolKind::TypeAlias {
                            target: Some(target),
                            ..
                        } => {
                            if !seen.insert(*symbol) {
                                return Err(CodegenError::semantic_inconsistency(
                                    format!("cyclic type alias `{}` reached codegen", sym.name),
                                    span,
                                ));
                            }
                            current = *target;
                        }
                        SymbolKind::TypeAlias { target: None, .. } => {
                            return Err(CodegenError::semantic_inconsistency(
                                format!("type alias `{}` has no resolved target", sym.name),
                                span,
                            ));
                        }
                        _ => return Ok(current),
                    }
                }
                _ => return Ok(current),
            }
        }
    }

    /// Returns `true` when the builder's current insertion block already ends with a terminator instruction.
    #[inline]
    pub(crate) fn current_block_terminated(&self) -> bool {
        self.builder
            .get_insert_block()
            .is_some_and(|bb| bb.get_terminator().is_some())
    }

    /// Returns the active LLVM [`FunctionValue`], or `E6003` when outside a function body.
    #[inline]
    pub(crate) fn current_fn_value(&self, span: Span) -> Result<FunctionValue<'ctx>, CodegenError> {
        self.current_fn.map(|state| state.fn_value).ok_or_else(|| {
            CodegenError::ir_generation("no active function during IR emission", span)
        })
    }

    /// Returns the builder's current insertion [`BasicBlock`], or `E6003` if unset.
    #[inline]
    pub(crate) fn current_insert_block(
        &self,
        span: Span,
    ) -> Result<BasicBlock<'ctx>, CodegenError> {
        self.builder
            .get_insert_block()
            .ok_or_else(|| CodegenError::ir_generation("builder has no active basic block", span))
    }

    /// Appends a new basic block named `name` to the active LLVM function.
    #[inline]
    pub(crate) fn append_block(
        &self,
        name: &str,
        span: Span,
    ) -> Result<BasicBlock<'ctx>, CodegenError> {
        let fn_val = self.current_fn_value(span)?;
        Ok(self.context.append_basic_block(fn_val, name))
    }

    /// Emits an unconditional branch to `target` if the current block is unterminated, returning whether a branch was emitted.
    pub(crate) fn branch_if_unterminated(
        &self,
        target: BasicBlock<'ctx>,
        span: Span,
    ) -> Result<bool, CodegenError> {
        if self.current_block_terminated() {
            return Ok(false);
        }
        self.builder
            .build_unconditional_branch(target)
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to emit unconditional branch: {err}"),
                    span,
                )
            })?;
        Ok(true)
    }

    /// Removes an unreachable empty basic block with zero predecessors from its parent function.
    ///
    /// Callers must ensure `bb` has zero predecessors, zero instructions, and is not the builder's
    /// active insertion block.
    pub(crate) fn remove_unused_block(
        &self,
        bb: BasicBlock<'ctx>,
        span: Span,
    ) -> Result<(), CodegenError> {
        if self.builder.get_insert_block() == Some(bb) {
            return Err(CodegenError::ir_generation(
                "cannot remove the currently active insertion block",
                span,
            ));
        }
        if bb.get_first_instruction().is_some() || bb.get_first_use().is_some() {
            return Err(CodegenError::ir_generation(
                "cannot remove non-empty or referenced basic block",
                span,
            ));
        }
        // Verified above that `bb` is not the active insert block, has no instructions,
        // and has no uses/predecessors.
        bb.remove_from_function().map_err(|()| {
            CodegenError::ir_generation("failed to remove unused basic block from function", span)
        })
    }

    /// Clears per-function loop and labeled-block control-flow stacks.
    #[inline]
    pub(crate) fn clear_fn_control_flow(&mut self) {
        self.loop_stack.clear();
        self.block_break_targets.clear();
    }

    /// Returns the LLVM integer type matching the configured pointer width (`isize` / `size_t`).
    #[inline]
    pub(crate) fn pointer_int_type(&self) -> IntType<'ctx> {
        match self.options.pointer_width {
            PointerWidth::Bits32 => self.context.i32_type(),
            PointerWidth::Bits64 => self.context.i64_type(),
        }
    }

    /// Computes the compile-time storage size in bytes for `ty_id` (`0` for `void` and `never`).
    pub(crate) fn sizeof_ty(&mut self, ty_id: TyId, span: Span) -> Result<u64, CodegenError> {
        match self.types.lower_type(ty_id, span)? {
            LoweredType::Basic(basic) => Ok(self.target_data.get_store_size(&basic)),
            LoweredType::Void | LoweredType::Never => Ok(0),
        }
    }

    /// Verifies the constructed LLVM module and maps failures to `E6004`.
    pub(crate) fn verify(&self) -> Result<(), CodegenError> {
        self.module.verify().map_err(|err| {
            CodegenError::verification_failed(format!(
                "LLVM module verification failed: {}",
                err.to_string()
            ))
            .with_file_id(self.file_id)
        })
    }

    /// Renders the generated LLVM IR module to a string.
    pub(crate) fn print_ir(&self) -> String {
        self.module.print_to_string().to_string()
    }

    /// Consumes the context and returns the underlying LLVM [`Module`].
    pub(crate) fn into_module(self) -> Module<'ctx> {
        self.module
    }
}

/// Returns the [`PointerWidth`] matching the current host process architecture.
#[inline]
pub(crate) const fn host_pointer_width() -> PointerWidth {
    if std::mem::size_of::<usize>() == 8 {
        PointerWidth::Bits64
    } else {
        PointerWidth::Bits32
    }
}

/// Configures the LLVM [`Module`] triple and data layout and returns the active [`TargetData`].
fn configure_module_target_data(
    module: &Module<'_>,
    pointer_width: PointerWidth,
) -> Result<TargetData, CodegenError> {
    let host_width = host_pointer_width();

    if pointer_width == host_width {
        crate::jit::init_native_target()?;
        let triple = TargetMachine::get_default_triple();
        if let Ok(target) = Target::from_triple(&triple) {
            if let Some(machine) = target.create_target_machine(
                &triple,
                "generic",
                "",
                OptimizationLevel::None,
                RelocMode::Default,
                CodeModel::Default,
            ) {
                let target_data = machine.get_target_data();
                module.set_triple(&triple);
                module.set_data_layout(&target_data.get_data_layout());
                return Ok(target_data);
            }
        }
    }

    let layout_str = match pointer_width {
        PointerWidth::Bits32 => DATA_LAYOUT_32,
        PointerWidth::Bits64 => DATA_LAYOUT_64,
    };
    let target_data = TargetData::create(layout_str);
    module.set_data_layout(&target_data.get_data_layout());
    Ok(target_data)
}
