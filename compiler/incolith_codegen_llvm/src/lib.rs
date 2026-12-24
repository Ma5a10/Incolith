// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! LLVM IR code generation and JIT execution backend for the Incolith programming language.

mod context;
mod declare;
mod emit_expr;
mod emit_stmt;
mod emit_struct;
pub mod error;
pub mod jit;
pub mod mangle;
mod types;

use inkwell::context::Context;
use inkwell::module::Module;
use inkwell::values::ValueKind;
use inkwell::OptimizationLevel;
use incolith_ast::{Program, Span};
use incolith_sema::{FunctionTy, PointerWidth, SemanticModel, TyId};

use crate::context::CodegenCtx;
use crate::types::TypeMapper;

pub use error::{CodegenError, CodegenErrorCode};
pub use jit::{init_native_target, JitSession};
pub use types::{LoweredTypeDesc, LoweredTypeKind};

/// Optimization level passed to the LLVM JIT execution engine and codegen pipeline.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum OptLevel {
    /// No optimization (`-O0`).
    #[default]
    None,
    /// Basic optimization (`-O1`).
    Less,
    /// Standard optimization (`-O2`).
    Default,
    /// Aggressive optimization (`-O3`).
    Aggressive,
}

impl OptLevel {
    /// Converts this [`OptLevel`] into the corresponding `inkwell::OptimizationLevel`.
    #[inline]
    pub(crate) const fn to_inkwell(self) -> OptimizationLevel {
        match self {
            Self::None => OptimizationLevel::None,
            Self::Less => OptimizationLevel::Less,
            Self::Default => OptimizationLevel::Default,
            Self::Aggressive => OptimizationLevel::Aggressive,
        }
    }
}

/// Configuration options controlling [`CodeGenerator`] behavior.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodegenOptions {
    /// Name assigned to the emitted LLVM IR module.
    pub module_name: String,
    /// Target pointer width for pointer-sized primitives (`isize`, `size_t`).
    pub pointer_width: PointerWidth,
    /// Optimization level applied during JIT compilation.
    pub opt_level: OptLevel,
    /// Whether `compile_to_ir` runs `Module::verify()` after IR generation.
    pub verify_module: bool,
}

impl CodegenOptions {
    /// Creates [`CodegenOptions`] with default settings (`64-bit`, `-O0`, verification enabled).
    #[inline]
    pub fn new() -> Self {
        Self {
            module_name: "incolith_module".to_string(),
            pointer_width: PointerWidth::default(),
            opt_level: OptLevel::None,
            verify_module: true,
        }
    }

    /// Sets the LLVM module name.
    #[inline]
    pub fn with_module_name(mut self, name: impl Into<String>) -> Self {
        self.module_name = name.into();
        self
    }

    /// Sets the target [`PointerWidth`].
    #[inline]
    pub const fn with_pointer_width(mut self, pointer_width: PointerWidth) -> Self {
        self.pointer_width = pointer_width;
        self
    }

    /// Sets the optimization level used for JIT compilation.
    #[inline]
    pub const fn with_opt_level(mut self, opt_level: OptLevel) -> Self {
        self.opt_level = opt_level;
        self
    }

    /// Configures whether LLVM module verification runs automatically in `compile_to_ir`.
    #[inline]
    pub const fn with_verify_module(mut self, verify_module: bool) -> Self {
        self.verify_module = verify_module;
        self
    }
}

impl Default for CodegenOptions {
    /// Returns default [`CodegenOptions`].
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

/// Output produced by compiling a Incolith [`Program`] to LLVM IR text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodegenOutput {
    /// Printed LLVM IR module text.
    pub ir: String,
    /// Name assigned to the generated LLVM module.
    pub module_name: String,
}

/// Facade driving LLVM IR code generation, verification, type inspection, and JIT execution.
#[derive(Debug, Clone, Default)]
pub struct CodeGenerator {
    options: CodegenOptions,
}

impl CodeGenerator {
    /// Creates a new [`CodeGenerator`] with default [`CodegenOptions`].
    #[inline]
    pub fn new() -> Self {
        Self::with_options(CodegenOptions::default())
    }

    /// Creates a new [`CodeGenerator`] with explicit [`CodegenOptions`].
    #[inline]
    pub const fn with_options(options: CodegenOptions) -> Self {
        Self { options }
    }

    /// Returns a reference to the active [`CodegenOptions`].
    #[inline]
    pub const fn options(&self) -> &CodegenOptions {
        &self.options
    }

    /// Compiles `program` and `model` to LLVM IR, honoring `options.verify_module`.
    pub fn compile_to_ir(
        &self,
        program: &Program,
        model: &SemanticModel,
    ) -> Result<CodegenOutput, CodegenError> {
        let context = Context::create();
        let ctx = self.build_module(&context, program, model, self.options.verify_module)?;
        Ok(CodegenOutput {
            ir: ctx.print_ir(),
            module_name: self.options.module_name.clone(),
        })
    }

    /// Compiles `program` and `model` to LLVM IR and unconditionally verifies the module.
    pub fn compile_and_verify(
        &self,
        program: &Program,
        model: &SemanticModel,
    ) -> Result<CodegenOutput, CodegenError> {
        let context = Context::create();
        let ctx = self.build_module(&context, program, model, true)?;
        Ok(CodegenOutput {
            ir: ctx.print_ir(),
            module_name: self.options.module_name.clone(),
        })
    }

    /// Compiles, verifies, and JIT-loads `program` for the duration of closure `f`.
    pub fn with_jit<Return, F>(
        &self,
        program: &Program,
        model: &SemanticModel,
        f: F,
    ) -> Result<Return, CodegenError>
    where
        F: FnOnce(&JitSession<'_>) -> Result<Return, CodegenError>,
    {
        let host_width = context::host_pointer_width();
        if self.options.pointer_width != host_width {
            return Err(attach_entry_file(
                CodegenError::jit_error(format!(
                    "cannot JIT-execute {}-bit target module on a {}-bit host",
                    self.options.pointer_width.bits(),
                    host_width.bits(),
                )),
                model,
            ));
        }

        let context = Context::create();
        let ctx = self.build_module(&context, program, model, true)?;
        let module = ctx.into_module();
        let session = JitSession::from_module(&module, self.options.opt_level)?;
        f(&session)
    }

    /// Lowers `ty_id` using `model` and returns its facade [`LoweredTypeDesc`].
    pub fn describe_type(
        &self,
        ty_id: TyId,
        model: &SemanticModel,
    ) -> Result<LoweredTypeDesc, CodegenError> {
        let context = Context::create();
        let mut mapper = TypeMapper::new(&context, model, self.options.pointer_width);
        mapper
            .describe_type(ty_id, Span::DUMMY)
            .map_err(|err| attach_entry_file(err, model))
    }

    /// Lowers `ty_id` in value position and returns its LLVM IR type string.
    pub fn describe_basic_type(
        &self,
        ty_id: TyId,
        model: &SemanticModel,
    ) -> Result<String, CodegenError> {
        let context = Context::create();
        let mut mapper = TypeMapper::new(&context, model, self.options.pointer_width);
        mapper
            .lower_basic_type(ty_id, Span::DUMMY)
            .map(|ty| ty.print_to_string().to_string())
            .map_err(|err| attach_entry_file(err, model))
    }

    /// Lowers `fn_ty` and returns its LLVM IR function signature string.
    pub fn describe_function_type(
        &self,
        fn_ty: &FunctionTy,
        model: &SemanticModel,
    ) -> Result<String, CodegenError> {
        let context = Context::create();
        let mut mapper = TypeMapper::new(&context, model, self.options.pointer_width);
        mapper
            .lower_function_type(fn_ty, Span::DUMMY)
            .map(|ty| ty.print_to_string().to_string())
            .map_err(|err| attach_entry_file(err, model))
    }

    /// Generates and verifies a minimal LLVM IR module containing `add` and `main` functions.
    pub fn emit_smoke_ir(&self, module_name: &str) -> Result<String, CodegenError> {
        let context = Context::create();
        let module = build_smoke_module(&context, module_name)?;
        Ok(module.print_to_string().to_string())
    }

    /// JIT-compiles the smoke module and invokes closure `f` with the active [`JitSession`].
    pub fn with_smoke_jit<Return, F>(&self, module_name: &str, f: F) -> Result<Return, CodegenError>
    where
        F: FnOnce(&JitSession<'_>) -> Result<Return, CodegenError>,
    {
        let context = Context::create();
        let module = build_smoke_module(&context, module_name)?;
        let session = JitSession::from_module(&module, self.options.opt_level)?;
        f(&session)
    }

    /// JIT-compiles the minimal `add` function and executes `add(a, b)` via [`JitSession`].
    pub fn run_smoke_jit(&self, a: i32, b: i32) -> Result<i32, CodegenError> {
        self.with_smoke_jit("incolith_smoke_jit", |jit| {
            // SAFETY: The smoke `add` function signature is `extern "C" fn(i32, i32) -> i32`.
            unsafe { jit.call_raw_2("add", a, b) }
        })
    }

    /// Builds an internal [`CodegenCtx`], runs declaration and emission passes, and optionally verifies IR.
    fn build_module<'ctx, 'a>(
        &self,
        context: &'ctx Context,
        program: &'a Program,
        model: &'a SemanticModel,
        verify: bool,
    ) -> Result<CodegenCtx<'ctx, 'a>, CodegenError> {
        let mut ctx = CodegenCtx::new(context, program, model, self.options.clone())?;
        declare::declare_module(&mut ctx).map_err(|err| ctx.attach_file(err))?;
        emit_stmt::emit_module_bodies(&mut ctx).map_err(|err| ctx.attach_file(err))?;
        if verify {
            ctx.verify()?;
        }
        Ok(ctx)
    }
}

/// Compiles `program` and `model` to LLVM IR using default [`CodegenOptions`].
#[inline]
pub fn compile_to_ir(
    program: &Program,
    model: &SemanticModel,
) -> Result<CodegenOutput, CodegenError> {
    CodeGenerator::new().compile_to_ir(program, model)
}

/// Compiles and verifies `program` and `model` using default [`CodegenOptions`].
#[inline]
pub fn compile_and_verify(
    program: &Program,
    model: &SemanticModel,
) -> Result<CodegenOutput, CodegenError> {
    CodeGenerator::new().compile_and_verify(program, model)
}

/// Attaches the entry module's [`FileId`] to `err` when available in `model`.
fn attach_entry_file(mut err: CodegenError, model: &SemanticModel) -> CodegenError {
    if err.file_id.is_none() {
        if let Some(entry) = model.entry_module() {
            err.file_id = Some(entry.file_id);
        }
    }
    err
}

/// Builds and verifies a minimal LLVM module with `add(i32, i32) -> i32` and `main() -> i32`.
fn build_smoke_module<'ctx>(
    context: &'ctx Context,
    module_name: &str,
) -> Result<Module<'ctx>, CodegenError> {
    let module = context.create_module(module_name);
    let builder = context.create_builder();
    let i32_ty = context.i32_type();

    // Define `i32 @add(i32 %a, i32 %b)`.
    let add_fn_ty = i32_ty.fn_type(&[i32_ty.into(), i32_ty.into()], false);
    let add_fn = module.add_function("add", add_fn_ty, None);
    let add_entry = context.append_basic_block(add_fn, "entry");
    builder.position_at_end(add_entry);

    let lhs = add_fn
        .get_nth_param(0)
        .ok_or_else(|| {
            CodegenError::ir_generation("missing first parameter on `add`", Span::DUMMY)
        })?
        .into_int_value();
    let rhs = add_fn
        .get_nth_param(1)
        .ok_or_else(|| {
            CodegenError::ir_generation("missing second parameter on `add`", Span::DUMMY)
        })?
        .into_int_value();
    let sum = builder.build_int_add(lhs, rhs, "sum").map_err(|err| {
        CodegenError::ir_generation(
            format!("failed to build `add` instruction: {err}"),
            Span::DUMMY,
        )
    })?;
    builder.build_return(Some(&sum)).map_err(|err| {
        CodegenError::ir_generation(
            format!("failed to build `ret` in `add`: {err}"),
            Span::DUMMY,
        )
    })?;

    // Define `i32 @main()` calling `add(20, 22)`.
    let main_fn_ty = i32_ty.fn_type(&[], false);
    let main_fn = module.add_function("main", main_fn_ty, None);
    let main_entry = context.append_basic_block(main_fn, "entry");
    builder.position_at_end(main_entry);

    let arg0 = i32_ty.const_int(20, false);
    let arg1 = i32_ty.const_int(22, false);
    let call = builder
        .build_call(add_fn, &[arg0.into(), arg1.into()], "call_add")
        .map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to build call to `add`: {err}"),
                Span::DUMMY,
            )
        })?;
    let call_val = match call.try_as_basic_value() {
        ValueKind::Basic(val) => val,
        ValueKind::Instruction(_) => {
            return Err(CodegenError::ir_generation(
                "expected basic return value from `add` call",
                Span::DUMMY,
            ));
        }
    };
    builder.build_return(Some(&call_val)).map_err(|err| {
        CodegenError::ir_generation(
            format!("failed to build `ret` in `main`: {err}"),
            Span::DUMMY,
        )
    })?;

    module.verify().map_err(|err| {
        CodegenError::verification_failed(format!(
            "LLVM module verification failed: {}",
            err.to_string()
        ))
    })?;

    Ok(module)
}
