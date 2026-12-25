// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Semantic analysis, bidirectional local type inference, and symbol resolution for Incolith.

pub mod check_expr;
pub mod check_stmt;
pub mod collect;
pub mod diagnostic;
pub mod ffi;
pub mod flow;
pub mod infer;
pub mod model;
pub mod module;
pub mod pattern;
pub mod prelude;
pub mod query;
pub mod resolve;
pub mod subtype;
pub mod symbol;
pub mod types;

use std::sync::Arc;

use incolith_ast::Program;
use incolith_diag::{Diagnostic, DiagnosticBag, FileId};

pub use diagnostic::SemaErrorCode;
pub use model::{
    CaptureInfo, CaptureMode, CaptureTarget, ExternMeta, ModuleSema, Resolution, SemanticModel,
    StructRepr,
};
pub use module::{InMemoryModuleResolver, ModuleResolver, NullModuleResolver, ResolvedModule};
pub use prelude::PreludeSymbols;
pub use query::{
    completions_at, find_symbols_by_name, format_symbol_signature, goto_definition_at, hover_at,
    inspect_symbol, member_completions_for_type, module_exported_symbols, CompletionItem,
    CompletionItemKind, DefinitionTarget, HoverInfo, MemberSummary, SymbolInspection,
    SymbolKindTag, VariantSummary,
};
pub use symbol::{
    BindingKind, DuplicateBindingError, ModuleId, Scope, ScopeId, ScopeKind, Symbol, SymbolId,
    SymbolKind, SymbolTable, Visibility,
};
pub use types::{
    AnonFieldTy, AnonMethodTy, FnParamTy, FunctionTy, InferVarId, PrimitiveTy, Ty, TyId,
    TypeInterner, TypePredicateTy,
};

/// Target pointer width used for `size_t`/`isize` layout and constant evaluation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum PointerWidth {
    /// 32-bit target architecture (4-byte pointers).
    Bits32,
    /// 64-bit target architecture (8-byte pointers).
    #[default]
    Bits64,
}

impl PointerWidth {
    /// Returns the pointer size in bytes.
    #[inline]
    pub const fn bytes(self) -> u32 {
        match self {
            Self::Bits32 => 4,
            Self::Bits64 => 8,
        }
    }

    /// Returns the pointer size in bits.
    #[inline]
    pub const fn bits(self) -> u32 {
        self.bytes() * 8
    }
}

/// C target data model controlling the widths of `c_long`, `c_ulong`, and pointer-sized types.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum TargetAbi {
    /// 64-bit LP64 model (Linux/macOS 64-bit: `c_long` = `i64`, `pointer` = `64-bit`).
    #[default]
    Lp64,
    /// 64-bit LLP64 model (Windows 64-bit: `c_long` = `i32`, `pointer` = `64-bit`).
    Llp64,
    /// 32-bit ILP32 model (`c_long` = `i32`, `pointer` = `32-bit`).
    Ilp32,
}

impl TargetAbi {
    /// Returns the [`TargetAbi`] matching the current compilation host.
    #[inline]
    pub const fn host() -> Self {
        #[cfg(all(target_pointer_width = "64", target_os = "windows"))]
        {
            Self::Llp64
        }
        #[cfg(all(target_pointer_width = "64", not(target_os = "windows")))]
        {
            Self::Lp64
        }
        #[cfg(target_pointer_width = "32")]
        {
            Self::Ilp32
        }
    }

    /// Returns the [`PointerWidth`] implied by this ABI data model.
    #[inline]
    pub const fn pointer_width(self) -> PointerWidth {
        match self {
            Self::Lp64 | Self::Llp64 => PointerWidth::Bits64,
            Self::Ilp32 => PointerWidth::Bits32,
        }
    }

    /// Returns the default signedness of `c_char` for this ABI (`true` = signed `byte`).
    #[inline]
    pub const fn default_c_char_signed(self) -> bool {
        true
    }

    /// Returns the canonical primitive type mapped to `c_long` under this ABI.
    #[inline]
    pub const fn c_long_primitive(self) -> PrimitiveTy {
        match self {
            Self::Lp64 => PrimitiveTy::I64,
            Self::Llp64 | Self::Ilp32 => PrimitiveTy::I32,
        }
    }

    /// Returns the canonical primitive type mapped to `c_ulong` under this ABI.
    #[inline]
    pub const fn c_ulong_primitive(self) -> PrimitiveTy {
        match self {
            Self::Lp64 => PrimitiveTy::U64,
            Self::Llp64 | Self::Ilp32 => PrimitiveTy::U32,
        }
    }
}

/// Default maximum recursion depth enforced by semantic analysis passes (`E5004`).
pub const DEFAULT_MAX_RECURSION_DEPTH: usize = 256;

/// Configuration options controlling [`SemanticAnalyzer`] behavior.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SemaOptions {
    /// Optional cap on the number of recorded error diagnostics.
    pub max_errors: Option<usize>,
    /// Target pointer width for pointer-sized primitives (`size_t`, `isize`).
    pub pointer_width: PointerWidth,
    /// Target C ABI data model controlling `c_long` / `c_ulong` widths.
    pub target_abi: TargetAbi,
    /// Whether `c_char` maps to signed `byte` (`true`) or unsigned `ubyte` (`false`).
    pub c_char_signed: bool,
    /// Maximum recursion depth for type, constant, and on-demand body analysis before emitting `E5004`.
    pub max_recursion_depth: usize,
}

impl SemaOptions {
    /// Creates [`SemaOptions`] initialized with deterministic defaults (`Lp64`, signed `c_char`, unlimited errors, depth `256`).
    #[inline]
    pub const fn new() -> Self {
        Self {
            max_errors: None,
            pointer_width: PointerWidth::Bits64,
            target_abi: TargetAbi::Lp64,
            c_char_signed: true,
            max_recursion_depth: DEFAULT_MAX_RECURSION_DEPTH,
        }
    }

    /// Sets a maximum error count threshold before suppressing further error diagnostics.
    #[inline]
    pub const fn with_max_errors(mut self, max_errors: usize) -> Self {
        self.max_errors = Some(max_errors);
        self
    }

    /// Sets the target [`PointerWidth`] and keeps `target_abi` consistent.
    #[inline]
    pub const fn with_pointer_width(mut self, pointer_width: PointerWidth) -> Self {
        self.pointer_width = pointer_width;
        match pointer_width {
            PointerWidth::Bits32 => self.target_abi = TargetAbi::Ilp32,
            PointerWidth::Bits64 => {
                if matches!(self.target_abi, TargetAbi::Ilp32) {
                    self.target_abi = TargetAbi::Lp64;
                }
            }
        }
        self
    }

    /// Sets the target C ABI [`TargetAbi`] and synchronizes `pointer_width`.
    #[inline]
    pub const fn with_target_abi(mut self, target_abi: TargetAbi) -> Self {
        self.target_abi = target_abi;
        self.pointer_width = target_abi.pointer_width();
        self
    }

    /// Sets whether `c_char` resolves to signed `byte` (`true`) or unsigned `ubyte` (`false`).
    #[inline]
    pub const fn with_c_char_signed(mut self, c_char_signed: bool) -> Self {
        self.c_char_signed = c_char_signed;
        self
    }

    /// Sets the maximum recursion depth enforced across semantic analysis passes (`E5004`).
    #[inline]
    pub const fn with_max_recursion_depth(mut self, max_recursion_depth: usize) -> Self {
        self.max_recursion_depth = max_recursion_depth;
        self
    }
}

impl Default for SemaOptions {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

/// Complete semantic analysis output containing the side-table [`SemanticModel`] and diagnostics.
#[derive(Debug, Clone)]
pub struct SemaOutput {
    pub model: SemanticModel,
    pub diagnostics: DiagnosticBag,
}

impl SemaOutput {
    /// Returns `true` if at least one error-severity diagnostic was produced.
    #[inline]
    pub fn has_errors(&self) -> bool {
        self.diagnostics.has_errors()
    }

    /// Returns all recorded diagnostics as a slice.
    #[inline]
    pub fn diagnostics(&self) -> &[Diagnostic] {
        self.diagnostics.as_slice()
    }
}

/// Stateful driver coordinating semantic analysis passes over a Incolith compilation unit.
#[derive(Debug)]
pub struct SemanticAnalyzer {
    options: SemaOptions,
    model: SemanticModel,
    diagnostics: DiagnosticBag,
}

impl SemanticAnalyzer {
    /// Creates a new [`SemanticAnalyzer`] with default options and an initialized Prelude.
    #[inline]
    pub fn new() -> Self {
        Self::with_options(SemaOptions::default())
    }

    /// Creates a new [`SemanticAnalyzer`] with explicit [`SemaOptions`].
    pub fn with_options(options: SemaOptions) -> Self {
        let diagnostics = match options.max_errors {
            Some(limit) => DiagnosticBag::with_max_errors(limit),
            None => DiagnosticBag::new(),
        };
        Self {
            options,
            model: SemanticModel::with_options(options),
            diagnostics,
        }
    }

    /// Returns the active [`SemaOptions`].
    #[inline]
    pub const fn options(&self) -> SemaOptions {
        self.options
    }

    /// Returns an immutable view of the underlying [`SemanticModel`].
    #[inline]
    pub const fn model(&self) -> &SemanticModel {
        &self.model
    }

    /// Analyzes a parsed single-file [`Program`] associated with `file_id`.
    ///
    /// Built-in virtual modules remain resolvable while external relative imports emit `E5001`.
    pub fn analyze_program(self, program: &Program, file_id: FileId) -> SemaOutput {
        let mut resolver = NullModuleResolver;
        self.analyze_with_resolver("<main>", Arc::new(program.clone()), file_id, &mut resolver)
    }

    /// Analyzes an entry module and all transitive dependencies supplied by `resolver`.
    pub fn analyze_with_resolver(
        mut self,
        entry_name: impl Into<String>,
        program: Arc<Program>,
        file_id: FileId,
        resolver: &mut impl ModuleResolver,
    ) -> SemaOutput {
        let graph = module::load_module_graph(
            &mut self.model,
            &mut self.diagnostics,
            entry_name,
            file_id,
            program,
            resolver,
        );

        // Analyze every reachable module in dependency-first topological order.
        for &mod_id in &graph.topo_order {
            let Some(loaded) = graph.modules.get(&mod_id) else {
                continue;
            };
            module::bind_imports_for_module(&mut self.model, &mut self.diagnostics, loaded);
            let collected = collect::collect_module(
                &mut self.model,
                &mut self.diagnostics,
                mod_id,
                loaded.file_id,
                &loaded.program,
            );
            let resolved = resolve::resolve_module(
                &mut self.model,
                &mut self.diagnostics,
                mod_id,
                loaded.file_id,
                &loaded.program,
                &collected,
                self.options,
            );
            module::finalize_module_exports(&mut self.model, &mut self.diagnostics, loaded);
            ffi::validate_module_decls(
                &mut self.model,
                &mut self.diagnostics,
                mod_id,
                loaded.file_id,
                &loaded.program,
                &collected,
            );
            check_stmt::check_module(
                &mut self.model,
                &mut self.diagnostics,
                mod_id,
                loaded.file_id,
                &loaded.program,
                &collected,
                &resolved,
                self.options,
            );
            flow::check_module(
                &mut self.model,
                &mut self.diagnostics,
                mod_id,
                loaded.file_id,
                &loaded.program,
                &collected,
            );
            ffi::check_module_bodies(
                &self.model,
                &mut self.diagnostics,
                mod_id,
                loaded.file_id,
                &loaded.program,
            );
        }

        self.diagnostics.sort_by_location();
        self.diagnostics.dedup();

        SemaOutput {
            model: self.model,
            diagnostics: self.diagnostics,
        }
    }

    /// Returns a mutable view of the underlying [`SemanticModel`] for registering built-in modules.
    #[inline]
    pub fn model_mut(&mut self) -> &mut SemanticModel {
        &mut self.model
    }
}

impl Default for SemanticAnalyzer {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

/// Runs semantic analysis on a parsed [`Program`] using default [`SemaOptions`].
#[inline]
pub fn analyze(program: &Program, file_id: FileId) -> SemaOutput {
    analyze_with_options(program, file_id, SemaOptions::default())
}

/// Runs semantic analysis on a parsed [`Program`] with custom [`SemaOptions`].
#[inline]
pub fn analyze_with_options(
    program: &Program,
    file_id: FileId,
    options: SemaOptions,
) -> SemaOutput {
    SemanticAnalyzer::with_options(options).analyze_program(program, file_id)
}

/// Runs multi-file semantic analysis starting from `entry_name` with default [`SemaOptions`].
#[inline]
pub fn analyze_with_resolver(
    entry_name: impl Into<String>,
    program: Arc<Program>,
    file_id: FileId,
    resolver: &mut impl ModuleResolver,
) -> SemaOutput {
    analyze_with_resolver_and_options(
        entry_name,
        program,
        file_id,
        resolver,
        SemaOptions::default(),
    )
}

/// Runs multi-file semantic analysis starting from `entry_name` with custom [`SemaOptions`].
#[inline]
pub fn analyze_with_resolver_and_options(
    entry_name: impl Into<String>,
    program: Arc<Program>,
    file_id: FileId,
    resolver: &mut impl ModuleResolver,
    options: SemaOptions,
) -> SemaOutput {
    SemanticAnalyzer::with_options(options)
        .analyze_with_resolver(entry_name, program, file_id, resolver)
}
