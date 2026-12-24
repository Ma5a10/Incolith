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
pub mod flow;
pub mod infer;
pub mod model;
pub mod pattern;
pub mod prelude;
pub mod resolve;
pub mod subtype;
pub mod symbol;
pub mod types;

use incolith_ast::Program;
use incolith_diag::{Diagnostic, DiagnosticBag, FileId};

pub use diagnostic::SemaErrorCode;
pub use model::{CaptureInfo, CaptureMode, CaptureTarget, ModuleSema, Resolution, SemanticModel};
pub use prelude::PreludeSymbols;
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

/// Default maximum recursion depth enforced by semantic analysis passes (`E5004`).
pub const DEFAULT_MAX_RECURSION_DEPTH: usize = 256;

/// Configuration options controlling [`SemanticAnalyzer`] behavior.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SemaOptions {
    /// Optional cap on the number of recorded error diagnostics.
    pub max_errors: Option<usize>,
    /// Target pointer width for pointer-sized primitives (`size_t`, `isize`).
    pub pointer_width: PointerWidth,
    /// Maximum recursion depth for type, constant, and on-demand body analysis before emitting `E5004`.
    pub max_recursion_depth: usize,
}

impl SemaOptions {
    /// Creates [`SemaOptions`] initialized with default settings (`64-bit`, unlimited errors, depth `256`).
    #[inline]
    pub const fn new() -> Self {
        Self {
            max_errors: None,
            pointer_width: PointerWidth::Bits64,
            max_recursion_depth: DEFAULT_MAX_RECURSION_DEPTH,
        }
    }

    /// Sets a maximum error count threshold before suppressing further error diagnostics.
    #[inline]
    pub const fn with_max_errors(mut self, max_errors: usize) -> Self {
        self.max_errors = Some(max_errors);
        self
    }

    /// Sets the target [`PointerWidth`].
    #[inline]
    pub const fn with_pointer_width(mut self, pointer_width: PointerWidth) -> Self {
        self.pointer_width = pointer_width;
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
            model: SemanticModel::new(),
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
    pub fn analyze_program(mut self, program: &Program, file_id: FileId) -> SemaOutput {
        let entry_module = self.model.add_module(file_id, "<main>");
        let collected = collect::collect_module(
            &mut self.model,
            &mut self.diagnostics,
            entry_module,
            file_id,
            program,
        );
        let resolved = resolve::resolve_module(
            &mut self.model,
            &mut self.diagnostics,
            entry_module,
            file_id,
            program,
            &collected,
            self.options,
        );
        check_stmt::check_module(
            &mut self.model,
            &mut self.diagnostics,
            entry_module,
            file_id,
            program,
            &collected,
            &resolved,
            self.options,
        );
        flow::check_module(
            &mut self.model,
            &mut self.diagnostics,
            entry_module,
            file_id,
            program,
            &collected,
        );
        self.diagnostics.sort_by_location();
        self.diagnostics.dedup();

        SemaOutput {
            model: self.model,
            diagnostics: self.diagnostics,
        }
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
