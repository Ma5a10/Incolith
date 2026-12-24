// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Diagnostic error types and `E6xxx` code taxonomy for `incolith_codegen_llvm`.

use std::error::Error;
use std::fmt;

use incolith_ast::Span;
use incolith_diag::{Diagnostic, FileId};

/// Categorized error codes emitted during LLVM IR code generation and JIT execution.
///
/// Code range `E6xxx` is reserved for `incolith_codegen_llvm`:
/// - `E6001`: Unsupported language feature (outside MVP scope or not yet implemented)
/// - `E6002`: Missing or inconsistent semantic information
/// - `E6003`: LLVM IR generation failure
/// - `E6004`: LLVM module verification failure
/// - `E6005`: JIT target initialization, engine creation, or symbol lookup failure
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CodegenErrorCode {
    /// Language feature or type is unsupported by the current codegen phase (`E6001`).
    UnsupportedFeature,
    /// Required semantic metadata is missing, unresolved, or inconsistent (`E6002`).
    SemanticInconsistency,
    /// LLVM builder or lowering operation failed (`E6003`).
    IrGenerationFailed,
    /// LLVM module verification reported malformed IR (`E6004`).
    ModuleVerificationFailed,
    /// Native target initialization or JIT execution engine operation failed (`E6005`).
    JitExecutionFailed,
}

impl CodegenErrorCode {
    /// Returns the canonical diagnostic code string (e.g. `"E6001"`).
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::UnsupportedFeature => "E6001",
            Self::SemanticInconsistency => "E6002",
            Self::IrGenerationFailed => "E6003",
            Self::ModuleVerificationFailed => "E6004",
            Self::JitExecutionFailed => "E6005",
        }
    }
}

impl fmt::Display for CodegenErrorCode {
    /// Formats the diagnostic code string.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Structured error returned by LLVM IR code generation and JIT execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodegenError {
    pub code: CodegenErrorCode,
    pub message: String,
    pub file_id: Option<FileId>,
    pub span: Option<Span>,
    pub hint: Option<String>,
    pub note: Option<String>,
}

impl CodegenError {
    /// Creates a new [`CodegenError`] with the given error code and message.
    #[inline]
    pub fn new(code: CodegenErrorCode, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            file_id: None,
            span: None,
            hint: None,
            note: None,
        }
    }

    /// Creates an `E6001` unsupported-feature error anchored at `span` if non-dummy.
    #[inline]
    pub fn unsupported(message: impl Into<String>, span: Span) -> Self {
        Self::new(CodegenErrorCode::UnsupportedFeature, message).with_optional_span(span)
    }

    /// Creates an `E6002` semantic-inconsistency error anchored at `span` if non-dummy.
    #[inline]
    pub fn semantic_inconsistency(message: impl Into<String>, span: Span) -> Self {
        Self::new(CodegenErrorCode::SemanticInconsistency, message).with_optional_span(span)
    }

    /// Creates an `E6003` IR-generation failure error anchored at `span` if non-dummy.
    #[inline]
    pub fn ir_generation(message: impl Into<String>, span: Span) -> Self {
        Self::new(CodegenErrorCode::IrGenerationFailed, message).with_optional_span(span)
    }

    /// Creates an `E6004` LLVM module verification failure error.
    #[inline]
    pub fn verification_failed(message: impl Into<String>) -> Self {
        Self::new(CodegenErrorCode::ModuleVerificationFailed, message)
    }

    /// Creates an `E6005` JIT initialization or execution failure error.
    #[inline]
    pub fn jit_error(message: impl Into<String>) -> Self {
        Self::new(CodegenErrorCode::JitExecutionFailed, message)
    }

    /// Attaches a source [`FileId`] to this error.
    #[inline]
    pub const fn with_file_id(mut self, file_id: FileId) -> Self {
        self.file_id = Some(file_id);
        self
    }

    /// Attaches a source [`Span`] to this error if it is non-dummy.
    #[inline]
    pub const fn with_span(mut self, span: Span) -> Self {
        if !span.is_dummy() {
            self.span = Some(span);
        }
        self
    }

    /// Attaches `span` when it is non-dummy, leaving `self.span` unchanged otherwise.
    #[inline]
    const fn with_optional_span(self, span: Span) -> Self {
        self.with_span(span)
    }

    /// Attaches an explanatory hint footer to this error.
    #[inline]
    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }

    /// Attaches a contextual note footer to this error.
    #[inline]
    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.note = Some(note.into());
        self
    }

    /// Converts this error into a [`incolith_diag::Diagnostic`], using `fallback_file_id` when needed.
    pub fn to_diagnostic(&self, fallback_file_id: FileId) -> Diagnostic {
        let mut diag = Diagnostic::error(self.message.clone()).with_code(self.code.as_str());
        if let Some(span) = self.span.filter(|s| !s.is_dummy()) {
            let file_id = self.file_id.unwrap_or(fallback_file_id);
            diag = diag.with_primary_span(file_id, span);
        }
        if let Some(note) = &self.note {
            diag = diag.with_note(note.clone());
        }
        if let Some(hint) = &self.hint {
            diag = diag.with_hint(hint.clone());
        }
        diag
    }
}

impl fmt::Display for CodegenError {
    /// Formats the error code, message, and optional span/hint summary.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}", self.code, self.message)
    }
}

impl Error for CodegenError {}

impl From<CodegenError> for Diagnostic {
    /// Converts a [`CodegenError`] directly into a [`Diagnostic`] when `file_id` is already known.
    fn from(err: CodegenError) -> Self {
        let mut diag = Diagnostic::error(err.message).with_code(err.code.as_str());
        if let (Some(file_id), Some(span)) = (err.file_id, err.span.filter(|s| !s.is_dummy())) {
            diag = diag.with_primary_span(file_id, span);
        }
        if let Some(note) = err.note {
            diag = diag.with_note(note);
        }
        if let Some(hint) = err.hint {
            diag = diag.with_hint(hint);
        }
        diag
    }
}
