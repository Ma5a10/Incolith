// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Lexical error type and `incolith_diag` bridge conversions.

use std::fmt;

use incolith_ast::Span;
use incolith_diag::{Diagnostic, FileId};

/// Unified diagnostic error code assigned to lexical errors (`E00xx` band).
pub const LEX_ERROR_CODE: &str = "E0001";

/// A lexical scanning error carrying a human-readable message and source [`Span`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LexError {
    pub message: String,
    pub span: Span,
}

impl LexError {
    /// Creates a new [`LexError`] from a message and byte [`Span`].
    #[inline]
    pub fn new(message: impl Into<String>, span: Span) -> Self {
        Self {
            message: message.into(),
            span,
        }
    }

    /// Returns the diagnostic code for lexical errors (`"E0001"`).
    #[inline]
    pub const fn code(&self) -> &'static str {
        LEX_ERROR_CODE
    }

    /// Converts this lexical error into a [`Diagnostic`] attached to `file_id`.
    pub fn to_diagnostic(&self, file_id: FileId) -> Diagnostic {
        Diagnostic::error(format!("Lexical error: {}", self.message))
            .with_code(self.code())
            .with_primary_label(file_id, self.span, self.message.clone())
    }
}

impl From<(String, Span)> for LexError {
    #[inline]
    fn from((message, span): (String, Span)) -> Self {
        Self::new(message, span)
    }
}

impl From<LexError> for Diagnostic {
    #[inline]
    fn from(err: LexError) -> Self {
        err.to_diagnostic(FileId::DUMMY)
    }
}

impl From<&LexError> for Diagnostic {
    #[inline]
    fn from(err: &LexError) -> Self {
        err.to_diagnostic(FileId::DUMMY)
    }
}

impl fmt::Display for LexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} (at {}..{})",
            self.message, self.span.start, self.span.end
        )
    }
}

impl std::error::Error for LexError {}
