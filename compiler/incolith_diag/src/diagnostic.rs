// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Diagnostic data structures, severity levels, and collection utilities.

use std::collections::HashSet;
use std::fmt;

use incolith_ast::Span;

use crate::render::{render_diagnostic, RenderConfig};
use crate::source::{FileId, SourceMap};

/// Diagnostic severity aligned with the LSP `DiagnosticSeverity` specification.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Severity {
    /// Fatal or compilation-blocking error (LSP code `1`).
    Error,
    /// Potential issue that does not prevent compilation (LSP code `2`).
    Warning,
    /// Informational diagnostic or contextual note (LSP code `3`).
    Info,
    /// Actionable improvement or suggestion (LSP code `4`).
    Hint,
}

impl Severity {
    /// Returns the lowercase textual label used in terminal output.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Warning => "warning",
            Self::Info => "info",
            Self::Hint => "hint",
        }
    }

    /// Returns the numeric code defined by LSP `DiagnosticSeverity` (`1..=4`).
    #[inline]
    pub const fn lsp_severity_code(self) -> u8 {
        match self {
            Self::Error => 1,
            Self::Warning => 2,
            Self::Info => 3,
            Self::Hint => 4,
        }
    }
}

impl fmt::Display for Severity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Visual prominence of a source [`Label`] within a [`Diagnostic`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LabelStyle {
    /// Highlights the primary cause location (rendered with `^`).
    Primary,
    /// Highlights supporting context such as prior declarations (rendered with `-`).
    Secondary,
}

/// Source span annotation attached to a [`Diagnostic`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Label {
    pub style: LabelStyle,
    pub file_id: FileId,
    pub span: Span,
    pub message: Option<String>,
}

impl Label {
    /// Creates a primary [`Label`] pointing to `span` in `file_id`.
    #[inline]
    pub fn primary(file_id: FileId, span: Span) -> Self {
        Self {
            style: LabelStyle::Primary,
            file_id,
            span,
            message: None,
        }
    }

    /// Creates a secondary [`Label`] pointing to `span` in `file_id`.
    #[inline]
    pub fn secondary(file_id: FileId, span: Span) -> Self {
        Self {
            style: LabelStyle::Secondary,
            file_id,
            span,
            message: None,
        }
    }

    /// Attaches an inline message displayed beneath the underlined span.
    #[inline]
    pub fn with_message(mut self, message: impl Into<String>) -> Self {
        self.message = Some(message.into());
        self
    }
}

/// Compiler diagnostic shared across lexing, parsing, semantic analysis, CLI, LSP, and MCP.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Diagnostic {
    pub severity: Severity,
    pub code: Option<&'static str>,
    pub message: String,
    pub labels: Vec<Label>,
    pub notes: Vec<String>,
    pub hints: Vec<String>,
}

impl Diagnostic {
    /// Creates a diagnostic with an explicit [`Severity`] and primary message.
    #[inline]
    pub fn new(severity: Severity, message: impl Into<String>) -> Self {
        Self {
            severity,
            code: None,
            message: message.into(),
            labels: Vec::new(),
            notes: Vec::new(),
            hints: Vec::new(),
        }
    }

    /// Creates an error-level diagnostic.
    #[inline]
    pub fn error(message: impl Into<String>) -> Self {
        Self::new(Severity::Error, message)
    }

    /// Creates a warning-level diagnostic.
    #[inline]
    pub fn warning(message: impl Into<String>) -> Self {
        Self::new(Severity::Warning, message)
    }

    /// Creates an info-level diagnostic.
    #[inline]
    pub fn info(message: impl Into<String>) -> Self {
        Self::new(Severity::Info, message)
    }

    /// Creates a hint-level diagnostic.
    #[inline]
    pub fn hint(message: impl Into<String>) -> Self {
        Self::new(Severity::Hint, message)
    }

    /// Assigns a diagnostic code (e.g., `"E0001"`, `"E0101"`, `"E1001"`, `"W0001"`).
    #[inline]
    pub fn with_code(mut self, code: &'static str) -> Self {
        self.code = Some(code);
        self
    }

    /// Appends a [`Label`] to this diagnostic.
    #[inline]
    pub fn with_label(mut self, label: Label) -> Self {
        self.labels.push(label);
        self
    }

    /// Appends multiple [`Label`] annotations to this diagnostic.
    #[inline]
    pub fn with_labels(mut self, labels: impl IntoIterator<Item = Label>) -> Self {
        self.labels.extend(labels);
        self
    }

    /// Appends a primary span without an inline label message.
    #[inline]
    pub fn with_primary_span(self, file_id: FileId, span: Span) -> Self {
        self.with_label(Label::primary(file_id, span))
    }

    /// Appends a primary span with an inline label message.
    #[inline]
    pub fn with_primary_label(
        self,
        file_id: FileId,
        span: Span,
        message: impl Into<String>,
    ) -> Self {
        self.with_label(Label::primary(file_id, span).with_message(message))
    }

    /// Appends a secondary span without an inline label message.
    #[inline]
    pub fn with_secondary_span(self, file_id: FileId, span: Span) -> Self {
        self.with_label(Label::secondary(file_id, span))
    }

    /// Appends a secondary span with an inline label message.
    #[inline]
    pub fn with_secondary_label(
        self,
        file_id: FileId,
        span: Span,
        message: impl Into<String>,
    ) -> Self {
        self.with_label(Label::secondary(file_id, span).with_message(message))
    }

    /// Appends a footer note (`= note: ...`).
    #[inline]
    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    /// Appends multiple footer notes.
    #[inline]
    pub fn with_notes(mut self, notes: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.notes.extend(notes.into_iter().map(Into::into));
        self
    }

    /// Appends a footer hint (`= hint: ...`).
    #[inline]
    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hints.push(hint.into());
        self
    }

    /// Appends multiple footer hints.
    #[inline]
    pub fn with_hints(mut self, hints: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.hints.extend(hints.into_iter().map(Into::into));
        self
    }

    /// Returns the first primary label if present.
    #[inline]
    pub fn primary_label(&self) -> Option<&Label> {
        self.labels
            .iter()
            .find(|label| label.style == LabelStyle::Primary)
    }

    /// Returns `true` if `severity == Severity::Error`.
    #[inline]
    pub const fn is_error(&self) -> bool {
        matches!(self.severity, Severity::Error)
    }

    /// Returns `true` if `severity == Severity::Warning`.
    #[inline]
    pub const fn is_warning(&self) -> bool {
        matches!(self.severity, Severity::Warning)
    }

    /// Formats this diagnostic as plain text using default [`RenderConfig`].
    #[inline]
    pub fn render(&self, sources: &SourceMap) -> String {
        render_diagnostic(self, sources, &RenderConfig::default())
    }

    /// Formats this diagnostic using an explicit [`RenderConfig`].
    #[inline]
    pub fn render_with_config(&self, sources: &SourceMap, config: &RenderConfig) -> String {
        render_diagnostic(self, sources, config)
    }

    /// Returns a sorting key placing primary-labeled locations first and unassigned ones last.
    fn location_sort_key(&self) -> (u32, usize, usize, Severity, &str, &str) {
        let anchor = self.primary_label().or_else(|| self.labels.first());
        let (file_id, start, end) = match anchor {
            Some(label) => (label.file_id.as_u32(), label.span.start, label.span.end),
            None => (u32::MAX, usize::MAX, usize::MAX),
        };
        (
            file_id,
            start,
            end,
            self.severity,
            self.code.unwrap_or(""),
            self.message.as_str(),
        )
    }
}

/// Accumulator for compiler diagnostics with optional error-cap throttling and sorting.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DiagnosticBag {
    diagnostics: Vec<Diagnostic>,
    max_errors: Option<usize>,
    error_count: usize,
    warning_count: usize,
    suppressed_errors: usize,
}

impl DiagnosticBag {
    /// Creates an unbounded [`DiagnosticBag`].
    #[inline]
    pub fn new() -> Self {
        Self::default()
    }

    /// Creates a [`DiagnosticBag`] that stops recording new errors once `max_errors` errors
    /// have been collected (warnings, info, and hints continue to be recorded).
    #[inline]
    pub fn with_max_errors(max_errors: usize) -> Self {
        Self {
            diagnostics: Vec::new(),
            max_errors: Some(max_errors),
            error_count: 0,
            warning_count: 0,
            suppressed_errors: 0,
        }
    }

    /// Adds a diagnostic to the bag. Returns `false` if dropped by `max_errors`.
    pub fn push(&mut self, diagnostic: Diagnostic) -> bool {
        if diagnostic.is_error() {
            if let Some(limit) = self.max_errors {
                if self.error_count >= limit {
                    self.suppressed_errors += 1;
                    return false;
                }
            }
            self.error_count += 1;
        } else if diagnostic.is_warning() {
            self.warning_count += 1;
        }

        self.diagnostics.push(diagnostic);
        true
    }

    /// Appends all diagnostics from `iter`, respecting `max_errors`.
    pub fn extend(&mut self, iter: impl IntoIterator<Item = Diagnostic>) {
        for diag in iter {
            self.push(diag);
        }
    }

    /// Returns `true` if no diagnostics are stored.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.diagnostics.is_empty()
    }

    /// Returns the total number of stored diagnostics across all severities.
    #[inline]
    pub fn len(&self) -> usize {
        self.diagnostics.len()
    }

    /// Returns `true` if at least one error has been recorded (including suppressed errors).
    #[inline]
    pub fn has_errors(&self) -> bool {
        self.error_count > 0 || self.suppressed_errors > 0
    }

    /// Returns the number of stored error diagnostics.
    #[inline]
    pub const fn error_count(&self) -> usize {
        self.error_count
    }

    /// Returns the number of stored warning diagnostics.
    #[inline]
    pub const fn warning_count(&self) -> usize {
        self.warning_count
    }

    /// Returns the number of error diagnostics suppressed due to `max_errors`.
    #[inline]
    pub const fn suppressed_error_count(&self) -> usize {
        self.suppressed_errors
    }

    /// Returns `true` if any error diagnostics were suppressed due to `max_errors`.
    #[inline]
    pub const fn is_truncated(&self) -> bool {
        self.suppressed_errors > 0
    }

    /// Returns a slice of all stored diagnostics.
    #[inline]
    pub fn as_slice(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    /// Returns an iterator over stored diagnostics.
    #[inline]
    pub fn iter(&self) -> std::slice::Iter<'_, Diagnostic> {
        self.diagnostics.iter()
    }

    /// Consumes the bag and returns the underlying diagnostics vector.
    #[inline]
    pub fn into_vec(self) -> Vec<Diagnostic> {
        self.diagnostics
    }

    /// Drains all stored diagnostics and resets counters (preserving `max_errors`).
    pub fn take(&mut self) -> Vec<Diagnostic> {
        self.error_count = 0;
        self.warning_count = 0;
        self.suppressed_errors = 0;
        std::mem::take(&mut self.diagnostics)
    }

    /// Clears all stored diagnostics and resets counters (preserving `max_errors`).
    pub fn clear(&mut self) {
        self.diagnostics.clear();
        self.error_count = 0;
        self.warning_count = 0;
        self.suppressed_errors = 0;
    }

    /// Sorts diagnostics stably by primary source file, byte span, severity, code, and message.
    pub fn sort_by_location(&mut self) {
        self.diagnostics.sort_by(|a, b| {
            let ka = a.location_sort_key();
            let kb = b.location_sort_key();
            ka.cmp(&kb)
        });
    }

    /// Removes duplicate diagnostics while preserving the order of first occurrence.
    pub fn dedup(&mut self) {
        let mut seen = HashSet::with_capacity(self.diagnostics.len());
        self.diagnostics.retain(|diag| seen.insert(diag.clone()));
        self.recount();
    }

    /// Recomputes `error_count` and `warning_count` from `self.diagnostics`.
    fn recount(&mut self) {
        self.error_count = self.diagnostics.iter().filter(|d| d.is_error()).count();
        self.warning_count = self.diagnostics.iter().filter(|d| d.is_warning()).count();
    }
}
