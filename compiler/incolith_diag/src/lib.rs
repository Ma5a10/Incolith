// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Shared diagnostic infrastructure, source coordinate mapping, and rendering for Incolith.

pub mod diagnostic;
pub mod render;
pub mod source;

pub use diagnostic::{Diagnostic, DiagnosticBag, Label, LabelStyle, Severity};
pub use render::{
    render_diagnostic, render_diagnostics, resolve_diagnostic, resolve_diagnostics, ColorMode,
    RenderConfig, ResolvedDiagnostic, ResolvedLabel,
};
pub use source::{FileId, LineCol, LineColSpan, SourceFile, SourceMap, Utf16Position, Utf16Range};
