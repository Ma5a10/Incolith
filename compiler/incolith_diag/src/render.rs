// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Terminal diagnostic renderer and structured LSP/MCP diagnostic resolution.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use incolith_ast::Span;

use crate::diagnostic::{Diagnostic, Label, LabelStyle, Severity};
use crate::source::{FileId, LineColSpan, SourceFile, SourceMap, Utf16Range};

/// Maximum number of lines shown verbatim for a single multi-line span before eliding the middle.
const MAX_VERBATIM_MULTILINE_SPAN_LINES: usize = 6;

/// Color output mode for terminal diagnostic rendering.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum ColorMode {
    /// Emit plain text with no ANSI escape sequences.
    #[default]
    Never,
    /// Emit ANSI escape sequences for severity, gutters, and underlines.
    Always,
}

/// Formatting options for [`render_diagnostic`] and [`render_diagnostics`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RenderConfig {
    pub color: ColorMode,
    pub tab_width: usize,
}

impl RenderConfig {
    /// Creates default rendering options (`ColorMode::Never`, `tab_width: 4`).
    #[inline]
    pub const fn new() -> Self {
        Self {
            color: ColorMode::Never,
            tab_width: 4,
        }
    }

    /// Sets the ANSI color output mode.
    #[inline]
    pub const fn with_color(mut self, color: ColorMode) -> Self {
        self.color = color;
        self
    }

    /// Sets the tab stop width (clamped to at least `1` during rendering).
    #[inline]
    pub const fn with_tab_width(mut self, tab_width: usize) -> Self {
        self.tab_width = tab_width;
        self
    }

    #[inline]
    const fn effective_tab_width(&self) -> usize {
        if self.tab_width == 0 {
            1
        } else {
            self.tab_width
        }
    }
}

impl Default for RenderConfig {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

/// Resolved source location metadata for a [`Label`], suitable for LSP and MCP serialization.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedLabel {
    pub style: LabelStyle,
    pub file_id: FileId,
    pub file_name: Option<String>,
    pub span: Span,
    pub line_col: Option<LineColSpan>,
    pub utf16_range: Option<Utf16Range>,
    pub message: Option<String>,
}

/// Structured representation of a [`Diagnostic`] with resolved line/column and UTF-16 coordinates.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedDiagnostic {
    pub severity: Severity,
    pub lsp_severity: u8,
    pub code: Option<&'static str>,
    pub message: String,
    pub labels: Vec<ResolvedLabel>,
    pub notes: Vec<String>,
    pub hints: Vec<String>,
}

/// Resolves all label coordinates in `diag` against `sources` for LSP / MCP consumers.
pub fn resolve_diagnostic(diag: &Diagnostic, sources: &SourceMap) -> ResolvedDiagnostic {
    let labels = diag
        .labels
        .iter()
        .map(|label| {
            let file = sources.get(label.file_id);
            ResolvedLabel {
                style: label.style,
                file_id: label.file_id,
                file_name: file.map(|f| f.name().to_string()),
                span: label.span,
                line_col: file.map(|f| f.span_to_line_col(label.span)),
                utf16_range: file.map(|f| f.span_to_utf16_range(label.span)),
                message: label.message.clone(),
            }
        })
        .collect();

    ResolvedDiagnostic {
        severity: diag.severity,
        lsp_severity: diag.severity.lsp_severity_code(),
        code: diag.code,
        message: diag.message.clone(),
        labels,
        notes: diag.notes.clone(),
        hints: diag.hints.clone(),
    }
}

/// Resolves a slice of diagnostics into [`ResolvedDiagnostic`] values.
pub fn resolve_diagnostics(
    diagnostics: &[Diagnostic],
    sources: &SourceMap,
) -> Vec<ResolvedDiagnostic> {
    diagnostics
        .iter()
        .map(|diag| resolve_diagnostic(diag, sources))
        .collect()
}

/// Renders multiple diagnostics separated by blank lines.
pub fn render_diagnostics(
    diagnostics: &[Diagnostic],
    sources: &SourceMap,
    config: &RenderConfig,
) -> String {
    let mut out = String::new();
    for (idx, diag) in diagnostics.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        out.push_str(&render_diagnostic(diag, sources, config));
    }
    out
}

/// Renders a single [`Diagnostic`] in rustc-style format using `sources` and `config`.
pub fn render_diagnostic(diag: &Diagnostic, sources: &SourceMap, config: &RenderConfig) -> String {
    let mut out = String::new();
    let palette = Palette::for_config(config, diag.severity);
    let tab_width = config.effective_tab_width();

    // Header: `error[E0101]: message`
    out.push_str(palette.severity);
    out.push_str(diag.severity.as_str());
    if let Some(code) = diag.code {
        out.push('[');
        out.push_str(code);
        out.push(']');
    }
    out.push_str(palette.reset);
    out.push_str(palette.bold);
    out.push_str(": ");
    out.push_str(&diag.message);
    out.push_str(palette.reset);
    out.push('\n');

    // Partition labels into source-backed file groups and unresolved fallback labels.
    let mut file_order: Vec<FileId> = Vec::new();
    let mut grouped_labels: BTreeMap<FileId, Vec<&Label>> = BTreeMap::new();
    let mut unresolved_labels: Vec<&Label> = Vec::new();

    // Put the file containing the first primary label first.
    if let Some(primary) = diag.primary_label() {
        if sources.get(primary.file_id).is_some() {
            file_order.push(primary.file_id);
        }
    }

    for label in &diag.labels {
        if sources.get(label.file_id).is_some() {
            if !file_order.contains(&label.file_id) {
                file_order.push(label.file_id);
            }
            grouped_labels.entry(label.file_id).or_default().push(label);
        } else {
            unresolved_labels.push(label);
        }
    }

    // Compute a uniform line-number gutter width across all displayed files.
    let mut max_line_num = 1usize;
    for &fid in &file_order {
        if let (Some(file), Some(labels)) = (sources.get(fid), grouped_labels.get(&fid)) {
            for label in labels {
                let lc = file.span_to_line_col(label.span);
                max_line_num = max_line_num.max(lc.start.line).max(lc.end.line);
            }
        }
    }
    let gutter_width = digit_count(max_line_num);

    for (group_idx, &fid) in file_order.iter().enumerate() {
        if let (Some(file), Some(labels)) = (sources.get(fid), grouped_labels.get(&fid)) {
            render_file_group(
                &mut out,
                file,
                labels,
                group_idx == 0,
                gutter_width,
                tab_width,
                &palette,
            );
        }
    }

    for label in unresolved_labels {
        let _ = write!(
            out,
            "{}{}-->{} <unknown>:bytes {}..{}",
            " ".repeat(gutter_width),
            palette.gutter,
            palette.reset,
            label.span.start,
            label.span.end
        );
        if let Some(msg) = &label.message {
            let _ = write!(out, ": {}", msg);
        }
        out.push('\n');
    }

    // Footer notes & hints
    let footer_pad = " ".repeat(gutter_width);
    for note in &diag.notes {
        let _ = writeln!(
            out,
            "{} {}= note:{} {}",
            footer_pad, palette.gutter, palette.reset, note
        );
    }
    for hint in &diag.hints {
        let _ = writeln!(
            out,
            "{} {}= hint:{} {}",
            footer_pad, palette.gutter, palette.reset, hint
        );
    }

    out
}

/// Prepared single-line label coordinates in visual display columns.
#[derive(Debug, Clone)]
struct InlineLabel<'a> {
    style: LabelStyle,
    start_col: usize,
    end_col: usize,
    message: Option<&'a str>,
}

/// Prepared multi-line span label for a single file.
#[derive(Debug, Clone)]
struct MultilineLabel<'a> {
    style: LabelStyle,
    start_line: usize, // 0-based
    end_line: usize,   // 0-based
    start_col: usize,
    end_col: usize,
    message: Option<&'a str>,
}

fn render_file_group(
    out: &mut String,
    file: &SourceFile,
    labels: &[&Label],
    is_first_file: bool,
    gutter_width: usize,
    tab_width: usize,
    palette: &Palette,
) {
    // Choose the anchor label for the `--> file:line:col` header.
    let anchor = labels
        .iter()
        .copied()
        .find(|l| l.style == LabelStyle::Primary)
        .unwrap_or(labels[0]);
    let anchor_lc = file.line_col(anchor.span.start);
    let arrow = if is_first_file { "-->" } else { ":::" };
    let pad = " ".repeat(gutter_width);

    let _ = writeln!(
        out,
        "{}{}{} {}{}:{}:{}",
        pad,
        palette.gutter,
        arrow,
        palette.reset,
        file.name(),
        anchor_lc.line,
        anchor_lc.col
    );
    let _ = writeln!(out, "{} {}|{}", pad, palette.gutter, palette.reset);

    // Separate single-line and multi-line labels.
    let mut inline_by_line: BTreeMap<usize, Vec<InlineLabel<'_>>> = BTreeMap::new();
    let mut multiline_labels: Vec<MultilineLabel<'_>> = Vec::new();
    let mut lines_to_show: BTreeSet<usize> = BTreeSet::new();

    for &label in labels {
        let start = file.clamp_to_char_boundary(label.span.start);
        let end = file.clamp_to_char_boundary(label.span.end.max(label.span.start));
        let start_line = file.line_index(start);
        let end_line = file.line_index(end);

        let start_col = line_visual_col(file, start_line, start, tab_width);
        let end_col = line_visual_col(file, end_line, end, tab_width);

        if start_line == end_line {
            lines_to_show.insert(start_line);
            inline_by_line
                .entry(start_line)
                .or_default()
                .push(InlineLabel {
                    style: label.style,
                    start_col,
                    end_col: end_col.max(start_col + 1),
                    message: label.message.as_deref(),
                });
        } else {
            let line_count = end_line - start_line + 1;
            if line_count <= MAX_VERBATIM_MULTILINE_SPAN_LINES {
                for line in start_line..=end_line {
                    lines_to_show.insert(line);
                }
            } else {
                lines_to_show.insert(start_line);
                lines_to_show.insert(start_line + 1);
                lines_to_show.insert(end_line - 1);
                lines_to_show.insert(end_line);
            }
            multiline_labels.push(MultilineLabel {
                style: label.style,
                start_line,
                end_line,
                start_col,
                end_col,
                message: label.message.as_deref(),
            });
        }
    }

    let has_multiline = !multiline_labels.is_empty();
    let mut prev_line: Option<usize> = None;

    for line_idx in lines_to_show {
        if let Some(prev) = prev_line {
            if line_idx > prev + 1 {
                let active_ml = active_multiline_spanning_gap(&multiline_labels, prev, line_idx);
                if let Some(ml) = active_ml {
                    let ml_color = palette.label_color(ml.style);
                    let _ = writeln!(
                        out,
                        "{}...{} {}{}|{}",
                        palette.gutter,
                        " ".repeat(gutter_width.saturating_sub(2)),
                        palette.reset,
                        ml_color,
                        palette.reset
                    );
                } else {
                    let _ = writeln!(out, "{}...{}", palette.gutter, palette.reset);
                }
            }
        }
        prev_line = Some(line_idx);

        let raw_line = file.line_text(line_idx).unwrap_or("");
        let expanded = expand_line_for_display(raw_line, tab_width);

        // Determine whether a vertical bar from an active multi-line label should appear.
        let active_bar_style = multiline_labels
            .iter()
            .find(|ml| line_idx > ml.start_line && line_idx <= ml.end_line)
            .map(|ml| ml.style);

        let line_num = line_idx + 1;
        if has_multiline {
            match active_bar_style {
                Some(style) => {
                    let ml_color = palette.label_color(style);
                    let _ = writeln!(
                        out,
                        "{}{:>w$} |{} {}|{} {}",
                        palette.gutter,
                        line_num,
                        palette.reset,
                        ml_color,
                        palette.reset,
                        expanded,
                        w = gutter_width
                    );
                }
                None => {
                    let _ = writeln!(
                        out,
                        "{}{:>w$} |{}   {}",
                        palette.gutter,
                        line_num,
                        palette.reset,
                        expanded,
                        w = gutter_width
                    );
                }
            }
        } else {
            let _ = writeln!(
                out,
                "{}{:>w$} |{} {}",
                palette.gutter,
                line_num,
                palette.reset,
                expanded,
                w = gutter_width
            );
        }

        // Render any multi-line start markers originating on this line.
        for ml in multiline_labels
            .iter()
            .filter(|ml| ml.start_line == line_idx)
        {
            let ml_color = palette.label_color(ml.style);
            let marker = label_marker_char(ml.style);
            let _ = writeln!(
                out,
                "{}{} |{} {}{}{}{}",
                pad,
                palette.gutter,
                palette.reset,
                ml_color,
                "_".repeat(ml.start_col + 1),
                marker,
                palette.reset
            );
        }

        // Render any single-line labels on this line.
        if let Some(inlines) = inline_by_line.get(&line_idx) {
            let margin_prefix = if has_multiline {
                match active_bar_style {
                    Some(style) => format!("{}|{} ", palette.label_color(style), palette.reset),
                    None => "  ".to_string(),
                }
            } else {
                String::new()
            };
            render_inline_labels(out, &pad, &margin_prefix, inlines, palette);
        }

        // Render any multi-line end markers terminating on this line.
        for ml in multiline_labels.iter().filter(|ml| ml.end_line == line_idx) {
            let ml_color = palette.label_color(ml.style);
            let marker = label_marker_char(ml.style);
            let underline_len = ml.end_col;
            let _ = write!(
                out,
                "{}{} |{} {}|{}{}{}",
                pad,
                palette.gutter,
                palette.reset,
                ml_color,
                "_".repeat(underline_len),
                marker,
                palette.reset
            );
            if let Some(msg) = ml.message {
                let _ = write!(out, " {}{}{}", ml_color, msg, palette.reset);
            }
            out.push('\n');
        }
    }
}

fn active_multiline_spanning_gap<'a>(
    labels: &'a [MultilineLabel<'a>],
    prev_line: usize,
    next_line: usize,
) -> Option<&'a MultilineLabel<'a>> {
    labels
        .iter()
        .find(|ml| ml.start_line <= prev_line && ml.end_line >= next_line)
}

fn render_inline_labels(
    out: &mut String,
    pad: &str,
    margin_prefix: &str,
    labels: &[InlineLabel<'_>],
    palette: &Palette,
) {
    let mut sorted: Vec<&InlineLabel<'_>> = labels.iter().collect();
    sorted.sort_by_key(|l| {
        (
            l.start_col,
            l.end_col,
            match l.style {
                LabelStyle::Primary => 0u8,
                LabelStyle::Secondary => 1u8,
            },
        )
    });

    if can_merge_inline_labels(&sorted) {
        let _ = write!(
            out,
            "{} {}|{} {}",
            pad, palette.gutter, palette.reset, margin_prefix
        );
        let mut cursor = 0usize;
        for (idx, label) in sorted.iter().enumerate() {
            if label.start_col > cursor {
                out.push_str(&" ".repeat(label.start_col - cursor));
            }
            let width = label.end_col.saturating_sub(label.start_col).max(1);
            let color = palette.label_color(label.style);
            let marker = label_marker_char(label.style);
            out.push_str(color);
            for _ in 0..width {
                out.push(marker);
            }
            if idx + 1 == sorted.len() {
                if let Some(msg) = label.message {
                    out.push(' ');
                    out.push_str(msg);
                }
            }
            out.push_str(palette.reset);
            cursor = label.start_col + width;
        }
        out.push('\n');
        return;
    }

    // Fall back to one annotation line per label when spans overlap or carry multiple messages.
    for label in sorted {
        let width = label.end_col.saturating_sub(label.start_col).max(1);
        let color = palette.label_color(label.style);
        let marker = label_marker_char(label.style);

        let _ = write!(
            out,
            "{} {}|{} {}{}{}",
            pad,
            palette.gutter,
            palette.reset,
            margin_prefix,
            " ".repeat(label.start_col),
            color
        );
        for _ in 0..width {
            out.push(marker);
        }
        if let Some(msg) = label.message {
            out.push(' ');
            out.push_str(msg);
        }
        out.push_str(palette.reset);
        out.push('\n');
    }
}

fn can_merge_inline_labels(sorted: &[&InlineLabel<'_>]) -> bool {
    if sorted.len() <= 1 {
        return true;
    }

    for (idx, pair) in sorted.windows(2).enumerate() {
        let left = pair[0];
        let right = pair[1];
        // Require at least one column gap so adjacent underlines remain visually distinct.
        if left.end_col >= right.start_col {
            return false;
        }
        // Only the rightmost label can print an inline message on a shared line.
        if left.message.is_some() && idx + 1 < sorted.len() {
            return false;
        }
    }
    true
}

#[inline]
const fn label_marker_char(style: LabelStyle) -> char {
    match style {
        LabelStyle::Primary => '^',
        LabelStyle::Secondary => '-',
    }
}

#[inline]
fn line_visual_col(
    file: &SourceFile,
    line_idx: usize,
    byte_offset: usize,
    tab_width: usize,
) -> usize {
    let Some((line_start, line_end)) = file.line_byte_range(line_idx) else {
        return 0;
    };
    let line = &file.source()[line_start..line_end];
    let byte_in_line = byte_offset.saturating_sub(line_start).min(line.len());
    visual_column(line, byte_in_line, tab_width)
}

/// Expands tab characters in `line` into spaces according to `tab_width` and visual character widths.
pub(crate) fn expand_line_for_display(line: &str, tab_width: usize) -> String {
    let tab_w = tab_width.max(1);
    let mut out = String::with_capacity(line.len());
    let mut col = 0usize;

    for ch in line.chars() {
        if ch == '\t' {
            let spaces = tab_w - (col % tab_w);
            for _ in 0..spaces {
                out.push(' ');
            }
            col += spaces;
        } else {
            out.push(ch);
            col += char_display_width(ch);
        }
    }

    out
}

/// Computes the 0-based terminal visual column at `byte_in_line` within `line`.
pub(crate) fn visual_column(line: &str, byte_in_line: usize, tab_width: usize) -> usize {
    let tab_w = tab_width.max(1);
    let mut pos = byte_in_line.min(line.len());
    while pos > 0 && !line.is_char_boundary(pos) {
        pos -= 1;
    }

    let mut col = 0usize;
    for ch in line[..pos].chars() {
        if ch == '\t' {
            let spaces = tab_w - (col % tab_w);
            col += spaces;
        } else {
            col += char_display_width(ch);
        }
    }
    col
}

/// Approximate terminal display width (`0`, `1`, or `2`) for a Unicode scalar value without
/// external dependencies.
#[inline]
pub(crate) fn char_display_width(ch: char) -> usize {
    if ch.is_control() || is_zero_width_char(ch) {
        return 0;
    }
    if is_wide_east_asian_char(ch) {
        return 2;
    }
    1
}

#[inline]
fn is_zero_width_char(ch: char) -> bool {
    let cp = ch as u32;
    matches!(
        cp,
        0x0300..=0x036F
            | 0x1AB0..=0x1AFF
            | 0x1DC0..=0x1DFF
            | 0x200B..=0x200D
            | 0x20D0..=0x20FF
            | 0xFE00..=0xFE0F
            | 0xFE20..=0xFE2F
            | 0xFEFF
    )
}

#[inline]
fn is_wide_east_asian_char(ch: char) -> bool {
    let cp = ch as u32;
    matches!(
        cp,
        0x1100..=0x115F
            | 0x2329..=0x232A
            | 0x2E80..=0x303E
            | 0x3040..=0x33FF
            | 0x3400..=0x4DBF
            | 0x4E00..=0xA4CF
            | 0xA960..=0xA97F
            | 0xAC00..=0xD7A3
            | 0xF900..=0xFAFF
            | 0xFE10..=0xFE19
            | 0xFE30..=0xFE6F
            | 0xFF01..=0xFF60
            | 0xFFE0..=0xFFE6
            | 0x1F300..=0x1FAFF
            | 0x20000..=0x2FFFD
            | 0x30000..=0x3FFFD
    )
}

#[inline]
fn digit_count(mut n: usize) -> usize {
    if n == 0 {
        return 1;
    }
    let mut count = 0;
    while n > 0 {
        n /= 10;
        count += 1;
    }
    count
}

struct Palette {
    severity: &'static str,
    primary: &'static str,
    secondary: &'static str,
    gutter: &'static str,
    bold: &'static str,
    reset: &'static str,
}

impl Palette {
    fn for_config(config: &RenderConfig, severity: Severity) -> Self {
        match config.color {
            ColorMode::Never => Self {
                severity: "",
                primary: "",
                secondary: "",
                gutter: "",
                bold: "",
                reset: "",
            },
            ColorMode::Always => {
                let sev = match severity {
                    Severity::Error => "\x1b[1;31m",
                    Severity::Warning => "\x1b[1;33m",
                    Severity::Info => "\x1b[1;36m",
                    Severity::Hint => "\x1b[1;32m",
                };
                Self {
                    severity: sev,
                    primary: sev,
                    secondary: "\x1b[1;34m",
                    gutter: "\x1b[1;34m",
                    bold: "\x1b[1m",
                    reset: "\x1b[0m",
                }
            }
        }
    }

    #[inline]
    fn label_color(&self, style: LabelStyle) -> &'static str {
        match style {
            LabelStyle::Primary => self.primary,
            LabelStyle::Secondary => self.secondary,
        }
    }
}
