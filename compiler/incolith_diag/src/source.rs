// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Source file registry and byte-offset to line/column coordinate mapping.

use incolith_ast::Span;

/// Unique identifier for a source file registered in a [`SourceMap`].
///
/// `FileId::DUMMY` represents an unassigned or synthetic file location.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FileId(pub u32);

impl FileId {
    /// Sentinel identifier for unattached or synthetic diagnostics.
    pub const DUMMY: Self = Self(u32::MAX);

    /// Creates a [`FileId`] from a raw `u32` index.
    #[inline]
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    /// Returns the underlying `u32` value.
    #[inline]
    pub const fn as_u32(self) -> u32 {
        self.0
    }

    /// Returns the underlying index as `usize`.
    #[inline]
    pub const fn as_usize(self) -> usize {
        self.0 as usize
    }

    /// Returns `true` if this is the sentinel [`FileId::DUMMY`].
    #[inline]
    pub const fn is_dummy(self) -> bool {
        self.0 == Self::DUMMY.0
    }
}

impl Default for FileId {
    #[inline]
    fn default() -> Self {
        Self::DUMMY
    }
}

/// 1-based line and character-column position for human-readable diagnostics.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LineCol {
    /// 1-based line number.
    pub line: usize,
    /// 1-based Unicode scalar (character) column number within the line.
    pub col: usize,
}

impl LineCol {
    /// Creates a new 1-based [`LineCol`].
    #[inline]
    pub const fn new(line: usize, col: usize) -> Self {
        Self { line, col }
    }
}

/// 1-based start and end line/column span.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct LineColSpan {
    pub start: LineCol,
    pub end: LineCol,
}

impl LineColSpan {
    /// Creates a new [`LineColSpan`].
    #[inline]
    pub const fn new(start: LineCol, end: LineCol) -> Self {
        Self { start, end }
    }
}

/// 0-based LSP-compatible position using UTF-16 code units for the character offset.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Utf16Position {
    /// 0-based line index.
    pub line: u32,
    /// 0-based column offset measured in UTF-16 code units.
    pub character: u32,
}

impl Utf16Position {
    /// Creates a new 0-based [`Utf16Position`].
    #[inline]
    pub const fn new(line: u32, character: u32) -> Self {
        Self { line, character }
    }
}

/// 0-based LSP-compatible range in UTF-16 coordinates.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Utf16Range {
    pub start: Utf16Position,
    pub end: Utf16Position,
}

impl Utf16Range {
    /// Creates a new [`Utf16Range`].
    #[inline]
    pub const fn new(start: Utf16Position, end: Utf16Position) -> Self {
        Self { start, end }
    }
}

/// A single source file stored in a [`SourceMap`] with a precomputed line-start index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceFile {
    id: FileId,
    name: String,
    source: String,
    /// Byte offset of the first byte of each line (always starts with `0`).
    line_starts: Vec<usize>,
}

impl SourceFile {
    /// Creates a [`SourceFile`] and computes line-start offsets according to Incolith's
    /// line-terminator rules (`\r\n`, `\r`, `\n`, `\u{2028}`, `\u{2029}`).
    pub fn new(id: FileId, name: impl Into<String>, source: impl Into<String>) -> Self {
        let name = name.into();
        let source = source.into();
        let line_starts = compute_line_starts(&source);
        Self {
            id,
            name,
            source,
            line_starts,
        }
    }

    /// Returns the file's identifier.
    #[inline]
    pub const fn id(&self) -> FileId {
        self.id
    }

    /// Returns the display name or path of the file.
    #[inline]
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the full source text.
    #[inline]
    pub fn source(&self) -> &str {
        &self.source
    }

    /// Returns the number of lines in the file (at least `1`).
    #[inline]
    pub fn line_count(&self) -> usize {
        self.line_starts.len()
    }

    /// Clamps `offset` to `[0, source.len()]` and backs up to a valid UTF-8 char boundary.
    #[inline]
    pub fn clamp_to_char_boundary(&self, offset: usize) -> usize {
        let mut pos = offset.min(self.source.len());
        while pos > 0 && !self.source.is_char_boundary(pos) {
            pos -= 1;
        }
        pos
    }

    /// Returns the 0-based line index containing `byte_offset` in `O(log N)` time.
    #[inline]
    pub fn line_index(&self, byte_offset: usize) -> usize {
        let clamped = self.clamp_to_char_boundary(byte_offset);
        self.line_starts
            .partition_point(|&start| start <= clamped)
            .saturating_sub(1)
    }

    /// Returns the byte range `(start, end)` of `line_index` (0-based), excluding any trailing
    /// line terminator (`\r\n`, `\r`, `\n`, `\u{2028}`, `\u{2029}`).
    pub fn line_byte_range(&self, line_index: usize) -> Option<(usize, usize)> {
        let start = *self.line_starts.get(line_index)?;
        let raw_end = self
            .line_starts
            .get(line_index + 1)
            .copied()
            .unwrap_or(self.source.len());
        let slice = &self.source[start..raw_end];
        let trimmed_len = strip_trailing_line_terminator(slice).len();
        Some((start, start + trimmed_len))
    }

    /// Returns the text of `line_index` (0-based) without its trailing line terminator.
    #[inline]
    pub fn line_text(&self, line_index: usize) -> Option<&str> {
        let (start, end) = self.line_byte_range(line_index)?;
        Some(&self.source[start..end])
    }

    /// Converts a byte offset to a 1-based [`LineCol`] (line and character column).
    pub fn line_col(&self, byte_offset: usize) -> LineCol {
        let clamped = self.clamp_to_char_boundary(byte_offset);
        let line_idx = self.line_index(clamped);
        let (line_start, line_end) = self
            .line_byte_range(line_idx)
            .unwrap_or((0, self.source.len()));
        let bounded = clamped.min(line_end);
        let col = self.source[line_start..bounded].chars().count() + 1;
        LineCol::new(line_idx + 1, col)
    }

    /// Converts a byte [`Span`] to a 1-based [`LineColSpan`].
    pub fn span_to_line_col(&self, span: Span) -> LineColSpan {
        let start = self.line_col(span.start);
        let end = self.line_col(span.end.max(span.start));
        LineColSpan::new(start, end)
    }

    /// Converts a byte offset to a 0-based LSP [`Utf16Position`].
    pub fn utf16_position(&self, byte_offset: usize) -> Utf16Position {
        let clamped = self.clamp_to_char_boundary(byte_offset);
        let line_idx = self.line_index(clamped);
        let (line_start, line_end) = self
            .line_byte_range(line_idx)
            .unwrap_or((0, self.source.len()));
        let bounded = clamped.min(line_end);
        let utf16_col: usize = self.source[line_start..bounded]
            .chars()
            .map(char::len_utf16)
            .sum();
        Utf16Position::new(line_idx as u32, utf16_col as u32)
    }

    /// Converts a byte [`Span`] to a 0-based LSP [`Utf16Range`].
    pub fn span_to_utf16_range(&self, span: Span) -> Utf16Range {
        let start = self.utf16_position(span.start);
        let end = self.utf16_position(span.end.max(span.start));
        Utf16Range::new(start, end)
    }

    /// Safely returns the source substring covered by `span`, clamping invalid or out-of-bounds
    /// offsets to UTF-8 boundaries.
    pub fn slice(&self, span: Span) -> &str {
        let start = self.clamp_to_char_boundary(span.start);
        let end = self.clamp_to_char_boundary(span.end.max(span.start));
        &self.source[start..end]
    }
}

/// Computes the byte offset where each line starts, matching `incolith_lexer` line terminators:
/// `\r\n`, `\n`, `\r`, `\u{2028}`, and `\u{2029}`.
fn compute_line_starts(source: &str) -> Vec<usize> {
    let mut starts = vec![0];
    let bytes = source.as_bytes();
    let mut idx = 0;

    while idx < bytes.len() {
        match bytes[idx] {
            b'\r' => {
                if bytes.get(idx + 1) == Some(&b'\n') {
                    idx += 2;
                } else {
                    idx += 1;
                }
                starts.push(idx);
            }
            b'\n' => {
                idx += 1;
                starts.push(idx);
            }
            // UTF-8 encoding of U+2028 (LS) is [0xE2, 0x80, 0xA8]
            // UTF-8 encoding of U+2029 (PS) is [0xE2, 0x80, 0xA9]
            0xE2 if bytes.get(idx + 1) == Some(&0x80)
                && matches!(bytes.get(idx + 2), Some(0xA8 | 0xA9)) =>
            {
                idx += 3;
                starts.push(idx);
            }
            _ => {
                idx += 1;
            }
        }
    }

    starts
}

/// Strips a single trailing Incolith line terminator from a raw line slice.
fn strip_trailing_line_terminator(line: &str) -> &str {
    if let Some(stripped) = line.strip_suffix("\r\n") {
        stripped
    } else if let Some(stripped) = line.strip_suffix('\n') {
        stripped
    } else if let Some(stripped) = line.strip_suffix('\r') {
        stripped
    } else if let Some(stripped) = line.strip_suffix('\u{2028}') {
        stripped
    } else if let Some(stripped) = line.strip_suffix('\u{2029}') {
        stripped
    } else {
        line
    }
}

/// Collection of [`SourceFile`] instances indexed by [`FileId`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SourceMap {
    files: Vec<SourceFile>,
}

impl SourceMap {
    /// Creates an empty [`SourceMap`].
    #[inline]
    pub fn new() -> Self {
        Self { files: Vec::new() }
    }

    /// Registers a new source file and returns its assigned [`FileId`].
    pub fn add_file(&mut self, name: impl Into<String>, source: impl Into<String>) -> FileId {
        assert!(
            self.files.len() < u32::MAX as usize,
            "SourceMap FileId space exhausted"
        );
        let id = FileId::new(self.files.len() as u32);
        self.files.push(SourceFile::new(id, name, source));
        id
    }

    /// Looks up a [`SourceFile`] by [`FileId`], returning `None` for [`FileId::DUMMY`] or unknown IDs.
    #[inline]
    pub fn get(&self, id: FileId) -> Option<&SourceFile> {
        if id.is_dummy() {
            return None;
        }
        self.files.get(id.as_usize())
    }

    /// Returns the number of registered files.
    #[inline]
    pub fn len(&self) -> usize {
        self.files.len()
    }

    /// Returns `true` if no files are registered.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    /// Returns all registered source files in registration order.
    #[inline]
    pub fn files(&self) -> &[SourceFile] {
        &self.files
    }

    /// Converts a byte offset in `file_id` to a 1-based [`LineCol`].
    #[inline]
    pub fn line_col(&self, file_id: FileId, byte_offset: usize) -> Option<LineCol> {
        self.get(file_id).map(|f| f.line_col(byte_offset))
    }

    /// Converts a byte [`Span`] in `file_id` to a 1-based [`LineColSpan`].
    #[inline]
    pub fn span_to_line_col(&self, file_id: FileId, span: Span) -> Option<LineColSpan> {
        self.get(file_id).map(|f| f.span_to_line_col(span))
    }

    /// Converts a byte offset in `file_id` to a 0-based LSP [`Utf16Position`].
    #[inline]
    pub fn utf16_position(&self, file_id: FileId, byte_offset: usize) -> Option<Utf16Position> {
        self.get(file_id).map(|f| f.utf16_position(byte_offset))
    }

    /// Converts a byte [`Span`] in `file_id` to a 0-based LSP [`Utf16Range`].
    #[inline]
    pub fn utf16_range(&self, file_id: FileId, span: Span) -> Option<Utf16Range> {
        self.get(file_id).map(|f| f.span_to_utf16_range(span))
    }
}
