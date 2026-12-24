// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

use incolith_ast::Span;
use incolith_diag::{
    render_diagnostics, resolve_diagnostic, resolve_diagnostics, ColorMode, Diagnostic,
    DiagnosticBag, FileId, LineCol, LineColSpan, RenderConfig, Severity, SourceMap, Utf16Position,
    Utf16Range,
};
use incolith_lexer::{LexError, Lexer, TokenKind, LEX_ERROR_CODE};
use incolith_parse::{parse, ParseError, ParseErrorKind};

#[test]
fn test_lexer_error_bridge_and_render() {
    let cases = [
        ("let x = @;", "Invalid token"),
        ("let s = \"unterminated\n", "Unterminated string literal"),
        (
            "let c = \"\u{202E}evil\";",
            "Unicode bidirectional control character",
        ),
    ];

    for (idx, (src, expected_fragment)) in cases.iter().enumerate() {
        let mut sources = SourceMap::new();
        let file_id = sources.add_file(format!("lex_{}.inh", idx), *src);
        let mut lexer = Lexer::new(src);

        let mut err: Option<LexError> = None;
        loop {
            match lexer.next_token_diag() {
                Ok(tok) if tok.kind == TokenKind::Eof => break,
                Ok(_) => {}
                Err(e) => {
                    err = Some(e);
                    break;
                }
            }
        }

        let lex_err = err.expect("expected a lexical error");
        assert_eq!(lex_err.code(), LEX_ERROR_CODE);
        assert!(
            lex_err.message.contains(expected_fragment),
            "expected `{}` in `{}`",
            expected_fragment,
            lex_err.message
        );

        let diag = lex_err.to_diagnostic(file_id);
        assert_eq!(diag.severity, Severity::Error);
        assert_eq!(diag.code, Some("E0001"));

        let rendered = diag.render(&sources);
        assert!(rendered.contains("error[E0001]: Lexical error:"));
        assert!(rendered.contains(&format!(" --> lex_{}.inh:", idx)));

        let resolved = resolve_diagnostic(&diag, &sources);
        assert_eq!(resolved.lsp_severity, 1);
        assert_eq!(resolved.labels.len(), 1);
        assert!(resolved.labels[0].line_col.is_some());
        assert!(resolved.labels[0].utf16_range.is_some());

        // From<LexError> should also work using FileId::DUMMY without panicking.
        let dummy_diag: Diagnostic = lex_err.into();
        assert_eq!(dummy_diag.labels[0].file_id, FileId::DUMMY);
        assert!(dummy_diag.render(&sources).contains("<unknown>:bytes"));
    }
}

#[test]
fn test_parser_error_codes_and_hint_bridge() {
    // 1. UnexpectedToken (E0101)
    let out_unexpected = parse("let = 1;");
    assert!(out_unexpected.has_errors());
    assert!(out_unexpected
        .errors
        .iter()
        .any(
            |e| matches!(e.kind(), ParseErrorKind::UnexpectedToken { .. }) && e.code() == "E0101"
        ));

    // 2. UnexpectedEof (E0102)
    let out_eof = parse("function foo(x: int");
    assert!(out_eof
        .errors
        .iter()
        .any(|e| matches!(e.kind(), ParseErrorKind::UnexpectedEof { .. }) && e.code() == "E0102"));

    // 3. ExpectedEos (E0103) preserves its hint
    let mut sources = SourceMap::new();
    let src_eos = "let a = 1 let b = 2;";
    let fid_eos = sources.add_file("eos.inh", src_eos);
    let out_eos = parse(src_eos);
    let diags_eos = out_eos.to_diagnostics(fid_eos);
    let eos_diag = diags_eos
        .iter()
        .find(|d| d.code == Some("E0103"))
        .expect("expected E0103 diagnostic");
    assert!(
        !eos_diag.hints.is_empty(),
        "ExpectedEos should carry a hint"
    );
    let rendered_eos = eos_diag.render(&sources);
    assert!(rendered_eos.contains("error[E0103]:"));
    assert!(rendered_eos.contains("= hint:"));

    // 4. MissingInitializer (E0106)
    let out_const = parse("const x: int;");
    assert!(out_const
        .errors
        .iter()
        .any(|e| matches!(e.kind(), ParseErrorKind::MissingInitializer) && e.code() == "E0106"));

    // 5. InvalidAssignmentTarget (E0105)
    let out_assign = parse("1 = 2;");
    assert!(out_assign
        .errors
        .iter()
        .any(
            |e| matches!(e.kind(), ParseErrorKind::InvalidAssignmentTarget) && e.code() == "E0105"
        ));

    // 6. LexerError inside Parser (E0001)
    let out_lex = parse("let x = @;");
    assert!(out_lex
        .errors
        .iter()
        .any(|e| matches!(e.kind(), ParseErrorKind::LexerError(_)) && e.code() == "E0001"));

    // Verify From<&ParseError> with FileId::DUMMY
    let first_err: &ParseError = &out_const.errors[0];
    let dummy_diag: Diagnostic = first_err.into();
    assert_eq!(dummy_diag.labels[0].file_id, FileId::DUMMY);
}

#[test]
fn test_parse_output_bag_sort_dedup_and_render() {
    let mut sources = SourceMap::new();
    let src_b = "const b: int;\n";
    let src_a = "let x = @;\nlet a = 1 let b = 2;\n";
    let fid_a = sources.add_file("a.inh", src_a);
    let fid_b = sources.add_file("b.inh", src_b);

    let out_b = parse(src_b);
    let out_a = parse(src_a);

    let mut bag = DiagnosticBag::new();
    // Push file B first, then file A twice to verify sort_by_location and dedup.
    out_b.push_diagnostics_into(fid_b, &mut bag);
    out_a.push_diagnostics_into(fid_a, &mut bag);
    out_a.push_diagnostics_into(fid_a, &mut bag);

    bag.dedup();
    bag.sort_by_location();

    assert!(bag.has_errors());
    let diags = bag.as_slice();
    assert!(diags.len() >= 3);
    // FileId(0) (`fid_a`) diagnostics must appear before FileId(1) (`fid_b`).
    assert_eq!(diags.first().unwrap().labels[0].file_id, fid_a);
    assert_eq!(diags.last().unwrap().labels[0].file_id, fid_b);

    let rendered = render_diagnostics(
        diags,
        &sources,
        &RenderConfig::new().with_color(ColorMode::Never),
    );
    assert!(rendered.contains("--> a.inh:1:9"));
    assert!(rendered.contains("--> b.inh:"));

    let resolved = resolve_diagnostics(diags, &sources);
    assert_eq!(resolved.len(), diags.len());
}

#[test]
fn test_multibyte_japanese_source_alignment_and_utf16_coords() {
    let mut sources = SourceMap::new();
    // Comment + Japanese string literal + syntax error on the same line
    let src = "// 日本語コメント 🦀\nlet msg = \"こんにちは\" let next = 1;\n";
    let fid = sources.add_file("japanese.inh", src);
    let out = parse(src);
    let diags = out.to_diagnostics(fid);

    let eos_diag = diags
        .iter()
        .find(|d| d.code == Some("E0103"))
        .expect("expected E0103 after missing statement separator");

    let resolved = resolve_diagnostic(eos_diag, &sources);
    let lbl = &resolved.labels[0];
    let range = lbl.utf16_range.expect("utf16 range should resolve");
    // Line 2 (0-based line 1), `let` starts at UTF-16 offset 18 (`let msg = "こんにちは" `)
    assert_eq!(range.start, Utf16Position::new(1, 18));

    let rendered = eos_diag.render(&sources);
    // Visual width: `let msg = "` (11) + `こんにちは` (10) + `" ` (2) = 23 cols before `^^^`
    assert!(rendered.contains("2 | let msg = \"こんにちは\" let next = 1;\n"));
    assert!(rendered.contains("  |                        ^^^"));
}

#[test]
fn test_severity_lsp_codes_and_order() {
    assert_eq!(Severity::Error.lsp_severity_code(), 1);
    assert_eq!(Severity::Warning.lsp_severity_code(), 2);
    assert_eq!(Severity::Info.lsp_severity_code(), 3);
    assert_eq!(Severity::Hint.lsp_severity_code(), 4);

    assert!(Severity::Error < Severity::Warning);
    assert!(Severity::Warning < Severity::Info);
    assert!(Severity::Info < Severity::Hint);
}

#[test]
fn test_diagnostic_builder() {
    let fid = FileId::new(0);
    let diag = Diagnostic::error("type mismatch")
        .with_code("E3001")
        .with_primary_label(fid, Span::new(10, 15), "expected int")
        .with_secondary_label(fid, Span::new(0, 5), "defined here")
        .with_note("implicit conversion is disabled")
        .with_hint("cast explicitly with `as int`");

    assert!(diag.is_error());
    assert!(!diag.is_warning());
    assert_eq!(diag.code, Some("E3001"));
    assert_eq!(diag.labels.len(), 2);
    assert_eq!(diag.primary_label().unwrap().span, Span::new(10, 15));
    assert_eq!(diag.notes, vec!["implicit conversion is disabled"]);
    assert_eq!(diag.hints, vec!["cast explicitly with `as int`"]);
}

#[test]
fn test_bag_max_errors_does_not_suppress_warnings() {
    let mut bag = DiagnosticBag::with_max_errors(2);
    assert!(bag.push(Diagnostic::error("err 1")));
    assert!(bag.push(Diagnostic::warning("warn 1")));
    assert!(bag.push(Diagnostic::error("err 2")));
    assert!(!bag.push(Diagnostic::error("err 3")));
    assert!(bag.push(Diagnostic::info("info 1")));

    assert!(bag.has_errors());
    assert!(bag.is_truncated());
    assert_eq!(bag.error_count(), 2);
    assert_eq!(bag.warning_count(), 1);
    assert_eq!(bag.suppressed_error_count(), 1);
    assert_eq!(bag.len(), 4);
}

#[test]
fn test_bag_sort_and_dedup() {
    let f0 = FileId::new(0);
    let f1 = FileId::new(1);
    let mut bag = DiagnosticBag::new();

    let d_f1 = Diagnostic::error("later file").with_primary_span(f1, Span::new(0, 2));
    let d_f0_late = Diagnostic::error("second in f0").with_primary_span(f0, Span::new(10, 12));
    let d_f0_early = Diagnostic::warning("first in f0").with_primary_span(f0, Span::new(2, 4));
    let d_unassigned = Diagnostic::info("global info");

    bag.push(d_f1.clone());
    bag.push(d_f0_late.clone());
    bag.push(d_f0_early.clone());
    bag.push(d_f0_early.clone());
    bag.push(d_unassigned.clone());

    bag.dedup();
    assert_eq!(bag.len(), 4);
    assert_eq!(bag.error_count(), 2);
    assert_eq!(bag.warning_count(), 1);

    bag.sort_by_location();
    assert_eq!(bag.as_slice()[0], d_f0_early);
    assert_eq!(bag.as_slice()[1], d_f0_late);
    assert_eq!(bag.as_slice()[2], d_f1);
    assert_eq!(bag.as_slice()[3], d_unassigned);
}

#[test]
fn test_empty_source() {
    let mut map = SourceMap::new();
    let fid = map.add_file("empty.inh", "");
    let file = map.get(fid).expect("file should exist");

    assert_eq!(file.line_count(), 1);
    assert_eq!(file.line_text(0), Some(""));
    assert_eq!(file.line_col(0), LineCol::new(1, 1));
    assert_eq!(file.line_col(10), LineCol::new(1, 1));
    assert_eq!(file.utf16_position(0), Utf16Position::new(0, 0));
}

#[test]
fn test_all_five_line_terminators() {
    // \n, \r\n, \r, U+2028 (LS), U+2029 (PS)
    let src = "line1\nline2\r\nline3\rline4\u{2028}line5\u{2029}line6";
    let mut map = SourceMap::new();
    let fid = map.add_file("lines.inh", src);
    let file = map.get(fid).expect("file should exist");

    assert_eq!(file.line_count(), 6);
    assert_eq!(file.line_text(0), Some("line1"));
    assert_eq!(file.line_text(1), Some("line2"));
    assert_eq!(file.line_text(2), Some("line3"));
    assert_eq!(file.line_text(3), Some("line4"));
    assert_eq!(file.line_text(4), Some("line5"));
    assert_eq!(file.line_text(5), Some("line6"));

    let line6_start = src.find("line6").unwrap();
    assert_eq!(file.line_col(line6_start), LineCol::new(6, 1));
    assert_eq!(file.utf16_position(line6_start), Utf16Position::new(5, 0));

    // Offset right between \r and \n should still resolve cleanly to line 2 end.
    let crlf_mid = src.find("\r\n").unwrap() + 1;
    assert_eq!(file.line_col(crlf_mid), LineCol::new(2, 6));
}

#[test]
fn test_multibyte_and_surrogate_pair_columns() {
    // "あ" is 3 bytes / 1 char / 1 UTF-16 code unit.
    // "🦀" (U+1F980) is 4 bytes / 1 char / 2 UTF-16 code units.
    let src = "let a = \"あ🦀x\"";
    let mut map = SourceMap::new();
    let fid = map.add_file("unicode.inh", src);
    let file = map.get(fid).expect("file should exist");

    let crab_offset = src.find('🦀').unwrap();
    let x_offset = src.find('x').unwrap();

    assert_eq!(file.line_col(crab_offset), LineCol::new(1, 11));
    assert_eq!(file.utf16_position(crab_offset), Utf16Position::new(0, 10));

    assert_eq!(file.line_col(x_offset), LineCol::new(1, 12));
    assert_eq!(file.utf16_position(x_offset), Utf16Position::new(0, 12));

    // Mid-character byte offset must clamp safely without panicking.
    assert_eq!(file.line_col(crab_offset + 2), LineCol::new(1, 11));
    assert_eq!(
        file.utf16_position(crab_offset + 2),
        Utf16Position::new(0, 10)
    );
}

#[test]
fn test_out_of_bounds_and_dummy_file_id() {
    let mut map = SourceMap::new();
    let fid = map.add_file("test.inh", "let x = 1");

    assert!(map.get(FileId::DUMMY).is_none());
    assert!(FileId::DUMMY.is_dummy());
    assert_eq!(map.line_col(FileId::DUMMY, 0), None);
    assert_eq!(map.line_col(fid, 999), Some(LineCol::new(1, 10)));

    let span = Span::new(4, 5);
    assert_eq!(
        map.span_to_line_col(fid, span),
        Some(LineColSpan::new(LineCol::new(1, 5), LineCol::new(1, 6)))
    );
    assert_eq!(
        map.utf16_range(fid, span),
        Some(Utf16Range::new(
            Utf16Position::new(0, 4),
            Utf16Position::new(0, 5)
        ))
    );
}

#[test]
fn test_single_line_render_plain() {
    let mut sources = SourceMap::new();
    let src = "let x: int = \"hello\";\n";
    let fid = sources.add_file("main.inh", src);
    let span = Span::new(13, 20);

    let diag = Diagnostic::error("mismatched types")
        .with_code("E3001")
        .with_primary_label(fid, span, "expected `int`, found `string`")
        .with_hint("parse the string or change the annotation to `string`");

    let rendered = diag.render(&sources);
    let expected = concat!(
        "error[E3001]: mismatched types\n",
        " --> main.inh:1:14\n",
        "  |\n",
        "1 | let x: int = \"hello\";\n",
        "  |              ^^^^^^^ expected `int`, found `string`\n",
        "  = hint: parse the string or change the annotation to `string`\n",
    );
    assert_eq!(rendered, expected);
}

#[test]
fn test_same_line_multiple_labels() {
    let mut sources = SourceMap::new();
    let src = "let sum = a + b;\n";
    let fid = sources.add_file("calc.inh", src);

    let a_pos = src.find('a').unwrap();
    let b_pos = src.find('b').unwrap();

    let diag = Diagnostic::error("cannot add `string` and `int`")
        .with_code("E3010")
        .with_secondary_span(fid, Span::new(a_pos, a_pos + 1))
        .with_primary_label(fid, Span::new(b_pos, b_pos + 1), "incompatible operand");

    let rendered = diag.render(&sources);
    let expected = concat!(
        "error[E3010]: cannot add `string` and `int`\n",
        " --> calc.inh:1:15\n",
        "  |\n",
        "1 | let sum = a + b;\n",
        "  |           -   ^ incompatible operand\n",
    );
    assert_eq!(rendered, expected);
}

#[test]
fn test_overlapping_labels_split_lines() {
    let mut sources = SourceMap::new();
    let src = "let value = foo(bar);\n";
    let fid = sources.add_file("call.inh", src);

    let foo_start = src.find("foo").unwrap();
    let bar_start = src.find("bar").unwrap();

    let diag = Diagnostic::error("invalid argument")
        .with_primary_label(fid, Span::new(bar_start, bar_start + 3), "invalid arg")
        .with_secondary_label(fid, Span::new(foo_start, bar_start + 4), "in this call");

    let rendered = diag.render(&sources);
    assert!(rendered.contains("    -------- in this call\n"));
    assert!(rendered.contains("        ^^^ invalid arg\n"));
}

#[test]
fn test_disjoint_lines_gap_ellipsis() {
    let mut sources = SourceMap::new();
    let src = "let x = 1;\nlet y = 2;\nlet z = 3;\nlet x = 4;\n";
    let fid = sources.add_file("dup.inh", src);

    let first_x = src.find('x').unwrap();
    let second_x = src.rfind('x').unwrap();

    let diag = Diagnostic::error("duplicate definition of `x`")
        .with_code("E1001")
        .with_secondary_label(fid, Span::new(first_x, first_x + 1), "first defined here")
        .with_primary_label(fid, Span::new(second_x, second_x + 1), "redefined here");

    let rendered = diag.render(&sources);
    let expected = concat!(
        "error[E1001]: duplicate definition of `x`\n",
        " --> dup.inh:4:5\n",
        "  |\n",
        "1 | let x = 1;\n",
        "  |     - first defined here\n",
        "...\n",
        "4 | let x = 4;\n",
        "  |     ^ redefined here\n",
    );
    assert_eq!(rendered, expected);
}

#[test]
fn test_multiline_span_and_long_elision() {
    let mut sources = SourceMap::new();
    let src = "function f() {\n    let a = 1;\n    let b = 2;\n    let c = 3;\n    let d = 4;\n    let e = 5;\n    let g = 6;\n    return a;\n}\n";
    let fid = sources.add_file("ml.inh", src);

    let start = src.find("function").unwrap();
    let end = src.rfind('}').unwrap() + 1;

    let diag = Diagnostic::error("missing return on all paths").with_primary_label(
        fid,
        Span::new(start, end),
        "function ends here",
    );

    let rendered = diag.render(&sources);
    assert!(rendered.contains("1 |   function f() {\n"));
    assert!(rendered.contains("2 | |     let a = 1;\n"));
    assert!(rendered.contains("... |\n"));
    assert!(rendered.contains("8 | |     return a;\n"));
    assert!(rendered.contains("9 | | }\n"));
    assert!(rendered.contains("  | |_^ function ends here\n"));
}

#[test]
fn test_cross_file_labels() {
    let mut sources = SourceMap::new();
    let f_def = sources.add_file("defs.inh", "struct Point { x: int }\n");
    let f_use = sources.add_file("main.inh", "let p = Point { x: \"bad\" };\n");

    let bad_start = "let p = Point { x: ".len();
    let diag = Diagnostic::error("field type mismatch")
        .with_primary_label(f_use, Span::new(bad_start, bad_start + 5), "expected `int`")
        .with_secondary_label(f_def, Span::new(15, 21), "field `x` defined here");

    let rendered = diag.render(&sources);
    assert!(rendered.contains(" --> main.inh:1:20\n"));
    assert!(rendered.contains(" ::: defs.inh:1:16\n"));
}

#[test]
fn test_tabs_and_fullwidth_japanese_alignment() {
    let mut sources = SourceMap::new();
    let src = "\tlet s = \"あいう\" + err;\n";
    let fid = sources.add_file("jp.inh", src);
    let err_pos = src.find("err").unwrap();

    let diag = Diagnostic::error("unknown identifier").with_primary_label(
        fid,
        Span::new(err_pos, err_pos + 3),
        "not found",
    );

    let rendered = diag.render(&sources);
    // Tab (4 cols) + `let s = "` (9 cols) + `あいう` (6 cols) + `" + ` (4 cols) = 23 spaces before `^^^`
    assert!(rendered.contains("1 |     let s = \"あいう\" + err;\n"));
    assert!(rendered.contains("  |                        ^^^ not found\n"));
}

#[test]
fn test_eof_empty_span_and_color_mode() {
    let mut sources = SourceMap::new();
    let src = "let x = 1";
    let fid = sources.add_file("eof.inh", src);
    let eof = src.len();

    let diag = Diagnostic::error("unexpected end of file")
        .with_code("E0102")
        .with_primary_label(fid, Span::new(eof, eof), "expected ';'");

    let plain = diag.render(&sources);
    assert!(!plain.contains('\x1b'));
    assert!(plain.contains("1 | let x = 1\n"));
    assert!(plain.contains("  |          ^ expected ';'\n"));

    let colored =
        diag.render_with_config(&sources, &RenderConfig::new().with_color(ColorMode::Always));
    assert!(colored.contains("\x1b[1;31merror[E0102]\x1b[0m"));
}

#[test]
fn test_resolve_diagnostic_for_lsp_mcp() {
    let mut sources = SourceMap::new();
    let src = "let 🦀 = 1;\n";
    let fid = sources.add_file("lsp.inh", src);
    let crab_start = src.find('🦀').unwrap();
    let crab_end = crab_start + '🦀'.len_utf8();

    let diag = Diagnostic::warning("unusual name")
        .with_code("W0001")
        .with_primary_label(fid, Span::new(crab_start, crab_end), "here")
        .with_note("note text");

    let resolved = resolve_diagnostic(&diag, &sources);
    assert_eq!(resolved.lsp_severity, 2);
    assert_eq!(resolved.code, Some("W0001"));
    assert_eq!(resolved.labels.len(), 1);
    let lbl = &resolved.labels[0];
    assert_eq!(lbl.file_name.as_deref(), Some("lsp.inh"));
    assert_eq!(
        lbl.utf16_range,
        Some(Utf16Range::new(
            Utf16Position::new(0, 4),
            Utf16Position::new(0, 6)
        ))
    );
}
