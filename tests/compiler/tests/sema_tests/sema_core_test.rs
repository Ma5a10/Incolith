// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

use incolith_ast::{Program, Span};
use incolith_diag::{FileId, SourceMap};
use incolith_parse::parse;
use incolith_sema::{analyze, analyze_with_options, PointerWidth, SemaOptions, SemanticAnalyzer};

#[test]
fn test_options_and_empty_program_analysis() {
    let opts = SemaOptions::new()
        .with_max_errors(32)
        .with_pointer_width(PointerWidth::Bits32);
    assert_eq!(opts.max_errors, Some(32));
    assert_eq!(opts.pointer_width.bytes(), 4);
    assert_eq!(opts.pointer_width.bits(), 32);

    let analyzer = SemanticAnalyzer::with_options(opts);
    assert_eq!(analyzer.options(), opts);

    let program = Program::empty(Span::new(0, 0));
    let out = analyzer.analyze_program(&program, FileId::new(0));
    assert!(!out.has_errors());
    assert!(out.diagnostics().is_empty());
    assert_eq!(out.model.modules().len(), 1);
    assert_eq!(out.model.entry_module().unwrap().file_id, FileId::new(0));
}

#[test]
fn test_analyze_entrypoint_with_parsed_program() {
    let mut sources = SourceMap::new();
    let src = "let x = 1;\n";
    let fid = sources.add_file("entry.inh", src);
    let parsed = parse(src);
    assert!(!parsed.has_errors());

    let out = analyze(&parsed.program, fid);
    assert!(!out.has_errors());
    assert!(out.diagnostics().is_empty());
    let entry = out.model.entry_module().expect("entry module must exist");
    assert_eq!(entry.file_id, fid);
    assert_eq!(
        out.model.symbols.lookup(entry.root_scope, "Object"),
        Some(out.model.prelude.object)
    );

    let out_opts = analyze_with_options(
        &parsed.program,
        fid,
        SemaOptions::new()
            .with_max_errors(10)
            .with_pointer_width(PointerWidth::Bits32),
    );
    assert!(!out_opts.has_errors());
}
