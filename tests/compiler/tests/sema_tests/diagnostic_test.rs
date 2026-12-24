// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

use incolith_ast::Span;
use incolith_diag::{Severity, SourceMap};
use incolith_sema::{diagnostic, SemaErrorCode};

#[test]
fn test_diagnostic_codes_and_rendering() {
    let mut sources = SourceMap::new();
    let fid = sources.add_file("diag.inh", "let a = unknown;\nlet a = 1;\n");

    let undef = diagnostic::undefined_symbol(fid, Span::new(8, 15), "unknown");
    let undef_ty = diagnostic::undefined_type(fid, Span::new(8, 15), "Foo");
    let dup = diagnostic::duplicate_definition(fid, Span::new(21, 22), "a", fid, Span::new(4, 5));
    let mismatch = diagnostic::type_mismatch(fid, Span::new(8, 9), "int", "string");
    let warn = diagnostic::warning(
        SemaErrorCode::UnreachableCode,
        fid,
        Span::new(17, 26),
        "Unreachable statement",
    );
    let unused_warn = diagnostic::warning(
        SemaErrorCode::UnusedBinding,
        fid,
        Span::new(4, 5),
        "Unused variable `a`",
    );

    assert_eq!(undef.code, Some("E1001"));
    assert_eq!(undef_ty.code, Some("E1002"));
    assert_eq!(dup.code, Some("E1003"));
    assert_eq!(dup.severity, Severity::Error);
    assert_eq!(dup.labels.len(), 2);
    assert_eq!(mismatch.code, Some("E2001"));
    assert_eq!(unused_warn.code, Some("W1001"));
    assert_eq!(warn.code, Some("W1002"));
    assert_eq!(warn.severity, Severity::Warning);

    let rendered = dup.render(&sources);
    assert!(rendered.contains("error[E1003]: Duplicate definition of `a`"));
    assert!(rendered.contains("`a` redefined here"));
    assert!(rendered.contains("previous definition of `a` is here"));
}
