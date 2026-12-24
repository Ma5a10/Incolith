// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Integration and unit test suite entry point for `incolith_codegen_llvm`.
//!
//! All LLVM code generation tests live under `tests/compiler/tests/codegen_tests/`.

mod control_flow_test;
mod expr_test;
mod fn_test;
mod mvp_e2e_test;
mod smoke_test;
mod struct_test;
mod types_test;

use incolith_ast::Program;
use incolith_diag::{FileId, SourceMap};
use incolith_parse::parse;
use incolith_sema::{analyze, SemaOutput};

/// Parses and semantically analyzes `src`, asserting that both front-end stages succeed.
pub fn analyze_source(src: &str) -> (SourceMap, FileId, Program, SemaOutput) {
    let mut sources = SourceMap::new();
    let fid = sources.add_file("test.inh", src);
    let parsed = parse(src);
    assert!(
        !parsed.has_errors(),
        "unexpected parse errors in test source:\n{:?}",
        parsed.to_diagnostics(fid)
    );

    let sema_out = analyze(&parsed.program, fid);
    assert!(
        !sema_out.has_errors(),
        "unexpected semantic errors in test source:\n{:?}",
        sema_out.diagnostics()
    );

    (sources, fid, parsed.program, sema_out)
}
