// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Comprehensive negative tests covering all emitted `SemaErrorCode` ranges (`E1xxx`–`E5xxx`,
//! `W1002`), `Ty::Error` cascading suppression & multi-error collection, fault-tolerant parsing
//! recovery, and `incolith_diag::resolve_diagnostics` UTF-16 coordinate/label verification.

use std::sync::Arc;

use incolith_diag::{resolve_diagnostics, LabelStyle, Severity, SourceMap};
use incolith_parse::parse;
use incolith_sema::{
    analyze, analyze_with_options, analyze_with_resolver, completions_at, goto_definition_at,
    hover_at, InMemoryModuleResolver, SemaErrorCode, SemaOptions, SemaOutput,
};

/// Parses `src` expecting zero parse errors and runs semantic analysis.
fn run_sema(src: &str) -> (SourceMap, SemaOutput) {
    let mut sources = SourceMap::new();
    let fid = sources.add_file("neg.inh", src);
    let parsed = parse(src);
    assert!(
        !parsed.has_errors(),
        "unexpected parse errors: {:?}",
        parsed.to_diagnostics(fid)
    );
    let out = analyze(&parsed.program, fid);
    (sources, out)
}

/// Asserts that `out` emitted at least one diagnostic with `code`.
fn assert_has_code(src: &str, code: SemaErrorCode) -> (SourceMap, SemaOutput) {
    let (sources, out) = run_sema(src);
    assert!(
        out.diagnostics()
            .iter()
            .any(|d| d.code == Some(code.as_str())),
        "expected `{}` for source:\n{}\ngot diagnostics: {:?}",
        code.as_str(),
        src,
        out.diagnostics()
    );
    (sources, out)
}

/// Verifies every `E1xxx` name and scope resolution code fires reliably.
#[test]
fn negative_e1xxx_name_and_scope_codes() {
    assert_has_code("let x = unknownVar;", SemaErrorCode::UndefinedSymbol);
    assert_has_code("let x: UnknownType = 1;", SemaErrorCode::UndefinedType);
    assert_has_code(
        "let a = 1; let a = 2;",
        SemaErrorCode::DuplicateDefinition,
    );
    assert_has_code(
        "struct S { x: int; x: int; }",
        SemaErrorCode::DuplicateMember,
    );
    assert_has_code(
        "class C { private secret: int = 1; } let c = new C(); let v = c.secret;",
        SemaErrorCode::InaccessibleMember,
    );
    assert_has_code(
        "struct S { x: int; } let s = S { x: 1 }; let y = s.nope;",
        SemaErrorCode::UndefinedMember,
    );
    assert_has_code("let x = this;", SemaErrorCode::InvalidSelfOrSuper);
    assert_has_code(
        "function bad(a: int = 1, b: int): int { return a + b; }",
        SemaErrorCode::InvalidDeclaration,
    );
}

/// Verifies every `E2xxx` type resolution, inference, and subtyping code fires reliably.
#[test]
fn negative_e2xxx_type_and_inference_codes() {
    assert_has_code("let x: int = \"hi\";", SemaErrorCode::TypeMismatch);
    assert_has_code(
        "type A = B; type B = A;",
        SemaErrorCode::CyclicTypeAlias,
    );
    assert_has_code(
        "class A extends B {} class B extends A {}",
        SemaErrorCode::CyclicInheritance,
    );
    assert_has_code(
        "struct Node { next: Node; }",
        SemaErrorCode::RecursiveValueType,
    );
    assert_has_code("let x = true + 1;", SemaErrorCode::InvalidCastOrOperator);
    assert_has_code(
        "function f(a: int): int { return a; } let r = f(1, 2);",
        SemaErrorCode::ArgumentCountMismatch,
    );
    assert_has_code(
        "function f(a): int { return 0; }",
        SemaErrorCode::MissingTypeAnnotation,
    );
    assert_has_code("let a = [];", SemaErrorCode::CannotInferWithoutContext);
    assert_has_code(
        "function id<T>(x: T): T { return x; } let r = id<int, string>(1);",
        SemaErrorCode::GenericArgumentError,
    );
    assert_has_code(
        "interface I { x: int; } class C implements I {}",
        SemaErrorCode::InterfaceConformanceError,
    );
    assert_has_code(
        "let b: byte = 300;",
        SemaErrorCode::IntegerLiteralOutOfRange,
    );
    assert_has_code(
        "let a: int[0] = [];",
        SemaErrorCode::InvalidFixedArraySize,
    );
    assert_has_code(
        "let o = { x: 1, \"y\": 2 };",
        SemaErrorCode::InvalidObjectOrDictLiteral,
    );
}

/// Verifies every `E3xxx` control-flow, mutability, borrow, and sendability code plus `W1002`.
#[test]
fn negative_e3xxx_and_w1002_flow_safety_codes() {
    assert_has_code(
        "function f(): int { let x: int; return x; }",
        SemaErrorCode::UseBeforeAssignment,
    );
    assert_has_code(
        "const c: int = 1; c = 2;",
        SemaErrorCode::ImmutableMutation,
    );
    assert_has_code(
        "struct S { x: int; inc() { this.x += 1; } } const s = S { x: 0 }; s.inc();",
        SemaErrorCode::MutatingMethodOnConst,
    );
    assert_has_code(
        "enum E { A, B } function f(e: E): int { return switch (e) { case A => 1, }; }",
        SemaErrorCode::NonExhaustiveSwitch,
    );
    assert_has_code(
        "function f(flag: bool): int { if (flag) { return 1; } }",
        SemaErrorCode::MissingReturn,
    );
    assert_has_code("break;", SemaErrorCode::InvalidControlFlowContext);
    assert_has_code(
        "function bad(x: &int): &int { return x; }",
        SemaErrorCode::ReferenceEscape,
    );
    assert_has_code(
        "function two(a: &int, b: &int) {} let v: int = 0; two(&v, &v);",
        SemaErrorCode::BorrowConflict,
    );
    assert_has_code(
        "class Box { x: int = 0; } let b = new Box(); let t = spawn(() => b.x);",
        SemaErrorCode::NotSendable,
    );
    assert_has_code(
        "function f(): int { return 1; let dead = 2; }",
        SemaErrorCode::UnreachableCode,
    );
}

/// Verifies every `E4xxx` C-FFI and `unsafe` code fires reliably.
#[test]
fn negative_e4xxx_ffi_and_unsafe_codes() {
    assert_has_code(
        "extern \"C\" { function abs(x: int): int } let a = abs(-1);",
        SemaErrorCode::UnsafeRequired,
    );
    assert_has_code(
        "extern \"C\" { function f(s: string): void }",
        SemaErrorCode::NotFfiSafe,
    );
    assert_has_code(
        r#"
extern "C" { function run(cb: (x: int) => int): void }
function test() {
    let k: int = 10
    unsafe { run((x: int): int => x + k) }
}
"#,
        SemaErrorCode::ClosureInFfiCallback,
    );
    assert_has_code(
        "#[unknown_attr] extern \"C\" { function f(): void }",
        SemaErrorCode::InvalidExternOrAttribute,
    );
    assert_has_code(
        "let p = \"hi\".toCString().asPtr();",
        SemaErrorCode::CStringSafetyViolation,
    );
}

/// Verifies every `E5xxx` module system and compiler limit code fires reliably.
#[test]
fn negative_e5xxx_module_and_limit_codes() {
    assert_has_code(
        "import { foo } from \"./missing\";",
        SemaErrorCode::ModuleNotFound,
    );

    // E5002: cyclic module dependency.
    let a_src = "import { b } from \"./b\"; export const a: int = 1;";
    let b_src = "import { a } from \"./a\"; export const b: int = 2;";
    let mut sources = SourceMap::new();
    let a_fid = sources.add_file("a.inh", a_src);
    let b_fid = sources.add_file("b.inh", b_src);
    let a_prog = Arc::new(parse(a_src).program);
    let b_prog = Arc::new(parse(b_src).program);
    let mut resolver = InMemoryModuleResolver::new();
    resolver.add_module("a.inh", a_fid, Arc::clone(&a_prog));
    resolver.add_module("b.inh", b_fid, Arc::clone(&b_prog));
    let cyc_out = analyze_with_resolver("a.inh", a_prog, a_fid, &mut resolver);
    assert!(cyc_out
        .diagnostics()
        .iter()
        .any(|d| d.code == Some(SemaErrorCode::CyclicModuleDependency.as_str())));

    // E5003: unresolved named import from existing module.
    let lib_src = "export const ok: int = 1;";
    let main_src = "import { nope } from \"./lib\";";
    let lib_fid = sources.add_file("lib.inh", lib_src);
    let main_fid = sources.add_file("main.inh", main_src);
    let lib_prog = Arc::new(parse(lib_src).program);
    let main_prog = Arc::new(parse(main_src).program);
    let mut resolver2 = InMemoryModuleResolver::new();
    resolver2.add_module("lib.inh", lib_fid, Arc::clone(&lib_prog));
    resolver2.add_module("main.inh", main_fid, Arc::clone(&main_prog));
    let miss_out = analyze_with_resolver("main.inh", main_prog, main_fid, &mut resolver2);
    assert!(miss_out
        .diagnostics()
        .iter()
        .any(|d| d.code == Some(SemaErrorCode::UnresolvedImportExport.as_str())));

    // E5004: recursion depth limit exceeded.
    let lim_src = "type T0 = T1; type T1 = T2; type T2 = T3; type T3 = T4; type T4 = int;";
    let lim_fid = sources.add_file("lim.inh", lim_src);
    let lim_parsed = parse(lim_src);
    let lim_out = analyze_with_options(
        &lim_parsed.program,
        lim_fid,
        SemaOptions::default().with_max_recursion_depth(3),
    );
    assert!(
        lim_out
            .diagnostics()
            .iter()
            .any(|d| d.code == Some(SemaErrorCode::LimitExceeded.as_str())),
        "expected E5004, got: {:?}",
        lim_out.diagnostics()
    );
}

/// Verifies `Ty::Error` suppresses cascading diagnostics and independent errors are collected
/// together in sorted source order without duplicates.
#[test]
fn error_suppression_and_multi_error_collection() {
    // Cascading chain rooted at a single undefined identifier must report only E1001.
    let (_, cascade_out) = run_sema(
        r#"
let x = nope + 1
let y = x.foo().bar
let z: int = y
"#,
    );
    let err_codes: Vec<&str> = cascade_out
        .diagnostics()
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .filter_map(|d| d.code)
        .collect();
    assert_eq!(
        err_codes,
        vec!["E1001"],
        "expected Ty::Error to suppress cascading errors, got: {:?}",
        cascade_out.diagnostics()
    );

    // Multiple independent errors in one pass are all collected and sorted by span start.
    let (_, multi_out) = run_sema(
        r#"
let a: UnknownTy = 1
let b: int = "wrong"
let c = notDefined
let d: byte = 500
let e = []
const f: int = 1
f = 2
"#,
    );
    let codes: Vec<&str> = multi_out
        .diagnostics()
        .iter()
        .filter_map(|d| d.code)
        .collect();
    for expected in ["E1002", "E2001", "E1001", "E2011", "E2008", "E3002"] {
        assert!(
            codes.contains(&expected),
            "expected `{}` in multi-error output: {:?}",
            expected,
            codes
        );
    }
    let starts: Vec<usize> = multi_out
        .diagnostics()
        .iter()
        .filter_map(|d| d.primary_label().map(|l| l.span.start))
        .collect();
    let mut sorted = starts.clone();
    sorted.sort_unstable();
    assert_eq!(starts, sorted, "diagnostics must be sorted by location");
}

/// Verifies fault-tolerant handling of syntactically broken ASTs across sema and LSP queries.
#[test]
fn parse_error_recovery_does_not_panic() {
    let broken_inputs = [
        "let a = 1 +\nlet b: int = 2",
        "struct Point { x: int, y: int }\nlet p = Point { x: 1,",
        "class Foo { x: int = 1; method(",
        "function f(x: int) { if (x > 0 { return 1 } }",
        "switch (1) { case 1 =>",
        "struct P { x: int }\nlet p = P { x: 1 }\nlet q = p.",
        "let x = (1 + 2",
    ];

    for (idx, src) in broken_inputs.iter().enumerate() {
        let mut sources = SourceMap::new();
        let fid = sources.add_file(format!("broken_{}.inh", idx), *src);
        let parsed = parse(src);
        assert!(
            parsed.has_errors(),
            "expected parse error in case {}: {}",
            idx,
            src
        );
        let out = analyze(&parsed.program, fid);
        let mod_id = out.model.entry_module_id().unwrap();
        let _ = hover_at(&out.model, mod_id, &parsed.program, src.len().saturating_sub(1));
        let _ = goto_definition_at(&out.model, mod_id, &parsed.program, 0);
        let _ = completions_at(&out.model, mod_id, &parsed.program, src.len());
    }
}

/// Verifies `resolve_diagnostics` produces exact UTF-16 line/character positions,
/// secondary labels, and hints across multi-byte Japanese text and 4-byte emoji.
#[test]
fn resolved_diagnostics_utf16_labels_and_hints() {
    // Line 0 contains a 4-byte emoji (`😀` = 2 UTF-16 code units) and Japanese text before the code.
    let src = "let msg = \"😀日本語\"\nlet dup = 1\nlet dup = 2\nclass C { private p: int = 1 }\nlet c = new C()\nlet leak = c.p\nextern \"C\" { function abs(x: int): int }\nlet r = abs(-1)\n";
    let (sources, out) = run_sema(src);
    let resolved = resolve_diagnostics(out.diagnostics(), &sources);

    // E1003 duplicate definition must carry both primary and secondary labels on lines 2 and 1.
    let dup = resolved
        .iter()
        .find(|d| d.code == Some("E1003"))
        .expect("E1003 must be present");
    assert_eq!(dup.severity, Severity::Error);
    assert!(
        dup.labels.iter().any(|l| l.style == LabelStyle::Primary && l.utf16_range.unwrap().start.line == 2),
        "expected primary label on line 2: {:?}",
        dup.labels
    );
    assert!(
        dup.labels
            .iter()
            .any(|l| l.style == LabelStyle::Secondary && l.utf16_range.unwrap().start.line == 1),
        "expected secondary label on line 1: {:?}",
        dup.labels
    );

    // E1005 inaccessible member must carry declaration secondary label.
    let priv_err = resolved
        .iter()
        .find(|d| d.code == Some("E1005"))
        .expect("E1005 must be present");
    assert!(
        priv_err.labels.iter().any(|l| l.style == LabelStyle::Secondary),
        "expected secondary label pointing to private declaration: {:?}",
        priv_err.labels
    );

    // E4001 must include an `unsafe { ... }` hint.
    let unsafe_err = resolved
        .iter()
        .find(|d| d.code == Some("E4001"))
        .expect("E4001 must be present");
    assert!(
        !unsafe_err.hints.is_empty(),
        "expected hint on E4001 diagnostic: {:?}",
        unsafe_err
    );

    // Verify UTF-16 column accuracy on a line with leading emoji inside a comment-free string prefix.
    let emoji_src = "let s = \"😀あ\"; let bad: int = \"oops\"";
    let mut emoji_sources = SourceMap::new();
    let emoji_fid = emoji_sources.add_file("emoji.inh", emoji_src);
    let emoji_parsed = parse(emoji_src);
    assert!(!emoji_parsed.has_errors());
    let emoji_out = analyze(&emoji_parsed.program, emoji_fid);
    let emoji_resolved = resolve_diagnostics(emoji_out.diagnostics(), &emoji_sources);
    let mismatch = emoji_resolved
        .iter()
        .find(|d| d.code == Some("E2001"))
        .expect("E2001 must be present");
    let lit_byte_offset = emoji_src.find("\"oops\"").unwrap();
    let expected_utf16_col = emoji_src[..lit_byte_offset].encode_utf16().count() as u32;
    let primary = mismatch
        .labels
        .iter()
        .find(|l| l.style == LabelStyle::Primary)
        .unwrap();
    assert_eq!(primary.utf16_range.unwrap().start.line, 0);
    assert_eq!(primary.utf16_range.unwrap().start.character, expected_utf16_col);
}
