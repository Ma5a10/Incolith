// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

use incolith_diag::{FileId, Severity};
use incolith_parse::parse;
use incolith_sema::{analyze, SemaErrorCode, SemaOutput, Ty};

/// Parses `src` and executes semantic analysis on the resulting AST.
fn run_sema(src: &str) -> SemaOutput {
    let parsed = parse(src);
    assert!(
        !parsed.has_errors(),
        "unexpected parse errors in test input:\n{:?}",
        parsed.errors
    );
    analyze(&parsed.program, FileId::new(0))
}

/// Returns `true` if `out` recorded at least one error diagnostic with `code`.
fn has_error_code(out: &SemaOutput, code: SemaErrorCode) -> bool {
    out.diagnostics()
        .iter()
        .any(|d| d.severity == Severity::Error && d.code == Some(code.as_str()))
}

/// Asserts that every recorded node type in the entry module is concrete and non-error.
fn assert_no_unresolved_or_error_nodes(out: &SemaOutput) {
    let entry = out.model.entry_module().expect("entry module must exist");
    for (idx, ty_opt) in entry.node_types().iter().enumerate() {
        if let Some(ty) = ty_opt {
            assert!(
                !out.model.types.is_unresolved(*ty),
                "NodeId({}) remained unresolved: {:?}",
                idx,
                out.model.types.get(*ty)
            );
            assert!(
                !out.model.types.is_error(*ty),
                "NodeId({}) ended up as Ty::Error",
                idx
            );
        }
    }
}

/// Verifies `double` fallback for unconstrained integer literals and contextual `float` inference.
#[test]
fn test_infer_numeric_fallback_and_float_context() {
    let src = r#"
let x = 42;
let d = 3.14;
let z = x * 2;
let f: float = 3.14;
let f2: float = 10;
"#;
    let out = run_sema(src);
    assert!(
        !out.has_errors(),
        "unexpected diagnostics: {:?}",
        out.diagnostics()
    );
    assert_no_unresolved_or_error_nodes(&out);

    let root = out.model.entry_module().unwrap().root_scope;
    for name in ["x", "d", "z"] {
        let sym = out.model.symbols.lookup(root, name).unwrap();
        assert_eq!(
            out.model.symbols.get(sym).ty,
            Some(out.model.types.f64()),
            "{name} should default to double"
        );
    }
    for name in ["f", "f2"] {
        let sym = out.model.symbols.lookup(root, name).unwrap();
        assert_eq!(
            out.model.symbols.get(sym).ty,
            Some(out.model.types.f32()),
            "{name} should infer as float"
        );
    }
}

/// Verifies two-tier `MustBeInt` constraints from bitwise ops and rejection in `double` contexts.
#[test]
fn test_infer_two_tier_must_be_int_constraint() {
    let ok_src = r#"
function test(): void {
    let flag = 1 << 4;
    let big: ulong = 1 << 40;
    let masked = (255 & 15) | 1;
}
"#;
    let ok_out = run_sema(ok_src);
    assert!(
        !ok_out.has_errors(),
        "unexpected diagnostics: {:?}",
        ok_out.diagnostics()
    );
    assert_no_unresolved_or_error_nodes(&ok_out);

    let bad_src = r#"
function test(): void {
    let bad: double = 1 << 4;
}
"#;
    let bad_out = run_sema(bad_src);
    assert!(
        has_error_code(&bad_out, SemaErrorCode::TypeMismatch),
        "expected E2001 for `MustBeInt` assigned to `double`, got {:?}",
        bad_out.diagnostics()
    );
}

/// Verifies reverse integer inference from loop/array usage without premature `Object` binding in `console.log`.
#[test]
fn test_infer_reverse_inference_in_sum_and_console_log() {
    let src = r#"
function sum(arr: int[]): int {
    let total = 0;
    for (let i = 0; i < arr.length; i += 1) {
        total += arr[i];
    }
    return total;
}

function logThenInt(): int {
    let x = 1;
    console.log(x);
    let y: int = x;
    return y;
}
"#;
    let out = run_sema(src);
    assert!(
        !out.has_errors(),
        "unexpected diagnostics: {:?}",
        out.diagnostics()
    );
    assert_no_unresolved_or_error_nodes(&out);

    let entry = out.model.entry_module().unwrap();
    let root = entry.root_scope;
    let sum_sym = out.model.symbols.lookup(root, "sum").unwrap();
    let sum_scope = match out.model.symbols.get(sum_sym).kind {
        incolith_sema::SymbolKind::Function { body_scope, .. } => body_scope.unwrap(),
        _ => panic!("expected Function"),
    };
    let total_sym = out.model.symbols.lookup(sum_scope, "total").unwrap();
    assert_eq!(
        out.model.symbols.get(total_sym).ty,
        Some(out.model.types.i32())
    );

    let log_fn = out.model.symbols.lookup(root, "logThenInt").unwrap();
    let log_scope = match out.model.symbols.get(log_fn).kind {
        incolith_sema::SymbolKind::Function { body_scope, .. } => body_scope.unwrap(),
        _ => panic!("expected Function"),
    };
    let x_sym = out.model.symbols.lookup(log_scope, "x").unwrap();
    assert_eq!(out.model.symbols.get(x_sym).ty, Some(out.model.types.i32()));
}

/// Verifies array and string indexing accepts any integer type and rejects non-integer indices.
#[test]
fn test_infer_array_and_string_indexing_integer_types() {
    let ok_src = r#"
function test(arr: int[], s: string, u: uint, sz: size_t): char {
    let a = arr[0];
    let b = arr[u];
    let c = arr[sz];
    let ch = s[0];
    let idx = 1;
    let ch2 = s[idx];
    return ch;
}
"#;
    let ok_out = run_sema(ok_src);
    assert!(
        !ok_out.has_errors(),
        "unexpected diagnostics: {:?}",
        ok_out.diagnostics()
    );
    assert_no_unresolved_or_error_nodes(&ok_out);

    let bad_src = r#"
function bad(arr: int[], s: string): void {
    let a = arr[1.5];
    let b = s[true];
}
"#;
    let bad_out = run_sema(bad_src);
    let err_count = bad_out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::InvalidCastOrOperator.as_str()))
        .count();
    assert_eq!(err_count, 2, "diagnostics: {:?}", bad_out.diagnostics());
}

/// Verifies signed and unsigned bounds checking for positive and negative integer literals.
#[test]
fn test_infer_integer_literal_range_checks_positive_and_negative() {
    let ok_src = r#"
function ok(): void {
    let a: byte = -128;
    let b: byte = 127;
    let u: ubyte = 255;
    let s: short = -32768;
}
"#;
    let ok_out = run_sema(ok_src);
    assert!(
        !ok_out.has_errors(),
        "unexpected diagnostics: {:?}",
        ok_out.diagnostics()
    );
    assert_no_unresolved_or_error_nodes(&ok_out);

    let bad_src = r#"
function bad(): void {
    let a: byte = 128;
    let b: byte = -129;
    let c: ubyte = -1;
    let d: byte = 300;
}
"#;
    let bad_out = run_sema(bad_src);
    let range_errs = bad_out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::IntegerLiteralOutOfRange.as_str()))
        .count();
    assert_eq!(range_errs, 4, "diagnostics: {:?}", bad_out.diagnostics());
}

/// Verifies `TypeVar` resolution on first assignment, conflicting reassignment errors, and unassigned `let` diagnostics.
#[test]
fn test_infer_uninitialized_let_typevar_resolution_and_errors() {
    let ok_src = r#"
function ok(): int {
    let x;
    x = 10;
    let y;
    y = 20;
    let r: int = y;
    return r;
}
"#;
    let ok_out = run_sema(ok_src);
    assert!(
        !ok_out.has_errors(),
        "unexpected diagnostics: {:?}",
        ok_out.diagnostics()
    );
    assert_no_unresolved_or_error_nodes(&ok_out);

    let entry = ok_out.model.entry_module().unwrap();
    let ok_fn = ok_out.model.symbols.lookup(entry.root_scope, "ok").unwrap();
    let ok_scope = match ok_out.model.symbols.get(ok_fn).kind {
        incolith_sema::SymbolKind::Function { body_scope, .. } => body_scope.unwrap(),
        _ => panic!("expected Function"),
    };
    let x_sym = ok_out.model.symbols.lookup(ok_scope, "x").unwrap();
    let y_sym = ok_out.model.symbols.lookup(ok_scope, "y").unwrap();
    assert_eq!(
        ok_out.model.symbols.get(x_sym).ty,
        Some(ok_out.model.types.f64())
    );
    assert_eq!(
        ok_out.model.symbols.get(y_sym).ty,
        Some(ok_out.model.types.i32())
    );

    let bad_src = r#"
function bad(): void {
    let x;
    x = 10;
    x = "oops";

    let neverAssigned;
}
"#;
    let bad_out = run_sema(bad_src);
    assert!(
        has_error_code(&bad_out, SemaErrorCode::TypeMismatch),
        "expected E2001 for conflicting reassignment, got {:?}",
        bad_out.diagnostics()
    );
    assert!(
        has_error_code(&bad_out, SemaErrorCode::CannotInferWithoutContext),
        "expected E2008 for never-assigned `let`, got {:?}",
        bad_out.diagnostics()
    );
}

/// Verifies array literal element unification, common base class inference, fixed arrays, and empty `[]` context rules.
#[test]
fn test_infer_array_literal_unification_and_empty_context() {
    let src = r#"
class Animal {}
class Dog extends Animal {}
class Cat extends Animal {}

function sum(arr: int[]): int {
    return arr[0];
}

function test(): void {
    let nums = [1, 2, 3];
    let mixed = [1, 2.5, 3];
    let fixed: int[3] = [1, 2, 3];
    let animals = [new Dog(), new Cat()];
    let emptyInts: int[] = [];
    let boxed: Object[] = [1, "hello", true];
    sum([10, 20, 30]);
}
"#;
    let out = run_sema(src);
    assert!(
        !out.has_errors(),
        "unexpected diagnostics: {:?}",
        out.diagnostics()
    );
    assert_no_unresolved_or_error_nodes(&out);

    let entry = out.model.entry_module().unwrap();
    let test_fn = out.model.symbols.lookup(entry.root_scope, "test").unwrap();
    let test_scope = match out.model.symbols.get(test_fn).kind {
        incolith_sema::SymbolKind::Function { body_scope, .. } => body_scope.unwrap(),
        _ => panic!("expected Function"),
    };
    let nums_sym = out.model.symbols.lookup(test_scope, "nums").unwrap();
    assert_eq!(
        out.model.prelude.as_array(&out.model.types, out.model.symbols.get(nums_sym).ty.unwrap()),
        Some(out.model.types.f64())
    );

    let animals_sym = out.model.symbols.lookup(test_scope, "animals").unwrap();
    let animal_cls = out.model.symbols.lookup(entry.root_scope, "Animal").unwrap();
    let animal_ty = out.model.symbols.get(animal_cls).ty.unwrap();
    assert_eq!(
        out.model.prelude.as_array(
            &out.model.types,
            out.model.symbols.get(animals_sym).ty.unwrap()
        ),
        Some(animal_ty)
    );

    let fixed_sym = out.model.symbols.lookup(test_scope, "fixed").unwrap();
    assert_eq!(
        out.model.types.get(out.model.symbols.get(fixed_sym).ty.unwrap()),
        &Ty::FixedArray {
            elem: out.model.types.i32(),
            len: 3
        }
    );

    let neg_src = r#"
function bad(): void {
    let empty = [];
    let hetero = [1, "hello"];
}
"#;
    let neg_out = run_sema(neg_src);
    assert!(has_error_code(
        &neg_out,
        SemaErrorCode::CannotInferWithoutContext
    ));
    assert!(has_error_code(&neg_out, SemaErrorCode::TypeMismatch));
}
