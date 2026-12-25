// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

use incolith_diag::{FileId, Severity};
use incolith_parse::parse;
use incolith_sema::{analyze, PrimitiveTy, Resolution, SemaErrorCode, SemaOutput, Ty};

/// Parses `src` and runs semantic analysis on the resulting AST.
fn run_sema(src: &str) -> SemaOutput {
    let parsed = parse(src);
    assert!(
        !parsed.has_errors(),
        "unexpected parse errors in test input:\n{:?}",
        parsed.errors
    );
    analyze(&parsed.program, FileId::new(0))
}

/// Returns `true` if `out` contains at least one error diagnostic with `code`.
fn has_error_code(out: &SemaOutput, code: SemaErrorCode) -> bool {
    out.diagnostics()
        .iter()
        .any(|d| d.severity == Severity::Error && d.code == Some(code.as_str()))
}

/// Returns `true` if `out` has any error diagnostic containing `needle`.
fn has_error_message(out: &SemaOutput, needle: &str) -> bool {
    out.diagnostics()
        .iter()
        .any(|d| d.severity == Severity::Error && d.message.contains(needle))
}

/// Asserts zero errors and side-table completeness across all recorded AST node types.
fn assert_clean(out: &SemaOutput) {
    assert!(
        !out.has_errors(),
        "expected clean analysis, got diagnostics:\n{:?}",
        out.diagnostics()
    );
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
                !matches!(out.model.types.get(*ty), Ty::Error),
                "NodeId({}) unexpectedly became Ty::Error",
                idx
            );
        }
    }
}

/// Looks up a symbol by name anywhere in `SymbolTable` (including local/block scopes).
fn lookup_any_symbol_ty(out: &SemaOutput, name: &str) -> incolith_sema::TyId {
    for scope_id in 0..out.model.symbols.scope_count() {
        let sid = incolith_sema::ScopeId::new(scope_id as u32);
        if let Some(sym_id) = out.model.symbols.lookup_local(sid, name) {
            return out
                .model
                .symbols
                .get(sym_id)
                .ty
                .unwrap_or_else(|| panic!("symbol `{name}` has no type"));
        }
    }
    panic!("symbol `{name}` not found in SymbolTable");
}

#[test]
fn test_arrays_views_and_static_fixed_spreads() {
    let ok_src = r#"
function acceptReadonly(ro: readonly int[]): int {
    return ro.length;
}
function acceptRoSpan(sp: ReadonlySpan<int>): int {
    return sp.length;
}
function main() {
    let dynArr = [1, 2, 3];
    let roFromDyn: readonly int[] = dynArr;
    let empty: string[] = [];
    let fixed2: int[2] = [10, 20];
    let pair: [int, int] = [30, 40];
    let fixed5: int[5] = [...fixed2, ...pair, 50];
    let roLit: readonly int[] = [...fixed2, ...dynArr.asReadonlySpan(), 60];
    let boxed: Object[] = [1, "hello", true];
    acceptReadonly(dynArr);
    let sp = dynArr.asSpan();
    let roSp: ReadonlySpan<int> = sp;
    acceptRoSpan(roSp);
    let _len = empty.length + fixed5.length + roLit.length + roFromDyn.length + boxed.length;
}
"#;
    let ok_out = run_sema(ok_src);
    assert_clean(&ok_out);

    for (code, bad_src) in [
        (
            SemaErrorCode::CannotInferWithoutContext,
            "function f() { let a = []; }",
        ),
        (
            SemaErrorCode::TypeMismatch,
            r#"function f() { let a = [1, "hello"]; }"#,
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            "function f(dynArr: int[]) { let fixed: int[3] = [...dynArr, 1]; }",
        ),
        (
            SemaErrorCode::TypeMismatch,
            "function f() { let a: int[2] = [1, 2]; let b: int[4] = [...a, 3]; }",
        ),
        (
            SemaErrorCode::ImmutableMutation,
            "function f() { const fixed: int[3] = [1, 2, 3]; let s = fixed.asSpan(); }",
        ),
    ] {
        let out = run_sema(bad_src);
        assert!(
            has_error_code(&out, code),
            "expected {:?} for `{bad_src}`, got {:?}",
            code,
            out.diagnostics()
        );
    }
}

#[test]
fn test_tuples_contextual_spreads_indexing_mutability_and_destructuring() {
    let ok_src = r#"
const IDX: int = 1;
const [topA, topB]: [int, string] = [42, "ok"];

function takeIntRef(p: &int): void { *p = 99; }
function takeConstIntRef(p: &const int): int { return *p; }

function main(): int {
    let empty: [] = [];
    let pair: [int, string] = [10, "hi"];
    let fixed: int[2] = [1, 2];
    let extended: [int, string, bool] = [...pair, true];
    let fromFixed: [int, int, string] = [...fixed, "z"];
    let nested: [[int, string], bool] = [[7, "inner"], false];

    const localIdx = 0;
    let x: int = pair[localIdx];
    let s: string = pair[IDX];
    pair[0] = 20;
    takeIntRef(&pair[0]);

    const cPair: [int, string] = [5, "const"];
    let r = takeConstIntRef(&cPair[0]);

    let [a, b, c] = extended;
    let [[na, nb], flag] = nested;
    let [_, onlySecond] = pair;
    return x + r + a + na + topA + (flag || c ? 1 : 0) + s.length + b.length + nb.length + onlySecond.length + topB.length + fromFixed[0] + (empty == empty ? 0 : 1);
}
"#;
    let ok_out = run_sema(ok_src);
    assert_clean(&ok_out);
    assert_eq!(
        lookup_any_symbol_ty(&ok_out, "topA"),
        ok_out.model.types.i32()
    );
    assert_eq!(
        lookup_any_symbol_ty(&ok_out, "topB"),
        ok_out.model.types.string()
    );
    assert_eq!(
        lookup_any_symbol_ty(&ok_out, "na"),
        ok_out.model.types.i32()
    );
    assert_eq!(
        lookup_any_symbol_ty(&ok_out, "nb"),
        ok_out.model.types.string()
    );

    for (code, bad_src) in [
        (
            SemaErrorCode::TypeMismatch,
            r#"function f() { let t = [1, "a"]; }"#,
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            r#"function f(dynArr: int[]) { let t: [int, int, string] = [...dynArr, "x"]; }"#,
        ),
        (
            SemaErrorCode::TypeMismatch,
            r#"function f() { let p: [int, string] = [1, "a"]; let q: [int, string, bool, int] = [...p, true]; }"#,
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            r#"function f(i: int) { let p: [int, string] = [1, "a"]; let x = p[i]; }"#,
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            r#"function f() { let p: [int, string] = [1, "a"]; let x = p[2]; }"#,
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            r#"function f() { let p: [int, string] = [1, "a"]; let x = p[-1]; }"#,
        ),
        (
            SemaErrorCode::ImmutableMutation,
            r#"function f() { const p: [int, string] = [1, "a"]; p[0] = 2; }"#,
        ),
        (
            SemaErrorCode::ImmutableMutation,
            r#"function f(r: &int): void {} function g() { const p: [int, string] = [1, "a"]; f(&p[0]); }"#,
        ),
        (
            SemaErrorCode::TypeMismatch,
            r#"function f() { let p: [int, string] = [1, "a"]; let [a, b, c] = p; }"#,
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            r#"function f() { let p: [int, string, bool] = [1, "a", true]; let [a, ...r1, ...r2] = p; }"#,
        ),
    ] {
        let out = run_sema(bad_src);
        assert!(
            has_error_code(&out, code),
            "expected {:?} for `{bad_src}`, got {:?}",
            code,
            out.diagnostics()
        );
    }
}

#[test]
fn test_anonymous_structs_mutability_spreads_methods_and_interfaces() {
    let ok_src = r#"
interface HasPosition {
    x: double;
    y: double;
}

interface ClickListener {
    onClick(x: int, y: int): void;
}

function printPos(p: HasPosition): double {
    return p.x + p.y;
}

function register(listener: ClickListener): void {
    listener.onClick(10, 20);
}

function takeIntRef(p: &int): void {
    *p = 77;
}

function main(): double {
    let empty = {};
    let fallbackPt = { x: 1, y: 2 };
    let revPt = { x: 10, y: 20 };
    let intPt: { x: int, y: int } = revPt;
    intPt.x = 30;
    takeIntRef(&intPt.y);

    let roPt: { readonly x: int, readonly y: int } = { x: 3, y: 4 };
    let x = 5;
    let shortObj = { x, y: 6 };
    let overrideObj = { ...shortObj, x: "replaced", z: true };

    let counter = {
        value: 10 as int,
        add(delta: int) {
            return this.value + delta;
        }
    };
    let sum: int = counter.add(5);

    printPos({ x: 1.5, y: 2.5 });
    register({
        onClick(cx: int, cy: int) {
            let _unused = cx + cy;
        }
    });

    return fallbackPt.x + (sum as double) + (roPt.x as double) + (overrideObj.z ? 1.0 : 0.0) + (empty.toString().length as double);
}
"#;
    let ok_out = run_sema(ok_src);
    assert_clean(&ok_out);

    let fallback_ty = lookup_any_symbol_ty(&ok_out, "fallbackPt");
    match ok_out.model.types.get(fallback_ty) {
        Ty::AnonymousStruct { fields, .. } => {
            assert_eq!(fields.len(), 2);
            assert!(fields.iter().all(|f| f.ty == ok_out.model.types.f64()));
        }
        other => panic!("expected AnonymousStruct for fallbackPt, got {:?}", other),
    }

    let rev_ty = lookup_any_symbol_ty(&ok_out, "revPt");
    match ok_out.model.types.get(rev_ty) {
        Ty::AnonymousStruct { fields, .. } => {
            assert!(fields.iter().all(|f| f.ty == ok_out.model.types.i32()));
        }
        other => panic!("expected AnonymousStruct for revPt, got {:?}", other),
    }

    // Check side-table Resolution::AnonField and Resolution::AnonMethod were recorded.
    let entry = ok_out.model.entry_module().expect("entry module");
    let mut has_anon_field = false;
    let mut has_anon_method = false;
    let parsed = parse(ok_src);
    fn walk_expr_resolutions(
        entry: &incolith_sema::ModuleSema,
        expr: &incolith_ast::Expr,
        has_field: &mut bool,
        has_method: &mut bool,
    ) {
        match entry.resolution(expr.id) {
            Some(Resolution::AnonField(_)) => *has_field = true,
            Some(Resolution::AnonMethod(_)) => *has_method = true,
            _ => {}
        }
        match &expr.kind {
            incolith_ast::ExprKind::Member { target, .. } => {
                walk_expr_resolutions(entry, target, has_field, has_method);
            }
            incolith_ast::ExprKind::Call { callee, args, .. } => {
                walk_expr_resolutions(entry, callee, has_field, has_method);
                for a in args {
                    walk_expr_resolutions(entry, &a.expr, has_field, has_method);
                }
            }
            incolith_ast::ExprKind::Binary { left, right, .. } => {
                walk_expr_resolutions(entry, left, has_field, has_method);
                walk_expr_resolutions(entry, right, has_field, has_method);
            }
            incolith_ast::ExprKind::Assign { target, value, .. } => {
                walk_expr_resolutions(entry, target, has_field, has_method);
                walk_expr_resolutions(entry, value, has_field, has_method);
            }
            incolith_ast::ExprKind::UnaryPrefix { target, .. }
            | incolith_ast::ExprKind::UnaryPostfix { target, .. }
            | incolith_ast::ExprKind::Cast { expr: target, .. }
            | incolith_ast::ExprKind::Parenthesized(target) => {
                walk_expr_resolutions(entry, target, has_field, has_method);
            }
            _ => {}
        }
    }
    for elem in &parsed.program.elements {
        if let incolith_ast::SourceElement::Decl(d) = elem {
            if let incolith_ast::DeclKind::Function(f) = &d.kind {
                if let Some(body) = &f.body {
                    for s in &body.statements {
                        match &s.kind {
                            incolith_ast::StmtKind::Variable(vs) => {
                                for vd in &vs.declarations {
                                    if let Some(init) = &vd.init {
                                        walk_expr_resolutions(
                                            entry,
                                            init,
                                            &mut has_anon_field,
                                            &mut has_anon_method,
                                        );
                                    }
                                }
                            }
                            incolith_ast::StmtKind::Return(r) => {
                                if let Some(v) = &r.value {
                                    walk_expr_resolutions(
                                        entry,
                                        v,
                                        &mut has_anon_field,
                                        &mut has_anon_method,
                                    );
                                }
                            }
                            incolith_ast::StmtKind::Expr(e) => {
                                walk_expr_resolutions(
                                    entry,
                                    e,
                                    &mut has_anon_field,
                                    &mut has_anon_method,
                                );
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
    }
    assert!(
        has_anon_field,
        "expected Resolution::AnonField to be recorded"
    );
    assert!(
        has_anon_method,
        "expected Resolution::AnonMethod to be recorded"
    );

    for (code, bad_src) in [
        (
            SemaErrorCode::DuplicateDefinition,
            "function f() { let p = { x: 1, x: 2 }; }",
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            "struct S { x: int; } function f() { let s = S { x: 1 }; let p = { ...s, y: 2 }; }",
        ),
        (
            SemaErrorCode::ImmutableMutation,
            "function f() { const p = { x: 1 }; p.x = 2; }",
        ),
        (
            SemaErrorCode::ImmutableMutation,
            "function f() { let p: { readonly x: int } = { x: 1 }; p.x = 2; }",
        ),
        (
            SemaErrorCode::TypeMismatch,
            "function f() { let p: { x: int } = { x: 1, y: 2 }; }",
        ),
        (
            SemaErrorCode::TypeMismatch,
            "struct S { x: int; } function f() { let s: S = { x: 1 }; }",
        ),
        (
            SemaErrorCode::TypeMismatch,
            "function f(r: { readonly x: int }) { let p: { x: int } = r; }",
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            "struct S { x: int; } function f() { let o = { S }; }",
        ),
        (
            SemaErrorCode::MissingTypeAnnotation,
            "function f() { let o = { m(x) { return x; } }; }",
        ),
    ] {
        let out = run_sema(bad_src);
        assert!(
            has_error_code(&out, code),
            "expected {:?} for `{bad_src}`, got {:?}",
            code,
            out.diagnostics()
        );
    }
}

#[test]
fn test_dictionaries_dot_bracket_delete_and_boundaries() {
    let ok_src = r#"
function main(): int {
    let emptyMap: Map<string, int> = {};
    let emptyRoMap: ReadonlyMap<string, int> = {};

    let config = { "host": "localhost", "port": "8080" };
    config.port = "9000";
    config["timeout"] = "30";
    let maybeHost: string? = config.host;
    let maybeSizeVal: string? = config["size"];
    let count: int = config.size;
    let allKeys: string[] = config.keys();

    let key = "env";
    let merged = { ...config, [key]: "prod" };
    let roView: ReadonlyMap<string, string> = merged;
    let roHost: string? = roView.host;
    let roLiteral: ReadonlyMap<string, int> = { "a": 1, "b": 2 };
    let spreadFromRo: Map<string, int> = { ...roLiteral, "c": 3 };

    let numDict: Map<int, string> = { 1: "one", 2: "two" };
    numDict[3] = "three";
    let maybeOne: string? = numDict[1];

    let anyDict: Map<string, Object> = { "a": 1, "b": "x" };

    let d1: bool = delete config.timeout;
    let d2: bool = delete config["port"];
    let d3: bool = delete numDict[2];

    let _keep = maybeHost;
    let _keep2 = maybeSizeVal;
    let _keep3 = roHost;
    let _keep4 = maybeOne;
    let _keep5 = emptyMap.size + emptyRoMap.size + spreadFromRo.size + anyDict.size;
    return count + allKeys.length + (d1 && d2 && d3 ? 1 : 0);
}
"#;
    let ok_out = run_sema(ok_src);
    assert_clean(&ok_out);

    // Ensure numeric key fallback without context resolves to `Map<double, string>`.
    let fallback_num_dict = run_sema(r#"function f() { let d = { 1: "a" }; }"#);
    assert_clean(&fallback_num_dict);
    let d_ty = lookup_any_symbol_ty(&fallback_num_dict, "d");
    let (k_ty, v_ty) = fallback_num_dict
        .model
        .prelude
        .as_map(&fallback_num_dict.model.types, d_ty)
        .expect("expected Map<double, string>");
    assert_eq!(
        fallback_num_dict.model.types.get(k_ty),
        &Ty::Primitive(PrimitiveTy::F64)
    );
    assert_eq!(v_ty, fallback_num_dict.model.types.string());

    for (code, bad_src) in [
        (
            SemaErrorCode::InvalidObjectOrDictLiteral,
            r#"function f() { let bad = { x: 1, "y": 2 }; }"#,
        ),
        (
            SemaErrorCode::InvalidObjectOrDictLiteral,
            r#"function f() { let a = { x: 1 }; let b = { "y": 2 }; let c = { ...a, ...b }; }"#,
        ),
        (
            SemaErrorCode::TypeMismatch,
            r#"function f() { let bad = { "a": 1, "b": "x" }; }"#,
        ),
        (
            SemaErrorCode::TypeMismatch,
            r#"function f() { let bad = { "a": 1, 2: 3 }; }"#,
        ),
        (
            SemaErrorCode::UndefinedMember,
            r#"function f() { let d: Map<int, string> = { 1: "a" }; let x = d.foo; }"#,
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            r#"function f() { let d = { "a": 1 }; d["a"] += 1; }"#,
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            r#"function f() { let d = { "a": 1 }; d.a += 1; }"#,
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            r#"function f() { let d = { "a": 1 }; d.a++; }"#,
        ),
        (
            SemaErrorCode::ImmutableMutation,
            r#"function f(ro: ReadonlyMap<string, int>) { ro.a = 1; }"#,
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            r#"function f() { let d = { "a": 1 }; let p = &d.a; }"#,
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            r#"function f() { let d = { "a": 1 }; let p = &d["a"]; }"#,
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            r#"function f() { let d = { "a": 1 }; let b = delete d.size; }"#,
        ),
        (
            SemaErrorCode::ImmutableMutation,
            r#"function f(ro: ReadonlyMap<string, int>) { let b = delete ro.a; }"#,
        ),
        (
            SemaErrorCode::ImmutableMutation,
            r#"function f(ro: ReadonlyMap<string, int>) { let b = delete ro["a"]; }"#,
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            r#"function f() { let p = { x: 1 }; let b = delete p.x; }"#,
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            r#"function f() { let arr = [1, 2]; let b = delete arr[0]; }"#,
        ),
    ] {
        let out = run_sema(bad_src);
        assert!(
            has_error_code(&out, code),
            "expected {:?} for `{bad_src}`, got {:?}",
            code,
            out.diagnostics()
        );
    }

    // Also verify `delete map.size` mentions bracket notation guidance.
    let del_size_out = run_sema(r#"function f() { let d = { "a": 1 }; let b = delete d.size; }"#);
    assert!(has_error_message(&del_size_out, "built-in Map member"));
}

#[test]
fn test_for_of_and_for_in_loops() {
    let ok_src = r#"
function main(): int {
    let arr: int[] = [1, 2, 3];
    let roArr: readonly int[] = arr;
    let fixed: int[2] = [4, 5];
    let total = 0;

    for (let x of arr) { total += x; }
    for (const x of roArr) { total += x; }
    for (let x of fixed) { total += x; }
    let sp: Span<int> = arr.asSpan();
    for (let x of sp) { total += x; }
    let roSp: ReadonlySpan<int> = arr.asReadonlySpan();
    for (const x of roSp) { total += x; }

    let chCount = 0;
    for (let ch of "abc") {
        let _c: char = ch;
        chCount += 1;
    }

    let scores: Map<string, int> = { "alice": 10, "bob": 20 };
    let roScores: ReadonlyMap<string, int> = scores;

    for (let [k, v] of scores) {
        total += v + k.length;
    }
    for (const [k, v] of roScores) {
        total += v + k.length;
    }
    for (let k in scores) {
        let _s: string = k;
        total += 1;
    }
    for (const k in roScores) {
        let _s: string = k;
        total += 1;
    }
    return total + chCount;
}
"#;
    let ok_out = run_sema(ok_src);
    assert_clean(&ok_out);

    for (code, bad_src) in [
        (
            SemaErrorCode::InvalidCastOrOperator,
            "function f() { for (let x of 123) {} }",
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            "function f() { let p = { x: 1 }; for (let x of p) {} }",
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            "function f() { let arr = [1, 2]; for (let i in arr) {} }",
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            r#"function f() { for (let i in "abc") {} }"#,
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            "function f(sp: Span<int>) { for (let i in sp) {} }",
        ),
    ] {
        let out = run_sema(bad_src);
        assert!(
            has_error_code(&out, code),
            "expected {:?} for `{bad_src}`, got {:?}",
            code,
            out.diagnostics()
        );
    }
}
