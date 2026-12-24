// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Tests for foundational data-oriented types (`readonly T[]`, `ReadonlyMap`, `Span<T>`,
//! `ReadonlySpan<T>`, and strict addressable `&expr` lvalue / invariance rules).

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

/// Asserts that `out` succeeded with zero errors and no unresolved or error node types.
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

/// Verifies `readonly T[]` resolution, formatting, and contextual array literal inference.
#[test]
fn test_readonly_array_resolution_formatting_and_contextual_literals() {
    let out = run_sema(
        r#"
        function sumReadonly(xs: readonly int[]): int {
            let total = 0
            for (let i = 0; i < xs.length; i += 1) {
                total += xs[i]
            }
            return total
        }

        function demo() {
            let ro: readonly int[] = [1, 2, 3]
            let emptyRo: readonly int[] = []
            let optElem: readonly int?[] = [Some(1), None]
            let optArr: (readonly int[])? = Some(ro)
            let copied: int[] = ro.slice(0, 2)
            let view: ReadonlySpan<int> = ro.asReadonlySpan()
            let _s = sumReadonly([4, 5, 6])
        }
        "#,
    );
    assert_clean(&out);

    let entry = out.model.entry_module().unwrap();
    let fn_sym = out
        .model
        .symbols
        .lookup(entry.root_scope, "sumReadonly")
        .unwrap();
    let fn_ty = out.model.symbols.get(fn_sym).ty.unwrap();
    let Ty::Function(f) = out.model.types.get(fn_ty) else {
        panic!("expected function type");
    };
    assert_eq!(
        out.model
            .types
            .format_ty(f.params[0].ty, &out.model.symbols),
        "readonly int[]"
    );

    let opt_arr_ty = out
        .model
        .prelude
        .option_ty(&mut out.model.types.clone(), f.params[0].ty);
    assert_eq!(
        out.model.types.format_ty(opt_arr_ty, &out.model.symbols),
        "(readonly int[])?"
    );
}

/// Verifies invalid `readonly` type prefix targets emit `E1008`.
#[test]
fn test_readonly_type_prefix_rejects_non_dynamic_arrays() {
    for src in [
        "let x: readonly int = 1",
        "let x: readonly int[3] = [1, 2, 3]",
        "let x: readonly int[]? = None",
    ] {
        let out = run_sema(src);
        assert!(
            has_error_code(&out, SemaErrorCode::InvalidDeclaration),
            "expected E1008 for `{src}`, got {:?}",
            out.diagnostics()
        );
    }
}

/// Verifies invariant upcasts for `readonly T[]`, `ReadonlyMap<K, V>`, and `ReadonlySpan<T>` while rejecting reverse casts and covariance.
#[test]
fn test_readonly_and_span_upcasts_and_invariance() {
    let ok_out = run_sema(
        r#"
        function acceptRoArr(xs: readonly int[]) {}
        function acceptRoMap(m: ReadonlyMap<string, int>) {}
        function acceptRoSpan(s: ReadonlySpan<int>) {}

        function testOk(arr: int[], map: Map<string, int>) {
            acceptRoArr(arr)
            acceptRoMap(map)
            let ro1 = arr as readonly int[]
            let ro2 = map as ReadonlyMap<string, int>
            let sp: Span<int> = arr.asSpan()
            acceptRoSpan(sp)
            let ro3 = sp as ReadonlySpan<int>
        }
        "#,
    );
    assert_clean(&ok_out);

    for bad_src in [
        "function f(ro: readonly int[]) { let m: int[] = ro }",
        "function f(ro: ReadonlyMap<string, int>) { let m: Map<string, int> = ro }",
        "function f(ro: ReadonlySpan<int>) { let m: Span<int> = ro }",
        "function f(ro: readonly int[]) { let m = ro as int[] }",
        "function f(ro: ReadonlySpan<int>) { let m = ro as Span<int> }",
        // Invariance: Dog[] cannot upcast to readonly Animal[], and int[] cannot upcast to readonly Object[].
        "class Animal {} class Dog extends Animal {} function f(dogs: Dog[]) { let xs: readonly Animal[] = dogs }",
        "function f(nums: int[]) { let xs: readonly Object[] = nums }",
        "class Animal {} class Dog extends Animal {} function f(dogs: Dog[]) { let sp: ReadonlySpan<Animal> = dogs.asReadonlySpan() }",
    ] {
        let out = run_sema(bad_src);
        assert!(
            out.has_errors(),
            "expected error for `{bad_src}`, got clean analysis"
        );
    }
}

/// Verifies mutation prohibitions on `readonly T[]`, `ReadonlySpan<T>`, `ReadonlyMap<K, V>`, and `const T[N].asSpan()`.
#[test]
fn test_readonly_views_and_const_fixed_array_span_mutability() {
    let ok_out = run_sema(
        r#"
        struct Vec2 { x: float; y: float; }

        function testOk(mutArr: int[], roArr: readonly int[]) {
            mutArr.swap(0, 1)
            let sp = mutArr.asSpan()
            sp[0] = 10
            sp.swap(0, 1)
            let sub = sp.sliceView(0, 1)
            let roSub = roArr.asReadonlySpan().sliceView(0)

            let mutFixed: Vec2[2] = [Vec2 { x: 1.0, y: 2.0 }, Vec2 { x: 3.0, y: 4.0 }]
            let fixedSpan: Span<Vec2> = mutFixed.asSpan()

            const constFixed: Vec2[2] = [Vec2 { x: 1.0, y: 2.0 }, Vec2 { x: 3.0, y: 4.0 }]
            let constRoSpan: ReadonlySpan<Vec2> = constFixed.asReadonlySpan()
        }
        "#,
    );
    assert_clean(&ok_out);

    for (code, bad_src) in [
        (
            SemaErrorCode::ImmutableMutation,
            "function f(ro: readonly int[]) { ro[0] = 1 }",
        ),
        (
            SemaErrorCode::UndefinedMember,
            "function f(ro: readonly int[]) { ro.push(1) }",
        ),
        (
            SemaErrorCode::UndefinedMember,
            "function f(ro: readonly int[]) { let s = ro.asSpan() }",
        ),
        (
            SemaErrorCode::ImmutableMutation,
            "function f(sp: ReadonlySpan<int>) { sp[0] = 1 }",
        ),
        (
            SemaErrorCode::UndefinedMember,
            "function f(sp: ReadonlySpan<int>) { sp.swap(0, 1) }",
        ),
        (
            SemaErrorCode::ImmutableMutation,
            r#"function f(m: ReadonlyMap<string, int>) { m["a"] = 1 }"#,
        ),
        (
            SemaErrorCode::UndefinedMember,
            "function f(m: ReadonlyMap<int, string>) { m.clear() }",
        ),
        (
            SemaErrorCode::InvalidCastOrOperator,
            "function f(m: ReadonlyMap<string, int>) { m.clear() }",
        ),
        (
            SemaErrorCode::ImmutableMutation,
            "function f() { const fixed: int[3] = [1, 2, 3]; let s = fixed.asSpan() }",
        ),
        (
            SemaErrorCode::ImmutableMutation,
            "function f(fixed: &const int[3]) { let s = fixed.asSpan() }",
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

/// Verifies `Span<T>` and `ReadonlySpan<T>` are excluded from `Object` boxing, dynamic `interface`, and `Object` fallback methods.
#[test]
fn test_span_excluded_from_object_hierarchy_and_interfaces() {
    for bad_src in [
        "function f(sp: Span<int>) { let o: Object = sp }",
        "function f(sp: ReadonlySpan<int>) { let o: Object = sp }",
        "function f(sp: Span<int>) { let o = sp as Object }",
        "function f(o: Object) { let sp = o as Span<int> }",
        "interface HasLen { readonly length: int; } function f(sp: Span<int>) { let h: HasLen = sp }",
        "interface HasLen { readonly length: int; } function f(sp: ReadonlySpan<int>) { let h = sp as HasLen }",
        "function f(sp: Span<int>) { let s = sp.toString() }",
        "function f(sp: ReadonlySpan<int>) { let h = sp.getHashCode() }",
    ] {
        let out = run_sema(bad_src);
        assert!(
            out.has_errors(),
            "expected error for `{bad_src}`, got clean analysis"
        );
    }
}

/// Verifies strict addressable lvalue rules and element-type invariance for `&expr`.
#[test]
fn test_address_of_strict_lvalue_and_invariance() {
    let ok_out = run_sema(
        r#"
        struct Vec2 { x: double; y: double; }

        function bump(v: &Vec2) {
            v.x += 1.0
        }

        function readInt(x: &const int) {}

        function testOk(arr: Vec2[], roInts: readonly int[], sp: Span<Vec2>, roSp: ReadonlySpan<int>) {
            let mutArr: int[2] = [10, 20]
            readInt(&mutArr[0])
            readInt(&roInts[0])
            readInt(&roSp[0])
            bump(&arr[0])
            bump(&sp[0])
            let p: &Vec2 = &arr[0]
            let pf: &double = &p.x
            let r: &const Vec2 = p
        }
        "#,
    );
    assert_clean(&ok_out);

    for bad_src in [
        // Accessor has no addressable memory.
        "class Boxed { private v: int = 0; get val(): int { return this.v } set val(x: int) { this.v = x } } function f(b: Boxed) { let r = &b.val }",
        // Map indexing and string indexing are not addressable slots.
        r#"function f(m: Map<string, int>) { let r = &m["a"] }"#,
        r#"function f(s: string) { let r = &s[0] }"#,
        // Readonly array/span indexing cannot yield a mutable reference `&T`.
        "function f(ro: readonly int[]) { let r: &int = &ro[0] }",
        "function f(ro: ReadonlySpan<int>) { let r: &int = &ro[0] }",
        // Element type invariance: `&Derived` cannot bind to `&Base` or `&const Base`.
        "class Animal {} class Dog extends Animal {} function f(d: Dog) { let r: &Animal = &d }",
        "class Animal {} class Dog extends Animal {} function f(d: Dog) { let r: &const Animal = &d }",
    ] {
        let out = run_sema(bad_src);
        assert!(
            out.has_errors(),
            "expected error for `{bad_src}`, got clean analysis"
        );
    }
}
