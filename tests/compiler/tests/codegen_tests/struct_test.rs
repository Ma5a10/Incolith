// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Tests for Phase 4 value-type `struct` layouts, literals, fields, methods, constructors, and equality.

use incolith_codegen_llvm::{compile_and_verify, compile_to_ir, CodeGenerator, CodegenErrorCode};
use incolith_sema::SymbolKind;

use crate::analyze_source;

/// Verifies struct layout, `sizeof`, forward-referenced nested structs, self-pointers, empty structs, `#[repr(C)]`, and type aliases.
#[test]
fn test_struct_layout_sizeof_forward_nested_self_ptr_empty_and_repr_c() {
    let src = r#"
type PointAlias = Inner;
type RefOuter = &Outer;

#[repr(C)]
struct Outer {
    flag: bool;
    inner: PointAlias;
}

struct Inner {
    a: int;
    b: double;
}

struct Node {
    val: int;
    next: *Node;
}

struct Empty {}

function read_ref(r: RefOuter): int {
    return r.inner.a;
}

function test_layouts(): int {
    let o = Outer { flag: true, inner: Inner { a: 42, b: 3.5 } };
    let empty = Empty {};
    let n = Node { val: 7, next: null };
    let sz_inner = sizeof(Inner) as int;
    let sz_outer = sizeof(Outer) as int;
    let sz_empty = sizeof(Empty) as int;
    let sz_node = sizeof(Node { val: 1, next: null }) as int;
    if (sz_inner >= 16 && sz_outer >= 24 && sz_empty == 0 && sz_node >= 16 && empty == Empty {} && n.val == 7) {
        return read_ref(&o);
    }
    return -1;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let out = compile_and_verify(&program, &sema_out.model)
        .expect("forward-referenced, nested, self-pointer, and empty structs should verify");
    assert!(out.ir.contains("%__ih_s5_Outer = type"));
    assert!(out.ir.contains("%__ih_s5_Inner = type { i32, double }"));
    assert!(out.ir.contains("%__ih_s4_Node = type { i32, ptr }"));
    assert!(out.ir.contains("%__ih_s5_Empty = type {}"));

    CodeGenerator::new()
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: `test_layouts` returns `i32`.
            unsafe {
                assert_eq!(jit.call_0::<i32>("test_layouts")?, 42);
            }
            Ok(())
        })
        .expect("struct layout JIT test should succeed");
}

/// Verifies struct literals, shorthand, default initializers (un-evaluated when overridden), and spread ordering.
#[test]
fn test_struct_literals_shorthand_defaults_and_spread() {
    let src = r#"
let side_effect_count: int = 0;

function bump_default(): int {
    side_effect_count += 1;
    return 100 + side_effect_count;
}

struct Config {
    a: int = bump_default();
    b: int = 20;
    c: int;
}

function test_defaults_and_shorthand(): int {
    side_effect_count = 0;
    let c = 30;
    // `a` is explicitly provided, so `bump_default()` must NOT run.
    let cfg1 = Config { a: 5, c };
    if (side_effect_count != 0 || cfg1.a != 5 || cfg1.b != 20 || cfg1.c != 30) {
        return -1;
    }

    // `a` is omitted, so `bump_default()` runs once (yielding 101).
    let cfg2 = Config { c: 40 };
    if (side_effect_count != 1 || cfg2.a != 101 || cfg2.b != 20 || cfg2.c != 40) {
        return -2;
    }
    return cfg2.a;
}

function test_spread_variants(): int {
    side_effect_count = 0;
    let base1 = Config { a: 1, b: 2, c: 3 };
    let base2 = Config { a: 10, b: 20, c: 30 };

    // Leading spread: overrides `a`, keeps `b` and `c` from `base1`, does NOT run defaults.
    let s1 = Config { ...base1, a: 99 };
    // Non-leading spread: `a: 77` is later overwritten by `...base1`!
    let s2 = Config { a: 77, ...base1 };
    // Multiple spreads: later spread overwrites earlier spread, then trailing field wins.
    let s3 = Config { ...base1, ...base2, c: 300 };

    if (side_effect_count != 0) {
        return -10;
    }
    if (s1.a != 99 || s1.b != 2 || s1.c != 3) {
        return -1;
    }
    if (s2.a != 1 || s2.b != 2 || s2.c != 3) {
        return -2;
    }
    if (s3.a != 10 || s3.b != 20 || s3.c != 300) {
        return -3;
    }
    return s1.a + s2.a + s3.c;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    CodeGenerator::new()
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match Incolith functions returning `i32`.
            unsafe {
                jit.run_module_init()?;
                assert_eq!(jit.call_0::<i32>("test_defaults_and_shorthand")?, 101);
                assert_eq!(jit.call_0::<i32>("test_spread_variants")?, 400);
            }
            Ok(())
        })
        .expect("struct literal defaults and spread JIT tests should succeed");
}

/// Verifies L-value/R-value field accesses, nested compound assignments, `++`/`--`, value copy, and `&Struct` auto-deref.
#[test]
fn test_struct_fields_value_copy_and_ref_autoderef() {
    let src = r#"
struct Point {
    x: int;
    y: int;
}

struct Rect {
    origin: Point;
    width: int;
    height: int;
}

function make_point(x: int, y: int): Point {
    return Point { x, y };
}

function make_rect(x: int, y: int, w: int, h: int): Rect {
    return Rect { origin: Point { x, y }, width: w, height: h };
}

function translate(p: &Point, dx: int, dy: int): void {
    p.x += dx;
    p.y += dy;
}

function read_const_ref(p: &const Point): int {
    return p.x * 10 + p.y;
}

function bump_rect(r: &Rect): void {
    r.origin.x++;
    --r.origin.y;
}

function test_value_semantics_and_refs(): int {
    let a = make_point(10, 20);
    let b = a;
    b.x = 99;
    // Value copy: `a.x` must remain 10.
    if (a.x != 10 || b.x != 99) {
        return -1;
    }

    let r = make_rect(1, 5, 10, 20);
    r.origin.x += 4;
    bump_rect(&r);
    // `r.origin.x` = 1 + 4 + 1 = 6; `r.origin.y` = 5 - 1 = 4.
    if (r.origin.x != 6 || r.origin.y != 4) {
        return -2;
    }

    translate(&a, 3, 4);
    let ref_val = read_const_ref(&a);
    let rval_field = make_point(7, 8).x + make_rect(11, 12, 1, 2).origin.y;
    // `ref_val` = 13 * 10 + 24 = 154; `rval_field` = 7 + 12 = 19.
    return ref_val + rval_field;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    CodeGenerator::new()
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: `test_value_semantics_and_refs` returns `i32`.
            unsafe {
                assert_eq!(jit.call_0::<i32>("test_value_semantics_and_refs")?, 173);
            }
            Ok(())
        })
        .expect("struct field, value copy, and ref auto-deref JIT tests should succeed");
}

/// Verifies recursive value equality (`==` / `!=`) including nested structs, IEEE 754 `NaN` / `-0.0`, and empty structs.
#[test]
fn test_struct_value_equality() {
    let src = r#"
struct Empty {}

struct Pair {
    a: int;
    b: double;
}

struct Boxed {
    tag: bool;
    pair: Pair;
}

function test_equality(): int {
    let e1 = Empty {};
    let e2 = Empty {};
    if (!(e1 == e2) || (e1 != e2)) {
        return -1;
    }

    let b1 = Boxed { tag: true, pair: Pair { a: 3, b: -0.0 } };
    let b2 = Boxed { tag: true, pair: Pair { a: 3, b: 0.0 } };
    let b3 = Boxed { tag: false, pair: Pair { a: 3, b: 0.0 } };
    if (!(b1 == b2) || (b1 != b2)) {
        return -2;
    }
    if ((b1 == b3) || !(b1 != b3)) {
        return -3;
    }

    let nan_val = 0.0 / 0.0;
    let p_nan1 = Pair { a: 1, b: nan_val };
    let p_nan2 = Pair { a: 1, b: nan_val };
    if ((p_nan1 == p_nan2) || !(p_nan1 != p_nan2)) {
        return -4;
    }
    return 1;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    CodeGenerator::new()
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: `test_equality` returns `i32`.
            unsafe {
                assert_eq!(jit.call_0::<i32>("test_equality")?, 1);
            }
            Ok(())
        })
        .expect("struct equality JIT test should succeed");
}

/// Verifies constructors, parameter properties, field defaults, default arguments, mutating/static methods, static fields, and `this` value return.
#[test]
fn test_struct_constructors_param_props_methods_and_statics() {
    let src = r#"
struct Counter {
    static total_created: int = 10;
    prefix: int = 100;

    constructor(public value: int, readonly step: int = 2) {
        Counter.total_created += 1;
        this.value += this.prefix;
    }

    public inc(times: int = 1): void {
        this.value += this.step * times;
    }

    public clone_self(): Counter {
        return this;
    }

    public sum(): int {
        return this.value + this.step;
    }

    public static get_total(): int {
        return Counter.total_created;
    }
}

struct Holder {
    counter: Counter;
}

function make_counter(v: int): Counter {
    return new Counter(v);
}

function make_holder(v: int): Holder {
    return Holder { counter: new Counter(v, 5) };
}

function bump_via_ref(c: &Counter): void {
    c.inc(3);
}

function test_all(): int {
    // `total_created` starts at 10 via `__incolith_module_init`.
    let c1 = new Counter(5);
    // `c1.value` = 105, `c1.step` = 2, `total_created` = 11.
    c1.inc();
    // `c1.value` = 107.
    let copy = c1.clone_self();
    copy.inc(2);
    // `copy.value` = 111, `c1.value` must remain 107.
    if (c1.value != 107 || copy.value != 111) {
        return -1;
    }

    bump_via_ref(&c1);
    // `c1.value` = 107 + 2 * 3 = 113.
    if (c1.value != 113) {
        return -2;
    }

    // R-value receiver method calls (must spill temporary and NOT fail).
    let r1 = make_counter(1).sum();
    // `make_counter(1)`: value=101, step=2 => sum()=103; `total_created` = 12.
    let r2 = make_holder(2).counter.sum();
    // `make_holder(2)`: value=102, step=5 => sum()=107; `total_created` = 13.
    if (r1 != 103 || r2 != 107) {
        return -3;
    }

    if (Counter.get_total() != 13) {
        return -4;
    }
    return c1.sum() + Counter.get_total();
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);

    // Also verify the `incolith_sema` feedback contracts directly.
    let entry = sema_out.model.entry_module().unwrap();
    let counter_sym = sema_out
        .model
        .symbols
        .lookup(entry.root_scope, "Counter")
        .unwrap();
    let field_names: Vec<String> = match &sema_out.model.symbols.get(counter_sym).kind {
        SymbolKind::Struct { fields, .. } => fields
            .iter()
            .map(|&fid| sema_out.model.symbols.get(fid).name.clone())
            .collect(),
        other => panic!("expected SymbolKind::Struct, got {other:?}"),
    };
    assert_eq!(field_names, vec!["prefix", "value", "step"]);

    CodeGenerator::new()
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: `test_all` returns `i32`.
            unsafe {
                jit.run_module_init()?;
                // `c1.sum()` = 113 + 2 = 115; `Counter.get_total()` = 13 => 128.
                assert_eq!(jit.call_0::<i32>("test_all")?, 128);
            }
            Ok(())
        })
        .expect("struct constructor, param props, methods, and statics should succeed");
}

/// Verifies that MVP-excluded struct features emit `E6001` cleanly with valid source spans.
#[test]
fn test_unsupported_struct_features_emit_e6001() {
    let cases = [
        ("struct Pair<T> { a: T; b: T; }\n", "generic struct"),
        (
            "interface I { foo(): void; }\nstruct S implements I { foo(): void {} }\n",
            "struct implements",
        ),
        (
            "#[repr(packed)]\nstruct Packed { a: byte; b: int; }\n",
            "repr(packed)",
        ),
        (
            "class C {}\nfunction f(): void { let c = new C(); }\n",
            "new class",
        ),
        ("struct Named { s: string; }\n", "struct with string field"),
        (
            "function f(): void { struct Local { x: int; } }\n",
            "local struct",
        ),
    ];

    for (src, label) in cases {
        let (_sources, fid, program, sema_out) = analyze_source(src);
        let err = compile_to_ir(&program, &sema_out.model)
            .expect_err(&format!("{label} should emit E6001 in codegen MVP"));
        assert_eq!(
            err.code,
            CodegenErrorCode::UnsupportedFeature,
            "unexpected error for {label}: {err:?}"
        );
        assert_eq!(err.file_id, Some(fid));
        let span = err
            .span
            .expect("E6001 for struct feature must carry a source span");
        assert!(!span.is_dummy(), "span for {label} must not be dummy");
    }
}

/// Verifies caller `this` works in explicit args, is isolated during callee default arg evaluation, and stays intact afterward.
#[test]
fn test_method_call_with_this_arg_and_trailing_default() {
    let src = r#"
struct Accum {
    public base: int;

    constructor(base: int) {
        this.base = base;
    }

    public add_scaled(delta: int, scale: int = delta * 2): int {
        return this.base + delta * scale;
    }
}

struct Driver {
    public step: int;

    constructor(step: int) {
        this.step = step;
    }

    public run(target: Accum): int {
        return target.add_scaled(this.step) + this.step;
    }
}

function test_main(): int {
    let acc = new Accum(100);
    let drv = new Driver(5);
    return drv.run(acc);
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    CodeGenerator::new()
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: `test_main` returns `i32`.
            unsafe {
                jit.run_module_init()?;
                // `acc.add_scaled(5)`: delta=5, scale=10 => 100 + 50 = 150; `+ drv.step (5)` => 155.
                assert_eq!(jit.call_0::<i32>("test_main")?, 155);
            }
            Ok(())
        })
        .expect("method call mixing `this.field` explicit arg and default parameter should JIT");
}

/// Verifies `ctor()`, `static__baz()`, and `A.b` vs `A__static.b` do not collide in LLVM IR or JIT.
#[test]
fn test_mangling_collision_prone_members_jit() {
    let src = r#"
struct Foo {
    public v: int;
    static baz: int = 7;

    constructor(v: int) {
        this.v = v;
    }

    public ctor(): int {
        return this.v + 1;
    }

    public static baz_fn(): int {
        return 20;
    }

    public static__baz_fn(): int {
        return 30;
    }
}

struct A {
    public static b(): int {
        return 40;
    }
}

struct A__static {
    public dummy: int;

    public b(): int {
        return 50;
    }
}

function test_no_collision(): int {
    let f = new Foo(10);
    let a_st = A__static { dummy: 0 };
    return f.ctor() + Foo.baz + Foo.baz_fn() + f.static__baz_fn() + A.b() + a_st.b();
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let out = compile_and_verify(&program, &sema_out.model)
        .expect("collision-prone struct members should verify without LLVM symbol renaming");
    assert!(out.ir.contains("@__ih_s3_Foo_c("));
    assert!(out.ir.contains("@__ih_s3_Foo_m4_ctor("));
    assert!(out.ir.contains("@__ih_s3_Foo_sf3_baz"));
    assert!(out.ir.contains("@__ih_s3_Foo_sm6_baz_fn("));
    assert!(out.ir.contains("@__ih_s3_Foo_m14_static__baz_fn("));
    assert!(out.ir.contains("@__ih_s1_A_sm1_b("));
    assert!(out.ir.contains("@__ih_s9_A__static_m1_b("));

    CodeGenerator::new()
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: `test_no_collision` returns `i32`.
            unsafe {
                jit.run_module_init()?;
                // 11 + 7 + 20 + 30 + 40 + 50 = 158.
                assert_eq!(jit.call_0::<i32>("test_no_collision")?, 158);
            }
            Ok(())
        })
        .expect("collision-prone struct members should JIT without invoking wrong function");
}
