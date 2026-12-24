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

/// Returns `true` if `out` has any error diagnostic whose message or hints contain `needle`.
fn has_error_message_or_hint_containing(out: &SemaOutput, needle: &str) -> bool {
    out.diagnostics().iter().any(|d| {
        d.severity == Severity::Error
            && (d.message.contains(needle) || d.hints.iter().any(|h| h.contains(needle)))
    })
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

/// Verifies HIGH-03: raw pointers and `rawptr` are completely excluded from `Object`
/// assignment, casting, and `Object` method fallback.
#[test]
fn raw_pointers_are_excluded_from_object() {
    let cast_to_rawptr = run_sema(
        r#"
class Boxed {
    value: int;
    constructor(v: int) { this.value = v; }
}
function test(b: Boxed): void {
    let o: Object = b;
    let p: rawptr = o as rawptr;
}
"#,
    );
    assert!(has_error_code(
        &cast_to_rawptr,
        SemaErrorCode::InvalidCastOrOperator
    ));
    assert!(has_error_message_or_hint_containing(
        &cast_to_rawptr,
        "FFI.intoRaw"
    ));

    let cast_from_rawptr = run_sema(
        r#"
function test(p: rawptr): void {
    let o: Object = p as Object;
}
"#,
    );
    assert!(has_error_code(
        &cast_from_rawptr,
        SemaErrorCode::InvalidCastOrOperator
    ));

    let assign_typed_ptr = run_sema(
        r#"
function test(p: *int): void {
    let o: Object = p;
}
"#,
    );
    assert!(has_error_code(
        &assign_typed_ptr,
        SemaErrorCode::TypeMismatch
    ));

    let assign_rawptr = run_sema(
        r#"
function test(p: rawptr): void {
    let o: Object = p;
}
"#,
    );
    assert!(has_error_code(&assign_rawptr, SemaErrorCode::TypeMismatch));

    let rawptr_method = run_sema(
        r#"
function test(p: rawptr): string {
    return p.toString();
}
"#,
    );
    assert!(rawptr_method.has_errors());
}

/// Verifies MED-01: generic class inheritance substitutes type arguments through
/// compound container types such as `T[]` and `Box<T>`.
#[test]
fn generic_inheritance_with_compound_type_args() {
    let ok = run_sema(
        r#"
class Box<T> {
    item: T;
    constructor(item: T) { this.item = item; }
}
class Base<U> {
    data: U;
    constructor(data: U) { this.data = data; }
}
class ArrayChild<T> extends Base<T[]> {
    constructor(data: T[]) { super(data); }
}
class BoxChild<T> extends Base<Box<T>> {
    constructor(data: Box<T>) { super(data); }
}
function acceptArray(b: Base<int[]>): Base<int[]> { return b; }
function acceptBox(b: Base<Box<string>>): Base<Box<string>> { return b; }
function test(a: ArrayChild<int>, c: BoxChild<string>): void {
    let b1: Base<int[]> = acceptArray(a);
    let b2: Base<Box<string>> = acceptBox(c);
    let d1: ArrayChild<int> = b1 as ArrayChild<int>;
    let d2: BoxChild<string> = b2 as BoxChild<string>;
}
"#,
    );
    assert_clean(&ok);

    let mismatch = run_sema(
        r#"
class Base<U> {
    data: U;
    constructor(data: U) { this.data = data; }
}
class ArrayChild<T> extends Base<T[]> {
    constructor(data: T[]) { super(data); }
}
function test(a: ArrayChild<int>): void {
    let bad: Base<string[]> = a;
}
"#,
    );
    assert!(has_error_code(&mismatch, SemaErrorCode::TypeMismatch));
}

/// Verifies MED-02: diagnostic sorting and deduplication on cyclic declarations
/// produce deterministic source-ordered output without duplicate diagnostics.
#[test]
fn diagnostics_are_sorted_and_deduplicated() {
    let out = run_sema(
        r#"
type B = A;
type A = B;
"#,
    );
    assert!(has_error_code(&out, SemaErrorCode::CyclicTypeAlias));
    let diags = out.diagnostics();
    for pair in diags.windows(2) {
        assert_ne!(
            pair[0], pair[1],
            "duplicate diagnostic found: {:?}",
            pair[0]
        );
        let start_a = pair[0].labels.first().map_or(0, |l| l.span.start);
        let start_b = pair[1].labels.first().map_or(0, |l| l.span.start);
        assert!(
            start_a <= start_b,
            "diagnostics not sorted by span: {:?} before {:?}",
            pair[0],
            pair[1]
        );
    }
}

/// Verifies MED-03 and Rust-style limited `T -> Option<T>` lifting:
/// optional `?` params normalize to `Option<T>`, omit to `None`, allow lifting at
/// call sites only, and forbid normal `Option<T>` lifting or `?` + default/ordering mistakes.
#[test]
fn optional_params_and_limited_option_lifting() {
    let ok = run_sema(
        r#"
function addOpt(a: int, b?: int): int {
    let copy: int? = b;
    switch (copy) {
        case Some(v): return a + v;
        case None: return a;
    }
}
function test(): void {
    let r1: int = addOpt(1);
    let r2: int = addOpt(1, 2);
    let r3: int = addOpt(1, null);
    let r4: int = addOpt(1, None);
    let r5: int = addOpt(1, Some(3));
    let x: int? = Some(42);
    let y: int? = None;
}
"#,
    );
    assert_clean(&ok);

    let bad_arg = run_sema(
        r#"
function addOpt(a: int, b?: int): int { return a; }
function test(): void {
    let r: int = addOpt(1, "bad");
}
"#,
    );
    assert!(has_error_code(&bad_arg, SemaErrorCode::TypeMismatch));

    let opt_with_default = run_sema(
        r#"
function bad(a?: int = 1): void {}
"#,
    );
    assert!(has_error_code(
        &opt_with_default,
        SemaErrorCode::InvalidDeclaration
    ));

    let req_after_opt = run_sema(
        r#"
function bad(a?: int, b: int): void {}
"#,
    );
    assert!(has_error_code(
        &req_after_opt,
        SemaErrorCode::InvalidDeclaration
    ));

    let no_lift_in_let = run_sema(
        r#"
function test(): void {
    let x: int? = 42;
}
"#,
    );
    assert!(has_error_code(&no_lift_in_let, SemaErrorCode::TypeMismatch));
}

/// Verifies MED-04: direct reassignment or increment/decrement on `this` is forbidden
/// in both `class` and `struct`, while mutating `this.field` remains allowed.
#[test]
fn direct_this_reassignment_is_forbidden() {
    let ok = run_sema(
        r#"
struct Counter {
    value: int;
    inc(delta: int): void {
        this.value = this.value + delta;
    }
}
class Box {
    value: int;
    constructor(v: int) { this.value = v; }
    setValue(v: int): void { this.value = v; }
}
"#,
    );
    assert_clean(&ok);

    for src in [
        r#"
struct Counter {
    value: int;
    replace(other: Counter): void {
        this = other;
    }
}
"#,
        r#"
class Box {
    value: int;
    constructor(v: int) { this.value = v; }
    replace(other: Box): void {
        this = other;
    }
}
"#,
        r#"
struct Counter {
    value: int;
    bump(): void {
        this++;
    }
}
"#,
    ] {
        let parsed = parse(src);
        assert!(
            parsed.has_errors(),
            "parser should reject direct `this` mutation:\n{}",
            src
        );
        let out = analyze(&parsed.program, FileId::new(0));
        assert!(has_error_code(&out, SemaErrorCode::InvalidCastOrOperator));
    }
}

/// Verifies MED-05 and LOW-01: ternary `else` branch errors do not leak the `then` branch
/// type, and shorthand struct fields cannot name a type directly.
#[test]
fn ternary_else_error_and_shorthand_type_rejection() {
    let ternary_err = run_sema(
        r#"
function test(cond: bool): void {
    let x = cond ? 1 : missingVar;
}
"#,
    );
    assert!(ternary_err.has_errors());
    assert!(!has_error_code(&ternary_err, SemaErrorCode::TypeMismatch));

    let shorthand_type = run_sema(
        r#"
struct Holder {
    Point: int;
}
struct Point {
    x: int;
}
function test(): void {
    let h = Holder { Point };
}
"#,
    );
    assert!(shorthand_type.has_errors());
}

/// Verifies Phase 4.1 structural interface conformance for classes, structs, primitives,
/// index signatures, recursive interfaces, accessors, and variance rules.
#[test]
fn structural_interface_conformance_and_variance() {
    let ok = run_sema(
        r#"
interface Printable {
    toString(): string;
}
interface Named extends Printable {
    readonly name: string;
}
interface Reader {
    readonly value: int;
}
interface StringDict {
    [key: string]: double?;
}
interface StrictStringDict {
    [key: string]: double;
}
interface ListNode {
    head: int;
    nextNode(): ListNode;
}
class Person {
    readonly name: string;
    #id: int;
    constructor(name: string, id: int) {
        this.name = name;
        this.#id = id;
    }
    get value(): int { return this.#id; }
    toString(): string { return this.name; }
}
struct Point {
    readonly name: string;
    toString(): string { return this.name; }
}
class Animal {
    kind(): string { return "animal"; }
}
class Dog extends Animal {
    bark(): string { return "woof"; }
}
interface Handler {
    handle(d: Dog): Animal;
}
class BroadHandler {
    handle(a: Animal): Dog { return new Dog(); }
}
class RecNode {
    head: int;
    constructor(head: int) {
        this.head = head;
    }
    nextNode(): RecNode { return this; }
}
function show(p: Printable): string { return p.toString(); }
function readNamed(n: Named): string { return n.name; }
function readVal(r: Reader): int { return r.value; }
function acceptNode(n: ListNode): int { return n.head; }
function acceptDict(d: StringDict): double { return 1.0; }
function broadFn(a: Animal): Dog { return new Dog(); }
function test(p: Person, pt: Point, h: BroadHandler, r: RecNode, d: Map<string, double>): void {
    let n: int = 42;
    let s1: string = show(p);
    let s2: string = show(pt);
    let s3: string = show(n);
    let s3f: string = show(1.5);
    let s4: string = show([1, 2, 3]);
    let s5: string = readNamed(p);
    let s6: string = readNamed(pt);
    let v1: int = readVal(p);
    let fnRef: Handler = h;
    let h1: int = acceptNode(r);
    let d1: double = acceptDict(d);
    let fnCov: (d: Dog) => Animal = broadFn;
}
"#,
    );
    assert_clean(&ok);

    let failures = run_sema(
        r#"
interface MutableVal {
    value: int;
}
class ReadonlyVal {
    readonly value: int;
    constructor(v: int) { this.value = v; }
}
class GetOnlyVal {
    get value(): int { return 1; }
}
class PrivateMethod {
    private toString(): string { return "secret"; }
}
interface Printable {
    toString(): string;
}
interface StrictStringDict {
    [key: string]: double;
}
function needMut(m: MutableVal): void {}
function needPrint(p: Printable): void {}
function needStrictDict(d: StrictStringDict): void {}
function retInt(): int { return 42; }
function test(r: ReadonlyVal, g: GetOnlyVal, pm: PrivateMethod, d: Map<string, double>): void {
    needMut(r);
    needMut(g);
    needPrint(pm);
    needStrictDict(d);
    let badVoid: () => void = retInt;
}
"#,
    );
    assert!(has_error_code(
        &failures,
        SemaErrorCode::InterfaceConformanceError
    ));
    assert!(has_error_code(&failures, SemaErrorCode::TypeMismatch));
}

/// Verifies Rust-style Object Safety: interfaces mentioning `Self` or generic methods
/// are valid in `<T extends I>` and `implements`, but rejected as dynamic types.
#[test]
fn interface_object_safety_enforcement() {
    let ok = run_sema(
        r#"
interface Comparable {
    compareTo(other: Self): int;
}
interface Mapper {
    map<U>(f: (x: int) => U): U;
}
class Score implements Comparable {
    value: int;
    constructor(value: int) { this.value = value; }
    compareTo(other: Score): int { return this.value - other.value; }
}
function maxOf<T extends Comparable>(a: T, b: T): T {
    if (a.compareTo(b) >= 0) {
        return a;
    }
    return b;
}
function test(): int {
    let a = new Score(10);
    let b = new Score(20);
    return maxOf<Score>(a, b).value;
}
"#,
    );
    assert_clean(&ok);

    let dynamic_self_var = run_sema(
        r#"
interface Comparable {
    compareTo(other: Self): int;
}
function test(x: Comparable): void {
    let arr: Comparable[] = [];
}
"#,
    );
    assert!(has_error_code(
        &dynamic_self_var,
        SemaErrorCode::InterfaceConformanceError
    ));

    let dynamic_generic_method = run_sema(
        r#"
interface Mapper {
    map<U>(f: (x: int) => U): U;
}
function test(v: Object): void {
    let m = v as Mapper;
}
"#,
    );
    assert!(has_error_code(
        &dynamic_generic_method,
        SemaErrorCode::InterfaceConformanceError
    ));
}

/// Verifies explicit `implements` checking and `class` override compatibility
/// (covariant return, contravariant parameters, visibility narrowing, kind clash, readonly).
#[test]
fn implements_and_class_override_checks() {
    let ok = run_sema(
        r#"
interface Printable {
    toString(): string;
}
class Animal {
    readonly tag: string;
    constructor(tag: string) { this.tag = tag; }
    protected cloneAnimal(): Animal { return new Animal(this.tag); }
    accept(a: Animal): Animal { return a; }
}
class Dog extends Animal implements Printable {
    readonly tag: string;
    constructor(tag: string) {
        super(tag);
        this.tag = tag;
    }
    public cloneAnimal(): Dog { return new Dog(this.tag); }
    accept(o: Object): Dog { return new Dog("dog"); }
    toString(): string { return this.tag; }
}
struct Tag implements Printable {
    label: string;
    toString(): string { return this.label; }
}
"#,
    );
    assert_clean(&ok);

    let bad_implements = run_sema(
        r#"
interface Drawable {
    draw(): void;
}
struct Broken implements Drawable {
    x: int;
}
"#,
    );
    assert!(has_error_code(
        &bad_implements,
        SemaErrorCode::InterfaceConformanceError
    ));

    let bad_override_sig = run_sema(
        r#"
class Base {
    compute(x: int): string { return "ok"; }
}
class Sub extends Base {
    compute(x: string): string { return x; }
}
"#,
    );
    assert!(has_error_code(
        &bad_override_sig,
        SemaErrorCode::TypeMismatch
    ));

    let narrowing_vis = run_sema(
        r#"
class Base {
    public greet(): string { return "hi"; }
}
class Sub extends Base {
    protected greet(): string { return "shh"; }
}
"#,
    );
    assert!(has_error_code(
        &narrowing_vis,
        SemaErrorCode::InvalidDeclaration
    ));

    let readonly_override_by_mutable = run_sema(
        r#"
class Base {
    count: int;
    constructor(c: int) { this.count = c; }
}
class Sub extends Base {
    readonly count: int;
    constructor(c: int) {
        super(c);
        this.count = c;
    }
}
"#,
    );
    assert!(has_error_code(
        &readonly_override_by_mutable,
        SemaErrorCode::InvalidDeclaration
    ));
}

/// Verifies `public`/`protected`/`private`/`#private` access enforcement, `readonly`
/// assignment boundaries, and `get`/`set` accessor read/write permissions.
#[test]
fn member_visibility_readonly_and_accessor_permissions() {
    let ok = run_sema(
        r#"
class Base {
    public pubVal: int;
    protected protVal: int;
    private privVal: int;
    #hardPriv: int;
    readonly baseRo: int;
    static #secretCount: int = 0;

    constructor(v: int) {
        this.pubVal = v;
        this.protVal = v;
        this.privVal = v;
        this.#hardPriv = v;
        this.baseRo = v;
        Base.#secretCount = Base.#secretCount + 1;
    }

    protected helper(): int { return this.privVal + this.#hardPriv; }
    get prop(): int { return this.#hardPriv; }
    protected set prop(v: int) { this.#hardPriv = v; }
}
class Sub extends Base {
    readonly subRo: int;
    constructor(v: int) {
        super(v);
        this.subRo = v;
    }
    readOwn(other: Sub): int {
        this.prop = 10;
        return this.protVal + other.protVal + this.helper() + this.prop;
    }
}
"#,
    );
    assert_clean(&ok);

    let prot_on_base_in_sub = run_sema(
        r#"
class Base {
    protected protVal: int;
    constructor(v: int) { this.protVal = v; }
}
class Sub extends Base {
    constructor(v: int) { super(v); }
    sneak(b: Base): int { return b.protVal; }
}
"#,
    );
    assert!(has_error_code(
        &prot_on_base_in_sub,
        SemaErrorCode::InaccessibleMember
    ));

    let private_access = run_sema(
        r#"
class Secret {
    #pin: int;
    private code: int;
    private constructor(p: int) {
        this.#pin = p;
        this.code = p;
    }
    static make(p: int): Secret { return new Secret(p); }
}
function test(): void {
    let s = new Secret(1);
    let a = s.#pin;
    let b = s.code;
}
"#,
    );
    assert!(has_error_code(
        &private_access,
        SemaErrorCode::InaccessibleMember
    ));

    let derived_ctor_base_ro = run_sema(
        r#"
class Base {
    readonly id: int;
    constructor(id: int) { this.id = id; }
}
class Sub extends Base {
    constructor(id: int) {
        super(id);
        this.id = 99;
    }
}
"#,
    );
    assert!(has_error_code(
        &derived_ctor_base_ro,
        SemaErrorCode::ImmutableMutation
    ));

    let compound_write_only_or_private_setter = run_sema(
        r#"
class Box {
    #x: int;
    constructor(x: int) { this.#x = x; }
    get val(): int { return this.#x; }
    private set val(v: int) { this.#x = v; }
    private get hidden(): int { return this.#x; }
    set hidden(v: int) { this.#x = v; }
}
function test(b: Box): void {
    b.val += 1;
    b.hidden += 1;
}
"#,
    );
    assert!(has_error_code(
        &compound_write_only_or_private_setter,
        SemaErrorCode::InaccessibleMember
    ));
}
