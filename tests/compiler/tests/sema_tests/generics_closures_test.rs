// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Integration tests for Phase 4 Stage 3: generics, type constraints, generic enum inference,
//! two-phase higher-order inference, arrow functions, closure captures, and Prelude Tier 1 completion.

use incolith_ast::{DeclKind, ExprKind, SourceElement, StmtKind};
use incolith_diag::{FileId, Severity};
use incolith_parse::parse;
use incolith_sema::{analyze, CaptureMode, CaptureTarget, SemaErrorCode, SemaOutput, SymbolKind, Ty};

/// Parses `src` and runs `incolith_sema::analyze` on the resulting program.
fn run_sema(src: &str) -> SemaOutput {
    let parsed = parse(src);
    assert!(
        !parsed.has_errors(),
        "unexpected parse errors in test input:\n{:?}",
        parsed.errors
    );
    analyze(&parsed.program, FileId::new(0))
}

/// Returns `true` if `out` contains an error diagnostic matching `code`.
fn has_error_code(out: &SemaOutput, code: SemaErrorCode) -> bool {
    out.diagnostics()
        .iter()
        .any(|d| d.severity == Severity::Error && d.code == Some(code.as_str()))
}

/// Asserts zero errors and verifies all recorded `node_types` and `generic_instantiations` are fully resolved.
fn assert_clean_and_complete(out: &SemaOutput, src: &str) {
    assert!(
        !out.has_errors(),
        "expected clean analysis, got diagnostics:\n{:?}",
        out.diagnostics()
    );
    let entry = out.model.entry_module().expect("entry module must exist");
    for (idx, ty_opt) in entry.node_types().iter().enumerate() {
        if let Some(ty) = ty_opt {
            assert!(
                !out.model.types.contains_unresolved(*ty),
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

    let parsed = parse(src);
    for elem in &parsed.program.elements {
        if let SourceElement::Decl(d) = elem {
            if let Some(args) = entry.generic_instantiation(d.id) {
                for &arg in args {
                    assert!(!out.model.types.contains_unresolved(arg));
                }
            }
        }
    }
}

/// Recursively collects all `ArrowFunction` AST node IDs in `src` in source order.
fn collect_arrow_node_ids(src: &str) -> Vec<incolith_ast::NodeId> {
    fn visit_expr(e: &incolith_ast::Expr, out: &mut Vec<incolith_ast::NodeId>) {
        match &e.kind {
            ExprKind::ArrowFunction(a) => {
                out.push(e.id);
                match &a.body {
                    incolith_ast::ArrowBody::Expr(inner) => visit_expr(inner, out),
                    incolith_ast::ArrowBody::Block(b) => visit_block(b, out),
                }
            }
            ExprKind::Parenthesized(inner) => visit_expr(inner, out),
            ExprKind::Call { callee, args, .. } => {
                visit_expr(callee, out);
                for arg in args {
                    visit_expr(&arg.expr, out);
                }
            }
            ExprKind::Binary { left, right, .. }
            | ExprKind::Assign {
                target: left,
                value: right,
                ..
            } => {
                visit_expr(left, out);
                visit_expr(right, out);
            }
            ExprKind::Member { target, .. } => visit_expr(target, out),
            ExprKind::Array(elems) => {
                for el in elems {
                    visit_expr(&el.expr, out);
                }
            }
            _ => {}
        }
    }

    fn visit_block(b: &incolith_ast::Block, out: &mut Vec<incolith_ast::NodeId>) {
        for s in &b.statements {
            visit_stmt(s, out);
        }
    }

    fn visit_stmt(s: &incolith_ast::Stmt, out: &mut Vec<incolith_ast::NodeId>) {
        match &s.kind {
            StmtKind::Expr(e) => visit_expr(e, out),
            StmtKind::Return(r) => {
                if let Some(v) = &r.value {
                    visit_expr(v, out);
                }
            }
            StmtKind::Variable(vs) => {
                for vd in &vs.declarations {
                    if let Some(init) = &vd.init {
                        visit_expr(init, out);
                    }
                }
            }
            StmtKind::Block(b) => visit_block(b, out),
            StmtKind::If(i) => {
                visit_expr(&i.condition, out);
                visit_stmt(&i.then_branch, out);
                if let Some(eb) = &i.else_branch {
                    visit_stmt(eb, out);
                }
            }
            _ => {}
        }
    }

    let parsed = parse(src);
    let mut out = Vec::new();
    for elem in &parsed.program.elements {
        match elem {
            SourceElement::Decl(d) => match &d.kind {
                DeclKind::Function(f) => {
                    if let Some(b) = &f.body {
                        visit_block(b, &mut out);
                    }
                }
                DeclKind::Class(c) => {
                    for m in &c.members {
                        match m {
                            incolith_ast::ClassMember::Method(method) => {
                                visit_block(&method.body, &mut out);
                            }
                            incolith_ast::ClassMember::Constructor(ctor) => {
                                visit_block(&ctor.body, &mut out);
                            }
                            _ => {}
                        }
                    }
                }
                DeclKind::Struct(s) => {
                    for m in &s.members {
                        if let incolith_ast::StructMember::Method(method) = m {
                            visit_block(&method.body, &mut out);
                        }
                    }
                }
                _ => {}
            },
            SourceElement::Stmt(s) => visit_stmt(s, &mut out),
            _ => {}
        }
    }
    out
}

/// Verifies generic definitions, type argument inference on `new`/`struct`/calls, constraints (`T extends Bound`),
/// F-bounded polymorphism, cross-parameter bounds (`<T, U extends T>`), class bounds, and default type parameters.
#[test]
fn generics_inference_bounds_and_defaults() {
    let ok_src = r#"
interface Comparable {
    compareTo(other: Self): int;
}
interface Ordered<T> {
    lessThan(other: T): bool;
}

class Score implements Comparable, Ordered<Score> {
    value: int;
    constructor(v: int) { this.value = v; }
    compareTo(other: Score): int { return this.value - other.value; }
    lessThan(other: Score): bool { return this.value < other.value; }
}

class Stack<T> {
    private items: Array<T>;
    constructor() {
        this.items = new Array<T>();
    }
    push(item: T): void { this.items.push(item); }
    pop(): T? { return this.items.pop(); }
}

struct Pair<T, U = T> {
    first: T;
    second: U;
}

class Animal { name: string = "a"; }
class Dog extends Animal { bark(): int { return 1; } }

function identity<T>(value: T): T { return value; }
function maxCmp<T extends Comparable>(a: T, b: T): T {
    return a.compareTo(b) >= 0 ? a : b;
}
function minOrdered<T extends Ordered<T>>(a: T, b: T): T {
    return a.lessThan(b) ? a : b;
}
function makeAnimalPair<T, U extends T>(a: T, b: U): Pair<T, U> {
    return Pair { first: a, second: b };
}
function petAnimal<T extends Animal>(a: T): string {
    return a.name;
}
function emptyOrDefault<T = int>(): Stack<T> {
    return new Stack();
}

function test(): void {
    let a = identity(10);
    let b: int = identity(10);
    let s = identity("hello");
    let st: Stack<int> = new Stack();
    st.push(1);
    let p1 = Pair { first: 10, second: "point" };
    let p2: Pair<int> = Pair { first: 1, second: 2 };
    let s1 = new Score(10);
    let s2 = new Score(20);
    let top = maxCmp(s1, s2);
    let low = minOrdered(s1, s2);
    let ap = makeAnimalPair(new Animal(), new Dog());
    let pet = petAnimal(new Dog());
    let defStack = emptyOrDefault();
    defStack.push(42);
}
"#;
    let out = run_sema(ok_src);
    assert_clean_and_complete(&out, ok_src);

    let entry = out.model.entry_module().unwrap();
    let scope = entry.root_scope;
    let def_stack = out.model.symbols.lookup(scope, "defStack");
    // Local variables are inside `test`'s scope; verify `generic_instantiations` has concrete entries.
    assert!(def_stack.is_none());
    let parsed = parse(ok_src);
    let test_body = parsed
        .program
        .elements
        .iter()
        .find_map(|elem| match elem {
            SourceElement::Decl(d) => match &d.kind {
                DeclKind::Function(f) if f.name.as_str() == "test" => f.body.as_ref(),
                _ => None,
            },
            _ => None,
        })
        .expect("function `test` must exist");

    // Verify every generic initializer inside `test()` records concrete, fully resolved type arguments.
    let mut found_concrete_inst = 0usize;
    for stmt in &test_body.statements {
        let StmtKind::Variable(vs) = &stmt.kind else {
            continue;
        };
        let Some(init) = &vs.declarations[0].init else {
            continue;
        };
        let Some(args) = entry.generic_instantiation(init.id) else {
            continue;
        };
        assert!(!args.is_empty());
        for &arg in args {
            assert!(!out.model.types.contains_unresolved(arg));
        }
        found_concrete_inst += 1;
    }
    assert!(found_concrete_inst >= 8);
}

/// Verifies generic bound violations (Pass 2, Pass 3, deferred `{integer}`, cyclic constraints, self/invalid defaults, and arity errors).
#[test]
fn generic_constraint_and_cycle_errors() {
    let bad_pass2 = run_sema(
        r#"
interface Comparable { compareTo(other: Self): int; }
class SortedBox<T extends Comparable> { val: T; constructor(v: T) { this.val = v; } }
class Wrapper<U> { b: SortedBox<U>; constructor(b: SortedBox<U>) { this.b = b; } }
"#,
    );
    assert!(has_error_code(
        &bad_pass2,
        SemaErrorCode::GenericArgumentError
    ));

    let bad_pass3_deferred = run_sema(
        r#"
interface Comparable { compareTo(other: Self): int; }
function maxCmp<T extends Comparable>(a: T, b: T): T {
    return a.compareTo(b) >= 0 ? a : b;
}
function test(): void {
    let x = maxCmp(1, 2);
}
"#,
    );
    assert!(has_error_code(
        &bad_pass3_deferred,
        SemaErrorCode::GenericArgumentError
    ));

    let cyclic_bounds = run_sema(
        r#"
function badCycle<T extends U, U extends T>(a: T, b: U): void {}
"#,
    );
    assert!(has_error_code(
        &cyclic_bounds,
        SemaErrorCode::GenericArgumentError
    ));

    let bad_default_bound = run_sema(
        r#"
interface Comparable { compareTo(other: Self): int; }
class BadDefault<T extends Comparable = int> { v: T; constructor(v: T) { this.v = v; } }
"#,
    );
    assert!(has_error_code(
        &bad_default_bound,
        SemaErrorCode::GenericArgumentError
    ));

    let self_ref_default = run_sema(
        r#"
struct SelfDef<T = T> { v: T; }
"#,
    );
    assert!(has_error_code(
        &self_ref_default,
        SemaErrorCode::GenericArgumentError
    ));

    let non_generic_args = run_sema(
        r#"
function f(x: int): int { return x; }
function test(): int { return f<int>(1); }
"#,
    );
    assert!(has_error_code(
        &non_generic_args,
        SemaErrorCode::GenericArgumentError
    ));

    let cross_param_violation = run_sema(
        r#"
class Animal {}
class Dog extends Animal {}
function pair<T, U extends T>(a: T, b: U): void {}
function test(): void { pair<Dog, Animal>(new Dog(), new Animal()); }
"#,
    );
    assert!(has_error_code(
        &cross_param_violation,
        SemaErrorCode::GenericArgumentError
    ));
}

/// Verifies generic `enum` variant inference for `Option`, `Result`, and user-defined generic `enum`s.
#[test]
fn generic_enum_variant_inference() {
    let ok_src = r#"
enum Either<L, R> {
    Empty,
    Left(L),
    Right(R),
}

function parseIntLike(flag: bool): Result<int, string> {
    if (flag) {
        return Ok(42);
    }
    return Err("failed");
}

function inferReturnResult(flag: bool) {
    if (flag) {
        return Ok(10);
    }
    return Err("bad");
}

function test(): void {
    let a: int? = Some(5);
    let b: int? = None;
    let c: int? = Option.Some(7);
    let d: int? = Option.None;
    let e: Either<int, string> = Either.Left(1);
    let f: Either<int, string> = Either.Right("ok");
    let g: Either<int, string> = Either.Empty;
    let h = Either.Left<int, string>(99);
    let r = parseIntLike(true);
    let r2 = inferReturnResult(false);
    let u = r.unwrapOr(0);
}
"#;
    let out = run_sema(ok_src);
    assert_clean_and_complete(&out, ok_src);

    let entry = out.model.entry_module().unwrap();
    let infer_fn = out
        .model
        .symbols
        .lookup(entry.root_scope, "inferReturnResult")
        .unwrap();
    let infer_ty = out.model.symbols.get(infer_fn).ty.unwrap();
    if let Ty::Function(f) = out.model.types.get(infer_ty) {
        assert!(matches!(
            out.model.types.get(f.ret),
            Ty::Named { symbol, type_args }
                if *symbol == out.model.prelude.result
                    && type_args == &[out.model.types.f64(), out.model.types.string()]
        ));
    } else {
        panic!("expected Function type for inferReturnResult");
    }

    let missing_err_ctx = run_sema(
        r#"
function test(): void {
    let bad = Ok(10);
}
"#,
    );
    assert!(has_error_code(
        &missing_err_ctx,
        SemaErrorCode::CannotInferWithoutContext
    ));

    let missing_none_ctx = run_sema(
        r#"
function test(): void {
    let bad = None;
}
"#,
    );
    assert!(has_error_code(
        &missing_none_ctx,
        SemaErrorCode::CannotInferWithoutContext
    ));
}

/// Verifies two-phase higher-order inference (`map`, reversed argument order) and contextual generic function values.
#[test]
fn two_phase_higher_order_and_contextual_fn_values() {
    let ok_src = r#"
function apply<T, U>(val: T, f: (x: T) => U): U {
    return f(val);
}
function applyRev<T, U>(f: (x: T) => U, val: T): U {
    return f(val);
}
function id<T>(x: T): T { return x; }
function toLabel<T>(x: T): string { return `${x}`; }

function test(ro: readonly int[]): void {
    let nums = [1, 2, 3];
    let doubled = nums.map((x) => x * 2);
    let labels = ro.map((x) => x.toString());
    let labels2 = ro.map(toLabel);
    let r1: int = apply(10, (x) => x + 1);
    let r2: int = applyRev((x) => x + 1, 10);
    let f: (x: int) => int = id;
    let r3: int = f(5);
}
"#;
    let out = run_sema(ok_src);
    assert_clean_and_complete(&out, ok_src);

    let bad_bare_generic = run_sema(
        r#"
function id<T>(x: T): T { return x; }
function test(): void {
    let f = id;
}
"#,
    );
    assert!(has_error_code(
        &bad_bare_generic,
        SemaErrorCode::CannotInferWithoutContext
    ));
}

/// Verifies arrow function syntax, strict `() => void`, block return inference, generic arrow prohibition, and loop control rejection.
#[test]
fn arrow_functions_strict_void_and_restrictions() {
    let ok_src = r#"
function runVoid(cb: () => void): void { cb(); }

function test(): void {
    let add: (a: int, b: int) => int = (a, b) => a + b;
    let blockFn: (x: int) => int = (x) => {
        if (x > 0) {
            return x;
        }
        return 0;
    };
    let withRest = (head: int, ...tail: int[]): int => head + tail.length;
    let withOpt = (a: int, b?: int): int => a;
    runVoid(() => { let _unused = 1 + 2; });
    let s1 = add(1, 2);
    let s2 = blockFn(-1);
    let s3 = withRest(1, 2, 3);
    let s4 = withOpt(1);
}
"#;
    let out = run_sema(ok_src);
    assert_clean_and_complete(&out, ok_src);

    let strict_void_err = run_sema(
        r#"
function runVoid(cb: () => void): void {}
function test(): void {
    runVoid(() => 42);
}
"#,
    );
    assert!(has_error_code(
        &strict_void_err,
        SemaErrorCode::TypeMismatch
    ));

    let missing_param_ty = run_sema(
        r#"
function test(): void {
    let f = (x) => x + 1;
}
"#,
    );
    assert!(has_error_code(
        &missing_param_ty,
        SemaErrorCode::MissingTypeAnnotation
    ));

    let generic_arrow_err = run_sema(
        r#"
function test(): void {
    let f = <T>(x: T): T => x;
}
"#,
    );
    assert!(has_error_code(
        &generic_arrow_err,
        SemaErrorCode::GenericArgumentError
    ));

    let break_inside_arrow = run_sema(
        r#"
function test(): void {
    while (true) {
        let f: () => void = () => { break; };
    }
}
"#,
    );
    assert!(has_error_code(
        &break_inside_arrow,
        SemaErrorCode::InvalidControlFlowContext
    ));
}

/// Verifies closure capture collection (`ByValue`/`ByRef`, transitive nesting, `this`, `struct` snapshot immutability, `super`).
#[test]
fn closure_captures_and_struct_this_immutability() {
    let ok_src = r#"
function makeCounter(step: int): () => int {
    let count = 0;
    const bias = 10;
    return () => {
        count += step;
        return count + bias;
    };
}

function nested(a: int): () => () => int {
    const b = 2;
    return () => {
        let c = 3;
        return () => a + b + c;
    };
}

function noCapture(): () => int {
    return () => 42;
}

class Base {
    greet(): int { return 1; }
}
class Derived extends Base {
    k: int = 5;
    makeFn(): () => int {
        return () => this.k + super.greet();
    }
}

struct Point {
    x: int;
    y: int;
    reader(): () => int {
        return () => this.x + this.y;
    }
}

function reverseInferInClosure(): int {
    let n = 1;
    let f: () => int = () => n;
    return f();
}
"#;
    let out = run_sema(ok_src);
    assert_clean_and_complete(&out, ok_src);

    let entry = out.model.entry_module().unwrap();
    let arrows = collect_arrow_node_ids(ok_src);
    assert_eq!(arrows.len(), 7);

    // 0: makeCounter arrow captures `count` (ByRef), `step` (ByRef), `bias` (ByValue)
    let c0 = entry.closure_captures(arrows[0]).unwrap();
    assert_eq!(c0.len(), 3);
    assert!(c0.iter().any(|c| {
        matches!(c.target, CaptureTarget::Local(s) if out.model.symbols.get(s).name == "count")
            && c.mode == CaptureMode::ByRef
    }));
    assert!(c0.iter().any(|c| {
        matches!(c.target, CaptureTarget::Local(s) if out.model.symbols.get(s).name == "step")
            && c.mode == CaptureMode::ByRef
    }));
    assert!(c0.iter().any(|c| {
        matches!(c.target, CaptureTarget::Local(s) if out.model.symbols.get(s).name == "bias")
            && c.mode == CaptureMode::ByValue
    }));

    // 1 & 2: nested outer arrow captures `a` and `b`; inner arrow captures `a`, `b`, and `c`
    let c1 = entry.closure_captures(arrows[1]).unwrap();
    assert_eq!(c1.len(), 2);
    let c2 = entry.closure_captures(arrows[2]).unwrap();
    assert_eq!(c2.len(), 3);

    // 3: noCapture arrow captures nothing
    assert!(entry.closure_captures(arrows[3]).unwrap().is_empty());

    // 4: Derived.makeFn captures `This`
    let c4 = entry.closure_captures(arrows[4]).unwrap();
    assert_eq!(c4.len(), 1);
    assert!(matches!(c4[0].target, CaptureTarget::This { .. }));
    assert_eq!(c4[0].mode, CaptureMode::ByValue);

    // 5: Point.reader captures `This` (`ByValue`)
    let c5 = entry.closure_captures(arrows[5]).unwrap();
    assert_eq!(c5.len(), 1);
    assert!(matches!(c5[0].target, CaptureTarget::This { .. }));
    assert_eq!(c5[0].mode, CaptureMode::ByValue);

    let struct_mut_err = run_sema(
        r#"
struct Counter {
    x: int;
    bad(): () => void {
        return () => { this.x = 1; };
    }
}
"#,
    );
    assert!(has_error_code(
        &struct_mut_err,
        SemaErrorCode::ImmutableMutation
    ));

    let struct_ref_err = run_sema(
        r#"
struct Counter {
    x: int;
    bad(): () => void {
        return () => { let p: &int = &this.x; };
    }
}
"#,
    );
    assert!(has_error_code(
        &struct_ref_err,
        SemaErrorCode::ImmutableMutation
    ));

    let super_ctor_err = run_sema(
        r#"
class Base {}
class Derived extends Base {
    constructor() {
        let f: () => void = () => { super(); };
    }
}
"#,
    );
    assert!(has_error_code(
        &super_ctor_err,
        SemaErrorCode::InvalidSelfOrSuper
    ));
}

/// Verifies Prelude Tier 1 completion (`Option`/`Result` methods, `Map`/`ReadonlyMap`, `Disposable`, `console.write`).
#[test]
fn prelude_tier1_completion_methods_and_disposable() {
    let ok_src = r#"
class Resource {
    dispose(): void {}
}

function acceptDisposable(d: Disposable): void {
    d.dispose();
}

function test(): void {
    let o: int? = Some(10);
    let b1: bool = o.isSome();
    let b2: bool = o.isNone();
    let v1: int = o.unwrap();
    let v2: int = o.unwrapOr(0);

    let r: Result<int, string> = Ok(20);
    let b3: bool = r.isOk();
    let b4: bool = r.isErr();
    let v3: int = r.unwrap();

    let m = { "a": 1, "b": 2 };
    m.set("c", 3);
    let hasA: bool = m.has("a");
    let vals = m.values();
    let ro: ReadonlyMap<string, int> = m;
    let hasB: bool = ro.has("b");
    let roVals = ro.values();

    acceptDisposable(new Resource());
    console.write("hi");
    console.write(42);
}
"#;
    let out = run_sema(ok_src);
    assert_clean_and_complete(&out, ok_src);
    let entry = out.model.entry_module().unwrap();
    assert!(matches!(
        out.model.symbols.get(out.model.prelude.disposable).kind,
        SymbolKind::Interface { .. }
    ));
    let _ = entry;
}
