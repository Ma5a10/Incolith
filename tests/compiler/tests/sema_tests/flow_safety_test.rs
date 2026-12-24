// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Tests for Phase 5 Stage 3: definite assignment, flow-sensitive type narrowing,
//! `struct`/anonymous-struct mutating methods (`E3003`), strict second-class borrow
//! escape (`E3007`), local exclusivity (`E3008`), `return` exhaustiveness (`E3005`),
//! and unreachable code warnings (`W1002`).

use incolith_ast::{ExprKind, StmtKind};
use incolith_diag::SourceMap;
use incolith_parse::parse;
use incolith_sema::{analyze, SemaErrorCode, SemaOutput, SymbolId};

/// Parses and runs semantic analysis on `src`, asserting zero parse errors.
fn run_sema(src: &str) -> SemaOutput {
    let mut sources = SourceMap::new();
    let fid = sources.add_file("test.inh", src);
    let parsed = parse(src);
    assert!(
        !parsed.has_errors(),
        "unexpected parse errors: {:?}",
        parsed.to_diagnostics(fid)
    );
    analyze(&parsed.program, fid)
}

/// Asserts that semantic analysis produced zero error-severity diagnostics.
fn assert_no_errors(out: &SemaOutput) {
    assert!(
        !out.has_errors(),
        "expected no errors, got diagnostics: {:?}",
        out.diagnostics()
    );
}

/// Returns `true` if `out` contains at least one diagnostic with `code`.
fn has_code(out: &SemaOutput, code: SemaErrorCode) -> bool {
    out.diagnostics()
        .iter()
        .any(|d| d.code.as_deref() == Some(code.as_str()))
}

/// Counts diagnostics matching `code`.
fn count_code(out: &SemaOutput, code: SemaErrorCode) -> usize {
    out.diagnostics()
        .iter()
        .filter(|d| d.code.as_deref() == Some(code.as_str()))
        .count()
}

/// Finds a symbol by name anywhere in `out`'s symbol table.
fn find_symbol_by_name(out: &SemaOutput, name: &str) -> Option<SymbolId> {
    (0..out.model.symbols.symbol_count())
        .map(|i| SymbolId::new(i as u32))
        .find(|&id| out.model.symbols.get(id).name == name)
}

// ---------------------------------------------------------------------------
// 1. Definite Assignment Analysis (E3001)
// ---------------------------------------------------------------------------

/// Verifies definite assignment across branches, early returns, exhaustive `switch`, `while`, `do..while`, closures, and top-level `let`.
#[test]
fn definite_assignment_positive_and_negative() {
    let ok_src = r#"
enum Color { Red, Blue }

function testOk(flag: bool, c: Color): int {
    let a: int;
    if (flag) {
        a = 1;
    } else {
        a = 2;
    }

    let b: int;
    if (flag) {
        return a;
    } else {
        b = 10;
    }

    let swVal: int;
    switch (c) {
        case Red:
            swVal = 3;
        case Blue:
            swVal = 4;
    }

    let dw: int;
    do {
        dw = 5;
    } while (flag);

    let inferred;
    if (flag) {
        inferred = 10;
    } else {
        inferred = 20;
    }

    return a + b + swVal + dw + (inferred as int);
}

let topVal: int;
topVal = 42;
let topRead: int = topVal;
"#;
    let ok_out = run_sema(ok_src);
    assert_no_errors(&ok_out);

    for (expected_code, bad_src) in [
        // Direct read before assignment.
        (
            SemaErrorCode::UseBeforeAssignment,
            "function f(): int { let x: int; return x; }",
        ),
        // Missing else branch leaves `x` unassigned.
        (
            SemaErrorCode::UseBeforeAssignment,
            "function f(c: bool): int { let x: int; if (c) { x = 1; } return x; }",
        ),
        // `while` (0+ iterations) does not guarantee assignment.
        (
            SemaErrorCode::UseBeforeAssignment,
            "function f(c: bool): int { let x: int; while (c) { x = 1; } return x; }",
        ),
        // `do..while` with `break` before assignment leaves `x` unassigned.
        (
            SemaErrorCode::UseBeforeAssignment,
            "function f(c: bool): int { let x: int; do { if (c) { break; } x = 1; } while (c); return x; }",
        ),
        // Capturing an unassigned `let` in a closure emits E3001 at closure creation.
        (
            SemaErrorCode::UseBeforeAssignment,
            "function f(): void { let x: int; let g = () => x; }",
        ),
        // Top-level uninitialized `let` read before assignment.
        (
            SemaErrorCode::UseBeforeAssignment,
            "let g: int; let h: int = g;",
        ),
        // Conflicting first-assignment types across branches.
        (
            SemaErrorCode::TypeMismatch,
            r#"function f(c: bool): void { let r; if (c) { r = 42; } else { r = "err"; } }"#,
        ),
    ] {
        let out = run_sema(bad_src);
        assert!(
            has_code(&out, expected_code),
            "expected {:?} for `{bad_src}`, got {:?}",
            expected_code,
            out.diagnostics()
        );
    }
}

// ---------------------------------------------------------------------------
// 2. Flow-Sensitive Type Narrowing
// ---------------------------------------------------------------------------

/// Verifies `null`/`None`/`Option.None`/`is`/type guards, logical composition, early return, `while`, ternary, and `node_types` vs `Symbol.ty`.
#[test]
fn type_narrowing_positive_cases_and_side_tables() {
    let ok_src = r#"
class Entity {}
class Player extends Entity {
    playerName: string = "hero";
}

function isPlayer(e: Entity): e is Player {
    return e is Player;
}

function check(opt: string?, opt2: int?, e: Entity, obj: Object): int {
    let total = 0;

    if (opt != null) {
        total += opt.length;
    }
    if (opt != None) {
        total += opt.length;
    }
    if (opt != Option.None) {
        total += opt.length;
    }
    if (opt == null) {
        // false branch stays string?
    } else {
        total += opt.length;
    }

    // Logical composition (`&&`, `||`, `!`) and ternary.
    let cond = opt != null && opt.length > 0;
    if (cond) {}
    let len = opt != null ? opt.length : 0;
    total += len;
    if (!(opt == None) && opt2 != null) {
        total += opt.length + opt2;
    }
    if (opt == null || opt.length == 0) {
        total += 0;
    }

    // `is Type` narrowing on classes and boxed `Object`.
    if (e is Player) {
        total += e.playerName.length;
    }
    if (obj is int) {
        total += obj * 2;
    }

    // User-defined type guard predicate.
    if (isPlayer(e)) {
        total += e.playerName.length;
    }

    // `while` re-checks condition every iteration.
    let cur: string? = opt;
    while (cur != null) {
        total += cur.length;
        cur = null;
    }

    // Compatible reassignment keeps narrowing; `&const` keeps narrowing.
    let ent: Entity = e;
    if (ent is Player) {
        ent = new Player();
        total += ent.playerName.length;
        let _r: &const Entity = &ent;
        total += ent.playerName.length;
    }

    // `const` narrowing is kept inside closures.
    const fixedOpt: string? = opt;
    if (fixedOpt != null) {
        let reader = () => fixedOpt.length;
        total += reader();
    }

    // Early return narrows remainder of function.
    if (opt == null) {
        return total;
    }
    return total + opt.length;
}
"#;
    let out = run_sema(ok_src);
    assert_no_errors(&out);

    // Verify `Symbol.ty` remains declared `string?` while narrowed `Ident` `node_types` holds `string`.
    let side_src = r#"
function inspect(name: string?): int {
    if (name != null) {
        return name.length;
    }
    return 0;
}
"#;
    let mut sources = SourceMap::new();
    let fid = sources.add_file("side.inh", side_src);
    let parsed = parse(side_src);
    assert!(!parsed.has_errors());
    let side_out = analyze(&parsed.program, fid);
    assert_no_errors(&side_out);
    let entry = side_out.model.entry_module().unwrap();
    let name_sym = find_symbol_by_name(&side_out, "name").unwrap();
    let declared_str = side_out.model.types.format_ty(
        side_out.model.symbols.get(name_sym).ty.unwrap(),
        &side_out.model.symbols,
    );
    assert_eq!(declared_str, "string?");

    // Locate `name.length` inside the `if` body and check `name`'s node type is `string`.
    let target_id = extract_first_if_return_member_target(&parsed.program)
        .expect("failed to locate narrowed `name` AST node");
    assert_eq!(
        entry.node_type(target_id),
        Some(side_out.model.types.string())
    );
}

/// Extracts the receiver `NodeId` of the member access returned inside the first `if` branch.
fn extract_first_if_return_member_target(
    program: &incolith_ast::Program,
) -> Option<incolith_ast::NodeId> {
    let incolith_ast::SourceElement::Decl(decl) = program.elements.first()? else {
        return None;
    };
    let incolith_ast::DeclKind::Function(func) = &decl.kind else {
        return None;
    };
    let StmtKind::If(if_stmt) = &func.body.as_ref()?.statements.first()?.kind else {
        return None;
    };
    let StmtKind::Block(then_block) = &if_stmt.then_branch.kind else {
        return None;
    };
    let StmtKind::Return(ret_stmt) = &then_block.statements.first()?.kind else {
        return None;
    };
    let ExprKind::Member { target, .. } = &ret_stmt.value.as_ref()?.kind else {
        return None;
    };
    Some(target.id)
}

/// Verifies narrowing resets on incompatible reassignment, mutable `&x`, loop mutation pre-scan, closure boundary, compound assign, and raw pointers.
#[test]
fn type_narrowing_resets_and_negative_cases() {
    for (expected_code, bad_src) in [
        // Reassigning `null` resets `let` narrowing back to `string?`.
        (
            SemaErrorCode::UndefinedMember,
            "function f(s: string?): int { if (s != null) { s = null; return s.length; } return 0; }",
        ),
        // Reassigning `Entity` resets `Player` narrowing back to `Entity`.
        (
            SemaErrorCode::UndefinedMember,
            "class Entity {} class Player extends Entity { tag: int = 1; } function f(e: Entity): int { if (e is Player) { e = new Entity(); return e.tag; } return 0; }",
        ),
        // Taking mutable `&x` resets `let` narrowing.
        (
            SemaErrorCode::UndefinedMember,
            "function f(s: string?): int { if (s != null) { let _r: &string? = &s; return s.length; } return 0; }",
        ),
        // Loop body reassigning `let` invalidates outer narrowing at loop entry.
        (
            SemaErrorCode::UndefinedMember,
            "function f(s: string?, c: bool): int { if (s != null) { while (c) { let _n = s.length; s = null; } } return 0; }",
        ),
        // Closure drops mutable `let` narrowing.
        (
            SemaErrorCode::UndefinedMember,
            "function f(s: string?): void { if (s != null) { let g = () => s.length; } }",
        ),
        // Compound assignment `+=` on narrowed `int?` fails because `int` is not assignable to `int?`.
        (
            SemaErrorCode::TypeMismatch,
            "function f(x: int?): void { if (x != null) { x += 1; } }",
        ),
        // Raw pointer `!= null` does not narrow to a non-null pointer.
        (
            SemaErrorCode::TypeMismatch,
            "function f(p: *int): int { if (p != null) { let q: int = p; return q; } return 0; }",
        ),
    ] {
        let out = run_sema(bad_src);
        assert!(
            has_code(&out, expected_code),
            "expected {:?} for `{bad_src}`, got {:?}",
            expected_code,
            out.diagnostics()
        );
    }
}

// ---------------------------------------------------------------------------
// 3. Struct & Anonymous Struct Mutating Methods (E3003)
// ---------------------------------------------------------------------------

/// Verifies fixed-point `struct` mutating detection, Deep vs Shallow const, anonymous structs, and `E3003`.
#[test]
fn mutating_methods_fixed_point_shallow_const_and_rvalues() {
    let ok_src = r#"
struct Vec2 {
    x: double;
    y: double;

    lengthSq(): double {
        return this.x * this.x + this.y * this.y;
    }

    add(dx: double, dy: double): void {
        this.x += dx;
        this.y += dy;
    }

    step(): void {
        this.add(1.0, 1.0);
    }

    stepTwice(): void {
        this.step();
    }
}

struct Bag {
    items: int[];

    pushItem(v: int): void {
        this.items.push(v);
    }

    replaceItems(next: int[]): void {
        this.items = next;
    }
}

struct Resource {
    closed: bool = false;
    dispose(): void {
        this.closed = true;
    }
}

function testOk(): double {
    let v = Vec2 { x: 1.0, y: 2.0 };
    v.stepTwice();

    const cv = Vec2 { x: 3.0, y: 4.0 };
    let sq = cv.lengthSq();

    // Shallow const: mutating heap contents through a reference field is non-mutating.
    const bag = Bag { items: [1, 2] };
    bag.pushItem(3);

    // Implicit `using` `.dispose()` is allowed even when `dispose` mutates `this`.
    using _res = Resource { closed: false };

    // Mutable anonymous struct method works on `let`.
    let counter = {
        n: 0,
        inc(): void {
            this.n += 1;
        },
    };
    counter.inc();

    return sq + v.x;
}
"#;
    let ok_out = run_sema(ok_src);
    assert_no_errors(&ok_out);

    let len_sq_sym = find_symbol_by_name(&ok_out, "lengthSq").unwrap();
    let add_sym = find_symbol_by_name(&ok_out, "add").unwrap();
    let step_twice_sym = find_symbol_by_name(&ok_out, "stepTwice").unwrap();
    let push_item_sym = find_symbol_by_name(&ok_out, "pushItem").unwrap();
    let replace_items_sym = find_symbol_by_name(&ok_out, "replaceItems").unwrap();
    assert!(!ok_out.model.is_mutating_method(len_sq_sym));
    assert!(ok_out.model.is_mutating_method(add_sym));
    assert!(ok_out.model.is_mutating_method(step_twice_sym));
    assert!(!ok_out.model.is_mutating_method(push_item_sym));
    assert!(ok_out.model.is_mutating_method(replace_items_sym));

    for bad_src in [
        // `const` struct calling direct mutating method.
        "struct V { x: int; inc(): void { this.x += 1; } } function f(): void { const v = V { x: 0 }; v.inc(); }",
        // `const` struct calling transitive mutating method.
        "struct V { x: int; a(): void { this.x += 1; } b(): void { this.a(); } } function f(): void { const v = V { x: 0 }; v.b(); }",
        // `&const` reference calling mutating method.
        "struct V { x: int; inc(): void { this.x += 1; } } function f(v: &const V): void { v.inc(); }",
        // `*const` pointer calling mutating method via dereference.
        "struct V { x: int; inc(): void { this.x += 1; } } function f(v: *const V): void { (*v).inc(); }",
        // Temporary rvalue calling mutating method.
        "struct V { x: int; inc(): void { this.x += 1; } } function f(): void { V { x: 0 }.inc(); }",
        // Replacing reference field slot on `const` struct.
        "struct Bag { items: int[]; replace(xs: int[]): void { this.items = xs; } } function f(): void { const b = Bag { items: [1] }; b.replace([2]); }",
        // `const` anonymous struct calling mutating method.
        "function f(): void { const c = { n: 0, inc(): void { this.n += 1; } }; c.inc(); }",
        // Temporary anonymous struct calling mutating method.
        "function f(): void { ({ n: 0, inc(): void { this.n += 1; } }).inc(); }",
        // Calling mutating method on `this` inside a closure in a `struct` method.
        "struct V { x: int; inc(): void { this.x += 1; } make(): () => void { return () => { this.inc(); }; } }",
    ] {
        let out = run_sema(bad_src);
        assert!(
            has_code(&out, SemaErrorCode::MutatingMethodOnConst),
            "expected E3003 for `{bad_src}`, got {:?}",
            out.diagnostics()
        );
    }
}

// ---------------------------------------------------------------------------
// 4. Strict Second-Class Borrow Escape Checking (E3007)
// ---------------------------------------------------------------------------

/// Verifies allowed direct local/param/projection borrows and rejects all escaping or embedded borrows (`E3007`).
#[test]
fn second_class_borrow_escape_positive_and_negative() {
    let ok_src = r#"
function acceptRef(r: &int, ro: &const int, sp: Span<int>, rSp: ReadonlySpan<int>): int {
    let sub = sp.sliceView(0, 1);
    let _rsub = rSp.sliceView(0, 1);
    return *r + *ro + sub.length;
}

function acceptCallback(cb: (r: &int) => void, x: int): void {
    let mut_x = x;
    cb(&mut_x);
}
"#;
    assert_no_errors(&run_sema(ok_src));

    for bad_src in [
        // Function returning `&int` or `Span<int>`.
        "function f(r: &int): &int { return r; }",
        "function f(a: int[]): Span<int> { return a.asSpan(); }",
        // Struct / class / interface fields and enum payloads.
        "struct Holder { r: &int; }",
        "class Holder { sp: Span<int>; }",
        "interface View { data: ReadonlySpan<int>; }",
        "enum Wrap { Ref(&int) }",
        // Generic type arguments carrying borrows.
        "function id<T>(x: T): T { return x; } function f(a: int[]): void { let _ = id(a.asSpan()); }",
        "function f(): void { let xs: Option<Span<int>> = None; }",
        // Closure capturing a second-class borrow.
        "function f(sp: Span<int>): void { let g = () => sp.length; }",
        // Top-level borrow variable.
        "let gArr: int[] = [1, 2]; let gSp: Span<int> = gArr.asSpan();",
        // Function type returning a borrow (including inside type aliases).
        "type BadFn = () => &int;",
        "function f(cb: () => Span<int>): void {}",
        // Local composite embeddings (tuple / array / anonymous struct).
        "function f(): void { let a = 1; let b = 2; let _p: [&int, &int] = [&a, &b]; }",
        "function f(): void { let a = 1; let _o = { r: &a }; }",
    ] {
        let out = run_sema(bad_src);
        assert!(
            has_code(&out, SemaErrorCode::ReferenceEscape),
            "expected E3007 for `{bad_src}`, got {:?}",
            out.diagnostics()
        );
    }
}

// ---------------------------------------------------------------------------
// 5. Local Exclusivity & NLL-Style Borrow Checking (E3008)
// ---------------------------------------------------------------------------

/// Verifies same-call aliasing, disjoint `struct` fields, NLL last-use lifetimes, derived views, and loop extension (`E3008`).
#[test]
fn local_borrow_exclusivity_and_nll() {
    let ok_src = r#"
struct Pair { x: int; y: int; }

function readBoth(a: &const int, b: &const int): int { return *a + *b; }
function stepTwo(a: &int, b: &int): void { *a += 1; *b += 1; }

function testOk(): int {
    let p = Pair { x: 1, y: 2 };
    let sum = readBoth(&p.x, &p.x);
    stepTwo(&p.x, &p.y);

    // Disjoint struct field borrow allows mutating sibling field.
    let rx = &p.x;
    p.y = 10;
    *rx = 20;

    // Post-last-use mutation is allowed under NLL.
    let arr: int[] = [1, 2, 3];
    let sp = arr.asSpan();
    let first = sp[0];
    arr.push(first);

    // Immutable borrow allows root reads.
    let ro = arr.asReadonlySpan();
    let snap = arr[0];
    let _len = ro.length;

    return sum + p.x + p.y + snap;
}
"#;
    assert_no_errors(&run_sema(ok_src));

    for bad_src in [
        // Same-call duplicate mutable borrows.
        "function step(a: &int, b: &int): void {} function f(): void { let x = 1; step(&x, &x); }",
        "function mix(a: &int, b: &const int): void {} function f(): void { let x = 1; mix(&x, &x); }",
        "function mix(a: &int, b: &int): void {} function f(arr: int[]): void { mix(&arr[0], &arr[1]); }",
        "function proc(a: Span<int>, b: ReadonlySpan<int>): void {} function f(arr: int[]): void { proc(arr.asSpan(), arr.asReadonlySpan()); }",
        // Mutating receiver + overlapping borrow argument.
        "struct S { x: int; add(other: &const S): void { this.x += other.x; } } function f(): void { let s = S { x: 1 }; s.add(&s); }",
        // NLL: mutable borrow active forbids root read, write, and resize.
        "function f(arr: int[]): void { let sp = arr.asSpan(); let _x = arr[0]; sp[0] = 1; }",
        "function f(arr: int[]): void { let sp = arr.asSpan(); arr.push(sp[0]); }",
        "function f(arr: int[]): void { let sp = arr.asSpan(); arr.pop(); let _ = sp.length; }",
        // NLL: immutable borrow active forbids root write / resize.
        "function f(arr: int[]): void { let ro = arr.asReadonlySpan(); arr.push(4); let _ = ro.length; }",
        // Derived `.sliceView()` keeps root borrowed.
        "function f(arr: int[]): void { let sp = arr.asSpan(); let sub = sp.sliceView(0, 1); arr.push(1); let _ = sub.length; }",
        // Loop lifetime extension keeps `sp` live across loop iterations.
        "function f(arr: int[], c: bool): void { let sp = arr.asSpan(); while (c) { arr.push(1); let _ = sp.length; } }",
    ] {
        let out = run_sema(bad_src);
        assert!(
            has_code(&out, SemaErrorCode::BorrowConflict),
            "expected E3008 for `{bad_src}`, got {:?}",
            out.diagnostics()
        );
    }
}

// ---------------------------------------------------------------------------
// 6. Return Exhaustiveness (E3005) & Unreachable Code Warnings (W1002)
// ---------------------------------------------------------------------------

/// Verifies `E3005` on explicit/inferred/`never` functions, break-free infinite loops, `switch` breaks, and single `W1002` per dead tail.
#[test]
fn return_exhaustiveness_and_unreachable_warnings() {
    let ok_src = r#"
enum Mode { A, B }

function fail(): never {
    while (true) {}
}

function fromIf(c: bool): int {
    if (c) {
        return 1;
    } else {
        return 2;
    }
}

function fromSwitch(m: Mode): int {
    switch (m) {
        case A:
            return 10;
        case B:
            return 20;
    }
}

function fromLoop(): int {
    for (;;) {
        return 0;
    }
}

function fromNever(c: bool): int {
    if (c) {
        fail();
    }
    return 1;
}

// `if (false)` must NOT emit W1002.
function debugFlag(): void {
    if (false) {
        let _x = 1;
    }
}
"#;
    let ok_out = run_sema(ok_src);
    assert_no_errors(&ok_out);
    assert_eq!(
        count_code(&ok_out, SemaErrorCode::UnreachableCode),
        0,
        "unexpected W1002: {:?}",
        ok_out.diagnostics()
    );

    for bad_src in [
        "function f(c: bool): int { if (c) { return 1; } }",
        "function f(c: bool) { if (c) { return 1; } }",
        "function f(c: bool): never { if (c) { return; } }",
        "function f(c: bool): int { while (true) { if (c) { break; } return 1; } }",
        // Unlabeled `break` inside `switch` exits the enclosing `while (true)`, so return is NOT exhaustive.
        "function f(x: int): int { while (true) { switch (x) { case 1: break; default: return 2; } } }",
    ] {
        let out = run_sema(bad_src);
        assert!(
            has_code(&out, SemaErrorCode::MissingReturn),
            "expected E3005 for `{bad_src}`, got {:?}",
            out.diagnostics()
        );
    }

    // Multiple statements after `return` emit exactly ONE W1002 warning.
    let dead_tail = r#"
function f(): int {
    return 1;
    let a = 2;
    let b = 3;
    return a + b;
}
"#;
    let dead_out = run_sema(dead_tail);
    assert_no_errors(&dead_out);
    assert_eq!(
        count_code(&dead_out, SemaErrorCode::UnreachableCode),
        1,
        "expected exactly one W1002 per dead tail, got {:?}",
        dead_out.diagnostics()
    );
}
