// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

use incolith_diag::{FileId, Severity};
use incolith_parse::parse;
use incolith_sema::{analyze, SemaErrorCode, SemaOutput, SymbolKind, Ty};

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

/// Verifies arithmetic, string concatenation, shift, increment/decrement, and assignment typing rules.
#[test]
fn test_operators_arithmetic_strings_shifts_and_assignments() {
    let ok_src = r#"
function ok(a: int, b: int, s1: string, s2: string, big: ulong, sh: byte): int {
    let s = s1 + s2;
    let rem_i = a % b;
    let rem_f = 5.5 % 2.0;
    let pow_i = a ** 2;
    let pow_f = 2.0 ** 3.0;
    let shifted = big << sh;
    let mut_i = a;
    mut_i++;
    --mut_i;
    let mut_f = 1.5;
    mut_f++;
    let chained = mut_i = b;
    return chained + rem_i + pow_i;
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
function bad(i: int, d: double, u: uint, s: string): void {
    let x = i + d;
    let y = s + i;
    let z = -u;
}
"#;
    let bad_out = run_sema(bad_src);
    assert!(has_error_code(&bad_out, SemaErrorCode::TypeMismatch));
    assert!(has_error_code(
        &bad_out,
        SemaErrorCode::InvalidCastOrOperator
    ));
}

/// Verifies the explicit `as` cast permission matrix and `==`/`!=` comparison rules including `null`.
#[test]
fn test_explicit_cast_matrix_and_equality() {
    let ok_src = r#"
enum Status { Ok = 200, NotFound = 404 }
class Base {}
class Derived extends Base {}

function ok(
    i: int,
    c: char,
    b: bool,
    st: Status,
    base: Base,
    der: Derived,
    opt: int?,
    ptr: *int,
    sz: size_t
): bool {
    let d: double = i as double;
    let ci: int = c as int;
    let ic: char = i as char;
    let bi: int = b as int;
    let si: int = st as int;
    let ist: Status = i as Status;
    let up: Base = der as Base;
    let down: Derived = base as Derived;
    let boxed: Object = i as Object;
    let unboxed: int = boxed as int;
    let raw: rawptr = ptr as rawptr;
    let p2: *const int = raw as *const int;
    let p_sz: size_t = raw as size_t;
    let sz_p: rawptr = sz as rawptr;

    let eq1 = opt == null;
    let eq2 = null != ptr;
    let eq3 = base == der;
    return eq1 && eq2 && eq3;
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
class User {}
function bad(i: int, s: string, u: User): void {
    let b: bool = i as bool;
    let n: int = s as int;
    let r: rawptr = u as rawptr;
    let cmp = i == s;
}
"#;
    let bad_out = run_sema(bad_src);
    let cast_errs = bad_out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::InvalidCastOrOperator.as_str()))
        .count();
    assert_eq!(cast_errs, 3, "diagnostics: {:?}", bad_out.diagnostics());
    assert!(has_error_code(&bad_out, SemaErrorCode::TypeMismatch));
}

/// Verifies `struct` literal initialization (defaults, shorthand, spread) and `new Struct(...)` constraints.
#[test]
fn test_struct_instantiation_defaults_spread_and_new() {
    let ok_src = r#"
struct Config {
    host: string = "localhost";
    port: int;
}

struct Vec2 {
    x: double;
    y: double;
    constructor(x: double, y: double) {
        this.x = x;
        this.y = y;
    }
}

function test(): void {
    let x = 1.0;
    let y = 2.0;
    let v1 = Vec2 { x, y };
    let v2 = new Vec2(3.0, 4.0);
    let c1 = Config { port: 8080 };
    let c2 = Config { ...c1, port: 9090 };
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
struct Plain {
    x: int;
    y: int;
}

function bad(): void {
    let p1 = Plain { x: 1 };
    let p2 = Plain { x: 1, x: 2, y: 3 };
    let p3 = Plain { x: 1, y: 2, z: 3 };
    let p4 = new Plain();
}
"#;
    let bad_out = run_sema(bad_src);
    assert!(has_error_code(&bad_out, SemaErrorCode::TypeMismatch));
    assert!(has_error_code(&bad_out, SemaErrorCode::DuplicateMember));
    assert!(has_error_code(&bad_out, SemaErrorCode::UndefinedMember));
    assert!(has_error_code(
        &bad_out,
        SemaErrorCode::InvalidCastOrOperator
    ));
}

/// Verifies `class` constructor inheritance, `get`/`set` accessors, `readonly`, and `const` value-type immutability.
#[test]
fn test_class_constructors_accessors_readonly_and_const_mutability() {
    let ok_src = r#"
class Base {
    readonly id: int;
    constructor(id: int) {
        this.id = id;
    }
    greet(): string {
        return "hi";
    }
}

class Derived extends Base {
    #secret: int = 0;
    constructor(id: int, secret: int) {
        super(id);
        this.#secret = secret;
    }
    get secret() {
        return this.#secret;
    }
    set secret(v: int) {
        this.#secret = v;
    }
    overrideGreet(): string {
        return super.greet();
    }
}

class InheritedCtor extends Base {}
class DefaultCtor {}

struct Point {
    x: int;
    y: int;
}

function ok(): void {
    let d = new Derived(1, 42);
    let s: int = d.secret;
    d.secret = 100;
    let inh = new InheritedCtor(2);
    let def = new DefaultCtor();

    let p = Point { x: 1, y: 2 };
    p.x = 10;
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
class Account {
    readonly id: int;
    #bal: int = 0;
    constructor(id: int) { this.id = id; }
    get balance(): int { return this.#bal; }
    static helper(): void {
        let selfRef = this;
    }
}

struct Point { x: int; y: int; }

function bad(): void {
    const c = 10;
    c = 20;

    const pt = Point { x: 1, y: 2 };
    pt.x = 3;

    const acc = new Account(1);
    acc.id = 2;
    acc.balance = 50;
    super.helper();
}
"#;
    let bad_out = run_sema(bad_src);
    let imm_count = bad_out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::ImmutableMutation.as_str()))
        .count();
    assert_eq!(imm_count, 4, "diagnostics: {:?}", bad_out.diagnostics());
    assert!(has_error_code(&bad_out, SemaErrorCode::InvalidSelfOrSuper));
}

/// Verifies optional/default arguments, rest parameters (`...args`), arity mismatches, and template string interpolation.
#[test]
fn test_calls_rest_params_and_template_strings() {
    let ok_src = r#"
struct Vec2 { x: double; y: double; }

function addOpt(a: int, b: int = 10): int {
    return a + b;
}

function ok(): string {
    let v = Vec2 { x: 1.0, y: 2.0 };
    let r1 = addOpt(5);
    let r2 = addOpt(5, 20);
    console.log("values", r1, r2, true);
    return `r1=${r1}, v=${v}`;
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
function noop(): void {}
function takeTwo(a: int, b: int): void {}

function bad(): void {
    takeTwo(1);
    takeTwo(1, 2, 3);
    let s = `bad: ${noop()}`;
}
"#;
    let bad_out = run_sema(bad_src);
    let arg_errs = bad_out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::ArgumentCountMismatch.as_str()))
        .count();
    assert_eq!(arg_errs, 2, "diagnostics: {:?}", bad_out.diagnostics());
    assert!(has_error_code(
        &bad_out,
        SemaErrorCode::InvalidCastOrOperator
    ));
}

/// Verifies block scoping, labeled `break`/`continue`, non-recursive return inference, and recursion cycle errors.
#[test]
fn test_statements_control_flow_and_return_inference() {
    let ok_src = r#"
function caller() {
    return callee();
}

function callee() {
    return 42;
}

function voidFn() {
    let x = 1;
    {
        let x = "shadowed";
        console.log(x);
    }
    outer: for (let i = 0; i < 10; i += 1) {
        if (i == 5) {
            continue outer;
        }
        if (i == 8) {
            break outer;
        }
    }
    done: {
        break done;
    }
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
    let caller_sym = ok_out
        .model
        .symbols
        .lookup(entry.root_scope, "caller")
        .unwrap();
    match ok_out
        .model
        .types
        .get(ok_out.model.symbols.get(caller_sym).ty.unwrap())
    {
        Ty::Function(f) => assert_eq!(f.ret, ok_out.model.types.f64()),
        other => panic!("expected Function, got {:?}", other),
    }

    let bad_src = r#"
function collide(a: int): void {
    let a = 10;
}

function selfRec(n: int) {
    if (n <= 1) { return 1; }
    return n * selfRec(n - 1);
}

function mutA(n: int) { return mutB(n); }
function mutB(n: int) { return mutA(n); }

function badFlow(n: int): void {
    if (n) {}
    break;
    continue;
    blk: {
        continue blk;
    }
    break missingLabel;
}
"#;
    let bad_out = run_sema(bad_src);
    assert!(has_error_code(&bad_out, SemaErrorCode::DuplicateDefinition));
    assert!(has_error_code(
        &bad_out,
        SemaErrorCode::MissingTypeAnnotation
    ));
    assert!(has_error_code(&bad_out, SemaErrorCode::TypeMismatch));
    let flow_errs = bad_out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::InvalidControlFlowContext.as_str()))
        .count();
    assert_eq!(flow_errs, 4, "diagnostics: {:?}", bad_out.diagnostics());
}

/// Runs the Phase 3 MVP checkpoint covering Fibonacci, FizzBuzz, `sum(int[])`, `struct Vector2`, and `class Account`.
#[test]
fn test_mvp_checkpoint_fibonacci_fizzbuzz_struct_and_class() {
    let src = r#"
struct Vector2 {
    x: double;
    y: double;

    constructor(x: double, y: double) {
        this.x = x;
        this.y = y;
    }

    public lengthSq(): double {
        return this.x * this.x + this.y * this.y;
    }

    public add(dx: double, dy: double): void {
        this.x += dx;
        this.y += dy;
    }
}

class Account {
    readonly id: int;
    #balance: double = 0.0;

    constructor(id: int, initial: double) {
        this.id = id;
        this.#balance = initial;
    }

    public get balance(): double {
        return this.#balance;
    }

    public deposit(amount: double): void {
        this.#balance += amount;
    }
}

function fib(n: int): int {
    if (n <= 1) {
        return n;
    }
    return fib(n - 1) + fib(n - 2);
}

function fizzBuzz(limit: int): void {
    for (let i = 1; i <= limit; i += 1) {
        if (i % 15 == 0) {
            console.log("FizzBuzz");
        } else if (i % 3 == 0) {
            console.log("Fizz");
        } else if (i % 5 == 0) {
            console.log("Buzz");
        } else {
            console.log(`${i}`);
        }
    }
}

function sum(arr: int[]): int {
    let total = 0;
    for (let i = 0; i < arr.length; i += 1) {
        total += arr[i];
    }
    return total;
}

function main(): int {
    let f = fib(10);
    fizzBuzz(15);
    let total = sum([1, 2, 3, 4, 5]);
    let v = new Vector2(3.0, 4.0);
    v.add(1.0, 2.0);
    let acc = new Account(1, v.lengthSq());
    acc.deposit(100.0);
    console.log(`fib=${f}, sum=${total}, bal=${acc.balance}`);
    return 0;
}
"#;
    let out = run_sema(src);
    assert!(
        !out.has_errors(),
        "MVP checkpoint failed with diagnostics:\n{:?}",
        out.diagnostics()
    );
    assert_no_unresolved_or_error_nodes(&out);

    let entry = out.model.entry_module().unwrap();
    let main_sym = out.model.symbols.lookup(entry.root_scope, "main").unwrap();
    match out
        .model
        .types
        .get(out.model.symbols.get(main_sym).ty.unwrap())
    {
        Ty::Function(f) => assert_eq!(f.ret, out.model.types.i32()),
        other => panic!("expected Function, got {:?}", other),
    }

    let acc_sym = out
        .model
        .symbols
        .lookup(entry.root_scope, "Account")
        .unwrap();
    let bal_field = out
        .model
        .symbols
        .lookup_member(acc_sym, "#balance")
        .unwrap();
    assert_eq!(
        out.model.symbols.get(bal_field).ty,
        Some(out.model.types.f64())
    );
    let _ = SymbolKind::Variable {
        binding: incolith_sema::BindingKind::Let,
        is_global: false,
    };
}

/// Verifies integer literals cast directly to `char`, `rawptr`, or `*T` bind to `u32`/`usize` instead of `double`.
#[test]
fn test_cast_int_literal_to_char_and_pointer_binds_integer_type() {
    let ok_src = r#"
function test(): char {
    let c: char = 65 as char;
    let p: rawptr = 0 as rawptr;
    let q: *int = 4096 as *int;
    return c;
}
"#;
    let parsed = parse(ok_src);
    assert!(!parsed.has_errors());
    let out = analyze(&parsed.program, FileId::new(0));
    assert!(
        !out.has_errors(),
        "unexpected diagnostics: {:?}",
        out.diagnostics()
    );
    assert_no_unresolved_or_error_nodes(&out);

    // Ensure no node inside `test()` fell back to `f64`.
    let entry = out.model.entry_module().unwrap();
    for ty_opt in entry.node_types() {
        if let Some(ty) = ty_opt {
            assert_ne!(
                *ty,
                out.model.types.f64(),
                "integer literal in char/pointer cast must not default to f64"
            );
        }
    }

    // Verify `u32` (`65`) and `usize` (`0`, `4096`) are recorded as concrete inner literal types.
    let recorded_tys: Vec<_> = entry.node_types().iter().flatten().copied().collect();
    assert!(recorded_tys.contains(&out.model.types.u32()));
    assert!(recorded_tys.contains(&out.model.types.usize()));

    // Negative integer literal cast to `char` should fail range check against `u32`.
    let bad_src = r#"
function bad(): char {
    return (-1) as char;
}
"#;
    let bad_out = run_sema(bad_src);
    assert!(
        has_error_code(&bad_out, SemaErrorCode::IntegerLiteralOutOfRange),
        "expected IntegerLiteralOutOfRange, got: {:?}",
        bad_out.diagnostics()
    );
}

/// Verifies default parameter expressions only see preceding parameters and reject self/forward refs and `this`/`super`.
#[test]
fn test_default_parameter_scope_and_this_super_isolation() {
    let ok_src = r#"
const outerBase: int = 10;

function addScaled(a: int, b: int = a + outerBase, c: int = a + b): int {
    return c;
}

struct Helper {
    public val: int;
    constructor(val: int) {
        this.val = val;
    }
    public mix(x: int, y: int = x * 2): int {
        return this.val + x + y;
    }
}

struct Caller {
    public step: int;
    public helper: Helper;
    constructor(step: int) {
        this.step = step;
        this.helper = new Helper(step);
    }
    public run(): int {
        return this.helper.mix(this.step) + addScaled(1);
    }
}
"#;
    let ok_out = run_sema(ok_src);
    assert!(
        !ok_out.has_errors(),
        "unexpected diagnostics for valid default parameters: {:?}",
        ok_out.diagnostics()
    );
    assert_no_unresolved_or_error_nodes(&ok_out);

    let forward_src = r#"
const b = 100;
function badForward(a: int = b, b: int = 1): int {
    return a + b;
}
"#;
    let forward_out = run_sema(forward_src);
    assert!(
        has_error_code(&forward_out, SemaErrorCode::UseBeforeAssignment),
        "forward parameter ref (even shadowing outer binding) must emit E3001, got: {:?}",
        forward_out.diagnostics()
    );

    let self_ref_src = r#"
function badSelf(a: int = a): int {
    return a;
}
"#;
    let self_ref_out = run_sema(self_ref_src);
    assert!(
        has_error_code(&self_ref_out, SemaErrorCode::UseBeforeAssignment),
        "self-referencing default param must emit E3001, got: {:?}",
        self_ref_out.diagnostics()
    );

    let this_method_src = r#"
class Box {
    public v: int = 1;
    public bad(x: int = this.v): int {
        return x;
    }
}
"#;
    let this_method_out = run_sema(this_method_src);
    assert!(
        has_error_code(&this_method_out, SemaErrorCode::InvalidSelfOrSuper),
        "`this` in method default param must emit E1007, got: {:?}",
        this_method_out.diagnostics()
    );

    let this_ctor_src = r#"
struct Pair {
    public v: int;
    constructor(v: int = 1, x: int = this.v) {
        this.v = x;
    }
}
"#;
    let this_ctor_out = run_sema(this_ctor_src);
    assert!(
        has_error_code(&this_ctor_out, SemaErrorCode::InvalidSelfOrSuper),
        "`this` in constructor default param must emit E1007, got: {:?}",
        this_ctor_out.diagnostics()
    );

    let super_method_src = r#"
class Base {
    protected v: int = 5;
}
class Derived extends Base {
    public bad(x: int = super.v): int {
        return x;
    }
}
"#;
    let super_method_out = run_sema(super_method_src);
    assert!(
        has_error_code(&super_method_out, SemaErrorCode::InvalidSelfOrSuper),
        "`super` in method default param must emit E1007, got: {:?}",
        super_method_out.diagnostics()
    );
}

/// Verifies `check_lvalue_mutable` evaluates LHS once without duplicate diagnostics or exponential blowup.
#[test]
fn test_lvalue_mutability_linear_and_single_diagnostic() {
    // Deeply nested value-type lvalue (`[...[int; 1]...; 1]` depth 28): O(2^28) would hang, O(28) finishes instantly.
    let depth = 28;
    let mut ty_str = String::from("int");
    let mut index_chain = String::from("arr");
    for _ in 0..depth {
        ty_str = format!("{ty_str}[1]");
        index_chain.push_str("[0]");
    }
    let deep_ok_src =
        format!("function deepAssign(arr: &{ty_str}): void {{\n    {index_chain} = 42;\n}}\n");
    let deep_ok_out = run_sema(&deep_ok_src);
    assert!(
        !deep_ok_out.has_errors(),
        "unexpected diagnostics for deep value-type assignment: {:?}",
        deep_ok_out.diagnostics()
    );
    assert_no_unresolved_or_error_nodes(&deep_ok_out);

    let deep_const_src = format!(
        "function deepConstAssign(arr: &const {ty_str}): void {{\n    {index_chain} = 42;\n}}\n"
    );
    let deep_const_out = run_sema(&deep_const_src);
    assert!(
        has_error_code(&deep_const_out, SemaErrorCode::ImmutableMutation),
        "deep assignment into `&const` fixed array must emit E2007, got: {:?}",
        deep_const_out.diagnostics()
    );

    // LHS subexpression error must only be diagnosed once (`=` / `+=` / `++` / `&`).
    let dup_diag_src = r#"
struct Box {
    public x: int;
}
function getBox(n: int): Box {
    return Box { x: n };
}
function test(): void {
    getBox(missingArgA).x = 1;
    getBox(missingArgB).x += 1;
    getBox(missingArgC).x++;
    let p = &getBox(missingArgD).x;
}
"#;
    let dup_diag_out = run_sema(dup_diag_src);
    let undef_errs = dup_diag_out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::UndefinedSymbol.as_str()))
        .count();
    assert_eq!(
        undef_errs,
        4,
        "each missingArg in LHS must be diagnosed exactly once, got: {:?}",
        dup_diag_out.diagnostics()
    );
}

/// Verifies `as` casts do not destructively unify `{integer}` variables and allow `MustBeInt -> float`, numeric enums, and truncating direct literals.
#[test]
fn test_integer_literal_variable_cast_preserves_type_and_enum_float() {
    let ok_src = r#"
enum Color { Red = 0, Green = 1 }
enum Small: byte { A = 1 }
enum Big: ulong { Huge = 5000000000 }

function ok(): int {
    // 1. MustBeInt `{integer}` cast to float/double.
    let shift = 1 << 4;
    let d: double = shift as double;
    let f: float = shift as float;
    let si: int = shift;
    let onlyD: double = (1 << 3) as double;

    // 2. Non-destructive cast on `{integer}` variable preserves type for downstream constraints.
    let x = 10;
    let xb: byte = x as byte;
    let xf: float = x as float;
    let xo: Object = x as Object;
    let xn: int = x;

    let y = 65;
    let yc: char = y as char;
    let yn: int = y;

    // 3. Direct truncating/wrapping integer literal casts skip E2011.
    let truncByte: byte = 300 as byte;
    let negUint: uint = (-1) as uint;
    let bigInt: int = 5000000000 as int;

    // 4. Numeric enum casts from `{integer}` literal and variable.
    let c0: Color = 0 as Color;
    let cSmall: Small = 300 as Small;
    let cBig: Big = 5000000000 as Big;
    let ev = 1;
    let cVar: Color = ev as Color;
    let evLong: ulong = ev;

    return si + xn + yn + (truncByte as int);
}
"#;
    let ok_out = run_sema(ok_src);
    assert!(
        !ok_out.has_errors(),
        "unexpected diagnostics for integer cast rules: {:?}",
        ok_out.diagnostics()
    );
    assert_no_unresolved_or_error_nodes(&ok_out);

    let bad_char_float_src = r#"
function bad(): double {
    let x = 65;
    let c = x as char;
    return x;
}
"#;
    let bad_char_float_out = run_sema(bad_char_float_src);
    assert!(
        has_error_code(&bad_char_float_out, SemaErrorCode::TypeMismatch),
        "`x as char` must require integer `x`, rejecting `double` return, got: {:?}",
        bad_char_float_out.diagnostics()
    );

    let bad_enum_float_src = r#"
enum Color { Red = 0 }
function bad(): double {
    let x = 0;
    let c = x as Color;
    return x;
}
"#;
    let bad_enum_float_out = run_sema(bad_enum_float_src);
    assert!(
        has_error_code(&bad_enum_float_out, SemaErrorCode::TypeMismatch),
        "`x as Color` must require integer `x`, rejecting `double` return, got: {:?}",
        bad_enum_float_out.diagnostics()
    );

    let bad_payload_enum_src = r#"
enum Msg { Empty, Num(int) }
function bad(): Msg {
    return 0 as Msg;
}
"#;
    let bad_payload_enum_out = run_sema(bad_payload_enum_src);
    assert!(
        has_error_code(&bad_payload_enum_out, SemaErrorCode::InvalidCastOrOperator),
        "non-numeric payload enum cast from integer must emit E2005, got: {:?}",
        bad_payload_enum_out.diagnostics()
    );

    let bad_neg_ptr_src = r#"
function bad(): rawptr {
    return (-1) as rawptr;
}
"#;
    let bad_neg_ptr_out = run_sema(bad_neg_ptr_src);
    assert!(
        has_error_code(&bad_neg_ptr_out, SemaErrorCode::IntegerLiteralOutOfRange),
        "negative literal cast to rawptr must emit E2011, got: {:?}",
        bad_neg_ptr_out.diagnostics()
    );
}
