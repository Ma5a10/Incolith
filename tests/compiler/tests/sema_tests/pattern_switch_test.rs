// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

use incolith_diag::{FileId, Severity};
use incolith_parse::parse;
use incolith_sema::{analyze, Resolution, SemaErrorCode, SemaOutput, SymbolId, Ty};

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

/// Returns `true` if `out` recorded at least one warning diagnostic with `code`.
fn has_warning_code(out: &SemaOutput, code: SemaErrorCode) -> bool {
    out.diagnostics()
        .iter()
        .any(|d| d.severity == Severity::Warning && d.code == Some(code.as_str()))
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

/// Verifies that the last declared symbol named `name` formats to `expected`.
fn assert_var_type(out: &SemaOutput, name: &str, expected: &str) {
    let mut found = None;
    for i in 0..out.model.symbols.symbol_count() {
        let sym = out.model.symbols.get(SymbolId::new(i as u32));
        if sym.name == name {
            found = sym
                .ty
                .map(|ty| out.model.types.format_ty(ty, &out.model.symbols));
        }
    }
    assert_eq!(
        found.as_deref(),
        Some(expected),
        "unexpected type for `{}`: {:?}",
        name,
        found
    );
}

// ============================================================================
// 1. `switch` Statements, Expressions, Disambiguation & `struct` Partial Match
// ============================================================================

/// Verifies the `design/design.md` 5.6/5.7 `Result`, `WebEvent`, `FileError`, and `Point` examples.
#[test]
fn switch_design_examples_pass() {
    let out = run_sema(
        r#"
enum WebEvent {
    PageLoad,
    KeyPress(char),
    Click(x: int, y: int),
    Message(string),
}

enum FileError {
    NotFound = 1,
    PermissionDenied = 2,
}

struct Point {
    x: int;
    y: int;
}

function handleEvent(ev: WebEvent): string {
    return switch (ev) {
        case PageLoad => "load",
        case KeyPress(let ch) => `key:${ch}`,
        case Click(let x, let y) => `click:${x},${y}`,
        case Message(let msg) => msg,
    };
}

function handleErr(err: FileError): int {
    switch (err) {
        case NotFound:
            return 404;
        case PermissionDenied:
            return 403;
    }
}

function describeResult(res: Result<string, FileError>): string {
    let msg = switch (res) {
        case Ok(let data) => `Data: ${data}`,
        case Err(let err) when err == FileError.NotFound => "not found",
        case Err(let err) => "other error",
    };
    return msg;
}

function describePoint(pt: Point): string {
    switch (pt) {
        case Point { x: 0, y: 0 }:
            return "origin";
        case Point { x: 0, y: let y } when y > 0:
            return `posY:${y}`;
        case Point { x: 0 }:
            return "y-axis";
        case Point { x, y, ... }:
            return `${x},${y}`;
    }
}
"#,
    );
    assert_clean(&out);
}

/// Verifies bare identifier disambiguation between unit enum variants and immutable `const` bindings.
#[test]
fn switch_bare_ident_disambiguation_and_const_binding() {
    let ok_out = run_sema(
        r#"
function describeOpt(opt: int?): int {
    switch (opt) {
        case None:
            return 0;
        case Some(v):
            return v;
    }
}

enum State { Idle, Running }

function testState(s: State): int {
    switch (s) {
        case Idle:
            return 1;
        case other:
            return 2;
    }
}
"#,
    );
    assert_clean(&ok_out);
    let entry = ok_out.model.entry_module().expect("entry module");
    let has_none_variant = (0..entry.node_types().len()).any(|idx| {
        matches!(
            entry.resolution(incolith_ast::NodeId::new(idx as u32)),
            Some(Resolution::EnumVariant(sym)) if ok_out.model.symbols.get(sym).name == "None"
        )
    });
    assert!(
        has_none_variant,
        "expected bare `None` pattern to resolve as Resolution::EnumVariant"
    );

    let mutate_bare = run_sema(
        r#"
function f(opt: int?): int {
    switch (opt) {
        case None:
            return 0;
        case Some(v):
            v = 10;
            return v;
    }
}
"#,
    );
    assert!(has_error_code(
        &mutate_bare,
        SemaErrorCode::ImmutableMutation
    ));

    let mutate_let = run_sema(
        r#"
function f(opt: int?): int {
    switch (opt) {
        case None:
            return 0;
        case Some(let v):
            v = 10;
            return v;
    }
}
"#,
    );
    assert_clean(&mutate_let);
}

/// Verifies `case null:` counts as `Option.None` for exhaustiveness and rejects non-bool `when` guards.
#[test]
fn switch_null_option_and_guard_types() {
    let ok_out = run_sema(
        r#"
function f(opt: int?): int {
    return switch (opt) {
        case null => 0,
        case Some(v) => v,
    };
}
"#,
    );
    assert_clean(&ok_out);

    let bad_guard = run_sema(
        r#"
function f(x: int): int {
    return switch (x) {
        case v when v => 1,
        default => 0,
    };
}
"#,
    );
    assert!(has_error_code(&bad_guard, SemaErrorCode::TypeMismatch));
}

/// Verifies `switch` expression arm type unification, `{integer}` inference, `never`, and mismatch errors.
#[test]
fn switch_expr_type_unification() {
    let ok_out = run_sema(
        r#"
function pick(b: bool): int {
    let x = switch (b) {
        case true => 1,
        case false => 2,
    };
    return x;
}

function must(opt: int?): int {
    return switch (opt) {
        case Some(v) => v,
        case None => panic("missing"),
    };
}

function optFallback(b: bool): double {
    let v = switch (b) {
        case true => 1,
        case false => 2,
    };
    return v;
}
"#,
    );
    assert_clean(&ok_out);

    let mismatch = run_sema(
        r#"
function f(b: bool) {
    let x = switch (b) {
        case true => 1,
        case false => "two",
    };
}
"#,
    );
    assert!(has_error_code(&mismatch, SemaErrorCode::TypeMismatch));
}

// ============================================================================
// 2. Maranget Exhaustiveness (E3004) & Unreachable Arm Warnings (W1002)
// ============================================================================

/// Verifies nested exhaustiveness checking across `Option<Result<int, bool>>`, tuples, and structs.
#[test]
fn switch_nested_exhaustiveness_positive_and_negative() {
    let ok_out = run_sema(
        r#"
struct Flags {
    a: bool;
    b: bool;
}

function nestedOptRes(x: Option<Result<int, bool>>): int {
    return switch (x) {
        case None => 0,
        case Some(Ok(v)) => v,
        case Some(Err(true)) => -1,
        case Some(Err(false)) => -2,
    };
}

function pairBool(p: [bool, int?]): int {
    return switch (p) {
        case [true, Some(v)] => v,
        case [true, None] => 1,
        case [false, _] => 0,
    };
}

function checkFlags(f: Flags): int {
    return switch (f) {
        case Flags { a: true, b: true } => 3,
        case Flags { a: true, b: false } => 2,
        case Flags { a: false, b: true } => 1,
        case Flags { a: false, b: false } => 0,
    };
}
"#,
    );
    assert_clean(&ok_out);

    let missing_nested = run_sema(
        r#"
function f(x: Option<Result<int, bool>>): int {
    return switch (x) {
        case None => 0,
        case Some(Ok(v)) => v,
        case Some(Err(true)) => -1,
    };
}
"#,
    );
    assert!(has_error_code(
        &missing_nested,
        SemaErrorCode::NonExhaustiveSwitch
    ));

    let missing_tuple = run_sema(
        r#"
function f(p: [bool, int?]) {
    switch (p) {
        case [true, Some(v)]:
            console.log(v);
        case [true, None]:
            console.log("none");
    }
}
"#,
    );
    assert!(has_error_code(
        &missing_tuple,
        SemaErrorCode::NonExhaustiveSwitch
    ));
}

/// Verifies `when` guards do not satisfy exhaustiveness and open types require `default` only in expressions.
#[test]
fn switch_guards_and_open_domains() {
    let guarded_only = run_sema(
        r#"
function f(b: bool) {
    switch (b) {
        case true when false:
            console.log("a");
        case false:
            console.log("b");
    }
}
"#,
    );
    assert!(has_error_code(
        &guarded_only,
        SemaErrorCode::NonExhaustiveSwitch
    ));

    let open_stmt_ok = run_sema(
        r#"
function f(x: int, s: string) {
    switch (x) {
        case 1:
            console.log("one");
        case 2:
            console.log("two");
    }
    switch (s) {
        case "hi":
            console.log("hello");
    }
}
"#,
    );
    assert_clean(&open_stmt_ok);

    let open_expr_err = run_sema(
        r#"
function f(x: int): string {
    return switch (x) {
        case 1 => "one",
        case 2 => "two",
    };
}
"#,
    );
    assert!(has_error_code(
        &open_expr_err,
        SemaErrorCode::NonExhaustiveSwitch
    ));
}

/// Verifies unreachable `case` and duplicate `default` arms emit `W1002` warnings without failing compilation.
#[test]
fn switch_unreachable_arm_warnings() {
    let out = run_sema(
        r#"
function f(b: bool): int {
    return switch (b) {
        case true => 1,
        case false => 2,
        default => 3,
    };
}

function dupDefault(x: int) {
    switch (x) {
        default:
            console.log("first");
        case 1:
            console.log("one");
        default:
            console.log("second");
    }
}
"#,
    );
    assert_clean(&out);
    assert!(
        has_warning_code(&out, SemaErrorCode::UnreachableCode),
        "expected W1002 warning, got: {:?}",
        out.diagnostics()
    );
    let w_count = out
        .diagnostics()
        .iter()
        .filter(|d| {
            d.severity == Severity::Warning
                && d.code == Some(SemaErrorCode::UnreachableCode.as_str())
        })
        .count();
    assert!(
        w_count >= 3,
        "expected at least 3 W1002 warnings, got {}: {:?}",
        w_count,
        out.diagnostics()
    );
}

// ============================================================================
// 3. Object Destructuring, Tuple `...rest`, and Destructured Parameters
// ============================================================================

/// Verifies object destructuring across anonymous structs, `struct`, `class`, `interface`, `Map`, and `ReadonlyMap`.
#[test]
fn object_destructuring_all_sources_and_defaults() {
    let out = run_sema(
        r#"
struct Vec3 {
    x: int;
    y: int;
    z: int;
}

class User {
    public name: string;
    public nickname: string?;
    private secret: string;
    constructor(n: string) {
        this.name = n;
        this.nickname = null;
        this.secret = "s";
    }
    public get label(): string { return this.name; }
}

interface HasOpt {
    id: int;
    tag?: string;
}

const { tx, ty } = { tx: 1, ty: 2 };

function readTop(): double {
    return tx + ty;
}

function demo(u: User, o: HasOpt, m: Map<string, int>, rm: ReadonlyMap<string, string>) {
    let { a, b: renamed, ...anonRest } = { a: 10, b: "hi", c: true };
    let { x, ...vecRest } = Vec3 { x: 1, y: 2, z: 3 };
    let { name, nickname = "anon", label } = u;
    let { id, tag = "none" } = o;
    let { host, port = 8080, ...mapRest } = m;
    let { key = "fallback", ...roRest } = rm;

    let _a: double = a;
    let _r: string = renamed;
    let _c: bool = anonRest.c;
    let _vy: int = vecRest.y;
    let _vz: int = vecRest.z;
    let _n: string = name;
    let _nn: string = nickname;
    let _lbl: string = label;
    let _id: int = id;
    let _tag: string = tag;
    let _host: int? = host;
    let _port: int = port;
    let _mr: Map<string, int> = mapRest;
    let _k: string = key;
    let _rr: Map<string, string> = roRest;
}
"#,
    );
    assert_clean(&out);
    assert_var_type(&out, "port", "int");
    assert_var_type(&out, "host", "int?");
    assert_var_type(&out, "nickname", "string");
    assert_var_type(&out, "mapRest", "Map<string, int>");
    assert_var_type(&out, "roRest", "Map<string, string>");
}

/// Verifies object destructuring rejects `...rest` on class/interface, defaults on required non-Option props, and private fields.
#[test]
fn object_destructuring_negative_cases() {
    let class_rest = run_sema(
        r#"
class C { public a: int; constructor() { this.a = 1; } }
function f(c: C) {
    let { a, ...rest } = c;
}
"#,
    );
    assert!(has_error_code(
        &class_rest,
        SemaErrorCode::InvalidCastOrOperator
    ));

    let iface_rest = run_sema(
        r#"
interface I { a: int; b: int; }
function f(i: I) {
    let { a, ...rest } = i;
}
"#,
    );
    assert!(has_error_code(
        &iface_rest,
        SemaErrorCode::InvalidCastOrOperator
    ));

    let bad_default = run_sema(
        r#"
struct S { x: int; }
function f(s: S) {
    let { x = 10 } = s;
}
"#,
    );
    assert!(has_error_code(
        &bad_default,
        SemaErrorCode::InvalidCastOrOperator
    ));

    let private_access = run_sema(
        r#"
class Secret {
    private token: string;
    constructor() { this.token = "x"; }
}
function f(s: Secret) {
    let { token } = s;
}
"#,
    );
    assert!(has_error_code(
        &private_access,
        SemaErrorCode::InaccessibleMember
    ));

    let non_string_map = run_sema(
        r#"
function f(m: Map<int, string>) {
    let { a } = m;
}
"#,
    );
    assert!(has_error_code(
        &non_string_map,
        SemaErrorCode::InvalidCastOrOperator
    ));
}

/// Verifies tuple `...rest` destructuring and destructured parameters with progressive default-param scoping (CRIT-02).
#[test]
fn tuple_rest_and_destructured_params() {
    let ok_out = run_sema(
        r#"
function split(t: [int, string, bool, double]): int {
    let [head, ...mid, tail] = t;
    let [m0, m1] = mid;
    return head + m0.length + (m1 && tail > 0.0 ? 1 : 0);
}

function addPair([a, b]: [int, int], bonus: int = a + b): int {
    return a + b + bonus;
}

function withObj({ x, y = 10 }: { x: int, y: int? }, z: int = x + y): int {
    return x + y + z;
}

function arrowParam(): int {
    let f: (p: [int, int]) => int = ([a, b]) => a + b;
    return f([1, 2]);
}

function forOfDestructure(m: Map<string, int>): int {
    let sum = 0;
    for (let [k, v] of m) {
        sum += k.length + v;
    }
    return sum;
}
"#,
    );
    assert_clean(&ok_out);

    let forward_ref = run_sema(
        r#"
function bad(z: int = x, { x, y }: { x: int, y: int }): int {
    return z + x + y;
}
"#,
    );
    assert!(has_error_code(
        &forward_ref,
        SemaErrorCode::UseBeforeAssignment
    ));

    let self_ref = run_sema(
        r#"
function bad([a, b]: [int, int] = [a, 1]): int {
    return a + b;
}
"#,
    );
    assert!(has_error_code(
        &self_ref,
        SemaErrorCode::UseBeforeAssignment
    ));
}
