// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

use incolith_diag::{FileId, Severity};
use incolith_parse::parse;
use incolith_sema::{analyze, analyze_with_options, SemaErrorCode, SemaOptions, SemaOutput, Ty};

/// Parses `src` and executes semantic analysis with default options.
fn run_sema(src: &str) -> SemaOutput {
    let parsed = parse(src);
    assert!(
        !parsed.has_errors(),
        "unexpected parse errors in test input:\n{:?}",
        parsed.errors
    );
    analyze(&parsed.program, FileId::new(0))
}

/// Parses `src` and executes semantic analysis with explicit [`SemaOptions`].
fn run_sema_with_options(src: &str, options: SemaOptions) -> SemaOutput {
    let parsed = parse(src);
    assert!(
        !parsed.has_errors(),
        "unexpected parse errors in test input:\n{:?}",
        parsed.errors
    );
    analyze_with_options(&parsed.program, FileId::new(0), options)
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

/// Verifies that a local binding named `name` resolves to a formatted type string matching `expected`.
fn assert_var_type(out: &SemaOutput, name: &str, expected: &str) {
    let mut found = None;
    for i in 0..out.model.symbols.symbol_count() {
        let sym = out.model.symbols.get(incolith_sema::SymbolId::new(i as u32));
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
// HIGH-05: Recursion depth limits (E5004 LimitExceeded)
// ============================================================================

/// Verifies HIGH-05: chained `const` evaluation hits `E5004` instead of overflowing the stack.
#[test]
fn recursion_limit_chained_const_eval() {
    let mut src = String::from("const C0 = 1;\n");
    for i in 1..=20 {
        src.push_str(&format!("const C{} = C{} + 1;\n", i, i - 1));
    }
    src.push_str("let arr: int[C20];\n");
    let opts = SemaOptions::new().with_max_recursion_depth(12);
    let out = run_sema_with_options(&src, opts);
    assert!(
        has_error_code(&out, SemaErrorCode::LimitExceeded),
        "expected E5004 for deep const chain, got: {:?}",
        out.diagnostics()
    );
}

/// Verifies HIGH-05: chained `type` aliases hit `E5004` under a low recursion limit.
#[test]
fn recursion_limit_chained_type_aliases() {
    let mut src = String::new();
    for i in 0..20 {
        src.push_str(&format!("type T{} = T{};\n", i, i + 1));
    }
    src.push_str("type T20 = int;\n");
    let opts = SemaOptions::new().with_max_recursion_depth(12);
    let out = run_sema_with_options(&src, opts);
    assert!(
        has_error_code(&out, SemaErrorCode::LimitExceeded),
        "expected E5004 for deep type alias chain, got: {:?}",
        out.diagnostics()
    );
}

/// Verifies HIGH-05: chained `interface` inheritance hits `E5004` under a low recursion limit.
#[test]
fn recursion_limit_chained_interfaces() {
    let mut src = String::new();
    for i in 0..20 {
        src.push_str(&format!("interface I{} extends I{} {{}}\n", i, i + 1));
    }
    src.push_str("interface I20 {}\n");
    let opts = SemaOptions::new().with_max_recursion_depth(12);
    let out = run_sema_with_options(&src, opts);
    assert!(
        has_error_code(&out, SemaErrorCode::LimitExceeded),
        "expected E5004 for deep interface chain, got: {:?}",
        out.diagnostics()
    );
}

/// Verifies HIGH-05: chained functions with omitted return types hit `E5004`.
#[test]
fn recursion_limit_chained_inferred_functions() {
    let mut src = String::new();
    for i in 0..20 {
        src.push_str(&format!("function f{}() {{ return f{}(); }}\n", i, i + 1));
    }
    src.push_str("function f20() { return 1; }\n");
    let opts = SemaOptions::new().with_max_recursion_depth(16);
    let out = run_sema_with_options(&src, opts);
    assert!(
        has_error_code(&out, SemaErrorCode::LimitExceeded),
        "expected E5004 for deep inferred function chain, got: {:?}",
        out.diagnostics()
    );
}

/// Verifies HIGH-05: chained top-level variable initializers hit `E5004`.
#[test]
fn recursion_limit_chained_variable_initializers() {
    let mut src = String::new();
    for i in 0..20 {
        src.push_str(&format!("let v{} = v{};\n", i, i + 1));
    }
    src.push_str("let v20 = 1;\n");
    let opts = SemaOptions::new().with_max_recursion_depth(16);
    let out = run_sema_with_options(&src, opts);
    assert!(
        has_error_code(&out, SemaErrorCode::LimitExceeded),
        "expected E5004 for deep variable initializer chain, got: {:?}",
        out.diagnostics()
    );
}

// ============================================================================
// Branch B: `try` expressions
// ============================================================================

/// Verifies `try` on the `design/design.md` 5.6 `readFile` / `loadConfig` example.
#[test]
fn try_expr_design_example_and_subtyping() {
    let out = run_sema(
        r#"
enum FileError {
    NotFound = 1,
    PermissionDenied = 2,
}

function readFile(path: string): Result<string, FileError> {
    if (path == "") {
        return Err(FileError.NotFound);
    }
    return Ok("file content...");
}

function loadConfig(): Result<string, FileError> {
    let content = try readFile("config.json");
    return Ok(content);
}

class BaseErr {}
class DerivedErr extends BaseErr {}
interface ErrLike { code: int; }
struct CodedErr { code: int; }

function failDerived(): Result<int, DerivedErr> {
    return Err(new DerivedErr());
}

function propagateToBase(): Result<int, BaseErr> {
    let v: int = try failDerived();
    return Ok(v);
}

function failStruct(): Result<int, CodedErr> {
    return Err(CodedErr { code: 404 });
}

function propagateToInterface(): Result<int, ErrLike> {
    let v = try failStruct();
    return Ok(v);
}

function propagateToObject(): Result<int, Object> {
    let v = try failStruct();
    return Ok(v);
}
"#,
    );
    assert_clean(&out);
}

/// Verifies return-type inference for non-recursive functions using `try` and `return Ok(...)`.
#[test]
fn try_expr_return_type_inference() {
    let out = run_sema(
        r#"
function parse(s: string): Result<int, string> {
    return Ok(1);
}

function doubled(s: string) {
    let n = try parse(s);
    return Ok(n * 2);
}

function test(): Result<int, string> {
    return doubled("42");
}
"#,
    );
    assert_clean(&out);
}

/// Verifies `try` rejects non-Result operands, mismatched errors, top-level, non-Result functions, and constructors.
#[test]
fn try_expr_negative_cases() {
    let non_result_op = run_sema(
        r#"
function f(): Result<int, string> {
    let x = try 42;
    return Ok(x);
}
"#,
    );
    assert!(has_error_code(
        &non_result_op,
        SemaErrorCode::InvalidCastOrOperator
    ));

    let bad_ret_fn = run_sema(
        r#"
function parse(): Result<int, string> { return Ok(1); }
function f(): int {
    let x = try parse();
    return x;
}
"#,
    );
    assert!(has_error_code(
        &bad_ret_fn,
        SemaErrorCode::InvalidControlFlowContext
    ));

    let top_level = run_sema(
        r#"
function parse(): Result<int, string> { return Ok(1); }
let x = try parse();
"#,
    );
    assert!(has_error_code(
        &top_level,
        SemaErrorCode::InvalidControlFlowContext
    ));

    let in_ctor = run_sema(
        r#"
function parse(): Result<int, string> { return Ok(1); }
class Holder {
    x: int;
    constructor() {
        this.x = try parse();
    }
}
"#,
    );
    assert!(has_error_code(
        &in_ctor,
        SemaErrorCode::InvalidControlFlowContext
    ));

    let err_mismatch = run_sema(
        r#"
function parse(): Result<int, int> { return Ok(1); }
function f(): Result<int, string> {
    let x = try parse();
    return Ok(x);
}
"#,
    );
    assert!(has_error_code(&err_mismatch, SemaErrorCode::TypeMismatch));
}

// ============================================================================
// Branch B: Optional chaining `?.`, null coalescing `??`, non-null `!`
// ============================================================================

/// Verifies optional chaining propagation, flattening, parenthesized cutoff, calls, indexing, and Map access.
#[test]
fn optional_chaining_positive_cases() {
    let out = run_sema(
        r#"
class Leaf {
    value: int;
    optName: string?;
    constructor(v: int) {
        this.value = v;
        this.optName = null;
    }
    scale(factor: int): int { return this.value * factor; }
    echo<T>(x: T): T { return x; }
}

class Node {
    leaf: Leaf;
    next: Node?;
    items: int[];
    constructor(l: Leaf) {
        this.leaf = l;
        this.next = null;
        this.items = [10, 20];
    }
}

function demo(optNode: Node?, optMap: Map<string, int>?) {
    let a = optNode?.leaf;
    let b = optNode?.leaf.value;
    let c = optNode?.leaf.scale(2);
    let d = optNode?.leaf.echo<int>(5);
    let e = optNode?.items[0];
    let f = optNode?.leaf.optName;
    let g = optNode?.next?.leaf.value;
    let h: int = (optNode?.leaf.value).unwrapOr(0);
    let m1 = optMap?.count;
    let m2 = optMap?.["count"];
    let fallback: int = a?.value ?? 0;
    let _b: int? = b;
    let _c: int? = c;
    let _d: int? = d;
    let _e: int? = e;
    let _f: string? = f;
    let _g: int? = g;
    let _h: int = h;
    let _m1: int? = m1;
    let _m2: int? = m2;
    let _fb: int = fallback;
}
"#,
    );
    assert_clean(&out);
    assert_var_type(&out, "f", "string?");
    assert_var_type(&out, "m1", "int?");
    assert_var_type(&out, "m2", "int?");
}

/// Verifies optional chaining rejects non-Option receivers, assignment, and address-of.
#[test]
fn optional_chaining_negative_cases() {
    let non_opt = run_sema(
        r#"
class Box { value: int; constructor(v: int) { this.value = v; } }
function f(b: Box) {
    let x = b?.value;
}
"#,
    );
    assert!(has_error_code(
        &non_opt,
        SemaErrorCode::InvalidCastOrOperator
    ));

    let assign_parsed = parse(
        r#"
class Box { value: int; constructor(v: int) { this.value = v; } }
function f(b: Box?) {
    b?.value = 1;
}
"#,
    );
    assert!(
        assign_parsed.has_errors(),
        "expected parse error for optional-chain assignment target"
    );

    let addr = run_sema(
        r#"
class Box { value: int; constructor(v: int) { this.value = v; } }
function f(b: Box?) {
    let p = &b?.value;
}
"#,
    );
    assert!(addr.has_errors());
}

/// Verifies `??` typing including reverse inference, empty array context, class base merge, chaining, `never`, and `null ?? val`.
#[test]
fn null_coalescing_positive_cases() {
    let out = run_sema(
        r#"
class Animal {}
class Dog extends Animal {}
class Cat extends Animal {}

function demo(optInt: int?, optArr: int[]?, optDog: Dog?, a: string?, b: string?) {
    let n = optInt ?? 0;
    let arr = optArr ?? [];
    let pet = optDog ?? new Cat();
    let chained = a ?? b ?? "default";
    let chainedOpt = a ?? b;
    let must = optInt ?? panic("missing");
    let litLeft = null ?? 42;
    let _n: int = n;
    let _arr: int[] = arr;
    let _pet: Animal = pet;
    let _ch: string = chained;
    let _co: string? = chainedOpt;
    let _m: int = must;
    let _ll: double = litLeft;
}
"#,
    );
    assert_clean(&out);
    assert_var_type(&out, "chainedOpt", "string?");
    assert_var_type(&out, "pet", "Animal");
    assert_var_type(&out, "must", "int");
}

/// Verifies `??` and `!` negative cases.
#[test]
fn null_coalescing_and_non_null_negative_cases() {
    let non_opt_lhs = run_sema(
        r#"
function f(x: int) {
    let y = x ?? 1;
}
"#,
    );
    assert!(has_error_code(
        &non_opt_lhs,
        SemaErrorCode::InvalidCastOrOperator
    ));

    let type_mismatch = run_sema(
        r#"
function f(x: int?) {
    let y = x ?? "oops";
}
"#,
    );
    assert!(has_error_code(&type_mismatch, SemaErrorCode::TypeMismatch));

    let null_null = run_sema(
        r#"
function f() {
    let y = null ?? null;
}
"#,
    );
    assert!(has_error_code(
        &null_null,
        SemaErrorCode::CannotInferWithoutContext
    ));

    let non_null_ok = run_sema(
        r#"
function f(x: string?): int {
    let s = x!;
    return s.length;
}
"#,
    );
    assert_clean(&non_null_ok);

    let non_null_bad = run_sema(
        r#"
function f(x: int) {
    let y = x!;
}
"#,
    );
    assert!(has_error_code(
        &non_null_bad,
        SemaErrorCode::InvalidCastOrOperator
    ));
}

// ============================================================================
// Branch B: `using` declarations and `defer` statements
// ============================================================================

/// Verifies `using` accepts classes (including inferred `void` `dispose()`), structs, anonymous structs, and `T extends Disposable`.
#[test]
fn using_positive_cases() {
    let out = run_sema(
        r#"
class FileHandle {
    path: string;
    constructor(p: string) { this.path = p; }
    dispose() {
        console.log(this.path);
    }
}

struct Guard {
    closed: bool;
    dispose(): void {
        this.closed = true;
    }
}

function useGeneric<T extends Disposable>(res: T) {
    using r = res;
}

using globalFile = new FileHandle("global.txt");

function demo() {
    using f = new FileHandle("a.txt");
    using g = Guard { closed: false };
    using anon = { dispose(): void {} };
    useGeneric(f);
}
"#,
    );
    assert_clean(&out);
}

/// Verifies `using` rejects non-Disposable values and reassignment.
#[test]
fn using_negative_cases() {
    let not_disposable = run_sema(
        r#"
class Plain {}
function f() {
    using p = new Plain();
}
"#,
    );
    assert!(has_error_code(
        &not_disposable,
        SemaErrorCode::InterfaceConformanceError
    ));

    let bad_ret = run_sema(
        r#"
class BadDispose {
    dispose(): int { return 0; }
}
function f() {
    using b = new BadDispose();
}
"#,
    );
    assert!(has_error_code(
        &bad_ret,
        SemaErrorCode::InterfaceConformanceError
    ));

    let reassign = run_sema(
        r#"
class Handle { dispose(): void {} }
function f() {
    using h = new Handle();
    h = new Handle();
}
"#,
    );
    assert!(has_error_code(&reassign, SemaErrorCode::ImmutableMutation));
    assert!(
        reassign
            .diagnostics()
            .iter()
            .any(|d| d.message.contains("`using`")),
        "expected diagnostic message mentioning `using`, got: {:?}",
        reassign.diagnostics()
    );
}

/// Verifies `defer` allows cleanup blocks, single statements, nesting, self-contained loops, and closures with `return`.
#[test]
fn defer_positive_cases() {
    let out = run_sema(
        r#"
function cleanup() {}

function demo() {
    defer cleanup();
    defer {
        cleanup();
        defer cleanup();
    }
    defer {
        for (let i = 0; i < 3; i += 1) {
            if (i == 1) { continue; }
            if (i == 2) { break; }
        }
        let f = (): int => {
            return 1;
        };
        let _x = f();
    }
}
"#,
    );
    assert_clean(&out);
}

/// Verifies `defer` rejects `return`, `try`, and `break`/`continue` escaping the `defer` boundary.
#[test]
fn defer_negative_cases() {
    let ret_in_defer = run_sema(
        r#"
function f(): int {
    defer { return 1; }
    return 0;
}
"#,
    );
    assert!(has_error_code(
        &ret_in_defer,
        SemaErrorCode::InvalidControlFlowContext
    ));

    let try_in_defer = run_sema(
        r#"
function op(): Result<int, string> { return Ok(1); }
function f(): Result<int, string> {
    defer {
        let x = try op();
    }
    return Ok(0);
}
"#,
    );
    assert!(has_error_code(
        &try_in_defer,
        SemaErrorCode::InvalidControlFlowContext
    ));

    let break_outer = run_sema(
        r#"
function f() {
    while (true) {
        defer { break; }
    }
}
"#,
    );
    assert!(has_error_code(
        &break_outer,
        SemaErrorCode::InvalidControlFlowContext
    ));

    let cont_outer = run_sema(
        r#"
function f() {
    while (true) {
        defer { continue; }
    }
}
"#,
    );
    assert!(has_error_code(
        &cont_outer,
        SemaErrorCode::InvalidControlFlowContext
    ));

    let break_label = run_sema(
        r#"
function f() {
    outer: while (true) {
        defer {
            while (true) {
                break outer;
            }
        }
    }
}
"#,
    );
    assert!(has_error_code(
        &break_label,
        SemaErrorCode::InvalidControlFlowContext
    ));
}
