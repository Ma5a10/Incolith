// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Tests for Phase 5 Stage 4: `Promise<T>`, `Channel<T>`, `async`/`await`,
//! `try` × `async`, `struct`/anonymous-struct `async` `this` snapshots, `spawn`,
//! static `Sendable` checks (`E3009`), and the `design/design.md` §5.11 sample.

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

/// Finds a symbol by name anywhere in `out`'s symbol table.
fn find_symbol_by_name(out: &SemaOutput, name: &str) -> Option<SymbolId> {
    (0..out.model.symbols.symbol_count())
        .map(|i| SymbolId::new(i as u32))
        .find(|&id| out.model.symbols.get(id).name == name)
}

// ---------------------------------------------------------------------------
// 1. Prelude: Promise<T> and Channel<T>
// ---------------------------------------------------------------------------

/// Verifies valid `Channel<T>` usage, deferred generic params, `new Promise` ban (`E2005`), and immediate `Channel<NonSendable>` rejection (`E3009`).
#[test]
fn promise_and_channel_prelude_constraints() {
    let ok_src = r#"
struct Point {
    x: int
    y: int
}

enum Packet {
    Empty,
    Data(int, string),
}

function wrap<T>(c: Channel<T>): Channel<T> {
    return c
}

async function run(): Promise<string> {
    let ch = new Channel<string>()
    ch.send("hi")
    let ptCh = new Channel<Point>()
    ptCh.send(Point { x: 1, y: 2 })
    let pkCh = new Channel<Packet>()
    pkCh.send(Packet.Data(1, "ok"))
    let optCh = new Channel<Option<int>>()
    optCh.send(Some(42))
    let resCh = new Channel<Result<int, string>>()
    resCh.send(Ok(1))
    let nested = new Channel<Channel<int>>()
    let _p = await ptCh.recv()
    let _n = await nested.recv()
    return await ch.recv()
}
"#;
    assert_no_errors(&run_sema(ok_src));

    let bad_new_promise = run_sema("let p = new Promise<int>()");
    assert!(
        has_code(&bad_new_promise, SemaErrorCode::InvalidCastOrOperator),
        "expected E2005 for `new Promise<int>()`, got {:?}",
        bad_new_promise.diagnostics()
    );

    let bad_channel_cases = [
        "class User { name: string = \"\" }\nlet c = new Channel<User>()",
        "let c = new Channel<int[]>()",
        "let c = new Channel<*int>()",
        "let c = new Channel<Promise<int>>()",
        "class User { name: string = \"\" }\ntype Bad = Channel<User>",
        "class User { name: string = \"\" }\nfunction f(c: Channel<User>): void {}",
        "class User { name: string = \"\" }\nlet cs: Channel<User>[] = []",
    ];
    for src in bad_channel_cases {
        let out = run_sema(src);
        assert!(
            has_code(&out, SemaErrorCode::NotSendable),
            "expected E3009 for `{src}`, got {:?}",
            out.diagnostics()
        );
    }

    let bad_generic_inst = run_sema(
        r#"
class User { name: string = "" }
function wrap<T>(c: Channel<T>): Channel<T> {
    return c
}
function test(): void {
    let bad = new Channel<User>()
    let _w = wrap<User>(bad)
}
"#,
    );
    assert!(
        has_code(&bad_generic_inst, SemaErrorCode::NotSendable),
        "expected E3009 for `Channel<User>` generic instantiation, got {:?}",
        bad_generic_inst.diagnostics()
    );
}

// ---------------------------------------------------------------------------
// 2. async / await / try / return exhaustiveness
// ---------------------------------------------------------------------------

/// Verifies explicit/inferred `async` return types, strict non-flattening `return`, `async` arrows, and `E3005`.
#[test]
fn async_return_inference_and_strict_typing() {
    let ok_src = r#"
async function getInt(): Promise<int> {
    return 42
}

async function voidEmpty(): Promise<void> {
}

async function voidEarly(flag: bool): Promise<void> {
    if (flag) {
        return
    }
}

async function inferredDouble() {
    return 42
}

async function inferredVoid() {
    console.log("hi")
}

async function forwardAwait(): Promise<int> {
    return await getInt()
}

const arrowInfer = async () => 42
const arrowCtx: () => Promise<int> = async () => 42
const obj = {
    async read(): Promise<int> {
        return 7
    }
}
"#;
    let out = run_sema(ok_src);
    assert_no_errors(&out);

    let inferred_double_sym = find_symbol_by_name(&out, "inferredDouble").unwrap();
    let inferred_double_ty = out.model.symbols.get(inferred_double_sym).ty.unwrap();
    assert_eq!(
        out.model
            .types
            .format_ty(inferred_double_ty, &out.model.symbols),
        "() => Promise<double>"
    );

    let inferred_void_sym = find_symbol_by_name(&out, "inferredVoid").unwrap();
    let inferred_void_ty = out.model.symbols.get(inferred_void_sym).ty.unwrap();
    assert_eq!(
        out.model
            .types
            .format_ty(inferred_void_ty, &out.model.symbols),
        "() => Promise<void>"
    );

    let arrow_infer_sym = find_symbol_by_name(&out, "arrowInfer").unwrap();
    let arrow_infer_ty = out.model.symbols.get(arrow_infer_sym).ty.unwrap();
    assert_eq!(
        out.model
            .types
            .format_ty(arrow_infer_ty, &out.model.symbols),
        "() => Promise<double>"
    );

    // Strict typing: returning `Promise<int>` directly inside `Promise<int>` fails (`E2001`).
    let no_flatten = run_sema(
        r#"
async function inner(): Promise<int> { return 1 }
async function outer(): Promise<int> { return inner() }
"#,
    );
    assert!(
        has_code(&no_flatten, SemaErrorCode::TypeMismatch),
        "expected E2001 without `await`, got {:?}",
        no_flatten.diagnostics()
    );

    // Non-`Promise` explicit return type on `async` function (`E2001`).
    let non_promise = run_sema("async function bad(): int { return 1 }");
    assert!(
        has_code(&non_promise, SemaErrorCode::TypeMismatch),
        "expected E2001 for non-Promise async return, got {:?}",
        non_promise.diagnostics()
    );

    // Type predicate return on `async` function (`E1008`).
    let pred_async = run_sema("async function pred(x: Object): x is string { return true }");
    assert!(
        has_code(&pred_async, SemaErrorCode::InvalidDeclaration),
        "expected E1008 for async type predicate, got {:?}",
        pred_async.diagnostics()
    );

    // Missing return in `async` function returning `Promise<int>` (`E3005`).
    let missing_ret = run_sema(
        r#"
async function maybe(cond: bool): Promise<int> {
    if (cond) {
        return 1
    }
}
"#,
    );
    assert!(
        has_code(&missing_ret, SemaErrorCode::MissingReturn),
        "expected E3005 for missing return in async function, got {:?}",
        missing_ret.diagnostics()
    );
}

/// Verifies top-level `await`, invalid `await` contexts (`E3006`), non-`Promise` `await` (`E2005`), and `try` × `async`.
#[test]
fn await_contexts_and_try_async_integration() {
    let ok_src = r#"
async function fetchNum(): Promise<int> {
    return 10
}

let topVal: int = await fetchNum()

function parseNum(): Result<int, string> {
    return Ok(5)
}

async function computeExplicit(): Promise<Result<int, string>> {
    let a = try parseNum()
    let b = await fetchNum()
    return Ok(a + b)
}

async function computeInferred() {
    let a = try parseNum()
    return Ok(a)
}
"#;
    let out = run_sema(ok_src);
    assert_no_errors(&out);

    let comp_inf_sym = find_symbol_by_name(&out, "computeInferred").unwrap();
    let comp_inf_ty = out.model.symbols.get(comp_inf_sym).ty.unwrap();
    assert_eq!(
        out.model.types.format_ty(comp_inf_ty, &out.model.symbols),
        "() => Promise<Result<int, string>>"
    );

    let sync_await = run_sema(
        r#"
async function get(): Promise<int> { return 1 }
function syncFn(): int { return await get() }
"#,
    );
    assert!(
        has_code(&sync_await, SemaErrorCode::InvalidControlFlowContext),
        "expected E3006 for sync await, got {:?}",
        sync_await.diagnostics()
    );

    let defer_await = run_sema(
        r#"
async function get(): Promise<int> { return 1 }
async function f(): Promise<void> {
    defer {
        let _x = await get()
    }
}
"#,
    );
    assert!(
        has_code(&defer_await, SemaErrorCode::InvalidControlFlowContext),
        "expected E3006 for defer await, got {:?}",
        defer_await.diagnostics()
    );

    let field_await = run_sema(
        r#"
async function get(): Promise<int> { return 1 }
class C {
    x: int = await get()
}
"#,
    );
    assert!(
        has_code(&field_await, SemaErrorCode::InvalidControlFlowContext),
        "expected E3006 for field initializer await, got {:?}",
        field_await.diagnostics()
    );

    let default_arg_await = run_sema(
        r#"
async function get(): Promise<int> { return 1 }
async function f(x: int = await get()): Promise<int> { return x }
"#,
    );
    assert!(
        has_code(&default_arg_await, SemaErrorCode::InvalidControlFlowContext),
        "expected E3006 for default arg await, got {:?}",
        default_arg_await.diagnostics()
    );

    let await_non_promise = run_sema("let x: int = await 42");
    assert!(
        has_code(&await_non_promise, SemaErrorCode::InvalidCastOrOperator),
        "expected E2005 for `await 42`, got {:?}",
        await_non_promise.diagnostics()
    );

    let bad_try_non_result = run_sema(
        r#"
function parseNum(): Result<int, string> { return Ok(1) }
async function f(): Promise<int> {
    let a = try parseNum()
    return a
}
"#,
    );
    assert!(
        has_code(
            &bad_try_non_result,
            SemaErrorCode::InvalidControlFlowContext
        ),
        "expected E3006 for `try` in `Promise<int>`, got {:?}",
        bad_try_non_result.diagnostics()
    );

    let bad_try_err_mismatch = run_sema(
        r#"
function parseNum(): Result<int, int> { return Ok(1) }
async function f(): Promise<Result<int, string>> {
    let a = try parseNum()
    return Ok(a)
}
"#,
    );
    assert!(
        has_code(&bad_try_err_mismatch, SemaErrorCode::TypeMismatch),
        "expected E2001 for `try` error type mismatch in async, got {:?}",
        bad_try_err_mismatch.diagnostics()
    );
}

// ---------------------------------------------------------------------------
// 3. async Safety: Borrow Params (E3007) & struct/anon-struct this snapshot
// ---------------------------------------------------------------------------

/// Verifies `async` second-class borrow parameter rejection (`E3007`) and immutable `this` snapshot in `struct`/anonymous-struct `async` methods (`E3002`/`E3003`).
#[test]
fn async_borrow_params_and_struct_this_snapshot() {
    let borrow_cases = [
        "async function f(x: &int): Promise<void> {}",
        "async function g(s: Span<int>): Promise<void> {}",
        "const h = async (x: &const int): Promise<void> => {}",
    ];
    for src in borrow_cases {
        let out = run_sema(src);
        assert!(
            has_code(&out, SemaErrorCode::ReferenceEscape),
            "expected E3007 for `{src}`, got {:?}",
            out.diagnostics()
        );
    }

    let ok_struct_async = run_sema(
        r#"
struct Counter {
    x: int
    inc(): void {
        this.x += 1
    }
    async read(): Promise<int> {
        return this.x
    }
}
"#,
    );
    assert_no_errors(&ok_struct_async);

    let bad_struct_write = run_sema(
        r#"
struct Counter {
    x: int
    async bump(): Promise<void> {
        this.x = 1
    }
}
"#,
    );
    assert!(
        has_code(&bad_struct_write, SemaErrorCode::ImmutableMutation),
        "expected E3002 for field write in async struct method, got {:?}",
        bad_struct_write.diagnostics()
    );

    let bad_struct_mut_call = run_sema(
        r#"
struct Counter {
    x: int
    inc(): void {
        this.x += 1
    }
    async bump(): Promise<void> {
        this.inc()
    }
}
"#,
    );
    assert!(
        has_code(&bad_struct_mut_call, SemaErrorCode::MutatingMethodOnConst),
        "expected E3003 for mutating call in async struct method, got {:?}",
        bad_struct_mut_call.diagnostics()
    );

    let bad_anon_mut = run_sema(
        r#"
let obj = {
    x: 0,
    async bump(): Promise<void> {
        this.x = 1
    }
}
"#,
    );
    assert!(
        has_code(&bad_anon_mut, SemaErrorCode::ImmutableMutation),
        "expected E3002 for field write in async anon-struct method, got {:?}",
        bad_anon_mut.diagnostics()
    );
}

// ---------------------------------------------------------------------------
// 4. spawn & Static Sendable Safety (E3009)
// ---------------------------------------------------------------------------

/// Verifies `spawn` flattening, contextual typing, function references, indirect call ban, and static `Sendable` checks.
#[test]
fn spawn_and_sendable_safety() {
    let ok_src = r#"
const GLOBAL_VAL: int = 10

function workerFn(): int {
    return GLOBAL_VAL
}

class Worker {
    static readonly LIMIT: int = 5
    static run(): int {
        return Worker.LIMIT
    }
}

struct SafePoint {
    x: int
    y: int
    readInTask(): Promise<int> {
        return spawn(() => this.x + this.y)
    }
}

async function test(): Promise<void> {
    let p1 = spawn(workerFn)
    let p2 = spawn(Worker.run)
    let p3 = spawn(async () => 42)
    let p4: Promise<int> = spawn(async () => 42)
    let x: int = await spawn(() => 42)
    let ch = new Channel<string>()
    let p5 = spawn(() => {
        console.log("working")
        ch.send("ok")
    })
    let _r1 = await p1
    let _r2 = await p2
    let _r3: double = await p3
    let _r4 = await p4
    await p5
    let _msg = await ch.recv()
    let _useX = x
}
"#;
    assert_no_errors(&run_sema(ok_src));

    // General function variable passed to `spawn` (`E3009`).
    let indirect = run_sema(
        r#"
function work(): int { return 1 }
let f: () => int = work
let p = spawn(f)
"#,
    );
    assert!(
        has_code(&indirect, SemaErrorCode::NotSendable),
        "expected E3009 for indirect spawn operand, got {:?}",
        indirect.diagnostics()
    );

    // Non-function and wrong-arity `spawn` operands.
    let non_fn = run_sema("let p = spawn(42)");
    assert!(
        has_code(&non_fn, SemaErrorCode::InvalidCastOrOperator),
        "expected E2005 for `spawn(42)`, got {:?}",
        non_fn.diagnostics()
    );
    let wrong_arity = run_sema("let p = spawn((x: int) => x)");
    assert!(
        has_code(&wrong_arity, SemaErrorCode::ArgumentCountMismatch),
        "expected E2006 for non-zero-arg spawn, got {:?}",
        wrong_arity.diagnostics()
    );

    // Reassigned/mutated `let` captures (before or after `spawn`, inside `spawn`, or via mutating struct method).
    let mutated_let_cases = [
        "function f(): void { let x = 1; let _p = spawn(() => x); x = 2; }",
        "function f(): void { let x = 1; let _p = spawn(() => { x = 2; }); }",
        r#"
struct Point {
    x: int
    inc(): void { this.x += 1 }
}
function f(): void {
    let p = Point { x: 0 }
    let _t = spawn(() => p.x)
    p.inc()
}
"#,
    ];
    for src in mutated_let_cases {
        let out = run_sema(src);
        assert!(
            has_code(&out, SemaErrorCode::NotSendable),
            "expected E3009 for mutated let capture in `{src}`, got {:?}",
            out.diagnostics()
        );
    }

    // Non-Sendable captures and return types.
    let non_sendable_cases = [
        "class User { n: int = 0 }\nfunction f(): void { const u = new User(); let _p = spawn(() => u.n); }",
        "function f(): void { const arr = [1, 2]; let _p = spawn(() => arr.length); }",
        "function f(): void { const m = { \"a\": 1 }; let _p = spawn(() => m.size); }",
        "function f(p: *int): void { let _t = spawn(() => p); }",
        "function f(cb: () => int): void { let _t = spawn(() => cb()); }",
        "function f(p: Promise<int>): void { let _t = spawn(() => p); }",
        "class User { n: int = 0 }\nstruct Wrap { u: User }\nfunction f(w: Wrap): void { let _t = spawn(() => w); }",
        "class User { n: int = 0 }\nfunction f(): void { let _t = spawn(() => new User()); }",
        "function f(): void { let _t = spawn(() => [1, 2]); }",
        "class BoxCls { x: int = 0; go(): Promise<int> { return spawn(() => this.x); } }",
        "class User { n: int = 0 }\nstruct BadS { u: User; go(): Promise<int> { return spawn(() => this.u.n); } }",
    ];
    for src in non_sendable_cases {
        let out = run_sema(src);
        assert!(
            has_code(&out, SemaErrorCode::NotSendable),
            "expected E3009 for `{src}`, got {:?}",
            out.diagnostics()
        );
    }

    // Mutable global `let` and non-`readonly` `static` field access inside `spawn`.
    let global_let = run_sema(
        r#"
let counter: int = 0
function f(): void {
    let _p = spawn(() => counter)
}
"#,
    );
    assert!(
        has_code(&global_let, SemaErrorCode::NotSendable),
        "expected E3009 for global let in spawn, got {:?}",
        global_let.diagnostics()
    );

    let mut_static = run_sema(
        r#"
class State {
    static count: int = 0
}
function f(): void {
    let _p = spawn(() => State.count)
}
"#,
    );
    assert!(
        has_code(&mut_static, SemaErrorCode::NotSendable),
        "expected E3009 for mutable static field in spawn, got {:?}",
        mut_static.diagnostics()
    );
}

// ---------------------------------------------------------------------------
// 5. Design Doc §5.11 Sample Integration Test
// ---------------------------------------------------------------------------

/// Verifies the full `design/design.md` §5.11 async/spawn/Channel sample passes with expected side-table types.
#[test]
fn design_doc_async_concurrency_sample() {
    let src = r#"
struct HttpResponse {
    body: string
}

async function httpGet(url: string): Promise<HttpResponse> {
    return HttpResponse { body: url }
}

// 1. async / await
async function fetchUserData(userId: ulong): Promise<string> {
    console.log(`Fetching user ${userId}...`)
    let res = await httpGet(`https://api.example.com/users/${userId}`)
    return res.body
}

// 2. spawn CPU-parallel computation
function computeHeavyTask(dataSize: int): int {
    let sum = 0
    for (let i = 0; i < dataSize; i += 1) {
        sum += i
    }
    return sum
}

// 3. Channel communication
async function main() {
    let userPromise = fetchUserData(100)

    let calcTask1 = spawn(() => computeHeavyTask(1000000))
    let calcTask2 = spawn(() => computeHeavyTask(2000000))

    let ch = new Channel<string>()
    spawn(() => {
        ch.send("Worker task completed!")
    })

    let userData = await userPromise
    let result1 = await calcTask1
    let result2 = await calcTask2
    let message = await ch.recv()

    console.log(`User: ${userData}, Results: ${result1}, ${result2}, Msg: ${message}`)
}
"#;
    let out = run_sema(src);
    assert_no_errors(&out);

    for (name, expected_ty) in [
        ("userData", "string"),
        ("result1", "int"),
        ("result2", "int"),
        ("message", "string"),
    ] {
        let sym = find_symbol_by_name(&out, name)
            .unwrap_or_else(|| panic!("symbol `{name}` should exist"));
        let ty = out.model.symbols.get(sym).ty.unwrap();
        assert_eq!(
            out.model.types.format_ty(ty, &out.model.symbols),
            expected_ty,
            "unexpected type for `{name}`"
        );
    }
}
