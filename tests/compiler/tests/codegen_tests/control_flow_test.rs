// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Tests for Phase 3 control flow, short-circuit logic, ternary expressions, and labeled jumps.

use incolith_codegen_llvm::{compile_and_verify, compile_to_ir, CodeGenerator, CodegenErrorCode};

use crate::analyze_source;

/// Verifies `if`/`else if`/`else`, nested branches, all-branch `return`, and dead-code elision.
#[test]
fn test_if_else_and_early_returns() {
    let src = r#"
function classify(x: int): int {
    if (x < 0) {
        return -1;
        x = 999;
    } else if (x == 0) {
        return 0;
    } else {
        return 1;
    }
}

function clamp_positive(x: int, limit: int): int {
    let out = x;
    if (out < 0) {
        out = 0;
    }
    if (out > limit) {
        out = limit;
    }
    return out;
}

function nested_if(a: int, b: int): int {
    if (a > 0) {
        if (b > 0) {
            return a + b;
        } else {
            return a - b;
        }
    }
    return b;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let ir_out = compile_and_verify(&program, &sema_out.model)
        .expect("if/else functions should verify cleanly");
    let classify_ir = ir_out
        .ir
        .split("define i32 @__ih_f8_classify")
        .nth(1)
        .and_then(|rest| rest.split("\n}").next())
        .expect("IR should define `__ih_f8_classify`");
    assert!(
        !classify_ir.contains("if_merge:"),
        "all-returning if/else in `classify` should omit `if_merge`:\n{classify_ir}"
    );

    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                assert_eq!(jit.call_1::<i32, i32>("classify", -5)?, -1);
                assert_eq!(jit.call_1::<i32, i32>("classify", 0)?, 0);
                assert_eq!(jit.call_1::<i32, i32>("classify", 42)?, 1);

                assert_eq!(jit.call_2::<i32, i32, i32>("clamp_positive", -3, 10)?, 0);
                assert_eq!(jit.call_2::<i32, i32, i32>("clamp_positive", 7, 10)?, 7);
                assert_eq!(jit.call_2::<i32, i32, i32>("clamp_positive", 25, 10)?, 10);

                assert_eq!(jit.call_2::<i32, i32, i32>("nested_if", 3, 4)?, 7);
                assert_eq!(jit.call_2::<i32, i32, i32>("nested_if", 3, -4)?, 7);
                assert_eq!(jit.call_2::<i32, i32, i32>("nested_if", 0, 9)?, 9);
            }
            Ok(())
        })
        .expect("if/else JIT execution should succeed");
}

/// Verifies ternary conditionals including nesting, embedded short-circuit logic, `void`, and `never` branches.
#[test]
fn test_ternary_nested_logical_void_and_never() {
    let src = r#"
let log_acc: int = 0;

function bump(delta: int): void {
    log_acc += delta;
}

function pick(c: bool, a: int, b: int): int {
    return c ? a : b;
}

function nested_and_logical(a: int, b: int, c: int): int {
    let flag = (a > 0)
        ? (b > 0 && c > 0)
        : (b < 0 || c < 0);
    return flag ? (a > b ? 100 : 200) : (c > 0 ? 300 : 400);
}

function side_effect_ternary(c: bool): int {
    c ? bump(10) : bump(20);
    return log_acc;
}

function diverge(): never {
    while (true) {}
}

function one_sided_never(c: bool): int {
    return c ? diverge() : 77;
}

function other_sided_never(c: bool): int {
    return c ? 88 : diverge();
}

function both_never(c: bool): never {
    return c ? diverge() : diverge();
}

function never_cond(): int {
    if (diverge()) {
        return 1;
    }
    return 2;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let _ir = compile_and_verify(&program, &sema_out.model)
        .expect("ternary with nesting, void, and never should verify cleanly");

    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                jit.run_module_init()?;
                assert_eq!(jit.call_3::<bool, i32, i32, i32>("pick", true, 11, 22)?, 11);
                assert_eq!(
                    jit.call_3::<bool, i32, i32, i32>("pick", false, 11, 22)?,
                    22
                );

                assert_eq!(
                    jit.call_3::<i32, i32, i32, i32>("nested_and_logical", 5, 2, 1)?,
                    100
                );
                assert_eq!(
                    jit.call_3::<i32, i32, i32, i32>("nested_and_logical", 2, 5, 1)?,
                    200
                );
                assert_eq!(
                    jit.call_3::<i32, i32, i32, i32>("nested_and_logical", 5, 0, 1)?,
                    300
                );
                assert_eq!(
                    jit.call_3::<i32, i32, i32, i32>("nested_and_logical", -1, 0, -2)?,
                    200
                );
                assert_eq!(
                    jit.call_3::<i32, i32, i32, i32>("nested_and_logical", -1, 1, 2)?,
                    300
                );

                assert_eq!(jit.call_1::<bool, i32>("side_effect_ternary", true)?, 10);
                assert_eq!(jit.call_1::<bool, i32>("side_effect_ternary", false)?, 30);

                // Safe non-diverging paths of one-sided `never` ternaries.
                assert_eq!(jit.call_1::<bool, i32>("one_sided_never", false)?, 77);
                assert_eq!(jit.call_1::<bool, i32>("other_sided_never", true)?, 88);
            }
            Ok(())
        })
        .expect("ternary JIT execution should succeed");
}

/// Verifies short-circuit `&&` and `||` truth tables, chaining, and side-effect non-execution.
#[test]
fn test_short_circuit_logical_and_or() {
    let src = r#"
let hits: int = 0;

function reset_hits(): void {
    hits = 0;
}

function get_hits(): int {
    return hits;
}

function tick(res: bool): bool {
    hits += 1;
    return res;
}

function and_op(a: bool, b: bool): bool {
    return a && b;
}

function or_op(a: bool, b: bool): bool {
    return a || b;
}

function chain_eval(a: bool, b: bool, c: bool): bool {
    return (a && tick(b)) || tick(c);
}

function diverge(): never {
    while (true) {}
}

function safe_never_rhs(a: bool): bool {
    return (a && false) && diverge();
}

function safe_or_never_rhs(): bool {
    return true || diverge();
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let _ir = compile_and_verify(&program, &sema_out.model)
        .expect("short-circuit logical expressions should verify cleanly");

    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                jit.run_module_init()?;
                assert!(!jit.call_2::<bool, bool, bool>("and_op", false, false)?);
                assert!(!jit.call_2::<bool, bool, bool>("and_op", false, true)?);
                assert!(!jit.call_2::<bool, bool, bool>("and_op", true, false)?);
                assert!(jit.call_2::<bool, bool, bool>("and_op", true, true)?);

                assert!(!jit.call_2::<bool, bool, bool>("or_op", false, false)?);
                assert!(jit.call_2::<bool, bool, bool>("or_op", false, true)?);
                assert!(jit.call_2::<bool, bool, bool>("or_op", true, false)?);
                assert!(jit.call_2::<bool, bool, bool>("or_op", true, true)?);

                // `false && tick(b)` skips first `tick`, then `|| tick(c)` evaluates second `tick`.
                jit.call_0::<()>("reset_hits")?;
                assert!(jit.call_3::<bool, bool, bool, bool>("chain_eval", false, true, true)?);
                assert_eq!(jit.call_0::<i32>("get_hits")?, 1);

                // `true && tick(true)` returns `true`, short-circuiting `|| tick(c)`.
                jit.call_0::<()>("reset_hits")?;
                assert!(jit.call_3::<bool, bool, bool, bool>("chain_eval", true, true, false)?);
                assert_eq!(jit.call_0::<i32>("get_hits")?, 1);

                // `true && tick(false)` fails, so `|| tick(true)` also evaluates.
                jit.call_0::<()>("reset_hits")?;
                assert!(jit.call_3::<bool, bool, bool, bool>("chain_eval", true, false, true)?);
                assert_eq!(jit.call_0::<i32>("get_hits")?, 2);

                assert!(!jit.call_1::<bool, bool>("safe_never_rhs", true)?);
                assert!(jit.call_0::<bool>("safe_or_never_rhs")?);
            }
            Ok(())
        })
        .expect("short-circuit logical JIT execution should succeed");
}

/// Verifies `&&=` and `||=` short-circuit evaluation, store skipping, and returned values.
#[test]
fn test_logical_compound_assign() {
    let src = r#"
let rhs_calls: int = 0;
let addr_evals: int = 0;

function reset_counts(): void {
    rhs_calls = 0;
    addr_evals = 0;
}

function get_rhs_calls(): int {
    return rhs_calls;
}

function get_addr_evals(): int {
    return addr_evals;
}

function probe(val: bool): bool {
    rhs_calls += 1;
    return val;
}

function pick_ptr(p: *bool): *bool {
    addr_evals += 1;
    return p;
}

function test_and_assign(init: bool, rhs: bool): int {
    let x = init;
    let ret = false;
    unsafe {
        ret = (*pick_ptr(&x) &&= probe(rhs));
    }
    return (x ? 2 : 0) + (ret ? 1 : 0);
}

function test_or_assign(init: bool, rhs: bool): int {
    let x = init;
    let ret = false;
    unsafe {
        ret = (*pick_ptr(&x) ||= probe(rhs));
    }
    return (x ? 2 : 0) + (ret ? 1 : 0);
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let ir_out = compile_and_verify(&program, &sema_out.model)
        .expect("logical compound assignments should verify cleanly");
    assert!(ir_out.ir.contains("land_assign_rhs"));
    assert!(ir_out.ir.contains("lor_assign_rhs"));

    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                jit.run_module_init()?;

                // `false &&= probe(true)` short-circuits: `x == false`, `ret == false`, `rhs_calls == 0`.
                jit.call_0::<()>("reset_counts")?;
                assert_eq!(
                    jit.call_2::<bool, bool, i32>("test_and_assign", false, true)?,
                    0
                );
                assert_eq!(jit.call_0::<i32>("get_rhs_calls")?, 0);
                assert_eq!(jit.call_0::<i32>("get_addr_evals")?, 1);

                // `true &&= probe(false)` evaluates RHS and stores `false`.
                jit.call_0::<()>("reset_counts")?;
                assert_eq!(
                    jit.call_2::<bool, bool, i32>("test_and_assign", true, false)?,
                    0
                );
                assert_eq!(jit.call_0::<i32>("get_rhs_calls")?, 1);
                assert_eq!(jit.call_0::<i32>("get_addr_evals")?, 1);

                // `true &&= probe(true)` evaluates RHS and stores `true`.
                jit.call_0::<()>("reset_counts")?;
                assert_eq!(
                    jit.call_2::<bool, bool, i32>("test_and_assign", true, true)?,
                    3
                );
                assert_eq!(jit.call_0::<i32>("get_rhs_calls")?, 1);

                // `true ||= probe(false)` short-circuits: `x == true`, `ret == true`, `rhs_calls == 0`.
                jit.call_0::<()>("reset_counts")?;
                assert_eq!(
                    jit.call_2::<bool, bool, i32>("test_or_assign", true, false)?,
                    3
                );
                assert_eq!(jit.call_0::<i32>("get_rhs_calls")?, 0);
                assert_eq!(jit.call_0::<i32>("get_addr_evals")?, 1);

                // `false ||= probe(true)` evaluates RHS and stores `true`.
                jit.call_0::<()>("reset_counts")?;
                assert_eq!(
                    jit.call_2::<bool, bool, i32>("test_or_assign", false, true)?,
                    3
                );
                assert_eq!(jit.call_0::<i32>("get_rhs_calls")?, 1);

                // `false ||= probe(false)` evaluates RHS and stores `false`.
                jit.call_0::<()>("reset_counts")?;
                assert_eq!(
                    jit.call_2::<bool, bool, i32>("test_or_assign", false, false)?,
                    0
                );
                assert_eq!(jit.call_0::<i32>("get_rhs_calls")?, 1);
            }
            Ok(())
        })
        .expect("logical compound assignment JIT execution should succeed");
}

/// Verifies `while` loops including recursive/iterative Fibonacci, primality checks, and `while (true)` returns.
#[test]
fn test_while_loops_fibonacci_primes_and_infinite_return() {
    let src = r#"
function fib_rec(n: int): int {
    if (n <= 1) {
        return n;
    }
    return fib_rec(n - 1) + fib_rec(n - 2);
}

function fib_iter(n: int): int {
    if (n <= 1) {
        return n;
    }
    let a = 0;
    let b = 1;
    let i = 2;
    while (i <= n) {
        let next = a + b;
        a = b;
        b = next;
        i += 1;
    }
    return b;
}

function is_prime(n: int): bool {
    if (n < 2) {
        return false;
    }
    let d = 2;
    while (d * d <= n) {
        if (n % d == 0) {
            return false;
        }
        d += 1;
    }
    return true;
}

function find_first_multiple(start: int, factor: int): int {
    let cur = start;
    while ((true)) {
        if (cur % factor == 0) {
            return cur;
        }
        cur += 1;
    }
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let _ir = compile_and_verify(&program, &sema_out.model)
        .expect("while loops and recursive/iterative fib should verify cleanly");

    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                assert_eq!(jit.call_1::<i32, i32>("fib_rec", 10)?, 55);
                assert_eq!(jit.call_1::<i32, i32>("fib_iter", 0)?, 0);
                assert_eq!(jit.call_1::<i32, i32>("fib_iter", 1)?, 1);
                assert_eq!(jit.call_1::<i32, i32>("fib_iter", 10)?, 55);

                assert!(!jit.call_1::<i32, bool>("is_prime", 1)?);
                assert!(jit.call_1::<i32, bool>("is_prime", 2)?);
                assert!(jit.call_1::<i32, bool>("is_prime", 29)?);
                assert!(!jit.call_1::<i32, bool>("is_prime", 49)?);

                assert_eq!(
                    jit.call_2::<i32, i32, i32>("find_first_multiple", 15, 7)?,
                    21
                );
            }
            Ok(())
        })
        .expect("while loop JIT execution should succeed");
}

/// Verifies `do..while` loops including initial-false execution, `continue`, `break`, and `do..while (true)`.
#[test]
fn test_do_while_loops() {
    let src = r#"
function do_once_when_false(n: int): int {
    let acc = 0;
    do {
        acc += 10;
    } while (n > 100);
    return acc;
}

function do_with_continue(limit: int): int {
    let i = 0;
    let sum = 0;
    do {
        i += 1;
        if (i % 2 == 0) {
            continue;
        }
        sum += i;
    } while (i < limit);
    return sum;
}

function do_break_always(): int {
    let x = 5;
    do {
        x += 37;
        break;
    } while (false);
    return x;
}

function do_infinite_return(target: int): int {
    let x = 1;
    do {
        if (x >= target) {
            return x;
        }
        x *= 2;
    } while (true);
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let _ir = compile_and_verify(&program, &sema_out.model)
        .expect("do..while loops should verify cleanly");

    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                assert_eq!(jit.call_1::<i32, i32>("do_once_when_false", 0)?, 10);
                // Odd numbers in 1..=6 are 1 + 3 + 5 = 9.
                assert_eq!(jit.call_1::<i32, i32>("do_with_continue", 6)?, 9);
                assert_eq!(jit.call_0::<i32>("do_break_always")?, 42);
                assert_eq!(jit.call_1::<i32, i32>("do_infinite_return", 20)?, 32);
            }
            Ok(())
        })
        .expect("do..while JIT execution should succeed");
}

/// Verifies C-style `for` loops: `let`/`const`/expr init, multi-update, `for (;;)`, `continue`, and shadowing.
#[test]
fn test_for_loops_standard_and_scoping() {
    let src = r#"
function sum_to(n: int): int {
    let total = 0;
    for (let i = 1; i <= n; i++) {
        total += i;
    }
    return total;
}

function for_continue_hits_update(n: int): int {
    let odd_sum = 0;
    for (let i = 0; i < n; i++) {
        if (i % 2 == 0) {
            continue;
        }
        odd_sum += i;
    }
    return odd_sum;
}

function for_multi_and_shadowing(): int {
    let i = 1000;
    let acc = 0;
    for (let i = 0, j = 10; i < j; i++, j--) {
        acc += i * 10 + j;
    }
    return i + acc;
}

function for_const_and_expr_init(start: int): int {
    let cur = 0;
    for (const step = 3; cur < 20; ) {
        cur += step;
    }
    let k = 0;
    for (k = start; k < 10; k += 2) {
        cur += k;
    }
    return cur;
}

function for_infinite_return(limit: int): int {
    let n = 0;
    for (;;) {
        n += 1;
        if (n * n > limit) {
            return n;
        }
    }
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let _ir = compile_and_verify(&program, &sema_out.model)
        .expect("standard for loops should verify cleanly");

    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                assert_eq!(jit.call_1::<i32, i32>("sum_to", 10)?, 55);
                // Odd numbers < 10: 1 + 3 + 5 + 7 + 9 = 25.
                assert_eq!(jit.call_1::<i32, i32>("for_continue_hits_update", 10)?, 25);
                // Pairs (i, j): (0,10)=10, (1,9)=19, (2,8)=28, (3,7)=37, (4,6)=46 => sum=140, outer i=1000.
                assert_eq!(jit.call_0::<i32>("for_multi_and_shadowing")?, 1140);
                // First loop: cur reaches 21 (7*3). Second loop with start=5: k=5,7,9 => +21 => 42.
                assert_eq!(jit.call_1::<i32, i32>("for_const_and_expr_init", 5)?, 42);
                assert_eq!(jit.call_1::<i32, i32>("for_infinite_return", 50)?, 8);
            }
            Ok(())
        })
        .expect("for loop JIT execution should succeed");
}

/// Verifies labeled loops, stacked loop labels, and `break label` on non-loop statements.
#[test]
fn test_labeled_loops_stacked_and_non_loop_blocks() {
    let src = r#"
function nested_labeled_loops(): int {
    let score = 0;
    outer: for (let i = 0; i < 5; i++) {
        inner: for (let j = 0; j < 5; j++) {
            if (j == 2) {
                continue outer;
            }
            if (i == 3 && j == 1) {
                break outer;
            }
            if (j == 0 && i == 1) {
                continue inner;
            }
            score += 1;
        }
    }
    return score;
}

function stacked_loop_labels(): int {
    let i = 0;
    let acc = 0;
    a: b: while (i < 10) {
        i += 1;
        if (i % 2 == 0) {
            continue a;
        }
        if (i == 7) {
            break b;
        }
        acc += i;
    }
    return acc;
}

function labeled_non_loop_block_and_if(x: int): int {
    let out = 0;
    blk: {
        out = 10;
        if (x < 0) {
            break blk;
        }
        out += x;
    }

    cond_lbl: if (x > 100) {
        out += 1000;
        if (x == 150) {
            break cond_lbl;
        }
        out += 50;
    }

    done_blk: {
        if (x == 999) {
            return -999;
        } else {
            return out;
        }
    }
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let _ir = compile_and_verify(&program, &sema_out.model)
        .expect("labeled loops and non-loop blocks should verify cleanly");

    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                // i=0: j=0,1 (+2) -> j=2 continue outer
                // i=1: j=0 continue inner, j=1 (+1) -> j=2 continue outer
                // i=2: j=0,1 (+2) -> j=2 continue outer
                // i=3: j=0 (+1), j=1 break outer
                // Total = 6
                assert_eq!(jit.call_0::<i32>("nested_labeled_loops")?, 6);

                // Odd numbers < 7: 1 + 3 + 5 = 9.
                assert_eq!(jit.call_0::<i32>("stacked_loop_labels")?, 9);

                assert_eq!(
                    jit.call_1::<i32, i32>("labeled_non_loop_block_and_if", -5)?,
                    10
                );
                assert_eq!(
                    jit.call_1::<i32, i32>("labeled_non_loop_block_and_if", 5)?,
                    15
                );
                assert_eq!(
                    jit.call_1::<i32, i32>("labeled_non_loop_block_and_if", 150)?,
                    1160
                );
                assert_eq!(
                    jit.call_1::<i32, i32>("labeled_non_loop_block_and_if", 200)?,
                    1260
                );
                assert_eq!(
                    jit.call_1::<i32, i32>("labeled_non_loop_block_and_if", 999)?,
                    -999
                );
            }
            Ok(())
        })
        .expect("labeled control-flow JIT execution should succeed");
}

/// Verifies top-level control flow executes cleanly inside `__incolith_module_init` before `main`.
#[test]
fn test_top_level_control_flow_in_module_init() {
    let src = r#"
let even_sum: int = 0;

for (let i = 1; i <= 10; i++) {
    if (i % 2 == 0) {
        even_sum += i;
    }
}

function main(): int {
    return even_sum;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let _ir = compile_and_verify(&program, &sema_out.model)
        .expect("top-level control flow should verify cleanly");

    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: `main` takes no args and returns `i32`.
            unsafe {
                assert_eq!(jit.call_raw_0::<i32>("main")?, 30);
            }
            Ok(())
        })
        .expect("top-level control flow JIT execution should succeed");
}

/// Verifies `for..of` emits `E6001` and non-void functions missing a return path emit `E6003`.
#[test]
fn test_control_flow_e6001_and_missing_return_e6003() {
    let for_of_src = r#"
function f(): void {
    let xs = [1, 2, 3];
    for (let x of xs) {
        let _ = x;
    }
}
"#;
    let (_sources, fid, program, sema_out) = analyze_source(for_of_src);
    let err =
        compile_to_ir(&program, &sema_out.model).expect_err("for..of should emit E6001 in Phase 3");
    assert_eq!(err.code, CodegenErrorCode::UnsupportedFeature);
    assert_eq!(err.file_id, Some(fid));
    assert!(err.span.is_some_and(|s| !s.is_dummy()));

    let missing_ret_src = r#"
function bad(c: bool): int {
    if (c) {
        return 1;
    }
}
"#;
    let mut sources2 = incolith_diag::SourceMap::new();
    let fid2 = sources2.add_file("missing_ret.inh", missing_ret_src);
    let parsed2 = incolith_parse::parse(missing_ret_src);
    assert!(!parsed2.has_errors());
    let sema2 = incolith_sema::analyze(&parsed2.program, fid2);
    assert!(
        sema2
            .diagnostics()
            .iter()
            .any(|d| d.code.as_deref() == Some("E3005")),
        "expected E3005 from sema, got {:?}",
        sema2.diagnostics()
    );
    let err2 = compile_to_ir(&parsed2.program, &sema2.model)
        .expect_err("non-void function without return on else path should emit E6003");
    assert_eq!(err2.code, CodegenErrorCode::IrGenerationFailed);
}
