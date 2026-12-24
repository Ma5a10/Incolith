// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Tests for Phase 2 function declarations, calls, default arguments, and `__incolith_module_init`.

use incolith_codegen_llvm::{compile_and_verify, CodeGenerator};

use crate::analyze_source;

/// Verifies basic functions, void returns, multiple arguments, and type aliases in signatures.
#[test]
fn test_basic_functions_void_and_type_aliases() {
    let src = r#"
type MyInt = int;
type Weight = double;

let accum: int = 0;

function add_to_accum(delta: MyInt): void {
    accum += delta;
    return;
}

function weighted_sum(a: MyInt, b: MyInt, w: Weight): double {
    add_to_accum(a + b);
    return ((a + b) as Weight) * w;
}

function read_accum(): int {
    return accum;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                jit.run_module_init()?;
                let res = jit.call_3::<i32, i32, f64, f64>("weighted_sum", 4, 6, 1.5)?;
                assert!((res - 15.0).abs() < 1e-12);
                assert_eq!(jit.call_0::<i32>("read_accum")?, 10);
            }
            Ok(())
        })
        .expect("basic functions and type aliases should execute via JIT");
}

/// Verifies forward function references and mutual recursion pass LLVM module verification.
#[test]
fn test_forward_references_and_mutual_recursion_ir() {
    let forward_src = r#"
function caller(x: int): int {
    return callee(x + 1);
}

function callee(y: int): int {
    return y * 3;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(forward_src);
    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signature matches `int caller(int)`.
            unsafe {
                assert_eq!(jit.call_1::<i32, i32>("caller", 6)?, 21);
            }
            Ok(())
        })
        .expect("forward-referenced function call should succeed in JIT");

    let mutual_src = r#"
function ping(n: int): int {
    return pong(n - 1);
}

function pong(n: int): int {
    return ping(n + 1);
}
"#;
    let (_s2, _f2, prog2, sema2) = analyze_source(mutual_src);
    let out = compile_and_verify(&prog2, &sema2.model)
        .expect("mutually recursive functions should compile and verify cleanly");
    assert!(out.ir.contains("define i32 @__ih_f4_ping(i32"));
    assert!(out.ir.contains("define i32 @__ih_f4_pong(i32"));
    assert!(out.ir.contains("call i32 @__ih_f4_pong"));
    assert!(out.ir.contains("call i32 @__ih_f4_ping"));
}

/// Verifies default arguments: literals, globals, calls, earlier-param references, and nested safety.
#[test]
fn test_default_arguments_including_earlier_params_and_nesting() {
    let src = r#"
const BASE_OFFSET: int = 100;

function helper(v: int): int {
    return v + 5;
}

function compute(a: int, b: int = a * 2, c: int = b + helper(1)): int {
    return a * 1000 + b * 10 + c;
}

function outer(a: int, b: int = a + BASE_OFFSET): int {
    // Nested call with defaults must not overwrite `outer`'s `a` or `b` parameter slots.
    let inner = compute(2);
    return inner + a + b;
}

function test_c1(): int {
    return compute(3);
}

function test_c2(): int {
    return compute(3, 4);
}

function test_c3(): int {
    return compute(3, 4, 5);
}

function test_outer(): int {
    return outer(7);
}

function test_defaults(): int {
    return test_c1() + test_c2() + test_c3() + test_outer();
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                jit.run_module_init()?;
                // compute(3) => a=3, b=6, c=6+6=12 => 3000 + 60 + 12 = 3072
                assert_eq!(jit.call_0::<i32>("test_c1")?, 3072);
                // compute(3, 4) => a=3, b=4, c=4+6=10 => 3000 + 40 + 10 = 3050
                assert_eq!(jit.call_0::<i32>("test_c2")?, 3050);
                // compute(3, 4, 5) => 3045
                assert_eq!(jit.call_0::<i32>("test_c3")?, 3045);
                // outer(7) => a=7, b=107, inner=compute(2)=(2000+40+10=2050) => 2050 + 7 + 107 = 2164
                assert_eq!(jit.call_0::<i32>("test_outer")?, 2164);
                // Total = 3072 + 3050 + 3045 + 2164 = 11331
                assert_eq!(jit.call_0::<i32>("test_defaults")?, 11331);
            }
            Ok(())
        })
        .expect("default arguments JIT execution should succeed");
}

/// Verifies top-level initialization order, `main()` auto-init, and the idempotency guard.
#[test]
fn test_module_init_auto_call_and_idempotency() {
    let src = r#"
let counter: int = 0;

function bump_init(step: int): int {
    counter += step;
    return counter;
}

const FIRST = bump_init(10);
let second = FIRST + bump_init(5);
counter += 3;

function main(): int {
    return FIRST * 1000 + second * 10 + counter;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            assert!(jit.has_symbol("__incolith_module_init"));
            // SAFETY: `main` and `__incolith_module_init` match expected C-ABI signatures.
            unsafe {
                // `main` invokes `__incolith_module_init` once automatically.
                // FIRST = 10 (counter=10), second = 10 + 15 = 25 (counter=15), then counter += 3 => 18.
                // Result: 10*1000 + 25*10 + 18 = 10268
                assert_eq!(jit.call_0::<i32>("main")?, 10268);

                // Calling `run_module_init` and `main` again must NOT re-execute top-level statements.
                jit.run_module_init()?;
                assert_eq!(jit.call_0::<i32>("main")?, 10268);
            }
            Ok(())
        })
        .expect("module init auto-call and idempotency should succeed");
}

/// Verifies empty modules still emit `__incolith_module_init` so `run_module_init()` succeeds cleanly.
#[test]
fn test_empty_module_emits_callable_module_init() {
    let (_sources, _fid, program, sema_out) = analyze_source("");
    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            assert!(jit.has_symbol("__incolith_module_init"));
            // SAFETY: `__incolith_module_init` has signature `void()`.
            unsafe {
                jit.run_module_init()?;
            }
            Ok(())
        })
        .expect("empty module should provide callable `__incolith_module_init`");
}
