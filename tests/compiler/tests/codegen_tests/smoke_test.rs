// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Smoke and thread-safety tests for `incolith_codegen_llvm` IR emission and JIT execution.

use std::thread;

use incolith_codegen_llvm::{init_native_target, CodeGenerator, CodegenErrorCode};

/// Verifies that `inkwell` can construct, verify, and print a minimal LLVM IR module.
#[test]
fn test_llvm_smoke_emit_ir() {
    let codegen = CodeGenerator::new();
    let ir = codegen
        .emit_smoke_ir("smoke_module")
        .expect("LLVM IR smoke generation should succeed");

    assert!(
        ir.contains("define i32 @add(i32"),
        "missing @add in IR:\n{ir}"
    );
    assert!(ir.contains("add i32"), "missing integer add in IR:\n{ir}");
    assert!(
        ir.contains("define i32 @main()"),
        "missing @main in IR:\n{ir}"
    );
    assert!(
        ir.contains("call i32 @add(i32 20, i32 22)"),
        "missing call in IR:\n{ir}"
    );
}

/// Verifies that `inkwell` can JIT-compile and execute a minimal native function on this host.
#[test]
fn test_llvm_smoke_jit_execution() {
    let codegen = CodeGenerator::new();
    let result = codegen
        .run_smoke_jit(20, 22)
        .expect("LLVM JIT smoke execution should succeed");

    assert_eq!(result, 42);
}

/// Verifies multi-call execution, symbol lookup, and `E6005` error reporting within one `JitSession`.
#[test]
fn test_llvm_smoke_jit_session_multi_call() {
    let codegen = CodeGenerator::new();
    codegen
        .with_smoke_jit("smoke_session", |jit| {
            assert!(jit.has_symbol("add"));
            assert!(jit.has_symbol("main"));
            assert!(!jit.has_symbol("does_not_exist"));

            // SAFETY: Smoke module defines `i32 @add(i32, i32)` and `i32 @main()`.
            unsafe {
                assert_eq!(jit.call_raw_2::<i32, i32, i32>("add", 10, 32)?, 42);
                assert_eq!(jit.call_raw_2::<i32, i32, i32>("add", -7, 12)?, 5);
                assert_eq!(jit.call_raw_0::<i32>("main")?, 42);

                let missing = jit.call_raw_0::<i32>("does_not_exist");
                let err = missing.expect_err("missing JIT symbol should fail");
                assert_eq!(err.code, CodegenErrorCode::JitExecutionFailed);
            }
            Ok(())
        })
        .expect("smoke JIT session should succeed");
}

/// Verifies that concurrent native target initialization and JIT execution across threads are safe.
#[test]
fn test_llvm_native_target_init_is_thread_safe() {
    let handles: Vec<_> = (0..4)
        .map(|i| {
            thread::spawn(move || {
                init_native_target().expect("native target init should succeed across threads");
                let codegen = CodeGenerator::new();
                let res = codegen
                    .run_smoke_jit(i, 40)
                    .expect("parallel JIT execution should succeed");
                assert_eq!(res, i + 40);
            })
        })
        .collect();

    for handle in handles {
        handle.join().expect("worker thread should not panic");
    }
}
