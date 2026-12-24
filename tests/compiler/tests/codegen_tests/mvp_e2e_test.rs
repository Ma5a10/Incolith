// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! End-to-end Phase 4 MVP checkpoint tests mirroring `check_core_test.rs` value-type and function subsets.

use incolith_codegen_llvm::{compile_to_ir, CodeGenerator, CodegenErrorCode};

use crate::analyze_source;

/// Compiles, verifies, and JIT-executes the Phase 3 MVP checkpoint value-type and function subset.
#[test]
fn test_mvp_e2e_vector2_fibonacci_and_reverse_inference() {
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

const FACTOR: int = 2;
let global_acc: int = 0;

function fib(n: int): int {
    if (n <= 1) {
        return n;
    }
    return fib(n - 1) + fib(n - 2);
}

function sum_loop(limit: int): int {
    let acc = 0;
    for (let i = 1; i <= limit; i += 1) {
        acc += i;
    }
    return acc;
}

function main(): int {
    let f = fib(10);
    let s = sum_loop(10);
    let v = new Vector2(3.0, 4.0);
    v.add(1.0, 2.0);
    let len_sq = v.lengthSq() as int;
    global_acc = (f + s + len_sq) * FACTOR;
    // `f` = 55, `s` = 55, `v` = (4, 6) => `len_sq` = 52; `(55 + 55 + 52) * 2` = 324.
    return global_acc;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    CodeGenerator::new()
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: `main` (`i32()`) automatically invokes `__incolith_module_init`, and `fib` takes `i32 -> i32`.
            unsafe {
                assert_eq!(jit.call_0::<i32>("main")?, 324);
                assert_eq!(jit.call_1::<i32, i32>("fib", 10)?, 55);
            }
            Ok(())
        })
        .expect("MVP E2E checkpoint program should compile and JIT-execute cleanly");
}

/// Verifies that MVP-excluded constructs from the full checkpoint return `E6001` with valid spans without panicking.
#[test]
fn test_mvp_excluded_constructs_emit_e6001_cleanly() {
    let cases = [
        (
            "class Account { readonly id: int; constructor(id: int) { this.id = id; } }\n",
            "class",
        ),
        ("function greet(): string { return \"hello\"; }\n", "string"),
        (
            "function sum(arr: int[]): int { return arr.length; }\n",
            "array",
        ),
        (
            "function log_it(): void { console.log(\"hi\"); }\n",
            "console.log",
        ),
    ];

    for (src, label) in cases {
        let (_sources, fid, program, sema_out) = analyze_source(src);
        let err = compile_to_ir(&program, &sema_out.model)
            .expect_err(&format!("{label} should emit E6001 in codegen MVP"));
        assert_eq!(
            err.code,
            CodegenErrorCode::UnsupportedFeature,
            "unexpected error for {label}: {err:?}"
        );
        assert_eq!(err.file_id, Some(fid));
        let span = err
            .span
            .expect("E6001 for MVP-excluded construct must carry a span");
        assert!(!span.is_dummy(), "span for {label} must not be dummy");
    }
}
