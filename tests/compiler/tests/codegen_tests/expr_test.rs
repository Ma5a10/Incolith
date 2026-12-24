// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Tests for Phase 2 expression, operator, cast, pointer, `sizeof`, and `E6001` codegen.

use incolith_codegen_llvm::{compile_to_ir, CodeGenerator, CodegenErrorCode, CodegenOptions};
use incolith_sema::PointerWidth;

use crate::analyze_source;

/// Verifies signed/unsigned integer and floating-point arithmetic (`+`, `-`, `*`, `/`, `%`).
#[test]
fn test_arithmetic_signed_unsigned_and_float() {
    let src = r#"
function signed_ops(a: int, b: int): int {
    let sum = a + b;
    let diff = a - b;
    let prod = a * b;
    let quot = a / b;
    let rem = a % b;
    return sum + diff + prod + quot + rem;
}

function unsigned_ops(a: uint, b: uint): uint {
    return (a / b) * (10 as uint) + (a % b);
}

function float_ops(a: float, b: float): float {
    let two: float = 2.0;
    return (a + b) * (a - b) / two + (a % b);
}

function double_ops(a: double, b: double): double {
    return (a + b) - (a * b) / 2.0 + (a % b);
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                let s = jit.call_2::<i32, i32, i32>("signed_ops", -17, 5)?;
                assert_eq!(s, -124);

                let u = jit.call_2::<u32, u32, u32>("unsigned_ops", 0xFFFF_FFF0, 16)?;
                assert_eq!(u, (0xFFFF_FFF0u32 / 16) * 10 + (0xFFFF_FFF0u32 % 16));

                let f = jit.call_2::<f32, f32, f32>("float_ops", 5.5, 2.0)?;
                let expected_f = (5.5f32 + 2.0f32) * (5.5f32 - 2.0f32) / 2.0f32 + (5.5f32 % 2.0f32);
                assert!((f - expected_f).abs() < 1e-5);

                let d = jit.call_2::<f64, f64, f64>("double_ops", 7.5, 2.5)?;
                let expected_d = (7.5 + 2.5) - (7.5 * 2.5) / 2.0 + (7.5 % 2.5);
                assert!((d - expected_d).abs() < 1e-12);
            }
            Ok(())
        })
        .expect("arithmetic JIT execution should succeed");
}

/// Verifies minimum signed integer literal bounds (`-128i8`, `-32768i16`, `-2147483648i32`, `-9223372036854775808i64`).
#[test]
fn test_negative_integer_literal_min_bounds() {
    let src = r#"
function min_i8(): i8 {
    let x: i8 = -128;
    return x;
}

function min_i16(): i16 {
    let x: i16 = -32768;
    return x;
}

function min_i32(): i32 {
    let x: i32 = -2147483648;
    return x;
}

function min_i64(): i64 {
    let x: i64 = -9223372036854775808;
    return x;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                assert_eq!(jit.call_0::<i8>("min_i8")?, i8::MIN);
                assert_eq!(jit.call_0::<i16>("min_i16")?, i16::MIN);
                assert_eq!(jit.call_0::<i32>("min_i32")?, i32::MIN);
                assert_eq!(jit.call_0::<i64>("min_i64")?, i64::MIN);
            }
            Ok(())
        })
        .expect("min bound literals should execute accurately");
}

/// Verifies integer and floating-point exponentiation (`**`, `**=`), right-associativity, and negative exponents.
#[test]
fn test_exponentiation_int_and_float() {
    let src = r#"
function ipow(a: int, b: int): int {
    return a ** b;
}

function upow(a: ulong, b: ulong): ulong {
    return a ** b;
}

function pow_compound(a: int): int {
    let x = a;
    x **= 4;
    return x;
}

function right_assoc(): int {
    return 2 ** 3 ** 2;
}

function fpow32(a: float, b: float): float {
    return a ** b;
}

function fpow64(a: double, b: double): double {
    return a ** b;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                assert_eq!(jit.call_2::<i32, i32, i32>("ipow", 2, 10)?, 1024);
                assert_eq!(jit.call_2::<i32, i32, i32>("ipow", 0, 0)?, 1);
                assert_eq!(jit.call_2::<i32, i32, i32>("ipow", 0, 5)?, 0);
                assert_eq!(jit.call_2::<i32, i32, i32>("ipow", -3, 3)?, -27);
                assert_eq!(jit.call_2::<i32, i32, i32>("ipow", 2, -3)?, 0);

                assert_eq!(jit.call_2::<u64, u64, u64>("upow", 3, 5)?, 243);
                assert_eq!(jit.call_1::<i32, i32>("pow_compound", 3)?, 81);
                assert_eq!(jit.call_0::<i32>("right_assoc")?, 512);

                let f32_res = jit.call_2::<f32, f32, f32>("fpow32", 2.0, 3.5)?;
                assert!((f32_res - 2.0f32.powf(3.5)).abs() < 1e-5);

                let f64_res = jit.call_2::<f64, f64, f64>("fpow64", 2.0, -3.0)?;
                assert!((f64_res - 0.125).abs() < 1e-12);
            }
            Ok(())
        })
        .expect("exponentiation JIT execution should succeed");
}

/// Verifies bitwise operators (`&`, `|`, `^`, `~`) and wrapping shifts (`<<`, `>>`, `>>>`).
#[test]
fn test_bitwise_and_wrapping_shifts() {
    let src = r#"
function bit_ops(a: int, b: int): int {
    return ((a & b) | (~a ^ b));
}

function shift_ops(x: int, sh: u8): int {
    let a = x << sh;
    let b = (-16 as int) >> 2;
    let c = (-1 as int) >>> 1;
    let d = 1 << 32;
    return a + b + (c >> 28) + d;
}

function shift_64(x: ulong, sh: byte): ulong {
    return (x << sh) >>> 4;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                let b = jit.call_2::<i32, i32, i32>("bit_ops", 0x0F0F, 0x3333)?;
                assert_eq!(b, (0x0F0F & 0x3333) | (!0x0F0F ^ 0x3333));

                let s = jit.call_2::<i32, u8, i32>("shift_ops", 3, 4)?;
                let expected_c = ((-1i32 as u32) >> 1) as i32;
                let expected = (3 << 4) + (-16 >> 2) + (expected_c >> 28) + 1i32.wrapping_shl(32);
                assert_eq!(s, expected);

                let s64 = jit.call_2::<u64, i8, u64>("shift_64", 0x1234, 8)?;
                assert_eq!(s64, (0x1234u64 << 8) >> 4);
            }
            Ok(())
        })
        .expect("bitwise and shift JIT execution should succeed");
}

/// Verifies signed/unsigned, `char`, `bool`, and floating-point comparisons (including `NaN != NaN`).
#[test]
fn test_comparisons_and_nan() {
    let src = r#"
function cmp_signed_vs_unsigned(a: int, b: uint): int {
    let s = (a < 0) as int;
    let u = (b > (0x80000000 as uint)) as int;
    return s * 10 + u;
}

function cmp_char(c1: char, c2: char): int {
    let lt = (c1 < c2) as int;
    let ge = (c1 >= c2) as int;
    return lt * 10 + ge;
}

function cmp_bool(a: int, b: int): int {
    let b1 = a > 0;
    let b2 = b > 0;
    let eq = (b1 == b2) as int;
    let ne = (b1 != b2) as int;
    let inv = (!b1) as int;
    return eq * 100 + ne * 10 + inv;
}

function cmp_nan(): int {
    let zero = 0.0;
    let nan = zero / zero;
    let eq = (nan == nan) as int;
    let ne = (nan != nan) as int;
    let lt = (nan < 1.0) as int;
    return eq * 100 + ne * 10 + lt;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                assert_eq!(
                    jit.call_2::<i32, u32, i32>("cmp_signed_vs_unsigned", -1, 0xFFFF_FFFF)?,
                    11
                );
                assert_eq!(
                    jit.call_2::<i32, u32, i32>("cmp_signed_vs_unsigned", 1, 10)?,
                    0
                );
                assert_eq!(
                    jit.call_2::<u32, u32, i32>("cmp_char", 'a' as u32, 'z' as u32)?,
                    10
                );
                assert_eq!(
                    jit.call_2::<u32, u32, i32>("cmp_char", 'z' as u32, 'z' as u32)?,
                    1
                );
                assert_eq!(jit.call_2::<i32, i32, i32>("cmp_bool", 1, -1)?, 10);
                assert_eq!(jit.call_2::<i32, i32, i32>("cmp_bool", -2, -5)?, 101);
                assert_eq!(jit.call_0::<i32>("cmp_nan")?, 10);
            }
            Ok(())
        })
        .expect("comparison JIT execution should succeed");
}

/// Verifies assignments, compound assignments, chained assignment, inc/dec, and single lvalue evaluation.
#[test]
fn test_assignments_inc_dec_and_single_lvalue_eval() {
    let src = r#"
let calls: int = 0;
let target: int = 10;

function bump_ptr(p: *int): *int {
    calls += 1;
    return p;
}

function test_single_eval(): int {
    unsafe {
        *bump_ptr(&target) += 5;
    }
    return target * 100 + calls;
}

function test_compound_and_chain(start: int): int {
    let a = start;
    let b = 0;
    let c = b = a;
    c += 5;
    c -= 2;
    c *= 3;
    c /= 2;
    c %= 7;
    c <<= 2;
    c >>= 1;
    c |= 1;
    c &= 15;
    c ^= 2;
    return c + b;
}

function test_inc_dec(): int {
    let x = 10;
    let p1 = ++x;
    let p2 = x++;
    let p3 = --x;
    let p4 = x--;
    let f = 2.5;
    let pf = f++;
    return p1 * 10000 + p2 * 1000 + p3 * 100 + p4 * 10 + x + (pf as int);
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                jit.run_module_init()?;
                assert_eq!(jit.call_0::<i32>("test_single_eval")?, 1501);

                let expected_c = ((((((7 + 5 - 2) * 3) / 2) % 7) << 2) >> 1 | 1) & 15 ^ 2;
                assert_eq!(
                    jit.call_1::<i32, i32>("test_compound_and_chain", 7)?,
                    expected_c + 7
                );

                // ++x -> 11 (x=11), x++ -> 11 (x=12), --x -> 11 (x=11), x-- -> 11 (x=10), pf=2.5->2
                let expected_inc = 11 * 10000 + 11 * 1000 + 11 * 100 + 11 * 10 + 10 + 2;
                assert_eq!(jit.call_0::<i32>("test_inc_dec")?, expected_inc);
            }
            Ok(())
        })
        .expect("assignment and inc/dec JIT execution should succeed");
}

/// Verifies explicit `as` casts across integers, floats, `bool`, `char`, and pointers.
#[test]
fn test_explicit_as_casts() {
    let src = r#"
function cast_numeric_and_char(v: int): int {
    let b: byte = v as byte;
    let u: uint = (b as int) as uint;
    let d: double = u as double;
    let f: float = d as float;
    let back: int = f as int;
    let ch: char = 65 as char;
    let ch_i: int = ch as int;
    let flag: int = true as int;
    return back + ch_i + flag;
}

function cast_pointers(addr: size_t): size_t {
    let p: rawptr = addr as rawptr;
    let ip: *int = p as *int;
    let cp: *const int = ip as *const int;
    let n: rawptr = 0 as rawptr;
    let is_null = (n == null) as size_t;
    return (cp as size_t) + is_null;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                // -1 as i8 = -1 -> i32(-1) -> u32(u32::MAX) -> f64 -> f32 -> i32::MAX (saturated)
                let res = jit.call_1::<i32, i32>("cast_numeric_and_char", 12)?;
                assert_eq!(res, 12 + 65 + 1);

                assert_eq!(jit.call_1::<usize, usize>("cast_pointers", 4096)?, 4097);
            }
            Ok(())
        })
        .expect("explicit cast JIT execution should succeed");
}

/// Verifies JIT execution of truncating direct literal casts, `MustBeInt -> double` casts, and non-destructive `{integer}` variable casts.
#[test]
fn test_cast_integer_inference_and_truncation() {
    let src = r#"
function test_casts(): int {
    let b: byte = 300 as byte;
    let shift = 1 << 4;
    let d: double = shift as double;
    let s_i: int = shift;

    let x = 10;
    let xb: byte = x as byte;
    let xn: int = x;

    let y = 65;
    let yc: char = y as char;
    let yi: int = y;

    return (b as int) + (d as int) + s_i + (xb as int) + xn + (yc as int) + yi;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    CodeGenerator::new()
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: `test_casts` returns `i32`.
            unsafe {
                // 44 + 16 + 16 + 10 + 10 + 65 + 65 = 226.
                assert_eq!(jit.call_0::<i32>("test_casts")?, 226);
            }
            Ok(())
        })
        .expect("truncating literal and non-destructive integer cast JIT should succeed");
}

/// Verifies `&x`, `*ptr` read/write, `&T` reference parameters, `null`, and pointer `==`/`!=`.
#[test]
fn test_pointers_references_and_null() {
    let src = r#"
function add_in_place(acc: &int, delta: int): void {
    *acc += delta;
}

function swap_ptrs(a: *int, b: *int): void {
    unsafe {
        let tmp = *a;
        *a = *b;
        *b = tmp;
    }
}

function pointer_ops(): int {
    let x = 10;
    let y = 25;
    add_in_place(&x, 5);
    swap_ptrs(&x, &y);
    let px: *int = &x;
    let p_null: *int = null;
    let non_null = (px != p_null) as int;
    let is_null = (p_null == null) as int;
    return x * 100 + y * 10 + non_null * 2 + is_null;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signatures match compiled Incolith functions.
            unsafe {
                // x becomes 15, then swapped with y=25 => x=25, y=15 => 25*100 + 15*10 + 2 + 1 = 2653
                assert_eq!(jit.call_0::<i32>("pointer_ops")?, 2653);
            }
            Ok(())
        })
        .expect("pointer and reference JIT execution should succeed");
}

/// Verifies `sizeof(Type)` and `sizeof(expr)` (non-evaluation of `expr`, `void == 0`, 64-bit & 32-bit targets).
#[test]
fn test_sizeof_compile_time_and_pointer_widths() {
    let src = r#"
let side_effects = 0;

function trigger(): int {
    side_effects += 1;
    return 42;
}

function sizes(): size_t {
    let a = sizeof(i8);
    let b = sizeof(i16);
    let c = sizeof(int);
    let d = sizeof(long);
    let e = sizeof(double);
    let f = sizeof(rawptr);
    let g = sizeof(size_t);
    let h = sizeof(void);
    let k = sizeof(trigger());
    return a * 1000000 + b * 100000 + c * 10000 + d * 1000 + e * 100 + f * 10 + g + h + k + (side_effects as size_t) * 10000000;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);

    // 64-bit host verification via JIT.
    let cg64 = CodeGenerator::new();
    cg64.with_jit(&program, &sema_out.model, |jit| {
        // SAFETY: Signature matches `size_t sizes()`.
        unsafe {
            jit.run_module_init()?;
            let res = jit.call_0::<u64>("sizes")?;
            // a=1, b=2, c=4, d=8, e=8, f=8, g=8, h=0, k=4, side_effects=0
            let expected = 1_000_000 + 200_000 + 40_000 + 8_000 + 800 + 80 + 8 + 0 + 4;
            assert_eq!(res, expected);
        }
        Ok(())
    })
    .expect("64-bit sizeof JIT execution should succeed");

    // 32-bit target verification via IR inspection (`rawptr`/`size_t` are 4 bytes).
    let cg32 =
        CodeGenerator::with_options(CodegenOptions::new().with_pointer_width(PointerWidth::Bits32));
    let out32 = cg32
        .compile_and_verify(&program, &sema_out.model)
        .expect("32-bit target IR generation should verify");
    assert!(out32.ir.contains("ret i32"));
    assert!(out32.ir.contains("i32 4"));
}

/// Verifies block scoping, lexical shadowing, wildcard bindings, uninitialized zero-init, and comma sequences.
#[test]
fn test_scoping_shadowing_zero_init_and_sequences() {
    let src = r#"
let uninit_global: int;

function bump(x: &int): int {
    *x += 10;
    return *x;
}

function test_misc(): int {
    let uninit_local: int;
    if (true) {
        uninit_local = 0;
    } else {
        uninit_local = 0;
    }
    let init_flt: double = 0.0;
    let init_bool: bool = false;
    let init_ptr: rawptr = null;

    let x = 5;
    {
        let x = 20;
        uninit_local += x;
    }
    let _ = bump(&x);
    let seq = (x += 1, x * 2);
    let extra = (init_flt as int) + (init_bool as int) + ((init_ptr == null) as int) + uninit_global;
    return x + uninit_local + seq + extra;
}
"#;
    let (_sources, _fid, program, sema_out) = analyze_source(src);
    let codegen = CodeGenerator::new();
    codegen
        .with_jit(&program, &sema_out.model, |jit| {
            // SAFETY: Signature matches `int test_misc()`.
            unsafe {
                jit.run_module_init()?;
                // x: 5 -> 15 (bump) -> 16 (seq), uninit_local=20, seq=32, extra=1 => 16 + 20 + 32 + 1 = 69
                assert_eq!(jit.call_0::<i32>("test_misc")?, 69);
            }
            Ok(())
        })
        .expect("scoping and zero-init JIT execution should succeed");
}

/// Verifies non-MVP constructs emit `E6001` cleanly with a valid source span.
#[test]
fn test_phase4_and_non_mvp_constructs_emit_e6001() {
    let cases = [
        ("function f(): string { return \"hi\"; }\n", "string"),
        ("struct S<T> { x: T; }\n", "generic struct"),
        ("class C { x: int = 1; }\n", "class"),
        (
            "function f(x: int): int { switch (x) { case 1: return 10; default: return 20; } }\n",
            "switch",
        ),
        ("function f(): void { defer {}; }\n", "defer"),
    ];

    for (src, label) in cases {
        let (_sources, fid, program, sema_out) = analyze_source(src);
        let err = compile_to_ir(&program, &sema_out.model)
            .expect_err(&format!("{label} should emit E6001 in codegen MVP"));
        assert_eq!(err.code, CodegenErrorCode::UnsupportedFeature, "{label}");
        assert_eq!(err.file_id, Some(fid), "{label}");
        let span = err.span.expect("E6001 should carry a span");
        assert!(!span.is_dummy(), "span for {label} must not be dummy");
    }
}
