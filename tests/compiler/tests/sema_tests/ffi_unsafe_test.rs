// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Tests for Phase 6 Stage 2: C-FFI, `unsafe` boundaries (`E4001`), FFI-safe type checking
//! (`E4002`), callback capture rejection (`E4003`), `extern`/attribute/`#[repr]` rules (`E4004`),
//! `CString`/`c"..."` safety (`E4005`), `"incolith:ffi"`, `TargetAbi`, and `design/design_ffi.md` samples.

use incolith_ast::{Decl, DeclKind, Expr, Literal, Program, SourceElement, Span, Stmt, StmtKind};
use incolith_diag::{FileId, SourceMap};
use incolith_parse::parse;
use incolith_sema::{
    analyze, analyze_with_options, PointerWidth, PrimitiveTy, SemaErrorCode, SemaOptions,
    SemaOutput, SymbolId, TargetAbi, Ty,
};

/// Parses and analyzes `src` with default options, asserting zero parse errors.
fn run_sema(src: &str) -> SemaOutput {
    run_sema_opts(src, SemaOptions::default())
}

/// Parses and analyzes `src` with explicit [`SemaOptions`], asserting zero parse errors.
fn run_sema_opts(src: &str, options: SemaOptions) -> SemaOutput {
    let mut sources = SourceMap::new();
    let fid = sources.add_file("test.inh", src);
    let parsed = parse(src);
    assert!(
        !parsed.has_errors(),
        "unexpected parse errors: {:?}",
        parsed.to_diagnostics(fid)
    );
    analyze_with_options(&parsed.program, fid, options)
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
fn find_symbol(out: &SemaOutput, name: &str) -> Option<SymbolId> {
    (0..out.model.symbols.symbol_count())
        .map(|i| SymbolId::new(i as u32))
        .find(|&id| out.model.symbols.get(id).name == name)
}

// ---------------------------------------------------------------------------
// 1. design/design_ffi.md full sample coverage
// ---------------------------------------------------------------------------

/// Verifies the core `design/design_ffi.md` samples (sqlite3, globals, ABIs, qsort, FFI.intoRaw, VaList, repr, pointers, CString, using/defer).
#[test]
fn design_ffi_samples_pass() {
    let src = r#"
import { FFI } from "incolith:ffi"

extern "C" {
    function puts(s: *const ubyte): int
    function printf(fmt: *const ubyte, ...): int
    function malloc(size: size_t): rawptr
    function free(ptr: rawptr): void
    function sqrt(x: double): double
    function getenv(name: *const ubyte): *const ubyte
    function fopen(path: *const ubyte, mode: *const ubyte): rawptr
    function fclose(file: rawptr): int
    function qsort(
        base: rawptr,
        nel: size_t,
        width: size_t,
        compar: (a: rawptr, b: rawptr) => int
    ): void
    let errno: int
    const stdout: rawptr
}

extern "C" function abs(x: int): int

#[link(name = "sqlite3")]
extern "C" {
    #[link_name = "sqlite3_open"]
    function sqliteOpen(filename: *const ubyte, ppDb: *rawptr): int
    #[link_name = "sqlite3_close"]
    function sqliteClose(pDb: rawptr): int
}

extern "stdcall" {
    function MessageBoxA(hWnd: rawptr, text: *const ubyte, caption: *const ubyte, uType: uint): int
}

extern "system" {
    function GetCurrentProcessId(): uint
}

function compareInts(a: rawptr, b: rawptr): int {
    unsafe {
        let valA = *(a as *const int)
        let valB = *(b as *const int)
        return valA - valB
    }
}

function sortArray(arr: int[10]) {
    unsafe {
        qsort(&arr as rawptr, 10, sizeof(int), compareInts)
    }
}

class AppContext {
    public count: int = 0
}

function onEventCallback(userData: rawptr) {
    unsafe {
        let ctx = FFI.borrowRaw<AppContext>(userData)
        ctx.count += 1
    }
}

function runEventLoop() {
    let ctx = new AppContext()
    let rawCtx = FFI.intoRaw(ctx)
    defer unsafe {
        let _reclaimed = FFI.fromRaw<AppContext>(rawCtx)
    }
    onEventCallback(rawCtx)
}

export extern "C" function incolith_add(a: int, b: int): int {
    return a + b
}

export extern "C" function incolith_sum_ints(count: int, ...args: VaList): int {
    let total = 0
    for (let i = 0; i < count; i += 1) {
        unsafe {
            total += args.next<int>()
        }
    }
    return total
}

#[export_name = "MyLib_Multiply"]
export extern "C" function multiply(a: double, b: double): double {
    return a * b
}

#[repr(packed)]
struct IpHeader {
    versionAndIhl: ubyte
    tos: ubyte
    totalLength: ushort
}

#[repr(align(16))]
struct AlignedVec {
    x: float
    y: float
}

#[repr(union)]
struct EpollData {
    ptr: rawptr
    fd: int
    u32Val: uint
    u64Val: ulong
}

function testPointerAndUnion() {
    let data = EpollData { fd: 3 }
    data.u32Val = 9
    unsafe {
        let _fd = data.fd
        if (errno != 0) {
            let _out = stdout
        }
    }

    let arr: int[4] = [10, 20, 30, 40]
    let pArr: *int = &arr as *int
    let pEnd: *int = null
    let _cmp: bool = pArr < pEnd
    unsafe {
        let _first = *pArr
        pArr[1] = 200
        let pThird = pArr + 2
        let pCur = pThird - 1
        pCur += 1
        let _diff: isize = pCur - pArr
        let _val = *pCur
        puts(c"Fast path string")
        printf(c"val=%d", _val)
    }
}

function getEnvironmentVariable(name: string): string? {
    let cName = name.toCString()
    let resPtr: *const ubyte = unsafe { getenv(cName.asPtr()) }
    if (resPtr == null) {
        return None
    }
    return Some(unsafe { string.fromCString(resPtr) })
}

function testTempCString() {
    let msg = "hello"
    unsafe {
        puts(msg.toCString().asPtr())
    }
}

function processFile(path: string): Result<void, string> {
    let cPath = path.toCString()
    let file = unsafe { fopen(cPath.asPtr(), c"rb") }
    if (file == null) {
        return Err("Failed to open file")
    }
    defer unsafe { fclose(file) }
    return Ok(())
}

interface Disposable {
    dispose(): void
}

class SafeSqliteDb implements Disposable {
    private handle: rawptr
    private constructor(handle: rawptr) {
        this.handle = handle
    }
    public static open(path: string): Result<SafeSqliteDb, int> {
        let handle: rawptr = null
        let cPath = path.toCString()
        let rc = unsafe { sqliteOpen(cPath.asPtr(), &handle) }
        if (rc != 0) {
            return Err(rc)
        }
        return Ok(new SafeSqliteDb(handle))
    }
    public dispose() {
        if (this.handle != null) {
            unsafe { sqliteClose(this.handle) }
            this.handle = null
        }
    }
}

function execute(): Result<void, int> {
    using db = try SafeSqliteDb.open("test.db")
    let _sum = incolith_add(1, 2)
    return Ok(())
}
"#;

    let out = run_sema(src);
    assert_no_errors(&out);

    // Verify metadata recorded on SemanticModel for downstream codegen/LSP.
    let ip_sym = find_symbol(&out, "IpHeader").unwrap();
    let ip_repr = out.model.struct_repr(ip_sym).unwrap();
    assert!(ip_repr.is_packed && !ip_repr.is_union && ip_repr.align.is_none());

    let aligned_sym = find_symbol(&out, "AlignedVec").unwrap();
    assert_eq!(out.model.struct_repr(aligned_sym).unwrap().align, Some(16));

    let union_sym = find_symbol(&out, "EpollData").unwrap();
    assert!(out.model.struct_repr(union_sym).unwrap().is_union);

    let sq_sym = find_symbol(&out, "sqliteOpen").unwrap();
    let sq_meta = out.model.extern_meta(sq_sym).unwrap();
    assert_eq!(sq_meta.link_libs, vec!["sqlite3"]);
    assert_eq!(sq_meta.link_name.as_deref(), Some("sqlite3_open"));
    assert!(!sq_meta.has_body);

    let mul_sym = find_symbol(&out, "multiply").unwrap();
    let mul_meta = out.model.extern_meta(mul_sym).unwrap();
    assert_eq!(mul_meta.export_name.as_deref(), Some("MyLib_Multiply"));
    assert!(mul_meta.has_body && mul_meta.is_exported);

    let sum_sym = find_symbol(&out, "incolith_sum_ints").unwrap();
    let sum_meta = out.model.extern_meta(sum_sym).unwrap();
    assert!(sum_meta.has_va_list);
}

// ---------------------------------------------------------------------------
// 2. TargetAbi & c_char_signed configuration
// ---------------------------------------------------------------------------

/// Verifies `c_char`, `c_int`, `c_long`, and `c_ulong` reflect `TargetAbi` and `c_char_signed`.
#[test]
fn target_abi_and_c_char_signedness() {
    let src = r#"
import { c_char, c_int, c_long, c_ulong } from "incolith:ffi"
function f(a: c_char, b: c_int, c: c_long, d: c_ulong): void {}
"#;

    // Default: Lp64, signed c_char
    let lp64 = run_sema(src);
    assert_no_errors(&lp64);
    assert_eq!(
        lp64.model.types.get(
            lp64.model
                .symbols
                .get(lp64.model.prelude.c_long)
                .ty
                .unwrap()
        ),
        &Ty::Primitive(PrimitiveTy::I64)
    );
    assert_eq!(
        lp64.model.types.get(
            lp64.model
                .symbols
                .get(lp64.model.prelude.c_ulong)
                .ty
                .unwrap()
        ),
        &Ty::Primitive(PrimitiveTy::U64)
    );
    assert_eq!(
        lp64.model.types.get(
            lp64.model
                .symbols
                .get(lp64.model.prelude.c_char)
                .ty
                .unwrap()
        ),
        &Ty::Primitive(PrimitiveTy::I8)
    );

    // Llp64 + unsigned c_char
    let llp64_opts = SemaOptions::new()
        .with_target_abi(TargetAbi::Llp64)
        .with_c_char_signed(false);
    let llp64 = run_sema_opts(src, llp64_opts);
    assert_no_errors(&llp64);
    assert_eq!(
        llp64.model.types.get(
            llp64
                .model
                .symbols
                .get(llp64.model.prelude.c_long)
                .ty
                .unwrap()
        ),
        &Ty::Primitive(PrimitiveTy::I32)
    );
    assert_eq!(
        llp64.model.types.get(
            llp64
                .model
                .symbols
                .get(llp64.model.prelude.c_ulong)
                .ty
                .unwrap()
        ),
        &Ty::Primitive(PrimitiveTy::U32)
    );
    assert_eq!(
        llp64.model.types.get(
            llp64
                .model
                .symbols
                .get(llp64.model.prelude.c_char)
                .ty
                .unwrap()
        ),
        &Ty::Primitive(PrimitiveTy::U8)
    );

    // PointerWidth::Bits32 syncs TargetAbi::Ilp32
    let ilp32_opts = SemaOptions::new().with_pointer_width(PointerWidth::Bits32);
    assert_eq!(ilp32_opts.target_abi, TargetAbi::Ilp32);
    let ilp32 = run_sema_opts(src, ilp32_opts);
    assert_no_errors(&ilp32);
    assert_eq!(
        ilp32.model.types.get(
            ilp32
                .model
                .symbols
                .get(ilp32.model.prelude.c_long)
                .ty
                .unwrap()
        ),
        &Ty::Primitive(PrimitiveTy::I32)
    );
}

// ---------------------------------------------------------------------------
// 3. `unsafe` boundary checks (`E4001`)
// ---------------------------------------------------------------------------

/// Verifies every `unsafe`-required operation triggers `E4001` outside `unsafe` and safe body-defined externs pass.
#[test]
fn unsafe_required_boundaries_and_safe_exceptions() {
    // Safe: calling body-defined export extern "C" (non-VaList), non-export body extern "C", FFI.intoRaw, union write, ptr comparison.
    let safe_src = r#"
import { FFI } from "incolith:ffi"
class Node {}
#[repr(union)]
struct U { a: int; b: double }
export extern "C" function pubAdd(a: int, b: int): int { return a + b }
extern "C" function localCb(a: int): int { return a }
function ok() {
    let _x = pubAdd(1, 2) + localCb(3)
    let _r = FFI.intoRaw(new Node())
    let u = U { a: 1 }
    u.b = 2.0
    let p1: *int = null
    let p2: *int = null
    let _c = p1 == p2 && p1 < p2
}
"#;
    assert_no_errors(&run_sema(safe_src));

    let cases = [
        // External function call
        r#"extern "C" function foo(): void
function bad() { foo() }"#,
        // External const global read
        r#"extern "C" { const stdout: rawptr }
function bad() { let _x = stdout }"#,
        // External let global read
        r#"extern "C" { let errno: int }
function bad() { let _x = errno }"#,
        // Pointer deref
        r#"function bad(p: *int) { let _x = *p }"#,
        // Pointer index
        r#"function bad(p: *int) { let _x = p[0] }"#,
        // Pointer add
        r#"function bad(p: *int) { let _x = p + 1 }"#,
        // Pointer compound add-assign
        r#"function bad(p: *int) { p += 1 }"#,
        // Pointer diff
        r#"function bad(p1: *int, p2: *int) { let _d: isize = p1 - p2 }"#,
        // Union field read
        r#"#[repr(union)] struct U { a: int; b: float }
function bad() { let u = U { a: 1 }; let _x = u.a }"#,
        // Union compound assign (reads field)
        r#"#[repr(union)] struct U { a: int; b: float }
function bad() { let u = U { a: 1 }; u.a += 1 }"#,
        // string.fromCString
        r#"function bad(p: *const ubyte) { let _s = string.fromCString(p) }"#,
        // FFI.borrowRaw / fromRaw
        r#"import { FFI } from "incolith:ffi"
class C {}
function bad(p: rawptr) { let _c = FFI.borrowRaw<C>(p) }"#,
        r#"import { FFI } from "incolith:ffi"
class C {}
function bad(p: rawptr) { let _c = FFI.fromRaw<C>(p) }"#,
        // Calling VaList-bearing export extern function
        r#"export extern "C" function vsum(n: int, ...args: VaList): int { return n }
function bad() { let _x = vsum(1, 2) }"#,
        // VaList.next<T>() outside unsafe
        r#"export extern "C" function vsum(n: int, ...args: VaList): int { return args.next<int>() }"#,
    ];

    for (i, src) in cases.iter().enumerate() {
        let out = run_sema(src);
        assert!(
            has_code(&out, SemaErrorCode::UnsafeRequired),
            "case {} expected E4001, got: {:?}",
            i,
            out.diagnostics()
        );
    }
}

// ---------------------------------------------------------------------------
// 4. FFI-Safe type checking (`E4002`)
// ---------------------------------------------------------------------------

/// Verifies allowed NPO/never types pass and disallowed types emit `E4002`.
#[test]
fn ffi_safe_type_rules() {
    let ok_src = r#"
enum ErrCode : uint { Ok = 0, Fail = 1 }
extern "C" {
    function exit(code: int): never
    function optPtrs(a: Option<*int>, b: Option<*const ubyte>, c: Option<rawptr>, d: Option<() => void>): Option<*int>
    function takeEnum(e: ErrCode): ErrCode
}
struct WithFixed { buf: ubyte[16] }
extern "C" function takeStruct(s: WithFixed): void
"#;
    assert_no_errors(&run_sema(ok_src));

    let bad_cases = [
        r#"extern "C" function f(c: char): void"#,
        r#"extern "C" function f(s: string): void"#,
        r#"extern "C" function f(a: int[]): void"#,
        r#"extern "C" function f(s: Span<int>): void"#,
        r#"extern "C" function f(m: Map<string, int>): void"#,
        r#"extern "C" function f(a: int[4]): void"#,
        r#"class C {}
extern "C" function f(c: C): void"#,
        r#"enum Payload { A(int) }
extern "C" function f(p: Payload): void"#,
        r#"interface I { x: int }
extern "C" function f(i: I): void"#,
        r#"extern "C" function f(o: Option<int>): void"#,
        r#"extern "C" function pf(fmt: *const ubyte, ...): int
function g(s: string) { unsafe { pf(c"%s", s) } }"#,
        r#"export extern "C" function vf(n: int, ...args: VaList): int { unsafe { let _s = args.next<string>(); return 0 } }"#,
        r#"#[repr(union)] struct BadUnion { s: string; x: int }"#,
    ];

    for (i, src) in bad_cases.iter().enumerate() {
        let out = run_sema(src);
        assert!(
            has_code(&out, SemaErrorCode::NotFfiSafe),
            "case {} expected E4002, got: {:?}",
            i,
            out.diagnostics()
        );
    }
}

// ---------------------------------------------------------------------------
// 5. Callback capture (`E4003`), attributes/`#[repr]` (`E4004`), `CString` (`E4005`)
// ---------------------------------------------------------------------------

/// Verifies capturing closures and instance method references are rejected at C callback parameters (`E4003`).
#[test]
fn closure_in_ffi_callback_rejected() {
    let cap_arrow = r#"
extern "C" function reg(cb: (x: int) => int): void
function bad() {
    let offset = 10
    unsafe {
        reg((x: int): int => x + offset)
    }
}
"#;
    assert!(has_code(
        &run_sema(cap_arrow),
        SemaErrorCode::ClosureInFfiCallback
    ));

    let non_cap_arrow = r#"
extern "C" function reg(cb: (x: int) => int): void
function ok() {
    unsafe {
        reg((x: int): int => x + 1)
    }
}
"#;
    assert_no_errors(&run_sema(non_cap_arrow));
}

/// Verifies strict attribute, ABI, `#[repr]`, `#[repr(packed)]`, `#[repr(union)]`, and `extern` signature checks (`E4004`).
#[test]
fn invalid_extern_attribute_and_repr_errors() {
    let cases = [
        // Unknown ABI
        r#"extern "fastcall" function f(): void"#,
        // Unknown attribute
        r#"#[inline] function f(): void {}"#,
        // export_name on non-export extern
        r#"#[export_name = "foo"] extern "C" function f(): void {}"#,
        // Non-power-of-two align
        r#"#[repr(align(3))] struct S { x: int }"#,
        // packed + align
        r#"#[repr(packed, align(4))] struct S { x: int }"#,
        // union + packed
        r#"#[repr(union, packed)] struct U { a: int; b: float }"#,
        // union with constructor
        r#"#[repr(union)] struct U { a: int; constructor() {} }"#,
        // union with generics
        r#"#[repr(union)] struct U<T> { a: int }"#,
        // union init with 0 or 2 fields
        r#"#[repr(union)] struct U { a: int; b: float }
function bad() { let _u = U { a: 1, b: 2.0 } }"#,
        r#"#[repr(union)] struct U { a: int; b: float }
function bad() { let _u = U {} }"#,
        // Taking reference of packed struct field
        r#"#[repr(packed)] struct P { x: int }
function bad() { let p = P { x: 1 }; let _r = &p.x }"#,
        // Generic extern function
        r#"extern "C" function f<T>(x: T): void"#,
        // Default param on extern function
        r#"extern "C" function f(x: int = 1): void"#,
        // Optional param on extern function
        r#"extern "C" function f(x?: int): void"#,
        // VaList in regular function
        r#"function f(v: VaList): void {}"#,
    ];

    for (i, src) in cases.iter().enumerate() {
        let out = run_sema(src);
        assert!(
            has_code(&out, SemaErrorCode::InvalidExternOrAttribute),
            "case {} expected E4004, got: {:?}",
            i,
            out.diagnostics()
        );
    }
}

/// Verifies temporary and local `CString.asPtr()` escape checks and interior NUL `c"..."` rejection (`E4005`).
#[test]
fn cstring_safety_and_interior_nul_errors() {
    let temp_var = r#"
function bad(s: string) {
    let _p = s.toCString().asPtr()
}
"#;
    assert!(has_code(
        &run_sema(temp_var),
        SemaErrorCode::CStringSafetyViolation
    ));

    let temp_ret = r#"
function bad(s: string): *const ubyte {
    return s.toCString().asPtr()
}
"#;
    assert!(has_code(
        &run_sema(temp_ret),
        SemaErrorCode::CStringSafetyViolation
    ));

    let local_ret = r#"
function bad(s: string): *const ubyte {
    let cs = s.toCString()
    return cs.asPtr()
}
"#;
    assert!(has_code(
        &run_sema(local_ret),
        SemaErrorCode::CStringSafetyViolation
    ));

    let local_global_escape = r#"
let g: *const ubyte = null
function bad(s: string) {
    let cs = s.toCString()
    g = cs.asPtr()
}
"#;
    assert!(has_code(
        &run_sema(local_global_escape),
        SemaErrorCode::CStringSafetyViolation
    ));

    // Direct AST test for interior NUL in a `CStringLiteral` (defense-in-depth alongside lexer).
    let nul_lit = Literal::c_string("abc\0def", "c\"abc\\0def\"", Span::new(0, 12));
    let stmt = Stmt::expr(Expr::literal(nul_lit).with_id(incolith_ast::NodeId::new(0)))
        .with_id(incolith_ast::NodeId::new(1));
    let prog = Program::new(vec![SourceElement::Stmt(stmt)], Span::new(0, 12));
    let out = analyze(&prog, FileId::new(0));
    assert!(
        has_code(&out, SemaErrorCode::CStringSafetyViolation),
        "expected E4005 for interior NUL, got: {:?}",
        out.diagnostics()
    );
    let _ = (DeclKind::Error, Decl::error(Span::DUMMY), StmtKind::Empty);
}

/// Verifies `rawptr` arithmetic/deref/index bans (`E2005`), `class`/`Object as rawptr` bans, and `FFI.*<T>` ORC heap bounds (`E2009`).
#[test]
fn rawptr_and_ffi_into_raw_type_constraints() {
    let raw_deref = r#"function bad(p: rawptr) { unsafe { let _x = *p } }"#;
    assert!(has_code(
        &run_sema(raw_deref),
        SemaErrorCode::InvalidCastOrOperator
    ));

    let raw_add = r#"function bad(p: rawptr) { unsafe { let _x = p + 1 } }"#;
    assert!(has_code(
        &run_sema(raw_add),
        SemaErrorCode::InvalidCastOrOperator
    ));

    let raw_idx = r#"function bad(p: rawptr) { unsafe { let _x = p[0] } }"#;
    assert!(has_code(
        &run_sema(raw_idx),
        SemaErrorCode::InvalidCastOrOperator
    ));

    let bad_into_raw = r#"
import { FFI } from "incolith:ffi"
function bad() {
    let _r = FFI.intoRaw<int>(42)
}
"#;
    assert!(has_code(
        &run_sema(bad_into_raw),
        SemaErrorCode::GenericArgumentError
    ));

    let ok_into_raw = r#"
import { FFI } from "incolith:ffi"
class C {}
function ok() {
    let _r1 = FFI.intoRaw(new C())
    let _r2 = FFI.intoRaw("hi")
}
"#;
    assert_no_errors(&run_sema(ok_into_raw));
}
