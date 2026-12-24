// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Tests for Phase 6 Stage 1: multi-file module resolution (`module.rs`), dependency
//! graph topological ordering, cycle detection (`E5002`), ES Modules `import`/`export`
//! forms, `ModuleNamespace` access, `export default` symbol linking, read-only imported
//! bindings, and the built-in virtual module registry.

use std::sync::Arc;

use incolith_diag::{FileId, SourceMap};
use incolith_parse::parse;
use incolith_sema::{
    analyze, analyze_with_resolver, BindingKind, InMemoryModuleResolver, NullModuleResolver,
    SemaErrorCode, SemaOutput, SemanticAnalyzer, Symbol, SymbolKind, Visibility,
};

/// Parses a source string into an `Arc<Program>`, asserting zero parse errors.
fn parse_ok(
    sources: &mut SourceMap,
    name: &str,
    src: &str,
) -> (FileId, Arc<incolith_ast::Program>) {
    let fid = sources.add_file(name, src);
    let parsed = parse(src);
    assert!(
        !parsed.has_errors(),
        "unexpected parse errors in `{}`: {:?}",
        name,
        parsed.to_diagnostics(fid)
    );
    (fid, Arc::new(parsed.program))
}

/// Runs multi-file semantic analysis given `(path, source)` pairs where the last entry is the entry module.
fn run_modules(files: &[(&str, &str)]) -> (SourceMap, SemaOutput) {
    let mut sources = SourceMap::new();
    let mut resolver = InMemoryModuleResolver::new();
    let (entry_name, entry_src) = *files.last().expect("at least one file required");
    for &(name, src) in &files[..files.len() - 1] {
        let (fid, prog) = parse_ok(&mut sources, name, src);
        resolver.add_module(name, fid, prog);
    }
    let (entry_fid, entry_prog) = parse_ok(&mut sources, entry_name, entry_src);
    resolver.add_module(entry_name, entry_fid, Arc::clone(&entry_prog));
    let out = analyze_with_resolver(entry_name, entry_prog, entry_fid, &mut resolver);
    (sources, out)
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

// ---------------------------------------------------------------------------
// 1. Basic import / export, aliases, local export lists, re-exports, side-effect
// ---------------------------------------------------------------------------

/// Verifies named imports/exports across all declaration kinds, aliases, local export lists, re-exports, and side-effect imports.
#[test]
fn basic_imports_exports_and_reexports() {
    let init_src = r#"
let initialized: bool = true
"#;
    let base_src = r#"
export const LEN: int = 3
export let counter: int = 0
export function add(a: int, b: int): int {
    return a + b
}
export struct Point {
    x: int
    y: int
}
export class Box {
    public value: int
    constructor(value: int) {
        this.value = value
    }
}
export interface HasValue {
    value: int
}
export enum Color {
    Red,
    Blue,
}
export type Pair = [int, int]

const hidden: int = 7
const renamed: int = 9
export { hidden, renamed as publicVal }
"#;
    let barrel_src = r#"
import { hidden } from "./base.inh"
export { hidden as reHidden }
export { add, Point as Pt } from "./base.inh"
"#;
    let main_src = r#"
import "./init.inh"
import { add as plus, Pt, reHidden } from "./barrel.inh"
import { LEN, Box, HasValue, Color, Pair, publicVal, counter } from "./base"

function useValue(h: HasValue): int {
    return h.value
}

function main(): int {
    let arr: int[LEN] = [1, 2, 3]
    let p: Pt = Pt { x: arr[0], y: reHidden }
    let pair: Pair = [p.x, publicVal]
    let b = new Box(plus(pair[0], counter))
    let c: Color = Color.Red
    switch (c) {
        case Color.Red:
            return useValue(b)
        case Color.Blue:
            return 0
    }
}
"#;

    let (_sources, out) = run_modules(&[
        ("init.inh", init_src),
        ("base.inh", base_src),
        ("barrel.inh", barrel_src),
        ("main.inh", main_src),
    ]);
    assert_no_errors(&out);

    let order_names: Vec<&str> = out
        .model
        .module_order()
        .iter()
        .map(|&id| out.model.module(id).unwrap().name.as_str())
        .collect();
    assert_eq!(order_names.len(), 4);
    let pos = |n: &str| order_names.iter().position(|&x| x == n).unwrap();
    assert!(pos("base.inh") < pos("barrel.inh"));
    assert!(pos("barrel.inh") < pos("main.inh"));
    assert!(pos("init.inh") < pos("main.inh"));

    let barrel = out.model.module_by_name("barrel.inh").unwrap();
    assert!(barrel.export("add").is_some());
    assert!(barrel.export("Pt").is_some());
    assert!(barrel.export("reHidden").is_some());
}

/// Verifies direct re-exports (`export { A } from "./a"`) do not bind `A` in the re-exporting module scope.
#[test]
fn direct_reexport_does_not_bind_locally() {
    let a_src = r#"
export const VAL: int = 1
"#;
    let b_src = r#"
export { VAL } from "./a.inh"
function bad(): int {
    return VAL
}
"#;
    let (_sources, out) = run_modules(&[("a.inh", a_src), ("b.inh", b_src)]);
    assert!(
        has_code(&out, SemaErrorCode::UndefinedSymbol),
        "expected E1001, got: {:?}",
        out.diagnostics()
    );
}

// ---------------------------------------------------------------------------
// 2. Namespace imports (`import * as Ns`)
// ---------------------------------------------------------------------------

/// Verifies `import * as M` works across values, generic calls, const array sizes, types, struct literals, `new`, statics, enums, and patterns.
#[test]
fn namespace_import_full_surface() {
    let math_src = r#"
export const LEN: int = 2
export function id<T>(x: T): T {
    return x
}
export struct Point {
    x: int
    y: int
}
export class Counter {
    public n: int
    constructor(n: int) {
        this.n = n
    }
    public static zero(): int {
        return 0
    }
}
export class Holder<T> {
    public item: T
    constructor(item: T) {
        this.item = item
    }
}
export enum Event {
    Quit,
    Move(int, int),
}
"#;
    let main_src = r#"
import * as M from "./math"

function main(): int {
    let arr: int[M.LEN] = [10, 20]
    let p: M.Point = M.Point { x: M.id<int>(arr[0]), y: M.Counter.zero() }
    let h = new M.Holder<int>(p.x)
    let _c = new M.Counter(h.item)
    let e: M.Event = M.Event.Move(1, 2)
    let q: M.Event = M.Event.Quit
    let _q = q
    switch (p) {
        case M.Point { x, y }:
            let _sum = x + y
    }
    switch (e) {
        case M.Event.Quit:
            return 0
        case M.Event.Move(x, y):
            return x + y
    }
}
"#;

    let (_sources, out) = run_modules(&[("math.inh", math_src), ("main.inh", main_src)]);
    assert_no_errors(&out);
}

/// Verifies using a module namespace binding as a standalone value emits `E2005`.
#[test]
fn namespace_cannot_be_used_as_bare_value() {
    let m_src = r#"export const X: int = 1"#;
    let main_src = r#"
import * as M from "./m"
function main() {
    let x = M
}
"#;
    let (_sources, out) = run_modules(&[("m.inh", m_src), ("main.inh", main_src)]);
    assert!(
        has_code(&out, SemaErrorCode::InvalidCastOrOperator),
        "expected E2005, got: {:?}",
        out.diagnostics()
    );
}

// ---------------------------------------------------------------------------
// 3. `export default` & `import Default, { ... }`
// ---------------------------------------------------------------------------

/// Verifies `export default` linking for classes, functions, expressions, and combined default + named imports.
#[test]
fn default_export_linking_and_named_combination() {
    let cls_mod = r#"
class Widget {
    public id: int
    constructor(id: int) {
        this.id = id
    }
}
export function helper(): int {
    return 10
}
export default Widget
"#;
    let fn_mod = r#"
function mul(a: int, b: int): int {
    return a * b
}
export default mul
"#;
    let val_mod = r#"
export default 42
"#;
    let arrow_mod = r#"
export default (x: int): int => x + 1
"#;
    let main_src = r#"
import Widget, { helper } from "./cls"
import mul from "./fn"
import answer from "./val"
import inc from "./arrow"

function main(): int {
    let w = new Widget(helper())
    let _a: double = answer
    return mul(w.id, inc(2))
}
"#;

    let (_sources, out) = run_modules(&[
        ("cls.inh", cls_mod),
        ("fn.inh", fn_mod),
        ("val.inh", val_mod),
        ("arrow.inh", arrow_mod),
        ("main.inh", main_src),
    ]);
    assert_no_errors(&out);
}

/// Verifies duplicate `export default` reports `E1003` and missing default export reports `E5003`.
#[test]
fn default_export_errors() {
    let dup_src = r#"
export default 1
export default 2
"#;
    let (_s1, out1) = run_modules(&[("dup.inh", dup_src)]);
    assert!(
        has_code(&out1, SemaErrorCode::DuplicateDefinition),
        "expected E1003, got: {:?}",
        out1.diagnostics()
    );

    let no_def = r#"export const X: int = 1"#;
    let main_src = r#"import Def from "./nodef""#;
    let (_s2, out2) = run_modules(&[("nodef.inh", no_def), ("main.inh", main_src)]);
    assert!(
        has_code(&out2, SemaErrorCode::UnresolvedImportExport),
        "expected E5003, got: {:?}",
        out2.diagnostics()
    );
}

// ---------------------------------------------------------------------------
// 4. Visibility, read-only imported bindings, cross-module safety
// ---------------------------------------------------------------------------

/// Verifies non-exported symbols cannot be imported (`E5003` / `E1006`), while non-exported types in public signatures are allowed.
#[test]
fn visibility_and_non_exported_signature_types() {
    let secret_mod = r#"
struct Secret {
    code: int
}
function internalFn(): int {
    return 99
}
export function makeSecret(): Secret {
    return Secret { code: internalFn() }
}
"#;
    let ok_main = r#"
import { makeSecret } from "./secret"
function main(): int {
    let s = makeSecret()
    return s.code
}
"#;
    let (_s1, ok_out) = run_modules(&[("secret.inh", secret_mod), ("main.inh", ok_main)]);
    assert_no_errors(&ok_out);

    let bad_named = r#"import { internalFn } from "./secret""#;
    let (_s2, bad_out1) = run_modules(&[("secret.inh", secret_mod), ("main.inh", bad_named)]);
    assert!(
        has_code(&bad_out1, SemaErrorCode::UnresolvedImportExport),
        "expected E5003, got: {:?}",
        bad_out1.diagnostics()
    );

    let bad_ns = r#"
import * as S from "./secret"
function main(): int {
    return S.internalFn()
}
"#;
    let (_s3, bad_out2) = run_modules(&[("secret.inh", secret_mod), ("main.inh", bad_ns)]);
    assert!(
        has_code(&bad_out2, SemaErrorCode::UndefinedMember),
        "expected E1006, got: {:?}",
        bad_out2.diagnostics()
    );
}

/// Verifies imported `export let` bindings are read-only (`E3002` / `E3003`), while class fields and `&const` remain allowed.
#[test]
fn imported_let_bindings_are_readonly_while_class_mutation_works() {
    let state_mod = r#"
export struct Point {
    x: int
    reset() {
        this.x = 0
    }
}
export class Box {
    public n: int
    constructor(n: int) {
        this.n = n
    }
}
export let counter: int = 0
export let pt: Point = Point { x: 1 }
export let bx: Box = new Box(5)
"#;
    let ok_src = r#"
import { counter, bx } from "./state"
function read(r: &const int): void {
}
function main(): int {
    bx.n = 10
    read(&counter)
    return bx.n
}
"#;
    let (_s1, ok_out) = run_modules(&[("state.inh", state_mod), ("main.inh", ok_src)]);
    assert_no_errors(&ok_out);

    let bad_reassign = r#"
import { counter } from "./state"
function main() {
    counter = 1
}
"#;
    let (_s2, out2) = run_modules(&[("state.inh", state_mod), ("main.inh", bad_reassign)]);
    assert!(
        has_code(&out2, SemaErrorCode::ImmutableMutation),
        "{:?}",
        out2.diagnostics()
    );

    let bad_ns_reassign = r#"
import * as S from "./state"
function main() {
    S.counter = 1
}
"#;
    let (_s3, out3) = run_modules(&[("state.inh", state_mod), ("main.inh", bad_ns_reassign)]);
    assert!(
        has_code(&out3, SemaErrorCode::ImmutableMutation),
        "{:?}",
        out3.diagnostics()
    );

    let bad_mut_ref = r#"
import { counter } from "./state"
function inc(r: &int) {
    r += 1
}
function main() {
    inc(&counter)
}
"#;
    let (_s4, out4) = run_modules(&[("state.inh", state_mod), ("main.inh", bad_mut_ref)]);
    assert!(
        has_code(&out4, SemaErrorCode::ImmutableMutation),
        "{:?}",
        out4.diagnostics()
    );

    let bad_struct_field = r#"
import { pt } from "./state"
function main() {
    pt.x = 2
}
"#;
    let (_s5, out5) = run_modules(&[("state.inh", state_mod), ("main.inh", bad_struct_field)]);
    assert!(
        has_code(&out5, SemaErrorCode::ImmutableMutation),
        "{:?}",
        out5.diagnostics()
    );

    let bad_struct_mutate = r#"
import { pt } from "./state"
function main() {
    pt.reset()
}
"#;
    let (_s6, out6) = run_modules(&[("state.inh", state_mod), ("main.inh", bad_struct_mutate)]);
    assert!(
        has_code(&out6, SemaErrorCode::MutatingMethodOnConst),
        "{:?}",
        out6.diagnostics()
    );

    let bad_ns_struct_mutate = r#"
import * as S from "./state"
function main() {
    S.pt.reset()
}
"#;
    let (_s7, out7) = run_modules(&[("state.inh", state_mod), ("main.inh", bad_ns_struct_mutate)]);
    assert!(
        has_code(&out7, SemaErrorCode::MutatingMethodOnConst),
        "{:?}",
        out7.diagnostics()
    );
}

/// Verifies cross-module `struct` mutating-method detection and `class` `private` visibility checks.
#[test]
fn cross_module_mutating_method_and_member_visibility() {
    let lib_src = r#"
export struct Vec2 {
    x: int
    y: int
    bump() {
        this.x += 1
    }
    scale() {
        this.bump()
    }
}
export class Account {
    private balance: int
    constructor(balance: int) {
        this.balance = balance
    }
    public getBalance(): int {
        return this.balance
    }
}
"#;
    let bad_mut = r#"
import { Vec2 } from "./lib"
function main() {
    const v = Vec2 { x: 1, y: 2 }
    v.scale()
}
"#;
    let (_s1, out1) = run_modules(&[("lib.inh", lib_src), ("main.inh", bad_mut)]);
    assert!(
        has_code(&out1, SemaErrorCode::MutatingMethodOnConst),
        "expected E3003, got: {:?}",
        out1.diagnostics()
    );

    let bad_priv = r#"
import { Account } from "./lib"
function main(): int {
    let a = new Account(100)
    return a.balance
}
"#;
    let (_s2, out2) = run_modules(&[("lib.inh", lib_src), ("main.inh", bad_priv)]);
    assert!(
        has_code(&out2, SemaErrorCode::InaccessibleMember),
        "expected E1005, got: {:?}",
        out2.diagnostics()
    );
}

// ---------------------------------------------------------------------------
// 5. Dependency errors, cycle detection, and virtual built-in module registry
// ---------------------------------------------------------------------------

/// Verifies missing module errors (`E5001`) in both single-file and multi-file analysis.
#[test]
fn missing_module_reports_e5001() {
    let src = r#"import { foo } from "./missing""#;
    let parsed = parse(src);
    let out = analyze(&parsed.program, FileId::new(0));
    assert!(
        has_code(&out, SemaErrorCode::ModuleNotFound),
        "expected E5001, got: {:?}",
        out.diagnostics()
    );
}

/// Verifies self-import, 2-module cycle, and 3-module cycle all report `E5002`.
#[test]
fn cyclic_imports_report_e5002() {
    // 1. Self-import
    let self_src = r#"import { x } from "./self.inh"
export const x: int = 1"#;
    let (_s1, out1) = run_modules(&[("self.inh", self_src)]);
    assert!(
        has_code(&out1, SemaErrorCode::CyclicModuleDependency),
        "expected E5002 for self-import, got: {:?}",
        out1.diagnostics()
    );

    // 2. Two-module cycle: a -> b -> a
    let a2 = r#"import { B } from "./b.inh"
export const A: int = B"#;
    let b2 = r#"import { A } from "./a.inh"
export const B: int = A"#;
    let (_s2, out2) = run_modules(&[("b.inh", b2), ("a.inh", a2)]);
    assert!(
        has_code(&out2, SemaErrorCode::CyclicModuleDependency),
        "expected E5002 for 2-module cycle, got: {:?}",
        out2.diagnostics()
    );

    // 3. Three-module cycle: a -> b -> c -> a
    let a3 = r#"import { B } from "./b.inh"
export const A: int = 1"#;
    let b3 = r#"import { C } from "./c.inh"
export const B: int = 2"#;
    let c3 = r#"import { A } from "./a.inh"
export const C: int = 3"#;
    let (_s3, out3) = run_modules(&[("b.inh", b3), ("c.inh", c3), ("a.inh", a3)]);
    assert!(
        has_code(&out3, SemaErrorCode::CyclicModuleDependency),
        "expected E5002 for 3-module cycle, got: {:?}",
        out3.diagnostics()
    );
}

/// Verifies duplicate export names and import/local name collisions emit `E1003`.
#[test]
fn duplicate_export_and_import_local_collision() {
    let dup_exp = r#"
export const X: int = 1
const Y: int = 2
export { Y as X }
"#;
    let (_s1, out1) = run_modules(&[("m.inh", dup_exp)]);
    assert!(
        has_code(&out1, SemaErrorCode::DuplicateDefinition),
        "expected E1003 for duplicate export, got: {:?}",
        out1.diagnostics()
    );

    let dep = r#"export const X: int = 1"#;
    let collider = r#"
import { X } from "./dep"
const X: int = 2
"#;
    let (_s2, out2) = run_modules(&[("dep.inh", dep), ("main.inh", collider)]);
    assert!(
        has_code(&out2, SemaErrorCode::DuplicateDefinition),
        "expected E1003 for import/local collision, got: {:?}",
        out2.diagnostics()
    );
}

/// Verifies a registered built-in virtual module resolves under `NullModuleResolver`.
#[test]
fn builtin_virtual_module_resolves_without_external_resolver() {
    let mut analyzer = SemanticAnalyzer::new();
    let vmod_id = analyzer
        .model_mut()
        .register_builtin_module("incolith:test_virtual", "incolith:test_virtual");
    let int_ty = analyzer.model_mut().types.i32();
    let const_sym = analyzer.model_mut().symbols.declare_unbound(
        Symbol::new(
            "MAGIC",
            SymbolKind::Variable {
                binding: BindingKind::Const,
                is_global: true,
            },
            vmod_id,
            FileId::DUMMY,
            incolith_ast::Span::DUMMY,
            Visibility::Public,
        )
        .with_exported(true)
        .with_builtin(true)
        .with_ty(int_ty),
    );
    let export_scope = analyzer.model_mut().module(vmod_id).unwrap().export_scope();
    analyzer
        .model_mut()
        .symbols
        .bind_existing(export_scope, "MAGIC", const_sym)
        .unwrap();
    analyzer
        .model_mut()
        .module_mut(vmod_id)
        .unwrap()
        .insert_export("MAGIC", const_sym);

    let src = r#"
import { MAGIC } from "incolith:test_virtual"
function main(): int {
    return MAGIC
}
"#;
    let parsed = parse(src);
    let mut resolver = NullModuleResolver;
    let out = analyzer.analyze_with_resolver(
        "<main>",
        Arc::new(parsed.program),
        FileId::new(0),
        &mut resolver,
    );
    assert_no_errors(&out);
}
