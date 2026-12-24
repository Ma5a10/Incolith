// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

use incolith_diag::{FileId, Severity};
use incolith_parse::parse;
use incolith_sema::{
    analyze, analyze_with_options, PointerWidth, PrimitiveTy, SemaErrorCode, SemaOptions,
    SemaOutput, SymbolKind, Ty,
};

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

/// Verifies forward type references and normalization of `T?`, `T[]`, `object`, and `this`.
#[test]
fn test_resolve_forward_refs_and_sugar_normalization() {
    let src = r#"
function useNode(n: Node): int? {
    return n.value;
}

class Node {
    value: i32?;
    items: string[];
    obj: object;
    selfRef: this?;
}
"#;
    let out = run_sema(src);
    assert!(
        !out.has_errors(),
        "unexpected diagnostics: {:?}",
        out.diagnostics()
    );

    let root = out.model.entry_module().unwrap().root_scope;
    let fn_sym = out.model.symbols.lookup(root, "useNode").unwrap();
    let fn_ty_id = out.model.symbols.get(fn_sym).ty.unwrap();
    let node_sym = out.model.symbols.lookup(root, "Node").unwrap();
    let node_ty = out.model.symbols.get(node_sym).ty.unwrap();

    match out.model.types.get(fn_ty_id) {
        Ty::Function(f) => {
            assert_eq!(f.params.len(), 1);
            assert_eq!(f.params[0].ty, node_ty);
            assert_eq!(
                out.model.prelude.as_option(&out.model.types, f.ret),
                Some(out.model.types.i32())
            );
        }
        other => panic!("expected Function, got {:?}", other),
    }

    let val_field = out.model.symbols.lookup_member(node_sym, "value").unwrap();
    assert_eq!(
        out.model.prelude.as_option(
            &out.model.types,
            out.model.symbols.get(val_field).ty.unwrap()
        ),
        Some(out.model.types.i32())
    );

    let items_field = out.model.symbols.lookup_member(node_sym, "items").unwrap();
    assert_eq!(
        out.model.prelude.as_array(
            &out.model.types,
            out.model.symbols.get(items_field).ty.unwrap()
        ),
        Some(out.model.types.string())
    );

    let obj_field = out.model.symbols.lookup_member(node_sym, "obj").unwrap();
    assert_eq!(
        out.model.symbols.get(obj_field).ty.unwrap(),
        out.model.prelude.object_ty
    );

    let self_field = out
        .model
        .symbols
        .lookup_member(node_sym, "selfRef")
        .unwrap();
    assert_eq!(
        out.model.prelude.as_option(
            &out.model.types,
            out.model.symbols.get(self_field).ty.unwrap()
        ),
        Some(node_ty)
    );
}

/// Verifies generic `type` alias expansion and default type parameter substitution.
#[test]
fn test_resolve_type_aliases_and_generics() {
    let src = r#"
type Pair<T, U = T> = [T, U];
type IntPair = Pair<int>;
type StrIntPair = Pair<string, i32>;

function makePair(a: IntPair, b: StrIntPair): void {}
"#;
    let out = run_sema(src);
    assert!(
        !out.has_errors(),
        "unexpected diagnostics: {:?}",
        out.diagnostics()
    );

    let root = out.model.entry_module().unwrap().root_scope;
    let fn_sym = out.model.symbols.lookup(root, "makePair").unwrap();
    let sig = out.model.symbols.get(fn_sym).ty.unwrap();
    match out.model.types.get(sig) {
        Ty::Function(f) => {
            match out.model.types.get(f.params[0].ty) {
                Ty::Tuple(elems) => {
                    assert_eq!(elems, &[out.model.types.i32(), out.model.types.i32()])
                }
                other => panic!("expected Tuple, got {:?}", other),
            }
            match out.model.types.get(f.params[1].ty) {
                Ty::Tuple(elems) => {
                    assert_eq!(elems, &[out.model.types.string(), out.model.types.i32()])
                }
                other => panic!("expected Tuple, got {:?}", other),
            }
        }
        other => panic!("expected Function, got {:?}", other),
    }
}

/// Verifies detection of self-referential, mutual, and indirect cyclic `type` aliases (`E2002`).
#[test]
fn test_resolve_cyclic_type_aliases() {
    let src = r#"
type SelfCycle = SelfCycle;
type MutualA = MutualB;
type MutualB = MutualA;
type Tree = Tree[];
"#;
    let out = run_sema(src);
    assert!(has_error_code(&out, SemaErrorCode::CyclicTypeAlias));
    let count = out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::CyclicTypeAlias.as_str()))
        .count();
    assert_eq!(count, 3, "diagnostics: {:?}", out.diagnostics());
}

/// Verifies class/interface inheritance resolution, implicit `Object` base, `Self` in interfaces, and cycle errors.
#[test]
fn test_resolve_inheritance_and_cycles() {
    let src = r#"
interface Comparable {
    compareTo(other: Self): int;
    [key: string]: double;
}

class Base {
    id: int;
}

class Derived extends Base implements Comparable {
    compareTo(other: Derived): int { return 0; }
}

class CycA extends CycB {}
class CycB extends CycA {}

interface ICycA extends ICycB {}
interface ICycB extends ICycA {}

struct S {}
class BadExtends extends S {}
"#;
    let out = run_sema(src);
    assert!(has_error_code(&out, SemaErrorCode::CyclicInheritance));
    assert!(has_error_code(&out, SemaErrorCode::InvalidDeclaration));

    let root = out.model.entry_module().unwrap().root_scope;
    let base_sym = out.model.symbols.lookup(root, "Base").unwrap();
    match &out.model.symbols.get(base_sym).kind {
        SymbolKind::Class { base_class, .. } => {
            assert_eq!(*base_class, Some(out.model.prelude.object_ty));
        }
        other => panic!("expected Class, got {:?}", other),
    }

    let derived_sym = out.model.symbols.lookup(root, "Derived").unwrap();
    let base_ty = out.model.symbols.get(base_sym).ty.unwrap();
    let cmp_sym = out.model.symbols.lookup(root, "Comparable").unwrap();
    let cmp_ty = out.model.symbols.get(cmp_sym).ty.unwrap();
    match &out.model.symbols.get(derived_sym).kind {
        SymbolKind::Class {
            base_class,
            implements,
            ..
        } => {
            assert_eq!(*base_class, Some(base_ty));
            assert_eq!(implements, &[cmp_ty]);
        }
        other => panic!("expected Class, got {:?}", other),
    }

    // Interface `Self` and index signature checks
    let cmp_method = out
        .model
        .symbols
        .lookup_member(cmp_sym, "compareTo")
        .unwrap();
    let cmp_sig = out.model.symbols.get(cmp_method).ty.unwrap();
    match out.model.types.get(cmp_sig) {
        Ty::Function(f) => assert_eq!(f.params[0].ty, out.model.types.self_type()),
        other => panic!("expected Function, got {:?}", other),
    }
    match &out.model.symbols.get(cmp_sym).kind {
        SymbolKind::Interface {
            index_signatures, ..
        } => {
            assert_eq!(
                index_signatures,
                &[(PrimitiveTy::String, out.model.types.f64())]
            );
        }
        other => panic!("expected Interface, got {:?}", other),
    }
}

/// Verifies inline value-type recursion detection (`E2004`) while permitting indirection via pointers/arrays/classes.
#[test]
fn test_resolve_recursive_value_types_positive_and_negative() {
    let neg_src = r#"
struct DirectSelf { next: DirectSelf; }
struct OptSelf { next: OptSelf?; }
struct ArraySelf { buf: ArraySelf[2]; }
struct TupleSelf { pair: [int, TupleSelf]; }
struct AnonSelf { inner: { v: AnonSelf }; }
struct MutA { b: MutB; }
struct MutB { a: MutA; }
enum EnumSelf { Leaf, Node(EnumSelf) }
struct Wrap<T> { val: T; }
struct BadWrap { w: Wrap<BadWrap>; }
struct PolyInf<T> { next: PolyInf<PolyInf<T>>; }
struct MutPolyA<T> { b: MutPolyB<Wrap<T>>; }
struct MutPolyB<T> { a: MutPolyA<T>; }
struct InfPtr<T> { val: T; next: InfPtr<*T>; }
struct ConcretePoly { p: PolyInf<int>; }
"#;
    let out = run_sema(neg_src);
    let rec_count = out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::RecursiveValueType.as_str()))
        .count();
    // DirectSelf, OptSelf, ArraySelf, TupleSelf, AnonSelf, MutA, MutB, EnumSelf,
    // BadWrap, PolyInf, MutPolyA, MutPolyB, InfPtr, ConcretePoly = 14
    assert_eq!(rec_count, 14, "diagnostics: {:?}", out.diagnostics());

    let pos_src = r#"
struct Wrap<T> { val: T; }
struct Pair<A, B> { first: A; second: B; }
struct GoodWrap { w: Wrap<Wrap<int>>; }
struct OptChainA { x: Option<OptChainB>; }
struct OptChainB { y: Option<OptChainC>; }
struct OptChainC { z: int; }
struct GrowingFiniteA { x: Wrap<GrowingFiniteB>; }
struct GrowingFiniteB { y: Wrap<Wrap<int>>; }
struct MultiParamA { x: Pair<MultiParamB, int>; }
struct MultiParamB { y: Pair<int, Pair<int, int>>; }
struct PtrNode { next: *PtrNode; }
struct ArrNode { children: ArrNode[]; }
struct MapNode { map: Map<string, MapNode>; }
struct Vec2 {
    static ZERO: Vec2;
    x: double;
    y: double;
}
class ClassNode { next: ClassNode?; }
"#;
    let ok_out = run_sema(pos_src);
    assert!(
        !ok_out.has_errors(),
        "unexpected errors on valid non-recursive value types: {:?}",
        ok_out.diagnostics()
    );
}

/// Verifies compile-time constant evaluation for fixed-length array sizes and rejection of invalid/cyclic sizes.
#[test]
fn test_resolve_fixed_array_const_eval() {
    let ok_src = r#"
const BASE = 4;
const SIZE = BASE * 2 + (1 << 1);
struct Buffer {
    data: byte[SIZE];
    pair: int[2 + 3];
}
"#;
    let ok_out = run_sema(ok_src);
    assert!(
        !ok_out.has_errors(),
        "unexpected diagnostics: {:?}",
        ok_out.diagnostics()
    );
    let root = ok_out.model.entry_module().unwrap().root_scope;
    let buf_sym = ok_out.model.symbols.lookup(root, "Buffer").unwrap();
    let data_sym = ok_out.model.symbols.lookup_member(buf_sym, "data").unwrap();
    assert_eq!(
        ok_out
            .model
            .types
            .get(ok_out.model.symbols.get(data_sym).ty.unwrap()),
        &Ty::FixedArray {
            elem: ok_out.model.types.i8(),
            len: 10
        }
    );

    let bad_src = r#"
const CYC_A = CYC_B + 1;
const CYC_B = CYC_A + 1;
let runtimeVar = 4;
struct Bad {
    z: int[0];
    neg: int[-2];
    div0: int[10 / 0];
    cyc: int[CYC_A];
    nonConst: int[runtimeVar];
}
"#;
    let bad_out = run_sema(bad_src);
    let count = bad_out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::InvalidFixedArraySize.as_str()))
        .count();
    assert_eq!(count, 5, "diagnostics: {:?}", bad_out.diagnostics());
}

/// Verifies `enum` discriminant auto-increment, constant evaluation, overflow, duplicate, and tag-type errors.
#[test]
fn test_resolve_enum_discriminants_and_errors() {
    let ok_src = r#"
const OFFSET = 10;
enum Status : ubyte {
    Ok = 0,
    Next,
    Custom = OFFSET + 5,
    AfterCustom,
}
"#;
    let ok_out = run_sema(ok_src);
    assert!(
        !ok_out.has_errors(),
        "unexpected diagnostics: {:?}",
        ok_out.diagnostics()
    );
    let root = ok_out.model.entry_module().unwrap().root_scope;
    let status = ok_out.model.symbols.lookup(root, "Status").unwrap();
    for (name, expected) in [("Ok", 0), ("Next", 1), ("Custom", 15), ("AfterCustom", 16)] {
        let v = ok_out.model.symbols.lookup_member(status, name).unwrap();
        match ok_out.model.symbols.get(v).kind {
            SymbolKind::EnumVariant { discriminant, .. } => {
                assert_eq!(discriminant, Some(expected))
            }
            ref other => panic!("expected EnumVariant, got {:?}", other),
        }
    }

    let bad_src = r#"
enum Overflow : byte {
    Max = 127,
    TooBig,
}
enum DupDisc {
    A = 1,
    B = 1,
}
enum Mixed {
    A = 1,
    B(int),
}
enum BadTag : string {
    X,
}
"#;
    let bad_out = run_sema(bad_src);
    assert!(has_error_code(
        &bad_out,
        SemaErrorCode::IntegerLiteralOutOfRange
    ));
    assert!(has_error_code(&bad_out, SemaErrorCode::DuplicateMember));
    assert!(has_error_code(&bad_out, SemaErrorCode::InvalidDeclaration));
}

/// Verifies field/accessor resolution, type-predicate signatures, extern return defaults, and Pass 3 inferred types.
#[test]
fn test_resolve_signatures_fields_accessors_and_predicates() {
    let src = r#"
class Box {
    inferredField = 42;
    get val(): int { return 1; }
    set val(v: int) {}
}
struct S {
    inferredStructField = 10;
}
function inferRet(x: int) { return x; }
function isStr(x: Object): x is string { return x is string; }
extern "C" function free(ptr: rawptr);
"#;
    let out = run_sema(src);
    assert!(
        !out.has_errors(),
        "unexpected diagnostics: {:?}",
        out.diagnostics()
    );

    let root = out.model.entry_module().unwrap().root_scope;
    let box_sym = out.model.symbols.lookup(root, "Box").unwrap();
    let f1 = out
        .model
        .symbols
        .lookup_member(box_sym, "inferredField")
        .unwrap();
    assert_eq!(out.model.symbols.get(f1).ty, Some(out.model.types.f64()));
    let val_acc = out.model.symbols.lookup_member(box_sym, "val").unwrap();
    assert_eq!(
        out.model.symbols.get(val_acc).ty,
        Some(out.model.types.i32())
    );

    let s_sym = out.model.symbols.lookup(root, "S").unwrap();
    let f2 = out
        .model
        .symbols
        .lookup_member(s_sym, "inferredStructField")
        .unwrap();
    assert_eq!(out.model.symbols.get(f2).ty, Some(out.model.types.f64()));

    let infer_ret = out.model.symbols.lookup(root, "inferRet").unwrap();
    match out
        .model
        .types
        .get(out.model.symbols.get(infer_ret).ty.unwrap())
    {
        Ty::Function(f) => assert_eq!(f.ret, out.model.types.i32()),
        other => panic!("expected Function, got {:?}", other),
    }

    let is_str = out.model.symbols.lookup(root, "isStr").unwrap();
    match out
        .model
        .types
        .get(out.model.symbols.get(is_str).ty.unwrap())
    {
        Ty::Function(f) => {
            assert_eq!(f.ret, out.model.types.bool());
            let pred = f.type_predicate.as_ref().unwrap();
            assert_eq!(pred.param_index, 0);
            assert_eq!(pred.target_ty, out.model.types.string());
        }
        other => panic!("expected Function, got {:?}", other),
    }

    let free_sym = out.model.symbols.lookup(root, "free").unwrap();
    match out
        .model
        .types
        .get(out.model.symbols.get(free_sym).ty.unwrap())
    {
        Ty::Function(f) => assert_eq!(f.ret, out.model.types.void()),
        other => panic!("expected Function, got {:?}", other),
    }
}

/// Verifies diagnostic errors for invalid fields, mismatched accessors, missing param types, bad predicates, and invalid generics.
#[test]
fn test_resolve_signature_and_type_errors() {
    let src = r#"
class Bad {
    noTypeNoInit;
    get a(): int { return 1; }
    set a(v: string) {}
    get badParam(x: int): int { return x; }
    set badRet(v: int): int {}
}
function missingParam(a): void {}
function badPred(x: Object): unknownParam is string { return false; }
function outsideThis(): this { return null; }
type BadOrder<T = int, U> = [T, U];
struct Pair<T, U> { a: T; b: U; }
struct Plain { x: int; }
function badGeneric(p: Pair<int>, q: Plain<double>): void {}
"#;
    let out = run_sema(src);
    assert!(has_error_code(&out, SemaErrorCode::MissingTypeAnnotation));
    assert!(has_error_code(&out, SemaErrorCode::TypeMismatch));
    assert!(has_error_code(&out, SemaErrorCode::ArgumentCountMismatch));
    assert!(has_error_code(&out, SemaErrorCode::InvalidDeclaration));
    assert!(has_error_code(&out, SemaErrorCode::UndefinedSymbol));
    assert!(has_error_code(&out, SemaErrorCode::InvalidSelfOrSuper));
    assert!(has_error_code(&out, SemaErrorCode::GenericArgumentError));
}

/// Verifies local `export` symbol resolution (`E5003` on missing) and `E5001` on unresolved external modules.
#[test]
fn test_resolve_local_exports_and_skip_imports() {
    let src = r#"
import { Other } from "./other";
export { ReExported } from "./other";

function localFn(): void {}
const LOCAL_VAL = 1;
export { localFn, LOCAL_VAL as PUB_VAL, MissingSym };
"#;
    let out = run_sema(src);
    let root = out.model.entry_module().unwrap().root_scope;

    let local_fn = out.model.symbols.lookup(root, "localFn").unwrap();
    assert!(out.model.symbols.get(local_fn).is_exported);
    let local_val = out.model.symbols.lookup(root, "LOCAL_VAL").unwrap();
    assert!(out.model.symbols.get(local_val).is_exported);

    let unres_count = out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::UnresolvedImportExport.as_str()))
        .count();
    let mod_not_found_count = out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::ModuleNotFound.as_str()))
        .count();
    assert_eq!(unres_count, 1, "diagnostics: {:?}", out.diagnostics());
    assert_eq!(
        mod_not_found_count,
        2,
        "diagnostics: {:?}",
        out.diagnostics()
    );
    assert_eq!(out.diagnostics().len(), 3);
}

/// Verifies `usize`/`isize` enum discriminant range checks respect the configured `PointerWidth`.
#[test]
fn test_resolve_isize_enum_respects_pointer_width() {
    let src = r#"
enum PtrEnum : usize {
    Big = 4294967296,
}
"#;
    let parsed = parse(src);
    assert!(!parsed.has_errors());

    let out_64 = analyze_with_options(
        &parsed.program,
        FileId::new(0),
        SemaOptions::new().with_pointer_width(PointerWidth::Bits64),
    );
    assert!(
        !out_64.has_errors(),
        "64-bit errors: {:?}",
        out_64.diagnostics()
    );

    let out_32 = analyze_with_options(
        &parsed.program,
        FileId::new(0),
        SemaOptions::new().with_pointer_width(PointerWidth::Bits32),
    );
    assert!(has_error_code(
        &out_32,
        SemaErrorCode::IntegerLiteralOutOfRange
    ));
}

/// Verifies `SemanticModel` `NodeId` and `Span` side-table entries populated during declaration and type resolution.
#[test]
fn test_resolve_side_table_integrity() {
    let src = r#"
struct Vec2 {
    x: double;
    y: double;
}
function scale(v: Vec2, factor: int): Vec2 {
    return v;
}
"#;
    let parsed = parse(src);
    assert!(!parsed.has_errors());
    let out = analyze(&parsed.program, FileId::new(0));
    assert!(
        !out.has_errors(),
        "unexpected diagnostics: {:?}",
        out.diagnostics()
    );

    let entry = out.model.entry_module().unwrap();
    let mod_id = entry.module_id;
    let root = entry.root_scope;

    let vec_sym = out.model.symbols.lookup(root, "Vec2").unwrap();
    let vec_ty = out.model.symbols.get(vec_sym).ty.unwrap();
    let fn_sym = out.model.symbols.lookup(root, "scale").unwrap();

    // Check top-level decl resolutions (`NodeId` side-table)
    let decl_vec = match &parsed.program.elements[0] {
        incolith_ast::SourceElement::Decl(d) => d,
        other => panic!("expected Decl, got {:?}", other),
    };
    let decl_fn = match &parsed.program.elements[1] {
        incolith_ast::SourceElement::Decl(d) => d,
        other => panic!("expected Decl, got {:?}", other),
    };
    assert_eq!(
        out.model.resolution_of_node(mod_id, decl_vec.id),
        Some(incolith_sema::Resolution::Symbol(vec_sym))
    );
    assert_eq!(
        out.model.resolution_of_node(mod_id, decl_fn.id),
        Some(incolith_sema::Resolution::Symbol(fn_sym))
    );

    // Check type annotation `NodeId` and `Span` side-tables on function parameters/return type
    if let incolith_ast::DeclKind::Function(f) = &decl_fn.kind {
        let p0_ty_node = f.params.params[0].ty.as_ref().unwrap();
        assert_eq!(out.model.type_of_node(mod_id, p0_ty_node.id), Some(vec_ty));
        assert_eq!(
            out.model.resolution_of_node(mod_id, p0_ty_node.id),
            Some(incolith_sema::Resolution::Type(vec_ty))
        );

        let p1_ty_node = f.params.params[1].ty.as_ref().unwrap();
        assert_eq!(
            out.model.type_of_node(mod_id, p1_ty_node.id),
            Some(out.model.types.i32())
        );
        assert_eq!(
            out.model.resolution_of_node(mod_id, p1_ty_node.id),
            Some(incolith_sema::Resolution::Primitive(PrimitiveTy::I32))
        );

        assert!(out.model.symbol_at_span(mod_id, f.name.span) == Some(fn_sym));
        if let incolith_ast::BindingTarget::Ident(p0_ident) = &f.params.params[0].target {
            assert!(out.model.symbol_at_span(mod_id, p0_ident.span).is_some());
        }
    } else {
        panic!("expected Function decl");
    }
}
