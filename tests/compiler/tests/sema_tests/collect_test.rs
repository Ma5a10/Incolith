// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

use incolith_ast::{
    BindingTarget, Decl, Ident, Program, Span, VarModifier, VariableDecl, VariableStmt,
};
use incolith_diag::{FileId, Severity};
use incolith_parse::parse;
use incolith_sema::{analyze, BindingKind, SemaErrorCode, SemaOutput, SymbolKind, Visibility};

fn run_sema(src: &str) -> SemaOutput {
    let parsed = parse(src);
    assert!(
        !parsed.has_errors(),
        "unexpected parse errors in test input:\n{:?}",
        parsed.errors
    );
    analyze(&parsed.program, FileId::new(0))
}

fn has_error_code(out: &SemaOutput, code: SemaErrorCode) -> bool {
    out.diagnostics()
        .iter()
        .any(|d| d.severity == Severity::Error && d.code == Some(code.as_str()))
}

#[test]
fn test_collect_forward_and_mutual_declarations() {
    let src = r#"
export function add(a: int, b: int): int { return a + b; }
struct Point { x: double; y: double; }
class Node { next: Node?; value: int; constructor(value: int) {} }
interface Serializable { serialize(): string; }
enum Color { Red, Green, Blue }
type PointAlias = Point;
extern "C" {
    function puts(s: *const ubyte): int;
    let errno: int;
}
extern "C" function abs(x: int): int;
const LIMIT: int = 10;
let counter: int = 0;
"#;
    let out = run_sema(src);
    assert!(
        !out.has_errors(),
        "unexpected diagnostics: {:?}",
        out.diagnostics()
    );

    let root = out.model.entry_module().unwrap().root_scope;

    let add_id = out.model.symbols.lookup(root, "add").unwrap();
    assert!(out.model.symbols.get(add_id).is_exported);
    assert_eq!(out.model.symbols.get(add_id).visibility, Visibility::Public);

    let pt_id = out.model.symbols.lookup(root, "Point").unwrap();
    assert!(!out.model.symbols.get(pt_id).is_exported);
    assert_eq!(
        out.model.symbols.get(pt_id).visibility,
        Visibility::ModulePrivate
    );
    assert!(out.model.symbols.lookup_member(pt_id, "x").is_some());
    assert!(out.model.symbols.lookup_member(pt_id, "y").is_some());

    let node_id = out.model.symbols.lookup(root, "Node").unwrap();
    match &out.model.symbols.get(node_id).kind {
        SymbolKind::Class { constructor, .. } => assert!(constructor.is_some()),
        other => panic!("expected Class, got {:?}", other),
    }

    let iface_id = out.model.symbols.lookup(root, "Serializable").unwrap();
    assert!(out
        .model
        .symbols
        .lookup_member(iface_id, "serialize")
        .is_some());

    let enum_id = out.model.symbols.lookup(root, "Color").unwrap();
    assert!(out.model.symbols.lookup_member(enum_id, "Red").is_some());
    // Enum variants live in enum's member_scope, not module scope.
    assert!(out.model.symbols.lookup(root, "Red").is_none());

    assert!(out.model.symbols.lookup(root, "PointAlias").is_some());
    assert!(out.model.symbols.lookup(root, "puts").is_some());
    assert!(out.model.symbols.lookup(root, "errno").is_some());
    assert!(out.model.symbols.lookup(root, "abs").is_some());
    assert!(out.model.symbols.lookup(root, "LIMIT").is_some());
    assert!(out.model.symbols.lookup(root, "counter").is_some());
}

#[test]
fn test_collect_duplicate_definitions_and_members() {
    let src = r#"
function foo(): void {}
function foo(): void {}

struct S {
    x: int;
    x: double;
    constructor(a: int) {}
    constructor(b: int) {}
}

class C {
    y: int;
    y(): void {}
    constructor() {}
    constructor(a: int) {}
}

enum E {
    A,
    A,
}
"#;
    let out = run_sema(src);
    assert!(has_error_code(&out, SemaErrorCode::DuplicateDefinition));
    assert!(has_error_code(&out, SemaErrorCode::DuplicateMember));

    let dup_members = out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::DuplicateMember.as_str()))
        .count();
    // S.x, S.constructor, C.y, C.constructor, E.A -> 5 duplicate members
    assert_eq!(dup_members, 5, "diagnostics: {:?}", out.diagnostics());
}

#[test]
fn test_collect_duplicate_type_params_and_fn_params() {
    let src = r#"
function dup_tp<T, T>(a: int, a: int): void {}
"#;
    let out = run_sema(src);
    let dup_count = out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::DuplicateDefinition.as_str()))
        .count();
    assert_eq!(dup_count, 2, "diagnostics: {:?}", out.diagnostics());
}

#[test]
fn test_collect_class_private_and_accessors() {
    let src = r#"
class Account {
    #balance: double = 0.0;
    public get balance(): double { return this.#balance; }
    public set balance(v: double) { this.#balance = v; }
}
"#;
    let out = run_sema(src);
    assert!(
        !out.has_errors(),
        "unexpected diagnostics: {:?}",
        out.diagnostics()
    );

    let root = out.model.entry_module().unwrap().root_scope;
    let acc_cls = out.model.symbols.lookup(root, "Account").unwrap();
    let priv_field = out
        .model
        .symbols
        .lookup_member(acc_cls, "#balance")
        .unwrap();
    assert_eq!(
        out.model.symbols.get(priv_field).visibility,
        Visibility::Private
    );
    let acc_slot = out.model.symbols.lookup_member(acc_cls, "balance").unwrap();
    match &out.model.symbols.get(acc_slot).kind {
        SymbolKind::Accessor { getter, setter, .. } => {
            assert!(getter.is_some());
            assert!(setter.is_some());
        }
        other => panic!("expected Accessor, got {:?}", other),
    }
}

#[test]
fn test_collect_accessor_collisions() {
    let src = r#"
class Bad {
    get x(): int { return 1; }
    get x(): int { return 2; }
    get y(): int { return 1; }
    static set y(v: int) {}
}
"#;
    let out = run_sema(src);
    let dup_count = out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::DuplicateMember.as_str()))
        .count();
    assert_eq!(dup_count, 2, "diagnostics: {:?}", out.diagnostics());
}

#[test]
fn test_collect_constructor_parameter_properties_and_rejection_elsewhere() {
    let src = r#"
class User {
    constructor(public id: int, readonly name: string, private secret: string) {}
}

struct Vec2 {
    constructor(public x: double, public readonly y: double) {}
}

function bad(public a: int): void {}
"#;
    let out = run_sema(src);
    assert!(has_error_code(&out, SemaErrorCode::InvalidDeclaration));
    let invalid_count = out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::InvalidDeclaration.as_str()))
        .count();
    assert_eq!(invalid_count, 1, "diagnostics: {:?}", out.diagnostics());

    let root = out.model.entry_module().unwrap().root_scope;
    let user_sym = out.model.symbols.lookup(root, "User").unwrap();
    let id_field = out.model.symbols.lookup_member(user_sym, "id").unwrap();
    assert_eq!(
        out.model.symbols.get(id_field).visibility,
        Visibility::Public
    );
    let name_field = out.model.symbols.lookup_member(user_sym, "name").unwrap();
    match out.model.symbols.get(name_field).kind {
        SymbolKind::Field { is_readonly, .. } => assert!(is_readonly),
        ref other => panic!("expected Field, got {:?}", other),
    }
    let secret_field = out.model.symbols.lookup_member(user_sym, "secret").unwrap();
    assert_eq!(
        out.model.symbols.get(secret_field).visibility,
        Visibility::Private
    );

    let vec_sym = out.model.symbols.lookup(root, "Vec2").unwrap();
    assert!(out.model.symbols.lookup_member(vec_sym, "x").is_some());
    let y_field = out.model.symbols.lookup_member(vec_sym, "y").unwrap();
    assert_eq!(
        out.model.symbols.get(y_field).visibility,
        Visibility::Public
    );
    match out.model.symbols.get(y_field).kind {
        SymbolKind::Field { is_readonly, .. } => assert!(is_readonly),
        ref other => panic!("expected Field, got {:?}", other),
    }
}

#[test]
fn test_collect_param_property_collision_and_const_without_init() {
    let src = r#"
class Collide {
    x: int;
    constructor(public x: int) {}
}
class #PrivateName {}
"#;
    let out = run_sema(src);
    assert!(has_error_code(&out, SemaErrorCode::DuplicateMember));
    let invalid_count = out
        .diagnostics()
        .iter()
        .filter(|d| d.code == Some(SemaErrorCode::InvalidDeclaration.as_str()))
        .count();
    assert_eq!(invalid_count, 1, "diagnostics: {:?}", out.diagnostics());

    // Also verify sema catches `const` without initializer if produced by fault-tolerant recovery.
    let uninit_const = Program::new(
        vec![incolith_ast::SourceElement::Decl(Decl::variable(
            VariableStmt::new(
                VarModifier::Const,
                vec![VariableDecl::new(
                    BindingTarget::Ident(Ident::new("UNINIT", Span::new(6, 12))),
                    None,
                    None,
                    Span::new(0, 13),
                )],
                Span::new(0, 13),
            ),
        ))],
        Span::new(0, 13),
    );
    let ast_out = analyze(&uninit_const, FileId::new(0));
    assert!(has_error_code(&ast_out, SemaErrorCode::InvalidDeclaration));
}

#[test]
fn test_collect_destructuring_top_level_vars() {
    let src = r#"
const pair: [int, int] = [1, 2];
const obj = { x: 1, y: 2 };
const [a, b] = pair;
let { x, y: z } = obj;
"#;
    let out = run_sema(src);
    assert!(
        !out.has_errors(),
        "unexpected diagnostics: {:?}",
        out.diagnostics()
    );

    let root = out.model.entry_module().unwrap().root_scope;
    for (name, expected_kind) in [
        ("a", BindingKind::Const),
        ("b", BindingKind::Const),
        ("x", BindingKind::Let),
        ("z", BindingKind::Let),
    ] {
        let sym = out.model.symbols.lookup(root, name).unwrap();
        match out.model.symbols.get(sym).kind {
            SymbolKind::Variable { binding, is_global } => {
                assert_eq!(binding, expected_kind);
                assert!(is_global);
            }
            ref other => panic!("expected Variable, got {:?}", other),
        }
    }
}
