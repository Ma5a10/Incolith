// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

use incolith_ast::{AccessorKind, Span};
use incolith_diag::FileId;
use incolith_sema::{
    BindingKind, ModuleId, ScopeKind, SemanticModel, Symbol, SymbolId, SymbolKind, SymbolTable,
    Visibility,
};

fn test_var(name: &str, binding: BindingKind, span: Span) -> Symbol {
    Symbol::new(
        name,
        SymbolKind::Variable {
            binding,
            is_global: false,
        },
        ModuleId::new(0),
        FileId::new(0),
        span,
        Visibility::ModulePrivate,
    )
}

#[test]
fn test_lexical_shadowing_and_same_scope_duplicate_rejection() {
    let mut table = SymbolTable::new();
    let mod_scope = table.create_scope(
        ScopeKind::Module(ModuleId::new(0)),
        Some(table.prelude_scope()),
    );
    let fn_sym = table
        .declare(
            mod_scope,
            Symbol::new(
                "foo",
                SymbolKind::Function {
                    is_async: false,
                    is_extern: false,
                    abi: None,
                    type_params: Vec::new(),
                    params: Vec::new(),
                    body_scope: None,
                },
                ModuleId::new(0),
                FileId::new(0),
                Span::new(0, 10),
                Visibility::ModulePrivate,
            ),
        )
        .unwrap();

    let fn_scope = table.create_scope(ScopeKind::Function(fn_sym), Some(mod_scope));
    let p = table
        .declare(
            fn_scope,
            test_var("x", BindingKind::Param, Span::new(11, 12)),
        )
        .unwrap();

    // Top-level local inside the function scope cannot collide with parameter `x`.
    let err = table
        .declare(fn_scope, test_var("x", BindingKind::Let, Span::new(15, 16)))
        .unwrap_err();
    assert_eq!(err.name, "x");
    assert_eq!(err.existing, p);
    assert_eq!(table.lookup(fn_scope, "x"), Some(p));

    // Inner block scope can shadow `x`.
    let block_scope = table.create_scope(ScopeKind::Block, Some(fn_scope));
    let inner_x = table
        .declare(
            block_scope,
            test_var("x", BindingKind::Let, Span::new(20, 21)),
        )
        .unwrap();
    assert_eq!(table.lookup(block_scope, "x"), Some(inner_x));
    assert_eq!(table.lookup(fn_scope, "x"), Some(p));
}

#[test]
fn test_scope_shadowing_accessors_and_private_members() {
    let mut model = SemanticModel::new();
    let mod_id = model.add_module(FileId::new(0), "scope_test.inh");
    let mod_scope = model.module(mod_id).unwrap().root_scope;

    // Prelude `panic` is visible from module scope and can be shadowed in an inner block
    assert_eq!(
        model.symbols.lookup(mod_scope, "panic"),
        Some(model.prelude.panic)
    );

    let fn_sym = model
        .symbols
        .declare(
            mod_scope,
            Symbol::new(
                "compute",
                SymbolKind::Function {
                    is_async: false,
                    is_extern: false,
                    abi: None,
                    type_params: Vec::new(),
                    params: Vec::new(),
                    body_scope: None,
                },
                mod_id,
                FileId::new(0),
                Span::new(0, 10),
                Visibility::ModulePrivate,
            ),
        )
        .unwrap();

    let fn_scope = model
        .symbols
        .create_scope(ScopeKind::Function(fn_sym), Some(mod_scope));
    let param_sym = model
        .symbols
        .declare(
            fn_scope,
            Symbol::new(
                "val",
                SymbolKind::Variable {
                    binding: BindingKind::Param,
                    is_global: false,
                },
                mod_id,
                FileId::new(0),
                Span::new(11, 14),
                Visibility::ModulePrivate,
            ),
        )
        .unwrap();

    // Function body top-level declaration colliding with parameter is rejected
    assert!(model
        .symbols
        .declare(
            fn_scope,
            Symbol::new(
                "val",
                SymbolKind::Variable {
                    binding: BindingKind::Let,
                    is_global: false,
                },
                mod_id,
                FileId::new(0),
                Span::new(20, 23),
                Visibility::ModulePrivate,
            ),
        )
        .is_err());

    // Nested block scope shadows parameter and Prelude
    let block_scope = model.symbols.create_scope(ScopeKind::Block, Some(fn_scope));
    let inner_val = model
        .symbols
        .declare(
            block_scope,
            Symbol::new(
                "val",
                SymbolKind::Variable {
                    binding: BindingKind::Let,
                    is_global: false,
                },
                mod_id,
                FileId::new(0),
                Span::new(30, 33),
                Visibility::ModulePrivate,
            ),
        )
        .unwrap();
    let shadowed_panic = model
        .symbols
        .declare(
            block_scope,
            Symbol::new(
                "panic",
                SymbolKind::Variable {
                    binding: BindingKind::Const,
                    is_global: false,
                },
                mod_id,
                FileId::new(0),
                Span::new(35, 40),
                Visibility::ModulePrivate,
            ),
        )
        .unwrap();

    assert_eq!(model.symbols.lookup(block_scope, "val"), Some(inner_val));
    assert_eq!(model.symbols.lookup(fn_scope, "val"), Some(param_sym));
    assert_eq!(
        model.symbols.lookup(block_scope, "panic"),
        Some(shadowed_panic)
    );
    assert_eq!(
        model.symbols.lookup(mod_scope, "panic"),
        Some(model.prelude.panic)
    );

    // Class scope: get/set accessor pairing + #private vs public non-collision
    let class_scope = model
        .symbols
        .create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(mod_scope));
    let class_sym = model
        .symbols
        .declare(
            mod_scope,
            Symbol::new(
                "Account",
                SymbolKind::Class {
                    type_params: Vec::new(),
                    member_scope: class_scope,
                    base_class: Some(model.prelude.object_ty),
                    implements: Vec::new(),
                    constructor: None,
                },
                mod_id,
                FileId::new(0),
                Span::new(50, 60),
                Visibility::Public,
            ),
        )
        .unwrap();
    model.symbols.scope_mut(class_scope).kind = ScopeKind::Type(class_sym);

    let (acc_id, get_id) = model
        .symbols
        .declare_accessor(
            class_scope,
            class_sym,
            "balance".to_string(),
            AccessorKind::Get,
            false,
            false,
            Visibility::Public,
            Symbol::new(
                "balance",
                SymbolKind::AccessorFunc {
                    owner: class_sym,
                    accessor: SymbolId::DUMMY,
                    kind: AccessorKind::Get,
                    is_static: false,
                    params: Vec::new(),
                    body_scope: None,
                },
                mod_id,
                FileId::new(0),
                Span::new(65, 75),
                Visibility::Public,
            ),
        )
        .unwrap();

    let (paired_id, set_id) = model
        .symbols
        .declare_accessor(
            class_scope,
            class_sym,
            "balance".to_string(),
            AccessorKind::Set,
            false,
            false,
            Visibility::Public,
            Symbol::new(
                "balance",
                SymbolKind::AccessorFunc {
                    owner: class_sym,
                    accessor: SymbolId::DUMMY,
                    kind: AccessorKind::Set,
                    is_static: false,
                    params: Vec::new(),
                    body_scope: None,
                },
                mod_id,
                FileId::new(0),
                Span::new(80, 90),
                Visibility::Public,
            ),
        )
        .unwrap();
    assert_eq!(acc_id, paired_id);
    match &model.symbols.get(acc_id).kind {
        SymbolKind::Accessor { getter, setter, .. } => {
            assert_eq!(*getter, Some(get_id));
            assert_eq!(*setter, Some(set_id));
        }
        other => panic!("expected Accessor, got {:?}", other),
    }

    // Duplicate getter must fail
    assert!(model
        .symbols
        .declare_accessor(
            class_scope,
            class_sym,
            "balance".to_string(),
            AccessorKind::Get,
            false,
            false,
            Visibility::Public,
            Symbol::new(
                "balance",
                SymbolKind::AccessorFunc {
                    owner: class_sym,
                    accessor: SymbolId::DUMMY,
                    kind: AccessorKind::Get,
                    is_static: false,
                    params: Vec::new(),
                    body_scope: None,
                },
                mod_id,
                FileId::new(0),
                Span::new(92, 94),
                Visibility::Public,
            ),
        )
        .is_err());

    // Static setter cannot pair with an instance getter
    assert!(model
        .symbols
        .declare_accessor(
            class_scope,
            class_sym,
            "balance".to_string(),
            AccessorKind::Set,
            true,
            false,
            Visibility::Public,
            Symbol::new(
                "balance",
                SymbolKind::AccessorFunc {
                    owner: class_sym,
                    accessor: SymbolId::DUMMY,
                    kind: AccessorKind::Set,
                    is_static: true,
                    params: Vec::new(),
                    body_scope: None,
                },
                mod_id,
                FileId::new(0),
                Span::new(95, 105),
                Visibility::Public,
            ),
        )
        .is_err());

    // `#balance` private field coexists with public `balance` accessor
    let priv_field = model
        .symbols
        .declare(
            class_scope,
            Symbol::new(
                "#balance",
                SymbolKind::Field {
                    owner: class_sym,
                    is_static: false,
                    is_readonly: false,
                    is_optional: false,
                    is_private_ident: true,
                },
                mod_id,
                FileId::new(0),
                Span::new(110, 120),
                Visibility::Private,
            ),
        )
        .unwrap();
    assert_eq!(
        model.symbols.lookup_member(class_sym, "balance"),
        Some(acc_id)
    );
    assert_eq!(
        model.symbols.lookup_member(class_sym, "#balance"),
        Some(priv_field)
    );
}
