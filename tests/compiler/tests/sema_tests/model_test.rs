// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

use incolith_ast::{NodeId, Span};
use incolith_diag::FileId;
use incolith_sema::{
    CaptureInfo, CaptureMode, CaptureTarget, ModuleId, PrimitiveTy, Resolution, SemanticModel,
    SymbolId,
};

#[test]
fn test_per_module_side_tables_isolate_node_ids_and_spans() {
    let mut model = SemanticModel::new();
    let m0 = model.add_module(FileId::new(0), "a.inh");
    let m1 = model.add_module(FileId::new(1), "b.inh");

    assert_eq!(m0, ModuleId::new(0));
    assert_eq!(m1, ModuleId::new(1));
    assert_eq!(model.entry_module_id(), Some(m0));
    assert!(!ModuleId::PRELUDE.is_dummy());
    assert!(model.module(ModuleId::PRELUDE).is_none());

    let n0 = NodeId::new(0);
    let s0 = Span::new(4, 5);
    let int_ty = model.types.i32();
    let str_ty = model.types.string();

    model.module_mut(m0).unwrap().set_node_type(n0, int_ty);
    model.module_mut(m1).unwrap().set_node_type(n0, str_ty);
    model
        .module_mut(m0)
        .unwrap()
        .set_resolution(n0, Resolution::Primitive(PrimitiveTy::I32));
    model
        .module_mut(m1)
        .unwrap()
        .set_resolution(n0, Resolution::Primitive(PrimitiveTy::String));
    model
        .module_mut(m0)
        .unwrap()
        .set_span_symbol(s0, SymbolId::new(10));
    model
        .module_mut(m1)
        .unwrap()
        .set_span_symbol(s0, SymbolId::new(20));

    assert_eq!(model.type_of_node(m0, n0), Some(int_ty));
    assert_eq!(model.type_of_node(m1, n0), Some(str_ty));
    assert_eq!(
        model.resolution_of_node(m0, n0),
        Some(Resolution::Primitive(PrimitiveTy::I32))
    );
    assert_eq!(
        model.resolution_of_node(m1, n0),
        Some(Resolution::Primitive(PrimitiveTy::String))
    );
    assert_eq!(model.symbol_at_span(m0, s0), Some(SymbolId::new(10)));
    assert_eq!(model.symbol_at_span(m1, s0), Some(SymbolId::new(20)));

    // DUMMY node IDs and spans are safely ignored.
    model
        .module_mut(m0)
        .unwrap()
        .set_node_type(NodeId::DUMMY, int_ty);
    assert_eq!(model.type_of_node(m0, NodeId::DUMMY), None);
    assert_eq!(model.symbol_at_span(m0, Span::DUMMY), None);
}

#[test]
fn test_mutating_methods_generic_instantiations_and_captures() {
    let mut model = SemanticModel::new();
    let m0 = model.add_module(FileId::new(0), "main.inh");
    let n5 = NodeId::new(5);
    let n6 = NodeId::new(6);
    let int_ty = model.types.i32();
    let bool_ty = model.types.bool();

    let mod_sema = model.module_mut(m0).unwrap();
    mod_sema.set_generic_instantiation(n5, vec![int_ty, bool_ty]);
    mod_sema.set_closure_captures(
        n6,
        vec![CaptureInfo {
            target: CaptureTarget::Local(SymbolId::new(3)),
            mode: CaptureMode::ByRef,
            span: Span::new(10, 15),
        }],
    );

    assert_eq!(
        model.module(m0).unwrap().generic_instantiation(n5),
        Some([int_ty, bool_ty].as_slice())
    );
    assert_eq!(
        model
            .module(m0)
            .unwrap()
            .closure_captures(n6)
            .unwrap()
            .len(),
        1
    );

    let method_sym = SymbolId::new(42);
    assert!(!model.is_mutating_method(method_sym));
    model.mark_mutating_method(method_sym);
    assert!(model.is_mutating_method(method_sym));
}
