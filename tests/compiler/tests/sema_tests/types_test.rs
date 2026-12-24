// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

use incolith_ast::{PredefinedType, Span};
use incolith_diag::FileId;
use incolith_sema::{
    AnonFieldTy, AnonMethodTy, FnParamTy, FunctionTy, InferVarId, ModuleId, PrimitiveTy, ScopeKind,
    SemanticModel, Symbol, SymbolId, SymbolKind, SymbolTable, TypeInterner, TypePredicateTy,
    Visibility,
};

#[test]
fn test_primitive_normalization_and_ast_roundtrip() {
    let types = TypeInterner::new();
    let mappings = [
        ("byte", "i8", PredefinedType::Byte, types.i8()),
        ("short", "i16", PredefinedType::Short, types.i16()),
        ("int", "i32", PredefinedType::Int, types.i32()),
        ("long", "i64", PredefinedType::Long, types.i64()),
        ("isize", "isize", PredefinedType::Isize, types.isize()),
        ("ubyte", "u8", PredefinedType::Ubyte, types.u8()),
        ("ushort", "u16", PredefinedType::Ushort, types.u16()),
        ("uint", "u32", PredefinedType::Uint, types.u32()),
        ("ulong", "u64", PredefinedType::Ulong, types.u64()),
        ("size_t", "usize", PredefinedType::SizeT, types.usize()),
        ("float", "f32", PredefinedType::Float, types.f32()),
        ("double", "f64", PredefinedType::Double, types.f64()),
        ("bool", "bool", PredefinedType::Bool, types.bool()),
        ("char", "char", PredefinedType::Char, types.char()),
        ("string", "string", PredefinedType::String, types.string()),
        ("rawptr", "rawptr", PredefinedType::Rawptr, types.rawptr()),
        ("void", "void", PredefinedType::Void, types.void()),
        ("never", "never", PredefinedType::Never, types.never()),
    ];

    for (canon, alias, ast_pt, expected_id) in mappings {
        let from_canon = PrimitiveTy::from_name(canon).expect("canonical primitive must resolve");
        let from_alias = PrimitiveTy::from_name(alias).expect("alias primitive must resolve");
        let from_ast = PrimitiveTy::from_ast(ast_pt);
        assert_eq!(from_canon, from_alias);
        assert_eq!(from_canon, from_ast);
        assert_eq!(from_canon.canonical_name(), canon);
        assert_eq!(types.primitive(from_canon), expected_id);
    }
    assert_eq!(PrimitiveTy::from_name("unknown_prim"), None);

    assert!(PrimitiveTy::I32.is_signed_int());
    assert!(PrimitiveTy::I32.is_integer());
    assert!(PrimitiveTy::I32.is_numeric());
    assert!(PrimitiveTy::I32.is_value_type());
    assert!(PrimitiveTy::U64.is_unsigned_int());
    assert!(PrimitiveTy::F64.is_float());
    assert!(!PrimitiveTy::String.is_value_type());
    assert!(!PrimitiveTy::Void.is_value_type());
    assert!(!PrimitiveTy::Never.is_value_type());
}

#[test]
fn test_anonymous_struct_sorts_members_for_canonical_ty_id() {
    let mut types = TypeInterner::new();
    let fn_sig = types.intern_function(FunctionTy {
        type_param_count: 0,
        params: vec![FnParamTy::required(types.i32())],
        is_variadic: false,
        ret: types.void(),
        type_predicate: None,
    });

    let anon_a = types.intern_anonymous_struct(
        vec![
            AnonFieldTy {
                name: "x".to_string(),
                ty: types.i32(),
                is_readonly: false,
                is_optional: false,
            },
            AnonFieldTy {
                name: "y".to_string(),
                ty: types.f64(),
                is_readonly: true,
                is_optional: false,
            },
        ],
        vec![AnonMethodTy {
            name: "onClick".to_string(),
            sig: fn_sig,
            is_optional: false,
        }],
    );

    let anon_b = types.intern_anonymous_struct(
        vec![
            AnonFieldTy {
                name: "y".to_string(),
                ty: types.f64(),
                is_readonly: true,
                is_optional: false,
            },
            AnonFieldTy {
                name: "x".to_string(),
                ty: types.i32(),
                is_readonly: false,
                is_optional: false,
            },
        ],
        vec![AnonMethodTy {
            name: "onClick".to_string(),
            sig: fn_sig,
            is_optional: false,
        }],
    );

    assert_eq!(anon_a, anon_b);
}

#[test]
fn test_function_types_dedup_structurally() {
    let mut types = TypeInterner::new();
    let f1 = types.intern_function(FunctionTy {
        type_param_count: 0,
        params: vec![FnParamTy::required(types.i32())],
        is_variadic: false,
        ret: types.void(),
        type_predicate: None,
    });
    let f2 = types.intern_function(FunctionTy {
        type_param_count: 0,
        params: vec![FnParamTy::required(types.i32())],
        is_variadic: false,
        ret: types.void(),
        type_predicate: None,
    });
    let f_opt = types.intern_function(FunctionTy {
        type_param_count: 0,
        params: vec![FnParamTy {
            ty: types.i32(),
            is_optional: true,
            is_question_optional: false,
            is_rest: false,
            is_readonly: false,
        }],
        is_variadic: false,
        ret: types.void(),
        type_predicate: None,
    });
    let f_variadic = types.intern_function(FunctionTy {
        type_param_count: 0,
        params: vec![FnParamTy::required(types.i32())],
        is_variadic: true,
        ret: types.void(),
        type_predicate: None,
    });
    let f_pred = types.intern_function(FunctionTy {
        type_param_count: 0,
        params: vec![FnParamTy::required(types.i32())],
        is_variadic: false,
        ret: types.bool(),
        type_predicate: Some(TypePredicateTy {
            param_index: 0,
            target_ty: types.i32(),
        }),
    });

    assert_eq!(f1, f2);
    assert_ne!(f1, f_opt);
    assert_ne!(f1, f_variadic);
    assert_ne!(f1, f_pred);
}

#[test]
fn test_sugar_normalization_error_unresolved_and_format_ty() {
    let mut model = SemanticModel::new();
    let int_ty = model.types.i32();

    // T? -> Named(Option, [T]), T[] -> Named(Array, [T]), object -> Object
    let opt_int = model.prelude.option_ty(&mut model.types, int_ty);
    let named_opt = model.types.intern_named(model.prelude.option, vec![int_ty]);
    assert_eq!(opt_int, named_opt);
    assert_eq!(model.prelude.as_option(&model.types, opt_int), Some(int_ty));

    let arr_int = model.prelude.array_ty(&mut model.types, int_ty);
    let named_arr = model.types.intern_named(model.prelude.array, vec![int_ty]);
    assert_eq!(arr_int, named_arr);
    assert_eq!(model.prelude.as_array(&model.types, arr_int), Some(int_ty));

    assert!(model.types.is_error(model.types.error()));
    assert!(!model.types.is_unresolved(int_ty));

    let int_lit = model.types.intern_int_literal(InferVarId::new(0));
    let tvar = model.types.intern_type_var(InferVarId::new(1));
    assert!(model.types.is_unresolved(int_lit));
    assert!(model.types.is_unresolved(tvar));
    assert_eq!(model.types.format_ty(int_lit, &model.symbols), "{integer}");
    assert_eq!(model.types.format_ty(tvar, &model.symbols), "?T1");
    assert_eq!(model.types.format_ty(opt_int, &model.symbols), "int?");
    assert_eq!(model.types.format_ty(arr_int, &model.symbols), "int[]");

    // Standalone SymbolTable + Option formatting check
    let mut symbols = SymbolTable::new();
    let mut types = TypeInterner::new();
    let scope = symbols.prelude_scope();
    let member_scope = symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(scope));
    let opt_sym = symbols
        .declare(
            scope,
            Symbol::new(
                "Option",
                SymbolKind::Enum {
                    type_params: Vec::new(),
                    member_scope,
                    tag_type: None,
                    is_numeric_only: false,
                },
                ModuleId::PRELUDE,
                FileId::DUMMY,
                Span::DUMMY,
                Visibility::Public,
            )
            .with_builtin(true),
        )
        .unwrap();
    let opt_bool = types.intern_named(opt_sym, vec![types.bool()]);
    assert_eq!(types.format_ty(opt_bool, &symbols), "bool?");
}
