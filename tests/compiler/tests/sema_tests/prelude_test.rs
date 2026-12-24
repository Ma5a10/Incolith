// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

use incolith_sema::{PreludeSymbols, PrimitiveTy, SemanticModel, SymbolTable, Ty, TypeInterner};

#[test]
fn test_prelude_registers_core_types_and_members() {
    let mut types = TypeInterner::new();
    let mut symbols = SymbolTable::new();
    let prelude = PreludeSymbols::register(&mut symbols, &mut types);
    let scope = symbols.prelude_scope();

    assert_eq!(symbols.lookup(scope, "Object"), Some(prelude.object));
    assert_eq!(symbols.lookup(scope, "object"), Some(prelude.object_alias));
    assert_eq!(
        symbols.get(prelude.object_alias).ty,
        Some(prelude.object_ty)
    );
    assert!(prelude.is_object(prelude.object_ty));

    assert_eq!(symbols.lookup(scope, "Option"), Some(prelude.option));
    assert_eq!(symbols.lookup(scope, "None"), Some(prelude.option_none));
    assert_eq!(symbols.lookup(scope, "Some"), Some(prelude.option_some));
    assert_eq!(
        symbols.lookup_member(prelude.option, "isSome"),
        Some(prelude.option_is_some)
    );
    assert_eq!(
        symbols.lookup_member(prelude.option, "isNone"),
        Some(prelude.option_is_none)
    );
    assert_eq!(
        symbols.lookup_member(prelude.option, "unwrap"),
        Some(prelude.option_unwrap)
    );
    assert_eq!(
        symbols.lookup_member(prelude.option, "unwrapOr"),
        Some(prelude.option_unwrap_or)
    );

    assert_eq!(symbols.lookup(scope, "Result"), Some(prelude.result));
    assert_eq!(symbols.lookup(scope, "Ok"), Some(prelude.result_ok));
    assert_eq!(symbols.lookup(scope, "Err"), Some(prelude.result_err));
    assert_eq!(
        symbols.lookup_member(prelude.result, "isOk"),
        Some(prelude.result_is_ok)
    );
    assert_eq!(
        symbols.lookup_member(prelude.result, "isErr"),
        Some(prelude.result_is_err)
    );
    assert_eq!(
        symbols.lookup_member(prelude.result, "unwrap"),
        Some(prelude.result_unwrap)
    );
    assert_eq!(
        symbols.lookup_member(prelude.result, "unwrapOr"),
        Some(prelude.result_unwrap_or)
    );

    assert_eq!(symbols.lookup(scope, "Array"), Some(prelude.array));
    assert_eq!(
        symbols.lookup(scope, "ReadonlyArray"),
        Some(prelude.readonly_array)
    );
    assert_eq!(symbols.lookup(scope, "Span"), Some(prelude.span));
    assert_eq!(
        symbols.lookup(scope, "ReadonlySpan"),
        Some(prelude.readonly_span)
    );
    assert_eq!(symbols.lookup(scope, "Map"), Some(prelude.map));
    assert_eq!(
        symbols.lookup(scope, "ReadonlyMap"),
        Some(prelude.readonly_map)
    );
    assert_eq!(
        symbols.lookup_member(prelude.array, "asSpan"),
        Some(prelude.array_as_span)
    );
    assert_eq!(
        symbols.lookup_member(prelude.array, "asReadonlySpan"),
        Some(prelude.array_as_readonly_span)
    );
    assert_eq!(
        symbols.lookup_member(prelude.array, "swap"),
        Some(prelude.array_swap)
    );
    assert_eq!(
        symbols.lookup_member(prelude.array, "map"),
        Some(prelude.array_map)
    );
    assert_eq!(
        symbols.lookup_member(prelude.readonly_array, "map"),
        Some(prelude.readonly_array_map)
    );
    assert_eq!(
        symbols.lookup_member(prelude.map, "set"),
        Some(prelude.map_set)
    );
    assert_eq!(
        symbols.lookup_member(prelude.map, "has"),
        Some(prelude.map_has)
    );
    assert_eq!(
        symbols.lookup_member(prelude.map, "values"),
        Some(prelude.map_values)
    );
    assert_eq!(
        symbols.lookup_member(prelude.readonly_map, "has"),
        Some(prelude.readonly_map_has)
    );
    assert_eq!(
        symbols.lookup_member(prelude.readonly_map, "values"),
        Some(prelude.readonly_map_values)
    );
    assert_eq!(
        symbols.lookup(scope, "Disposable"),
        Some(prelude.disposable)
    );
    assert_eq!(
        symbols.lookup_member(prelude.disposable, "dispose"),
        Some(prelude.disposable_dispose)
    );
    assert_eq!(
        symbols.get(prelude.array_length).ty,
        Some(types.i32()),
        "Array<T>.length must be int (i32)"
    );
    assert_eq!(
        symbols.get(prelude.string_length).ty,
        Some(types.i32()),
        "string.length must be int (i32)"
    );
    assert_eq!(
        symbols.get(prelude.map_size).ty,
        Some(types.i32()),
        "Map<K, V>.size must be int (i32)"
    );

    assert_eq!(symbols.lookup(scope, "console"), Some(prelude.console));
    assert_eq!(
        symbols.lookup_member(prelude.console_type, "write"),
        Some(prelude.console_write)
    );
    assert_eq!(
        symbols.lookup_member(prelude.console_type, "log"),
        Some(prelude.console_log)
    );
    assert_eq!(symbols.lookup(scope, "panic"), Some(prelude.panic));
}

#[test]
fn test_sugar_helpers_and_primitive_member_lookup() {
    let mut types = TypeInterner::new();
    let mut symbols = SymbolTable::new();
    let prelude = PreludeSymbols::register(&mut symbols, &mut types);

    let i32_ty = types.i32();
    let str_ty = types.string();

    let opt_int = prelude.option_ty(&mut types, i32_ty);
    assert_eq!(prelude.as_option(&types, opt_int), Some(i32_ty));

    let arr_str = prelude.array_ty(&mut types, str_ty);
    assert_eq!(prelude.as_array(&types, arr_str), Some(str_ty));

    let ro_arr_str = prelude.readonly_array_ty(&mut types, str_ty);
    assert_eq!(prelude.as_readonly_array(&types, ro_arr_str), Some(str_ty));

    let span_i32 = prelude.span_ty(&mut types, i32_ty);
    assert_eq!(prelude.as_span(&types, span_i32), Some(i32_ty));

    let ro_span_i32 = prelude.readonly_span_ty(&mut types, i32_ty);
    assert_eq!(prelude.as_readonly_span(&types, ro_span_i32), Some(i32_ty));

    let map_si = prelude.map_ty(&mut types, str_ty, i32_ty);
    assert_eq!(prelude.as_map(&types, map_si), Some((str_ty, i32_ty)));

    let ro_map_si = prelude.readonly_map_ty(&mut types, str_ty, i32_ty);
    assert_eq!(
        prelude.as_readonly_map(&types, ro_map_si),
        Some((str_ty, i32_ty))
    );

    let ref_i32 = types.intern_reference(i32_ty, false);
    assert!(prelude.is_second_class_borrow(&types, ref_i32));
    assert!(prelude.is_second_class_borrow(&types, span_i32));
    assert!(prelude.is_second_class_borrow(&types, ro_span_i32));
    assert!(!prelude.is_second_class_borrow(&types, arr_str));
    assert!(!prelude.is_second_class_borrow(&types, ro_arr_str));

    let tuple_with_span = types.intern_tuple(vec![i32_ty, span_i32]);
    assert!(prelude.contains_second_class_borrow(&types, tuple_with_span));
    let tuple_plain = types.intern_tuple(vec![i32_ty, str_ty]);
    assert!(!prelude.contains_second_class_borrow(&types, tuple_plain));

    assert_eq!(
        prelude.lookup_primitive_member(&symbols, PrimitiveTy::String, "length"),
        Some(prelude.string_length)
    );
    assert_eq!(
        prelude.lookup_primitive_member(&symbols, PrimitiveTy::String, "toString"),
        Some(prelude.object_to_string)
    );
    assert_eq!(
        prelude.lookup_primitive_member(&symbols, PrimitiveTy::I32, "toString"),
        Some(prelude.object_to_string)
    );
    assert_eq!(
        prelude.lookup_primitive_member(&symbols, PrimitiveTy::Void, "toString"),
        None
    );
}

#[test]
fn test_prelude_function_signatures() {
    let model = SemanticModel::new();

    // Verify console.log(...args: Object[]): void
    let log_ty = model.symbols.get(model.prelude.console_log).ty.unwrap();
    match model.types.get(log_ty) {
        Ty::Function(func) => {
            assert_eq!(func.params.len(), 1);
            assert!(func.params[0].is_rest);
            assert_eq!(func.ret, model.types.void());
            assert_eq!(
                model.prelude.as_array(&model.types, func.params[0].ty),
                Some(model.prelude.object_ty)
            );
        }
        other => panic!("expected FunctionTy for console.log, got {:?}", other),
    }

    // Verify panic(message: string): never
    let panic_ty = model.symbols.get(model.prelude.panic).ty.unwrap();
    match model.types.get(panic_ty) {
        Ty::Function(func) => {
            assert_eq!(func.params.len(), 1);
            assert_eq!(func.params[0].ty, model.types.string());
            assert_eq!(func.ret, model.types.never());
        }
        other => panic!("expected FunctionTy for panic, got {:?}", other),
    }

    // Verify console.write(value: Object): void
    let write_ty = model.symbols.get(model.prelude.console_write).ty.unwrap();
    match model.types.get(write_ty) {
        Ty::Function(func) => {
            assert_eq!(func.params.len(), 1);
            assert!(!func.params[0].is_optional);
            assert!(!func.params[0].is_rest);
            assert_eq!(func.params[0].ty, model.prelude.object_ty);
            assert_eq!(func.ret, model.types.void());
        }
        other => panic!("expected FunctionTy for console.write, got {:?}", other),
    }

    // Verify Array<T>.map<U>(fn: (item: T) => U): U[]
    let map_ty = model.symbols.get(model.prelude.array_map).ty.unwrap();
    match model.types.get(map_ty) {
        Ty::Function(func) => {
            assert_eq!(func.type_param_count, 1);
            assert_eq!(func.params.len(), 1);
            assert_eq!(
                model.prelude.as_array(&model.types, func.ret),
                Some(model.symbols.get(model.prelude.array_map_u).ty.unwrap())
            );
        }
        other => panic!("expected FunctionTy for Array.map, got {:?}", other),
    }
}
