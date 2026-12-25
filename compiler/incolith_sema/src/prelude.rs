// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Minimal built-in Prelude registration (`Object`, `Option<T>`, `Result<T, E>`,
//! `string`, `Array<T>`, `Map<K, V>`, `console`, `panic`).

use incolith_ast::Span;
use incolith_diag::FileId;

use crate::symbol::{
    BindingKind, ModuleId, ScopeId, ScopeKind, Symbol, SymbolId, SymbolKind, SymbolTable,
    Visibility,
};
use crate::types::{FnParamTy, FunctionTy, PrimitiveTy, Ty, TyId, TypeInterner};

/// Cached [`SymbolId`] and [`TyId`] handles for built-in Prelude entities.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreludeSymbols {
    pub object: SymbolId,
    pub object_ty: TyId,
    pub object_alias: SymbolId,
    pub object_to_string: SymbolId,
    pub object_equals: SymbolId,
    pub object_get_hash_code: SymbolId,

    pub option: SymbolId,
    pub option_t: SymbolId,
    pub option_none: SymbolId,
    pub option_some: SymbolId,
    pub option_is_some: SymbolId,
    pub option_is_none: SymbolId,
    pub option_unwrap: SymbolId,
    pub option_unwrap_or: SymbolId,

    pub result: SymbolId,
    pub result_t: SymbolId,
    pub result_e: SymbolId,
    pub result_ok: SymbolId,
    pub result_err: SymbolId,
    pub result_is_ok: SymbolId,
    pub result_is_err: SymbolId,
    pub result_unwrap: SymbolId,
    pub result_unwrap_or: SymbolId,

    pub string_type_sym: SymbolId,
    pub string_member_scope: ScopeId,
    pub string_length: SymbolId,
    pub string_substring: SymbolId,

    pub array: SymbolId,
    pub array_t: SymbolId,
    pub array_length: SymbolId,
    pub array_push: SymbolId,
    pub array_pop: SymbolId,
    pub array_slice: SymbolId,
    pub array_swap: SymbolId,
    pub array_as_span: SymbolId,
    pub array_as_readonly_span: SymbolId,
    pub array_map: SymbolId,
    pub array_map_u: SymbolId,

    pub readonly_array: SymbolId,
    pub readonly_array_t: SymbolId,
    pub readonly_array_length: SymbolId,
    pub readonly_array_slice: SymbolId,
    pub readonly_array_as_readonly_span: SymbolId,
    pub readonly_array_map: SymbolId,
    pub readonly_array_map_u: SymbolId,

    pub span: SymbolId,
    pub span_t: SymbolId,
    pub span_length: SymbolId,
    pub span_slice: SymbolId,
    pub span_slice_view: SymbolId,
    pub span_as_readonly_span: SymbolId,
    pub span_swap: SymbolId,

    pub readonly_span: SymbolId,
    pub readonly_span_t: SymbolId,
    pub readonly_span_length: SymbolId,
    pub readonly_span_slice: SymbolId,
    pub readonly_span_slice_view: SymbolId,

    pub map: SymbolId,
    pub map_k: SymbolId,
    pub map_v: SymbolId,
    pub map_size: SymbolId,
    pub map_set: SymbolId,
    pub map_has: SymbolId,
    pub map_keys: SymbolId,
    pub map_values: SymbolId,
    pub map_clear: SymbolId,
    pub map_delete: SymbolId,

    pub readonly_map: SymbolId,
    pub readonly_map_k: SymbolId,
    pub readonly_map_v: SymbolId,
    pub readonly_map_size: SymbolId,
    pub readonly_map_has: SymbolId,
    pub readonly_map_keys: SymbolId,
    pub readonly_map_values: SymbolId,

    pub disposable: SymbolId,
    pub disposable_dispose: SymbolId,

    pub promise: SymbolId,
    pub promise_t: SymbolId,

    pub channel: SymbolId,
    pub channel_t: SymbolId,
    pub channel_ctor: SymbolId,
    pub channel_send: SymbolId,
    pub channel_recv: SymbolId,

    pub console: SymbolId,
    pub console_type: SymbolId,
    pub console_write: SymbolId,
    pub console_log: SymbolId,

    pub panic: SymbolId,

    pub cstring: SymbolId,
    pub cstring_ty: TyId,
    pub cstring_length: SymbolId,
    pub cstring_as_ptr: SymbolId,

    pub va_list: SymbolId,
    pub va_list_ty: TyId,
    pub va_list_next: SymbolId,
    pub va_list_next_t: SymbolId,

    pub string_to_cstring: SymbolId,
    pub string_from_cstring: SymbolId,

    pub ffi_module: ModuleId,
    pub ffi_type: SymbolId,
    pub ffi_object: SymbolId,
    pub ffi_into_raw: SymbolId,
    pub ffi_borrow_raw: SymbolId,
    pub ffi_from_raw: SymbolId,
    pub c_char: SymbolId,
    pub c_int: SymbolId,
    pub c_long: SymbolId,
    pub c_ulong: SymbolId,

    pub core_module: ModuleId,
}

impl PreludeSymbols {
    /// Populates `symbols` (in its root Prelude scope) and `types` with all built-in definitions.
    pub fn register(symbols: &mut SymbolTable, types: &mut TypeInterner) -> Self {
        let prelude_scope = symbols.prelude_scope();

        // ---------------------------------------------------------------------
        // 1. Object (root of the unified type hierarchy) & `object` alias
        // ---------------------------------------------------------------------
        let object_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let object = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "Object",
                    SymbolKind::Class {
                        type_params: Vec::new(),
                        member_scope: object_member_scope,
                        base_class: None,
                        implements: Vec::new(),
                        constructor: None,
                    },
                ),
            )
            .expect("Prelude `Object` must not collide");
        symbols.scope_mut(object_member_scope).kind = ScopeKind::Type(object);
        let object_ty = types.intern_named(object, Vec::new());
        symbols.get_mut(object).ty = Some(object_ty);

        let object_to_string = declare_builtin_method(
            symbols,
            types,
            object,
            object_member_scope,
            "toString",
            &[],
            types.string(),
        );
        let object_equals = declare_builtin_method(
            symbols,
            types,
            object,
            object_member_scope,
            "equals",
            &[("other", FnParamTy::required(object_ty))],
            types.bool(),
        );
        let object_get_hash_code = declare_builtin_method(
            symbols,
            types,
            object,
            object_member_scope,
            "getHashCode",
            &[],
            types.i32(),
        );

        let object_alias = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "object",
                    SymbolKind::TypeAlias {
                        type_params: Vec::new(),
                        target: Some(object_ty),
                    },
                )
                .with_ty(object_ty),
            )
            .expect("Prelude `object` alias must not collide");

        // ---------------------------------------------------------------------
        // 2. Option<T> (None, Some(T)) + global bindings
        // ---------------------------------------------------------------------
        let option_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let option = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "Option",
                    SymbolKind::Enum {
                        type_params: Vec::new(),
                        member_scope: option_member_scope,
                        tag_type: None,
                        is_numeric_only: false,
                    },
                ),
            )
            .expect("Prelude `Option` must not collide");
        symbols.scope_mut(option_member_scope).kind = ScopeKind::Type(option);

        let (option_t, option_t_ty) = declare_builtin_type_param(symbols, types, option, "T", 0);
        let option_self_ty = types.intern_named(option, vec![option_t_ty]);
        symbols.get_mut(option).ty = Some(option_self_ty);
        if let SymbolKind::Enum { type_params, .. } = &mut symbols.get_mut(option).kind {
            type_params.push(option_t);
        }

        let option_none = symbols
            .declare(
                option_member_scope,
                builtin_symbol(
                    "None",
                    SymbolKind::EnumVariant {
                        parent_enum: option,
                        variant_index: 0,
                        payload_types: Vec::new(),
                        discriminant: None,
                    },
                )
                .with_ty(option_self_ty),
            )
            .expect("Prelude `Option.None` must not collide");

        let option_some = symbols
            .declare(
                option_member_scope,
                builtin_symbol(
                    "Some",
                    SymbolKind::EnumVariant {
                        parent_enum: option,
                        variant_index: 1,
                        payload_types: vec![(None, option_t_ty)],
                        discriminant: None,
                    },
                )
                .with_ty(option_self_ty),
            )
            .expect("Prelude `Option.Some` must not collide");

        let option_is_some = declare_builtin_method(
            symbols,
            types,
            option,
            option_member_scope,
            "isSome",
            &[],
            types.bool(),
        );
        let option_is_none = declare_builtin_method(
            symbols,
            types,
            option,
            option_member_scope,
            "isNone",
            &[],
            types.bool(),
        );
        let option_unwrap = declare_builtin_method(
            symbols,
            types,
            option,
            option_member_scope,
            "unwrap",
            &[],
            option_t_ty,
        );
        let option_unwrap_or = declare_builtin_method(
            symbols,
            types,
            option,
            option_member_scope,
            "unwrapOr",
            &[("default", FnParamTy::required(option_t_ty))],
            option_t_ty,
        );

        symbols
            .bind_existing(prelude_scope, "None", option_none)
            .expect("Prelude `None` binding must not collide");
        symbols
            .bind_existing(prelude_scope, "Some", option_some)
            .expect("Prelude `Some` binding must not collide");

        // ---------------------------------------------------------------------
        // 3. Result<T, E> (Ok(T), Err(E), unwrapOr(default: T): T) + globals
        // ---------------------------------------------------------------------
        let result_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let result = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "Result",
                    SymbolKind::Enum {
                        type_params: Vec::new(),
                        member_scope: result_member_scope,
                        tag_type: None,
                        is_numeric_only: false,
                    },
                ),
            )
            .expect("Prelude `Result` must not collide");
        symbols.scope_mut(result_member_scope).kind = ScopeKind::Type(result);

        let (result_t, result_t_ty) = declare_builtin_type_param(symbols, types, result, "T", 0);
        let (result_e, result_e_ty) = declare_builtin_type_param(symbols, types, result, "E", 1);
        let result_self_ty = types.intern_named(result, vec![result_t_ty, result_e_ty]);
        symbols.get_mut(result).ty = Some(result_self_ty);
        if let SymbolKind::Enum { type_params, .. } = &mut symbols.get_mut(result).kind {
            type_params.push(result_t);
            type_params.push(result_e);
        }

        let result_ok = symbols
            .declare(
                result_member_scope,
                builtin_symbol(
                    "Ok",
                    SymbolKind::EnumVariant {
                        parent_enum: result,
                        variant_index: 0,
                        payload_types: vec![(None, result_t_ty)],
                        discriminant: None,
                    },
                )
                .with_ty(result_self_ty),
            )
            .expect("Prelude `Result.Ok` must not collide");

        let result_err = symbols
            .declare(
                result_member_scope,
                builtin_symbol(
                    "Err",
                    SymbolKind::EnumVariant {
                        parent_enum: result,
                        variant_index: 1,
                        payload_types: vec![(None, result_e_ty)],
                        discriminant: None,
                    },
                )
                .with_ty(result_self_ty),
            )
            .expect("Prelude `Result.Err` must not collide");

        let result_is_ok = declare_builtin_method(
            symbols,
            types,
            result,
            result_member_scope,
            "isOk",
            &[],
            types.bool(),
        );
        let result_is_err = declare_builtin_method(
            symbols,
            types,
            result,
            result_member_scope,
            "isErr",
            &[],
            types.bool(),
        );
        let result_unwrap = declare_builtin_method(
            symbols,
            types,
            result,
            result_member_scope,
            "unwrap",
            &[],
            result_t_ty,
        );
        let result_unwrap_or = declare_builtin_method(
            symbols,
            types,
            result,
            result_member_scope,
            "unwrapOr",
            &[("default", FnParamTy::required(result_t_ty))],
            result_t_ty,
        );

        symbols
            .bind_existing(prelude_scope, "Ok", result_ok)
            .expect("Prelude `Ok` binding must not collide");
        symbols
            .bind_existing(prelude_scope, "Err", result_err)
            .expect("Prelude `Err` binding must not collide");

        // ---------------------------------------------------------------------
        // 4. string member descriptor (length: int, substring(start: int, end?: int): string)
        // ---------------------------------------------------------------------
        let string_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let string_type_sym = symbols.declare_unbound(
            builtin_symbol(
                "string",
                SymbolKind::Class {
                    type_params: Vec::new(),
                    member_scope: string_member_scope,
                    base_class: Some(object_ty),
                    implements: Vec::new(),
                    constructor: None,
                },
            )
            .with_ty(types.string()),
        );
        symbols.scope_mut(string_member_scope).kind = ScopeKind::Type(string_type_sym);

        let string_length = declare_builtin_readonly_field(
            symbols,
            string_type_sym,
            string_member_scope,
            "length",
            types.i32(),
        );
        let opt_i32_ty = types.intern_named(option, vec![types.i32()]);
        let string_substring = declare_builtin_method(
            symbols,
            types,
            string_type_sym,
            string_member_scope,
            "substring",
            &[
                ("start", FnParamTy::required(types.i32())),
                (
                    "end",
                    FnParamTy {
                        ty: opt_i32_ty,
                        is_optional: true,
                        is_question_optional: true,
                        is_rest: false,
                        is_readonly: false,
                    },
                ),
            ],
            types.string(),
        );

        // ---------------------------------------------------------------------
        // 5. Span<T>, ReadonlySpan<T>, Array<T>, and ReadonlyArray<T>
        // ---------------------------------------------------------------------
        let span_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let span = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "Span",
                    SymbolKind::Struct {
                        type_params: Vec::new(),
                        member_scope: span_member_scope,
                        implements: Vec::new(),
                        constructor: None,
                        fields: Vec::new(),
                    },
                ),
            )
            .expect("Prelude `Span` must not collide");
        symbols.scope_mut(span_member_scope).kind = ScopeKind::Type(span);
        let (span_t, span_t_ty) = declare_builtin_type_param(symbols, types, span, "T", 0);
        let span_self_ty = types.intern_named(span, vec![span_t_ty]);
        symbols.get_mut(span).ty = Some(span_self_ty);
        if let SymbolKind::Struct { type_params, .. } = &mut symbols.get_mut(span).kind {
            type_params.push(span_t);
        }

        let readonly_span_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let readonly_span = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "ReadonlySpan",
                    SymbolKind::Struct {
                        type_params: Vec::new(),
                        member_scope: readonly_span_member_scope,
                        implements: Vec::new(),
                        constructor: None,
                        fields: Vec::new(),
                    },
                ),
            )
            .expect("Prelude `ReadonlySpan` must not collide");
        symbols.scope_mut(readonly_span_member_scope).kind = ScopeKind::Type(readonly_span);
        let (readonly_span_t, readonly_span_t_ty) =
            declare_builtin_type_param(symbols, types, readonly_span, "T", 0);
        let readonly_span_self_ty = types.intern_named(readonly_span, vec![readonly_span_t_ty]);
        symbols.get_mut(readonly_span).ty = Some(readonly_span_self_ty);
        if let SymbolKind::Struct { type_params, .. } = &mut symbols.get_mut(readonly_span).kind {
            type_params.push(readonly_span_t);
        }

        let array_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let array = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "Array",
                    SymbolKind::Class {
                        type_params: Vec::new(),
                        member_scope: array_member_scope,
                        base_class: Some(object_ty),
                        implements: Vec::new(),
                        constructor: None,
                    },
                ),
            )
            .expect("Prelude `Array` must not collide");
        symbols.scope_mut(array_member_scope).kind = ScopeKind::Type(array);

        let (array_t, array_t_ty) = declare_builtin_type_param(symbols, types, array, "T", 0);
        let array_self_ty = types.intern_named(array, vec![array_t_ty]);
        symbols.get_mut(array).ty = Some(array_self_ty);
        if let SymbolKind::Class { type_params, .. } = &mut symbols.get_mut(array).kind {
            type_params.push(array_t);
        }

        let opt_end_param = (
            "end",
            FnParamTy {
                ty: opt_i32_ty,
                is_optional: true,
                is_question_optional: true,
                is_rest: false,
                is_readonly: false,
            },
        );

        let array_length = declare_builtin_readonly_field(
            symbols,
            array,
            array_member_scope,
            "length",
            types.i32(),
        );
        let array_push = declare_builtin_method(
            symbols,
            types,
            array,
            array_member_scope,
            "push",
            &[("elem", FnParamTy::required(array_t_ty))],
            types.void(),
        );
        let opt_array_t_ty = types.intern_named(option, vec![array_t_ty]);
        let array_pop = declare_builtin_method(
            symbols,
            types,
            array,
            array_member_scope,
            "pop",
            &[],
            opt_array_t_ty,
        );
        let array_slice = declare_builtin_method(
            symbols,
            types,
            array,
            array_member_scope,
            "slice",
            &[
                ("start", FnParamTy::required(types.i32())),
                opt_end_param.clone(),
            ],
            array_self_ty,
        );
        let array_swap = declare_builtin_method(
            symbols,
            types,
            array,
            array_member_scope,
            "swap",
            &[
                ("i", FnParamTy::required(types.i32())),
                ("j", FnParamTy::required(types.i32())),
            ],
            types.void(),
        );
        let array_span_ret_ty = types.intern_named(span, vec![array_t_ty]);
        let array_as_span = declare_builtin_method(
            symbols,
            types,
            array,
            array_member_scope,
            "asSpan",
            &[],
            array_span_ret_ty,
        );
        let array_ro_span_ret_ty = types.intern_named(readonly_span, vec![array_t_ty]);
        let array_as_readonly_span = declare_builtin_method(
            symbols,
            types,
            array,
            array_member_scope,
            "asReadonlySpan",
            &[],
            array_ro_span_ret_ty,
        );
        let (array_map_u, array_map_u_ty) =
            declare_builtin_type_param(symbols, types, array, "U", 0);
        let array_map_cb_ty = types.intern_function(FunctionTy {
            type_param_count: 0,
            params: vec![FnParamTy::required(array_t_ty)],
            is_variadic: false,
            ret: array_map_u_ty,
            type_predicate: None,
        });
        let array_map_ret_ty = types.intern_named(array, vec![array_map_u_ty]);
        let array_map = declare_builtin_generic_method(
            symbols,
            types,
            array,
            array_member_scope,
            "map",
            vec![array_map_u],
            &[("fn", FnParamTy::required(array_map_cb_ty))],
            array_map_ret_ty,
            false,
        );

        let readonly_array_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let readonly_array = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "ReadonlyArray",
                    SymbolKind::Class {
                        type_params: Vec::new(),
                        member_scope: readonly_array_member_scope,
                        base_class: Some(object_ty),
                        implements: Vec::new(),
                        constructor: None,
                    },
                ),
            )
            .expect("Prelude `ReadonlyArray` must not collide");
        symbols.scope_mut(readonly_array_member_scope).kind = ScopeKind::Type(readonly_array);
        let (readonly_array_t, readonly_array_t_ty) =
            declare_builtin_type_param(symbols, types, readonly_array, "T", 0);
        let readonly_array_self_ty = types.intern_named(readonly_array, vec![readonly_array_t_ty]);
        symbols.get_mut(readonly_array).ty = Some(readonly_array_self_ty);
        if let SymbolKind::Class { type_params, .. } = &mut symbols.get_mut(readonly_array).kind {
            type_params.push(readonly_array_t);
        }

        let readonly_array_length = declare_builtin_readonly_field(
            symbols,
            readonly_array,
            readonly_array_member_scope,
            "length",
            types.i32(),
        );
        let ro_arr_slice_ret_ty = types.intern_named(array, vec![readonly_array_t_ty]);
        let readonly_array_slice = declare_builtin_method(
            symbols,
            types,
            readonly_array,
            readonly_array_member_scope,
            "slice",
            &[
                ("start", FnParamTy::required(types.i32())),
                opt_end_param.clone(),
            ],
            ro_arr_slice_ret_ty,
        );
        let ro_arr_span_ret_ty = types.intern_named(readonly_span, vec![readonly_array_t_ty]);
        let readonly_array_as_readonly_span = declare_builtin_method(
            symbols,
            types,
            readonly_array,
            readonly_array_member_scope,
            "asReadonlySpan",
            &[],
            ro_arr_span_ret_ty,
        );
        let (readonly_array_map_u, readonly_array_map_u_ty) =
            declare_builtin_type_param(symbols, types, readonly_array, "U", 0);
        let readonly_array_map_cb_ty = types.intern_function(FunctionTy {
            type_param_count: 0,
            params: vec![FnParamTy::required(readonly_array_t_ty)],
            is_variadic: false,
            ret: readonly_array_map_u_ty,
            type_predicate: None,
        });
        let readonly_array_map_ret_ty = types.intern_named(array, vec![readonly_array_map_u_ty]);
        let readonly_array_map = declare_builtin_generic_method(
            symbols,
            types,
            readonly_array,
            readonly_array_member_scope,
            "map",
            vec![readonly_array_map_u],
            &[("fn", FnParamTy::required(readonly_array_map_cb_ty))],
            readonly_array_map_ret_ty,
            false,
        );

        let span_length =
            declare_builtin_readonly_field(symbols, span, span_member_scope, "length", types.i32());
        if let SymbolKind::Struct { fields, .. } = &mut symbols.get_mut(span).kind {
            fields.push(span_length);
        }
        let span_slice_ret_ty = types.intern_named(array, vec![span_t_ty]);
        let span_slice = declare_builtin_method(
            symbols,
            types,
            span,
            span_member_scope,
            "slice",
            &[
                ("start", FnParamTy::required(types.i32())),
                opt_end_param.clone(),
            ],
            span_slice_ret_ty,
        );
        let span_slice_view = declare_builtin_method(
            symbols,
            types,
            span,
            span_member_scope,
            "sliceView",
            &[
                ("start", FnParamTy::required(types.i32())),
                opt_end_param.clone(),
            ],
            span_self_ty,
        );
        let span_ro_ret_ty = types.intern_named(readonly_span, vec![span_t_ty]);
        let span_as_readonly_span = declare_builtin_method(
            symbols,
            types,
            span,
            span_member_scope,
            "asReadonlySpan",
            &[],
            span_ro_ret_ty,
        );
        let span_swap = declare_builtin_method(
            symbols,
            types,
            span,
            span_member_scope,
            "swap",
            &[
                ("i", FnParamTy::required(types.i32())),
                ("j", FnParamTy::required(types.i32())),
            ],
            types.void(),
        );

        let readonly_span_length = declare_builtin_readonly_field(
            symbols,
            readonly_span,
            readonly_span_member_scope,
            "length",
            types.i32(),
        );
        if let SymbolKind::Struct { fields, .. } = &mut symbols.get_mut(readonly_span).kind {
            fields.push(readonly_span_length);
        }
        let ro_span_slice_ret_ty = types.intern_named(array, vec![readonly_span_t_ty]);
        let readonly_span_slice = declare_builtin_method(
            symbols,
            types,
            readonly_span,
            readonly_span_member_scope,
            "slice",
            &[
                ("start", FnParamTy::required(types.i32())),
                opt_end_param.clone(),
            ],
            ro_span_slice_ret_ty,
        );
        let readonly_span_slice_view = declare_builtin_method(
            symbols,
            types,
            readonly_span,
            readonly_span_member_scope,
            "sliceView",
            &[("start", FnParamTy::required(types.i32())), opt_end_param],
            readonly_span_self_ty,
        );

        // ---------------------------------------------------------------------
        // 6. Map<K, V> and ReadonlyMap<K, V>
        // ---------------------------------------------------------------------
        let map_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let map = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "Map",
                    SymbolKind::Class {
                        type_params: Vec::new(),
                        member_scope: map_member_scope,
                        base_class: Some(object_ty),
                        implements: Vec::new(),
                        constructor: None,
                    },
                ),
            )
            .expect("Prelude `Map` must not collide");
        symbols.scope_mut(map_member_scope).kind = ScopeKind::Type(map);

        let (map_k, map_k_ty) = declare_builtin_type_param(symbols, types, map, "K", 0);
        let (map_v, map_v_ty) = declare_builtin_type_param(symbols, types, map, "V", 1);
        let map_self_ty = types.intern_named(map, vec![map_k_ty, map_v_ty]);
        symbols.get_mut(map).ty = Some(map_self_ty);
        if let SymbolKind::Class { type_params, .. } = &mut symbols.get_mut(map).kind {
            type_params.push(map_k);
            type_params.push(map_v);
        }

        let map_size =
            declare_builtin_readonly_field(symbols, map, map_member_scope, "size", types.i32());
        let map_set = declare_builtin_method(
            symbols,
            types,
            map,
            map_member_scope,
            "set",
            &[
                ("key", FnParamTy::required(map_k_ty)),
                ("value", FnParamTy::required(map_v_ty)),
            ],
            types.void(),
        );
        let map_has = declare_builtin_method(
            symbols,
            types,
            map,
            map_member_scope,
            "has",
            &[("key", FnParamTy::required(map_k_ty))],
            types.bool(),
        );
        let array_k_ty = types.intern_named(array, vec![map_k_ty]);
        let map_keys = declare_builtin_method(
            symbols,
            types,
            map,
            map_member_scope,
            "keys",
            &[],
            array_k_ty,
        );
        let array_v_ty = types.intern_named(array, vec![map_v_ty]);
        let map_values = declare_builtin_method(
            symbols,
            types,
            map,
            map_member_scope,
            "values",
            &[],
            array_v_ty,
        );
        let map_clear = declare_builtin_method(
            symbols,
            types,
            map,
            map_member_scope,
            "clear",
            &[],
            types.void(),
        );
        let map_delete = declare_builtin_method(
            symbols,
            types,
            map,
            map_member_scope,
            "delete",
            &[("key", FnParamTy::required(map_k_ty))],
            types.bool(),
        );

        let readonly_map_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let readonly_map = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "ReadonlyMap",
                    SymbolKind::Class {
                        type_params: Vec::new(),
                        member_scope: readonly_map_member_scope,
                        base_class: Some(object_ty),
                        implements: Vec::new(),
                        constructor: None,
                    },
                ),
            )
            .expect("Prelude `ReadonlyMap` must not collide");
        symbols.scope_mut(readonly_map_member_scope).kind = ScopeKind::Type(readonly_map);
        let (readonly_map_k, readonly_map_k_ty) =
            declare_builtin_type_param(symbols, types, readonly_map, "K", 0);
        let (readonly_map_v, readonly_map_v_ty) =
            declare_builtin_type_param(symbols, types, readonly_map, "V", 1);
        let readonly_map_self_ty =
            types.intern_named(readonly_map, vec![readonly_map_k_ty, readonly_map_v_ty]);
        symbols.get_mut(readonly_map).ty = Some(readonly_map_self_ty);
        if let SymbolKind::Class { type_params, .. } = &mut symbols.get_mut(readonly_map).kind {
            type_params.push(readonly_map_k);
            type_params.push(readonly_map_v);
        }

        let readonly_map_size = declare_builtin_readonly_field(
            symbols,
            readonly_map,
            readonly_map_member_scope,
            "size",
            types.i32(),
        );
        let readonly_map_has = declare_builtin_method(
            symbols,
            types,
            readonly_map,
            readonly_map_member_scope,
            "has",
            &[("key", FnParamTy::required(readonly_map_k_ty))],
            types.bool(),
        );
        let ro_map_array_k_ty = types.intern_named(array, vec![readonly_map_k_ty]);
        let readonly_map_keys = declare_builtin_method(
            symbols,
            types,
            readonly_map,
            readonly_map_member_scope,
            "keys",
            &[],
            ro_map_array_k_ty,
        );
        let ro_map_array_v_ty = types.intern_named(array, vec![readonly_map_v_ty]);
        let readonly_map_values = declare_builtin_method(
            symbols,
            types,
            readonly_map,
            readonly_map_member_scope,
            "values",
            &[],
            ro_map_array_v_ty,
        );

        // ---------------------------------------------------------------------
        // 6.5. Disposable interface (`dispose(): void`)
        // ---------------------------------------------------------------------
        let disposable_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let disposable = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "Disposable",
                    SymbolKind::Interface {
                        type_params: Vec::new(),
                        member_scope: disposable_member_scope,
                        extends: Vec::new(),
                        index_signatures: Vec::new(),
                    },
                ),
            )
            .expect("Prelude `Disposable` must not collide");
        symbols.scope_mut(disposable_member_scope).kind = ScopeKind::Type(disposable);
        let disposable_ty = types.intern_named(disposable, Vec::new());
        symbols.get_mut(disposable).ty = Some(disposable_ty);
        let disposable_dispose = declare_builtin_method(
            symbols,
            types,
            disposable,
            disposable_member_scope,
            "dispose",
            &[],
            types.void(),
        );

        // ---------------------------------------------------------------------
        // 7. console global object (`console.write(value: Object): void`, `console.log(...args: Object[]): void`)
        // ---------------------------------------------------------------------
        let console_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let console_type = symbols.declare_unbound(builtin_symbol(
            "Console",
            SymbolKind::Class {
                type_params: Vec::new(),
                member_scope: console_member_scope,
                base_class: Some(object_ty),
                implements: Vec::new(),
                constructor: None,
            },
        ));
        symbols.scope_mut(console_member_scope).kind = ScopeKind::Type(console_type);
        let console_ty = types.intern_named(console_type, Vec::new());
        symbols.get_mut(console_type).ty = Some(console_ty);

        let console_write = declare_builtin_method(
            symbols,
            types,
            console_type,
            console_member_scope,
            "write",
            &[("value", FnParamTy::required(object_ty))],
            types.void(),
        );

        let object_array_ty = types.intern_named(array, vec![object_ty]);
        let console_log = declare_builtin_method(
            symbols,
            types,
            console_type,
            console_member_scope,
            "log",
            &[(
                "args",
                FnParamTy {
                    ty: object_array_ty,
                    is_optional: false,
                    is_question_optional: false,
                    is_rest: true,
                    is_readonly: false,
                },
            )],
            types.void(),
        );

        let console = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "console",
                    SymbolKind::Variable {
                        binding: BindingKind::Const,
                        is_global: true,
                    },
                )
                .with_ty(console_ty),
            )
            .expect("Prelude `console` must not collide");

        // ---------------------------------------------------------------------
        // 8. panic(message: string): never
        // ---------------------------------------------------------------------
        let panic_msg_param = symbols.declare_unbound(
            builtin_symbol(
                "message",
                SymbolKind::Variable {
                    binding: BindingKind::Param,
                    is_global: false,
                },
            )
            .with_ty(types.string()),
        );
        let panic_ty = types.intern_function(FunctionTy {
            type_param_count: 0,
            params: vec![FnParamTy::required(types.string())],
            is_variadic: false,
            ret: types.never(),
            type_predicate: None,
        });
        let panic = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "panic",
                    SymbolKind::Function {
                        is_async: false,
                        is_extern: false,
                        abi: None,
                        type_params: Vec::new(),
                        params: vec![panic_msg_param],
                        body_scope: None,
                    },
                )
                .with_ty(panic_ty),
            )
            .expect("Prelude `panic` must not collide");

        // ---------------------------------------------------------------------
        // 9. Promise<T> and Channel<T> (async / concurrency primitives)
        // ---------------------------------------------------------------------
        let promise_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let promise = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "Promise",
                    SymbolKind::Class {
                        type_params: Vec::new(),
                        member_scope: promise_member_scope,
                        base_class: Some(object_ty),
                        implements: Vec::new(),
                        constructor: None,
                    },
                ),
            )
            .expect("Prelude `Promise` must not collide");
        symbols.scope_mut(promise_member_scope).kind = ScopeKind::Type(promise);
        let (promise_t, promise_t_ty) = declare_builtin_type_param(symbols, types, promise, "T", 0);
        let promise_self_ty = types.intern_named(promise, vec![promise_t_ty]);
        symbols.get_mut(promise).ty = Some(promise_self_ty);
        if let SymbolKind::Class { type_params, .. } = &mut symbols.get_mut(promise).kind {
            type_params.push(promise_t);
        }

        let channel_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let channel = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "Channel",
                    SymbolKind::Class {
                        type_params: Vec::new(),
                        member_scope: channel_member_scope,
                        base_class: Some(object_ty),
                        implements: Vec::new(),
                        constructor: None,
                    },
                ),
            )
            .expect("Prelude `Channel` must not collide");
        symbols.scope_mut(channel_member_scope).kind = ScopeKind::Type(channel);
        let (channel_t, channel_t_ty) = declare_builtin_type_param(symbols, types, channel, "T", 0);
        let channel_self_ty = types.intern_named(channel, vec![channel_t_ty]);
        symbols.get_mut(channel).ty = Some(channel_self_ty);

        let channel_ctor_sig = types.intern_function(FunctionTy {
            type_param_count: 0,
            params: Vec::new(),
            is_variadic: false,
            ret: types.void(),
            type_predicate: None,
        });
        let channel_ctor = symbols.declare_unbound(
            builtin_symbol(
                "constructor",
                SymbolKind::Constructor {
                    owner: channel,
                    params: Vec::new(),
                    body_scope: None,
                },
            )
            .with_ty(channel_ctor_sig),
        );
        if let SymbolKind::Class {
            type_params,
            constructor,
            ..
        } = &mut symbols.get_mut(channel).kind
        {
            type_params.push(channel_t);
            *constructor = Some(channel_ctor);
        }

        let channel_send = declare_builtin_method(
            symbols,
            types,
            channel,
            channel_member_scope,
            "send",
            &[("value", FnParamTy::required(channel_t_ty))],
            types.void(),
        );
        let channel_recv_ret_ty = types.intern_named(promise, vec![channel_t_ty]);
        let channel_recv = declare_builtin_async_method(
            symbols,
            types,
            channel,
            channel_member_scope,
            "recv",
            &[],
            channel_recv_ret_ty,
        );

        // ---------------------------------------------------------------------
        // 10. CString, VaList, string.toCString(), and static string.fromCString()
        // ---------------------------------------------------------------------
        let const_u8_ptr_ty = types.intern_pointer(types.u8(), true);

        let cstring_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let cstring = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "CString",
                    SymbolKind::Struct {
                        type_params: Vec::new(),
                        member_scope: cstring_member_scope,
                        implements: Vec::new(),
                        constructor: None,
                        fields: Vec::new(),
                    },
                ),
            )
            .expect("Prelude `CString` must not collide");
        symbols.scope_mut(cstring_member_scope).kind = ScopeKind::Type(cstring);
        let cstring_ty = types.intern_named(cstring, Vec::new());
        symbols.get_mut(cstring).ty = Some(cstring_ty);
        let cstring_length = declare_builtin_readonly_field(
            symbols,
            cstring,
            cstring_member_scope,
            "length",
            types.usize(),
        );
        let cstring_as_ptr = declare_builtin_method(
            symbols,
            types,
            cstring,
            cstring_member_scope,
            "asPtr",
            &[],
            const_u8_ptr_ty,
        );

        let va_list_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let va_list = symbols
            .declare(
                prelude_scope,
                builtin_symbol(
                    "VaList",
                    SymbolKind::Struct {
                        type_params: Vec::new(),
                        member_scope: va_list_member_scope,
                        implements: Vec::new(),
                        constructor: None,
                        fields: Vec::new(),
                    },
                ),
            )
            .expect("Prelude `VaList` must not collide");
        symbols.scope_mut(va_list_member_scope).kind = ScopeKind::Type(va_list);
        let va_list_ty = types.intern_named(va_list, Vec::new());
        symbols.get_mut(va_list).ty = Some(va_list_ty);
        let (va_list_next_t, va_list_next_t_ty) =
            declare_builtin_type_param(symbols, types, va_list, "T", 0);
        let va_list_next = declare_builtin_generic_method(
            symbols,
            types,
            va_list,
            va_list_member_scope,
            "next",
            vec![va_list_next_t],
            &[],
            va_list_next_t_ty,
            false,
        );

        let string_to_cstring = declare_builtin_method(
            symbols,
            types,
            string_type_sym,
            string_member_scope,
            "toCString",
            &[],
            cstring_ty,
        );
        let string_from_cstring = declare_builtin_static_method(
            symbols,
            types,
            string_type_sym,
            string_member_scope,
            "fromCString",
            &[("ptr", FnParamTy::required(const_u8_ptr_ty))],
            types.string(),
        );

        Self {
            object,
            object_ty,
            object_alias,
            object_to_string,
            object_equals,
            object_get_hash_code,
            option,
            option_t,
            option_none,
            option_some,
            option_is_some,
            option_is_none,
            option_unwrap,
            option_unwrap_or,
            result,
            result_t,
            result_e,
            result_ok,
            result_err,
            result_is_ok,
            result_is_err,
            result_unwrap,
            result_unwrap_or,
            string_type_sym,
            string_member_scope,
            string_length,
            string_substring,
            array,
            array_t,
            array_length,
            array_push,
            array_pop,
            array_slice,
            array_swap,
            array_as_span,
            array_as_readonly_span,
            array_map,
            array_map_u,
            readonly_array,
            readonly_array_t,
            readonly_array_length,
            readonly_array_slice,
            readonly_array_as_readonly_span,
            readonly_array_map,
            readonly_array_map_u,
            span,
            span_t,
            span_length,
            span_slice,
            span_slice_view,
            span_as_readonly_span,
            span_swap,
            readonly_span,
            readonly_span_t,
            readonly_span_length,
            readonly_span_slice,
            readonly_span_slice_view,
            map,
            map_k,
            map_v,
            map_size,
            map_set,
            map_has,
            map_keys,
            map_values,
            map_clear,
            map_delete,
            readonly_map,
            readonly_map_k,
            readonly_map_v,
            readonly_map_size,
            readonly_map_has,
            readonly_map_keys,
            readonly_map_values,
            disposable,
            disposable_dispose,
            promise,
            promise_t,
            channel,
            channel_t,
            channel_ctor,
            channel_send,
            channel_recv,
            console,
            console_type,
            console_write,
            console_log,
            panic,
            cstring,
            cstring_ty,
            cstring_length,
            cstring_as_ptr,
            va_list,
            va_list_ty,
            va_list_next,
            va_list_next_t,
            string_to_cstring,
            string_from_cstring,
            ffi_module: ModuleId::DUMMY,
            ffi_type: SymbolId::DUMMY,
            ffi_object: SymbolId::DUMMY,
            ffi_into_raw: SymbolId::DUMMY,
            ffi_borrow_raw: SymbolId::DUMMY,
            ffi_from_raw: SymbolId::DUMMY,
            c_char: SymbolId::DUMMY,
            c_int: SymbolId::DUMMY,
            c_long: SymbolId::DUMMY,
            c_ulong: SymbolId::DUMMY,
            core_module: ModuleId::DUMMY,
        }
    }

    /// Populates the built-in `"incolith_core"` virtual module with every Prelude binding.
    ///
    /// Entries are sorted by name and reuse the exact same [`SymbolId`]s as the Prelude scope so
    /// explicit imports from `"incolith_core"` share type identity with implicit Prelude symbols.
    pub(crate) fn register_core_virtual_module(
        &mut self,
        symbols: &mut SymbolTable,
        core_mod_id: ModuleId,
        core_export_scope: ScopeId,
    ) -> Vec<(String, SymbolId)> {
        let prelude_scope = symbols.prelude_scope();
        let mut exports: Vec<(String, SymbolId)> = symbols
            .scope(prelude_scope)
            .bindings()
            .iter()
            .map(|(name, &sym)| (name.clone(), sym))
            .collect();
        exports.sort_by(|a, b| a.0.cmp(&b.0));
        for (name, sym) in &exports {
            let _ = symbols.bind_existing(core_export_scope, name.clone(), *sym);
        }
        self.core_module = core_mod_id;
        exports
    }

    /// Populates the built-in `"incolith:ffi"` virtual module (`FFI` and `c_*` aliases).
    pub(crate) fn register_ffi_virtual_module(
        &mut self,
        symbols: &mut SymbolTable,
        types: &mut TypeInterner,
        ffi_mod_id: ModuleId,
        ffi_export_scope: ScopeId,
        options: crate::SemaOptions,
    ) -> Vec<(&'static str, SymbolId)> {
        let prelude_scope = symbols.prelude_scope();
        let ffi_member_scope =
            symbols.create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(prelude_scope));
        let ffi_type = symbols.declare_unbound(
            Symbol::new(
                "FFI",
                SymbolKind::Class {
                    type_params: Vec::new(),
                    member_scope: ffi_member_scope,
                    base_class: Some(self.object_ty),
                    implements: Vec::new(),
                    constructor: None,
                },
                ffi_mod_id,
                FileId::DUMMY,
                Span::DUMMY,
                Visibility::Public,
            )
            .with_builtin(true),
        );
        symbols.scope_mut(ffi_member_scope).kind = ScopeKind::Type(ffi_type);
        let ffi_ty = types.intern_named(ffi_type, Vec::new());
        symbols.get_mut(ffi_type).ty = Some(ffi_ty);

        let rawptr_ty = types.rawptr();
        let (into_t, into_t_ty) = declare_builtin_type_param(symbols, types, ffi_type, "T", 0);
        let ffi_into_raw = declare_builtin_generic_method(
            symbols,
            types,
            ffi_type,
            ffi_member_scope,
            "intoRaw",
            vec![into_t],
            &[("obj", FnParamTy::required(into_t_ty))],
            rawptr_ty,
            false,
        );
        let (borrow_t, borrow_t_ty) = declare_builtin_type_param(symbols, types, ffi_type, "T", 0);
        let ffi_borrow_raw = declare_builtin_generic_method(
            symbols,
            types,
            ffi_type,
            ffi_member_scope,
            "borrowRaw",
            vec![borrow_t],
            &[("ptr", FnParamTy::required(rawptr_ty))],
            borrow_t_ty,
            false,
        );
        let (from_t, from_t_ty) = declare_builtin_type_param(symbols, types, ffi_type, "T", 0);
        let ffi_from_raw = declare_builtin_generic_method(
            symbols,
            types,
            ffi_type,
            ffi_member_scope,
            "fromRaw",
            vec![from_t],
            &[("ptr", FnParamTy::required(rawptr_ty))],
            from_t_ty,
            false,
        );

        let ffi_object = symbols.declare_unbound(
            Symbol::new(
                "FFI",
                SymbolKind::Variable {
                    binding: BindingKind::Const,
                    is_global: true,
                },
                ffi_mod_id,
                FileId::DUMMY,
                Span::DUMMY,
                Visibility::Public,
            )
            .with_exported(true)
            .with_builtin(true)
            .with_ty(ffi_ty),
        );

        let c_char_prim = if options.c_char_signed {
            PrimitiveTy::I8
        } else {
            PrimitiveTy::U8
        };
        let c_char_ty = types.primitive(c_char_prim);
        let c_int_ty = types.primitive(PrimitiveTy::I32);
        let c_long_ty = types.primitive(options.target_abi.c_long_primitive());
        let c_ulong_ty = types.primitive(options.target_abi.c_ulong_primitive());

        let c_char = declare_ffi_alias(symbols, ffi_mod_id, "c_char", c_char_ty);
        let c_int = declare_ffi_alias(symbols, ffi_mod_id, "c_int", c_int_ty);
        let c_long = declare_ffi_alias(symbols, ffi_mod_id, "c_long", c_long_ty);
        let c_ulong = declare_ffi_alias(symbols, ffi_mod_id, "c_ulong", c_ulong_ty);

        let exports = vec![
            ("FFI", ffi_object),
            ("c_char", c_char),
            ("c_int", c_int),
            ("c_long", c_long),
            ("c_ulong", c_ulong),
        ];
        for &(name, sym) in &exports {
            let _ = symbols.bind_existing(ffi_export_scope, name, sym);
        }

        self.ffi_module = ffi_mod_id;
        self.ffi_type = ffi_type;
        self.ffi_object = ffi_object;
        self.ffi_into_raw = ffi_into_raw;
        self.ffi_borrow_raw = ffi_borrow_raw;
        self.ffi_from_raw = ffi_from_raw;
        self.c_char = c_char;
        self.c_int = c_int;
        self.c_long = c_long;
        self.c_ulong = c_ulong;

        exports
    }

    /// Constructs the normalized [`TyId`] for `Option<inner>` (canonical form of `T?`).
    #[inline]
    pub fn option_ty(&self, types: &mut TypeInterner, inner: TyId) -> TyId {
        types.intern_named(self.option, vec![inner])
    }

    /// Constructs the normalized [`TyId`] for `Array<elem>` (canonical form of `T[]`).
    #[inline]
    pub fn array_ty(&self, types: &mut TypeInterner, elem: TyId) -> TyId {
        types.intern_named(self.array, vec![elem])
    }

    /// Constructs the normalized [`TyId`] for `ReadonlyArray<elem>` (canonical form of `readonly T[]`).
    #[inline]
    pub fn readonly_array_ty(&self, types: &mut TypeInterner, elem: TyId) -> TyId {
        types.intern_named(self.readonly_array, vec![elem])
    }

    /// Constructs the normalized [`TyId`] for `Span<elem>`.
    #[inline]
    pub fn span_ty(&self, types: &mut TypeInterner, elem: TyId) -> TyId {
        types.intern_named(self.span, vec![elem])
    }

    /// Constructs the normalized [`TyId`] for `ReadonlySpan<elem>`.
    #[inline]
    pub fn readonly_span_ty(&self, types: &mut TypeInterner, elem: TyId) -> TyId {
        types.intern_named(self.readonly_span, vec![elem])
    }

    /// Constructs the normalized [`TyId`] for `Map<key, value>`.
    #[inline]
    pub fn map_ty(&self, types: &mut TypeInterner, key: TyId, value: TyId) -> TyId {
        types.intern_named(self.map, vec![key, value])
    }

    /// Constructs the normalized [`TyId`] for `Result<ok, err>`.
    #[inline]
    pub fn result_ty(&self, types: &mut TypeInterner, ok: TyId, err: TyId) -> TyId {
        types.intern_named(self.result, vec![ok, err])
    }

    /// Constructs the normalized [`TyId`] for `ReadonlyMap<key, value>`.
    #[inline]
    pub fn readonly_map_ty(&self, types: &mut TypeInterner, key: TyId, value: TyId) -> TyId {
        types.intern_named(self.readonly_map, vec![key, value])
    }

    /// Constructs the normalized [`TyId`] for `Promise<inner>`.
    #[inline]
    pub fn promise_ty(&self, types: &mut TypeInterner, inner: TyId) -> TyId {
        types.intern_named(self.promise, vec![inner])
    }

    /// Constructs the normalized [`TyId`] for `Channel<elem>`.
    #[inline]
    pub fn channel_ty(&self, types: &mut TypeInterner, elem: TyId) -> TyId {
        types.intern_named(self.channel, vec![elem])
    }

    /// Returns the inner `T` if `ty` is `Promise<T>`.
    pub fn as_promise(&self, types: &TypeInterner, ty: TyId) -> Option<TyId> {
        match types.get(ty) {
            Ty::Named { symbol, type_args } if *symbol == self.promise && type_args.len() == 1 => {
                Some(type_args[0])
            }
            _ => None,
        }
    }

    /// Returns the element type `T` if `ty` is `Channel<T>`.
    pub fn as_channel(&self, types: &TypeInterner, ty: TyId) -> Option<TyId> {
        match types.get(ty) {
            Ty::Named { symbol, type_args } if *symbol == self.channel && type_args.len() == 1 => {
                Some(type_args[0])
            }
            _ => None,
        }
    }

    /// Returns the inner `T` if `ty` is `Option<T>`.
    pub fn as_option(&self, types: &TypeInterner, ty: TyId) -> Option<TyId> {
        match types.get(ty) {
            Ty::Named { symbol, type_args } if *symbol == self.option && type_args.len() == 1 => {
                Some(type_args[0])
            }
            _ => None,
        }
    }

    /// Returns `(T, E)` if `ty` is `Result<T, E>`.
    pub fn as_result(&self, types: &TypeInterner, ty: TyId) -> Option<(TyId, TyId)> {
        match types.get(ty) {
            Ty::Named { symbol, type_args } if *symbol == self.result && type_args.len() == 2 => {
                Some((type_args[0], type_args[1]))
            }
            _ => None,
        }
    }

    /// Returns the element type `T` if `ty` is `Array<T>`.
    pub fn as_array(&self, types: &TypeInterner, ty: TyId) -> Option<TyId> {
        match types.get(ty) {
            Ty::Named { symbol, type_args } if *symbol == self.array && type_args.len() == 1 => {
                Some(type_args[0])
            }
            _ => None,
        }
    }

    /// Returns the element type `T` if `ty` is `ReadonlyArray<T>` (`readonly T[]`).
    pub fn as_readonly_array(&self, types: &TypeInterner, ty: TyId) -> Option<TyId> {
        match types.get(ty) {
            Ty::Named { symbol, type_args }
                if *symbol == self.readonly_array && type_args.len() == 1 =>
            {
                Some(type_args[0])
            }
            _ => None,
        }
    }

    /// Returns the element type `T` if `ty` is `Span<T>`.
    pub fn as_span(&self, types: &TypeInterner, ty: TyId) -> Option<TyId> {
        match types.get(ty) {
            Ty::Named { symbol, type_args } if *symbol == self.span && type_args.len() == 1 => {
                Some(type_args[0])
            }
            _ => None,
        }
    }

    /// Returns the element type `T` if `ty` is `ReadonlySpan<T>`.
    pub fn as_readonly_span(&self, types: &TypeInterner, ty: TyId) -> Option<TyId> {
        match types.get(ty) {
            Ty::Named { symbol, type_args }
                if *symbol == self.readonly_span && type_args.len() == 1 =>
            {
                Some(type_args[0])
            }
            _ => None,
        }
    }

    /// Returns `(K, V)` if `ty` is `Map<K, V>`.
    pub fn as_map(&self, types: &TypeInterner, ty: TyId) -> Option<(TyId, TyId)> {
        match types.get(ty) {
            Ty::Named { symbol, type_args } if *symbol == self.map && type_args.len() == 2 => {
                Some((type_args[0], type_args[1]))
            }
            _ => None,
        }
    }

    /// Returns `(K, V)` if `ty` is `ReadonlyMap<K, V>`.
    pub fn as_readonly_map(&self, types: &TypeInterner, ty: TyId) -> Option<(TyId, TyId)> {
        match types.get(ty) {
            Ty::Named { symbol, type_args }
                if *symbol == self.readonly_map && type_args.len() == 2 =>
            {
                Some((type_args[0], type_args[1]))
            }
            _ => None,
        }
    }

    /// Returns `true` if `ty` is a second-class borrow type (`&T`, `&const T`, `Span<T>`, or `ReadonlySpan<T>`).
    #[inline]
    pub fn is_second_class_borrow(&self, types: &TypeInterner, ty: TyId) -> bool {
        if ty.is_dummy() {
            return false;
        }
        matches!(types.get(ty), Ty::Reference { .. })
            || self.as_span(types, ty).is_some()
            || self.as_readonly_span(types, ty).is_some()
    }

    /// Returns `true` if `ty` is or embeds a second-class borrow type inside composite value/container slots.
    pub fn contains_second_class_borrow(&self, types: &TypeInterner, ty: TyId) -> bool {
        let mut visited = std::collections::HashSet::new();
        self.contains_second_class_borrow_inner(types, ty, &mut visited)
    }

    /// Recursively checks `ty` for embedded second-class borrow types with cycle guarding.
    fn contains_second_class_borrow_inner(
        &self,
        types: &TypeInterner,
        ty: TyId,
        visited: &mut std::collections::HashSet<TyId>,
    ) -> bool {
        if ty.is_dummy() || !visited.insert(ty) {
            return false;
        }
        if self.is_second_class_borrow(types, ty) {
            return true;
        }
        match types.get(ty) {
            Ty::Pointer { elem, .. } | Ty::FixedArray { elem, .. } => {
                self.contains_second_class_borrow_inner(types, *elem, visited)
            }
            Ty::Tuple(elems) => elems
                .iter()
                .any(|&e| self.contains_second_class_borrow_inner(types, e, visited)),
            Ty::AnonymousStruct { fields, .. } => fields
                .iter()
                .any(|f| self.contains_second_class_borrow_inner(types, f.ty, visited)),
            Ty::Named { type_args, .. } => type_args
                .iter()
                .any(|&a| self.contains_second_class_borrow_inner(types, a, visited)),
            Ty::Primitive(_)
            | Ty::Reference { .. }
            | Ty::Function(_)
            | Ty::TypeParam { .. }
            | Ty::SelfType
            | Ty::IntLiteral(_)
            | Ty::TypeVar(_)
            | Ty::Error => false,
        }
    }

    /// Returns `true` if `ty` is the root `Object` type.
    #[inline]
    pub fn is_object(&self, ty: TyId) -> bool {
        ty == self.object_ty
    }

    /// Looks up a built-in member on a primitive type (including `string` and `Object` methods).
    pub fn lookup_primitive_member(
        &self,
        symbols: &SymbolTable,
        prim: PrimitiveTy,
        name: &str,
    ) -> Option<SymbolId> {
        if matches!(
            prim,
            PrimitiveTy::Void | PrimitiveTy::Never | PrimitiveTy::Rawptr
        ) {
            return None;
        }
        if prim == PrimitiveTy::String {
            if let Some(member) = symbols.lookup_local(self.string_member_scope, name) {
                return Some(member);
            }
        }
        symbols.lookup_member(self.object, name)
    }
}

fn builtin_symbol(name: &str, kind: SymbolKind) -> Symbol {
    Symbol::new(
        name,
        kind,
        ModuleId::PRELUDE,
        FileId::DUMMY,
        Span::DUMMY,
        Visibility::Public,
    )
    .with_builtin(true)
}

fn declare_builtin_type_param(
    symbols: &mut SymbolTable,
    types: &mut TypeInterner,
    owner: SymbolId,
    name: &str,
    index: u32,
) -> (SymbolId, TyId) {
    let sym = symbols.declare_unbound(builtin_symbol(
        name,
        SymbolKind::TypeParam {
            owner,
            index,
            constraint: None,
            default: None,
        },
    ));
    let ty = types.intern_type_param(sym, index);
    symbols.get_mut(sym).ty = Some(ty);
    (sym, ty)
}

fn declare_builtin_readonly_field(
    symbols: &mut SymbolTable,
    owner: SymbolId,
    member_scope: ScopeId,
    name: &str,
    ty: TyId,
) -> SymbolId {
    symbols
        .declare(
            member_scope,
            builtin_symbol(
                name,
                SymbolKind::Field {
                    owner,
                    is_static: false,
                    is_readonly: true,
                    is_optional: false,
                    is_private_ident: false,
                },
            )
            .with_ty(ty),
        )
        .expect("Prelude built-in field must not collide")
}

/// Declares a non-generic built-in method on `owner` inside `member_scope`.
fn declare_builtin_method(
    symbols: &mut SymbolTable,
    types: &mut TypeInterner,
    owner: SymbolId,
    member_scope: ScopeId,
    name: &str,
    params: &[(&str, FnParamTy)],
    ret: TyId,
) -> SymbolId {
    declare_builtin_generic_method(
        symbols,
        types,
        owner,
        member_scope,
        name,
        Vec::new(),
        params,
        ret,
        false,
    )
}

/// Declares a non-generic built-in `async` method on `owner` inside `member_scope`.
fn declare_builtin_async_method(
    symbols: &mut SymbolTable,
    types: &mut TypeInterner,
    owner: SymbolId,
    member_scope: ScopeId,
    name: &str,
    params: &[(&str, FnParamTy)],
    ret: TyId,
) -> SymbolId {
    declare_builtin_generic_method(
        symbols,
        types,
        owner,
        member_scope,
        name,
        Vec::new(),
        params,
        ret,
        true,
    )
}

/// Declares a built-in static method on `owner` inside `member_scope`.
fn declare_builtin_static_method(
    symbols: &mut SymbolTable,
    types: &mut TypeInterner,
    owner: SymbolId,
    member_scope: ScopeId,
    name: &str,
    params: &[(&str, FnParamTy)],
    ret: TyId,
) -> SymbolId {
    let id = declare_builtin_generic_method(
        symbols,
        types,
        owner,
        member_scope,
        name,
        Vec::new(),
        params,
        ret,
        false,
    );
    if let SymbolKind::Method { is_static, .. } = &mut symbols.get_mut(id).kind {
        *is_static = true;
    }
    id
}

/// Declares a platform-dependent C compatibility `type` alias inside `"incolith:ffi"`.
fn declare_ffi_alias(
    symbols: &mut SymbolTable,
    ffi_mod_id: ModuleId,
    name: &str,
    target_ty: TyId,
) -> SymbolId {
    symbols.declare_unbound(
        Symbol::new(
            name,
            SymbolKind::TypeAlias {
                type_params: Vec::new(),
                target: Some(target_ty),
            },
            ffi_mod_id,
            FileId::DUMMY,
            Span::DUMMY,
            Visibility::Public,
        )
        .with_exported(true)
        .with_builtin(true)
        .with_ty(target_ty),
    )
}

/// Declares a built-in (optionally generic) method on `owner` inside `member_scope`.
#[allow(clippy::too_many_arguments)]
fn declare_builtin_generic_method(
    symbols: &mut SymbolTable,
    types: &mut TypeInterner,
    owner: SymbolId,
    member_scope: ScopeId,
    name: &str,
    type_params: Vec<SymbolId>,
    params: &[(&str, FnParamTy)],
    ret: TyId,
    is_async: bool,
) -> SymbolId {
    let mut param_syms = Vec::with_capacity(params.len());
    let mut fn_params = Vec::with_capacity(params.len());

    for &(param_name, ref param_ty) in params {
        let binding = if param_ty.is_rest {
            BindingKind::RestParam
        } else {
            BindingKind::Param
        };
        let param_sym = symbols.declare_unbound(
            builtin_symbol(
                param_name,
                SymbolKind::Variable {
                    binding,
                    is_global: false,
                },
            )
            .with_ty(param_ty.ty),
        );
        param_syms.push(param_sym);
        fn_params.push(param_ty.clone());
    }

    let sig = types.intern_function(FunctionTy {
        type_param_count: type_params.len(),
        params: fn_params,
        is_variadic: false,
        ret,
        type_predicate: None,
    });

    symbols
        .declare(
            member_scope,
            builtin_symbol(
                name,
                SymbolKind::Method {
                    owner,
                    is_static: false,
                    is_async,
                    is_private_ident: false,
                    type_params,
                    params: param_syms,
                    body_scope: None,
                },
            )
            .with_ty(sig),
        )
        .expect("Prelude built-in method must not collide")
}
