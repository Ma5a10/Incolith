// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Minimal built-in Prelude registration (`Object`, `Option<T>`, `Result<T, E>`,
//! `string`, `Array<T>`, `Map<K, V>`, `console`, `panic`).

use kyanos_ast::Span;
use kyanos_diag::FileId;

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

    pub result: SymbolId,
    pub result_t: SymbolId,
    pub result_e: SymbolId,
    pub result_ok: SymbolId,
    pub result_err: SymbolId,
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

    pub map: SymbolId,
    pub map_k: SymbolId,
    pub map_v: SymbolId,
    pub map_size: SymbolId,
    pub map_keys: SymbolId,
    pub map_clear: SymbolId,
    pub map_delete: SymbolId,

    pub console: SymbolId,
    pub console_type: SymbolId,
    pub console_log: SymbolId,

    pub panic: SymbolId,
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
        // 5. Array<T> (length: int, push, pop, slice)
        // ---------------------------------------------------------------------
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
            array_self_ty,
        );

        // ---------------------------------------------------------------------
        // 6. Map<K, V> (size: int, keys, clear, delete)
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

        // ---------------------------------------------------------------------
        // 7. console global object (`console.log(...args: Object[]): void`)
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
            result,
            result_t,
            result_e,
            result_ok,
            result_err,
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
            map,
            map_k,
            map_v,
            map_size,
            map_keys,
            map_clear,
            map_delete,
            console,
            console_type,
            console_log,
            panic,
        }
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

    /// Constructs the normalized [`TyId`] for `Map<key, value>`.
    #[inline]
    pub fn map_ty(&self, types: &mut TypeInterner, key: TyId, value: TyId) -> TyId {
        types.intern_named(self.map, vec![key, value])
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

    /// Returns the element type `T` if `ty` is `Array<T>`.
    pub fn as_array(&self, types: &TypeInterner, ty: TyId) -> Option<TyId> {
        match types.get(ty) {
            Ty::Named { symbol, type_args } if *symbol == self.array && type_args.len() == 1 => {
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

fn declare_builtin_method(
    symbols: &mut SymbolTable,
    types: &mut TypeInterner,
    owner: SymbolId,
    member_scope: ScopeId,
    name: &str,
    params: &[(&str, FnParamTy)],
    ret: TyId,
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
        type_param_count: 0,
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
                    is_async: false,
                    is_private_ident: false,
                    type_params: Vec::new(),
                    params: param_syms,
                    body_scope: None,
                },
            )
            .with_ty(sig),
        )
        .expect("Prelude built-in method must not collide")
}
