// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Minimal subtyping, explicit `as` cast validation, and member lookup for `kyanos_sema`.

use std::collections::{HashMap, HashSet};

use crate::prelude::PreludeSymbols;
use crate::resolve::substitute_type;
use crate::symbol::{SymbolId, SymbolKind, SymbolTable};
use crate::types::{PrimitiveTy, Ty, TyId, TypeInterner};

/// Result of checking whether an explicit `expr as TargetTy` cast is permitted.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CastCheck {
    /// Cast is valid under Kyanos explicit conversion rules.
    Allowed,
    /// Direct `class as rawptr` cast is forbidden to protect ORC lifetimes.
    ForbiddenClassToRawptr,
    /// Cast is invalid between the given source and target types.
    Disallowed,
}

/// Resolved member metadata returned by instance or static member lookup.
#[derive(Debug, Clone)]
pub struct ResolvedMember {
    pub symbol: SymbolId,
    pub ty: TyId,
    pub owner: SymbolId,
    pub is_static: bool,
    pub owner_type_args: Vec<TyId>,
}

/// Returns `true` if a value of type `from` can be assigned to a slot expecting `to`.
pub fn is_assignable(
    types: &TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    from: TyId,
    to: TyId,
) -> bool {
    if from == to || types.is_error(from) || types.is_error(to) || from == types.never() {
        return true;
    }

    if to == prelude.object_ty {
        return !matches!(
            types.get(from),
            Ty::Primitive(PrimitiveTy::Void) | Ty::Reference { .. }
        );
    }

    match (types.get(from), types.get(to)) {
        (
            Ty::Named {
                symbol: sub_sym,
                type_args: sub_args,
            },
            Ty::Named {
                symbol: base_sym,
                type_args: base_args,
            },
        ) => is_class_subtype_ty(types, symbols, *sub_sym, sub_args, *base_sym, base_args),
        (
            Ty::Pointer {
                is_const: false,
                elem: e1,
            },
            Ty::Pointer {
                is_const: true,
                elem: e2,
            },
        ) => e1 == e2,
        (
            Ty::Reference {
                is_const: false,
                elem: e1,
            },
            Ty::Reference {
                is_const: true,
                elem: e2,
            },
        ) => e1 == e2,
        _ => false,
    }
}

/// Returns `true` if class `sub` is `base` or inherits from `base`.
pub fn is_subclass(
    types: &TypeInterner,
    symbols: &SymbolTable,
    _prelude: &PreludeSymbols,
    sub: SymbolId,
    base: SymbolId,
) -> bool {
    if sub == base {
        return true;
    }
    let mut visited = HashSet::new();
    let mut current = Some(sub);
    while let Some(sym_id) = current {
        if !visited.insert(sym_id) {
            break;
        }
        if sym_id == base {
            return true;
        }
        current = match &symbols.get(sym_id).kind {
            SymbolKind::Class {
                base_class: Some(base_ty),
                ..
            } => match types.get(*base_ty) {
                Ty::Named { symbol, .. } => Some(*symbol),
                _ => None,
            },
            _ => None,
        };
    }
    false
}

/// Returns `true` if `a` and `b` are classes (including `Object`) in the same inheritance chain.
pub fn is_class_hierarchy_related(
    types: &TypeInterner,
    symbols: &SymbolTable,
    _prelude: &PreludeSymbols,
    a: TyId,
    b: TyId,
) -> bool {
    if a == b {
        return is_class_ty(symbols, types, a);
    }
    let anc_a = collect_class_ancestors_readonly(types, symbols, a);
    if anc_a.contains(&b) {
        return true;
    }
    let anc_b = collect_class_ancestors_readonly(types, symbols, b);
    anc_b.contains(&a)
}

/// Finds the nearest common user-defined base class of `a` and `b`, excluding `Object`.
pub fn common_class_base(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    a: TyId,
    b: TyId,
) -> Option<TyId> {
    if a == b {
        return Some(a);
    }
    let (
        Ty::Named {
            symbol: sym_a,
            type_args: args_a,
        },
        Ty::Named {
            symbol: sym_b,
            type_args: args_b,
        },
    ) = (types.get(a).clone(), types.get(b).clone())
    else {
        return None;
    };
    if !matches!(symbols.get(sym_a).kind, SymbolKind::Class { .. })
        || !matches!(symbols.get(sym_b).kind, SymbolKind::Class { .. })
    {
        return None;
    }
    let anc_a = collect_class_ancestors_mut(types, symbols, sym_a, &args_a);
    let anc_b = collect_class_ancestors_mut(types, symbols, sym_b, &args_b);
    for (cand_sym, cand_args) in anc_a {
        if cand_sym != prelude.object
            && anc_b
                .iter()
                .any(|(s, args)| *s == cand_sym && args == &cand_args)
        {
            return Some(types.intern_named(cand_sym, cand_args));
        }
    }
    None
}

/// Evaluates whether an explicit `from as to` type cast is permitted.
pub fn check_cast(
    types: &TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    from: TyId,
    to: TyId,
) -> CastCheck {
    if from == to || types.is_error(from) || types.is_error(to) || from == types.never() {
        return CastCheck::Allowed;
    }

    if is_class_ty(symbols, types, from)
        && matches!(types.get(to), Ty::Primitive(PrimitiveTy::Rawptr))
        && !prelude.is_object(from)
    {
        return CastCheck::ForbiddenClassToRawptr;
    }

    // Object boxing/unboxing (excluding void, never, and second-class references).
    if to == prelude.object_ty {
        return if matches!(
            types.get(from),
            Ty::Primitive(PrimitiveTy::Void | PrimitiveTy::Never) | Ty::Reference { .. }
        ) {
            CastCheck::Disallowed
        } else {
            CastCheck::Allowed
        };
    }
    if from == prelude.object_ty {
        return if matches!(
            types.get(to),
            Ty::Primitive(PrimitiveTy::Void | PrimitiveTy::Never) | Ty::Reference { .. }
        ) {
            CastCheck::Disallowed
        } else {
            CastCheck::Allowed
        };
    }

    match (types.get(from), types.get(to)) {
        // Numeric <-> Numeric
        (Ty::Primitive(a), Ty::Primitive(b)) if a.is_numeric() && b.is_numeric() => {
            CastCheck::Allowed
        }
        // char <-> Integer
        (Ty::Primitive(PrimitiveTy::Char), Ty::Primitive(b)) if b.is_integer() => {
            CastCheck::Allowed
        }
        (Ty::Primitive(a), Ty::Primitive(PrimitiveTy::Char)) if a.is_integer() => {
            CastCheck::Allowed
        }
        // bool -> Integer (Integer -> bool is disallowed)
        (Ty::Primitive(PrimitiveTy::Bool), Ty::Primitive(b)) if b.is_integer() => {
            CastCheck::Allowed
        }
        // Numeric-only enum <-> Integer
        (Ty::Named { symbol, .. }, Ty::Primitive(b))
            if b.is_integer() && is_numeric_only_enum(symbols, *symbol) =>
        {
            CastCheck::Allowed
        }
        (Ty::Primitive(a), Ty::Named { symbol, .. })
            if a.is_integer() && is_numeric_only_enum(symbols, *symbol) =>
        {
            CastCheck::Allowed
        }
        // Raw pointer <-> Raw pointer (including rawptr)
        (
            Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr),
            Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr),
        ) => CastCheck::Allowed,
        // Pointer-sized integer (size_t / isize) <-> Raw pointer
        (
            Ty::Primitive(PrimitiveTy::Usize | PrimitiveTy::Isize),
            Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr),
        )
        | (
            Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr),
            Ty::Primitive(PrimitiveTy::Usize | PrimitiveTy::Isize),
        ) => CastCheck::Allowed,
        // Class hierarchy upcast/downcast
        (Ty::Named { .. }, Ty::Named { .. })
            if is_class_hierarchy_related(types, symbols, prelude, from, to) =>
        {
            CastCheck::Allowed
        }
        _ => CastCheck::Disallowed,
    }
}

/// Looks up an instance member (field, method, or accessor) on a receiver type `recv_ty`.
pub fn lookup_instance_member(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    recv_ty: TyId,
    name: &str,
) -> Option<ResolvedMember> {
    if recv_ty.is_dummy() || types.is_error(recv_ty) {
        return None;
    }

    let unwrapped = match types.get(recv_ty).clone() {
        Ty::Reference { elem, .. } => elem,
        _ => recv_ty,
    };

    // Dispatch instance member lookup by receiver type:
    // - Named: walk Class/Interface hierarchies or check Struct/Enum (excluding enum variants), with Object fallback.
    // - Primitive: resolve built-in members (e.g., string/Object) via Prelude.
    // - FixedArray: handle `length` and `slice` with element-type substitution, falling back to Object.
    // - Tuple / AnonymousStruct / Function: fall back to Object methods; pointers/type vars/errors yield None.
    match types.get(unwrapped).clone() {
        Ty::Named { symbol, type_args } => match &symbols.get(symbol).kind {
            SymbolKind::Class { .. } => {
                let ancestors = collect_class_ancestors_mut(types, symbols, symbol, &type_args);
                for (anc_sym, anc_args) in ancestors {
                    if let Some(m_id) = symbols.lookup_member(anc_sym, name) {
                        if let Some(resolved) =
                            build_resolved_member(types, symbols, m_id, anc_sym, &anc_args, false)
                        {
                            return Some(resolved);
                        }
                    }
                }
                None
            }
            SymbolKind::Struct { .. } | SymbolKind::Enum { .. } => {
                if let Some(m_id) = symbols.lookup_member(symbol, name) {
                    if !matches!(symbols.get(m_id).kind, SymbolKind::EnumVariant { .. }) {
                        if let Some(resolved) =
                            build_resolved_member(types, symbols, m_id, symbol, &type_args, false)
                        {
                            return Some(resolved);
                        }
                    }
                }
                lookup_object_fallback_member(symbols, prelude, name)
            }
            SymbolKind::Interface { .. } => {
                let ifaces = collect_interface_ancestors(types, symbols, symbol, &type_args);
                for (iface_sym, iface_args) in ifaces {
                    if let Some(m_id) = symbols.lookup_member(iface_sym, name) {
                        if let Some(resolved) = build_resolved_member(
                            types,
                            symbols,
                            m_id,
                            iface_sym,
                            &iface_args,
                            false,
                        ) {
                            return Some(resolved);
                        }
                    }
                }
                lookup_object_fallback_member(symbols, prelude, name)
            }
            _ => None,
        },
        Ty::Primitive(prim) => {
            let m_id = prelude.lookup_primitive_member(symbols, prim, name)?;
            let ty = symbols.get(m_id).ty.unwrap_or(TyId::DUMMY);
            let owner = match symbols.get(m_id).kind {
                SymbolKind::Field { owner, .. }
                | SymbolKind::Method { owner, .. }
                | SymbolKind::Accessor { owner, .. } => owner,
                _ => prelude.object,
            };
            Some(ResolvedMember {
                symbol: m_id,
                ty,
                owner,
                is_static: false,
                owner_type_args: Vec::new(),
            })
        }
        Ty::FixedArray { elem, .. } => {
            if name == "length" {
                return Some(ResolvedMember {
                    symbol: prelude.array_length,
                    ty: types.i32(),
                    owner: prelude.array,
                    is_static: false,
                    owner_type_args: vec![elem],
                });
            }
            if name == "slice" {
                let raw_ty = symbols
                    .get(prelude.array_slice)
                    .ty
                    .unwrap_or_else(|| types.error());
                let ty = substitute_owner_type_args(types, symbols, prelude.array, &[elem], raw_ty);
                return Some(ResolvedMember {
                    symbol: prelude.array_slice,
                    ty,
                    owner: prelude.array,
                    is_static: false,
                    owner_type_args: vec![elem],
                });
            }
            lookup_object_fallback_member(symbols, prelude, name)
        }
        Ty::Tuple(_) | Ty::AnonymousStruct { .. } | Ty::Function(_) => {
            lookup_object_fallback_member(symbols, prelude, name)
        }
        Ty::Pointer { .. }
        | Ty::Reference { .. }
        | Ty::TypeParam { .. }
        | Ty::SelfType
        | Ty::IntLiteral(_)
        | Ty::TypeVar(_)
        | Ty::Error => None,
    }
}

/// Looks up a static member (or enum variant) directly on a nominal type symbol.
pub fn lookup_static_member(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    owner_sym: SymbolId,
    type_args: &[TyId],
    name: &str,
) -> Option<ResolvedMember> {
    let m_id = symbols.lookup_member(owner_sym, name)?;
    build_resolved_member(types, symbols, m_id, owner_sym, type_args, true)
}

/// Substitutes `owner_sym`'s generic type parameters with `type_args` in `raw_ty`.
pub fn substitute_owner_type_args(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    owner_sym: SymbolId,
    type_args: &[TyId],
    raw_ty: TyId,
) -> TyId {
    if raw_ty.is_dummy() || type_args.is_empty() {
        return raw_ty;
    }
    let type_params = match &symbols.get(owner_sym).kind {
        SymbolKind::Struct { type_params, .. }
        | SymbolKind::Class { type_params, .. }
        | SymbolKind::Interface { type_params, .. }
        | SymbolKind::Enum { type_params, .. } => type_params,
        _ => return raw_ty,
    };
    if type_params.is_empty() {
        return raw_ty;
    }
    let mut subst = HashMap::with_capacity(type_params.len());
    for (&tp_id, &arg_ty) in type_params.iter().zip(type_args.iter()) {
        subst.insert(tp_id, arg_ty);
    }
    substitute_type(types, raw_ty, &subst)
}

/// Returns `true` if `ty` supports `.toString(): string` for template string interpolation.
pub fn has_to_string_method(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    ty: TyId,
) -> bool {
    if ty.is_dummy() || types.is_error(ty) {
        return true;
    }
    if matches!(types.get(ty), Ty::IntLiteral(_)) {
        return true;
    }
    let Some(member) = lookup_instance_member(types, symbols, prelude, ty, "toString") else {
        return false;
    };
    if member.is_static || member.ty.is_dummy() {
        return false;
    }
    match types.get(member.ty) {
        Ty::Function(f) => {
            let min_required = f
                .params
                .iter()
                .filter(|p| !p.is_optional && !p.is_rest)
                .count();
            min_required == 0 && f.ret == types.string()
        }
        _ => false,
    }
}

/// Returns `true` if `ty` has stack/inline value semantics (`struct`, `enum`, `T[N]`, value primitives).
pub fn is_value_type(types: &TypeInterner, symbols: &SymbolTable, ty: TyId) -> bool {
    if ty.is_dummy() {
        return false;
    }
    match types.get(ty) {
        Ty::Primitive(prim) => prim.is_value_type(),
        Ty::FixedArray { .. } | Ty::Tuple(_) | Ty::AnonymousStruct { .. } => true,
        Ty::Named { symbol, .. } => matches!(
            symbols.get(*symbol).kind,
            SymbolKind::Struct { .. } | SymbolKind::Enum { .. }
        ),
        Ty::Pointer { .. }
        | Ty::Reference { .. }
        | Ty::Function(_)
        | Ty::TypeParam { .. }
        | Ty::SelfType
        | Ty::IntLiteral(_)
        | Ty::TypeVar(_)
        | Ty::Error => false,
    }
}

/// Checks whether `(sub_sym, sub_args)` is a nominal subtype of `(base_sym, base_args)`.
fn is_class_subtype_ty(
    types: &TypeInterner,
    symbols: &SymbolTable,
    sub_sym: SymbolId,
    sub_args: &[TyId],
    base_sym: SymbolId,
    base_args: &[TyId],
) -> bool {
    if sub_sym == base_sym {
        return sub_args == base_args;
    }
    if !matches!(symbols.get(sub_sym).kind, SymbolKind::Class { .. })
        || !matches!(symbols.get(base_sym).kind, SymbolKind::Class { .. })
    {
        return false;
    }

    let mut visited = HashSet::new();
    let mut cur_sym = sub_sym;
    let mut cur_args = sub_args.to_vec();

    while visited.insert(cur_sym) {
        let SymbolKind::Class {
            type_params,
            base_class: Some(base_ty),
            ..
        } = &symbols.get(cur_sym).kind
        else {
            break;
        };
        let Ty::Named {
            symbol: next_sym,
            type_args: raw_next_args,
        } = types.get(*base_ty)
        else {
            break;
        };
        let next_args: Vec<TyId> = raw_next_args
            .iter()
            .map(|&a| substitute_readonly(types, a, type_params, &cur_args))
            .collect();
        if *next_sym == base_sym {
            return next_args.as_slice() == base_args;
        }
        cur_sym = *next_sym;
        cur_args = next_args;
    }

    false
}

/// Collects all class ancestors starting from `start_ty` without mutating `TypeInterner`.
fn collect_class_ancestors_readonly(
    types: &TypeInterner,
    symbols: &SymbolTable,
    start_ty: TyId,
) -> Vec<TyId> {
    let mut out = Vec::new();
    let Ty::Named { symbol, type_args } = types.get(start_ty) else {
        return out;
    };
    if !matches!(symbols.get(*symbol).kind, SymbolKind::Class { .. }) {
        return out;
    }
    out.push(start_ty);

    let mut visited = HashSet::new();
    let mut cur_sym = *symbol;
    let mut cur_args = type_args.clone();

    while visited.insert(cur_sym) {
        let SymbolKind::Class {
            type_params,
            base_class: Some(base_ty),
            ..
        } = &symbols.get(cur_sym).kind
        else {
            break;
        };
        if type_params.is_empty() || cur_args.is_empty() {
            out.push(*base_ty);
            if let Ty::Named {
                symbol: next_sym,
                type_args: next_args,
            } = types.get(*base_ty)
            {
                cur_sym = *next_sym;
                cur_args = next_args.clone();
            } else {
                break;
            }
        } else {
            // Only top-level base_ty matching is needed here; substitute only if already interned.
            let next_ty = substitute_readonly(types, *base_ty, type_params, &cur_args);
            out.push(next_ty);
            if let Ty::Named {
                symbol: next_sym,
                type_args: next_args,
            } = types.get(next_ty)
            {
                cur_sym = *next_sym;
                cur_args = next_args.clone();
            } else {
                break;
            }
        }
    }

    out
}

/// Collects `(symbol, type_args)` pairs along the class inheritance chain using `TypeInterner`.
fn collect_class_ancestors_mut(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    start_sym: SymbolId,
    start_args: &[TyId],
) -> Vec<(SymbolId, Vec<TyId>)> {
    let mut out = Vec::new();
    let mut visited = HashSet::new();
    let mut cur_sym = start_sym;
    let mut cur_args = start_args.to_vec();

    while visited.insert(cur_sym) {
        out.push((cur_sym, cur_args.clone()));
        let base_opt = match &symbols.get(cur_sym).kind {
            SymbolKind::Class { base_class, .. } => *base_class,
            _ => None,
        };
        let Some(base_ty) = base_opt else {
            break;
        };
        let resolved_base = substitute_owner_type_args(types, symbols, cur_sym, &cur_args, base_ty);
        match types.get(resolved_base).clone() {
            Ty::Named { symbol, type_args } => {
                cur_sym = symbol;
                cur_args = type_args;
            }
            _ => break,
        }
    }

    out
}

/// Collects `(symbol, type_args)` pairs across an interface's `extends` hierarchy.
fn collect_interface_ancestors(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    start_sym: SymbolId,
    start_args: &[TyId],
) -> Vec<(SymbolId, Vec<TyId>)> {
    let mut out = Vec::new();
    let mut visited = HashSet::new();
    let mut queue = vec![(start_sym, start_args.to_vec())];

    while let Some((sym, args)) = queue.pop() {
        if !visited.insert(sym) {
            continue;
        }
        out.push((sym, args.clone()));
        let extends = match &symbols.get(sym).kind {
            SymbolKind::Interface { extends, .. } => extends.clone(),
            _ => Vec::new(),
        };
        for ext_ty in extends {
            let resolved = substitute_owner_type_args(types, symbols, sym, &args, ext_ty);
            if let Ty::Named { symbol, type_args } = types.get(resolved) {
                queue.push((*symbol, type_args.clone()));
            }
        }
    }

    out
}

/// Builds a [`ResolvedMember`] for `member_id` if its staticness matches `want_static`.
fn build_resolved_member(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    member_id: SymbolId,
    owner_sym: SymbolId,
    owner_args: &[TyId],
    want_static: bool,
) -> Option<ResolvedMember> {
    let sym = symbols.get(member_id);
    let is_static = match &sym.kind {
        SymbolKind::Field { is_static, .. }
        | SymbolKind::Method { is_static, .. }
        | SymbolKind::Accessor { is_static, .. } => *is_static,
        SymbolKind::EnumVariant { .. } => true,
        _ => return None,
    };

    if want_static != is_static {
        return Some(ResolvedMember {
            symbol: member_id,
            ty: sym.ty.unwrap_or(TyId::DUMMY),
            owner: owner_sym,
            is_static,
            owner_type_args: owner_args.to_vec(),
        });
    }

    let raw_ty = sym.ty.unwrap_or(TyId::DUMMY);
    let ty = if raw_ty.is_dummy() {
        TyId::DUMMY
    } else {
        substitute_owner_type_args(types, symbols, owner_sym, owner_args, raw_ty)
    };
    Some(ResolvedMember {
        symbol: member_id,
        ty,
        owner: owner_sym,
        is_static,
        owner_type_args: owner_args.to_vec(),
    })
}

/// Looks up a built-in `Object` method (`toString`, `equals`, `getHashCode`) as fallback.
fn lookup_object_fallback_member(
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    name: &str,
) -> Option<ResolvedMember> {
    let m_id = symbols.lookup_member(prelude.object, name)?;
    let ty = symbols.get(m_id).ty.unwrap_or(TyId::DUMMY);
    Some(ResolvedMember {
        symbol: m_id,
        ty,
        owner: prelude.object,
        is_static: false,
        owner_type_args: Vec::new(),
    })
}

/// Performs read-only type parameter substitution for top-level `TypeParam` or `Named` types.
fn substitute_readonly(
    types: &TypeInterner,
    ty: TyId,
    type_params: &[SymbolId],
    type_args: &[TyId],
) -> TyId {
    if type_params.is_empty() || type_args.is_empty() {
        return ty;
    }
    match types.get(ty) {
        Ty::TypeParam { symbol, .. } => type_params
            .iter()
            .position(|&tp| tp == *symbol)
            .and_then(|idx| type_args.get(idx).copied())
            .unwrap_or(ty),
        _ => ty,
    }
}

/// Returns `true` if `ty` denotes a `class` type.
fn is_class_ty(symbols: &SymbolTable, types: &TypeInterner, ty: TyId) -> bool {
    match types.get(ty) {
        Ty::Named { symbol, .. } => matches!(symbols.get(*symbol).kind, SymbolKind::Class { .. }),
        _ => false,
    }
}

/// Returns `true` if `sym` is a numeric-only `enum` declaration without payloads.
fn is_numeric_only_enum(symbols: &SymbolTable, sym: SymbolId) -> bool {
    numeric_enum_tag_type(symbols, sym).is_some()
}

/// Returns the backing integer tag type if `sym` is a numeric-only `enum` declaration.
pub(crate) fn numeric_enum_tag_type(symbols: &SymbolTable, sym: SymbolId) -> Option<PrimitiveTy> {
    match symbols.get(sym).kind {
        SymbolKind::Enum {
            is_numeric_only: true,
            tag_type,
            ..
        } => Some(tag_type.unwrap_or(PrimitiveTy::I32)),
        _ => None,
    }
}
