// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Subtyping, structural `interface` conformance, object safety, visibility, and explicit `as` cast validation.

use std::collections::{HashMap, HashSet};

use incolith_ast::Span;
use incolith_diag::{DiagnosticBag, FileId};

use crate::diagnostic;
use crate::prelude::PreludeSymbols;
use crate::resolve::{substitute_type, substitute_type_with_self};
use crate::symbol::{SymbolId, SymbolKind, SymbolTable, Visibility};
use crate::types::{FunctionTy, PrimitiveTy, Ty, TyId, TypeInterner};

/// Result of checking whether an explicit `expr as TargetTy` cast is permitted.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CastCheck {
    /// Cast is valid under Incolith explicit conversion rules.
    Allowed,
    /// Direct `class as rawptr` or `Object as rawptr` cast is forbidden to protect ORC lifetimes.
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
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    from: TyId,
    to: TyId,
) -> bool {
    let mut assumptions = HashSet::new();
    is_assignable_with_assumptions(types, symbols, prelude, from, to, &mut assumptions)
}

/// Checks assignability between `from` and `to` with coinductive cycle tracking.
pub(crate) fn is_assignable_with_assumptions(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    from: TyId,
    to: TyId,
    assumptions: &mut HashSet<(TyId, TyId)>,
) -> bool {
    if from == to || types.is_error(from) || types.is_error(to) || from == types.never() {
        return true;
    }
    if assumptions.contains(&(from, to)) {
        return true;
    }

    // C#-style separation: raw pointers (`*T`, `*const T`, `rawptr`) and second-class
    // borrow types (`&T`, `&const T`, `Span<T>`, `ReadonlySpan<T>`) do not box into `Object`.
    if to == prelude.object_ty {
        if let Ty::TypeParam { symbol: tp_sym, .. } = types.get(from) {
            if let SymbolKind::TypeParam {
                constraint: Some(bound),
                ..
            } = symbols.get(*tp_sym).kind
            {
                assumptions.insert((from, to));
                let ok =
                    is_assignable_with_assumptions(types, symbols, prelude, bound, to, assumptions);
                if !ok {
                    assumptions.remove(&(from, to));
                }
                return ok;
            }
            return true;
        }
        return !matches!(
            types.get(from),
            Ty::Primitive(PrimitiveTy::Void | PrimitiveTy::Never | PrimitiveTy::Rawptr)
                | Ty::Pointer { .. }
        ) && !prelude.is_second_class_borrow(types, from);
    }

    if let Ty::TypeParam { symbol: tp_sym, .. } = types.get(from) {
        let bound_opt = match symbols.get(*tp_sym).kind {
            SymbolKind::TypeParam { constraint, .. } => constraint,
            _ => None,
        };
        if let Some(bound) = bound_opt {
            assumptions.insert((from, to));
            let ok =
                is_assignable_with_assumptions(types, symbols, prelude, bound, to, assumptions);
            if !ok {
                assumptions.remove(&(from, to));
            }
            return ok;
        }
        return false;
    }

    if let Ty::Named {
        symbol: to_sym,
        type_args: to_args,
    } = types.get(to).clone()
    {
        if matches!(symbols.get(to_sym).kind, SymbolKind::Interface { .. }) {
            return check_interface_conformance_inner(
                types,
                symbols,
                prelude,
                from,
                to_sym,
                &to_args,
                assumptions,
                false,
            )
            .is_ok();
        }
    }

    match (types.get(from).clone(), types.get(to).clone()) {
        (
            Ty::Named {
                symbol: sub_sym,
                type_args: sub_args,
            },
            Ty::Named {
                symbol: base_sym,
                type_args: base_args,
            },
        ) => {
            is_view_upcast(prelude, sub_sym, &sub_args, base_sym, &base_args)
                || is_class_subtype_ty(types, symbols, sub_sym, &sub_args, base_sym, &base_args)
        }
        (Ty::Function(fa), Ty::Function(fb)) => {
            is_function_subtype(types, symbols, prelude, &fa, &fb, assumptions)
        }
        (
            Ty::AnonymousStruct {
                fields: fa,
                methods: ma,
            },
            Ty::AnonymousStruct {
                fields: fb,
                methods: mb,
            },
        ) => {
            if fa.len() != fb.len() || ma.len() != mb.len() {
                return false;
            }
            let fields_ok = fa.iter().zip(fb.iter()).all(|(a, b)| {
                a.name == b.name
                    && a.is_optional == b.is_optional
                    && (!a.is_readonly || b.is_readonly)
                    && a.ty == b.ty
            });
            if !fields_ok {
                return false;
            }
            ma.iter().zip(mb.iter()).all(|(a, b)| {
                a.name == b.name
                    && a.is_optional == b.is_optional
                    && is_assignable_with_assumptions(
                        types,
                        symbols,
                        prelude,
                        a.sig,
                        b.sig,
                        assumptions,
                    )
            })
        }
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

/// Checks whether function signature `sub_fn` is safely usable where `base_fn` is expected.
///
/// Uses contravariant parameters, covariant return types, and strict `() => void` return matching.
pub(crate) fn is_function_subtype(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    sub_fn: &FunctionTy,
    base_fn: &FunctionTy,
    assumptions: &mut HashSet<(TyId, TyId)>,
) -> bool {
    if sub_fn.type_param_count != base_fn.type_param_count
        || sub_fn.is_variadic != base_fn.is_variadic
    {
        return false;
    }

    // Strict `() => void`: non-void return values are not silently discarded.
    if base_fn.ret == types.void() {
        if sub_fn.ret != types.void() && sub_fn.ret != types.never() && !types.is_error(sub_fn.ret)
        {
            return false;
        }
    } else if !is_assignable_with_assumptions(
        types,
        symbols,
        prelude,
        sub_fn.ret,
        base_fn.ret,
        assumptions,
    ) {
        return false;
    }

    if let Some(base_pred) = &base_fn.type_predicate {
        let Some(sub_pred) = &sub_fn.type_predicate else {
            return false;
        };
        if sub_pred.param_index != base_pred.param_index
            || !is_assignable_with_assumptions(
                types,
                symbols,
                prelude,
                sub_pred.target_ty,
                base_pred.target_ty,
                assumptions,
            )
        {
            return false;
        }
    }

    let sub_rest = sub_fn.params.last().filter(|p| p.is_rest);
    let sub_fixed = if sub_rest.is_some() {
        &sub_fn.params[..sub_fn.params.len() - 1]
    } else {
        sub_fn.params.as_slice()
    };

    let base_rest = base_fn.params.last().filter(|p| p.is_rest);
    let base_fixed = if base_rest.is_some() {
        &base_fn.params[..base_fn.params.len() - 1]
    } else {
        base_fn.params.as_slice()
    };

    let sub_min_req = sub_fixed.iter().filter(|p| !p.is_optional).count();
    let base_min_req = base_fixed.iter().filter(|p| !p.is_optional).count();
    if sub_min_req > base_min_req {
        return false;
    }

    let sub_rest_elem = sub_rest.map(|r| prelude.as_array(types, r.ty).unwrap_or(r.ty));
    let base_rest_elem = base_rest.map(|r| prelude.as_array(types, r.ty).unwrap_or(r.ty));

    for (idx, b_param) in base_fixed.iter().enumerate() {
        if let Some(s_param) = sub_fixed.get(idx) {
            if b_param.is_optional && !s_param.is_optional {
                return false;
            }
            if !is_assignable_with_assumptions(
                types,
                symbols,
                prelude,
                b_param.ty,
                s_param.ty,
                assumptions,
            ) {
                return false;
            }
        } else if let Some(s_elem) = sub_rest_elem {
            if !is_assignable_with_assumptions(
                types,
                symbols,
                prelude,
                b_param.ty,
                s_elem,
                assumptions,
            ) {
                return false;
            }
        }
    }

    if let Some(b_elem) = base_rest_elem {
        for s_param in sub_fixed.iter().skip(base_fixed.len()) {
            if !s_param.is_optional {
                return false;
            }
            if !is_assignable_with_assumptions(
                types,
                symbols,
                prelude,
                b_elem,
                s_param.ty,
                assumptions,
            ) {
                return false;
            }
        }
        if let Some(s_elem) = sub_rest_elem {
            if !is_assignable_with_assumptions(types, symbols, prelude, b_elem, s_elem, assumptions)
            {
                return false;
            }
        }
    }

    true
}

/// Checks whether `src_ty` structurally conforms to `iface_sym<iface_args>`, returning mismatch messages on failure.
pub fn check_interface_conformance(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    src_ty: TyId,
    iface_sym: SymbolId,
    iface_args: &[TyId],
) -> Result<(), Vec<String>> {
    let mut assumptions = HashSet::new();
    check_interface_conformance_inner(
        types,
        symbols,
        prelude,
        src_ty,
        iface_sym,
        iface_args,
        &mut assumptions,
        true,
    )
}

/// Implements coinductive structural `interface` conformance with optional diagnostic detail collection.
#[allow(clippy::too_many_arguments)]
fn check_interface_conformance_inner(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    src_ty: TyId,
    iface_sym: SymbolId,
    iface_args: &[TyId],
    assumptions: &mut HashSet<(TyId, TyId)>,
    collect_errors: bool,
) -> Result<(), Vec<String>> {
    if src_ty.is_dummy() || types.is_error(src_ty) || src_ty == types.never() {
        return Ok(());
    }
    if matches!(
        types.get(src_ty),
        Ty::Primitive(PrimitiveTy::Void | PrimitiveTy::Rawptr)
            | Ty::Pointer { .. }
            | Ty::IntLiteral(_)
            | Ty::TypeVar(_)
    ) || prelude.is_second_class_borrow(types, src_ty)
    {
        return if collect_errors {
            let src_str = types.format_ty(src_ty, symbols);
            let iface_ty = types.intern_named(iface_sym, iface_args.to_vec());
            let iface_str = types.format_ty(iface_ty, symbols);
            Err(vec![format!(
                "Type `{}` cannot implement interface `{}`",
                src_str, iface_str
            )])
        } else {
            Err(Vec::new())
        };
    }

    let iface_ty = types.intern_named(iface_sym, iface_args.to_vec());
    if src_ty == iface_ty {
        return Ok(());
    }
    if !assumptions.insert((src_ty, iface_ty)) {
        return Ok(());
    }

    // If `src_ty` is a bounded generic type parameter `T extends Bound`, delegate to its constraint bound.
    if let Ty::TypeParam { symbol: tp_sym, .. } = types.get(src_ty) {
        let bound_opt = match symbols.get(*tp_sym).kind {
            SymbolKind::TypeParam { constraint, .. } => constraint,
            _ => None,
        };
        let ok = bound_opt.is_some_and(|bound| {
            is_assignable_with_assumptions(types, symbols, prelude, bound, iface_ty, assumptions)
        });
        if ok {
            return Ok(());
        }
        assumptions.remove(&(src_ty, iface_ty));
        return if collect_errors {
            let src_str = types.format_ty(src_ty, symbols);
            let iface_str = types.format_ty(iface_ty, symbols);
            Err(vec![format!(
                "Type parameter `{}` is not constrained to satisfy interface `{}`",
                src_str, iface_str
            )])
        } else {
            Err(Vec::new())
        };
    }

    let mut errors = Vec::new();
    let ancestors = collect_interface_ancestors(types, symbols, iface_sym, iface_args);
    let src_str = types.format_ty(src_ty, symbols);
    let iface_str = types.format_ty(iface_ty, symbols);

    for (anc_sym, anc_args) in ancestors {
        let (member_scope, index_sigs) = match &symbols.get(anc_sym).kind {
            SymbolKind::Interface {
                member_scope,
                index_signatures,
                ..
            } => (*member_scope, index_signatures.clone()),
            _ => continue,
        };

        let mut member_entries: Vec<(String, SymbolId)> = symbols
            .scope(member_scope)
            .bindings()
            .iter()
            .map(|(k, &v)| (k.clone(), v))
            .collect();
        member_entries.sort_by(|a, b| a.0.cmp(&b.0));

        // Verify that `src_ty` satisfies every required property and method of this interface
        // (public visibility, mutability/optionality, and compatible property or method signature).
        for (m_name, m_id) in member_entries {
            let m_sym = symbols.get(m_id);
            match &m_sym.kind {
                SymbolKind::Field {
                    is_readonly: req_ro,
                    is_optional: req_opt,
                    ..
                } => {
                    let raw_req_ty = m_sym.ty.unwrap_or_else(|| types.error());
                    let req_ty = substitute_interface_member_ty(
                        types, symbols, anc_sym, &anc_args, src_ty, raw_req_ty,
                    );
                    let prop_res =
                        lookup_conformance_property(types, symbols, prelude, src_ty, &m_name);
                    match prop_res {
                        ConformanceProp::Missing => {
                            if !*req_opt {
                                if !collect_errors {
                                    assumptions.remove(&(src_ty, iface_ty));
                                    return Err(Vec::new());
                                }
                                errors.push(format!(
                                    "Type `{}` does not implement interface `{}`: missing property `{}`",
                                    src_str, iface_str, m_name
                                ));
                            }
                        }
                        ConformanceProp::NonPublic => {
                            if !collect_errors {
                                assumptions.remove(&(src_ty, iface_ty));
                                return Err(Vec::new());
                            }
                            errors.push(format!(
                                "Type `{}` does not implement interface `{}`: property `{}` is not `public`",
                                src_str, iface_str, m_name
                            ));
                        }
                        ConformanceProp::WrongKind => {
                            if !collect_errors {
                                assumptions.remove(&(src_ty, iface_ty));
                                return Err(Vec::new());
                            }
                            errors.push(format!(
                                "Type `{}` does not implement interface `{}`: `{}` is not a property",
                                src_str, iface_str, m_name
                            ));
                        }
                        ConformanceProp::Found {
                            ty: src_prop_ty,
                            is_readable,
                            is_writable,
                            is_optional: src_opt,
                        } => {
                            if !is_readable {
                                if !collect_errors {
                                    assumptions.remove(&(src_ty, iface_ty));
                                    return Err(Vec::new());
                                }
                                errors.push(format!(
                                    "Type `{}` does not implement interface `{}`: property `{}` is write-only",
                                    src_str, iface_str, m_name
                                ));
                                continue;
                            }
                            if !*req_ro && !is_writable {
                                if !collect_errors {
                                    assumptions.remove(&(src_ty, iface_ty));
                                    return Err(Vec::new());
                                }
                                errors.push(format!(
                                    "Type `{}` does not implement interface `{}`: property `{}` is read-only but `{}` requires mutable property",
                                    src_str, iface_str, m_name, iface_str
                                ));
                                continue;
                            }
                            if src_opt && !*req_opt {
                                if !collect_errors {
                                    assumptions.remove(&(src_ty, iface_ty));
                                    return Err(Vec::new());
                                }
                                errors.push(format!(
                                    "Type `{}` does not implement interface `{}`: property `{}` is optional on `{}`",
                                    src_str, iface_str, m_name, src_str
                                ));
                                continue;
                            }
                            let type_ok = if *req_ro {
                                is_assignable_with_assumptions(
                                    types,
                                    symbols,
                                    prelude,
                                    src_prop_ty,
                                    req_ty,
                                    assumptions,
                                )
                            } else {
                                is_assignable_with_assumptions(
                                    types,
                                    symbols,
                                    prelude,
                                    src_prop_ty,
                                    req_ty,
                                    assumptions,
                                ) && is_assignable_with_assumptions(
                                    types,
                                    symbols,
                                    prelude,
                                    req_ty,
                                    src_prop_ty,
                                    assumptions,
                                )
                            };
                            if !type_ok {
                                if !collect_errors {
                                    assumptions.remove(&(src_ty, iface_ty));
                                    return Err(Vec::new());
                                }
                                let found_str = types.format_ty(src_prop_ty, symbols);
                                let req_str = types.format_ty(req_ty, symbols);
                                errors.push(format!(
                                    "Type `{}` does not implement interface `{}`: property `{}` has type `{}`, expected `{}`",
                                    src_str, iface_str, m_name, found_str, req_str
                                ));
                            }
                        }
                    }
                }
                SymbolKind::Method { .. } => {
                    let raw_req_sig = m_sym.ty.unwrap_or_else(|| types.error());
                    let req_sig = substitute_interface_member_ty(
                        types,
                        symbols,
                        anc_sym,
                        &anc_args,
                        src_ty,
                        raw_req_sig,
                    );
                    let Ty::Function(req_fn) = types.get(req_sig).clone() else {
                        continue;
                    };
                    match lookup_conformance_method(types, symbols, prelude, src_ty, &m_name) {
                        ConformanceMethod::Missing => {
                            if !collect_errors {
                                assumptions.remove(&(src_ty, iface_ty));
                                return Err(Vec::new());
                            }
                            errors.push(format!(
                                "Type `{}` does not implement interface `{}`: missing method `{}`",
                                src_str, iface_str, m_name
                            ));
                        }
                        ConformanceMethod::NonPublic => {
                            if !collect_errors {
                                assumptions.remove(&(src_ty, iface_ty));
                                return Err(Vec::new());
                            }
                            errors.push(format!(
                                "Type `{}` does not implement interface `{}`: method `{}` is not `public`",
                                src_str, iface_str, m_name
                            ));
                        }
                        ConformanceMethod::WrongKind => {
                            if !collect_errors {
                                assumptions.remove(&(src_ty, iface_ty));
                                return Err(Vec::new());
                            }
                            errors.push(format!(
                                "Type `{}` does not implement interface `{}`: `{}` is not a callable method",
                                src_str, iface_str, m_name
                            ));
                        }
                        ConformanceMethod::Found(src_sig) => {
                            let sig_ok = match types.get(src_sig).clone() {
                                Ty::Function(src_fn) => is_function_subtype(
                                    types,
                                    symbols,
                                    prelude,
                                    &src_fn,
                                    &req_fn,
                                    assumptions,
                                ),
                                _ => types.is_error(src_sig),
                            };
                            if !sig_ok {
                                if !collect_errors {
                                    assumptions.remove(&(src_ty, iface_ty));
                                    return Err(Vec::new());
                                }
                                let found_str = types.format_ty(src_sig, symbols);
                                let req_str = types.format_ty(req_sig, symbols);
                                errors.push(format!(
                                    "Type `{}` does not implement interface `{}`: method `{}` has signature `{}`, incompatible with `{}`",
                                    src_str, iface_str, m_name, found_str, req_str
                                ));
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        for (key_prim, raw_val_ty) in index_sigs {
            let req_val_ty = substitute_interface_member_ty(
                types, symbols, anc_sym, &anc_args, src_ty, raw_val_ty,
            );
            if !supports_index_signature(
                types,
                symbols,
                prelude,
                src_ty,
                key_prim,
                req_val_ty,
                assumptions,
            ) {
                if !collect_errors {
                    assumptions.remove(&(src_ty, iface_ty));
                    return Err(Vec::new());
                }
                let val_str = types.format_ty(req_val_ty, symbols);
                errors.push(format!(
                    "Type `{}` does not implement interface `{}`: missing compatible index signature `[{}: {}]: {}`",
                    src_str,
                    iface_str,
                    "key",
                    key_prim.canonical_name(),
                    val_str
                ));
            }
        }
    }

    if errors.is_empty() {
        Ok(())
    } else {
        assumptions.remove(&(src_ty, iface_ty));
        Err(errors)
    }
}

enum ConformanceProp {
    Missing,
    NonPublic,
    WrongKind,
    Found {
        ty: TyId,
        is_readable: bool,
        is_writable: bool,
        is_optional: bool,
    },
}

enum ConformanceMethod {
    Missing,
    NonPublic,
    WrongKind,
    Found(TyId),
}

/// Resolves an instance property candidate on `src_ty` for structural `interface` checking.
fn lookup_conformance_property(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    src_ty: TyId,
    name: &str,
) -> ConformanceProp {
    if let Ty::AnonymousStruct { fields, methods } = types.get(src_ty).clone() {
        if let Some(f) = fields.iter().find(|f| f.name == name) {
            return ConformanceProp::Found {
                ty: f.ty,
                is_readable: true,
                is_writable: !f.is_readonly,
                is_optional: f.is_optional,
            };
        }
        if methods.iter().any(|m| m.name == name) {
            return ConformanceProp::WrongKind;
        }
        return ConformanceProp::Missing;
    }

    let Some(resolved) = lookup_instance_member(types, symbols, prelude, src_ty, name) else {
        return ConformanceProp::Missing;
    };
    if resolved.is_static {
        return ConformanceProp::Missing;
    }
    let sym = symbols.get(resolved.symbol);
    match &sym.kind {
        SymbolKind::Field {
            is_readonly,
            is_optional,
            ..
        } => {
            if sym.visibility != Visibility::Public {
                return ConformanceProp::NonPublic;
            }
            ConformanceProp::Found {
                ty: resolved.ty,
                is_readable: true,
                is_writable: !*is_readonly,
                is_optional: *is_optional,
            }
        }
        SymbolKind::Accessor { getter, setter, .. } => {
            let readable = getter.is_some_and(|g| symbols.get(g).visibility == Visibility::Public);
            let writable = setter.is_some_and(|s| symbols.get(s).visibility == Visibility::Public);
            if !readable && !writable {
                return ConformanceProp::NonPublic;
            }
            ConformanceProp::Found {
                ty: resolved.ty,
                is_readable: readable,
                is_writable: writable,
                is_optional: false,
            }
        }
        SymbolKind::Method { .. } => ConformanceProp::WrongKind,
        _ => ConformanceProp::Missing,
    }
}

/// Resolves an instance method candidate on `src_ty` for structural `interface` checking.
fn lookup_conformance_method(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    src_ty: TyId,
    name: &str,
) -> ConformanceMethod {
    if let Ty::AnonymousStruct { fields, methods } = types.get(src_ty).clone() {
        if let Some(m) = methods.iter().find(|m| m.name == name) {
            return ConformanceMethod::Found(m.sig);
        }
        if let Some(f) = fields.iter().find(|f| f.name == name) {
            if matches!(types.get(f.ty), Ty::Function(_)) {
                return ConformanceMethod::Found(f.ty);
            }
            return ConformanceMethod::WrongKind;
        }
        if let Some(obj_member) = lookup_object_fallback_member(symbols, prelude, name) {
            if matches!(
                symbols.get(obj_member.symbol).kind,
                SymbolKind::Method { .. }
            ) {
                return ConformanceMethod::Found(obj_member.ty);
            }
        }
        return ConformanceMethod::Missing;
    }

    let Some(resolved) = lookup_instance_member(types, symbols, prelude, src_ty, name) else {
        return ConformanceMethod::Missing;
    };
    if resolved.is_static {
        return ConformanceMethod::Missing;
    }
    let sym = symbols.get(resolved.symbol);
    match &sym.kind {
        SymbolKind::Method { .. } => {
            if sym.visibility != Visibility::Public {
                return ConformanceMethod::NonPublic;
            }
            ConformanceMethod::Found(resolved.ty)
        }
        SymbolKind::Field { .. } => {
            if sym.visibility != Visibility::Public {
                return ConformanceMethod::NonPublic;
            }
            if matches!(types.get(resolved.ty), Ty::Function(_)) {
                ConformanceMethod::Found(resolved.ty)
            } else {
                ConformanceMethod::WrongKind
            }
        }
        SymbolKind::Accessor { getter, .. } => {
            let Some(g_id) = getter else {
                return ConformanceMethod::WrongKind;
            };
            if symbols.get(*g_id).visibility != Visibility::Public {
                return ConformanceMethod::NonPublic;
            }
            if matches!(types.get(resolved.ty), Ty::Function(_)) {
                ConformanceMethod::Found(resolved.ty)
            } else {
                ConformanceMethod::WrongKind
            }
        }
        _ => ConformanceMethod::WrongKind,
    }
}

/// Checks whether `src_ty` satisfies an interface index signature `[key: key_prim]: req_val_ty`.
fn supports_index_signature(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    src_ty: TyId,
    key_prim: PrimitiveTy,
    req_val_ty: TyId,
    assumptions: &mut HashSet<(TyId, TyId)>,
) -> bool {
    if let Some(elem_ty) = prelude
        .as_array(types, src_ty)
        .or_else(|| prelude.as_readonly_array(types, src_ty))
        .or_else(|| prelude.as_span(types, src_ty))
        .or_else(|| prelude.as_readonly_span(types, src_ty))
    {
        return key_prim.is_integer()
            && is_assignable_with_assumptions(
                types,
                symbols,
                prelude,
                elem_ty,
                req_val_ty,
                assumptions,
            );
    }
    if let Some((k_ty, v_ty)) = prelude
        .as_map(types, src_ty)
        .or_else(|| prelude.as_readonly_map(types, src_ty))
    {
        if k_ty != types.primitive(key_prim) {
            return false;
        }
        let opt_v = prelude.option_ty(types, v_ty);
        return is_assignable_with_assumptions(
            types,
            symbols,
            prelude,
            opt_v,
            req_val_ty,
            assumptions,
        );
    }
    match types.get(src_ty).clone() {
        Ty::FixedArray { elem, .. } => {
            key_prim.is_integer()
                && is_assignable_with_assumptions(
                    types,
                    symbols,
                    prelude,
                    elem,
                    req_val_ty,
                    assumptions,
                )
        }
        Ty::Primitive(PrimitiveTy::String) => {
            let char_ty = types.char();
            key_prim.is_integer()
                && is_assignable_with_assumptions(
                    types,
                    symbols,
                    prelude,
                    char_ty,
                    req_val_ty,
                    assumptions,
                )
        }
        Ty::Named { symbol, type_args }
            if matches!(symbols.get(symbol).kind, SymbolKind::Interface { .. }) =>
        {
            let ifaces = collect_interface_ancestors(types, symbols, symbol, &type_args);
            for (anc_sym, anc_args) in ifaces {
                let sigs = match &symbols.get(anc_sym).kind {
                    SymbolKind::Interface {
                        index_signatures, ..
                    } => index_signatures.clone(),
                    _ => continue,
                };
                for (src_k, raw_v) in sigs {
                    if src_k == key_prim {
                        let sub_v = substitute_interface_member_ty(
                            types, symbols, anc_sym, &anc_args, src_ty, raw_v,
                        );
                        if is_assignable_with_assumptions(
                            types,
                            symbols,
                            prelude,
                            sub_v,
                            req_val_ty,
                            assumptions,
                        ) {
                            return true;
                        }
                    }
                }
            }
            false
        }
        _ => false,
    }
}

/// Substitutes an ancestor interface's type parameters and `Self` with the implementing type `src_ty`.
fn substitute_interface_member_ty(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    iface_sym: SymbolId,
    iface_args: &[TyId],
    src_ty: TyId,
    raw_ty: TyId,
) -> TyId {
    let type_params: &[SymbolId] = match &symbols.get(iface_sym).kind {
        SymbolKind::Interface { type_params, .. } => type_params.as_slice(),
        _ => &[],
    };
    let mut subst = HashMap::with_capacity(type_params.len());
    for (&tp_id, &arg_ty) in type_params.iter().zip(iface_args.iter()) {
        subst.insert(tp_id, arg_ty);
    }
    substitute_type_with_self(types, raw_ty, &subst, Some(src_ty))
}

/// Checks whether `iface_sym` satisfies Rust-style object safety for dynamic dispatch usage.
///
/// Interfaces that reference `Self` or declare generic methods may only be used in generic
/// bounds (`<T extends I>`) or `implements` clauses, not as dynamic types.
pub fn check_interface_object_safety(
    types: &TypeInterner,
    symbols: &SymbolTable,
    iface_sym: SymbolId,
) -> Result<(), String> {
    let mut visited = HashSet::new();
    let mut queue = vec![iface_sym];
    let root_name = &symbols.get(iface_sym).name;

    while let Some(sym) = queue.pop() {
        if !visited.insert(sym) {
            continue;
        }
        let (member_scope, extends, index_sigs) = match &symbols.get(sym).kind {
            SymbolKind::Interface {
                member_scope,
                extends,
                index_signatures,
                ..
            } => (
                *member_scope,
                extends.as_slice(),
                index_signatures.as_slice(),
            ),
            _ => continue,
        };

        let mut member_entries: Vec<(String, SymbolId)> = symbols
            .scope(member_scope)
            .bindings()
            .iter()
            .map(|(k, &v)| (k.clone(), v))
            .collect();
        member_entries.sort_by(|a, b| a.0.cmp(&b.0));

        for (m_name, m_id) in member_entries {
            let m_sym = symbols.get(m_id);
            if let SymbolKind::Method { type_params, .. } = &m_sym.kind {
                let has_tparams = !type_params.is_empty()
                    || m_sym.ty.is_some_and(
                        |sig| matches!(types.get(sig), Ty::Function(f) if f.type_param_count > 0),
                    );
                if has_tparams {
                    return Err(format!(
                        "Interface `{}` is not object-safe because method `{}` has generic type parameters",
                        root_name, m_name
                    ));
                }
            }
            if let Some(m_ty) = m_sym.ty {
                if contains_self_type(types, m_ty) {
                    return Err(format!(
                        "Interface `{}` is not object-safe because member `{}` references `Self`",
                        root_name, m_name
                    ));
                }
            }
        }

        for &(_, val_ty) in index_sigs {
            if contains_self_type(types, val_ty) {
                return Err(format!(
                    "Interface `{}` is not object-safe because an index signature references `Self`",
                    root_name
                ));
            }
        }

        for &ext_ty in extends {
            if let Ty::Named {
                symbol: ext_sym, ..
            } = types.get(ext_ty)
            {
                queue.push(*ext_sym);
            }
        }
    }

    Ok(())
}

/// Finds the first non-object-safe `interface` used in a dynamic value/type position inside `ty_id`.
pub fn find_non_object_safe_interface(
    types: &TypeInterner,
    symbols: &SymbolTable,
    ty_id: TyId,
) -> Option<(SymbolId, String)> {
    let mut visited = HashSet::new();
    find_non_object_safe_interface_inner(types, symbols, ty_id, &mut visited)
}

/// Recursively inspects `ty_id` to locate the first non-object-safe `interface` symbol.
fn find_non_object_safe_interface_inner(
    types: &TypeInterner,
    symbols: &SymbolTable,
    ty_id: TyId,
    visited: &mut HashSet<TyId>,
) -> Option<(SymbolId, String)> {
    if ty_id.is_dummy() || !visited.insert(ty_id) {
        return None;
    }
    match types.get(ty_id) {
        Ty::Named { symbol, type_args } => {
            if matches!(symbols.get(*symbol).kind, SymbolKind::Interface { .. }) {
                if let Err(reason) = check_interface_object_safety(types, symbols, *symbol) {
                    return Some((*symbol, reason));
                }
            }
            for &arg in type_args {
                if let Some(err) =
                    find_non_object_safe_interface_inner(types, symbols, arg, visited)
                {
                    return Some(err);
                }
            }
            None
        }
        Ty::Pointer { elem, .. } | Ty::Reference { elem, .. } | Ty::FixedArray { elem, .. } => {
            find_non_object_safe_interface_inner(types, symbols, *elem, visited)
        }
        Ty::Tuple(elems) => elems
            .iter()
            .find_map(|&e| find_non_object_safe_interface_inner(types, symbols, e, visited)),
        Ty::AnonymousStruct { fields, methods } => fields
            .iter()
            .find_map(|f| find_non_object_safe_interface_inner(types, symbols, f.ty, visited))
            .or_else(|| {
                methods.iter().find_map(|m| {
                    find_non_object_safe_interface_inner(types, symbols, m.sig, visited)
                })
            }),
        Ty::Function(func) => func
            .params
            .iter()
            .find_map(|p| find_non_object_safe_interface_inner(types, symbols, p.ty, visited))
            .or_else(|| find_non_object_safe_interface_inner(types, symbols, func.ret, visited))
            .or_else(|| {
                func.type_predicate.as_ref().and_then(|pred| {
                    find_non_object_safe_interface_inner(types, symbols, pred.target_ty, visited)
                })
            }),
        Ty::Primitive(_)
        | Ty::TypeParam { .. }
        | Ty::SelfType
        | Ty::IntLiteral(_)
        | Ty::TypeVar(_)
        | Ty::Error => None,
    }
}

/// Returns `true` if `Ty::SelfType` appears anywhere inside `ty_id`.
fn contains_self_type(types: &TypeInterner, ty_id: TyId) -> bool {
    if ty_id.is_dummy() {
        return false;
    }
    match types.get(ty_id) {
        Ty::SelfType => true,
        Ty::Pointer { elem, .. } | Ty::Reference { elem, .. } | Ty::FixedArray { elem, .. } => {
            contains_self_type(types, *elem)
        }
        Ty::Tuple(elems) => elems.iter().any(|&e| contains_self_type(types, e)),
        Ty::Named { type_args, .. } => type_args.iter().any(|&a| contains_self_type(types, a)),
        Ty::AnonymousStruct { fields, methods } => {
            fields.iter().any(|f| contains_self_type(types, f.ty))
                || methods.iter().any(|m| contains_self_type(types, m.sig))
        }
        Ty::Function(func) => {
            func.params.iter().any(|p| contains_self_type(types, p.ty))
                || contains_self_type(types, func.ret)
                || func
                    .type_predicate
                    .as_ref()
                    .is_some_and(|p| contains_self_type(types, p.target_ty))
        }
        Ty::Primitive(_)
        | Ty::TypeParam { .. }
        | Ty::IntLiteral(_)
        | Ty::TypeVar(_)
        | Ty::Error => false,
    }
}

/// Checks whether a member with `member_vis` owned by `member_owner` is accessible from `caller_owner`.
#[allow(clippy::too_many_arguments)]
pub fn is_member_accessible(
    types: &TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    member_vis: Visibility,
    member_owner: SymbolId,
    caller_owner: Option<SymbolId>,
    recv_ty: Option<TyId>,
    is_super_or_static: bool,
) -> bool {
    match member_vis {
        Visibility::Public | Visibility::ModulePrivate => true,
        Visibility::Private => caller_owner == Some(member_owner),
        Visibility::Protected => {
            let Some(cur_owner) = caller_owner else {
                return false;
            };
            if !is_subclass(types, symbols, prelude, cur_owner, member_owner) {
                return false;
            }
            if is_super_or_static {
                return true;
            }
            let Some(r_ty) = recv_ty else {
                return true;
            };
            let unwrapped = match types.get(r_ty) {
                Ty::Reference { elem, .. } => *elem,
                _ => r_ty,
            };
            match types.get(unwrapped) {
                Ty::Named { symbol: r_sym, .. } => {
                    is_subclass(types, symbols, prelude, *r_sym, cur_owner)
                }
                _ => false,
            }
        }
    }
}

/// Returns a human-readable label for a [`Visibility`] level.
#[inline]
pub const fn visibility_label(vis: Visibility) -> &'static str {
    match vis {
        Visibility::Public => "public",
        Visibility::Protected => "protected",
        Visibility::Private => "private",
        Visibility::ModulePrivate => "module-private",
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
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    _prelude: &PreludeSymbols,
    a: TyId,
    b: TyId,
) -> bool {
    if a == b {
        return is_class_ty(symbols, types, a);
    }
    if let (
        Ty::Named {
            symbol: sym_a,
            type_args: args_a,
        },
        Ty::Named {
            symbol: sym_b,
            type_args: args_b,
        },
    ) = (types.get(a).clone(), types.get(b).clone())
    {
        if !matches!(symbols.get(sym_a).kind, SymbolKind::Class { .. })
            || !matches!(symbols.get(sym_b).kind, SymbolKind::Class { .. })
        {
            return false;
        }
        let anc_a = collect_class_ancestors_mut(types, symbols, sym_a, &args_a);
        if anc_a
            .iter()
            .any(|(s, args)| *s == sym_b && args.as_slice() == args_b.as_slice())
        {
            return true;
        }
        let anc_b = collect_class_ancestors_mut(types, symbols, sym_b, &args_b);
        return anc_b
            .iter()
            .any(|(s, args)| *s == sym_a && args.as_slice() == args_a.as_slice());
    }
    false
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
    types: &mut TypeInterner,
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
    {
        return CastCheck::ForbiddenClassToRawptr;
    }

    // Object boxing/unboxing (C#-style: excludes void, never, second-class borrows, and raw pointers).
    if to == prelude.object_ty {
        return if matches!(
            types.get(from),
            Ty::Primitive(PrimitiveTy::Void | PrimitiveTy::Never | PrimitiveTy::Rawptr)
                | Ty::Pointer { .. }
        ) || prelude.is_second_class_borrow(types, from)
        {
            CastCheck::Disallowed
        } else {
            CastCheck::Allowed
        };
    }
    if from == prelude.object_ty {
        return if matches!(
            types.get(to),
            Ty::Primitive(PrimitiveTy::Void | PrimitiveTy::Never | PrimitiveTy::Rawptr)
                | Ty::Pointer { .. }
        ) || prelude.is_second_class_borrow(types, to)
        {
            CastCheck::Disallowed
        } else {
            CastCheck::Allowed
        };
    }

    // Dynamic interface casts (for object-safe interfaces; excludes void, never, borrows, raw pointers).
    if is_interface_ty(symbols, types, to) {
        let disallowed_src = matches!(
            types.get(from),
            Ty::Primitive(PrimitiveTy::Void | PrimitiveTy::Never | PrimitiveTy::Rawptr)
                | Ty::Pointer { .. }
        ) || prelude.is_second_class_borrow(types, from);
        if disallowed_src {
            return CastCheck::Disallowed;
        }
        if let Ty::Named { symbol, .. } = types.get(to) {
            if check_interface_object_safety(types, symbols, *symbol).is_err() {
                return CastCheck::Disallowed;
            }
        }
        return CastCheck::Allowed;
    }
    if is_interface_ty(symbols, types, from) {
        let disallowed_dst = matches!(
            types.get(to),
            Ty::Primitive(PrimitiveTy::Void | PrimitiveTy::Never | PrimitiveTy::Rawptr)
                | Ty::Pointer { .. }
        ) || prelude.is_second_class_borrow(types, to);
        return if disallowed_dst {
            CastCheck::Disallowed
        } else {
            CastCheck::Allowed
        };
    }

    match (types.get(from).clone(), types.get(to).clone()) {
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
            if b.is_integer() && is_numeric_only_enum(symbols, symbol) =>
        {
            CastCheck::Allowed
        }
        (Ty::Primitive(a), Ty::Named { symbol, .. })
            if a.is_integer() && is_numeric_only_enum(symbols, symbol) =>
        {
            CastCheck::Allowed
        }
        // Raw pointer <-> Raw pointer (including rawptr)
        (
            Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr),
            Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr),
        ) => CastCheck::Allowed,
        // Safe reference -> Raw pointer (`&arr as rawptr`, `&arr as *int`)
        (Ty::Reference { .. }, Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr)) => {
            CastCheck::Allowed
        }
        // Pointer-sized integer (size_t / isize) <-> Raw pointer
        (
            Ty::Primitive(PrimitiveTy::Usize | PrimitiveTy::Isize),
            Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr),
        )
        | (
            Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr),
            Ty::Primitive(PrimitiveTy::Usize | PrimitiveTy::Isize),
        ) => CastCheck::Allowed,
        // Class hierarchy upcast/downcast and invariant view upcasts (`T[] -> readonly T[]`, etc.)
        (
            Ty::Named {
                symbol: sub_sym,
                type_args: sub_args,
            },
            Ty::Named {
                symbol: base_sym,
                type_args: base_args,
            },
        ) if is_view_upcast(prelude, sub_sym, &sub_args, base_sym, &base_args)
            || is_class_hierarchy_related(types, symbols, prelude, from, to) =>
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
    let unwrapped = match types.get(recv_ty).clone() {
        Ty::Reference { elem, .. } => elem,
        _ => recv_ty,
    };
    lookup_instance_member_with_self(types, symbols, prelude, recv_ty, unwrapped, name)
}

/// Looks up an instance member on `recv_ty` while substituting any interface `Self` references with `self_ty`.
fn lookup_instance_member_with_self(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    recv_ty: TyId,
    self_ty: TyId,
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
    // - TypeParam: inspect constraint bound (`T extends Bound`), falling back to Object.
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
                if prelude.is_second_class_borrow(types, unwrapped) {
                    None
                } else {
                    lookup_object_fallback_member(symbols, prelude, name)
                }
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
                            let ty = substitute_interface_member_ty(
                                types,
                                symbols,
                                iface_sym,
                                &iface_args,
                                self_ty,
                                resolved.ty,
                            );
                            return Some(ResolvedMember { ty, ..resolved });
                        }
                    }
                }
                lookup_object_fallback_member(symbols, prelude, name)
            }
            _ => None,
        },
        Ty::TypeParam { symbol, .. } => {
            if let SymbolKind::TypeParam {
                constraint: Some(bound),
                ..
            } = symbols.get(symbol).kind
            {
                if let Some(mut resolved) =
                    lookup_instance_member_with_self(types, symbols, prelude, bound, self_ty, name)
                {
                    if contains_self_type(types, resolved.ty) {
                        let empty = HashMap::new();
                        resolved.ty =
                            substitute_type_with_self(types, resolved.ty, &empty, Some(self_ty));
                    }
                    return Some(resolved);
                }
            }
            lookup_object_fallback_member(symbols, prelude, name)
        }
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
            let array_method_sym = match name {
                "slice" => Some(prelude.array_slice),
                "asSpan" => Some(prelude.array_as_span),
                "asReadonlySpan" => Some(prelude.array_as_readonly_span),
                _ => None,
            };
            if let Some(method_sym) = array_method_sym {
                let raw_ty = symbols.get(method_sym).ty.unwrap_or_else(|| types.error());
                let ty = substitute_owner_type_args(types, symbols, prelude.array, &[elem], raw_ty);
                return Some(ResolvedMember {
                    symbol: method_sym,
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
        Ty::IntLiteral(_) => lookup_object_fallback_member(symbols, prelude, name),
        Ty::Pointer { .. }
        | Ty::Reference { .. }
        | Ty::SelfType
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
    substitute_owner_type_args_with_self(types, symbols, owner_sym, type_args, None, raw_ty)
}

/// Substitutes `owner_sym`'s generic type parameters with `type_args` and optional `Self` with `self_ty` in `raw_ty`.
pub fn substitute_owner_type_args_with_self(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    owner_sym: SymbolId,
    type_args: &[TyId],
    self_ty: Option<TyId>,
    raw_ty: TyId,
) -> TyId {
    if raw_ty.is_dummy() {
        return raw_ty;
    }
    let needs_self = self_ty.is_some() && contains_self_type(types, raw_ty);
    if type_args.is_empty() && !needs_self {
        return raw_ty;
    }
    let type_params: &[SymbolId] = match &symbols.get(owner_sym).kind {
        SymbolKind::Struct { type_params, .. }
        | SymbolKind::Class { type_params, .. }
        | SymbolKind::Interface { type_params, .. }
        | SymbolKind::Enum { type_params, .. } => type_params.as_slice(),
        _ => &[],
    };
    let mut subst = HashMap::with_capacity(type_params.len());
    for (&tp_id, &arg_ty) in type_params.iter().zip(type_args.iter()) {
        subst.insert(tp_id, arg_ty);
    }
    if subst.is_empty() && !needs_self {
        return raw_ty;
    }
    substitute_type_with_self(types, raw_ty, &subst, self_ty)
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

/// Returns `true` if `(sub_sym, sub_args)` is an invariant mutable-to-readonly view upcast.
fn is_view_upcast(
    prelude: &PreludeSymbols,
    sub_sym: SymbolId,
    sub_args: &[TyId],
    base_sym: SymbolId,
    base_args: &[TyId],
) -> bool {
    let matches_pair = (sub_sym == prelude.array && base_sym == prelude.readonly_array)
        || (sub_sym == prelude.map && base_sym == prelude.readonly_map)
        || (sub_sym == prelude.span && base_sym == prelude.readonly_span);
    matches_pair && sub_args == base_args
}

/// Checks whether `(sub_sym, sub_args)` is a nominal subtype of `(base_sym, base_args)`.
fn is_class_subtype_ty(
    types: &mut TypeInterner,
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

    let ancestors = collect_class_ancestors_mut(types, symbols, sub_sym, sub_args);
    ancestors
        .into_iter()
        .any(|(sym, args)| sym == base_sym && args.as_slice() == base_args)
}

/// Collects `(symbol, type_args)` pairs along the class inheritance chain using `TypeInterner`.
pub(crate) fn collect_class_ancestors_mut(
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
    let mut queue = std::collections::VecDeque::from([(start_sym, start_args.to_vec())]);

    while let Some((sym, args)) = queue.pop_front() {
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
                queue.push_back((*symbol, type_args.clone()));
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

/// Returns `true` if `ty` denotes a `class` type.
fn is_class_ty(symbols: &SymbolTable, types: &TypeInterner, ty: TyId) -> bool {
    match types.get(ty) {
        Ty::Named { symbol, .. } => matches!(symbols.get(*symbol).kind, SymbolKind::Class { .. }),
        _ => false,
    }
}

/// Returns `true` if `ty` denotes an `interface` type.
fn is_interface_ty(symbols: &SymbolTable, types: &TypeInterner, ty: TyId) -> bool {
    match types.get(ty) {
        Ty::Named { symbol, .. } => {
            matches!(symbols.get(*symbol).kind, SymbolKind::Interface { .. })
        }
        _ => false,
    }
}

/// Returns `true` if `sym` is a numeric-only `enum` declaration without payloads.
fn is_numeric_only_enum(symbols: &SymbolTable, sym: SymbolId) -> bool {
    numeric_enum_tag_type(symbols, sym).is_some()
}

/// Validates that concrete `arg_tys` satisfy every `T extends Bound` constraint in `type_params`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_generic_bounds(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    diagnostics: &mut DiagnosticBag,
    file_id: FileId,
    owner_name: &str,
    type_params: &[SymbolId],
    arg_tys: &[TyId],
    span: Span,
) {
    if type_params.is_empty() || arg_tys.is_empty() {
        return;
    }
    let mut subst = HashMap::with_capacity(type_params.len());
    for (&tp_id, &arg_ty) in type_params.iter().zip(arg_tys.iter()) {
        subst.insert(tp_id, arg_ty);
    }

    for (&tp_id, &arg_ty) in type_params.iter().zip(arg_tys.iter()) {
        if arg_ty.is_dummy() || types.is_error(arg_ty) {
            continue;
        }
        let tp_sym = symbols.get(tp_id);
        let SymbolKind::TypeParam {
            constraint: Some(raw_bound),
            ..
        } = tp_sym.kind
        else {
            continue;
        };
        if raw_bound.is_dummy() || types.is_error(raw_bound) {
            continue;
        }
        let bound_ty = substitute_type(types, raw_bound, &subst);
        if types.is_error(bound_ty) {
            continue;
        }
        if !is_assignable(types, symbols, prelude, arg_ty, bound_ty) {
            let arg_str = types.format_ty(arg_ty, symbols);
            let bound_str = types.format_ty(bound_ty, symbols);
            let mut diag = diagnostic::generic_argument_error(
                file_id,
                span,
                format!(
                    "Type `{}` does not satisfy constraint `{}` for type parameter `{}` of `{}`",
                    arg_str, bound_str, tp_sym.name, owner_name
                ),
            );
            if let Ty::Named {
                symbol: iface_sym,
                type_args: iface_args,
            } = types.get(bound_ty).clone()
            {
                if matches!(symbols.get(iface_sym).kind, SymbolKind::Interface { .. }) {
                    if let Err(reasons) = check_interface_conformance(
                        types,
                        symbols,
                        prelude,
                        arg_ty,
                        iface_sym,
                        &iface_args,
                    ) {
                        for reason in reasons.into_iter().take(2) {
                            diag = diag.with_note(reason);
                        }
                    }
                }
            }
            diagnostics.push(diag);
        }
    }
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
