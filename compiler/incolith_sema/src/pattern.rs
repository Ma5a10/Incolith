// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Pattern matching (`switch` statements and expressions), Maranget exhaustiveness
//! and reachability checking (`E3004` / `W1002`), and tuple/object destructuring.

use std::collections::{HashMap, HashSet};

use incolith_ast::{
    BindingTarget, Expr, Ident, LiteralKind, LiteralSign, NodeId, ObjectMatchProp,
    ObjectPatternProp, Pattern, PatternKind, Span, StructFieldPattern, SwitchCase, SwitchExprArm,
    SwitchStmt, TuplePatternElement, TypeName, VarModifier,
};

use crate::check_stmt::Pass3Checker;
use crate::diagnostic;
use crate::model::Resolution;
use crate::resolve::{int_range, substitute_type};
use crate::subtype;
use crate::symbol::{
    BindingKind, ScopeKind, Symbol, SymbolId, SymbolKind, SymbolTable, Visibility,
};
use crate::types::{AnonFieldTy, PrimitiveTy, Ty, TyId, TypeInterner};

/// Maximum recursion depth for Maranget pattern-matrix usefulness analysis.
const MAX_MARANGET_DEPTH: usize = 64;

/// Maximum fixed-size array length expanded as a finite product constructor in Maranget analysis.
const MAX_EXHAUSTIVE_FIXED_LEN: u64 = 32;

/// Controls whether destructuring bindings declare new symbols or fill Pass-1 pre-collected symbols.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct BindingMode {
    pub kind: BindingKind,
    pub already_collected: bool,
}

impl BindingMode {
    /// Mode for local `let`/`const` declarations and `for..of`/`for..in` targets.
    #[inline]
    pub const fn local(modifier: VarModifier) -> Self {
        let kind = match modifier {
            VarModifier::Let => BindingKind::Let,
            VarModifier::Const => BindingKind::Const,
        };
        Self {
            kind,
            already_collected: false,
        }
    }

    /// Mode for top-level `let`/`const` declarations collected during Pass 1.
    #[inline]
    pub const fn top_level(modifier: VarModifier) -> Self {
        let kind = match modifier {
            VarModifier::Let => BindingKind::Let,
            VarModifier::Const => BindingKind::Const,
        };
        Self {
            kind,
            already_collected: true,
        }
    }

    /// Mode for function, method, constructor, or arrow-function destructured parameters.
    #[inline]
    pub const fn param(already_collected: bool) -> Self {
        Self {
            kind: BindingKind::Param,
            already_collected,
        }
    }
}

/// Resolved object property descriptor returned when destructuring or matching a field.
struct ResolvedObjProp {
    ty: TyId,
    is_optional: bool,
}

/// Internal simplified pattern representation consumed by the Maranget usefulness matrix.
#[derive(Debug, Clone, PartialEq, Eq)]
enum MatPat {
    /// Matches every value of the column type without failing.
    Wild,
    /// Matches a specific constructor with recursively checked sub-patterns.
    Ctor { ctor: Ctor, args: Vec<MatPat> },
}

/// Pattern constructor discriminant used by Maranget exhaustiveness/reachability analysis.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Ctor {
    /// Boolean literal constructor (`true` or `false`).
    Bool(bool),
    /// Signed/unsigned integer literal constructor normalized to `i128`.
    IntLit(i128),
    /// Floating-point literal constructor keyed by canonical IEEE-754 bit pattern.
    FloatLit(u64),
    /// Unicode scalar literal constructor.
    CharLit(char),
    /// String literal constructor.
    StrLit(String),
    /// Null-pointer literal constructor on raw pointers.
    NullPtr,
    /// Nominal enum variant (including `Option<T>` and `Result<T, E>`).
    EnumVariant {
        enum_sym: SymbolId,
        variant_idx: u32,
        arity: usize,
    },
    /// Fixed-arity irrefutable product (tuple, anonymous struct, `struct`, or small `T[N]`).
    Product { arity: usize },
    /// Refutable constructor whose domain is open or conservatively unenumerated (never exhausts).
    Opaque,
}

/// Collects all bound variable identifier names appearing anywhere inside `target`.
pub(crate) fn collect_target_binding_names(target: &BindingTarget, out: &mut Vec<String>) {
    match target {
        BindingTarget::Ident(ident) => out.push(ident.as_str().to_string()),
        BindingTarget::Wildcard(_) => {}
        BindingTarget::Tuple { elements, .. } => {
            for elem in elements {
                collect_pattern_binding_names(&elem.pattern, out);
            }
        }
        BindingTarget::Object { props, .. } => {
            for prop in props {
                match prop {
                    ObjectPatternProp::Property { name, target, .. } => {
                        if let Some(sub) = target {
                            collect_target_binding_names(sub, out);
                        } else {
                            out.push(name.as_str().to_string());
                        }
                    }
                    ObjectPatternProp::Rest { target, .. } => {
                        out.push(target.as_str().to_string());
                    }
                }
            }
        }
    }
}

/// Collects all bound variable identifier names appearing anywhere inside `pattern`.
pub(crate) fn collect_pattern_binding_names(pattern: &Pattern, out: &mut Vec<String>) {
    match &pattern.kind {
        PatternKind::Var { name, .. } => out.push(name.as_str().to_string()),
        PatternKind::Tuple(elements) => {
            for elem in elements {
                collect_pattern_binding_names(&elem.pattern, out);
            }
        }
        PatternKind::Object(props) => {
            for prop in props {
                match prop {
                    ObjectMatchProp::Field { pattern, .. } => {
                        collect_pattern_binding_names(pattern, out);
                    }
                    ObjectMatchProp::Binding { name, .. } => {
                        out.push(name.as_str().to_string());
                    }
                    ObjectMatchProp::Rest { target, .. } => {
                        if let Some(ident) = target {
                            out.push(ident.as_str().to_string());
                        }
                    }
                }
            }
        }
        PatternKind::Struct { fields, .. } => {
            for field in fields {
                match field {
                    StructFieldPattern::Field { pattern, .. } => {
                        collect_pattern_binding_names(pattern, out);
                    }
                    StructFieldPattern::Binding { name, .. } => {
                        out.push(name.as_str().to_string());
                    }
                    StructFieldPattern::Rest(_) => {}
                }
            }
        }
        PatternKind::Variant { payload, .. } => {
            for sub in payload {
                collect_pattern_binding_names(sub, out);
            }
        }
        PatternKind::Wildcard | PatternKind::Literal(_) | PatternKind::Error => {}
    }
}

/// Collects `(name, span)` pairs for all bound identifiers inside `target` (used for progressive default scopes).
pub(crate) fn collect_target_binding_spans(target: &BindingTarget, out: &mut Vec<(String, Span)>) {
    match target {
        BindingTarget::Ident(ident) => out.push((ident.as_str().to_string(), ident.span)),
        BindingTarget::Wildcard(_) => {}
        BindingTarget::Tuple { elements, .. } => {
            for elem in elements {
                collect_pattern_binding_spans(&elem.pattern, out);
            }
        }
        BindingTarget::Object { props, .. } => {
            for prop in props {
                match prop {
                    ObjectPatternProp::Property { name, target, .. } => {
                        if let Some(sub) = target {
                            collect_target_binding_spans(sub, out);
                        } else {
                            out.push((name.as_str().to_string(), name.span));
                        }
                    }
                    ObjectPatternProp::Rest { target, .. } => {
                        out.push((target.as_str().to_string(), target.span));
                    }
                }
            }
        }
    }
}

/// Collects `(name, span)` pairs for all bound identifiers inside `pattern`.
pub(crate) fn collect_pattern_binding_spans(pattern: &Pattern, out: &mut Vec<(String, Span)>) {
    match &pattern.kind {
        PatternKind::Var { name, .. } => out.push((name.as_str().to_string(), name.span)),
        PatternKind::Tuple(elements) => {
            for elem in elements {
                collect_pattern_binding_spans(&elem.pattern, out);
            }
        }
        PatternKind::Object(props) => {
            for prop in props {
                match prop {
                    ObjectMatchProp::Field { pattern, .. } => {
                        collect_pattern_binding_spans(pattern, out);
                    }
                    ObjectMatchProp::Binding { name, .. } => {
                        out.push((name.as_str().to_string(), name.span));
                    }
                    ObjectMatchProp::Rest { target, .. } => {
                        if let Some(ident) = target {
                            out.push((ident.as_str().to_string(), ident.span));
                        }
                    }
                }
            }
        }
        PatternKind::Struct { fields, .. } => {
            for field in fields {
                match field {
                    StructFieldPattern::Field { pattern, .. } => {
                        collect_pattern_binding_spans(pattern, out);
                    }
                    StructFieldPattern::Binding { name, .. } => {
                        out.push((name.as_str().to_string(), name.span));
                    }
                    StructFieldPattern::Rest(_) => {}
                }
            }
        }
        PatternKind::Variant { payload, .. } => {
            for sub in payload {
                collect_pattern_binding_spans(sub, out);
            }
        }
        PatternKind::Wildcard | PatternKind::Literal(_) | PatternKind::Error => {}
    }
}

/// Strips an outer `&T` or `&const T` reference layer for pattern/destructuring inspection.
#[inline]
fn unwrap_ref(types: &TypeInterner, ty: TyId) -> TyId {
    match types.get(ty) {
        Ty::Reference { elem, .. } => *elem,
        _ => ty,
    }
}

/// Returns the canonical name of a single-segment type name, or a `::`/`.`-joined label.
fn format_type_name(name: &TypeName) -> String {
    name.parts
        .iter()
        .map(Ident::as_str)
        .collect::<Vec<_>>()
        .join(".")
}

impl<'a, 'ast> Pass3Checker<'a, 'ast> {
    // =========================================================================
    // 1. Destructuring Engine (Variables, Parameters, Top-Level, `for..of`)
    // =========================================================================

    /// Binds all variables inside a destructuring `BindingTarget` according to `mode`.
    pub(crate) fn bind_destructuring_target(
        &mut self,
        target: &'ast BindingTarget,
        ty: TyId,
        mode: BindingMode,
    ) {
        match target {
            BindingTarget::Ident(ident) => {
                self.bind_single_var_ident(ident, ty, mode);
            }
            BindingTarget::Wildcard(_) => {}
            BindingTarget::Tuple { elements, span } => {
                self.bind_tuple_elements(elements, *span, ty, mode);
            }
            BindingTarget::Object { props, span } => {
                self.bind_object_props(props, *span, ty, mode);
            }
        }
    }

    /// Binds a single identifier onto either a Pass-1 pre-collected symbol or a new local symbol.
    pub(crate) fn bind_single_var_ident(
        &mut self,
        ident: &'ast Ident,
        ty: TyId,
        mode: BindingMode,
    ) {
        if mode.already_collected {
            if let Some(sym_id) = self.module.span_symbol(ident.span) {
                self.symbols.get_mut(sym_id).ty = Some(ty);
                self.state.infer.track_symbol(sym_id);
            }
            return;
        }
        let sym = Symbol::new(
            ident.as_str(),
            SymbolKind::Variable {
                binding: mode.kind,
                is_global: false,
            },
            self.module.module_id,
            self.file_id,
            ident.span,
            Visibility::ModulePrivate,
        )
        .with_ty(ty);
        match self.symbols.declare(self.state.current_scope, sym) {
            Ok(sym_id) => {
                self.module.set_span_symbol(ident.span, sym_id);
                self.state.infer.track_symbol(sym_id);
            }
            Err(err) => {
                let prev = self.symbols.get(err.existing);
                self.diagnostics.push(diagnostic::duplicate_definition(
                    self.file_id,
                    ident.span,
                    ident.as_str(),
                    prev.file_id,
                    prev.span,
                ));
            }
        }
    }

    /// Binds positional elements (including at most one `...rest`) of a tuple destructuring pattern.
    fn bind_tuple_elements(
        &mut self,
        elements: &'ast [TuplePatternElement],
        span: Span,
        source_ty: TyId,
        mode: BindingMode,
    ) {
        let resolved = self.state.infer.resolve_shallow(self.types, source_ty);
        let unwrapped = unwrap_ref(self.types, resolved);
        let rest_positions: Vec<usize> = elements
            .iter()
            .enumerate()
            .filter_map(|(i, el)| el.is_rest.then_some(i))
            .collect();

        if rest_positions.len() > 1 {
            for &pos in &rest_positions[1..] {
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    elements[pos].span,
                    "At most one `...rest` element is allowed in a tuple pattern",
                ));
            }
        }
        let rest_idx = rest_positions.first().copied();

        // Dispatch across tuple, fixed-size array, and dynamic array/span element layouts.
        match self.types.get(unwrapped).clone() {
            Ty::Tuple(elem_tys) => {
                self.check_tuple_pattern_len(
                    span,
                    resolved,
                    elements.len(),
                    rest_idx,
                    elem_tys.len(),
                );
                let total = elem_tys.len();
                for (idx, el) in elements.iter().enumerate() {
                    let elem_ty = match rest_idx {
                        None => elem_tys
                            .get(idx)
                            .copied()
                            .unwrap_or_else(|| self.types.error()),
                        Some(ri) if idx < ri => elem_tys
                            .get(idx)
                            .copied()
                            .unwrap_or_else(|| self.types.error()),
                        Some(ri) if idx == ri => {
                            let after = elements.len().saturating_sub(ri + 1);
                            if ri + after <= total {
                                self.types
                                    .intern_tuple(elem_tys[ri..total - after].to_vec())
                            } else {
                                self.types.error()
                            }
                        }
                        Some(_) => {
                            let dist_from_end = elements.len() - idx;
                            total
                                .checked_sub(dist_from_end)
                                .and_then(|pos| elem_tys.get(pos).copied())
                                .unwrap_or_else(|| self.types.error())
                        }
                    };
                    self.bind_destructuring_pattern(&el.pattern, elem_ty, mode);
                }
            }
            Ty::FixedArray { elem, len } => {
                let total = len as usize;
                self.check_tuple_pattern_len(span, resolved, elements.len(), rest_idx, total);
                for (idx, el) in elements.iter().enumerate() {
                    let elem_ty = if rest_idx == Some(idx) {
                        let fixed_count = elements.len().saturating_sub(1);
                        let rem = total.saturating_sub(fixed_count);
                        if rem >= 1 {
                            self.types.intern_fixed_array(elem, rem as u64)
                        } else {
                            self.prelude.array_ty(self.types, elem)
                        }
                    } else {
                        elem
                    };
                    self.bind_destructuring_pattern(&el.pattern, elem_ty, mode);
                }
            }
            Ty::Error => {
                for el in elements {
                    self.bind_destructuring_pattern(&el.pattern, self.types.error(), mode);
                }
            }
            _ => {
                if let Some((elem_ty, rest_ty)) = self.extract_seq_pattern_types(unwrapped) {
                    for (idx, el) in elements.iter().enumerate() {
                        let ty = if rest_idx == Some(idx) {
                            rest_ty
                        } else {
                            elem_ty
                        };
                        self.bind_destructuring_pattern(&el.pattern, ty, mode);
                    }
                    return;
                }
                let found = self.types.format_ty(resolved, self.symbols);
                self.diagnostics.push(diagnostic::type_mismatch(
                    self.file_id,
                    span,
                    &format!("tuple of {} element(s)", elements.len()),
                    &found,
                ));
                for el in elements {
                    self.bind_destructuring_pattern(&el.pattern, self.types.error(), mode);
                }
            }
        }
    }

    /// Validates tuple/fixed-array destructuring arity against optional `...rest` position.
    fn check_tuple_pattern_len(
        &mut self,
        span: Span,
        source_ty: TyId,
        pat_len: usize,
        rest_idx: Option<usize>,
        actual_len: usize,
    ) {
        let ok = match rest_idx {
            None => pat_len == actual_len,
            Some(_) => pat_len.saturating_sub(1) <= actual_len,
        };
        if !ok {
            let found = self.types.format_ty(source_ty, self.symbols);
            let expected = if rest_idx.is_some() {
                format!("tuple of at least {} element(s)", pat_len.saturating_sub(1))
            } else {
                format!("tuple of {} element(s)", pat_len)
            };
            self.diagnostics.push(diagnostic::type_mismatch(
                self.file_id,
                span,
                &expected,
                &found,
            ));
        }
    }

    /// Recursively binds a pattern node inside a tuple destructuring target.
    fn bind_destructuring_pattern(&mut self, pattern: &'ast Pattern, ty: TyId, mode: BindingMode) {
        match &pattern.kind {
            PatternKind::Wildcard | PatternKind::Error => {}
            PatternKind::Var {
                modifier: pat_mod,
                name,
            } => {
                let eff_mode = match pat_mod {
                    Some(VarModifier::Let) => BindingMode {
                        kind: BindingKind::Let,
                        already_collected: mode.already_collected,
                    },
                    Some(VarModifier::Const) => BindingMode {
                        kind: BindingKind::Const,
                        already_collected: mode.already_collected,
                    },
                    None => mode,
                };
                self.bind_single_var_ident(name, ty, eff_mode);
            }
            PatternKind::Tuple(sub_elems) => {
                self.bind_tuple_elements(sub_elems, pattern.span, ty, mode);
            }
            PatternKind::Object(props) => {
                self.bind_object_match_props_as_destructure(props, pattern.span, ty, mode);
            }
            _ => {
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    pattern.span,
                    "Unsupported pattern in destructuring declaration",
                ));
            }
        }
    }

    /// Binds properties of an object destructuring declaration (`let { a, b: c = 10, ...rest } = x`).
    fn bind_object_props(
        &mut self,
        props: &'ast [ObjectPatternProp],
        span: Span,
        source_ty: TyId,
        mode: BindingMode,
    ) {
        let resolved = self.state.infer.resolve_shallow(self.types, source_ty);
        let unwrapped = unwrap_ref(self.types, resolved);
        let mut extracted_names = HashSet::new();
        let mut seen_rest = false;

        // Validate source type upfront for non-error, non-destructurable primitives.
        if !self.is_object_destructurable(unwrapped, span, resolved) {
            for prop in props {
                match prop {
                    ObjectPatternProp::Property { name, target, .. } => {
                        if let Some(sub) = target {
                            self.bind_destructuring_target(sub, self.types.error(), mode);
                        } else {
                            self.bind_single_var_ident(name, self.types.error(), mode);
                        }
                    }
                    ObjectPatternProp::Rest { target, .. } => {
                        self.bind_single_var_ident(target, self.types.error(), mode);
                    }
                }
            }
            return;
        }

        for (idx, prop) in props.iter().enumerate() {
            match prop {
                ObjectPatternProp::Property {
                    name,
                    target,
                    default,
                    span: prop_span,
                } => {
                    if seen_rest {
                        self.diagnostics.push(diagnostic::invalid_declaration(
                            self.file_id,
                            *prop_span,
                            "Rest element `...` must be the last property in an object destructuring pattern",
                        ));
                    }
                    extracted_names.insert(name.as_str().to_string());
                    let resolved_prop =
                        self.resolve_object_pattern_prop(unwrapped, name.as_str(), name.span);
                    let raw_ty = resolved_prop
                        .as_ref()
                        .map_or_else(|| self.types.error(), |p| p.ty);
                    let is_opt = resolved_prop.as_ref().is_some_and(|p| p.is_optional);
                    let final_ty = if let Some(def_expr) = default {
                        self.apply_destructuring_default(raw_ty, is_opt, def_expr)
                    } else {
                        raw_ty
                    };

                    if let Some(sub_target) = target {
                        self.bind_destructuring_target(sub_target, final_ty, mode);
                    } else {
                        self.bind_single_var_ident(name, final_ty, mode);
                    }
                }
                ObjectPatternProp::Rest {
                    target,
                    span: rest_span,
                } => {
                    if seen_rest {
                        self.diagnostics.push(diagnostic::invalid_declaration(
                            self.file_id,
                            *rest_span,
                            "At most one `...rest` property is allowed in an object destructuring pattern",
                        ));
                        self.bind_single_var_ident(target, self.types.error(), mode);
                        continue;
                    }
                    seen_rest = true;
                    if idx + 1 < props.len() {
                        self.diagnostics.push(diagnostic::invalid_declaration(
                            self.file_id,
                            *rest_span,
                            "Rest element `...` must be the last property in an object destructuring pattern",
                        ));
                    }
                    let rest_ty =
                        self.resolve_object_rest_ty(unwrapped, &extracted_names, *rest_span);
                    self.bind_single_var_ident(target, rest_ty, mode);
                }
            }
        }
    }

    /// Binds nested object match properties encountered inside a tuple destructuring target.
    fn bind_object_match_props_as_destructure(
        &mut self,
        props: &'ast [ObjectMatchProp],
        span: Span,
        source_ty: TyId,
        mode: BindingMode,
    ) {
        let resolved = self.state.infer.resolve_shallow(self.types, source_ty);
        let unwrapped = unwrap_ref(self.types, resolved);
        let mut extracted_names = HashSet::new();
        let mut seen_rest = false;

        if !self.is_object_destructurable(unwrapped, span, resolved) {
            return;
        }

        for (idx, prop) in props.iter().enumerate() {
            match prop {
                ObjectMatchProp::Field {
                    name,
                    pattern,
                    default,
                    span: prop_span,
                } => {
                    if seen_rest {
                        self.diagnostics.push(diagnostic::invalid_declaration(
                            self.file_id,
                            *prop_span,
                            "Rest element `...` must be the last property in an object pattern",
                        ));
                    }
                    extracted_names.insert(name.as_str().to_string());
                    let resolved_prop =
                        self.resolve_object_pattern_prop(unwrapped, name.as_str(), name.span);
                    let raw_ty = resolved_prop
                        .as_ref()
                        .map_or_else(|| self.types.error(), |p| p.ty);
                    let is_opt = resolved_prop.as_ref().is_some_and(|p| p.is_optional);
                    let final_ty = if let Some(def_expr) = default {
                        self.apply_destructuring_default(raw_ty, is_opt, def_expr)
                    } else {
                        raw_ty
                    };
                    self.bind_destructuring_pattern(pattern, final_ty, mode);
                }
                ObjectMatchProp::Binding {
                    modifier: pat_mod,
                    name,
                    default,
                    span: prop_span,
                } => {
                    if seen_rest {
                        self.diagnostics.push(diagnostic::invalid_declaration(
                            self.file_id,
                            *prop_span,
                            "Rest element `...` must be the last property in an object pattern",
                        ));
                    }
                    extracted_names.insert(name.as_str().to_string());
                    let resolved_prop =
                        self.resolve_object_pattern_prop(unwrapped, name.as_str(), name.span);
                    let raw_ty = resolved_prop
                        .as_ref()
                        .map_or_else(|| self.types.error(), |p| p.ty);
                    let is_opt = resolved_prop.as_ref().is_some_and(|p| p.is_optional);
                    let final_ty = if let Some(def_expr) = default {
                        self.apply_destructuring_default(raw_ty, is_opt, def_expr)
                    } else {
                        raw_ty
                    };
                    let eff_mode = match pat_mod {
                        Some(VarModifier::Let) => BindingMode {
                            kind: BindingKind::Let,
                            already_collected: mode.already_collected,
                        },
                        Some(VarModifier::Const) => BindingMode {
                            kind: BindingKind::Const,
                            already_collected: mode.already_collected,
                        },
                        None => mode,
                    };
                    self.bind_single_var_ident(name, final_ty, eff_mode);
                }
                ObjectMatchProp::Rest {
                    target,
                    span: rest_span,
                } => {
                    if seen_rest {
                        self.diagnostics.push(diagnostic::invalid_declaration(
                            self.file_id,
                            *rest_span,
                            "At most one `...rest` property is allowed in an object pattern",
                        ));
                        continue;
                    }
                    seen_rest = true;
                    if idx + 1 < props.len() {
                        self.diagnostics.push(diagnostic::invalid_declaration(
                            self.file_id,
                            *rest_span,
                            "Rest element `...` must be the last property in an object pattern",
                        ));
                    }
                    if let Some(rest_ident) = target {
                        let rest_ty =
                            self.resolve_object_rest_ty(unwrapped, &extracted_names, *rest_span);
                        self.bind_single_var_ident(rest_ident, rest_ty, mode);
                    }
                }
            }
        }
    }

    /// Returns `true` when `unwrapped` supports object property destructuring; emits `E2005` otherwise.
    fn is_object_destructurable(&mut self, unwrapped: TyId, span: Span, display_ty: TyId) -> bool {
        if self.types.is_error(unwrapped) {
            return false;
        }
        if matches!(self.types.get(unwrapped), Ty::AnonymousStruct { .. }) {
            return true;
        }
        if self
            .prelude
            .as_map(self.types, unwrapped)
            .or_else(|| self.prelude.as_readonly_map(self.types, unwrapped))
            .is_some()
        {
            return true;
        }
        if let Ty::Named { symbol, .. } = self.types.get(unwrapped) {
            if matches!(
                self.symbols.get(*symbol).kind,
                SymbolKind::Struct { .. } | SymbolKind::Class { .. } | SymbolKind::Interface { .. }
            ) {
                return true;
            }
        }
        let found = self.types.format_ty(display_ty, self.symbols);
        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
            self.file_id,
            span,
            format!("Cannot destructure object properties from type `{}`", found),
        ));
        false
    }

    /// Resolves a single property type and optionality for object destructuring or matching.
    fn resolve_object_pattern_prop(
        &mut self,
        unwrapped: TyId,
        prop_name: &str,
        span: Span,
    ) -> Option<ResolvedObjProp> {
        if self.types.is_error(unwrapped) {
            return None;
        }

        if let Ty::AnonymousStruct { fields, .. } = self.types.get(unwrapped).clone() {
            if let Some(field) = fields.iter().find(|f| f.name == prop_name) {
                return Some(ResolvedObjProp {
                    ty: field.ty,
                    is_optional: field.is_optional,
                });
            }
            let ty_str = self.types.format_ty(unwrapped, self.symbols);
            self.diagnostics.push(diagnostic::undefined_member(
                self.file_id,
                span,
                &ty_str,
                prop_name,
            ));
            return None;
        }

        if let Some((key_ty, val_ty)) = self
            .prelude
            .as_map(self.types, unwrapped)
            .or_else(|| self.prelude.as_readonly_map(self.types, unwrapped))
        {
            let resolved_key = self.state.infer.resolve_shallow(self.types, key_ty);
            if !self.types.is_error(resolved_key) && resolved_key != self.types.string() {
                let key_str = self.types.format_ty(resolved_key, self.symbols);
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    span,
                    format!(
                        "Object destructuring on `Map` requires `string` keys, found `{}`",
                        key_str
                    ),
                ));
                return None;
            }
            return Some(ResolvedObjProp {
                ty: self.prelude.option_ty(self.types, val_ty),
                is_optional: true,
            });
        }

        let Some(found) = subtype::lookup_instance_member(
            self.types,
            self.symbols,
            self.prelude,
            unwrapped,
            prop_name,
        ) else {
            let ty_str = self.types.format_ty(unwrapped, self.symbols);
            self.diagnostics.push(diagnostic::undefined_member(
                self.file_id,
                span,
                &ty_str,
                prop_name,
            ));
            return None;
        };

        if found.is_static {
            let ty_str = self.types.format_ty(unwrapped, self.symbols);
            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                self.file_id,
                span,
                format!(
                    "Cannot destructure static member `{}` from an instance of `{}`",
                    prop_name, ty_str
                ),
            ));
            return None;
        }

        self.module.set_span_symbol(span, found.symbol);
        self.check_symbol_visibility(
            found.symbol,
            found.owner,
            prop_name,
            span,
            Some(unwrapped),
            false,
        );

        let sym_kind = self.symbols.get(found.symbol).kind.clone();
        match sym_kind {
            SymbolKind::Field { is_optional, .. } => {
                let ty = if found.ty.is_dummy() {
                    self.ensure_var_or_field_typed(found.symbol, span)
                } else {
                    found.ty
                };
                Some(ResolvedObjProp { ty, is_optional })
            }
            SymbolKind::Accessor {
                getter: Some(getter_id),
                ..
            } => {
                let ty = if found.ty.is_dummy() {
                    self.ensure_fn_return_resolved(getter_id, span)
                } else {
                    found.ty
                };
                Some(ResolvedObjProp {
                    ty,
                    is_optional: false,
                })
            }
            SymbolKind::Accessor { getter: None, .. } => {
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    span,
                    format!(
                        "Cannot destructure write-only setter property `{}`",
                        prop_name
                    ),
                ));
                None
            }
            _ => {
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    span,
                    format!("Cannot destructure non-field member `{}`", prop_name),
                ));
                None
            }
        }
    }

    /// Validates a destructuring property default (`= expr`), allowing it only on `Option<T>` or optional properties.
    fn apply_destructuring_default(
        &mut self,
        prop_ty: TyId,
        is_optional: bool,
        def_expr: &'ast Expr,
    ) -> TyId {
        let resolved = self.state.infer.resolve_shallow(self.types, prop_ty);
        if self.types.is_error(resolved) {
            self.synth_expr(def_expr);
            return resolved;
        }
        if let Some(inner) = self.prelude.as_option(self.types, resolved) {
            self.check_expr(def_expr, inner);
            return inner;
        }
        if is_optional {
            self.check_expr(def_expr, resolved);
            return resolved;
        }
        let ty_str = self.types.format_ty(resolved, self.symbols);
        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
            self.file_id,
            def_expr.span,
            format!(
                "Default value in destructuring is only allowed for `Option<T>` or optional properties, found `{}`",
                ty_str
            ),
        ));
        self.synth_expr(def_expr);
        resolved
    }

    /// Computes the type of `...rest` inside an object destructuring or match pattern.
    fn resolve_object_rest_ty(
        &mut self,
        unwrapped: TyId,
        extracted: &HashSet<String>,
        span: Span,
    ) -> TyId {
        if self.types.is_error(unwrapped) {
            return self.types.error();
        }
        if let Ty::AnonymousStruct { fields, .. } = self.types.get(unwrapped).clone() {
            let remaining: Vec<AnonFieldTy> = fields
                .into_iter()
                .filter(|f| !extracted.contains(&f.name))
                .collect();
            return self.types.intern_anonymous_struct(remaining, Vec::new());
        }
        if let Some((key_ty, val_ty)) = self
            .prelude
            .as_map(self.types, unwrapped)
            .or_else(|| self.prelude.as_readonly_map(self.types, unwrapped))
        {
            let resolved_key = self.state.infer.resolve_shallow(self.types, key_ty);
            if !self.types.is_error(resolved_key) && resolved_key != self.types.string() {
                let key_str = self.types.format_ty(resolved_key, self.symbols);
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    span,
                    format!(
                        "Object rest destructuring on `Map` requires `string` keys, found `{}`",
                        key_str
                    ),
                ));
                return self.types.error();
            }
            return self.prelude.map_ty(self.types, self.types.string(), val_ty);
        }
        if let Ty::Named { symbol, type_args } = self.types.get(unwrapped).clone() {
            if let SymbolKind::Struct {
                type_params,
                fields,
                ..
            } = self.symbols.get(symbol).kind.clone()
            {
                let subst = build_type_param_subst(&type_params, &type_args);
                let caller = self.caller_owner_sym();
                let mut remaining = Vec::new();
                for f_id in fields {
                    let sym = self.symbols.get(f_id);
                    let f_name = sym.name.clone();
                    if extracted.contains(&f_name) {
                        continue;
                    }
                    let accessible = match sym.visibility {
                        Visibility::Public | Visibility::ModulePrivate => true,
                        Visibility::Protected | Visibility::Private => caller == Some(symbol),
                    };
                    if !accessible {
                        continue;
                    }
                    let (is_readonly, is_optional) = match sym.kind {
                        SymbolKind::Field {
                            is_readonly,
                            is_optional,
                            ..
                        } => (is_readonly, is_optional),
                        _ => continue,
                    };
                    let raw_ty = sym.ty.unwrap_or_else(|| self.types.error());
                    let sub_ty = substitute_type(self.types, raw_ty, &subst);
                    remaining.push(AnonFieldTy {
                        name: f_name,
                        ty: sub_ty,
                        is_readonly,
                        is_optional,
                    });
                }
                return self.types.intern_anonymous_struct(remaining, Vec::new());
            }
        }
        let ty_str = self.types.format_ty(unwrapped, self.symbols);
        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
            self.file_id,
            span,
            format!(
                "Rest pattern `...` in object destructuring is only supported on anonymous structs, `struct`, and `Map<string, V>` / `ReadonlyMap<string, V>` (found `{}`)",
                ty_str
            ),
        ));
        self.types.error()
    }

    /// Extracts `(elem_ty, rest_ty)` for dynamic arrays, readonly arrays, and spans in tuple patterns.
    fn extract_seq_pattern_types(&mut self, unwrapped: TyId) -> Option<(TyId, TyId)> {
        if let Some(elem) = self.prelude.as_array(self.types, unwrapped) {
            return Some((elem, self.prelude.array_ty(self.types, elem)));
        }
        if let Some(elem) = self.prelude.as_readonly_array(self.types, unwrapped) {
            return Some((elem, self.prelude.readonly_array_ty(self.types, elem)));
        }
        if let Some(elem) = self.prelude.as_span(self.types, unwrapped) {
            return Some((elem, self.prelude.span_ty(self.types, elem)));
        }
        if let Some(elem) = self.prelude.as_readonly_span(self.types, unwrapped) {
            return Some((elem, self.prelude.readonly_span_ty(self.types, elem)));
        }
        None
    }

    // =========================================================================
    // 2. `switch` Statement & Expression Type Checking
    // =========================================================================

    /// Checks a pattern-matching `switch` statement, including guards, reachability (`W1002`), and exhaustiveness (`E3004`).
    pub(crate) fn check_switch_stmt(&mut self, stmt_id: NodeId, sw: &'ast SwitchStmt) {
        let raw_target = self.synth_expr(&sw.target);
        let scrutinee_ty = self.state.infer.resolve_shallow(self.types, raw_target);
        if scrutinee_ty == self.types.void() {
            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                self.file_id,
                sw.target.span,
                "`switch` target expression cannot have type `void`",
            ));
        }

        let entry_flow = self.state.flow.clone();
        let mut arm_exits: Vec<crate::flow::FlowEnv> = Vec::with_capacity(sw.cases.len());
        let mut covered_matrix: Vec<Vec<MatPat>> = Vec::new();
        let saved_scope = self.state.current_scope;

        for case in &sw.cases {
            let arm_scope = self
                .symbols
                .create_scope(ScopeKind::SwitchArm, Some(saved_scope));
            self.state.current_scope = arm_scope;
            self.state.flow = entry_flow.clone();

            match case {
                SwitchCase::Case {
                    pattern,
                    guard,
                    body,
                    span,
                } => {
                    self.module.record_scope_span(*span, arm_scope);
                    let mut seen = HashSet::new();
                    let mat_pat = self.check_match_pattern(pattern, scrutinee_ty, &mut seen);
                    if !self.types.is_error(scrutinee_ty)
                        && !is_useful(
                            self.types,
                            self.symbols,
                            &covered_matrix,
                            &[scrutinee_ty],
                            std::slice::from_ref(&mat_pat),
                            0,
                        )
                    {
                        self.diagnostics.push(diagnostic::unreachable_code(
                            self.file_id,
                            *span,
                            "Unreachable `case` arm in `switch` statement",
                        ));
                    }
                    if let Some(guard_expr) = guard {
                        let (guard_true, _guard_false) = self.eval_condition(guard_expr);
                        self.state.flow = guard_true;
                    } else {
                        // Guarded arms never contribute to exhaustiveness or cover later arms.
                        covered_matrix.push(vec![mat_pat]);
                    }
                    for stmt in body {
                        self.check_stmt(stmt);
                    }
                }
                SwitchCase::Default { body, span } => {
                    self.module.record_scope_span(*span, arm_scope);
                    if !self.types.is_error(scrutinee_ty)
                        && !is_useful(
                            self.types,
                            self.symbols,
                            &covered_matrix,
                            &[scrutinee_ty],
                            &[MatPat::Wild],
                            0,
                        )
                    {
                        self.diagnostics.push(diagnostic::unreachable_code(
                            self.file_id,
                            *span,
                            "Unreachable `default` arm in `switch` statement",
                        ));
                    }
                    covered_matrix.push(vec![MatPat::Wild]);
                    for stmt in body {
                        self.check_stmt(stmt);
                    }
                }
            }

            arm_exits.push(self.state.flow.clone());
            self.state.current_scope = saved_scope;
        }

        let is_exhaustive = !self.types.is_error(scrutinee_ty)
            && !is_useful(
                self.types,
                self.symbols,
                &covered_matrix,
                &[scrutinee_ty],
                &[MatPat::Wild],
                0,
            );
        self.module.set_switch_exhaustive(stmt_id, is_exhaustive);

        if is_exhaustive {
            self.state.flow = crate::flow::FlowEnv::join_many(arm_exits.iter());
        } else {
            self.state.flow = crate::flow::FlowEnv::join_many(
                std::iter::once(&entry_flow).chain(arm_exits.iter()),
            );
        }

        if !self.types.is_error(scrutinee_ty)
            && requires_stmt_exhaustiveness(self.types, self.symbols, scrutinee_ty)
        {
            self.check_exhaustiveness(&covered_matrix, scrutinee_ty, sw.span, "statement");
        }
    }

    /// Checks a pattern-matching `switch` expression, unifying arm types and requiring exhaustiveness (`E3004`).
    pub(crate) fn check_switch_expr(
        &mut self,
        expr: &'ast Expr,
        target: &'ast Expr,
        arms: &'ast [SwitchExprArm],
        expected: Option<TyId>,
    ) -> TyId {
        let raw_target = self.synth_expr(target);
        let scrutinee_ty = self.state.infer.resolve_shallow(self.types, raw_target);
        if scrutinee_ty == self.types.void() {
            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                self.file_id,
                target.span,
                "`switch` target expression cannot have type `void`",
            ));
        }

        let entry_flow = self.state.flow.clone();
        let mut arm_exits: Vec<crate::flow::FlowEnv> = Vec::with_capacity(arms.len());
        let mut covered_matrix: Vec<Vec<MatPat>> = Vec::new();
        let saved_scope = self.state.current_scope;
        let mut unified_ty: Option<TyId> = None;
        let mut had_arm_error = false;

        for arm in arms {
            let arm_scope = self
                .symbols
                .create_scope(ScopeKind::SwitchArm, Some(saved_scope));
            self.state.current_scope = arm_scope;
            self.state.flow = entry_flow.clone();

            let arm_ty = match arm {
                SwitchExprArm::Case {
                    pattern,
                    guard,
                    body,
                    span,
                } => {
                    self.module.record_scope_span(*span, arm_scope);
                    let mut seen = HashSet::new();
                    let mat_pat = self.check_match_pattern(pattern, scrutinee_ty, &mut seen);
                    if !self.types.is_error(scrutinee_ty)
                        && !is_useful(
                            self.types,
                            self.symbols,
                            &covered_matrix,
                            &[scrutinee_ty],
                            std::slice::from_ref(&mat_pat),
                            0,
                        )
                    {
                        self.diagnostics.push(diagnostic::unreachable_code(
                            self.file_id,
                            *span,
                            "Unreachable `case` arm in `switch` expression",
                        ));
                    }
                    if let Some(guard_expr) = guard {
                        let (guard_true, _guard_false) = self.eval_condition(guard_expr);
                        self.state.flow = guard_true;
                    } else {
                        covered_matrix.push(vec![mat_pat]);
                    }
                    if let Some(exp) = expected {
                        self.check_expr(body, exp)
                    } else {
                        self.synth_expr(body)
                    }
                }
                SwitchExprArm::Default { body, span } => {
                    self.module.record_scope_span(*span, arm_scope);
                    if !self.types.is_error(scrutinee_ty)
                        && !is_useful(
                            self.types,
                            self.symbols,
                            &covered_matrix,
                            &[scrutinee_ty],
                            &[MatPat::Wild],
                            0,
                        )
                    {
                        self.diagnostics.push(diagnostic::unreachable_code(
                            self.file_id,
                            *span,
                            "Unreachable `default` arm in `switch` expression",
                        ));
                    }
                    covered_matrix.push(vec![MatPat::Wild]);
                    if let Some(exp) = expected {
                        self.check_expr(body, exp)
                    } else {
                        self.synth_expr(body)
                    }
                }
            };

            if arm_ty == self.types.never() {
                self.state.flow.reachable = false;
            }
            arm_exits.push(self.state.flow.clone());

            if self.types.is_error(arm_ty) {
                had_arm_error = true;
            } else if expected.is_none() {
                unified_ty = Some(match unified_ty {
                    None => arm_ty,
                    Some(prev) => self.merge_type_pair(prev, arm_ty, arm.span()),
                });
            }

            self.state.current_scope = saved_scope;
        }

        let is_exhaustive = if self.types.is_error(scrutinee_ty) {
            true
        } else {
            self.check_exhaustiveness(&covered_matrix, scrutinee_ty, expr.span, "expression")
        };
        if is_exhaustive {
            self.state.flow = crate::flow::FlowEnv::join_many(arm_exits.iter());
        } else {
            self.state.flow = crate::flow::FlowEnv::join_many(
                std::iter::once(&entry_flow).chain(arm_exits.iter()),
            );
        }

        let result_ty = if had_arm_error {
            self.types.error()
        } else if let Some(exp) = expected {
            self.state.infer.resolve_shallow(self.types, exp)
        } else if let Some(ty) = unified_ty {
            self.state.infer.resolve_shallow(self.types, ty)
        } else if is_exhaustive {
            self.types.never()
        } else {
            self.types.error()
        };
        self.record_node_type(expr.id, result_ty)
    }

    /// Runs the Maranget exhaustiveness check and emits `E3004` with a missing witness if non-exhaustive.
    fn check_exhaustiveness(
        &mut self,
        covered: &[Vec<MatPat>],
        scrutinee_ty: TyId,
        span: Span,
        kind_label: &str,
    ) -> bool {
        if !is_useful(
            self.types,
            self.symbols,
            covered,
            &[scrutinee_ty],
            &[MatPat::Wild],
            0,
        ) {
            return true;
        }
        let witness = find_missing_witness(self.types, self.symbols, covered, &[scrutinee_ty], 0)
            .and_then(|ws| ws.into_iter().next())
            .unwrap_or_else(|| "_".to_string());
        self.diagnostics.push(
            diagnostic::non_exhaustive_switch(
                self.file_id,
                span,
                format!(
                    "Non-exhaustive `switch` {}: missing pattern `{}`",
                    kind_label, witness
                ),
            )
            .with_hint("Add the missing `case` arm(s) or a `default` branch."),
        );
        false
    }

    // =========================================================================
    // 3. `switch` Pattern Checking & Single-Identifier Disambiguation
    // =========================================================================

    /// Type-checks a `switch` pattern against `scrutinee_ty`, declares bindings, and builds its [`MatPat`].
    fn check_match_pattern(
        &mut self,
        pattern: &'ast Pattern,
        scrutinee_ty: TyId,
        seen_bindings: &mut HashSet<String>,
    ) -> MatPat {
        let resolved = self.state.infer.resolve_shallow(self.types, scrutinee_ty);
        let unwrapped = unwrap_ref(self.types, resolved);
        self.record_node_type(pattern.id, resolved);

        match &pattern.kind {
            PatternKind::Wildcard | PatternKind::Error => MatPat::Wild,
            PatternKind::Literal(lit_pat) => {
                self.check_literal_pattern(pattern, lit_pat, unwrapped)
            }
            PatternKind::Var { modifier, name } => {
                // Disambiguate bare identifiers against unit enum variants (design.md 5.7 / plan 4.3).
                if modifier.is_none() {
                    if let Some(v_sym) = self.try_resolve_enum_variant_for_ident(unwrapped, name) {
                        return self.finish_unit_or_bare_variant(pattern, name, v_sym, unwrapped);
                    }
                }
                let binding_kind = match modifier {
                    Some(VarModifier::Let) => BindingKind::Let,
                    Some(VarModifier::Const) | None => BindingKind::Const,
                };
                if let Some(sym_id) =
                    self.declare_match_binding(name, resolved, binding_kind, seen_bindings)
                {
                    self.module
                        .set_resolution(pattern.id, Resolution::Symbol(sym_id));
                }
                MatPat::Wild
            }
            PatternKind::Variant {
                variant_name,
                payload,
            } => {
                self.check_variant_pattern(pattern, variant_name, payload, unwrapped, seen_bindings)
            }
            PatternKind::Struct {
                struct_name,
                fields,
            } => self.check_struct_pattern(pattern, struct_name, fields, unwrapped, seen_bindings),
            PatternKind::Object(props) => {
                self.check_object_match_pattern(pattern, props, unwrapped, seen_bindings)
            }
            PatternKind::Tuple(elements) => {
                self.check_tuple_match_pattern(pattern, elements, unwrapped, seen_bindings)
            }
        }
    }

    /// Checks a literal match pattern (including signed numeric literals and `null`).
    fn check_literal_pattern(
        &mut self,
        pattern: &'ast Pattern,
        lit_pat: &incolith_ast::LiteralPattern,
        unwrapped: TyId,
    ) -> MatPat {
        if self.types.is_error(unwrapped) {
            return MatPat::Wild;
        }
        match &lit_pat.literal.kind {
            LiteralKind::Null => {
                if lit_pat.sign.is_some() {
                    self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                        self.file_id,
                        lit_pat.span,
                        "Cannot apply sign prefix to `null` pattern",
                    ));
                    return MatPat::Ctor {
                        ctor: Ctor::Opaque,
                        args: Vec::new(),
                    };
                }
                if self.prelude.as_option(self.types, unwrapped).is_some() {
                    self.module.set_resolution(
                        pattern.id,
                        Resolution::EnumVariant(self.prelude.option_none),
                    );
                    return MatPat::Ctor {
                        ctor: Ctor::EnumVariant {
                            enum_sym: self.prelude.option,
                            variant_idx: 0,
                            arity: 0,
                        },
                        args: Vec::new(),
                    };
                }
                if matches!(
                    self.types.get(unwrapped),
                    Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr)
                ) {
                    return MatPat::Ctor {
                        ctor: Ctor::NullPtr,
                        args: Vec::new(),
                    };
                }
                let ty_str = self.types.format_ty(unwrapped, self.symbols);
                self.diagnostics.push(diagnostic::type_mismatch(
                    self.file_id,
                    lit_pat.span,
                    &ty_str,
                    "null",
                ));
                MatPat::Ctor {
                    ctor: Ctor::Opaque,
                    args: Vec::new(),
                }
            }
            LiteralKind::Bool(b) => {
                if lit_pat.sign.is_some() {
                    self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                        self.file_id,
                        lit_pat.span,
                        "Cannot apply sign prefix to `bool` pattern",
                    ));
                }
                if unwrapped != self.types.bool() {
                    let ty_str = self.types.format_ty(unwrapped, self.symbols);
                    self.diagnostics.push(diagnostic::type_mismatch(
                        self.file_id,
                        lit_pat.span,
                        &ty_str,
                        "bool",
                    ));
                }
                MatPat::Ctor {
                    ctor: Ctor::Bool(*b),
                    args: Vec::new(),
                }
            }
            LiteralKind::Char(ch) => {
                if lit_pat.sign.is_some() {
                    self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                        self.file_id,
                        lit_pat.span,
                        "Cannot apply sign prefix to `char` pattern",
                    ));
                }
                if unwrapped != self.types.char() {
                    let ty_str = self.types.format_ty(unwrapped, self.symbols);
                    self.diagnostics.push(diagnostic::type_mismatch(
                        self.file_id,
                        lit_pat.span,
                        &ty_str,
                        "char",
                    ));
                }
                MatPat::Ctor {
                    ctor: Ctor::CharLit(ch.value),
                    args: Vec::new(),
                }
            }
            LiteralKind::String(s) => {
                if lit_pat.sign.is_some() {
                    self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                        self.file_id,
                        lit_pat.span,
                        "Cannot apply sign prefix to `string` pattern",
                    ));
                }
                if unwrapped != self.types.string() {
                    let ty_str = self.types.format_ty(unwrapped, self.symbols);
                    self.diagnostics.push(diagnostic::type_mismatch(
                        self.file_id,
                        lit_pat.span,
                        &ty_str,
                        "string",
                    ));
                }
                MatPat::Ctor {
                    ctor: Ctor::StrLit(s.value.clone()),
                    args: Vec::new(),
                }
            }
            LiteralKind::CString(_) => {
                let u8_ty = self.types.u8();
                let cstr_ptr = self.types.intern_pointer(u8_ty, true);
                if unwrapped != cstr_ptr {
                    let ty_str = self.types.format_ty(unwrapped, self.symbols);
                    self.diagnostics.push(diagnostic::type_mismatch(
                        self.file_id,
                        lit_pat.span,
                        &ty_str,
                        "*const ubyte",
                    ));
                }
                MatPat::Ctor {
                    ctor: Ctor::Opaque,
                    args: Vec::new(),
                }
            }
            LiteralKind::Unit => {
                if unwrapped != self.types.void() {
                    let ty_str = self.types.format_ty(unwrapped, self.symbols);
                    self.diagnostics.push(diagnostic::type_mismatch(
                        self.file_id,
                        lit_pat.span,
                        &ty_str,
                        "void",
                    ));
                }
                MatPat::Ctor {
                    ctor: Ctor::Product { arity: 0 },
                    args: Vec::new(),
                }
            }
            LiteralKind::Integer(int_lit) => {
                let val = match lit_pat.sign {
                    Some(LiteralSign::Minus) => {
                        (int_lit.value as i128).checked_neg().unwrap_or(i128::MIN)
                    }
                    Some(LiteralSign::Plus) | None => int_lit.value as i128,
                };
                match self.types.get(unwrapped) {
                    Ty::Primitive(p) if p.is_integer() => {
                        let (min, max) = int_range(*p, self.options.pointer_width);
                        if val < min || val > max {
                            self.diagnostics
                                .push(diagnostic::integer_literal_out_of_range(
                                    self.file_id,
                                    lit_pat.span,
                                    val,
                                    p.canonical_name(),
                                    min,
                                    max,
                                ));
                        }
                    }
                    Ty::Primitive(p) if p.is_float() => {}
                    Ty::IntLiteral(_) | Ty::TypeVar(_) => {
                        let lit_ty = self.state.infer.fresh_int_literal(
                            self.types,
                            val,
                            lit_pat.span,
                            pattern.id,
                        );
                        self.state.infer.check_assignable(
                            self.types,
                            self.symbols,
                            self.prelude,
                            self.diagnostics,
                            self.file_id,
                            self.options.pointer_width,
                            lit_ty,
                            unwrapped,
                            lit_pat.span,
                        );
                    }
                    _ => {
                        let ty_str = self.types.format_ty(unwrapped, self.symbols);
                        self.diagnostics.push(diagnostic::type_mismatch(
                            self.file_id,
                            lit_pat.span,
                            &ty_str,
                            "integer",
                        ));
                    }
                }
                MatPat::Ctor {
                    ctor: Ctor::IntLit(val),
                    args: Vec::new(),
                }
            }
            LiteralKind::Float(f) => {
                let val = match lit_pat.sign {
                    Some(LiteralSign::Minus) => -f.value,
                    Some(LiteralSign::Plus) | None => f.value,
                };
                match self.types.get(unwrapped) {
                    Ty::Primitive(p) if p.is_float() => {}
                    Ty::IntLiteral(_) | Ty::TypeVar(_) => {
                        let f64_ty = self.types.f64();
                        let _ = self.state.infer.unify(
                            self.types,
                            self.symbols,
                            self.diagnostics,
                            self.file_id,
                            self.options.pointer_width,
                            unwrapped,
                            f64_ty,
                            lit_pat.span,
                        );
                    }
                    _ => {
                        let ty_str = self.types.format_ty(unwrapped, self.symbols);
                        self.diagnostics.push(diagnostic::type_mismatch(
                            self.file_id,
                            lit_pat.span,
                            &ty_str,
                            "double",
                        ));
                    }
                }
                // Normalize `-0.0` to `+0.0` bits so both match equivalently.
                let bits = if val == 0.0 {
                    0.0_f64.to_bits()
                } else {
                    val.to_bits()
                };
                MatPat::Ctor {
                    ctor: Ctor::FloatLit(bits),
                    args: Vec::new(),
                }
            }
            LiteralKind::BigInt(_) => MatPat::Ctor {
                ctor: Ctor::Opaque,
                args: Vec::new(),
            },
        }
    }

    /// Checks whether a bare identifier matches a unit enum variant of `unwrapped` or in lexical scope.
    fn try_resolve_enum_variant_for_ident(
        &self,
        unwrapped: TyId,
        name: &Ident,
    ) -> Option<SymbolId> {
        let scrutinee_enum = match self.types.get(unwrapped) {
            Ty::Named { symbol, .. }
                if matches!(self.symbols.get(*symbol).kind, SymbolKind::Enum { .. }) =>
            {
                Some(*symbol)
            }
            _ => None,
        };
        if let Some(enum_sym) = scrutinee_enum {
            if let Some(v_sym) = self.symbols.lookup_member(enum_sym, name.as_str()) {
                if matches!(self.symbols.get(v_sym).kind, SymbolKind::EnumVariant { .. }) {
                    return Some(v_sym);
                }
            }
        }
        if let Some(sym_id) = self.symbols.lookup(self.state.current_scope, name.as_str()) {
            if let SymbolKind::EnumVariant { parent_enum, .. } = self.symbols.get(sym_id).kind {
                if scrutinee_enum == Some(parent_enum) {
                    return Some(sym_id);
                }
            }
        }
        None
    }

    /// Finalizes a bare identifier resolved as an enum variant pattern.
    fn finish_unit_or_bare_variant(
        &mut self,
        pattern: &'ast Pattern,
        name: &Ident,
        v_sym: SymbolId,
        _unwrapped: TyId,
    ) -> MatPat {
        self.module
            .set_resolution(pattern.id, Resolution::EnumVariant(v_sym));
        self.module.set_span_symbol(name.span, v_sym);
        let SymbolKind::EnumVariant {
            parent_enum,
            variant_index,
            payload_types,
            ..
        } = self.symbols.get(v_sym).kind.clone()
        else {
            return MatPat::Wild;
        };
        if !payload_types.is_empty() {
            self.diagnostics.push(diagnostic::argument_count_mismatch(
                self.file_id,
                pattern.span,
                format!(
                    "Enum variant `{}` requires {} payload pattern(s)",
                    name.as_str(),
                    payload_types.len()
                ),
            ));
            return MatPat::Ctor {
                ctor: Ctor::Opaque,
                args: Vec::new(),
            };
        }
        MatPat::Ctor {
            ctor: Ctor::EnumVariant {
                enum_sym: parent_enum,
                variant_idx: variant_index,
                arity: 0,
            },
            args: Vec::new(),
        }
    }

    /// Checks a qualified or payload-bearing enum variant pattern (`Ok(v)`, `Option.Some(x)`).
    fn check_variant_pattern(
        &mut self,
        pattern: &'ast Pattern,
        variant_name: &TypeName,
        payload: &'ast [Pattern],
        unwrapped: TyId,
        seen_bindings: &mut HashSet<String>,
    ) -> MatPat {
        let scrutinee_enum = match self.types.get(unwrapped).clone() {
            Ty::Named { symbol, type_args }
                if matches!(self.symbols.get(symbol).kind, SymbolKind::Enum { .. }) =>
            {
                Some((symbol, type_args))
            }
            _ => None,
        };

        let resolved_v = match variant_name.parts.as_slice() {
            [single] => scrutinee_enum
                .as_ref()
                .and_then(|(e_sym, _)| self.symbols.lookup_member(*e_sym, single.as_str()))
                .filter(|&id| matches!(self.symbols.get(id).kind, SymbolKind::EnumVariant { .. }))
                .or_else(|| {
                    self.symbols
                        .lookup(self.state.current_scope, single.as_str())
                        .filter(|&id| {
                            matches!(self.symbols.get(id).kind, SymbolKind::EnumVariant { .. })
                        })
                }),
            [enum_ident, var_ident] => self
                .symbols
                .lookup(self.state.current_scope, enum_ident.as_str())
                .and_then(|e_sym| {
                    if matches!(self.symbols.get(e_sym).kind, SymbolKind::Enum { .. }) {
                        self.module.set_span_symbol(enum_ident.span, e_sym);
                        self.symbols.lookup_member(e_sym, var_ident.as_str())
                    } else {
                        None
                    }
                })
                .filter(|&id| matches!(self.symbols.get(id).kind, SymbolKind::EnumVariant { .. })),
            [ns_ident, enum_ident, var_ident] => self
                .symbols
                .lookup(self.state.current_scope, ns_ident.as_str())
                .and_then(|ns_sym| {
                    if let SymbolKind::ModuleNamespace { export_scope, .. } =
                        self.symbols.get(ns_sym).kind
                    {
                        self.module.set_span_symbol(ns_ident.span, ns_sym);
                        self.symbols.lookup_local(export_scope, enum_ident.as_str())
                    } else {
                        None
                    }
                })
                .and_then(|e_sym| {
                    if matches!(self.symbols.get(e_sym).kind, SymbolKind::Enum { .. }) {
                        self.module.set_span_symbol(enum_ident.span, e_sym);
                        self.symbols.lookup_member(e_sym, var_ident.as_str())
                    } else {
                        None
                    }
                })
                .filter(|&id| matches!(self.symbols.get(id).kind, SymbolKind::EnumVariant { .. })),
            _ => None,
        };

        let Some(v_sym) = resolved_v else {
            let label = format_type_name(variant_name);
            self.diagnostics.push(diagnostic::undefined_symbol(
                self.file_id,
                variant_name.span,
                &label,
            ));
            for sub in payload {
                self.check_match_pattern(sub, self.types.error(), seen_bindings);
            }
            return MatPat::Ctor {
                ctor: Ctor::Opaque,
                args: Vec::new(),
            };
        };

        self.module
            .set_resolution(pattern.id, Resolution::EnumVariant(v_sym));
        if let Some(last) = variant_name.parts.last() {
            self.module.set_span_symbol(last.span, v_sym);
        }

        let SymbolKind::EnumVariant {
            parent_enum,
            variant_index,
            payload_types,
            ..
        } = self.symbols.get(v_sym).kind.clone()
        else {
            return MatPat::Ctor {
                ctor: Ctor::Opaque,
                args: Vec::new(),
            };
        };

        let type_args = match scrutinee_enum {
            Some((s_enum, targs)) if s_enum == parent_enum => targs,
            Some(_) => {
                let expected_str = self.types.format_ty(unwrapped, self.symbols);
                let found_name = self.symbols.get(parent_enum).name.clone();
                self.diagnostics.push(diagnostic::type_mismatch(
                    self.file_id,
                    variant_name.span,
                    &expected_str,
                    &found_name,
                ));
                Vec::new()
            }
            None if self.types.is_error(unwrapped) => Vec::new(),
            None => {
                let expected_str = self.types.format_ty(unwrapped, self.symbols);
                let found_name = self.symbols.get(parent_enum).name.clone();
                self.diagnostics.push(diagnostic::type_mismatch(
                    self.file_id,
                    variant_name.span,
                    &expected_str,
                    &found_name,
                ));
                Vec::new()
            }
        };

        let type_params = match &self.symbols.get(parent_enum).kind {
            SymbolKind::Enum { type_params, .. } => type_params.clone(),
            _ => Vec::new(),
        };
        let subst = build_type_param_subst(&type_params, &type_args);

        if payload.len() != payload_types.len() {
            self.diagnostics.push(diagnostic::argument_count_mismatch(
                self.file_id,
                pattern.span,
                format!(
                    "Enum variant `{}` expects {} payload pattern(s), got {}",
                    format_type_name(variant_name),
                    payload_types.len(),
                    payload.len()
                ),
            ));
        }

        let mut arg_pats = Vec::with_capacity(payload_types.len());
        for (idx, (_, raw_p_ty)) in payload_types.iter().enumerate() {
            let p_ty = if type_args.is_empty() && !type_params.is_empty() {
                self.types.error()
            } else {
                substitute_type(self.types, *raw_p_ty, &subst)
            };
            if let Some(sub) = payload.get(idx) {
                arg_pats.push(self.check_match_pattern(sub, p_ty, seen_bindings));
            } else {
                arg_pats.push(MatPat::Wild);
            }
        }
        // Check any excess payload sub-patterns so bindings/errors inside them are still reported.
        for extra in payload.iter().skip(payload_types.len()) {
            self.check_match_pattern(extra, self.types.error(), seen_bindings);
        }

        MatPat::Ctor {
            ctor: Ctor::EnumVariant {
                enum_sym: parent_enum,
                variant_idx: variant_index,
                arity: payload_types.len(),
            },
            args: arg_pats,
        }
    }

    /// Checks a `struct` (or nominal `class`) pattern (`Point { x: 0, y }`); allows partial matches without `...`.
    fn check_struct_pattern(
        &mut self,
        pattern: &'ast Pattern,
        struct_name: &TypeName,
        fields: &'ast [StructFieldPattern],
        unwrapped: TyId,
        seen_bindings: &mut HashSet<String>,
    ) -> MatPat {
        let target_sym = match struct_name.parts.as_slice() {
            [ident] => self
                .symbols
                .lookup(self.state.current_scope, ident.as_str())
                .inspect(|&sym_id| {
                    self.module.set_span_symbol(ident.span, sym_id);
                    self.module
                        .set_resolution(pattern.id, Resolution::Symbol(sym_id));
                }),
            [ns_ident, type_ident] => self
                .symbols
                .lookup(self.state.current_scope, ns_ident.as_str())
                .and_then(|ns_sym| {
                    if let SymbolKind::ModuleNamespace { export_scope, .. } =
                        self.symbols.get(ns_sym).kind
                    {
                        self.module.set_span_symbol(ns_ident.span, ns_sym);
                        self.symbols.lookup_local(export_scope, type_ident.as_str())
                    } else {
                        None
                    }
                })
                .inspect(|&sym_id| {
                    self.module.set_span_symbol(type_ident.span, sym_id);
                    self.module
                        .set_resolution(pattern.id, Resolution::Symbol(sym_id));
                }),
            _ => None,
        };

        let Some(sym_id) = target_sym else {
            let label = format_type_name(struct_name);
            self.diagnostics.push(diagnostic::undefined_type(
                self.file_id,
                struct_name.span,
                &label,
            ));
            for f in fields {
                match f {
                    StructFieldPattern::Field { pattern, .. } => {
                        self.check_match_pattern(pattern, self.types.error(), seen_bindings);
                    }
                    StructFieldPattern::Binding { modifier, name, .. } => {
                        let b = match modifier {
                            Some(VarModifier::Let) => BindingKind::Let,
                            Some(VarModifier::Const) | None => BindingKind::Const,
                        };
                        self.declare_match_binding(name, self.types.error(), b, seen_bindings);
                    }
                    StructFieldPattern::Rest(_) => {}
                }
            }
            return MatPat::Ctor {
                ctor: Ctor::Opaque,
                args: Vec::new(),
            };
        };

        let sym_kind = self.symbols.get(sym_id).kind.clone();
        if !matches!(
            sym_kind,
            SymbolKind::Struct { .. } | SymbolKind::Class { .. }
        ) {
            let label = format_type_name(struct_name);
            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                self.file_id,
                struct_name.span,
                format!("`{}` is not a `struct` or `class` type", label),
            ));
            return MatPat::Ctor {
                ctor: Ctor::Opaque,
                args: Vec::new(),
            };
        }

        if !self.types.is_error(unwrapped) {
            let matches_ty = matches!(
                self.types.get(unwrapped),
                Ty::Named { symbol, .. } if *symbol == sym_id
            );
            if !matches_ty {
                let expected_str = self.types.format_ty(unwrapped, self.symbols);
                let found_name = self.symbols.get(sym_id).name.clone();
                self.diagnostics.push(diagnostic::type_mismatch(
                    self.file_id,
                    struct_name.span,
                    &expected_str,
                    &found_name,
                ));
            }
        }

        let mut specified_fields: HashMap<String, MatPat> = HashMap::new();
        let mut seen_rest = false;
        let mut has_refutable = false;

        for (idx, field) in fields.iter().enumerate() {
            match field {
                StructFieldPattern::Field {
                    name,
                    pattern: sub_pat,
                    span: _,
                } => {
                    if specified_fields.contains_key(name.as_str()) {
                        self.diagnostics.push(diagnostic::duplicate_member(
                            self.file_id,
                            name.span,
                            &self.symbols.get(sym_id).name.clone(),
                            name.as_str(),
                            self.file_id,
                            name.span,
                        ));
                    }
                    let f_ty = self
                        .resolve_object_pattern_prop(unwrapped, name.as_str(), name.span)
                        .map_or_else(|| self.types.error(), |p| p.ty);
                    let sub_mat = self.check_match_pattern(sub_pat, f_ty, seen_bindings);
                    if sub_mat != MatPat::Wild {
                        has_refutable = true;
                    }
                    specified_fields.insert(name.as_str().to_string(), sub_mat);
                }
                StructFieldPattern::Binding { modifier, name, .. } => {
                    if specified_fields.contains_key(name.as_str()) {
                        self.diagnostics.push(diagnostic::duplicate_member(
                            self.file_id,
                            name.span,
                            &self.symbols.get(sym_id).name.clone(),
                            name.as_str(),
                            self.file_id,
                            name.span,
                        ));
                    }
                    let f_ty = self
                        .resolve_object_pattern_prop(unwrapped, name.as_str(), name.span)
                        .map_or_else(|| self.types.error(), |p| p.ty);
                    let b_kind = match modifier {
                        Some(VarModifier::Let) => BindingKind::Let,
                        Some(VarModifier::Const) | None => BindingKind::Const,
                    };
                    self.declare_match_binding(name, f_ty, b_kind, seen_bindings);
                    specified_fields.insert(name.as_str().to_string(), MatPat::Wild);
                }
                StructFieldPattern::Rest(rest_span) => {
                    if seen_rest || idx + 1 < fields.len() {
                        self.diagnostics.push(diagnostic::invalid_declaration(
                            self.file_id,
                            *rest_span,
                            "Rest placeholder `...` must appear at most once at the end of a struct pattern",
                        ));
                    }
                    seen_rest = true;
                }
            }
        }

        if let SymbolKind::Struct {
            fields: decl_fields,
            ..
        } = sym_kind
        {
            let mut args = Vec::with_capacity(decl_fields.len());
            for f_id in decl_fields {
                let f_name = self.symbols.get(f_id).name.clone();
                args.push(specified_fields.remove(&f_name).unwrap_or(MatPat::Wild));
            }
            MatPat::Ctor {
                ctor: Ctor::Product { arity: args.len() },
                args,
            }
        } else if has_refutable {
            MatPat::Ctor {
                ctor: Ctor::Opaque,
                args: Vec::new(),
            }
        } else {
            MatPat::Wild
        }
    }

    /// Checks an object match pattern inside `switch` (`{ x: 0, y: let y, ...rest }`).
    fn check_object_match_pattern(
        &mut self,
        pattern: &'ast Pattern,
        props: &'ast [ObjectMatchProp],
        unwrapped: TyId,
        seen_bindings: &mut HashSet<String>,
    ) -> MatPat {
        if !self.is_object_destructurable(unwrapped, pattern.span, unwrapped) {
            return MatPat::Ctor {
                ctor: Ctor::Opaque,
                args: Vec::new(),
            };
        }

        let mut extracted_names = HashSet::new();
        let mut specified_pats: HashMap<String, MatPat> = HashMap::new();
        let mut seen_rest = false;
        let mut has_refutable = false;

        for (idx, prop) in props.iter().enumerate() {
            match prop {
                ObjectMatchProp::Field {
                    name,
                    pattern: sub_pat,
                    default,
                    span: prop_span,
                } => {
                    if seen_rest {
                        self.diagnostics.push(diagnostic::invalid_declaration(
                            self.file_id,
                            *prop_span,
                            "Rest element `...` must be the last property in an object pattern",
                        ));
                    }
                    extracted_names.insert(name.as_str().to_string());
                    let resolved_prop =
                        self.resolve_object_pattern_prop(unwrapped, name.as_str(), name.span);
                    let raw_ty = resolved_prop
                        .as_ref()
                        .map_or_else(|| self.types.error(), |p| p.ty);
                    let is_opt = resolved_prop.as_ref().is_some_and(|p| p.is_optional);
                    let eff_ty = if let Some(def_expr) = default {
                        self.apply_destructuring_default(raw_ty, is_opt, def_expr)
                    } else {
                        raw_ty
                    };
                    let sub_mat = self.check_match_pattern(sub_pat, eff_ty, seen_bindings);
                    if sub_mat != MatPat::Wild {
                        has_refutable = true;
                    }
                    specified_pats.insert(name.as_str().to_string(), sub_mat);
                }
                ObjectMatchProp::Binding {
                    modifier,
                    name,
                    default,
                    span: prop_span,
                } => {
                    if seen_rest {
                        self.diagnostics.push(diagnostic::invalid_declaration(
                            self.file_id,
                            *prop_span,
                            "Rest element `...` must be the last property in an object pattern",
                        ));
                    }
                    extracted_names.insert(name.as_str().to_string());
                    let resolved_prop =
                        self.resolve_object_pattern_prop(unwrapped, name.as_str(), name.span);
                    let raw_ty = resolved_prop
                        .as_ref()
                        .map_or_else(|| self.types.error(), |p| p.ty);
                    let is_opt = resolved_prop.as_ref().is_some_and(|p| p.is_optional);
                    let eff_ty = if let Some(def_expr) = default {
                        self.apply_destructuring_default(raw_ty, is_opt, def_expr)
                    } else {
                        raw_ty
                    };
                    let b_kind = match modifier {
                        Some(VarModifier::Let) => BindingKind::Let,
                        Some(VarModifier::Const) | None => BindingKind::Const,
                    };
                    self.declare_match_binding(name, eff_ty, b_kind, seen_bindings);
                    specified_pats.insert(name.as_str().to_string(), MatPat::Wild);
                }
                ObjectMatchProp::Rest {
                    target,
                    span: rest_span,
                } => {
                    if seen_rest || idx + 1 < props.len() {
                        self.diagnostics.push(diagnostic::invalid_declaration(
                            self.file_id,
                            *rest_span,
                            "Rest element `...` must appear at most once at the end of an object pattern",
                        ));
                    }
                    seen_rest = true;
                    if let Some(rest_ident) = target {
                        let rest_ty =
                            self.resolve_object_rest_ty(unwrapped, &extracted_names, *rest_span);
                        self.declare_match_binding(
                            rest_ident,
                            rest_ty,
                            BindingKind::Const,
                            seen_bindings,
                        );
                    }
                }
            }
        }

        if let Ty::AnonymousStruct { fields, .. } = self.types.get(unwrapped).clone() {
            let mut args = Vec::with_capacity(fields.len());
            for f in fields {
                args.push(specified_pats.remove(&f.name).unwrap_or(MatPat::Wild));
            }
            return MatPat::Ctor {
                ctor: Ctor::Product { arity: args.len() },
                args,
            };
        }
        if let Ty::Named { symbol, .. } = self.types.get(unwrapped).clone() {
            if let SymbolKind::Struct {
                fields: decl_fields,
                ..
            } = self.symbols.get(symbol).kind.clone()
            {
                let mut args = Vec::with_capacity(decl_fields.len());
                for f_id in decl_fields {
                    let f_name = self.symbols.get(f_id).name.clone();
                    args.push(specified_pats.remove(&f_name).unwrap_or(MatPat::Wild));
                }
                return MatPat::Ctor {
                    ctor: Ctor::Product { arity: args.len() },
                    args,
                };
            }
        }
        if has_refutable {
            MatPat::Ctor {
                ctor: Ctor::Opaque,
                args: Vec::new(),
            }
        } else {
            MatPat::Wild
        }
    }

    /// Checks a tuple or sequence match pattern inside `switch`.
    fn check_tuple_match_pattern(
        &mut self,
        pattern: &'ast Pattern,
        elements: &'ast [TuplePatternElement],
        unwrapped: TyId,
        seen_bindings: &mut HashSet<String>,
    ) -> MatPat {
        let rest_positions: Vec<usize> = elements
            .iter()
            .enumerate()
            .filter_map(|(i, el)| el.is_rest.then_some(i))
            .collect();
        if rest_positions.len() > 1 {
            for &pos in &rest_positions[1..] {
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    elements[pos].span,
                    "At most one `...rest` element is allowed in a tuple pattern",
                ));
            }
        }
        let rest_idx = rest_positions.first().copied();

        match self.types.get(unwrapped).clone() {
            Ty::Tuple(elem_tys) => {
                self.check_tuple_pattern_len(
                    pattern.span,
                    unwrapped,
                    elements.len(),
                    rest_idx,
                    elem_tys.len(),
                );
                let total = elem_tys.len();
                let mut out_args = vec![MatPat::Wild; total];
                for (idx, el) in elements.iter().enumerate() {
                    match rest_idx {
                        None => {
                            let ty = elem_tys
                                .get(idx)
                                .copied()
                                .unwrap_or_else(|| self.types.error());
                            let mp = self.check_match_pattern(&el.pattern, ty, seen_bindings);
                            if idx < total {
                                out_args[idx] = mp;
                            }
                        }
                        Some(ri) if idx < ri => {
                            let ty = elem_tys
                                .get(idx)
                                .copied()
                                .unwrap_or_else(|| self.types.error());
                            let mp = self.check_match_pattern(&el.pattern, ty, seen_bindings);
                            if idx < total {
                                out_args[idx] = mp;
                            }
                        }
                        Some(ri) if idx == ri => {
                            let after = elements.len().saturating_sub(ri + 1);
                            let rem_ty = if ri + after <= total {
                                self.types
                                    .intern_tuple(elem_tys[ri..total - after].to_vec())
                            } else {
                                self.types.error()
                            };
                            self.check_match_pattern(&el.pattern, rem_ty, seen_bindings);
                        }
                        Some(_) => {
                            let dist_from_end = elements.len() - idx;
                            let pos = total.checked_sub(dist_from_end);
                            let ty = pos
                                .and_then(|p| elem_tys.get(p).copied())
                                .unwrap_or_else(|| self.types.error());
                            let mp = self.check_match_pattern(&el.pattern, ty, seen_bindings);
                            if let Some(p) = pos {
                                out_args[p] = mp;
                            }
                        }
                    }
                }
                MatPat::Ctor {
                    ctor: Ctor::Product { arity: total },
                    args: out_args,
                }
            }
            Ty::FixedArray { elem, len } => {
                let total = len as usize;
                self.check_tuple_pattern_len(
                    pattern.span,
                    unwrapped,
                    elements.len(),
                    rest_idx,
                    total,
                );
                let mut out_args = if len <= MAX_EXHAUSTIVE_FIXED_LEN {
                    vec![MatPat::Wild; total]
                } else {
                    Vec::new()
                };
                for (idx, el) in elements.iter().enumerate() {
                    if rest_idx == Some(idx) {
                        let fixed = elements.len().saturating_sub(1);
                        let rem = total.saturating_sub(fixed);
                        let rest_ty = if rem >= 1 {
                            self.types.intern_fixed_array(elem, rem as u64)
                        } else {
                            self.prelude.array_ty(self.types, elem)
                        };
                        self.check_match_pattern(&el.pattern, rest_ty, seen_bindings);
                    } else {
                        let mp = self.check_match_pattern(&el.pattern, elem, seen_bindings);
                        if len <= MAX_EXHAUSTIVE_FIXED_LEN {
                            let pos = match rest_idx {
                                Some(ri) if idx > ri => total.checked_sub(elements.len() - idx),
                                _ => Some(idx),
                            };
                            if let Some(p) = pos {
                                if p < total {
                                    out_args[p] = mp;
                                }
                            }
                        }
                    }
                }
                if len <= MAX_EXHAUSTIVE_FIXED_LEN {
                    MatPat::Ctor {
                        ctor: Ctor::Product { arity: total },
                        args: out_args,
                    }
                } else {
                    MatPat::Ctor {
                        ctor: Ctor::Opaque,
                        args: Vec::new(),
                    }
                }
            }
            Ty::Error => MatPat::Wild,
            _ => {
                if let Some((elem_ty, rest_ty)) = self.extract_seq_pattern_types(unwrapped) {
                    for (idx, el) in elements.iter().enumerate() {
                        let ty = if rest_idx == Some(idx) {
                            rest_ty
                        } else {
                            elem_ty
                        };
                        self.check_match_pattern(&el.pattern, ty, seen_bindings);
                    }
                    return MatPat::Ctor {
                        ctor: Ctor::Opaque,
                        args: Vec::new(),
                    };
                }
                let ty_str = self.types.format_ty(unwrapped, self.symbols);
                self.diagnostics.push(diagnostic::type_mismatch(
                    self.file_id,
                    pattern.span,
                    &format!("tuple of {} element(s)", elements.len()),
                    &ty_str,
                ));
                MatPat::Ctor {
                    ctor: Ctor::Opaque,
                    args: Vec::new(),
                }
            }
        }
    }

    /// Declares a binding inside a `switch` arm scope while rejecting duplicate names in the same pattern.
    fn declare_match_binding(
        &mut self,
        ident: &Ident,
        ty: TyId,
        binding: BindingKind,
        seen_bindings: &mut HashSet<String>,
    ) -> Option<SymbolId> {
        if !seen_bindings.insert(ident.as_str().to_string()) {
            self.diagnostics.push(diagnostic::duplicate_definition(
                self.file_id,
                ident.span,
                ident.as_str(),
                self.file_id,
                ident.span,
            ));
            return None;
        }
        let sym = Symbol::new(
            ident.as_str(),
            SymbolKind::Variable {
                binding,
                is_global: false,
            },
            self.module.module_id,
            self.file_id,
            ident.span,
            Visibility::ModulePrivate,
        )
        .with_ty(ty);
        match self.symbols.declare(self.state.current_scope, sym) {
            Ok(sym_id) => {
                self.module.set_span_symbol(ident.span, sym_id);
                self.state.infer.track_symbol(sym_id);
                Some(sym_id)
            }
            Err(err) => {
                let prev = self.symbols.get(err.existing);
                self.diagnostics.push(diagnostic::duplicate_definition(
                    self.file_id,
                    ident.span,
                    ident.as_str(),
                    prev.file_id,
                    prev.span,
                ));
                None
            }
        }
    }
}

// =============================================================================
// 4. Maranget Pattern Matrix Algorithm (Exhaustiveness & Usefulness)
// =============================================================================

/// Builds a type-parameter substitution map from parallel `type_params` and `type_args` slices.
fn build_type_param_subst(type_params: &[SymbolId], type_args: &[TyId]) -> HashMap<SymbolId, TyId> {
    let mut subst = HashMap::with_capacity(type_params.len());
    for (&tp_id, &arg_ty) in type_params.iter().zip(type_args.iter()) {
        subst.insert(tp_id, arg_ty);
    }
    subst
}

/// Returns `true` when a `switch` statement on `ty` requires exhaustive coverage (`enum`, `bool`, or closed tuples).
fn requires_stmt_exhaustiveness(types: &TypeInterner, symbols: &SymbolTable, ty: TyId) -> bool {
    let unwrapped = unwrap_ref(types, ty);
    match types.get(unwrapped) {
        Ty::Primitive(PrimitiveTy::Bool | PrimitiveTy::Never) => true,
        Ty::Named { symbol, .. } => {
            matches!(symbols.get(*symbol).kind, SymbolKind::Enum { .. })
        }
        Ty::Tuple(elems) if !elems.is_empty() => elems
            .iter()
            .all(|&e| requires_stmt_exhaustiveness(types, symbols, e)),
        _ => false,
    }
}

/// Lists all finite constructors for `ty` in deterministic order, or `None` if `ty` has an open domain.
fn finite_constructors(types: &TypeInterner, symbols: &SymbolTable, ty: TyId) -> Option<Vec<Ctor>> {
    let unwrapped = unwrap_ref(types, ty);
    match types.get(unwrapped) {
        Ty::Primitive(PrimitiveTy::Bool) => Some(vec![Ctor::Bool(true), Ctor::Bool(false)]),
        Ty::Primitive(PrimitiveTy::Never) => Some(Vec::new()),
        Ty::Tuple(elems) => Some(vec![Ctor::Product { arity: elems.len() }]),
        Ty::AnonymousStruct { fields, .. } => Some(vec![Ctor::Product {
            arity: fields.len(),
        }]),
        Ty::FixedArray { len, .. } if *len <= MAX_EXHAUSTIVE_FIXED_LEN => {
            Some(vec![Ctor::Product {
                arity: *len as usize,
            }])
        }
        Ty::Named { symbol, .. } => match &symbols.get(*symbol).kind {
            SymbolKind::Struct { fields, .. } => Some(vec![Ctor::Product {
                arity: fields.len(),
            }]),
            SymbolKind::Enum { member_scope, .. } => {
                let mut variants: Vec<(u32, usize)> = symbols
                    .scope(*member_scope)
                    .bindings()
                    .values()
                    .filter_map(|&id| match &symbols.get(id).kind {
                        SymbolKind::EnumVariant {
                            variant_index,
                            payload_types,
                            ..
                        } => Some((*variant_index, payload_types.len())),
                        _ => None,
                    })
                    .collect();
                variants.sort_by_key(|(idx, _)| *idx);
                Some(
                    variants
                        .into_iter()
                        .map(|(variant_idx, arity)| Ctor::EnumVariant {
                            enum_sym: *symbol,
                            variant_idx,
                            arity,
                        })
                        .collect(),
                )
            }
            _ => None,
        },
        _ => None,
    }
}

/// Returns the argument column types produced by specializing `col_ty` on constructor `ctor`.
fn ctor_arg_types(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    col_ty: TyId,
    ctor: &Ctor,
) -> Vec<TyId> {
    let unwrapped = unwrap_ref(types, col_ty);
    match ctor {
        Ctor::Product { .. } => match types.get(unwrapped).clone() {
            Ty::Tuple(elems) => elems,
            Ty::AnonymousStruct { fields, .. } => fields.into_iter().map(|f| f.ty).collect(),
            Ty::FixedArray { elem, len } => vec![elem; len as usize],
            Ty::Named { symbol, type_args } => match symbols.get(symbol).kind.clone() {
                SymbolKind::Struct {
                    type_params,
                    fields,
                    ..
                } => {
                    let subst = build_type_param_subst(&type_params, &type_args);
                    fields
                        .into_iter()
                        .map(|f_id| {
                            let raw = symbols.get(f_id).ty.unwrap_or_else(|| types.error());
                            substitute_type(types, raw, &subst)
                        })
                        .collect()
                }
                _ => Vec::new(),
            },
            _ => Vec::new(),
        },
        Ctor::EnumVariant {
            enum_sym,
            variant_idx,
            ..
        } => {
            let type_args = match types.get(unwrapped).clone() {
                Ty::Named { symbol, type_args } if symbol == *enum_sym => type_args,
                _ => Vec::new(),
            };
            let SymbolKind::Enum {
                type_params,
                member_scope,
                ..
            } = symbols.get(*enum_sym).kind.clone()
            else {
                return Vec::new();
            };
            let subst = build_type_param_subst(&type_params, &type_args);
            for &id in symbols.scope(member_scope).bindings().values() {
                if let SymbolKind::EnumVariant {
                    variant_index,
                    payload_types,
                    ..
                } = &symbols.get(id).kind
                {
                    if *variant_index == *variant_idx {
                        return payload_types
                            .iter()
                            .map(|(_, ty)| substitute_type(types, *ty, &subst))
                            .collect();
                    }
                }
            }
            Vec::new()
        }
        _ => Vec::new(),
    }
}

/// Returns the arity (number of sub-pattern columns) of `ctor`.
#[inline]
fn ctor_arity(ctor: &Ctor) -> usize {
    match ctor {
        Ctor::EnumVariant { arity, .. } | Ctor::Product { arity } => *arity,
        _ => 0,
    }
}

/// Specializes a single matrix row against constructor `ctor`, returning `None` if incompatible.
fn specialize_row(row: &[MatPat], ctor: &Ctor) -> Option<Vec<MatPat>> {
    let first = row.first()?;
    let rest = &row[1..];
    match first {
        MatPat::Wild => {
            let mut out = vec![MatPat::Wild; ctor_arity(ctor)];
            out.extend_from_slice(rest);
            Some(out)
        }
        MatPat::Ctor { ctor: rc, args } if rc == ctor => {
            let mut out = args.clone();
            out.extend_from_slice(rest);
            Some(out)
        }
        MatPat::Ctor { .. } => None,
    }
}

/// Specializes all compatible rows in `matrix` against constructor `ctor`.
fn specialize_matrix(matrix: &[Vec<MatPat>], ctor: &Ctor) -> Vec<Vec<MatPat>> {
    matrix
        .iter()
        .filter_map(|row| specialize_row(row, ctor))
        .collect()
}

/// Builds the Maranget default matrix containing rows whose first column is a wildcard.
fn default_matrix(matrix: &[Vec<MatPat>]) -> Vec<Vec<MatPat>> {
    matrix
        .iter()
        .filter_map(|row| match row.first() {
            Some(MatPat::Wild) => Some(row[1..].to_vec()),
            _ => None,
        })
        .collect()
}

/// Maranget usefulness predicate: returns `true` if `row` matches at least one value not covered by `matrix`.
fn is_useful(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    matrix: &[Vec<MatPat>],
    col_tys: &[TyId],
    row: &[MatPat],
    depth: usize,
) -> bool {
    if depth >= MAX_MARANGET_DEPTH {
        return true;
    }
    if matrix.is_empty() {
        return true;
    }
    if col_tys.is_empty() || row.is_empty() {
        return false;
    }

    let first_col_ty = col_tys[0];
    let rest_tys = &col_tys[1..];
    match &row[0] {
        // Opaque refutable patterns never get covered by other opaque patterns, only by a prior Wild.
        MatPat::Ctor {
            ctor: Ctor::Opaque, ..
        } => {
            let def = default_matrix(matrix);
            is_useful(types, symbols, &def, rest_tys, &row[1..], depth + 1)
        }
        MatPat::Ctor { ctor, .. } => {
            let spec_mat = specialize_matrix(matrix, ctor);
            let mut spec_tys = ctor_arg_types(types, symbols, first_col_ty, ctor);
            spec_tys.extend_from_slice(rest_tys);
            let spec_row = specialize_row(row, ctor).expect("row matches its own ctor");
            is_useful(types, symbols, &spec_mat, &spec_tys, &spec_row, depth + 1)
        }
        MatPat::Wild => {
            let mut present = HashSet::new();
            for mrow in matrix {
                if let Some(MatPat::Ctor { ctor, .. }) = mrow.first() {
                    if *ctor != Ctor::Opaque {
                        present.insert(ctor.clone());
                    }
                }
            }
            if let Some(all_ctors) = finite_constructors(types, symbols, first_col_ty) {
                let is_complete = all_ctors.iter().all(|c| present.contains(c));
                if is_complete {
                    return all_ctors.iter().any(|ctor| {
                        let spec_mat = specialize_matrix(matrix, ctor);
                        let mut spec_tys = ctor_arg_types(types, symbols, first_col_ty, ctor);
                        spec_tys.extend_from_slice(rest_tys);
                        let mut spec_row = vec![MatPat::Wild; ctor_arity(ctor)];
                        spec_row.extend_from_slice(&row[1..]);
                        is_useful(types, symbols, &spec_mat, &spec_tys, &spec_row, depth + 1)
                    });
                }
            }
            let def = default_matrix(matrix);
            is_useful(types, symbols, &def, rest_tys, &row[1..], depth + 1)
        }
    }
}

/// Computes a human-readable example pattern uncovered by `matrix`, or `None` if exhaustive.
fn find_missing_witness(
    types: &mut TypeInterner,
    symbols: &SymbolTable,
    matrix: &[Vec<MatPat>],
    col_tys: &[TyId],
    depth: usize,
) -> Option<Vec<String>> {
    if depth >= MAX_MARANGET_DEPTH {
        return Some(vec!["_".to_string(); col_tys.len()]);
    }
    if col_tys.is_empty() {
        return matrix.is_empty().then(Vec::new);
    }
    let first_col_ty = col_tys[0];
    let rest_tys = &col_tys[1..];

    if let Some(all_ctors) = finite_constructors(types, symbols, first_col_ty) {
        let mut present = HashSet::new();
        for mrow in matrix {
            if let Some(MatPat::Ctor { ctor, .. }) = mrow.first() {
                if *ctor != Ctor::Opaque {
                    present.insert(ctor.clone());
                }
            }
        }
        let is_complete = all_ctors.iter().all(|c| present.contains(c));
        if is_complete {
            for ctor in &all_ctors {
                let spec_mat = specialize_matrix(matrix, ctor);
                let mut spec_tys = ctor_arg_types(types, symbols, first_col_ty, ctor);
                spec_tys.extend_from_slice(rest_tys);
                if let Some(mut sub) =
                    find_missing_witness(types, symbols, &spec_mat, &spec_tys, depth + 1)
                {
                    let arity = ctor_arity(ctor);
                    let arg_strs: Vec<String> = sub.drain(..arity).collect();
                    let head = format_ctor_witness(types, symbols, first_col_ty, ctor, &arg_strs);
                    sub.insert(0, head);
                    return Some(sub);
                }
            }
            return None;
        }
        let def = default_matrix(matrix);
        let mut rest_witness = find_missing_witness(types, symbols, &def, rest_tys, depth + 1)?;
        let missing = all_ctors.iter().find(|c| !present.contains(*c));
        let head = match missing {
            Some(ctor) => {
                let args = vec!["_".to_string(); ctor_arity(ctor)];
                format_ctor_witness(types, symbols, first_col_ty, ctor, &args)
            }
            None => "_".to_string(),
        };
        rest_witness.insert(0, head);
        return Some(rest_witness);
    }

    let def = default_matrix(matrix);
    let mut rest_witness = find_missing_witness(types, symbols, &def, rest_tys, depth + 1)?;
    rest_witness.insert(0, "_".to_string());
    Some(rest_witness)
}

/// Formats a missing constructor witness for `E3004` diagnostics.
fn format_ctor_witness(
    types: &TypeInterner,
    symbols: &SymbolTable,
    col_ty: TyId,
    ctor: &Ctor,
    args: &[String],
) -> String {
    let unwrapped = unwrap_ref(types, col_ty);
    match ctor {
        Ctor::Bool(b) => b.to_string(),
        Ctor::IntLit(v) => v.to_string(),
        Ctor::FloatLit(bits) => f64::from_bits(*bits).to_string(),
        Ctor::CharLit(c) => format!("'{}'", c),
        Ctor::StrLit(s) => format!("\"{}\"", s),
        Ctor::NullPtr => "null".to_string(),
        Ctor::EnumVariant {
            enum_sym,
            variant_idx,
            arity,
        } => {
            let v_name = match &symbols.get(*enum_sym).kind {
                SymbolKind::Enum { member_scope, .. } => symbols
                    .scope(*member_scope)
                    .bindings()
                    .values()
                    .find_map(|&id| match &symbols.get(id).kind {
                        SymbolKind::EnumVariant { variant_index, .. }
                            if *variant_index == *variant_idx =>
                        {
                            Some(symbols.get(id).name.clone())
                        }
                        _ => None,
                    })
                    .unwrap_or_else(|| "_".to_string()),
                _ => "_".to_string(),
            };
            if *arity == 0 {
                v_name
            } else {
                format!("{}({})", v_name, args.join(", "))
            }
        }
        Ctor::Product { .. } => match types.get(unwrapped) {
            Ty::Tuple(_) | Ty::FixedArray { .. } => format!("[{}]", args.join(", ")),
            Ty::AnonymousStruct { fields, .. } => {
                let parts: Vec<String> = fields
                    .iter()
                    .zip(args.iter())
                    .map(|(f, a)| format!("{}: {}", f.name, a))
                    .collect();
                format!("{{ {} }}", parts.join(", "))
            }
            Ty::Named { symbol, .. } => {
                let s_name = &symbols.get(*symbol).name;
                if let SymbolKind::Struct { fields, .. } = &symbols.get(*symbol).kind {
                    let parts: Vec<String> = fields
                        .iter()
                        .zip(args.iter())
                        .map(|(&f_id, a)| format!("{}: {}", symbols.get(f_id).name, a))
                        .collect();
                    format!("{} {{ {} }}", s_name, parts.join(", "))
                } else {
                    format!("{} {{ .. }}", s_name)
                }
            }
            _ => "_".to_string(),
        },
        Ctor::Opaque => "_".to_string(),
    }
}
