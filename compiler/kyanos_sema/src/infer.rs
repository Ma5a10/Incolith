// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Local bidirectional type-inference solver with Union-Find `{integer}` constraint tracking.

use kyanos_ast::{NodeId, Span};
use kyanos_diag::{DiagnosticBag, FileId};

use crate::diagnostic;
use crate::model::ModuleSema;
use crate::prelude::PreludeSymbols;
use crate::resolve::int_range;
use crate::subtype;
use crate::symbol::{SymbolId, SymbolKind, SymbolTable};
use crate::types::{
    AnonFieldTy, AnonMethodTy, FnParamTy, FunctionTy, InferVarId, PrimitiveTy, Ty, TyId,
    TypeInterner, TypePredicateTy,
};
use crate::PointerWidth;

/// Constraint level recorded for an unconstrained `{integer}` inference variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum IntConstraint {
    /// Compatible with any integer or floating-point type; defaults to `double` (`f64`).
    AnyNumeric,
    /// Forced to an integer type by bitwise or indexing operations; defaults to `int` (`i32`).
    MustBeInt,
}

/// Source occurrence of an integer literal bound to an inference variable for range validation.
#[derive(Debug, Clone, Copy)]
pub struct IntLitSite {
    pub value: i128,
    pub span: Span,
    pub node_id: NodeId,
}

#[derive(Debug, Clone)]
enum InferNode {
    Link(InferVarId),
    IntLiteral {
        constraint: IntConstraint,
        literals: Vec<IntLitSite>,
    },
    TypeVar {
        span: Span,
    },
    Resolved(TyId),
}

/// Per-function / per-initializer local inference state and Union-Find solver.
#[derive(Debug, Default)]
pub struct InferContext {
    nodes: Vec<InferNode>,
    var_ty_ids: Vec<TyId>,
    tracked_nodes: Vec<NodeId>,
    tracked_symbols: Vec<SymbolId>,
}

impl InferContext {
    /// Creates an empty local [`InferContext`].
    pub fn new() -> Self {
        Self::default()
    }

    /// Allocates a fresh `{integer}` inference variable with an initial `AnyNumeric` constraint.
    pub fn fresh_int_literal(
        &mut self,
        types: &mut TypeInterner,
        value: i128,
        span: Span,
        node_id: NodeId,
    ) -> TyId {
        let var = InferVarId::new(self.nodes.len() as u32);
        let ty_id = types.intern_int_literal(var);
        self.nodes.push(InferNode::IntLiteral {
            constraint: IntConstraint::AnyNumeric,
            literals: vec![IntLitSite {
                value,
                span,
                node_id,
            }],
        });
        self.var_ty_ids.push(ty_id);
        ty_id
    }

    /// Allocates a fresh general local type inference variable (`?T`).
    pub fn fresh_type_var(&mut self, types: &mut TypeInterner, span: Span) -> TyId {
        let var = InferVarId::new(self.nodes.len() as u32);
        let ty_id = types.intern_type_var(var);
        self.nodes.push(InferNode::TypeVar { span });
        self.var_ty_ids.push(ty_id);
        ty_id
    }

    /// Registers an AST `NodeId` whose recorded type should be finalized at scope end.
    #[inline]
    pub fn track_node(&mut self, node_id: NodeId) {
        if !node_id.is_dummy() {
            self.tracked_nodes.push(node_id);
        }
    }

    /// Registers a local `SymbolId` whose recorded type should be finalized at scope end.
    #[inline]
    pub fn track_symbol(&mut self, sym_id: SymbolId) {
        if !sym_id.is_dummy() {
            self.tracked_symbols.push(sym_id);
        }
    }

    /// Finds the Union-Find root representative of `var` with path compression.
    pub fn find(&mut self, var: InferVarId) -> InferVarId {
        let idx = var.as_usize();
        if let InferNode::Link(parent) = self.nodes[idx] {
            let root = self.find(parent);
            self.nodes[idx] = InferNode::Link(root);
            root
        } else {
            var
        }
    }

    /// Finds the Union-Find root representative of `var` without path compression.
    pub fn find_readonly(&self, mut var: InferVarId) -> InferVarId {
        while let InferNode::Link(parent) = self.nodes[var.as_usize()] {
            var = parent;
        }
        var
    }

    /// Resolves top-level inference links without descending into compound type arguments.
    pub fn resolve_shallow(&mut self, types: &TypeInterner, ty: TyId) -> TyId {
        if ty.is_dummy() {
            return ty;
        }
        match types.get(ty) {
            Ty::IntLiteral(var) | Ty::TypeVar(var) => {
                let root = self.find(*var);
                match &self.nodes[root.as_usize()] {
                    InferNode::Resolved(resolved) => *resolved,
                    InferNode::IntLiteral { .. } | InferNode::TypeVar { .. } => {
                        self.var_ty_ids[root.as_usize()]
                    }
                    InferNode::Link(_) => unreachable!("find() always returns a non-link root"),
                }
            }
            _ => ty,
        }
    }

    /// Resolves top-level inference links without mutating union-find links.
    pub fn resolve_shallow_readonly(&self, types: &TypeInterner, ty: TyId) -> TyId {
        if ty.is_dummy() {
            return ty;
        }
        match types.get(ty) {
            Ty::IntLiteral(var) | Ty::TypeVar(var) => {
                let root = self.find_readonly(*var);
                match &self.nodes[root.as_usize()] {
                    InferNode::Resolved(resolved) => *resolved,
                    InferNode::IntLiteral { .. } | InferNode::TypeVar { .. } => {
                        self.var_ty_ids[root.as_usize()]
                    }
                    InferNode::Link(_) => {
                        unreachable!("find_readonly() always returns a non-link root")
                    }
                }
            }
            _ => ty,
        }
    }

    /// Recursively resolves all inference variables nested inside `ty`.
    pub fn resolve_deep(&mut self, types: &mut TypeInterner, ty: TyId) -> TyId {
        let shallow = self.resolve_shallow(types, ty);
        if shallow.is_dummy() {
            return shallow;
        }
        // Recursively resolve nested inference variables inside compound types, re-interning only when
        // a child type changes; leaf/atomic types are returned unchanged.
        match types.get(shallow).clone() {
            Ty::Pointer { is_const, elem } => {
                let new_elem = self.resolve_deep(types, elem);
                if new_elem == elem {
                    shallow
                } else {
                    types.intern_pointer(new_elem, is_const)
                }
            }
            Ty::Reference { is_const, elem } => {
                let new_elem = self.resolve_deep(types, elem);
                if new_elem == elem {
                    shallow
                } else {
                    types.intern_reference(new_elem, is_const)
                }
            }
            Ty::FixedArray { elem, len } => {
                let new_elem = self.resolve_deep(types, elem);
                if new_elem == elem {
                    shallow
                } else {
                    types.intern_fixed_array(new_elem, len)
                }
            }
            Ty::Tuple(elems) => {
                let mut changed = false;
                let new_elems: Vec<TyId> = elems
                    .into_iter()
                    .map(|e| {
                        let ne = self.resolve_deep(types, e);
                        if ne != e {
                            changed = true;
                        }
                        ne
                    })
                    .collect();
                if changed {
                    types.intern_tuple(new_elems)
                } else {
                    shallow
                }
            }
            Ty::AnonymousStruct { fields, methods } => {
                let mut changed = false;
                let new_fields: Vec<AnonFieldTy> = fields
                    .into_iter()
                    .map(|mut f| {
                        let nt = self.resolve_deep(types, f.ty);
                        if nt != f.ty {
                            changed = true;
                            f.ty = nt;
                        }
                        f
                    })
                    .collect();
                let new_methods: Vec<AnonMethodTy> = methods
                    .into_iter()
                    .map(|mut m| {
                        let ns = self.resolve_deep(types, m.sig);
                        if ns != m.sig {
                            changed = true;
                            m.sig = ns;
                        }
                        m
                    })
                    .collect();
                if changed {
                    types.intern_anonymous_struct(new_fields, new_methods)
                } else {
                    shallow
                }
            }
            Ty::Function(mut func) => {
                let mut changed = false;
                for p in &mut func.params {
                    let nt = self.resolve_deep(types, p.ty);
                    if nt != p.ty {
                        changed = true;
                        p.ty = nt;
                    }
                }
                let nret = self.resolve_deep(types, func.ret);
                if nret != func.ret {
                    changed = true;
                    func.ret = nret;
                }
                if let Some(pred) = &mut func.type_predicate {
                    let ntarget = self.resolve_deep(types, pred.target_ty);
                    if ntarget != pred.target_ty {
                        changed = true;
                        pred.target_ty = ntarget;
                    }
                }
                if changed {
                    types.intern_function(func)
                } else {
                    shallow
                }
            }
            Ty::Named { symbol, type_args } => {
                let mut changed = false;
                let new_args: Vec<TyId> = type_args
                    .into_iter()
                    .map(|a| {
                        let na = self.resolve_deep(types, a);
                        if na != a {
                            changed = true;
                        }
                        na
                    })
                    .collect();
                if changed {
                    types.intern_named(symbol, new_args)
                } else {
                    shallow
                }
            }
            Ty::Primitive(_)
            | Ty::TypeParam { .. }
            | Ty::SelfType
            | Ty::IntLiteral(_)
            | Ty::TypeVar(_)
            | Ty::Error => shallow,
        }
    }

    /// Returns the root [`InferVarId`] and constraint if `ty` is an unresolved `{integer}`.
    pub fn is_int_literal(
        &mut self,
        types: &TypeInterner,
        ty: TyId,
    ) -> Option<(InferVarId, IntConstraint)> {
        let resolved = self.resolve_shallow(types, ty);
        if let Ty::IntLiteral(var) = types.get(resolved) {
            let root = self.find(*var);
            if let InferNode::IntLiteral { constraint, .. } = self.nodes[root.as_usize()] {
                return Some((root, constraint));
            }
        }
        None
    }

    /// Returns the root [`InferVarId`] if `ty` is an unresolved general [`Ty::TypeVar`].
    pub fn is_type_var(&mut self, types: &TypeInterner, ty: TyId) -> Option<InferVarId> {
        let resolved = self.resolve_shallow(types, ty);
        if let Ty::TypeVar(var) = types.get(resolved) {
            let root = self.find(*var);
            if matches!(self.nodes[root.as_usize()], InferNode::TypeVar { .. }) {
                return Some(root);
            }
        }
        None
    }

    /// Constrains `ty` to be an integer type, promoting `{integer}` / `?T` to `MustBeInt`.
    #[allow(clippy::too_many_arguments)]
    pub fn require_integer(
        &mut self,
        types: &mut TypeInterner,
        symbols: &SymbolTable,
        diagnostics: &mut DiagnosticBag,
        file_id: FileId,
        ty: TyId,
        span: Span,
        context_msg: &str,
    ) -> TyId {
        let resolved = self.resolve_shallow(types, ty);
        if types.is_error(resolved) || resolved == types.never() {
            return resolved;
        }
        match types.get(resolved).clone() {
            Ty::Primitive(p) if p.is_integer() => resolved,
            Ty::IntLiteral(var) => {
                let root = self.find(var);
                if let InferNode::IntLiteral { constraint, .. } = &mut self.nodes[root.as_usize()] {
                    *constraint = IntConstraint::MustBeInt;
                }
                self.var_ty_ids[root.as_usize()]
            }
            Ty::TypeVar(var) => {
                let root = self.find(var);
                self.nodes[root.as_usize()] = InferNode::IntLiteral {
                    constraint: IntConstraint::MustBeInt,
                    literals: Vec::new(),
                };
                let int_lit_ty = types.intern_int_literal(root);
                self.var_ty_ids[root.as_usize()] = int_lit_ty;
                int_lit_ty
            }
            _ => {
                let found = types.format_ty(resolved, symbols);
                diagnostics.push(diagnostic::invalid_cast_or_operator(
                    file_id,
                    span,
                    format!(
                        "{}: expected an integer type, found `{}`",
                        context_msg, found
                    ),
                ));
                types.error()
            }
        }
    }

    /// Constrains `ty` to be a numeric (integer or floating-point) type.
    #[allow(clippy::too_many_arguments)]
    pub fn require_numeric(
        &mut self,
        types: &mut TypeInterner,
        symbols: &SymbolTable,
        diagnostics: &mut DiagnosticBag,
        file_id: FileId,
        ty: TyId,
        span: Span,
        context_msg: &str,
    ) -> TyId {
        let resolved = self.resolve_shallow(types, ty);
        if types.is_error(resolved) || resolved == types.never() {
            return resolved;
        }
        match types.get(resolved) {
            Ty::Primitive(p) if p.is_numeric() => resolved,
            Ty::IntLiteral(_) | Ty::TypeVar(_) => resolved,
            _ => {
                let found = types.format_ty(resolved, symbols);
                diagnostics.push(diagnostic::invalid_cast_or_operator(
                    file_id,
                    span,
                    format!(
                        "{}: expected a numeric type, found `{}`",
                        context_msg, found
                    ),
                ));
                types.error()
            }
        }
    }

    /// Unifies `a` and `b`, propagating `{integer}` / `?T` constraints and checking integer bounds.
    #[allow(clippy::too_many_arguments)]
    pub fn unify(
        &mut self,
        types: &mut TypeInterner,
        _symbols: &SymbolTable,
        diagnostics: &mut DiagnosticBag,
        file_id: FileId,
        pointer_width: PointerWidth,
        a: TyId,
        b: TyId,
        _span: Span,
    ) -> Option<TyId> {
        let a = self.resolve_shallow(types, a);
        let b = self.resolve_shallow(types, b);

        if a == b {
            return Some(a);
        }
        if types.is_error(a) || types.is_error(b) {
            return Some(types.error());
        }
        if a == types.never() {
            return Some(b);
        }
        if b == types.never() {
            return Some(a);
        }

        // Unify the shallow-resolved pair `(a, b)`:
        // - TypeVar: union with another TypeVar, link to IntLiteral, or bind after an occurs check.
        // - IntLiteral: merge IntLiteral constraints/sites, or bind and range-check against Primitive.
        // - Compound types (Named/FixedArray/Tuple/Pointer/Reference/Function): unify recursively on matching shape.
        // - All other mismatched pairs fail with `None`.
        match (types.get(a).clone(), types.get(b).clone()) {
            (Ty::TypeVar(va), Ty::TypeVar(vb)) => {
                let ra = self.find(va);
                let rb = self.find(vb);
                if ra != rb {
                    self.nodes[rb.as_usize()] = InferNode::Link(ra);
                }
                Some(self.var_ty_ids[ra.as_usize()])
            }
            (Ty::TypeVar(va), _) => {
                let ra = self.find(va);
                if self.occurs_in(types, ra, b) {
                    return None;
                }
                if let Ty::IntLiteral(vb) = types.get(b) {
                    let rb = self.find(*vb);
                    self.nodes[ra.as_usize()] = InferNode::Link(rb);
                    Some(self.var_ty_ids[rb.as_usize()])
                } else {
                    self.nodes[ra.as_usize()] = InferNode::Resolved(b);
                    Some(b)
                }
            }
            (_, Ty::TypeVar(vb)) => {
                let rb = self.find(vb);
                if self.occurs_in(types, rb, a) {
                    return None;
                }
                if let Ty::IntLiteral(va) = types.get(a) {
                    let ra = self.find(*va);
                    self.nodes[rb.as_usize()] = InferNode::Link(ra);
                    Some(self.var_ty_ids[ra.as_usize()])
                } else {
                    self.nodes[rb.as_usize()] = InferNode::Resolved(a);
                    Some(a)
                }
            }
            (Ty::IntLiteral(va), Ty::IntLiteral(vb)) => {
                let ra = self.find(va);
                let rb = self.find(vb);
                if ra != rb {
                    let (c_a, lits_a) = match self.nodes[ra.as_usize()].clone() {
                        InferNode::IntLiteral {
                            constraint,
                            literals,
                        } => (constraint, literals),
                        _ => (IntConstraint::AnyNumeric, Vec::new()),
                    };
                    let (c_b, mut lits_b) = match self.nodes[rb.as_usize()].clone() {
                        InferNode::IntLiteral {
                            constraint,
                            literals,
                        } => (constraint, literals),
                        _ => (IntConstraint::AnyNumeric, Vec::new()),
                    };
                    let mut combined = lits_a;
                    combined.append(&mut lits_b);
                    self.nodes[rb.as_usize()] = InferNode::Link(ra);
                    self.nodes[ra.as_usize()] = InferNode::IntLiteral {
                        constraint: c_a.max(c_b),
                        literals: combined,
                    };
                }
                Some(self.var_ty_ids[ra.as_usize()])
            }
            (Ty::IntLiteral(v), Ty::Primitive(p)) => {
                self.bind_int_literal_to_primitive(types, diagnostics, file_id, pointer_width, v, p)
            }
            (Ty::Primitive(p), Ty::IntLiteral(v)) => {
                self.bind_int_literal_to_primitive(types, diagnostics, file_id, pointer_width, v, p)
            }
            (
                Ty::Named {
                    symbol: sa,
                    type_args: args_a,
                },
                Ty::Named {
                    symbol: sb,
                    type_args: args_b,
                },
            ) if sa == sb && args_a.len() == args_b.len() => {
                let mut unified_args = Vec::with_capacity(args_a.len());
                for (&xa, &xb) in args_a.iter().zip(args_b.iter()) {
                    unified_args.push(self.unify(
                        types,
                        _symbols,
                        diagnostics,
                        file_id,
                        pointer_width,
                        xa,
                        xb,
                        _span,
                    )?);
                }
                Some(types.intern_named(sa, unified_args))
            }
            (Ty::FixedArray { elem: ea, len: la }, Ty::FixedArray { elem: eb, len: lb })
                if la == lb =>
            {
                let elem = self.unify(
                    types,
                    _symbols,
                    diagnostics,
                    file_id,
                    pointer_width,
                    ea,
                    eb,
                    _span,
                )?;
                Some(types.intern_fixed_array(elem, la))
            }
            (Ty::Tuple(ea), Ty::Tuple(eb)) if ea.len() == eb.len() => {
                let mut elems = Vec::with_capacity(ea.len());
                for (&xa, &xb) in ea.iter().zip(eb.iter()) {
                    elems.push(self.unify(
                        types,
                        _symbols,
                        diagnostics,
                        file_id,
                        pointer_width,
                        xa,
                        xb,
                        _span,
                    )?);
                }
                Some(types.intern_tuple(elems))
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
            ) if fa.len() == fb.len() && ma.len() == mb.len() => {
                let mut fields = Vec::with_capacity(fa.len());
                for (a, b) in fa.iter().zip(fb.iter()) {
                    if a.name != b.name
                        || a.is_readonly != b.is_readonly
                        || a.is_optional != b.is_optional
                    {
                        return None;
                    }
                    let ty = self.unify(
                        types,
                        _symbols,
                        diagnostics,
                        file_id,
                        pointer_width,
                        a.ty,
                        b.ty,
                        _span,
                    )?;
                    fields.push(AnonFieldTy {
                        name: a.name.clone(),
                        ty,
                        is_readonly: a.is_readonly,
                        is_optional: a.is_optional,
                    });
                }
                let mut methods = Vec::with_capacity(ma.len());
                for (a, b) in ma.iter().zip(mb.iter()) {
                    if a.name != b.name || a.is_optional != b.is_optional {
                        return None;
                    }
                    let sig = self.unify(
                        types,
                        _symbols,
                        diagnostics,
                        file_id,
                        pointer_width,
                        a.sig,
                        b.sig,
                        _span,
                    )?;
                    methods.push(AnonMethodTy {
                        name: a.name.clone(),
                        sig,
                        is_optional: a.is_optional,
                    });
                }
                Some(types.intern_anonymous_struct(fields, methods))
            }
            (
                Ty::Pointer {
                    is_const: ca,
                    elem: ea,
                },
                Ty::Pointer {
                    is_const: cb,
                    elem: eb,
                },
            ) if ca == cb => {
                let elem = self.unify(
                    types,
                    _symbols,
                    diagnostics,
                    file_id,
                    pointer_width,
                    ea,
                    eb,
                    _span,
                )?;
                Some(types.intern_pointer(elem, ca))
            }
            (
                Ty::Reference {
                    is_const: ca,
                    elem: ea,
                },
                Ty::Reference {
                    is_const: cb,
                    elem: eb,
                },
            ) if ca == cb => {
                let elem = self.unify(
                    types,
                    _symbols,
                    diagnostics,
                    file_id,
                    pointer_width,
                    ea,
                    eb,
                    _span,
                )?;
                Some(types.intern_reference(elem, ca))
            }
            (Ty::Function(fa), Ty::Function(fb))
                if fa.type_param_count == fb.type_param_count
                    && fa.is_variadic == fb.is_variadic
                    && fa.params.len() == fb.params.len() =>
            {
                let mut params = Vec::with_capacity(fa.params.len());
                for (pa, pb) in fa.params.iter().zip(fb.params.iter()) {
                    if pa.is_optional != pb.is_optional
                        || pa.is_question_optional != pb.is_question_optional
                        || pa.is_rest != pb.is_rest
                        || pa.is_readonly != pb.is_readonly
                    {
                        return None;
                    }
                    let ty = self.unify(
                        types,
                        _symbols,
                        diagnostics,
                        file_id,
                        pointer_width,
                        pa.ty,
                        pb.ty,
                        _span,
                    )?;
                    params.push(FnParamTy {
                        ty,
                        is_optional: pa.is_optional,
                        is_question_optional: pa.is_question_optional,
                        is_rest: pa.is_rest,
                        is_readonly: pa.is_readonly,
                    });
                }
                let ret = self.unify(
                    types,
                    _symbols,
                    diagnostics,
                    file_id,
                    pointer_width,
                    fa.ret,
                    fb.ret,
                    _span,
                )?;
                let pred = match (fa.type_predicate, fb.type_predicate) {
                    (Some(pa), Some(pb)) if pa.param_index == pb.param_index => {
                        let target_ty = self.unify(
                            types,
                            _symbols,
                            diagnostics,
                            file_id,
                            pointer_width,
                            pa.target_ty,
                            pb.target_ty,
                            _span,
                        )?;
                        Some(TypePredicateTy {
                            param_index: pa.param_index,
                            target_ty,
                        })
                    }
                    (None, None) => None,
                    _ => return None,
                };
                Some(types.intern_function(FunctionTy {
                    type_param_count: fa.type_param_count,
                    params,
                    is_variadic: fa.is_variadic,
                    ret,
                    type_predicate: pred,
                }))
            }
            _ => None,
        }
    }

    /// Checks whether `from` is assignable to `to`, emitting `E2001` on mismatch.
    #[allow(clippy::too_many_arguments)]
    pub fn check_assignable(
        &mut self,
        types: &mut TypeInterner,
        symbols: &SymbolTable,
        prelude: &PreludeSymbols,
        diagnostics: &mut DiagnosticBag,
        file_id: FileId,
        pointer_width: PointerWidth,
        from: TyId,
        to: TyId,
        span: Span,
    ) -> bool {
        let from = self.resolve_shallow(types, from);
        let to = self.resolve_shallow(types, to);

        if types.is_error(from) || types.is_error(to) || from == types.never() {
            return true;
        }

        // Preserve inference variables passed to `Object` (e.g. `console.log(x)`) without premature binding.
        if to == prelude.object_ty && matches!(types.get(from), Ty::IntLiteral(_) | Ty::TypeVar(_))
        {
            return true;
        }

        if subtype::is_assignable(types, symbols, prelude, from, to) {
            return true;
        }

        if self.try_assign_with_inference(
            types,
            symbols,
            prelude,
            diagnostics,
            file_id,
            pointer_width,
            from,
            to,
            span,
        ) {
            return true;
        }

        if self
            .unify(
                types,
                symbols,
                diagnostics,
                file_id,
                pointer_width,
                from,
                to,
                span,
            )
            .is_some()
        {
            return true;
        }

        // When the target is an interface and assignment failed, re-run conformance to surface detailed `E2010` diagnostics instead of a generic `E2001` mismatch.
        if let Ty::Named {
            symbol: iface_sym,
            type_args: iface_args,
        } = types.get(to).clone()
        {
            if matches!(symbols.get(iface_sym).kind, SymbolKind::Interface { .. }) {
                if let Err(reasons) = subtype::check_interface_conformance(
                    types,
                    symbols,
                    prelude,
                    from,
                    iface_sym,
                    &iface_args,
                ) {
                    let msg = reasons.into_iter().next().unwrap_or_else(|| {
                        let expected_str = types.format_ty(to, symbols);
                        let found_str = types.format_ty(from, symbols);
                        format!(
                            "Type `{}` does not implement interface `{}`",
                            found_str, expected_str
                        )
                    });
                    diagnostics.push(diagnostic::interface_conformance_error(file_id, span, msg));
                    return false;
                }
                return true;
            }
        }

        let expected_str = types.format_ty(to, symbols);
        let found_str = types.format_ty(from, symbols);
        diagnostics.push(diagnostic::type_mismatch(
            file_id,
            span,
            &expected_str,
            &found_str,
        ));
        false
    }

    /// Attempts directional assignment checking when `from` or `to` still contains unresolved
    /// inference variables (such as `{integer}` or `TypeVar`) and asymmetric subtyping applies.
    ///
    /// Unlike `subtype::is_assignable` (which requires already-resolved types) and `unify`
    /// (which enforces symmetric equality), this helper bridges two cases:
    /// 1. `AnonymousStruct` -> `AnonymousStruct`: enforces exact field/method shapes and allows
    ///    mutable-to-`readonly` relaxation on fields while recursively checking or unifying
    ///    member types so unresolved `{integer}` literals (e.g., `{ x: 1 }` -> `{ readonly x: int }`)
    ///    can be constrained.
    /// 2. Mutable collection/view -> readonly view (`Array<T> -> ReadonlyArray<T>`,
    ///    `Span<T> -> ReadonlySpan<T>`, `Map<K, V> -> ReadonlyMap<K, V>`): checks nominal view
    ///    compatibility while unifying invariant type arguments across the pair.
    #[allow(clippy::too_many_arguments)]
    fn try_assign_with_inference(
        &mut self,
        types: &mut TypeInterner,
        symbols: &SymbolTable,
        prelude: &PreludeSymbols,
        diagnostics: &mut DiagnosticBag,
        file_id: FileId,
        pointer_width: PointerWidth,
        from: TyId,
        to: TyId,
        span: Span,
    ) -> bool {
        // Dispatch asymmetric subtyping rules that cannot be satisfied by pure symmetric unification.
        match (types.get(from).clone(), types.get(to).clone()) {
            // Exact-shape anonymous struct comparison with mutable -> readonly relaxation and recursive inference.
            (
                Ty::AnonymousStruct {
                    fields: fa,
                    methods: ma,
                },
                Ty::AnonymousStruct {
                    fields: fb,
                    methods: mb,
                },
            ) if fa.len() == fb.len() && ma.len() == mb.len() => {
                for (a, b) in fa.iter().zip(fb.iter()) {
                    if a.name != b.name
                        || a.is_optional != b.is_optional
                        || (a.is_readonly && !b.is_readonly)
                    {
                        return false;
                    }
                    let af = self.resolve_shallow(types, a.ty);
                    let bf = self.resolve_shallow(types, b.ty);
                    if !subtype::is_assignable(types, symbols, prelude, af, bf)
                        && !self.try_assign_with_inference(
                            types,
                            symbols,
                            prelude,
                            diagnostics,
                            file_id,
                            pointer_width,
                            af,
                            bf,
                            span,
                        )
                        && self
                            .unify(
                                types,
                                symbols,
                                diagnostics,
                                file_id,
                                pointer_width,
                                af,
                                bf,
                                span,
                            )
                            .is_none()
                    {
                        return false;
                    }
                }
                for (a, b) in ma.iter().zip(mb.iter()) {
                    if a.name != b.name || a.is_optional != b.is_optional {
                        return false;
                    }
                    if !subtype::is_assignable(types, symbols, prelude, a.sig, b.sig)
                        && self
                            .unify(
                                types,
                                symbols,
                                diagnostics,
                                file_id,
                                pointer_width,
                                a.sig,
                                b.sig,
                                span,
                            )
                            .is_none()
                    {
                        return false;
                    }
                }
                true
            }
            // Mutable-to-readonly view upcasts with invariant type-argument unification.
            (
                Ty::Named {
                    symbol: sub_sym,
                    type_args: sub_args,
                },
                Ty::Named {
                    symbol: base_sym,
                    type_args: base_args,
                },
            ) if ((sub_sym == prelude.array && base_sym == prelude.readonly_array)
                || (sub_sym == prelude.span && base_sym == prelude.readonly_span)
                || (sub_sym == prelude.map && base_sym == prelude.readonly_map))
                && sub_args.len() == base_args.len() =>
            {
                sub_args.iter().zip(base_args.iter()).all(|(&a, &b)| {
                    self.unify(
                        types,
                        symbols,
                        diagnostics,
                        file_id,
                        pointer_width,
                        a,
                        b,
                        span,
                    )
                    .is_some()
                })
            }
            _ => false,
        }
    }

    /// Finalizes all remaining inference variables at scope end and rewrites tracked side-table entries.
    pub fn finalize(
        &mut self,
        types: &mut TypeInterner,
        symbols: &mut SymbolTable,
        module: &mut ModuleSema,
        diagnostics: &mut DiagnosticBag,
        file_id: FileId,
        pointer_width: PointerWidth,
    ) {
        for idx in 0..self.nodes.len() {
            let node = self.nodes[idx].clone();
            match node {
                InferNode::IntLiteral {
                    constraint: IntConstraint::AnyNumeric,
                    ..
                } => {
                    self.nodes[idx] = InferNode::Resolved(types.f64());
                }
                InferNode::IntLiteral {
                    constraint: IntConstraint::MustBeInt,
                    literals,
                } => {
                    let (min_v, max_v) = int_range(PrimitiveTy::I32, pointer_width);
                    for site in literals {
                        if site.value < min_v || site.value > max_v {
                            diagnostics.push(diagnostic::integer_literal_out_of_range(
                                file_id,
                                site.span,
                                site.value,
                                PrimitiveTy::I32.canonical_name(),
                                min_v,
                                max_v,
                            ));
                        }
                    }
                    self.nodes[idx] = InferNode::Resolved(types.i32());
                }
                InferNode::TypeVar { span } => {
                    diagnostics.push(diagnostic::cannot_infer_without_context(
                        file_id,
                        span,
                        "Cannot infer type without an initializer or explicit type annotation",
                    ));
                    self.nodes[idx] = InferNode::Resolved(types.error());
                }
                InferNode::Link(_) | InferNode::Resolved(_) => {}
            }
        }

        let node_ids = std::mem::take(&mut self.tracked_nodes);
        for nid in node_ids {
            if let Some(ty) = module.node_type(nid) {
                let resolved = self.resolve_deep(types, ty);
                module.set_node_type(nid, resolved);
            }
        }

        let sym_ids = std::mem::take(&mut self.tracked_symbols);
        for sid in sym_ids {
            if let Some(ty) = symbols.get(sid).ty {
                let resolved = self.resolve_deep(types, ty);
                symbols.get_mut(sid).ty = Some(resolved);
            }
        }
    }

    /// Binds an `{integer}` inference variable to a concrete numeric primitive `p` with range checks.
    #[allow(clippy::too_many_arguments)]
    fn bind_int_literal_to_primitive(
        &mut self,
        types: &mut TypeInterner,
        diagnostics: &mut DiagnosticBag,
        file_id: FileId,
        pointer_width: PointerWidth,
        var: InferVarId,
        prim: PrimitiveTy,
    ) -> Option<TyId> {
        let root = self.find(var);
        let (constraint, literals) = match self.nodes[root.as_usize()].clone() {
            InferNode::IntLiteral {
                constraint,
                literals,
            } => (constraint, literals),
            _ => return None,
        };

        if prim.is_integer() {
            let (min_v, max_v) = int_range(prim, pointer_width);
            for site in literals {
                if site.value < min_v || site.value > max_v {
                    diagnostics.push(diagnostic::integer_literal_out_of_range(
                        file_id,
                        site.span,
                        site.value,
                        prim.canonical_name(),
                        min_v,
                        max_v,
                    ));
                }
            }
            let prim_ty = types.primitive(prim);
            self.nodes[root.as_usize()] = InferNode::Resolved(prim_ty);
            Some(prim_ty)
        } else if prim.is_float() {
            if constraint == IntConstraint::MustBeInt {
                return None;
            }
            let prim_ty = types.primitive(prim);
            self.nodes[root.as_usize()] = InferNode::Resolved(prim_ty);
            Some(prim_ty)
        } else {
            None
        }
    }

    /// Returns `true` if inference variable `target` appears anywhere inside `ty`.
    fn occurs_in(&mut self, types: &TypeInterner, target: InferVarId, ty: TyId) -> bool {
        let ty = self.resolve_shallow(types, ty);
        match types.get(ty) {
            Ty::TypeVar(v) | Ty::IntLiteral(v) => self.find(*v) == target,
            Ty::Pointer { elem, .. } | Ty::Reference { elem, .. } | Ty::FixedArray { elem, .. } => {
                self.occurs_in(types, target, *elem)
            }
            Ty::Tuple(elems) => elems
                .clone()
                .into_iter()
                .any(|e| self.occurs_in(types, target, e)),
            Ty::Named { type_args, .. } => type_args
                .clone()
                .into_iter()
                .any(|a| self.occurs_in(types, target, a)),
            Ty::AnonymousStruct { fields, methods } => {
                let field_tys: Vec<TyId> = fields.iter().map(|f| f.ty).collect();
                let method_sigs: Vec<TyId> = methods.iter().map(|m| m.sig).collect();
                field_tys
                    .into_iter()
                    .any(|t| self.occurs_in(types, target, t))
                    || method_sigs
                        .into_iter()
                        .any(|s| self.occurs_in(types, target, s))
            }
            Ty::Function(func) => {
                let param_tys: Vec<TyId> = func.params.iter().map(|p| p.ty).collect();
                let ret = func.ret;
                let pred = func.type_predicate.as_ref().map(|p| p.target_ty);
                param_tys
                    .into_iter()
                    .any(|t| self.occurs_in(types, target, t))
                    || self.occurs_in(types, target, ret)
                    || pred.is_some_and(|t| self.occurs_in(types, target, t))
            }
            Ty::Primitive(_) | Ty::TypeParam { .. } | Ty::SelfType | Ty::Error => false,
        }
    }
}
