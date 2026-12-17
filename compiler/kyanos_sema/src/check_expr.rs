// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Pass 3 (expressions): bidirectional expression type synthesis and contextual checking.

use std::collections::{HashMap, HashSet};

use kyanos_ast::{
    Argument, ArrayElement, AssignOp, BinaryOp, BindingTarget, Expr, ExprKind, LiteralKind,
    MemberProperty, NodeId, ObjectMember, ObjectMethod, PostfixUnaryOp, PrefixUnaryOp,
    PropertyName, ReturnType, SizeofTarget, Span, StructFieldInit, StructInstantiationExpr,
    TemplateStringPart,
};

use crate::check_stmt::{OwnerTypeInfo, Pass3Checker, ReturnMode};
use crate::diagnostic;
use crate::model::Resolution;
use crate::resolve::{
    eval_const_int_in_scope, int_range, resolve_type_args_in_scope, substitute_type, ConstEvalError,
};
use crate::subtype::{self, CastCheck};
use crate::symbol::{BindingKind, ScopeKind, Symbol, SymbolId, SymbolKind, Visibility};
use crate::types::{
    AnonFieldTy, AnonMethodTy, FnParamTy, FunctionTy, PrimitiveTy, Ty, TyId, TypePredicateTy,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LvalueError {
    NotAssignable,
    Immutable(&'static str),
}

struct MemberAccessResult {
    resolved: subtype::ResolvedMember,
    recv_ty: Option<TyId>,
    is_super_or_static: bool,
}

enum MemberAccessOutcome {
    Nominal(MemberAccessResult),
    AnonField { idx: usize, ty: TyId },
    AnonMethod { idx: usize, ty: TyId },
    MapKey { val_ty: TyId },
}

impl<'a, 'ast> Pass3Checker<'a, 'ast> {
    /// Checks `expr` under an expected contextual type `expected`, returning its resolved type.
    pub(crate) fn check_expr(&mut self, expr: &'ast Expr, expected: TyId) -> TyId {
        let expected = self.state.infer.resolve_shallow(self.types, expected);
        if expected.is_dummy() || self.types.is_error(expected) {
            return self.synth_expr(expr);
        }

        // Negative integer literal `-N` checked as a single signed literal under `expected`.
        if let ExprKind::UnaryPrefix {
            op: PrefixUnaryOp::Minus,
            target,
        } = &expr.kind
        {
            if let ExprKind::Literal(lit) = &target.kind {
                if let LiteralKind::Integer(int_lit) = &lit.kind {
                    if let Some(neg_val) = (int_lit.value as i128).checked_neg() {
                        let lit_ty = self
                            .state
                            .infer
                            .fresh_int_literal(self.types, neg_val, expr.span, expr.id);
                        self.record_node_type(target.id, lit_ty);
                        self.record_node_type(expr.id, lit_ty);
                        self.state.infer.check_assignable(
                            self.types,
                            self.symbols,
                            self.prelude,
                            self.diagnostics,
                            self.file_id,
                            self.options.pointer_width,
                            lit_ty,
                            expected,
                            expr.span,
                        );
                        return self.state.infer.resolve_shallow(self.types, lit_ty);
                    }
                }
            }
        }

        if let Some(inner_ty) = self.prelude.as_option(self.types, expected) {
            if let Some(opt_res) = self.try_check_option_variant(expr, expected, inner_ty) {
                return opt_res;
            }
        }

        match &expr.kind {
            ExprKind::Literal(lit) => match &lit.kind {
                LiteralKind::Integer(int_lit) => {
                    let lit_ty = self.state.infer.fresh_int_literal(
                        self.types,
                        int_lit.value as i128,
                        expr.span,
                        expr.id,
                    );
                    self.record_node_type(expr.id, lit_ty);
                    self.state.infer.check_assignable(
                        self.types,
                        self.symbols,
                        self.prelude,
                        self.diagnostics,
                        self.file_id,
                        self.options.pointer_width,
                        lit_ty,
                        expected,
                        expr.span,
                    );
                    self.state.infer.resolve_shallow(self.types, lit_ty)
                }
                LiteralKind::Float(_) => {
                    let ty = if expected == self.types.f32() {
                        self.types.f32()
                    } else {
                        self.types.f64()
                    };
                    self.record_node_type(expr.id, ty);
                    self.state.infer.check_assignable(
                        self.types,
                        self.symbols,
                        self.prelude,
                        self.diagnostics,
                        self.file_id,
                        self.options.pointer_width,
                        ty,
                        expected,
                        expr.span,
                    );
                    ty
                }
                LiteralKind::Null => {
                    let accepts_null = self.prelude.as_option(self.types, expected).is_some()
                        || matches!(
                            self.types.get(expected),
                            Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr)
                        );
                    let ty = if accepts_null {
                        expected
                    } else {
                        let exp_str = self.types.format_ty(expected, self.symbols);
                        self.diagnostics.push(diagnostic::type_mismatch(
                            self.file_id,
                            expr.span,
                            &exp_str,
                            "null",
                        ));
                        self.types.error()
                    };
                    self.record_node_type(expr.id, ty)
                }
                _ => {
                    let found = self.synth_expr(expr);
                    self.state.infer.check_assignable(
                        self.types,
                        self.symbols,
                        self.prelude,
                        self.diagnostics,
                        self.file_id,
                        self.options.pointer_width,
                        found,
                        expected,
                        expr.span,
                    );
                    found
                }
            },
            ExprKind::Parenthesized(inner) => {
                let ty = self.check_expr(inner, expected);
                self.record_node_type(expr.id, ty)
            }
            ExprKind::Array(elems) => self.check_array_literal(expr, elems, Some(expected)),
            ExprKind::Object(members) => self.check_object_literal(expr, members, Some(expected)),
            ExprKind::Ternary {
                condition,
                then_expr,
                else_expr,
            } => {
                let bool_ty = self.types.bool();
                self.check_expr(condition, bool_ty);
                let t1 = self.check_expr(then_expr, expected);
                let t2 = self.check_expr(else_expr, expected);
                let ty = if self.types.is_error(t1) || self.types.is_error(t2) {
                    self.types.error()
                } else {
                    self.state.infer.resolve_shallow(self.types, expected)
                };
                self.record_node_type(expr.id, ty)
            }
            ExprKind::UnaryPrefix {
                op: PrefixUnaryOp::AddressOf,
                target,
            } => {
                if matches!(
                    self.types.get(expected),
                    Ty::Pointer { .. } | Ty::Reference { .. }
                ) {
                    self.check_address_of(expr, target, Some(expected))
                } else {
                    let found = self.synth_expr(expr);
                    self.state.infer.check_assignable(
                        self.types,
                        self.symbols,
                        self.prelude,
                        self.diagnostics,
                        self.file_id,
                        self.options.pointer_width,
                        found,
                        expected,
                        expr.span,
                    );
                    found
                }
            }
            _ => {
                let found = self.synth_expr(expr);
                self.state.infer.check_assignable(
                    self.types,
                    self.symbols,
                    self.prelude,
                    self.diagnostics,
                    self.file_id,
                    self.options.pointer_width,
                    found,
                    expected,
                    expr.span,
                );
                found
            }
        }
    }

    /// Synthesizes the semantic type of `expr` bottom-up and records it on `expr.id`.
    pub(crate) fn synth_expr(&mut self, expr: &'ast Expr) -> TyId {
        let ty = match &expr.kind {
            ExprKind::Literal(lit) => match &lit.kind {
                LiteralKind::Unit => self.types.void(),
                LiteralKind::Integer(int_lit) => self.state.infer.fresh_int_literal(
                    self.types,
                    int_lit.value as i128,
                    expr.span,
                    expr.id,
                ),
                LiteralKind::Float(_) => self.types.f64(),
                LiteralKind::String(_) => self.types.string(),
                LiteralKind::CString(_) => {
                    let u8_ty = self.types.u8();
                    self.types.intern_pointer(u8_ty, true)
                }
                LiteralKind::Char(_) => self.types.char(),
                LiteralKind::Bool(_) => self.types.bool(),
                LiteralKind::Null => {
                    self.diagnostics
                        .push(diagnostic::cannot_infer_without_context(
                        self.file_id,
                        expr.span,
                        "Cannot infer type for `null` without an explicit `T?` or pointer context",
                    ));
                    self.types.error()
                }
                LiteralKind::BigInt(_) => self.types.error(),
            },
            ExprKind::Ident(ident) => self.synth_ident(expr, ident),
            ExprKind::This => {
                if self.state.in_default_arg {
                    self.diagnostics.push(diagnostic::invalid_self_or_super(
                        self.file_id,
                        expr.span,
                        "`this` cannot be used in a default parameter expression",
                    ));
                    self.types.error()
                } else if let Some(owner) = self.state.owner_type {
                    if owner.is_static {
                        self.diagnostics.push(diagnostic::invalid_self_or_super(
                            self.file_id,
                            expr.span,
                            "`this` cannot be used inside a `static` method or accessor",
                        ));
                        self.types.error()
                    } else {
                        owner.self_ty
                    }
                } else {
                    self.diagnostics.push(diagnostic::invalid_self_or_super(
                        self.file_id,
                        expr.span,
                        "`this` can only be used inside an instance method, constructor, or accessor",
                    ));
                    self.types.error()
                }
            }
            ExprKind::Super => {
                let message = if self.state.in_default_arg {
                    "`super` cannot be used in a default parameter expression"
                } else {
                    "`super` can only be used as a constructor call `super(...)` or member prefix `super.member`"
                };
                self.diagnostics.push(diagnostic::invalid_self_or_super(
                    self.file_id,
                    expr.span,
                    message,
                ));
                self.types.error()
            }
            ExprKind::Parenthesized(inner) => self.synth_expr(inner),
            ExprKind::Sequence(exprs) => {
                let mut last = self.types.void();
                for e in exprs {
                    last = self.synth_expr(e);
                }
                last
            }
            ExprKind::Array(elems) => self.check_array_literal(expr, elems, None),
            ExprKind::Object(members) => self.check_object_literal(expr, members, None),
            ExprKind::StructInstantiation(si) => self.synth_struct_instantiation(expr, si),
            ExprKind::TemplateString(parts) => self.synth_template_string(parts),
            ExprKind::UnaryPrefix { op, target } => self.synth_unary_prefix(expr, *op, target),
            ExprKind::UnaryPostfix { op, target } => self.synth_unary_postfix(expr, *op, target),
            ExprKind::Binary { op, left, right } => self.synth_binary(expr, *op, left, right),
            ExprKind::Assign { op, target, value } => self.synth_assign(expr, *op, target, value),
            ExprKind::Ternary {
                condition,
                then_expr,
                else_expr,
            } => self.synth_ternary(expr, condition, then_expr, else_expr),
            ExprKind::Cast {
                expr: inner,
                ty: ast_ty,
            } => self.synth_cast(expr, inner, ast_ty),
            ExprKind::TypeTest {
                expr: inner,
                ty: ast_ty,
            } => {
                self.synth_expr(inner);
                let _target_ty = self.resolve_ast_type(ast_ty);
                self.types.bool()
            }
            ExprKind::Sizeof(target) => {
                match target {
                    SizeofTarget::Type(ast_ty) => {
                        self.resolve_ast_type(ast_ty);
                    }
                    SizeofTarget::Expr(inner) => {
                        self.synth_expr(inner);
                    }
                }
                self.types.usize()
            }
            ExprKind::Member {
                target,
                property,
                is_optional,
            } => {
                if *is_optional {
                    self.types.error()
                } else {
                    self.synth_member(expr, target, property)
                }
            }
            ExprKind::Index {
                target,
                index,
                is_optional,
            } => {
                if *is_optional {
                    self.types.error()
                } else {
                    self.synth_index(expr, target, index)
                }
            }
            ExprKind::Call {
                callee,
                type_arguments,
                args,
            } => self.synth_call(expr, callee, type_arguments.as_deref(), args),
            ExprKind::New {
                callee,
                type_arguments,
                args,
            } => self.synth_new(expr, callee, type_arguments.as_deref(), args.as_deref()),
            ExprKind::Unsafe(block) => {
                self.check_block_stmts(block, true);
                self.types.void()
            }
            // Phase 4-5 constructs: skip silently with `Ty::Error` so no false diagnostics appear.
            ExprKind::ArrowFunction(_)
            | ExprKind::Switch { .. }
            | ExprKind::PredefinedTypeMember { .. }
            | ExprKind::Error => self.types.error(),
        };

        self.record_node_type(expr.id, ty)
    }

    /// Resolves a standalone identifier expression and triggers on-demand inference if needed.
    fn synth_ident(&mut self, expr: &'ast Expr, ident: &kyanos_ast::Ident) -> TyId {
        if let Some(err_ty) = self.check_forbidden_default_param_ident(ident) {
            self.module.set_resolution(expr.id, Resolution::Error);
            return err_ty;
        }
        let Some(sym_id) = self
            .symbols
            .lookup(self.state.current_scope, ident.as_str())
        else {
            self.diagnostics.push(diagnostic::undefined_symbol(
                self.file_id,
                ident.span,
                ident.as_str(),
            ));
            self.module.set_resolution(expr.id, Resolution::Error);
            return self.types.error();
        };

        self.module.set_span_symbol(ident.span, sym_id);
        self.resolve_value_symbol_ty(expr.id, sym_id, ident.span, ident.as_str(), true)
    }

    /// Resolves the value type of `sym_id`, rejecting type-only declarations used as value expressions.
    fn resolve_value_symbol_ty(
        &mut self,
        node_id: NodeId,
        sym_id: SymbolId,
        span: Span,
        name: &str,
        record_resolution: bool,
    ) -> TyId {
        let kind = self.symbols.get(sym_id).kind.clone();
        match kind {
            SymbolKind::EnumVariant { .. } => {
                if record_resolution {
                    self.module
                        .set_resolution(node_id, Resolution::EnumVariant(sym_id));
                }
                self.symbols
                    .get(sym_id)
                    .ty
                    .unwrap_or_else(|| self.types.error())
            }
            SymbolKind::Function { .. } => {
                if record_resolution {
                    self.module
                        .set_resolution(node_id, Resolution::Symbol(sym_id));
                }
                self.ensure_fn_return_resolved(sym_id, span);
                self.symbols
                    .get(sym_id)
                    .ty
                    .unwrap_or_else(|| self.types.error())
            }
            SymbolKind::Variable { .. } | SymbolKind::ExternVar { .. } => {
                if record_resolution {
                    self.module
                        .set_resolution(node_id, Resolution::Symbol(sym_id));
                }
                let ty = self.ensure_var_or_field_typed(sym_id, span);
                self.state.infer.resolve_shallow(self.types, ty)
            }
            SymbolKind::Struct { .. }
            | SymbolKind::Class { .. }
            | SymbolKind::Interface { .. }
            | SymbolKind::Enum { .. }
            | SymbolKind::TypeAlias { .. } => {
                if record_resolution {
                    self.module
                        .set_resolution(node_id, Resolution::Symbol(sym_id));
                }
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    span,
                    format!("Type `{}` cannot be used as a value expression", name),
                ));
                self.types.error()
            }
            _ => {
                if record_resolution {
                    self.module
                        .set_resolution(node_id, Resolution::Symbol(sym_id));
                }
                self.symbols
                    .get(sym_id)
                    .ty
                    .unwrap_or_else(|| self.types.error())
            }
        }
    }

    /// Type-checks a prefix unary expression.
    fn synth_unary_prefix(
        &mut self,
        expr: &'ast Expr,
        op: PrefixUnaryOp,
        target: &'ast Expr,
    ) -> TyId {
        match op {
            PrefixUnaryOp::Minus => {
                if let ExprKind::Literal(lit) = &target.kind {
                    if let LiteralKind::Integer(int_lit) = &lit.kind {
                        if let Some(neg_val) = (int_lit.value as i128).checked_neg() {
                            let lit_ty = self
                                .state
                                .infer
                                .fresh_int_literal(self.types, neg_val, expr.span, expr.id);
                            self.record_node_type(target.id, lit_ty);
                            return lit_ty;
                        }
                    }
                }
                let t = self.synth_expr(target);
                let num_t = self.state.infer.require_numeric(
                    self.types,
                    self.symbols,
                    self.diagnostics,
                    self.file_id,
                    t,
                    expr.span,
                    "unary `-`",
                );
                if let Ty::Primitive(p) = self.types.get(num_t) {
                    if p.is_unsigned_int() {
                        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                            self.file_id,
                            expr.span,
                            format!(
                                "Cannot apply unary `-` to unsigned integer type `{}`",
                                p.canonical_name()
                            ),
                        ));
                    }
                }
                num_t
            }
            PrefixUnaryOp::Plus => {
                let t = self.synth_expr(target);
                self.state.infer.require_numeric(
                    self.types,
                    self.symbols,
                    self.diagnostics,
                    self.file_id,
                    t,
                    expr.span,
                    "unary `+`",
                )
            }
            PrefixUnaryOp::Not => {
                let bool_ty = self.types.bool();
                self.check_expr(target, bool_ty);
                bool_ty
            }
            PrefixUnaryOp::BitNot => {
                let t = self.synth_expr(target);
                self.state.infer.require_integer(
                    self.types,
                    self.symbols,
                    self.diagnostics,
                    self.file_id,
                    t,
                    expr.span,
                    "bitwise `~`",
                )
            }
            PrefixUnaryOp::PreInc | PrefixUnaryOp::PreDec => {
                self.check_inc_dec_target(expr.span, target, op.as_str())
            }
            PrefixUnaryOp::AddressOf => self.check_address_of(expr, target, None),
            PrefixUnaryOp::Deref => {
                let t = self.synth_expr(target);
                let resolved = self.state.infer.resolve_shallow(self.types, t);
                if self.types.is_error(resolved) {
                    return resolved;
                }
                match self.types.get(resolved) {
                    Ty::Pointer { elem, .. } | Ty::Reference { elem, .. } => *elem,
                    _ => {
                        let found = self.types.format_ty(resolved, self.symbols);
                        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                            self.file_id,
                            expr.span,
                            format!("Cannot dereference non-pointer type `{}`", found),
                        ));
                        self.types.error()
                    }
                }
            }
            PrefixUnaryOp::Delete => self.synth_delete(expr, target),
            PrefixUnaryOp::Try
            | PrefixUnaryOp::Await
            | PrefixUnaryOp::Spawn
            | PrefixUnaryOp::Typeof => self.types.error(),
        }
    }

    /// Type-checks a postfix unary expression (`++`, `--`, `!`).
    fn synth_unary_postfix(
        &mut self,
        expr: &'ast Expr,
        op: PostfixUnaryOp,
        target: &'ast Expr,
    ) -> TyId {
        match op {
            PostfixUnaryOp::PostInc | PostfixUnaryOp::PostDec => {
                self.check_inc_dec_target(expr.span, target, op.as_str())
            }
            PostfixUnaryOp::NonNull => self.types.error(),
        }
    }

    /// Validates an increment/decrement operand for assignability, mutability, and numeric type.
    fn check_inc_dec_target(&mut self, span: Span, target: &'ast Expr, op_str: &str) -> TyId {
        let t = self.synth_expr(target);
        let mut_res = self.check_lvalue_mutable(target);
        if self.is_map_entry_expr(target) {
            match mut_res {
                Err(LvalueError::Immutable(msg)) => {
                    self.diagnostics.push(diagnostic::immutable_mutation(
                        self.file_id,
                        target.span,
                        msg,
                    ));
                }
                _ => {
                    self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                        self.file_id,
                        target.span,
                        format!(
                            "Cannot apply `{}` to a `Map` entry because reading yields `Option<V>`; unwrap the value and assign explicitly",
                            op_str
                        ),
                    ));
                }
            }
            return self.types.error();
        }
        match mut_res {
            Ok(true) => {
                self.check_target_setter_visibility(target);
            }
            Ok(false) => {
                self.diagnostics.push(diagnostic::immutable_mutation(
                    self.file_id,
                    target.span,
                    format!("Cannot apply `{}` to an immutable target", op_str),
                ));
            }
            Err(LvalueError::Immutable(msg)) => {
                self.diagnostics.push(diagnostic::immutable_mutation(
                    self.file_id,
                    target.span,
                    msg,
                ));
            }
            Err(LvalueError::NotAssignable) => {
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    target.span,
                    format!("Invalid target for `{}` operator", op_str),
                ));
            }
        }
        self.state.infer.require_numeric(
            self.types,
            self.symbols,
            self.diagnostics,
            self.file_id,
            t,
            span,
            op_str,
        )
    }

    /// Checks `&target`, enforcing strict addressable lvalue rules and element-type invariance.
    fn check_address_of(
        &mut self,
        expr: &'ast Expr,
        target: &'ast Expr,
        expected: Option<TyId>,
    ) -> TyId {
        let target_ty = self.synth_expr(target);
        let mut_res = self.check_addressable_lvalue(target);
        let is_mutable = match mut_res {
            Ok(m) => m,
            Err(LvalueError::Immutable(_)) => false,
            Err(LvalueError::NotAssignable) => {
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    target.span,
                    "Cannot take address or reference of a non-addressable expression",
                ));
                return self.record_node_type(expr.id, self.types.error());
            }
        };

        if let Some(exp_ty) = expected {
            match self.types.get(exp_ty).clone() {
                Ty::Pointer { is_const, elem } => {
                    if !is_const && !is_mutable {
                        self.diagnostics.push(diagnostic::immutable_mutation(
                            self.file_id,
                            target.span,
                            "Cannot take mutable pointer `*T` from an immutable `const` or `readonly` target",
                        ));
                    }
                    let _ = self.unify_resolved_pair(target.span, elem, target_ty);
                    return self.record_node_type(expr.id, exp_ty);
                }
                Ty::Reference { is_const, elem } => {
                    if !is_const && !is_mutable {
                        self.diagnostics.push(diagnostic::immutable_mutation(
                            self.file_id,
                            target.span,
                            "Cannot take mutable reference `&T` from an immutable `const` or `readonly` target",
                        ));
                    }
                    let _ = self.unify_resolved_pair(target.span, elem, target_ty);
                    return self.record_node_type(expr.id, exp_ty);
                }
                _ => {}
            }
        }

        let ty = self.types.intern_reference(target_ty, !is_mutable);
        self.record_node_type(expr.id, ty)
    }

    /// Type-checks a binary operator expression.
    fn synth_binary(
        &mut self,
        expr: &'ast Expr,
        op: BinaryOp,
        left: &'ast Expr,
        right: &'ast Expr,
    ) -> TyId {
        match op {
            BinaryOp::Add => {
                let l_raw = self.synth_expr(left);
                let r_raw = self.synth_expr(right);
                let l = self.state.infer.resolve_shallow(self.types, l_raw);
                let r = self.state.infer.resolve_shallow(self.types, r_raw);
                if self.types.is_error(l) || self.types.is_error(r) {
                    return self.types.error();
                }
                if l == self.types.string() || r == self.types.string() {
                    if l == self.types.string() && r == self.types.string() {
                        return self.types.string();
                    }
                    let l_str = self.types.format_ty(l, self.symbols);
                    let r_str = self.types.format_ty(r, self.symbols);
                    self.diagnostics.push(
                        diagnostic::type_mismatch(self.file_id, expr.span, &l_str, &r_str)
                            .with_note("Implicit string concatenation is prohibited; convert operands with `.toString()` or template strings."),
                    );
                    return self.types.error();
                }
                self.unify_numeric_binary(expr.span, l, r, "+")
            }
            BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem | BinaryOp::Pow => {
                let l = self.synth_expr(left);
                let r = self.synth_expr(right);
                self.unify_numeric_binary(expr.span, l, r, op.as_str())
            }
            BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor => {
                let l = self.synth_expr(left);
                let r = self.synth_expr(right);
                let l_int = self.state.infer.require_integer(
                    self.types,
                    self.symbols,
                    self.diagnostics,
                    self.file_id,
                    l,
                    left.span,
                    op.as_str(),
                );
                let r_int = self.state.infer.require_integer(
                    self.types,
                    self.symbols,
                    self.diagnostics,
                    self.file_id,
                    r,
                    right.span,
                    op.as_str(),
                );
                self.unify_resolved_pair(expr.span, l_int, r_int)
            }
            BinaryOp::Shl | BinaryOp::Shr | BinaryOp::Ushr => {
                let l = self.synth_expr(left);
                let r = self.synth_expr(right);
                let l_int = self.state.infer.require_integer(
                    self.types,
                    self.symbols,
                    self.diagnostics,
                    self.file_id,
                    l,
                    left.span,
                    op.as_str(),
                );
                let _r_int = self.state.infer.require_integer(
                    self.types,
                    self.symbols,
                    self.diagnostics,
                    self.file_id,
                    r,
                    right.span,
                    op.as_str(),
                );
                l_int
            }
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let l = self.synth_expr(left);
                let r = self.synth_expr(right);
                let l_res = self.state.infer.resolve_shallow(self.types, l);
                let r_res = self.state.infer.resolve_shallow(self.types, r);
                if !self.types.is_error(l_res) && !self.types.is_error(r_res) {
                    let l_ok =
                        matches!(
                            self.types.get(l_res),
                            Ty::Primitive(p) if p.is_numeric() || *p == PrimitiveTy::Char
                        ) || matches!(self.types.get(l_res), Ty::IntLiteral(_) | Ty::TypeVar(_));
                    let r_ok =
                        matches!(
                            self.types.get(r_res),
                            Ty::Primitive(p) if p.is_numeric() || *p == PrimitiveTy::Char
                        ) || matches!(self.types.get(r_res), Ty::IntLiteral(_) | Ty::TypeVar(_));
                    if !l_ok || !r_ok {
                        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                            self.file_id,
                            expr.span,
                            format!(
                                "Relational operator `{}` requires numeric or `char` operands",
                                op.as_str()
                            ),
                        ));
                    } else {
                        let _ = self.unify_resolved_pair(expr.span, l_res, r_res);
                    }
                }
                self.types.bool()
            }
            BinaryOp::Eq | BinaryOp::Ne => {
                self.check_equality_binary(expr.span, left, right);
                self.types.bool()
            }
            BinaryOp::LogicalAnd | BinaryOp::LogicalOr => {
                let bool_ty = self.types.bool();
                self.check_expr(left, bool_ty);
                self.check_expr(right, bool_ty);
                bool_ty
            }
            BinaryOp::NullCoalescing => self.types.error(),
        }
    }

    /// Checks equality (`==` / `!=`) operands including `null` and class hierarchy pairs.
    fn check_equality_binary(&mut self, span: Span, left: &'ast Expr, right: &'ast Expr) {
        let is_left_null = is_null_literal(left);
        let is_right_null = is_null_literal(right);

        if is_left_null && is_right_null {
            self.diagnostics
                .push(diagnostic::cannot_infer_without_context(
                    self.file_id,
                    span,
                    "Cannot compare `null` with `null` without type context",
                ));
            return;
        }
        if is_left_null {
            let r = self.synth_expr(right);
            if !self.types.is_error(r) {
                self.check_expr(left, r);
            }
            return;
        }
        if is_right_null {
            let l = self.synth_expr(left);
            if !self.types.is_error(l) {
                self.check_expr(right, l);
            }
            return;
        }

        let l_raw = self.synth_expr(left);
        let r_raw = self.synth_expr(right);
        let l = self.state.infer.resolve_shallow(self.types, l_raw);
        let r = self.state.infer.resolve_shallow(self.types, r_raw);
        if self.types.is_error(l) || self.types.is_error(r) {
            return;
        }
        if l == self.types.void() || r == self.types.void() {
            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                self.file_id,
                span,
                "Cannot compare `void` expressions with `==` or `!=`",
            ));
            return;
        }
        if subtype::is_class_hierarchy_related(self.types, self.symbols, self.prelude, l, r) {
            return;
        }
        let _ = self.unify_resolved_pair(span, l, r);
    }

    /// Requires both operands to be numeric and unifies them, returning the unified type.
    fn unify_numeric_binary(&mut self, span: Span, left: TyId, right: TyId, op_str: &str) -> TyId {
        let l = self.state.infer.require_numeric(
            self.types,
            self.symbols,
            self.diagnostics,
            self.file_id,
            left,
            span,
            op_str,
        );
        let r = self.state.infer.require_numeric(
            self.types,
            self.symbols,
            self.diagnostics,
            self.file_id,
            right,
            span,
            op_str,
        );
        self.unify_resolved_pair(span, l, r)
    }

    /// Unifies two operand types and emits `E2001` if incompatible.
    fn unify_resolved_pair(&mut self, span: Span, l: TyId, r: TyId) -> TyId {
        match self.state.infer.unify(
            self.types,
            self.symbols,
            self.diagnostics,
            self.file_id,
            self.options.pointer_width,
            l,
            r,
            span,
        ) {
            Some(ty) => ty,
            None => {
                let l_str = self.types.format_ty(l, self.symbols);
                let r_str = self.types.format_ty(r, self.symbols);
                self.diagnostics.push(diagnostic::type_mismatch(
                    self.file_id,
                    span,
                    &l_str,
                    &r_str,
                ));
                self.types.error()
            }
        }
    }

    /// Type-checks simple and compound assignment expressions, returning the LHS type.
    fn synth_assign(
        &mut self,
        expr: &'ast Expr,
        op: AssignOp,
        target: &'ast Expr,
        value: &'ast Expr,
    ) -> TyId {
        let lhs_ty = if op == AssignOp::Assign {
            self.synth_lvalue_write_type(target)
        } else {
            self.synth_expr(target)
        };
        let mut_res = self.check_lvalue_mutable(target);

        match mut_res {
            Ok(true) => {
                if op != AssignOp::Assign {
                    self.check_target_setter_visibility(target);
                }
            }
            Ok(false) => {
                self.diagnostics.push(diagnostic::immutable_mutation(
                    self.file_id,
                    target.span,
                    "Cannot assign to an immutable `const` or `readonly` target",
                ));
            }
            Err(LvalueError::Immutable(msg)) => {
                self.diagnostics.push(diagnostic::immutable_mutation(
                    self.file_id,
                    target.span,
                    msg,
                ));
            }
            Err(LvalueError::NotAssignable) => {
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    target.span,
                    "Invalid assignment target",
                ));
            }
        }

        if let Some(bin_op) = op.to_binary_op() {
            if self.is_map_entry_expr(target) {
                if matches!(mut_res, Ok(true) | Ok(false)) {
                    self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                        self.file_id,
                        target.span,
                        format!(
                            "Cannot apply `{}` to a `Map` entry because reading yields `Option<V>`; unwrap the value and assign explicitly",
                            op.as_str()
                        ),
                    ));
                }
                self.synth_expr(value);
                return self.types.error();
            }
            match bin_op {
                BinaryOp::Add => {
                    let lhs_res = self.state.infer.resolve_shallow(self.types, lhs_ty);
                    if lhs_res == self.types.string() {
                        self.check_expr(value, lhs_res);
                    } else if !self.types.is_error(lhs_res) {
                        let rhs_ty = self.synth_expr(value);
                        let res =
                            self.unify_numeric_binary(expr.span, lhs_res, rhs_ty, op.as_str());
                        if !self.types.is_error(res) {
                            self.state.infer.check_assignable(
                                self.types,
                                self.symbols,
                                self.prelude,
                                self.diagnostics,
                                self.file_id,
                                self.options.pointer_width,
                                res,
                                lhs_res,
                                expr.span,
                            );
                        }
                    } else {
                        self.synth_expr(value);
                    }
                }
                BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem | BinaryOp::Pow => {
                    let rhs_ty = self.synth_expr(value);
                    let res = self.unify_numeric_binary(expr.span, lhs_ty, rhs_ty, op.as_str());
                    if !self.types.is_error(res) {
                        self.state.infer.check_assignable(
                            self.types,
                            self.symbols,
                            self.prelude,
                            self.diagnostics,
                            self.file_id,
                            self.options.pointer_width,
                            res,
                            lhs_ty,
                            expr.span,
                        );
                    }
                }
                BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor => {
                    let l_int = self.state.infer.require_integer(
                        self.types,
                        self.symbols,
                        self.diagnostics,
                        self.file_id,
                        lhs_ty,
                        target.span,
                        op.as_str(),
                    );
                    let rhs_ty = self.synth_expr(value);
                    let r_int = self.state.infer.require_integer(
                        self.types,
                        self.symbols,
                        self.diagnostics,
                        self.file_id,
                        rhs_ty,
                        value.span,
                        op.as_str(),
                    );
                    let _ = self.unify_resolved_pair(expr.span, l_int, r_int);
                }
                BinaryOp::Shl | BinaryOp::Shr | BinaryOp::Ushr => {
                    let _ = self.state.infer.require_integer(
                        self.types,
                        self.symbols,
                        self.diagnostics,
                        self.file_id,
                        lhs_ty,
                        target.span,
                        op.as_str(),
                    );
                    let rhs_ty = self.synth_expr(value);
                    let _ = self.state.infer.require_integer(
                        self.types,
                        self.symbols,
                        self.diagnostics,
                        self.file_id,
                        rhs_ty,
                        value.span,
                        op.as_str(),
                    );
                }
                BinaryOp::LogicalAnd | BinaryOp::LogicalOr => {
                    let bool_ty = self.types.bool();
                    self.state.infer.check_assignable(
                        self.types,
                        self.symbols,
                        self.prelude,
                        self.diagnostics,
                        self.file_id,
                        self.options.pointer_width,
                        lhs_ty,
                        bool_ty,
                        target.span,
                    );
                    self.check_expr(value, bool_ty);
                }
                _ => {
                    self.synth_expr(value);
                }
            }
        } else {
            self.check_expr(value, lhs_ty);
        }

        self.state.infer.resolve_shallow(self.types, lhs_ty)
    }

    /// Synthesizes the accepted value type for a write-position lvalue (supporting write-only setters and map keys).
    fn synth_lvalue_write_type(&mut self, target: &'ast Expr) -> TyId {
        let inner = unwrap_parens(target);
        let ty = match &inner.kind {
            ExprKind::Member {
                target: recv,
                property,
                is_optional: false,
            } => match self.resolve_member_access(inner, recv, property) {
                Some(MemberAccessOutcome::Nominal(access)) => {
                    if let SymbolKind::Accessor {
                        setter: Some(setter_id),
                        ..
                    } = self.symbols.get(access.resolved.symbol).kind
                    {
                        let resolved = &access.resolved;
                        let prop_name = member_prop_name(property);
                        self.check_symbol_visibility(
                            setter_id,
                            resolved.owner,
                            prop_name,
                            property.span(),
                            access.recv_ty,
                            access.is_super_or_static,
                        );
                        self.module
                            .set_resolution(inner.id, Resolution::Member(resolved.symbol));
                        let param_ty = self.symbols.get(setter_id).ty.and_then(|sig_id| {
                            if let Ty::Function(f) = self.types.get(sig_id) {
                                f.params.first().map(|p| p.ty)
                            } else {
                                None
                            }
                        });
                        if let Some(raw_ty) = param_ty {
                            let sub_ty = subtype::substitute_owner_type_args(
                                self.types,
                                self.symbols,
                                resolved.owner,
                                &resolved.owner_type_args,
                                raw_ty,
                            );
                            self.record_node_type(inner.id, sub_ty)
                        } else {
                            let m_ty = self.finish_member_synth(inner, property, access);
                            self.record_node_type(inner.id, m_ty)
                        }
                    } else {
                        let m_ty = self.finish_member_synth(inner, property, access);
                        self.record_node_type(inner.id, m_ty)
                    }
                }
                Some(MemberAccessOutcome::AnonField { idx, ty }) => {
                    self.module
                        .set_resolution(inner.id, Resolution::AnonField(idx));
                    self.record_node_type(inner.id, ty)
                }
                Some(MemberAccessOutcome::AnonMethod { idx, ty }) => {
                    self.module
                        .set_resolution(inner.id, Resolution::AnonMethod(idx));
                    self.record_node_type(inner.id, ty)
                }
                Some(MemberAccessOutcome::MapKey { val_ty }) => {
                    self.module.set_resolution(inner.id, Resolution::MapKey);
                    self.record_node_type(inner.id, val_ty)
                }
                None => self.record_node_type(inner.id, self.types.error()),
            },
            ExprKind::Index {
                target: recv,
                index,
                is_optional: false,
            } => {
                let recv_raw = self.synth_expr(recv);
                let recv_ty = self.state.infer.resolve_shallow(self.types, recv_raw);
                let unwrapped = match self.types.get(recv_ty) {
                    Ty::Reference { elem, .. } => *elem,
                    _ => recv_ty,
                };
                if let Some((key_ty, val_ty)) = self
                    .prelude
                    .as_map(self.types, unwrapped)
                    .or_else(|| self.prelude.as_readonly_map(self.types, unwrapped))
                {
                    self.check_expr(index, key_ty);
                    self.record_node_type(inner.id, val_ty)
                } else {
                    let idx_res = self.synth_index_with_recv(inner, recv_ty, index);
                    self.record_node_type(inner.id, idx_res)
                }
            }
            _ => self.synth_expr(inner),
        };
        if inner.id != target.id {
            self.record_node_type(target.id, ty);
        }
        ty
    }

    /// Checks whether a pre-synthesized `expr` is a valid mutable assignment lvalue (`Ok(true)` if mutable).
    fn check_lvalue_mutable(&self, expr: &'ast Expr) -> Result<bool, LvalueError> {
        self.check_lvalue_access(expr, true, false)
    }

    /// Checks whether a pre-synthesized `expr` is an addressable memory location for `&expr` (`Ok(true)` if mutable).
    fn check_addressable_lvalue(&self, expr: &'ast Expr) -> Result<bool, LvalueError> {
        self.check_lvalue_access(expr, true, true)
    }

    /// Shared lvalue validator parameterized by `addressable_only` (rejecting accessors, maps, and strings when `true`).
    fn check_lvalue_access(
        &self,
        expr: &'ast Expr,
        is_root: bool,
        addressable_only: bool,
    ) -> Result<bool, LvalueError> {
        match &expr.kind {
            ExprKind::Parenthesized(inner) => {
                self.check_lvalue_access(inner, is_root, addressable_only)
            }
            ExprKind::This => {
                if is_root {
                    Err(LvalueError::NotAssignable)
                } else {
                    Ok(true)
                }
            }
            ExprKind::Ident(_) => match self.module.resolution(expr.id) {
                Some(Resolution::Symbol(sym_id)) => match &self.symbols.get(sym_id).kind {
                    SymbolKind::Variable { binding, .. } => match binding {
                        BindingKind::Const | BindingKind::Using => Ok(false),
                        BindingKind::Let | BindingKind::Param | BindingKind::RestParam => {
                            let is_const_ref = self.symbols.get(sym_id).ty.is_some_and(|ty| {
                                matches!(self.types.get(ty), Ty::Reference { is_const: true, .. })
                            });
                            Ok(!is_const_ref)
                        }
                    },
                    SymbolKind::ExternVar { is_const, .. } => Ok(!*is_const),
                    _ => Err(LvalueError::NotAssignable),
                },
                Some(Resolution::EnumVariant(_)) => Err(LvalueError::NotAssignable),
                Some(Resolution::Error) | None => Ok(true),
                _ => Err(LvalueError::NotAssignable),
            },
            ExprKind::Member {
                target: recv,
                is_optional: false,
                ..
            } => {
                // Static member target (`Type.staticField`).
                let is_static_type_ns = matches!(recv.kind, ExprKind::Ident(_))
                    && matches!(
                        self.module.resolution(recv.id),
                        Some(Resolution::Symbol(sym_id))
                            if matches!(
                                self.symbols.get(sym_id).kind,
                                SymbolKind::Struct { .. }
                                    | SymbolKind::Class { .. }
                                    | SymbolKind::Enum { .. }
                            )
                    );
                if is_static_type_ns {
                    return match self.module.resolution(expr.id) {
                        Some(Resolution::Member(member_id)) => {
                            match &self.symbols.get(member_id).kind {
                                SymbolKind::Field { is_readonly, .. } => Ok(!*is_readonly),
                                SymbolKind::Accessor { setter, .. } => {
                                    if addressable_only {
                                        Err(LvalueError::NotAssignable)
                                    } else if setter.is_some() {
                                        Ok(true)
                                    } else {
                                        Err(LvalueError::Immutable(
                                            "Cannot assign to a getter-only property without a `set` accessor",
                                        ))
                                    }
                                }
                                _ => Err(LvalueError::NotAssignable),
                            }
                        }
                        Some(Resolution::EnumVariant(_)) => Err(LvalueError::NotAssignable),
                        _ => Ok(true),
                    };
                }

                let Some(recv_ty) = self.module.node_type(recv.id) else {
                    return Ok(true);
                };
                let recv_res = self
                    .state
                    .infer
                    .resolve_shallow_readonly(self.types, recv_ty);
                if self.types.is_error(recv_res) {
                    return Ok(true);
                }
                let (ref_is_const, inner_ty) = match self.types.get(recv_res) {
                    Ty::Reference { is_const, elem } => (*is_const, *elem),
                    _ => (false, recv_res),
                };
                match self.module.resolution(expr.id) {
                    Some(Resolution::AnonField(idx)) => {
                        if let Ty::AnonymousStruct { fields, .. } = self.types.get(inner_ty) {
                            if let Some(field) = fields.get(idx) {
                                if field.is_readonly {
                                    return Err(LvalueError::Immutable(
                                        "Cannot assign to a `readonly` anonymous struct field",
                                    ));
                                }
                            }
                        }
                        if ref_is_const
                            || matches!(
                                self.types.get(recv_res),
                                Ty::Pointer { is_const: true, .. }
                            )
                        {
                            return Ok(false);
                        }
                        if matches!(self.types.get(recv_res), Ty::AnonymousStruct { .. }) {
                            return self.check_lvalue_access(recv, false, addressable_only);
                        }
                        return Ok(true);
                    }
                    Some(Resolution::AnonMethod(_)) => return Err(LvalueError::NotAssignable),
                    Some(Resolution::MapKey) => {
                        if addressable_only {
                            return Err(LvalueError::NotAssignable);
                        }
                        if self.prelude.as_readonly_map(self.types, inner_ty).is_some() {
                            return Err(LvalueError::Immutable(
                                "Cannot mutate entries of a `ReadonlyMap`",
                            ));
                        }
                        return Ok(!ref_is_const);
                    }
                    _ => {}
                }
                let member_sym = match self.module.resolution(expr.id) {
                    Some(Resolution::Member(sym_id)) => sym_id,
                    Some(Resolution::EnumVariant(_)) => return Err(LvalueError::NotAssignable),
                    _ => return Ok(true),
                };

                match &self.symbols.get(member_sym).kind {
                    SymbolKind::Field {
                        is_readonly,
                        owner: field_owner,
                        ..
                    } => {
                        let in_ctor_on_this = self.state.owner_type.is_some_and(|o| {
                            o.is_constructor
                                && o.owner_sym == *field_owner
                                && matches!(unwrap_parens(recv).kind, ExprKind::This)
                        });
                        if *is_readonly && !in_ctor_on_this {
                            return Err(LvalueError::Immutable(
                                "Cannot assign to a `readonly` field outside the constructor",
                            ));
                        }
                        if subtype::is_value_type(self.types, self.symbols, recv_res) {
                            return self.check_lvalue_access(recv, false, addressable_only);
                        }
                        if let Ty::Reference { is_const, .. } | Ty::Pointer { is_const, .. } =
                            self.types.get(recv_res)
                        {
                            if *is_const {
                                return Ok(false);
                            }
                        }
                        Ok(true)
                    }
                    SymbolKind::Accessor { setter, .. } => {
                        if addressable_only {
                            return Err(LvalueError::NotAssignable);
                        }
                        if setter.is_none() {
                            return Err(LvalueError::Immutable(
                                "Cannot assign to a getter-only property without a `set` accessor",
                            ));
                        }
                        Ok(true)
                    }
                    _ => Err(LvalueError::NotAssignable),
                }
            }
            ExprKind::Index {
                target: recv,
                is_optional: false,
                ..
            } => {
                let Some(recv_ty) = self.module.node_type(recv.id) else {
                    return Ok(true);
                };
                let recv_res = self
                    .state
                    .infer
                    .resolve_shallow_readonly(self.types, recv_ty);
                if self.types.is_error(recv_res) {
                    return Ok(true);
                }
                let (ref_is_const, inner_ty) = match self.types.get(recv_res) {
                    Ty::Reference { is_const, elem } => (*is_const, *elem),
                    _ => (false, recv_res),
                };

                if self.prelude.as_array(self.types, inner_ty).is_some()
                    || self.prelude.as_span(self.types, inner_ty).is_some()
                {
                    return Ok(!ref_is_const);
                }
                if self
                    .prelude
                    .as_readonly_array(self.types, inner_ty)
                    .is_some()
                    || self
                        .prelude
                        .as_readonly_span(self.types, inner_ty)
                        .is_some()
                {
                    return if addressable_only {
                        Ok(false)
                    } else {
                        Err(LvalueError::Immutable(
                            "Cannot mutate elements of a readonly array or span view",
                        ))
                    };
                }
                if self.prelude.as_map(self.types, inner_ty).is_some() {
                    return if addressable_only {
                        Err(LvalueError::NotAssignable)
                    } else {
                        Ok(!ref_is_const)
                    };
                }
                if self.prelude.as_readonly_map(self.types, inner_ty).is_some() {
                    return if addressable_only {
                        Err(LvalueError::NotAssignable)
                    } else {
                        Err(LvalueError::Immutable(
                            "Cannot mutate entries of a `ReadonlyMap`",
                        ))
                    };
                }

                match self.types.get(inner_ty) {
                    Ty::FixedArray { .. } | Ty::Tuple(_) => {
                        if ref_is_const {
                            Ok(false)
                        } else {
                            self.check_lvalue_access(recv, false, addressable_only)
                        }
                    }
                    Ty::Pointer { is_const, .. } => Ok(!*is_const && !ref_is_const),
                    Ty::Primitive(PrimitiveTy::String) => {
                        if addressable_only {
                            Err(LvalueError::NotAssignable)
                        } else {
                            Err(LvalueError::Immutable(
                                "Cannot mutate individual characters of an immutable `string`",
                            ))
                        }
                    }
                    _ => {
                        if addressable_only {
                            Err(LvalueError::NotAssignable)
                        } else {
                            Ok(true)
                        }
                    }
                }
            }
            ExprKind::UnaryPrefix {
                op: PrefixUnaryOp::Deref,
                target: ptr,
            } => {
                let Some(ptr_ty) = self.module.node_type(ptr.id) else {
                    return Ok(true);
                };
                let ptr_res = self
                    .state
                    .infer
                    .resolve_shallow_readonly(self.types, ptr_ty);
                match self.types.get(ptr_res) {
                    Ty::Pointer { is_const, .. } | Ty::Reference { is_const, .. } => Ok(!*is_const),
                    _ => Ok(true),
                }
            }
            _ => Err(LvalueError::NotAssignable),
        }
    }

    /// Synthesizes the result type of a ternary conditional `cond ? a : b`.
    fn synth_ternary(
        &mut self,
        expr: &'ast Expr,
        condition: &'ast Expr,
        then_expr: &'ast Expr,
        else_expr: &'ast Expr,
    ) -> TyId {
        let bool_ty = self.types.bool();
        self.check_expr(condition, bool_ty);
        let t_raw = self.synth_expr(then_expr);
        let e_raw = self.synth_expr(else_expr);
        let t = self.state.infer.resolve_shallow(self.types, t_raw);
        let e = self.state.infer.resolve_shallow(self.types, e_raw);
        if self.types.is_error(t) || self.types.is_error(e) {
            return self.types.error();
        }
        if t == self.types.never() {
            return e;
        }
        if e == self.types.never() {
            return t;
        }
        if subtype::is_assignable(self.types, self.symbols, self.prelude, e, t) {
            return t;
        }
        if subtype::is_assignable(self.types, self.symbols, self.prelude, t, e) {
            return e;
        }
        if let Some(common) =
            subtype::common_class_base(self.types, self.symbols, self.prelude, t, e)
        {
            return common;
        }
        self.unify_resolved_pair(expr.span, t, e)
    }

    /// Type-checks an explicit `expr as Type` cast against the permission matrix.
    fn synth_cast(
        &mut self,
        expr: &'ast Expr,
        inner: &'ast Expr,
        ast_ty: &'ast kyanos_ast::Type,
    ) -> TyId {
        let from_raw = self.synth_expr(inner);
        let to_ty = self.resolve_ast_type(ast_ty);
        let from_ty = self.state.infer.resolve_shallow(self.types, from_raw);

        if self.types.is_error(from_ty) || self.types.is_error(to_ty) {
            return to_ty;
        }
        if subtype::find_non_object_safe_interface(self.types, self.symbols, to_ty).is_some() {
            return to_ty;
        }

        // Handle `{integer}` source expressions without destructively unifying non-literal variables
        // onto `to_ty`, while supporting truncating direct literals and `MustBeInt` -> `float` casts.
        if self
            .state
            .infer
            .is_int_literal(self.types, from_ty)
            .is_some()
        {
            let direct_lit = direct_int_literal_value(inner);
            match self.types.get(to_ty).clone() {
                Ty::Primitive(p) if p.is_numeric() => {
                    if p.is_integer() {
                        if let Some(val) = direct_lit {
                            self.bind_direct_int_cast_source(from_ty, val, p, inner.span);
                        }
                    }
                    return to_ty;
                }
                Ty::Primitive(PrimitiveTy::Char) => {
                    if direct_lit.is_some() {
                        let u32_ty = self.types.u32();
                        let _ = self.state.infer.unify(
                            self.types,
                            self.symbols,
                            self.diagnostics,
                            self.file_id,
                            self.options.pointer_width,
                            from_ty,
                            u32_ty,
                            inner.span,
                        );
                    } else {
                        self.state.infer.require_integer(
                            self.types,
                            self.symbols,
                            self.diagnostics,
                            self.file_id,
                            from_ty,
                            inner.span,
                            "`char` cast",
                        );
                    }
                    return to_ty;
                }
                Ty::Named { symbol, .. } => {
                    if let Some(tag_prim) = subtype::numeric_enum_tag_type(self.symbols, symbol) {
                        if let Some(val) = direct_lit {
                            self.bind_direct_int_cast_source(from_ty, val, tag_prim, inner.span);
                        } else {
                            self.state.infer.require_integer(
                                self.types,
                                self.symbols,
                                self.diagnostics,
                                self.file_id,
                                from_ty,
                                inner.span,
                                "enum cast",
                            );
                        }
                        return to_ty;
                    }
                }
                Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr) => {
                    let usize_ty = self.types.usize();
                    let _ = self.state.infer.unify(
                        self.types,
                        self.symbols,
                        self.diagnostics,
                        self.file_id,
                        self.options.pointer_width,
                        from_ty,
                        usize_ty,
                        inner.span,
                    );
                    return to_ty;
                }
                _ => {}
            }
        }

        match subtype::check_cast(self.types, self.symbols, self.prelude, from_ty, to_ty) {
            CastCheck::Allowed => to_ty,
            CastCheck::ForbiddenClassToRawptr => {
                let from_str = self.types.format_ty(from_ty, self.symbols);
                self.diagnostics.push(
                    diagnostic::invalid_cast_or_operator(
                        self.file_id,
                        expr.span,
                        format!(
                            "Direct cast from ORC-managed class `{}` to `rawptr` is forbidden",
                            from_str
                        ),
                    )
                    .with_hint(
                        "Use `FFI.intoRaw(obj)` to retain ORC ownership across FFI boundaries.",
                    ),
                );
                to_ty
            }
            CastCheck::Disallowed => {
                let from_str = self.types.format_ty(from_ty, self.symbols);
                let to_str = self.types.format_ty(to_ty, self.symbols);
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    expr.span,
                    format!("Cannot cast `{}` to `{}`", from_str, to_str),
                ));
                to_ty
            }
        }
    }

    /// Binds a direct integer literal cast source to `preferred` when in range, or a fitting wider integer type for truncation.
    fn bind_direct_int_cast_source(
        &mut self,
        from_ty: TyId,
        val: i128,
        preferred: PrimitiveTy,
        span: Span,
    ) {
        let (min_v, max_v) = int_range(preferred, self.options.pointer_width);
        let src_prim = if val >= min_v && val <= max_v {
            preferred
        } else if val >= i32::MIN as i128 && val <= i32::MAX as i128 {
            PrimitiveTy::I32
        } else if val >= i64::MIN as i128 && val <= i64::MAX as i128 {
            PrimitiveTy::I64
        } else if val >= 0 && val <= u64::MAX as i128 {
            PrimitiveTy::U64
        } else {
            PrimitiveTy::I64
        };
        let src_ty = self.types.primitive(src_prim);
        let _ = self.state.infer.unify(
            self.types,
            self.symbols,
            self.diagnostics,
            self.file_id,
            self.options.pointer_width,
            from_ty,
            src_ty,
            span,
        );
    }

    /// Resolves and checks a member access `target.property` (static, enum, nominal, anonymous struct, or map key).
    fn synth_member(
        &mut self,
        expr: &'ast Expr,
        target: &'ast Expr,
        property: &MemberProperty,
    ) -> TyId {
        match self.resolve_member_access(expr, target, property) {
            Some(MemberAccessOutcome::Nominal(access)) => {
                self.finish_member_synth(expr, property, access)
            }
            Some(MemberAccessOutcome::AnonField { idx, ty }) => {
                self.module
                    .set_resolution(expr.id, Resolution::AnonField(idx));
                ty
            }
            Some(MemberAccessOutcome::AnonMethod { idx, ty }) => {
                self.module
                    .set_resolution(expr.id, Resolution::AnonMethod(idx));
                ty
            }
            Some(MemberAccessOutcome::MapKey { val_ty }) => {
                self.module.set_resolution(expr.id, Resolution::MapKey);
                self.prelude.option_ty(self.types, val_ty)
            }
            None => self.types.error(),
        }
    }

    /// Records resolution and returns the instantiated member type from a pre-resolved member lookup.
    fn finish_member_synth(
        &mut self,
        expr: &'ast Expr,
        property: &MemberProperty,
        access: MemberAccessResult,
    ) -> TyId {
        let resolved = access.resolved;
        let self_ty = access.recv_ty.map(|t| match self.types.get(t) {
            Ty::Reference { elem, .. } => *elem,
            _ => t,
        });
        let prop_name = member_prop_name(property);
        let sym_kind = self.symbols.get(resolved.symbol).kind.clone();
        match sym_kind {
            SymbolKind::EnumVariant { .. } => {
                self.module
                    .set_resolution(expr.id, Resolution::EnumVariant(resolved.symbol));
                let raw_ty = self
                    .symbols
                    .get(resolved.symbol)
                    .ty
                    .unwrap_or_else(|| self.types.error());
                subtype::substitute_owner_type_args_with_self(
                    self.types,
                    self.symbols,
                    resolved.owner,
                    &resolved.owner_type_args,
                    self_ty,
                    raw_ty,
                )
            }
            SymbolKind::Function { .. } | SymbolKind::Method { .. } => {
                self.module
                    .set_resolution(expr.id, Resolution::Member(resolved.symbol));
                self.ensure_fn_return_resolved(resolved.symbol, expr.span);
                let raw_ty = self
                    .symbols
                    .get(resolved.symbol)
                    .ty
                    .unwrap_or_else(|| self.types.error());
                subtype::substitute_owner_type_args_with_self(
                    self.types,
                    self.symbols,
                    resolved.owner,
                    &resolved.owner_type_args,
                    self_ty,
                    raw_ty,
                )
            }
            SymbolKind::Field { .. } => {
                self.module
                    .set_resolution(expr.id, Resolution::Member(resolved.symbol));
                let raw_ty = self.ensure_var_or_field_typed(resolved.symbol, expr.span);
                subtype::substitute_owner_type_args_with_self(
                    self.types,
                    self.symbols,
                    resolved.owner,
                    &resolved.owner_type_args,
                    self_ty,
                    raw_ty,
                )
            }
            SymbolKind::Accessor { getter, .. } => {
                self.module
                    .set_resolution(expr.id, Resolution::Member(resolved.symbol));
                let Some(getter_id) = getter else {
                    self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                        self.file_id,
                        property.span(),
                        format!(
                            "Property `{}` is write-only and has no `get` accessor",
                            prop_name
                        ),
                    ));
                    return self.types.error();
                };
                self.check_symbol_visibility(
                    getter_id,
                    resolved.owner,
                    prop_name,
                    property.span(),
                    access.recv_ty,
                    access.is_super_or_static,
                );
                self.ensure_fn_return_resolved(getter_id, expr.span);
                let raw_ty = self
                    .symbols
                    .get(resolved.symbol)
                    .ty
                    .unwrap_or_else(|| self.types.error());
                subtype::substitute_owner_type_args_with_self(
                    self.types,
                    self.symbols,
                    resolved.owner,
                    &resolved.owner_type_args,
                    self_ty,
                    raw_ty,
                )
            }
            _ => resolved.ty,
        }
    }

    /// Resolves a member lookup on `target.property` and emits diagnostics on unknown/mismatched/inaccessible members.
    fn resolve_member_access(
        &mut self,
        expr: &'ast Expr,
        target: &'ast Expr,
        property: &MemberProperty,
    ) -> Option<MemberAccessOutcome> {
        let prop_name = member_prop_name(property);

        // `super.member`
        if matches!(target.kind, ExprKind::Super) {
            if self.state.in_default_arg {
                self.diagnostics.push(diagnostic::invalid_self_or_super(
                    self.file_id,
                    target.span,
                    "`super` cannot be used in a default parameter expression",
                ));
                return None;
            }
            let Some(owner) = self.state.owner_type else {
                self.diagnostics.push(diagnostic::invalid_self_or_super(
                    self.file_id,
                    target.span,
                    "`super` can only be used inside a derived class",
                ));
                return None;
            };
            if owner.is_static {
                self.diagnostics.push(diagnostic::invalid_self_or_super(
                    self.file_id,
                    target.span,
                    "`super` cannot be used in a `static` method or accessor",
                ));
                return None;
            }
            let Some(base_ty) = owner.base_class else {
                self.diagnostics.push(diagnostic::invalid_self_or_super(
                    self.file_id,
                    target.span,
                    "Current type has no base class for `super` member access",
                ));
                return None;
            };
            self.record_node_type(target.id, base_ty);
            let Some(found) = subtype::lookup_instance_member(
                self.types,
                self.symbols,
                self.prelude,
                base_ty,
                prop_name,
            ) else {
                let base_str = self.types.format_ty(base_ty, self.symbols);
                self.diagnostics.push(diagnostic::undefined_member(
                    self.file_id,
                    property.span(),
                    &base_str,
                    prop_name,
                ));
                return None;
            };
            self.module.set_span_symbol(property.span(), found.symbol);
            if !matches!(
                self.symbols.get(found.symbol).kind,
                SymbolKind::Accessor { .. }
            ) {
                self.check_symbol_visibility(
                    found.symbol,
                    found.owner,
                    prop_name,
                    property.span(),
                    None,
                    true,
                );
            }
            return Some(MemberAccessOutcome::Nominal(MemberAccessResult {
                resolved: found,
                recv_ty: None,
                is_super_or_static: true,
            }));
        }

        // Static / Enum variant access `TypeName.member`.
        if let ExprKind::Ident(id) = &target.kind {
            if self.check_forbidden_default_param_ident(id).is_some() {
                return None;
            }
            if let Some(sym_id) = self.symbols.lookup(self.state.current_scope, id.as_str()) {
                let is_type_ns = matches!(
                    self.symbols.get(sym_id).kind,
                    SymbolKind::Struct { .. } | SymbolKind::Class { .. } | SymbolKind::Enum { .. }
                );
                if is_type_ns {
                    let type_ty = self
                        .symbols
                        .get(sym_id)
                        .ty
                        .unwrap_or_else(|| self.types.error());
                    self.module
                        .set_resolution(target.id, Resolution::Symbol(sym_id));
                    self.module.set_span_symbol(id.span, sym_id);
                    self.record_node_type(target.id, type_ty);

                    let Some(found) = subtype::lookup_static_member(
                        self.types,
                        self.symbols,
                        sym_id,
                        &[],
                        prop_name,
                    ) else {
                        self.diagnostics.push(diagnostic::undefined_member(
                            self.file_id,
                            property.span(),
                            id.as_str(),
                            prop_name,
                        ));
                        return None;
                    };
                    if !found.is_static {
                        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                            self.file_id,
                            expr.span,
                            format!(
                                "Cannot access instance member `{}` directly on type `{}`",
                                prop_name,
                                id.as_str()
                            ),
                        ));
                        return None;
                    }
                    self.module.set_span_symbol(property.span(), found.symbol);
                    if !matches!(
                        self.symbols.get(found.symbol).kind,
                        SymbolKind::Accessor { .. }
                    ) {
                        self.check_symbol_visibility(
                            found.symbol,
                            found.owner,
                            prop_name,
                            property.span(),
                            None,
                            true,
                        );
                    }
                    return Some(MemberAccessOutcome::Nominal(MemberAccessResult {
                        resolved: found,
                        recv_ty: None,
                        is_super_or_static: true,
                    }));
                }
            }
        }

        // Instance member access `expr.member` (including anonymous structs and `Map<string, V>` dot keys).
        let recv_raw = self.synth_expr(target);
        let recv_ty = self.state.infer.resolve_shallow(self.types, recv_raw);
        if self.types.is_error(recv_ty) {
            return None;
        }
        let unwrapped = match self.types.get(recv_ty) {
            Ty::Reference { elem, .. } => *elem,
            _ => recv_ty,
        };

        if matches!(property, MemberProperty::Ident(_)) {
            if let Ty::AnonymousStruct { fields, methods } = self.types.get(unwrapped).clone() {
                if let Some((idx, field)) =
                    fields.iter().enumerate().find(|(_, f)| f.name == prop_name)
                {
                    return Some(MemberAccessOutcome::AnonField { idx, ty: field.ty });
                }
                if let Some((idx, method)) = methods
                    .iter()
                    .enumerate()
                    .find(|(_, m)| m.name == prop_name)
                {
                    return Some(MemberAccessOutcome::AnonMethod {
                        idx,
                        ty: method.sig,
                    });
                }
            }
        }

        let Some(found) = subtype::lookup_instance_member(
            self.types,
            self.symbols,
            self.prelude,
            recv_ty,
            prop_name,
        ) else {
            if matches!(property, MemberProperty::Ident(_)) {
                if let Some((key_ty, val_ty)) = self
                    .prelude
                    .as_map(self.types, unwrapped)
                    .or_else(|| self.prelude.as_readonly_map(self.types, unwrapped))
                {
                    let resolved_key = self.state.infer.resolve_shallow(self.types, key_ty);
                    if resolved_key == self.types.string() {
                        return Some(MemberAccessOutcome::MapKey { val_ty });
                    }
                    let ty_str = self.types.format_ty(recv_ty, self.symbols);
                    self.diagnostics.push(
                        diagnostic::undefined_member(
                            self.file_id,
                            property.span(),
                            &ty_str,
                            prop_name,
                        )
                        .with_note("Dot notation is only supported on `Map<string, V>` and `ReadonlyMap<string, V>`; use bracket indexing `map[key]` instead."),
                    );
                    return None;
                }
            }
            let ty_str = self.types.format_ty(recv_ty, self.symbols);
            self.diagnostics.push(diagnostic::undefined_member(
                self.file_id,
                property.span(),
                &ty_str,
                prop_name,
            ));
            return None;
        };
        if found.is_static {
            let ty_str = self.types.format_ty(recv_ty, self.symbols);
            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                self.file_id,
                property.span(),
                format!(
                    "Cannot access static member `{}` on an instance of `{}`",
                    prop_name, ty_str
                ),
            ));
            return None;
        }
        self.module.set_span_symbol(property.span(), found.symbol);
        if !matches!(
            self.symbols.get(found.symbol).kind,
            SymbolKind::Accessor { .. }
        ) {
            self.check_symbol_visibility(
                found.symbol,
                found.owner,
                prop_name,
                property.span(),
                Some(recv_ty),
                false,
            );
        }
        Some(MemberAccessOutcome::Nominal(MemberAccessResult {
            resolved: found,
            recv_ty: Some(recv_ty),
            is_super_or_static: false,
        }))
    }

    /// Checks whether `member_sym` is accessible from the current context and emits `E1005` on violation.
    #[allow(clippy::too_many_arguments)]
    fn check_symbol_visibility(
        &mut self,
        member_sym: SymbolId,
        member_owner: SymbolId,
        member_name: &str,
        err_span: Span,
        recv_ty: Option<TyId>,
        is_super_or_static: bool,
    ) -> bool {
        let m_sym = self.symbols.get(member_sym);
        let vis = m_sym.visibility;
        let decl_file_id = m_sym.file_id;
        let decl_span = m_sym.span;
        let caller_owner = self.caller_owner_sym();
        if subtype::is_member_accessible(
            self.types,
            self.symbols,
            self.prelude,
            vis,
            member_owner,
            caller_owner,
            recv_ty,
            is_super_or_static,
        ) {
            return true;
        }
        let owner_name = self.symbols.get(member_owner).name.clone();
        self.diagnostics.push(diagnostic::inaccessible_member(
            self.file_id,
            err_span,
            &owner_name,
            member_name,
            subtype::visibility_label(vis),
            decl_file_id,
            decl_span,
        ));
        false
    }

    /// Checks setter visibility for compound assignment or increment/decrement on an accessor target.
    fn check_target_setter_visibility(&mut self, target: &'ast Expr) {
        let ExprKind::Member {
            target: recv,
            property,
            is_optional: false,
        } = &unwrap_parens(target).kind
        else {
            return;
        };
        let Some(Resolution::Member(member_id)) = self.module.resolution(unwrap_parens(target).id)
        else {
            return;
        };
        let SymbolKind::Accessor {
            owner,
            setter: Some(setter_id),
            ..
        } = self.symbols.get(member_id).kind
        else {
            return;
        };
        let is_super_or_static = matches!(recv.kind, ExprKind::Super)
            || (matches!(recv.kind, ExprKind::Ident(_))
                && matches!(
                    self.module.resolution(recv.id),
                    Some(Resolution::Symbol(sym_id))
                        if matches!(
                            self.symbols.get(sym_id).kind,
                            SymbolKind::Struct { .. }
                                | SymbolKind::Class { .. }
                                | SymbolKind::Enum { .. }
                        )
                ));
        let recv_ty = if is_super_or_static {
            None
        } else {
            self.module
                .node_type(recv.id)
                .map(|t| self.state.infer.resolve_shallow(self.types, t))
        };
        self.check_symbol_visibility(
            setter_id,
            owner,
            member_prop_name(property),
            property.span(),
            recv_ty,
            is_super_or_static,
        );
    }

    /// Type-checks an index expression `target[index]`, applying `MustBeInt` to integer indices.
    fn synth_index(&mut self, expr: &'ast Expr, target: &'ast Expr, index: &'ast Expr) -> TyId {
        let recv_raw = self.synth_expr(target);
        let recv_ty = self.state.infer.resolve_shallow(self.types, recv_raw);
        self.synth_index_with_recv(expr, recv_ty, index)
    }

    /// Type-checks an index expression given a pre-synthesized receiver type `recv_ty`.
    fn synth_index_with_recv(
        &mut self,
        expr: &'ast Expr,
        recv_ty: TyId,
        index: &'ast Expr,
    ) -> TyId {
        if self.types.is_error(recv_ty) {
            self.synth_expr(index);
            return self.types.error();
        }

        let unwrapped = match self.types.get(recv_ty) {
            Ty::Reference { elem, .. } => *elem,
            _ => recv_ty,
        };

        if let Some(elem_ty) = self
            .prelude
            .as_array(self.types, unwrapped)
            .or_else(|| self.prelude.as_readonly_array(self.types, unwrapped))
            .or_else(|| self.prelude.as_span(self.types, unwrapped))
            .or_else(|| self.prelude.as_readonly_span(self.types, unwrapped))
        {
            let idx_ty = self.synth_expr(index);
            self.state.infer.require_integer(
                self.types,
                self.symbols,
                self.diagnostics,
                self.file_id,
                idx_ty,
                index.span,
                "array index",
            );
            return elem_ty;
        }

        if let Some((key_ty, val_ty)) = self
            .prelude
            .as_map(self.types, unwrapped)
            .or_else(|| self.prelude.as_readonly_map(self.types, unwrapped))
        {
            self.check_expr(index, key_ty);
            return self.prelude.option_ty(self.types, val_ty);
        }

        match self.types.get(unwrapped).clone() {
            Ty::FixedArray { elem, .. } => {
                let idx_ty = self.synth_expr(index);
                self.state.infer.require_integer(
                    self.types,
                    self.symbols,
                    self.diagnostics,
                    self.file_id,
                    idx_ty,
                    index.span,
                    "array index",
                );
                elem
            }
            Ty::Tuple(elems) => {
                let idx_ty = self.synth_expr(index);
                self.state.infer.require_integer(
                    self.types,
                    self.symbols,
                    self.diagnostics,
                    self.file_id,
                    idx_ty,
                    index.span,
                    "tuple index",
                );
                match self.eval_const_int_local(index) {
                    Ok(idx_val) => {
                        if idx_val < 0 || (idx_val as usize) >= elems.len() {
                            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                                self.file_id,
                                index.span,
                                format!(
                                    "Tuple index {} is out of bounds for tuple of length {}",
                                    idx_val,
                                    elems.len()
                                ),
                            ));
                            self.types.error()
                        } else {
                            elems[idx_val as usize]
                        }
                    }
                    Err(
                        ConstEvalError::DivByZero
                        | ConstEvalError::Overflow
                        | ConstEvalError::Cycle,
                    ) => {
                        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                            self.file_id,
                            index.span,
                            "Invalid compile-time constant expression for tuple index",
                        ));
                        self.types.error()
                    }
                    Err(ConstEvalError::NonConstant) => {
                        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                            self.file_id,
                            index.span,
                            "Tuple index must be a compile-time constant non-negative integer",
                        ));
                        self.types.error()
                    }
                }
            }
            Ty::Primitive(PrimitiveTy::String) => {
                let idx_ty = self.synth_expr(index);
                self.state.infer.require_integer(
                    self.types,
                    self.symbols,
                    self.diagnostics,
                    self.file_id,
                    idx_ty,
                    index.span,
                    "string index",
                );
                self.types.char()
            }
            Ty::Pointer { elem, .. } => {
                let idx_ty = self.synth_expr(index);
                self.state.infer.require_integer(
                    self.types,
                    self.symbols,
                    self.diagnostics,
                    self.file_id,
                    idx_ty,
                    index.span,
                    "pointer index",
                );
                elem
            }
            _ => {
                self.synth_expr(index);
                let found = self.types.format_ty(unwrapped, self.symbols);
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    expr.span,
                    format!("Type `{}` cannot be indexed", found),
                ));
                self.types.error()
            }
        }
    }

    /// Type-checks a call expression (`super(...)`, enum variant constructor, or function/method call).
    fn synth_call(
        &mut self,
        expr: &'ast Expr,
        callee: &'ast Expr,
        type_arguments: Option<&'ast kyanos_ast::TypeArguments>,
        args: &'ast [Argument],
    ) -> TyId {
        // 1. `super(...)` constructor chaining call.
        if matches!(callee.kind, ExprKind::Super) {
            return self.check_super_ctor_call(expr, callee, args);
        }

        // 2. Enum variant payload construction `Enum.Variant(args...)`.
        if let ExprKind::Member {
            target,
            property,
            is_optional: false,
        } = &callee.kind
        {
            if let ExprKind::Ident(enum_id_ast) = &target.kind {
                if let Some(enum_sym) = self
                    .symbols
                    .lookup(self.state.current_scope, enum_id_ast.as_str())
                {
                    if matches!(self.symbols.get(enum_sym).kind, SymbolKind::Enum { .. }) {
                        let v_name = member_prop_name(property);
                        if let Some(v_sym) = self.symbols.lookup_member(enum_sym, v_name) {
                            if let SymbolKind::EnumVariant { payload_types, .. } =
                                self.symbols.get(v_sym).kind.clone()
                            {
                                self.module
                                    .set_resolution(callee.id, Resolution::EnumVariant(v_sym));
                                self.module.set_span_symbol(property.span(), v_sym);
                                let enum_ty = self
                                    .symbols
                                    .get(enum_sym)
                                    .ty
                                    .unwrap_or_else(|| self.types.error());
                                self.record_node_type(target.id, enum_ty);
                                self.record_node_type(callee.id, enum_ty);
                                if args.len() != payload_types.len() {
                                    self.diagnostics.push(diagnostic::argument_count_mismatch(
                                        self.file_id,
                                        expr.span,
                                        format!(
                                            "Variant `{}.{}` expects {} argument(s), got {}",
                                            enum_id_ast.as_str(),
                                            v_name,
                                            payload_types.len(),
                                            args.len()
                                        ),
                                    ));
                                }
                                for (arg, &(_, p_ty)) in args.iter().zip(payload_types.iter()) {
                                    self.check_expr(&arg.expr, p_ty);
                                }
                                return enum_ty;
                            }
                        }
                    }
                }
            }
        }

        let callee_raw = self.synth_expr(callee);
        let callee_ty = self.state.infer.resolve_shallow(self.types, callee_raw);
        if self.types.is_error(callee_ty) {
            for arg in args {
                self.synth_expr(&arg.expr);
            }
            return self.types.error();
        }

        let Ty::Function(mut fn_ty) = self.types.get(callee_ty).clone() else {
            for arg in args {
                self.synth_expr(&arg.expr);
            }
            let found = self.types.format_ty(callee_ty, self.symbols);
            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                self.file_id,
                callee.span,
                format!("Expression of type `{}` is not callable", found),
            ));
            return self.types.error();
        };

        // Substitute explicit `<T, ...>` type arguments if provided on a generic callee.
        if let Some(ta) = type_arguments {
            let resolved_targs: Vec<TyId> =
                ta.args.iter().map(|t| self.resolve_ast_type(t)).collect();
            self.module
                .set_generic_instantiation(expr.id, resolved_targs.clone());
            if let Some(Resolution::Symbol(sym_id) | Resolution::Member(sym_id)) =
                self.module.resolution(callee.id)
            {
                let tps = match &self.symbols.get(sym_id).kind {
                    SymbolKind::Function { type_params, .. }
                    | SymbolKind::Method { type_params, .. } => type_params.clone(),
                    _ => Vec::new(),
                };
                if !tps.is_empty() && tps.len() == resolved_targs.len() {
                    let mut subst = std::collections::HashMap::with_capacity(tps.len());
                    for (&tp, &arg_ty) in tps.iter().zip(resolved_targs.iter()) {
                        subst.insert(tp, arg_ty);
                    }
                    let sub_fn = substitute_type(self.types, callee_ty, &subst);
                    if let Ty::Function(f) = self.types.get(sub_fn) {
                        fn_ty = f.clone();
                    }
                }
            }
        }

        // Enforce mutability when calling `.asSpan()` on a fixed-size array value receiver.
        if let ExprKind::Member {
            target,
            is_optional: false,
            ..
        } = &callee.kind
        {
            if self.module.resolution(callee.id)
                == Some(Resolution::Member(self.prelude.array_as_span))
            {
                if let Some(recv_ty) = self.module.node_type(target.id) {
                    let recv_res = self.state.infer.resolve_shallow(self.types, recv_ty);
                    let inner_ty = match self.types.get(recv_res) {
                        Ty::Reference { elem, .. } => *elem,
                        _ => recv_res,
                    };
                    if matches!(self.types.get(inner_ty), Ty::FixedArray { .. }) {
                        match self.check_lvalue_mutable(target) {
                            Ok(true) => {}
                            Ok(false) | Err(LvalueError::Immutable(_)) => {
                                self.diagnostics.push(diagnostic::immutable_mutation(
                                    self.file_id,
                                    target.span,
                                    "Cannot call `.asSpan()` on an immutable `const` fixed-size array; use `.asReadonlySpan()` instead",
                                ));
                            }
                            Err(LvalueError::NotAssignable) => {
                                self.diagnostics.push(diagnostic::immutable_mutation(
                                    self.file_id,
                                    target.span,
                                    "Cannot call `.asSpan()` on a temporary fixed-size array value; bind it to a `let` variable or use `.asReadonlySpan()`",
                                ));
                            }
                        }
                    }
                }
            }
        }

        self.check_call_args(expr.span, &fn_ty, args);
        fn_ty.ret
    }

    /// Type-checks `super(...)` inside a derived class constructor.
    fn check_super_ctor_call(
        &mut self,
        expr: &'ast Expr,
        callee: &'ast Expr,
        args: &'ast [Argument],
    ) -> TyId {
        if self.state.in_default_arg {
            self.diagnostics.push(diagnostic::invalid_self_or_super(
                self.file_id,
                expr.span,
                "`super(...)` cannot be used in a default parameter expression",
            ));
            for arg in args {
                self.synth_expr(&arg.expr);
            }
            return self.types.error();
        }
        let Some(owner) = self.state.owner_type else {
            self.diagnostics.push(diagnostic::invalid_self_or_super(
                self.file_id,
                expr.span,
                "`super(...)` can only be called inside a derived class constructor",
            ));
            for arg in args {
                self.synth_expr(&arg.expr);
            }
            return self.types.error();
        };
        if !owner.is_constructor || owner.is_struct {
            self.diagnostics.push(diagnostic::invalid_self_or_super(
                self.file_id,
                expr.span,
                "`super(...)` can only be called inside a class constructor",
            ));
            for arg in args {
                self.synth_expr(&arg.expr);
            }
            return self.types.error();
        }
        let Some(base_ty) = owner.base_class else {
            self.diagnostics.push(diagnostic::invalid_self_or_super(
                self.file_id,
                expr.span,
                "Current class has no base class",
            ));
            return self.types.void();
        };

        self.record_node_type(callee.id, base_ty);
        if let Some((ctor_id, _ctor_owner, ctor_fn_ty)) = self.find_inherited_constructor(base_ty) {
            self.module
                .set_resolution(callee.id, Resolution::Member(ctor_id));
            self.check_call_args(expr.span, &ctor_fn_ty, args);
        } else if !args.is_empty() {
            self.diagnostics.push(diagnostic::argument_count_mismatch(
                self.file_id,
                expr.span,
                format!("Base constructor expects 0 arguments, got {}", args.len()),
            ));
            for arg in args {
                self.synth_expr(&arg.expr);
            }
        }
        self.types.void()
    }

    /// Checks a `new ClassName(...)` or `new StructName(...)` instantiation expression.
    fn synth_new(
        &mut self,
        expr: &'ast Expr,
        callee: &'ast Expr,
        type_arguments: Option<&'ast kyanos_ast::TypeArguments>,
        args: Option<&'ast [Argument]>,
    ) -> TyId {
        let args = args.unwrap_or(&[]);
        let ExprKind::Ident(ident) = &callee.kind else {
            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                self.file_id,
                callee.span,
                "`new` target must be a `class` or `struct` name",
            ));
            for arg in args {
                self.synth_expr(&arg.expr);
            }
            return self.types.error();
        };

        let Some(sym_id) = self
            .symbols
            .lookup(self.state.current_scope, ident.as_str())
        else {
            self.diagnostics.push(diagnostic::undefined_type(
                self.file_id,
                ident.span,
                ident.as_str(),
            ));
            for arg in args {
                self.synth_expr(&arg.expr);
            }
            return self.types.error();
        };
        self.module.set_span_symbol(ident.span, sym_id);
        self.module
            .set_resolution(callee.id, Resolution::Symbol(sym_id));

        let (type_params, is_class, is_struct, own_ctor) = match &self.symbols.get(sym_id).kind {
            SymbolKind::Class {
                type_params,
                constructor,
                ..
            } => (type_params.clone(), true, false, *constructor),
            SymbolKind::Struct {
                type_params,
                constructor,
                ..
            } => (type_params.clone(), false, true, *constructor),
            _ => {
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    callee.span,
                    format!("`{}` is not a `class` or `struct`", ident.as_str()),
                ));
                for arg in args {
                    self.synth_expr(&arg.expr);
                }
                return self.types.error();
            }
        };

        let resolved_args = resolve_type_args_in_scope(
            self.types,
            self.symbols,
            self.prelude,
            self.module,
            self.diagnostics,
            self.const_exprs,
            self.options,
            self.file_id,
            self.root_scope,
            ident.as_str(),
            &type_params,
            type_arguments.map(|ta| ta.args.as_slice()),
            type_arguments.map_or(expr.span, |ta| ta.span),
            self.state.current_scope,
            self.state.owner_ctx,
        );
        if !resolved_args.is_empty() {
            self.module
                .set_generic_instantiation(expr.id, resolved_args.clone());
        }

        let instance_ty = self.types.intern_named(sym_id, resolved_args);
        self.record_node_type(callee.id, instance_ty);

        if is_struct {
            if let Some(ctor_id) = own_ctor {
                self.check_symbol_visibility(ctor_id, sym_id, "constructor", expr.span, None, true);
                let raw_sig = self
                    .symbols
                    .get(ctor_id)
                    .ty
                    .unwrap_or_else(|| self.types.error());
                let ctor_ty = match self.types.get(instance_ty).clone() {
                    Ty::Named { type_args, .. } => subtype::substitute_owner_type_args(
                        self.types,
                        self.symbols,
                        sym_id,
                        &type_args,
                        raw_sig,
                    ),
                    _ => raw_sig,
                };
                self.module
                    .set_resolution(expr.id, Resolution::Member(ctor_id));
                if let Ty::Function(fn_ty) = self.types.get(ctor_ty).clone() {
                    self.check_call_args(expr.span, &fn_ty, args);
                }
                return instance_ty;
            }
            self.diagnostics.push(
                diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    expr.span,
                    format!(
                        "Struct `{}` does not define a `constructor`; use struct literal syntax `{} {{ ... }}` instead",
                        ident.as_str(),
                        ident.as_str()
                    ),
                ),
            );
            for arg in args {
                self.synth_expr(&arg.expr);
            }
            return instance_ty;
        }

        if is_class {
            if let Some((ctor_id, ctor_owner, ctor_fn_ty)) =
                self.find_inherited_constructor(instance_ty)
            {
                self.check_symbol_visibility(
                    ctor_id,
                    ctor_owner,
                    "constructor",
                    expr.span,
                    None,
                    true,
                );
                self.module
                    .set_resolution(expr.id, Resolution::Member(ctor_id));
                self.check_call_args(expr.span, &ctor_fn_ty, args);
            } else {
                self.module
                    .set_resolution(expr.id, Resolution::Symbol(sym_id));
                if !args.is_empty() {
                    self.diagnostics.push(diagnostic::argument_count_mismatch(
                        self.file_id,
                        expr.span,
                        format!(
                            "`new {}()` expects 0 arguments, got {}",
                            ident.as_str(),
                            args.len()
                        ),
                    ));
                    for arg in args {
                        self.synth_expr(&arg.expr);
                    }
                }
            }
        }

        instance_ty
    }

    /// Walks a class inheritance chain to find the nearest explicit constructor, returning `(ctor_id, owner_sym, fn_ty)`.
    fn find_inherited_constructor(
        &mut self,
        class_ty: TyId,
    ) -> Option<(SymbolId, SymbolId, FunctionTy)> {
        let mut visited = HashSet::new();
        let mut current = class_ty;

        while let Ty::Named { symbol, type_args } = self.types.get(current).clone() {
            if !visited.insert(symbol) {
                break;
            }
            let (ctor_opt, base_opt) = match &self.symbols.get(symbol).kind {
                SymbolKind::Class {
                    constructor,
                    base_class,
                    ..
                } => (*constructor, *base_class),
                _ => break,
            };
            if let Some(ctor_id) = ctor_opt {
                let raw_sig = self
                    .symbols
                    .get(ctor_id)
                    .ty
                    .unwrap_or_else(|| self.types.error());
                let sub_sig = subtype::substitute_owner_type_args(
                    self.types,
                    self.symbols,
                    symbol,
                    &type_args,
                    raw_sig,
                );
                if let Ty::Function(fn_ty) = self.types.get(sub_sig).clone() {
                    return Some((ctor_id, symbol, fn_ty));
                }
                return None;
            }
            let Some(base_ty) = base_opt else {
                break;
            };
            current = subtype::substitute_owner_type_args(
                self.types,
                self.symbols,
                symbol,
                &type_args,
                base_ty,
            );
        }

        None
    }

    /// Validates argument count and checks each argument against `fn_ty.params`.
    fn check_call_args(&mut self, call_span: Span, fn_ty: &FunctionTy, args: &'ast [Argument]) {
        let has_rest = fn_ty.params.last().is_some_and(|p| p.is_rest);
        let fixed_params = if has_rest {
            &fn_ty.params[..fn_ty.params.len() - 1]
        } else {
            fn_ty.params.as_slice()
        };

        let min_args = fixed_params.iter().filter(|p| !p.is_optional).count();
        let max_args = if has_rest || fn_ty.is_variadic {
            None
        } else {
            Some(fixed_params.len())
        };

        if args.len() < min_args {
            self.diagnostics.push(diagnostic::argument_count_mismatch(
                self.file_id,
                call_span,
                format!(
                    "Expected at least {} argument(s), got {}",
                    min_args,
                    args.len()
                ),
            ));
        } else if let Some(max) = max_args {
            if args.len() > max {
                self.diagnostics.push(diagnostic::argument_count_mismatch(
                    self.file_id,
                    call_span,
                    format!("Expected at most {} argument(s), got {}", max, args.len()),
                ));
            }
        }

        let mut arg_idx = 0;
        for param in fixed_params {
            if arg_idx >= args.len() {
                break;
            }
            let arg = &args[arg_idx];
            if arg.is_spread {
                let arr_ty = self.prelude.array_ty(self.types, param.ty);
                self.check_expr(&arg.expr, arr_ty);
            } else if param.is_question_optional {
                if let Some(inner_ty) = self.prelude.as_option(self.types, param.ty) {
                    self.check_question_optional_arg(&arg.expr, param.ty, inner_ty);
                } else {
                    self.check_expr(&arg.expr, param.ty);
                }
            } else {
                self.check_expr(&arg.expr, param.ty);
            }
            arg_idx += 1;
        }

        if has_rest {
            let rest_param = fn_ty.params.last().expect("has_rest implies non-empty");
            let elem_ty = self
                .prelude
                .as_array(self.types, rest_param.ty)
                .unwrap_or(rest_param.ty);
            for arg in &args[arg_idx..] {
                if arg.is_spread {
                    self.check_expr(&arg.expr, rest_param.ty);
                } else {
                    self.check_expr(&arg.expr, elem_ty);
                }
            }
        } else {
            for arg in &args[arg_idx..] {
                self.synth_expr(&arg.expr);
            }
        }
    }

    /// Type-checks a `Struct { field: val, ...spread }` literal instantiation.
    fn synth_struct_instantiation(
        &mut self,
        expr: &'ast Expr,
        si: &'ast StructInstantiationExpr,
    ) -> TyId {
        if si.struct_name.parts.len() > 1 {
            self.diagnostics.push(diagnostic::undefined_type(
                self.file_id,
                si.struct_name.span,
                &si.struct_name.to_string(),
            ));
            return self.types.error();
        }
        let ident = &si.struct_name.parts[0];
        let Some(struct_sym) = self
            .symbols
            .lookup(self.state.current_scope, ident.as_str())
        else {
            self.diagnostics.push(diagnostic::undefined_type(
                self.file_id,
                ident.span,
                ident.as_str(),
            ));
            return self.types.error();
        };

        let SymbolKind::Struct {
            type_params,
            member_scope,
            ..
        } = self.symbols.get(struct_sym).kind.clone()
        else {
            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                self.file_id,
                si.struct_name.span,
                format!("`{}` is not a `struct` type", ident.as_str()),
            ));
            return self.types.error();
        };

        self.module
            .set_resolution(expr.id, Resolution::Symbol(struct_sym));
        self.module.set_span_symbol(ident.span, struct_sym);

        let resolved_args = resolve_type_args_in_scope(
            self.types,
            self.symbols,
            self.prelude,
            self.module,
            self.diagnostics,
            self.const_exprs,
            self.options,
            self.file_id,
            self.root_scope,
            ident.as_str(),
            &type_params,
            si.type_arguments.as_ref().map(|ta| ta.args.as_slice()),
            si.type_arguments
                .as_ref()
                .map_or(si.struct_name.span, |ta| ta.span),
            self.state.current_scope,
            self.state.owner_ctx,
        );
        if !resolved_args.is_empty() {
            self.module
                .set_generic_instantiation(expr.id, resolved_args.clone());
        }

        let struct_ty = self.types.intern_named(struct_sym, resolved_args.clone());
        let mut provided: HashSet<String> = HashSet::new();
        let mut seen_spans: std::collections::HashMap<String, Span> =
            std::collections::HashMap::new();
        let mut has_spread = false;

        // Validate each initializer entry in `Struct { ... }`:
        // - Spread (`...base`): marks `has_spread` and checks the source matches `struct_ty`.
        // - Field (`name: val` or shorthand `name`): rejects duplicates/unknown/static fields,
        //   resolves the instantiated field type, and checks the value or matching local binding.
        for init in &si.fields {
            match init {
                StructFieldInit::Spread { expr: sp_expr, .. } => {
                    has_spread = true;
                    self.check_expr(sp_expr, struct_ty);
                }
                StructFieldInit::Field { name, value, span } => {
                    let f_name = name.as_str();
                    if let Some(&prev_span) = seen_spans.get(f_name) {
                        self.diagnostics.push(diagnostic::duplicate_member(
                            self.file_id,
                            name.span,
                            ident.as_str(),
                            f_name,
                            self.file_id,
                            prev_span,
                        ));
                        continue;
                    }
                    seen_spans.insert(f_name.to_string(), name.span);
                    provided.insert(f_name.to_string());

                    let Some(field_sym) = self.symbols.lookup_local(member_scope, f_name) else {
                        self.diagnostics.push(diagnostic::undefined_member(
                            self.file_id,
                            name.span,
                            ident.as_str(),
                            f_name,
                        ));
                        if let Some(v) = value {
                            self.synth_expr(v);
                        }
                        continue;
                    };

                    match self.symbols.get(field_sym).kind {
                        SymbolKind::Field {
                            is_static: false, ..
                        } => {}
                        _ => {
                            self.diagnostics.push(diagnostic::undefined_member(
                                self.file_id,
                                name.span,
                                ident.as_str(),
                                f_name,
                            ));
                            if let Some(v) = value {
                                self.synth_expr(v);
                            }
                            continue;
                        }
                    }

                    self.check_symbol_visibility(
                        field_sym, struct_sym, f_name, name.span, None, true,
                    );

                    let raw_field_ty = self.ensure_var_or_field_typed(field_sym, *span);
                    let field_ty = subtype::substitute_owner_type_args(
                        self.types,
                        self.symbols,
                        struct_sym,
                        &resolved_args,
                        raw_field_ty,
                    );

                    match value {
                        Some(val_expr) => {
                            self.check_expr(val_expr, field_ty);
                        }
                        None => {
                            if self.check_forbidden_default_param_ident(name).is_some() {
                                // `E3001` already emitted for self/forward parameter reference.
                            } else if let Some(local_sym) =
                                self.symbols.lookup(self.state.current_scope, f_name)
                            {
                                self.module.set_span_symbol(name.span, local_sym);
                                let local_kind = self.symbols.get(local_sym).kind.clone();
                                match local_kind {
                                    SymbolKind::Struct { .. }
                                    | SymbolKind::Class { .. }
                                    | SymbolKind::Interface { .. }
                                    | SymbolKind::Enum { .. }
                                    | SymbolKind::TypeAlias { .. } => {
                                        self.diagnostics.push(
                                            diagnostic::invalid_cast_or_operator(
                                                self.file_id,
                                                name.span,
                                                format!(
                                                "Type `{}` cannot be used as a value expression",
                                                f_name
                                            ),
                                            ),
                                        );
                                    }
                                    SymbolKind::Function { .. } => {
                                        self.ensure_fn_return_resolved(local_sym, name.span);
                                        let local_ty = self
                                            .symbols
                                            .get(local_sym)
                                            .ty
                                            .unwrap_or_else(|| self.types.error());
                                        self.state.infer.check_assignable(
                                            self.types,
                                            self.symbols,
                                            self.prelude,
                                            self.diagnostics,
                                            self.file_id,
                                            self.options.pointer_width,
                                            local_ty,
                                            field_ty,
                                            name.span,
                                        );
                                    }
                                    _ => {
                                        let local_ty =
                                            self.ensure_var_or_field_typed(local_sym, name.span);
                                        self.state.infer.check_assignable(
                                            self.types,
                                            self.symbols,
                                            self.prelude,
                                            self.diagnostics,
                                            self.file_id,
                                            self.options.pointer_width,
                                            local_ty,
                                            field_ty,
                                            name.span,
                                        );
                                    }
                                }
                            } else {
                                self.diagnostics.push(diagnostic::undefined_symbol(
                                    self.file_id,
                                    name.span,
                                    f_name,
                                ));
                            }
                        }
                    }
                }
            }
        }

        if !has_spread {
            let defaults = self.struct_default_fields.get(&struct_sym);
            let mut missing = Vec::new();
            for (m_name, &m_sym) in self.symbols.scope(member_scope).bindings() {
                if matches!(
                    self.symbols.get(m_sym).kind,
                    SymbolKind::Field {
                        is_static: false,
                        ..
                    }
                ) {
                    let has_default = defaults.is_some_and(|set| set.contains(m_name));
                    if !has_default && !provided.contains(m_name) {
                        missing.push(m_name.clone());
                    }
                }
            }
            missing.sort();
            for m_name in missing {
                self.diagnostics.push(diagnostic::type_mismatch(
                    self.file_id,
                    expr.span,
                    &format!("field `{}` in `{}` initialization", m_name, ident.as_str()),
                    "missing field",
                ));
            }
        }

        struct_ty
    }

    /// Type-checks a template string, verifying every interpolated expression has `.toString()`.
    fn synth_template_string(&mut self, parts: &'ast [TemplateStringPart]) -> TyId {
        for part in parts {
            if let TemplateStringPart::Expr(e) = part {
                let raw_ty = self.synth_expr(e);
                let ty = self.state.infer.resolve_shallow(self.types, raw_ty);
                if !subtype::has_to_string_method(self.types, self.symbols, self.prelude, ty) {
                    let ty_str = self.types.format_ty(ty, self.symbols);
                    self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                        self.file_id,
                        e.span,
                        format!(
                            "Expression of type `{}` does not have a `.toString()` method for template interpolation",
                            ty_str
                        ),
                    ));
                }
            }
        }
        self.types.string()
    }

    /// Type-checks an array or tuple literal `[e1, e2, ...]` with optional expected `Array<T>`, `ReadonlyArray<T>`, `T[N]`, or `[T, U, ...]` context.
    ///
    /// When `expected` is `Array<T>`, `ReadonlyArray<T>`, `T[N]`, or a tuple type, element types are checked contextually
    /// (with static-length spread validation for `T[N]` and tuples). Unannotated empty literals `[]` emit `E2008`.
    /// Otherwise, elements and spread sources are synthesized and unified via a common user-defined base
    /// class or unification into `Array<T>`, then checked against any remaining `expected` type.
    fn check_array_literal(
        &mut self,
        expr: &'ast Expr,
        elems: &'ast [ArrayElement],
        expected: Option<TyId>,
    ) -> TyId {
        if let Some(exp_ty) = expected {
            if let Some(exp_elem) = self
                .prelude
                .as_array(self.types, exp_ty)
                .or_else(|| self.prelude.as_readonly_array(self.types, exp_ty))
            {
                for el in elems {
                    if el.is_spread {
                        if is_contextual_value_expr(&el.expr) {
                            self.check_expr(&el.expr, exp_ty);
                        } else {
                            let raw = self.synth_expr(&el.expr);
                            let res = self.state.infer.resolve_shallow(self.types, raw);
                            if let Some(spread_elem) = self.extract_spread_array_elem(res) {
                                self.state.infer.check_assignable(
                                    self.types,
                                    self.symbols,
                                    self.prelude,
                                    self.diagnostics,
                                    self.file_id,
                                    self.options.pointer_width,
                                    spread_elem,
                                    exp_elem,
                                    el.span,
                                );
                            } else if !self.types.is_error(res) {
                                let found = self.types.format_ty(res, self.symbols);
                                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                                    self.file_id,
                                    el.span,
                                    format!(
                                        "Spread element in array literal must be an array or span, found `{}`",
                                        found
                                    ),
                                ));
                            }
                        }
                    } else {
                        self.check_expr(&el.expr, exp_elem);
                    }
                }
                return self.record_node_type(expr.id, exp_ty);
            }
            if let Ty::FixedArray {
                elem: exp_elem,
                len,
            } = self.types.get(exp_ty).clone()
            {
                return self.check_fixed_array_literal(expr, elems, exp_ty, exp_elem, len);
            }
            if let Ty::Tuple(exp_elems) = self.types.get(exp_ty).clone() {
                return self.check_tuple_literal(expr, elems, exp_ty, &exp_elems);
            }
        }

        if elems.is_empty() {
            self.diagnostics
                .push(diagnostic::cannot_infer_without_context(
                self.file_id,
                expr.span,
                "Cannot infer element type for empty array literal `[]` without type annotation",
            ));
            return self.record_node_type(expr.id, self.types.error());
        }

        let mut unified_elem: Option<TyId> = None;
        for el in elems {
            let el_ty = if el.is_spread {
                let raw = self.synth_expr(&el.expr);
                let res = self.state.infer.resolve_shallow(self.types, raw);
                if let Some(inner) = self.extract_spread_array_elem(res) {
                    inner
                } else if self.types.is_error(res) {
                    res
                } else {
                    let found = self.types.format_ty(res, self.symbols);
                    self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                        self.file_id,
                        el.span,
                        format!(
                            "Spread element in array literal must be an array or span, found `{}`",
                            found
                        ),
                    ));
                    self.types.error()
                }
            } else {
                self.synth_expr(&el.expr)
            };

            let cur = self.state.infer.resolve_shallow(self.types, el_ty);
            unified_elem = Some(match unified_elem {
                None => cur,
                Some(prev) => self.unify_collection_elem(el.span, prev, cur),
            });
        }

        let elem_ty = unified_elem.unwrap_or_else(|| self.types.error());
        let arr_ty = if self.types.is_error(elem_ty) {
            self.types.error()
        } else {
            self.prelude.array_ty(self.types, elem_ty)
        };
        let out_ty = self.record_node_type(expr.id, arr_ty);

        if let Some(exp_ty) = expected {
            self.state.infer.check_assignable(
                self.types,
                self.symbols,
                self.prelude,
                self.diagnostics,
                self.file_id,
                self.options.pointer_width,
                out_ty,
                exp_ty,
                expr.span,
            );
        }
        out_ty
    }

    /// Contextually checks a fixed-size array literal `T[N]` including static-length spreads.
    fn check_fixed_array_literal(
        &mut self,
        expr: &'ast Expr,
        elems: &'ast [ArrayElement],
        exp_ty: TyId,
        exp_elem: TyId,
        len: u64,
    ) -> TyId {
        let mut total_len: u64 = 0;
        let mut had_invalid_spread = false;

        // Expand normal elements and static-length spreads (`T[M]` or tuples) while rejecting dynamic spreads.
        for el in elems {
            if el.is_spread {
                let raw = self.synth_expr(&el.expr);
                let res = self.state.infer.resolve_shallow(self.types, raw);
                let inner = match self.types.get(res) {
                    Ty::Reference { elem, .. } => *elem,
                    _ => res,
                };
                match self.types.get(inner).clone() {
                    Ty::FixedArray {
                        elem: sp_elem,
                        len: sp_len,
                    } => {
                        self.state.infer.check_assignable(
                            self.types,
                            self.symbols,
                            self.prelude,
                            self.diagnostics,
                            self.file_id,
                            self.options.pointer_width,
                            sp_elem,
                            exp_elem,
                            el.span,
                        );
                        total_len = total_len.saturating_add(sp_len);
                    }
                    Ty::Tuple(sp_elems) => {
                        for sp_ty in sp_elems {
                            self.state.infer.check_assignable(
                                self.types,
                                self.symbols,
                                self.prelude,
                                self.diagnostics,
                                self.file_id,
                                self.options.pointer_width,
                                sp_ty,
                                exp_elem,
                                el.span,
                            );
                            total_len = total_len.saturating_add(1);
                        }
                    }
                    Ty::Error => {
                        had_invalid_spread = true;
                    }
                    _ => {
                        had_invalid_spread = true;
                        let found = self.types.format_ty(res, self.symbols);
                        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                            self.file_id,
                            el.span,
                            format!(
                                "Spread in a fixed-size array literal requires a fixed-size array or tuple, found `{}`",
                                found
                            ),
                        ));
                    }
                }
            } else {
                self.check_expr(&el.expr, exp_elem);
                total_len = total_len.saturating_add(1);
            }
        }

        if !had_invalid_spread && total_len != len {
            let exp_str = self.types.format_ty(exp_ty, self.symbols);
            self.diagnostics.push(diagnostic::type_mismatch(
                self.file_id,
                expr.span,
                &exp_str,
                &format!("array literal of length {}", total_len),
            ));
        }
        self.record_node_type(expr.id, exp_ty)
    }

    /// Contextually checks a tuple literal `[e1, e2, ...]` against `exp_elems`, expanding static-length spreads.
    fn check_tuple_literal(
        &mut self,
        expr: &'ast Expr,
        elems: &'ast [ArrayElement],
        exp_ty: TyId,
        exp_elems: &[TyId],
    ) -> TyId {
        let mut slot: u64 = 0;
        let mut had_invalid_spread = false;

        // Check each element and static-length spread (`Tuple` / `FixedArray`) against positional tuple slot types.
        for el in elems {
            if el.is_spread {
                let raw = self.synth_expr(&el.expr);
                let res = self.state.infer.resolve_shallow(self.types, raw);
                let inner = match self.types.get(res) {
                    Ty::Reference { elem, .. } => *elem,
                    _ => res,
                };
                match self.types.get(inner).clone() {
                    Ty::Tuple(sp_elems) => {
                        for sp_ty in sp_elems {
                            if let Some(&target_ty) = exp_elems.get(slot as usize) {
                                self.state.infer.check_assignable(
                                    self.types,
                                    self.symbols,
                                    self.prelude,
                                    self.diagnostics,
                                    self.file_id,
                                    self.options.pointer_width,
                                    sp_ty,
                                    target_ty,
                                    el.span,
                                );
                            }
                            slot = slot.saturating_add(1);
                        }
                    }
                    Ty::FixedArray {
                        elem: sp_elem,
                        len: sp_len,
                    } => {
                        let remaining = (exp_elems.len() as u64).saturating_sub(slot);
                        let check_count = sp_len.min(remaining);
                        for offset in 0..check_count {
                            let target_ty = exp_elems[(slot + offset) as usize];
                            self.state.infer.check_assignable(
                                self.types,
                                self.symbols,
                                self.prelude,
                                self.diagnostics,
                                self.file_id,
                                self.options.pointer_width,
                                sp_elem,
                                target_ty,
                                el.span,
                            );
                        }
                        slot = slot.saturating_add(sp_len);
                    }
                    Ty::Error => {
                        had_invalid_spread = true;
                    }
                    _ => {
                        had_invalid_spread = true;
                        let found = self.types.format_ty(res, self.symbols);
                        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                            self.file_id,
                            el.span,
                            format!(
                                "Spread in a tuple literal requires a tuple or fixed-size array, found `{}`",
                                found
                            ),
                        ));
                    }
                }
            } else {
                if let Some(&target_ty) = exp_elems.get(slot as usize) {
                    self.check_expr(&el.expr, target_ty);
                } else {
                    self.synth_expr(&el.expr);
                }
                slot = slot.saturating_add(1);
            }
        }

        if !had_invalid_spread && slot != exp_elems.len() as u64 {
            let exp_str = self.types.format_ty(exp_ty, self.symbols);
            self.diagnostics.push(diagnostic::type_mismatch(
                self.file_id,
                expr.span,
                &exp_str,
                &format!("tuple literal of length {}", slot),
            ));
        }
        self.record_node_type(expr.id, exp_ty)
    }

    /// Unifies two candidate element or dictionary key/value types without implicit `Object` boxing.
    fn unify_collection_elem(&mut self, span: Span, prev: TyId, cur: TyId) -> TyId {
        let prev_res = self.state.infer.resolve_shallow(self.types, prev);
        let cur_res = self.state.infer.resolve_shallow(self.types, cur);
        if self.types.is_error(prev_res) || self.types.is_error(cur_res) {
            return self.types.error();
        }
        if prev_res == self.types.never() {
            return cur_res;
        }
        if cur_res == self.types.never() {
            return prev_res;
        }
        if let Some(common) =
            subtype::common_class_base(self.types, self.symbols, self.prelude, prev_res, cur_res)
        {
            return common;
        }
        self.unify_resolved_pair(span, prev_res, cur_res)
    }

    /// Evaluates a compile-time constant integer expression in the active scope.
    fn eval_const_int_local(&self, expr: &Expr) -> Result<i128, ConstEvalError> {
        let mut cache = HashMap::new();
        let mut stack = Vec::new();
        eval_const_int_in_scope(
            self.symbols,
            self.state.current_scope,
            self.const_exprs,
            Some(&self.local_const_exprs),
            &mut cache,
            &mut stack,
            expr,
            0,
        )
    }

    /// Extracts the element type of an array or span spread operand, or `None` if not spreadable.
    fn extract_spread_array_elem(&self, ty: TyId) -> Option<TyId> {
        self.prelude
            .as_array(self.types, ty)
            .or_else(|| self.prelude.as_readonly_array(self.types, ty))
            .or_else(|| self.prelude.as_span(self.types, ty))
            .or_else(|| self.prelude.as_readonly_span(self.types, ty))
            .or_else(|| match self.types.get(ty) {
                Ty::FixedArray { elem, .. } => Some(*elem),
                _ => None,
            })
    }

    /// Checks `None`, `Option.None`, `Some(v)`, or `Option.Some(v)` contextually under `Option<inner_ty>`.
    fn try_check_option_variant(
        &mut self,
        expr: &'ast Expr,
        opt_ty: TyId,
        inner_ty: TyId,
    ) -> Option<TyId> {
        match &expr.kind {
            ExprKind::Ident(id)
                if self.symbols.lookup(self.state.current_scope, id.as_str())
                    == Some(self.prelude.option_none) =>
            {
                self.module
                    .set_resolution(expr.id, Resolution::EnumVariant(self.prelude.option_none));
                self.module
                    .set_span_symbol(id.span, self.prelude.option_none);
                Some(self.record_node_type(expr.id, opt_ty))
            }
            ExprKind::Member {
                target,
                property: MemberProperty::Ident(prop),
                is_optional: false,
            } if matches!(
                &target.kind,
                ExprKind::Ident(id)
                    if self.symbols.lookup(self.state.current_scope, id.as_str())
                        == Some(self.prelude.option)
                    && prop.as_str() == "None"
            ) =>
            {
                if let ExprKind::Ident(id) = &target.kind {
                    self.module
                        .set_resolution(target.id, Resolution::Symbol(self.prelude.option));
                    self.module.set_span_symbol(id.span, self.prelude.option);
                }
                self.record_node_type(target.id, opt_ty);
                self.module
                    .set_resolution(expr.id, Resolution::EnumVariant(self.prelude.option_none));
                self.module
                    .set_span_symbol(prop.span, self.prelude.option_none);
                Some(self.record_node_type(expr.id, opt_ty))
            }
            ExprKind::Call { callee, args, .. } => {
                let matched_some = match &callee.kind {
                    ExprKind::Ident(id)
                        if self.symbols.lookup(self.state.current_scope, id.as_str())
                            == Some(self.prelude.option_some) =>
                    {
                        self.module
                            .set_span_symbol(id.span, self.prelude.option_some);
                        true
                    }
                    ExprKind::Member {
                        target,
                        property: MemberProperty::Ident(prop),
                        is_optional: false,
                    } if matches!(
                        &target.kind,
                        ExprKind::Ident(id)
                            if self.symbols.lookup(self.state.current_scope, id.as_str())
                                == Some(self.prelude.option)
                            && prop.as_str() == "Some"
                    ) =>
                    {
                        if let ExprKind::Ident(id) = &target.kind {
                            self.module
                                .set_resolution(target.id, Resolution::Symbol(self.prelude.option));
                            self.module.set_span_symbol(id.span, self.prelude.option);
                        }
                        self.record_node_type(target.id, opt_ty);
                        self.module
                            .set_span_symbol(prop.span, self.prelude.option_some);
                        true
                    }
                    _ => false,
                };
                if !matched_some {
                    return None;
                }
                self.module
                    .set_resolution(callee.id, Resolution::EnumVariant(self.prelude.option_some));
                self.record_node_type(callee.id, opt_ty);
                self.module
                    .set_generic_instantiation(expr.id, vec![inner_ty]);
                if args.len() != 1 {
                    self.diagnostics.push(diagnostic::argument_count_mismatch(
                        self.file_id,
                        expr.span,
                        format!(
                            "Variant `Option.Some` expects 1 argument, got {}",
                            args.len()
                        ),
                    ));
                    for arg in args {
                        self.synth_expr(&arg.expr);
                    }
                } else {
                    self.check_expr(&args[0].expr, inner_ty);
                }
                Some(self.record_node_type(expr.id, opt_ty))
            }
            _ => None,
        }
    }

    /// Checks an argument passed to an `x?: T` (`Option<T>`) parameter, allowing limited `T -> Option<T>` lifting.
    fn check_question_optional_arg(&mut self, arg_expr: &'ast Expr, opt_ty: TyId, inner_ty: TyId) {
        if is_null_literal(arg_expr) || self.is_option_variant_expr(arg_expr) {
            self.check_expr(arg_expr, opt_ty);
            return;
        }
        if is_contextual_value_expr(arg_expr) {
            self.check_expr(arg_expr, inner_ty);
            return;
        }
        let raw_ty = self.synth_expr(arg_expr);
        let found = self.state.infer.resolve_shallow(self.types, raw_ty);
        if self.types.is_error(found)
            || found == self.types.never()
            || subtype::is_assignable(self.types, self.symbols, self.prelude, found, opt_ty)
        {
            return;
        }
        self.state.infer.check_assignable(
            self.types,
            self.symbols,
            self.prelude,
            self.diagnostics,
            self.file_id,
            self.options.pointer_width,
            found,
            inner_ty,
            arg_expr.span,
        );
    }

    /// Returns `true` if `expr` is `None`, `Some(...)`, `Option.None`, or `Option.Some(...)`.
    fn is_option_variant_expr(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Parenthesized(inner) => self.is_option_variant_expr(inner),
            ExprKind::Ident(id) => {
                matches!(
                    self.symbols.lookup(self.state.current_scope, id.as_str()),
                    Some(sym) if sym == self.prelude.option_none
                )
            }
            ExprKind::Member {
                target,
                property: MemberProperty::Ident(prop),
                is_optional: false,
            } => {
                matches!(&target.kind, ExprKind::Ident(id)
                    if self.symbols.lookup(self.state.current_scope, id.as_str()) == Some(self.prelude.option)
                    && prop.as_str() == "None")
            }
            ExprKind::Call { callee, .. } => match &callee.kind {
                ExprKind::Ident(id) => {
                    matches!(
                        self.symbols.lookup(self.state.current_scope, id.as_str()),
                        Some(sym) if sym == self.prelude.option_some
                    )
                }
                ExprKind::Member {
                    target,
                    property: MemberProperty::Ident(prop),
                    is_optional: false,
                } => {
                    matches!(&target.kind, ExprKind::Ident(id)
                        if self.symbols.lookup(self.state.current_scope, id.as_str()) == Some(self.prelude.option)
                        && prop.as_str() == "Some")
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// Returns `true` if `target` refers to a `Map` / `ReadonlyMap` entry via bracket indexing or dot key access.
    fn is_map_entry_expr(&self, target: &Expr) -> bool {
        let inner = unwrap_parens(target);
        match &inner.kind {
            ExprKind::Member { .. } => {
                matches!(self.module.resolution(inner.id), Some(Resolution::MapKey))
            }
            ExprKind::Index {
                target: recv,
                is_optional: false,
                ..
            } => {
                let Some(recv_ty) = self.module.node_type(recv.id) else {
                    return false;
                };
                let resolved = self
                    .state
                    .infer
                    .resolve_shallow_readonly(self.types, recv_ty);
                let unwrapped = match self.types.get(resolved) {
                    Ty::Reference { elem, .. } => *elem,
                    _ => resolved,
                };
                self.prelude.as_map(self.types, unwrapped).is_some()
                    || self
                        .prelude
                        .as_readonly_map(self.types, unwrapped)
                        .is_some()
            }
            _ => false,
        }
    }

    /// Type-checks `delete target` on `Map` entries (`delete map.key` / `delete map[k]`), returning `bool`.
    fn synth_delete(&mut self, _expr: &'ast Expr, target: &'ast Expr) -> TyId {
        let inner = unwrap_parens(target);
        match &inner.kind {
            ExprKind::Index {
                target: recv,
                index,
                is_optional: false,
            } => {
                let recv_raw = self.synth_expr(recv);
                let recv_ty = self.state.infer.resolve_shallow(self.types, recv_raw);
                if self.types.is_error(recv_ty) {
                    self.synth_expr(index);
                    self.record_node_type(inner.id, self.types.error());
                    return self.types.error();
                }
                let (ref_is_const, unwrapped) = match self.types.get(recv_ty) {
                    Ty::Reference { is_const, elem } => (*is_const, *elem),
                    _ => (false, recv_ty),
                };
                if let Some((key_ty, val_ty)) = self.prelude.as_map(self.types, unwrapped) {
                    self.check_expr(index, key_ty);
                    let entry_ty = self.prelude.option_ty(self.types, val_ty);
                    self.record_node_type(inner.id, entry_ty);
                    if ref_is_const {
                        self.diagnostics.push(diagnostic::immutable_mutation(
                            self.file_id,
                            inner.span,
                            "Cannot delete entries through an immutable `&const` reference",
                        ));
                    }
                    self.types.bool()
                } else if let Some((key_ty, val_ty)) =
                    self.prelude.as_readonly_map(self.types, unwrapped)
                {
                    self.check_expr(index, key_ty);
                    let entry_ty = self.prelude.option_ty(self.types, val_ty);
                    self.record_node_type(inner.id, entry_ty);
                    self.diagnostics.push(diagnostic::immutable_mutation(
                        self.file_id,
                        inner.span,
                        "Cannot delete entries from an immutable `ReadonlyMap`",
                    ));
                    self.types.bool()
                } else {
                    self.synth_expr(index);
                    self.record_node_type(inner.id, self.types.error());
                    self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                        self.file_id,
                        inner.span,
                        "`delete` operator can only be applied to `Map` entries",
                    ));
                    self.types.error()
                }
            }
            ExprKind::Member {
                target: recv,
                property,
                is_optional: false,
            } => {
                let member_ty = self.synth_member(inner, recv, property);
                self.record_node_type(inner.id, member_ty);
                if self.types.is_error(member_ty) {
                    return self.types.error();
                }
                let recv_raw = self
                    .module
                    .node_type(recv.id)
                    .unwrap_or_else(|| self.types.error());
                let recv_ty = self.state.infer.resolve_shallow(self.types, recv_raw);
                let (ref_is_const, unwrapped) = match self.types.get(recv_ty) {
                    Ty::Reference { is_const, elem } => (*is_const, *elem),
                    _ => (false, recv_ty),
                };
                match self.module.resolution(inner.id) {
                    Some(Resolution::MapKey) => {
                        if self
                            .prelude
                            .as_readonly_map(self.types, unwrapped)
                            .is_some()
                        {
                            self.diagnostics.push(diagnostic::immutable_mutation(
                                self.file_id,
                                inner.span,
                                "Cannot delete entries from an immutable `ReadonlyMap`",
                            ));
                        } else if ref_is_const {
                            self.diagnostics.push(diagnostic::immutable_mutation(
                                self.file_id,
                                inner.span,
                                "Cannot delete entries through an immutable `&const` reference",
                            ));
                        }
                        self.types.bool()
                    }
                    Some(Resolution::Member(_))
                        if self.prelude.as_map(self.types, unwrapped).is_some()
                            || self
                                .prelude
                                .as_readonly_map(self.types, unwrapped)
                                .is_some() =>
                    {
                        let prop_name = member_prop_name(property);
                        self.diagnostics.push(
                            diagnostic::invalid_cast_or_operator(
                                self.file_id,
                                inner.span,
                                format!(
                                    "Cannot delete built-in Map member `{}`; use bracket notation `delete map[\"{}\"]` instead",
                                    prop_name, prop_name
                                ),
                            ),
                        );
                        self.types.error()
                    }
                    _ => {
                        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                            self.file_id,
                            inner.span,
                            "`delete` operator can only be applied to `Map` entries",
                        ));
                        self.types.error()
                    }
                }
            }
            _ => {
                self.synth_expr(target);
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    target.span,
                    "`delete` operator requires a `Map` property or index target",
                ));
                self.types.error()
            }
        }
    }

    /// Classifies and type-checks an object literal `{ ... }` as either an anonymous struct or a `Map<K, V>`.
    fn check_object_literal(
        &mut self,
        expr: &'ast Expr,
        members: &'ast [ObjectMember],
        expected: Option<TyId>,
    ) -> TyId {
        if members.is_empty() {
            if let Some(exp_ty) = expected {
                let resolved_exp = self.state.infer.resolve_shallow(self.types, exp_ty);
                if self.prelude.as_map(self.types, resolved_exp).is_some()
                    || self
                        .prelude
                        .as_readonly_map(self.types, resolved_exp)
                        .is_some()
                {
                    return self.record_node_type(expr.id, resolved_exp);
                }
            }
            let empty_anon = self.types.intern_anonymous_struct(Vec::new(), Vec::new());
            let recorded = self.record_node_type(expr.id, empty_anon);
            if let Some(exp_ty) = expected {
                self.state.infer.check_assignable(
                    self.types,
                    self.symbols,
                    self.prelude,
                    self.diagnostics,
                    self.file_id,
                    self.options.pointer_width,
                    recorded,
                    exp_ty,
                    expr.span,
                );
            }
            return recorded;
        }

        let mut has_struct = false;
        let mut has_dict = false;
        let mut has_spread_error = false;
        let mut pre_spreads: HashMap<usize, TyId> = HashMap::new();

        // Classify object literal members once without double-evaluating spread operands:
        // identifier/shorthand/method/AnonStruct-spread -> anonymous struct;
        // string/numeric/computed/Map-spread -> dictionary (`Map<K, V>`).
        for (idx, member) in members.iter().enumerate() {
            match member {
                ObjectMember::Property {
                    name: PropertyName::Ident(_),
                    ..
                }
                | ObjectMember::Shorthand { .. }
                | ObjectMember::Method(_) => {
                    has_struct = true;
                }
                ObjectMember::Property {
                    name:
                        PropertyName::String(_) | PropertyName::Numeric(_) | PropertyName::Computed(_),
                    ..
                } => {
                    has_dict = true;
                }
                ObjectMember::Spread {
                    expr: sp_expr,
                    span,
                } => {
                    let raw = self.synth_expr(sp_expr);
                    let res = self.state.infer.resolve_shallow(self.types, raw);
                    let unwrapped = match self.types.get(res) {
                        Ty::Reference { elem, .. } => *elem,
                        _ => res,
                    };
                    pre_spreads.insert(idx, unwrapped);
                    if self.types.is_error(unwrapped) {
                        has_spread_error = true;
                    } else if matches!(self.types.get(unwrapped), Ty::AnonymousStruct { .. }) {
                        has_struct = true;
                    } else if self.prelude.as_map(self.types, unwrapped).is_some()
                        || self
                            .prelude
                            .as_readonly_map(self.types, unwrapped)
                            .is_some()
                    {
                        has_dict = true;
                    } else {
                        has_spread_error = true;
                        let found = self.types.format_ty(res, self.symbols);
                        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                            self.file_id,
                            *span,
                            format!(
                                "Spread target in object literal must be an anonymous struct or `Map`, found `{}`",
                                found
                            ),
                        ));
                    }
                }
            }
        }

        if has_struct && has_dict {
            for (idx, member) in members.iter().enumerate() {
                if !pre_spreads.contains_key(&idx) {
                    self.synth_unclassified_object_member(member);
                }
            }
            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                self.file_id,
                expr.span,
                "Cannot mix anonymous struct members and dictionary keys/spreads in the same object literal",
            ));
            return self.record_node_type(expr.id, self.types.error());
        }

        if has_dict {
            return self.check_dict_literal(
                expr,
                members,
                &pre_spreads,
                expected,
                has_spread_error,
            );
        }
        if has_struct {
            return self.check_anon_struct_literal(
                expr,
                members,
                &pre_spreads,
                expected,
                has_spread_error,
            );
        }

        self.record_node_type(expr.id, self.types.error())
    }

    /// Synthesizes child expressions of an unclassified object member during error recovery.
    fn synth_unclassified_object_member(&mut self, member: &'ast ObjectMember) {
        match member {
            ObjectMember::Property { name, value, .. } => {
                if let PropertyName::Computed(k_expr) = name {
                    self.synth_expr(k_expr);
                }
                self.synth_expr(value);
            }
            ObjectMember::Spread { expr, .. } => {
                self.synth_expr(expr);
            }
            ObjectMember::Shorthand { .. } | ObjectMember::Method(_) => {}
        }
    }

    /// Looks up the expected field type for `name` when contextually checking an anonymous struct literal.
    fn expected_anon_field_ty(&mut self, expected: Option<TyId>, name: &str) -> Option<TyId> {
        let exp_ty = expected?;
        let resolved = self.state.infer.resolve_shallow(self.types, exp_ty);
        if let Ty::AnonymousStruct { fields, .. } = self.types.get(resolved) {
            return fields.iter().find(|f| f.name == name).map(|f| f.ty);
        }
        if let Ty::Named { symbol, .. } = self.types.get(resolved) {
            if matches!(self.symbols.get(*symbol).kind, SymbolKind::Interface { .. }) {
                if let Some(member) = subtype::lookup_instance_member(
                    self.types,
                    self.symbols,
                    self.prelude,
                    resolved,
                    name,
                ) {
                    if matches!(
                        self.symbols.get(member.symbol).kind,
                        SymbolKind::Field { .. } | SymbolKind::Accessor { .. }
                    ) {
                        return Some(member.ty);
                    }
                }
            }
        }
        None
    }

    /// Type-checks an anonymous struct literal `{ x: 1, ...base, method() {} }`.
    fn check_anon_struct_literal(
        &mut self,
        expr: &'ast Expr,
        members: &'ast [ObjectMember],
        pre_spreads: &HashMap<usize, TyId>,
        expected: Option<TyId>,
        had_spread_error: bool,
    ) -> TyId {
        let mut fields_map: HashMap<String, AnonFieldTy> = HashMap::new();
        let mut methods_map: HashMap<String, AnonMethodTy> = HashMap::new();
        let mut direct_keys: HashMap<String, Span> = HashMap::new();
        let mut method_entries: Vec<(usize, &'ast ObjectMethod)> = Vec::new();

        // Pass A: process spreads, identifier properties, and shorthands first so `this` has field types.
        for (idx, member) in members.iter().enumerate() {
            let has_trailing_spread = members[idx + 1..]
                .iter()
                .any(|m| matches!(m, ObjectMember::Spread { .. }));
            match member {
                ObjectMember::Spread { .. } => {
                    let Some(&sp_ty) = pre_spreads.get(&idx) else {
                        continue;
                    };
                    if let Ty::AnonymousStruct { fields, methods } = self.types.get(sp_ty).clone() {
                        for f in fields {
                            methods_map.remove(&f.name);
                            fields_map.insert(f.name.clone(), f);
                        }
                        for m in methods {
                            fields_map.remove(&m.name);
                            methods_map.insert(m.name.clone(), m);
                        }
                    }
                }
                ObjectMember::Property {
                    name: PropertyName::Ident(id),
                    value,
                    ..
                } => {
                    let key = id.as_str().to_string();
                    if let Some(&prev_span) = direct_keys.get(&key) {
                        self.diagnostics.push(diagnostic::duplicate_definition(
                            self.file_id,
                            id.span,
                            &key,
                            self.file_id,
                            prev_span,
                        ));
                    } else {
                        direct_keys.insert(key.clone(), id.span);
                    }

                    let exp_field = if !has_trailing_spread {
                        self.expected_anon_field_ty(expected, &key)
                    } else {
                        None
                    };
                    let raw_val_ty = if let Some(ft) = exp_field {
                        self.check_expr(value, ft)
                    } else {
                        self.synth_expr(value)
                    };
                    let val_ty = if raw_val_ty == self.types.void() {
                        self.diagnostics.push(diagnostic::type_mismatch(
                            self.file_id,
                            value.span,
                            "non-void value",
                            "void",
                        ));
                        self.types.error()
                    } else {
                        raw_val_ty
                    };

                    methods_map.remove(&key);
                    fields_map.insert(
                        key.clone(),
                        AnonFieldTy {
                            name: key,
                            ty: val_ty,
                            is_readonly: false,
                            is_optional: false,
                        },
                    );
                }
                ObjectMember::Shorthand { name, .. } => {
                    let key = name.as_str().to_string();
                    if let Some(&prev_span) = direct_keys.get(&key) {
                        self.diagnostics.push(diagnostic::duplicate_definition(
                            self.file_id,
                            name.span,
                            &key,
                            self.file_id,
                            prev_span,
                        ));
                    } else {
                        direct_keys.insert(key.clone(), name.span);
                    }

                    let val_ty = if let Some(err_ty) =
                        self.check_forbidden_default_param_ident(name)
                    {
                        err_ty
                    } else if let Some(sym_id) = self.symbols.lookup(self.state.current_scope, &key)
                    {
                        self.module.set_span_symbol(name.span, sym_id);
                        self.resolve_value_symbol_ty(NodeId::DUMMY, sym_id, name.span, &key, false)
                    } else {
                        self.diagnostics.push(diagnostic::undefined_symbol(
                            self.file_id,
                            name.span,
                            &key,
                        ));
                        self.types.error()
                    };

                    if !has_trailing_spread {
                        if let Some(ft) = self.expected_anon_field_ty(expected, &key) {
                            self.state.infer.check_assignable(
                                self.types,
                                self.symbols,
                                self.prelude,
                                self.diagnostics,
                                self.file_id,
                                self.options.pointer_width,
                                val_ty,
                                ft,
                                name.span,
                            );
                        }
                    }

                    methods_map.remove(&key);
                    fields_map.insert(
                        key.clone(),
                        AnonFieldTy {
                            name: key,
                            ty: val_ty,
                            is_readonly: false,
                            is_optional: false,
                        },
                    );
                }
                ObjectMember::Method(method) => {
                    let key = method.name.as_str().to_string();
                    if let Some(&prev_span) = direct_keys.get(&key) {
                        self.diagnostics.push(diagnostic::duplicate_definition(
                            self.file_id,
                            method.name.span,
                            &key,
                            self.file_id,
                            prev_span,
                        ));
                    } else {
                        direct_keys.insert(key, method.name.span);
                    }
                    method_entries.push((idx, method));
                }
                _ => {}
            }
        }

        // Pass B: type-check object literal methods with `this` typed as the preliminary anonymous struct.
        if !method_entries.is_empty() {
            let prelim_fields: Vec<AnonFieldTy> = fields_map.values().cloned().collect();
            let prelim_methods: Vec<AnonMethodTy> = methods_map.values().cloned().collect();
            let prelim_self_ty = self
                .types
                .intern_anonymous_struct(prelim_fields, prelim_methods);

            for (_idx, method) in method_entries {
                let fn_ty = self.check_anon_object_method(method, prelim_self_ty);
                let sig_id = self.types.intern_function(fn_ty);
                let key = method.name.as_str().to_string();
                fields_map.remove(&key);
                methods_map.insert(
                    key.clone(),
                    AnonMethodTy {
                        name: key,
                        sig: sig_id,
                        is_optional: false,
                    },
                );
            }
        }

        if had_spread_error {
            return self.record_node_type(expr.id, self.types.error());
        }

        let fields: Vec<AnonFieldTy> = fields_map.into_values().collect();
        let methods: Vec<AnonMethodTy> = methods_map.into_values().collect();
        let anon_ty = self.types.intern_anonymous_struct(fields, methods);
        let recorded = self.record_node_type(expr.id, anon_ty);

        if let Some(exp_ty) = expected {
            self.state.infer.check_assignable(
                self.types,
                self.symbols,
                self.prelude,
                self.diagnostics,
                self.file_id,
                self.options.pointer_width,
                recorded,
                exp_ty,
                expr.span,
            );
        }
        recorded
    }

    /// Type-checks an object literal method body with `this` bound to `self_ty` and returns its [`FunctionTy`].
    fn check_anon_object_method(
        &mut self,
        method: &'ast ObjectMethod,
        self_ty: TyId,
    ) -> FunctionTy {
        let saved_scope = self.state.current_scope;
        let saved_owner_type = self.state.owner_type;
        let saved_owner_ctx = self.state.owner_ctx;
        let saved_ret_mode = self.state.ret_mode.clone();
        let saved_loop_depth = self.state.loop_depth;
        let saved_labels = std::mem::take(&mut self.state.labels);
        let saved_in_default_arg = self.state.in_default_arg;
        let saved_forbidden_params = std::mem::take(&mut self.state.forbidden_default_params);

        let fn_scope = self
            .symbols
            .create_scope(ScopeKind::Function(SymbolId::DUMMY), Some(saved_scope));

        let mut fn_params = Vec::with_capacity(
            method.params.params.len() + usize::from(method.params.rest.is_some()),
        );
        let mut seen_optional = false;
        let mut param_names: Vec<String> = Vec::with_capacity(method.params.params.len());

        // Resolve parameters sequentially so any default expression sees only preceding parameters.
        for param in &method.params.params {
            if param.is_optional && param.default.is_some() {
                self.diagnostics.push(diagnostic::invalid_declaration(
                    self.file_id,
                    param.span,
                    "Parameter cannot have both `?` optional marker and a default value",
                ));
            }
            let is_opt = param.is_optional || param.default.is_some();
            if is_opt {
                seen_optional = true;
            } else if seen_optional {
                self.diagnostics.push(diagnostic::invalid_declaration(
                    self.file_id,
                    param.span,
                    "Required parameter cannot follow an optional parameter",
                ));
            }

            let raw_ty = if let Some(ty_node) = &param.ty {
                self.resolve_ast_type(ty_node)
            } else {
                let name_label = match &param.target {
                    BindingTarget::Ident(id) => format!("parameter `{}`", id.as_str()),
                    _ => "parameter".to_string(),
                };
                self.diagnostics.push(diagnostic::missing_type_annotation(
                    self.file_id,
                    param.span,
                    &name_label,
                ));
                self.types.error()
            };
            let is_question_opt = param.is_optional && param.default.is_none();
            let param_ty = if is_question_opt
                && !raw_ty.is_dummy()
                && !self.types.is_error(raw_ty)
                && self.prelude.as_option(self.types, raw_ty).is_none()
            {
                self.prelude.option_ty(self.types, raw_ty)
            } else {
                raw_ty
            };

            if let Some(default_expr) = &param.default {
                self.state.current_scope = fn_scope;
                self.state.owner_type = None;
                self.state.owner_ctx = None;
                self.state.in_default_arg = true;
                self.state.forbidden_default_params.clear();
                for p in &method.params.params[param_names.len()..] {
                    if let BindingTarget::Ident(id) = &p.target {
                        self.state
                            .forbidden_default_params
                            .insert(id.as_str().to_string());
                    }
                }
                self.check_expr(default_expr, param_ty);
                self.state.in_default_arg = false;
                self.state.forbidden_default_params.clear();
                self.state.current_scope = saved_scope;
            }

            if let BindingTarget::Ident(id) = &param.target {
                param_names.push(id.as_str().to_string());
                let sym = Symbol::new(
                    id.as_str(),
                    SymbolKind::Variable {
                        binding: BindingKind::Param,
                        is_global: false,
                    },
                    self.module.module_id,
                    self.file_id,
                    id.span,
                    Visibility::ModulePrivate,
                )
                .with_ty(param_ty);
                match self.symbols.declare(fn_scope, sym) {
                    Ok(sym_id) => self.module.set_span_symbol(id.span, sym_id),
                    Err(err) => {
                        let prev = self.symbols.get(err.existing);
                        self.diagnostics.push(diagnostic::duplicate_definition(
                            self.file_id,
                            id.span,
                            id.as_str(),
                            prev.file_id,
                            prev.span,
                        ));
                    }
                }
            } else {
                param_names.push(String::new());
            }

            fn_params.push(FnParamTy {
                ty: param_ty,
                is_optional: is_opt,
                is_question_optional: is_question_opt,
                is_rest: false,
                is_readonly: param.is_readonly,
            });
        }

        if let Some(rest) = &method.params.rest {
            let rest_ty = if let Some(ty_node) = &rest.ty {
                self.resolve_ast_type(ty_node)
            } else {
                self.diagnostics.push(diagnostic::missing_type_annotation(
                    self.file_id,
                    rest.span,
                    &format!("rest parameter `{}`", rest.name.as_str()),
                ));
                self.types.error()
            };
            let sym = Symbol::new(
                rest.name.as_str(),
                SymbolKind::Variable {
                    binding: BindingKind::RestParam,
                    is_global: false,
                },
                self.module.module_id,
                self.file_id,
                rest.name.span,
                Visibility::ModulePrivate,
            )
            .with_ty(rest_ty);
            if let Ok(sym_id) = self.symbols.declare(fn_scope, sym) {
                self.module.set_span_symbol(rest.name.span, sym_id);
            }
            fn_params.push(FnParamTy {
                ty: rest_ty,
                is_optional: false,
                is_question_optional: false,
                is_rest: true,
                is_readonly: false,
            });
        }

        let (explicit_ret, type_predicate) = match &method.return_type {
            Some(ReturnType::Type(ty_node)) => (Some(self.resolve_ast_type(ty_node)), None),
            Some(ReturnType::Predicate(pred)) => {
                let target_ty = self.resolve_ast_type(&pred.ty);
                let param_index = method.params.params.iter().position(|p| match &p.target {
                    BindingTarget::Ident(id) => id.as_str() == pred.target.as_str(),
                    _ => false,
                });
                let tp = param_index.map(|idx| TypePredicateTy {
                    param_index: idx,
                    target_ty,
                });
                (Some(self.types.bool()), tp)
            }
            None => (None, None),
        };

        self.state.current_scope = fn_scope;
        self.state.owner_type = Some(OwnerTypeInfo {
            owner_sym: SymbolId::DUMMY,
            self_ty,
            base_class: None,
            is_struct: true,
            is_static: false,
            is_constructor: false,
        });
        self.state.owner_ctx = None;
        self.state.ret_mode = match explicit_ret {
            Some(expected) => ReturnMode::Explicit {
                expected,
                disallow_value: false,
            },
            None => ReturnMode::Infer { inferred: None },
        };
        self.state.loop_depth = 0;
        self.state.in_default_arg = false;

        self.check_block_stmts(&method.body, false);

        let ret_ty = match (&self.state.ret_mode, explicit_ret) {
            (_, Some(exp)) => exp,
            (ReturnMode::Infer { inferred }, None) => {
                let raw_ret = inferred.unwrap_or_else(|| self.types.void());
                self.state.infer.resolve_shallow(self.types, raw_ret)
            }
            _ => self.types.void(),
        };

        self.state.current_scope = saved_scope;
        self.state.owner_type = saved_owner_type;
        self.state.owner_ctx = saved_owner_ctx;
        self.state.ret_mode = saved_ret_mode;
        self.state.loop_depth = saved_loop_depth;
        self.state.labels = saved_labels;
        self.state.in_default_arg = saved_in_default_arg;
        self.state.forbidden_default_params = saved_forbidden_params;

        FunctionTy {
            type_param_count: 0,
            params: fn_params,
            is_variadic: method.params.rest.is_some(),
            ret: ret_ty,
            type_predicate,
        }
    }

    /// Type-checks a dictionary literal `{ "k": v, [expr]: v, ...dict }` as `Map<K, V>` or `ReadonlyMap<K, V>`.
    fn check_dict_literal(
        &mut self,
        expr: &'ast Expr,
        members: &'ast [ObjectMember],
        pre_spreads: &HashMap<usize, TyId>,
        expected: Option<TyId>,
        had_spread_error: bool,
    ) -> TyId {
        if let Some(exp_ty) = expected {
            let resolved_exp = self.state.infer.resolve_shallow(self.types, exp_ty);
            if let Some((exp_k, exp_v)) = self
                .prelude
                .as_map(self.types, resolved_exp)
                .or_else(|| self.prelude.as_readonly_map(self.types, resolved_exp))
            {
                for (idx, member) in members.iter().enumerate() {
                    match member {
                        ObjectMember::Property { name, value, .. } => {
                            self.check_dict_key_against(name, exp_k);
                            self.check_expr(value, exp_v);
                        }
                        ObjectMember::Spread { span, .. } => {
                            if let Some(&sp_ty) = pre_spreads.get(&idx) {
                                if let Some((sp_k, sp_v)) = self
                                    .prelude
                                    .as_map(self.types, sp_ty)
                                    .or_else(|| self.prelude.as_readonly_map(self.types, sp_ty))
                                {
                                    self.state.infer.check_assignable(
                                        self.types,
                                        self.symbols,
                                        self.prelude,
                                        self.diagnostics,
                                        self.file_id,
                                        self.options.pointer_width,
                                        sp_k,
                                        exp_k,
                                        *span,
                                    );
                                    self.state.infer.check_assignable(
                                        self.types,
                                        self.symbols,
                                        self.prelude,
                                        self.diagnostics,
                                        self.file_id,
                                        self.options.pointer_width,
                                        sp_v,
                                        exp_v,
                                        *span,
                                    );
                                }
                            }
                        }
                        _ => {}
                    }
                }
                return if had_spread_error {
                    self.record_node_type(expr.id, self.types.error())
                } else {
                    self.record_node_type(expr.id, resolved_exp)
                };
            }
        }

        let mut unified_key: Option<TyId> = None;
        let mut unified_val: Option<TyId> = None;

        // Synthesize and unify key/value types across all entries and spread maps without implicit `Object` boxing.
        for (idx, member) in members.iter().enumerate() {
            match member {
                ObjectMember::Property { name, value, span } => {
                    let k_ty = self.synth_dict_key(name);
                    let v_ty = self.synth_expr(value);
                    unified_key = Some(match unified_key {
                        None => k_ty,
                        Some(prev) => self.unify_collection_elem(name.span(), prev, k_ty),
                    });
                    unified_val = Some(match unified_val {
                        None => v_ty,
                        Some(prev) => self.unify_collection_elem(*span, prev, v_ty),
                    });
                }
                ObjectMember::Spread { span, .. } => {
                    if let Some(&sp_ty) = pre_spreads.get(&idx) {
                        if let Some((sp_k, sp_v)) = self
                            .prelude
                            .as_map(self.types, sp_ty)
                            .or_else(|| self.prelude.as_readonly_map(self.types, sp_ty))
                        {
                            unified_key = Some(match unified_key {
                                None => sp_k,
                                Some(prev) => self.unify_collection_elem(*span, prev, sp_k),
                            });
                            unified_val = Some(match unified_val {
                                None => sp_v,
                                Some(prev) => self.unify_collection_elem(*span, prev, sp_v),
                            });
                        }
                    }
                }
                _ => {}
            }
        }

        if had_spread_error {
            return self.record_node_type(expr.id, self.types.error());
        }

        let key_ty = unified_key.unwrap_or_else(|| self.types.error());
        let val_ty = unified_val.unwrap_or_else(|| self.types.error());
        let map_ty = if self.types.is_error(key_ty) || self.types.is_error(val_ty) {
            self.types.error()
        } else {
            self.prelude.map_ty(self.types, key_ty, val_ty)
        };
        let recorded = self.record_node_type(expr.id, map_ty);

        if let Some(exp_ty) = expected {
            self.state.infer.check_assignable(
                self.types,
                self.symbols,
                self.prelude,
                self.diagnostics,
                self.file_id,
                self.options.pointer_width,
                recorded,
                exp_ty,
                expr.span,
            );
        }
        recorded
    }

    /// Synthesizes the key type of a dictionary literal property (`"k"`, numeric literal, or `[expr]`).
    fn synth_dict_key(&mut self, name: &'ast PropertyName) -> TyId {
        match name {
            PropertyName::String(_) => self.types.string(),
            PropertyName::Numeric(lit) => match &lit.kind {
                LiteralKind::Integer(int_lit) => self.state.infer.fresh_int_literal(
                    self.types,
                    int_lit.value as i128,
                    lit.span,
                    NodeId::DUMMY,
                ),
                LiteralKind::Float(_) => self.types.f64(),
                _ => self.types.error(),
            },
            PropertyName::Computed(k_expr) => self.synth_expr(k_expr),
            PropertyName::Ident(_) => self.types.error(),
        }
    }

    /// Checks a dictionary literal property key against an expected `Map<K, V>` key type `exp_k`.
    fn check_dict_key_against(&mut self, name: &'ast PropertyName, exp_k: TyId) {
        match name {
            PropertyName::Computed(k_expr) => {
                self.check_expr(k_expr, exp_k);
            }
            PropertyName::String(_) | PropertyName::Numeric(_) => {
                let k_ty = self.synth_dict_key(name);
                self.state.infer.check_assignable(
                    self.types,
                    self.symbols,
                    self.prelude,
                    self.diagnostics,
                    self.file_id,
                    self.options.pointer_width,
                    k_ty,
                    exp_k,
                    name.span(),
                );
            }
            PropertyName::Ident(_) => {}
        }
    }
}

/// Returns `true` if `expr` requires downward contextual typing (literals, collections, lambdas, ternaries).
fn is_contextual_value_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Parenthesized(inner) => is_contextual_value_expr(inner),
        ExprKind::Literal(lit) => {
            matches!(lit.kind, LiteralKind::Integer(_) | LiteralKind::Float(_))
        }
        ExprKind::UnaryPrefix {
            op: PrefixUnaryOp::Minus,
            target,
        } => matches!(
            &target.kind,
            ExprKind::Literal(lit) if matches!(lit.kind, LiteralKind::Integer(_))
        ),
        ExprKind::Array(_) | ExprKind::Object(_) | ExprKind::ArrowFunction(_) => true,
        ExprKind::Ternary {
            then_expr,
            else_expr,
            ..
        } => is_contextual_value_expr(then_expr) || is_contextual_value_expr(else_expr),
        _ => false,
    }
}

/// Returns the identifier string of a [`MemberProperty`].
fn member_prop_name(prop: &MemberProperty) -> &str {
    match prop {
        MemberProperty::Ident(id) => id.as_str(),
        MemberProperty::Private(pid) => pid.as_str(),
    }
}

/// Unwraps parenthesized wrappers around an expression.
fn unwrap_parens(mut expr: &Expr) -> &Expr {
    while let ExprKind::Parenthesized(inner) = &expr.kind {
        expr = inner;
    }
    expr
}

/// Returns `true` if `expr` (ignoring parentheses) is a `null` literal.
fn is_null_literal(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Literal(lit) => matches!(lit.kind, LiteralKind::Null),
        ExprKind::Parenthesized(inner) => is_null_literal(inner),
        _ => false,
    }
}

/// Returns the integer value if `expr` (ignoring parentheses) is a direct positive or negated integer literal.
fn direct_int_literal_value(expr: &Expr) -> Option<i128> {
    match &expr.kind {
        ExprKind::Parenthesized(inner) => direct_int_literal_value(inner),
        ExprKind::Literal(lit) => match &lit.kind {
            LiteralKind::Integer(int_lit) => Some(int_lit.value as i128),
            _ => None,
        },
        ExprKind::UnaryPrefix {
            op: PrefixUnaryOp::Minus,
            target,
        } => match &target.kind {
            ExprKind::Literal(lit) => match &lit.kind {
                LiteralKind::Integer(int_lit) => (int_lit.value as i128).checked_neg(),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}
