// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Pass 3 (expressions): bidirectional expression type synthesis and contextual checking.

use std::collections::{HashMap, HashSet};

use incolith_ast::{
    Argument, ArrayElement, ArrowBody, ArrowFunctionExpr, AssignOp, BinaryOp, BindingTarget, Expr,
    ExprKind, LiteralKind, MemberProperty, NodeId, ObjectMember, ObjectMethod, PostfixUnaryOp,
    PrefixUnaryOp, PropertyName, ReturnType, SizeofTarget, Span, StructFieldInit,
    StructInstantiationExpr, TemplateStringPart,
};

use crate::check_stmt::{ClosureFrame, OwnerTypeInfo, Pass3Checker, ReturnMode};
use crate::diagnostic;
use crate::model::{CaptureInfo, CaptureMode, CaptureTarget, Resolution};
use crate::pattern::{collect_target_binding_names, BindingMode};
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
    NamespaceMember(SymbolId),
}

enum CallArgExpect {
    Exact(TyId),
    Array(TyId),
    QuestionOpt(TyId, TyId),
    ExtraSynth,
}

struct CalleeResolution {
    ty: TyId,
    type_params: Vec<SymbolId>,
    name: String,
}

impl<'a, 'ast> Pass3Checker<'a, 'ast> {
    /// Checks `expr` under an expected contextual type `expected`, returning its resolved type.
    pub(crate) fn check_expr(&mut self, expr: &'ast Expr, expected: TyId) -> TyId {
        if !self.enter_recursion(expr.span, "checking expression") {
            let err = self.types.error();
            self.record_node_type(expr.id, err);
            return err;
        }
        let ty = self.check_expr_inner(expr, expected);
        self.leave_recursion();
        ty
    }

    /// Inner implementation of [`Self::check_expr`] guarded by the recursion counter.
    fn check_expr_inner(&mut self, expr: &'ast Expr, expected: TyId) -> TyId {
        let expected = self.state.infer.resolve_shallow(self.types, expected);
        if expected.is_dummy() || self.types.is_error(expected) {
            return self.synth_expr_inner(expr);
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

        match &expr.kind {
            ExprKind::Ident(ident) => {
                let found = self.check_ident(expr, ident, Some(expected));
                self.record_node_type(expr.id, found);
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
                self.state.infer.resolve_shallow(self.types, found)
            }
            ExprKind::Member {
                target,
                property,
                is_optional,
            } => {
                let found = if *is_optional || contains_optional_chain_root(target) {
                    self.synth_optional_chain(expr)
                } else {
                    self.check_member(expr, target, property, Some(expected))
                };
                self.record_node_type(expr.id, found);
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
                self.state.infer.resolve_shallow(self.types, found)
            }
            ExprKind::Call {
                callee,
                type_arguments,
                args,
            } => {
                let found = if contains_optional_chain_root(callee) {
                    self.synth_optional_chain(expr)
                } else {
                    self.check_call(
                        expr,
                        callee,
                        type_arguments.as_deref(),
                        args,
                        Some(expected),
                    )
                };
                self.record_node_type(expr.id, found);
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
                self.state.infer.resolve_shallow(self.types, found)
            }
            ExprKind::New {
                callee,
                type_arguments,
                args,
            } => {
                let found = self.check_new(
                    expr,
                    callee,
                    type_arguments.as_deref(),
                    args.as_deref(),
                    Some(expected),
                );
                self.record_node_type(expr.id, found);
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
                self.state.infer.resolve_shallow(self.types, found)
            }
            ExprKind::StructInstantiation(si) => {
                let found = self.check_struct_instantiation(expr, si, Some(expected));
                self.record_node_type(expr.id, found);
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
                self.state.infer.resolve_shallow(self.types, found)
            }
            ExprKind::ArrowFunction(arrow) => {
                let found = self.check_arrow_function(expr, arrow, Some(expected));
                self.record_node_type(expr.id, found);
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
                self.state.infer.resolve_shallow(self.types, found)
            }
            ExprKind::UnaryPrefix {
                op: PrefixUnaryOp::Await,
                target,
            } => {
                let found = self.check_await(expr, target, Some(expected));
                self.record_node_type(expr.id, found)
            }
            ExprKind::UnaryPrefix {
                op: PrefixUnaryOp::Spawn,
                target,
            } => {
                let found = self.check_spawn(expr, target, Some(expected));
                self.record_node_type(expr.id, found)
            }
            ExprKind::Unsafe(block) => {
                let found = self.check_unsafe_expr(block, Some(expected));
                self.record_node_type(expr.id, found);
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
                self.state.infer.resolve_shallow(self.types, found)
            }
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
                    let found = self.synth_expr_inner(expr);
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
            ExprKind::Binary {
                op: BinaryOp::NullCoalescing,
                left,
                right,
            } => {
                let ty = self.check_null_coalescing(expr, left, right, Some(expected));
                self.record_node_type(expr.id, ty)
            }
            ExprKind::Switch { target, arms } => {
                self.check_switch_expr(expr, target, arms, Some(expected))
            }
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
                let (true_env, false_env) = self.eval_condition(condition);
                self.state.flow = true_env;
                let t1 = self.check_expr(then_expr, expected);
                let then_exit = self.state.flow.clone();
                self.state.flow = false_env;
                let t2 = self.check_expr(else_expr, expected);
                let else_exit = self.state.flow.clone();
                self.state.flow = crate::flow::FlowEnv::join(&then_exit, &else_exit);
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
                    let found = self.synth_expr_inner(expr);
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
                let found = self.synth_expr_inner(expr);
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
        if !self.enter_recursion(expr.span, "synthesizing expression") {
            let err = self.types.error();
            self.record_node_type(expr.id, err);
            return err;
        }
        let ty = self.synth_expr_inner(expr);
        self.leave_recursion();
        ty
    }

    /// Inner implementation of [`Self::synth_expr`] guarded by the recursion counter.
    fn synth_expr_inner(&mut self, expr: &'ast Expr) -> TyId {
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
            ExprKind::Ident(ident) => self.check_ident(expr, ident, None),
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
                        self.record_this_capture(expr.span);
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
            ExprKind::StructInstantiation(si) => self.check_struct_instantiation(expr, si, None),
            ExprKind::ArrowFunction(arrow) => self.check_arrow_function(expr, arrow, None),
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
                let target_ty = self.resolve_ast_type(ast_ty);
                self.module
                    .set_resolution(expr.id, Resolution::Type(target_ty));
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
                if *is_optional || contains_optional_chain_root(target) {
                    self.synth_optional_chain(expr)
                } else {
                    self.check_member(expr, target, property, None)
                }
            }
            ExprKind::Index {
                target,
                index,
                is_optional,
            } => {
                if *is_optional || contains_optional_chain_root(target) {
                    self.synth_optional_chain(expr)
                } else {
                    self.synth_index(expr, target, index)
                }
            }
            ExprKind::Call {
                callee,
                type_arguments,
                args,
            } => {
                if contains_optional_chain_root(callee) {
                    self.synth_optional_chain(expr)
                } else {
                    self.check_call(expr, callee, type_arguments.as_deref(), args, None)
                }
            }
            ExprKind::New {
                callee,
                type_arguments,
                args,
            } => self.check_new(
                expr,
                callee,
                type_arguments.as_deref(),
                args.as_deref(),
                None,
            ),
            ExprKind::Unsafe(block) => self.check_unsafe_expr(block, None),
            ExprKind::Switch { target, arms } => self.check_switch_expr(expr, target, arms, None),
            ExprKind::PredefinedTypeMember { ty, member } => {
                self.synth_predefined_type_member(expr, *ty, member)
            }
            ExprKind::Error => self.types.error(),
        };

        self.record_node_type(expr.id, ty)
    }

    /// Resolves a standalone identifier expression with optional contextual type `expected`.
    fn check_ident(
        &mut self,
        expr: &'ast Expr,
        ident: &incolith_ast::Ident,
        expected: Option<TyId>,
    ) -> TyId {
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
        self.resolve_value_symbol_ty(expr.id, sym_id, ident.span, ident.as_str(), true, expected)
    }

    /// Resolves the value type of `sym_id`, handling unit enum variants, generic function values, and captures.
    fn resolve_value_symbol_ty(
        &mut self,
        node_id: NodeId,
        sym_id: SymbolId,
        span: Span,
        name: &str,
        record_resolution: bool,
        expected: Option<TyId>,
    ) -> TyId {
        let kind = self.symbols.get(sym_id).kind.clone();
        match kind {
            SymbolKind::EnumVariant { payload_types, .. } => {
                if record_resolution {
                    self.module
                        .set_resolution(node_id, Resolution::EnumVariant(sym_id));
                }
                if !payload_types.is_empty() {
                    self.diagnostics.push(diagnostic::argument_count_mismatch(
                        self.file_id,
                        span,
                        format!(
                            "Enum variant `{}` requires {} argument(s)",
                            name,
                            payload_types.len()
                        ),
                    ));
                    return self.types.error();
                }
                self.instantiate_enum_variant(node_id, sym_id, None, expected, span)
            }
            SymbolKind::Function { type_params, .. } => {
                if record_resolution {
                    self.module
                        .set_resolution(node_id, Resolution::Symbol(sym_id));
                }
                self.ensure_fn_return_resolved(sym_id, span);
                let raw_ty = self
                    .symbols
                    .get(sym_id)
                    .ty
                    .unwrap_or_else(|| self.types.error());
                if type_params.is_empty() {
                    raw_ty
                } else {
                    self.instantiate_generic_fn_value(
                        node_id,
                        sym_id,
                        name,
                        &type_params,
                        raw_ty,
                        expected,
                        span,
                    )
                }
            }
            SymbolKind::Variable { .. } | SymbolKind::ExternVar { .. } => {
                if record_resolution {
                    self.module
                        .set_resolution(node_id, Resolution::Symbol(sym_id));
                }
                self.record_local_capture(sym_id, span);
                if self.state.flow.is_unassigned(sym_id) {
                    self.diagnostics.push(diagnostic::use_before_assignment(
                        self.file_id,
                        span,
                        name,
                    ));
                }
                if !self.state.suppress_flow_narrowing {
                    if let Some(narrowed) = self.state.flow.narrowed_type(sym_id) {
                        return self.state.infer.resolve_shallow(self.types, narrowed);
                    }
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
            SymbolKind::ModuleNamespace { .. } => {
                if record_resolution {
                    self.module
                        .set_resolution(node_id, Resolution::Symbol(sym_id));
                }
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    span,
                    format!("Module namespace `{}` cannot be used as a value", name),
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
                    Ty::Primitive(PrimitiveTy::Rawptr) => {
                        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                            self.file_id,
                            expr.span,
                            "Cannot dereference `rawptr`; cast to a concrete pointer type (e.g. `*int`) first",
                        ));
                        self.types.error()
                    }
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
            PrefixUnaryOp::Try => self.synth_try(expr, target),
            PrefixUnaryOp::Await => self.check_await(expr, target, None),
            PrefixUnaryOp::Spawn => self.check_spawn(expr, target, None),
            PrefixUnaryOp::Typeof => self.types.error(),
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
            PostfixUnaryOp::NonNull => self.synth_non_null(expr, target),
        }
    }

    /// Type-checks `try expr` against `Result<T, E>` and the enclosing function's return type.
    fn synth_try(&mut self, expr: &'ast Expr, target: &'ast Expr) -> TyId {
        if self.state.defer_depth > 0 {
            self.diagnostics.push(diagnostic::invalid_control_flow(
                self.file_id,
                expr.span,
                "Cannot use `try` inside a `defer` statement",
            ));
        }

        let raw_ty = self.synth_expr(target);
        let target_ty = self.state.infer.resolve_shallow(self.types, raw_ty);
        if self.types.is_error(target_ty) {
            return self.types.error();
        }

        let Some((ok_ty, err_ty)) = self.prelude.as_result(self.types, target_ty) else {
            let found = self.types.format_ty(target_ty, self.symbols);
            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                self.file_id,
                expr.span,
                format!(
                    "`try` operator requires a `Result<T, E>` operand, found `{}`",
                    found
                ),
            ));
            return self.types.error();
        };

        match self.state.ret_mode.clone() {
            ReturnMode::TopLevel => {
                self.diagnostics.push(diagnostic::invalid_control_flow(
                    self.file_id,
                    expr.span,
                    "`try` operator can only be used inside a function or method returning `Result<T, E>`",
                ));
            }
            ReturnMode::Explicit {
                expected,
                disallow_value,
            } => {
                if disallow_value {
                    self.diagnostics.push(diagnostic::invalid_control_flow(
                        self.file_id,
                        expr.span,
                        "`try` operator cannot be used inside a constructor or setter",
                    ));
                } else if !self.types.is_error(expected) {
                    // For `async` functions, `ReturnMode::Explicit.expected` is already unwrapped from `Promise<inner>`.
                    let enclosing_ret = expected;
                    if let Some((_, outer_err)) = self.prelude.as_result(self.types, enclosing_ret)
                    {
                        self.state.infer.check_assignable(
                            self.types,
                            self.symbols,
                            self.prelude,
                            self.diagnostics,
                            self.file_id,
                            self.options.pointer_width,
                            err_ty,
                            outer_err,
                            expr.span,
                        );
                    } else {
                        let exp_str = self.types.format_ty(expected, self.symbols);
                        let msg = if self.state.is_async {
                            format!(
                                "`try` operator requires enclosing `async` function to return `Promise<Result<_, E>>`, found `Promise<{}>`",
                                exp_str
                            )
                        } else {
                            format!(
                                "`try` operator requires enclosing function to return `Result<_, E>`, found `{}`",
                                exp_str
                            )
                        };
                        self.diagnostics.push(diagnostic::invalid_control_flow(
                            self.file_id,
                            expr.span,
                            msg,
                        ));
                    }
                }
            }
            ReturnMode::Infer { .. } => {
                let fresh_ok = self.state.infer.fresh_type_var(self.types, expr.span);
                let res_ty = self.prelude.result_ty(self.types, fresh_ok, err_ty);
                self.merge_inferred_return_ty(res_ty, expr.span);
            }
        }

        self.state.infer.resolve_shallow(self.types, ok_ty)
    }

    /// Type-checks `await expr`, validating `async` / top-level context and unwrapping `Promise<T>`.
    fn check_await(
        &mut self,
        expr: &'ast Expr,
        target: &'ast Expr,
        expected: Option<TyId>,
    ) -> TyId {
        if self.state.defer_depth > 0 {
            self.diagnostics.push(diagnostic::invalid_control_flow(
                self.file_id,
                expr.span,
                "Cannot use `await` inside a `defer` statement",
            ));
        } else if self.state.in_default_arg
            || (!self.state.is_async && !self.state.allow_top_level_await)
        {
            self.diagnostics.push(diagnostic::invalid_control_flow(
                self.file_id,
                expr.span,
                "`await` can only be used inside an `async` function or at module top level",
            ));
        }

        let resolved_expected = expected
            .map(|e| self.state.infer.resolve_shallow(self.types, e))
            .filter(|&e| !e.is_dummy() && !self.types.is_error(e));

        let raw_ty = if let Some(exp) = resolved_expected {
            let exp_promise = self.prelude.promise_ty(self.types, exp);
            self.check_await_target_with_context(target, exp_promise)
        } else {
            self.synth_expr(target)
        };
        let target_ty = self.state.infer.resolve_shallow(self.types, raw_ty);
        if self.types.is_error(target_ty) {
            return self.types.error();
        }

        let Some(inner) = self.prelude.as_promise(self.types, target_ty) else {
            let found = self.types.format_ty(target_ty, self.symbols);
            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                self.file_id,
                expr.span,
                format!("`await` operand must be a `Promise<T>`, found `{}`", found),
            ));
            return self.types.error();
        };

        if let Some(exp) = resolved_expected {
            self.state.infer.check_assignable(
                self.types,
                self.symbols,
                self.prelude,
                self.diagnostics,
                self.file_id,
                self.options.pointer_width,
                inner,
                exp,
                expr.span,
            );
        }
        self.state.infer.resolve_shallow(self.types, inner)
    }

    /// Propagates `Promise<expected>` only into nested `spawn(...)` operands to avoid duplicate `E2001`/`E2005` on non-Promises.
    fn check_await_target_with_context(&mut self, target: &'ast Expr, exp_promise: TyId) -> TyId {
        match &target.kind {
            ExprKind::Parenthesized(inner) => {
                let ty = self.check_await_target_with_context(inner, exp_promise);
                self.record_node_type(target.id, ty)
            }
            ExprKind::UnaryPrefix {
                op: PrefixUnaryOp::Spawn,
                target: spawn_target,
            } => {
                let ty = self.check_spawn(target, spawn_target, Some(exp_promise));
                self.record_node_type(target.id, ty)
            }
            _ => self.synth_expr(target),
        }
    }

    /// Type-checks `spawn expr`, requiring a zero-argument `() => T` operand and flattening `Promise<T>`.
    fn check_spawn(
        &mut self,
        expr: &'ast Expr,
        target: &'ast Expr,
        expected: Option<TyId>,
    ) -> TyId {
        let resolved_expected = expected
            .map(|e| self.state.infer.resolve_shallow(self.types, e))
            .filter(|&e| !e.is_dummy() && !self.types.is_error(e));

        let unwrapped = unwrap_parens(target);
        let raw_ty = if let (Some(exp), ExprKind::ArrowFunction(arrow)) =
            (resolved_expected, &unwrapped.kind)
        {
            if let Some(exp_inner) = self.prelude.as_promise(self.types, exp) {
                let expected_task_ret = if arrow.is_async { exp } else { exp_inner };
                let expected_fn_ty = self.types.intern_function(FunctionTy {
                    type_param_count: 0,
                    params: Vec::new(),
                    is_variadic: false,
                    ret: expected_task_ret,
                    type_predicate: None,
                });
                self.check_expr(target, expected_fn_ty)
            } else {
                self.synth_expr(target)
            }
        } else {
            self.synth_expr(target)
        };

        let target_ty = self.state.infer.resolve_shallow(self.types, raw_ty);
        if self.types.is_error(target_ty) {
            return self.types.error();
        }

        let fn_ty = match self.types.get(target_ty).clone() {
            Ty::Function(f) => f,
            _ => {
                let found = self.types.format_ty(target_ty, self.symbols);
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    expr.span,
                    format!(
                        "`spawn` operand must be a zero-argument function `() => T`, found `{}`",
                        found
                    ),
                ));
                return self.types.error();
            }
        };

        if fn_ty.type_param_count != 0 || !fn_ty.params.is_empty() || fn_ty.is_variadic {
            let found = self.types.format_ty(target_ty, self.symbols);
            self.diagnostics.push(diagnostic::argument_count_mismatch(
                self.file_id,
                expr.span,
                format!(
                    "`spawn` task function must take zero arguments `() => T`, found `{}`",
                    found
                ),
            ));
            return self.types.error();
        }

        // Flatten a single layer of `Promise<T>` returned by an `async` task closure or function.
        let inner = self
            .prelude
            .as_promise(self.types, fn_ty.ret)
            .unwrap_or(fn_ty.ret);
        let result_ty = self.prelude.promise_ty(self.types, inner);

        if let Some(exp) = resolved_expected {
            self.state.infer.check_assignable(
                self.types,
                self.symbols,
                self.prelude,
                self.diagnostics,
                self.file_id,
                self.options.pointer_width,
                result_ty,
                exp,
                expr.span,
            );
        }
        self.state.infer.resolve_shallow(self.types, result_ty)
    }

    /// Type-checks a postfix non-null assertion `expr!`, requiring an `Option<T>` operand.
    fn synth_non_null(&mut self, expr: &'ast Expr, target: &'ast Expr) -> TyId {
        let raw_ty = self.synth_expr(target);
        let ty = self.state.infer.resolve_shallow(self.types, raw_ty);
        if self.types.is_error(ty) {
            return self.types.error();
        }
        if let Some(inner) = self.prelude.as_option(self.types, ty) {
            inner
        } else {
            let found = self.types.format_ty(ty, self.symbols);
            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                self.file_id,
                expr.span,
                format!(
                    "Non-null assertion `!` requires an `Option<T>` operand, found `{}`",
                    found
                ),
            ));
            self.types.error()
        }
    }

    /// Type-checks the null-coalescing expression `left ?? right` with optional contextual type `expected`.
    fn check_null_coalescing(
        &mut self,
        expr: &'ast Expr,
        left: &'ast Expr,
        right: &'ast Expr,
        expected: Option<TyId>,
    ) -> TyId {
        if is_null_literal(left) {
            if let Some(exp_ty) = expected {
                let opt_ty = if self.prelude.as_option(self.types, exp_ty).is_some() {
                    exp_ty
                } else {
                    self.prelude.option_ty(self.types, exp_ty)
                };
                self.check_expr(left, opt_ty);
                self.check_expr(right, exp_ty);
                return self.state.infer.resolve_shallow(self.types, exp_ty);
            }
            if is_null_literal(right) {
                self.diagnostics
                    .push(diagnostic::cannot_infer_without_context(
                        self.file_id,
                        expr.span,
                        "Cannot infer type for `null ?? null` without type context",
                    ));
                return self.types.error();
            }
            let r_raw = self.synth_expr(right);
            let r_ty = self.state.infer.resolve_shallow(self.types, r_raw);
            if self.types.is_error(r_ty) {
                return self.types.error();
            }
            if r_ty == self.types.void() || r_ty == self.types.never() {
                self.diagnostics
                    .push(diagnostic::cannot_infer_without_context(
                        self.file_id,
                        expr.span,
                        "Cannot infer type for `null` left operand without type context",
                    ));
                return self.types.error();
            }
            let opt_ty = if self.prelude.as_option(self.types, r_ty).is_some() {
                r_ty
            } else {
                self.prelude.option_ty(self.types, r_ty)
            };
            self.check_expr(left, opt_ty);
            return r_ty;
        }

        let l_raw = self.synth_expr(left);
        let l_ty = self.state.infer.resolve_shallow(self.types, l_raw);
        if self.types.is_error(l_ty) {
            self.synth_expr(right);
            return self.types.error();
        }

        let Some(inner_t) = self.prelude.as_option(self.types, l_ty) else {
            let found = self.types.format_ty(l_ty, self.symbols);
            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                self.file_id,
                expr.span,
                format!(
                    "Null coalescing operator `??` requires an `Option<T>` left operand, found `{}`",
                    found
                ),
            ));
            self.synth_expr(right);
            return self.types.error();
        };

        if let Some(exp_ty) = expected {
            if let Some(exp_inner) = self.prelude.as_option(self.types, exp_ty) {
                // Support both `Option<Option<T>> ?? Option<T>` and chained `Option<T> ?? Option<T>`.
                let inner_matches_outer =
                    subtype::is_assignable(self.types, self.symbols, self.prelude, inner_t, exp_ty);
                if !inner_matches_outer {
                    self.state.infer.check_assignable(
                        self.types,
                        self.symbols,
                        self.prelude,
                        self.diagnostics,
                        self.file_id,
                        self.options.pointer_width,
                        inner_t,
                        exp_inner,
                        left.span,
                    );
                }
                self.check_expr(right, exp_ty);
                return self.state.infer.resolve_shallow(self.types, exp_ty);
            }
            self.state.infer.check_assignable(
                self.types,
                self.symbols,
                self.prelude,
                self.diagnostics,
                self.file_id,
                self.options.pointer_width,
                inner_t,
                exp_ty,
                left.span,
            );
            self.check_expr(right, exp_ty);
            return self.state.infer.resolve_shallow(self.types, exp_ty);
        }

        if is_null_literal(right) || is_bare_none_expr(right) {
            self.check_expr(right, l_ty);
            return self.state.infer.resolve_shallow(self.types, l_ty);
        }

        let r_needs_ctx = matches!(
            &unwrap_parens(right).kind,
            ExprKind::Array(elems) if elems.is_empty()
        ) || matches!(
            &unwrap_parens(right).kind,
            ExprKind::ArrowFunction(_) | ExprKind::Object(_) | ExprKind::StructInstantiation(_)
        );
        if r_needs_ctx {
            self.check_expr(right, inner_t);
            return self.state.infer.resolve_shallow(self.types, inner_t);
        }

        let r_raw = self.synth_expr(right);
        let r_ty = self.state.infer.resolve_shallow(self.types, r_raw);
        if self.types.is_error(r_ty) {
            return self.types.error();
        }
        if r_ty == self.types.never() {
            return self.state.infer.resolve_shallow(self.types, inner_t);
        }

        // Preserve `Option<T>` when chaining `Option<T> ?? Option<T>`.
        if let Some(r_inner) = self.prelude.as_option(self.types, r_ty) {
            let inner_is_opt = self.prelude.as_option(self.types, inner_t).is_some();
            if !inner_is_opt {
                let merged = self.merge_type_pair(inner_t, r_inner, expr.span);
                return self.prelude.option_ty(self.types, merged);
            }
        }

        self.merge_type_pair(inner_t, r_ty, expr.span)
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
        let is_direct_ident = matches!(unwrap_parens(target).kind, ExprKind::Ident(_));
        let prev_suppress = self.state.suppress_flow_narrowing;
        if is_direct_ident {
            self.state.suppress_flow_narrowing = true;
        }
        let target_ty = self.synth_expr(target);
        self.state.suppress_flow_narrowing = prev_suppress;

        // Taking a direct reference/address of a field inside a `#[repr(packed)]` struct is UB.
        if self.is_packed_struct_field_place(target) {
            self.diagnostics
                .push(diagnostic::invalid_extern_or_attribute(
                    self.file_id,
                    target.span,
                    "Cannot take reference or address of a field in a `#[repr(packed)]` struct",
                ));
            return self.record_node_type(expr.id, self.types.error());
        }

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

        let result_is_mut = if let Some(exp_ty) = expected {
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
                    if !is_const && is_direct_ident {
                        if let Some(sym_id) = self.narrowable_ident_symbol(target) {
                            self.state.flow.reset_narrowing(sym_id);
                        }
                    }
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
                    if !is_const && is_direct_ident {
                        if let Some(sym_id) = self.narrowable_ident_symbol(target) {
                            self.state.flow.reset_narrowing(sym_id);
                        }
                    }
                    return self.record_node_type(expr.id, exp_ty);
                }
                _ => is_mutable,
            }
        } else {
            is_mutable
        };

        if result_is_mut && is_direct_ident {
            if let Some(sym_id) = self.narrowable_ident_symbol(target) {
                self.state.flow.reset_narrowing(sym_id);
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
                if l == self.types.rawptr() || r == self.types.rawptr() {
                    self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                        self.file_id,
                        expr.span,
                        "Cannot perform pointer arithmetic on `rawptr`; cast to a concrete pointer type first",
                    ));
                    return self.types.error();
                }
                if matches!(self.types.get(l), Ty::Pointer { .. }) {
                    let _ = self.state.infer.require_integer(
                        self.types,
                        self.symbols,
                        self.diagnostics,
                        self.file_id,
                        r,
                        right.span,
                        "+",
                    );
                    return l;
                }
                if matches!(self.types.get(r), Ty::Pointer { .. }) {
                    let _ = self.state.infer.require_integer(
                        self.types,
                        self.symbols,
                        self.diagnostics,
                        self.file_id,
                        l,
                        left.span,
                        "+",
                    );
                    return r;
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
            BinaryOp::Sub => {
                let l_raw = self.synth_expr(left);
                let r_raw = self.synth_expr(right);
                let l = self.state.infer.resolve_shallow(self.types, l_raw);
                let r = self.state.infer.resolve_shallow(self.types, r_raw);
                if self.types.is_error(l) || self.types.is_error(r) {
                    return self.types.error();
                }
                if l == self.types.rawptr() || r == self.types.rawptr() {
                    self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                        self.file_id,
                        expr.span,
                        "Cannot perform pointer arithmetic on `rawptr`; cast to a concrete pointer type first",
                    ));
                    return self.types.error();
                }
                if let Ty::Pointer { elem: l_elem, .. } = self.types.get(l).clone() {
                    if let Ty::Pointer { elem: r_elem, .. } = self.types.get(r).clone() {
                        if l_elem != r_elem {
                            let l_str = self.types.format_ty(l, self.symbols);
                            let r_str = self.types.format_ty(r, self.symbols);
                            self.diagnostics.push(diagnostic::type_mismatch(
                                self.file_id,
                                expr.span,
                                &l_str,
                                &r_str,
                            ));
                            return self.types.error();
                        }
                        return self.types.isize();
                    }
                    let _ = self.state.infer.require_integer(
                        self.types,
                        self.symbols,
                        self.diagnostics,
                        self.file_id,
                        r,
                        right.span,
                        "-",
                    );
                    return l;
                }
                if matches!(self.types.get(r), Ty::Pointer { .. }) {
                    self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                        self.file_id,
                        expr.span,
                        "Cannot subtract a pointer from a non-pointer value",
                    ));
                    return self.types.error();
                }
                self.unify_numeric_binary(expr.span, l, r, "-")
            }
            BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem | BinaryOp::Pow => {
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
                    let ptr_cmp_ok = match (self.types.get(l_res), self.types.get(r_res)) {
                        (Ty::Pointer { elem: a, .. }, Ty::Pointer { elem: b, .. }) => a == b,
                        (
                            Ty::Primitive(PrimitiveTy::Rawptr),
                            Ty::Primitive(PrimitiveTy::Rawptr),
                        ) => true,
                        _ => false,
                    };
                    if !ptr_cmp_ok {
                        let l_ok = matches!(
                            self.types.get(l_res),
                            Ty::Primitive(p) if p.is_numeric() || *p == PrimitiveTy::Char
                        ) || matches!(
                            self.types.get(l_res),
                            Ty::IntLiteral(_) | Ty::TypeVar(_)
                        );
                        let r_ok = matches!(
                            self.types.get(r_res),
                            Ty::Primitive(p) if p.is_numeric() || *p == PrimitiveTy::Char
                        ) || matches!(
                            self.types.get(r_res),
                            Ty::IntLiteral(_) | Ty::TypeVar(_)
                        );
                        if !l_ok || !r_ok {
                            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                                self.file_id,
                                expr.span,
                                format!(
                                    "Relational operator `{}` requires numeric, `char`, or matching pointer operands",
                                    op.as_str()
                                ),
                            ));
                        } else {
                            let _ = self.unify_resolved_pair(expr.span, l_res, r_res);
                        }
                    }
                }
                self.types.bool()
            }
            BinaryOp::Eq | BinaryOp::Ne => {
                self.check_equality_binary(expr.span, left, right);
                self.types.bool()
            }
            BinaryOp::LogicalAnd | BinaryOp::LogicalOr => {
                let (true_env, false_env) = self.eval_condition(expr);
                self.state.flow = crate::flow::FlowEnv::join(&true_env, &false_env);
                self.types.bool()
            }
            BinaryOp::NullCoalescing => self.check_null_coalescing(expr, left, right, None),
        }
    }

    /// Evaluates a boolean condition expression and derives narrowed `(true_env, false_env)` flow states.
    pub(crate) fn eval_condition(
        &mut self,
        cond: &'ast Expr,
    ) -> (crate::flow::FlowEnv, crate::flow::FlowEnv) {
        match &cond.kind {
            ExprKind::Parenthesized(inner) => {
                let (t, f) = self.eval_condition(inner);
                self.record_node_type(cond.id, self.types.bool());
                (t, f)
            }
            ExprKind::UnaryPrefix {
                op: PrefixUnaryOp::Not,
                target,
            } => {
                let (t, f) = self.eval_condition(target);
                self.record_node_type(cond.id, self.types.bool());
                (f, t)
            }
            ExprKind::Binary {
                op: BinaryOp::LogicalAnd,
                left,
                right,
            } => {
                let (l_true, l_false) = self.eval_condition(left);
                self.state.flow = l_true;
                let (r_true, r_false) = self.eval_condition(right);
                let false_env = crate::flow::FlowEnv::join(&l_false, &r_false);
                self.state.flow = crate::flow::FlowEnv::join(&r_true, &false_env);
                self.record_node_type(cond.id, self.types.bool());
                (r_true, false_env)
            }
            ExprKind::Binary {
                op: BinaryOp::LogicalOr,
                left,
                right,
            } => {
                let (l_true, l_false) = self.eval_condition(left);
                self.state.flow = l_false;
                let (r_true, r_false) = self.eval_condition(right);
                let true_env = crate::flow::FlowEnv::join(&l_true, &r_true);
                self.state.flow = crate::flow::FlowEnv::join(&true_env, &r_false);
                self.record_node_type(cond.id, self.types.bool());
                (true_env, r_false)
            }
            _ => {
                let bool_ty = self.types.bool();
                self.check_expr(cond, bool_ty);
                let base = self.state.flow.clone();
                let mut true_env = base.clone();
                let mut false_env = base;

                match &cond.kind {
                    ExprKind::Binary {
                        op: op @ (BinaryOp::Eq | BinaryOp::Ne),
                        left,
                        right,
                    } => {
                        let candidate =
                            if is_null_literal(right) || self.is_unshadowed_none_expr(right) {
                                Some(left.as_ref())
                            } else if is_null_literal(left) || self.is_unshadowed_none_expr(left) {
                                Some(right.as_ref())
                            } else {
                                None
                            };
                        if let Some(target_expr) = candidate {
                            if let Some(sym_id) = self.narrowable_ident_symbol(target_expr) {
                                if let Some(decl_ty) = self.symbols.get(sym_id).ty {
                                    let resolved_decl =
                                        self.state.infer.resolve_shallow(self.types, decl_ty);
                                    if let Some(inner_ty) =
                                        self.prelude.as_option(self.types, resolved_decl)
                                    {
                                        if *op == BinaryOp::Ne {
                                            true_env.narrow(sym_id, inner_ty);
                                        } else {
                                            false_env.narrow(sym_id, inner_ty);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    ExprKind::TypeTest { expr: inner, .. } => {
                        if let Some(Resolution::Type(target_ty)) = self.module.resolution(cond.id) {
                            if !self.types.is_error(target_ty) {
                                if let Some(sym_id) = self.narrowable_ident_symbol(inner) {
                                    true_env.narrow(sym_id, target_ty);
                                }
                            }
                        }
                    }
                    ExprKind::Call { args, .. } => {
                        if let Some(&(param_idx, target_ty)) =
                            self.state.call_type_predicates.get(&cond.id)
                        {
                            if !self.types.is_error(target_ty) {
                                if let Some(arg) = args.get(param_idx) {
                                    if let Some(sym_id) = self.narrowable_ident_symbol(&arg.expr) {
                                        true_env.narrow(sym_id, target_ty);
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }

                (true_env, false_env)
            }
        }
    }

    /// Returns the local variable or parameter [`SymbolId`] if `expr` is eligible for flow narrowing.
    fn narrowable_ident_symbol(&self, expr: &'ast Expr) -> Option<SymbolId> {
        let inner = unwrap_parens(expr);
        if !matches!(inner.kind, ExprKind::Ident(_)) {
            return None;
        }
        let Some(Resolution::Symbol(sym_id)) = self.module.resolution(inner.id) else {
            return None;
        };
        match self.symbols.get(sym_id).kind {
            SymbolKind::Variable {
                binding:
                    BindingKind::Let
                    | BindingKind::Const
                    | BindingKind::Using
                    | BindingKind::Param
                    | BindingKind::RestParam,
                is_global: false,
            } => Some(sym_id),
            _ => None,
        }
    }

    /// Returns `true` if `expr` is an unshadowed `None` or `Option.None` reference.
    fn is_unshadowed_none_expr(&self, expr: &'ast Expr) -> bool {
        if !is_bare_none_expr(expr) {
            return false;
        }
        match unwrap_parens(expr).kind {
            ExprKind::Ident(_) => self
                .symbols
                .lookup(self.state.current_scope, "None")
                .is_some_and(|sym| {
                    matches!(self.symbols.get(sym).kind, SymbolKind::EnumVariant { .. })
                }),
            _ => true,
        }
    }

    /// Checks equality (`==` / `!=`) operands including `null` and class hierarchy pairs.
    fn check_equality_binary(&mut self, span: Span, left: &'ast Expr, right: &'ast Expr) {
        let is_left_null = is_null_literal(left) || self.is_unshadowed_none_expr(left);
        let is_right_null = is_null_literal(right) || self.is_unshadowed_none_expr(right);

        if is_left_null && is_right_null {
            self.diagnostics
                .push(diagnostic::cannot_infer_without_context(
                    self.file_id,
                    span,
                    "Cannot compare `null` or `None` without type context",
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
                    if lhs_res == self.types.rawptr() {
                        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                            self.file_id,
                            expr.span,
                            "Cannot perform pointer arithmetic on `rawptr`; cast to a concrete pointer type first",
                        ));
                        self.synth_expr(value);
                    } else if matches!(self.types.get(lhs_res), Ty::Pointer { .. }) {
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
                    } else if lhs_res == self.types.string() {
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
                BinaryOp::Sub => {
                    let lhs_res = self.state.infer.resolve_shallow(self.types, lhs_ty);
                    if lhs_res == self.types.rawptr() {
                        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                            self.file_id,
                            expr.span,
                            "Cannot perform pointer arithmetic on `rawptr`; cast to a concrete pointer type first",
                        ));
                        self.synth_expr(value);
                    } else if matches!(self.types.get(lhs_res), Ty::Pointer { .. }) {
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
                    } else {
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
                }
                BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem | BinaryOp::Pow => {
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

        // Update definite-assignment and narrowing state on direct variable assignment.
        let target_inner = unwrap_parens(target);
        if matches!(target_inner.kind, ExprKind::Ident(_)) {
            if let Some(Resolution::Symbol(sym_id)) = self.module.resolution(target_inner.id) {
                if op == AssignOp::Assign {
                    self.state.flow.mark_assigned(sym_id);
                    if let Some(narrowed_ty) = self.state.flow.narrowed_type(sym_id) {
                        let rhs_ty = self
                            .module
                            .node_type(value.id)
                            .map(|t| self.state.infer.resolve_shallow(self.types, t));
                        let keep_narrow = rhs_ty.is_some_and(|rt| {
                            !is_null_literal(value)
                                && !self.is_unshadowed_none_expr(value)
                                && subtype::is_assignable(
                                    self.types,
                                    self.symbols,
                                    self.prelude,
                                    rt,
                                    narrowed_ty,
                                )
                        });
                        if !keep_narrow {
                            self.state.flow.reset_narrowing(sym_id);
                        }
                    }
                } else if self.state.flow.narrowed_type(sym_id).is_some() {
                    if let Some(decl_ty) = self.symbols.get(sym_id).ty {
                        let resolved_lhs = self.state.infer.resolve_shallow(self.types, lhs_ty);
                        self.state.infer.check_assignable(
                            self.types,
                            self.symbols,
                            self.prelude,
                            self.diagnostics,
                            self.file_id,
                            self.options.pointer_width,
                            resolved_lhs,
                            decl_ty,
                            expr.span,
                        );
                    }
                }
            }
        }

        self.state.infer.resolve_shallow(self.types, lhs_ty)
    }

    /// Synthesizes the accepted value type for a write-position lvalue (supporting write-only setters and map keys).
    fn synth_lvalue_write_type(&mut self, target: &'ast Expr) -> TyId {
        let inner = unwrap_parens(target);
        let ty = match &inner.kind {
            ExprKind::Ident(ident) => {
                if let Some(err_ty) = self.check_forbidden_default_param_ident(ident) {
                    self.module.set_resolution(inner.id, Resolution::Error);
                    self.record_node_type(inner.id, err_ty)
                } else if let Some(sym_id) = self
                    .symbols
                    .lookup(self.state.current_scope, ident.as_str())
                {
                    self.module.set_span_symbol(ident.span, sym_id);
                    self.module
                        .set_resolution(inner.id, Resolution::Symbol(sym_id));
                    self.record_local_capture(sym_id, ident.span);
                    let decl_ty = self.ensure_var_or_field_typed(sym_id, ident.span);
                    let resolved = self.state.infer.resolve_shallow(self.types, decl_ty);
                    self.record_node_type(inner.id, resolved)
                } else {
                    self.diagnostics.push(diagnostic::undefined_symbol(
                        self.file_id,
                        ident.span,
                        ident.as_str(),
                    ));
                    self.module.set_resolution(inner.id, Resolution::Error);
                    self.record_node_type(inner.id, self.types.error())
                }
            }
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
                Some(MemberAccessOutcome::NamespaceMember(sym_id)) => {
                    let prop_name = member_prop_name(property);
                    let ty = self.resolve_value_symbol_ty(
                        inner.id,
                        sym_id,
                        property.span(),
                        prop_name,
                        true,
                        None,
                    );
                    self.record_node_type(inner.id, ty)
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
        if contains_optional_chain_root(expr) {
            return Err(LvalueError::NotAssignable);
        }
        match &expr.kind {
            ExprKind::Parenthesized(inner) => {
                self.check_lvalue_access(inner, is_root, addressable_only)
            }
            ExprKind::This => {
                if is_root {
                    if addressable_only && self.state.is_immutable_struct_this() {
                        let msg = if self.state.in_struct_closure() {
                            "Cannot take mutable reference to `this` inside a closure in a `struct` method"
                        } else {
                            "Cannot take mutable reference to `this` inside an `async` method of a `struct`"
                        };
                        Err(LvalueError::Immutable(msg))
                    } else {
                        Err(LvalueError::NotAssignable)
                    }
                } else if self.state.is_immutable_struct_this() {
                    let msg = if self.state.in_struct_closure() {
                        "Cannot mutate `this` inside a closure in a `struct` method; `this` is captured as an immutable snapshot"
                    } else {
                        "Cannot mutate `this` inside an `async` method of a `struct`; `this` is captured as an immutable snapshot"
                    };
                    Err(LvalueError::Immutable(msg))
                } else {
                    Ok(true)
                }
            }
            ExprKind::Ident(_) => match self.module.resolution(expr.id) {
                Some(Resolution::Symbol(sym_id)) => {
                    if self.module.is_imported_binding(sym_id) {
                        return Ok(false);
                    }
                    match &self.symbols.get(sym_id).kind {
                        SymbolKind::Variable { binding, .. } => match binding {
                            BindingKind::Const => Ok(false),
                            BindingKind::Using => {
                                if is_root {
                                    Err(LvalueError::Immutable(
                                        "Cannot assign to or mutate an immutable `using` resource binding",
                                    ))
                                } else {
                                    Err(LvalueError::Immutable(
                                        "Cannot mutate a field or element of an immutable `using` value",
                                    ))
                                }
                            }
                            BindingKind::Let | BindingKind::Param | BindingKind::RestParam => {
                                let is_const_ref = self.symbols.get(sym_id).ty.is_some_and(|ty| {
                                    matches!(
                                        self.types.get(ty),
                                        Ty::Reference { is_const: true, .. }
                                    )
                                });
                                Ok(!is_const_ref)
                            }
                        },
                        SymbolKind::ExternVar { is_const, .. } => Ok(!*is_const),
                        _ => Err(LvalueError::NotAssignable),
                    }
                }
                Some(Resolution::EnumVariant(_)) => Err(LvalueError::NotAssignable),
                Some(Resolution::Error) | None => Ok(true),
                _ => Err(LvalueError::NotAssignable),
            },
            ExprKind::Member {
                target: recv,
                is_optional: false,
                ..
            } => {
                // Imported namespace bindings (`Ns.counter`, `Ns.pt`) are read-only in importers.
                let is_module_ns = matches!(
                    self.module.resolution(recv.id),
                    Some(Resolution::Symbol(sym_id))
                        if matches!(
                            self.symbols.get(sym_id).kind,
                            SymbolKind::ModuleNamespace { .. }
                        )
                );
                if is_module_ns {
                    return match self.module.resolution(expr.id) {
                        Some(Resolution::Symbol(sym_id))
                            if matches!(
                                self.symbols.get(sym_id).kind,
                                SymbolKind::Variable { .. } | SymbolKind::ExternVar { .. }
                            ) =>
                        {
                            Ok(false)
                        }
                        _ => Err(LvalueError::NotAssignable),
                    };
                }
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
                        let in_ctor_on_this = !self.state.in_closure()
                            && self.state.owner_type.is_some_and(|o| {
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
        let (true_env, false_env) = self.eval_condition(condition);
        self.state.flow = true_env;
        let t_raw = self.synth_expr(then_expr);
        let then_exit = self.state.flow.clone();
        self.state.flow = false_env;
        let e_raw = self.synth_expr(else_expr);
        let else_exit = self.state.flow.clone();
        self.state.flow = crate::flow::FlowEnv::join(&then_exit, &else_exit);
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
        ast_ty: &'ast incolith_ast::Type,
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

    /// Resolves and checks a member access `target.property` (static, enum, namespace, nominal, anonymous struct, or map key).
    fn check_member(
        &mut self,
        expr: &'ast Expr,
        target: &'ast Expr,
        property: &MemberProperty,
        expected: Option<TyId>,
    ) -> TyId {
        // Handle `Enum.UnitVariant` and `Ns.Enum.UnitVariant` with optional contextual inference.
        if let Some(target_info) = self.try_lookup_enum_namespace_expr(target) {
            let v_name = member_prop_name(property);
            if let Some(v_sym) = self.symbols.lookup_member(target_info.enum_sym, v_name) {
                if let SymbolKind::EnumVariant { payload_types, .. } =
                    self.symbols.get(v_sym).kind.clone()
                {
                    if let Some((ns_expr, ns_id, ns_sym)) = target_info.ns_info {
                        self.module
                            .set_resolution(ns_expr.id, Resolution::Symbol(ns_sym));
                        self.module.set_span_symbol(ns_id.span, ns_sym);
                    }
                    self.module
                        .set_resolution(target.id, Resolution::Symbol(target_info.enum_sym));
                    if let Some(enum_span) = last_ident_or_member_span(target) {
                        self.module.set_span_symbol(enum_span, target_info.enum_sym);
                    }
                    self.module
                        .set_resolution(expr.id, Resolution::EnumVariant(v_sym));
                    self.module.set_span_symbol(property.span(), v_sym);
                    if !payload_types.is_empty() {
                        self.diagnostics.push(diagnostic::argument_count_mismatch(
                            self.file_id,
                            expr.span,
                            format!(
                                "Enum variant `{}.{}` requires {} argument(s)",
                                target_info.enum_label,
                                v_name,
                                payload_types.len()
                            ),
                        ));
                        let err_ty = self.types.error();
                        self.record_node_type(target.id, err_ty);
                        return err_ty;
                    }
                    let inst_ty =
                        self.instantiate_enum_variant(expr.id, v_sym, None, expected, expr.span);
                    self.record_node_type(target.id, inst_ty);
                    return inst_ty;
                }
            }
        }

        match self.resolve_member_access(expr, target, property) {
            Some(MemberAccessOutcome::Nominal(access)) => {
                let member_sym = access.resolved.symbol;
                let member_ty = self.finish_member_synth(expr, property, access);
                if let SymbolKind::Method { type_params, .. } = &self.symbols.get(member_sym).kind {
                    if !type_params.is_empty() {
                        self.diagnostics
                            .push(diagnostic::cannot_infer_without_context(
                                self.file_id,
                                expr.span,
                                format!(
                                    "Cannot reference generic method `{}` without calling it",
                                    member_prop_name(property)
                                ),
                            ));
                        return self.types.error();
                    }
                }
                member_ty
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
            Some(MemberAccessOutcome::NamespaceMember(sym_id)) => {
                let prop_name = member_prop_name(property);
                self.resolve_value_symbol_ty(
                    expr.id,
                    sym_id,
                    property.span(),
                    prop_name,
                    true,
                    expected,
                )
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
            self.record_this_capture(target.span);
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

        // Static / Enum variant / ModuleNamespace access `TypeName.member`, `Ns.member`, or `Ns.TypeName.member`.
        if let ExprKind::Ident(id) = &target.kind {
            if self.check_forbidden_default_param_ident(id).is_some() {
                return None;
            }
            if let Some(sym_id) = self.symbols.lookup(self.state.current_scope, id.as_str()) {
                if let SymbolKind::ModuleNamespace { export_scope, .. } =
                    self.symbols.get(sym_id).kind
                {
                    self.module
                        .set_resolution(target.id, Resolution::Symbol(sym_id));
                    self.module.set_span_symbol(id.span, sym_id);
                    let Some(member_sym) = self.symbols.lookup_local(export_scope, prop_name)
                    else {
                        self.diagnostics.push(diagnostic::undefined_member(
                            self.file_id,
                            property.span(),
                            id.as_str(),
                            prop_name,
                        ));
                        return None;
                    };
                    self.module.set_span_symbol(property.span(), member_sym);
                    return Some(MemberAccessOutcome::NamespaceMember(member_sym));
                }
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
        } else if let ExprKind::Member {
            target: ns_expr,
            property: MemberProperty::Ident(type_ident),
            is_optional: false,
        } = &target.kind
        {
            if let ExprKind::Ident(ns_ident) = &ns_expr.kind {
                if self.check_forbidden_default_param_ident(ns_ident).is_none() {
                    if let Some(ns_sym) = self
                        .symbols
                        .lookup(self.state.current_scope, ns_ident.as_str())
                    {
                        if let SymbolKind::ModuleNamespace { export_scope, .. } =
                            self.symbols.get(ns_sym).kind
                        {
                            if let Some(type_sym) =
                                self.symbols.lookup_local(export_scope, type_ident.as_str())
                            {
                                let is_type_ns = matches!(
                                    self.symbols.get(type_sym).kind,
                                    SymbolKind::Struct { .. }
                                        | SymbolKind::Class { .. }
                                        | SymbolKind::Enum { .. }
                                );
                                if is_type_ns {
                                    self.module
                                        .set_resolution(ns_expr.id, Resolution::Symbol(ns_sym));
                                    self.module.set_span_symbol(ns_ident.span, ns_sym);
                                    self.module
                                        .set_resolution(target.id, Resolution::Symbol(type_sym));
                                    self.module.set_span_symbol(type_ident.span, type_sym);
                                    let type_ty = self
                                        .symbols
                                        .get(type_sym)
                                        .ty
                                        .unwrap_or_else(|| self.types.error());
                                    self.record_node_type(target.id, type_ty);
                                    let type_label =
                                        format!("{}.{}", ns_ident.as_str(), type_ident.as_str());
                                    let Some(found) = subtype::lookup_static_member(
                                        self.types,
                                        self.symbols,
                                        type_sym,
                                        &[],
                                        prop_name,
                                    ) else {
                                        self.diagnostics.push(diagnostic::undefined_member(
                                            self.file_id,
                                            property.span(),
                                            &type_label,
                                            prop_name,
                                        ));
                                        return None;
                                    };
                                    if !found.is_static {
                                        self.diagnostics.push(
                                            diagnostic::invalid_cast_or_operator(
                                                self.file_id,
                                                expr.span,
                                                format!(
                                                    "Cannot access instance member `{}` directly on type `{}`",
                                                    prop_name, type_label
                                                ),
                                            ),
                                        );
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
                                    return Some(MemberAccessOutcome::Nominal(
                                        MemberAccessResult {
                                            resolved: found,
                                            recv_ty: None,
                                            is_super_or_static: true,
                                        },
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }

        // Instance member access `expr.member` (including anonymous structs and `Map<string, V>` dot keys).
        let recv_raw = self.synth_expr(target);
        let recv_ty = self.state.infer.resolve_shallow(self.types, recv_raw);
        self.resolve_member_on_recv_ty(recv_ty, property)
    }

    /// Resolves `property` on an already synthesized receiver type `recv_ty`.
    fn resolve_member_on_recv_ty(
        &mut self,
        recv_ty: TyId,
        property: &MemberProperty,
    ) -> Option<MemberAccessOutcome> {
        let prop_name = member_prop_name(property);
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
    pub(crate) fn check_symbol_visibility(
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
                    Err(ConstEvalError::LimitExceeded) => {
                        self.diagnostics.push(diagnostic::limit_exceeded(
                            self.file_id,
                            index.span,
                            format!(
                                "Maximum recursion depth ({}) exceeded while evaluating tuple index",
                                self.options.max_recursion_depth
                            ),
                        ));
                        self.types.error()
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
            Ty::Primitive(PrimitiveTy::Rawptr) => {
                self.synth_expr(index);
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    expr.span,
                    "Cannot index `rawptr`; cast to a concrete pointer type (e.g. `*int`) first",
                ));
                self.types.error()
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
    fn check_call(
        &mut self,
        expr: &'ast Expr,
        callee: &'ast Expr,
        type_arguments: Option<&'ast incolith_ast::TypeArguments>,
        args: &'ast [Argument],
        expected: Option<TyId>,
    ) -> TyId {
        // 1. `super(...)` constructor chaining call.
        if matches!(unwrap_parens(callee).kind, ExprKind::Super) {
            return self.check_super_ctor_call(expr, callee, args);
        }

        // 2. Enum variant payload construction `Variant(args...)` or `Enum.Variant(args...)`.
        if let Some(enum_res) =
            self.try_check_enum_variant_call(expr, callee, type_arguments, args, expected)
        {
            return enum_res;
        }

        let resolved_callee = self.synth_callee_for_call(callee);
        self.finish_call_with_callee(
            expr,
            callee,
            resolved_callee,
            type_arguments,
            args,
            expected,
        )
    }

    /// Completes call type-checking given an already resolved callee signature and generic metadata.
    fn finish_call_with_callee(
        &mut self,
        expr: &'ast Expr,
        callee: &'ast Expr,
        resolved_callee: CalleeResolution,
        type_arguments: Option<&'ast incolith_ast::TypeArguments>,
        args: &'ast [Argument],
        expected: Option<TyId>,
    ) -> TyId {
        let callee_ty = self
            .state
            .infer
            .resolve_shallow(self.types, resolved_callee.ty);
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

        // 3. Resolve explicit `<T, ...>` or allocate fresh `?T` inference variables for generic callees.
        if resolved_callee.type_params.is_empty() {
            if let Some(ta) = type_arguments {
                self.diagnostics.push(diagnostic::generic_argument_error(
                    self.file_id,
                    ta.span,
                    format!(
                        "`{}` is not generic and expects 0 type arguments, got {}",
                        resolved_callee.name,
                        ta.args.len()
                    ),
                ));
            }
        } else {
            let targs = if let Some(ta) = type_arguments {
                let resolved_targs = resolve_type_args_in_scope(
                    self.types,
                    self.symbols,
                    self.prelude,
                    self.module,
                    self.diagnostics,
                    self.const_exprs,
                    &self.global_const_int_values,
                    self.options,
                    self.file_id,
                    self.root_scope,
                    &resolved_callee.name,
                    &resolved_callee.type_params,
                    Some(ta.args.as_slice()),
                    ta.span,
                    self.state.current_scope,
                    self.state.owner_ctx,
                );
                self.module
                    .set_generic_instantiation(expr.id, resolved_targs.clone());
                self.state.infer.track_instantiation(expr.id);
                resolved_targs
            } else {
                let fresh_targs: Vec<TyId> = resolved_callee
                    .type_params
                    .iter()
                    .map(|_| self.state.infer.fresh_type_var(self.types, expr.span))
                    .collect();
                self.state
                    .infer
                    .defer_type_defaults(resolved_callee.type_params.clone(), fresh_targs.clone());
                self.module
                    .set_generic_instantiation(expr.id, fresh_targs.clone());
                self.state.infer.track_instantiation(expr.id);
                self.state.infer.defer_bound_check(
                    resolved_callee.name.clone(),
                    resolved_callee.type_params.clone(),
                    fresh_targs.clone(),
                    expr.span,
                );
                fresh_targs
            };

            let mut subst = HashMap::with_capacity(resolved_callee.type_params.len());
            for (&tp_id, &arg_ty) in resolved_callee.type_params.iter().zip(targs.iter()) {
                subst.insert(tp_id, arg_ty);
            }
            let sub_callee = substitute_type(self.types, callee_ty, &subst);
            if let Ty::Function(mut f) = self.types.get(sub_callee).clone() {
                f.type_param_count = 0;
                let inst_callee_ty = self.types.intern_function(f.clone());
                self.record_node_type(callee.id, inst_callee_ty);
                fn_ty = f;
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

        self.check_call_args_two_phase(expr.span, &fn_ty, args, None, expected);
        if let Some(pred) = &fn_ty.type_predicate {
            let resolved_target = self.state.infer.resolve_deep(self.types, pred.target_ty);
            self.state
                .call_type_predicates
                .insert(expr.id, (pred.param_index, resolved_target));
        }
        self.state.infer.resolve_deep(self.types, fn_ty.ret)
    }

    /// Type-checks an optional-chaining expression (`a?.b.c`, `a?.m()`, `a?.[i]`), flattening `Option<Option<T>>`.
    fn synth_optional_chain(&mut self, expr: &'ast Expr) -> TyId {
        let inner_ty = self.eval_optional_chain_step(expr);
        let res_ty = self.wrap_optional_chain_result(inner_ty);
        self.record_node_type(expr.id, res_ty)
    }

    /// Recursively evaluates a step in an unparenthesized optional chain, returning its raw non-propagated type.
    fn eval_optional_chain_step(&mut self, step: &'ast Expr) -> TyId {
        if !contains_optional_chain_root(step) {
            let raw = self.synth_expr(step);
            return self.state.infer.resolve_shallow(self.types, raw);
        }

        match &step.kind {
            ExprKind::Member {
                target,
                property,
                is_optional,
            } => {
                let base_ty = self.eval_optional_chain_step(target);
                let recv_ty = if *is_optional {
                    self.unwrap_optional_chain_receiver(base_ty, target.span, "?.")
                } else {
                    base_ty
                };
                let step_ty = match self.resolve_member_on_recv_ty(recv_ty, property) {
                    Some(MemberAccessOutcome::Nominal(access)) => {
                        let member_sym = access.resolved.symbol;
                        let member_ty = self.finish_member_synth(step, property, access);
                        if let SymbolKind::Method { type_params, .. } =
                            &self.symbols.get(member_sym).kind
                        {
                            if !type_params.is_empty() {
                                self.diagnostics
                                    .push(diagnostic::cannot_infer_without_context(
                                        self.file_id,
                                        step.span,
                                        format!(
                                        "Cannot reference generic method `{}` without calling it",
                                        member_prop_name(property)
                                    ),
                                    ));
                                self.types.error()
                            } else {
                                member_ty
                            }
                        } else {
                            member_ty
                        }
                    }
                    Some(MemberAccessOutcome::AnonField { idx, ty }) => {
                        self.module
                            .set_resolution(step.id, Resolution::AnonField(idx));
                        ty
                    }
                    Some(MemberAccessOutcome::AnonMethod { idx, ty }) => {
                        self.module
                            .set_resolution(step.id, Resolution::AnonMethod(idx));
                        ty
                    }
                    Some(MemberAccessOutcome::MapKey { val_ty }) => {
                        self.module.set_resolution(step.id, Resolution::MapKey);
                        self.prelude.option_ty(self.types, val_ty)
                    }
                    None => self.types.error(),
                    Some(MemberAccessOutcome::NamespaceMember(_)) => self.types.error(),
                };
                let wrapped = self.wrap_optional_chain_result(step_ty);
                self.record_node_type(step.id, wrapped);
                step_ty
            }
            ExprKind::Index {
                target,
                index,
                is_optional,
            } => {
                let base_ty = self.eval_optional_chain_step(target);
                let recv_ty = if *is_optional {
                    self.unwrap_optional_chain_receiver(base_ty, target.span, "?.[]")
                } else {
                    base_ty
                };
                let step_ty = self.synth_index_with_recv(step, recv_ty, index);
                let wrapped = self.wrap_optional_chain_result(step_ty);
                self.record_node_type(step.id, wrapped);
                step_ty
            }
            ExprKind::Call {
                callee,
                type_arguments,
                args,
            } => {
                let resolved_callee = match &callee.kind {
                    ExprKind::Member {
                        target,
                        property,
                        is_optional,
                    } => {
                        let prop_name = member_prop_name(property).to_string();
                        let base_ty = self.eval_optional_chain_step(target);
                        let recv_ty = if *is_optional {
                            self.unwrap_optional_chain_receiver(base_ty, target.span, "?.")
                        } else {
                            base_ty
                        };
                        let outcome = self.resolve_member_on_recv_ty(recv_ty, property);
                        self.resolve_callee_member_outcome(callee, property, prop_name, outcome)
                    }
                    _ => {
                        let callee_ty = self.eval_optional_chain_step(callee);
                        CalleeResolution {
                            ty: callee_ty,
                            type_params: Vec::new(),
                            name: "<optional call>".to_string(),
                        }
                    }
                };
                let ret_ty = self.finish_call_with_callee(
                    step,
                    callee,
                    resolved_callee,
                    type_arguments.as_deref(),
                    args,
                    None,
                );
                let wrapped = self.wrap_optional_chain_result(ret_ty);
                self.record_node_type(step.id, wrapped);
                ret_ty
            }
            _ => {
                let raw = self.synth_expr(step);
                self.state.infer.resolve_shallow(self.types, raw)
            }
        }
    }

    /// Converts a member lookup outcome for a call target into a [`CalleeResolution`].
    fn resolve_callee_member_outcome(
        &mut self,
        callee: &'ast Expr,
        property: &MemberProperty,
        prop_name: String,
        outcome: Option<MemberAccessOutcome>,
    ) -> CalleeResolution {
        match outcome {
            Some(MemberAccessOutcome::Nominal(access)) => {
                let member_sym = access.resolved.symbol;
                let ty = self.finish_member_synth(callee, property, access);
                self.record_node_type(callee.id, ty);
                let type_params = match &self.symbols.get(member_sym).kind {
                    SymbolKind::Method { type_params, .. }
                    | SymbolKind::Function { type_params, .. } => type_params.clone(),
                    _ => Vec::new(),
                };
                CalleeResolution {
                    ty,
                    type_params,
                    name: prop_name,
                }
            }
            Some(MemberAccessOutcome::AnonField { idx, ty }) => {
                self.module
                    .set_resolution(callee.id, Resolution::AnonField(idx));
                self.record_node_type(callee.id, ty);
                CalleeResolution {
                    ty,
                    type_params: Vec::new(),
                    name: prop_name,
                }
            }
            Some(MemberAccessOutcome::AnonMethod { idx, ty }) => {
                self.module
                    .set_resolution(callee.id, Resolution::AnonMethod(idx));
                self.record_node_type(callee.id, ty);
                CalleeResolution {
                    ty,
                    type_params: Vec::new(),
                    name: prop_name,
                }
            }
            Some(MemberAccessOutcome::MapKey { val_ty }) => {
                self.module.set_resolution(callee.id, Resolution::MapKey);
                let ty = self.prelude.option_ty(self.types, val_ty);
                self.record_node_type(callee.id, ty);
                CalleeResolution {
                    ty,
                    type_params: Vec::new(),
                    name: prop_name,
                }
            }
            Some(MemberAccessOutcome::NamespaceMember(sym_id)) => {
                let kind = self.symbols.get(sym_id).kind.clone();
                match kind {
                    SymbolKind::Function { type_params, .. } => {
                        self.module
                            .set_resolution(callee.id, Resolution::Symbol(sym_id));
                        self.ensure_fn_return_resolved(sym_id, callee.span);
                        let raw_ty = self
                            .symbols
                            .get(sym_id)
                            .ty
                            .unwrap_or_else(|| self.types.error());
                        self.record_node_type(callee.id, raw_ty);
                        CalleeResolution {
                            ty: raw_ty,
                            type_params,
                            name: prop_name,
                        }
                    }
                    SymbolKind::EnumVariant { .. } => {
                        self.module
                            .set_resolution(callee.id, Resolution::EnumVariant(sym_id));
                        CalleeResolution {
                            ty: self.types.error(),
                            type_params: Vec::new(),
                            name: prop_name,
                        }
                    }
                    _ => {
                        let ty = self.resolve_value_symbol_ty(
                            callee.id,
                            sym_id,
                            property.span(),
                            &prop_name,
                            true,
                            None,
                        );
                        self.record_node_type(callee.id, ty);
                        CalleeResolution {
                            ty,
                            type_params: Vec::new(),
                            name: prop_name,
                        }
                    }
                }
            }
            None => {
                let err_ty = self.types.error();
                self.record_node_type(callee.id, err_ty);
                CalleeResolution {
                    ty: err_ty,
                    type_params: Vec::new(),
                    name: prop_name,
                }
            }
        }
    }

    /// Unwraps an `Option<T>` receiver for an optional-chaining step, emitting `E2005` if non-optional.
    fn unwrap_optional_chain_receiver(&mut self, base_ty: TyId, span: Span, op_str: &str) -> TyId {
        let resolved = self.state.infer.resolve_shallow(self.types, base_ty);
        if self.types.is_error(resolved) {
            return self.types.error();
        }
        let unwrapped = match self.types.get(resolved) {
            Ty::Reference { elem, .. } => *elem,
            _ => resolved,
        };
        if let Some(inner) = self.prelude.as_option(self.types, unwrapped) {
            inner
        } else {
            let found = self.types.format_ty(resolved, self.symbols);
            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                self.file_id,
                span,
                format!(
                    "Optional chaining `{}` requires an `Option<T>` receiver, found `{}`",
                    op_str, found
                ),
            ));
            self.types.error()
        }
    }

    /// Wraps an optional-chaining result type in `Option<T>`, flattening nested `Option<Option<T>>`.
    fn wrap_optional_chain_result(&mut self, ty: TyId) -> TyId {
        let resolved = self.state.infer.resolve_shallow(self.types, ty);
        if self.types.is_error(resolved)
            || resolved == self.types.never()
            || self.prelude.as_option(self.types, resolved).is_some()
        {
            resolved
        } else {
            self.prelude.option_ty(self.types, resolved)
        }
    }

    /// Resolves a call target `callee` without triggering bare-value errors on generic functions or methods.
    fn synth_callee_for_call(&mut self, callee: &'ast Expr) -> CalleeResolution {
        match &callee.kind {
            ExprKind::Parenthesized(inner) => {
                let res = self.synth_callee_for_call(inner);
                self.record_node_type(callee.id, res.ty);
                res
            }
            ExprKind::Ident(ident) => {
                if let Some(err_ty) = self.check_forbidden_default_param_ident(ident) {
                    self.module.set_resolution(callee.id, Resolution::Error);
                    self.record_node_type(callee.id, err_ty);
                    return CalleeResolution {
                        ty: err_ty,
                        type_params: Vec::new(),
                        name: ident.as_str().to_string(),
                    };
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
                    self.module.set_resolution(callee.id, Resolution::Error);
                    let err_ty = self.types.error();
                    self.record_node_type(callee.id, err_ty);
                    return CalleeResolution {
                        ty: err_ty,
                        type_params: Vec::new(),
                        name: ident.as_str().to_string(),
                    };
                };
                self.module.set_span_symbol(ident.span, sym_id);
                let kind = self.symbols.get(sym_id).kind.clone();
                match kind {
                    SymbolKind::Function { type_params, .. } => {
                        self.module
                            .set_resolution(callee.id, Resolution::Symbol(sym_id));
                        self.ensure_fn_return_resolved(sym_id, callee.span);
                        let raw_ty = self
                            .symbols
                            .get(sym_id)
                            .ty
                            .unwrap_or_else(|| self.types.error());
                        self.record_node_type(callee.id, raw_ty);
                        CalleeResolution {
                            ty: raw_ty,
                            type_params,
                            name: ident.as_str().to_string(),
                        }
                    }
                    SymbolKind::EnumVariant { .. } => {
                        self.module
                            .set_resolution(callee.id, Resolution::EnumVariant(sym_id));
                        CalleeResolution {
                            ty: self.types.error(),
                            type_params: Vec::new(),
                            name: ident.as_str().to_string(),
                        }
                    }
                    _ => {
                        let ty = self.resolve_value_symbol_ty(
                            callee.id,
                            sym_id,
                            ident.span,
                            ident.as_str(),
                            true,
                            None,
                        );
                        self.record_node_type(callee.id, ty);
                        CalleeResolution {
                            ty,
                            type_params: Vec::new(),
                            name: ident.as_str().to_string(),
                        }
                    }
                }
            }
            ExprKind::Member {
                target,
                property,
                is_optional: false,
            } => {
                let prop_name = member_prop_name(property).to_string();
                let outcome = self.resolve_member_access(callee, target, property);
                self.resolve_callee_member_outcome(callee, property, prop_name, outcome)
            }
            _ => {
                let ty = self.synth_expr(callee);
                CalleeResolution {
                    ty,
                    type_params: Vec::new(),
                    name: "callee".to_string(),
                }
            }
        }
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
        if self.state.in_closure() {
            self.diagnostics.push(diagnostic::invalid_self_or_super(
                self.file_id,
                expr.span,
                "`super(...)` cannot be called inside an arrow function",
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
            self.check_call_args_two_phase(expr.span, &ctor_fn_ty, args, None, None);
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

    /// Checks a `new ClassName(...)` or `new StructName(...)` instantiation with generic argument inference.
    fn check_new(
        &mut self,
        expr: &'ast Expr,
        callee: &'ast Expr,
        type_arguments: Option<&'ast incolith_ast::TypeArguments>,
        args: Option<&'ast [Argument]>,
        expected: Option<TyId>,
    ) -> TyId {
        let args = args.unwrap_or(&[]);
        let (sym_id, target_name_str) = match &callee.kind {
            ExprKind::Ident(ident) => {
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
                (sym_id, ident.as_str().to_string())
            }
            ExprKind::Member {
                target: ns_expr,
                property: MemberProperty::Ident(type_ident),
                is_optional: false,
            } => {
                let ExprKind::Ident(ns_ident) = &ns_expr.kind else {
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
                let Some(ns_sym) = self
                    .symbols
                    .lookup(self.state.current_scope, ns_ident.as_str())
                else {
                    self.diagnostics.push(diagnostic::undefined_type(
                        self.file_id,
                        callee.span,
                        &format!("{}.{}", ns_ident.as_str(), type_ident.as_str()),
                    ));
                    for arg in args {
                        self.synth_expr(&arg.expr);
                    }
                    return self.types.error();
                };
                let SymbolKind::ModuleNamespace { export_scope, .. } =
                    self.symbols.get(ns_sym).kind
                else {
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
                self.module
                    .set_resolution(ns_expr.id, Resolution::Symbol(ns_sym));
                self.module.set_span_symbol(ns_ident.span, ns_sym);
                let Some(sym_id) = self.symbols.lookup_local(export_scope, type_ident.as_str())
                else {
                    self.diagnostics.push(diagnostic::undefined_type(
                        self.file_id,
                        callee.span,
                        &format!("{}.{}", ns_ident.as_str(), type_ident.as_str()),
                    ));
                    for arg in args {
                        self.synth_expr(&arg.expr);
                    }
                    return self.types.error();
                };
                self.module.set_span_symbol(type_ident.span, sym_id);
                (
                    sym_id,
                    format!("{}.{}", ns_ident.as_str(), type_ident.as_str()),
                )
            }
            _ => {
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    callee.span,
                    "`new` target must be a `class` or `struct` name",
                ));
                for arg in args {
                    self.synth_expr(&arg.expr);
                }
                return self.types.error();
            }
        };
        let target_name = target_name_str.as_str();
        self.module
            .set_resolution(callee.id, Resolution::Symbol(sym_id));

        if sym_id == self.prelude.promise {
            self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                self.file_id,
                expr.span,
                "Cannot instantiate `Promise<T>` directly with `new`; use an `async` function or `spawn`",
            ));
            for arg in args {
                self.synth_expr(&arg.expr);
            }
            return self.types.error();
        }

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
                    format!("`{}` is not a `class` or `struct`", target_name),
                ));
                for arg in args {
                    self.synth_expr(&arg.expr);
                }
                return self.types.error();
            }
        };

        let resolved_args = if type_params.is_empty() || type_arguments.is_some() {
            let resolved = resolve_type_args_in_scope(
                self.types,
                self.symbols,
                self.prelude,
                self.module,
                self.diagnostics,
                self.const_exprs,
                &self.global_const_int_values,
                self.options,
                self.file_id,
                self.root_scope,
                target_name,
                &type_params,
                type_arguments.map(|ta| ta.args.as_slice()),
                type_arguments.map_or(expr.span, |ta| ta.span),
                self.state.current_scope,
                self.state.owner_ctx,
            );
            if !resolved.is_empty() {
                self.module
                    .set_generic_instantiation(expr.id, resolved.clone());
                self.state.infer.track_instantiation(expr.id);
            }
            resolved
        } else {
            let fresh_args: Vec<TyId> = type_params
                .iter()
                .map(|_| self.state.infer.fresh_type_var(self.types, expr.span))
                .collect();
            self.state
                .infer
                .defer_type_defaults(type_params.clone(), fresh_args.clone());
            self.module
                .set_generic_instantiation(expr.id, fresh_args.clone());
            self.state.infer.track_instantiation(expr.id);
            self.state.infer.defer_bound_check(
                target_name,
                type_params.clone(),
                fresh_args.clone(),
                expr.span,
            );
            fresh_args
        };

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
                    self.check_call_args_two_phase(
                        expr.span,
                        &fn_ty,
                        args,
                        Some(instance_ty),
                        expected,
                    );
                }
                return self.state.infer.resolve_deep(self.types, instance_ty);
            }
            self.diagnostics.push(
                diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    expr.span,
                    format!(
                        "Struct `{}` does not define a `constructor`; use struct literal syntax `{} {{ ... }}` instead",
                        target_name,
                        target_name
                    ),
                ),
            );
            for arg in args {
                self.synth_expr(&arg.expr);
            }
            return self.state.infer.resolve_deep(self.types, instance_ty);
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
                self.check_call_args_two_phase(
                    expr.span,
                    &ctor_fn_ty,
                    args,
                    Some(instance_ty),
                    expected,
                );
            } else {
                self.module
                    .set_resolution(expr.id, Resolution::Symbol(sym_id));
                if !args.is_empty() {
                    self.diagnostics.push(diagnostic::argument_count_mismatch(
                        self.file_id,
                        expr.span,
                        format!(
                            "`new {}()` expects 0 arguments, got {}",
                            target_name,
                            args.len()
                        ),
                    ));
                    for arg in args {
                        self.synth_expr(&arg.expr);
                    }
                }
                if let Some(exp_ty) = expected {
                    if self
                        .state
                        .infer
                        .contains_unresolved_type_var(self.types, instance_ty)
                    {
                        let _ = self.state.infer.unify(
                            self.types,
                            self.symbols,
                            self.diagnostics,
                            self.file_id,
                            self.options.pointer_width,
                            instance_ty,
                            exp_ty,
                            expr.span,
                        );
                    }
                }
            }
        }

        self.state.infer.resolve_deep(self.types, instance_ty)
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

    /// Validates argument count and checks arguments in two phases: non-contextual/non-arrow args first,
    /// optional contextual unification on `result_ty.unwrap_or(fn_ty.ret)`, then deferred arrow/contextual args.
    fn check_call_args_two_phase(
        &mut self,
        call_span: Span,
        fn_ty: &FunctionTy,
        args: &'ast [Argument],
        result_ty: Option<TyId>,
        expected_ret: Option<TyId>,
    ) {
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

        let mut expectations = Vec::with_capacity(args.len());
        let mut arg_idx = 0;
        for param in fixed_params {
            if arg_idx >= args.len() {
                break;
            }
            let arg = &args[arg_idx];
            if arg.is_spread {
                expectations.push(CallArgExpect::Array(
                    self.prelude.array_ty(self.types, param.ty),
                ));
            } else if param.is_question_optional {
                if let Some(inner_ty) = self.prelude.as_option(self.types, param.ty) {
                    expectations.push(CallArgExpect::QuestionOpt(param.ty, inner_ty));
                } else {
                    expectations.push(CallArgExpect::Exact(param.ty));
                }
            } else {
                expectations.push(CallArgExpect::Exact(param.ty));
            }
            arg_idx += 1;
        }

        if has_rest {
            let rest_param = fn_ty.params.last().expect("has_rest implies non-empty");
            if rest_param.ty == self.prelude.va_list_ty {
                // C-compatible `...args: VaList` accepts arbitrary trailing FFI-safe arguments.
                for _ in &args[arg_idx..] {
                    expectations.push(CallArgExpect::ExtraSynth);
                }
            } else {
                let elem_ty = self
                    .prelude
                    .as_array(self.types, rest_param.ty)
                    .unwrap_or(rest_param.ty);
                for arg in &args[arg_idx..] {
                    if arg.is_spread {
                        expectations.push(CallArgExpect::Exact(rest_param.ty));
                    } else {
                        expectations.push(CallArgExpect::Exact(elem_ty));
                    }
                }
            }
        } else {
            for _ in &args[arg_idx..] {
                expectations.push(CallArgExpect::ExtraSynth);
            }
        }

        // Phase 1: check all non-deferred arguments first so type parameters resolve before lambdas.
        let mut deferred_indices = Vec::new();
        for (idx, (arg, expect)) in args.iter().zip(expectations.iter()).enumerate() {
            if !matches!(expect, CallArgExpect::ExtraSynth) && is_deferred_contextual_arg(&arg.expr)
            {
                deferred_indices.push(idx);
                continue;
            }
            self.check_single_call_arg(&arg.expr, expect);
        }

        // Phase 1.5: propagate expected return context ONLY for still-unresolved `?T` variables.
        let ret_target = result_ty.unwrap_or(fn_ty.ret);
        if let Some(exp_ty) = expected_ret {
            if self
                .state
                .infer
                .contains_unresolved_type_var(self.types, ret_target)
            {
                let _ = self.state.infer.unify(
                    self.types,
                    self.symbols,
                    self.diagnostics,
                    self.file_id,
                    self.options.pointer_width,
                    ret_target,
                    exp_ty,
                    call_span,
                );
            }
        }

        // Phase 2: check deferred arrow functions and contextual arguments with resolved parameter types.
        for idx in deferred_indices {
            self.check_single_call_arg(&args[idx].expr, &expectations[idx]);
        }

        // Phase 2.5: propagate expected return context if an unannotated arrow left any `?T` unresolved.
        if let Some(exp_ty) = expected_ret {
            if self
                .state
                .infer
                .contains_unresolved_type_var(self.types, ret_target)
            {
                let _ = self.state.infer.unify(
                    self.types,
                    self.symbols,
                    self.diagnostics,
                    self.file_id,
                    self.options.pointer_width,
                    ret_target,
                    exp_ty,
                    call_span,
                );
            }
        }
    }

    /// Checks a single call argument expression against its resolved [`CallArgExpect`].
    fn check_single_call_arg(&mut self, arg_expr: &'ast Expr, expect: &CallArgExpect) {
        match *expect {
            CallArgExpect::Exact(ty) => {
                let resolved = self.state.infer.resolve_deep(self.types, ty);
                self.check_expr(arg_expr, resolved);
            }
            CallArgExpect::Array(arr_ty) => {
                let resolved = self.state.infer.resolve_deep(self.types, arr_ty);
                self.check_expr(arg_expr, resolved);
            }
            CallArgExpect::QuestionOpt(opt_ty, inner_ty) => {
                let resolved_opt = self.state.infer.resolve_deep(self.types, opt_ty);
                let resolved_inner = self.state.infer.resolve_deep(self.types, inner_ty);
                self.check_question_optional_arg(arg_expr, resolved_opt, resolved_inner);
            }
            CallArgExpect::ExtraSynth => {
                self.synth_expr(arg_expr);
            }
        }
    }

    /// Type-checks a `Struct { field: val, ...spread }` literal with generic argument inference.
    fn check_struct_instantiation(
        &mut self,
        expr: &'ast Expr,
        si: &'ast StructInstantiationExpr,
        expected: Option<TyId>,
    ) -> TyId {
        let (ident, struct_sym) = match si.struct_name.parts.as_slice() {
            [single] => {
                let Some(sym_id) = self
                    .symbols
                    .lookup(self.state.current_scope, single.as_str())
                else {
                    self.diagnostics.push(diagnostic::undefined_type(
                        self.file_id,
                        single.span,
                        single.as_str(),
                    ));
                    return self.types.error();
                };
                (single, sym_id)
            }
            [ns_ident, type_ident] => {
                let Some(ns_sym) = self
                    .symbols
                    .lookup(self.state.current_scope, ns_ident.as_str())
                else {
                    self.diagnostics.push(diagnostic::undefined_type(
                        self.file_id,
                        si.struct_name.span,
                        &si.struct_name.to_string(),
                    ));
                    return self.types.error();
                };
                let SymbolKind::ModuleNamespace { export_scope, .. } =
                    self.symbols.get(ns_sym).kind
                else {
                    self.diagnostics.push(diagnostic::undefined_type(
                        self.file_id,
                        si.struct_name.span,
                        &si.struct_name.to_string(),
                    ));
                    return self.types.error();
                };
                self.module.set_span_symbol(ns_ident.span, ns_sym);
                let Some(sym_id) = self.symbols.lookup_local(export_scope, type_ident.as_str())
                else {
                    self.diagnostics.push(diagnostic::undefined_type(
                        self.file_id,
                        si.struct_name.span,
                        &si.struct_name.to_string(),
                    ));
                    return self.types.error();
                };
                (type_ident, sym_id)
            }
            _ => {
                self.diagnostics.push(diagnostic::undefined_type(
                    self.file_id,
                    si.struct_name.span,
                    &si.struct_name.to_string(),
                ));
                return self.types.error();
            }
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

        let resolved_args = if type_params.is_empty() || si.type_arguments.is_some() {
            let resolved = resolve_type_args_in_scope(
                self.types,
                self.symbols,
                self.prelude,
                self.module,
                self.diagnostics,
                self.const_exprs,
                &self.global_const_int_values,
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
            if !resolved.is_empty() {
                self.module
                    .set_generic_instantiation(expr.id, resolved.clone());
                self.state.infer.track_instantiation(expr.id);
            }
            resolved
        } else {
            let fresh_args: Vec<TyId> = type_params
                .iter()
                .map(|_| self.state.infer.fresh_type_var(self.types, expr.span))
                .collect();
            self.state
                .infer
                .defer_type_defaults(type_params.clone(), fresh_args.clone());
            self.module
                .set_generic_instantiation(expr.id, fresh_args.clone());
            self.state.infer.track_instantiation(expr.id);
            self.state.infer.defer_bound_check(
                ident.as_str(),
                type_params.clone(),
                fresh_args.clone(),
                expr.span,
            );
            fresh_args
        };

        let struct_ty = self.types.intern_named(struct_sym, resolved_args.clone());
        let mut provided: HashSet<String> = HashSet::new();
        let mut seen_spans: HashMap<String, Span> = HashMap::new();
        let mut has_spread = false;
        let mut deferred_fields: Vec<(&'ast Expr, TyId)> = Vec::new();

        // Phase 1: validate spreads, field existence/visibility, shorthands, and non-deferred field values.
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
                            if is_deferred_contextual_arg(val_expr) {
                                deferred_fields.push((val_expr, field_ty));
                            } else {
                                self.check_expr(val_expr, field_ty);
                            }
                        }
                        None => {
                            if self.check_forbidden_default_param_ident(name).is_some() {
                                // `E3001` already emitted for self/forward parameter reference.
                            } else if let Some(local_sym) =
                                self.symbols.lookup(self.state.current_scope, f_name)
                            {
                                self.module.set_span_symbol(name.span, local_sym);
                                let local_ty = self.resolve_value_symbol_ty(
                                    NodeId::DUMMY,
                                    local_sym,
                                    name.span,
                                    f_name,
                                    false,
                                    Some(field_ty),
                                );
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

        // Phase 1.5: propagate expected struct type context when any type parameter remains `?T`.
        if let Some(exp_ty) = expected {
            if self
                .state
                .infer
                .contains_unresolved_type_var(self.types, struct_ty)
            {
                let _ = self.state.infer.unify(
                    self.types,
                    self.symbols,
                    self.diagnostics,
                    self.file_id,
                    self.options.pointer_width,
                    struct_ty,
                    exp_ty,
                    expr.span,
                );
            }
        }

        // Phase 2: check deferred contextual fields (arrow functions, empty arrays, null).
        for (val_expr, raw_ft) in deferred_fields {
            let resolved_ft = self.state.infer.resolve_deep(self.types, raw_ft);
            self.check_expr(val_expr, resolved_ft);
        }

        let is_union = self
            .struct_reprs
            .get(&struct_sym)
            .is_some_and(|r| r.is_union);
        if is_union {
            if has_spread {
                self.diagnostics.push(diagnostic::invalid_extern_or_attribute(
                    self.file_id,
                    expr.span,
                    format!(
                        "Spread syntax is not allowed in `#[repr(union)]` struct `{}` initialization",
                        ident.as_str()
                    ),
                ));
            }
            if si.fields.len() != 1 {
                self.diagnostics
                    .push(diagnostic::invalid_extern_or_attribute(
                        self.file_id,
                        expr.span,
                        format!(
                            "Union struct `{}` must be initialized with exactly one field, got {}",
                            ident.as_str(),
                            si.fields.len()
                        ),
                    ));
            }
        } else if !has_spread {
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

        self.state.infer.resolve_deep(self.types, struct_ty)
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
        let mut cache: HashMap<SymbolId, Result<i128, ConstEvalError>> = self
            .global_const_int_values
            .iter()
            .map(|(&sym, &val)| (sym, Ok(val)))
            .collect();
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
            self.options.max_recursion_depth,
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
                let member_ty = self.check_member(inner, recv, property, None);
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
            self.diagnostics.push(diagnostic::error(
                crate::SemaErrorCode::InvalidObjectOrDictLiteral,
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
                        let expected_field = self.expected_anon_field_ty(expected, &key);
                        self.resolve_value_symbol_ty(
                            NodeId::DUMMY,
                            sym_id,
                            name.span,
                            &key,
                            false,
                            expected_field,
                        )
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
        let saved_closures = std::mem::take(&mut self.state.closure_stack);
        let saved_is_async = self.state.is_async;
        let saved_allow_top_level_await = self.state.allow_top_level_await;
        let saved_defer_depth = self.state.defer_depth;
        let saved_defer_loop_base = self.state.defer_loop_base;
        let saved_defer_label_base = self.state.defer_label_base;
        let saved_flow = std::mem::take(&mut self.state.flow);
        let saved_flow_targets = std::mem::take(&mut self.state.flow_targets);
        let saved_pending_label = self.state.pending_loop_label.take();
        let saved_call_preds = std::mem::take(&mut self.state.call_type_predicates);

        let fn_scope = self
            .symbols
            .create_scope(ScopeKind::Function(SymbolId::DUMMY), Some(saved_scope));
        self.module.record_scope_span(method.span, fn_scope);
        self.module.record_scope_span(method.body.span, fn_scope);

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
                    let mut names = Vec::new();
                    collect_target_binding_names(&p.target, &mut names);
                    for pname in names {
                        self.state.forbidden_default_params.insert(pname);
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
                self.state.current_scope = fn_scope;
                self.bind_destructuring_target(&param.target, param_ty, BindingMode::param(false));
                self.state.current_scope = saved_scope;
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
            Some(ReturnType::Type(ty_node)) => {
                let ty = self.resolve_ast_type(ty_node);
                if method.is_async
                    && !self.types.is_error(ty)
                    && self.prelude.as_promise(self.types, ty).is_none()
                {
                    let found = self.types.format_ty(ty, self.symbols);
                    self.diagnostics.push(
                        diagnostic::type_mismatch(self.file_id, ty_node.span, "Promise<T>", &found)
                            .with_hint(
                                "Explicit return type of an `async` method must be `Promise<T>`.",
                            ),
                    );
                    (Some(self.types.error()), None)
                } else {
                    (Some(ty), None)
                }
            }
            Some(ReturnType::Predicate(pred)) => {
                if method.is_async {
                    self.diagnostics.push(diagnostic::invalid_declaration(
                        self.file_id,
                        pred.span,
                        "`async` method cannot declare a type predicate return type",
                    ));
                    (Some(self.types.error()), None)
                } else {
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
            }
            None => (None, None),
        };

        let inner_explicit_ret = if method.is_async {
            explicit_ret.map(|t| {
                if self.types.is_error(t) {
                    t
                } else {
                    self.prelude
                        .as_promise(self.types, t)
                        .unwrap_or_else(|| self.types.error())
                }
            })
        } else {
            explicit_ret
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
        self.state.ret_mode = match inner_explicit_ret {
            Some(expected) => ReturnMode::Explicit {
                expected,
                disallow_value: false,
            },
            None => ReturnMode::Infer { inferred: None },
        };
        self.state.loop_depth = 0;
        self.state.in_default_arg = false;
        self.state.is_async = method.is_async;
        self.state.allow_top_level_await = false;
        self.state.defer_depth = 0;
        self.state.defer_loop_base = 0;
        self.state.defer_label_base = 0;

        self.check_block_stmts(&method.body, false);

        let ret_ty = match (&self.state.ret_mode, explicit_ret) {
            (_, Some(exp)) => exp,
            (ReturnMode::Infer { inferred }, None) => {
                let raw_ret = inferred.unwrap_or_else(|| self.types.void());
                let resolved_inner = self.state.infer.resolve_shallow(self.types, raw_ret);
                if method.is_async {
                    self.prelude.promise_ty(self.types, resolved_inner)
                } else {
                    resolved_inner
                }
            }
            _ => {
                if method.is_async {
                    let void_ty = self.types.void();
                    self.prelude.promise_ty(self.types, void_ty)
                } else {
                    self.types.void()
                }
            }
        };

        self.state.current_scope = saved_scope;
        self.state.owner_type = saved_owner_type;
        self.state.owner_ctx = saved_owner_ctx;
        self.state.ret_mode = saved_ret_mode;
        self.state.loop_depth = saved_loop_depth;
        self.state.labels = saved_labels;
        self.state.in_default_arg = saved_in_default_arg;
        self.state.forbidden_default_params = saved_forbidden_params;
        self.state.closure_stack = saved_closures;
        self.state.is_async = saved_is_async;
        self.state.allow_top_level_await = saved_allow_top_level_await;
        self.state.defer_depth = saved_defer_depth;
        self.state.defer_loop_base = saved_defer_loop_base;
        self.state.defer_label_base = saved_defer_label_base;
        self.state.flow = saved_flow;
        self.state.flow_targets = saved_flow_targets;
        self.state.pending_loop_label = saved_pending_label;
        self.state.call_type_predicates = saved_call_preds;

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

    /// Instantiates a generic or non-generic enum variant type, pre-unifying with `expected` if possible.
    fn instantiate_enum_variant(
        &mut self,
        node_id: NodeId,
        variant_sym: SymbolId,
        explicit_type_args: Option<&'ast incolith_ast::TypeArguments>,
        expected: Option<TyId>,
        span: Span,
    ) -> TyId {
        let SymbolKind::EnumVariant { parent_enum, .. } = self.symbols.get(variant_sym).kind else {
            return self.types.error();
        };
        let (enum_name, type_params) = {
            let sym = self.symbols.get(parent_enum);
            let tps = match &sym.kind {
                SymbolKind::Enum { type_params, .. } => type_params.clone(),
                _ => Vec::new(),
            };
            (sym.name.clone(), tps)
        };

        if type_params.is_empty() {
            if let Some(ta) = explicit_type_args {
                self.diagnostics.push(diagnostic::generic_argument_error(
                    self.file_id,
                    ta.span,
                    format!(
                        "Enum `{}` is not generic and expects 0 type arguments, got {}",
                        enum_name,
                        ta.args.len()
                    ),
                ));
            }
            return self
                .symbols
                .get(parent_enum)
                .ty
                .unwrap_or_else(|| self.types.error());
        }

        let targs = if let Some(ta) = explicit_type_args {
            let resolved = resolve_type_args_in_scope(
                self.types,
                self.symbols,
                self.prelude,
                self.module,
                self.diagnostics,
                self.const_exprs,
                &self.global_const_int_values,
                self.options,
                self.file_id,
                self.root_scope,
                &enum_name,
                &type_params,
                Some(ta.args.as_slice()),
                ta.span,
                self.state.current_scope,
                self.state.owner_ctx,
            );
            self.module
                .set_generic_instantiation(node_id, resolved.clone());
            self.state.infer.track_instantiation(node_id);
            resolved
        } else {
            let fresh_args: Vec<TyId> = type_params
                .iter()
                .map(|_| self.state.infer.fresh_type_var(self.types, span))
                .collect();
            self.state
                .infer
                .defer_type_defaults(type_params.clone(), fresh_args.clone());
            self.module
                .set_generic_instantiation(node_id, fresh_args.clone());
            self.state.infer.track_instantiation(node_id);
            self.state.infer.defer_bound_check(
                enum_name,
                type_params.clone(),
                fresh_args.clone(),
                span,
            );
            fresh_args
        };

        let inst_ty = self.types.intern_named(parent_enum, targs.clone());
        if explicit_type_args.is_none() {
            if let Some(exp_ty) = expected {
                let resolved_exp = self.state.infer.resolve_shallow(self.types, exp_ty);
                if let Ty::Named {
                    symbol: exp_sym,
                    type_args: exp_args,
                } = self.types.get(resolved_exp).clone()
                {
                    if exp_sym == parent_enum && exp_args.len() == targs.len() {
                        for (&targ, &exp_arg) in targs.iter().zip(exp_args.iter()) {
                            let _ = self.state.infer.unify(
                                self.types,
                                self.symbols,
                                self.diagnostics,
                                self.file_id,
                                self.options.pointer_width,
                                targ,
                                exp_arg,
                                span,
                            );
                        }
                    }
                }
            }
        }
        self.state.infer.resolve_deep(self.types, inst_ty)
    }

    /// Type-checks `Variant(args...)` or `Enum.Variant(args...)` with generic argument inference.
    fn try_check_enum_variant_call(
        &mut self,
        expr: &'ast Expr,
        callee: &'ast Expr,
        type_arguments: Option<&'ast incolith_ast::TypeArguments>,
        args: &'ast [Argument],
        expected: Option<TyId>,
    ) -> Option<TyId> {
        let inner_callee = unwrap_parens(callee);
        let (enum_sym, v_sym, display_name, target_id_opt) = match &inner_callee.kind {
            ExprKind::Ident(id) => {
                if self.check_forbidden_default_param_ident(id).is_some() {
                    return None;
                }
                let sym = self.symbols.lookup(self.state.current_scope, id.as_str())?;
                if let SymbolKind::EnumVariant { parent_enum, .. } = self.symbols.get(sym).kind {
                    self.module.set_span_symbol(id.span, sym);
                    (parent_enum, sym, id.as_str().to_string(), None)
                } else {
                    return None;
                }
            }
            ExprKind::Member {
                target,
                property,
                is_optional: false,
            } => {
                let target_info = self.try_lookup_enum_namespace_expr(target)?;
                let v_name = member_prop_name(property);
                let v_sym = self.symbols.lookup_member(target_info.enum_sym, v_name)?;
                if !matches!(self.symbols.get(v_sym).kind, SymbolKind::EnumVariant { .. }) {
                    return None;
                }
                if let Some((ns_expr, ns_id, ns_sym)) = target_info.ns_info {
                    self.module
                        .set_resolution(ns_expr.id, Resolution::Symbol(ns_sym));
                    self.module.set_span_symbol(ns_id.span, ns_sym);
                }
                self.module
                    .set_resolution(target.id, Resolution::Symbol(target_info.enum_sym));
                if let Some(enum_span) = last_ident_or_member_span(target) {
                    self.module.set_span_symbol(enum_span, target_info.enum_sym);
                }
                self.module.set_span_symbol(property.span(), v_sym);
                (
                    target_info.enum_sym,
                    v_sym,
                    format!("{}.{}", target_info.enum_label, v_name),
                    Some(target.id),
                )
            }
            _ => return None,
        };

        self.module
            .set_resolution(callee.id, Resolution::EnumVariant(v_sym));
        let inst_enum_ty =
            self.instantiate_enum_variant(expr.id, v_sym, type_arguments, expected, expr.span);
        if let Some(tid) = target_id_opt {
            self.record_node_type(tid, inst_enum_ty);
        }
        self.record_node_type(callee.id, inst_enum_ty);

        let payload_types = match &self.symbols.get(v_sym).kind {
            SymbolKind::EnumVariant { payload_types, .. } => payload_types.clone(),
            _ => Vec::new(),
        };
        let type_params = match &self.symbols.get(enum_sym).kind {
            SymbolKind::Enum { type_params, .. } => type_params.clone(),
            _ => Vec::new(),
        };
        let inst_args = match self.types.get(inst_enum_ty) {
            Ty::Named { type_args, .. } => type_args.clone(),
            _ => Vec::new(),
        };
        let mut subst = HashMap::with_capacity(type_params.len());
        for (&tp_id, &arg_ty) in type_params.iter().zip(inst_args.iter()) {
            subst.insert(tp_id, arg_ty);
        }

        let fn_params: Vec<FnParamTy> = payload_types
            .iter()
            .map(|&(_, raw_pty)| {
                let pty = substitute_type(self.types, raw_pty, &subst);
                FnParamTy::required(pty)
            })
            .collect();
        let synth_fn_ty = FunctionTy {
            type_param_count: 0,
            params: fn_params,
            is_variadic: false,
            ret: inst_enum_ty,
            type_predicate: None,
        };

        if args.len() != payload_types.len() {
            self.diagnostics.push(diagnostic::argument_count_mismatch(
                self.file_id,
                expr.span,
                format!(
                    "Variant `{}` expects {} argument(s), got {}",
                    display_name,
                    payload_types.len(),
                    args.len()
                ),
            ));
        }

        // Check payload arguments with two-phase inference (suppress duplicate count error).
        let mut expectations = Vec::with_capacity(args.len());
        for (idx, arg) in args.iter().enumerate() {
            if let Some(param) = synth_fn_ty.params.get(idx) {
                if arg.is_spread {
                    expectations.push(CallArgExpect::Array(
                        self.prelude.array_ty(self.types, param.ty),
                    ));
                } else {
                    expectations.push(CallArgExpect::Exact(param.ty));
                }
            } else {
                expectations.push(CallArgExpect::ExtraSynth);
            }
        }
        let mut deferred = Vec::new();
        for (idx, (arg, expect)) in args.iter().zip(expectations.iter()).enumerate() {
            if !matches!(expect, CallArgExpect::ExtraSynth) && is_deferred_contextual_arg(&arg.expr)
            {
                deferred.push(idx);
                continue;
            }
            self.check_single_call_arg(&arg.expr, expect);
        }
        for idx in deferred {
            self.check_single_call_arg(&args[idx].expr, &expectations[idx]);
        }

        Some(self.state.infer.resolve_deep(self.types, inst_enum_ty))
    }

    /// Instantiates a bare generic function value against a concrete expected function type.
    #[allow(clippy::too_many_arguments)]
    fn instantiate_generic_fn_value(
        &mut self,
        node_id: NodeId,
        _sym_id: SymbolId,
        name: &str,
        type_params: &[SymbolId],
        raw_ty: TyId,
        expected: Option<TyId>,
        span: Span,
    ) -> TyId {
        let exp_fn_ty = expected.and_then(|exp| {
            let resolved = self.state.infer.resolve_shallow(self.types, exp);
            match self.types.get(resolved) {
                Ty::Function(f) if f.type_param_count == 0 => Some(resolved),
                _ => None,
            }
        });

        let Some(exp_ty) = exp_fn_ty else {
            self.diagnostics
                .push(diagnostic::cannot_infer_without_context(
                    self.file_id,
                    span,
                    format!(
                        "Cannot infer generic type arguments for function `{}` without an expected function type",
                        name
                    ),
                ));
            return self.types.error();
        };

        let fresh_args: Vec<TyId> = type_params
            .iter()
            .map(|_| self.state.infer.fresh_type_var(self.types, span))
            .collect();
        self.state
            .infer
            .defer_type_defaults(type_params.to_vec(), fresh_args.clone());
        if !node_id.is_dummy() {
            self.module
                .set_generic_instantiation(node_id, fresh_args.clone());
            self.state.infer.track_instantiation(node_id);
        }
        self.state
            .infer
            .defer_bound_check(name, type_params.to_vec(), fresh_args.clone(), span);

        let mut subst = HashMap::with_capacity(type_params.len());
        for (&tp_id, &arg_ty) in type_params.iter().zip(fresh_args.iter()) {
            subst.insert(tp_id, arg_ty);
        }
        let sub_ty = substitute_type(self.types, raw_ty, &subst);
        let inst_ty = if let Ty::Function(mut f) = self.types.get(sub_ty).clone() {
            f.type_param_count = 0;
            self.types.intern_function(f)
        } else {
            sub_ty
        };

        let _ = self.state.infer.try_assign_with_inference(
            self.types,
            self.symbols,
            self.prelude,
            self.diagnostics,
            self.file_id,
            self.options.pointer_width,
            inst_ty,
            exp_ty,
            span,
        );
        self.state.infer.resolve_deep(self.types, inst_ty)
    }

    /// Type-checks an arrow function / closure expression with bidirectional inference and capture collection.
    fn check_arrow_function(
        &mut self,
        expr: &'ast Expr,
        arrow: &'ast ArrowFunctionExpr,
        expected: Option<TyId>,
    ) -> TyId {
        if let Some(tp) = &arrow.type_parameters {
            self.diagnostics.push(
                diagnostic::generic_argument_error(
                    self.file_id,
                    tp.span,
                    "Generic type parameters on anonymous arrow functions are not supported",
                )
                .with_hint("Define a named generic function `function name<T>(...)` instead."),
            );
            return self.types.error();
        }

        let expected_fn = expected.and_then(|exp| {
            let resolved = self.state.infer.resolve_deep(self.types, exp);
            match self.types.get(resolved).clone() {
                Ty::Function(f) => Some(f),
                _ => None,
            }
        });
        let expected_rest_elem = expected_fn
            .as_ref()
            .and_then(|f| f.params.last().filter(|p| p.is_rest))
            .map(|r| self.prelude.as_array(self.types, r.ty).unwrap_or(r.ty));
        let expected_fixed_count = expected_fn.as_ref().map_or(0, |f| {
            if f.params.last().is_some_and(|p| p.is_rest) {
                f.params.len() - 1
            } else {
                f.params.len()
            }
        });

        let saved_scope = self.state.current_scope;
        let saved_ret_mode = self.state.ret_mode.clone();
        let saved_loop_depth = self.state.loop_depth;
        let saved_labels = std::mem::take(&mut self.state.labels);
        let saved_in_default_arg = self.state.in_default_arg;
        let saved_forbidden_params = std::mem::take(&mut self.state.forbidden_default_params);
        let saved_is_async = self.state.is_async;
        let saved_allow_top_level_await = self.state.allow_top_level_await;
        let saved_defer_depth = self.state.defer_depth;
        let saved_defer_loop_base = self.state.defer_loop_base;
        let saved_defer_label_base = self.state.defer_label_base;
        let closure_flow = self.state.flow.for_closure(self.symbols);
        let saved_flow = std::mem::replace(&mut self.state.flow, closure_flow);
        let saved_flow_targets = std::mem::take(&mut self.state.flow_targets);
        let saved_pending_label = self.state.pending_loop_label.take();
        let saved_call_preds = std::mem::take(&mut self.state.call_type_predicates);

        let arrow_scope = self
            .symbols
            .create_scope(ScopeKind::Function(SymbolId::DUMMY), Some(saved_scope));
        self.module.record_scope_span(expr.span, arrow_scope);
        let in_struct_method = self
            .state
            .owner_type
            .is_some_and(|o| o.is_struct && !o.is_static);
        self.state.closure_stack.push(ClosureFrame {
            body_scope: arrow_scope,
            captures: Vec::new(),
            captured_locals: HashSet::new(),
            captured_this: false,
            in_struct_method,
        });

        let mut fn_params = Vec::with_capacity(
            arrow.params.params.len() + usize::from(arrow.params.rest.is_some()),
        );
        let mut seen_optional = false;
        let mut param_names: Vec<String> = Vec::with_capacity(arrow.params.params.len());

        // Resolve arrow parameters sequentially using explicit annotations or contextual `expected_fn` types.
        for (idx, param) in arrow.params.params.iter().enumerate() {
            if param.accessibility.is_some() || param.is_readonly {
                self.diagnostics.push(diagnostic::invalid_declaration(
                    self.file_id,
                    param.span,
                    "Parameter visibility and `readonly` modifiers are only allowed on constructors",
                ));
            }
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

            let is_question_opt = param.is_optional && param.default.is_none();
            let raw_ty = if let Some(ty_node) = &param.ty {
                self.resolve_ast_type(ty_node)
            } else if let Some(exp_ty) = expected_fn.as_ref().and_then(|f| {
                if idx < expected_fixed_count {
                    Some(f.params[idx].ty)
                } else {
                    expected_rest_elem
                }
            }) {
                exp_ty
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
                self.state.current_scope = arrow_scope;
                self.state.in_default_arg = true;
                self.state.forbidden_default_params.clear();
                for p in &arrow.params.params[param_names.len()..] {
                    let mut names = Vec::new();
                    collect_target_binding_names(&p.target, &mut names);
                    for pname in names {
                        self.state.forbidden_default_params.insert(pname);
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
                match self.symbols.declare(arrow_scope, sym) {
                    Ok(sym_id) => {
                        self.module.set_span_symbol(id.span, sym_id);
                        self.state.infer.track_symbol(sym_id);
                    }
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
                self.state.current_scope = arrow_scope;
                self.bind_destructuring_target(&param.target, param_ty, BindingMode::param(false));
                self.state.current_scope = saved_scope;
            }

            fn_params.push(FnParamTy {
                ty: param_ty,
                is_optional: is_opt,
                is_question_optional: is_question_opt,
                is_rest: false,
                is_readonly: param.is_readonly,
            });
        }

        if let Some(rest) = &arrow.params.rest {
            let rest_ty = if let Some(ty_node) = &rest.ty {
                let r_ty = self.resolve_ast_type(ty_node);
                if !self.types.is_error(r_ty) && self.prelude.as_array(self.types, r_ty).is_none() {
                    self.diagnostics.push(diagnostic::invalid_declaration(
                        self.file_id,
                        rest.span,
                        "Rest parameter must have an array type `T[]`",
                    ));
                }
                r_ty
            } else if let Some(exp_rest) = expected_fn
                .as_ref()
                .and_then(|f| f.params.last().filter(|p| p.is_rest))
            {
                exp_rest.ty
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
            match self.symbols.declare(arrow_scope, sym) {
                Ok(sym_id) => {
                    self.module.set_span_symbol(rest.name.span, sym_id);
                    self.state.infer.track_symbol(sym_id);
                }
                Err(err) => {
                    let prev = self.symbols.get(err.existing);
                    self.diagnostics.push(diagnostic::duplicate_definition(
                        self.file_id,
                        rest.name.span,
                        rest.name.as_str(),
                        prev.file_id,
                        prev.span,
                    ));
                }
            }
            fn_params.push(FnParamTy {
                ty: rest_ty,
                is_optional: false,
                is_question_optional: false,
                is_rest: true,
                is_readonly: false,
            });
        }

        let (explicit_ret, type_predicate) = match &arrow.return_type {
            Some(ReturnType::Type(ty_node)) => {
                let ty = self.resolve_ast_type(ty_node);
                if arrow.is_async
                    && !self.types.is_error(ty)
                    && self.prelude.as_promise(self.types, ty).is_none()
                {
                    let found = self.types.format_ty(ty, self.symbols);
                    self.diagnostics.push(
                        diagnostic::type_mismatch(
                            self.file_id,
                            ty_node.span,
                            "Promise<T>",
                            &found,
                        )
                        .with_hint("Explicit return type of an `async` arrow function must be `Promise<T>`."),
                    );
                    (Some(self.types.error()), None)
                } else {
                    (Some(ty), None)
                }
            }
            Some(ReturnType::Predicate(pred)) => {
                if arrow.is_async {
                    self.diagnostics.push(diagnostic::invalid_declaration(
                        self.file_id,
                        pred.span,
                        "`async` arrow function cannot declare a type predicate return type",
                    ));
                    (Some(self.types.error()), None)
                } else {
                    let target_ty = self.resolve_ast_type(&pred.ty);
                    let param_index = arrow.params.params.iter().position(|p| match &p.target {
                        BindingTarget::Ident(id) => id.as_str() == pred.target.as_str(),
                        _ => false,
                    });
                    let tp = param_index.map(|idx| TypePredicateTy {
                        param_index: idx,
                        target_ty,
                    });
                    (Some(self.types.bool()), tp)
                }
            }
            None => (None, None),
        };

        let inner_explicit_ret = if arrow.is_async {
            explicit_ret.map(|t| {
                if self.types.is_error(t) {
                    t
                } else {
                    self.prelude
                        .as_promise(self.types, t)
                        .unwrap_or_else(|| self.types.error())
                }
            })
        } else {
            explicit_ret
        };
        let expected_inner_ret = if arrow.is_async {
            expected_fn
                .as_ref()
                .and_then(|f| self.prelude.as_promise(self.types, f.ret))
        } else {
            expected_fn.as_ref().map(|f| f.ret)
        };

        self.state.current_scope = arrow_scope;
        self.state.loop_depth = 0;
        self.state.in_default_arg = false;
        self.state.is_async = arrow.is_async;
        self.state.allow_top_level_await = false;
        self.state.defer_depth = 0;
        self.state.defer_loop_base = 0;
        self.state.defer_label_base = 0;

        let ret_ty = match &arrow.body {
            ArrowBody::Expr(body_expr) => {
                let target_ret = inner_explicit_ret.or(expected_inner_ret);
                let inner_ret = match target_ret {
                    Some(t) if t == self.types.void() => {
                        let body_ty = self.synth_expr(body_expr);
                        let body_res = self.state.infer.resolve_shallow(self.types, body_ty);
                        if body_res != self.types.void()
                            && body_res != self.types.never()
                            && !self.types.is_error(body_res)
                        {
                            let got = self.types.format_ty(body_res, self.symbols);
                            self.diagnostics.push(
                                diagnostic::type_mismatch(
                                    self.file_id,
                                    body_expr.span,
                                    "void",
                                    &got,
                                )
                                .with_hint(
                                    "Wrap the expression in a block `{ ...; }` to discard its value.",
                                ),
                            );
                        }
                        self.types.void()
                    }
                    Some(t) if !self.types.is_error(t) => {
                        let checked = self.check_expr(body_expr, t);
                        inner_explicit_ret
                            .unwrap_or_else(|| self.state.infer.resolve_deep(self.types, checked))
                    }
                    _ => {
                        let body_ty = self.synth_expr(body_expr);
                        inner_explicit_ret
                            .unwrap_or_else(|| self.state.infer.resolve_deep(self.types, body_ty))
                    }
                };
                if let Some(exp) = explicit_ret {
                    exp
                } else if arrow.is_async {
                    self.prelude.promise_ty(self.types, inner_ret)
                } else {
                    inner_ret
                }
            }
            ArrowBody::Block(block) => {
                let concrete_expected_ret = inner_explicit_ret.or_else(|| {
                    expected_inner_ret.filter(|&r| {
                        !self.types.is_error(r)
                            && !self.state.infer.contains_unresolved_type_var(self.types, r)
                    })
                });
                self.state.ret_mode = match concrete_expected_ret {
                    Some(expected_r) => ReturnMode::Explicit {
                        expected: expected_r,
                        disallow_value: false,
                    },
                    None => ReturnMode::Infer { inferred: None },
                };
                self.check_block_stmts(block, false);
                match (&self.state.ret_mode, explicit_ret, concrete_expected_ret) {
                    (_, Some(exp), _) => exp,
                    (_, None, Some(inner_exp)) => {
                        if arrow.is_async {
                            self.prelude.promise_ty(self.types, inner_exp)
                        } else {
                            inner_exp
                        }
                    }
                    (ReturnMode::Infer { inferred }, None, None) => {
                        let raw_ret = inferred.unwrap_or_else(|| self.types.void());
                        let inner_ret = self.state.infer.resolve_deep(self.types, raw_ret);
                        if arrow.is_async {
                            self.prelude.promise_ty(self.types, inner_ret)
                        } else {
                            inner_ret
                        }
                    }
                    _ => {
                        if arrow.is_async {
                            let void_ty = self.types.void();
                            self.prelude.promise_ty(self.types, void_ty)
                        } else {
                            self.types.void()
                        }
                    }
                }
            }
        };

        let frame = self
            .state
            .closure_stack
            .pop()
            .expect("closure frame must match push");
        for cap in &frame.captures {
            if let CaptureTarget::Local(sym_id) = cap.target {
                if saved_flow.is_unassigned(sym_id) {
                    let name = self.symbols.get(sym_id).name.clone();
                    self.diagnostics.push(diagnostic::use_before_assignment(
                        self.file_id,
                        cap.span,
                        &name,
                    ));
                }
            }
        }
        self.module.set_closure_captures(expr.id, frame.captures);

        self.state.current_scope = saved_scope;
        self.state.ret_mode = saved_ret_mode;
        self.state.loop_depth = saved_loop_depth;
        self.state.labels = saved_labels;
        self.state.in_default_arg = saved_in_default_arg;
        self.state.forbidden_default_params = saved_forbidden_params;
        self.state.is_async = saved_is_async;
        self.state.allow_top_level_await = saved_allow_top_level_await;
        self.state.defer_depth = saved_defer_depth;
        self.state.defer_loop_base = saved_defer_loop_base;
        self.state.defer_label_base = saved_defer_label_base;
        self.state.flow = saved_flow;
        self.state.flow_targets = saved_flow_targets;
        self.state.pending_loop_label = saved_pending_label;
        self.state.call_type_predicates = saved_call_preds;

        self.types.intern_function(FunctionTy {
            type_param_count: 0,
            params: fn_params,
            is_variadic: arrow.params.rest.is_some(),
            ret: ret_ty,
            type_predicate,
        })
    }

    /// Records a local variable/parameter capture across all enclosing closures whose scope does not contain `sym_id`.
    fn record_local_capture(&mut self, sym_id: SymbolId, span: Span) {
        if self.state.closure_stack.is_empty() {
            return;
        }
        let sym = self.symbols.get(sym_id);
        let SymbolKind::Variable {
            binding,
            is_global: false,
        } = sym.kind
        else {
            return;
        };
        let decl_scope = sym.scope_id;
        if decl_scope.is_dummy() {
            return;
        }
        let mode = match binding {
            BindingKind::Const | BindingKind::Using => CaptureMode::ByValue,
            BindingKind::Let | BindingKind::Param | BindingKind::RestParam => CaptureMode::ByRef,
        };

        for frame in &mut self.state.closure_stack {
            if !self
                .symbols
                .is_scope_descendant(decl_scope, frame.body_scope)
                && frame.captured_locals.insert(sym_id)
            {
                frame.captures.push(CaptureInfo {
                    target: CaptureTarget::Local(sym_id),
                    mode,
                    span,
                });
            }
        }
    }

    /// Records a `this` receiver capture across all enclosing closures inside an instance method or constructor.
    fn record_this_capture(&mut self, span: Span) {
        if self.state.closure_stack.is_empty() {
            return;
        }
        let Some(owner) = self.state.owner_type else {
            return;
        };
        if owner.is_static {
            return;
        }
        for frame in &mut self.state.closure_stack {
            if !frame.captured_this {
                frame.captured_this = true;
                frame.captures.push(CaptureInfo {
                    target: CaptureTarget::This {
                        owner: owner.owner_sym,
                        self_ty: owner.self_ty,
                    },
                    mode: CaptureMode::ByValue,
                    span,
                });
            }
        }
    }
}

/// Returns `true` if `expr` should be deferred to Phase 2 in two-phase generic argument inference.
fn is_deferred_contextual_arg(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Parenthesized(inner) => is_deferred_contextual_arg(inner),
        ExprKind::ArrowFunction(_) => true,
        ExprKind::Array(elems) if elems.is_empty() => true,
        ExprKind::Literal(lit) if matches!(lit.kind, LiteralKind::Null) => true,
        _ => false,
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

/// Resolved `Enum` or `Ns.Enum` qualifier returned by [`Pass3Checker::try_lookup_enum_namespace_expr`].
struct EnumNamespaceTarget<'ast> {
    enum_sym: SymbolId,
    enum_label: String,
    ns_info: Option<(&'ast Expr, &'ast incolith_ast::Ident, SymbolId)>,
}

impl<'a, 'ast> Pass3Checker<'a, 'ast> {
    /// Checks an `unsafe { ... }` block expression, returning its tail expression type or `void`/`never`.
    fn check_unsafe_expr(
        &mut self,
        block: &'ast incolith_ast::Block,
        expected: Option<TyId>,
    ) -> TyId {
        let saved_scope = self.state.current_scope;
        let block_scope = self
            .symbols
            .create_scope(ScopeKind::Block, Some(saved_scope));
        self.module.record_scope_span(block.span, block_scope);
        self.state.current_scope = block_scope;

        let mut result_ty = self.types.void();
        if let Some((last, prefix)) = block.statements.split_last() {
            for stmt in prefix {
                self.check_stmt(stmt);
            }
            if let incolith_ast::StmtKind::Expr(tail) = &last.kind {
                result_ty = match expected {
                    Some(exp) => self.check_expr(tail, exp),
                    None => self.synth_expr(tail),
                };
            } else {
                self.check_stmt(last);
                if matches!(
                    last.kind,
                    incolith_ast::StmtKind::Return(_)
                        | incolith_ast::StmtKind::Break(_)
                        | incolith_ast::StmtKind::Continue(_)
                ) {
                    result_ty = self.types.never();
                }
            }
        }

        self.state.current_scope = saved_scope;
        result_ty
    }

    /// Resolves static members on predefined primitive types (currently `string.fromCString`).
    fn synth_predefined_type_member(
        &mut self,
        expr: &'ast Expr,
        predef: incolith_ast::PredefinedType,
        member: &incolith_ast::Ident,
    ) -> TyId {
        if predef == incolith_ast::PredefinedType::String && member.as_str() == "fromCString" {
            let sym_id = self.prelude.string_from_cstring;
            self.module
                .set_resolution(expr.id, Resolution::Member(sym_id));
            self.module.set_span_symbol(member.span, sym_id);
            return self
                .symbols
                .get(sym_id)
                .ty
                .unwrap_or_else(|| self.types.error());
        }
        let prim = PrimitiveTy::from_ast(predef);
        self.diagnostics.push(diagnostic::undefined_member(
            self.file_id,
            member.span,
            prim.canonical_name(),
            member.as_str(),
        ));
        self.types.error()
    }

    /// Returns `true` if `target` directly names a field (or nested field/element) inside a `#[repr(packed)]` struct.
    fn is_packed_struct_field_place(&self, target: &Expr) -> bool {
        let mut cur = unwrap_parens(target);
        loop {
            match &cur.kind {
                ExprKind::Member {
                    target: recv,
                    is_optional: false,
                    ..
                } => {
                    if let Some(Resolution::Member(sym_id)) = self.module.resolution(cur.id) {
                        if let SymbolKind::Field { owner, .. } = self.symbols.get(sym_id).kind {
                            if self.struct_reprs.get(&owner).is_some_and(|r| r.is_packed) {
                                return true;
                            }
                        }
                    }
                    let recv_ty = self
                        .module
                        .node_type(recv.id)
                        .map(|t| self.state.infer.resolve_shallow_readonly(self.types, t));
                    // Stop walking once crossing a heap class reference or raw pointer indirection.
                    if let Some(ty) = recv_ty {
                        if matches!(self.types.get(ty), Ty::Pointer { .. })
                            || matches!(
                                self.types.get(ty),
                                Ty::Named { symbol, .. }
                                    if matches!(
                                        self.symbols.get(*symbol).kind,
                                        SymbolKind::Class { .. }
                                    )
                            )
                        {
                            return false;
                        }
                    }
                    cur = unwrap_parens(recv);
                }
                ExprKind::Index {
                    target: recv,
                    is_optional: false,
                    ..
                } => {
                    let recv_ty = self
                        .module
                        .node_type(recv.id)
                        .map(|t| self.state.infer.resolve_shallow_readonly(self.types, t));
                    if let Some(ty) = recv_ty {
                        if !matches!(self.types.get(ty), Ty::FixedArray { .. }) {
                            return false;
                        }
                    }
                    cur = unwrap_parens(recv);
                }
                _ => return false,
            }
        }
    }

    /// Resolves `Enum` or `Ns.Enum` expression targets for unit and payload enum variant lookup.
    fn try_lookup_enum_namespace_expr(
        &mut self,
        target: &'ast Expr,
    ) -> Option<EnumNamespaceTarget<'ast>> {
        match &target.kind {
            ExprKind::Ident(enum_id_ast) => {
                if self
                    .check_forbidden_default_param_ident(enum_id_ast)
                    .is_some()
                {
                    return None;
                }
                let enum_sym = self
                    .symbols
                    .lookup(self.state.current_scope, enum_id_ast.as_str())?;
                if matches!(self.symbols.get(enum_sym).kind, SymbolKind::Enum { .. }) {
                    Some(EnumNamespaceTarget {
                        enum_sym,
                        enum_label: enum_id_ast.as_str().to_string(),
                        ns_info: None,
                    })
                } else {
                    None
                }
            }
            ExprKind::Member {
                target: ns_expr,
                property: MemberProperty::Ident(enum_ident),
                is_optional: false,
            } => {
                let ExprKind::Ident(ns_ident) = &ns_expr.kind else {
                    return None;
                };
                if self.check_forbidden_default_param_ident(ns_ident).is_some() {
                    return None;
                }
                let ns_sym = self
                    .symbols
                    .lookup(self.state.current_scope, ns_ident.as_str())?;
                let SymbolKind::ModuleNamespace { export_scope, .. } =
                    self.symbols.get(ns_sym).kind
                else {
                    return None;
                };
                let enum_sym = self
                    .symbols
                    .lookup_local(export_scope, enum_ident.as_str())?;
                if matches!(self.symbols.get(enum_sym).kind, SymbolKind::Enum { .. }) {
                    Some(EnumNamespaceTarget {
                        enum_sym,
                        enum_label: format!("{}.{}", ns_ident.as_str(), enum_ident.as_str()),
                        ns_info: Some((ns_expr.as_ref(), ns_ident, ns_sym)),
                    })
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

/// Returns the terminal identifier span of a bare identifier or member expression.
fn last_ident_or_member_span(expr: &Expr) -> Option<Span> {
    match &expr.kind {
        ExprKind::Ident(id) => Some(id.span),
        ExprKind::Member { property, .. } => Some(property.span()),
        _ => None,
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
pub(crate) fn unwrap_parens(mut expr: &Expr) -> &Expr {
    while let ExprKind::Parenthesized(inner) = &expr.kind {
        expr = inner;
    }
    expr
}

/// Returns `true` if `expr` is part of an unparenthesized optional chain containing `?.` or `?.[]`.
fn contains_optional_chain_root(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Member {
            target,
            is_optional,
            ..
        }
        | ExprKind::Index {
            target,
            is_optional,
            ..
        } => *is_optional || contains_optional_chain_root(target),
        ExprKind::Call { callee, .. } => contains_optional_chain_root(callee),
        // Parentheses terminate optional-chaining short-circuit propagation (e.g., `(a?.b).unwrapOr(0)`).
        _ => false,
    }
}

/// Returns `true` if `expr` (ignoring parentheses) is a bare `None` or `Option.None` reference.
fn is_bare_none_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Parenthesized(inner) => is_bare_none_expr(inner),
        ExprKind::Ident(id) => id.as_str() == "None",
        ExprKind::Member {
            target,
            property: MemberProperty::Ident(prop),
            is_optional: false,
        } => {
            prop.as_str() == "None"
                && matches!(&unwrap_parens(target).kind, ExprKind::Ident(id) if id.as_str() == "Option")
        }
        _ => false,
    }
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
