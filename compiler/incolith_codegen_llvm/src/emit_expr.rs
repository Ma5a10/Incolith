// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Pass 2 LLVM IR emission for expressions, lvalues, casts, `sizeof`, and calls.

use inkwell::intrinsics::Intrinsic;
use inkwell::module::Linkage;
use inkwell::types::{BasicTypeEnum, IntType};
use inkwell::values::{
    BasicMetadataValueEnum, BasicValueEnum, FunctionValue, IntValue, PointerValue,
};
use inkwell::{AddressSpace, FloatPredicate, IntPredicate};
use incolith_ast::{
    Argument, AssignOp, BinaryOp, BindingTarget, Expr, ExprKind, LiteralKind, Parameter,
    PostfixUnaryOp, PrefixUnaryOp, SizeofTarget, Span, TypeArguments,
};
use incolith_sema::{PrimitiveTy, Resolution, SymbolId, SymbolKind, Ty, TyId};

use crate::context::{CodegenCtx, LocalSlot};
use crate::emit_struct;
use crate::error::CodegenError;

/// Emits LLVM IR for `expr` in R-value position, returning `None` if `expr` diverges (`never`).
pub(crate) fn emit_rvalue<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
) -> Result<Option<BasicValueEnum<'ctx>>, CodegenError> {
    // Handle `-N` integer/float literals directly so signed min bounds (e.g. `-128i8`) never overflow.
    if let ExprKind::UnaryPrefix {
        op: PrefixUnaryOp::Minus,
        target,
    } = &expr.kind
    {
        if let ExprKind::Literal(lit) = &target.kind {
            if let LiteralKind::Integer(int_lit) = &lit.kind {
                return emit_negated_integer_literal(ctx, expr, int_lit.value).map(Some);
            }
        }
    }

    match &expr.kind {
        ExprKind::Literal(lit) => emit_literal(ctx, expr, &lit.kind).map(Some),
        ExprKind::Ident(ident) => emit_ident_load(ctx, expr, ident.as_str()).map(Some),
        ExprKind::Parenthesized(inner) => emit_rvalue(ctx, inner),
        ExprKind::Sequence(exprs) => {
            let Some((last, init)) = exprs.split_last() else {
                return Err(CodegenError::semantic_inconsistency(
                    "empty comma sequence expression",
                    expr.span,
                ));
            };
            for e in init {
                emit_expr_discard(ctx, e)?;
                if ctx.current_block_terminated() {
                    return Ok(None);
                }
            }
            emit_rvalue(ctx, last)
        }
        ExprKind::UnaryPrefix { op, target } => emit_unary_prefix(ctx, expr, *op, target),
        ExprKind::UnaryPostfix { op, target } => emit_unary_postfix(ctx, expr, *op, target),
        ExprKind::Binary { op, left, right } => emit_binary(ctx, expr, *op, left, right),
        ExprKind::Assign { op, target, value } => emit_assign(ctx, expr, *op, target, value),
        ExprKind::Cast { expr: inner, .. } => emit_cast(ctx, expr, inner),
        ExprKind::Sizeof(target) => emit_sizeof(ctx, expr, target).map(Some),
        ExprKind::Call {
            callee,
            type_arguments,
            args,
        } => {
            let maybe_val = emit_call(ctx, expr, callee, type_arguments.as_deref(), args)?;
            if maybe_val.is_some() {
                Ok(maybe_val)
            } else if ctx.current_block_terminated() {
                Ok(None)
            } else {
                Err(CodegenError::semantic_inconsistency(
                    "`void` call expression cannot be used as a value",
                    expr.span,
                ))
            }
        }
        ExprKind::Ternary {
            condition,
            then_expr,
            else_expr,
        } => emit_ternary(ctx, expr, condition, then_expr, else_expr, true),
        ExprKind::StructInstantiation(si) => emit_struct::emit_struct_instantiation(ctx, expr, si),
        ExprKind::New {
            type_arguments,
            args,
            ..
        } => emit_struct::emit_new_struct(ctx, expr, type_arguments.as_deref(), args.as_deref()),
        ExprKind::Member {
            target,
            property,
            is_optional,
        } => emit_struct::emit_member_rvalue(ctx, expr, target, property, *is_optional),
        ExprKind::This => emit_struct::emit_this_rvalue(ctx, expr.span),
        ExprKind::Super
        | ExprKind::Array(_)
        | ExprKind::Object(_)
        | ExprKind::ArrowFunction(_)
        | ExprKind::Switch { .. }
        | ExprKind::Unsafe(_)
        | ExprKind::PredefinedTypeMember { .. }
        | ExprKind::TemplateString(_)
        | ExprKind::Index { .. }
        | ExprKind::TypeTest { .. } => Err(CodegenError::unsupported(
            "expression form is not supported in codegen MVP",
            expr.span,
        )),
        ExprKind::Error => Err(CodegenError::semantic_inconsistency(
            "cannot generate code for parser error expression",
            expr.span,
        )),
    }
}

/// Emits LLVM IR for `expr` in statement position and discards any resulting value.
pub(crate) fn emit_expr_discard(
    ctx: &mut CodegenCtx<'_, '_>,
    expr: &Expr,
) -> Result<(), CodegenError> {
    match &expr.kind {
        ExprKind::Parenthesized(inner) => emit_expr_discard(ctx, inner),
        ExprKind::Sequence(exprs) => {
            for e in exprs {
                if ctx.current_block_terminated() {
                    break;
                }
                emit_expr_discard(ctx, e)?;
            }
            Ok(())
        }
        ExprKind::Literal(lit) if matches!(lit.kind, LiteralKind::Unit) => Ok(()),
        ExprKind::Call {
            callee,
            type_arguments,
            args,
        } => {
            let _ = emit_call(ctx, expr, callee, type_arguments.as_deref(), args)?;
            Ok(())
        }
        ExprKind::Ternary {
            condition,
            then_expr,
            else_expr,
        } => {
            let _ = emit_ternary(ctx, expr, condition, then_expr, else_expr, false)?;
            Ok(())
        }
        _ => {
            let _ = emit_rvalue(ctx, expr)?;
            Ok(())
        }
    }
}

/// Resolves an assignable L-value expression to `(address, llvm_elem_ty, canonical_elem_ty)`, or `None` if evaluation diverges.
pub(crate) fn emit_lvalue<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
) -> Result<Option<(PointerValue<'ctx>, BasicTypeEnum<'ctx>, TyId)>, CodegenError> {
    match &expr.kind {
        ExprKind::Parenthesized(inner) => emit_lvalue(ctx, inner),
        ExprKind::Ident(ident) => {
            let sym_id = match ctx.resolve_node_resolution(expr.id, expr.span)? {
                Resolution::Symbol(id) => id,
                _ => {
                    return Err(CodegenError::semantic_inconsistency(
                        format!(
                            "identifier `{}` does not resolve to a variable symbol",
                            ident.as_str()
                        ),
                        expr.span,
                    ));
                }
            };
            let sym_ty = ctx.resolve_symbol_type(sym_id, expr.span)?;
            let canon_ty = ctx.canonical_ty(sym_ty, expr.span)?;
            if let Some(slot) = ctx.locals.get(&sym_id).copied() {
                return Ok(Some((slot.ptr, slot.ty, canon_ty)));
            }
            if let Some(slot) = ctx.globals.get(&sym_id).copied() {
                return Ok(Some((slot.global.as_pointer_value(), slot.ty, canon_ty)));
            }
            Err(CodegenError::semantic_inconsistency(
                format!(
                    "variable `{}` has no allocated local or global slot",
                    ident.as_str()
                ),
                expr.span,
            ))
        }
        ExprKind::UnaryPrefix {
            op: PrefixUnaryOp::Deref,
            target,
        } => {
            let Some(ptr_val_enum) = emit_rvalue(ctx, target)? else {
                return Ok(None);
            };
            let ptr_val = ptr_val_enum.into_pointer_value();
            let raw_ptr_ty = ctx.resolve_node_type(target.id, target.span)?;
            let canon_ptr_ty = ctx.canonical_ty(raw_ptr_ty, target.span)?;
            let elem_ty = match ctx.model.types.get(canon_ptr_ty) {
                Ty::Pointer { elem, .. } | Ty::Reference { elem, .. } => *elem,
                _ => {
                    return Err(CodegenError::semantic_inconsistency(
                        "dereference target does not have a pointer or reference type",
                        target.span,
                    ));
                }
            };
            let canon_elem = ctx.canonical_ty(elem_ty, expr.span)?;
            let elem_llvm_ty = ctx.types.lower_basic_type(canon_elem, expr.span)?;
            Ok(Some((ptr_val, elem_llvm_ty, canon_elem)))
        }
        ExprKind::This => emit_struct::emit_this_lvalue(ctx, expr.span),
        ExprKind::Member {
            target,
            property,
            is_optional,
        } => emit_struct::emit_member_lvalue(ctx, expr, target, property, *is_optional),
        ExprKind::Index { .. } => Err(CodegenError::unsupported(
            "indexed lvalues are not supported in codegen MVP",
            expr.span,
        )),
        _ => Err(CodegenError::ir_generation(
            "expression cannot be used as an lvalue",
            expr.span,
        )),
    }
}

/// Emits a negated integer or float constant for `-N` literal expressions.
fn emit_negated_integer_literal<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    raw_magnitude: u64,
) -> Result<BasicValueEnum<'ctx>, CodegenError> {
    let raw_ty = ctx.resolve_node_type(expr.id, expr.span)?;
    let canon_ty = ctx.canonical_ty(raw_ty, expr.span)?;
    match ctx.model.types.get(canon_ty) {
        Ty::Primitive(prim) if prim.is_integer() => {
            let int_ty = ctx
                .types
                .lower_basic_type(canon_ty, expr.span)?
                .into_int_type();
            Ok(int_ty.const_int(raw_magnitude.wrapping_neg(), true).into())
        }
        Ty::Primitive(prim) if prim.is_float() => {
            let float_ty = ctx
                .types
                .lower_basic_type(canon_ty, expr.span)?
                .into_float_type();
            Ok(float_ty.const_float(-(raw_magnitude as f64)).into())
        }
        _ => Err(CodegenError::semantic_inconsistency(
            "unexpected semantic type for negated integer literal",
            expr.span,
        )),
    }
}

/// Emits an LLVM constant for a literal AST node.
fn emit_literal<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    kind: &LiteralKind,
) -> Result<BasicValueEnum<'ctx>, CodegenError> {
    match kind {
        LiteralKind::Integer(int_lit) => {
            let raw_ty = ctx.resolve_node_type(expr.id, expr.span)?;
            let canon_ty = ctx.canonical_ty(raw_ty, expr.span)?;
            match ctx.model.types.get(canon_ty) {
                Ty::Primitive(prim) if prim.is_integer() => {
                    let int_ty = ctx
                        .types
                        .lower_basic_type(canon_ty, expr.span)?
                        .into_int_type();
                    Ok(int_ty.const_int(int_lit.value, false).into())
                }
                Ty::Primitive(prim) if prim.is_float() => {
                    let float_ty = ctx
                        .types
                        .lower_basic_type(canon_ty, expr.span)?
                        .into_float_type();
                    Ok(float_ty.const_float(int_lit.value as f64).into())
                }
                _ => Err(CodegenError::semantic_inconsistency(
                    "integer literal resolved to non-numeric semantic type",
                    expr.span,
                )),
            }
        }
        LiteralKind::Float(float_lit) => {
            let raw_ty = ctx.resolve_node_type(expr.id, expr.span)?;
            let canon_ty = ctx.canonical_ty(raw_ty, expr.span)?;
            match ctx.model.types.get(canon_ty) {
                Ty::Primitive(prim) if prim.is_float() => {
                    let float_ty = ctx
                        .types
                        .lower_basic_type(canon_ty, expr.span)?
                        .into_float_type();
                    Ok(float_ty.const_float(float_lit.value).into())
                }
                _ => Err(CodegenError::semantic_inconsistency(
                    "float literal resolved to non-float semantic type",
                    expr.span,
                )),
            }
        }
        LiteralKind::Bool(val) => Ok(ctx
            .context
            .bool_type()
            .const_int(u64::from(*val), false)
            .into()),
        LiteralKind::Char(ch) => Ok(ctx
            .context
            .i32_type()
            .const_int(ch.value as u64, false)
            .into()),
        LiteralKind::Null => {
            let raw_ty = ctx.resolve_node_type(expr.id, expr.span)?;
            let canon_ty = ctx.canonical_ty(raw_ty, expr.span)?;
            match ctx.model.types.get(canon_ty) {
                Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr) => Ok(ctx
                    .context
                    .ptr_type(AddressSpace::default())
                    .const_null()
                    .into()),
                _ => Err(CodegenError::unsupported(
                    "`null` for non-pointer `Option<T>` types is not supported in codegen MVP",
                    expr.span,
                )),
            }
        }
        LiteralKind::Unit => Err(CodegenError::semantic_inconsistency(
            "`()` unit literal cannot be used as a value",
            expr.span,
        )),
        LiteralKind::String(_) | LiteralKind::CString(_) | LiteralKind::BigInt(_) => {
            Err(CodegenError::unsupported(
                "string and bigint literals are not supported in codegen MVP",
                expr.span,
            ))
        }
    }
}

/// Loads the value of a variable identifier from its local or global LLVM slot.
fn emit_ident_load<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    name: &str,
) -> Result<BasicValueEnum<'ctx>, CodegenError> {
    let sym_id = match ctx.resolve_node_resolution(expr.id, expr.span)? {
        Resolution::Symbol(id) => id,
        Resolution::EnumVariant(_) => {
            return Err(CodegenError::unsupported(
                "`enum` values are not supported in codegen MVP",
                expr.span,
            ));
        }
        _ => {
            return Err(CodegenError::semantic_inconsistency(
                format!("unexpected resolution for identifier `{name}`"),
                expr.span,
            ));
        }
    };

    load_symbol_slot(ctx, sym_id, name, expr.span)
}

/// Loads the value of variable symbol `sym_id` from its local `alloca` or global slot.
pub(crate) fn load_symbol_slot<'ctx>(
    ctx: &CodegenCtx<'ctx, '_>,
    sym_id: SymbolId,
    name: &str,
    span: Span,
) -> Result<BasicValueEnum<'ctx>, CodegenError> {
    if let Some(slot) = ctx.locals.get(&sym_id).copied() {
        return ctx
            .builder
            .build_load(slot.ty, slot.ptr, name)
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to load local variable `{name}`: {err}"),
                    span,
                )
            });
    }
    if let Some(slot) = ctx.globals.get(&sym_id).copied() {
        return ctx
            .builder
            .build_load(slot.ty, slot.global.as_pointer_value(), name)
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to load global variable `{name}`: {err}"),
                    span,
                )
            });
    }

    if matches!(
        ctx.model.symbols.get(sym_id).kind,
        SymbolKind::Function { .. }
    ) {
        return Err(CodegenError::unsupported(
            "first-class function values are not supported in codegen MVP",
            span,
        ));
    }

    Err(CodegenError::semantic_inconsistency(
        format!("identifier `{name}` has no allocated storage slot"),
        span,
    ))
}

/// Emits LLVM IR for prefix unary operators, returning `None` if evaluation diverges (`never`).
fn emit_unary_prefix<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    op: PrefixUnaryOp,
    target: &Expr,
) -> Result<Option<BasicValueEnum<'ctx>>, CodegenError> {
    match op {
        PrefixUnaryOp::Plus => emit_rvalue(ctx, target),
        PrefixUnaryOp::Minus => {
            let Some(val) = emit_rvalue(ctx, target)? else {
                return Ok(None);
            };
            let canon_ty =
                ctx.canonical_ty(ctx.resolve_node_type(expr.id, expr.span)?, expr.span)?;
            match ctx.model.types.get(canon_ty) {
                Ty::Primitive(prim) if prim.is_integer() => ctx
                    .builder
                    .build_int_neg(val.into_int_value(), "neg")
                    .map(|v| Some(v.into()))
                    .map_err(|err| {
                        CodegenError::ir_generation(
                            format!("failed to emit integer negation: {err}"),
                            expr.span,
                        )
                    }),
                Ty::Primitive(prim) if prim.is_float() => ctx
                    .builder
                    .build_float_neg(val.into_float_value(), "fneg")
                    .map(|v| Some(v.into()))
                    .map_err(|err| {
                        CodegenError::ir_generation(
                            format!("failed to emit float negation: {err}"),
                            expr.span,
                        )
                    }),
                _ => Err(CodegenError::semantic_inconsistency(
                    "unary `-` requires a numeric semantic type",
                    expr.span,
                )),
            }
        }
        PrefixUnaryOp::Not => {
            let Some(val_enum) = emit_rvalue(ctx, target)? else {
                return Ok(None);
            };
            let val = val_enum.into_int_value();
            ctx.builder
                .build_not(val, "lnot")
                .map(|v| Some(v.into()))
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to emit logical `!`: {err}"),
                        expr.span,
                    )
                })
        }
        PrefixUnaryOp::BitNot => {
            let Some(val_enum) = emit_rvalue(ctx, target)? else {
                return Ok(None);
            };
            let val = val_enum.into_int_value();
            ctx.builder
                .build_not(val, "bnot")
                .map(|v| Some(v.into()))
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to emit bitwise `~`: {err}"),
                        expr.span,
                    )
                })
        }
        PrefixUnaryOp::PreInc => emit_inc_dec(ctx, target, true, true, expr.span),
        PrefixUnaryOp::PreDec => emit_inc_dec(ctx, target, false, true, expr.span),
        PrefixUnaryOp::AddressOf => {
            let Some((ptr, _, _)) = emit_lvalue(ctx, target)? else {
                return Ok(None);
            };
            Ok(Some(ptr.into()))
        }
        PrefixUnaryOp::Deref => {
            let Some((ptr, elem_ty, _)) = emit_lvalue(ctx, expr)? else {
                return Ok(None);
            };
            ctx.builder
                .build_load(elem_ty, ptr, "deref")
                .map(Some)
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to dereference pointer: {err}"),
                        expr.span,
                    )
                })
        }
        PrefixUnaryOp::Try
        | PrefixUnaryOp::Await
        | PrefixUnaryOp::Spawn
        | PrefixUnaryOp::Delete
        | PrefixUnaryOp::Typeof => Err(CodegenError::unsupported(
            format!("unary `{op}` operator is not supported in codegen MVP"),
            expr.span,
        )),
    }
}

/// Emits LLVM IR for postfix unary operators, returning `None` if evaluation diverges (`never`).
fn emit_unary_postfix<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    op: PostfixUnaryOp,
    target: &Expr,
) -> Result<Option<BasicValueEnum<'ctx>>, CodegenError> {
    match op {
        PostfixUnaryOp::PostInc => emit_inc_dec(ctx, target, true, false, expr.span),
        PostfixUnaryOp::PostDec => emit_inc_dec(ctx, target, false, false, expr.span),
        PostfixUnaryOp::NonNull => Err(CodegenError::unsupported(
            "postfix `!` operator is not supported in codegen MVP",
            expr.span,
        )),
    }
}

/// Emits prefix/postfix increment or decrement while evaluating the target lvalue exactly once.
fn emit_inc_dec<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    target: &Expr,
    is_inc: bool,
    is_prefix: bool,
    span: Span,
) -> Result<Option<BasicValueEnum<'ctx>>, CodegenError> {
    let Some((ptr, elem_llvm_ty, elem_ty_id)) = emit_lvalue(ctx, target)? else {
        return Ok(None);
    };
    let old_val = ctx
        .builder
        .build_load(elem_llvm_ty, ptr, "incdec_old")
        .map_err(|err| {
            CodegenError::ir_generation(format!("failed to load target for inc/dec: {err}"), span)
        })?;

    let new_val: BasicValueEnum<'ctx> = match ctx.model.types.get(elem_ty_id) {
        Ty::Primitive(prim) if prim.is_integer() => {
            let int_ty = elem_llvm_ty.into_int_type();
            let one = int_ty.const_int(1, false);
            let old_int = old_val.into_int_value();
            if is_inc {
                ctx.builder.build_int_add(old_int, one, "inc")
            } else {
                ctx.builder.build_int_sub(old_int, one, "dec")
            }
            .map(Into::into)
            .map_err(|err| {
                CodegenError::ir_generation(format!("failed to emit integer inc/dec: {err}"), span)
            })?
        }
        Ty::Primitive(prim) if prim.is_float() => {
            let float_ty = elem_llvm_ty.into_float_type();
            let one = float_ty.const_float(1.0);
            let old_flt = old_val.into_float_value();
            if is_inc {
                ctx.builder.build_float_add(old_flt, one, "finc")
            } else {
                ctx.builder.build_float_sub(old_flt, one, "fdec")
            }
            .map(Into::into)
            .map_err(|err| {
                CodegenError::ir_generation(format!("failed to emit float inc/dec: {err}"), span)
            })?
        }
        _ => {
            return Err(CodegenError::semantic_inconsistency(
                "increment/decrement target must have a numeric semantic type",
                span,
            ));
        }
    };

    ctx.builder.build_store(ptr, new_val).map_err(|err| {
        CodegenError::ir_generation(
            format!("failed to store updated inc/dec value: {err}"),
            span,
        )
    })?;

    Ok(Some(if is_prefix { new_val } else { old_val }))
}

/// Emits LLVM IR for binary expressions including short-circuit `&&`/`||`.
fn emit_binary<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    op: BinaryOp,
    left: &Expr,
    right: &Expr,
) -> Result<Option<BasicValueEnum<'ctx>>, CodegenError> {
    match op {
        BinaryOp::LogicalAnd => return emit_logical_short_circuit(ctx, expr, left, right, true),
        BinaryOp::LogicalOr => return emit_logical_short_circuit(ctx, expr, left, right, false),
        BinaryOp::NullCoalescing => {
            return Err(CodegenError::unsupported(
                "null-coalescing `??` is not supported in codegen MVP",
                expr.span,
            ));
        }
        _ => {}
    }

    let lhs_ty = ctx.canonical_ty(ctx.resolve_node_type(left.id, left.span)?, left.span)?;
    let rhs_ty = ctx.canonical_ty(ctx.resolve_node_type(right.id, right.span)?, right.span)?;
    let Some(lhs_val) = emit_rvalue(ctx, left)? else {
        return Ok(None);
    };
    let Some(rhs_val) = emit_rvalue(ctx, right)? else {
        return Ok(None);
    };
    emit_binary_op(ctx, op, lhs_ty, lhs_val, rhs_ty, rhs_val, expr.span).map(Some)
}

/// Emits short-circuit `&&` (`is_and == true`) or `||` (`is_and == false`) using `phi i1`.
///
/// Evaluates `left` first and branches either to `rhs_bb` or directly to `merge_bb` with the
/// short-circuit constant (`false` for `&&`, `true` for `||`), guaranteeing `right` is never
/// evaluated when short-circuited. Tracks the actual post-emission insert blocks (`lhs_end_bb`
/// and `rhs_end_bb`) so nested short-circuit or ternary expressions inside either operand wire into
/// the `phi` node accurately. If `left` diverges (`never`), returns `Ok(None)` immediately; if
/// `right` diverges, `merge_bb` is reachable only along the short-circuit edge and yields the
/// short-circuit constant without a `phi`.
fn emit_logical_short_circuit<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    left: &Expr,
    right: &Expr,
    is_and: bool,
) -> Result<Option<BasicValueEnum<'ctx>>, CodegenError> {
    let Some(lhs_val_enum) = emit_rvalue(ctx, left)? else {
        return Ok(None);
    };
    let lhs_bool = lhs_val_enum.into_int_value();
    let lhs_end_bb = ctx.current_insert_block(left.span)?;

    let (rhs_name, merge_name, short_int) = if is_and {
        ("land_rhs", "land_merge", 0)
    } else {
        ("lor_rhs", "lor_merge", 1)
    };
    let rhs_bb = ctx.append_block(rhs_name, expr.span)?;
    let merge_bb = ctx.append_block(merge_name, expr.span)?;
    let bool_ty = ctx.context.bool_type();
    let short_val = bool_ty.const_int(short_int, false);

    if is_and {
        ctx.builder
            .build_conditional_branch(lhs_bool, rhs_bb, merge_bb)
    } else {
        ctx.builder
            .build_conditional_branch(lhs_bool, merge_bb, rhs_bb)
    }
    .map_err(|err| {
        CodegenError::ir_generation(format!("failed to emit logical branch: {err}"), expr.span)
    })?;

    ctx.builder.position_at_end(rhs_bb);
    let rhs_res = emit_rvalue(ctx, right)?;
    if let (Some(rhs_val), false) = (rhs_res, ctx.current_block_terminated()) {
        let rhs_int = rhs_val.into_int_value();
        let rhs_end_bb = ctx.current_insert_block(right.span)?;
        ctx.builder
            .build_unconditional_branch(merge_bb)
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to branch to logical merge: {err}"),
                    expr.span,
                )
            })?;

        ctx.builder.position_at_end(merge_bb);
        let phi = ctx.builder.build_phi(bool_ty, "lval").map_err(|err| {
            CodegenError::ir_generation(format!("failed to emit logical phi: {err}"), expr.span)
        })?;
        phi.add_incoming(&[(&short_val, lhs_end_bb), (&rhs_int, rhs_end_bb)]);
        Ok(Some(phi.as_basic_value()))
    } else {
        // RHS diverged, so `merge_bb` has `lhs_end_bb` as its sole predecessor with `short_val`.
        ctx.builder.position_at_end(merge_bb);
        Ok(Some(short_val.into()))
    }
}

/// Emits an assignment or compound assignment expression, evaluating the lvalue address once.
fn emit_assign<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    op: AssignOp,
    target: &Expr,
    value: &Expr,
) -> Result<Option<BasicValueEnum<'ctx>>, CodegenError> {
    match op {
        AssignOp::LogicalAndAssign => {
            return emit_logical_assign(ctx, expr, target, value, true);
        }
        AssignOp::LogicalOrAssign => {
            return emit_logical_assign(ctx, expr, target, value, false);
        }
        AssignOp::NullCoalescingAssign => {
            return Err(CodegenError::unsupported(
                "null-coalescing assignment `??=` is not supported in codegen MVP",
                expr.span,
            ));
        }
        _ => {}
    }

    let Some((ptr, elem_llvm_ty, lhs_ty)) = emit_lvalue(ctx, target)? else {
        return Ok(None);
    };

    let stored_val = if let Some(bin_op) = op.to_binary_op() {
        let lhs_val = ctx
            .builder
            .build_load(elem_llvm_ty, ptr, "assign_lhs")
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to load lhs for compound assignment: {err}"),
                    expr.span,
                )
            })?;
        let rhs_ty = ctx.canonical_ty(ctx.resolve_node_type(value.id, value.span)?, value.span)?;
        let Some(rhs_val) = emit_rvalue(ctx, value)? else {
            return Ok(None);
        };
        emit_binary_op(ctx, bin_op, lhs_ty, lhs_val, rhs_ty, rhs_val, expr.span)?
    } else {
        let Some(rhs_val) = emit_rvalue(ctx, value)? else {
            return Ok(None);
        };
        rhs_val
    };

    ctx.builder.build_store(ptr, stored_val).map_err(|err| {
        CodegenError::ir_generation(format!("failed to store assigned value: {err}"), expr.span)
    })?;

    Ok(Some(stored_val))
}

/// Emits short-circuit `&&=` or `||=`, skipping both RHS evaluation and store when short-circuited.
///
/// Resolves the lvalue address of `target` once, loads its current `bool` value, and branches to
/// `merge_bb` on short-circuit (`false` for `&&=`, `true` for `||=`) without evaluating `value`
/// or emitting a `store`. Along the non-short-circuit `rhs_bb` path, evaluates `value`, stores
/// the result back to `target` when non-diverging, and merges the final `i1` result in `merge_bb`
/// via `phi` using the actual post-emission predecessor blocks. If `target` evaluation diverges,
/// returns `Ok(None)`; if `value` diverges, `merge_bb` receives only the short-circuit constant.
fn emit_logical_assign<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    target: &Expr,
    value: &Expr,
    is_and: bool,
) -> Result<Option<BasicValueEnum<'ctx>>, CodegenError> {
    let Some((ptr, elem_llvm_ty, _)) = emit_lvalue(ctx, target)? else {
        return Ok(None);
    };
    let lhs_bool = ctx
        .builder
        .build_load(elem_llvm_ty, ptr, "lassign_lhs")
        .map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to load lhs for logical assignment: {err}"),
                expr.span,
            )
        })?
        .into_int_value();
    let lhs_end_bb = ctx.current_insert_block(target.span)?;

    let (rhs_name, merge_name, short_int) = if is_and {
        ("land_assign_rhs", "land_assign_merge", 0)
    } else {
        ("lor_assign_rhs", "lor_assign_merge", 1)
    };
    let rhs_bb = ctx.append_block(rhs_name, expr.span)?;
    let merge_bb = ctx.append_block(merge_name, expr.span)?;
    let bool_ty = ctx.context.bool_type();
    let short_val = bool_ty.const_int(short_int, false);

    if is_and {
        ctx.builder
            .build_conditional_branch(lhs_bool, rhs_bb, merge_bb)
    } else {
        ctx.builder
            .build_conditional_branch(lhs_bool, merge_bb, rhs_bb)
    }
    .map_err(|err| {
        CodegenError::ir_generation(
            format!("failed to emit logical assignment branch: {err}"),
            expr.span,
        )
    })?;

    ctx.builder.position_at_end(rhs_bb);
    let rhs_res = emit_rvalue(ctx, value)?;
    if let (Some(rhs_val), false) = (rhs_res, ctx.current_block_terminated()) {
        ctx.builder.build_store(ptr, rhs_val).map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to store logical assignment value: {err}"),
                expr.span,
            )
        })?;
        let rhs_int = rhs_val.into_int_value();
        let rhs_end_bb = ctx.current_insert_block(value.span)?;
        ctx.builder
            .build_unconditional_branch(merge_bb)
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to branch to logical assignment merge: {err}"),
                    expr.span,
                )
            })?;

        ctx.builder.position_at_end(merge_bb);
        let phi = ctx
            .builder
            .build_phi(bool_ty, "lassign_val")
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to emit logical assignment phi: {err}"),
                    expr.span,
                )
            })?;
        phi.add_incoming(&[(&short_val, lhs_end_bb), (&rhs_int, rhs_end_bb)]);
        Ok(Some(phi.as_basic_value()))
    } else {
        // RHS diverged without storing; only the short-circuit edge reaches `merge_bb`.
        ctx.builder.position_at_end(merge_bb);
        Ok(Some(short_val.into()))
    }
}

/// Emits a ternary conditional `cond ? then_expr : else_expr` with SSA `phi` merging and `void`/`never` support.
///
/// Evaluates `condition` first (propagating `Ok(None)` if it diverges), then emits `then_expr` and
/// `else_expr` into separate `ternary_then` and `ternary_else` blocks. Value production is enabled
/// only when `want_value` is `true` and the canonical expression type is neither `void` nor `never`.
/// Depending on which arms reach their end without diverging:
/// - Both diverge: omits `ternary_merge` and returns `Ok(None)`.
/// - One arm diverges: connects the sole surviving arm to `ternary_merge` and forwards its value directly.
/// - Both arms survive: merges them in `ternary_merge` and emits a `phi` node when `produces_value` is `true`.
fn emit_ternary<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    condition: &Expr,
    then_expr: &Expr,
    else_expr: &Expr,
    want_value: bool,
) -> Result<Option<BasicValueEnum<'ctx>>, CodegenError> {
    let raw_ty = ctx.resolve_node_type(expr.id, expr.span)?;
    let canon_ty = ctx.canonical_ty(raw_ty, expr.span)?;
    let produces_value =
        want_value && canon_ty != ctx.model.types.void() && canon_ty != ctx.model.types.never();

    let Some(cond_val_enum) = emit_rvalue(ctx, condition)? else {
        return Ok(None);
    };
    let cond_val = cond_val_enum.into_int_value();

    let then_bb = ctx.append_block("ternary_then", then_expr.span)?;
    let else_bb = ctx.append_block("ternary_else", else_expr.span)?;
    ctx.builder
        .build_conditional_branch(cond_val, then_bb, else_bb)
        .map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to emit ternary conditional branch: {err}"),
                expr.span,
            )
        })?;

    ctx.builder.position_at_end(then_bb);
    let then_out = emit_ternary_branch(ctx, then_expr, produces_value)?;

    ctx.builder.position_at_end(else_bb);
    let else_out = emit_ternary_branch(ctx, else_expr, produces_value)?;

    match (then_out, else_out) {
        (None, None) => Ok(None),
        (Some((val_opt, pred_bb)), None) | (None, Some((val_opt, pred_bb))) => {
            let merge_bb = ctx.append_block("ternary_merge", expr.span)?;
            ctx.builder.position_at_end(pred_bb);
            ctx.builder
                .build_unconditional_branch(merge_bb)
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to branch from ternary arm to merge: {err}"),
                        expr.span,
                    )
                })?;
            ctx.builder.position_at_end(merge_bb);
            Ok(val_opt)
        }
        (Some((v1_opt, bb1)), Some((v2_opt, bb2))) => {
            let merge_bb = ctx.append_block("ternary_merge", expr.span)?;
            ctx.builder.position_at_end(bb1);
            ctx.builder
                .build_unconditional_branch(merge_bb)
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to branch from ternary then-arm to merge: {err}"),
                        then_expr.span,
                    )
                })?;
            ctx.builder.position_at_end(bb2);
            ctx.builder
                .build_unconditional_branch(merge_bb)
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to branch from ternary else-arm to merge: {err}"),
                        else_expr.span,
                    )
                })?;
            ctx.builder.position_at_end(merge_bb);

            if produces_value {
                let (Some(v1), Some(v2)) = (v1_opt, v2_opt) else {
                    return Err(CodegenError::semantic_inconsistency(
                        "non-void ternary branch produced no value",
                        expr.span,
                    ));
                };
                let phi_ty = ctx.types.lower_basic_type(canon_ty, expr.span)?;
                let phi = ctx.builder.build_phi(phi_ty, "ternary").map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to emit ternary phi: {err}"),
                        expr.span,
                    )
                })?;
                phi.add_incoming(&[(&v1, bb1), (&v2, bb2)]);
                Ok(Some(phi.as_basic_value()))
            } else {
                Ok(None)
            }
        }
    }
}

/// Emits one branch of a ternary conditional, returning `(value_if_needed, end_block)` unless the branch diverges.
///
/// Evaluates `branch_expr` as an R-value when `produces_value` is `true`, or in discard position via
/// `emit_expr_discard` otherwise. Returns `Ok(None)` if the branch diverges or terminates the
/// active block (e.g. via a `never` call or control-flow transfer), and otherwise captures the
/// builder's actual post-emission insert block (`end_block`) so nested control flow inside the
/// branch is wired accurately into the parent ternary's merge block.
fn emit_ternary_branch<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    branch_expr: &Expr,
    produces_value: bool,
) -> Result<
    Option<(
        Option<BasicValueEnum<'ctx>>,
        inkwell::basic_block::BasicBlock<'ctx>,
    )>,
    CodegenError,
> {
    if produces_value {
        let Some(val) = emit_rvalue(ctx, branch_expr)? else {
            return Ok(None);
        };
        if ctx.current_block_terminated() {
            return Ok(None);
        }
        let end_bb = ctx.current_insert_block(branch_expr.span)?;
        Ok(Some((Some(val), end_bb)))
    } else {
        emit_expr_discard(ctx, branch_expr)?;
        if ctx.current_block_terminated() {
            return Ok(None);
        }
        let end_bb = ctx.current_insert_block(branch_expr.span)?;
        Ok(Some((None, end_bb)))
    }
}

/// Dispatches arithmetic, bitwise, shift, exponentiation, and comparison operations on lowered values.
fn emit_binary_op<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    op: BinaryOp,
    lhs_ty: TyId,
    lhs_val: BasicValueEnum<'ctx>,
    _rhs_ty: TyId,
    rhs_val: BasicValueEnum<'ctx>,
    span: Span,
) -> Result<BasicValueEnum<'ctx>, CodegenError> {
    match op {
        BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem => {
            emit_arith_op(ctx, op, lhs_ty, lhs_val, rhs_val, span)
        }
        BinaryOp::Pow => emit_pow_op(ctx, lhs_ty, lhs_val, rhs_val, span),
        BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor => emit_bitwise_op(
            ctx,
            op,
            lhs_val.into_int_value(),
            rhs_val.into_int_value(),
            span,
        ),
        BinaryOp::Shl | BinaryOp::Shr | BinaryOp::Ushr => emit_shift_op(
            ctx,
            op,
            lhs_ty,
            lhs_val.into_int_value(),
            rhs_val.into_int_value(),
            span,
        ),
        BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge | BinaryOp::Eq | BinaryOp::Ne => {
            emit_cmp_op(ctx, op, lhs_ty, lhs_val, rhs_val, span)
        }
        BinaryOp::LogicalAnd | BinaryOp::LogicalOr | BinaryOp::NullCoalescing => {
            Err(CodegenError::unsupported(
                format!("binary operator `{op}` is not supported in codegen MVP"),
                span,
            ))
        }
    }
}

/// Emits signed/unsigned integer or floating-point `+`, `-`, `*`, `/`, `%`.
fn emit_arith_op<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    op: BinaryOp,
    operand_ty: TyId,
    lhs_val: BasicValueEnum<'ctx>,
    rhs_val: BasicValueEnum<'ctx>,
    span: Span,
) -> Result<BasicValueEnum<'ctx>, CodegenError> {
    match ctx.model.types.get(operand_ty) {
        Ty::Primitive(prim) if prim.is_integer() => {
            let l = lhs_val.into_int_value();
            let r = rhs_val.into_int_value();
            let res = match op {
                BinaryOp::Add => ctx.builder.build_int_add(l, r, "add"),
                BinaryOp::Sub => ctx.builder.build_int_sub(l, r, "sub"),
                BinaryOp::Mul => ctx.builder.build_int_mul(l, r, "mul"),
                BinaryOp::Div if prim.is_signed_int() => {
                    ctx.builder.build_int_signed_div(l, r, "sdiv")
                }
                BinaryOp::Div => ctx.builder.build_int_unsigned_div(l, r, "udiv"),
                BinaryOp::Rem if prim.is_signed_int() => {
                    ctx.builder.build_int_signed_rem(l, r, "srem")
                }
                BinaryOp::Rem => ctx.builder.build_int_unsigned_rem(l, r, "urem"),
                _ => unreachable!("non-arithmetic op passed to emit_arith_op"),
            };
            res.map(Into::into).map_err(|err| {
                CodegenError::ir_generation(format!("failed to emit integer `{op}`: {err}"), span)
            })
        }
        Ty::Primitive(prim) if prim.is_float() => {
            let l = lhs_val.into_float_value();
            let r = rhs_val.into_float_value();
            let res = match op {
                BinaryOp::Add => ctx.builder.build_float_add(l, r, "fadd"),
                BinaryOp::Sub => ctx.builder.build_float_sub(l, r, "fsub"),
                BinaryOp::Mul => ctx.builder.build_float_mul(l, r, "fmul"),
                BinaryOp::Div => ctx.builder.build_float_div(l, r, "fdiv"),
                BinaryOp::Rem => ctx.builder.build_float_rem(l, r, "frem"),
                _ => unreachable!("non-arithmetic op passed to emit_arith_op"),
            };
            res.map(Into::into).map_err(|err| {
                CodegenError::ir_generation(format!("failed to emit float `{op}`: {err}"), span)
            })
        }
        Ty::Primitive(PrimitiveTy::String) => Err(CodegenError::unsupported(
            "`string` concatenation is not supported in codegen MVP",
            span,
        )),
        _ => Err(CodegenError::semantic_inconsistency(
            format!("invalid operand type for `{op}`"),
            span,
        )),
    }
}

/// Emits `**` exponentiation via `llvm.pow` for floats or an internal squaring helper for integers.
fn emit_pow_op<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    operand_ty: TyId,
    lhs_val: BasicValueEnum<'ctx>,
    rhs_val: BasicValueEnum<'ctx>,
    span: Span,
) -> Result<BasicValueEnum<'ctx>, CodegenError> {
    match ctx.model.types.get(operand_ty).clone() {
        Ty::Primitive(prim) if prim.is_float() => {
            let float_ty = lhs_val.into_float_value().get_type();
            let intrinsic = Intrinsic::find("llvm.pow").ok_or_else(|| {
                CodegenError::ir_generation("failed to locate `llvm.pow` intrinsic", span)
            })?;
            let pow_fn = intrinsic
                .get_declaration(&ctx.module, &[float_ty.into()])
                .ok_or_else(|| {
                    CodegenError::ir_generation(
                        "failed to declare `llvm.pow` intrinsic for float type",
                        span,
                    )
                })?;
            let call = ctx
                .builder
                .build_call(pow_fn, &[lhs_val.into(), rhs_val.into()], "fpow")
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to emit `llvm.pow` call: {err}"),
                        span,
                    )
                })?;
            call.try_as_basic_value().basic().ok_or_else(|| {
                CodegenError::ir_generation("expected return value from `llvm.pow`", span)
            })
        }
        Ty::Primitive(prim) if prim.is_integer() => {
            let int_ty = lhs_val.into_int_value().get_type();
            let bits = int_ty.get_bit_width();
            let is_signed = prim.is_signed_int();
            let helper = get_or_emit_int_pow_helper(ctx, int_ty, bits, is_signed, span)?;
            let call = ctx
                .builder
                .build_call(helper, &[lhs_val.into(), rhs_val.into()], "ipow")
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to emit integer pow helper call: {err}"),
                        span,
                    )
                })?;
            call.try_as_basic_value().basic().ok_or_else(|| {
                CodegenError::ir_generation("expected return value from integer pow helper", span)
            })
        }
        _ => Err(CodegenError::semantic_inconsistency(
            "exponentiation `**` requires numeric operands",
            span,
        )),
    }
}

/// Returns a cached or newly generated internal helper (`__ih_pow_{i|u}{bits}`) for integer `**`.
///
/// LLVM IR has no built-in integer exponentiation instruction, so this emits a self-contained
/// exponentiation-by-squaring loop with `Internal` linkage (avoiding any `libm` dependency).
/// Edge cases follow Incolith integer semantics: `0 ** 0 == 1`, and negative exponents on signed
/// integers return `0` (truncating toward zero like integer division). The active builder insert
/// block is saved and restored so mid-expression helper emission does not disturb the caller.
fn get_or_emit_int_pow_helper<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    int_ty: IntType<'ctx>,
    bits: u32,
    is_signed: bool,
    span: Span,
) -> Result<FunctionValue<'ctx>, CodegenError> {
    let key = (bits, is_signed);
    if let Some(&existing) = ctx.pow_helpers.get(&key) {
        return Ok(existing);
    }

    // Preserve the caller's builder position before emitting a separate helper function body.
    let saved_bb = ctx.builder.get_insert_block();
    let fn_name = format!("__ih_pow_{}{}", if is_signed { 'i' } else { 'u' }, bits);
    let fn_ty = int_ty.fn_type(&[int_ty.into(), int_ty.into()], false);
    let fn_val = ctx
        .module
        .add_function(&fn_name, fn_ty, Some(Linkage::Internal));

    let entry_bb = ctx.context.append_basic_block(fn_val, "entry");
    let loop_cond_bb = ctx.context.append_basic_block(fn_val, "loop_cond");
    let loop_body_bb = ctx.context.append_basic_block(fn_val, "loop_body");
    let mul_res_bb = ctx.context.append_basic_block(fn_val, "mul_res");
    let step_bb = ctx.context.append_basic_block(fn_val, "step");
    let exit_bb = ctx.context.append_basic_block(fn_val, "exit");

    let build_res = (|| -> Result<(), CodegenError> {
        let base_arg = fn_val
            .get_nth_param(0)
            .ok_or_else(|| CodegenError::ir_generation("missing pow base param", span))?
            .into_int_value();
        let exp_arg = fn_val
            .get_nth_param(1)
            .ok_or_else(|| CodegenError::ir_generation("missing pow exp param", span))?
            .into_int_value();

        let zero = int_ty.const_int(0, false);
        let one = int_ty.const_int(1, false);

        ctx.builder.position_at_end(entry_bb);
        // Initialize `res = 1` in entry allocas so `exp == 0` (including `0 ** 0`) yields `1`.
        let res_ptr = ctx.builder.build_alloca(int_ty, "res").map_err(|err| {
            CodegenError::ir_generation(format!("pow alloca failed: {err}"), span)
        })?;
        let base_ptr = ctx.builder.build_alloca(int_ty, "b").map_err(|err| {
            CodegenError::ir_generation(format!("pow alloca failed: {err}"), span)
        })?;
        let exp_ptr = ctx.builder.build_alloca(int_ty, "e").map_err(|err| {
            CodegenError::ir_generation(format!("pow alloca failed: {err}"), span)
        })?;

        ctx.builder
            .build_store(res_ptr, one)
            .map_err(|err| CodegenError::ir_generation(format!("pow store failed: {err}"), span))?;
        ctx.builder
            .build_store(base_ptr, base_arg)
            .map_err(|err| CodegenError::ir_generation(format!("pow store failed: {err}"), span))?;
        ctx.builder
            .build_store(exp_ptr, exp_arg)
            .map_err(|err| CodegenError::ir_generation(format!("pow store failed: {err}"), span))?;

        if is_signed {
            // Return `0` immediately for negative signed exponents (matching integer truncation).
            let neg_ret_bb = ctx.context.append_basic_block(fn_val, "neg_ret");
            let is_neg = ctx
                .builder
                .build_int_compare(IntPredicate::SLT, exp_arg, zero, "is_neg_exp")
                .map_err(|err| {
                    CodegenError::ir_generation(format!("pow icmp failed: {err}"), span)
                })?;
            ctx.builder
                .build_conditional_branch(is_neg, neg_ret_bb, loop_cond_bb)
                .map_err(|err| {
                    CodegenError::ir_generation(format!("pow br failed: {err}"), span)
                })?;

            ctx.builder.position_at_end(neg_ret_bb);
            ctx.builder.build_return(Some(&zero)).map_err(|err| {
                CodegenError::ir_generation(format!("pow ret failed: {err}"), span)
            })?;
        } else {
            ctx.builder
                .build_unconditional_branch(loop_cond_bb)
                .map_err(|err| {
                    CodegenError::ir_generation(format!("pow br failed: {err}"), span)
                })?;
        }

        // Loop condition: continue while remaining exponent bits are non-zero (`e != 0`).
        ctx.builder.position_at_end(loop_cond_bb);
        let cur_exp = ctx
            .builder
            .build_load(int_ty, exp_ptr, "cur_e")
            .map_err(|err| CodegenError::ir_generation(format!("pow load failed: {err}"), span))?
            .into_int_value();
        let has_exp = ctx
            .builder
            .build_int_compare(IntPredicate::NE, cur_exp, zero, "has_e")
            .map_err(|err| CodegenError::ir_generation(format!("pow icmp failed: {err}"), span))?;
        ctx.builder
            .build_conditional_branch(has_exp, loop_body_bb, exit_bb)
            .map_err(|err| CodegenError::ir_generation(format!("pow br failed: {err}"), span))?;

        // Loop body: multiply `res` by `b` when the least-significant bit of `e` is set (`e & 1 != 0`).
        ctx.builder.position_at_end(loop_body_bb);
        let e_val = ctx
            .builder
            .build_load(int_ty, exp_ptr, "e_val")
            .map_err(|err| CodegenError::ir_generation(format!("pow load failed: {err}"), span))?
            .into_int_value();
        let lsb = ctx
            .builder
            .build_and(e_val, one, "lsb")
            .map_err(|err| CodegenError::ir_generation(format!("pow and failed: {err}"), span))?;
        let is_odd = ctx
            .builder
            .build_int_compare(IntPredicate::NE, lsb, zero, "is_odd")
            .map_err(|err| CodegenError::ir_generation(format!("pow icmp failed: {err}"), span))?;
        ctx.builder
            .build_conditional_branch(is_odd, mul_res_bb, step_bb)
            .map_err(|err| CodegenError::ir_generation(format!("pow br failed: {err}"), span))?;

        ctx.builder.position_at_end(mul_res_bb);
        let cur_res = ctx
            .builder
            .build_load(int_ty, res_ptr, "cur_r")
            .map_err(|err| CodegenError::ir_generation(format!("pow load failed: {err}"), span))?
            .into_int_value();
        let cur_b = ctx
            .builder
            .build_load(int_ty, base_ptr, "cur_b")
            .map_err(|err| CodegenError::ir_generation(format!("pow load failed: {err}"), span))?
            .into_int_value();
        let next_res = ctx
            .builder
            .build_int_mul(cur_res, cur_b, "next_r")
            .map_err(|err| CodegenError::ir_generation(format!("pow mul failed: {err}"), span))?;
        ctx.builder
            .build_store(res_ptr, next_res)
            .map_err(|err| CodegenError::ir_generation(format!("pow store failed: {err}"), span))?;
        ctx.builder
            .build_unconditional_branch(step_bb)
            .map_err(|err| CodegenError::ir_generation(format!("pow br failed: {err}"), span))?;

        // Step block: square `b` and shift `e` right logically (`e >>>= 1`) for the next bit.
        ctx.builder.position_at_end(step_bb);
        let step_b = ctx
            .builder
            .build_load(int_ty, base_ptr, "step_b")
            .map_err(|err| CodegenError::ir_generation(format!("pow load failed: {err}"), span))?
            .into_int_value();
        let next_b = ctx
            .builder
            .build_int_mul(step_b, step_b, "next_b")
            .map_err(|err| CodegenError::ir_generation(format!("pow mul failed: {err}"), span))?;
        ctx.builder
            .build_store(base_ptr, next_b)
            .map_err(|err| CodegenError::ir_generation(format!("pow store failed: {err}"), span))?;
        let step_e = ctx
            .builder
            .build_load(int_ty, exp_ptr, "step_e")
            .map_err(|err| CodegenError::ir_generation(format!("pow load failed: {err}"), span))?
            .into_int_value();
        let next_e = ctx
            .builder
            .build_right_shift(step_e, one, false, "next_e")
            .map_err(|err| CodegenError::ir_generation(format!("pow shr failed: {err}"), span))?;
        ctx.builder
            .build_store(exp_ptr, next_e)
            .map_err(|err| CodegenError::ir_generation(format!("pow store failed: {err}"), span))?;
        ctx.builder
            .build_unconditional_branch(loop_cond_bb)
            .map_err(|err| CodegenError::ir_generation(format!("pow br failed: {err}"), span))?;

        ctx.builder.position_at_end(exit_bb);
        let final_res = ctx
            .builder
            .build_load(int_ty, res_ptr, "final_r")
            .map_err(|err| CodegenError::ir_generation(format!("pow load failed: {err}"), span))?;
        ctx.builder
            .build_return(Some(&final_res))
            .map_err(|err| CodegenError::ir_generation(format!("pow ret failed: {err}"), span))?;
        Ok(())
    })();

    if let Some(bb) = saved_bb {
        ctx.builder.position_at_end(bb);
    }

    build_res?;
    ctx.pow_helpers.insert(key, fn_val);
    Ok(fn_val)
}

/// Emits bitwise `&`, `|`, `^` on integer values.
fn emit_bitwise_op<'ctx>(
    ctx: &CodegenCtx<'ctx, '_>,
    op: BinaryOp,
    lhs: IntValue<'ctx>,
    rhs: IntValue<'ctx>,
    span: Span,
) -> Result<BasicValueEnum<'ctx>, CodegenError> {
    let res = match op {
        BinaryOp::BitAnd => ctx.builder.build_and(lhs, rhs, "and"),
        BinaryOp::BitOr => ctx.builder.build_or(lhs, rhs, "or"),
        BinaryOp::BitXor => ctx.builder.build_xor(lhs, rhs, "xor"),
        _ => unreachable!("non-bitwise op passed to emit_bitwise_op"),
    };
    res.map(Into::into)
        .map_err(|err| CodegenError::ir_generation(format!("failed to emit `{op}`: {err}"), span))
}

/// Emits wrapping bit-shifts (`<<`, `>>`, `>>>`) by width-matching and masking the shift amount.
fn emit_shift_op<'ctx>(
    ctx: &CodegenCtx<'ctx, '_>,
    op: BinaryOp,
    lhs_ty: TyId,
    lhs: IntValue<'ctx>,
    rhs: IntValue<'ctx>,
    span: Span,
) -> Result<BasicValueEnum<'ctx>, CodegenError> {
    let is_lhs_signed = matches!(
        ctx.model.types.get(lhs_ty),
        Ty::Primitive(prim) if prim.is_signed_int()
    );
    let lhs_int_ty = lhs.get_type();
    let lhs_bits = lhs_int_ty.get_bit_width();
    let rhs_bits = rhs.get_type().get_bit_width();

    let rhs_matched = if rhs_bits == lhs_bits {
        rhs
    } else if rhs_bits > lhs_bits {
        ctx.builder
            .build_int_truncate(rhs, lhs_int_ty, "sh_trunc")
            .map_err(|err| {
                CodegenError::ir_generation(format!("failed to truncate shift count: {err}"), span)
            })?
    } else {
        ctx.builder
            .build_int_z_extend(rhs, lhs_int_ty, "sh_zext")
            .map_err(|err| {
                CodegenError::ir_generation(format!("failed to extend shift count: {err}"), span)
            })?
    };

    let mask = lhs_int_ty.const_int((lhs_bits - 1) as u64, false);
    let masked_rhs = ctx
        .builder
        .build_and(rhs_matched, mask, "sh_mask")
        .map_err(|err| {
            CodegenError::ir_generation(format!("failed to mask shift count: {err}"), span)
        })?;

    let res = match op {
        BinaryOp::Shl => ctx.builder.build_left_shift(lhs, masked_rhs, "shl"),
        BinaryOp::Shr => ctx
            .builder
            .build_right_shift(lhs, masked_rhs, is_lhs_signed, "shr"),
        BinaryOp::Ushr => ctx
            .builder
            .build_right_shift(lhs, masked_rhs, false, "ushr"),
        _ => unreachable!("non-shift op passed to emit_shift_op"),
    };
    res.map(Into::into)
        .map_err(|err| CodegenError::ir_generation(format!("failed to emit `{op}`: {err}"), span))
}

/// Emits relational and equality comparisons (`<`, `<=`, `>`, `>=`, `==`, `!=`) returning `i1`.
pub(crate) fn emit_cmp_op<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    op: BinaryOp,
    operand_ty: TyId,
    lhs_val: BasicValueEnum<'ctx>,
    rhs_val: BasicValueEnum<'ctx>,
    span: Span,
) -> Result<BasicValueEnum<'ctx>, CodegenError> {
    match ctx.model.types.get(operand_ty) {
        Ty::Primitive(prim) if prim.is_integer() || *prim == PrimitiveTy::Char => {
            let signed = prim.is_signed_int();
            let pred = match op {
                BinaryOp::Eq => IntPredicate::EQ,
                BinaryOp::Ne => IntPredicate::NE,
                BinaryOp::Lt if signed => IntPredicate::SLT,
                BinaryOp::Lt => IntPredicate::ULT,
                BinaryOp::Le if signed => IntPredicate::SLE,
                BinaryOp::Le => IntPredicate::ULE,
                BinaryOp::Gt if signed => IntPredicate::SGT,
                BinaryOp::Gt => IntPredicate::UGT,
                BinaryOp::Ge if signed => IntPredicate::SGE,
                BinaryOp::Ge => IntPredicate::UGE,
                _ => unreachable!("non-cmp op passed to emit_cmp_op"),
            };
            ctx.builder
                .build_int_compare(
                    pred,
                    lhs_val.into_int_value(),
                    rhs_val.into_int_value(),
                    "icmp",
                )
                .map(Into::into)
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to emit integer comparison: {err}"),
                        span,
                    )
                })
        }
        Ty::Primitive(PrimitiveTy::Bool) => {
            let pred = match op {
                BinaryOp::Eq => IntPredicate::EQ,
                BinaryOp::Ne => IntPredicate::NE,
                _ => {
                    return Err(CodegenError::semantic_inconsistency(
                        format!("unsupported comparison `{op}` on `bool`"),
                        span,
                    ));
                }
            };
            ctx.builder
                .build_int_compare(
                    pred,
                    lhs_val.into_int_value(),
                    rhs_val.into_int_value(),
                    "bcmp",
                )
                .map(Into::into)
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to emit bool comparison: {err}"),
                        span,
                    )
                })
        }
        Ty::Primitive(prim) if prim.is_float() => {
            let pred = match op {
                BinaryOp::Eq => FloatPredicate::OEQ,
                BinaryOp::Ne => FloatPredicate::UNE,
                BinaryOp::Lt => FloatPredicate::OLT,
                BinaryOp::Le => FloatPredicate::OLE,
                BinaryOp::Gt => FloatPredicate::OGT,
                BinaryOp::Ge => FloatPredicate::OGE,
                _ => unreachable!("non-cmp op passed to emit_cmp_op"),
            };
            ctx.builder
                .build_float_compare(
                    pred,
                    lhs_val.into_float_value(),
                    rhs_val.into_float_value(),
                    "fcmp",
                )
                .map(Into::into)
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to emit float comparison: {err}"),
                        span,
                    )
                })
        }
        Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr) => {
            let pred = match op {
                BinaryOp::Eq => IntPredicate::EQ,
                BinaryOp::Ne => IntPredicate::NE,
                _ => {
                    return Err(CodegenError::semantic_inconsistency(
                        format!("unsupported pointer comparison `{op}`"),
                        span,
                    ));
                }
            };
            let ptr_int_ty = ctx.pointer_int_type();
            let lhs_int = ctx
                .builder
                .build_ptr_to_int(lhs_val.into_pointer_value(), ptr_int_ty, "p2i_l")
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to convert lhs pointer for comparison: {err}"),
                        span,
                    )
                })?;
            let rhs_int = ctx
                .builder
                .build_ptr_to_int(rhs_val.into_pointer_value(), ptr_int_ty, "p2i_r")
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to convert rhs pointer for comparison: {err}"),
                        span,
                    )
                })?;
            ctx.builder
                .build_int_compare(pred, lhs_int, rhs_int, "pcmp")
                .map(Into::into)
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to emit pointer comparison: {err}"),
                        span,
                    )
                })
        }
        Ty::Named { symbol, .. }
            if matches!(
                ctx.model.symbols.get(*symbol).kind,
                SymbolKind::Struct { .. }
            ) =>
        {
            let struct_sym = *symbol;
            emit_struct::emit_struct_equality(ctx, op, struct_sym, lhs_val, rhs_val, span)
        }
        _ => Err(CodegenError::unsupported(
            format!("comparison `{op}` is not supported for this type in codegen MVP"),
            span,
        )),
    }
}

/// Emits explicit `expr as TargetType` casts across primitives, `char`, `bool`, and pointers.
fn emit_cast<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    inner: &Expr,
) -> Result<Option<BasicValueEnum<'ctx>>, CodegenError> {
    let from_ty = ctx.canonical_ty(ctx.resolve_node_type(inner.id, inner.span)?, inner.span)?;
    let to_ty = ctx.canonical_ty(ctx.resolve_node_type(expr.id, expr.span)?, expr.span)?;
    let Some(val) = emit_rvalue(ctx, inner)? else {
        return Ok(None);
    };

    if from_ty == to_ty {
        return Ok(Some(val));
    }

    let target_llvm_ty = ctx.types.lower_basic_type(to_ty, expr.span)?;
    let from_kind = ctx.model.types.get(from_ty).clone();
    let to_kind = ctx.model.types.get(to_ty).clone();

    let casted = match (&from_kind, &to_kind) {
        // Integer <-> Integer
        (Ty::Primitive(a), Ty::Primitive(b)) if a.is_integer() && b.is_integer() => emit_int_cast(
            ctx,
            val.into_int_value(),
            a.is_signed_int(),
            target_llvm_ty.into_int_type(),
            expr.span,
        )?,
        // Integer -> Float
        (Ty::Primitive(a), Ty::Primitive(b)) if a.is_integer() && b.is_float() => {
            let flt_ty = target_llvm_ty.into_float_type();
            let res = if a.is_signed_int() {
                ctx.builder
                    .build_signed_int_to_float(val.into_int_value(), flt_ty, "sitofp")
            } else {
                ctx.builder
                    .build_unsigned_int_to_float(val.into_int_value(), flt_ty, "uitofp")
            };
            res.map(Into::into).map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to emit int->float cast: {err}"),
                    expr.span,
                )
            })?
        }
        // Float -> Integer
        (Ty::Primitive(a), Ty::Primitive(b)) if a.is_float() && b.is_integer() => {
            let int_ty = target_llvm_ty.into_int_type();
            let res = if b.is_signed_int() {
                ctx.builder
                    .build_float_to_signed_int(val.into_float_value(), int_ty, "fptosi")
            } else {
                ctx.builder
                    .build_float_to_unsigned_int(val.into_float_value(), int_ty, "fptoui")
            };
            res.map(Into::into).map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to emit float->int cast: {err}"),
                    expr.span,
                )
            })?
        }
        // Float <-> Float
        (Ty::Primitive(a), Ty::Primitive(b)) if a.is_float() && b.is_float() => {
            let src_flt = val.into_float_value();
            let dst_ty = target_llvm_ty.into_float_type();
            let res = match (a, b) {
                (PrimitiveTy::F32, PrimitiveTy::F64) => {
                    ctx.builder.build_float_ext(src_flt, dst_ty, "fpext")
                }
                (PrimitiveTy::F64, PrimitiveTy::F32) => {
                    ctx.builder.build_float_trunc(src_flt, dst_ty, "fptrunc")
                }
                _ => return Ok(Some(val)),
            };
            res.map(Into::into).map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to emit float->float cast: {err}"),
                    expr.span,
                )
            })?
        }
        // Bool -> Integer
        (Ty::Primitive(PrimitiveTy::Bool), Ty::Primitive(b)) if b.is_integer() => ctx
            .builder
            .build_int_z_extend(
                val.into_int_value(),
                target_llvm_ty.into_int_type(),
                "bool2int",
            )
            .map(Into::into)
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to emit bool->int cast: {err}"),
                    expr.span,
                )
            })?,
        // Char -> Integer (char is unsigned 32-bit scalar)
        (Ty::Primitive(PrimitiveTy::Char), Ty::Primitive(b)) if b.is_integer() => emit_int_cast(
            ctx,
            val.into_int_value(),
            false,
            target_llvm_ty.into_int_type(),
            expr.span,
        )?,
        // Integer -> Char
        (Ty::Primitive(a), Ty::Primitive(PrimitiveTy::Char)) if a.is_integer() => emit_int_cast(
            ctx,
            val.into_int_value(),
            a.is_signed_int(),
            target_llvm_ty.into_int_type(),
            expr.span,
        )?,
        // Pointer <-> Pointer (all pointers are opaque `ptr`)
        (
            Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr),
            Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr),
        ) => val,
        // isize / usize -> Pointer
        (
            Ty::Primitive(PrimitiveTy::Isize | PrimitiveTy::Usize),
            Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr),
        ) => ctx
            .builder
            .build_int_to_ptr(
                val.into_int_value(),
                target_llvm_ty.into_pointer_type(),
                "i2p",
            )
            .map(Into::into)
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to emit int->ptr cast: {err}"),
                    expr.span,
                )
            })?,
        // Pointer -> isize / usize
        (
            Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr),
            Ty::Primitive(PrimitiveTy::Isize | PrimitiveTy::Usize),
        ) => ctx
            .builder
            .build_ptr_to_int(
                val.into_pointer_value(),
                target_llvm_ty.into_int_type(),
                "p2i",
            )
            .map(Into::into)
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to emit ptr->int cast: {err}"),
                    expr.span,
                )
            })?,
        _ => {
            return Err(CodegenError::unsupported(
                "cast target or source type is not supported in codegen MVP",
                expr.span,
            ));
        }
    };
    Ok(Some(casted))
}

/// Emits an integer resize (`trunc`, `sext`, `zext`, or no-op) to `dst_ty`.
fn emit_int_cast<'ctx>(
    ctx: &CodegenCtx<'ctx, '_>,
    src: IntValue<'ctx>,
    src_signed: bool,
    dst_ty: IntType<'ctx>,
    span: Span,
) -> Result<BasicValueEnum<'ctx>, CodegenError> {
    let src_bits = src.get_type().get_bit_width();
    let dst_bits = dst_ty.get_bit_width();
    if src_bits == dst_bits {
        return Ok(src.into());
    }
    if src_bits > dst_bits {
        return ctx
            .builder
            .build_int_truncate(src, dst_ty, "itrunc")
            .map(Into::into)
            .map_err(|err| {
                CodegenError::ir_generation(format!("failed to emit integer trunc: {err}"), span)
            });
    }
    let res = if src_signed {
        ctx.builder.build_int_s_extend(src, dst_ty, "sext")
    } else {
        ctx.builder.build_int_z_extend(src, dst_ty, "zext")
    };
    res.map(Into::into).map_err(|err| {
        CodegenError::ir_generation(format!("failed to emit integer extend: {err}"), span)
    })
}

/// Computes `sizeof(Type)` or `sizeof(expr)` at compile time via LLVM `TargetData` without evaluating `expr`.
fn emit_sizeof<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    target: &SizeofTarget,
) -> Result<BasicValueEnum<'ctx>, CodegenError> {
    let target_ty = match target {
        SizeofTarget::Type(ast_ty) => match ctx.resolve_node_resolution(ast_ty.id, ast_ty.span)? {
            Resolution::Type(ty_id) => ty_id,
            Resolution::Primitive(prim) => ctx.model.types.primitive(prim),
            _ => {
                return Err(CodegenError::semantic_inconsistency(
                    "unexpected semantic resolution inside `sizeof(Type)`",
                    ast_ty.span,
                ));
            }
        },
        SizeofTarget::Expr(inner) => ctx.resolve_node_type(inner.id, inner.span)?,
    };

    let size_bytes = ctx.sizeof_ty(target_ty, expr.span)?;
    Ok(ctx.pointer_int_type().const_int(size_bytes, false).into())
}

/// Emits a direct function or `struct` method call with left-to-right argument evaluation and default filling.
///
/// Dispatches `ExprKind::Member` callees to `emit_struct::emit_method_call` for `struct`
/// instance and static methods; all other calls must target a non-generic, non-spread,
/// user-defined top-level `ExprKind::Ident` function (rejecting generics, spread arguments,
/// indirect callees, and unsupported builtins with `E6001`, or missing semantic metadata with
/// `E6002`). Evaluates supplied arguments left-to-right and fills omitted trailing parameters
/// via `eval_call_args_with_defaults`, propagating `Ok(None)` if any argument diverges. Calls
/// whose canonical return type is `never` seal the active block with `unreachable` and return
/// `Ok(None)`; `void` calls likewise yield `Ok(None)`, while value-returning calls yield
/// `Ok(Some(val))`.
fn emit_call<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    callee: &Expr,
    type_arguments: Option<&TypeArguments>,
    args: &[Argument],
) -> Result<Option<BasicValueEnum<'ctx>>, CodegenError> {
    if let ExprKind::Member {
        target,
        property,
        is_optional,
    } = &callee.kind
    {
        return emit_struct::emit_method_call(
            ctx,
            expr,
            callee,
            target,
            property,
            *is_optional,
            type_arguments,
            args,
        );
    }

    if type_arguments.is_some() {
        return Err(CodegenError::unsupported(
            "generic function calls are not supported in codegen MVP",
            expr.span,
        ));
    }
    for arg in args {
        if arg.is_spread {
            return Err(CodegenError::unsupported(
                "spread call arguments are not supported in codegen MVP",
                arg.span,
            ));
        }
    }

    let ExprKind::Ident(callee_ident) = &callee.kind else {
        return Err(CodegenError::unsupported(
            "indirect calls are not supported in codegen MVP",
            callee.span,
        ));
    };

    let fn_sym = match ctx.resolve_node_resolution(callee.id, callee.span)? {
        Resolution::Symbol(id) => id,
        _ => {
            return Err(CodegenError::semantic_inconsistency(
                format!(
                    "callee `{}` did not resolve to a function symbol",
                    callee_ident.as_str()
                ),
                callee.span,
            ));
        }
    };

    let fn_val = ctx.functions.get(&fn_sym).copied().ok_or_else(|| {
        CodegenError::unsupported(
            format!(
                "callee `{}` is not a user-defined top-level function supported in codegen MVP",
                callee_ident.as_str()
            ),
            callee.span,
        )
    })?;
    let fn_decl = ctx.fn_decls.get(&fn_sym).copied().ok_or_else(|| {
        CodegenError::semantic_inconsistency(
            format!(
                "missing AST declaration for function `{}`",
                callee_ident.as_str()
            ),
            callee.span,
        )
    })?;
    let param_syms = match &ctx.model.symbols.get(fn_sym).kind {
        SymbolKind::Function { params, .. } => params.clone(),
        _ => {
            return Err(CodegenError::semantic_inconsistency(
                format!("symbol `{}` is not a function", callee_ident.as_str()),
                callee.span,
            ));
        }
    };

    let Some(arg_vals) = eval_call_args_with_defaults(
        ctx,
        callee_ident.as_str(),
        &fn_decl.params.params,
        &param_syms,
        args,
        expr.span,
    )?
    else {
        return Ok(None);
    };

    let meta_args: Vec<BasicMetadataValueEnum<'ctx>> =
        arg_vals.into_iter().map(Into::into).collect();
    let call_site = ctx
        .builder
        .build_call(fn_val, &meta_args, callee_ident.as_str())
        .map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to emit call to `{}`: {err}", callee_ident.as_str()),
                expr.span,
            )
        })?;

    // Diverging `never` calls never return to the caller, so seal the block with `unreachable`.
    let ret_ty = ctx.canonical_ty(ctx.resolve_node_type(expr.id, expr.span)?, expr.span)?;
    if ret_ty == ctx.model.types.never() {
        ctx.builder.build_unreachable().map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to emit `unreachable` after `never` call: {err}"),
                expr.span,
            )
        })?;
        return Ok(None);
    }

    Ok(call_site.try_as_basic_value().basic())
}

/// Evaluates explicit call arguments left-to-right and fills omitted trailing default expressions.
///
/// Temporarily binds provided and default parameter values into entry-block `alloca` slots keyed
/// by `SymbolId` so chained default expressions (e.g. `b = a * 2`) resolve cleanly without
/// clobbering active recursive frames, returning `None` if any argument or default diverges.
pub(crate) fn eval_call_args_with_defaults<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    callee_name: &str,
    params: &[Parameter],
    param_syms: &[SymbolId],
    args: &[Argument],
    call_span: Span,
) -> Result<Option<Vec<BasicValueEnum<'ctx>>>, CodegenError> {
    let mut arg_vals: Vec<BasicValueEnum<'ctx>> = Vec::with_capacity(params.len());
    for arg in args {
        let Some(val) = emit_rvalue(ctx, &arg.expr)? else {
            return Ok(None);
        };
        arg_vals.push(val);
    }

    if arg_vals.len() < params.len() {
        if param_syms.len() != params.len() {
            return Err(CodegenError::semantic_inconsistency(
                format!("parameter symbol count mismatch for `{callee_name}`"),
                call_span,
            ));
        }

        let saved_slots: Vec<(SymbolId, Option<LocalSlot<'ctx>>)> = param_syms
            .iter()
            .map(|&sym_id| (sym_id, ctx.locals.remove(&sym_id)))
            .collect();
        // Default parameter expressions belong to the callee's signature scope and must not
        // observe the caller's `this_slot` if a bug/edge case leaks `ExprKind::This`.
        let saved_this_slot = ctx
            .current_fn
            .as_mut()
            .and_then(|state| state.this_slot.take());

        let fill_res = (|| -> Result<bool, CodegenError> {
            for (idx, val) in arg_vals.iter().copied().enumerate() {
                if let BindingTarget::Ident(ident) = &params[idx].target {
                    let param_sym = param_syms[idx];
                    let param_ty_id = ctx.resolve_symbol_type(param_sym, params[idx].span)?;
                    let basic_ty = ctx.types.lower_basic_type(param_ty_id, params[idx].span)?;
                    let tmp_ptr = ctx.create_entry_block_alloca(basic_ty, ident.as_str())?;
                    ctx.builder.build_store(tmp_ptr, val).map_err(|err| {
                        CodegenError::ir_generation(
                            format!(
                                "failed to bind argument `{}` for default eval: {err}",
                                ident.as_str()
                            ),
                            call_span,
                        )
                    })?;
                    ctx.locals.insert(
                        param_sym,
                        LocalSlot {
                            ptr: tmp_ptr,
                            ty: basic_ty,
                        },
                    );
                }
            }

            let provided_len = arg_vals.len();
            for idx in provided_len..params.len() {
                let param_ast = &params[idx];
                let def_expr = param_ast.default.as_ref().ok_or_else(|| {
                    CodegenError::semantic_inconsistency(
                        format!("missing default expression for omitted parameter #{idx} of `{callee_name}`"),
                        call_span,
                    )
                })?;
                let Some(def_val) = emit_rvalue(ctx, def_expr)? else {
                    return Ok(false);
                };
                arg_vals.push(def_val);

                if let BindingTarget::Ident(ident) = &param_ast.target {
                    let param_sym = param_syms[idx];
                    let param_ty_id = ctx.resolve_symbol_type(param_sym, param_ast.span)?;
                    let basic_ty = ctx.types.lower_basic_type(param_ty_id, param_ast.span)?;
                    let tmp_ptr = ctx.create_entry_block_alloca(basic_ty, ident.as_str())?;
                    ctx.builder.build_store(tmp_ptr, def_val).map_err(|err| {
                        CodegenError::ir_generation(
                            format!(
                                "failed to bind default parameter `{}`: {err}",
                                ident.as_str()
                            ),
                            param_ast.span,
                        )
                    })?;
                    ctx.locals.insert(
                        param_sym,
                        LocalSlot {
                            ptr: tmp_ptr,
                            ty: basic_ty,
                        },
                    );
                }
            }
            Ok(true)
        })();

        for (sym_id, prev_slot) in saved_slots {
            match prev_slot {
                Some(slot) => {
                    ctx.locals.insert(sym_id, slot);
                }
                None => {
                    ctx.locals.remove(&sym_id);
                }
            }
        }
        if let Some(state) = ctx.current_fn.as_mut() {
            state.this_slot = saved_this_slot;
        }
        if !fill_res? {
            return Ok(None);
        }
    }

    Ok(Some(arg_vals))
}
