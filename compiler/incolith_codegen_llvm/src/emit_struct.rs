// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Pass 2 LLVM IR emission for value-type `struct` layouts, literals, fields, methods, and equality.

use std::collections::HashSet;

use inkwell::types::BasicTypeEnum;
use inkwell::values::{BasicMetadataValueEnum, BasicValueEnum, PointerValue};
use incolith_ast::{
    Argument, BinaryOp, ConstructorDecl, Decl, Expr, ExprKind, MemberProperty, MethodDecl, Span,
    StructDecl, StructFieldInit, StructInstantiationExpr, StructMember, TypeArguments,
};
use incolith_sema::{Resolution, SymbolId, SymbolKind, Ty, TyId};

use crate::context::{CodegenCtx, CurrentFnState};
use crate::emit_expr::{emit_cmp_op, emit_rvalue, eval_call_args_with_defaults, load_symbol_slot};
use crate::emit_stmt::{emit_block, seal_function_exit, spill_params_into_locals};
use crate::error::CodegenError;
use crate::types::StructLayout;

/// Emits LLVM IR bodies for all constructors and methods declared on `st`.
pub(crate) fn emit_struct_members<'ctx, 'a>(
    ctx: &mut CodegenCtx<'ctx, 'a>,
    decl: &'a Decl,
    st: &'a StructDecl,
) -> Result<(), CodegenError> {
    let struct_sym = match ctx.entry_module().resolution(decl.id) {
        Some(Resolution::Symbol(sym_id)) => sym_id,
        _ => ctx.resolve_span_symbol(st.name.span, "struct declaration")?,
    };
    let self_ty = ctx.resolve_symbol_type(struct_sym, decl.span)?;
    let layout = ctx.types.ensure_struct_layout(struct_sym, decl.span)?;

    for member in &st.members {
        match member {
            StructMember::Field(_) => {}
            StructMember::Constructor(ctor) => {
                emit_struct_constructor(ctx, st.name.as_str(), self_ty, &layout, ctor)?;
            }
            StructMember::Method(method) => {
                emit_struct_method(ctx, st.name.as_str(), self_ty, &layout, method)?;
            }
        }
    }

    Ok(())
}

/// Emits runtime initializer assignments for `static` fields on `st` inside `__incolith_module_init`.
pub(crate) fn emit_struct_static_field_inits(
    ctx: &mut CodegenCtx<'_, '_>,
    st: &StructDecl,
) -> Result<(), CodegenError> {
    for member in &st.members {
        if ctx.current_block_terminated() {
            break;
        }
        if let StructMember::Field(field) = member {
            if !field.is_static {
                continue;
            }
            if let Some(init) = &field.init {
                let Some(val) = emit_rvalue(ctx, init)? else {
                    break;
                };
                if ctx.current_block_terminated() {
                    break;
                }
                let field_sym = ctx.resolve_span_symbol(field.name.span, "struct static field")?;
                let slot = ctx.globals.get(&field_sym).copied().ok_or_else(|| {
                    CodegenError::semantic_inconsistency(
                        format!(
                            "static field `{}.{}` was not declared",
                            st.name.as_str(),
                            field.name.as_str()
                        ),
                        field.span,
                    )
                })?;
                ctx.builder
                    .build_store(slot.global.as_pointer_value(), val)
                    .map_err(|err| {
                        CodegenError::ir_generation(
                            format!(
                                "failed to initialize static field `{}.{}`: {err}",
                                st.name.as_str(),
                                field.name.as_str()
                            ),
                            field.span,
                        )
                    })?;
            }
        }
    }
    Ok(())
}

/// Emits the LLVM IR body for a `struct` constructor, assigning parameter-property fields before the body.
fn emit_struct_constructor<'ctx, 'a>(
    ctx: &mut CodegenCtx<'ctx, 'a>,
    struct_name: &str,
    self_ty: TyId,
    layout: &StructLayout<'ctx>,
    ctor: &'a ConstructorDecl,
) -> Result<(), CodegenError> {
    let ctor_sym = ctx.resolve_span_symbol(ctor.span, "struct constructor")?;
    let fn_val = ctx.functions.get(&ctor_sym).copied().ok_or_else(|| {
        CodegenError::semantic_inconsistency(
            format!("constructor for `{struct_name}` was not declared in Pass 1"),
            ctor.span,
        )
    })?;
    let param_syms = match &ctx.model.symbols.get(ctor_sym).kind {
        SymbolKind::Constructor { params, .. } => params.clone(),
        _ => {
            return Err(CodegenError::semantic_inconsistency(
                format!("symbol for `{struct_name}` constructor has invalid kind"),
                ctor.span,
            ));
        }
    };
    if param_syms.len() != ctor.params.params.len() {
        return Err(CodegenError::semantic_inconsistency(
            format!("constructor parameter symbol count mismatch for `{struct_name}`"),
            ctor.params.span,
        ));
    }

    let this_ptr = fn_val
        .get_nth_param(0)
        .ok_or_else(|| {
            CodegenError::ir_generation(
                format!("missing implicit `this` parameter on `{struct_name}` constructor"),
                ctor.span,
            )
        })?
        .into_pointer_value();

    let entry_bb = ctx.context.append_basic_block(fn_val, "entry");
    ctx.builder.position_at_end(entry_bb);
    ctx.current_fn = Some(CurrentFnState {
        fn_value: fn_val,
        ret_ty: ctx.model.types.void(),
        entry_bb,
        this_slot: Some((this_ptr, layout.llvm_ty.into(), self_ty)),
    });
    ctx.locals.clear();
    ctx.clear_fn_control_flow();

    let res = (|| -> Result<(), CodegenError> {
        spill_params_into_locals(
            ctx,
            fn_val,
            &ctor.params.params,
            &param_syms,
            1,
            &format!("{struct_name}::constructor"),
        )?;

        // Auto-assign constructor parameter properties (`public`/`readonly` params) onto `this`.
        for (idx, param_ast) in ctor.params.params.iter().enumerate() {
            if let Some(field_sym) = ctx.entry_module().param_prop_field(param_ast.span) {
                let field_idx = *layout.field_indices.get(&field_sym).ok_or_else(|| {
                    CodegenError::semantic_inconsistency(
                        format!("parameter-property field missing from `{struct_name}` layout"),
                        param_ast.span,
                    )
                })?;
                let param_val = fn_val.get_nth_param((idx + 1) as u32).ok_or_else(|| {
                    CodegenError::ir_generation(
                        format!("missing LLVM parameter #{idx} on `{struct_name}` constructor"),
                        param_ast.span,
                    )
                })?;
                let field_ptr = ctx
                    .builder
                    .build_struct_gep(layout.llvm_ty, this_ptr, field_idx, "ctor_prop")
                    .map_err(|err| {
                        CodegenError::ir_generation(
                            format!("failed to GEP constructor parameter property: {err}"),
                            param_ast.span,
                        )
                    })?;
                ctx.builder
                    .build_store(field_ptr, param_val)
                    .map_err(|err| {
                        CodegenError::ir_generation(
                            format!("failed to store constructor parameter property: {err}"),
                            param_ast.span,
                        )
                    })?;
            }
        }

        emit_block(ctx, &ctor.body)?;
        seal_function_exit(
            ctx,
            ctx.model.types.void(),
            ctor.span,
            &format!("{struct_name}::constructor"),
        )
    })();

    ctx.locals.clear();
    ctx.clear_fn_control_flow();
    ctx.current_fn = None;
    res
}

/// Emits the LLVM IR body for an instance or static `struct` method.
fn emit_struct_method<'ctx, 'a>(
    ctx: &mut CodegenCtx<'ctx, 'a>,
    struct_name: &str,
    self_ty: TyId,
    layout: &StructLayout<'ctx>,
    method: &'a MethodDecl,
) -> Result<(), CodegenError> {
    let method_sym = ctx.resolve_span_symbol(method.name.span, "struct method")?;
    let fn_val = ctx.functions.get(&method_sym).copied().ok_or_else(|| {
        CodegenError::semantic_inconsistency(
            format!(
                "method `{}.{}` was not declared in Pass 1",
                struct_name,
                method.name.as_str()
            ),
            method.span,
        )
    })?;
    let fn_ty_id = ctx.resolve_symbol_type(method_sym, method.span)?;
    let ret_ty = match ctx.model.types.get(fn_ty_id) {
        Ty::Function(f) => f.ret,
        _ => {
            return Err(CodegenError::semantic_inconsistency(
                format!(
                    "expected function signature type for `{}.{}`",
                    struct_name,
                    method.name.as_str()
                ),
                method.span,
            ));
        }
    };
    let param_syms = match &ctx.model.symbols.get(method_sym).kind {
        SymbolKind::Method { params, .. } => params.clone(),
        _ => {
            return Err(CodegenError::semantic_inconsistency(
                format!(
                    "symbol `{}.{}` is not a method",
                    struct_name,
                    method.name.as_str()
                ),
                method.span,
            ));
        }
    };
    if param_syms.len() != method.params.params.len() {
        return Err(CodegenError::semantic_inconsistency(
            format!(
                "parameter symbol count mismatch for `{}.{}`",
                struct_name,
                method.name.as_str()
            ),
            method.params.span,
        ));
    }

    let (this_slot, param_offset) = if method.is_static {
        (None, 0u32)
    } else {
        let this_ptr = fn_val
            .get_nth_param(0)
            .ok_or_else(|| {
                CodegenError::ir_generation(
                    format!(
                        "missing implicit `this` parameter on `{}.{}`",
                        struct_name,
                        method.name.as_str()
                    ),
                    method.span,
                )
            })?
            .into_pointer_value();
        (Some((this_ptr, layout.llvm_ty.into(), self_ty)), 1u32)
    };

    let entry_bb = ctx.context.append_basic_block(fn_val, "entry");
    ctx.builder.position_at_end(entry_bb);
    ctx.current_fn = Some(CurrentFnState {
        fn_value: fn_val,
        ret_ty,
        entry_bb,
        this_slot,
    });
    ctx.locals.clear();
    ctx.clear_fn_control_flow();

    let display_name = format!("{struct_name}.{}", method.name.as_str());
    let res = (|| -> Result<(), CodegenError> {
        spill_params_into_locals(
            ctx,
            fn_val,
            &method.params.params,
            &param_syms,
            param_offset,
            &display_name,
        )?;
        emit_block(ctx, &method.body)?;
        seal_function_exit(ctx, ret_ty, method.span, &display_name)
    })();

    ctx.locals.clear();
    ctx.clear_fn_control_flow();
    ctx.current_fn = None;
    res
}

/// Resolves `this` in L-value position to `(this_ptr, struct_llvm_ty, self_ty)`.
pub(crate) fn emit_this_lvalue<'ctx>(
    ctx: &CodegenCtx<'ctx, '_>,
    span: Span,
) -> Result<Option<(PointerValue<'ctx>, BasicTypeEnum<'ctx>, TyId)>, CodegenError> {
    let fn_state = ctx.current_fn.ok_or_else(|| {
        CodegenError::ir_generation("`this` referenced outside of an active function", span)
    })?;
    let slot = fn_state.this_slot.ok_or_else(|| {
        CodegenError::semantic_inconsistency(
            "`this` is not available in the active function or static method",
            span,
        )
    })?;
    Ok(Some(slot))
}

/// Loads the `struct` value referenced by `this` in R-value position.
pub(crate) fn emit_this_rvalue<'ctx>(
    ctx: &CodegenCtx<'ctx, '_>,
    span: Span,
) -> Result<Option<BasicValueEnum<'ctx>>, CodegenError> {
    let Some((ptr, ty, _)) = emit_this_lvalue(ctx, span)? else {
        return Ok(None);
    };
    ctx.builder
        .build_load(ty, ptr, "this_val")
        .map(Some)
        .map_err(|err| CodegenError::ir_generation(format!("failed to load `this`: {err}"), span))
}

/// Emits a `Struct { ... }` literal with shorthand, defaults, and spread semantics.
pub(crate) fn emit_struct_instantiation<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    si: &StructInstantiationExpr,
) -> Result<Option<BasicValueEnum<'ctx>>, CodegenError> {
    if si.type_arguments.is_some() {
        return Err(CodegenError::unsupported(
            "generic `struct` instantiation is not supported in codegen MVP",
            expr.span,
        ));
    }

    let struct_sym = match ctx.resolve_node_resolution(expr.id, expr.span)? {
        Resolution::Symbol(sym_id) => sym_id,
        _ => {
            return Err(CodegenError::semantic_inconsistency(
                "struct instantiation did not resolve to a `struct` symbol",
                expr.span,
            ));
        }
    };
    let layout = ctx.types.ensure_struct_layout(struct_sym, expr.span)?;
    let has_spread = si
        .fields
        .iter()
        .any(|f| matches!(f, StructFieldInit::Spread { .. }));

    // Empty structs `{}` evaluate any spread expressions for side effects and yield a zero aggregate.
    if layout.field_order.is_empty() {
        for item in &si.fields {
            if let StructFieldInit::Spread { expr: sp_expr, .. } = item {
                if emit_rvalue(ctx, sp_expr)?.is_none() {
                    return Ok(None);
                }
            }
        }
        return Ok(Some(layout.llvm_ty.const_zero().into()));
    }

    let tmp_ptr = ctx.create_entry_block_alloca(layout.llvm_ty.into(), "struct_lit")?;

    if has_spread {
        // Under spread initialization, default field initializers are bypassed and entries apply in source order.
        for item in &si.fields {
            match item {
                StructFieldInit::Spread { expr: sp_expr, .. } => {
                    let Some(sp_val) = emit_rvalue(ctx, sp_expr)? else {
                        return Ok(None);
                    };
                    ctx.builder.build_store(tmp_ptr, sp_val).map_err(|err| {
                        CodegenError::ir_generation(
                            format!("failed to store spread struct value: {err}"),
                            sp_expr.span,
                        )
                    })?;
                }
                StructFieldInit::Field { name, value, span } => {
                    let Some((field_idx, val)) = eval_struct_lit_field(
                        ctx,
                        struct_sym,
                        &layout,
                        name,
                        value.as_ref(),
                        *span,
                    )?
                    else {
                        return Ok(None);
                    };
                    store_struct_field(ctx, layout.llvm_ty, tmp_ptr, field_idx, val, *span)?;
                }
            }
        }
    } else {
        let mut provided: HashSet<SymbolId> = HashSet::with_capacity(si.fields.len());
        for item in &si.fields {
            let StructFieldInit::Field { name, value, span } = item else {
                continue;
            };
            let field_sym = lookup_struct_field_symbol(ctx, struct_sym, name.as_str(), name.span)?;
            let Some((field_idx, val)) =
                eval_struct_lit_field(ctx, struct_sym, &layout, name, value.as_ref(), *span)?
            else {
                return Ok(None);
            };
            store_struct_field(ctx, layout.llvm_ty, tmp_ptr, field_idx, val, *span)?;
            provided.insert(field_sym);
        }

        // Evaluate default initializers only for omitted fields, in declaration order.
        for &field_sym in &layout.field_order {
            if provided.contains(&field_sym) {
                continue;
            }
            let def_expr = ctx
                .struct_field_defaults
                .get(&field_sym)
                .copied()
                .ok_or_else(|| {
                    CodegenError::semantic_inconsistency(
                        format!(
                            "missing default initializer for omitted field `{}`",
                            ctx.model.symbols.get(field_sym).name
                        ),
                        expr.span,
                    )
                })?;
            let Some(def_val) = emit_rvalue(ctx, def_expr)? else {
                return Ok(None);
            };
            let field_idx = *layout.field_indices.get(&field_sym).ok_or_else(|| {
                CodegenError::semantic_inconsistency(
                    "omitted struct field missing from layout",
                    expr.span,
                )
            })?;
            store_struct_field(ctx, layout.llvm_ty, tmp_ptr, field_idx, def_val, expr.span)?;
        }
    }

    ctx.builder
        .build_load(layout.llvm_ty, tmp_ptr, "struct_lit_val")
        .map(Some)
        .map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to load constructed struct literal: {err}"),
                expr.span,
            )
        })
}

/// Evaluates a single field initializer entry (`field: expr` or shorthand `field`) inside a struct literal.
fn eval_struct_lit_field<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    struct_sym: SymbolId,
    layout: &StructLayout<'ctx>,
    name: &incolith_ast::Ident,
    value: Option<&Expr>,
    span: Span,
) -> Result<Option<(u32, BasicValueEnum<'ctx>)>, CodegenError> {
    let field_sym = lookup_struct_field_symbol(ctx, struct_sym, name.as_str(), name.span)?;
    let field_idx = *layout.field_indices.get(&field_sym).ok_or_else(|| {
        CodegenError::semantic_inconsistency(
            format!("field `{}` missing from struct layout", name.as_str()),
            span,
        )
    })?;
    let val = match value {
        Some(val_expr) => {
            let Some(v) = emit_rvalue(ctx, val_expr)? else {
                return Ok(None);
            };
            v
        }
        None => {
            let var_sym = ctx.resolve_span_symbol(name.span, "struct shorthand binding")?;
            load_symbol_slot(ctx, var_sym, name.as_str(), name.span)?
        }
    };
    Ok(Some((field_idx, val)))
}

/// Emits a `new Struct(...)` constructor invocation, returning `E6001` for `class` allocations.
pub(crate) fn emit_new_struct<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    type_arguments: Option<&TypeArguments>,
    args: Option<&[Argument]>,
) -> Result<Option<BasicValueEnum<'ctx>>, CodegenError> {
    if type_arguments.is_some() {
        return Err(CodegenError::unsupported(
            "generic `new` expressions are not supported in codegen MVP",
            expr.span,
        ));
    }
    let args = args.unwrap_or(&[]);
    for arg in args {
        if arg.is_spread {
            return Err(CodegenError::unsupported(
                "spread arguments in `new` expressions are not supported in codegen MVP",
                arg.span,
            ));
        }
    }

    let ctor_sym = match ctx.resolve_node_resolution(expr.id, expr.span)? {
        Resolution::Member(sym_id) if ctx.struct_ctors.contains_key(&sym_id) => sym_id,
        _ => {
            return Err(CodegenError::unsupported(
                "`new` allocation for `class` types is not supported in codegen MVP",
                expr.span,
            ));
        }
    };

    let (struct_sym, ctor_decl) = ctx.struct_ctors.get(&ctor_sym).copied().ok_or_else(|| {
        CodegenError::semantic_inconsistency("missing `struct` constructor declaration", expr.span)
    })?;
    let ctor_fn = ctx.functions.get(&ctor_sym).copied().ok_or_else(|| {
        CodegenError::semantic_inconsistency(
            "missing LLVM declaration for `struct` constructor",
            expr.span,
        )
    })?;
    let param_syms = match &ctx.model.symbols.get(ctor_sym).kind {
        SymbolKind::Constructor { params, .. } => params.clone(),
        _ => {
            return Err(CodegenError::semantic_inconsistency(
                "constructor symbol has invalid kind",
                expr.span,
            ));
        }
    };

    let layout = ctx.types.ensure_struct_layout(struct_sym, expr.span)?;
    let tmp_ptr = ctx.create_entry_block_alloca(layout.llvm_ty.into(), "new_struct")?;
    ctx.builder
        .build_store(tmp_ptr, layout.llvm_ty.const_zero())
        .map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to zero-initialize `new struct` storage: {err}"),
                expr.span,
            )
        })?;

    // Initialize regular fields that have default expressions before invoking the constructor.
    for &field_sym in &layout.field_order {
        let Some(def_expr) = ctx.struct_field_defaults.get(&field_sym).copied() else {
            continue;
        };
        let Some(def_val) = emit_rvalue(ctx, def_expr)? else {
            return Ok(None);
        };
        let field_idx = *layout.field_indices.get(&field_sym).ok_or_else(|| {
            CodegenError::semantic_inconsistency("field missing from struct layout", expr.span)
        })?;
        store_struct_field(ctx, layout.llvm_ty, tmp_ptr, field_idx, def_val, expr.span)?;
    }

    let struct_name = ctx.model.symbols.get(struct_sym).name.clone();
    let Some(arg_vals) = eval_call_args_with_defaults(
        ctx,
        &format!("{struct_name}::constructor"),
        &ctor_decl.params.params,
        &param_syms,
        args,
        expr.span,
    )?
    else {
        return Ok(None);
    };

    let mut meta_args: Vec<BasicMetadataValueEnum<'ctx>> = Vec::with_capacity(arg_vals.len() + 1);
    meta_args.push(tmp_ptr.into());
    meta_args.extend(arg_vals.into_iter().map(BasicMetadataValueEnum::from));

    ctx.builder
        .build_call(ctor_fn, &meta_args, "")
        .map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to emit call to `{struct_name}` constructor: {err}"),
                expr.span,
            )
        })?;

    ctx.builder
        .build_load(layout.llvm_ty, tmp_ptr, "new_struct_val")
        .map(Some)
        .map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to load `new {struct_name}` value: {err}"),
                expr.span,
            )
        })
}

/// Returns `true` if `expr` denotes an addressable storage location (L-value) in Incolith.
pub(crate) fn is_lvalue_expr(ctx: &CodegenCtx<'_, '_>, expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Parenthesized(inner) => is_lvalue_expr(ctx, inner),
        ExprKind::Ident(_)
        | ExprKind::This
        | ExprKind::UnaryPrefix {
            op: incolith_ast::PrefixUnaryOp::Deref,
            ..
        } => true,
        ExprKind::Member {
            target,
            is_optional: false,
            ..
        } => {
            if let Some(Resolution::Member(sym_id)) = ctx.entry_module().resolution(expr.id) {
                if matches!(
                    ctx.model.symbols.get(sym_id).kind,
                    SymbolKind::Field {
                        is_static: true,
                        ..
                    }
                ) {
                    return true;
                }
            }
            if is_reference_expr(ctx, target) {
                return true;
            }
            is_lvalue_expr(ctx, target)
        }
        _ => false,
    }
}

/// Resolves a `struct` field access in L-value position to `(field_ptr, llvm_ty, canonical_ty)`.
pub(crate) fn emit_member_lvalue<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    target: &Expr,
    property: &MemberProperty,
    is_optional: bool,
) -> Result<Option<(PointerValue<'ctx>, BasicTypeEnum<'ctx>, TyId)>, CodegenError> {
    if is_optional {
        return Err(CodegenError::unsupported(
            "optional chaining `?.` is not supported in codegen MVP",
            expr.span,
        ));
    }

    let member_sym = match ctx.resolve_node_resolution(expr.id, expr.span)? {
        Resolution::Member(id) => id,
        _ => {
            return Err(CodegenError::unsupported(
                "member expression is not a supported `struct` field lvalue in codegen MVP",
                expr.span,
            ));
        }
    };

    let (owner, is_static) = match ctx.model.symbols.get(member_sym).kind {
        SymbolKind::Field {
            owner, is_static, ..
        } => (owner, is_static),
        _ => {
            return Err(CodegenError::unsupported(
                "non-field member lvalues are not supported in codegen MVP",
                expr.span,
            ));
        }
    };

    if !matches!(ctx.model.symbols.get(owner).kind, SymbolKind::Struct { .. }) {
        return Err(CodegenError::unsupported(
            "member lvalues on non-`struct` types are not supported in codegen MVP",
            expr.span,
        ));
    }

    let field_ty = ctx.resolve_symbol_type(member_sym, expr.span)?;
    let canon_field_ty = ctx.canonical_ty(field_ty, expr.span)?;

    if is_static {
        let slot = ctx.globals.get(&member_sym).copied().ok_or_else(|| {
            CodegenError::semantic_inconsistency(
                format!(
                    "static field `{}` has no declared global slot",
                    ctx.model.symbols.get(member_sym).name
                ),
                expr.span,
            )
        })?;
        return Ok(Some((
            slot.global.as_pointer_value(),
            slot.ty,
            canon_field_ty,
        )));
    }

    let Some(recv_ptr) = emit_struct_lvalue_receiver_ptr(ctx, target)? else {
        return Ok(None);
    };
    let layout = ctx.types.ensure_struct_layout(owner, expr.span)?;
    let field_idx = *layout.field_indices.get(&member_sym).ok_or_else(|| {
        CodegenError::semantic_inconsistency(
            format!(
                "field `{}` missing from struct layout",
                property_name(property)
            ),
            property.span(),
        )
    })?;
    let field_llvm_ty = layout.field_llvm_tys[field_idx as usize];
    let field_ptr = ctx
        .builder
        .build_struct_gep(layout.llvm_ty, recv_ptr, field_idx, property_name(property))
        .map_err(|err| {
            CodegenError::ir_generation(
                format!(
                    "failed to GEP struct field `{}`: {err}",
                    property_name(property)
                ),
                expr.span,
            )
        })?;

    Ok(Some((field_ptr, field_llvm_ty, canon_field_ty)))
}

/// Emits a `struct` static or instance field read in R-value position.
pub(crate) fn emit_member_rvalue<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    target: &Expr,
    property: &MemberProperty,
    is_optional: bool,
) -> Result<Option<BasicValueEnum<'ctx>>, CodegenError> {
    if is_optional {
        return Err(CodegenError::unsupported(
            "optional chaining `?.` is not supported in codegen MVP",
            expr.span,
        ));
    }

    let member_sym = match ctx.resolve_node_resolution(expr.id, expr.span)? {
        Resolution::Member(id) => id,
        Resolution::EnumVariant(_) => {
            return Err(CodegenError::unsupported(
                "`enum` values are not supported in codegen MVP",
                expr.span,
            ));
        }
        _ => {
            return Err(CodegenError::semantic_inconsistency(
                format!(
                    "unexpected resolution for member `{}`",
                    property_name(property)
                ),
                expr.span,
            ));
        }
    };

    let (owner, is_static) = match ctx.model.symbols.get(member_sym).kind {
        SymbolKind::Field {
            owner, is_static, ..
        } => (owner, is_static),
        SymbolKind::Method { .. } => {
            return Err(CodegenError::unsupported(
                "first-class method values are not supported in codegen MVP",
                expr.span,
            ));
        }
        _ => {
            return Err(CodegenError::unsupported(
                "non-field member access is not supported in codegen MVP",
                expr.span,
            ));
        }
    };

    if !matches!(ctx.model.symbols.get(owner).kind, SymbolKind::Struct { .. }) {
        return Err(CodegenError::unsupported(
            "member access on non-`struct` types is not supported in codegen MVP",
            expr.span,
        ));
    }

    // Read static fields, `&Struct` auto-deref targets, and addressable L-values directly from memory.
    if is_static || is_reference_expr(ctx, target) || is_lvalue_expr(ctx, target) {
        let Some((field_ptr, field_llvm_ty, _)) =
            emit_member_lvalue(ctx, expr, target, property, is_optional)?
        else {
            return Ok(None);
        };
        return ctx
            .builder
            .build_load(field_llvm_ty, field_ptr, property_name(property))
            .map(Some)
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!(
                        "failed to load struct field `{}`: {err}",
                        property_name(property)
                    ),
                    expr.span,
                )
            });
    }

    // R-value receiver (e.g. `makePoint().x` or `makeRect().origin.x`): extract directly from SSA aggregate.
    let Some(recv_val) = emit_rvalue(ctx, target)? else {
        return Ok(None);
    };
    let layout = ctx.types.ensure_struct_layout(owner, expr.span)?;
    let field_idx = *layout.field_indices.get(&member_sym).ok_or_else(|| {
        CodegenError::semantic_inconsistency(
            format!(
                "field `{}` missing from struct layout",
                property_name(property)
            ),
            property.span(),
        )
    })?;
    ctx.builder
        .build_extract_value(
            recv_val.into_struct_value(),
            field_idx,
            property_name(property),
        )
        .map(Some)
        .map_err(|err| {
            CodegenError::ir_generation(
                format!(
                    "failed to extract field `{}` from struct value: {err}",
                    property_name(property)
                ),
                expr.span,
            )
        })
}

/// Emits a `struct` instance or static method call, passing `%this` for instance receivers.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_method_call<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    expr: &Expr,
    callee: &Expr,
    target: &Expr,
    property: &MemberProperty,
    is_optional: bool,
    type_arguments: Option<&TypeArguments>,
    args: &[Argument],
) -> Result<Option<BasicValueEnum<'ctx>>, CodegenError> {
    if is_optional {
        return Err(CodegenError::unsupported(
            "optional chaining method calls `?.` are not supported in codegen MVP",
            expr.span,
        ));
    }
    if type_arguments.is_some() {
        return Err(CodegenError::unsupported(
            "generic method calls are not supported in codegen MVP",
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

    let method_sym = match ctx.resolve_node_resolution(callee.id, callee.span)? {
        Resolution::Member(sym_id) => sym_id,
        Resolution::EnumVariant(_) => {
            return Err(CodegenError::unsupported(
                "`enum` constructors are not supported in codegen MVP",
                callee.span,
            ));
        }
        _ => {
            return Err(CodegenError::unsupported(
                "callee is not a supported `struct` method in codegen MVP",
                callee.span,
            ));
        }
    };

    let (struct_sym, method_decl) =
        ctx.struct_methods
            .get(&method_sym)
            .copied()
            .ok_or_else(|| {
                CodegenError::unsupported(
                    format!(
                "method `{}` is not a user-defined `struct` method supported in codegen MVP",
                property_name(property)
            ),
                    callee.span,
                )
            })?;
    let fn_val = ctx.functions.get(&method_sym).copied().ok_or_else(|| {
        CodegenError::semantic_inconsistency(
            format!(
                "missing LLVM declaration for method `{}`",
                property_name(property)
            ),
            callee.span,
        )
    })?;
    let param_syms = match &ctx.model.symbols.get(method_sym).kind {
        SymbolKind::Method { params, .. } => params.clone(),
        _ => {
            return Err(CodegenError::semantic_inconsistency(
                format!("symbol `{}` is not a method", property_name(property)),
                callee.span,
            ));
        }
    };

    let mut meta_args: Vec<BasicMetadataValueEnum<'ctx>> =
        Vec::with_capacity(method_decl.params.params.len() + usize::from(!method_decl.is_static));

    if !method_decl.is_static {
        let Some(this_ptr) = emit_struct_receiver_ptr(ctx, target)? else {
            return Ok(None);
        };
        meta_args.push(this_ptr.into());
    }

    let struct_name = ctx.model.symbols.get(struct_sym).name.clone();
    let display_name = format!("{struct_name}.{}", method_decl.name.as_str());
    let Some(arg_vals) = eval_call_args_with_defaults(
        ctx,
        &display_name,
        &method_decl.params.params,
        &param_syms,
        args,
        expr.span,
    )?
    else {
        return Ok(None);
    };
    meta_args.extend(arg_vals.into_iter().map(BasicMetadataValueEnum::from));

    let call_site = ctx
        .builder
        .build_call(fn_val, &meta_args, property_name(property))
        .map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to emit call to `{display_name}`: {err}"),
                expr.span,
            )
        })?;

    let ret_ty = ctx.canonical_ty(ctx.resolve_node_type(expr.id, expr.span)?, expr.span)?;
    if ret_ty == ctx.model.types.never() {
        ctx.builder.build_unreachable().map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to emit `unreachable` after `never` method call: {err}"),
                expr.span,
            )
        })?;
        return Ok(None);
    }

    Ok(call_site.try_as_basic_value().basic())
}

/// Emits field-by-field recursive SSA value equality (`==` / `!=`) for two `struct` values.
pub(crate) fn emit_struct_equality<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    op: BinaryOp,
    struct_sym: SymbolId,
    lhs_val: BasicValueEnum<'ctx>,
    rhs_val: BasicValueEnum<'ctx>,
    span: Span,
) -> Result<BasicValueEnum<'ctx>, CodegenError> {
    if !matches!(op, BinaryOp::Eq | BinaryOp::Ne) {
        return Err(CodegenError::unsupported(
            format!("comparison `{op}` is not supported on `struct` types"),
            span,
        ));
    }

    let layout = ctx.types.ensure_struct_layout(struct_sym, span)?;
    let lhs_struct = lhs_val.into_struct_value();
    let rhs_struct = rhs_val.into_struct_value();

    let mut eq_acc = ctx.context.bool_type().const_int(1, false);
    for (idx, &field_ty) in layout.field_types.iter().enumerate() {
        let canon_field_ty = ctx.canonical_ty(field_ty, span)?;
        let lf = ctx
            .builder
            .build_extract_value(lhs_struct, idx as u32, "eq_l")
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to extract lhs struct field for equality: {err}"),
                    span,
                )
            })?;
        let rf = ctx
            .builder
            .build_extract_value(rhs_struct, idx as u32, "eq_r")
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to extract rhs struct field for equality: {err}"),
                    span,
                )
            })?;
        let field_eq =
            emit_cmp_op(ctx, BinaryOp::Eq, canon_field_ty, lf, rf, span)?.into_int_value();
        eq_acc = if idx == 0 {
            field_eq
        } else {
            ctx.builder
                .build_and(eq_acc, field_eq, "struct_eq_and")
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to combine struct equality result: {err}"),
                        span,
                    )
                })?
        };
    }

    if op == BinaryOp::Ne {
        ctx.builder
            .build_not(eq_acc, "struct_ne")
            .map(Into::into)
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to negate struct equality result: {err}"),
                    span,
                )
            })
    } else {
        Ok(eq_acc.into())
    }
}

/// Obtains an addressable `ptr` for an L-value receiver or auto-dereferenced `&Struct` target.
fn emit_struct_lvalue_receiver_ptr<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    target: &Expr,
) -> Result<Option<PointerValue<'ctx>>, CodegenError> {
    if is_reference_expr(ctx, target) {
        let Some(ref_val) = emit_rvalue(ctx, target)? else {
            return Ok(None);
        };
        return Ok(Some(ref_val.into_pointer_value()));
    }
    let Some((ptr, _, _)) = crate::emit_expr::emit_lvalue(ctx, target)? else {
        return Ok(None);
    };
    Ok(Some(ptr))
}

/// Obtains a `ptr` for a `struct` method receiver, spilling R-values into a temporary `alloca`.
fn emit_struct_receiver_ptr<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    target: &Expr,
) -> Result<Option<PointerValue<'ctx>>, CodegenError> {
    if is_reference_expr(ctx, target) {
        let Some(ref_val) = emit_rvalue(ctx, target)? else {
            return Ok(None);
        };
        return Ok(Some(ref_val.into_pointer_value()));
    }
    if is_lvalue_expr(ctx, target) {
        let Some((ptr, _, _)) = crate::emit_expr::emit_lvalue(ctx, target)? else {
            return Ok(None);
        };
        return Ok(Some(ptr));
    }

    let Some(val) = emit_rvalue(ctx, target)? else {
        return Ok(None);
    };
    let tmp_ptr = ctx.create_entry_block_alloca(val.get_type(), "recv_tmp")?;
    ctx.builder.build_store(tmp_ptr, val).map_err(|err| {
        CodegenError::ir_generation(
            format!("failed to spill temporary struct receiver: {err}"),
            target.span,
        )
    })?;
    Ok(Some(tmp_ptr))
}

/// Returns `true` when `expr`'s canonical semantic type is a stack reference (`&T` / `&const T`).
fn is_reference_expr(ctx: &CodegenCtx<'_, '_>, expr: &Expr) -> bool {
    let Ok(raw_ty) = ctx.resolve_node_type(expr.id, expr.span) else {
        return false;
    };
    let Ok(canon_ty) = ctx.canonical_ty(raw_ty, expr.span) else {
        return false;
    };
    matches!(ctx.model.types.get(canon_ty), Ty::Reference { .. })
}

/// Looks up a non-static instance field symbol by name on `struct_sym`.
fn lookup_struct_field_symbol(
    ctx: &CodegenCtx<'_, '_>,
    struct_sym: SymbolId,
    field_name: &str,
    span: Span,
) -> Result<SymbolId, CodegenError> {
    let Some(field_sym) = ctx.model.symbols.lookup_member(struct_sym, field_name) else {
        return Err(CodegenError::semantic_inconsistency(
            format!(
                "field `{field_name}` not found on `struct {}`",
                ctx.model.symbols.get(struct_sym).name
            ),
            span,
        ));
    };
    Ok(field_sym)
}

/// Emits a GEP and store into field `field_idx` of the `struct` at `struct_ptr`.
fn store_struct_field<'ctx>(
    ctx: &CodegenCtx<'ctx, '_>,
    struct_ty: inkwell::types::StructType<'ctx>,
    struct_ptr: PointerValue<'ctx>,
    field_idx: u32,
    val: BasicValueEnum<'ctx>,
    span: Span,
) -> Result<(), CodegenError> {
    let field_ptr = ctx
        .builder
        .build_struct_gep(struct_ty, struct_ptr, field_idx, "field_init")
        .map_err(|err| {
            CodegenError::ir_generation(format!("failed to GEP struct field: {err}"), span)
        })?;
    ctx.builder.build_store(field_ptr, val).map_err(|err| {
        CodegenError::ir_generation(format!("failed to store struct field value: {err}"), span)
    })?;
    Ok(())
}

/// Returns the string slice of a [`MemberProperty`] name.
#[inline]
fn property_name(property: &MemberProperty) -> &str {
    match property {
        MemberProperty::Ident(id) => id.as_str(),
        MemberProperty::Private(pid) => pid.as_str(),
    }
}
