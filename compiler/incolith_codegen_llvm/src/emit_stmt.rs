// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Pass 2 LLVM IR emission for module initialization, functions, and statements.

use inkwell::values::FunctionValue;
use incolith_ast::{
    BindingTarget, Block, BreakStmt, ContinueStmt, Decl, DeclKind, DoWhileStmt, Expr, ExprKind,
    ForInit, ForStmt, FunctionDecl, IfStmt, LabeledStmt, LiteralKind, Parameter, SourceElement,
    Span, Stmt, StmtKind, VariableDecl, VariableStmt, WhileStmt,
};
use incolith_sema::{Resolution, SymbolId, SymbolKind, Ty, TyId};

use crate::context::{BlockBreakTarget, CodegenCtx, CurrentFnState, LocalSlot, LoopTarget};
use crate::emit_expr::{emit_expr_discard, emit_rvalue};
use crate::emit_struct::{emit_struct_members, emit_struct_static_field_inits};
use crate::error::CodegenError;
use crate::mangle;
use crate::types::LoweredType;

/// Emits LLVM IR bodies for `__incolith_module_init`, `struct` members, and all top-level functions.
pub(crate) fn emit_module_bodies<'ctx, 'a>(
    ctx: &mut CodegenCtx<'ctx, 'a>,
) -> Result<(), CodegenError> {
    emit_module_init(ctx)?;

    for element in &ctx.program.elements {
        match element {
            SourceElement::Decl(decl) => match &decl.kind {
                DeclKind::Function(func) => emit_function(ctx, decl, func)?,
                DeclKind::Struct(st) => emit_struct_members(ctx, decl, st)?,
                _ => {}
            },
            SourceElement::Stmt(stmt) => {
                if let StmtKind::Decl(decl) = &stmt.kind {
                    match &decl.kind {
                        DeclKind::Function(func) => emit_function(ctx, decl, func)?,
                        DeclKind::Struct(st) => emit_struct_members(ctx, decl, st)?,
                        _ => {}
                    }
                }
            }
            SourceElement::Import(_) | SourceElement::Export(_) => {}
        }
    }

    Ok(())
}

/// Emits `void @__incolith_module_init()` with an idempotency guard for top-level vars and statements.
fn emit_module_init(ctx: &mut CodegenCtx<'_, '_>) -> Result<(), CodegenError> {
    let init_fn = ctx.module_init_fn.ok_or_else(|| {
        CodegenError::ir_generation("missing `__incolith_module_init` declaration", Span::DUMMY)
    })?;
    let done_global = ctx.module_init_done.ok_or_else(|| {
        CodegenError::ir_generation("missing `__incolith_module_init_done` global", Span::DUMMY)
    })?;

    let entry_bb = ctx.context.append_basic_block(init_fn, "entry");
    let body_bb = ctx.context.append_basic_block(init_fn, "init_body");
    let done_bb = ctx.context.append_basic_block(init_fn, "done");

    let bool_ty = ctx.context.bool_type();
    ctx.builder.position_at_end(entry_bb);
    let done_val = ctx
        .builder
        .build_load(bool_ty, done_global.as_pointer_value(), "init_done")
        .map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to load module init guard: {err}"),
                Span::DUMMY,
            )
        })?
        .into_int_value();
    ctx.builder
        .build_conditional_branch(done_val, done_bb, body_bb)
        .map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to branch on module init guard: {err}"),
                Span::DUMMY,
            )
        })?;

    ctx.builder.position_at_end(body_bb);
    ctx.builder
        .build_store(done_global.as_pointer_value(), bool_ty.const_int(1, false))
        .map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to store module init guard: {err}"),
                Span::DUMMY,
            )
        })?;

    ctx.current_fn = Some(CurrentFnState {
        fn_value: init_fn,
        ret_ty: ctx.model.types.void(),
        entry_bb,
        this_slot: None,
    });
    ctx.locals.clear();
    ctx.clear_fn_control_flow();

    // Emit module-level variable/static-field initializers and top-level statements in source order.
    let res = (|| -> Result<(), CodegenError> {
        for element in &ctx.program.elements {
            if ctx.current_block_terminated() {
                break;
            }
            match element {
                SourceElement::Decl(decl) => match &decl.kind {
                    DeclKind::Variable(vs) => emit_global_var_inits(ctx, vs)?,
                    DeclKind::Struct(st) => emit_struct_static_field_inits(ctx, st)?,
                    _ => {}
                },
                SourceElement::Stmt(stmt) => match &stmt.kind {
                    StmtKind::Variable(vs) => emit_global_var_inits(ctx, vs)?,
                    StmtKind::Decl(decl) => match &decl.kind {
                        DeclKind::Variable(vs) => emit_global_var_inits(ctx, vs)?,
                        DeclKind::Struct(st) => emit_struct_static_field_inits(ctx, st)?,
                        _ => {}
                    },
                    StmtKind::Empty => {}
                    _ => emit_stmt(ctx, stmt)?,
                },
                SourceElement::Import(_) | SourceElement::Export(_) => {}
            }
        }

        // Seal an unterminated trailing block according to the semantic return type.
        if !ctx.current_block_terminated() {
            ctx.builder
                .build_unconditional_branch(done_bb)
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to branch to module init exit: {err}"),
                        Span::DUMMY,
                    )
                })?;
        }

        ctx.builder.position_at_end(done_bb);
        ctx.builder.build_return(None).map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to emit return in `__incolith_module_init`: {err}"),
                Span::DUMMY,
            )
        })?;
        Ok(())
    })();

    ctx.locals.clear();
    ctx.clear_fn_control_flow();
    ctx.current_fn = None;
    res
}

/// Emits runtime initializer assignments for module-level `let`/`const` declarations.
fn emit_global_var_inits(
    ctx: &mut CodegenCtx<'_, '_>,
    vs: &VariableStmt,
) -> Result<(), CodegenError> {
    for vd in &vs.declarations {
        if ctx.current_block_terminated() {
            break;
        }
        match &vd.target {
            BindingTarget::Ident(ident) => {
                if let Some(init) = &vd.init {
                    let Some(val) = emit_rvalue(ctx, init)? else {
                        break;
                    };
                    if ctx.current_block_terminated() {
                        break;
                    }
                    let sym_id = ctx.resolve_span_symbol(ident.span, "global variable")?;
                    let slot = ctx.globals.get(&sym_id).copied().ok_or_else(|| {
                        CodegenError::semantic_inconsistency(
                            format!("global variable `{}` was not declared", ident.as_str()),
                            ident.span,
                        )
                    })?;
                    ctx.builder
                        .build_store(slot.global.as_pointer_value(), val)
                        .map_err(|err| {
                            CodegenError::ir_generation(
                                format!("failed to initialize global `{}`: {err}", ident.as_str()),
                                vd.span,
                            )
                        })?;
                }
            }
            BindingTarget::Wildcard(_) => {
                if let Some(init) = &vd.init {
                    emit_expr_discard(ctx, init)?;
                }
            }
            BindingTarget::Tuple { .. } | BindingTarget::Object { .. } => {
                return Err(CodegenError::unsupported(
                    "destructuring variable declarations are not supported in codegen MVP",
                    vd.span,
                ));
            }
        }
    }
    Ok(())
}

/// Emits the LLVM IR body for a declared top-level function.
///
/// Looks up the Pass 1 `FunctionValue` and semantic signature, sets up an `entry` basic block,
/// and spills all named parameters into entry-block `alloca` slots (supporting mutability, `&param`,
/// and `mem2reg` promotion). For `main`, emits an initial call to `__incolith_module_init` before
/// lowering the body so module globals are initialized once. Unterminated function exits emit
/// `ret void` for `void`, `unreachable` for `never`, or `E6003` for non-void functions, and
/// `ctx.locals` / `ctx.current_fn` are always cleared before returning.
fn emit_function<'ctx, 'a>(
    ctx: &mut CodegenCtx<'ctx, 'a>,
    decl: &'a Decl,
    func: &'a FunctionDecl,
) -> Result<(), CodegenError> {
    let fn_sym = match ctx.entry_module().resolution(decl.id) {
        Some(Resolution::Symbol(sym_id)) => sym_id,
        _ => ctx.resolve_span_symbol(func.name.span, "function declaration")?,
    };
    let fn_val = ctx.functions.get(&fn_sym).copied().ok_or_else(|| {
        CodegenError::semantic_inconsistency(
            format!(
                "function `{}` was not declared in Pass 1",
                func.name.as_str()
            ),
            decl.span,
        )
    })?;
    let fn_ty_id = ctx.resolve_symbol_type(fn_sym, decl.span)?;
    let ret_ty = match ctx.model.types.get(fn_ty_id) {
        Ty::Function(f) => f.ret,
        _ => {
            return Err(CodegenError::semantic_inconsistency(
                format!("expected function type for `{}`", func.name.as_str()),
                decl.span,
            ));
        }
    };
    let param_syms = match &ctx.model.symbols.get(fn_sym).kind {
        SymbolKind::Function { params, .. } => params.clone(),
        _ => {
            return Err(CodegenError::semantic_inconsistency(
                format!("symbol `{}` is not a function", func.name.as_str()),
                decl.span,
            ));
        }
    };
    if param_syms.len() != func.params.params.len() {
        return Err(CodegenError::semantic_inconsistency(
            format!(
                "parameter symbol count mismatch for `{}`",
                func.name.as_str()
            ),
            func.params.span,
        ));
    }
    let body = func.body.as_ref().ok_or_else(|| {
        CodegenError::unsupported(
            "bodyless function declarations are not supported in codegen MVP",
            func.span,
        )
    })?;

    let entry_bb = ctx.context.append_basic_block(fn_val, "entry");
    ctx.builder.position_at_end(entry_bb);

    ctx.current_fn = Some(CurrentFnState {
        fn_value: fn_val,
        ret_ty,
        entry_bb,
        this_slot: None,
    });
    ctx.locals.clear();
    ctx.clear_fn_control_flow();

    // Spill incoming SSA parameters into entry-block `alloca` slots keyed by `SymbolId`.
    let res = (|| -> Result<(), CodegenError> {
        spill_params_into_locals(
            ctx,
            fn_val,
            &func.params.params,
            &param_syms,
            0,
            func.name.as_str(),
        )?;

        // Automatically run module initialization at `main` entry (guarded against re-execution).
        if func.name.as_str() == mangle::MAIN_FN {
            let init_fn = ctx.module_init_fn.ok_or_else(|| {
                CodegenError::ir_generation("missing `__incolith_module_init` declaration", func.span)
            })?;
            ctx.builder.build_call(init_fn, &[], "").map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to emit `__incolith_module_init` call in `main`: {err}"),
                    func.span,
                )
            })?;
        }

        emit_block(ctx, body)?;
        seal_function_exit(ctx, ret_ty, func.span, func.name.as_str())
    })();

    ctx.locals.clear();
    ctx.clear_fn_control_flow();
    ctx.current_fn = None;
    res
}

/// Spills incoming SSA parameters starting at `llvm_param_offset` into entry-block `alloca` slots.
pub(crate) fn spill_params_into_locals<'ctx>(
    ctx: &mut CodegenCtx<'ctx, '_>,
    fn_val: FunctionValue<'ctx>,
    params: &[Parameter],
    param_syms: &[SymbolId],
    llvm_param_offset: u32,
    callable_name: &str,
) -> Result<(), CodegenError> {
    for (idx, (param_ast, &param_sym)) in params.iter().zip(param_syms.iter()).enumerate() {
        match &param_ast.target {
            BindingTarget::Ident(ident) => {
                let param_ty_id = ctx.resolve_symbol_type(param_sym, param_ast.span)?;
                let basic_ty = ctx.types.lower_basic_type(param_ty_id, param_ast.span)?;
                let slot_ptr = ctx.create_entry_block_alloca(basic_ty, ident.as_str())?;
                let param_val = fn_val
                    .get_nth_param(llvm_param_offset + idx as u32)
                    .ok_or_else(|| {
                        CodegenError::ir_generation(
                            format!("missing LLVM parameter #{idx} on `{callable_name}`"),
                            param_ast.span,
                        )
                    })?;
                ctx.builder
                    .build_store(slot_ptr, param_val)
                    .map_err(|err| {
                        CodegenError::ir_generation(
                            format!("failed to spill parameter `{}`: {err}", ident.as_str()),
                            param_ast.span,
                        )
                    })?;
                ctx.locals.insert(
                    param_sym,
                    LocalSlot {
                        ptr: slot_ptr,
                        ty: basic_ty,
                    },
                );
            }
            BindingTarget::Wildcard(_) => {}
            BindingTarget::Tuple { .. } | BindingTarget::Object { .. } => {
                return Err(CodegenError::unsupported(
                    "destructuring parameters are not supported in codegen MVP",
                    param_ast.span,
                ));
            }
        }
    }
    Ok(())
}

/// Seals an unterminated trailing basic block according to the callable's semantic return type.
pub(crate) fn seal_function_exit(
    ctx: &mut CodegenCtx<'_, '_>,
    ret_ty: TyId,
    span: Span,
    callable_name: &str,
) -> Result<(), CodegenError> {
    if ctx.current_block_terminated() {
        return Ok(());
    }
    match ctx.types.lower_type(ret_ty, span)? {
        LoweredType::Void => {
            ctx.builder.build_return(None).map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to emit implicit `ret void` in `{callable_name}`: {err}"),
                    span,
                )
            })?;
        }
        LoweredType::Never => {
            ctx.builder.build_unreachable().map_err(|err| {
                CodegenError::ir_generation(
                    format!(
                        "failed to emit `unreachable` in `never` callable `{callable_name}`: {err}"
                    ),
                    span,
                )
            })?;
        }
        LoweredType::Basic(_) => {
            return Err(CodegenError::ir_generation(
                format!("non-void callable `{callable_name}` may exit without returning a value"),
                span,
            ));
        }
    }
    Ok(())
}

/// Emits all statements in `block`, stopping early if the active basic block terminates.
pub(crate) fn emit_block(ctx: &mut CodegenCtx<'_, '_>, block: &Block) -> Result<(), CodegenError> {
    for stmt in &block.statements {
        if ctx.current_block_terminated() {
            break;
        }
        emit_stmt(ctx, stmt)?;
    }
    Ok(())
}

/// Emits LLVM IR for a single statement inside a function or module initializer.
pub(crate) fn emit_stmt(ctx: &mut CodegenCtx<'_, '_>, stmt: &Stmt) -> Result<(), CodegenError> {
    if ctx.current_block_terminated() {
        return Ok(());
    }

    match &stmt.kind {
        StmtKind::Block(block) => emit_block(ctx, block),
        StmtKind::Variable(vs) => emit_local_var_stmt(ctx, vs),
        StmtKind::Decl(decl) => match &decl.kind {
            DeclKind::Variable(vs) => emit_local_var_stmt(ctx, vs),
            DeclKind::TypeAlias(_) => Ok(()),
            DeclKind::Function(_) => Err(CodegenError::unsupported(
                "nested function declarations are not supported in codegen MVP",
                decl.span,
            )),
            DeclKind::Struct(_) => Err(CodegenError::unsupported(
                "local `struct` declarations are not supported in codegen MVP",
                decl.span,
            )),
            DeclKind::Class(_)
            | DeclKind::Interface(_)
            | DeclKind::Enum(_)
            | DeclKind::Using(_)
            | DeclKind::ExternBlock(_)
            | DeclKind::SingleExtern(_) => Err(CodegenError::unsupported(
                "local declaration is not supported in codegen MVP",
                decl.span,
            )),
            DeclKind::Error => Err(CodegenError::semantic_inconsistency(
                "cannot generate code for parser error declaration",
                decl.span,
            )),
        },
        StmtKind::Return(ret) => {
            if let Some(val_expr) = &ret.value {
                let raw_ty = ctx.resolve_node_type(val_expr.id, val_expr.span)?;
                let canon_ty = ctx.canonical_ty(raw_ty, val_expr.span)?;
                if canon_ty == ctx.model.types.void() || canon_ty == ctx.model.types.never() {
                    emit_expr_discard(ctx, val_expr)?;
                    // Seal an unterminated trailing block according to the semantic return type.
                    if !ctx.current_block_terminated() {
                        ctx.builder.build_return(None).map_err(|err| {
                            CodegenError::ir_generation(
                                format!("failed to emit void `ret`: {err}"),
                                ret.span,
                            )
                        })?;
                    }
                } else {
                    let Some(val) = emit_rvalue(ctx, val_expr)? else {
                        return Ok(());
                    };
                    // Seal an unterminated trailing block according to the semantic return type.
                    if !ctx.current_block_terminated() {
                        ctx.builder.build_return(Some(&val)).map_err(|err| {
                            CodegenError::ir_generation(
                                format!("failed to emit `ret`: {err}"),
                                ret.span,
                            )
                        })?;
                    }
                }
            } else {
                ctx.builder.build_return(None).map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to emit void `ret`: {err}"),
                        ret.span,
                    )
                })?;
            }
            Ok(())
        }
        StmtKind::Expr(expr) => emit_expr_discard(ctx, expr),
        StmtKind::Empty | StmtKind::Debugger => Ok(()),
        StmtKind::If(if_stmt) => emit_if_stmt(ctx, if_stmt),
        StmtKind::While(while_stmt) => emit_while_stmt(ctx, while_stmt, Vec::new()),
        StmtKind::DoWhile(do_while_stmt) => emit_do_while_stmt(ctx, do_while_stmt, Vec::new()),
        StmtKind::For(for_stmt) => emit_for_stmt(ctx, for_stmt, stmt.span, Vec::new()),
        StmtKind::Labeled(labeled_stmt) => emit_labeled_stmt(ctx, labeled_stmt),
        StmtKind::Break(break_stmt) => emit_break_stmt(ctx, break_stmt),
        StmtKind::Continue(continue_stmt) => emit_continue_stmt(ctx, continue_stmt),
        StmtKind::Switch(_) => Err(CodegenError::unsupported(
            "`switch` statements are not supported in codegen MVP",
            stmt.span,
        )),
        StmtKind::Using(_) => Err(CodegenError::unsupported(
            "`using` statements are not supported in codegen MVP",
            stmt.span,
        )),
        StmtKind::Defer(_) => Err(CodegenError::unsupported(
            "`defer` statements are not supported in codegen MVP",
            stmt.span,
        )),
        StmtKind::Unsafe(_) => Err(CodegenError::unsupported(
            "`unsafe` blocks are not supported in codegen MVP",
            stmt.span,
        )),
        StmtKind::Error => Err(CodegenError::semantic_inconsistency(
            "cannot generate code for parser error statement",
            stmt.span,
        )),
    }
}

/// Returns `true` when `expr` is a parenthesized or bare boolean `true` literal.
fn is_const_true_expr(expr: &Expr) -> bool {
    let mut current = expr;
    while let ExprKind::Parenthesized(inner) = &current.kind {
        current = inner;
    }
    matches!(
        &current.kind,
        ExprKind::Literal(lit) if matches!(lit.kind, LiteralKind::Bool(true))
    )
}

/// Emits LLVM IR for an `if` / `else` statement, omitting the merge block when both branches terminate.
fn emit_if_stmt(ctx: &mut CodegenCtx<'_, '_>, if_stmt: &IfStmt) -> Result<(), CodegenError> {
    let Some(cond_val_enum) = emit_rvalue(ctx, &if_stmt.condition)? else {
        return Ok(());
    };
    let cond_val = cond_val_enum.into_int_value();
    let then_bb = ctx.append_block("if_then", if_stmt.then_branch.span)?;

    if let Some(else_branch) = &if_stmt.else_branch {
        let else_bb = ctx.append_block("if_else", else_branch.span)?;
        ctx.builder
            .build_conditional_branch(cond_val, then_bb, else_bb)
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to emit `if`/`else` conditional branch: {err}"),
                    if_stmt.span,
                )
            })?;

        ctx.builder.position_at_end(then_bb);
        emit_stmt(ctx, &if_stmt.then_branch)?;
        let then_end = if ctx.current_block_terminated() {
            None
        } else {
            Some(ctx.current_insert_block(if_stmt.then_branch.span)?)
        };

        ctx.builder.position_at_end(else_bb);
        emit_stmt(ctx, else_branch)?;
        let else_end = if ctx.current_block_terminated() {
            None
        } else {
            Some(ctx.current_insert_block(else_branch.span)?)
        };

        if then_end.is_none() && else_end.is_none() {
            return Ok(());
        }

        let merge_bb = ctx.append_block("if_merge", if_stmt.span)?;
        if let Some(bb) = then_end {
            ctx.builder.position_at_end(bb);
            ctx.builder
                .build_unconditional_branch(merge_bb)
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to branch from `if` then-block: {err}"),
                        if_stmt.span,
                    )
                })?;
        }
        if let Some(bb) = else_end {
            ctx.builder.position_at_end(bb);
            ctx.builder
                .build_unconditional_branch(merge_bb)
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to branch from `if` else-block: {err}"),
                        if_stmt.span,
                    )
                })?;
        }
        ctx.builder.position_at_end(merge_bb);
    } else {
        let merge_bb = ctx.append_block("if_merge", if_stmt.span)?;
        ctx.builder
            .build_conditional_branch(cond_val, then_bb, merge_bb)
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to emit `if` conditional branch: {err}"),
                    if_stmt.span,
                )
            })?;

        ctx.builder.position_at_end(then_bb);
        emit_stmt(ctx, &if_stmt.then_branch)?;
        ctx.branch_if_unterminated(merge_bb, if_stmt.span)?;
        ctx.builder.position_at_end(merge_bb);
    }

    Ok(())
}

/// Emits a labeled statement, supporting stacked loop labels and `break label` on non-loop statements.
fn emit_labeled_stmt(
    ctx: &mut CodegenCtx<'_, '_>,
    labeled: &LabeledStmt,
) -> Result<(), CodegenError> {
    let mut labels = vec![labeled.label.as_str().to_string()];
    let mut inner: &Stmt = &labeled.statement;
    while let StmtKind::Labeled(next) = &inner.kind {
        labels.push(next.label.as_str().to_string());
        inner = &next.statement;
    }

    match &inner.kind {
        StmtKind::While(w) => emit_while_stmt(ctx, w, labels),
        StmtKind::DoWhile(dw) => emit_do_while_stmt(ctx, dw, labels),
        StmtKind::For(f) => emit_for_stmt(ctx, f, inner.span, labels),
        _ => {
            let after_bb = ctx.append_block("label_after", inner.span)?;
            let pushed_count = labels.len();
            for label in labels {
                ctx.block_break_targets.push(BlockBreakTarget {
                    label,
                    break_bb: after_bb,
                    break_used: false,
                });
            }

            let body_res = emit_stmt(ctx, inner);
            let mut any_break = false;
            for _ in 0..pushed_count {
                if let Some(target) = ctx.block_break_targets.pop() {
                    any_break |= target.break_used;
                }
            }
            body_res?;

            let falls_through = ctx.branch_if_unterminated(after_bb, inner.span)?;
            if falls_through || any_break {
                ctx.builder.position_at_end(after_bb);
            } else {
                ctx.remove_unused_block(after_bb, inner.span)?;
            }
            Ok(())
        }
    }
}

/// Emits LLVM IR for a `while` loop with optional stacked labels and constant-`true` exit elision.
fn emit_while_stmt(
    ctx: &mut CodegenCtx<'_, '_>,
    while_stmt: &WhileStmt,
    labels: Vec<String>,
) -> Result<(), CodegenError> {
    let cond_bb = ctx.append_block("while_cond", while_stmt.span)?;
    let body_bb = ctx.append_block("while_body", while_stmt.span)?;
    let after_bb = ctx.append_block("while_after", while_stmt.span)?;

    ctx.branch_if_unterminated(cond_bb, while_stmt.span)?;
    ctx.builder.position_at_end(cond_bb);

    let has_cond_false_edge = if is_const_true_expr(&while_stmt.condition) {
        ctx.builder
            .build_unconditional_branch(body_bb)
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to emit `while (true)` branch: {err}"),
                    while_stmt.span,
                )
            })?;
        false
    } else {
        let Some(cond_val_enum) = emit_rvalue(ctx, &while_stmt.condition)? else {
            ctx.remove_unused_block(body_bb, while_stmt.span)?;
            ctx.remove_unused_block(after_bb, while_stmt.span)?;
            return Ok(());
        };
        ctx.builder
            .build_conditional_branch(cond_val_enum.into_int_value(), body_bb, after_bb)
            .map_err(|err| {
                CodegenError::ir_generation(
                    format!("failed to emit `while` condition branch: {err}"),
                    while_stmt.span,
                )
            })?;
        true
    };

    ctx.loop_stack.push(LoopTarget {
        labels,
        continue_bb: cond_bb,
        break_bb: after_bb,
        break_used: false,
        continue_used: false,
    });

    ctx.builder.position_at_end(body_bb);
    let body_res = emit_stmt(ctx, &while_stmt.body);
    let loop_target = ctx.loop_stack.pop().ok_or_else(|| {
        CodegenError::ir_generation("loop stack underflow in `while`", while_stmt.span)
    })?;
    body_res?;

    ctx.branch_if_unterminated(cond_bb, while_stmt.span)?;

    if has_cond_false_edge || loop_target.break_used {
        ctx.builder.position_at_end(after_bb);
    } else {
        ctx.remove_unused_block(after_bb, while_stmt.span)?;
    }

    Ok(())
}

/// Emits LLVM IR for a `do..while` loop with optional stacked labels and constant-`true` handling.
fn emit_do_while_stmt(
    ctx: &mut CodegenCtx<'_, '_>,
    do_while: &DoWhileStmt,
    labels: Vec<String>,
) -> Result<(), CodegenError> {
    let body_bb = ctx.append_block("do_body", do_while.span)?;
    let cond_bb = ctx.append_block("do_cond", do_while.span)?;
    let after_bb = ctx.append_block("do_after", do_while.span)?;

    ctx.branch_if_unterminated(body_bb, do_while.span)?;
    ctx.loop_stack.push(LoopTarget {
        labels,
        continue_bb: cond_bb,
        break_bb: after_bb,
        break_used: false,
        continue_used: false,
    });

    ctx.builder.position_at_end(body_bb);
    let body_res = emit_stmt(ctx, &do_while.body);
    let loop_target = ctx.loop_stack.pop().ok_or_else(|| {
        CodegenError::ir_generation("loop stack underflow in `do..while`", do_while.span)
    })?;
    body_res?;

    let body_falls_through = ctx.branch_if_unterminated(cond_bb, do_while.span)?;
    let cond_reachable = body_falls_through || loop_target.continue_used;

    let has_cond_false_edge = if !cond_reachable {
        ctx.remove_unused_block(cond_bb, do_while.span)?;
        false
    } else {
        ctx.builder.position_at_end(cond_bb);
        if is_const_true_expr(&do_while.condition) {
            ctx.builder
                .build_unconditional_branch(body_bb)
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to emit `do..while (true)` backedge: {err}"),
                        do_while.span,
                    )
                })?;
            false
        } else if let Some(cond_val_enum) = emit_rvalue(ctx, &do_while.condition)? {
            ctx.builder
                .build_conditional_branch(cond_val_enum.into_int_value(), body_bb, after_bb)
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to emit `do..while` condition branch: {err}"),
                        do_while.span,
                    )
                })?;
            true
        } else {
            false
        }
    };

    if has_cond_false_edge || loop_target.break_used {
        ctx.builder.position_at_end(after_bb);
    } else {
        ctx.remove_unused_block(after_bb, do_while.span)?;
    }

    Ok(())
}

/// Emits LLVM IR for a C-style `for` loop (`for..of`/`for..in` return `E6001`).
fn emit_for_stmt(
    ctx: &mut CodegenCtx<'_, '_>,
    for_stmt: &ForStmt,
    span: Span,
    labels: Vec<String>,
) -> Result<(), CodegenError> {
    let ForStmt::Standard {
        init,
        test,
        update,
        body,
    } = for_stmt
    else {
        return Err(CodegenError::unsupported(
            "`for..of` and `for..in` iteration loops are not supported in codegen MVP",
            span,
        ));
    };

    if let Some(for_init) = init {
        match for_init {
            ForInit::Let(decls) | ForInit::Const(decls) => {
                emit_local_var_decls(ctx, decls)?;
            }
            ForInit::Expr(exprs) => {
                for expr in exprs {
                    if ctx.current_block_terminated() {
                        break;
                    }
                    emit_expr_discard(ctx, expr)?;
                }
            }
        }
    }
    if ctx.current_block_terminated() {
        return Ok(());
    }

    let cond_bb = ctx.append_block("for_cond", span)?;
    let body_bb = ctx.append_block("for_body", span)?;
    let update_bb = ctx.append_block("for_update", span)?;
    let after_bb = ctx.append_block("for_after", span)?;

    ctx.branch_if_unterminated(cond_bb, span)?;
    ctx.builder.position_at_end(cond_bb);

    let has_cond_false_edge = match test {
        Some(test_expr) if !is_const_true_expr(test_expr) => {
            let Some(cond_val_enum) = emit_rvalue(ctx, test_expr)? else {
                ctx.remove_unused_block(body_bb, span)?;
                ctx.remove_unused_block(update_bb, span)?;
                ctx.remove_unused_block(after_bb, span)?;
                return Ok(());
            };
            ctx.builder
                .build_conditional_branch(cond_val_enum.into_int_value(), body_bb, after_bb)
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to emit `for` condition branch: {err}"),
                        span,
                    )
                })?;
            true
        }
        _ => {
            ctx.builder
                .build_unconditional_branch(body_bb)
                .map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to emit `for` entry branch: {err}"),
                        span,
                    )
                })?;
            false
        }
    };

    ctx.loop_stack.push(LoopTarget {
        labels,
        continue_bb: update_bb,
        break_bb: after_bb,
        break_used: false,
        continue_used: false,
    });

    ctx.builder.position_at_end(body_bb);
    let body_res = emit_stmt(ctx, body);
    let loop_target = ctx
        .loop_stack
        .pop()
        .ok_or_else(|| CodegenError::ir_generation("loop stack underflow in `for`", span))?;
    body_res?;

    let body_falls_through = ctx.branch_if_unterminated(update_bb, span)?;
    if body_falls_through || loop_target.continue_used {
        ctx.builder.position_at_end(update_bb);
        if let Some(updates) = update {
            for expr in updates {
                if ctx.current_block_terminated() {
                    break;
                }
                emit_expr_discard(ctx, expr)?;
            }
        }
        ctx.branch_if_unterminated(cond_bb, span)?;
    } else {
        ctx.remove_unused_block(update_bb, span)?;
    }

    if has_cond_false_edge || loop_target.break_used {
        ctx.builder.position_at_end(after_bb);
    } else {
        ctx.remove_unused_block(after_bb, span)?;
    }

    Ok(())
}

/// Emits a branch to the matching enclosing loop or labeled non-loop break target.
fn emit_break_stmt(ctx: &mut CodegenCtx<'_, '_>, brk: &BreakStmt) -> Result<(), CodegenError> {
    let target_bb = if let Some(label) = &brk.label {
        let name = label.as_str();
        if let Some(loop_target) = ctx
            .loop_stack
            .iter_mut()
            .rev()
            .find(|t| t.labels.iter().any(|l| l == name))
        {
            loop_target.break_used = true;
            loop_target.break_bb
        } else if let Some(block_target) = ctx
            .block_break_targets
            .iter_mut()
            .rev()
            .find(|t| t.label == name)
        {
            block_target.break_used = true;
            block_target.break_bb
        } else {
            return Err(CodegenError::semantic_inconsistency(
                format!("undefined `break` label `{name}`"),
                brk.span,
            ));
        }
    } else if let Some(loop_target) = ctx.loop_stack.last_mut() {
        loop_target.break_used = true;
        loop_target.break_bb
    } else {
        return Err(CodegenError::semantic_inconsistency(
            "`break` statement has no enclosing loop target",
            brk.span,
        ));
    };

    ctx.builder
        .build_unconditional_branch(target_bb)
        .map_err(|err| {
            CodegenError::ir_generation(format!("failed to emit `break` branch: {err}"), brk.span)
        })?;
    Ok(())
}

/// Emits a branch to the matching enclosing loop's `continue` target block.
fn emit_continue_stmt(
    ctx: &mut CodegenCtx<'_, '_>,
    cont: &ContinueStmt,
) -> Result<(), CodegenError> {
    let target_bb = if let Some(label) = &cont.label {
        let name = label.as_str();
        if let Some(loop_target) = ctx
            .loop_stack
            .iter_mut()
            .rev()
            .find(|t| t.labels.iter().any(|l| l == name))
        {
            loop_target.continue_used = true;
            loop_target.continue_bb
        } else {
            return Err(CodegenError::semantic_inconsistency(
                format!("undefined `continue` label `{name}`"),
                cont.span,
            ));
        }
    } else if let Some(loop_target) = ctx.loop_stack.last_mut() {
        loop_target.continue_used = true;
        loop_target.continue_bb
    } else {
        return Err(CodegenError::semantic_inconsistency(
            "`continue` statement has no enclosing loop target",
            cont.span,
        ));
    };

    ctx.builder
        .build_unconditional_branch(target_bb)
        .map_err(|err| {
            CodegenError::ir_generation(
                format!("failed to emit `continue` branch: {err}"),
                cont.span,
            )
        })?;
    Ok(())
}

/// Allocates entry-block `alloca` slots and emits initializers for local `let`/`const` bindings.
fn emit_local_var_stmt(
    ctx: &mut CodegenCtx<'_, '_>,
    vs: &VariableStmt,
) -> Result<(), CodegenError> {
    emit_local_var_decls(ctx, &vs.declarations)
}

/// Allocates entry-block `alloca` slots and emits initializers for a slice of local declarators.
fn emit_local_var_decls(
    ctx: &mut CodegenCtx<'_, '_>,
    declarations: &[VariableDecl],
) -> Result<(), CodegenError> {
    for vd in declarations {
        if ctx.current_block_terminated() {
            break;
        }
        match &vd.target {
            BindingTarget::Ident(ident) => {
                let sym_id = ctx.resolve_span_symbol(ident.span, "local variable")?;
                let ty_id = ctx.resolve_symbol_type(sym_id, vd.span)?;
                let basic_ty = ctx.types.lower_basic_type(ty_id, vd.span)?;

                let init_val = match &vd.init {
                    Some(init_expr) => match emit_rvalue(ctx, init_expr)? {
                        Some(val) => val,
                        None => break,
                    },
                    None => basic_ty.const_zero(),
                };
                if ctx.current_block_terminated() {
                    break;
                }

                let slot_ptr = ctx.create_entry_block_alloca(basic_ty, ident.as_str())?;
                ctx.builder.build_store(slot_ptr, init_val).map_err(|err| {
                    CodegenError::ir_generation(
                        format!("failed to store local variable `{}`: {err}", ident.as_str()),
                        vd.span,
                    )
                })?;
                ctx.locals.insert(
                    sym_id,
                    LocalSlot {
                        ptr: slot_ptr,
                        ty: basic_ty,
                    },
                );
            }
            BindingTarget::Wildcard(_) => {
                if let Some(init_expr) = &vd.init {
                    emit_expr_discard(ctx, init_expr)?;
                }
            }
            BindingTarget::Tuple { .. } | BindingTarget::Object { .. } => {
                return Err(CodegenError::unsupported(
                    "destructuring variable declarations are not supported in codegen MVP",
                    vd.span,
                ));
            }
        }
    }
    Ok(())
}
