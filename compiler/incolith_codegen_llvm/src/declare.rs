// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Pass 1 LLVM declaration pass for module init helpers, functions, and globals.

use inkwell::module::Linkage;
use incolith_ast::{
    Attribute, AttributeInput, BindingTarget, Decl, DeclKind, ExprKind, FunctionDecl, Parameter,
    SourceElement, StmtKind, StructDecl, StructMember, VariableStmt,
};
use incolith_sema::{Resolution, Ty};

use crate::context::{CodegenCtx, GlobalSlot};
use crate::error::CodegenError;
use crate::mangle;

/// Declares module init symbols, structs, top-level functions, and global variables in the LLVM module.
pub(crate) fn declare_module<'ctx, 'a>(ctx: &mut CodegenCtx<'ctx, 'a>) -> Result<(), CodegenError> {
    declare_module_init_symbols(ctx);
    // Stage 1a: lower all `struct` layouts and member signatures before functions/globals reference them.
    declare_all_structs(ctx)?;

    for element in &ctx.program.elements {
        match element {
            SourceElement::Import(imp) => {
                return Err(CodegenError::unsupported(
                    "`import` declarations are not supported in codegen MVP",
                    imp.span,
                ));
            }
            SourceElement::Export(exp) => {
                return Err(CodegenError::unsupported(
                    "`export` declarations are not supported in codegen MVP",
                    exp.span,
                ));
            }
            SourceElement::Decl(decl) => declare_top_level_decl(ctx, decl)?,
            SourceElement::Stmt(stmt) => match &stmt.kind {
                StmtKind::Empty => {}
                StmtKind::Decl(decl) => declare_top_level_decl(ctx, decl)?,
                StmtKind::Variable(vs) => declare_global_vars(ctx, vs)?,
                StmtKind::Using(_) => {
                    return Err(CodegenError::unsupported(
                        "`using` statements are not supported in codegen MVP",
                        stmt.span,
                    ));
                }
                StmtKind::Defer(_) => {
                    return Err(CodegenError::unsupported(
                        "`defer` statements are not supported in codegen MVP",
                        stmt.span,
                    ));
                }
                StmtKind::Unsafe(_) => {
                    return Err(CodegenError::unsupported(
                        "`unsafe` blocks are not supported in codegen MVP",
                        stmt.span,
                    ));
                }
                StmtKind::Switch(_) => {
                    return Err(CodegenError::unsupported(
                        "`switch` statements are not supported in codegen MVP",
                        stmt.span,
                    ));
                }
                StmtKind::Error => {
                    return Err(CodegenError::semantic_inconsistency(
                        "cannot generate code for parser error statement",
                        stmt.span,
                    ));
                }
                _ => {}
            },
        }
    }

    Ok(())
}

/// Stage 1a: discovers and declares all top-level `struct` layouts, static fields, constructors, and methods.
fn declare_all_structs<'ctx, 'a>(ctx: &mut CodegenCtx<'ctx, 'a>) -> Result<(), CodegenError> {
    for element in &ctx.program.elements {
        let decl = match element {
            SourceElement::Decl(decl) => decl,
            SourceElement::Stmt(stmt) => match &stmt.kind {
                StmtKind::Decl(decl) => decl,
                _ => continue,
            },
            SourceElement::Import(_) | SourceElement::Export(_) => continue,
        };
        if let DeclKind::Struct(st) = &decl.kind {
            declare_struct(ctx, decl, st)?;
        }
    }
    Ok(())
}

/// Validates and lowers a single `struct` declaration, its static fields, constructor, and methods.
fn declare_struct<'ctx, 'a>(
    ctx: &mut CodegenCtx<'ctx, 'a>,
    decl: &'a Decl,
    st: &'a StructDecl,
) -> Result<(), CodegenError> {
    if st.type_parameters.is_some() {
        return Err(CodegenError::unsupported(
            "generic `struct` declarations are not supported in codegen MVP",
            decl.span,
        ));
    }
    if !st.implements.is_empty() {
        return Err(CodegenError::unsupported(
            "`struct ... implements ...` is not supported in codegen MVP",
            decl.span,
        ));
    }
    validate_struct_attributes(&st.attributes)?;

    let struct_sym = match ctx.entry_module().resolution(decl.id) {
        Some(Resolution::Symbol(sym_id)) => sym_id,
        _ => ctx.resolve_span_symbol(st.name.span, "struct declaration")?,
    };
    ctx.types.ensure_struct_layout(struct_sym, decl.span)?;
    ctx.struct_decls.insert(struct_sym, st);

    let struct_name = st.name.as_str();
    for member in &st.members {
        match member {
            StructMember::Field(field) => {
                if field.is_static {
                    let field_sym =
                        ctx.resolve_span_symbol(field.name.span, "struct static field")?;
                    let ty_id = ctx.resolve_symbol_type(field_sym, field.span)?;
                    let basic_ty = ctx.types.lower_basic_type(ty_id, field.span)?;
                    let mangled =
                        mangle::mangle_struct_static_field(struct_name, field.name.as_str());
                    let global = ctx.module.add_global(basic_ty, None, &mangled);
                    global.set_initializer(&basic_ty.const_zero());
                    global.set_constant(false);
                    ctx.globals.insert(
                        field_sym,
                        GlobalSlot {
                            global,
                            ty: basic_ty,
                        },
                    );
                } else if let Some(init) = &field.init {
                    let field_sym = ctx.resolve_span_symbol(field.name.span, "struct field")?;
                    ctx.struct_field_defaults.insert(field_sym, init);
                }
            }
            StructMember::Constructor(ctor) => {
                if ctor.params.rest.is_some() {
                    return Err(CodegenError::unsupported(
                        "rest parameters in `struct` constructors are not supported in codegen MVP",
                        ctor.params.span,
                    ));
                }
                validate_param_targets(&ctor.params.params)?;
                let ctor_sym = ctx.resolve_span_symbol(ctor.span, "struct constructor")?;
                let fn_ty_id = ctx.resolve_symbol_type(ctor_sym, ctor.span)?;
                let fn_ty = match ctx.model.types.get(fn_ty_id).clone() {
                    Ty::Function(f) => f,
                    _ => {
                        return Err(CodegenError::semantic_inconsistency(
                            format!(
                                "expected function signature type for `{struct_name}` constructor"
                            ),
                            ctor.span,
                        ));
                    }
                };
                let llvm_fn_ty = ctx.types.lower_method_type(&fn_ty, true, ctor.span)?;
                let mangled = mangle::mangle_struct_ctor(struct_name);
                let fn_val = ctx.module.add_function(&mangled, llvm_fn_ty, None);
                ctx.functions.insert(ctor_sym, fn_val);
                ctx.struct_ctors.insert(ctor_sym, (struct_sym, ctor));
            }
            StructMember::Method(method) => {
                if method.is_async {
                    return Err(CodegenError::unsupported(
                        "`async` methods are not supported in codegen MVP",
                        method.span,
                    ));
                }
                if method.type_parameters.is_some() {
                    return Err(CodegenError::unsupported(
                        "generic `struct` methods are not supported in codegen MVP",
                        method.span,
                    ));
                }
                if method.params.rest.is_some() {
                    return Err(CodegenError::unsupported(
                        "rest parameters in `struct` methods are not supported in codegen MVP",
                        method.params.span,
                    ));
                }
                validate_param_targets(&method.params.params)?;

                let method_sym = ctx.resolve_span_symbol(method.name.span, "struct method")?;
                let fn_ty_id = ctx.resolve_symbol_type(method_sym, method.span)?;
                let fn_ty = match ctx.model.types.get(fn_ty_id).clone() {
                    Ty::Function(f) => f,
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
                let has_this = !method.is_static;
                let llvm_fn_ty = ctx.types.lower_method_type(&fn_ty, has_this, method.span)?;
                let mangled = if method.is_static {
                    mangle::mangle_struct_static_method(struct_name, method.name.as_str())
                } else {
                    mangle::mangle_struct_method(struct_name, method.name.as_str())
                };
                let fn_val = ctx.module.add_function(&mangled, llvm_fn_ty, None);
                ctx.functions.insert(method_sym, fn_val);
                ctx.struct_methods.insert(method_sym, (struct_sym, method));
            }
        }
    }

    Ok(())
}

/// Validates `struct` attributes, allowing `#[repr(C)]` while rejecting `packed`/`align`/`union`.
fn validate_struct_attributes(attrs: &[Attribute]) -> Result<(), CodegenError> {
    for attr in attrs {
        if attr.name.as_str() == "repr" {
            let is_repr_c = match &attr.input {
                AttributeInput::Args(args) if args.len() == 1 && args[0].name.is_none() => {
                    matches!(&args[0].value.kind, ExprKind::Ident(id) if id.as_str() == "C")
                }
                _ => false,
            };
            if !is_repr_c {
                return Err(CodegenError::unsupported(
                    "`#[repr(...)]` modifiers other than `#[repr(C)]` are not supported in codegen MVP",
                    attr.span,
                ));
            }
        }
    }
    Ok(())
}

/// Validates that all parameters use simple identifier or wildcard bindings in the MVP.
fn validate_param_targets(params: &[Parameter]) -> Result<(), CodegenError> {
    for param in params {
        match &param.target {
            BindingTarget::Ident(_) | BindingTarget::Wildcard(_) => {}
            BindingTarget::Tuple { .. } | BindingTarget::Object { .. } => {
                return Err(CodegenError::unsupported(
                    "destructuring parameters are not supported in codegen MVP",
                    param.span,
                ));
            }
        }
    }
    Ok(())
}

/// Declares the idempotency guard global and synthesized `__incolith_module_init` function.
fn declare_module_init_symbols(ctx: &mut CodegenCtx<'_, '_>) {
    let bool_ty = ctx.context.bool_type();
    let done_global = ctx
        .module
        .add_global(bool_ty, None, mangle::MODULE_INIT_DONE_GLOBAL);
    done_global.set_linkage(Linkage::Internal);
    done_global.set_initializer(&bool_ty.const_zero());
    done_global.set_constant(false);
    ctx.module_init_done = Some(done_global);

    let init_fn_ty = ctx.context.void_type().fn_type(&[], false);
    let init_fn = ctx
        .module
        .add_function(mangle::MODULE_INIT_FN, init_fn_ty, None);
    ctx.module_init_fn = Some(init_fn);
}

/// Dispatches a top-level declaration node during Pass 1.
fn declare_top_level_decl<'ctx, 'a>(
    ctx: &mut CodegenCtx<'ctx, 'a>,
    decl: &'a Decl,
) -> Result<(), CodegenError> {
    match &decl.kind {
        DeclKind::TypeAlias(_) => Ok(()),
        DeclKind::Function(func) => declare_function(ctx, decl, func),
        DeclKind::Variable(vs) => declare_global_vars(ctx, vs),
        DeclKind::Struct(_) => Ok(()),
        DeclKind::Class(_) => Err(CodegenError::unsupported(
            "`class` declarations are not supported in codegen MVP",
            decl.span,
        )),
        DeclKind::Interface(_) => Err(CodegenError::unsupported(
            "`interface` declarations are not supported in codegen MVP",
            decl.span,
        )),
        DeclKind::Enum(_) => Err(CodegenError::unsupported(
            "`enum` declarations are not supported in codegen MVP",
            decl.span,
        )),
        DeclKind::Using(_) => Err(CodegenError::unsupported(
            "`using` declarations are not supported in codegen MVP",
            decl.span,
        )),
        DeclKind::ExternBlock(_) | DeclKind::SingleExtern(_) => Err(CodegenError::unsupported(
            "`extern` C-FFI declarations are not supported in codegen MVP",
            decl.span,
        )),
        DeclKind::Error => Err(CodegenError::semantic_inconsistency(
            "cannot generate code for parser error declaration",
            decl.span,
        )),
    }
}

/// Validates and declares an LLVM function signature for `func` in Pass 1.
fn declare_function<'ctx, 'a>(
    ctx: &mut CodegenCtx<'ctx, 'a>,
    decl: &'a Decl,
    func: &'a FunctionDecl,
) -> Result<(), CodegenError> {
    if func.is_async {
        return Err(CodegenError::unsupported(
            "`async` functions are not supported in codegen MVP",
            func.span,
        ));
    }
    if func.type_parameters.is_some() {
        return Err(CodegenError::unsupported(
            "generic functions are not supported in codegen MVP",
            func.span,
        ));
    }
    if func.params.rest.is_some() {
        return Err(CodegenError::unsupported(
            "rest parameters are not supported in codegen MVP",
            func.params.span,
        ));
    }
    if func.body.is_none() {
        return Err(CodegenError::unsupported(
            "bodyless function declarations are not supported in codegen MVP",
            func.span,
        ));
    }
    validate_param_targets(&func.params.params)?;

    let fn_sym = match ctx.entry_module().resolution(decl.id) {
        Some(Resolution::Symbol(sym_id)) => sym_id,
        _ => ctx.resolve_span_symbol(func.name.span, "function declaration")?,
    };
    let fn_ty_id = ctx.resolve_symbol_type(fn_sym, decl.span)?;
    let fn_ty = match ctx.model.types.get(fn_ty_id).clone() {
        Ty::Function(f) => f,
        _ => {
            return Err(CodegenError::semantic_inconsistency(
                format!(
                    "expected function signature type for `{}`",
                    func.name.as_str()
                ),
                decl.span,
            ));
        }
    };

    if func.name.as_str() == mangle::MAIN_FN
        && (!fn_ty.params.is_empty()
            || (fn_ty.ret != ctx.model.types.i32() && fn_ty.ret != ctx.model.types.void()))
    {
        return Err(CodegenError::unsupported(
            "entry point `main` in codegen MVP must take no parameters and return `int` or `void`",
            decl.span,
        ));
    }

    let llvm_fn_ty = ctx.types.lower_function_type(&fn_ty, decl.span)?;
    let mangled = mangle::mangle_function(func.name.as_str());
    let fn_val = ctx.module.add_function(&mangled, llvm_fn_ty, None);

    ctx.functions.insert(fn_sym, fn_val);
    ctx.fn_decls.insert(fn_sym, func);
    Ok(())
}

/// Declares zero-initialized LLVM global variables for top-level `let`/`const` bindings.
fn declare_global_vars(
    ctx: &mut CodegenCtx<'_, '_>,
    vs: &VariableStmt,
) -> Result<(), CodegenError> {
    for vd in &vs.declarations {
        match &vd.target {
            BindingTarget::Ident(ident) => {
                let sym_id = ctx.resolve_span_symbol(ident.span, "global variable")?;
                let ty_id = ctx.resolve_symbol_type(sym_id, vd.span)?;
                let basic_ty = ctx.types.lower_basic_type(ty_id, vd.span)?;
                let mangled = mangle::mangle_global(ident.as_str());
                let global = ctx.module.add_global(basic_ty, None, &mangled);
                global.set_initializer(&basic_ty.const_zero());
                global.set_constant(false);
                ctx.globals.insert(
                    sym_id,
                    GlobalSlot {
                        global,
                        ty: basic_ty,
                    },
                );
            }
            BindingTarget::Wildcard(_) => {}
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
