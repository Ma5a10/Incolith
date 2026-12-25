// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Pass 2: Type resolution, type-alias expansion, inheritance cycle checks,
//! compile-time integer constant evaluation, signature resolution, and
//! recursive value-type detection.

use std::collections::{HashMap, HashSet};

use incolith_ast::{
    AccessorKind, AnonymousStructMember, ArraySize, BinaryOp, BindingTarget, ClassDecl,
    ClassMember, ConstructorDecl, Decl, DeclKind, EnumDecl, EnumVariant, ExportKind, Expr,
    ExprKind, ExternBlockDecl, ExternFunctionDecl, ExternMember, ExternParameterList, FunctionDecl,
    GetterSetterDecl, InterfaceDecl, InterfaceMember, LiteralKind, MethodDecl, Parameter,
    ParameterList, PrefixUnaryOp, Program, RestParameter, ReturnType, SingleExternDecl,
    SourceElement, Span, StmtKind, StructDecl, StructMember, Type, TypeAliasDecl, TypeKind,
    TypeParameters, TypeReference, VarModifier, VariableStmt,
};
use incolith_diag::{DiagnosticBag, FileId};

use crate::collect::CollectedModule;
use crate::diagnostic;
use crate::model::{ModuleSema, Resolution, SemanticModel};
use crate::prelude::PreludeSymbols;
use crate::symbol::{ModuleId, ScopeId, ScopeKind, SymbolId, SymbolKind, SymbolTable, Visibility};
use crate::types::{
    AnonFieldTy, AnonMethodTy, FnParamTy, FunctionTy, PrimitiveTy, Ty, TyId, TypeInterner,
    TypePredicateTy,
};
use crate::{PointerWidth, SemaErrorCode, SemaOptions};

/// Context for resolving `Self` / `this` type annotations inside a nominal type declaration.
#[derive(Debug, Clone, Copy)]
pub(crate) struct OwnerTypeCtx {
    pub(crate) is_interface: bool,
    pub(crate) self_ty: TyId,
}

/// Metadata preserved from Pass 2 for Pass 3 constant-expression and type-annotation resolution.
#[derive(Debug, Default)]
pub(crate) struct ResolvedModule<'a> {
    pub(crate) const_exprs: HashMap<SymbolId, &'a Expr>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AliasState {
    Visiting,
    Resolved(TyId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VisitColor {
    Unvisited,
    Visiting,
    Visited,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ConstEvalError {
    NonConstant,
    DivByZero,
    Overflow,
    Cycle,
    LimitExceeded,
}

/// Executes Pass 2 over `program`, resolving types, signatures, inheritance, and value recursion.
pub(crate) fn resolve_module<'a>(
    model: &mut SemanticModel,
    diagnostics: &mut DiagnosticBag,
    module_id: ModuleId,
    file_id: FileId,
    program: &'a Program,
    collected: &CollectedModule,
    options: SemaOptions,
) -> ResolvedModule<'a> {
    let seeded_consts: HashMap<SymbolId, Result<i128, ConstEvalError>> = model
        .const_int_values()
        .iter()
        .map(|(&sym, &val)| (sym, Ok(val)))
        .collect();
    let Some((types, symbols, prelude, module)) = model.split_mut_with_module(module_id) else {
        return ResolvedModule::default();
    };

    let mut const_exprs: HashMap<SymbolId, &Expr> = HashMap::new();
    let mut type_alias_decls: HashMap<SymbolId, &TypeAliasDecl> = HashMap::new();

    for elem in &program.elements {
        match elem {
            SourceElement::Decl(d) => {
                collect_ast_lookup_decl(
                    d,
                    collected,
                    module,
                    &mut const_exprs,
                    &mut type_alias_decls,
                );
            }
            SourceElement::Export(exp) => {
                if let ExportKind::Decl(d) = &exp.kind {
                    collect_ast_lookup_decl(
                        d,
                        collected,
                        module,
                        &mut const_exprs,
                        &mut type_alias_decls,
                    );
                }
            }
            SourceElement::Stmt(stmt) => match &stmt.kind {
                StmtKind::Decl(d) => {
                    collect_ast_lookup_decl(
                        d,
                        collected,
                        module,
                        &mut const_exprs,
                        &mut type_alias_decls,
                    );
                }
                StmtKind::Variable(vs) if vs.modifier == VarModifier::Const => {
                    collect_ast_lookup_const_var(vs, module, &mut const_exprs);
                }
                _ => {}
            },
            SourceElement::Import(_) => {}
        }
    }

    let root_scope = module.root_scope;
    let mut resolver = Resolver {
        types,
        symbols,
        prelude,
        module,
        diagnostics,
        collected,
        options,
        file_id,
        root_scope,
        const_exprs: &const_exprs,
        const_eval_cache: seeded_consts,
        const_eval_stack: Vec::new(),
        type_alias_decls,
        type_alias_states: HashMap::new(),
        type_alias_stack: Vec::new(),
        reported_alias_cycles: HashSet::new(),
        pending_bound_checks: Vec::new(),
        check_bounds_immediately: false,
        recursion_depth: 0,
    };

    resolver.run(program);

    // Pre-evaluate exported/top-level constant integers for cross-module array sizes and enums.
    let mut const_syms: Vec<SymbolId> = const_exprs.keys().copied().collect();
    const_syms.sort();
    for sym_id in const_syms {
        if !resolver.const_eval_cache.contains_key(&sym_id) {
            if let Some(&init_expr) = const_exprs.get(&sym_id) {
                let res = resolver.eval_const_int(init_expr);
                resolver.const_eval_cache.insert(sym_id, res);
            }
        }
    }
    let newly_resolved_consts: Vec<(SymbolId, i128)> = resolver
        .const_eval_cache
        .iter()
        .filter_map(|(&sym_id, res)| res.ok().map(|v| (sym_id, v)))
        .collect();
    for (sym_id, val) in newly_resolved_consts {
        model.record_const_int(sym_id, val);
    }

    ResolvedModule { const_exprs }
}

/// Resolves an AST `Type` node in Pass 3 using Pass 2's resolution and constant evaluation rules.
#[allow(clippy::too_many_arguments)]
pub(crate) fn resolve_type_in_scope(
    types: &mut TypeInterner,
    symbols: &mut SymbolTable,
    prelude: &PreludeSymbols,
    module: &mut ModuleSema,
    diagnostics: &mut DiagnosticBag,
    const_exprs: &HashMap<SymbolId, &Expr>,
    global_const_int_values: &HashMap<SymbolId, i128>,
    options: SemaOptions,
    file_id: FileId,
    root_scope: ScopeId,
    ast_ty: &Type,
    scope: ScopeId,
    owner_ctx: Option<OwnerTypeCtx>,
) -> TyId {
    let dummy_collected = CollectedModule::default();
    let seeded_consts = global_const_int_values
        .iter()
        .map(|(&sym, &val)| (sym, Ok(val)))
        .collect();
    let mut resolver = Resolver {
        types,
        symbols,
        prelude,
        module,
        diagnostics,
        collected: &dummy_collected,
        options,
        file_id,
        root_scope,
        const_exprs,
        const_eval_cache: seeded_consts,
        const_eval_stack: Vec::new(),
        type_alias_decls: HashMap::new(),
        type_alias_states: HashMap::new(),
        type_alias_stack: Vec::new(),
        reported_alias_cycles: HashSet::new(),
        pending_bound_checks: Vec::new(),
        check_bounds_immediately: true,
        recursion_depth: 0,
    };
    let ty_id = resolver.resolve_type(ast_ty, scope, owner_ctx);
    check_object_safe_type(
        resolver.types,
        resolver.symbols,
        resolver.diagnostics,
        file_id,
        ty_id,
        ast_ty.span,
    );
    ty_id
}

/// Checks whether a resolved dynamic type contains a non-object-safe interface and emits `E2010`.
pub(crate) fn check_object_safe_type(
    types: &TypeInterner,
    symbols: &SymbolTable,
    diagnostics: &mut DiagnosticBag,
    file_id: FileId,
    ty_id: TyId,
    span: Span,
) {
    if let Some((_, reason)) = crate::subtype::find_non_object_safe_interface(types, symbols, ty_id)
    {
        diagnostics.push(
            diagnostic::interface_conformance_error(file_id, span, reason).with_hint(
                "Interfaces referencing `Self` or declaring generic methods can only be used in generic constraints (`<T extends ...>`) or `implements` clauses.",
            ),
        );
    }
}

/// Resolves generic type arguments in Pass 3 against `type_params`, filling defaults.
#[allow(clippy::too_many_arguments)]
pub(crate) fn resolve_type_args_in_scope(
    types: &mut TypeInterner,
    symbols: &mut SymbolTable,
    prelude: &PreludeSymbols,
    module: &mut ModuleSema,
    diagnostics: &mut DiagnosticBag,
    const_exprs: &HashMap<SymbolId, &Expr>,
    global_const_int_values: &HashMap<SymbolId, i128>,
    options: SemaOptions,
    file_id: FileId,
    root_scope: ScopeId,
    target_name: &str,
    type_params: &[SymbolId],
    ast_args: Option<&[Type]>,
    err_span: Span,
    scope: ScopeId,
    owner_ctx: Option<OwnerTypeCtx>,
) -> Vec<TyId> {
    let dummy_collected = CollectedModule::default();
    let seeded_consts = global_const_int_values
        .iter()
        .map(|(&sym, &val)| (sym, Ok(val)))
        .collect();
    let mut resolver = Resolver {
        types,
        symbols,
        prelude,
        module,
        diagnostics,
        collected: &dummy_collected,
        options,
        file_id,
        root_scope,
        const_exprs,
        const_eval_cache: seeded_consts,
        const_eval_stack: Vec::new(),
        type_alias_decls: HashMap::new(),
        type_alias_states: HashMap::new(),
        type_alias_stack: Vec::new(),
        reported_alias_cycles: HashSet::new(),
        pending_bound_checks: Vec::new(),
        check_bounds_immediately: true,
        recursion_depth: 0,
    };
    let resolved = resolver.resolve_type_args(
        target_name,
        type_params,
        ast_args,
        err_span,
        scope,
        owner_ctx,
    );
    for (idx, &arg_ty) in resolved.iter().enumerate() {
        let arg_span = ast_args
            .and_then(|args| args.get(idx))
            .map_or(err_span, |t| t.span);
        check_object_safe_type(
            resolver.types,
            resolver.symbols,
            resolver.diagnostics,
            file_id,
            arg_ty,
            arg_span,
        );
    }
    resolved
}

/// Indexes `type` aliases and top-level `const` initializers from a declaration for Pass 2 lookup.
fn collect_ast_lookup_decl<'a>(
    decl: &'a Decl,
    collected: &CollectedModule,
    module: &ModuleSema,
    const_exprs: &mut HashMap<SymbolId, &'a Expr>,
    type_alias_decls: &mut HashMap<SymbolId, &'a TypeAliasDecl>,
) {
    match &decl.kind {
        DeclKind::TypeAlias(ta) => {
            if let Some(&sym_id) = collected.decl_symbols.get(&decl.id) {
                type_alias_decls.insert(sym_id, ta.as_ref());
            }
        }
        DeclKind::Variable(var_stmt) if var_stmt.modifier == VarModifier::Const => {
            collect_ast_lookup_const_var(var_stmt, module, const_exprs);
        }
        _ => {}
    }
}

/// Indexes top-level `const` initializers from a variable statement for compile-time lookup.
fn collect_ast_lookup_const_var<'a>(
    var_stmt: &'a VariableStmt,
    module: &ModuleSema,
    const_exprs: &mut HashMap<SymbolId, &'a Expr>,
) {
    for vd in &var_stmt.declarations {
        if let (BindingTarget::Ident(ident), Some(init)) = (&vd.target, &vd.init) {
            if let Some(sym_id) = module.span_symbol(ident.span) {
                const_exprs.insert(sym_id, init);
            }
        }
    }
}

struct Resolver<'a, 'b> {
    types: &'a mut TypeInterner,
    symbols: &'a mut SymbolTable,
    prelude: &'a PreludeSymbols,
    module: &'a mut ModuleSema,
    diagnostics: &'a mut DiagnosticBag,
    collected: &'a CollectedModule,
    options: SemaOptions,
    file_id: FileId,
    root_scope: ScopeId,
    const_exprs: &'a HashMap<SymbolId, &'b Expr>,
    const_eval_cache: HashMap<SymbolId, Result<i128, ConstEvalError>>,
    const_eval_stack: Vec<SymbolId>,
    type_alias_decls: HashMap<SymbolId, &'b TypeAliasDecl>,
    type_alias_states: HashMap<SymbolId, AliasState>,
    type_alias_stack: Vec<SymbolId>,
    reported_alias_cycles: HashSet<SymbolId>,
    pending_bound_checks: Vec<(String, Vec<SymbolId>, Vec<TyId>, Span)>,
    check_bounds_immediately: bool,
    recursion_depth: usize,
}

impl<'a, 'b> Resolver<'a, 'b> {
    /// Increments the recursion guard counter, emitting `E5004` if `max_recursion_depth` is reached.
    #[inline]
    fn enter_recursion(&mut self, span: Span, context: &str) -> bool {
        if self.recursion_depth >= self.options.max_recursion_depth {
            self.diagnostics.push(diagnostic::limit_exceeded(
                self.file_id,
                span,
                format!(
                    "Maximum recursion depth ({}) exceeded while {}",
                    self.options.max_recursion_depth, context
                ),
            ));
            return false;
        }
        self.recursion_depth += 1;
        true
    }

    /// Decrements the recursion guard counter paired with a successful [`Self::enter_recursion`].
    #[inline]
    fn leave_recursion(&mut self) {
        self.recursion_depth = self.recursion_depth.saturating_sub(1);
    }

    /// Runs all Pass 2 resolution and validation stages sequentially over `program`.
    fn run(&mut self, program: &Program) {
        // Stage 2.1: Initialize self types on all collected nominal types and type parameters.
        self.init_nominal_self_types();

        // Stage 2.2: Resolve type-parameter constraints/defaults and all `type` aliases first
        // so forward references and cyclic aliases are handled cleanly.
        self.resolve_all_decl_type_params(program);
        let alias_ids: Vec<SymbolId> = self
            .collected
            .ordered_decls
            .iter()
            .copied()
            .filter(|id| self.type_alias_decls.contains_key(id))
            .collect();
        for alias_id in alias_ids {
            let span = self.symbols.get(alias_id).span;
            self.resolve_type_alias(alias_id, span);
        }
        self.check_cyclic_type_param_constraints();

        // Stage 2.3: Resolve class/struct/interface inheritance & implements, then check cycles.
        self.resolve_inheritance_clauses(program);
        self.check_class_inheritance_cycles();
        self.check_interface_inheritance_cycles();

        // Stage 2.4: Resolve all members, function signatures, enum variants, externs, and exports.
        self.resolve_all_declarations(program);

        // Stage 2.5: Detect infinite-size recursive value types (`struct` and `enum`).
        self.check_recursive_value_types();

        // Stage 2.6: Enforce Rust-style interface object safety on dynamic type positions.
        self.check_dynamic_interface_object_safety(program);

        // Stage 2.7: Validate generic type argument bounds and default type parameter bounds.
        self.check_generic_constraints();
    }

    // -------------------------------------------------------------------------
    // Stage 2.1: Self-Type Initialization
    // -------------------------------------------------------------------------

    /// Initializes generic self-types (`Ty::Named`) and type-parameter types on collected declarations.
    fn init_nominal_self_types(&mut self) {
        for &sym_id in &self.collected.ordered_decls {
            let type_params = match &self.symbols.get(sym_id).kind {
                SymbolKind::Struct { type_params, .. }
                | SymbolKind::Class { type_params, .. }
                | SymbolKind::Interface { type_params, .. }
                | SymbolKind::Enum { type_params, .. } => type_params.clone(),
                SymbolKind::TypeAlias { type_params, .. }
                | SymbolKind::Function { type_params, .. } => {
                    self.init_type_param_tys(&type_params.clone());
                    continue;
                }
                _ => continue,
            };

            let tp_tys = self.init_type_param_tys(&type_params);
            let self_ty = self.types.intern_named(sym_id, tp_tys);
            self.symbols.get_mut(sym_id).ty = Some(self_ty);
        }

        for &member_id in self.collected.member_symbols.values() {
            if let SymbolKind::Method { type_params, .. } = &self.symbols.get(member_id).kind {
                let tps = type_params.clone();
                self.init_type_param_tys(&tps);
            }
        }
    }

    /// Interns and assigns `Ty::TypeParam` types for each symbol in `type_params`.
    fn init_type_param_tys(&mut self, type_params: &[SymbolId]) -> Vec<TyId> {
        let mut out = Vec::with_capacity(type_params.len());
        for (idx, &tp_id) in type_params.iter().enumerate() {
            let tp_ty = self.types.intern_type_param(tp_id, idx as u32);
            self.symbols.get_mut(tp_id).ty = Some(tp_ty);
            out.push(tp_ty);
        }
        out
    }

    // -------------------------------------------------------------------------
    // Stage 2.2: Type Parameter Bounds/Defaults & Type Aliases
    // -------------------------------------------------------------------------

    /// Resolves generic type-parameter constraints and defaults across all declarations in `program`.
    fn resolve_all_decl_type_params(&mut self, program: &Program) {
        for elem in &program.elements {
            match elem {
                SourceElement::Decl(d) => self.resolve_decl_type_params(d),
                SourceElement::Export(exp) => {
                    if let ExportKind::Decl(d) = &exp.kind {
                        self.resolve_decl_type_params(d);
                    }
                }
                SourceElement::Stmt(stmt) => {
                    if let StmtKind::Decl(d) = &stmt.kind {
                        self.resolve_decl_type_params(d);
                    }
                }
                SourceElement::Import(_) => {}
            }
        }
    }

    /// Resolves type-parameter constraints and defaults for a single declaration and its methods.
    fn resolve_decl_type_params(&mut self, decl: &Decl) {
        match &decl.kind {
            DeclKind::Function(f) => {
                if let Some(&sym_id) = self.collected.decl_symbols.get(&decl.id) {
                    self.resolve_owner_type_params(sym_id, f.type_parameters.as_ref(), None);
                }
            }
            DeclKind::Struct(s) => {
                if let Some(&sym_id) = self.collected.decl_symbols.get(&decl.id) {
                    let ctx = self.owner_ctx_for(sym_id);
                    self.resolve_owner_type_params(sym_id, s.type_parameters.as_ref(), ctx);
                    for m in &s.members {
                        if let StructMember::Method(method) = m {
                            if let Some(&m_id) = self.collected.member_symbols.get(&method.span) {
                                self.resolve_owner_type_params(
                                    m_id,
                                    method.type_parameters.as_ref(),
                                    ctx,
                                );
                            }
                        }
                    }
                }
            }
            DeclKind::Class(c) => {
                if let Some(&sym_id) = self.collected.decl_symbols.get(&decl.id) {
                    let ctx = self.owner_ctx_for(sym_id);
                    self.resolve_owner_type_params(sym_id, c.type_parameters.as_ref(), ctx);
                    for m in &c.members {
                        if let ClassMember::Method(method) = m {
                            if let Some(&m_id) = self.collected.member_symbols.get(&method.span) {
                                self.resolve_owner_type_params(
                                    m_id,
                                    method.type_parameters.as_ref(),
                                    ctx,
                                );
                            }
                        }
                    }
                }
            }
            DeclKind::Interface(i) => {
                if let Some(&sym_id) = self.collected.decl_symbols.get(&decl.id) {
                    let ctx = self.owner_ctx_for(sym_id);
                    self.resolve_owner_type_params(sym_id, i.type_parameters.as_ref(), ctx);
                    for m in &i.members {
                        if let InterfaceMember::Method(method) = m {
                            if let Some(&m_id) = self.collected.member_symbols.get(&method.span) {
                                self.resolve_owner_type_params(
                                    m_id,
                                    method.type_parameters.as_ref(),
                                    ctx,
                                );
                            }
                        }
                    }
                }
            }
            DeclKind::Enum(e) => {
                if let Some(&sym_id) = self.collected.decl_symbols.get(&decl.id) {
                    let ctx = self.owner_ctx_for(sym_id);
                    self.resolve_owner_type_params(sym_id, e.type_parameters.as_ref(), ctx);
                }
            }
            DeclKind::ExternBlock(eb) => {
                for m in &eb.members {
                    if let ExternMember::Function(ef) = m {
                        if let Some(&sym_id) = self.collected.member_symbols.get(&ef.span) {
                            self.resolve_owner_type_params(
                                sym_id,
                                ef.type_parameters.as_ref(),
                                None,
                            );
                        }
                    }
                }
            }
            DeclKind::SingleExtern(se) => {
                if let Some(&sym_id) = self.collected.decl_symbols.get(&decl.id) {
                    self.resolve_owner_type_params(sym_id, se.type_parameters.as_ref(), None);
                }
            }
            DeclKind::TypeAlias(_)
            | DeclKind::Variable(_)
            | DeclKind::Using(_)
            | DeclKind::Error => {}
        }
    }

    /// Validates ordering and resolves bounds and defaults for `owner_id`'s type parameters.
    fn resolve_owner_type_params(
        &mut self,
        owner_id: SymbolId,
        tp_list_opt: Option<&TypeParameters>,
        owner_ctx: Option<OwnerTypeCtx>,
    ) {
        let Some(tp_list) = tp_list_opt else {
            return;
        };
        let tp_scope = self
            .collected
            .type_param_scopes
            .get(&owner_id)
            .copied()
            .unwrap_or(self.root_scope);

        let mut seen_default = false;
        for tp in &tp_list.params {
            if tp.default.is_some() {
                seen_default = true;
            } else if seen_default {
                self.diagnostics.push(diagnostic::generic_argument_error(
                    self.file_id,
                    tp.span,
                    format!(
                        "Required type parameter `{}` cannot follow a type parameter with a default",
                        tp.name.as_str()
                    ),
                ));
            }

            let Some(tp_sym_id) = self.symbols.lookup_local(tp_scope, tp.name.as_str()) else {
                continue;
            };

            let constraint_ty = tp
                .constraint
                .as_ref()
                .map(|c| self.resolve_type(c, tp_scope, owner_ctx));
            let default_ty = tp
                .default
                .as_ref()
                .map(|d| self.resolve_type(d, tp_scope, owner_ctx));

            if let SymbolKind::TypeParam {
                constraint,
                default,
                ..
            } = &mut self.symbols.get_mut(tp_sym_id).kind
            {
                *constraint = constraint_ty;
                *default = default_ty;
            }
        }
    }

    /// Resolves and caches a `type` alias body while detecting direct or indirect alias cycles.
    fn resolve_type_alias(&mut self, alias_id: SymbolId, use_span: Span) -> TyId {
        if !self.enter_recursion(use_span, "resolving type alias") {
            return self.types.error();
        }
        let ty = self.resolve_type_alias_inner(alias_id, use_span);
        self.leave_recursion();
        ty
    }

    /// Inner implementation of [`Self::resolve_type_alias`] guarded by the recursion counter.
    fn resolve_type_alias_inner(&mut self, alias_id: SymbolId, use_span: Span) -> TyId {
        if let Some(state) = self.type_alias_states.get(&alias_id).copied() {
            match state {
                AliasState::Resolved(ty) => return ty,
                AliasState::Visiting => {
                    if !self.reported_alias_cycles.contains(&alias_id) {
                        let start = self
                            .type_alias_stack
                            .iter()
                            .position(|&id| id == alias_id)
                            .unwrap_or(0);
                        let mut names: Vec<String> = self.type_alias_stack[start..]
                            .iter()
                            .map(|&id| self.symbols.get(id).name.clone())
                            .collect();
                        names.push(self.symbols.get(alias_id).name.clone());
                        for &id in &self.type_alias_stack[start..] {
                            self.reported_alias_cycles.insert(id);
                        }
                        let report_span = if self.symbols.get(alias_id).span.is_dummy() {
                            use_span
                        } else {
                            self.symbols.get(alias_id).span
                        };
                        self.diagnostics.push(diagnostic::cyclic_type_alias(
                            self.file_id,
                            report_span,
                            &names.join(" -> "),
                        ));
                    }
                    return self.types.error();
                }
            }
        }

        let Some(&ta) = self.type_alias_decls.get(&alias_id) else {
            return self
                .symbols
                .get(alias_id)
                .ty
                .unwrap_or_else(|| self.types.error());
        };

        self.type_alias_states
            .insert(alias_id, AliasState::Visiting);
        self.type_alias_stack.push(alias_id);

        self.resolve_owner_type_params(alias_id, ta.type_parameters.as_ref(), None);
        let tp_scope = self
            .collected
            .type_param_scopes
            .get(&alias_id)
            .copied()
            .unwrap_or(self.root_scope);
        let resolved_target = self.resolve_type(&ta.ty, tp_scope, None);

        self.type_alias_stack.pop();
        self.type_alias_states
            .insert(alias_id, AliasState::Resolved(resolved_target));

        self.symbols.get_mut(alias_id).ty = Some(resolved_target);
        if let SymbolKind::TypeAlias { target, .. } = &mut self.symbols.get_mut(alias_id).kind {
            *target = Some(resolved_target);
        }

        resolved_target
    }

    // -------------------------------------------------------------------------
    // Stage 2.3: Inheritance & Cycle Detection
    // -------------------------------------------------------------------------

    /// Resolves `extends` and `implements` clauses for all type declarations in `program`.
    fn resolve_inheritance_clauses(&mut self, program: &Program) {
        for elem in &program.elements {
            match elem {
                SourceElement::Decl(d) => self.resolve_decl_inheritance(d),
                SourceElement::Export(exp) => {
                    if let ExportKind::Decl(d) = &exp.kind {
                        self.resolve_decl_inheritance(d);
                    }
                }
                SourceElement::Stmt(stmt) => {
                    if let StmtKind::Decl(d) = &stmt.kind {
                        self.resolve_decl_inheritance(d);
                    }
                }
                SourceElement::Import(_) => {}
            }
        }
    }

    /// Dispatches inheritance and interface-conformance clause resolution for a single declaration.
    fn resolve_decl_inheritance(&mut self, decl: &Decl) {
        match &decl.kind {
            DeclKind::Class(c) => {
                if let Some(&class_id) = self.collected.decl_symbols.get(&decl.id) {
                    self.resolve_class_inheritance(class_id, c);
                }
            }
            DeclKind::Struct(s) => {
                if let Some(&struct_id) = self.collected.decl_symbols.get(&decl.id) {
                    self.resolve_struct_implements(struct_id, s);
                }
            }
            DeclKind::Interface(i) => {
                if let Some(&iface_id) = self.collected.decl_symbols.get(&decl.id) {
                    self.resolve_interface_inheritance(iface_id, i);
                }
            }
            _ => {}
        }
    }

    /// Resolves a `class` declaration's base class (defaulting to `Object`) and `implements` list.
    fn resolve_class_inheritance(&mut self, class_id: SymbolId, cls: &ClassDecl) {
        let tp_scope = self
            .collected
            .type_param_scopes
            .get(&class_id)
            .copied()
            .unwrap_or(self.root_scope);
        let owner_ctx = self.owner_ctx_for(class_id);

        let base_ty = if let Some(ext_ref) = &cls.extends {
            let ty = self.resolve_type_reference(ext_ref, tp_scope, owner_ctx);
            if self.types.is_error(ty) {
                self.prelude.object_ty
            } else {
                let is_class = matches!(
                    self.types.get(ty),
                    Ty::Named { symbol, .. }
                        if matches!(self.symbols.get(*symbol).kind, SymbolKind::Class { .. })
                );
                if is_class {
                    ty
                } else {
                    let found = self.types.format_ty(ty, self.symbols);
                    self.diagnostics.push(diagnostic::invalid_declaration(
                        self.file_id,
                        ext_ref.span,
                        format!(
                            "Class `{}` can only extend a `class`, found `{}`",
                            self.symbols.get(class_id).name,
                            found
                        ),
                    ));
                    self.prelude.object_ty
                }
            }
        } else {
            self.prelude.object_ty
        };

        let mut impl_tys = Vec::with_capacity(cls.implements.len());
        for imp_ref in &cls.implements {
            let ty = self.resolve_type_reference(imp_ref, tp_scope, owner_ctx);
            if !self.types.is_error(ty) {
                let is_iface = matches!(
                    self.types.get(ty),
                    Ty::Named { symbol, .. }
                        if matches!(self.symbols.get(*symbol).kind, SymbolKind::Interface { .. })
                );
                if is_iface {
                    impl_tys.push(ty);
                } else {
                    let found = self.types.format_ty(ty, self.symbols);
                    self.diagnostics.push(diagnostic::invalid_declaration(
                        self.file_id,
                        imp_ref.span,
                        format!(
                            "`implements` target must be an `interface`, found `{}`",
                            found
                        ),
                    ));
                }
            }
        }

        if let SymbolKind::Class {
            base_class,
            implements,
            ..
        } = &mut self.symbols.get_mut(class_id).kind
        {
            *base_class = Some(base_ty);
            *implements = impl_tys;
        }
    }

    /// Resolves the `implements` interface list for a `struct` declaration.
    fn resolve_struct_implements(&mut self, struct_id: SymbolId, st: &StructDecl) {
        let tp_scope = self
            .collected
            .type_param_scopes
            .get(&struct_id)
            .copied()
            .unwrap_or(self.root_scope);
        let owner_ctx = self.owner_ctx_for(struct_id);

        let mut impl_tys = Vec::with_capacity(st.implements.len());
        for imp_ref in &st.implements {
            let ty = self.resolve_type_reference(imp_ref, tp_scope, owner_ctx);
            if !self.types.is_error(ty) {
                let is_iface = matches!(
                    self.types.get(ty),
                    Ty::Named { symbol, .. }
                        if matches!(self.symbols.get(*symbol).kind, SymbolKind::Interface { .. })
                );
                if is_iface {
                    impl_tys.push(ty);
                } else {
                    let found = self.types.format_ty(ty, self.symbols);
                    self.diagnostics.push(diagnostic::invalid_declaration(
                        self.file_id,
                        imp_ref.span,
                        format!(
                            "`implements` target must be an `interface`, found `{}`",
                            found
                        ),
                    ));
                }
            }
        }

        if let SymbolKind::Struct { implements, .. } = &mut self.symbols.get_mut(struct_id).kind {
            *implements = impl_tys;
        }
    }

    /// Resolves the `extends` super-interface list for an `interface` declaration.
    fn resolve_interface_inheritance(&mut self, iface_id: SymbolId, iface: &InterfaceDecl) {
        let tp_scope = self
            .collected
            .type_param_scopes
            .get(&iface_id)
            .copied()
            .unwrap_or(self.root_scope);
        let owner_ctx = self.owner_ctx_for(iface_id);

        let mut ext_tys = Vec::with_capacity(iface.extends.len());
        for ext_ref in &iface.extends {
            let ty = self.resolve_type_reference(ext_ref, tp_scope, owner_ctx);
            if !self.types.is_error(ty) {
                let is_iface = matches!(
                    self.types.get(ty),
                    Ty::Named { symbol, .. }
                        if matches!(self.symbols.get(*symbol).kind, SymbolKind::Interface { .. })
                );
                if is_iface {
                    ext_tys.push(ty);
                } else {
                    let found = self.types.format_ty(ty, self.symbols);
                    self.diagnostics.push(diagnostic::invalid_declaration(
                        self.file_id,
                        ext_ref.span,
                        format!(
                            "Interface can only extend another `interface`, found `{}`",
                            found
                        ),
                    ));
                }
            }
        }

        if let SymbolKind::Interface { extends, .. } = &mut self.symbols.get_mut(iface_id).kind {
            *extends = ext_tys;
        }
    }

    /// Detects and breaks cycles in the `class` single-inheritance graph.
    fn check_class_inheritance_cycles(&mut self) {
        let class_ids: Vec<SymbolId> = self
            .collected
            .ordered_decls
            .iter()
            .copied()
            .filter(|&id| matches!(self.symbols.get(id).kind, SymbolKind::Class { .. }))
            .collect();

        let mut colors: HashMap<SymbolId, VisitColor> = HashMap::new();
        for start_id in class_ids {
            if colors
                .get(&start_id)
                .copied()
                .unwrap_or(VisitColor::Unvisited)
                != VisitColor::Unvisited
            {
                continue;
            }
            let mut path = Vec::new();
            let mut cursor = Some(start_id);
            while let Some(curr_id) = cursor {
                let color = colors
                    .get(&curr_id)
                    .copied()
                    .unwrap_or(VisitColor::Unvisited);
                match color {
                    VisitColor::Visited => break,
                    VisitColor::Visiting => {
                        let cycle_start = path.iter().position(|&id| id == curr_id).unwrap_or(0);
                        let mut names: Vec<String> = path[cycle_start..]
                            .iter()
                            .map(|&id| self.symbols.get(id).name.clone())
                            .collect();
                        names.push(self.symbols.get(curr_id).name.clone());
                        let culprit = *path.last().unwrap_or(&curr_id);
                        let span = self.symbols.get(culprit).span;
                        self.diagnostics.push(diagnostic::cyclic_inheritance(
                            self.file_id,
                            span,
                            &names.join(" -> "),
                        ));
                        // Break the cycle so later passes never loop.
                        if let SymbolKind::Class { base_class, .. } =
                            &mut self.symbols.get_mut(culprit).kind
                        {
                            *base_class = Some(self.prelude.object_ty);
                        }
                        break;
                    }
                    VisitColor::Unvisited => {
                        colors.insert(curr_id, VisitColor::Visiting);
                        path.push(curr_id);
                        let next = match &self.symbols.get(curr_id).kind {
                            SymbolKind::Class {
                                base_class: Some(base_ty),
                                ..
                            } => match self.types.get(*base_ty) {
                                Ty::Named { symbol, .. }
                                    if *symbol != self.prelude.object
                                        && !self.symbols.get(*symbol).is_builtin =>
                                {
                                    Some(*symbol)
                                }
                                _ => None,
                            },
                            _ => None,
                        };
                        cursor = next;
                    }
                }
            }
            for id in path {
                colors.insert(id, VisitColor::Visited);
            }
        }
    }

    /// Detects cycles across `interface` `extends` edges using 3-color DFS.
    fn check_interface_inheritance_cycles(&mut self) {
        let iface_ids: Vec<SymbolId> = self
            .collected
            .ordered_decls
            .iter()
            .copied()
            .filter(|&id| matches!(self.symbols.get(id).kind, SymbolKind::Interface { .. }))
            .collect();

        let mut colors: HashMap<SymbolId, VisitColor> = HashMap::new();
        for start_id in iface_ids {
            if colors
                .get(&start_id)
                .copied()
                .unwrap_or(VisitColor::Unvisited)
                != VisitColor::Unvisited
            {
                continue;
            }
            let mut path = Vec::new();
            self.dfs_interface_cycle(start_id, &mut colors, &mut path);
        }
    }

    /// Walks `interface` inheritance edges recursively, reporting and pruning cyclic edges.
    fn dfs_interface_cycle(
        &mut self,
        curr_id: SymbolId,
        colors: &mut HashMap<SymbolId, VisitColor>,
        path: &mut Vec<SymbolId>,
    ) {
        let span = self.symbols.get(curr_id).span;
        if !self.enter_recursion(span, "checking interface inheritance hierarchy") {
            colors.insert(curr_id, VisitColor::Visited);
            return;
        }
        self.dfs_interface_cycle_inner(curr_id, colors, path);
        self.leave_recursion();
    }

    /// Inner implementation of [`Self::dfs_interface_cycle`] guarded by the recursion counter.
    fn dfs_interface_cycle_inner(
        &mut self,
        curr_id: SymbolId,
        colors: &mut HashMap<SymbolId, VisitColor>,
        path: &mut Vec<SymbolId>,
    ) {
        colors.insert(curr_id, VisitColor::Visiting);
        path.push(curr_id);

        let parents: Vec<TyId> = match &self.symbols.get(curr_id).kind {
            SymbolKind::Interface { extends, .. } => extends.clone(),
            _ => Vec::new(),
        };

        let mut safe_extends = Vec::with_capacity(parents.len());
        let mut modified = false;

        for parent_ty in parents {
            let parent_sym = match self.types.get(parent_ty) {
                Ty::Named { symbol, .. } => *symbol,
                _ => {
                    safe_extends.push(parent_ty);
                    continue;
                }
            };

            let color = colors
                .get(&parent_sym)
                .copied()
                .unwrap_or(VisitColor::Unvisited);
            match color {
                VisitColor::Visited => safe_extends.push(parent_ty),
                VisitColor::Visiting => {
                    let cycle_start = path.iter().position(|&id| id == parent_sym).unwrap_or(0);
                    let mut names: Vec<String> = path[cycle_start..]
                        .iter()
                        .map(|&id| self.symbols.get(id).name.clone())
                        .collect();
                    names.push(self.symbols.get(parent_sym).name.clone());
                    let span = self.symbols.get(curr_id).span;
                    self.diagnostics.push(diagnostic::cyclic_inheritance(
                        self.file_id,
                        span,
                        &names.join(" -> "),
                    ));
                    modified = true;
                }
                VisitColor::Unvisited => {
                    self.dfs_interface_cycle(parent_sym, colors, path);
                    safe_extends.push(parent_ty);
                }
            }
        }

        if modified {
            if let SymbolKind::Interface { extends, .. } = &mut self.symbols.get_mut(curr_id).kind {
                *extends = safe_extends;
            }
        }

        path.pop();
        colors.insert(curr_id, VisitColor::Visited);
    }

    // -------------------------------------------------------------------------
    // Stage 2.4: Signatures, Members, Enums, Variables & Exports
    // -------------------------------------------------------------------------

    /// Resolves member types, function signatures, enums, and top-level variable annotations.
    fn resolve_all_declarations(&mut self, program: &Program) {
        for elem in &program.elements {
            match elem {
                SourceElement::Decl(d) => self.resolve_decl(d),
                SourceElement::Export(exp) => match &exp.kind {
                    ExportKind::Decl(d) => self.resolve_decl(d),
                    ExportKind::Named { .. } | ExportKind::Default(_) => {
                        // Named export lists, re-exports, and `export default` are finalized by `module.rs` / Pass 3.
                    }
                },
                SourceElement::Stmt(stmt) => {
                    if let StmtKind::Decl(d) = &stmt.kind {
                        self.resolve_decl(d);
                    } else if let StmtKind::Variable(vs) = &stmt.kind {
                        self.resolve_top_level_var_stmt(vs);
                    } else if let StmtKind::Using(us) = &stmt.kind {
                        self.resolve_top_level_using(us);
                    }
                }
                SourceElement::Import(_) => {}
            }
        }
    }

    /// Resolves types and signatures for a single declaration node.
    fn resolve_decl(&mut self, decl: &Decl) {
        match &decl.kind {
            DeclKind::Function(func) => {
                if let Some(&fn_id) = self.collected.decl_symbols.get(&decl.id) {
                    self.resolve_function_decl(fn_id, func);
                }
            }
            DeclKind::Struct(st) => {
                if let Some(&st_id) = self.collected.decl_symbols.get(&decl.id) {
                    self.resolve_struct_members(st_id, st);
                }
            }
            DeclKind::Class(cls) => {
                if let Some(&cls_id) = self.collected.decl_symbols.get(&decl.id) {
                    self.resolve_class_members(cls_id, cls);
                }
            }
            DeclKind::Interface(iface) => {
                if let Some(&iface_id) = self.collected.decl_symbols.get(&decl.id) {
                    self.resolve_interface_members(iface_id, iface);
                }
            }
            DeclKind::Enum(en) => {
                if let Some(&enum_id) = self.collected.decl_symbols.get(&decl.id) {
                    self.resolve_enum_decl(enum_id, en);
                }
            }
            DeclKind::TypeAlias(_) => {}
            DeclKind::Variable(vs) => self.resolve_top_level_var_stmt(vs),
            DeclKind::Using(us) => self.resolve_top_level_using(us),
            DeclKind::ExternBlock(eb) => self.resolve_extern_block(eb),
            DeclKind::SingleExtern(se) => {
                if let Some(&fn_id) = self.collected.decl_symbols.get(&decl.id) {
                    self.resolve_single_extern_decl(fn_id, se);
                }
            }
            DeclKind::Error => {}
        }
    }

    /// Resolves parameter and return types for a top-level function declaration.
    fn resolve_function_decl(&mut self, fn_id: SymbolId, func: &FunctionDecl) {
        let tp_scope = self
            .collected
            .type_param_scopes
            .get(&fn_id)
            .copied()
            .unwrap_or(self.root_scope);
        let param_syms = match &self.symbols.get(fn_id).kind {
            SymbolKind::Function { params, .. } => params.clone(),
            _ => Vec::new(),
        };
        let fn_params = self.resolve_parameter_list(&func.params, &param_syms, tp_scope, None);
        let (ret_ty, pred) = self.resolve_return_type(
            func.return_type.as_ref(),
            &func.params,
            tp_scope,
            None,
            true,
            func.is_async,
        );
        let type_param_count = func
            .type_parameters
            .as_ref()
            .map_or(0, |tp| tp.params.len());

        let sig = self.types.intern_function(FunctionTy {
            type_param_count,
            params: fn_params,
            is_variadic: false,
            ret: ret_ty,
            type_predicate: pred,
        });
        self.symbols.get_mut(fn_id).ty = Some(sig);
    }

    /// Resolves types and signatures for all fields, constructor, and methods of a `struct`.
    fn resolve_struct_members(&mut self, struct_id: SymbolId, st: &StructDecl) {
        let owner_ctx = self.owner_ctx_for(struct_id);
        let owner_tp_scope = self
            .collected
            .type_param_scopes
            .get(&struct_id)
            .copied()
            .unwrap_or(self.root_scope);

        for member in &st.members {
            match member {
                StructMember::Field(field) => {
                    let Some(&field_id) = self.collected.member_symbols.get(&field.span) else {
                        continue;
                    };
                    self.resolve_field_type(
                        field_id,
                        field.ty.as_ref(),
                        field.init.is_some(),
                        field.name.as_str(),
                        field.span,
                        owner_tp_scope,
                        owner_ctx,
                    );
                }
                StructMember::Constructor(ctor) => {
                    let Some(&ctor_id) = self.collected.member_symbols.get(&ctor.span) else {
                        continue;
                    };
                    self.resolve_constructor_decl(ctor_id, ctor, owner_tp_scope, owner_ctx);
                }
                StructMember::Method(method) => {
                    let Some(&m_id) = self.collected.member_symbols.get(&method.span) else {
                        continue;
                    };
                    self.resolve_struct_method_decl(m_id, method, owner_tp_scope, owner_ctx);
                }
            }
        }
    }

    /// Resolves types and signatures for all fields, constructor, methods, and accessors of a `class`.
    fn resolve_class_members(&mut self, class_id: SymbolId, cls: &ClassDecl) {
        let owner_ctx = self.owner_ctx_for(class_id);
        let owner_tp_scope = self
            .collected
            .type_param_scopes
            .get(&class_id)
            .copied()
            .unwrap_or(self.root_scope);

        let mut accessor_slots: Vec<SymbolId> = Vec::new();

        for member in &cls.members {
            match member {
                ClassMember::Field(field) => {
                    let Some(&field_id) = self.collected.member_symbols.get(&field.span) else {
                        continue;
                    };
                    let name = match &field.name {
                        incolith_ast::ClassElementName::Ident(id) => id.as_str(),
                        incolith_ast::ClassElementName::Private(pid) => pid.as_str(),
                    };
                    self.resolve_field_type(
                        field_id,
                        field.ty.as_ref(),
                        field.init.is_some(),
                        name,
                        field.span,
                        owner_tp_scope,
                        owner_ctx,
                    );
                }
                ClassMember::Constructor(ctor) => {
                    let Some(&ctor_id) = self.collected.member_symbols.get(&ctor.span) else {
                        continue;
                    };
                    self.resolve_constructor_decl(ctor_id, ctor, owner_tp_scope, owner_ctx);
                }
                ClassMember::Method(method) => {
                    let Some(&m_id) = self.collected.member_symbols.get(&method.span) else {
                        continue;
                    };
                    self.resolve_class_method_decl(m_id, method, owner_tp_scope, owner_ctx);
                }
                ClassMember::GetterSetter(gs) => {
                    let Some(&func_id) = self.collected.member_symbols.get(&gs.span) else {
                        continue;
                    };
                    if let Some(slot_id) =
                        self.resolve_accessor_decl(func_id, gs, owner_tp_scope, owner_ctx)
                    {
                        if !accessor_slots.contains(&slot_id) {
                            accessor_slots.push(slot_id);
                        }
                    }
                }
            }
        }

        for slot_id in accessor_slots {
            self.finalize_accessor_slot(slot_id);
        }
    }

    /// Resolves an explicit field type or defers initialized fields to Pass 3 inference.
    #[allow(clippy::too_many_arguments)]
    fn resolve_field_type(
        &mut self,
        field_id: SymbolId,
        ast_ty: Option<&Type>,
        has_init: bool,
        field_name: &str,
        field_span: Span,
        scope: ScopeId,
        owner_ctx: Option<OwnerTypeCtx>,
    ) {
        if let Some(ty_node) = ast_ty {
            let ty_id = self.resolve_type(ty_node, scope, owner_ctx);
            self.symbols.get_mut(field_id).ty = Some(ty_id);
        } else if has_init {
            // Inferred from initializer expression in Pass 3.
            self.symbols.get_mut(field_id).ty = None;
        } else {
            self.diagnostics.push(diagnostic::missing_type_annotation(
                self.file_id,
                field_span,
                &format!("field `{}`", field_name),
            ));
            self.symbols.get_mut(field_id).ty = Some(self.types.error());
        }
    }

    /// Resolves constructor parameter types and propagates them to auto-declared parameter-property fields.
    fn resolve_constructor_decl(
        &mut self,
        ctor_id: SymbolId,
        ctor: &ConstructorDecl,
        owner_tp_scope: ScopeId,
        owner_ctx: Option<OwnerTypeCtx>,
    ) {
        let param_syms = match &self.symbols.get(ctor_id).kind {
            SymbolKind::Constructor { params, .. } => params.clone(),
            _ => Vec::new(),
        };
        let fn_params =
            self.resolve_parameter_list(&ctor.params, &param_syms, owner_tp_scope, owner_ctx);

        for (param, fn_param) in ctor.params.params.iter().zip(fn_params.iter()) {
            if let Some(&field_id) = self.collected.param_prop_fields.get(&param.span) {
                self.symbols.get_mut(field_id).ty = Some(fn_param.ty);
            }
        }

        let sig = self.types.intern_function(FunctionTy {
            type_param_count: 0,
            params: fn_params,
            is_variadic: false,
            ret: self.types.void(),
            type_predicate: None,
        });
        self.symbols.get_mut(ctor_id).ty = Some(sig);
    }

    /// Resolves parameter and return types for a `struct` method declaration.
    fn resolve_struct_method_decl(
        &mut self,
        m_id: SymbolId,
        method: &MethodDecl,
        owner_tp_scope: ScopeId,
        owner_ctx: Option<OwnerTypeCtx>,
    ) {
        let m_tp_scope = self
            .collected
            .type_param_scopes
            .get(&m_id)
            .copied()
            .unwrap_or(owner_tp_scope);
        let param_syms = match &self.symbols.get(m_id).kind {
            SymbolKind::Method { params, .. } => params.clone(),
            _ => Vec::new(),
        };
        let fn_params =
            self.resolve_parameter_list(&method.params, &param_syms, m_tp_scope, owner_ctx);
        let (ret_ty, pred) = self.resolve_return_type(
            method.return_type.as_ref(),
            &method.params,
            m_tp_scope,
            owner_ctx,
            true,
            method.is_async,
        );
        let type_param_count = method
            .type_parameters
            .as_ref()
            .map_or(0, |tp| tp.params.len());

        let sig = self.types.intern_function(FunctionTy {
            type_param_count,
            params: fn_params,
            is_variadic: false,
            ret: ret_ty,
            type_predicate: pred,
        });
        self.symbols.get_mut(m_id).ty = Some(sig);
    }

    /// Resolves parameter and return types for a `class` method declaration.
    fn resolve_class_method_decl(
        &mut self,
        m_id: SymbolId,
        method: &incolith_ast::ClassMethod,
        owner_tp_scope: ScopeId,
        owner_ctx: Option<OwnerTypeCtx>,
    ) {
        let m_tp_scope = self
            .collected
            .type_param_scopes
            .get(&m_id)
            .copied()
            .unwrap_or(owner_tp_scope);
        let param_syms = match &self.symbols.get(m_id).kind {
            SymbolKind::Method { params, .. } => params.clone(),
            _ => Vec::new(),
        };
        let fn_params =
            self.resolve_parameter_list(&method.params, &param_syms, m_tp_scope, owner_ctx);
        let (ret_ty, pred) = self.resolve_return_type(
            method.return_type.as_ref(),
            &method.params,
            m_tp_scope,
            owner_ctx,
            true,
            method.is_async,
        );
        let type_param_count = method
            .type_parameters
            .as_ref()
            .map_or(0, |tp| tp.params.len());

        let sig = self.types.intern_function(FunctionTy {
            type_param_count,
            params: fn_params,
            is_variadic: false,
            ret: ret_ty,
            type_predicate: pred,
        });
        self.symbols.get_mut(m_id).ty = Some(sig);
    }

    /// Validates and resolves a `class` getter or setter declaration and returns its accessor slot.
    fn resolve_accessor_decl(
        &mut self,
        func_id: SymbolId,
        gs: &GetterSetterDecl,
        owner_tp_scope: ScopeId,
        owner_ctx: Option<OwnerTypeCtx>,
    ) -> Option<SymbolId> {
        let (slot_id, param_syms) = match &self.symbols.get(func_id).kind {
            SymbolKind::AccessorFunc {
                accessor, params, ..
            } => (*accessor, params.clone()),
            _ => return None,
        };
        let acc_name = self.symbols.get(func_id).name.clone();

        match gs.kind {
            AccessorKind::Get => {
                if !gs.params.params.is_empty() || gs.params.rest.is_some() {
                    self.diagnostics.push(diagnostic::error(
                        SemaErrorCode::ArgumentCountMismatch,
                        self.file_id,
                        gs.params.span,
                        format!("Getter `{}` must not declare any parameters", acc_name),
                    ));
                }
                let ret_ty = gs
                    .return_type
                    .as_ref()
                    .map(|t| self.resolve_type(t, owner_tp_scope, owner_ctx))
                    .unwrap_or(TyId::DUMMY);
                let sig = self.types.intern_function(FunctionTy {
                    type_param_count: 0,
                    params: Vec::new(),
                    is_variadic: false,
                    ret: ret_ty,
                    type_predicate: None,
                });
                self.symbols.get_mut(func_id).ty = Some(sig);
            }
            AccessorKind::Set => {
                if gs.params.params.len() != 1 || gs.params.rest.is_some() {
                    self.diagnostics.push(diagnostic::error(
                        SemaErrorCode::ArgumentCountMismatch,
                        self.file_id,
                        gs.params.span,
                        format!("Setter `{}` must declare exactly one parameter", acc_name),
                    ));
                }
                if let Some(rt) = &gs.return_type {
                    let rt_ty = self.resolve_type(rt, owner_tp_scope, owner_ctx);
                    if rt_ty != self.types.void() && !self.types.is_error(rt_ty) {
                        self.diagnostics.push(diagnostic::invalid_declaration(
                            self.file_id,
                            rt.span,
                            format!("Setter `{}` cannot declare a return type", acc_name),
                        ));
                    }
                }
                let fn_params =
                    self.resolve_parameter_list(&gs.params, &param_syms, owner_tp_scope, owner_ctx);
                let sig = self.types.intern_function(FunctionTy {
                    type_param_count: 0,
                    params: fn_params,
                    is_variadic: false,
                    ret: self.types.void(),
                    type_predicate: None,
                });
                self.symbols.get_mut(func_id).ty = Some(sig);
            }
        }

        Some(slot_id)
    }

    /// Reconciles paired getter and setter types and records the unified type on the accessor slot.
    fn finalize_accessor_slot(&mut self, slot_id: SymbolId) {
        let (getter_id, setter_id, acc_name) = match &self.symbols.get(slot_id).kind {
            SymbolKind::Accessor { getter, setter, .. } => {
                (*getter, *setter, self.symbols.get(slot_id).name.clone())
            }
            _ => return,
        };

        let getter_ty = getter_id.and_then(|gid| {
            let sig_id = self.symbols.get(gid).ty?;
            match self.types.get(sig_id) {
                Ty::Function(f) if !f.ret.is_dummy() => Some((f.ret, self.symbols.get(gid).span)),
                _ => None,
            }
        });
        let setter_ty = setter_id.and_then(|sid| {
            let sig_id = self.symbols.get(sid).ty?;
            match self.types.get(sig_id) {
                Ty::Function(f) => f.params.first().map(|p| (p.ty, self.symbols.get(sid).span)),
                _ => None,
            }
        });

        let resolved_ty = match (getter_ty, setter_ty) {
            (Some((gt, _)), Some((st, s_span))) => {
                if !self.types.is_error(gt) && !self.types.is_error(st) && gt != st {
                    let g_str = self.types.format_ty(gt, self.symbols);
                    let s_str = self.types.format_ty(st, self.symbols);
                    self.diagnostics.push(
                        diagnostic::type_mismatch(self.file_id, s_span, &g_str, &s_str).with_note(
                            format!(
                                "Getter and setter for `{}` must have matching types",
                                acc_name
                            ),
                        ),
                    );
                }
                Some(gt)
            }
            (Some((gt, _)), None) => Some(gt),
            (None, Some((st, _))) => Some(st),
            (None, None) => None,
        };

        self.symbols.get_mut(slot_id).ty = resolved_ty;
    }

    /// Resolves properties, method signatures, and index signatures of an `interface`.
    fn resolve_interface_members(&mut self, iface_id: SymbolId, iface: &InterfaceDecl) {
        let owner_ctx = self.owner_ctx_for(iface_id);
        let owner_tp_scope = self
            .collected
            .type_param_scopes
            .get(&iface_id)
            .copied()
            .unwrap_or(self.root_scope);
        let mut index_sigs = Vec::new();

        for member in &iface.members {
            match member {
                InterfaceMember::Property(prop) => {
                    let Some(&prop_id) = self.collected.member_symbols.get(&prop.span) else {
                        continue;
                    };
                    let ty_id = self.resolve_type(&prop.ty, owner_tp_scope, owner_ctx);
                    self.symbols.get_mut(prop_id).ty = Some(ty_id);
                }
                InterfaceMember::Method(method) => {
                    let Some(&m_id) = self.collected.member_symbols.get(&method.span) else {
                        continue;
                    };
                    let m_tp_scope = self
                        .collected
                        .type_param_scopes
                        .get(&m_id)
                        .copied()
                        .unwrap_or(owner_tp_scope);
                    let param_syms = match &self.symbols.get(m_id).kind {
                        SymbolKind::Method { params, .. } => params.clone(),
                        _ => Vec::new(),
                    };
                    let fn_params = self.resolve_parameter_list(
                        &method.params,
                        &param_syms,
                        m_tp_scope,
                        owner_ctx,
                    );
                    let (ret_ty, pred) = self.resolve_return_type(
                        Some(&method.return_type),
                        &method.params,
                        m_tp_scope,
                        owner_ctx,
                        false,
                        false,
                    );
                    let type_param_count = method
                        .type_parameters
                        .as_ref()
                        .map_or(0, |tp| tp.params.len());
                    let sig = self.types.intern_function(FunctionTy {
                        type_param_count,
                        params: fn_params,
                        is_variadic: false,
                        ret: ret_ty,
                        type_predicate: pred,
                    });
                    self.symbols.get_mut(m_id).ty = Some(sig);
                }
                InterfaceMember::Index(idx) => {
                    let val_ty = self.resolve_type(&idx.value_type, owner_tp_scope, owner_ctx);
                    index_sigs.push((PrimitiveTy::from_ast(idx.key_type), val_ty));
                }
            }
        }

        if let SymbolKind::Interface {
            index_signatures, ..
        } = &mut self.symbols.get_mut(iface_id).kind
        {
            *index_signatures = index_sigs;
        }
    }

    /// Validates `enum` tag types, payload types, and compile-time numeric discriminants.
    fn resolve_enum_decl(&mut self, enum_id: SymbolId, en: &EnumDecl) {
        let owner_ctx = self.owner_ctx_for(enum_id);
        let tp_scope = self
            .collected
            .type_param_scopes
            .get(&enum_id)
            .copied()
            .unwrap_or(self.root_scope);
        let enum_self_ty = self
            .symbols
            .get(enum_id)
            .ty
            .unwrap_or_else(|| self.types.error());

        let explicit_tag = en.tag_type.and_then(|pt| {
            let prim = PrimitiveTy::from_ast(pt);
            if prim.is_integer() {
                Some(prim)
            } else {
                self.diagnostics.push(diagnostic::invalid_declaration(
                    self.file_id,
                    en.span,
                    format!(
                        "Enum `{}` underlying tag type must be an integer type, found `{}`",
                        en.name.as_str(),
                        prim.canonical_name()
                    ),
                ));
                None
            }
        });

        let has_payload = en
            .variants
            .iter()
            .any(|v| matches!(v, EnumVariant::Tuple { .. }));
        let has_explicit_disc = en
            .variants
            .iter()
            .any(|v| matches!(v, EnumVariant::Value { value: Some(_), .. }));

        if has_payload && has_explicit_disc {
            self.diagnostics.push(diagnostic::invalid_declaration(
                self.file_id,
                en.span,
                format!(
                    "Enum `{}` cannot mix payload variants with explicit discriminant values",
                    en.name.as_str()
                ),
            ));
        }

        let is_numeric_only = !has_payload;
        let final_tag = if is_numeric_only {
            Some(explicit_tag.unwrap_or(PrimitiveTy::I32))
        } else {
            explicit_tag
        };

        if let SymbolKind::Enum {
            tag_type,
            is_numeric_only: num_flag,
            ..
        } = &mut self.symbols.get_mut(enum_id).kind
        {
            *tag_type = final_tag;
            *num_flag = is_numeric_only;
        }

        if has_payload {
            for variant in &en.variants {
                let Some(&v_id) = self.collected.member_symbols.get(&variant.span()) else {
                    continue;
                };
                self.symbols.get_mut(v_id).ty = Some(enum_self_ty);
                if let EnumVariant::Tuple { payload, .. } = variant {
                    let mut resolved_payload = Vec::with_capacity(payload.len());
                    for field in payload {
                        let ty = self.resolve_type(&field.ty, tp_scope, owner_ctx);
                        resolved_payload
                            .push((field.name.as_ref().map(|n| n.as_str().to_string()), ty));
                    }
                    if let SymbolKind::EnumVariant { payload_types, .. } =
                        &mut self.symbols.get_mut(v_id).kind
                    {
                        *payload_types = resolved_payload;
                    }
                }
            }
        } else {
            let tag_prim = final_tag.unwrap_or(PrimitiveTy::I32);
            let (min_val, max_val) = int_range(tag_prim, self.options.pointer_width);
            let mut next_val: Option<i128> = Some(0);
            let mut seen_discriminants: HashMap<i128, Span> = HashMap::new();

            for variant in &en.variants {
                let Some(&v_id) = self.collected.member_symbols.get(&variant.span()) else {
                    continue;
                };
                self.symbols.get_mut(v_id).ty = Some(enum_self_ty);

                let EnumVariant::Value { name, value, span } = variant else {
                    continue;
                };

                let disc_val = if let Some(expr) = value {
                    let tag_ty = self.types.primitive(tag_prim);
                    self.record_const_expr_types(expr, tag_ty);
                    match self.eval_const_int(expr) {
                        Ok(v) => Some(v),
                        Err(ConstEvalError::LimitExceeded) => {
                            self.diagnostics.push(diagnostic::limit_exceeded(
                                self.file_id,
                                expr.span,
                                format!(
                                    "Maximum recursion depth ({}) exceeded while evaluating enum discriminant",
                                    self.options.max_recursion_depth
                                ),
                            ));
                            None
                        }
                        Err(err) => {
                            let msg = match err {
                                ConstEvalError::DivByZero => {
                                    "Division or remainder by zero in enum discriminant"
                                }
                                ConstEvalError::Overflow => {
                                    "Arithmetic overflow in enum discriminant"
                                }
                                ConstEvalError::Cycle => {
                                    "Cyclic constant reference in enum discriminant"
                                }
                                ConstEvalError::NonConstant => {
                                    "Enum discriminant must be a compile-time constant integer"
                                }
                                ConstEvalError::LimitExceeded => unreachable!(),
                            };
                            self.diagnostics.push(diagnostic::error(
                                SemaErrorCode::InvalidDeclaration,
                                self.file_id,
                                expr.span,
                                msg,
                            ));
                            None
                        }
                    }
                } else if let Some(n) = next_val {
                    Some(n)
                } else {
                    self.diagnostics.push(diagnostic::error(
                        SemaErrorCode::IntegerLiteralOutOfRange,
                        self.file_id,
                        *span,
                        format!(
                            "Discriminant for enum variant `{}` overflows `{}`",
                            name.as_str(),
                            tag_prim.canonical_name()
                        ),
                    ));
                    None
                };

                if let Some(val) = disc_val {
                    if val < min_val || val > max_val {
                        self.diagnostics.push(diagnostic::error(
                            SemaErrorCode::IntegerLiteralOutOfRange,
                            self.file_id,
                            value.as_ref().map_or(*span, |e| e.span),
                            format!(
                                "Enum discriminant `{}` ({}) is out of range for `{}` ({}..={})",
                                name.as_str(),
                                val,
                                tag_prim.canonical_name(),
                                min_val,
                                max_val
                            ),
                        ));
                    } else if let Some(&prev_span) = seen_discriminants.get(&val) {
                        self.diagnostics.push(
                            diagnostic::error(
                                SemaErrorCode::DuplicateMember,
                                self.file_id,
                                *span,
                                format!(
                                    "Duplicate discriminant value `{}` in enum `{}`",
                                    val,
                                    en.name.as_str()
                                ),
                            )
                            .with_secondary_label(
                                self.file_id,
                                prev_span,
                                "previous variant with this discriminant is here",
                            ),
                        );
                    } else {
                        seen_discriminants.insert(val, *span);
                    }

                    if let SymbolKind::EnumVariant { discriminant, .. } =
                        &mut self.symbols.get_mut(v_id).kind
                    {
                        *discriminant = Some(val);
                    }
                    next_val = val.checked_add(1);
                } else {
                    next_val = None;
                }
            }
        }
    }

    /// Resolves function signatures and variable types declared inside an `extern` block.
    fn resolve_extern_block(&mut self, eb: &ExternBlockDecl) {
        for member in &eb.members {
            match member {
                ExternMember::Function(ef) => {
                    if let Some(&fn_id) = self.collected.member_symbols.get(&ef.span) {
                        self.resolve_extern_function_decl(fn_id, ef);
                    }
                }
                ExternMember::Variable(ev) => {
                    if let Some(&ev_id) = self.collected.member_symbols.get(&ev.span) {
                        let ty_id = self.resolve_type(&ev.ty, self.root_scope, None);
                        self.symbols.get_mut(ev_id).ty = Some(ty_id);
                    }
                }
            }
        }
    }

    /// Resolves parameter and return types for an `extern` block function (defaulting omitted return to `void`).
    fn resolve_extern_function_decl(&mut self, fn_id: SymbolId, ef: &ExternFunctionDecl) {
        let tp_scope = self
            .collected
            .type_param_scopes
            .get(&fn_id)
            .copied()
            .unwrap_or(self.root_scope);
        let param_syms = match &self.symbols.get(fn_id).kind {
            SymbolKind::Function { params, .. } => params.clone(),
            _ => Vec::new(),
        };
        let fn_params = self.resolve_extern_parameter_list(&ef.params, &param_syms, tp_scope);
        let ret_ty = ef
            .return_type
            .as_ref()
            .map(|t| self.resolve_type(t, tp_scope, None))
            .unwrap_or_else(|| self.types.void());
        let type_param_count = ef.type_parameters.as_ref().map_or(0, |tp| tp.params.len());

        let sig = self.types.intern_function(FunctionTy {
            type_param_count,
            params: fn_params,
            is_variadic: ef.params.is_variadic,
            ret: ret_ty,
            type_predicate: None,
        });
        self.symbols.get_mut(fn_id).ty = Some(sig);
    }

    /// Resolves parameter and return types for a standalone `extern` function declaration.
    fn resolve_single_extern_decl(&mut self, fn_id: SymbolId, se: &SingleExternDecl) {
        let tp_scope = self
            .collected
            .type_param_scopes
            .get(&fn_id)
            .copied()
            .unwrap_or(self.root_scope);
        let param_syms = match &self.symbols.get(fn_id).kind {
            SymbolKind::Function { params, .. } => params.clone(),
            _ => Vec::new(),
        };
        let fn_params = self.resolve_extern_parameter_list(&se.params, &param_syms, tp_scope);
        let ret_ty = match &se.return_type {
            Some(t) => self.resolve_type(t, tp_scope, None),
            None if se.body.is_none() => self.types.void(),
            None => TyId::DUMMY,
        };
        let type_param_count = se.type_parameters.as_ref().map_or(0, |tp| tp.params.len());

        let sig = self.types.intern_function(FunctionTy {
            type_param_count,
            params: fn_params,
            is_variadic: se.params.is_variadic,
            ret: ret_ty,
            type_predicate: None,
        });
        self.symbols.get_mut(fn_id).ty = Some(sig);
    }

    /// Resolves explicit type annotations on top-level `let` and `const` declarations.
    fn resolve_top_level_var_stmt(&mut self, var_stmt: &incolith_ast::VariableStmt) {
        for vd in &var_stmt.declarations {
            if let Some(ast_ty) = &vd.ty {
                let ty_id = self.resolve_type(ast_ty, self.root_scope, None);
                if let BindingTarget::Ident(ident) = &vd.target {
                    if let Some(sym_id) = self.module.span_symbol(ident.span) {
                        self.symbols.get_mut(sym_id).ty = Some(ty_id);
                    }
                }
            }
        }
    }

    /// Resolves an explicit type annotation on a top-level `using` declaration.
    fn resolve_top_level_using(&mut self, using_stmt: &incolith_ast::UsingStmt) {
        if let Some(ast_ty) = &using_stmt.ty {
            let ty_id = self.resolve_type(ast_ty, self.root_scope, None);
            if let Some(sym_id) = self.module.span_symbol(using_stmt.name.span) {
                self.symbols.get_mut(sym_id).ty = Some(ty_id);
            }
        }
    }

    /// Resolves types for a standard parameter list and updates parameter symbol entries.
    fn resolve_parameter_list(
        &mut self,
        param_list: &ParameterList,
        param_syms: &[SymbolId],
        scope: ScopeId,
        owner_ctx: Option<OwnerTypeCtx>,
    ) -> Vec<FnParamTy> {
        self.resolve_ast_params(
            &param_list.params,
            param_list.rest.as_ref(),
            param_syms,
            scope,
            owner_ctx,
        )
    }

    /// Resolves types for an `extern` parameter list and updates parameter symbol entries.
    fn resolve_extern_parameter_list(
        &mut self,
        param_list: &ExternParameterList,
        param_syms: &[SymbolId],
        scope: ScopeId,
    ) -> Vec<FnParamTy> {
        self.resolve_ast_params(
            &param_list.params,
            param_list.rest.as_ref(),
            param_syms,
            scope,
            None,
        )
    }

    /// Resolves parameter types, `?` optional normalization, and parameter-order constraints.
    fn resolve_ast_params(
        &mut self,
        params: &[Parameter],
        rest: Option<&RestParameter>,
        param_syms: &[SymbolId],
        scope: ScopeId,
        owner_ctx: Option<OwnerTypeCtx>,
    ) -> Vec<FnParamTy> {
        let mut out = Vec::with_capacity(params.len() + usize::from(rest.is_some()));
        let mut seen_optional = false;

        for (idx, param) in params.iter().enumerate() {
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

            let raw_ty = self.resolve_single_param_type(param, scope, owner_ctx);
            let is_question_opt = param.is_optional && param.default.is_none();
            let ty_id = if is_question_opt {
                self.normalize_question_optional_type(raw_ty)
            } else {
                raw_ty
            };

            if let Some(&sym_id) = param_syms.get(idx) {
                self.symbols.get_mut(sym_id).ty = Some(ty_id);
            }
            out.push(FnParamTy {
                ty: ty_id,
                is_optional: is_opt,
                is_question_optional: is_question_opt,
                is_rest: false,
                is_readonly: param.is_readonly,
            });
        }

        if let Some(rest) = rest {
            let ty_id = if let Some(ty_node) = &rest.ty {
                self.resolve_type(ty_node, scope, owner_ctx)
            } else {
                self.diagnostics.push(diagnostic::missing_type_annotation(
                    self.file_id,
                    rest.span,
                    &format!("rest parameter `{}`", rest.name.as_str()),
                ));
                self.types.error()
            };
            if let Some(&sym_id) = param_syms.get(params.len()) {
                self.symbols.get_mut(sym_id).ty = Some(ty_id);
            }
            out.push(FnParamTy {
                ty: ty_id,
                is_optional: false,
                is_question_optional: false,
                is_rest: true,
                is_readonly: false,
            });
        }

        out
    }

    /// Normalizes a `x?: T` optional parameter type to `Option<T>` without double-wrapping `T?`.
    fn normalize_question_optional_type(&mut self, ty_id: TyId) -> TyId {
        if ty_id.is_dummy()
            || self.types.is_error(ty_id)
            || self.prelude.as_option(self.types, ty_id).is_some()
        {
            ty_id
        } else {
            self.prelude.option_ty(self.types, ty_id)
        }
    }

    /// Resolves a single parameter's type annotation or reports `E2007` if omitted.
    fn resolve_single_param_type(
        &mut self,
        param: &Parameter,
        scope: ScopeId,
        owner_ctx: Option<OwnerTypeCtx>,
    ) -> TyId {
        if let Some(ty_node) = &param.ty {
            self.resolve_type(ty_node, scope, owner_ctx)
        } else {
            let label = match &param.target {
                BindingTarget::Ident(id) => format!("parameter `{}`", id.as_str()),
                _ => "parameter".to_string(),
            };
            self.diagnostics.push(diagnostic::missing_type_annotation(
                self.file_id,
                param.span,
                &label,
            ));
            self.types.error()
        }
    }

    /// Resolves a function or method return type annotation or user-defined type predicate.
    fn resolve_return_type(
        &mut self,
        ret: Option<&ReturnType>,
        params: &ParameterList,
        scope: ScopeId,
        owner_ctx: Option<OwnerTypeCtx>,
        allow_omitted: bool,
        is_async: bool,
    ) -> (TyId, Option<TypePredicateTy>) {
        match ret {
            None => {
                if allow_omitted {
                    (TyId::DUMMY, None)
                } else {
                    (self.types.void(), None)
                }
            }
            Some(ReturnType::Type(ty_node)) => {
                let ty = self.resolve_type(ty_node, scope, owner_ctx);
                if is_async
                    && !self.types.is_error(ty)
                    && self.prelude.as_promise(self.types, ty).is_none()
                {
                    let found = self.types.format_ty(ty, self.symbols);
                    self.diagnostics.push(
                        diagnostic::type_mismatch(self.file_id, ty_node.span, "Promise<T>", &found)
                            .with_hint(
                                "Explicit return type of an `async` function must be `Promise<T>`.",
                            ),
                    );
                    return (self.types.error(), None);
                }
                (ty, None)
            }
            Some(ReturnType::Predicate(pred)) => {
                if is_async {
                    self.diagnostics.push(diagnostic::invalid_declaration(
                        self.file_id,
                        pred.span,
                        "`async` function cannot declare a type predicate return type",
                    ));
                    return (self.types.error(), None);
                }
                let target_ty = self.resolve_type(&pred.ty, scope, owner_ctx);
                let param_index = params.params.iter().position(|p| match &p.target {
                    BindingTarget::Ident(id) => id.as_str() == pred.target.as_str(),
                    _ => false,
                });
                let tp = match param_index {
                    Some(idx) => Some(TypePredicateTy {
                        param_index: idx,
                        target_ty,
                    }),
                    None => {
                        self.diagnostics.push(diagnostic::undefined_symbol(
                            self.file_id,
                            pred.target.span,
                            pred.target.as_str(),
                        ));
                        None
                    }
                };
                (self.types.bool(), tp)
            }
        }
    }

    // -------------------------------------------------------------------------
    // Core AST Type Resolution
    // -------------------------------------------------------------------------

    /// Builds the `Self`/`this` resolution context for a nominal type symbol.
    fn owner_ctx_for(&self, sym_id: SymbolId) -> Option<OwnerTypeCtx> {
        let sym = self.symbols.get(sym_id);
        let self_ty = sym.ty?;
        match sym.kind {
            SymbolKind::Interface { .. } => Some(OwnerTypeCtx {
                is_interface: true,
                self_ty,
            }),
            SymbolKind::Struct { .. } | SymbolKind::Class { .. } | SymbolKind::Enum { .. } => {
                Some(OwnerTypeCtx {
                    is_interface: false,
                    self_ty,
                })
            }
            _ => None,
        }
    }

    /// Resolves an AST `Type` node into a canonical `TyId` and records side-table metadata.
    fn resolve_type(
        &mut self,
        ast_ty: &Type,
        scope: ScopeId,
        owner_ctx: Option<OwnerTypeCtx>,
    ) -> TyId {
        if !self.enter_recursion(ast_ty.span, "resolving type") {
            let err = self.types.error();
            self.module.set_resolution(ast_ty.id, Resolution::Error);
            self.module.set_node_type(ast_ty.id, err);
            return err;
        }
        let ty_id = self.resolve_type_inner(ast_ty, scope, owner_ctx);
        self.leave_recursion();
        ty_id
    }

    /// Inner implementation of [`Self::resolve_type`] guarded by the recursion counter.
    fn resolve_type_inner(
        &mut self,
        ast_ty: &Type,
        scope: ScopeId,
        owner_ctx: Option<OwnerTypeCtx>,
    ) -> TyId {
        let ty_id = match &ast_ty.kind {
            TypeKind::Predefined(pt) => {
                let prim = PrimitiveTy::from_ast(*pt);
                let id = self.types.primitive(prim);
                self.module
                    .set_resolution(ast_ty.id, Resolution::Primitive(prim));
                id
            }
            TypeKind::Error => {
                self.module.set_resolution(ast_ty.id, Resolution::Error);
                self.types.error()
            }
            TypeKind::Parenthesized(inner) => {
                let inner_ty = self.resolve_type(inner, scope, owner_ctx);
                self.module
                    .set_resolution(ast_ty.id, Resolution::Type(inner_ty));
                inner_ty
            }
            TypeKind::Optional(inner) => {
                let inner_ty = self.resolve_type(inner, scope, owner_ctx);
                let id = self.prelude.option_ty(self.types, inner_ty);
                self.module.set_resolution(ast_ty.id, Resolution::Type(id));
                id
            }
            TypeKind::DynamicArray(elem) => {
                let elem_ty = self.resolve_type(elem, scope, owner_ctx);
                let id = self.prelude.array_ty(self.types, elem_ty);
                self.module.set_resolution(ast_ty.id, Resolution::Type(id));
                id
            }
            TypeKind::Readonly(inner) => {
                let id = match &inner.kind {
                    TypeKind::DynamicArray(elem) => {
                        let elem_ty = self.resolve_type(elem, scope, owner_ctx);
                        let ro_id = self.prelude.readonly_array_ty(self.types, elem_ty);
                        self.module.set_node_type(inner.id, ro_id);
                        self.module
                            .set_resolution(inner.id, Resolution::Type(ro_id));
                        ro_id
                    }
                    _ => {
                        let _ = self.resolve_type(inner, scope, owner_ctx);
                        self.diagnostics.push(
                            diagnostic::invalid_declaration(
                                self.file_id,
                                ast_ty.span,
                                "`readonly` type modifier can only be applied to dynamic array types `readonly T[]`",
                            )
                            .with_hint(
                                "Use `const` or `&const T` for immutable values, or `(readonly T[])?` for an optional readonly array.",
                            ),
                        );
                        self.types.error()
                    }
                };
                self.module.set_resolution(ast_ty.id, Resolution::Type(id));
                id
            }
            TypeKind::FixedArray { elem, size } => {
                let elem_ty = self.resolve_type(elem, scope, owner_ctx);
                let resolved_len = match size {
                    ArraySize::Literal(n) => {
                        if *n == 0 {
                            self.diagnostics.push(diagnostic::invalid_fixed_array_size(
                                self.file_id,
                                ast_ty.span,
                                "Fixed-length array size must be at least 1",
                            ));
                            None
                        } else {
                            Some(*n)
                        }
                    }
                    ArraySize::Expr(expr) => {
                        let size_ty = self.types.usize();
                        self.record_const_expr_types(expr, size_ty);
                        match self.eval_const_int(expr) {
                        Ok(val) if val >= 1 => match u64::try_from(val) {
                            Ok(len) => Some(len),
                            Err(_) => {
                                self.diagnostics.push(diagnostic::invalid_fixed_array_size(
                                    self.file_id,
                                    expr.span,
                                    format!(
                                        "Fixed-length array size `{}` exceeds `u64` range",
                                        val
                                    ),
                                ));
                                None
                            }
                        },
                        Ok(val) => {
                            self.diagnostics.push(diagnostic::invalid_fixed_array_size(
                                self.file_id,
                                expr.span,
                                format!(
                                    "Fixed-length array size must be at least 1, got `{}`",
                                    val
                                ),
                            ));
                            None
                        }
                        Err(ConstEvalError::LimitExceeded) => {
                            self.diagnostics.push(diagnostic::limit_exceeded(
                                self.file_id,
                                expr.span,
                                format!(
                                    "Maximum recursion depth ({}) exceeded while evaluating fixed-length array size",
                                    self.options.max_recursion_depth
                                ),
                            ));
                            None
                        }
                        Err(err) => {
                            let msg = match err {
                                ConstEvalError::DivByZero => {
                                    "Division or remainder by zero in fixed-length array size"
                                }
                                ConstEvalError::Overflow => {
                                    "Arithmetic overflow in fixed-length array size"
                                }
                                ConstEvalError::Cycle => {
                                    "Cyclic constant reference in fixed-length array size"
                                }
                                ConstEvalError::NonConstant => {
                                    "Fixed-length array size must be a compile-time constant integer"
                                }
                                ConstEvalError::LimitExceeded => unreachable!(),
                            };
                            self.diagnostics.push(diagnostic::invalid_fixed_array_size(
                                self.file_id,
                                expr.span,
                                msg,
                            ));
                            None
                        }
                    }
                    },
                };
                let id = match resolved_len {
                    Some(len) => self.types.intern_fixed_array(elem_ty, len),
                    None => self.types.error(),
                };
                self.module.set_resolution(ast_ty.id, Resolution::Type(id));
                id
            }
            TypeKind::Pointer { is_const, elem } => {
                let elem_ty = self.resolve_type(elem, scope, owner_ctx);
                let id = self.types.intern_pointer(elem_ty, *is_const);
                self.module.set_resolution(ast_ty.id, Resolution::Type(id));
                id
            }
            TypeKind::ReferenceType { is_const, elem } => {
                let elem_ty = self.resolve_type(elem, scope, owner_ctx);
                let id = self.types.intern_reference(elem_ty, *is_const);
                self.module.set_resolution(ast_ty.id, Resolution::Type(id));
                id
            }
            TypeKind::Tuple(elems) => {
                let elem_tys: Vec<TyId> = elems
                    .iter()
                    .map(|e| self.resolve_type(e, scope, owner_ctx))
                    .collect();
                let id = self.types.intern_tuple(elem_tys);
                self.module.set_resolution(ast_ty.id, Resolution::Type(id));
                id
            }
            TypeKind::AnonymousStruct(members) => {
                let id = self.resolve_anonymous_struct_type(members, scope, owner_ctx);
                self.module.set_resolution(ast_ty.id, Resolution::Type(id));
                id
            }
            TypeKind::Function(fn_ty) => {
                let id = self.resolve_function_type(fn_ty, scope, owner_ctx);
                self.module.set_resolution(ast_ty.id, Resolution::Type(id));
                id
            }
            TypeKind::This => {
                let id = if let Some(ctx) = owner_ctx {
                    if ctx.is_interface {
                        self.types.self_type()
                    } else {
                        ctx.self_ty
                    }
                } else {
                    self.diagnostics.push(diagnostic::invalid_self_or_super(
                        self.file_id,
                        ast_ty.span,
                        "`this` type can only be used inside a `class`, `struct`, `interface`, or `enum`",
                    ));
                    self.types.error()
                };
                self.module.set_resolution(ast_ty.id, Resolution::Type(id));
                id
            }
            TypeKind::Reference(type_ref) => {
                let id = self.resolve_type_reference(type_ref, scope, owner_ctx);
                if self.types.is_error(id) {
                    self.module.set_resolution(ast_ty.id, Resolution::Error);
                } else {
                    self.module.set_resolution(ast_ty.id, Resolution::Type(id));
                }
                id
            }
        };

        self.module.set_node_type(ast_ty.id, ty_id);
        ty_id
    }

    /// Resolves fields and methods of an anonymous struct type annotation while checking duplicates.
    fn resolve_anonymous_struct_type(
        &mut self,
        members: &[AnonymousStructMember],
        scope: ScopeId,
        owner_ctx: Option<OwnerTypeCtx>,
    ) -> TyId {
        let mut fields = Vec::new();
        let mut methods = Vec::new();
        let mut seen: HashMap<String, Span> = HashMap::new();

        for member in members {
            match member {
                AnonymousStructMember::Field(f) => {
                    let name = f.name.as_str();
                    if let Some(&prev_span) = seen.get(name) {
                        self.diagnostics.push(diagnostic::duplicate_member(
                            self.file_id,
                            f.name.span,
                            "<anonymous struct>",
                            name,
                            self.file_id,
                            prev_span,
                        ));
                        continue;
                    }
                    seen.insert(name.to_string(), f.name.span);
                    let ty = self.resolve_type(&f.ty, scope, owner_ctx);
                    fields.push(AnonFieldTy {
                        name: name.to_string(),
                        ty,
                        is_readonly: f.is_readonly,
                        is_optional: f.is_optional,
                    });
                }
                AnonymousStructMember::Method(m) => {
                    let name = m.name.as_str();
                    if let Some(&prev_span) = seen.get(name) {
                        self.diagnostics.push(diagnostic::duplicate_member(
                            self.file_id,
                            m.name.span,
                            "<anonymous struct>",
                            name,
                            self.file_id,
                            prev_span,
                        ));
                        continue;
                    }
                    seen.insert(name.to_string(), m.name.span);

                    let (m_scope, tp_count) = self.create_temp_type_param_scope(
                        scope,
                        m.type_parameters.as_ref(),
                        owner_ctx,
                    );
                    let fn_params = self.resolve_ast_params(
                        &m.params.params,
                        m.params.rest.as_ref(),
                        &[],
                        m_scope,
                        owner_ctx,
                    );
                    let (ret_ty, pred) = self.resolve_return_type(
                        Some(&m.return_type),
                        &m.params,
                        m_scope,
                        owner_ctx,
                        false,
                        false,
                    );
                    let sig = self.types.intern_function(FunctionTy {
                        type_param_count: tp_count,
                        params: fn_params,
                        is_variadic: false,
                        ret: ret_ty,
                        type_predicate: pred,
                    });
                    methods.push(AnonMethodTy {
                        name: name.to_string(),
                        sig,
                        is_optional: m.is_optional,
                    });
                }
            }
        }

        self.types.intern_anonymous_struct(fields, methods)
    }

    /// Resolves a function type annotation `(params) => ret` including local type parameters.
    fn resolve_function_type(
        &mut self,
        fn_ty: &incolith_ast::FunctionType,
        scope: ScopeId,
        owner_ctx: Option<OwnerTypeCtx>,
    ) -> TyId {
        let (fn_scope, tp_count) =
            self.create_temp_type_param_scope(scope, fn_ty.type_parameters.as_ref(), owner_ctx);

        let mut params = Vec::with_capacity(fn_ty.params.len());
        let mut seen_optional = false;
        for p in &fn_ty.params {
            if !p.is_rest {
                if p.is_optional {
                    seen_optional = true;
                } else if seen_optional {
                    self.diagnostics.push(diagnostic::invalid_declaration(
                        self.file_id,
                        p.span,
                        "Required parameter cannot follow an optional parameter",
                    ));
                }
            }
            let raw_ty = self.resolve_type(&p.ty, fn_scope, owner_ctx);
            let is_question_opt = p.is_optional && !p.is_rest;
            let ty = if is_question_opt {
                self.normalize_question_optional_type(raw_ty)
            } else {
                raw_ty
            };
            params.push(FnParamTy {
                ty,
                is_optional: p.is_optional,
                is_question_optional: is_question_opt,
                is_rest: p.is_rest,
                is_readonly: p.is_readonly,
            });
        }

        let (ret, pred) = match fn_ty.return_type.as_ref() {
            ReturnType::Type(t) => (self.resolve_type(t, fn_scope, owner_ctx), None),
            ReturnType::Predicate(pred) => {
                let target_ty = self.resolve_type(&pred.ty, fn_scope, owner_ctx);
                let param_index = fn_ty.params.iter().position(|p| {
                    p.name
                        .as_ref()
                        .is_some_and(|n| n.as_str() == pred.target.as_str())
                });
                let tp = match param_index {
                    Some(idx) => Some(TypePredicateTy {
                        param_index: idx,
                        target_ty,
                    }),
                    None => {
                        self.diagnostics.push(diagnostic::undefined_symbol(
                            self.file_id,
                            pred.target.span,
                            pred.target.as_str(),
                        ));
                        None
                    }
                };
                (self.types.bool(), tp)
            }
        };

        self.types.intern_function(FunctionTy {
            type_param_count: tp_count,
            params,
            is_variadic: false,
            ret,
            type_predicate: pred,
        })
    }

    /// Creates a temporary lexical scope for function-type or method-signature type parameters.
    fn create_temp_type_param_scope(
        &mut self,
        parent_scope: ScopeId,
        tp_list_opt: Option<&TypeParameters>,
        owner_ctx: Option<OwnerTypeCtx>,
    ) -> (ScopeId, usize) {
        let Some(tp_list) = tp_list_opt else {
            return (parent_scope, 0);
        };
        let tp_scope = self
            .symbols
            .create_scope(ScopeKind::Type(SymbolId::DUMMY), Some(parent_scope));
        let mut declared = Vec::with_capacity(tp_list.params.len());
        let mut seen_default = false;

        for (idx, tp) in tp_list.params.iter().enumerate() {
            if tp.default.is_some() {
                seen_default = true;
            } else if seen_default {
                self.diagnostics.push(diagnostic::generic_argument_error(
                    self.file_id,
                    tp.span,
                    format!(
                        "Required type parameter `{}` cannot follow a type parameter with a default",
                        tp.name.as_str()
                    ),
                ));
            }

            let sym = crate::symbol::Symbol::new(
                tp.name.as_str(),
                SymbolKind::TypeParam {
                    owner: SymbolId::DUMMY,
                    index: idx as u32,
                    constraint: None,
                    default: None,
                },
                ModuleId::DUMMY,
                self.file_id,
                tp.name.span,
                Visibility::ModulePrivate,
            );
            match self.symbols.declare(tp_scope, sym) {
                Ok(tp_id) => {
                    let ty = self.types.intern_type_param(tp_id, idx as u32);
                    self.symbols.get_mut(tp_id).ty = Some(ty);
                    self.module.set_span_symbol(tp.name.span, tp_id);
                    declared.push((tp_id, tp));
                }
                Err(err) => {
                    let prev = self.symbols.get(err.existing);
                    self.diagnostics.push(diagnostic::duplicate_definition(
                        self.file_id,
                        tp.name.span,
                        tp.name.as_str(),
                        prev.file_id,
                        prev.span,
                    ));
                }
            }
        }

        let mut declared_tps = Vec::with_capacity(declared.len());
        for (tp_id, tp) in declared {
            let constraint_ty = tp
                .constraint
                .as_ref()
                .map(|c| self.resolve_type(c, tp_scope, owner_ctx));
            let default_ty = tp
                .default
                .as_ref()
                .map(|d| self.resolve_type(d, tp_scope, owner_ctx));
            if let SymbolKind::TypeParam {
                constraint,
                default,
                ..
            } = &mut self.symbols.get_mut(tp_id).kind
            {
                *constraint = constraint_ty;
                *default = default_ty;
            }
            declared_tps.push(tp_id);
        }
        self.validate_owner_type_param_list(&declared_tps);

        (tp_scope, tp_list.params.len())
    }

    /// Resolves a named type reference (`Foo<T>`, `Self`, or `type` alias expansion).
    fn resolve_type_reference(
        &mut self,
        type_ref: &TypeReference,
        scope: ScopeId,
        owner_ctx: Option<OwnerTypeCtx>,
    ) -> TyId {
        let (ident, sym_id) = if type_ref.name.parts.len() == 2 {
            let ns_ident = &type_ref.name.parts[0];
            let member_ident = &type_ref.name.parts[1];
            let Some(ns_sym) = self.symbols.lookup(scope, ns_ident.as_str()) else {
                self.diagnostics.push(diagnostic::undefined_type(
                    self.file_id,
                    type_ref.name.span,
                    &type_ref.name.to_string(),
                ));
                return self.types.error();
            };
            let SymbolKind::ModuleNamespace { export_scope, .. } = self.symbols.get(ns_sym).kind
            else {
                self.diagnostics.push(diagnostic::undefined_type(
                    self.file_id,
                    type_ref.name.span,
                    &type_ref.name.to_string(),
                ));
                return self.types.error();
            };
            self.module.set_span_symbol(ns_ident.span, ns_sym);
            let Some(sym_id) = self
                .symbols
                .lookup_local(export_scope, member_ident.as_str())
            else {
                self.diagnostics.push(diagnostic::undefined_type(
                    self.file_id,
                    type_ref.name.span,
                    &type_ref.name.to_string(),
                ));
                return self.types.error();
            };
            (member_ident, Some(sym_id))
        } else if type_ref.name.parts.len() > 2 {
            self.diagnostics.push(diagnostic::undefined_type(
                self.file_id,
                type_ref.name.span,
                &type_ref.name.to_string(),
            ));
            return self.types.error();
        } else {
            let ident = &type_ref.name.parts[0];
            if ident.as_str() == "Self" {
                if let Some(ctx) = owner_ctx {
                    if let Some(args) = &type_ref.type_arguments {
                        self.diagnostics.push(diagnostic::generic_argument_error(
                            self.file_id,
                            args.span,
                            "`Self` does not accept generic type arguments",
                        ));
                    }
                    return if ctx.is_interface {
                        self.types.self_type()
                    } else {
                        ctx.self_ty
                    };
                } else {
                    self.diagnostics.push(diagnostic::invalid_self_or_super(
                        self.file_id,
                        type_ref.span,
                        "`Self` type can only be used inside a `class`, `struct`, `interface`, or `enum`",
                    ));
                    return self.types.error();
                }
            }
            (ident, self.symbols.lookup(scope, ident.as_str()))
        };

        let name = ident.as_str();
        let Some(sym_id) = sym_id else {
            if type_ref.name.parts.len() == 1 {
                if let Some(prim) = PrimitiveTy::from_name(name) {
                    if let Some(args) = &type_ref.type_arguments {
                        self.diagnostics.push(diagnostic::generic_argument_error(
                            self.file_id,
                            args.span,
                            format!(
                                "Primitive type `{}` does not accept generic type arguments",
                                prim.canonical_name()
                            ),
                        ));
                    }
                    return self.types.primitive(prim);
                }
            }
            self.diagnostics
                .push(diagnostic::undefined_type(self.file_id, ident.span, name));
            return self.types.error();
        };

        self.module.set_span_symbol(ident.span, sym_id);

        let kind = self.symbols.get(sym_id).kind.clone();
        match kind {
            SymbolKind::TypeParam { .. } => {
                if let Some(args) = &type_ref.type_arguments {
                    self.diagnostics.push(diagnostic::generic_argument_error(
                        self.file_id,
                        args.span,
                        format!("Type parameter `{}` cannot take type arguments", name),
                    ));
                }
                self.symbols
                    .get(sym_id)
                    .ty
                    .unwrap_or_else(|| self.types.error())
            }
            SymbolKind::Struct { type_params, .. }
            | SymbolKind::Class { type_params, .. }
            | SymbolKind::Interface { type_params, .. }
            | SymbolKind::Enum { type_params, .. } => {
                let resolved_args = self.resolve_type_args(
                    name,
                    &type_params,
                    type_ref.type_arguments.as_ref().map(|a| a.args.as_slice()),
                    type_ref
                        .type_arguments
                        .as_ref()
                        .map_or(type_ref.span, |a| a.span),
                    scope,
                    owner_ctx,
                );
                self.types.intern_named(sym_id, resolved_args)
            }
            SymbolKind::TypeAlias { type_params, .. } => {
                let body_ty = self.resolve_type_alias(sym_id, type_ref.span);
                let resolved_args = self.resolve_type_args(
                    name,
                    &type_params,
                    type_ref.type_arguments.as_ref().map(|a| a.args.as_slice()),
                    type_ref
                        .type_arguments
                        .as_ref()
                        .map_or(type_ref.span, |a| a.span),
                    scope,
                    owner_ctx,
                );
                if self.types.is_error(body_ty) || type_params.is_empty() {
                    body_ty
                } else {
                    let mut subst = HashMap::with_capacity(type_params.len());
                    for (&tp_id, &arg_ty) in type_params.iter().zip(resolved_args.iter()) {
                        subst.insert(tp_id, arg_ty);
                    }
                    substitute_type(self.types, body_ty, &subst)
                }
            }
            _ => {
                self.diagnostics
                    .push(diagnostic::undefined_type(self.file_id, ident.span, name));
                self.types.error()
            }
        }
    }

    /// Validates and resolves generic type arguments against `type_params`, filling defaults.
    fn resolve_type_args(
        &mut self,
        target_name: &str,
        type_params: &[SymbolId],
        ast_args: Option<&[Type]>,
        err_span: Span,
        scope: ScopeId,
        owner_ctx: Option<OwnerTypeCtx>,
    ) -> Vec<TyId> {
        let provided = ast_args.unwrap_or(&[]);
        if type_params.is_empty() {
            if !provided.is_empty() {
                self.diagnostics.push(diagnostic::generic_argument_error(
                    self.file_id,
                    err_span,
                    format!(
                        "Type `{}` is not generic and expects 0 type arguments, got {}",
                        target_name,
                        provided.len()
                    ),
                ));
            }
            return Vec::new();
        }

        let min_required = type_params
            .iter()
            .filter(|&&tp_id| {
                matches!(
                    self.symbols.get(tp_id).kind,
                    SymbolKind::TypeParam { default: None, .. }
                )
            })
            .count();
        let max_allowed = type_params.len();

        let mut resolved = Vec::with_capacity(max_allowed);
        for arg in provided {
            resolved.push(self.resolve_type(arg, scope, owner_ctx));
        }

        if provided.len() < min_required || provided.len() > max_allowed {
            let expected_str = if min_required == max_allowed {
                format!("{}", max_allowed)
            } else {
                format!("{}..={}", min_required, max_allowed)
            };
            self.diagnostics.push(diagnostic::generic_argument_error(
                self.file_id,
                err_span,
                format!(
                    "Type `{}` expects {} type argument(s), got {}",
                    target_name,
                    expected_str,
                    provided.len()
                ),
            ));
            while resolved.len() < max_allowed {
                resolved.push(self.types.error());
            }
            resolved.truncate(max_allowed);
            return resolved;
        }

        // Fill omitted trailing arguments using type parameter defaults, substituting earlier args.
        for idx in provided.len()..max_allowed {
            let tp_id = type_params[idx];
            let default_opt = match self.symbols.get(tp_id).kind {
                SymbolKind::TypeParam { default, .. } => default,
                _ => None,
            };
            let arg_ty = match default_opt {
                Some(def_ty) => {
                    let mut subst = HashMap::with_capacity(idx);
                    for (prev_idx, &prev_arg) in resolved.iter().enumerate() {
                        subst.insert(type_params[prev_idx], prev_arg);
                    }
                    substitute_type(self.types, def_ty, &subst)
                }
                None => self.types.error(),
            };
            resolved.push(arg_ty);
        }

        if self.check_bounds_immediately {
            crate::subtype::check_generic_bounds(
                self.types,
                self.symbols,
                self.prelude,
                self.diagnostics,
                self.file_id,
                target_name,
                type_params,
                &resolved,
                err_span,
            );
        } else {
            self.pending_bound_checks.push((
                target_name.to_string(),
                type_params.to_vec(),
                resolved.clone(),
                err_span,
            ));
        }

        resolved
    }

    // -------------------------------------------------------------------------
    // Stage 2.2 & 2.7 Helpers: Type Parameter Cycle & Bound Validation
    // -------------------------------------------------------------------------

    /// Collects all generic declaration and member `(owner_name, type_params)` pairs in deterministic order.
    fn collect_generic_owners(&self) -> Vec<(String, Vec<SymbolId>)> {
        let mut owners = Vec::new();
        for &sym_id in &self.collected.ordered_decls {
            let sym = self.symbols.get(sym_id);
            let tps = match &sym.kind {
                SymbolKind::Struct { type_params, .. }
                | SymbolKind::Class { type_params, .. }
                | SymbolKind::Interface { type_params, .. }
                | SymbolKind::Enum { type_params, .. }
                | SymbolKind::TypeAlias { type_params, .. }
                | SymbolKind::Function { type_params, .. } => type_params,
                _ => continue,
            };
            if !tps.is_empty() {
                owners.push((sym.name.clone(), tps.clone()));
            }
        }

        let mut member_entries: Vec<(Span, SymbolId)> = self
            .collected
            .member_symbols
            .iter()
            .map(|(&span, &id)| (span, id))
            .collect();
        member_entries.sort_by_key(|(span, id)| (span.start, span.end, id.as_u32()));
        for (_, sym_id) in member_entries {
            let sym = self.symbols.get(sym_id);
            let tps = match &sym.kind {
                SymbolKind::Method { type_params, .. }
                | SymbolKind::Function { type_params, .. } => type_params,
                _ => continue,
            };
            if !tps.is_empty() {
                owners.push((sym.name.clone(), tps.clone()));
            }
        }
        owners
    }

    /// Detects cyclic constraints and illegal self/forward defaults across all collected generic owners.
    fn check_cyclic_type_param_constraints(&mut self) {
        let owners = self.collect_generic_owners();
        for (_, tps) in owners {
            self.validate_owner_type_param_list(&tps);
        }
    }

    /// Checks a single type parameter list for constraint cycles (`T extends U, U extends T`) and invalid default references.
    fn validate_owner_type_param_list(&mut self, type_params: &[SymbolId]) {
        if type_params.is_empty() {
            return;
        }
        let tp_set: HashSet<SymbolId> = type_params.iter().copied().collect();

        // 1. Detect self/forward references in default type arguments (`<T = T>`, `<T = Box<T>>`, `<T = U, U = int>`).
        for (idx, &tp_id) in type_params.iter().enumerate() {
            let def_opt = match self.symbols.get(tp_id).kind {
                SymbolKind::TypeParam { default, .. } => default,
                _ => None,
            };
            if let Some(def_ty) = def_opt {
                let forbidden: HashSet<SymbolId> = type_params[idx..].iter().copied().collect();
                if ty_references_any_type_param(self.types, def_ty, &forbidden) {
                    let tp_sym = self.symbols.get(tp_id);
                    let tp_name = tp_sym.name.clone();
                    let tp_span = tp_sym.span;
                    self.diagnostics.push(diagnostic::generic_argument_error(
                        self.file_id,
                        tp_span,
                        format!(
                            "Default type argument for `{}` cannot reference `{}` or a subsequent type parameter",
                            tp_name, tp_name
                        ),
                    ));
                    if let SymbolKind::TypeParam { default, .. } =
                        &mut self.symbols.get_mut(tp_id).kind
                    {
                        *default = Some(self.types.error());
                    }
                }
            }
        }

        // 2. Detect direct/mutual `TypeParam` constraint cycles (`<T extends T>`, `<T extends U, U extends T>`).
        let mut visited: HashSet<SymbolId> = HashSet::new();
        for &start_tp in type_params {
            if visited.contains(&start_tp) {
                continue;
            }
            let mut chain: Vec<SymbolId> = Vec::new();
            let mut on_chain: HashSet<SymbolId> = HashSet::new();
            let mut cursor = Some(start_tp);
            while let Some(curr) = cursor {
                if on_chain.contains(&curr) {
                    let start_pos = chain.iter().position(|&id| id == curr).unwrap_or(0);
                    let mut names: Vec<String> = chain[start_pos..]
                        .iter()
                        .map(|&id| self.symbols.get(id).name.clone())
                        .collect();
                    names.push(self.symbols.get(curr).name.clone());
                    let err_span = self.symbols.get(curr).span;
                    self.diagnostics.push(diagnostic::generic_argument_error(
                        self.file_id,
                        err_span,
                        format!(
                            "Cyclic type parameter constraint detected: `{}`",
                            names.join(" -> ")
                        ),
                    ));
                    // Break the cycle on the last node in the cycle so subtyping terminates safely.
                    if let Some(&cycle_tail) = chain.last() {
                        if let SymbolKind::TypeParam { constraint, .. } =
                            &mut self.symbols.get_mut(cycle_tail).kind
                        {
                            *constraint = None;
                        }
                    }
                    break;
                }
                if !visited.insert(curr) {
                    break;
                }
                chain.push(curr);
                on_chain.insert(curr);
                let next_constraint = match self.symbols.get(curr).kind {
                    SymbolKind::TypeParam { constraint, .. } => constraint,
                    _ => None,
                };
                cursor = next_constraint.and_then(|c_ty| match self.types.get(c_ty) {
                    Ty::TypeParam { symbol, .. } if tp_set.contains(symbol) => Some(*symbol),
                    _ => None,
                });
            }
        }
    }

    /// Stage 2.7: validates all recorded Pass 2 generic instantiations and default type parameter bounds.
    fn check_generic_constraints(&mut self) {
        let pending = std::mem::take(&mut self.pending_bound_checks);
        for (owner_name, type_params, arg_tys, span) in pending {
            crate::subtype::check_generic_bounds(
                self.types,
                self.symbols,
                self.prelude,
                self.diagnostics,
                self.file_id,
                &owner_name,
                &type_params,
                &arg_tys,
                span,
            );
        }

        let owners = self.collect_generic_owners();
        for (owner_name, type_params) in owners {
            for (idx, &tp_id) in type_params.iter().enumerate() {
                let (tp_name, tp_span, bound_opt, def_opt) = {
                    let tp_sym = self.symbols.get(tp_id);
                    match tp_sym.kind {
                        SymbolKind::TypeParam {
                            constraint,
                            default,
                            ..
                        } => (tp_sym.name.clone(), tp_sym.span, constraint, default),
                        _ => continue,
                    }
                };
                let (Some(raw_bound), Some(def_ty)) = (bound_opt, def_opt) else {
                    continue;
                };
                if raw_bound.is_dummy()
                    || def_ty.is_dummy()
                    || self.types.is_error(raw_bound)
                    || self.types.is_error(def_ty)
                {
                    continue;
                }
                let mut subst = HashMap::with_capacity(idx + 1);
                for &prev_tp in &type_params[..idx] {
                    if let Some(prev_ty) = self.symbols.get(prev_tp).ty {
                        subst.insert(prev_tp, prev_ty);
                    }
                }
                subst.insert(tp_id, def_ty);
                let bound_ty = substitute_type(self.types, raw_bound, &subst);
                if self.types.is_error(bound_ty) {
                    continue;
                }
                if !crate::subtype::is_assignable(
                    self.types,
                    self.symbols,
                    self.prelude,
                    def_ty,
                    bound_ty,
                ) {
                    let def_str = self.types.format_ty(def_ty, self.symbols);
                    let bound_str = self.types.format_ty(bound_ty, self.symbols);
                    self.diagnostics.push(diagnostic::generic_argument_error(
                        self.file_id,
                        tp_span,
                        format!(
                            "Default type `{}` does not satisfy constraint `{}` for type parameter `{}` of `{}`",
                            def_str, bound_str, tp_name, owner_name
                        ),
                    ));
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Stage 2.2 Helper: Compile-Time Integer Constant Evaluator
    // -------------------------------------------------------------------------

    /// Evaluates a compile-time constant integer expression for array lengths and enum discriminants.
    fn eval_const_int(&mut self, expr: &Expr) -> Result<i128, ConstEvalError> {
        eval_const_int_in_scope(
            self.symbols,
            self.root_scope,
            self.const_exprs,
            None,
            &mut self.const_eval_cache,
            &mut self.const_eval_stack,
            expr,
            0,
            self.options.max_recursion_depth,
        )
    }

    /// Records semantic types (and identifier resolutions) for AST nodes inside a constant integer expression.
    fn record_const_expr_types(&mut self, expr: &Expr, ty: TyId) {
        self.module.set_node_type(expr.id, ty);
        match &expr.kind {
            ExprKind::Ident(ident) => {
                if let Some(sym_id) = self.symbols.lookup(self.root_scope, ident.as_str()) {
                    self.module
                        .set_resolution(expr.id, Resolution::Symbol(sym_id));
                    self.module.set_span_symbol(ident.span, sym_id);
                }
            }
            ExprKind::Parenthesized(inner) | ExprKind::UnaryPrefix { target: inner, .. } => {
                self.record_const_expr_types(inner, ty);
            }
            ExprKind::Binary { left, right, .. } => {
                self.record_const_expr_types(left, ty);
                self.record_const_expr_types(right, ty);
            }
            _ => {}
        }
    }

    // -------------------------------------------------------------------------
    // Stage 2.5: Value-Type Recursion Detection (E2004)
    // -------------------------------------------------------------------------

    /// Checks all `struct` and `enum` declarations for infinite-size inline value recursion.
    fn check_recursive_value_types(&mut self) {
        let value_type_ids: Vec<SymbolId> = self
            .collected
            .ordered_decls
            .iter()
            .copied()
            .filter(|&id| {
                matches!(
                    self.symbols.get(id).kind,
                    SymbolKind::Struct { .. } | SymbolKind::Enum { .. }
                )
            })
            .collect();

        let mut safe_cache: HashSet<(SymbolId, Vec<TyId>)> = HashSet::new();

        for root_sym in value_type_ids {
            let root_args: Vec<TyId> = match &self.symbols.get(root_sym).kind {
                SymbolKind::Struct { type_params, .. } | SymbolKind::Enum { type_params, .. } => {
                    type_params
                        .iter()
                        .filter_map(|&tp_id| self.symbols.get(tp_id).ty)
                        .collect()
                }
                _ => continue,
            };

            let mut active_stack = vec![(root_sym, root_args.clone())];
            let cycle_path = self.find_value_cycle_in_members(
                root_sym,
                &root_args,
                &mut active_stack,
                &mut safe_cache,
            );
            active_stack.pop();

            if let Some(chain) = cycle_path {
                let sym = self.symbols.get(root_sym);
                self.diagnostics.push(diagnostic::recursive_value_type(
                    self.file_id,
                    sym.span,
                    &sym.name,
                    &chain.join(" -> "),
                ));
            } else {
                safe_cache.insert((root_sym, root_args));
            }
        }
    }

    /// Recursively checks non-static `struct` fields or `enum` payloads for inline value cycles.
    fn find_value_cycle_in_members(
        &mut self,
        sym_id: SymbolId,
        type_args: &[TyId],
        active_stack: &mut Vec<(SymbolId, Vec<TyId>)>,
        safe_cache: &mut HashSet<(SymbolId, Vec<TyId>)>,
    ) -> Option<Vec<String>> {
        let (type_params, member_tys) = match &self.symbols.get(sym_id).kind {
            SymbolKind::Struct {
                type_params,
                fields,
                ..
            } => {
                let field_ids = fields.clone();
                let mut tys = Vec::with_capacity(field_ids.len());
                for m_id in field_ids {
                    let m_sym = self.symbols.get(m_id);
                    if let SymbolKind::Field {
                        is_static: false, ..
                    } = m_sym.kind
                    {
                        if let Some(ty) = m_sym.ty {
                            tys.push(ty);
                        }
                    }
                }
                (type_params.clone(), tys)
            }
            SymbolKind::Enum {
                type_params,
                member_scope,
                ..
            } => {
                let mut variants: Vec<(u32, SymbolId)> = self
                    .symbols
                    .scope(*member_scope)
                    .bindings()
                    .values()
                    .copied()
                    .filter_map(|v_id| match &self.symbols.get(v_id).kind {
                        SymbolKind::EnumVariant { variant_index, .. } => {
                            Some((*variant_index, v_id))
                        }
                        _ => None,
                    })
                    .collect();
                variants.sort_by_key(|(idx, _)| *idx);
                let mut tys = Vec::new();
                for (_, v_id) in variants {
                    if let SymbolKind::EnumVariant { payload_types, .. } =
                        &self.symbols.get(v_id).kind
                    {
                        for &(_, ty) in payload_types {
                            tys.push(ty);
                        }
                    }
                }
                (type_params.clone(), tys)
            }
            _ => return None,
        };

        let mut subst = HashMap::with_capacity(type_params.len());
        for (&tp_id, &arg_ty) in type_params.iter().zip(type_args.iter()) {
            subst.insert(tp_id, arg_ty);
        }

        for raw_ty in member_tys {
            let member_ty = if subst.is_empty() {
                raw_ty
            } else {
                substitute_type(self.types, raw_ty, &subst)
            };
            if let Some(chain) = self.check_inline_value_ty(member_ty, active_stack, safe_cache) {
                return Some(chain);
            }
        }

        None
    }

    /// Checks whether an inline-contained type `ty_id` reaches an active value-type cycle.
    fn check_inline_value_ty(
        &mut self,
        ty_id: TyId,
        active_stack: &mut Vec<(SymbolId, Vec<TyId>)>,
        safe_cache: &mut HashSet<(SymbolId, Vec<TyId>)>,
    ) -> Option<Vec<String>> {
        if ty_id.is_dummy() {
            return None;
        }
        let ty = self.types.get(ty_id).clone();
        match ty {
            Ty::FixedArray { elem, .. } => {
                self.check_inline_value_ty(elem, active_stack, safe_cache)
            }
            Ty::Tuple(elems) => {
                for e in elems {
                    if let Some(chain) = self.check_inline_value_ty(e, active_stack, safe_cache) {
                        return Some(chain);
                    }
                }
                None
            }
            Ty::AnonymousStruct { fields, .. } => {
                for f in fields {
                    if let Some(chain) = self.check_inline_value_ty(f.ty, active_stack, safe_cache)
                    {
                        return Some(chain);
                    }
                }
                None
            }
            Ty::Named { symbol, type_args } => {
                let is_value_nominal = matches!(
                    self.symbols.get(symbol).kind,
                    SymbolKind::Struct { .. } | SymbolKind::Enum { .. }
                );
                if !is_value_nominal {
                    return None;
                }

                let key = (symbol, type_args.clone());
                if safe_cache.contains(&key) {
                    return None;
                }

                // Exact `(symbol, type_args)` match on the active stack is a definite infinite cycle.
                if let Some(pos) = active_stack.iter().position(|(prev_sym, prev_args)| {
                    *prev_sym == symbol && prev_args == &type_args
                }) {
                    return Some(self.format_value_cycle(&active_stack[pos..], symbol, &type_args));
                }

                // Detect unbounded polymorphic expansion (e.g. `PolyInf<T> { next: PolyInf<PolyInf<T>> }`)
                // by requiring repeated strictly-increasing argument depth for the same nominal symbol,
                // rather than rejecting finite instantiations like `Option<B>` -> `B` -> `Option<C>`.
                const MAX_POLYMORPHIC_GROWTH_STEPS: usize = 6;
                const MAX_VALUE_TYPE_DEPTH: usize = 128;

                let new_depth = max_args_depth(self.types, &type_args);
                let mut growth_steps = 0usize;
                let mut max_seen_depth: Option<usize> = None;
                let mut first_pos: Option<usize> = None;
                for (idx, (prev_sym, prev_args)) in active_stack.iter().enumerate() {
                    if *prev_sym == symbol {
                        let d = max_args_depth(self.types, prev_args);
                        if first_pos.is_none() {
                            first_pos = Some(idx);
                        }
                        match max_seen_depth {
                            Some(prev_max) if d > prev_max => {
                                growth_steps += 1;
                                max_seen_depth = Some(d);
                            }
                            None => max_seen_depth = Some(d),
                            _ => {}
                        }
                    }
                }
                if let (Some(pos), Some(prev_max)) = (first_pos, max_seen_depth) {
                    if new_depth > prev_max && growth_steps + 1 >= MAX_POLYMORPHIC_GROWTH_STEPS {
                        return Some(self.format_value_cycle(
                            &active_stack[pos..],
                            symbol,
                            &type_args,
                        ));
                    }
                }

                if active_stack.len() >= MAX_VALUE_TYPE_DEPTH {
                    return Some(self.format_value_cycle(active_stack, symbol, &type_args));
                }

                active_stack.push(key.clone());
                let res =
                    self.find_value_cycle_in_members(symbol, &type_args, active_stack, safe_cache);
                active_stack.pop();

                if res.is_none() {
                    safe_cache.insert(key);
                }
                res
            }
            Ty::Primitive(_)
            | Ty::Pointer { .. }
            | Ty::Reference { .. }
            | Ty::Function(_)
            | Ty::TypeParam { .. }
            | Ty::SelfType
            | Ty::IntLiteral(_)
            | Ty::TypeVar(_)
            | Ty::Error => None,
        }
    }

    /// Formats a value-type recursion chain for `E2004` diagnostics.
    fn format_value_cycle(
        &mut self,
        slice: &[(SymbolId, Vec<TyId>)],
        end_sym: SymbolId,
        end_args: &[TyId],
    ) -> Vec<String> {
        let mut names: Vec<String> = slice
            .iter()
            .map(|(s, args)| {
                let ty_disp = self.types.intern_named(*s, args.clone());
                self.types.format_ty(ty_disp, self.symbols)
            })
            .collect();
        let cur_disp = self.types.intern_named(end_sym, end_args.to_vec());
        names.push(self.types.format_ty(cur_disp, self.symbols));
        names
    }

    /// Validates that non-object-safe interfaces do not appear in dynamic declaration type positions.
    fn check_dynamic_interface_object_safety(&mut self, program: &Program) {
        for elem in &program.elements {
            match elem {
                SourceElement::Decl(d) => self.check_decl_object_safety(d),
                SourceElement::Export(exp) => {
                    if let ExportKind::Decl(d) = &exp.kind {
                        self.check_decl_object_safety(d);
                    }
                }
                SourceElement::Stmt(stmt) => match &stmt.kind {
                    StmtKind::Decl(d) => self.check_decl_object_safety(d),
                    StmtKind::Variable(vs) => self.check_var_stmt_object_safety(vs),
                    StmtKind::Using(us) => {
                        if let Some(ty) = &us.ty {
                            self.check_ast_ty_object_safety(ty);
                        }
                    }
                    _ => {}
                },
                SourceElement::Import(_) => {}
            }
        }
    }

    /// Checks dynamic type annotations inside a single top-level declaration for object safety.
    fn check_decl_object_safety(&mut self, decl: &Decl) {
        match &decl.kind {
            DeclKind::Function(func) => {
                self.check_params_object_safety(&func.params.params, func.params.rest.as_ref());
                if let Some(rt) = &func.return_type {
                    self.check_return_ty_object_safety(rt);
                }
            }
            DeclKind::SingleExtern(se) => {
                self.check_params_object_safety(&se.params.params, se.params.rest.as_ref());
                if let Some(ty) = &se.return_type {
                    self.check_ast_ty_object_safety(ty);
                }
            }
            DeclKind::ExternBlock(eb) => {
                for member in &eb.members {
                    match member {
                        ExternMember::Function(ef) => {
                            self.check_params_object_safety(
                                &ef.params.params,
                                ef.params.rest.as_ref(),
                            );
                            if let Some(ty) = &ef.return_type {
                                self.check_ast_ty_object_safety(ty);
                            }
                        }
                        ExternMember::Variable(ev) => {
                            self.check_ast_ty_object_safety(&ev.ty);
                        }
                    }
                }
            }
            DeclKind::Struct(st) => {
                for member in &st.members {
                    match member {
                        StructMember::Field(f) => {
                            if let Some(ty) = &f.ty {
                                self.check_ast_ty_object_safety(ty);
                            }
                        }
                        StructMember::Constructor(c) => {
                            self.check_params_object_safety(
                                &c.params.params,
                                c.params.rest.as_ref(),
                            );
                        }
                        StructMember::Method(m) => {
                            self.check_params_object_safety(
                                &m.params.params,
                                m.params.rest.as_ref(),
                            );
                            if let Some(rt) = &m.return_type {
                                self.check_return_ty_object_safety(rt);
                            }
                        }
                    }
                }
            }
            DeclKind::Class(cls) => {
                for member in &cls.members {
                    match member {
                        ClassMember::Field(f) => {
                            if let Some(ty) = &f.ty {
                                self.check_ast_ty_object_safety(ty);
                            }
                        }
                        ClassMember::Constructor(c) => {
                            self.check_params_object_safety(
                                &c.params.params,
                                c.params.rest.as_ref(),
                            );
                        }
                        ClassMember::Method(m) => {
                            self.check_params_object_safety(
                                &m.params.params,
                                m.params.rest.as_ref(),
                            );
                            if let Some(rt) = &m.return_type {
                                self.check_return_ty_object_safety(rt);
                            }
                        }
                        ClassMember::GetterSetter(gs) => {
                            self.check_params_object_safety(
                                &gs.params.params,
                                gs.params.rest.as_ref(),
                            );
                            if let Some(ty) = &gs.return_type {
                                self.check_ast_ty_object_safety(ty);
                            }
                        }
                    }
                }
            }
            DeclKind::Interface(iface) => {
                for member in &iface.members {
                    match member {
                        InterfaceMember::Property(prop) => {
                            self.check_ast_ty_object_safety(&prop.ty);
                        }
                        InterfaceMember::Method(m) => {
                            self.check_params_object_safety(
                                &m.params.params,
                                m.params.rest.as_ref(),
                            );
                            self.check_return_ty_object_safety(&m.return_type);
                        }
                        InterfaceMember::Index(idx) => {
                            self.check_ast_ty_object_safety(&idx.value_type);
                        }
                    }
                }
            }
            DeclKind::Enum(en) => {
                for variant in &en.variants {
                    if let EnumVariant::Tuple { payload, .. } = variant {
                        for field in payload {
                            self.check_ast_ty_object_safety(&field.ty);
                        }
                    }
                }
            }
            DeclKind::Variable(vs) => self.check_var_stmt_object_safety(vs),
            DeclKind::Using(us) => {
                if let Some(ty) = &us.ty {
                    self.check_ast_ty_object_safety(ty);
                }
            }
            DeclKind::TypeAlias(_) | DeclKind::Error => {}
        }
    }

    /// Checks variable statement type annotations for dynamic interface object safety.
    fn check_var_stmt_object_safety(&mut self, vs: &VariableStmt) {
        for vd in &vs.declarations {
            if let Some(ty) = &vd.ty {
                self.check_ast_ty_object_safety(ty);
            }
        }
    }

    /// Checks parameter and rest-parameter type annotations for dynamic interface object safety.
    fn check_params_object_safety(&mut self, params: &[Parameter], rest: Option<&RestParameter>) {
        for p in params {
            if let Some(ty) = &p.ty {
                self.check_ast_ty_object_safety(ty);
            }
        }
        if let Some(r) = rest {
            if let Some(ty) = &r.ty {
                self.check_ast_ty_object_safety(ty);
            }
        }
    }

    /// Checks a return type or type-predicate annotation for dynamic interface object safety.
    fn check_return_ty_object_safety(&mut self, rt: &ReturnType) {
        match rt {
            ReturnType::Type(ty) => self.check_ast_ty_object_safety(ty),
            ReturnType::Predicate(pred) => self.check_ast_ty_object_safety(&pred.ty),
        }
    }

    /// Checks the resolved semantic type recorded for `ast_ty` against object safety rules.
    fn check_ast_ty_object_safety(&mut self, ast_ty: &Type) {
        if let Some(ty_id) = self.module.node_type(ast_ty.id) {
            check_object_safe_type(
                self.types,
                self.symbols,
                self.diagnostics,
                self.file_id,
                ty_id,
                ast_ty.span,
            );
        }
    }
}

/// Substitutes generic [`SymbolKind::TypeParam`] occurrences inside `ty_id` according to `subst`.
pub(crate) fn substitute_type(
    types: &mut TypeInterner,
    ty_id: TyId,
    subst: &HashMap<SymbolId, TyId>,
) -> TyId {
    substitute_type_with_self(types, ty_id, subst, None)
}

/// Substitutes [`SymbolKind::TypeParam`] entries and optional [`Ty::SelfType`] inside `ty_id`.
pub(crate) fn substitute_type_with_self(
    types: &mut TypeInterner,
    ty_id: TyId,
    subst: &HashMap<SymbolId, TyId>,
    self_replacement: Option<TyId>,
) -> TyId {
    substitute_type_with_self_inner(
        types,
        ty_id,
        subst,
        self_replacement,
        0,
        crate::DEFAULT_MAX_RECURSION_DEPTH,
    )
}

/// Depth-guarded recursive helper backing [`substitute_type_with_self`].
fn substitute_type_with_self_inner(
    types: &mut TypeInterner,
    ty_id: TyId,
    subst: &HashMap<SymbolId, TyId>,
    self_replacement: Option<TyId>,
    depth: usize,
    max_depth: usize,
) -> TyId {
    if ty_id.is_dummy() || (subst.is_empty() && self_replacement.is_none()) {
        return ty_id;
    }
    if depth >= max_depth {
        return types.error();
    }
    let next_depth = depth + 1;
    let ty = types.get(ty_id).clone();
    match ty {
        Ty::TypeParam { symbol, .. } => subst.get(&symbol).copied().unwrap_or(ty_id),
        Ty::SelfType => self_replacement.unwrap_or(ty_id),
        Ty::Pointer { is_const, elem } => {
            let new_elem = substitute_type_with_self_inner(
                types,
                elem,
                subst,
                self_replacement,
                next_depth,
                max_depth,
            );
            if new_elem == elem {
                ty_id
            } else {
                types.intern_pointer(new_elem, is_const)
            }
        }
        Ty::Reference { is_const, elem } => {
            let new_elem = substitute_type_with_self_inner(
                types,
                elem,
                subst,
                self_replacement,
                next_depth,
                max_depth,
            );
            if new_elem == elem {
                ty_id
            } else {
                types.intern_reference(new_elem, is_const)
            }
        }
        Ty::FixedArray { elem, len } => {
            let new_elem = substitute_type_with_self_inner(
                types,
                elem,
                subst,
                self_replacement,
                next_depth,
                max_depth,
            );
            if new_elem == elem {
                ty_id
            } else {
                types.intern_fixed_array(new_elem, len)
            }
        }
        Ty::Tuple(elems) => {
            let mut changed = false;
            let new_elems: Vec<TyId> = elems
                .into_iter()
                .map(|e| {
                    let ne = substitute_type_with_self_inner(
                        types,
                        e,
                        subst,
                        self_replacement,
                        next_depth,
                        max_depth,
                    );
                    if ne != e {
                        changed = true;
                    }
                    ne
                })
                .collect();
            if changed {
                types.intern_tuple(new_elems)
            } else {
                ty_id
            }
        }
        Ty::AnonymousStruct { fields, methods } => {
            let mut changed = false;
            let new_fields: Vec<AnonFieldTy> = fields
                .into_iter()
                .map(|mut f| {
                    let nt = substitute_type_with_self_inner(
                        types,
                        f.ty,
                        subst,
                        self_replacement,
                        next_depth,
                        max_depth,
                    );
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
                    let ns = substitute_type_with_self_inner(
                        types,
                        m.sig,
                        subst,
                        self_replacement,
                        next_depth,
                        max_depth,
                    );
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
                ty_id
            }
        }
        Ty::Function(mut func) => {
            let mut changed = false;
            for p in &mut func.params {
                let nt = substitute_type_with_self_inner(
                    types,
                    p.ty,
                    subst,
                    self_replacement,
                    next_depth,
                    max_depth,
                );
                if nt != p.ty {
                    changed = true;
                    p.ty = nt;
                }
            }
            let nret = substitute_type_with_self_inner(
                types,
                func.ret,
                subst,
                self_replacement,
                next_depth,
                max_depth,
            );
            if nret != func.ret {
                changed = true;
                func.ret = nret;
            }
            if let Some(pred) = &mut func.type_predicate {
                let ntarget = substitute_type_with_self_inner(
                    types,
                    pred.target_ty,
                    subst,
                    self_replacement,
                    next_depth,
                    max_depth,
                );
                if ntarget != pred.target_ty {
                    changed = true;
                    pred.target_ty = ntarget;
                }
            }
            if changed {
                types.intern_function(func)
            } else {
                ty_id
            }
        }
        Ty::Named { symbol, type_args } => {
            let mut changed = false;
            let new_args: Vec<TyId> = type_args
                .into_iter()
                .map(|a| {
                    let na = substitute_type_with_self_inner(
                        types,
                        a,
                        subst,
                        self_replacement,
                        next_depth,
                        max_depth,
                    );
                    if na != a {
                        changed = true;
                    }
                    na
                })
                .collect();
            if changed {
                types.intern_named(symbol, new_args)
            } else {
                ty_id
            }
        }
        Ty::Primitive(_) | Ty::IntLiteral(_) | Ty::TypeVar(_) | Ty::Error => ty_id,
    }
}

/// Returns the maximum nesting depth among a slice of generic type arguments.
fn max_args_depth(types: &TypeInterner, args: &[TyId]) -> usize {
    args.iter()
        .map(|&a| ty_depth(types, a, 0))
        .max()
        .unwrap_or(0)
}

/// Computes the structural nesting depth of a value type for polymorphic recursion detection.
fn ty_depth(types: &TypeInterner, ty_id: TyId, depth: usize) -> usize {
    if ty_id.is_dummy() || depth >= 64 {
        return 0;
    }
    match types.get(ty_id) {
        Ty::Pointer { elem, .. } | Ty::Reference { elem, .. } | Ty::FixedArray { elem, .. } => {
            1 + ty_depth(types, *elem, depth + 1)
        }
        Ty::Tuple(elems) => {
            1 + elems
                .iter()
                .map(|&e| ty_depth(types, e, depth + 1))
                .max()
                .unwrap_or(0)
        }
        Ty::AnonymousStruct { fields, .. } => {
            1 + fields
                .iter()
                .map(|f| ty_depth(types, f.ty, depth + 1))
                .max()
                .unwrap_or(0)
        }
        Ty::Named { type_args, .. } => {
            1 + type_args
                .iter()
                .map(|&a| ty_depth(types, a, depth + 1))
                .max()
                .unwrap_or(0)
        }
        _ => 1,
    }
}

/// Returns the inclusive `(min, max)` integer bounds for `prim` under `pointer_width`.
pub(crate) fn int_range(prim: PrimitiveTy, pointer_width: PointerWidth) -> (i128, i128) {
    match prim {
        PrimitiveTy::I8 => (i8::MIN as i128, i8::MAX as i128),
        PrimitiveTy::I16 => (i16::MIN as i128, i16::MAX as i128),
        PrimitiveTy::I32 => (i32::MIN as i128, i32::MAX as i128),
        PrimitiveTy::I64 => (i64::MIN as i128, i64::MAX as i128),
        PrimitiveTy::Isize => match pointer_width {
            PointerWidth::Bits32 => (i32::MIN as i128, i32::MAX as i128),
            PointerWidth::Bits64 => (i64::MIN as i128, i64::MAX as i128),
        },
        PrimitiveTy::U8 => (0, u8::MAX as i128),
        PrimitiveTy::U16 => (0, u16::MAX as i128),
        PrimitiveTy::U32 => (0, u32::MAX as i128),
        PrimitiveTy::U64 => (0, u64::MAX as i128),
        PrimitiveTy::Usize => match pointer_width {
            PointerWidth::Bits32 => (0, u32::MAX as i128),
            PointerWidth::Bits64 => (0, u64::MAX as i128),
        },
        _ => (i32::MIN as i128, i32::MAX as i128),
    }
}

/// Evaluates a compile-time constant integer expression starting from `scope` with cycle and depth guards.
#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_const_int_in_scope<'a>(
    symbols: &SymbolTable,
    scope: ScopeId,
    global_const_exprs: &HashMap<SymbolId, &'a Expr>,
    local_const_exprs: Option<&HashMap<SymbolId, &'a Expr>>,
    cache: &mut HashMap<SymbolId, Result<i128, ConstEvalError>>,
    stack: &mut Vec<SymbolId>,
    expr: &Expr,
    depth: usize,
    max_depth: usize,
) -> Result<i128, ConstEvalError> {
    if depth >= max_depth {
        return Err(ConstEvalError::LimitExceeded);
    }
    match &expr.kind {
        ExprKind::Literal(lit) => match &lit.kind {
            LiteralKind::Integer(int_lit) => Ok(int_lit.value as i128),
            _ => Err(ConstEvalError::NonConstant),
        },
        ExprKind::Parenthesized(inner) => eval_const_int_in_scope(
            symbols,
            scope,
            global_const_exprs,
            local_const_exprs,
            cache,
            stack,
            inner,
            depth + 1,
            max_depth,
        ),
        ExprKind::UnaryPrefix { op, target } => {
            let val = eval_const_int_in_scope(
                symbols,
                scope,
                global_const_exprs,
                local_const_exprs,
                cache,
                stack,
                target,
                depth + 1,
                max_depth,
            )?;
            match op {
                PrefixUnaryOp::Plus => Ok(val),
                PrefixUnaryOp::Minus => val.checked_neg().ok_or(ConstEvalError::Overflow),
                PrefixUnaryOp::BitNot => Ok(!val),
                _ => Err(ConstEvalError::NonConstant),
            }
        }
        ExprKind::Binary { op, left, right } => {
            let l = eval_const_int_in_scope(
                symbols,
                scope,
                global_const_exprs,
                local_const_exprs,
                cache,
                stack,
                left,
                depth + 1,
                max_depth,
            )?;
            let r = eval_const_int_in_scope(
                symbols,
                scope,
                global_const_exprs,
                local_const_exprs,
                cache,
                stack,
                right,
                depth + 1,
                max_depth,
            )?;
            match op {
                BinaryOp::Add => l.checked_add(r).ok_or(ConstEvalError::Overflow),
                BinaryOp::Sub => l.checked_sub(r).ok_or(ConstEvalError::Overflow),
                BinaryOp::Mul => l.checked_mul(r).ok_or(ConstEvalError::Overflow),
                BinaryOp::Div => {
                    if r == 0 {
                        Err(ConstEvalError::DivByZero)
                    } else {
                        l.checked_div(r).ok_or(ConstEvalError::Overflow)
                    }
                }
                BinaryOp::Rem => {
                    if r == 0 {
                        Err(ConstEvalError::DivByZero)
                    } else {
                        l.checked_rem(r).ok_or(ConstEvalError::Overflow)
                    }
                }
                BinaryOp::Pow => {
                    let exp = u32::try_from(r).map_err(|_| ConstEvalError::Overflow)?;
                    l.checked_pow(exp).ok_or(ConstEvalError::Overflow)
                }
                BinaryOp::BitAnd => Ok(l & r),
                BinaryOp::BitOr => Ok(l | r),
                BinaryOp::BitXor => Ok(l ^ r),
                BinaryOp::Shl => {
                    let shift = u32::try_from(r).map_err(|_| ConstEvalError::Overflow)?;
                    if shift >= 128 {
                        Err(ConstEvalError::Overflow)
                    } else {
                        Ok(l.wrapping_shl(shift))
                    }
                }
                BinaryOp::Shr => {
                    let shift = u32::try_from(r).map_err(|_| ConstEvalError::Overflow)?;
                    if shift >= 128 {
                        Err(ConstEvalError::Overflow)
                    } else {
                        Ok(l.wrapping_shr(shift))
                    }
                }
                BinaryOp::Ushr => {
                    let shift = u32::try_from(r).map_err(|_| ConstEvalError::Overflow)?;
                    if shift >= 128 {
                        Err(ConstEvalError::Overflow)
                    } else {
                        Ok(((l as u128).wrapping_shr(shift)) as i128)
                    }
                }
                _ => Err(ConstEvalError::NonConstant),
            }
        }
        ExprKind::Ident(ident) => {
            let sym_id = if local_const_exprs.is_some() {
                symbols.lookup(scope, ident.as_str())
            } else {
                symbols.lookup_local(scope, ident.as_str())
            }
            .ok_or(ConstEvalError::NonConstant)?;
            let is_const = match symbols.get(sym_id).kind {
                SymbolKind::Variable {
                    binding: crate::symbol::BindingKind::Const,
                    is_global,
                } => local_const_exprs.is_some() || is_global,
                _ => false,
            };
            if !is_const {
                return Err(ConstEvalError::NonConstant);
            }
            if let Some(&cached) = cache.get(&sym_id) {
                return cached;
            }
            if stack.contains(&sym_id) {
                return Err(ConstEvalError::Cycle);
            }
            let init_expr = local_const_exprs
                .and_then(|m| m.get(&sym_id).copied())
                .or_else(|| global_const_exprs.get(&sym_id).copied())
                .ok_or(ConstEvalError::NonConstant)?;
            stack.push(sym_id);
            let res = eval_const_int_in_scope(
                symbols,
                scope,
                global_const_exprs,
                local_const_exprs,
                cache,
                stack,
                init_expr,
                depth + 1,
                max_depth,
            );
            stack.pop();
            cache.insert(sym_id, res);
            res
        }
        ExprKind::Member {
            target,
            property: incolith_ast::MemberProperty::Ident(member_ident),
            is_optional: false,
        } => {
            let ExprKind::Ident(ns_ident) = &target.kind else {
                return Err(ConstEvalError::NonConstant);
            };
            let ns_sym = if local_const_exprs.is_some() {
                symbols.lookup(scope, ns_ident.as_str())
            } else {
                symbols.lookup_local(scope, ns_ident.as_str())
            }
            .ok_or(ConstEvalError::NonConstant)?;
            let SymbolKind::ModuleNamespace { export_scope, .. } = symbols.get(ns_sym).kind else {
                return Err(ConstEvalError::NonConstant);
            };
            let sym_id = symbols
                .lookup_local(export_scope, member_ident.as_str())
                .ok_or(ConstEvalError::NonConstant)?;
            cache
                .get(&sym_id)
                .copied()
                .ok_or(ConstEvalError::NonConstant)?
        }
        _ => Err(ConstEvalError::NonConstant),
    }
}

/// Returns `true` if `ty_id` references any type parameter symbol contained in `forbidden`.
fn ty_references_any_type_param(
    types: &TypeInterner,
    ty_id: TyId,
    forbidden: &HashSet<SymbolId>,
) -> bool {
    if ty_id.is_dummy() || forbidden.is_empty() {
        return false;
    }
    match types.get(ty_id) {
        Ty::TypeParam { symbol, .. } => forbidden.contains(symbol),
        Ty::Pointer { elem, .. } | Ty::Reference { elem, .. } | Ty::FixedArray { elem, .. } => {
            ty_references_any_type_param(types, *elem, forbidden)
        }
        Ty::Tuple(elems) => elems
            .iter()
            .any(|&e| ty_references_any_type_param(types, e, forbidden)),
        Ty::AnonymousStruct { fields, methods } => {
            fields
                .iter()
                .any(|f| ty_references_any_type_param(types, f.ty, forbidden))
                || methods
                    .iter()
                    .any(|m| ty_references_any_type_param(types, m.sig, forbidden))
        }
        Ty::Function(func) => {
            func.params
                .iter()
                .any(|p| ty_references_any_type_param(types, p.ty, forbidden))
                || ty_references_any_type_param(types, func.ret, forbidden)
                || func
                    .type_predicate
                    .as_ref()
                    .is_some_and(|p| ty_references_any_type_param(types, p.target_ty, forbidden))
        }
        Ty::Named { type_args, .. } => type_args
            .iter()
            .any(|&a| ty_references_any_type_param(types, a, forbidden)),
        Ty::Primitive(_) | Ty::SelfType | Ty::IntLiteral(_) | Ty::TypeVar(_) | Ty::Error => false,
    }
}
