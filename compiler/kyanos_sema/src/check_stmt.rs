// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Pass 3 (statements & declarations): control flow checking, local bindings,
//! non-recursive return-type inference, and on-demand DFS body resolution.

use std::collections::{HashMap, HashSet};

use kyanos_ast::{
    AccessorKind, BindingTarget, Block, ClassMember, Decl, DeclKind, ExportKind, Expr, ForInit,
    ForIterationKind, ForStmt, NodeId, Parameter, Pattern, PatternKind, Program, SourceElement,
    Span, Stmt, StmtKind, StructMember, TuplePatternElement, VarModifier, VariableDecl,
    VariableStmt,
};
use kyanos_diag::{DiagnosticBag, FileId};

use crate::collect::CollectedModule;
use crate::diagnostic;
use crate::infer::InferContext;
use crate::model::{CaptureInfo, ModuleSema, SemanticModel};
use crate::prelude::PreludeSymbols;
use crate::resolve::{resolve_type_in_scope, OwnerTypeCtx, ResolvedModule};
use crate::subtype;
use crate::symbol::{
    BindingKind, ModuleId, ScopeId, ScopeKind, Symbol, SymbolId, SymbolKind, SymbolTable,
    Visibility,
};
use crate::types::{PrimitiveTy, Ty, TyId, TypeInterner};
use crate::SemaErrorCode;
use crate::SemaOptions;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CheckState {
    Unchecked,
    InProgress,
    Done,
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct OwnerTypeInfo {
    pub owner_sym: SymbolId,
    pub self_ty: TyId,
    pub base_class: Option<TyId>,
    pub is_struct: bool,
    pub is_static: bool,
    pub is_constructor: bool,
}

#[derive(Debug, Clone)]
pub(crate) enum ReturnMode {
    Explicit {
        expected: TyId,
        disallow_value: bool,
    },
    Infer {
        inferred: Option<TyId>,
    },
    TopLevel,
}

#[derive(Debug, Clone)]
pub(crate) struct ActiveLabel {
    pub name: String,
    pub is_loop: bool,
    pub span: Span,
}

/// Tracks lexical captures collected while checking a single arrow-function body.
#[derive(Debug, Default)]
pub(crate) struct ClosureFrame {
    pub body_scope: ScopeId,
    pub captures: Vec<CaptureInfo>,
    pub captured_locals: HashSet<SymbolId>,
    pub captured_this: bool,
    pub in_struct_method: bool,
}

pub(crate) struct FnCheckState {
    pub infer: InferContext,
    pub current_scope: ScopeId,
    pub owner_type: Option<OwnerTypeInfo>,
    pub owner_ctx: Option<OwnerTypeCtx>,
    pub ret_mode: ReturnMode,
    pub loop_depth: usize,
    pub labels: Vec<ActiveLabel>,
    pub in_default_arg: bool,
    pub forbidden_default_params: HashSet<String>,
    pub closure_stack: Vec<ClosureFrame>,
    pub is_async: bool,
    pub defer_depth: usize,
    pub defer_loop_base: usize,
    pub defer_label_base: usize,
}

impl FnCheckState {
    /// Creates a top-level checking state bound to `root_scope`.
    fn top_level(root_scope: ScopeId) -> Self {
        Self {
            infer: InferContext::new(),
            current_scope: root_scope,
            owner_type: None,
            owner_ctx: None,
            ret_mode: ReturnMode::TopLevel,
            loop_depth: 0,
            labels: Vec::new(),
            in_default_arg: false,
            forbidden_default_params: HashSet::new(),
            closure_stack: Vec::new(),
            is_async: false,
            defer_depth: 0,
            defer_loop_base: 0,
            defer_label_base: 0,
        }
    }

    /// Returns `true` when currently checking inside at least one arrow function / closure.
    #[inline]
    pub fn in_closure(&self) -> bool {
        !self.closure_stack.is_empty()
    }

    /// Returns `true` when currently checking inside a closure nested within a `struct` instance method.
    #[inline]
    pub fn in_struct_closure(&self) -> bool {
        self.closure_stack.iter().any(|f| f.in_struct_method)
    }
}

#[derive(Clone, Copy)]
pub(crate) struct FnBodyEntry<'ast> {
    pub sym_id: SymbolId,
    pub params: &'ast [Parameter],
    pub body: &'ast Block,
    pub body_scope: ScopeId,
    pub owner_type: Option<OwnerTypeInfo>,
    pub owner_ctx: Option<OwnerTypeCtx>,
    pub disallow_return_value: bool,
    pub is_getter: bool,
    pub is_async: bool,
}

#[derive(Clone, Copy)]
pub(crate) struct FieldInitEntry<'ast> {
    pub expr: &'ast Expr,
    pub scope: ScopeId,
    pub owner_ctx: Option<OwnerTypeCtx>,
}

#[derive(Clone, Copy)]
pub(crate) struct TopLevelVarInit<'ast> {
    pub decl: &'ast VariableDecl,
    pub modifier: VarModifier,
}

/// Executes Pass 3 over `program`, performing bidirectional type inference and statement checks.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_module<'ast>(
    model: &mut SemanticModel,
    diagnostics: &mut DiagnosticBag,
    module_id: ModuleId,
    file_id: FileId,
    program: &'ast Program,
    collected: &CollectedModule,
    resolved: &ResolvedModule<'ast>,
    options: SemaOptions,
) {
    let Some((types, symbols, prelude, module)) = model.split_mut_with_module(module_id) else {
        return;
    };
    let root_scope = module.root_scope;

    let mut checker = Pass3Checker {
        types,
        symbols,
        prelude,
        module,
        diagnostics,
        const_exprs: &resolved.const_exprs,
        options,
        file_id,
        root_scope,
        fn_decls: HashMap::new(),
        ordered_fns: Vec::new(),
        field_inits: HashMap::new(),
        ordered_field_inits: Vec::new(),
        struct_default_fields: HashMap::new(),
        top_level_var_inits: HashMap::new(),
        top_level_using_inits: HashMap::new(),
        local_const_exprs: HashMap::new(),
        fn_states: HashMap::new(),
        init_states: HashMap::new(),
        state: FnCheckState::top_level(root_scope),
        recursion_depth: 0,
    };

    checker.index_program(program, collected);
    checker.run(program, collected);
}

/// Stateful Pass 3 driver that orchestrates bidirectional local type inference,
/// statement/expression checking, and on-demand DFS resolution for callables,
/// field initializers, and top-level bindings within a single module.
pub(crate) struct Pass3Checker<'a, 'ast> {
    pub(crate) types: &'a mut TypeInterner,
    pub(crate) symbols: &'a mut SymbolTable,
    pub(crate) prelude: &'a PreludeSymbols,
    pub(crate) module: &'a mut ModuleSema,
    pub(crate) diagnostics: &'a mut DiagnosticBag,
    pub(crate) const_exprs: &'a HashMap<SymbolId, &'ast Expr>,
    pub(crate) options: SemaOptions,
    pub(crate) file_id: FileId,
    pub(crate) root_scope: ScopeId,
    pub(crate) fn_decls: HashMap<SymbolId, FnBodyEntry<'ast>>,
    pub(crate) ordered_fns: Vec<SymbolId>,
    pub(crate) field_inits: HashMap<SymbolId, FieldInitEntry<'ast>>,
    pub(crate) ordered_field_inits: Vec<SymbolId>,
    pub(crate) struct_default_fields: HashMap<SymbolId, HashSet<String>>,
    pub(crate) top_level_var_inits: HashMap<SymbolId, TopLevelVarInit<'ast>>,
    pub(crate) top_level_using_inits: HashMap<SymbolId, &'ast kyanos_ast::UsingStmt>,
    pub(crate) local_const_exprs: HashMap<SymbolId, &'ast Expr>,
    pub(crate) fn_states: HashMap<SymbolId, CheckState>,
    pub(crate) init_states: HashMap<SymbolId, CheckState>,
    pub(crate) state: FnCheckState,
    pub(crate) recursion_depth: usize,
}

impl<'a, 'ast> Pass3Checker<'a, 'ast> {
    /// Increments the recursion guard counter, emitting `E5004` if `max_recursion_depth` is reached.
    #[inline]
    pub(crate) fn enter_recursion(&mut self, span: Span, context: &str) -> bool {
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
    pub(crate) fn leave_recursion(&mut self) {
        self.recursion_depth = self.recursion_depth.saturating_sub(1);
    }

    /// Indexes all callables, field initializers, struct defaults, and top-level vars in `program`.
    fn index_program(&mut self, program: &'ast Program, collected: &CollectedModule) {
        for elem in &program.elements {
            match elem {
                SourceElement::Decl(d) => self.index_decl(d, collected),
                SourceElement::Export(exp) => {
                    if let ExportKind::Decl(d) = &exp.kind {
                        self.index_decl(d, collected);
                    }
                }
                SourceElement::Stmt(stmt) => match &stmt.kind {
                    StmtKind::Decl(d) => self.index_decl(d, collected),
                    StmtKind::Variable(vs) => self.index_top_level_var_stmt(vs),
                    StmtKind::Using(us) => self.index_top_level_using(us),
                    _ => {}
                },
                SourceElement::Import(_) => {}
            }
        }
    }

    /// Indexes a single top-level declaration into Pass 3 lookup tables.
    fn index_decl(&mut self, decl: &'ast Decl, collected: &CollectedModule) {
        match &decl.kind {
            DeclKind::Function(func) => {
                if let (Some(&fn_id), Some(body)) =
                    (collected.decl_symbols.get(&decl.id), func.body.as_ref())
                {
                    let body_scope = match self.symbols.get(fn_id).kind {
                        SymbolKind::Function { body_scope, .. } => {
                            body_scope.unwrap_or(self.root_scope)
                        }
                        _ => self.root_scope,
                    };
                    self.register_fn_entry(FnBodyEntry {
                        sym_id: fn_id,
                        params: &func.params.params,
                        body,
                        body_scope,
                        owner_type: None,
                        owner_ctx: None,
                        disallow_return_value: false,
                        is_getter: false,
                        is_async: func.is_async,
                    });
                }
            }
            DeclKind::SingleExtern(se) => {
                if let (Some(&fn_id), Some(body)) =
                    (collected.decl_symbols.get(&decl.id), se.body.as_ref())
                {
                    let body_scope = match self.symbols.get(fn_id).kind {
                        SymbolKind::Function { body_scope, .. } => {
                            body_scope.unwrap_or(self.root_scope)
                        }
                        _ => self.root_scope,
                    };
                    self.register_fn_entry(FnBodyEntry {
                        sym_id: fn_id,
                        params: &se.params.params,
                        body,
                        body_scope,
                        owner_type: None,
                        owner_ctx: None,
                        disallow_return_value: false,
                        is_getter: false,
                        is_async: false,
                    });
                }
            }
            DeclKind::Struct(st) => {
                let Some(&struct_id) = collected.decl_symbols.get(&decl.id) else {
                    return;
                };
                let self_ty = self
                    .symbols
                    .get(struct_id)
                    .ty
                    .unwrap_or_else(|| self.types.error());
                let owner_ctx = Some(OwnerTypeCtx {
                    is_interface: false,
                    self_ty,
                });
                let tp_scope = collected
                    .type_param_scopes
                    .get(&struct_id)
                    .copied()
                    .unwrap_or(self.root_scope);
                let mut defaults = HashSet::new();

                for member in &st.members {
                    match member {
                        StructMember::Field(field) => {
                            if !field.is_static && field.init.is_some() {
                                defaults.insert(field.name.as_str().to_string());
                            }
                            if let (Some(&field_id), Some(init_expr)) = (
                                collected.member_symbols.get(&field.span),
                                field.init.as_ref(),
                            ) {
                                self.field_inits.insert(
                                    field_id,
                                    FieldInitEntry {
                                        expr: init_expr,
                                        scope: tp_scope,
                                        owner_ctx,
                                    },
                                );
                                self.ordered_field_inits.push(field_id);
                                self.init_states.insert(field_id, CheckState::Unchecked);
                            }
                        }
                        StructMember::Constructor(ctor) => {
                            if let Some(&ctor_id) = collected.member_symbols.get(&ctor.span) {
                                let body_scope = match self.symbols.get(ctor_id).kind {
                                    SymbolKind::Constructor { body_scope, .. } => {
                                        body_scope.unwrap_or(tp_scope)
                                    }
                                    _ => tp_scope,
                                };
                                self.register_fn_entry(FnBodyEntry {
                                    sym_id: ctor_id,
                                    params: &ctor.params.params,
                                    body: &ctor.body,
                                    body_scope,
                                    owner_type: Some(OwnerTypeInfo {
                                        owner_sym: struct_id,
                                        self_ty,
                                        base_class: None,
                                        is_struct: true,
                                        is_static: false,
                                        is_constructor: true,
                                    }),
                                    owner_ctx,
                                    disallow_return_value: true,
                                    is_getter: false,
                                    is_async: false,
                                });
                            }
                        }
                        StructMember::Method(method) => {
                            if let Some(&m_id) = collected.member_symbols.get(&method.span) {
                                let body_scope = match self.symbols.get(m_id).kind {
                                    SymbolKind::Method { body_scope, .. } => {
                                        body_scope.unwrap_or(tp_scope)
                                    }
                                    _ => tp_scope,
                                };
                                self.register_fn_entry(FnBodyEntry {
                                    sym_id: m_id,
                                    params: &method.params.params,
                                    body: &method.body,
                                    body_scope,
                                    owner_type: Some(OwnerTypeInfo {
                                        owner_sym: struct_id,
                                        self_ty,
                                        base_class: None,
                                        is_struct: true,
                                        is_static: method.is_static,
                                        is_constructor: false,
                                    }),
                                    owner_ctx,
                                    disallow_return_value: false,
                                    is_getter: false,
                                    is_async: method.is_async,
                                });
                            }
                        }
                    }
                }
                self.struct_default_fields.insert(struct_id, defaults);
            }
            DeclKind::Class(cls) => {
                let Some(&class_id) = collected.decl_symbols.get(&decl.id) else {
                    return;
                };
                let (self_ty, base_class) = {
                    let sym = self.symbols.get(class_id);
                    let self_ty = sym.ty.unwrap_or_else(|| self.types.error());
                    let base_class = match &sym.kind {
                        SymbolKind::Class { base_class, .. } => *base_class,
                        _ => None,
                    };
                    (self_ty, base_class)
                };
                let owner_ctx = Some(OwnerTypeCtx {
                    is_interface: false,
                    self_ty,
                });
                let tp_scope = collected
                    .type_param_scopes
                    .get(&class_id)
                    .copied()
                    .unwrap_or(self.root_scope);

                for member in &cls.members {
                    match member {
                        ClassMember::Field(field) => {
                            if let (Some(&field_id), Some(init_expr)) = (
                                collected.member_symbols.get(&field.span),
                                field.init.as_ref(),
                            ) {
                                self.field_inits.insert(
                                    field_id,
                                    FieldInitEntry {
                                        expr: init_expr,
                                        scope: tp_scope,
                                        owner_ctx,
                                    },
                                );
                                self.ordered_field_inits.push(field_id);
                                self.init_states.insert(field_id, CheckState::Unchecked);
                            }
                        }
                        ClassMember::Constructor(ctor) => {
                            if let Some(&ctor_id) = collected.member_symbols.get(&ctor.span) {
                                let body_scope = match self.symbols.get(ctor_id).kind {
                                    SymbolKind::Constructor { body_scope, .. } => {
                                        body_scope.unwrap_or(tp_scope)
                                    }
                                    _ => tp_scope,
                                };
                                self.register_fn_entry(FnBodyEntry {
                                    sym_id: ctor_id,
                                    params: &ctor.params.params,
                                    body: &ctor.body,
                                    body_scope,
                                    owner_type: Some(OwnerTypeInfo {
                                        owner_sym: class_id,
                                        self_ty,
                                        base_class,
                                        is_struct: false,
                                        is_static: false,
                                        is_constructor: true,
                                    }),
                                    owner_ctx,
                                    disallow_return_value: true,
                                    is_getter: false,
                                    is_async: false,
                                });
                            }
                        }
                        ClassMember::Method(method) => {
                            if let Some(&m_id) = collected.member_symbols.get(&method.span) {
                                let body_scope = match self.symbols.get(m_id).kind {
                                    SymbolKind::Method { body_scope, .. } => {
                                        body_scope.unwrap_or(tp_scope)
                                    }
                                    _ => tp_scope,
                                };
                                self.register_fn_entry(FnBodyEntry {
                                    sym_id: m_id,
                                    params: &method.params.params,
                                    body: &method.body,
                                    body_scope,
                                    owner_type: Some(OwnerTypeInfo {
                                        owner_sym: class_id,
                                        self_ty,
                                        base_class,
                                        is_struct: false,
                                        is_static: method.is_static,
                                        is_constructor: false,
                                    }),
                                    owner_ctx,
                                    disallow_return_value: false,
                                    is_getter: false,
                                    is_async: method.is_async,
                                });
                            }
                        }
                        ClassMember::GetterSetter(gs) => {
                            if let Some(&func_id) = collected.member_symbols.get(&gs.span) {
                                let body_scope = match self.symbols.get(func_id).kind {
                                    SymbolKind::AccessorFunc { body_scope, .. } => {
                                        body_scope.unwrap_or(tp_scope)
                                    }
                                    _ => tp_scope,
                                };
                                self.register_fn_entry(FnBodyEntry {
                                    sym_id: func_id,
                                    params: &gs.params.params,
                                    body: &gs.body,
                                    body_scope,
                                    owner_type: Some(OwnerTypeInfo {
                                        owner_sym: class_id,
                                        self_ty,
                                        base_class,
                                        is_struct: false,
                                        is_static: gs.is_static,
                                        is_constructor: false,
                                    }),
                                    owner_ctx,
                                    disallow_return_value: gs.kind == AccessorKind::Set,
                                    is_getter: gs.kind == AccessorKind::Get,
                                    is_async: false,
                                });
                            }
                        }
                    }
                }
            }
            DeclKind::Variable(vs) => self.index_top_level_var_stmt(vs),
            DeclKind::Using(us) => self.index_top_level_using(us),
            DeclKind::Interface(_)
            | DeclKind::Enum(_)
            | DeclKind::TypeAlias(_)
            | DeclKind::ExternBlock(_)
            | DeclKind::Error => {}
        }
    }

    /// Indexes a top-level `using` binding so references from functions can infer it on demand.
    fn index_top_level_using(&mut self, us: &'ast kyanos_ast::UsingStmt) {
        if let Some(sym_id) = self.module.span_symbol(us.name.span) {
            self.top_level_using_inits.insert(sym_id, us);
            self.init_states.insert(sym_id, CheckState::Unchecked);
        }
    }

    /// Indexes top-level `let`/`const` bindings so references from functions can infer them on demand.
    fn index_top_level_var_stmt(&mut self, vs: &'ast VariableStmt) {
        for vd in &vs.declarations {
            let init_entry = TopLevelVarInit {
                decl: vd,
                modifier: vs.modifier,
            };
            self.index_top_level_binding_target(&vd.target, init_entry);
        }
    }

    /// Registers all collected symbols inside a top-level [`BindingTarget`] for on-demand resolution.
    fn index_top_level_binding_target(
        &mut self,
        target: &'ast BindingTarget,
        init_entry: TopLevelVarInit<'ast>,
    ) {
        match target {
            BindingTarget::Ident(ident) => {
                if let Some(sym_id) = self.module.span_symbol(ident.span) {
                    self.top_level_var_inits.insert(sym_id, init_entry);
                    self.init_states.insert(sym_id, CheckState::Unchecked);
                }
            }
            BindingTarget::Tuple { elements, .. } => {
                for el in elements {
                    self.index_top_level_pattern(&el.pattern, init_entry);
                }
            }
            BindingTarget::Wildcard(_) | BindingTarget::Object { .. } => {}
        }
    }

    /// Registers collected pattern binding symbols inside a top-level destructuring declaration.
    fn index_top_level_pattern(
        &mut self,
        pattern: &'ast Pattern,
        init_entry: TopLevelVarInit<'ast>,
    ) {
        match &pattern.kind {
            PatternKind::Var { name, .. } => {
                if let Some(sym_id) = self.module.span_symbol(name.span) {
                    self.top_level_var_inits.insert(sym_id, init_entry);
                    self.init_states.insert(sym_id, CheckState::Unchecked);
                }
            }
            PatternKind::Tuple(elements) => {
                for el in elements {
                    self.index_top_level_pattern(&el.pattern, init_entry);
                }
            }
            _ => {}
        }
    }

    /// Registers a callable body entry in deterministic check order.
    fn register_fn_entry(&mut self, entry: FnBodyEntry<'ast>) {
        self.fn_states.insert(entry.sym_id, CheckState::Unchecked);
        self.fn_decls.insert(entry.sym_id, entry);
        self.ordered_fns.push(entry.sym_id);
    }

    /// Runs Pass 3 across field initializers, top-level statements, callable bodies, and type contracts.
    fn run(&mut self, program: &'ast Program, collected: &CollectedModule) {
        // 1. Check and infer all class/struct field initializers.
        let field_ids = self.ordered_field_inits.clone();
        for field_id in field_ids {
            if self.init_states.get(&field_id).copied() == Some(CheckState::Unchecked) {
                self.check_field_init(field_id);
            }
        }

        // 2. Check top-level statements and top-level variable initializers in source order.
        self.state = FnCheckState::top_level(self.root_scope);
        for elem in &program.elements {
            match elem {
                SourceElement::Decl(d) => match &d.kind {
                    DeclKind::Variable(vs) => self.check_top_level_var_stmt(vs),
                    DeclKind::Using(us) => self.check_top_level_using_stmt(us),
                    _ => {}
                },
                SourceElement::Export(exp) => match &exp.kind {
                    ExportKind::Decl(d) => match &d.kind {
                        DeclKind::Variable(vs) => self.check_top_level_var_stmt(vs),
                        DeclKind::Using(us) => self.check_top_level_using_stmt(us),
                        _ => {}
                    },
                    ExportKind::Default(expr) => {
                        self.synth_expr(expr);
                    }
                    ExportKind::Named { .. } => {}
                },
                SourceElement::Stmt(stmt) => self.check_top_level_stmt(stmt),
                SourceElement::Import(_) => {}
            }
        }
        self.finalize_current_scope();

        // 3. Check all callable bodies (functions, constructors, methods, accessors).
        let fn_ids = self.ordered_fns.clone();
        for fn_id in fn_ids {
            if self.fn_states.get(&fn_id).copied() == Some(CheckState::Unchecked) {
                self.check_callable_body(fn_id);
            }
        }

        // 4. Verify explicit `implements` conformance and `class` override contracts.
        self.check_type_contracts(program, collected);
    }

    /// Returns the enclosing nominal `struct` or `class` [`SymbolId`] for member visibility checks.
    #[inline]
    pub(crate) fn caller_owner_sym(&self) -> Option<SymbolId> {
        if let Some(owner) = self.state.owner_type {
            return (!owner.owner_sym.is_dummy()).then_some(owner.owner_sym);
        }
        let ctx = self.state.owner_ctx?;
        match self.types.get(ctx.self_ty) {
            Ty::Named { symbol, .. } => Some(*symbol),
            _ => None,
        }
    }

    /// Records `ty` on `node_id` in `ModuleSema` and registers it with the local `InferContext`.
    #[inline]
    pub(crate) fn record_node_type(&mut self, node_id: NodeId, ty: TyId) -> TyId {
        self.module.set_node_type(node_id, ty);
        self.state.infer.track_node(node_id);
        ty
    }

    /// Resolves an AST `Type` node in the active scope using Pass 2 resolution logic.
    pub(crate) fn resolve_ast_type(&mut self, ast_ty: &kyanos_ast::Type) -> TyId {
        resolve_type_in_scope(
            self.types,
            self.symbols,
            self.prelude,
            self.module,
            self.diagnostics,
            self.const_exprs,
            self.options,
            self.file_id,
            self.root_scope,
            ast_ty,
            self.state.current_scope,
            self.state.owner_ctx,
        )
    }

    /// Resolves a callable's omitted return type on demand via DFS, detecting recursion cycles.
    pub(crate) fn ensure_fn_return_resolved(&mut self, sym_id: SymbolId, call_span: Span) -> TyId {
        if !self.enter_recursion(call_span, "resolving function return type") {
            return self.types.error();
        }
        let ty = self.ensure_fn_return_resolved_inner(sym_id, call_span);
        self.leave_recursion();
        ty
    }

    /// Inner implementation of [`Self::ensure_fn_return_resolved`] guarded by the recursion counter.
    fn ensure_fn_return_resolved_inner(&mut self, sym_id: SymbolId, call_span: Span) -> TyId {
        // If this is an accessor slot, resolve its getter function if needed.
        if let SymbolKind::Accessor {
            getter: Some(getter_id),
            ..
        } = self.symbols.get(sym_id).kind
        {
            if self.symbols.get(sym_id).ty.is_none() {
                self.ensure_fn_return_resolved(getter_id, call_span);
            }
            return self
                .symbols
                .get(sym_id)
                .ty
                .unwrap_or_else(|| self.types.error());
        }

        let current_ret = self.symbols.get(sym_id).ty.and_then(|ty_id| {
            if let Ty::Function(f) = self.types.get(ty_id) {
                Some(f.ret)
            } else {
                None
            }
        });
        if let Some(ret) = current_ret {
            if !ret.is_dummy() {
                return ret;
            }
        }

        match self.fn_states.get(&sym_id).copied() {
            Some(CheckState::InProgress) => {
                let name = self.symbols.get(sym_id).name.clone();
                let decl_span = self.symbols.get(sym_id).span;
                let report_span = if decl_span.is_dummy() {
                    call_span
                } else {
                    decl_span
                };
                self.diagnostics.push(diagnostic::missing_type_annotation(
                    self.file_id,
                    report_span,
                    &format!("return type of recursive function `{}`", name),
                ));
                let err_ty = self.types.error();
                self.set_callable_return_ty(sym_id, err_ty);
                err_ty
            }
            Some(CheckState::Unchecked) => {
                let saved =
                    std::mem::replace(&mut self.state, FnCheckState::top_level(self.root_scope));
                self.check_callable_body(sym_id);
                self.state = saved;

                self.symbols
                    .get(sym_id)
                    .ty
                    .and_then(|ty_id| match self.types.get(ty_id) {
                        Ty::Function(f) => Some(f.ret),
                        _ => None,
                    })
                    .unwrap_or_else(|| self.types.error())
            }
            Some(CheckState::Done) | None => current_ret.unwrap_or_else(|| self.types.error()),
        }
    }

    /// Resolves a field or top-level variable's omitted type on demand via DFS.
    pub(crate) fn ensure_var_or_field_typed(&mut self, sym_id: SymbolId, ref_span: Span) -> TyId {
        if !self.enter_recursion(ref_span, "resolving variable or field type") {
            return self.types.error();
        }
        let ty = self.ensure_var_or_field_typed_inner(sym_id, ref_span);
        self.leave_recursion();
        ty
    }

    /// Inner implementation of [`Self::ensure_var_or_field_typed`] guarded by the recursion counter.
    fn ensure_var_or_field_typed_inner(&mut self, sym_id: SymbolId, ref_span: Span) -> TyId {
        if let Some(ty) = self.symbols.get(sym_id).ty {
            return ty;
        }

        if self.init_states.get(&sym_id).copied() == Some(CheckState::InProgress) {
            let name = self.symbols.get(sym_id).name.clone();
            let sym_span = self.symbols.get(sym_id).span;
            let report_span = if sym_span.is_dummy() {
                ref_span
            } else {
                sym_span
            };
            self.diagnostics
                .push(diagnostic::cannot_infer_without_context(
                    self.file_id,
                    report_span,
                    format!("Cannot infer type of `{}` due to cyclic initializer", name),
                ));
            let err_ty = self.types.error();
            self.symbols.get_mut(sym_id).ty = Some(err_ty);
            return err_ty;
        }

        if self.field_inits.contains_key(&sym_id) {
            let saved =
                std::mem::replace(&mut self.state, FnCheckState::top_level(self.root_scope));
            self.check_field_init(sym_id);
            self.state = saved;
            return self
                .symbols
                .get(sym_id)
                .ty
                .unwrap_or_else(|| self.types.error());
        }

        if let Some(&var_init) = self.top_level_var_inits.get(&sym_id) {
            let saved =
                std::mem::replace(&mut self.state, FnCheckState::top_level(self.root_scope));
            self.check_top_level_var_decl(var_init.decl, var_init.modifier);
            self.finalize_current_scope();
            self.state = saved;
            return self
                .symbols
                .get(sym_id)
                .ty
                .unwrap_or_else(|| self.types.error());
        }

        if let Some(&using_stmt) = self.top_level_using_inits.get(&sym_id) {
            let saved =
                std::mem::replace(&mut self.state, FnCheckState::top_level(self.root_scope));
            self.check_top_level_using_stmt(using_stmt);
            self.finalize_current_scope();
            self.state = saved;
            return self
                .symbols
                .get(sym_id)
                .ty
                .unwrap_or_else(|| self.types.error());
        }

        self.types.error()
    }

    /// Checks and infers a `struct` or `class` field initializer in its own local inference scope.
    fn check_field_init(&mut self, field_id: SymbolId) {
        let Some(&entry) = self.field_inits.get(&field_id) else {
            return;
        };
        if self.init_states.get(&field_id).copied() != Some(CheckState::Unchecked) {
            return;
        }
        self.init_states.insert(field_id, CheckState::InProgress);

        self.state = FnCheckState {
            infer: InferContext::new(),
            current_scope: entry.scope,
            owner_type: None,
            owner_ctx: entry.owner_ctx,
            ret_mode: ReturnMode::TopLevel,
            loop_depth: 0,
            labels: Vec::new(),
            in_default_arg: false,
            forbidden_default_params: HashSet::new(),
            closure_stack: Vec::new(),
            is_async: false,
            defer_depth: 0,
            defer_loop_base: 0,
            defer_label_base: 0,
        };

        let existing_ty = self.symbols.get(field_id).ty;
        match existing_ty {
            Some(ann_ty) => {
                self.check_expr(entry.expr, ann_ty);
            }
            None => {
                let inferred = self.synth_expr(entry.expr);
                let final_ty = if inferred == self.types.void() {
                    self.diagnostics.push(diagnostic::type_mismatch(
                        self.file_id,
                        entry.expr.span,
                        "non-void value",
                        "void",
                    ));
                    self.types.error()
                } else {
                    inferred
                };
                self.symbols.get_mut(field_id).ty = Some(final_ty);
                self.state.infer.track_symbol(field_id);
            }
        }

        self.finalize_current_scope();
        self.init_states.insert(field_id, CheckState::Done);
    }

    /// Checks a function, constructor, method, or accessor body in a fresh local inference scope.
    fn check_callable_body(&mut self, sym_id: SymbolId) {
        let Some(&entry) = self.fn_decls.get(&sym_id) else {
            return;
        };
        if self.fn_states.get(&sym_id).copied() != Some(CheckState::Unchecked) {
            return;
        }
        self.fn_states.insert(sym_id, CheckState::InProgress);

        let fn_sig = self.symbols.get(sym_id).ty;
        let explicit_ret = fn_sig.and_then(|ty_id| match self.types.get(ty_id) {
            Ty::Function(f) if !f.ret.is_dummy() => Some(f.ret),
            _ => None,
        });

        let ret_mode = match explicit_ret {
            Some(expected) => ReturnMode::Explicit {
                expected,
                disallow_value: entry.disallow_return_value,
            },
            None => ReturnMode::Infer { inferred: None },
        };

        self.state = FnCheckState {
            infer: InferContext::new(),
            current_scope: entry.body_scope,
            owner_type: entry.owner_type,
            owner_ctx: entry.owner_ctx,
            ret_mode,
            loop_depth: 0,
            labels: Vec::new(),
            in_default_arg: false,
            forbidden_default_params: HashSet::new(),
            closure_stack: Vec::new(),
            is_async: entry.is_async,
            defer_depth: 0,
            defer_loop_base: 0,
            defer_label_base: 0,
        };

        // Check default parameter expressions in a progressive scope exposing only preceding
        // parameters (`params[0..idx]`), with `this`/`super` and self/forward params disallowed.
        if entry.params.iter().any(|p| p.default.is_some()) {
            if let Some(sig_id) = fn_sig {
                self.check_default_param_exprs(sym_id, sig_id, entry);
            }
        }

        self.check_block_stmts(entry.body, false);

        // Determine inferred return type prior to finalizing so returned `{integer}` becomes `double` / `int`.
        if let ReturnMode::Infer { inferred } = &self.state.ret_mode {
            let ret_ty = inferred.unwrap_or_else(|| self.types.void());
            let resolved_ret = self.state.infer.resolve_deep(self.types, ret_ty);
            self.set_callable_return_ty(sym_id, resolved_ret);
        }

        self.finalize_current_scope();

        // Re-resolve callable signature return type after finalization in case an `{integer}` defaulted.
        if explicit_ret.is_none() {
            if let Some(sig_id) = self.symbols.get(sym_id).ty {
                if let Ty::Function(f) = self.types.get(sig_id).clone() {
                    let final_ret = self.state.infer.resolve_deep(self.types, f.ret);
                    if final_ret != f.ret {
                        self.set_callable_return_ty(sym_id, final_ret);
                    }
                }
            }
        }

        if entry.is_getter {
            self.sync_getter_accessor_slot(sym_id);
        }

        self.fn_states.insert(sym_id, CheckState::Done);
    }

    /// Type-checks default parameter expressions using a progressive scope that exposes only preceding parameters.
    fn check_default_param_exprs(
        &mut self,
        sym_id: SymbolId,
        sig_id: TyId,
        entry: FnBodyEntry<'ast>,
    ) {
        let param_tys: Vec<TyId> = match self.types.get(sig_id) {
            Ty::Function(f) => f.params.iter().map(|p| p.ty).collect(),
            _ => Vec::new(),
        };
        let param_syms: Vec<SymbolId> = match &self.symbols.get(sym_id).kind {
            SymbolKind::Function { params, .. }
            | SymbolKind::Method { params, .. }
            | SymbolKind::Constructor { params, .. }
            | SymbolKind::AccessorFunc { params, .. } => params.clone(),
            _ => Vec::new(),
        };

        let parent_scope = self
            .symbols
            .scope(entry.body_scope)
            .parent
            .unwrap_or(self.root_scope);
        let default_scope = self
            .symbols
            .create_scope(ScopeKind::Block, Some(parent_scope));

        let saved_scope = self.state.current_scope;
        let saved_owner_type = self.state.owner_type;
        self.state.current_scope = default_scope;
        self.state.owner_type = None;
        self.state.in_default_arg = true;

        for (idx, (param, p_ty)) in entry.params.iter().zip(param_tys).enumerate() {
            if let Some(def_expr) = &param.default {
                self.state.forbidden_default_params.clear();
                for &psym in param_syms.get(idx..).unwrap_or(&[]) {
                    let pname = &self.symbols.get(psym).name;
                    if pname != "<pattern>"
                        && self.symbols.lookup_local(default_scope, pname).is_none()
                    {
                        self.state.forbidden_default_params.insert(pname.clone());
                    }
                }
                self.check_expr(def_expr, p_ty);
            }

            if let BindingTarget::Ident(ident) = &param.target {
                if let Some(&psym) = param_syms.get(idx) {
                    if self.symbols.get(psym).name == ident.as_str() {
                        let _ = self
                            .symbols
                            .bind_existing(default_scope, ident.as_str(), psym);
                    }
                }
            }
        }

        self.state.forbidden_default_params.clear();
        self.state.in_default_arg = false;
        self.state.owner_type = saved_owner_type;
        self.state.current_scope = saved_scope;
    }

    /// Emits `E3001` if `ident` refers to a self or later parameter inside a default argument.
    pub(crate) fn check_forbidden_default_param_ident(
        &mut self,
        ident: &kyanos_ast::Ident,
    ) -> Option<TyId> {
        if !self.state.in_default_arg
            || !self.state.forbidden_default_params.contains(ident.as_str())
        {
            return None;
        }
        if self
            .symbols
            .lookup_local(self.state.current_scope, ident.as_str())
            .is_some()
        {
            return None;
        }
        self.diagnostics.push(diagnostic::error(
            SemaErrorCode::UseBeforeAssignment,
            self.file_id,
            ident.span,
            format!(
                "Parameter `{}` cannot be referenced in a default argument before it is declared",
                ident.as_str()
            ),
        ));
        Some(self.types.error())
    }

    /// Updates `sym_id`'s `FunctionTy.ret` field in `SymbolTable`.
    fn set_callable_return_ty(&mut self, sym_id: SymbolId, new_ret: TyId) {
        let Some(sig_id) = self.symbols.get(sym_id).ty else {
            return;
        };
        if let Ty::Function(mut func) = self.types.get(sig_id).clone() {
            func.ret = new_ret;
            let updated = self.types.intern_function(func);
            self.symbols.get_mut(sym_id).ty = Some(updated);
        }
    }

    /// Propagates an inferred getter return type onto its parent [`SymbolKind::Accessor`] slot.
    fn sync_getter_accessor_slot(&mut self, getter_id: SymbolId) {
        let (slot_id, getter_span, acc_name) = match &self.symbols.get(getter_id).kind {
            SymbolKind::AccessorFunc { accessor, .. } => (
                *accessor,
                self.symbols.get(getter_id).span,
                self.symbols.get(getter_id).name.clone(),
            ),
            _ => return,
        };
        let getter_ret =
            self.symbols
                .get(getter_id)
                .ty
                .and_then(|sig_id| match self.types.get(sig_id) {
                    Ty::Function(f) => Some(f.ret),
                    _ => None,
                });
        let Some(gt) = getter_ret else {
            return;
        };
        if gt.is_dummy() {
            return;
        }
        match self.symbols.get(slot_id).ty {
            None => {
                self.symbols.get_mut(slot_id).ty = Some(gt);
            }
            Some(existing_ty) => {
                if !self.types.is_error(gt)
                    && !self.types.is_error(existing_ty)
                    && gt != existing_ty
                {
                    let g_str = self.types.format_ty(gt, self.symbols);
                    let s_str = self.types.format_ty(existing_ty, self.symbols);
                    self.diagnostics.push(
                        diagnostic::type_mismatch(self.file_id, getter_span, &s_str, &g_str)
                            .with_note(format!(
                                "Getter and setter for `{}` must have matching types",
                                acc_name
                            )),
                    );
                }
            }
        }
    }

    /// Finalizes the active `InferContext`, resolving remaining `{integer}` and `?T` variables.
    fn finalize_current_scope(&mut self) {
        self.state.infer.finalize(
            self.types,
            self.symbols,
            self.prelude,
            self.module,
            self.diagnostics,
            self.file_id,
            self.options.pointer_width,
        );
    }

    /// Checks a top-level statement in the module scope.
    fn check_top_level_stmt(&mut self, stmt: &'ast Stmt) {
        match &stmt.kind {
            StmtKind::Variable(vs) => self.check_top_level_var_stmt(vs),
            StmtKind::Decl(d) => match &d.kind {
                DeclKind::Variable(vs) => self.check_top_level_var_stmt(vs),
                DeclKind::Using(us) => self.check_top_level_using_stmt(us),
                _ => {}
            },
            StmtKind::Using(us) => self.check_top_level_using_stmt(us),
            _ => self.check_stmt(stmt),
        }
    }

    /// Checks a top-level `let`/`const` statement whose symbols were already collected in Pass 1.
    fn check_top_level_var_stmt(&mut self, vs: &'ast VariableStmt) {
        for vd in &vs.declarations {
            match &vd.target {
                BindingTarget::Ident(ident) => {
                    if let Some(sym_id) = self.module.span_symbol(ident.span) {
                        if self.init_states.get(&sym_id).copied() == Some(CheckState::Done) {
                            continue;
                        }
                        self.check_top_level_var_decl(vd, vs.modifier);
                    }
                }
                BindingTarget::Tuple { .. } => {
                    if let Some(first_sym) = self.first_target_symbol(&vd.target) {
                        if self.init_states.get(&first_sym).copied() == Some(CheckState::Done) {
                            continue;
                        }
                    }
                    self.check_top_level_var_decl(vd, vs.modifier);
                }
                BindingTarget::Wildcard(_) => {
                    if let Some(init) = &vd.init {
                        self.synth_expr(init);
                    }
                }
                BindingTarget::Object { .. } => {
                    // Phase 5 handles object destructuring declarations.
                    if let Some(init) = &vd.init {
                        self.synth_expr(init);
                    }
                }
            }
        }
    }

    /// Returns the first collected [`SymbolId`] inside a destructuring [`BindingTarget`], if any.
    fn first_target_symbol(&self, target: &BindingTarget) -> Option<SymbolId> {
        match target {
            BindingTarget::Ident(id) => self.module.span_symbol(id.span),
            BindingTarget::Tuple { elements, .. } => elements
                .iter()
                .find_map(|el| self.first_pattern_symbol(&el.pattern)),
            BindingTarget::Wildcard(_) | BindingTarget::Object { .. } => None,
        }
    }

    /// Returns the first collected [`SymbolId`] inside a [`Pattern`], if any.
    fn first_pattern_symbol(&self, pattern: &Pattern) -> Option<SymbolId> {
        match &pattern.kind {
            PatternKind::Var { name, .. } => self.module.span_symbol(name.span),
            PatternKind::Tuple(elements) => elements
                .iter()
                .find_map(|el| self.first_pattern_symbol(&el.pattern)),
            _ => None,
        }
    }

    /// Marks all collected symbols inside `target` with `state`.
    fn set_target_init_state(&mut self, target: &BindingTarget, state: CheckState) {
        match target {
            BindingTarget::Ident(id) => {
                if let Some(sym_id) = self.module.span_symbol(id.span) {
                    self.init_states.insert(sym_id, state);
                }
            }
            BindingTarget::Tuple { elements, .. } => {
                for el in elements {
                    self.set_pattern_init_state(&el.pattern, state);
                }
            }
            BindingTarget::Wildcard(_) | BindingTarget::Object { .. } => {}
        }
    }

    /// Marks all collected symbols inside `pattern` with `state`.
    fn set_pattern_init_state(&mut self, pattern: &Pattern, state: CheckState) {
        match &pattern.kind {
            PatternKind::Var { name, .. } => {
                if let Some(sym_id) = self.module.span_symbol(name.span) {
                    self.init_states.insert(sym_id, state);
                }
            }
            PatternKind::Tuple(elements) => {
                for el in elements {
                    self.set_pattern_init_state(&el.pattern, state);
                }
            }
            _ => {}
        }
    }

    /// Checks a single top-level variable declarator, inferring its type if omitted.
    fn check_top_level_var_decl(&mut self, vd: &'ast VariableDecl, modifier: VarModifier) {
        if let BindingTarget::Tuple { .. } = &vd.target {
            if modifier == VarModifier::Const && vd.init.is_none() {
                self.diagnostics.push(diagnostic::invalid_declaration(
                    self.file_id,
                    vd.span,
                    "`const` declarations must be initialized",
                ));
            }
            if let Some(first_sym) = self.first_target_symbol(&vd.target) {
                if self.init_states.get(&first_sym).copied() == Some(CheckState::Done) {
                    return;
                }
            }
            self.set_target_init_state(&vd.target, CheckState::InProgress);
            let source_ty = self.resolve_var_decl_source_ty(vd);
            self.bind_destructuring_target(&vd.target, source_ty, modifier, true);
            self.set_target_init_state(&vd.target, CheckState::Done);
            return;
        }

        let BindingTarget::Ident(ident) = &vd.target else {
            return;
        };
        let Some(sym_id) = self.module.span_symbol(ident.span) else {
            return;
        };
        if self.init_states.get(&sym_id).copied() == Some(CheckState::Done) {
            return;
        }
        self.init_states.insert(sym_id, CheckState::InProgress);

        let existing_ty = self.symbols.get(sym_id).ty;
        match (existing_ty, &vd.init) {
            (Some(ann_ty), Some(init)) => {
                self.check_expr(init, ann_ty);
            }
            (Some(_), None) => {}
            (None, Some(init)) => {
                let init_ty = self.synth_expr(init);
                let var_ty = if init_ty == self.types.void() {
                    self.diagnostics.push(diagnostic::type_mismatch(
                        self.file_id,
                        init.span,
                        "non-void value",
                        "void",
                    ));
                    self.types.error()
                } else {
                    init_ty
                };
                self.symbols.get_mut(sym_id).ty = Some(var_ty);
                self.state.infer.track_symbol(sym_id);
            }
            (None, None) => {
                let tv = self.state.infer.fresh_type_var(self.types, ident.span);
                self.symbols.get_mut(sym_id).ty = Some(tv);
                self.state.infer.track_symbol(sym_id);
            }
        }

        self.init_states.insert(sym_id, CheckState::Done);
    }

    /// Checks all statements inside `block`, optionally pushing a child block scope.
    pub(crate) fn check_block_stmts(&mut self, block: &'ast Block, create_scope: bool) {
        let saved_scope = self.state.current_scope;
        if create_scope {
            let child = self
                .symbols
                .create_scope(ScopeKind::Block, Some(saved_scope));
            self.state.current_scope = child;
        }
        for stmt in &block.statements {
            self.check_stmt(stmt);
        }
        self.state.current_scope = saved_scope;
    }

    /// Checks a single statement inside a callable or top-level block.
    pub(crate) fn check_stmt(&mut self, stmt: &'ast Stmt) {
        if !self.enter_recursion(stmt.span, "checking statement") {
            return;
        }
        self.check_stmt_inner(stmt);
        self.leave_recursion();
    }

    /// Inner implementation of [`Self::check_stmt`] guarded by the recursion counter.
    fn check_stmt_inner(&mut self, stmt: &'ast Stmt) {
        match &stmt.kind {
            StmtKind::Block(block) => self.check_block_stmts(block, true),
            StmtKind::Variable(vs) => self.check_local_var_stmt(vs),
            StmtKind::If(if_stmt) => {
                let bool_ty = self.types.bool();
                self.check_expr(&if_stmt.condition, bool_ty);
                self.check_stmt(&if_stmt.then_branch);
                if let Some(else_branch) = &if_stmt.else_branch {
                    self.check_stmt(else_branch);
                }
            }
            StmtKind::While(w) => {
                let bool_ty = self.types.bool();
                self.check_expr(&w.condition, bool_ty);
                self.state.loop_depth += 1;
                self.check_stmt(&w.body);
                self.state.loop_depth -= 1;
            }
            StmtKind::DoWhile(dw) => {
                self.state.loop_depth += 1;
                self.check_stmt(&dw.body);
                self.state.loop_depth -= 1;
                let bool_ty = self.types.bool();
                self.check_expr(&dw.condition, bool_ty);
            }
            StmtKind::For(for_stmt) => match for_stmt.as_ref() {
                ForStmt::Standard {
                    init,
                    test,
                    update,
                    body,
                } => {
                    let saved_scope = self.state.current_scope;
                    let loop_scope = self
                        .symbols
                        .create_scope(ScopeKind::Loop, Some(saved_scope));
                    self.state.current_scope = loop_scope;

                    if let Some(for_init) = init {
                        match for_init {
                            ForInit::Let(decls) => {
                                for vd in decls {
                                    self.check_local_var_decl(vd, VarModifier::Let);
                                }
                            }
                            ForInit::Const(decls) => {
                                for vd in decls {
                                    self.check_local_var_decl(vd, VarModifier::Const);
                                }
                            }
                            ForInit::Expr(exprs) => {
                                for e in exprs {
                                    self.synth_expr(e);
                                }
                            }
                        }
                    }

                    if let Some(test_expr) = test {
                        let bool_ty = self.types.bool();
                        self.check_expr(test_expr, bool_ty);
                    }

                    if let Some(updates) = update {
                        for e in updates {
                            self.synth_expr(e);
                        }
                    }

                    self.state.loop_depth += 1;
                    self.check_stmt(body);
                    self.state.loop_depth -= 1;
                    self.state.current_scope = saved_scope;
                }
                ForStmt::Iteration {
                    modifier,
                    target,
                    kind,
                    iterable,
                    body,
                } => {
                    let elem_ty = self.check_for_iteration_iterable(*kind, iterable);
                    let saved_scope = self.state.current_scope;
                    let loop_scope = self
                        .symbols
                        .create_scope(ScopeKind::Loop, Some(saved_scope));
                    self.state.current_scope = loop_scope;

                    self.bind_destructuring_target(target, elem_ty, *modifier, false);

                    self.state.loop_depth += 1;
                    self.check_stmt(body);
                    self.state.loop_depth -= 1;
                    self.state.current_scope = saved_scope;
                }
            },
            StmtKind::Labeled(ls) => {
                let label_name = ls.label.as_str().to_string();
                if let Some(prev) = self.state.labels.iter().find(|l| l.name == label_name) {
                    self.diagnostics.push(
                        diagnostic::invalid_control_flow(
                            self.file_id,
                            ls.label.span,
                            format!("Duplicate label `{}` in enclosing scope", label_name),
                        )
                        .with_secondary_label(
                            self.file_id,
                            prev.span,
                            "previous label declared here",
                        ),
                    );
                }
                let is_loop = is_loop_stmt(&ls.statement);
                self.state.labels.push(ActiveLabel {
                    name: label_name,
                    is_loop,
                    span: ls.label.span,
                });
                self.check_stmt(&ls.statement);
                self.state.labels.pop();
            }
            StmtKind::Break(b) => {
                if let Some(label) = &b.label {
                    if let Some(pos) = self
                        .state
                        .labels
                        .iter()
                        .position(|l| l.name == label.as_str())
                    {
                        if self.state.defer_depth > 0 && pos < self.state.defer_label_base {
                            self.diagnostics.push(diagnostic::invalid_control_flow(
                                self.file_id,
                                label.span,
                                format!(
                                    "Cannot `break` to outer label `{}` from inside a `defer` statement",
                                    label.as_str()
                                ),
                            ));
                        }
                    } else {
                        self.diagnostics.push(diagnostic::invalid_control_flow(
                            self.file_id,
                            label.span,
                            format!("Undefined label `{}` in `break` statement", label.as_str()),
                        ));
                    }
                } else if self.state.defer_depth > 0
                    && self.state.loop_depth <= self.state.defer_loop_base
                {
                    self.diagnostics.push(diagnostic::invalid_control_flow(
                        self.file_id,
                        b.span,
                        "Cannot `break` out of a `defer` statement",
                    ));
                } else if self.state.loop_depth == 0 {
                    self.diagnostics.push(diagnostic::invalid_control_flow(
                        self.file_id,
                        b.span,
                        "`break` statement can only be used inside a loop or labeled statement",
                    ));
                }
            }
            StmtKind::Continue(c) => {
                if let Some(label) = &c.label {
                    match self
                        .state
                        .labels
                        .iter()
                        .position(|l| l.name == label.as_str())
                    {
                        Some(pos) if self.state.labels[pos].is_loop => {
                            if self.state.defer_depth > 0 && pos < self.state.defer_label_base {
                                self.diagnostics.push(diagnostic::invalid_control_flow(
                                    self.file_id,
                                    label.span,
                                    format!(
                                        "Cannot `continue` to outer label `{}` from inside a `defer` statement",
                                        label.as_str()
                                    ),
                                ));
                            }
                        }
                        Some(_) => {
                            self.diagnostics.push(diagnostic::invalid_control_flow(
                                self.file_id,
                                label.span,
                                format!(
                                    "`continue` target label `{}` does not label a loop statement",
                                    label.as_str()
                                ),
                            ));
                        }
                        None => {
                            self.diagnostics.push(diagnostic::invalid_control_flow(
                                self.file_id,
                                label.span,
                                format!(
                                    "Undefined label `{}` in `continue` statement",
                                    label.as_str()
                                ),
                            ));
                        }
                    }
                } else if self.state.defer_depth > 0
                    && self.state.loop_depth <= self.state.defer_loop_base
                {
                    self.diagnostics.push(diagnostic::invalid_control_flow(
                        self.file_id,
                        c.span,
                        "Cannot `continue` out of a `defer` statement",
                    ));
                } else if self.state.loop_depth == 0 {
                    self.diagnostics.push(diagnostic::invalid_control_flow(
                        self.file_id,
                        c.span,
                        "`continue` statement can only be used inside a loop",
                    ));
                }
            }
            StmtKind::Return(ret) => self.check_return_stmt(ret),
            StmtKind::Unsafe(u) => self.check_block_stmts(&u.block, true),
            StmtKind::Decl(d) => match &d.kind {
                DeclKind::Variable(vs) => self.check_local_var_stmt(vs),
                DeclKind::Using(us) => self.check_local_using_stmt(us),
                _ => {}
            },
            StmtKind::Using(us) => self.check_local_using_stmt(us),
            StmtKind::Defer(defer_stmt) => {
                let saved_depth = self.state.defer_depth;
                let saved_loop_base = self.state.defer_loop_base;
                let saved_label_base = self.state.defer_label_base;
                self.state.defer_depth += 1;
                self.state.defer_loop_base = self.state.loop_depth;
                self.state.defer_label_base = self.state.labels.len();
                self.check_stmt(&defer_stmt.statement);
                self.state.defer_depth = saved_depth;
                self.state.defer_loop_base = saved_loop_base;
                self.state.defer_label_base = saved_label_base;
            }
            StmtKind::Expr(expr) => {
                self.synth_expr(expr);
            }
            StmtKind::Switch(_) => {
                // Phase 5 Stage 2 handles `switch` statements.
            }
            StmtKind::Debugger | StmtKind::Empty | StmtKind::Error => {}
        }
    }

    /// Checks a top-level `using` declaration and validates structural `Disposable` conformance.
    fn check_top_level_using_stmt(&mut self, us: &'ast kyanos_ast::UsingStmt) {
        let Some(sym_id) = self.module.span_symbol(us.name.span) else {
            self.synth_expr(&us.init);
            return;
        };
        if self.init_states.get(&sym_id).copied() == Some(CheckState::Done) {
            return;
        }
        self.init_states.insert(sym_id, CheckState::InProgress);

        let existing_ty = self.symbols.get(sym_id).ty;
        let var_ty = match existing_ty {
            Some(ann_ty) => {
                self.check_expr(&us.init, ann_ty);
                ann_ty
            }
            None => {
                let init_ty = self.synth_expr(&us.init);
                let resolved_ty = if init_ty == self.types.void() {
                    self.diagnostics.push(diagnostic::type_mismatch(
                        self.file_id,
                        us.init.span,
                        "non-void Disposable value",
                        "void",
                    ));
                    self.types.error()
                } else {
                    init_ty
                };
                self.symbols.get_mut(sym_id).ty = Some(resolved_ty);
                self.state.infer.track_symbol(sym_id);
                resolved_ty
            }
        };

        self.check_using_disposable(var_ty, us.span);
        self.init_states.insert(sym_id, CheckState::Done);
    }

    /// Checks a local `using` declaration, registers its immutable binding, and checks `Disposable`.
    fn check_local_using_stmt(&mut self, us: &'ast kyanos_ast::UsingStmt) {
        let ann_ty = us.ty.as_ref().map(|t| self.resolve_ast_type(t));
        let var_ty = match ann_ty {
            Some(ann) => {
                self.check_expr(&us.init, ann);
                ann
            }
            None => {
                let ty = self.synth_expr(&us.init);
                if ty == self.types.void() {
                    self.diagnostics.push(diagnostic::type_mismatch(
                        self.file_id,
                        us.init.span,
                        "non-void Disposable value",
                        "void",
                    ));
                    self.types.error()
                } else {
                    ty
                }
            }
        };

        let sym = Symbol::new(
            us.name.as_str(),
            SymbolKind::Variable {
                binding: BindingKind::Using,
                is_global: false,
            },
            self.module.module_id,
            self.file_id,
            us.name.span,
            Visibility::ModulePrivate,
        )
        .with_ty(var_ty);

        match self.symbols.declare(self.state.current_scope, sym) {
            Ok(sym_id) => {
                self.module.set_span_symbol(us.name.span, sym_id);
                self.state.infer.track_symbol(sym_id);
            }
            Err(err) => {
                let prev = self.symbols.get(err.existing);
                self.diagnostics.push(diagnostic::duplicate_definition(
                    self.file_id,
                    us.name.span,
                    us.name.as_str(),
                    prev.file_id,
                    prev.span,
                ));
            }
        }

        self.check_using_disposable(var_ty, us.span);
    }

    /// Validates that `var_ty` structurally conforms to `Disposable` (`dispose(): void`).
    fn check_using_disposable(&mut self, raw_ty: TyId, span: Span) {
        let var_ty = self.state.infer.resolve_shallow(self.types, raw_ty);
        if self.types.is_error(var_ty) || var_ty == self.types.never() {
            return;
        }
        // Resolve an omitted return type on `dispose()` before structural interface checking.
        if let Some(found) = subtype::lookup_instance_member(
            self.types,
            self.symbols,
            self.prelude,
            var_ty,
            "dispose",
        ) {
            if matches!(
                self.symbols.get(found.symbol).kind,
                SymbolKind::Method { .. }
            ) {
                self.ensure_fn_return_resolved(found.symbol, span);
            }
        }
        if let Err(reasons) = subtype::check_interface_conformance(
            self.types,
            self.symbols,
            self.prelude,
            var_ty,
            self.prelude.disposable,
            &[],
        ) {
            for msg in reasons {
                self.diagnostics
                    .push(diagnostic::interface_conformance_error(
                        self.file_id,
                        span,
                        msg,
                    ));
            }
        }
    }

    /// Checks a local `let` or `const` statement and declares bindings in `current_scope`.
    fn check_local_var_stmt(&mut self, vs: &'ast VariableStmt) {
        for vd in &vs.declarations {
            self.check_local_var_decl(vd, vs.modifier);
        }
    }

    /// Checks a single local variable declarator and registers its symbol in `current_scope`.
    fn check_local_var_decl(&mut self, vd: &'ast VariableDecl, modifier: VarModifier) {
        if modifier == VarModifier::Const && vd.init.is_none() {
            self.diagnostics.push(diagnostic::invalid_declaration(
                self.file_id,
                vd.span,
                "`const` declarations must be initialized",
            ));
        }

        let binding = match modifier {
            VarModifier::Let => BindingKind::Let,
            VarModifier::Const => BindingKind::Const,
        };

        match &vd.target {
            BindingTarget::Ident(ident) => {
                let ann_ty = vd.ty.as_ref().map(|t| self.resolve_ast_type(t));
                let var_ty = match (ann_ty, &vd.init) {
                    (Some(ann), Some(init)) => {
                        self.check_expr(init, ann);
                        ann
                    }
                    (Some(ann), None) => ann,
                    (None, Some(init)) => {
                        let ty = self.synth_expr(init);
                        if ty == self.types.void() {
                            self.diagnostics.push(diagnostic::type_mismatch(
                                self.file_id,
                                init.span,
                                "non-void value",
                                "void",
                            ));
                            self.types.error()
                        } else {
                            ty
                        }
                    }
                    (None, None) => self.state.infer.fresh_type_var(self.types, ident.span),
                };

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
                .with_ty(var_ty);

                match self.symbols.declare(self.state.current_scope, sym) {
                    Ok(sym_id) => {
                        self.module.set_span_symbol(ident.span, sym_id);
                        self.state.infer.track_symbol(sym_id);
                        if modifier == VarModifier::Const {
                            if let Some(init) = &vd.init {
                                self.local_const_exprs.insert(sym_id, init);
                            }
                        }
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
            BindingTarget::Wildcard(_) => {
                if let Some(init) = &vd.init {
                    self.synth_expr(init);
                }
            }
            BindingTarget::Tuple { .. } => {
                let source_ty = self.resolve_var_decl_source_ty(vd);
                self.bind_destructuring_target(&vd.target, source_ty, modifier, false);
            }
            BindingTarget::Object { .. } => {
                // Phase 5 handles object destructuring variable bindings.
                if let Some(init) = &vd.init {
                    self.synth_expr(init);
                }
            }
        }
    }

    /// Resolves the element/value type of `for..of` or `for..in` iterable expressions.
    fn check_for_iteration_iterable(
        &mut self,
        kind: ForIterationKind,
        iterable: &'ast Expr,
    ) -> TyId {
        let iter_raw = self.synth_expr(iterable);
        let iter_ty = self.state.infer.resolve_shallow(self.types, iter_raw);
        if self.types.is_error(iter_ty) {
            return self.types.error();
        }
        let inner = match self.types.get(iter_ty) {
            Ty::Reference { elem, .. } => *elem,
            _ => iter_ty,
        };

        match kind {
            ForIterationKind::Of => {
                if let Some(elem_ty) = self
                    .prelude
                    .as_array(self.types, inner)
                    .or_else(|| self.prelude.as_readonly_array(self.types, inner))
                    .or_else(|| self.prelude.as_span(self.types, inner))
                    .or_else(|| self.prelude.as_readonly_span(self.types, inner))
                {
                    return elem_ty;
                }
                if let Some((k_ty, v_ty)) = self
                    .prelude
                    .as_map(self.types, inner)
                    .or_else(|| self.prelude.as_readonly_map(self.types, inner))
                {
                    return self.types.intern_tuple(vec![k_ty, v_ty]);
                }
                match self.types.get(inner) {
                    Ty::FixedArray { elem, .. } => *elem,
                    Ty::Primitive(PrimitiveTy::String) => self.types.char(),
                    Ty::Error => self.types.error(),
                    _ => {
                        let found = self.types.format_ty(iter_ty, self.symbols);
                        self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                            self.file_id,
                            iterable.span,
                            format!("Cannot iterate over type `{}` with `for..of`", found),
                        ));
                        self.types.error()
                    }
                }
            }
            ForIterationKind::In => {
                if let Some((k_ty, _v_ty)) = self
                    .prelude
                    .as_map(self.types, inner)
                    .or_else(|| self.prelude.as_readonly_map(self.types, inner))
                {
                    return k_ty;
                }
                if self.types.is_error(inner) {
                    return self.types.error();
                }
                let found = self.types.format_ty(iter_ty, self.symbols);
                self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                    self.file_id,
                    iterable.span,
                    format!(
                        "`for..in` can only iterate over `Map` or `ReadonlyMap` keys (found `{}`); use `for..of` for arrays, spans, or strings",
                        found
                    ),
                ));
                self.types.error()
            }
        }
    }

    /// Resolves the source type of a destructuring `VariableDecl` from its optional annotation and initializer.
    fn resolve_var_decl_source_ty(&mut self, vd: &'ast VariableDecl) -> TyId {
        let ann_ty = vd.ty.as_ref().map(|t| self.resolve_ast_type(t));
        match (ann_ty, &vd.init) {
            (Some(ann), Some(init)) => {
                self.check_expr(init, ann);
                ann
            }
            (Some(ann), None) => ann,
            (None, Some(init)) => {
                let ty = self.synth_expr(init);
                if ty == self.types.void() {
                    self.diagnostics.push(diagnostic::type_mismatch(
                        self.file_id,
                        init.span,
                        "non-void value",
                        "void",
                    ));
                    self.types.error()
                } else {
                    ty
                }
            }
            (None, None) => {
                self.diagnostics
                    .push(diagnostic::cannot_infer_without_context(
                        self.file_id,
                        vd.span,
                        "Destructuring declaration requires a type annotation or initializer",
                    ));
                self.types.error()
            }
        }
    }

    /// Binds variables inside a destructuring [`BindingTarget`] (`Ident`, `Wildcard`, or basic `Tuple`).
    fn bind_destructuring_target(
        &mut self,
        target: &'ast BindingTarget,
        ty: TyId,
        modifier: VarModifier,
        is_top_level: bool,
    ) {
        match target {
            BindingTarget::Ident(ident) => {
                self.bind_single_var_ident(ident, ty, modifier, is_top_level);
            }
            BindingTarget::Wildcard(_) => {}
            BindingTarget::Tuple { elements, span } => {
                self.bind_tuple_elements(elements, *span, ty, modifier, is_top_level);
            }
            BindingTarget::Object { .. } => {}
        }
    }

    /// Binds a single identifier either onto an existing Pass-1 top-level symbol or as a new local symbol.
    fn bind_single_var_ident(
        &mut self,
        ident: &'ast kyanos_ast::Ident,
        ty: TyId,
        modifier: VarModifier,
        is_top_level: bool,
    ) {
        if is_top_level {
            if let Some(sym_id) = self.module.span_symbol(ident.span) {
                self.symbols.get_mut(sym_id).ty = Some(ty);
                self.state.infer.track_symbol(sym_id);
            }
            return;
        }
        let binding = match modifier {
            VarModifier::Let => BindingKind::Let,
            VarModifier::Const => BindingKind::Const,
        };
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

    /// Binds positional elements of a tuple destructuring pattern `[a, b, ...]` against `source_ty`.
    fn bind_tuple_elements(
        &mut self,
        elements: &'ast [TuplePatternElement],
        span: Span,
        source_ty: TyId,
        modifier: VarModifier,
        is_top_level: bool,
    ) {
        let resolved = self.state.infer.resolve_shallow(self.types, source_ty);
        let unwrapped = match self.types.get(resolved) {
            Ty::Reference { elem, .. } => *elem,
            _ => resolved,
        };
        let elem_tys: Option<Vec<TyId>> = match self.types.get(unwrapped) {
            Ty::Tuple(elems) => Some(elems.clone()),
            Ty::Error => None,
            _ => {
                let found = self.types.format_ty(resolved, self.symbols);
                self.diagnostics.push(diagnostic::type_mismatch(
                    self.file_id,
                    span,
                    &format!("tuple of {} element(s)", elements.len()),
                    &found,
                ));
                None
            }
        };

        let has_rest = elements.iter().any(|el| el.is_rest);
        if has_rest {
            for el in elements {
                if el.is_rest {
                    self.diagnostics.push(diagnostic::invalid_cast_or_operator(
                        self.file_id,
                        el.span,
                        "Rest element `...` in tuple destructuring is not yet supported",
                    ));
                }
            }
        } else if let Some(ref tys) = elem_tys {
            if tys.len() != elements.len() {
                let found = self.types.format_ty(resolved, self.symbols);
                self.diagnostics.push(diagnostic::type_mismatch(
                    self.file_id,
                    span,
                    &format!("tuple of {} element(s)", elements.len()),
                    &found,
                ));
            }
        }

        for (idx, el) in elements.iter().enumerate() {
            let elem_ty = if el.is_rest {
                self.types.error()
            } else {
                elem_tys
                    .as_ref()
                    .and_then(|tys| tys.get(idx).copied())
                    .unwrap_or_else(|| self.types.error())
            };
            self.bind_destructuring_pattern(&el.pattern, elem_ty, modifier, is_top_level);
        }
    }

    /// Recursively binds a pattern node inside a tuple destructuring target.
    fn bind_destructuring_pattern(
        &mut self,
        pattern: &'ast Pattern,
        ty: TyId,
        modifier: VarModifier,
        is_top_level: bool,
    ) {
        match &pattern.kind {
            PatternKind::Wildcard | PatternKind::Error => {}
            PatternKind::Var {
                modifier: pat_mod,
                name,
            } => {
                let eff_mod = pat_mod.unwrap_or(modifier);
                self.bind_single_var_ident(name, ty, eff_mod, is_top_level);
            }
            PatternKind::Tuple(sub_elems) => {
                self.bind_tuple_elements(sub_elems, pattern.span, ty, modifier, is_top_level);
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

    /// Checks a `return` statement against the enclosing function's return mode.
    fn check_return_stmt(&mut self, ret: &'ast kyanos_ast::ReturnStmt) {
        if self.state.defer_depth > 0 {
            self.diagnostics.push(diagnostic::invalid_control_flow(
                self.file_id,
                ret.span,
                "Cannot use `return` inside a `defer` statement",
            ));
            if let Some(val) = &ret.value {
                self.synth_expr(val);
            }
            return;
        }

        match self.state.ret_mode.clone() {
            ReturnMode::TopLevel => {
                self.diagnostics.push(diagnostic::invalid_control_flow(
                    self.file_id,
                    ret.span,
                    "`return` statement is only allowed inside a function or method",
                ));
                if let Some(val) = &ret.value {
                    self.synth_expr(val);
                }
            }
            ReturnMode::Explicit {
                expected,
                disallow_value,
            } => {
                if disallow_value {
                    if let Some(val) = &ret.value {
                        self.synth_expr(val);
                        self.diagnostics.push(diagnostic::type_mismatch(
                            self.file_id,
                            val.span,
                            "void",
                            "return value in constructor/setter",
                        ));
                    }
                } else if let Some(val) = &ret.value {
                    self.check_expr(val, expected);
                } else if expected != self.types.void() && !self.types.is_error(expected) {
                    let exp_str = self.types.format_ty(expected, self.symbols);
                    self.diagnostics.push(diagnostic::type_mismatch(
                        self.file_id,
                        ret.span,
                        &exp_str,
                        "void",
                    ));
                }
            }
            ReturnMode::Infer { .. } => {
                let val_ty = match &ret.value {
                    Some(val) => self.synth_expr(val),
                    None => self.types.void(),
                };
                self.merge_inferred_return_ty(val_ty, ret.span);
            }
        }
    }

    /// Merges `val_ty` (from `return` or `try`) into the active function's inferred return type.
    pub(crate) fn merge_inferred_return_ty(&mut self, val_ty: TyId, span: Span) {
        let ReturnMode::Infer { inferred } = self.state.ret_mode.clone() else {
            return;
        };
        let next_inferred = match inferred {
            None => Some(val_ty),
            Some(prev) => Some(self.merge_type_pair(prev, val_ty, span)),
        };
        self.state.ret_mode = ReturnMode::Infer {
            inferred: next_inferred,
        };
    }

    /// Unifies or widens two compatible types `prev` and `cur` (including `Result<T, E>` pairs).
    pub(crate) fn merge_type_pair(&mut self, prev: TyId, cur: TyId, span: Span) -> TyId {
        let p = self.state.infer.resolve_shallow(self.types, prev);
        let v = self.state.infer.resolve_shallow(self.types, cur);
        if self.types.is_error(p) || self.types.is_error(v) {
            return self.types.error();
        }
        if p == self.types.never() {
            return v;
        }
        if v == self.types.never() {
            return p;
        }
        if let (Some((p_ok, p_err)), Some((v_ok, v_err))) = (
            self.prelude.as_result(self.types, p),
            self.prelude.as_result(self.types, v),
        ) {
            let merged_ok = self.merge_type_pair(p_ok, v_ok, span);
            let merged_err = self.merge_type_pair(p_err, v_err, span);
            return self.prelude.result_ty(self.types, merged_ok, merged_err);
        }
        if subtype::is_assignable(self.types, self.symbols, self.prelude, v, p) {
            return p;
        }
        if subtype::is_assignable(self.types, self.symbols, self.prelude, p, v) {
            return v;
        }
        if let Some(common) =
            subtype::common_class_base(self.types, self.symbols, self.prelude, p, v)
        {
            return common;
        }
        if self.state.infer.try_assign_with_inference(
            self.types,
            self.symbols,
            self.prelude,
            self.diagnostics,
            self.file_id,
            self.options.pointer_width,
            p,
            v,
            span,
        ) {
            return v;
        }
        if self.state.infer.try_assign_with_inference(
            self.types,
            self.symbols,
            self.prelude,
            self.diagnostics,
            self.file_id,
            self.options.pointer_width,
            v,
            p,
            span,
        ) {
            return p;
        }
        if let Some(unified) = self.state.infer.unify(
            self.types,
            self.symbols,
            self.diagnostics,
            self.file_id,
            self.options.pointer_width,
            p,
            v,
            span,
        ) {
            return unified;
        }
        let p_str = self.types.format_ty(p, self.symbols);
        let v_str = self.types.format_ty(v, self.symbols);
        self.diagnostics.push(diagnostic::type_mismatch(
            self.file_id,
            span,
            &p_str,
            &v_str,
        ));
        p
    }

    /// Validates explicit `implements` clauses and `class` inheritance overrides across `program`.
    fn check_type_contracts(&mut self, program: &'ast Program, collected: &CollectedModule) {
        for elem in &program.elements {
            match elem {
                SourceElement::Decl(d) => self.check_decl_contracts(d, collected),
                SourceElement::Export(exp) => {
                    if let ExportKind::Decl(d) = &exp.kind {
                        self.check_decl_contracts(d, collected);
                    }
                }
                SourceElement::Stmt(stmt) => {
                    if let StmtKind::Decl(d) = &stmt.kind {
                        self.check_decl_contracts(d, collected);
                    }
                }
                SourceElement::Import(_) => {}
            }
        }
    }

    /// Checks `implements` conformance and inheritance overrides for a single declaration.
    fn check_decl_contracts(&mut self, decl: &'ast Decl, collected: &CollectedModule) {
        match &decl.kind {
            DeclKind::Struct(st) => {
                let Some(&struct_id) = collected.decl_symbols.get(&decl.id) else {
                    return;
                };
                let self_ty = self
                    .symbols
                    .get(struct_id)
                    .ty
                    .unwrap_or_else(|| self.types.error());
                let implements = match &self.symbols.get(struct_id).kind {
                    SymbolKind::Struct { implements, .. } => implements.clone(),
                    _ => Vec::new(),
                };
                let clause_spans: Vec<Span> = st.implements.iter().map(|t| t.span).collect();
                self.check_implements_list(self_ty, &implements, &clause_spans, st.name.span);
            }
            DeclKind::Class(cls) => {
                let Some(&class_id) = collected.decl_symbols.get(&decl.id) else {
                    return;
                };
                let (self_ty, base_class, implements) = match &self.symbols.get(class_id).kind {
                    SymbolKind::Class {
                        base_class,
                        implements,
                        ..
                    } => (
                        self.symbols
                            .get(class_id)
                            .ty
                            .unwrap_or_else(|| self.types.error()),
                        *base_class,
                        implements.clone(),
                    ),
                    _ => return,
                };
                let clause_spans: Vec<Span> = cls.implements.iter().map(|t| t.span).collect();
                self.check_implements_list(self_ty, &implements, &clause_spans, cls.name.span());

                if let Some(base_ty) = base_class {
                    self.check_class_overrides(class_id, cls, base_ty, collected);
                }
            }
            _ => {}
        }
    }

    /// Validates that `self_ty` structurally conforms to every interface in `implements`.
    fn check_implements_list(
        &mut self,
        self_ty: TyId,
        implements: &[TyId],
        clause_spans: &[Span],
        fallback_span: Span,
    ) {
        for (idx, &impl_ty) in implements.iter().enumerate() {
            let span = clause_spans.get(idx).copied().unwrap_or(fallback_span);
            let Ty::Named {
                symbol: iface_sym,
                type_args: iface_args,
            } = self.types.get(impl_ty).clone()
            else {
                continue;
            };
            if !matches!(
                self.symbols.get(iface_sym).kind,
                SymbolKind::Interface { .. }
            ) {
                continue;
            }
            if let Err(reasons) = subtype::check_interface_conformance(
                self.types,
                self.symbols,
                self.prelude,
                self_ty,
                iface_sym,
                &iface_args,
            ) {
                for msg in reasons {
                    self.diagnostics
                        .push(diagnostic::interface_conformance_error(
                            self.file_id,
                            span,
                            msg,
                        ));
                }
            }
        }
    }

    /// Validates member visibility and signature compatibility for all overridden members in `cls`.
    fn check_class_overrides(
        &mut self,
        class_id: SymbolId,
        cls: &'ast kyanos_ast::ClassDecl,
        base_ty: TyId,
        collected: &CollectedModule,
    ) {
        let class_name = self.symbols.get(class_id).name.clone();
        for member in &cls.members {
            match member {
                ClassMember::Constructor(_) => {}
                ClassMember::Field(field) => {
                    if field.is_static {
                        continue;
                    }
                    let Some(&field_sym) = collected.member_symbols.get(&field.span) else {
                        continue;
                    };
                    let field_name = match &field.name {
                        kyanos_ast::ClassElementName::Ident(id) => id.as_str(),
                        kyanos_ast::ClassElementName::Private(pid) => pid.as_str(),
                    };
                    let Some(base_member) = subtype::lookup_instance_member(
                        self.types,
                        self.symbols,
                        self.prelude,
                        base_ty,
                        field_name,
                    ) else {
                        continue;
                    };
                    if base_member.is_static {
                        continue;
                    }
                    let base_sym = self.symbols.get(base_member.symbol).clone();
                    if base_sym.visibility == Visibility::Private {
                        continue;
                    }
                    let der_sym = self.symbols.get(field_sym).clone();
                    self.check_override_visibility(
                        &class_name,
                        field_name,
                        der_sym.visibility,
                        field.name.span(),
                        base_sym.visibility,
                        base_sym.file_id,
                        base_sym.span,
                    );
                    match &base_sym.kind {
                        SymbolKind::Field {
                            is_readonly: base_ro,
                            ..
                        } => {
                            let der_ro = matches!(
                                der_sym.kind,
                                SymbolKind::Field {
                                    is_readonly: true,
                                    ..
                                }
                            );
                            if !*base_ro && der_ro {
                                self.diagnostics.push(diagnostic::invalid_declaration(
                                    self.file_id,
                                    field.span,
                                    format!(
                                        "Field `{}` in `{}` cannot override mutable inherited field with `readonly`",
                                        field_name, class_name
                                    ),
                                ));
                            }
                            let der_ty = der_sym.ty.unwrap_or_else(|| self.types.error());
                            let type_ok = if *base_ro {
                                subtype::is_assignable(
                                    self.types,
                                    self.symbols,
                                    self.prelude,
                                    der_ty,
                                    base_member.ty,
                                )
                            } else {
                                subtype::is_assignable(
                                    self.types,
                                    self.symbols,
                                    self.prelude,
                                    der_ty,
                                    base_member.ty,
                                ) && subtype::is_assignable(
                                    self.types,
                                    self.symbols,
                                    self.prelude,
                                    base_member.ty,
                                    der_ty,
                                )
                            };
                            if !type_ok {
                                let exp_str = self.types.format_ty(base_member.ty, self.symbols);
                                let got_str = self.types.format_ty(der_ty, self.symbols);
                                self.diagnostics.push(diagnostic::type_mismatch(
                                    self.file_id,
                                    field.span,
                                    &exp_str,
                                    &got_str,
                                ));
                            }
                        }
                        _ => {
                            self.diagnostics.push(diagnostic::invalid_declaration(
                                self.file_id,
                                field.span,
                                format!(
                                    "Property `{}` in `{}` cannot override non-field member in base class",
                                    field_name, class_name
                                ),
                            ));
                        }
                    }
                }
                ClassMember::Method(method) => {
                    if method.is_static {
                        continue;
                    }
                    let Some(&m_sym) = collected.member_symbols.get(&method.span) else {
                        continue;
                    };
                    let m_name = match &method.name {
                        kyanos_ast::ClassElementName::Ident(id) => id.as_str(),
                        kyanos_ast::ClassElementName::Private(pid) => pid.as_str(),
                    };
                    let Some(base_member) = subtype::lookup_instance_member(
                        self.types,
                        self.symbols,
                        self.prelude,
                        base_ty,
                        m_name,
                    ) else {
                        continue;
                    };
                    if base_member.is_static {
                        continue;
                    }
                    let base_sym = self.symbols.get(base_member.symbol).clone();
                    if base_sym.visibility == Visibility::Private {
                        continue;
                    }
                    let der_sym = self.symbols.get(m_sym).clone();
                    self.check_override_visibility(
                        &class_name,
                        m_name,
                        der_sym.visibility,
                        method.name.span(),
                        base_sym.visibility,
                        base_sym.file_id,
                        base_sym.span,
                    );
                    if !matches!(base_sym.kind, SymbolKind::Method { .. }) {
                        self.diagnostics.push(diagnostic::invalid_declaration(
                            self.file_id,
                            method.span,
                            format!(
                                "Method `{}` in `{}` cannot override non-method member in base class",
                                m_name, class_name
                            ),
                        ));
                        continue;
                    }
                    let der_ty = der_sym.ty.unwrap_or_else(|| self.types.error());
                    if let (Ty::Function(der_fn), Ty::Function(base_fn)) = (
                        self.types.get(der_ty).clone(),
                        self.types.get(base_member.ty).clone(),
                    ) {
                        let mut assumptions = HashSet::new();
                        if !subtype::is_function_subtype(
                            self.types,
                            self.symbols,
                            self.prelude,
                            &der_fn,
                            &base_fn,
                            &mut assumptions,
                        ) {
                            let exp_str = self.types.format_ty(base_member.ty, self.symbols);
                            let got_str = self.types.format_ty(der_ty, self.symbols);
                            self.diagnostics.push(
                                diagnostic::type_mismatch(
                                    self.file_id,
                                    method.span,
                                    &exp_str,
                                    &got_str,
                                )
                                .with_note(format!(
                                    "Method `{}` in `{}` has an incompatible override signature",
                                    m_name, class_name
                                )),
                            );
                        }
                    }
                }
                ClassMember::GetterSetter(gs) => {
                    if gs.is_static {
                        continue;
                    }
                    let Some(&func_sym) = collected.member_symbols.get(&gs.span) else {
                        continue;
                    };
                    let acc_name = match &gs.name {
                        kyanos_ast::ClassElementName::Ident(id) => id.as_str(),
                        kyanos_ast::ClassElementName::Private(pid) => pid.as_str(),
                    };
                    let Some(base_member) = subtype::lookup_instance_member(
                        self.types,
                        self.symbols,
                        self.prelude,
                        base_ty,
                        acc_name,
                    ) else {
                        continue;
                    };
                    if base_member.is_static {
                        continue;
                    }
                    let base_sym = self.symbols.get(base_member.symbol).clone();
                    if base_sym.visibility == Visibility::Private {
                        continue;
                    }
                    let SymbolKind::Accessor {
                        getter: base_get,
                        setter: base_set,
                        ..
                    } = base_sym.kind
                    else {
                        self.diagnostics.push(diagnostic::invalid_declaration(
                            self.file_id,
                            gs.span,
                            format!(
                                "Accessor `{}` in `{}` cannot override non-accessor member in base class",
                                acc_name, class_name
                            ),
                        ));
                        continue;
                    };
                    let der_func = self.symbols.get(func_sym).clone();
                    let der_sig = der_func.ty.unwrap_or_else(|| self.types.error());
                    match gs.kind {
                        AccessorKind::Get => {
                            if let Some(bg_id) = base_get {
                                let bg_sym = self.symbols.get(bg_id).clone();
                                if bg_sym.visibility != Visibility::Private {
                                    self.check_override_visibility(
                                        &class_name,
                                        acc_name,
                                        der_func.visibility,
                                        gs.name.span(),
                                        bg_sym.visibility,
                                        bg_sym.file_id,
                                        bg_sym.span,
                                    );
                                }
                                let raw_bg_sig = bg_sym.ty.unwrap_or_else(|| self.types.error());
                                let sub_bg_sig = subtype::substitute_owner_type_args(
                                    self.types,
                                    self.symbols,
                                    base_member.owner,
                                    &base_member.owner_type_args,
                                    raw_bg_sig,
                                );
                                if let (Ty::Function(df), Ty::Function(bf)) = (
                                    self.types.get(der_sig).clone(),
                                    self.types.get(sub_bg_sig).clone(),
                                ) {
                                    if !subtype::is_assignable(
                                        self.types,
                                        self.symbols,
                                        self.prelude,
                                        df.ret,
                                        bf.ret,
                                    ) {
                                        let exp_str = self.types.format_ty(bf.ret, self.symbols);
                                        let got_str = self.types.format_ty(df.ret, self.symbols);
                                        self.diagnostics.push(diagnostic::type_mismatch(
                                            self.file_id,
                                            gs.span,
                                            &exp_str,
                                            &got_str,
                                        ));
                                    }
                                }
                            }
                        }
                        AccessorKind::Set => {
                            if let Some(bs_id) = base_set {
                                let bs_sym = self.symbols.get(bs_id).clone();
                                if bs_sym.visibility != Visibility::Private {
                                    self.check_override_visibility(
                                        &class_name,
                                        acc_name,
                                        der_func.visibility,
                                        gs.name.span(),
                                        bs_sym.visibility,
                                        bs_sym.file_id,
                                        bs_sym.span,
                                    );
                                }
                                let raw_bs_sig = bs_sym.ty.unwrap_or_else(|| self.types.error());
                                let sub_bs_sig = subtype::substitute_owner_type_args(
                                    self.types,
                                    self.symbols,
                                    base_member.owner,
                                    &base_member.owner_type_args,
                                    raw_bs_sig,
                                );
                                if let (Ty::Function(df), Ty::Function(bf)) = (
                                    self.types.get(der_sig).clone(),
                                    self.types.get(sub_bs_sig).clone(),
                                ) {
                                    if let (Some(dp), Some(bp)) =
                                        (df.params.first(), bf.params.first())
                                    {
                                        if !subtype::is_assignable(
                                            self.types,
                                            self.symbols,
                                            self.prelude,
                                            bp.ty,
                                            dp.ty,
                                        ) {
                                            let exp_str = self.types.format_ty(bp.ty, self.symbols);
                                            let got_str = self.types.format_ty(dp.ty, self.symbols);
                                            self.diagnostics.push(diagnostic::type_mismatch(
                                                self.file_id,
                                                gs.span,
                                                &exp_str,
                                                &got_str,
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    /// Emits `E1008` when an overriding member narrows the visibility of a base-class member.
    #[allow(clippy::too_many_arguments)]
    fn check_override_visibility(
        &mut self,
        class_name: &str,
        member_name: &str,
        der_vis: Visibility,
        der_span: Span,
        base_vis: Visibility,
        base_file_id: FileId,
        base_span: Span,
    ) {
        if visibility_rank(der_vis) < visibility_rank(base_vis) {
            let mut diag = diagnostic::invalid_declaration(
                self.file_id,
                der_span,
                format!(
                    "Member `{}` in `{}` cannot narrow visibility from `{}` to `{}`",
                    member_name,
                    class_name,
                    subtype::visibility_label(base_vis),
                    subtype::visibility_label(der_vis),
                ),
            );
            if !base_span.is_dummy() {
                diag = diag.with_secondary_label(
                    base_file_id,
                    base_span,
                    format!(
                        "base member `{}` declared `{}` here",
                        member_name,
                        subtype::visibility_label(base_vis)
                    ),
                );
            }
            self.diagnostics.push(diag);
        }
    }
}

/// Maps member [`Visibility`] to a monotonic wideness rank for override checking.
#[inline]
const fn visibility_rank(vis: Visibility) -> u8 {
    match vis {
        Visibility::Private => 0,
        Visibility::Protected => 1,
        Visibility::ModulePrivate => 2,
        Visibility::Public => 3,
    }
}

/// Returns `true` if `stmt` (unwrapping nested labels) is a loop statement.
fn is_loop_stmt(stmt: &Stmt) -> bool {
    match &stmt.kind {
        StmtKind::While(_) | StmtKind::DoWhile(_) | StmtKind::For(_) => true,
        StmtKind::Labeled(inner) => is_loop_stmt(&inner.statement),
        _ => false,
    }
}
