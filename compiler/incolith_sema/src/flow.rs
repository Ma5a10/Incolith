// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Flow-sensitive tracking (`FlowEnv`) for Pass 3 and Pass 4 post-analysis safety checks.
//!
//! Pass 4 covers:
//! - `struct` and anonymous struct mutating-method fixed-point detection (`E3003`)
//! - Strict second-class borrow escape checking (`E3007`)
//! - Same-call aliasing and NLL-style local borrow exclusivity (`E3008`)
//! - Non-`void`/`never` `return` exhaustiveness (`E3005`) and unreachable code warnings (`W1002`)
//! - Concurrency safety: `Channel<T>` / `spawn` static `Sendable` and capture checks (`E3009`)

use std::collections::{HashMap, HashSet};

use incolith_ast::{
    Argument, ArrowBody, AssignOp, BindingTarget, Block, ClassMember, Decl, DeclKind, EnumVariant,
    ExportKind, Expr, ExprKind, ExternMember, ForInit, ForStmt, InterfaceMember, LiteralKind,
    MemberProperty, NodeId, ObjectMember, ObjectMethod, PostfixUnaryOp, PrefixUnaryOp, Program,
    SourceElement, Span, Stmt, StmtKind, StructFieldInit, StructMember, SwitchCase, SwitchExprArm,
    TemplateStringPart, VariableDecl,
};
use incolith_diag::{DiagnosticBag, FileId};

use crate::collect::CollectedModule;
use crate::diagnostic;
use crate::model::{CaptureTarget, ModuleSema, Resolution, SemanticModel};
use crate::prelude::PreludeSymbols;
use crate::symbol::{BindingKind, ModuleId, SymbolId, SymbolKind, SymbolTable};
use crate::types::{PrimitiveTy, Ty, TyId, TypeInterner};

// ---------------------------------------------------------------------------
// Layer 1: Pass 3 Real-Time Flow Environment
// ---------------------------------------------------------------------------

/// Tracks definite assignment, type narrowing, and reachability along a Pass 3 control-flow path.
#[derive(Debug, Clone)]
pub(crate) struct FlowEnv {
    /// Variables declared without an initializer (`let x;`) visible on this path.
    tracked_uninitialized: HashSet<SymbolId>,
    /// Subset of `tracked_uninitialized` guaranteed to have been assigned on all incoming paths.
    assigned: HashSet<SymbolId>,
    /// Flow-sensitive narrowed types for local variables and parameters (`Symbol.ty` stays declared).
    narrowed: HashMap<SymbolId, TyId>,
    /// Whether the current program point is reachable from the entry of the enclosing block.
    pub reachable: bool,
}

impl FlowEnv {
    /// Creates an empty, reachable [`FlowEnv`].
    #[inline]
    pub(crate) fn new() -> Self {
        Self {
            tracked_uninitialized: HashSet::new(),
            assigned: HashSet::new(),
            narrowed: HashMap::new(),
            reachable: true,
        }
    }

    /// Marks `sym` as an uninitialized `let` binding requiring assignment before read.
    #[inline]
    pub(crate) fn register_uninitialized(&mut self, sym: SymbolId) {
        self.tracked_uninitialized.insert(sym);
        self.assigned.remove(&sym);
    }

    /// Records a definite assignment to `sym` along the current path.
    #[inline]
    pub(crate) fn mark_assigned(&mut self, sym: SymbolId) {
        if self.tracked_uninitialized.contains(&sym) {
            self.assigned.insert(sym);
        }
    }

    /// Returns `true` if `sym` is tracked as uninitialized and has not yet been assigned here.
    #[inline]
    pub(crate) fn is_unassigned(&self, sym: SymbolId) -> bool {
        self.tracked_uninitialized.contains(&sym) && !self.assigned.contains(&sym)
    }

    /// Records a narrowed type `ty` for `sym` on the current path.
    #[inline]
    pub(crate) fn narrow(&mut self, sym: SymbolId, ty: TyId) {
        self.narrowed.insert(sym, ty);
    }

    /// Clears any active narrowing for `sym` on the current path.
    #[inline]
    pub(crate) fn reset_narrowing(&mut self, sym: SymbolId) {
        self.narrowed.remove(&sym);
    }

    /// Returns the active narrowed [`TyId`] for `sym`, if any.
    #[inline]
    pub(crate) fn narrowed_type(&self, sym: SymbolId) -> Option<TyId> {
        self.narrowed.get(&sym).copied()
    }

    /// Joins two incoming control-flow environments conservatively.
    pub(crate) fn join(a: &Self, b: &Self) -> Self {
        match (a.reachable, b.reachable) {
            (false, false) => a.clone(),
            (false, true) => b.clone(),
            (true, false) => a.clone(),
            (true, true) => {
                let mut tracked = a.tracked_uninitialized.clone();
                tracked.extend(&b.tracked_uninitialized);

                let mut assigned = HashSet::new();
                for &sym in &tracked {
                    if !a.is_unassigned(sym) && !b.is_unassigned(sym) {
                        assigned.insert(sym);
                    }
                }

                let mut narrowed = HashMap::new();
                for (&sym, &ty_a) in &a.narrowed {
                    if b.narrowed.get(&sym) == Some(&ty_a) {
                        narrowed.insert(sym, ty_a);
                    }
                }

                Self {
                    tracked_uninitialized: tracked,
                    assigned,
                    narrowed,
                    reachable: true,
                }
            }
        }
    }

    /// Joins a base environment with zero or more additional branch exit environments.
    pub(crate) fn join_many<'a>(envs: impl IntoIterator<Item = &'a Self>) -> Self {
        let mut iter = envs.into_iter();
        let Some(first) = iter.next() else {
            let mut empty = Self::new();
            empty.reachable = false;
            return empty;
        };
        let mut acc = first.clone();
        for env in iter {
            acc = Self::join(&acc, env);
        }
        acc
    }

    /// Derives the initial flow environment for a nested closure body.
    ///
    /// Keeps narrowing only for immutable (`const`/`using`) outer bindings and clears
    /// definite-assignment tracking because unassigned outer captures are rejected at closure creation.
    pub(crate) fn for_closure(&self, symbols: &SymbolTable) -> Self {
        let mut narrowed = HashMap::new();
        for (&sym, &ty) in &self.narrowed {
            if matches!(
                symbols.get(sym).kind,
                SymbolKind::Variable {
                    binding: BindingKind::Const | BindingKind::Using,
                    is_global: false,
                }
            ) {
                narrowed.insert(sym, ty);
            }
        }
        Self {
            tracked_uninitialized: HashSet::new(),
            assigned: HashSet::new(),
            narrowed,
            reachable: true,
        }
    }

    /// Invalidates active narrowing for mutable bindings whose names appear in `names`.
    pub(crate) fn invalidate_narrowing_for_names(
        &mut self,
        symbols: &SymbolTable,
        names: &HashSet<String>,
    ) {
        if names.is_empty() || self.narrowed.is_empty() {
            return;
        }
        self.narrowed.retain(|&sym, _| {
            let info = symbols.get(sym);
            let is_mutable = matches!(
                info.kind,
                SymbolKind::Variable {
                    binding: BindingKind::Let | BindingKind::Param | BindingKind::RestParam,
                    is_global: false,
                }
            );
            !(is_mutable && names.contains(&info.name))
        });
    }
}

impl Default for FlowEnv {
    fn default() -> Self {
        Self::new()
    }
}

/// Collects `break`/`continue` exit [`FlowEnv`] snapshots for an enclosing loop or labeled statement.
#[derive(Debug, Clone)]
pub(crate) struct FlowTarget {
    pub label: Option<String>,
    pub is_loop: bool,
    pub break_envs: Vec<FlowEnv>,
    pub continue_envs: Vec<FlowEnv>,
}

impl FlowTarget {
    /// Creates a new [`FlowTarget`] for a loop or labeled statement.
    #[inline]
    pub(crate) fn new(label: Option<String>, is_loop: bool) -> Self {
        Self {
            label,
            is_loop,
            break_envs: Vec::new(),
            continue_envs: Vec::new(),
        }
    }
}

/// Returns `true` if `expr` (stripping parens and constant negation) evaluates to literal `true`.
pub(crate) fn is_const_true_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Parenthesized(inner) => is_const_true_expr(inner),
        ExprKind::Literal(lit) => matches!(lit.kind, LiteralKind::Bool(true)),
        ExprKind::UnaryPrefix {
            op: PrefixUnaryOp::Not,
            target,
        } => is_const_false_expr(target),
        _ => false,
    }
}

/// Returns `true` if `expr` (stripping parens and constant negation) evaluates to literal `false`.
pub(crate) fn is_const_false_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Parenthesized(inner) => is_const_false_expr(inner),
        ExprKind::Literal(lit) => matches!(lit.kind, LiteralKind::Bool(false)),
        ExprKind::UnaryPrefix {
            op: PrefixUnaryOp::Not,
            target,
        } => is_const_true_expr(target),
        _ => false,
    }
}

/// Collects root identifier names mutated or addressed anywhere inside `stmt` (used for loop pre-scans).
pub(crate) fn collect_mutated_ident_names_in_stmt(stmt: &Stmt, out: &mut HashSet<String>) {
    match &stmt.kind {
        StmtKind::Block(block) => {
            for s in &block.statements {
                collect_mutated_ident_names_in_stmt(s, out);
            }
        }
        StmtKind::Variable(vs) => {
            for vd in &vs.declarations {
                if let Some(init) = &vd.init {
                    collect_mutated_ident_names_in_expr(init, out);
                }
            }
        }
        StmtKind::Using(us) => collect_mutated_ident_names_in_expr(&us.init, out),
        StmtKind::If(i) => {
            collect_mutated_ident_names_in_expr(&i.condition, out);
            collect_mutated_ident_names_in_stmt(&i.then_branch, out);
            if let Some(else_b) = &i.else_branch {
                collect_mutated_ident_names_in_stmt(else_b, out);
            }
        }
        StmtKind::While(w) => {
            collect_mutated_ident_names_in_expr(&w.condition, out);
            collect_mutated_ident_names_in_stmt(&w.body, out);
        }
        StmtKind::DoWhile(dw) => {
            collect_mutated_ident_names_in_stmt(&dw.body, out);
            collect_mutated_ident_names_in_expr(&dw.condition, out);
        }
        StmtKind::For(for_stmt) => match for_stmt.as_ref() {
            ForStmt::Standard {
                init,
                test,
                update,
                body,
            } => {
                if let Some(fi) = init {
                    match fi {
                        ForInit::Let(decls) | ForInit::Const(decls) => {
                            for vd in decls {
                                if let Some(init_expr) = &vd.init {
                                    collect_mutated_ident_names_in_expr(init_expr, out);
                                }
                            }
                        }
                        ForInit::Expr(exprs) => {
                            for e in exprs {
                                collect_mutated_ident_names_in_expr(e, out);
                            }
                        }
                    }
                }
                if let Some(t) = test {
                    collect_mutated_ident_names_in_expr(t, out);
                }
                if let Some(upd) = update {
                    for e in upd {
                        collect_mutated_ident_names_in_expr(e, out);
                    }
                }
                collect_mutated_ident_names_in_stmt(body, out);
            }
            ForStmt::Iteration { iterable, body, .. } => {
                collect_mutated_ident_names_in_expr(iterable, out);
                collect_mutated_ident_names_in_stmt(body, out);
            }
        },
        StmtKind::Labeled(ls) => collect_mutated_ident_names_in_stmt(&ls.statement, out),
        StmtKind::Return(r) => {
            if let Some(val) = &r.value {
                collect_mutated_ident_names_in_expr(val, out);
            }
        }
        StmtKind::Unsafe(u) => {
            for s in &u.block.statements {
                collect_mutated_ident_names_in_stmt(s, out);
            }
        }
        StmtKind::Defer(d) => collect_mutated_ident_names_in_stmt(&d.statement, out),
        StmtKind::Expr(e) => collect_mutated_ident_names_in_expr(e, out),
        StmtKind::Switch(sw) => {
            collect_mutated_ident_names_in_expr(&sw.target, out);
            for case in &sw.cases {
                match case {
                    SwitchCase::Case { guard, body, .. } => {
                        if let Some(g) = guard {
                            collect_mutated_ident_names_in_expr(g, out);
                        }
                        for s in body {
                            collect_mutated_ident_names_in_stmt(s, out);
                        }
                    }
                    SwitchCase::Default { body, .. } => {
                        for s in body {
                            collect_mutated_ident_names_in_stmt(s, out);
                        }
                    }
                }
            }
        }
        StmtKind::Decl(d) => match &d.kind {
            DeclKind::Variable(vs) => {
                for vd in &vs.declarations {
                    if let Some(init) = &vd.init {
                        collect_mutated_ident_names_in_expr(init, out);
                    }
                }
            }
            DeclKind::Using(us) => collect_mutated_ident_names_in_expr(&us.init, out),
            _ => {}
        },
        StmtKind::Break(_)
        | StmtKind::Continue(_)
        | StmtKind::Debugger
        | StmtKind::Empty
        | StmtKind::Error => {}
    }
}

/// Collects root identifier names mutated or addressed inside `expr` (used for loop pre-scans).
pub(crate) fn collect_mutated_ident_names_in_expr(expr: &Expr, out: &mut HashSet<String>) {
    match &expr.kind {
        ExprKind::Assign { target, value, .. } => {
            record_root_ident_name(target, out);
            collect_mutated_ident_names_in_expr(target, out);
            collect_mutated_ident_names_in_expr(value, out);
        }
        ExprKind::UnaryPrefix { op, target } => {
            if matches!(
                op,
                PrefixUnaryOp::PreInc | PrefixUnaryOp::PreDec | PrefixUnaryOp::AddressOf
            ) {
                record_root_ident_name(target, out);
            }
            collect_mutated_ident_names_in_expr(target, out);
        }
        ExprKind::UnaryPostfix { op, target } => {
            if matches!(op, PostfixUnaryOp::PostInc | PostfixUnaryOp::PostDec) {
                record_root_ident_name(target, out);
            }
            collect_mutated_ident_names_in_expr(target, out);
        }
        ExprKind::Parenthesized(inner)
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TypeTest { expr: inner, .. } => {
            collect_mutated_ident_names_in_expr(inner, out);
        }
        ExprKind::Sequence(exprs) => {
            for e in exprs {
                collect_mutated_ident_names_in_expr(e, out);
            }
        }
        ExprKind::Array(elems) => {
            for el in elems {
                collect_mutated_ident_names_in_expr(&el.expr, out);
            }
        }
        ExprKind::Object(members) => {
            for m in members {
                match m {
                    ObjectMember::Property { value, .. } => {
                        collect_mutated_ident_names_in_expr(value, out);
                    }
                    ObjectMember::Spread { expr, .. } => {
                        collect_mutated_ident_names_in_expr(expr, out);
                    }
                    ObjectMember::Method(_) | ObjectMember::Shorthand { .. } => {}
                }
            }
        }
        ExprKind::StructInstantiation(si) => {
            for f in &si.fields {
                match f {
                    StructFieldInit::Field { value: Some(v), .. } => {
                        collect_mutated_ident_names_in_expr(v, out);
                    }
                    StructFieldInit::Spread { expr, .. } => {
                        collect_mutated_ident_names_in_expr(expr, out);
                    }
                    StructFieldInit::Field { value: None, .. } => {}
                }
            }
        }
        ExprKind::ArrowFunction(_) => {
            // Closures do not inherit mutable outer narrowing; skip to avoid unrelated invalidation.
        }
        ExprKind::Switch { target, arms } => {
            collect_mutated_ident_names_in_expr(target, out);
            for arm in arms {
                match arm {
                    SwitchExprArm::Case { guard, body, .. } => {
                        if let Some(g) = guard {
                            collect_mutated_ident_names_in_expr(g, out);
                        }
                        collect_mutated_ident_names_in_expr(body, out);
                    }
                    SwitchExprArm::Default { body, .. } => {
                        collect_mutated_ident_names_in_expr(body, out);
                    }
                }
            }
        }
        ExprKind::Unsafe(block) => {
            for s in &block.statements {
                collect_mutated_ident_names_in_stmt(s, out);
            }
        }
        ExprKind::TemplateString(parts) => {
            for part in parts {
                if let TemplateStringPart::Expr(e) = part {
                    collect_mutated_ident_names_in_expr(e, out);
                }
            }
        }
        ExprKind::Index { target, index, .. } => {
            collect_mutated_ident_names_in_expr(target, out);
            collect_mutated_ident_names_in_expr(index, out);
        }
        ExprKind::Member { target, .. } => {
            collect_mutated_ident_names_in_expr(target, out);
        }
        ExprKind::Call { callee, args, .. } => {
            collect_mutated_ident_names_in_expr(callee, out);
            for arg in args {
                collect_mutated_ident_names_in_expr(&arg.expr, out);
            }
        }
        ExprKind::New { callee, args, .. } => {
            collect_mutated_ident_names_in_expr(callee, out);
            if let Some(list) = args {
                for arg in list {
                    collect_mutated_ident_names_in_expr(&arg.expr, out);
                }
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_mutated_ident_names_in_expr(left, out);
            collect_mutated_ident_names_in_expr(right, out);
        }
        ExprKind::Ternary {
            condition,
            then_expr,
            else_expr,
        } => {
            collect_mutated_ident_names_in_expr(condition, out);
            collect_mutated_ident_names_in_expr(then_expr, out);
            collect_mutated_ident_names_in_expr(else_expr, out);
        }
        ExprKind::Literal(_)
        | ExprKind::Ident(_)
        | ExprKind::This
        | ExprKind::Super
        | ExprKind::Sizeof(_)
        | ExprKind::PredefinedTypeMember { .. }
        | ExprKind::Error => {}
    }
}

/// Inserts the root identifier name of `expr` into `out` if `expr` is directly rooted at an ident.
fn record_root_ident_name(expr: &Expr, out: &mut HashSet<String>) {
    match &expr.kind {
        ExprKind::Parenthesized(inner) => record_root_ident_name(inner, out),
        ExprKind::Ident(id) => {
            out.insert(id.as_str().to_string());
        }
        ExprKind::Member { target, .. } | ExprKind::Index { target, .. } => {
            record_root_ident_name(target, out);
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Layer 2: Pass 4 Post-Analysis Driver
// ---------------------------------------------------------------------------

/// Executes Pass 4 post-analysis safety checks over `program` after Pass 3 finishes.
pub(crate) fn check_module(
    model: &mut SemanticModel,
    diagnostics: &mut DiagnosticBag,
    module_id: ModuleId,
    file_id: FileId,
    program: &Program,
    collected: &CollectedModule,
) {
    let mut checker = Pass4Checker {
        model,
        diagnostics,
        module_id,
        file_id,
        collected,
        mutating_anon_methods: HashMap::new(),
        anon_var_origin: HashMap::new(),
        reported_escape_spans: HashSet::new(),
        reported_sendable_spans: HashSet::new(),
    };

    checker.run_mutating_methods_pass(program);
    checker.run_borrow_escape_pass(program);
    checker.run_exclusivity_pass(program);
    checker.run_return_and_reachability_pass(program);
    checker.run_concurrency_safety_pass(program);
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StructThisImmutable {
    Mutable,
    Closure,
    AsyncMethod,
}

/// Stateful Pass 4 post-analysis driver inspecting the resolved `SemanticModel` and AST.
struct Pass4Checker<'a> {
    model: &'a mut SemanticModel,
    diagnostics: &'a mut DiagnosticBag,
    module_id: ModuleId,
    file_id: FileId,
    collected: &'a CollectedModule,
    /// Maps an anonymous object literal `NodeId` to its set of detected mutating method names.
    mutating_anon_methods: HashMap<NodeId, HashSet<String>>,
    /// Maps local/top-level variables initialized directly from an object literal to its `NodeId`.
    anon_var_origin: HashMap<SymbolId, NodeId>,
    /// Tracks spans where `E3007` was already emitted to avoid duplicate noise.
    reported_escape_spans: HashSet<Span>,
    /// Tracks spans where `E3009` was already emitted to avoid duplicate noise.
    reported_sendable_spans: HashSet<Span>,
}

impl<'a> Pass4Checker<'a> {
    /// Returns the active module side-table.
    #[inline]
    fn module(&self) -> &ModuleSema {
        self.model
            .module(self.module_id)
            .expect("entry module must exist during Pass 4")
    }

    /// Returns the shared type interner.
    #[inline]
    fn types(&self) -> &TypeInterner {
        &self.model.types
    }

    /// Returns the shared symbol table.
    #[inline]
    fn symbols(&self) -> &SymbolTable {
        &self.model.symbols
    }

    /// Returns the Prelude symbol index.
    #[inline]
    fn prelude(&self) -> &PreludeSymbols {
        &self.model.prelude
    }

    // -----------------------------------------------------------------------
    // Sub-pass 4A: Struct & Anonymous Struct Mutating Methods (E3003)
    // -----------------------------------------------------------------------

    /// Detects mutating `struct`/anonymous-struct methods via fixed-point propagation and checks call sites.
    fn run_mutating_methods_pass(&mut self, program: &Program) {
        let mut struct_methods: Vec<(SymbolId, &Block)> = Vec::new();
        for elem in &program.elements {
            self.collect_struct_methods_in_element(elem, &mut struct_methods);
        }

        // Phase 1: Direct mutation scan and intra-struct call-graph collection.
        let mut direct_mutating: HashSet<SymbolId> = HashSet::new();
        let mut call_edges: Vec<(SymbolId, SymbolId)> = Vec::new();
        for &(m_sym, body) in &struct_methods {
            let mut is_mut = false;
            self.scan_struct_method_body(body, m_sym, &mut is_mut, &mut call_edges);
            if is_mut {
                direct_mutating.insert(m_sym);
            }
        }

        // Phase 2: Fixed-point propagation across `this.otherMethod()` and `this.valField.m()`.
        let mut mutating = direct_mutating;
        loop {
            let mut changed = false;
            for &(caller, callee) in &call_edges {
                if mutating.contains(&callee) && mutating.insert(caller) {
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for sym in mutating {
            self.model.mark_mutating_method(sym);
        }

        // Phase 3: Detect mutating anonymous object literal methods and variable origins.
        self.scan_anon_objects_in_program(program);

        // Phase 4: Reject mutating method calls on immutable or temporary receivers (`E3003`).
        for elem in &program.elements {
            self.check_mutating_calls_in_element(elem, StructThisImmutable::Mutable);
        }
    }

    /// Collects all instance methods belonging to `struct` declarations inside `elem`.
    fn collect_struct_methods_in_element<'ast>(
        &self,
        elem: &'ast SourceElement,
        out: &mut Vec<(SymbolId, &'ast Block)>,
    ) {
        let decl = match elem {
            SourceElement::Decl(d) => d,
            SourceElement::Export(exp) => match &exp.kind {
                ExportKind::Decl(d) => d,
                _ => return,
            },
            SourceElement::Stmt(stmt) => match &stmt.kind {
                StmtKind::Decl(d) => d,
                _ => return,
            },
            SourceElement::Import(_) => return,
        };
        if let DeclKind::Struct(st) = &decl.kind {
            for member in &st.members {
                if let StructMember::Method(method) = member {
                    if !method.is_static && !method.is_async {
                        if let Some(&m_sym) = self.collected.member_symbols.get(&method.span) {
                            out.push((m_sym, &method.body));
                        }
                    }
                }
            }
        }
    }

    /// Scans a `struct` method body for direct value-slot mutations and `this`-rooted calls.
    fn scan_struct_method_body(
        &self,
        block: &Block,
        caller_sym: SymbolId,
        is_mut: &mut bool,
        edges: &mut Vec<(SymbolId, SymbolId)>,
    ) {
        for stmt in &block.statements {
            self.scan_struct_method_stmt(stmt, caller_sym, is_mut, edges);
        }
    }

    /// Scans a statement inside a `struct` method body for direct mutations or outgoing calls.
    fn scan_struct_method_stmt(
        &self,
        stmt: &Stmt,
        caller_sym: SymbolId,
        is_mut: &mut bool,
        edges: &mut Vec<(SymbolId, SymbolId)>,
    ) {
        match &stmt.kind {
            StmtKind::Block(b) => self.scan_struct_method_body(b, caller_sym, is_mut, edges),
            StmtKind::Unsafe(u) => {
                self.scan_struct_method_body(&u.block, caller_sym, is_mut, edges)
            }
            StmtKind::Variable(vs) => {
                for vd in &vs.declarations {
                    if let Some(init) = &vd.init {
                        self.scan_struct_method_expr(init, caller_sym, is_mut, edges);
                    }
                }
            }
            StmtKind::Using(us) => {
                self.scan_struct_method_expr(&us.init, caller_sym, is_mut, edges)
            }
            StmtKind::If(i) => {
                self.scan_struct_method_expr(&i.condition, caller_sym, is_mut, edges);
                self.scan_struct_method_stmt(&i.then_branch, caller_sym, is_mut, edges);
                if let Some(else_b) = &i.else_branch {
                    self.scan_struct_method_stmt(else_b, caller_sym, is_mut, edges);
                }
            }
            StmtKind::While(w) => {
                self.scan_struct_method_expr(&w.condition, caller_sym, is_mut, edges);
                self.scan_struct_method_stmt(&w.body, caller_sym, is_mut, edges);
            }
            StmtKind::DoWhile(dw) => {
                self.scan_struct_method_stmt(&dw.body, caller_sym, is_mut, edges);
                self.scan_struct_method_expr(&dw.condition, caller_sym, is_mut, edges);
            }
            StmtKind::For(fs) => match fs.as_ref() {
                ForStmt::Standard {
                    init,
                    test,
                    update,
                    body,
                } => {
                    if let Some(fi) = init {
                        match fi {
                            ForInit::Let(decls) | ForInit::Const(decls) => {
                                for vd in decls {
                                    if let Some(init_e) = &vd.init {
                                        self.scan_struct_method_expr(
                                            init_e, caller_sym, is_mut, edges,
                                        );
                                    }
                                }
                            }
                            ForInit::Expr(exprs) => {
                                for e in exprs {
                                    self.scan_struct_method_expr(e, caller_sym, is_mut, edges);
                                }
                            }
                        }
                    }
                    if let Some(t) = test {
                        self.scan_struct_method_expr(t, caller_sym, is_mut, edges);
                    }
                    if let Some(upd) = update {
                        for e in upd {
                            self.scan_struct_method_expr(e, caller_sym, is_mut, edges);
                        }
                    }
                    self.scan_struct_method_stmt(body, caller_sym, is_mut, edges);
                }
                ForStmt::Iteration { iterable, body, .. } => {
                    self.scan_struct_method_expr(iterable, caller_sym, is_mut, edges);
                    self.scan_struct_method_stmt(body, caller_sym, is_mut, edges);
                }
            },
            StmtKind::Labeled(ls) => {
                self.scan_struct_method_stmt(&ls.statement, caller_sym, is_mut, edges)
            }
            StmtKind::Return(r) => {
                if let Some(v) = &r.value {
                    self.scan_struct_method_expr(v, caller_sym, is_mut, edges);
                }
            }
            StmtKind::Defer(d) => {
                self.scan_struct_method_stmt(&d.statement, caller_sym, is_mut, edges)
            }
            StmtKind::Expr(e) => self.scan_struct_method_expr(e, caller_sym, is_mut, edges),
            StmtKind::Switch(sw) => {
                self.scan_struct_method_expr(&sw.target, caller_sym, is_mut, edges);
                for case in &sw.cases {
                    match case {
                        SwitchCase::Case { guard, body, .. } => {
                            if let Some(g) = guard {
                                self.scan_struct_method_expr(g, caller_sym, is_mut, edges);
                            }
                            for s in body {
                                self.scan_struct_method_stmt(s, caller_sym, is_mut, edges);
                            }
                        }
                        SwitchCase::Default { body, .. } => {
                            for s in body {
                                self.scan_struct_method_stmt(s, caller_sym, is_mut, edges);
                            }
                        }
                    }
                }
            }
            StmtKind::Decl(d) => match &d.kind {
                DeclKind::Variable(vs) => {
                    for vd in &vs.declarations {
                        if let Some(init) = &vd.init {
                            self.scan_struct_method_expr(init, caller_sym, is_mut, edges);
                        }
                    }
                }
                DeclKind::Using(us) => {
                    self.scan_struct_method_expr(&us.init, caller_sym, is_mut, edges)
                }
                _ => {}
            },
            StmtKind::Break(_)
            | StmtKind::Continue(_)
            | StmtKind::Debugger
            | StmtKind::Empty
            | StmtKind::Error => {}
        }
    }

    /// Scans an expression inside a `struct` method body for direct value-slot mutations.
    fn scan_struct_method_expr(
        &self,
        expr: &Expr,
        caller_sym: SymbolId,
        is_mut: &mut bool,
        edges: &mut Vec<(SymbolId, SymbolId)>,
    ) {
        match &expr.kind {
            ExprKind::Assign { target, value, .. } => {
                if self.is_mutating_this_slot(target) {
                    *is_mut = true;
                }
                self.scan_struct_method_expr(target, caller_sym, is_mut, edges);
                self.scan_struct_method_expr(value, caller_sym, is_mut, edges);
            }
            ExprKind::UnaryPrefix { op, target } => {
                match op {
                    PrefixUnaryOp::PreInc | PrefixUnaryOp::PreDec => {
                        if self.is_mutating_this_slot(target) {
                            *is_mut = true;
                        }
                    }
                    PrefixUnaryOp::AddressOf => {
                        let ref_is_mut = self.module().node_type(expr.id).is_some_and(|ty| {
                            matches!(
                                self.types().get(ty),
                                Ty::Reference {
                                    is_const: false,
                                    ..
                                } | Ty::Pointer {
                                    is_const: false,
                                    ..
                                }
                            )
                        });
                        if ref_is_mut && self.is_value_this_chain(target) {
                            *is_mut = true;
                        }
                    }
                    _ => {}
                }
                self.scan_struct_method_expr(target, caller_sym, is_mut, edges);
            }
            ExprKind::UnaryPostfix { op, target } => {
                if matches!(op, PostfixUnaryOp::PostInc | PostfixUnaryOp::PostDec)
                    && self.is_mutating_this_slot(target)
                {
                    *is_mut = true;
                }
                self.scan_struct_method_expr(target, caller_sym, is_mut, edges);
            }
            ExprKind::Call { callee, args, .. } => {
                let callee_inner = unwrap_parens(callee);
                if let ExprKind::Member {
                    target: recv,
                    property: MemberProperty::Ident(prop),
                    is_optional: false,
                } = &callee_inner.kind
                {
                    if self.is_value_this_chain(recv) {
                        if prop.as_str() == "asSpan" {
                            if let Some(recv_ty) = self.module().node_type(recv.id) {
                                if matches!(self.types().get(recv_ty), Ty::FixedArray { .. }) {
                                    *is_mut = true;
                                }
                            }
                        } else if let Some(Resolution::Member(callee_sym)) =
                            self.module().resolution(callee_inner.id)
                        {
                            if matches!(
                                self.symbols().get(callee_sym).kind,
                                SymbolKind::Method { .. }
                            ) {
                                edges.push((caller_sym, callee_sym));
                            }
                        }
                    }
                }
                self.scan_struct_method_expr(callee, caller_sym, is_mut, edges);
                for arg in args {
                    self.scan_struct_method_expr(&arg.expr, caller_sym, is_mut, edges);
                }
            }
            // Arrow functions capture `this` by immutable snapshot and cannot mutate it.
            ExprKind::ArrowFunction(_) | ExprKind::Object(_) => {}
            ExprKind::Parenthesized(inner)
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TypeTest { expr: inner, .. } => {
                self.scan_struct_method_expr(inner, caller_sym, is_mut, edges);
            }
            ExprKind::Sequence(exprs) => {
                for e in exprs {
                    self.scan_struct_method_expr(e, caller_sym, is_mut, edges);
                }
            }
            ExprKind::Array(elems) => {
                for el in elems {
                    self.scan_struct_method_expr(&el.expr, caller_sym, is_mut, edges);
                }
            }
            ExprKind::StructInstantiation(si) => {
                for f in &si.fields {
                    match f {
                        StructFieldInit::Field { value: Some(v), .. } => {
                            self.scan_struct_method_expr(v, caller_sym, is_mut, edges);
                        }
                        StructFieldInit::Spread { expr, .. } => {
                            self.scan_struct_method_expr(expr, caller_sym, is_mut, edges);
                        }
                        StructFieldInit::Field { value: None, .. } => {}
                    }
                }
            }
            ExprKind::Switch { target, arms } => {
                self.scan_struct_method_expr(target, caller_sym, is_mut, edges);
                for arm in arms {
                    match arm {
                        SwitchExprArm::Case { guard, body, .. } => {
                            if let Some(g) = guard {
                                self.scan_struct_method_expr(g, caller_sym, is_mut, edges);
                            }
                            self.scan_struct_method_expr(body, caller_sym, is_mut, edges);
                        }
                        SwitchExprArm::Default { body, .. } => {
                            self.scan_struct_method_expr(body, caller_sym, is_mut, edges);
                        }
                    }
                }
            }
            ExprKind::Unsafe(b) => self.scan_struct_method_body(b, caller_sym, is_mut, edges),
            ExprKind::TemplateString(parts) => {
                for p in parts {
                    if let TemplateStringPart::Expr(e) = p {
                        self.scan_struct_method_expr(e, caller_sym, is_mut, edges);
                    }
                }
            }
            ExprKind::Index { target, index, .. } => {
                self.scan_struct_method_expr(target, caller_sym, is_mut, edges);
                self.scan_struct_method_expr(index, caller_sym, is_mut, edges);
            }
            ExprKind::Member { target, .. } => {
                self.scan_struct_method_expr(target, caller_sym, is_mut, edges);
            }
            ExprKind::New { callee, args, .. } => {
                self.scan_struct_method_expr(callee, caller_sym, is_mut, edges);
                if let Some(list) = args {
                    for arg in list {
                        self.scan_struct_method_expr(&arg.expr, caller_sym, is_mut, edges);
                    }
                }
            }
            ExprKind::Binary { left, right, .. } => {
                self.scan_struct_method_expr(left, caller_sym, is_mut, edges);
                self.scan_struct_method_expr(right, caller_sym, is_mut, edges);
            }
            ExprKind::Ternary {
                condition,
                then_expr,
                else_expr,
            } => {
                self.scan_struct_method_expr(condition, caller_sym, is_mut, edges);
                self.scan_struct_method_expr(then_expr, caller_sym, is_mut, edges);
                self.scan_struct_method_expr(else_expr, caller_sym, is_mut, edges);
            }
            ExprKind::Literal(_)
            | ExprKind::Ident(_)
            | ExprKind::This
            | ExprKind::Super
            | ExprKind::Sizeof(_)
            | ExprKind::PredefinedTypeMember { .. }
            | ExprKind::Error => {}
        }
    }

    /// Returns `true` if `target` is a field or inline-element slot directly owned by `this` (Shallow const).
    fn is_mutating_this_slot(&self, target: &Expr) -> bool {
        let inner = unwrap_parens(target);
        match &inner.kind {
            ExprKind::Member {
                target: parent,
                is_optional: false,
                ..
            } => self.is_value_this_chain(parent),
            ExprKind::Index {
                target: parent,
                is_optional: false,
                ..
            } => {
                if !self.is_value_this_chain(parent) {
                    return false;
                }
                let Some(parent_ty) = self.module().node_type(parent.id) else {
                    return false;
                };
                matches!(
                    self.types().get(parent_ty),
                    Ty::FixedArray { .. } | Ty::Tuple(_)
                )
            }
            _ => false,
        }
    }

    /// Returns `true` if `expr` reaches `this` exclusively through inline value-type projections.
    fn is_value_this_chain(&self, expr: &Expr) -> bool {
        let inner = unwrap_parens(expr);
        match &inner.kind {
            ExprKind::This => true,
            ExprKind::Member {
                target: parent,
                is_optional: false,
                ..
            } => {
                if !self.is_value_this_chain(parent) {
                    return false;
                }
                let Some(ty) = self.module().node_type(inner.id) else {
                    return false;
                };
                self.is_inline_value_ty(ty)
            }
            ExprKind::Index {
                target: parent,
                is_optional: false,
                ..
            } => {
                if !self.is_value_this_chain(parent) {
                    return false;
                }
                let Some(parent_ty) = self.module().node_type(parent.id) else {
                    return false;
                };
                matches!(
                    self.types().get(parent_ty),
                    Ty::FixedArray { .. } | Ty::Tuple(_)
                ) && self
                    .module()
                    .node_type(inner.id)
                    .is_some_and(|t| self.is_inline_value_ty(t))
            }
            _ => false,
        }
    }

    /// Returns `true` if `ty` is an inline value type (not a heap reference, pointer, or view).
    fn is_inline_value_ty(&self, ty: TyId) -> bool {
        match self.types().get(ty) {
            Ty::Primitive(p) => *p != PrimitiveTy::String && *p != PrimitiveTy::Rawptr,
            Ty::FixedArray { .. } | Ty::Tuple(_) | Ty::AnonymousStruct { .. } => true,
            Ty::Named { symbol, .. } => matches!(
                self.symbols().get(*symbol).kind,
                SymbolKind::Struct { .. } | SymbolKind::Enum { .. }
            ),
            Ty::Pointer { .. }
            | Ty::Reference { .. }
            | Ty::Function(_)
            | Ty::TypeParam { .. }
            | Ty::SelfType
            | Ty::IntLiteral(_)
            | Ty::TypeVar(_)
            | Ty::Error => false,
        }
    }

    /// Scans all anonymous object literals in `program` to find mutating methods and variable origins.
    fn scan_anon_objects_in_program(&mut self, program: &Program) {
        let mut found_mutating: Vec<(NodeId, HashSet<String>)> = Vec::new();
        for elem in &program.elements {
            self.visit_stmts_and_exprs_in_element(elem, &mut |e| {
                if let ExprKind::Object(members) = &e.kind {
                    let mut methods: Vec<(&str, &Block)> = Vec::new();
                    for m in members {
                        if let ObjectMember::Method(om) = m {
                            if !om.is_async {
                                methods.push((om.name.as_str(), &om.body));
                            }
                        }
                    }
                    if !methods.is_empty() {
                        let mut direct = HashSet::new();
                        let mut edges: Vec<(String, String)> = Vec::new();
                        for &(name, body) in &methods {
                            let mut is_mut = false;
                            self.scan_anon_method_body(body, name, &mut is_mut, &mut edges);
                            if is_mut {
                                direct.insert(name.to_string());
                            }
                        }
                        loop {
                            let mut changed = false;
                            for (caller, callee) in &edges {
                                if direct.contains(callee) && direct.insert(caller.clone()) {
                                    changed = true;
                                }
                            }
                            if !changed {
                                break;
                            }
                        }
                        if !direct.is_empty() {
                            found_mutating.push((e.id, direct));
                        }
                    }
                }
            });
            self.record_anon_var_origins_in_element(elem);
        }
        for (id, set) in found_mutating {
            self.mutating_anon_methods.insert(id, set);
        }
    }

    /// Scans an anonymous object method body for mutations to `this` fields or intra-object calls.
    fn scan_anon_method_body(
        &self,
        block: &Block,
        caller_name: &str,
        is_mut: &mut bool,
        edges: &mut Vec<(String, String)>,
    ) {
        let mut fake_edges = Vec::new();
        for stmt in &block.statements {
            self.scan_struct_method_stmt(stmt, SymbolId::DUMMY, is_mut, &mut fake_edges);
        }
        // Also collect `this.otherMethod()` edges by name for intra-object fixed-point propagation.
        walk_exprs_in_block(block, false, &mut |e| {
            if let ExprKind::Call { callee, .. } = &e.kind {
                let inner = unwrap_parens(callee);
                if let ExprKind::Member {
                    target: recv,
                    property: MemberProperty::Ident(prop),
                    is_optional: false,
                } = &inner.kind
                {
                    if matches!(unwrap_parens(recv).kind, ExprKind::This) {
                        edges.push((caller_name.to_string(), prop.as_str().to_string()));
                    }
                }
            }
        });
    }

    /// Records simple `let`/`const`/`using` bindings initialized from object literals or copies thereof.
    fn record_anon_var_origins_in_element(&mut self, elem: &SourceElement) {
        let module = self
            .model
            .module(self.module_id)
            .expect("entry module must exist during Pass 4");
        let origins = &mut self.anon_var_origin;
        match elem {
            SourceElement::Decl(d) => record_anon_var_origins_in_decl(d, module, origins),
            SourceElement::Export(exp) => {
                if let ExportKind::Decl(d) = &exp.kind {
                    record_anon_var_origins_in_decl(d, module, origins);
                }
            }
            SourceElement::Stmt(stmt) => record_anon_var_origins_in_stmt(stmt, module, origins),
            SourceElement::Import(_) => {}
        }
    }

    /// Checks all method calls in `elem` for `E3003` violations on immutable or temporary receivers.
    fn check_mutating_calls_in_element(
        &mut self,
        elem: &SourceElement,
        this_imm: StructThisImmutable,
    ) {
        match elem {
            SourceElement::Decl(d) => self.check_mutating_calls_in_decl(d, this_imm),
            SourceElement::Export(exp) => match &exp.kind {
                ExportKind::Decl(d) => self.check_mutating_calls_in_decl(d, this_imm),
                ExportKind::Default(e) => self.check_mutating_calls_in_expr(e, this_imm, false),
                ExportKind::Named { .. } => {}
            },
            SourceElement::Stmt(stmt) => self.check_mutating_calls_in_stmt(stmt, this_imm, false),
            SourceElement::Import(_) => {}
        }
    }

    /// Checks mutating calls inside a declaration.
    fn check_mutating_calls_in_decl(&mut self, decl: &Decl, this_imm: StructThisImmutable) {
        match &decl.kind {
            DeclKind::Function(f) => {
                if let Some(body) = &f.body {
                    self.check_mutating_calls_in_block(body, StructThisImmutable::Mutable, false);
                }
            }
            DeclKind::SingleExtern(se) => {
                if let Some(body) = &se.body {
                    self.check_mutating_calls_in_block(body, StructThisImmutable::Mutable, false);
                }
            }
            DeclKind::Struct(st) => {
                for m in &st.members {
                    match m {
                        StructMember::Field(f) => {
                            if let Some(init) = &f.init {
                                self.check_mutating_calls_in_expr(
                                    init,
                                    StructThisImmutable::Mutable,
                                    false,
                                );
                            }
                        }
                        StructMember::Constructor(c) => {
                            self.check_mutating_calls_in_block(
                                &c.body,
                                StructThisImmutable::Mutable,
                                false,
                            );
                        }
                        StructMember::Method(mt) => {
                            let m_imm = if !mt.is_static && mt.is_async {
                                StructThisImmutable::AsyncMethod
                            } else {
                                StructThisImmutable::Mutable
                            };
                            self.check_mutating_calls_in_block(
                                &mt.body,
                                m_imm,
                                !mt.is_static && !mt.is_async,
                            );
                        }
                    }
                }
            }
            DeclKind::Class(cls) => {
                for m in &cls.members {
                    match m {
                        ClassMember::Field(f) => {
                            if let Some(init) = &f.init {
                                self.check_mutating_calls_in_expr(
                                    init,
                                    StructThisImmutable::Mutable,
                                    false,
                                );
                            }
                        }
                        ClassMember::Constructor(c) => self.check_mutating_calls_in_block(
                            &c.body,
                            StructThisImmutable::Mutable,
                            false,
                        ),
                        ClassMember::Method(mt) => self.check_mutating_calls_in_block(
                            &mt.body,
                            StructThisImmutable::Mutable,
                            false,
                        ),
                        ClassMember::GetterSetter(gs) => self.check_mutating_calls_in_block(
                            &gs.body,
                            StructThisImmutable::Mutable,
                            false,
                        ),
                    }
                }
            }
            DeclKind::Variable(vs) => {
                for vd in &vs.declarations {
                    if let Some(init) = &vd.init {
                        self.check_mutating_calls_in_expr(init, this_imm, false);
                    }
                }
            }
            DeclKind::Using(us) => self.check_mutating_calls_in_expr(&us.init, this_imm, false),
            _ => {}
        }
    }

    /// Checks mutating calls inside a block, tracking whether we are inside a `struct` instance method.
    fn check_mutating_calls_in_block(
        &mut self,
        block: &Block,
        this_imm: StructThisImmutable,
        in_struct_method: bool,
    ) {
        for stmt in &block.statements {
            self.check_mutating_calls_in_stmt(stmt, this_imm, in_struct_method);
        }
    }

    /// Checks mutating calls inside `stmt`.
    fn check_mutating_calls_in_stmt(
        &mut self,
        stmt: &Stmt,
        this_imm: StructThisImmutable,
        in_struct_method: bool,
    ) {
        match &stmt.kind {
            StmtKind::Block(b) => {
                for s in &b.statements {
                    self.check_mutating_calls_in_stmt(s, this_imm, in_struct_method);
                }
            }
            StmtKind::Unsafe(u) => {
                for s in &u.block.statements {
                    self.check_mutating_calls_in_stmt(s, this_imm, in_struct_method);
                }
            }
            StmtKind::Variable(vs) => {
                for vd in &vs.declarations {
                    if let Some(init) = &vd.init {
                        self.check_mutating_calls_in_expr(init, this_imm, in_struct_method);
                    }
                }
            }
            StmtKind::Using(us) => {
                self.check_mutating_calls_in_expr(&us.init, this_imm, in_struct_method);
            }
            StmtKind::If(i) => {
                self.check_mutating_calls_in_expr(&i.condition, this_imm, in_struct_method);
                self.check_mutating_calls_in_stmt(&i.then_branch, this_imm, in_struct_method);
                if let Some(eb) = &i.else_branch {
                    self.check_mutating_calls_in_stmt(eb, this_imm, in_struct_method);
                }
            }
            StmtKind::While(w) => {
                self.check_mutating_calls_in_expr(&w.condition, this_imm, in_struct_method);
                self.check_mutating_calls_in_stmt(&w.body, this_imm, in_struct_method);
            }
            StmtKind::DoWhile(dw) => {
                self.check_mutating_calls_in_stmt(&dw.body, this_imm, in_struct_method);
                self.check_mutating_calls_in_expr(&dw.condition, this_imm, in_struct_method);
            }
            StmtKind::For(fs) => match fs.as_ref() {
                ForStmt::Standard {
                    init,
                    test,
                    update,
                    body,
                } => {
                    if let Some(fi) = init {
                        match fi {
                            ForInit::Let(decls) | ForInit::Const(decls) => {
                                for vd in decls {
                                    if let Some(ie) = &vd.init {
                                        self.check_mutating_calls_in_expr(
                                            ie,
                                            this_imm,
                                            in_struct_method,
                                        );
                                    }
                                }
                            }
                            ForInit::Expr(es) => {
                                for e in es {
                                    self.check_mutating_calls_in_expr(
                                        e,
                                        this_imm,
                                        in_struct_method,
                                    );
                                }
                            }
                        }
                    }
                    if let Some(t) = test {
                        self.check_mutating_calls_in_expr(t, this_imm, in_struct_method);
                    }
                    if let Some(upd) = update {
                        for e in upd {
                            self.check_mutating_calls_in_expr(e, this_imm, in_struct_method);
                        }
                    }
                    self.check_mutating_calls_in_stmt(body, this_imm, in_struct_method);
                }
                ForStmt::Iteration { iterable, body, .. } => {
                    self.check_mutating_calls_in_expr(iterable, this_imm, in_struct_method);
                    self.check_mutating_calls_in_stmt(body, this_imm, in_struct_method);
                }
            },
            StmtKind::Labeled(ls) => {
                self.check_mutating_calls_in_stmt(&ls.statement, this_imm, in_struct_method);
            }
            StmtKind::Return(r) => {
                if let Some(v) = &r.value {
                    self.check_mutating_calls_in_expr(v, this_imm, in_struct_method);
                }
            }
            StmtKind::Defer(d) => {
                self.check_mutating_calls_in_stmt(&d.statement, this_imm, in_struct_method);
            }
            StmtKind::Expr(e) => {
                self.check_mutating_calls_in_expr(e, this_imm, in_struct_method);
            }
            StmtKind::Switch(sw) => {
                self.check_mutating_calls_in_expr(&sw.target, this_imm, in_struct_method);
                for case in &sw.cases {
                    match case {
                        SwitchCase::Case { guard, body, .. } => {
                            if let Some(g) = guard {
                                self.check_mutating_calls_in_expr(g, this_imm, in_struct_method);
                            }
                            for s in body {
                                self.check_mutating_calls_in_stmt(s, this_imm, in_struct_method);
                            }
                        }
                        SwitchCase::Default { body, .. } => {
                            for s in body {
                                self.check_mutating_calls_in_stmt(s, this_imm, in_struct_method);
                            }
                        }
                    }
                }
            }
            StmtKind::Decl(d) => self.check_mutating_calls_in_decl(d, this_imm),
            _ => {}
        }
    }

    /// Checks mutating calls inside `expr`, emitting `E3003` for immutable or temporary receivers.
    fn check_mutating_calls_in_expr(
        &mut self,
        expr: &Expr,
        this_imm: StructThisImmutable,
        in_struct_method: bool,
    ) {
        match &expr.kind {
            ExprKind::Call { callee, args, .. } => {
                let inner = unwrap_parens(callee);
                if let ExprKind::Member {
                    target: recv,
                    property: MemberProperty::Ident(prop),
                    is_optional: false,
                } = &inner.kind
                {
                    let mutating_label = match self.module().resolution(inner.id) {
                        Some(Resolution::Member(m_sym)) if self.model.is_mutating_method(m_sym) => {
                            Some(prop.as_str())
                        }
                        Some(Resolution::AnonMethod(_))
                            if self.is_mutating_anon_method_call(recv, prop.as_str()) =>
                        {
                            Some(prop.as_str())
                        }
                        _ => None,
                    };
                    if let Some(method_name) = mutating_label {
                        match self.classify_receiver_mutability(recv, this_imm) {
                            ReceiverMutability::Mutable => {}
                            ReceiverMutability::Immutable(reason) => {
                                self.diagnostics.push(diagnostic::mutating_method_on_const(
                                    self.file_id,
                                    expr.span,
                                    format!(
                                        "Cannot call mutating method `{}` on {}",
                                        method_name, reason
                                    ),
                                ));
                            }
                            ReceiverMutability::Temporary => {
                                self.diagnostics.push(diagnostic::mutating_method_on_const(
                                    self.file_id,
                                    expr.span,
                                    format!(
                                        "Cannot call mutating method `{}` on a temporary value; bind it to a `let` variable first",
                                        method_name
                                    ),
                                ));
                            }
                        }
                    }
                }
                self.check_mutating_calls_in_expr(callee, this_imm, in_struct_method);
                for arg in args {
                    self.check_mutating_calls_in_expr(&arg.expr, this_imm, in_struct_method);
                }
            }
            ExprKind::ArrowFunction(arrow) => {
                let nested_imm = match this_imm {
                    StructThisImmutable::Mutable if !in_struct_method => {
                        StructThisImmutable::Mutable
                    }
                    StructThisImmutable::AsyncMethod => StructThisImmutable::AsyncMethod,
                    _ => StructThisImmutable::Closure,
                };
                match &arrow.body {
                    ArrowBody::Expr(e) => {
                        self.check_mutating_calls_in_expr(e, nested_imm, false);
                    }
                    ArrowBody::Block(b) => {
                        for s in &b.statements {
                            self.check_mutating_calls_in_stmt(s, nested_imm, false);
                        }
                    }
                }
            }
            ExprKind::Object(members) => {
                for m in members {
                    match m {
                        ObjectMember::Property { value, .. } => {
                            self.check_mutating_calls_in_expr(value, this_imm, in_struct_method);
                        }
                        ObjectMember::Spread { expr, .. } => {
                            self.check_mutating_calls_in_expr(expr, this_imm, in_struct_method);
                        }
                        ObjectMember::Method(om) => {
                            let m_imm = if om.is_async {
                                StructThisImmutable::AsyncMethod
                            } else {
                                StructThisImmutable::Mutable
                            };
                            self.check_mutating_calls_in_block(&om.body, m_imm, !om.is_async);
                        }
                        ObjectMember::Shorthand { .. } => {}
                    }
                }
            }
            _ => for_each_immediate_child_expr(expr, &mut |child| {
                self.check_mutating_calls_in_expr(child, this_imm, in_struct_method);
            }),
        }
    }

    /// Returns `true` if calling `method_name` on anonymous-struct receiver `recv` mutates `this`.
    fn is_mutating_anon_method_call(&self, recv: &Expr, method_name: &str) -> bool {
        let inner = unwrap_parens(recv);
        let origin_id = match &inner.kind {
            ExprKind::Object(_) => Some(inner.id),
            ExprKind::Ident(_) => self
                .module()
                .resolution(inner.id)
                .and_then(|res| match res {
                    Resolution::Symbol(sym) => self.anon_var_origin.get(&sym).copied(),
                    _ => None,
                }),
            _ => None,
        };
        origin_id
            .and_then(|id| self.mutating_anon_methods.get(&id))
            .is_some_and(|set| set.contains(method_name))
    }

    /// Classifies whether a method receiver can have a mutating value-type method invoked on it.
    fn classify_receiver_mutability(
        &self,
        recv: &Expr,
        this_imm: StructThisImmutable,
    ) -> ReceiverMutability {
        let inner = unwrap_parens(recv);
        match &inner.kind {
            ExprKind::This => match this_imm {
                StructThisImmutable::Mutable => ReceiverMutability::Mutable,
                StructThisImmutable::Closure => ReceiverMutability::Immutable(
                    "`this` captured as an immutable snapshot inside a closure",
                ),
                StructThisImmutable::AsyncMethod => ReceiverMutability::Immutable(
                    "`this` captured as an immutable snapshot inside an `async` `struct` method",
                ),
            },
            ExprKind::Ident(_) => match self.module().resolution(inner.id) {
                Some(Resolution::Symbol(sym)) => {
                    if self.module().is_imported_binding(sym) {
                        return ReceiverMutability::Immutable("an imported read-only binding");
                    }
                    let info = self.symbols().get(sym);
                    match &info.kind {
                        SymbolKind::Variable { binding, .. } => match binding {
                            BindingKind::Const => {
                                ReceiverMutability::Immutable("an immutable `const` value")
                            }
                            BindingKind::Using => {
                                ReceiverMutability::Immutable("an immutable `using` resource")
                            }
                            BindingKind::Let | BindingKind::Param | BindingKind::RestParam => {
                                if info.ty.is_some_and(|t| {
                                    matches!(
                                        self.types().get(t),
                                        Ty::Reference { is_const: true, .. }
                                    )
                                }) {
                                    ReceiverMutability::Immutable("an immutable `&const` reference")
                                } else {
                                    ReceiverMutability::Mutable
                                }
                            }
                        },
                        SymbolKind::ExternVar { is_const: true, .. } => {
                            ReceiverMutability::Immutable("a `const` extern variable")
                        }
                        _ => ReceiverMutability::Mutable,
                    }
                }
                _ => ReceiverMutability::Mutable,
            },
            ExprKind::Member {
                target: parent,
                is_optional: false,
                ..
            } => {
                // Namespace-qualified value binding (`Ns.pt.mutate()`): value types are read-only.
                let parent_is_namespace = matches!(
                    self.module().resolution(parent.id),
                    Some(Resolution::Symbol(sym))
                        if matches!(
                            self.symbols().get(sym).kind,
                            SymbolKind::ModuleNamespace { .. }
                        )
                );
                if parent_is_namespace {
                    return ReceiverMutability::Immutable("an imported namespace binding");
                }
                let parent_ty_is_ref = self.module().node_type(parent.id).is_some_and(|ty| {
                    match self.types().get(ty) {
                        Ty::Reference { is_const, .. } | Ty::Pointer { is_const, .. } => *is_const,
                        _ => false,
                    }
                });
                if parent_ty_is_ref {
                    return ReceiverMutability::Immutable(
                        "an immutable `&const` or `*const` target",
                    );
                }
                match self.module().resolution(inner.id) {
                    Some(Resolution::Member(field_sym)) => {
                        match &self.symbols().get(field_sym).kind {
                            SymbolKind::Field {
                                is_readonly: true, ..
                            } => return ReceiverMutability::Immutable("a `readonly` field"),
                            SymbolKind::Accessor { .. } => return ReceiverMutability::Temporary,
                            _ => {}
                        }
                    }
                    Some(Resolution::AnonField(idx)) => {
                        if let Some(parent_ty) = self.module().node_type(parent.id) {
                            let unwrapped = match self.types().get(parent_ty) {
                                Ty::Reference { elem, .. } | Ty::Pointer { elem, .. } => *elem,
                                _ => parent_ty,
                            };
                            if let Ty::AnonymousStruct { fields, .. } = self.types().get(unwrapped)
                            {
                                if fields.get(idx).is_some_and(|f| f.is_readonly) {
                                    return ReceiverMutability::Immutable("a `readonly` field");
                                }
                            }
                        }
                    }
                    _ => {}
                }
                // Check whether the parent itself is a heap reference (`class` / `Pointer`).
                let parent_is_heap_ref = self.module().node_type(parent.id).is_some_and(|ty| {
                    let unwrapped = match self.types().get(ty) {
                        Ty::Reference {
                            elem,
                            is_const: false,
                        }
                        | Ty::Pointer {
                            elem,
                            is_const: false,
                        } => *elem,
                        _ => ty,
                    };
                    match self.types().get(unwrapped) {
                        Ty::Named { symbol, .. } => matches!(
                            self.symbols().get(*symbol).kind,
                            SymbolKind::Class { .. } | SymbolKind::Interface { .. }
                        ),
                        _ => false,
                    }
                });
                if parent_is_heap_ref {
                    ReceiverMutability::Mutable
                } else {
                    self.classify_receiver_mutability(parent, this_imm)
                }
            }
            ExprKind::Index {
                target: parent,
                is_optional: false,
                ..
            } => {
                let Some(parent_ty) = self.module().node_type(parent.id) else {
                    return ReceiverMutability::Mutable;
                };
                let (unwrapped, ref_is_const) = match self.types().get(parent_ty) {
                    Ty::Reference { elem, is_const } | Ty::Pointer { elem, is_const } => {
                        (*elem, *is_const)
                    }
                    _ => (parent_ty, false),
                };
                if ref_is_const {
                    return ReceiverMutability::Immutable(
                        "an immutable `&const` or `*const` target",
                    );
                }
                if self
                    .prelude()
                    .as_readonly_array(self.types(), unwrapped)
                    .is_some()
                    || self
                        .prelude()
                        .as_readonly_span(self.types(), unwrapped)
                        .is_some()
                {
                    return ReceiverMutability::Immutable("a read-only array or span view");
                }
                if self.prelude().as_array(self.types(), unwrapped).is_some()
                    || self.prelude().as_span(self.types(), unwrapped).is_some()
                {
                    return ReceiverMutability::Mutable;
                }
                if matches!(
                    self.types().get(unwrapped),
                    Ty::FixedArray { .. } | Ty::Tuple(_)
                ) {
                    return self.classify_receiver_mutability(parent, this_imm);
                }
                ReceiverMutability::Temporary
            }
            ExprKind::UnaryPrefix {
                op: PrefixUnaryOp::Deref,
                target: ptr,
            } => {
                let Some(ptr_ty) = self.module().node_type(ptr.id) else {
                    return ReceiverMutability::Mutable;
                };
                match self.types().get(ptr_ty) {
                    Ty::Reference { is_const: true, .. } | Ty::Pointer { is_const: true, .. } => {
                        ReceiverMutability::Immutable("an immutable `&const` or `*const` target")
                    }
                    _ => ReceiverMutability::Mutable,
                }
            }
            _ => ReceiverMutability::Temporary,
        }
    }

    // -----------------------------------------------------------------------
    // Sub-pass 4B: Strict Second-Class Borrow Escape Checking (E3007)
    // -----------------------------------------------------------------------

    /// Enforces strict second-class borrow rules across all declarations, bodies, and instantiations.
    fn run_borrow_escape_pass(&mut self, program: &Program) {
        // 1. Check all declarations (returns, fields, enum payloads, top-level/static vars, params).
        for elem in &program.elements {
            self.check_borrow_escape_in_element(elem);
        }
    }

    /// Checks second-class borrow rules for a single top-level [`SourceElement`].
    fn check_borrow_escape_in_element(&mut self, elem: &SourceElement) {
        match elem {
            SourceElement::Decl(d) => self.check_borrow_escape_in_decl(d, true),
            SourceElement::Export(exp) => match &exp.kind {
                ExportKind::Decl(d) => self.check_borrow_escape_in_decl(d, true),
                ExportKind::Default(e) => {
                    if let Some(ty) = self.module().node_type(e.id) {
                        self.check_any_borrow(ty, e.span, "exported default value");
                    }
                    self.check_borrow_escape_in_expr(e);
                }
                ExportKind::Named { .. } => {}
            },
            SourceElement::Stmt(stmt) => self.check_borrow_escape_in_stmt(stmt, true),
            SourceElement::Import(_) => {}
        }
    }

    /// Emits `E3007` if `ty` is or contains any second-class borrow type, including nested function signatures.
    fn check_any_borrow(&mut self, ty: TyId, span: Span, context: &str) {
        if self
            .prelude()
            .contains_second_class_borrow(self.types(), ty)
        {
            if self.reported_escape_spans.insert(span) {
                let ty_str = self.types().format_ty(ty, self.symbols());
                self.diagnostics.push(diagnostic::reference_escape(
                    self.file_id,
                    span,
                    format!(
                        "Second-class borrow type `{}` cannot be used in {}",
                        ty_str, context
                    ),
                ));
            }
            return;
        }
        let mut visited = HashSet::new();
        self.check_nested_fn_ty_borrows(ty, span, &mut visited);
    }

    /// Emits `E3007` if `ty` embeds a second-class borrow inside a composite type, container, or nested function signature.
    fn check_embedded_borrow(&mut self, ty: TyId, span: Span, context: &str) {
        if self.prelude().is_second_class_borrow(self.types(), ty) {
            return;
        }
        if self
            .prelude()
            .contains_second_class_borrow(self.types(), ty)
        {
            if self.reported_escape_spans.insert(span) {
                let ty_str = self.types().format_ty(ty, self.symbols());
                self.diagnostics.push(diagnostic::reference_escape(
                    self.file_id,
                    span,
                    format!(
                        "Second-class borrow type inside `{}` cannot be embedded in {}",
                        ty_str, context
                    ),
                ));
            }
            return;
        }
        let mut visited = HashSet::new();
        self.check_nested_fn_ty_borrows(ty, span, &mut visited);
    }

    /// Recursively checks nested `Ty::Function` types for returning or embedding second-class borrows.
    fn check_nested_fn_ty_borrows(&mut self, ty: TyId, span: Span, visited: &mut HashSet<TyId>) {
        if ty.is_dummy() || !visited.insert(ty) {
            return;
        }
        match self.types().get(ty).clone() {
            Ty::Function(func) => {
                self.check_any_borrow(func.ret, span, "function type return type");
                for p in &func.params {
                    self.check_embedded_borrow(p.ty, span, "function type parameter");
                }
            }
            Ty::Pointer { elem, .. } | Ty::Reference { elem, .. } | Ty::FixedArray { elem, .. } => {
                self.check_nested_fn_ty_borrows(elem, span, visited);
            }
            Ty::Tuple(elems) => {
                for e in elems {
                    self.check_nested_fn_ty_borrows(e, span, visited);
                }
            }
            Ty::AnonymousStruct {
                fields, methods, ..
            } => {
                for f in fields {
                    self.check_nested_fn_ty_borrows(f.ty, span, visited);
                }
                for m in methods {
                    self.check_nested_fn_ty_borrows(m.sig, span, visited);
                }
            }
            Ty::Named { type_args, .. } => {
                for a in type_args {
                    self.check_nested_fn_ty_borrows(a, span, visited);
                }
            }
            Ty::Primitive(_)
            | Ty::TypeParam { .. }
            | Ty::SelfType
            | Ty::IntLiteral(_)
            | Ty::TypeVar(_)
            | Ty::Error => {}
        }
    }

    /// Checks a function signature's return type (no borrows) and parameter types (no borrows when `is_async`, otherwise no embedded borrows).
    fn check_fn_symbol_borrows(&mut self, sym_id: SymbolId, decl_span: Span, kind_label: &str) {
        let (Some(sig_ty), is_async) = (
            self.symbols().get(sym_id).ty,
            matches!(
                self.symbols().get(sym_id).kind,
                SymbolKind::Function { is_async: true, .. }
                    | SymbolKind::Method { is_async: true, .. }
            ),
        ) else {
            return;
        };
        let Ty::Function(func) = self.types().get(sig_ty).clone() else {
            return;
        };
        self.check_any_borrow(func.ret, decl_span, &format!("{} return type", kind_label));
        for p in &func.params {
            if is_async {
                self.check_any_borrow(p.ty, decl_span, "`async` function parameter");
            } else {
                self.check_embedded_borrow(p.ty, decl_span, &format!("{} parameter", kind_label));
            }
        }
    }

    /// Recursively checks function types or composite embeddings inside a type annotation / alias.
    fn check_type_alias_borrows(&mut self, ty: TyId, span: Span) {
        match self.types().get(ty).clone() {
            Ty::Function(func) => {
                self.check_any_borrow(func.ret, span, "function type return type");
                for p in &func.params {
                    self.check_embedded_borrow(p.ty, span, "function type parameter");
                }
            }
            _ => {
                self.check_embedded_borrow(ty, span, "type alias");
            }
        }
    }

    /// Checks second-class borrow rules for a declaration.
    fn check_borrow_escape_in_decl(&mut self, decl: &Decl, is_top_level: bool) {
        match &decl.kind {
            DeclKind::Function(f) => {
                if let Some(&sym) = self.collected.decl_symbols.get(&decl.id) {
                    self.check_fn_symbol_borrows(sym, f.span, "function");
                }
                if let Some(body) = &f.body {
                    self.check_borrow_escape_in_block(body);
                }
            }
            DeclKind::SingleExtern(se) => {
                if let Some(&sym) = self.collected.decl_symbols.get(&decl.id) {
                    self.check_fn_symbol_borrows(sym, se.span, "function");
                }
                if let Some(body) = &se.body {
                    self.check_borrow_escape_in_block(body);
                }
            }
            DeclKind::ExternBlock(eb) => {
                for m in &eb.members {
                    match m {
                        ExternMember::Function(ef) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&ef.span) {
                                self.check_fn_symbol_borrows(sym, ef.span, "extern function");
                            }
                        }
                        ExternMember::Variable(ev) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&ev.span) {
                                if let Some(ty) = self.symbols().get(sym).ty {
                                    self.check_any_borrow(ty, ev.span, "extern variable");
                                }
                            }
                        }
                    }
                }
            }
            DeclKind::Struct(st) => {
                for m in &st.members {
                    match m {
                        StructMember::Field(f) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&f.span) {
                                if let Some(ty) = self.symbols().get(sym).ty {
                                    let ctx = if f.is_static {
                                        "static `struct` field"
                                    } else {
                                        "`struct` field"
                                    };
                                    self.check_any_borrow(ty, f.span, ctx);
                                }
                            }
                            if let Some(init) = &f.init {
                                self.check_borrow_escape_in_expr(init);
                            }
                        }
                        StructMember::Constructor(c) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&c.span) {
                                self.check_fn_symbol_borrows(sym, c.span, "constructor");
                            }
                            self.check_borrow_escape_in_block(&c.body);
                        }
                        StructMember::Method(mt) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&mt.span) {
                                self.check_fn_symbol_borrows(sym, mt.span, "method");
                            }
                            self.check_borrow_escape_in_block(&mt.body);
                        }
                    }
                }
            }
            DeclKind::Class(cls) => {
                for m in &cls.members {
                    match m {
                        ClassMember::Field(f) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&f.span) {
                                if let Some(ty) = self.symbols().get(sym).ty {
                                    let ctx = if f.is_static {
                                        "static `class` field"
                                    } else {
                                        "`class` field"
                                    };
                                    self.check_any_borrow(ty, f.span, ctx);
                                }
                            }
                            if let Some(init) = &f.init {
                                self.check_borrow_escape_in_expr(init);
                            }
                        }
                        ClassMember::Constructor(c) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&c.span) {
                                self.check_fn_symbol_borrows(sym, c.span, "constructor");
                            }
                            self.check_borrow_escape_in_block(&c.body);
                        }
                        ClassMember::Method(mt) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&mt.span) {
                                self.check_fn_symbol_borrows(sym, mt.span, "method");
                            }
                            self.check_borrow_escape_in_block(&mt.body);
                        }
                        ClassMember::GetterSetter(gs) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&gs.span) {
                                self.check_fn_symbol_borrows(sym, gs.span, "accessor");
                            }
                            self.check_borrow_escape_in_block(&gs.body);
                        }
                    }
                }
            }
            DeclKind::Interface(iface) => {
                for m in &iface.members {
                    match m {
                        InterfaceMember::Property(p) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&p.span) {
                                if let Some(ty) = self.symbols().get(sym).ty {
                                    self.check_any_borrow(ty, p.span, "`interface` property");
                                }
                            }
                        }
                        InterfaceMember::Method(mt) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&mt.span) {
                                self.check_fn_symbol_borrows(sym, mt.span, "`interface` method");
                            }
                        }
                        InterfaceMember::Index(idx) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&idx.span) {
                                if let Some(ty) = self.symbols().get(sym).ty {
                                    self.check_any_borrow(
                                        ty,
                                        idx.span,
                                        "`interface` index signature",
                                    );
                                }
                            }
                        }
                    }
                }
            }
            DeclKind::Enum(en) => {
                for v in &en.variants {
                    if let EnumVariant::Tuple { span, .. } = v {
                        if let Some(&v_sym) = self.collected.member_symbols.get(span) {
                            let payloads = match &self.symbols().get(v_sym).kind {
                                SymbolKind::EnumVariant { payload_types, .. } => {
                                    payload_types.clone()
                                }
                                _ => Vec::new(),
                            };
                            for (_, p_ty) in payloads {
                                self.check_any_borrow(p_ty, *span, "`enum` variant payload");
                            }
                        }
                    }
                }
            }
            DeclKind::TypeAlias(ta) => {
                if let Some(&sym) = self.collected.decl_symbols.get(&decl.id) {
                    if let Some(ty) = self.symbols().get(sym).ty {
                        self.check_type_alias_borrows(ty, ta.span);
                    }
                }
            }
            DeclKind::Variable(vs) => {
                for vd in &vs.declarations {
                    self.check_borrow_escape_in_var_decl(vd, is_top_level);
                }
            }
            DeclKind::Using(us) => {
                if let Some(sym) = self.module().span_symbol(us.name.span) {
                    if let Some(ty) = self.symbols().get(sym).ty {
                        if is_top_level {
                            self.check_any_borrow(ty, us.span, "top-level `using` binding");
                        } else {
                            self.check_embedded_borrow(ty, us.span, "local `using` binding");
                        }
                    }
                }
                self.check_borrow_escape_in_expr(&us.init);
            }
            DeclKind::Error => {}
        }
    }

    /// Checks a variable declarator for illegal top-level or embedded second-class borrows.
    fn check_borrow_escape_in_var_decl(&mut self, vd: &VariableDecl, is_top_level: bool) {
        let mut bound_spans = Vec::new();
        crate::pattern::collect_target_binding_spans(&vd.target, &mut bound_spans);
        let is_destructured = !matches!(vd.target, BindingTarget::Ident(_));
        for (_, bspan) in bound_spans {
            if let Some(sym) = self.module().span_symbol(bspan) {
                if let Some(ty) = self.symbols().get(sym).ty {
                    if is_top_level {
                        self.check_any_borrow(ty, vd.span, "top-level variable");
                    } else if is_destructured {
                        self.check_any_borrow(ty, vd.span, "destructured binding");
                    } else if matches!(self.types().get(ty), Ty::Function(_)) {
                        self.check_type_alias_borrows(ty, vd.span);
                    } else {
                        self.check_embedded_borrow(ty, vd.span, "composite local variable");
                    }
                }
            }
        }
        if let Some(init) = &vd.init {
            self.check_borrow_escape_in_expr(init);
        }
    }

    /// Checks second-class borrow rules inside a block.
    fn check_borrow_escape_in_block(&mut self, block: &Block) {
        for stmt in &block.statements {
            self.check_borrow_escape_in_stmt(stmt, false);
        }
    }

    /// Checks second-class borrow rules inside a statement.
    fn check_borrow_escape_in_stmt(&mut self, stmt: &Stmt, is_top_level: bool) {
        match &stmt.kind {
            StmtKind::Block(b) => self.check_borrow_escape_in_block(b),
            StmtKind::Unsafe(u) => self.check_borrow_escape_in_block(&u.block),
            StmtKind::Variable(vs) => {
                for vd in &vs.declarations {
                    self.check_borrow_escape_in_var_decl(vd, is_top_level);
                }
            }
            StmtKind::Using(us) => {
                if let Some(sym) = self.module().span_symbol(us.name.span) {
                    if let Some(ty) = self.symbols().get(sym).ty {
                        if is_top_level {
                            self.check_any_borrow(ty, us.span, "top-level `using` binding");
                        } else {
                            self.check_embedded_borrow(ty, us.span, "local `using` binding");
                        }
                    }
                }
                self.check_borrow_escape_in_expr(&us.init);
            }
            StmtKind::If(i) => {
                self.check_borrow_escape_in_expr(&i.condition);
                self.check_borrow_escape_in_stmt(&i.then_branch, false);
                if let Some(eb) = &i.else_branch {
                    self.check_borrow_escape_in_stmt(eb, false);
                }
            }
            StmtKind::While(w) => {
                self.check_borrow_escape_in_expr(&w.condition);
                self.check_borrow_escape_in_stmt(&w.body, false);
            }
            StmtKind::DoWhile(dw) => {
                self.check_borrow_escape_in_stmt(&dw.body, false);
                self.check_borrow_escape_in_expr(&dw.condition);
            }
            StmtKind::For(fs) => match fs.as_ref() {
                ForStmt::Standard {
                    init,
                    test,
                    update,
                    body,
                } => {
                    if let Some(fi) = init {
                        match fi {
                            ForInit::Let(decls) | ForInit::Const(decls) => {
                                for vd in decls {
                                    self.check_borrow_escape_in_var_decl(vd, false);
                                }
                            }
                            ForInit::Expr(es) => {
                                for e in es {
                                    self.check_borrow_escape_in_expr(e);
                                }
                            }
                        }
                    }
                    if let Some(t) = test {
                        self.check_borrow_escape_in_expr(t);
                    }
                    if let Some(upd) = update {
                        for e in upd {
                            self.check_borrow_escape_in_expr(e);
                        }
                    }
                    self.check_borrow_escape_in_stmt(body, false);
                }
                ForStmt::Iteration {
                    target,
                    iterable,
                    body,
                    ..
                } => {
                    let mut bound_spans = Vec::new();
                    crate::pattern::collect_target_binding_spans(target, &mut bound_spans);
                    for (_, bspan) in bound_spans {
                        if let Some(sym) = self.module().span_symbol(bspan) {
                            if let Some(ty) = self.symbols().get(sym).ty {
                                self.check_any_borrow(ty, bspan, "`for` loop binding");
                            }
                        }
                    }
                    self.check_borrow_escape_in_expr(iterable);
                    self.check_borrow_escape_in_stmt(body, false);
                }
            },
            StmtKind::Labeled(ls) => self.check_borrow_escape_in_stmt(&ls.statement, false),
            StmtKind::Return(r) => {
                if let Some(v) = &r.value {
                    self.check_borrow_escape_in_expr(v);
                }
            }
            StmtKind::Defer(d) => self.check_borrow_escape_in_stmt(&d.statement, false),
            StmtKind::Expr(e) => self.check_borrow_escape_in_expr(e),
            StmtKind::Switch(sw) => {
                self.check_borrow_escape_in_expr(&sw.target);
                for case in &sw.cases {
                    match case {
                        SwitchCase::Case { guard, body, .. } => {
                            if let Some(g) = guard {
                                self.check_borrow_escape_in_expr(g);
                            }
                            for s in body {
                                self.check_borrow_escape_in_stmt(s, false);
                            }
                        }
                        SwitchCase::Default { body, .. } => {
                            for s in body {
                                self.check_borrow_escape_in_stmt(s, false);
                            }
                        }
                    }
                }
            }
            StmtKind::Decl(d) => self.check_borrow_escape_in_decl(d, is_top_level),
            _ => {}
        }
    }

    /// Checks second-class borrow rules inside an expression (closures, generic args, composites).
    fn check_borrow_escape_in_expr(&mut self, expr: &Expr) {
        // Reject generic type instantiations carrying second-class borrow types.
        if let Some(inst_args) = self
            .module()
            .generic_instantiation(expr.id)
            .map(|s| s.to_vec())
        {
            let is_builtin_projection = match &expr.kind {
                ExprKind::Call { callee, .. } => {
                    matches!(
                        self.module().resolution(unwrap_parens(callee).id),
                        Some(Resolution::Member(sym)) if self.is_span_projection_method(sym)
                    )
                }
                _ => false,
            };
            if !is_builtin_projection {
                for targ in inst_args {
                    self.check_any_borrow(targ, expr.span, "generic type argument");
                }
            }
        }

        match &expr.kind {
            ExprKind::ArrowFunction(arrow) => {
                if let Some(ty) = self.module().node_type(expr.id) {
                    if let Ty::Function(func) = self.types().get(ty).clone() {
                        self.check_any_borrow(func.ret, expr.span, "closure return type");
                        for p in &func.params {
                            if arrow.is_async {
                                self.check_any_borrow(p.ty, expr.span, "`async` closure parameter");
                            } else {
                                self.check_embedded_borrow(p.ty, expr.span, "closure parameter");
                            }
                        }
                    }
                }
                if let Some(captures) = self.module().closure_captures(expr.id).map(|s| s.to_vec())
                {
                    for cap in captures {
                        if let CaptureTarget::Local(sym) = cap.target {
                            if let Some(ty) = self.symbols().get(sym).ty {
                                if self
                                    .prelude()
                                    .contains_second_class_borrow(self.types(), ty)
                                {
                                    let name = self.symbols().get(sym).name.clone();
                                    let ty_str = self.types().format_ty(ty, self.symbols());
                                    if self.reported_escape_spans.insert(cap.span) {
                                        self.diagnostics.push(diagnostic::reference_escape(
                                            self.file_id,
                                            cap.span,
                                            format!(
                                                "Closure cannot capture second-class borrow `{}` of type `{}`",
                                                name, ty_str
                                            ),
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
                match &arrow.body {
                    ArrowBody::Expr(e) => self.check_borrow_escape_in_expr(e),
                    ArrowBody::Block(b) => self.check_borrow_escape_in_block(b),
                }
            }
            ExprKind::Array(_) | ExprKind::Object(_) | ExprKind::StructInstantiation(_) => {
                if let Some(ty) = self.module().node_type(expr.id) {
                    self.check_embedded_borrow(ty, expr.span, "composite value");
                }
                if let ExprKind::Object(members) = &expr.kind {
                    let obj_ty = self.module().node_type(expr.id);
                    for m in members {
                        match m {
                            ObjectMember::Property { value, .. } => {
                                self.check_borrow_escape_in_expr(value);
                            }
                            ObjectMember::Spread { expr, .. } => {
                                self.check_borrow_escape_in_expr(expr);
                            }
                            ObjectMember::Method(om) => {
                                if om.is_async {
                                    if let Some(ot) = obj_ty {
                                        if let Ty::AnonymousStruct { methods, .. } =
                                            self.types().get(ot).clone()
                                        {
                                            if let Some(am) = methods
                                                .iter()
                                                .find(|am| am.name == om.name.as_str())
                                            {
                                                if let Ty::Function(func) =
                                                    self.types().get(am.sig).clone()
                                                {
                                                    for p in &func.params {
                                                        self.check_any_borrow(
                                                            p.ty,
                                                            om.name.span,
                                                            "`async` method parameter",
                                                        );
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                self.check_borrow_escape_in_block(&om.body);
                            }
                            ObjectMember::Shorthand { .. } => {}
                        }
                    }
                } else {
                    for_each_immediate_child_expr(expr, &mut |child| {
                        self.check_borrow_escape_in_expr(child);
                    });
                }
            }
            _ => for_each_immediate_child_expr(expr, &mut |child| {
                self.check_borrow_escape_in_expr(child);
            }),
        }
    }

    /// Returns `true` if `sym` is a built-in `Span`/`ReadonlySpan` projection method.
    #[inline]
    fn is_span_projection_method(&self, sym: SymbolId) -> bool {
        let p = self.prelude();
        sym == p.array_as_span
            || sym == p.array_as_readonly_span
            || sym == p.readonly_array_as_readonly_span
            || sym == p.span_slice_view
            || sym == p.readonly_span_slice_view
    }

    // -----------------------------------------------------------------------
    // Sub-pass 4C: Local Exclusivity & NLL-Style Borrow Checking (E3008)
    // -----------------------------------------------------------------------

    /// Runs same-call aliasing checks and NLL-style local borrow lifetime checks across all bodies.
    fn run_exclusivity_pass(&mut self, program: &Program) {
        // Check top-level statements together in source order.
        let mut top_stmts: Vec<&Stmt> = Vec::new();
        for elem in &program.elements {
            match elem {
                SourceElement::Stmt(s) => top_stmts.push(s),
                SourceElement::Decl(d) => self.run_exclusivity_in_decl(d),
                SourceElement::Export(exp) => {
                    if let ExportKind::Decl(d) = &exp.kind {
                        self.run_exclusivity_in_decl(d);
                    }
                }
                SourceElement::Import(_) => {}
            }
        }
        if !top_stmts.is_empty() {
            self.check_exclusivity_in_stmt_slice(&top_stmts);
        }
    }

    /// Runs exclusivity checking inside every callable body owned by `decl`.
    fn run_exclusivity_in_decl(&mut self, decl: &Decl) {
        match &decl.kind {
            DeclKind::Function(f) => {
                if let Some(body) = &f.body {
                    self.check_exclusivity_in_block(body);
                }
            }
            DeclKind::SingleExtern(se) => {
                if let Some(body) = &se.body {
                    self.check_exclusivity_in_block(body);
                }
            }
            DeclKind::Struct(st) => {
                for m in &st.members {
                    match m {
                        StructMember::Constructor(c) => self.check_exclusivity_in_block(&c.body),
                        StructMember::Method(mt) => self.check_exclusivity_in_block(&mt.body),
                        StructMember::Field(_) => {}
                    }
                }
            }
            DeclKind::Class(cls) => {
                for m in &cls.members {
                    match m {
                        ClassMember::Constructor(c) => self.check_exclusivity_in_block(&c.body),
                        ClassMember::Method(mt) => self.check_exclusivity_in_block(&mt.body),
                        ClassMember::GetterSetter(gs) => self.check_exclusivity_in_block(&gs.body),
                        ClassMember::Field(_) => {}
                    }
                }
            }
            _ => {}
        }
    }

    /// Checks exclusivity inside a block body.
    fn check_exclusivity_in_block(&mut self, block: &Block) {
        let refs: Vec<&Stmt> = block.statements.iter().collect();
        self.check_exclusivity_in_stmt_slice(&refs);
    }

    /// Performs 3-phase NLL exclusivity checking on a sequence of statements.
    fn check_exclusivity_in_stmt_slice(&mut self, stmts: &[&Stmt]) {
        let mut ctx = NllContext::new(self.model, self.module_id, self.file_id, self.diagnostics);
        for s in stmts {
            ctx.visit_stmt(s);
        }
        ctx.extend_borrows_for_loops();
        ctx.check_conflicts();
    }

    // -----------------------------------------------------------------------
    // Sub-pass 4D: Return Exhaustiveness (E3005) & Unreachable Code (W1002)
    // -----------------------------------------------------------------------

    /// Checks `return` exhaustiveness (`E3005`) and unreachable code (`W1002`) across `program`.
    fn run_return_and_reachability_pass(&mut self, program: &Program) {
        let mut top_falls = true;
        let mut top_warned = false;
        for elem in &program.elements {
            match elem {
                SourceElement::Decl(d) => self.check_return_in_decl(d),
                SourceElement::Export(exp) => {
                    if let ExportKind::Decl(d) = &exp.kind {
                        self.check_return_in_decl(d);
                    }
                }
                SourceElement::Stmt(stmt) => {
                    if !top_falls {
                        if !top_warned && !matches!(stmt.kind, StmtKind::Empty) {
                            self.diagnostics.push(diagnostic::unreachable_code(
                                self.file_id,
                                stmt.span,
                                "Unreachable statement",
                            ));
                            top_warned = true;
                        }
                        continue;
                    }
                    let flow = self.analyze_stmt_flow(stmt, None);
                    top_falls = flow.falls_through;
                }
                SourceElement::Import(_) => {}
            }
        }
    }

    /// Checks `return` exhaustiveness and unreachable code for callables inside `decl`.
    fn check_return_in_decl(&mut self, decl: &Decl) {
        match &decl.kind {
            DeclKind::Function(f) => {
                if let (Some(&sym), Some(body)) =
                    (self.collected.decl_symbols.get(&decl.id), f.body.as_ref())
                {
                    let ret_ty = self.callable_return_ty(sym);
                    self.check_callable_flow(
                        body,
                        ret_ty,
                        f.name.span,
                        f.name.as_str(),
                        false,
                        f.is_async,
                    );
                }
            }
            DeclKind::SingleExtern(se) => {
                if let (Some(&sym), Some(body)) =
                    (self.collected.decl_symbols.get(&decl.id), se.body.as_ref())
                {
                    let ret_ty = self.callable_return_ty(sym);
                    self.check_callable_flow(
                        body,
                        ret_ty,
                        se.name.span,
                        se.name.as_str(),
                        false,
                        false,
                    );
                }
            }
            DeclKind::Struct(st) => {
                for m in &st.members {
                    match m {
                        StructMember::Constructor(c) => {
                            self.check_callable_flow(
                                &c.body,
                                None,
                                c.span,
                                "constructor",
                                true,
                                false,
                            );
                        }
                        StructMember::Method(mt) => {
                            let ret_ty = self
                                .collected
                                .member_symbols
                                .get(&mt.span)
                                .and_then(|&s| self.callable_return_ty(s));
                            self.check_callable_flow(
                                &mt.body,
                                ret_ty,
                                mt.name.span,
                                mt.name.as_str(),
                                false,
                                mt.is_async,
                            );
                        }
                        StructMember::Field(_) => {}
                    }
                }
            }
            DeclKind::Class(cls) => {
                for m in &cls.members {
                    match m {
                        ClassMember::Constructor(c) => {
                            self.check_callable_flow(
                                &c.body,
                                None,
                                c.span,
                                "constructor",
                                true,
                                false,
                            );
                        }
                        ClassMember::Method(mt) => {
                            let ret_ty = self
                                .collected
                                .member_symbols
                                .get(&mt.span)
                                .and_then(|&s| self.callable_return_ty(s));
                            let (m_span, m_name) = match &mt.name {
                                incolith_ast::ClassElementName::Ident(id) => (id.span, id.as_str()),
                                incolith_ast::ClassElementName::Private(pid) => {
                                    (pid.span, pid.as_str())
                                }
                            };
                            self.check_callable_flow(
                                &mt.body,
                                ret_ty,
                                m_span,
                                m_name,
                                false,
                                mt.is_async,
                            );
                        }
                        ClassMember::GetterSetter(gs) => {
                            let is_setter = matches!(gs.kind, incolith_ast::AccessorKind::Set);
                            let ret_ty = if is_setter {
                                None
                            } else {
                                self.collected
                                    .member_symbols
                                    .get(&gs.span)
                                    .and_then(|&s| self.callable_return_ty(s))
                            };
                            let label = match &gs.name {
                                incolith_ast::ClassElementName::Ident(id) => id.as_str(),
                                incolith_ast::ClassElementName::Private(pid) => pid.as_str(),
                            };
                            self.check_callable_flow(
                                &gs.body, ret_ty, gs.span, label, is_setter, false,
                            );
                        }
                        ClassMember::Field(_) => {}
                    }
                }
            }
            _ => {}
        }
    }

    /// Extracts the finalized return type for callable symbol `sym`, if available.
    fn callable_return_ty(&self, sym: SymbolId) -> Option<TyId> {
        let sig = self.symbols().get(sym).ty?;
        match self.types().get(sig) {
            Ty::Function(f) if !f.ret.is_dummy() => Some(f.ret),
            _ => None,
        }
    }

    /// Checks a callable body for unreachable statements (`W1002`) and missing returns (`E3005`).
    fn check_callable_flow(
        &mut self,
        body: &Block,
        ret_ty: Option<TyId>,
        diag_span: Span,
        name: &str,
        disallow_return_check: bool,
        is_async: bool,
    ) {
        let flow = self.analyze_block_flow(&body.statements);
        if disallow_return_check {
            return;
        }
        let Some(ret) = ret_ty else {
            return;
        };
        let effective_ret = if is_async {
            self.prelude().as_promise(self.types(), ret).unwrap_or(ret)
        } else {
            ret
        };
        if flow.falls_through
            && effective_ret != self.types().void()
            && !self.types().is_error(effective_ret)
        {
            let ret_str = self.types().format_ty(effective_ret, self.symbols());
            self.diagnostics.push(diagnostic::missing_return(
                self.file_id,
                diag_span,
                format!(
                    "Function `{}` does not return a value of type `{}` on all control-flow paths",
                    name, ret_str
                ),
            ));
        }
    }

    /// Analyzes a sequence of statements for reachability, emitting at most one `W1002` per dead tail.
    fn analyze_block_flow(&mut self, stmts: &[Stmt]) -> StmtFlow {
        let mut falls = true;
        let mut warned = false;
        let mut breaks_to = HashSet::new();
        for stmt in stmts {
            if !falls {
                if !warned && !matches!(stmt.kind, StmtKind::Empty) {
                    self.diagnostics.push(diagnostic::unreachable_code(
                        self.file_id,
                        stmt.span,
                        "Unreachable statement",
                    ));
                    warned = true;
                }
                continue;
            }
            let sf = self.analyze_stmt_flow(stmt, None);
            falls = sf.falls_through;
            breaks_to.extend(sf.breaks_to);
        }
        StmtFlow {
            falls_through: falls,
            breaks_to,
        }
    }

    /// Analyzes a single statement for fall-through, breaks, and nested callable return exhaustiveness.
    fn analyze_stmt_flow(&mut self, stmt: &Stmt, active_label: Option<&str>) -> StmtFlow {
        // Also check any nested arrow functions / anonymous object methods inside this statement.
        self.check_nested_callables_in_stmt(stmt);

        match &stmt.kind {
            StmtKind::Block(b) => self.analyze_block_flow(&b.statements),
            StmtKind::Unsafe(u) => self.analyze_block_flow(&u.block.statements),
            StmtKind::Return(_) | StmtKind::Continue(_) => StmtFlow::diverges(),
            StmtKind::Break(b) => {
                let mut breaks_to = HashSet::new();
                breaks_to.insert(b.label.as_ref().map(|l| l.as_str().to_string()));
                StmtFlow {
                    falls_through: false,
                    breaks_to,
                }
            }
            StmtKind::Expr(e) => {
                if self.expr_diverges(e) {
                    StmtFlow::diverges()
                } else {
                    StmtFlow::falls()
                }
            }
            StmtKind::Variable(vs) => {
                for vd in &vs.declarations {
                    if vd.init.as_ref().is_some_and(|e| self.expr_diverges(e)) {
                        return StmtFlow::diverges();
                    }
                }
                StmtFlow::falls()
            }
            StmtKind::Using(us) => {
                if self.expr_diverges(&us.init) {
                    StmtFlow::diverges()
                } else {
                    StmtFlow::falls()
                }
            }
            StmtKind::If(if_stmt) => {
                if is_const_true_expr(&if_stmt.condition) {
                    self.analyze_stmt_flow(&if_stmt.then_branch, None)
                } else if is_const_false_expr(&if_stmt.condition) {
                    // Do not warn on `if (false)` branches per agreed specification.
                    match &if_stmt.else_branch {
                        Some(eb) => self.analyze_stmt_flow(eb, None),
                        None => StmtFlow::falls(),
                    }
                } else {
                    let then_flow = self.analyze_stmt_flow(&if_stmt.then_branch, None);
                    let else_flow = if_stmt
                        .else_branch
                        .as_ref()
                        .map(|eb| self.analyze_stmt_flow(eb, None));
                    let mut breaks_to = then_flow.breaks_to;
                    let else_falls = match else_flow {
                        Some(ef) => {
                            breaks_to.extend(ef.breaks_to);
                            ef.falls_through
                        }
                        None => true,
                    };
                    StmtFlow {
                        falls_through: then_flow.falls_through || else_falls,
                        breaks_to,
                    }
                }
            }
            StmtKind::Switch(sw) => {
                let exhaustive = self.module().is_switch_exhaustive(stmt.id);
                let mut any_falls = false;
                let mut breaks_to = HashSet::new();
                for case in &sw.cases {
                    let body = match case {
                        SwitchCase::Case { body, .. } | SwitchCase::Default { body, .. } => body,
                    };
                    let cf = self.analyze_block_flow(body);
                    // Incolith `switch` arms never fall through; unlabeled `break` targets an enclosing loop.
                    breaks_to.extend(cf.breaks_to);
                    if cf.falls_through {
                        any_falls = true;
                    }
                }
                StmtFlow {
                    falls_through: !exhaustive || any_falls,
                    breaks_to,
                }
            }
            StmtKind::While(w) => {
                let mut bf = self.analyze_stmt_flow(&w.body, None);
                let has_break = bf.consume_breaks(active_label);
                let falls = if is_const_true_expr(&w.condition) {
                    has_break
                } else {
                    true
                };
                StmtFlow {
                    falls_through: falls,
                    breaks_to: bf.breaks_to,
                }
            }
            StmtKind::DoWhile(dw) => {
                let mut bf = self.analyze_stmt_flow(&dw.body, None);
                let has_break = bf.consume_breaks(active_label);
                let falls = if is_const_true_expr(&dw.condition) {
                    has_break
                } else {
                    bf.falls_through || has_break
                };
                StmtFlow {
                    falls_through: falls,
                    breaks_to: bf.breaks_to,
                }
            }
            StmtKind::For(fs) => match fs.as_ref() {
                ForStmt::Standard { test, body, .. } => {
                    let mut bf = self.analyze_stmt_flow(body, None);
                    let has_break = bf.consume_breaks(active_label);
                    let is_infinite = test.as_ref().is_none_or(is_const_true_expr);
                    let falls = if is_infinite { has_break } else { true };
                    StmtFlow {
                        falls_through: falls,
                        breaks_to: bf.breaks_to,
                    }
                }
                ForStmt::Iteration { body, .. } => {
                    let mut bf = self.analyze_stmt_flow(body, None);
                    let _ = bf.consume_breaks(active_label);
                    StmtFlow {
                        falls_through: true,
                        breaks_to: bf.breaks_to,
                    }
                }
            },
            StmtKind::Labeled(ls) => {
                let label = ls.label.as_str();
                let mut inner = self.analyze_stmt_flow(&ls.statement, Some(label));
                let broke_here = inner.breaks_to.remove(&Some(label.to_string()));
                StmtFlow {
                    falls_through: inner.falls_through || broke_here,
                    breaks_to: inner.breaks_to,
                }
            }
            StmtKind::Defer(d) => {
                let _ = self.analyze_stmt_flow(&d.statement, None);
                StmtFlow::falls()
            }
            StmtKind::Decl(d) => {
                self.check_return_in_decl(d);
                StmtFlow::falls()
            }
            StmtKind::Debugger | StmtKind::Empty | StmtKind::Error => StmtFlow::falls(),
        }
    }

    /// Checks nested block-body arrow functions and object literal methods contained directly in `stmt`.
    fn check_nested_callables_in_stmt<'ast>(&mut self, stmt: &'ast Stmt) {
        let mut arrows: Vec<(&'ast Block, Option<TyId>, Span, bool)> = Vec::new();
        let mut obj_methods: Vec<(&'ast ObjectMethod, Option<TyId>)> = Vec::new();
        match &stmt.kind {
            StmtKind::Expr(e) => self.collect_shallow_callables(e, &mut arrows, &mut obj_methods),
            StmtKind::Variable(vs) => {
                for vd in &vs.declarations {
                    if let Some(init) = &vd.init {
                        self.collect_shallow_callables(init, &mut arrows, &mut obj_methods);
                    }
                }
            }
            StmtKind::Using(us) => {
                self.collect_shallow_callables(&us.init, &mut arrows, &mut obj_methods);
            }
            StmtKind::Return(r) => {
                if let Some(v) = &r.value {
                    self.collect_shallow_callables(v, &mut arrows, &mut obj_methods);
                }
            }
            StmtKind::If(i) => {
                self.collect_shallow_callables(&i.condition, &mut arrows, &mut obj_methods);
            }
            StmtKind::While(w) => {
                self.collect_shallow_callables(&w.condition, &mut arrows, &mut obj_methods);
            }
            StmtKind::DoWhile(dw) => {
                self.collect_shallow_callables(&dw.condition, &mut arrows, &mut obj_methods);
            }
            StmtKind::For(fs) => match fs.as_ref() {
                ForStmt::Standard {
                    init, test, update, ..
                } => {
                    if let Some(fi) = init {
                        match fi {
                            ForInit::Let(decls) | ForInit::Const(decls) => {
                                for vd in decls {
                                    if let Some(ie) = &vd.init {
                                        self.collect_shallow_callables(
                                            ie,
                                            &mut arrows,
                                            &mut obj_methods,
                                        );
                                    }
                                }
                            }
                            ForInit::Expr(es) => {
                                for e in es {
                                    self.collect_shallow_callables(
                                        e,
                                        &mut arrows,
                                        &mut obj_methods,
                                    );
                                }
                            }
                        }
                    }
                    if let Some(t) = test {
                        self.collect_shallow_callables(t, &mut arrows, &mut obj_methods);
                    }
                    if let Some(upd) = update {
                        for e in upd {
                            self.collect_shallow_callables(e, &mut arrows, &mut obj_methods);
                        }
                    }
                }
                ForStmt::Iteration { iterable, .. } => {
                    self.collect_shallow_callables(iterable, &mut arrows, &mut obj_methods);
                }
            },
            StmtKind::Switch(sw) => {
                self.collect_shallow_callables(&sw.target, &mut arrows, &mut obj_methods);
                for case in &sw.cases {
                    if let SwitchCase::Case { guard: Some(g), .. } = case {
                        self.collect_shallow_callables(g, &mut arrows, &mut obj_methods);
                    }
                }
            }
            _ => {}
        }

        for (body, ret_ty, span, is_async) in arrows {
            self.check_callable_flow(body, ret_ty, span, "<arrow>", false, is_async);
        }
        for (om, ret_ty) in obj_methods {
            self.check_callable_flow(
                &om.body,
                ret_ty,
                om.name.span,
                om.name.as_str(),
                false,
                om.is_async,
            );
        }
    }

    /// Recursively gathers direct block-body arrow functions and object methods inside `expr`.
    fn collect_shallow_callables<'ast>(
        &self,
        expr: &'ast Expr,
        arrows: &mut Vec<(&'ast Block, Option<TyId>, Span, bool)>,
        obj_methods: &mut Vec<(&'ast ObjectMethod, Option<TyId>)>,
    ) {
        match &expr.kind {
            ExprKind::ArrowFunction(arrow) => {
                if let ArrowBody::Block(body) = &arrow.body {
                    let ret_ty =
                        self.module()
                            .node_type(expr.id)
                            .and_then(|t| match self.types().get(t) {
                                Ty::Function(f) => Some(f.ret),
                                _ => None,
                            });
                    arrows.push((body, ret_ty, expr.span, arrow.is_async));
                }
            }
            ExprKind::Object(members) => {
                let obj_ty = self.module().node_type(expr.id);
                for m in members {
                    match m {
                        ObjectMember::Method(om) => {
                            let ret_ty = obj_ty.and_then(|ot| match self.types().get(ot) {
                                Ty::AnonymousStruct { methods, .. } => methods
                                    .iter()
                                    .find(|am| am.name == om.name.as_str())
                                    .and_then(|am| match self.types().get(am.sig) {
                                        Ty::Function(f) => Some(f.ret),
                                        _ => None,
                                    }),
                                _ => None,
                            });
                            obj_methods.push((om, ret_ty));
                        }
                        ObjectMember::Property { value, .. } => {
                            self.collect_shallow_callables(value, arrows, obj_methods);
                        }
                        ObjectMember::Spread { expr: sp, .. } => {
                            self.collect_shallow_callables(sp, arrows, obj_methods);
                        }
                        ObjectMember::Shorthand { .. } => {}
                    }
                }
            }
            _ => for_each_immediate_child_expr(expr, &mut |child| {
                self.collect_shallow_callables(child, arrows, obj_methods);
            }),
        }
    }

    /// Returns `true` if `expr` has type `never`.
    #[inline]
    fn expr_diverges(&self, expr: &Expr) -> bool {
        self.module()
            .node_type(expr.id)
            .is_some_and(|t| t == self.types().never())
    }

    // -----------------------------------------------------------------------
    // Sub-pass 4E: Concurrency Safety (`Channel<T>`, `spawn`, `Sendable`, E3009)
    // -----------------------------------------------------------------------

    /// Checks `Channel<T>` element `Sendable` constraints and `spawn` task safety (`E3009`).
    fn run_concurrency_safety_pass(&mut self, program: &Program) {
        // Phase 1: Validate concrete `Channel<T>` type arguments across declarations and expressions.
        for elem in &program.elements {
            self.check_channel_sendable_in_element(elem);
        }

        // Phase 2: Validate `spawn` tasks, captures, return types, and global/`static` accesses.
        let mut top_mutated = HashSet::new();
        for elem in &program.elements {
            match elem {
                SourceElement::Stmt(stmt) => {
                    self.collect_mutated_locals_in_stmt(stmt, &mut top_mutated);
                }
                SourceElement::Decl(d) => match &d.kind {
                    DeclKind::Variable(vs) => {
                        for vd in &vs.declarations {
                            if let Some(init) = &vd.init {
                                self.collect_mutated_locals_in_expr(init, &mut top_mutated);
                            }
                        }
                    }
                    DeclKind::Using(us) => {
                        self.collect_mutated_locals_in_expr(&us.init, &mut top_mutated);
                    }
                    _ => {}
                },
                SourceElement::Export(exp) => match &exp.kind {
                    ExportKind::Default(e) => {
                        self.collect_mutated_locals_in_expr(e, &mut top_mutated);
                    }
                    ExportKind::Decl(d) => match &d.kind {
                        DeclKind::Variable(vs) => {
                            for vd in &vs.declarations {
                                if let Some(init) = &vd.init {
                                    self.collect_mutated_locals_in_expr(init, &mut top_mutated);
                                }
                            }
                        }
                        DeclKind::Using(us) => {
                            self.collect_mutated_locals_in_expr(&us.init, &mut top_mutated);
                        }
                        _ => {}
                    },
                    ExportKind::Named { .. } => {}
                },
                SourceElement::Import(_) => {}
            }
        }

        for elem in &program.elements {
            self.check_spawn_in_element(elem, &top_mutated);
        }
    }

    /// Emits `E3009` once per `span` with the given message.
    fn emit_not_sendable(&mut self, span: Span, message: String) {
        if self.reported_sendable_spans.insert(span) {
            self.diagnostics
                .push(diagnostic::not_sendable(self.file_id, span, message));
        }
    }

    /// Returns `true` if `ty` satisfies Incolith's static `Sendable` contract under `type_arg_map`.
    fn is_sendable_ty(
        &self,
        ty: TyId,
        type_arg_map: &HashMap<SymbolId, TyId>,
        active: &mut HashSet<TyId>,
    ) -> bool {
        if ty.is_dummy() {
            return true;
        }
        // Resolve generic type parameters through the active instantiation map; uninstantiated
        // parameters are deferred until instantiation or `spawn` boundary.
        if let Ty::TypeParam { symbol, .. } = self.types().get(ty) {
            return match type_arg_map.get(symbol).copied() {
                Some(mapped) if mapped != ty => self.is_sendable_ty(mapped, type_arg_map, active),
                _ => true,
            };
        }
        if !active.insert(ty) {
            return true;
        }

        let result =
            match self.types().get(ty) {
                Ty::Error | Ty::TypeVar(_) | Ty::IntLiteral(_) | Ty::SelfType => true,
                Ty::Primitive(p) => !matches!(
                    p,
                    PrimitiveTy::Rawptr | PrimitiveTy::Void | PrimitiveTy::Never
                ),
                Ty::Pointer { .. } | Ty::Reference { .. } | Ty::Function(_) => false,
                Ty::FixedArray { elem, .. } => self.is_sendable_ty(*elem, type_arg_map, active),
                Ty::Tuple(elems) => elems
                    .iter()
                    .all(|&e| self.is_sendable_ty(e, type_arg_map, active)),
                Ty::AnonymousStruct { fields, .. } => fields
                    .iter()
                    .all(|f| self.is_sendable_ty(f.ty, type_arg_map, active)),
                Ty::Named { symbol, type_args } => {
                    let p = self.prelude();
                    if *symbol == p.channel {
                        type_args
                            .first()
                            .is_some_and(|&elem| self.is_sendable_ty(elem, type_arg_map, active))
                    } else if *symbol == p.promise
                        || *symbol == p.object
                        || *symbol == p.array
                        || *symbol == p.readonly_array
                        || *symbol == p.map
                        || *symbol == p.readonly_map
                        || *symbol == p.span
                        || *symbol == p.readonly_span
                        || *symbol == p.cstring
                        || *symbol == p.va_list
                    {
                        false
                    } else {
                        match &self.symbols().get(*symbol).kind {
                            SymbolKind::Class { .. } | SymbolKind::Interface { .. } => false,
                            SymbolKind::Struct {
                                type_params,
                                fields,
                                ..
                            } => {
                                let child_map =
                                    self.build_type_arg_map(type_params, type_args, type_arg_map);
                                fields.iter().all(|&f_sym| {
                                    let info = self.symbols().get(f_sym);
                                    if matches!(
                                        info.kind,
                                        SymbolKind::Field {
                                            is_static: false,
                                            ..
                                        }
                                    ) {
                                        info.ty.is_none_or(|f_ty| {
                                            self.is_sendable_ty(f_ty, &child_map, active)
                                        })
                                    } else {
                                        true
                                    }
                                })
                            }
                            SymbolKind::Enum {
                                type_params,
                                member_scope,
                                ..
                            } => {
                                let child_map =
                                    self.build_type_arg_map(type_params, type_args, type_arg_map);
                                self.symbols().scope(*member_scope).bindings().values().all(
                                    |&m_sym| match &self.symbols().get(m_sym).kind {
                                        SymbolKind::EnumVariant { payload_types, .. } => {
                                            payload_types.iter().all(|(_, p_ty)| {
                                                self.is_sendable_ty(*p_ty, &child_map, active)
                                            })
                                        }
                                        _ => true,
                                    },
                                )
                            }
                            SymbolKind::TypeAlias {
                                type_params,
                                target: Some(target_ty),
                            } => {
                                let child_map =
                                    self.build_type_arg_map(type_params, type_args, type_arg_map);
                                self.is_sendable_ty(*target_ty, &child_map, active)
                            }
                            _ => false,
                        }
                    }
                }
                Ty::TypeParam { .. } => unreachable!("handled before active set insertion"),
            };

        active.remove(&ty);
        result
    }

    /// Maps `type_params[i]` to resolved `type_args[i]` under `outer_map`.
    fn build_type_arg_map(
        &self,
        type_params: &[SymbolId],
        type_args: &[TyId],
        outer_map: &HashMap<SymbolId, TyId>,
    ) -> HashMap<SymbolId, TyId> {
        let mut child = HashMap::with_capacity(type_params.len());
        for (&tp, &arg) in type_params.iter().zip(type_args.iter()) {
            let resolved = match self.types().get(arg) {
                Ty::TypeParam { symbol, .. } => outer_map.get(symbol).copied().unwrap_or(arg),
                _ => arg,
            };
            child.insert(tp, resolved);
        }
        child
    }

    /// Checks `Channel<T>` element `Sendable` constraints across a top-level [`SourceElement`].
    fn check_channel_sendable_in_element(&mut self, elem: &SourceElement) {
        match elem {
            SourceElement::Decl(d) => self.check_channel_sendable_in_decl(d),
            SourceElement::Export(exp) => match &exp.kind {
                ExportKind::Decl(d) => self.check_channel_sendable_in_decl(d),
                ExportKind::Default(e) => self.check_channel_sendable_in_expr(e),
                ExportKind::Named { .. } => {}
            },
            SourceElement::Stmt(stmt) => self.check_channel_sendable_in_stmt(stmt),
            SourceElement::Import(_) => {}
        }
    }

    /// Checks `Channel<T>` element types inside a function/method/accessor signature symbol.
    fn check_channel_sendable_in_fn_sym(&mut self, sym_id: SymbolId, span: Span) {
        if let Some(sig_ty) = self.symbols().get(sym_id).ty {
            self.check_channel_sendable_in_ty(sig_ty, span);
        }
    }

    /// Checks `Channel<T>` element types inside a declaration and its nested bodies.
    fn check_channel_sendable_in_decl(&mut self, decl: &Decl) {
        match &decl.kind {
            DeclKind::Function(f) => {
                if let Some(&sym) = self.collected.decl_symbols.get(&decl.id) {
                    self.check_channel_sendable_in_fn_sym(sym, f.span);
                }
                if let Some(body) = &f.body {
                    self.check_channel_sendable_in_block(body);
                }
            }
            DeclKind::SingleExtern(se) => {
                if let Some(&sym) = self.collected.decl_symbols.get(&decl.id) {
                    self.check_channel_sendable_in_fn_sym(sym, se.span);
                }
                if let Some(body) = &se.body {
                    self.check_channel_sendable_in_block(body);
                }
            }
            DeclKind::ExternBlock(eb) => {
                for m in &eb.members {
                    match m {
                        ExternMember::Function(ef) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&ef.span) {
                                self.check_channel_sendable_in_fn_sym(sym, ef.span);
                            }
                        }
                        ExternMember::Variable(ev) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&ev.span) {
                                if let Some(ty) = self.symbols().get(sym).ty {
                                    self.check_channel_sendable_in_ty(ty, ev.span);
                                }
                            }
                        }
                    }
                }
            }
            DeclKind::Struct(st) => {
                for m in &st.members {
                    match m {
                        StructMember::Field(f) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&f.span) {
                                if let Some(ty) = self.symbols().get(sym).ty {
                                    self.check_channel_sendable_in_ty(ty, f.span);
                                }
                            }
                            if let Some(init) = &f.init {
                                self.check_channel_sendable_in_expr(init);
                            }
                        }
                        StructMember::Constructor(c) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&c.span) {
                                self.check_channel_sendable_in_fn_sym(sym, c.span);
                            }
                            self.check_channel_sendable_in_block(&c.body);
                        }
                        StructMember::Method(mt) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&mt.span) {
                                self.check_channel_sendable_in_fn_sym(sym, mt.span);
                            }
                            self.check_channel_sendable_in_block(&mt.body);
                        }
                    }
                }
            }
            DeclKind::Class(cls) => {
                for m in &cls.members {
                    match m {
                        ClassMember::Field(f) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&f.span) {
                                if let Some(ty) = self.symbols().get(sym).ty {
                                    self.check_channel_sendable_in_ty(ty, f.span);
                                }
                            }
                            if let Some(init) = &f.init {
                                self.check_channel_sendable_in_expr(init);
                            }
                        }
                        ClassMember::Constructor(c) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&c.span) {
                                self.check_channel_sendable_in_fn_sym(sym, c.span);
                            }
                            self.check_channel_sendable_in_block(&c.body);
                        }
                        ClassMember::Method(mt) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&mt.span) {
                                self.check_channel_sendable_in_fn_sym(sym, mt.span);
                            }
                            self.check_channel_sendable_in_block(&mt.body);
                        }
                        ClassMember::GetterSetter(gs) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&gs.span) {
                                self.check_channel_sendable_in_fn_sym(sym, gs.span);
                            }
                            self.check_channel_sendable_in_block(&gs.body);
                        }
                    }
                }
            }
            DeclKind::Interface(iface) => {
                for m in &iface.members {
                    match m {
                        InterfaceMember::Property(p) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&p.span) {
                                if let Some(ty) = self.symbols().get(sym).ty {
                                    self.check_channel_sendable_in_ty(ty, p.span);
                                }
                            }
                        }
                        InterfaceMember::Method(mt) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&mt.span) {
                                self.check_channel_sendable_in_fn_sym(sym, mt.span);
                            }
                        }
                        InterfaceMember::Index(idx) => {
                            if let Some(&sym) = self.collected.member_symbols.get(&idx.span) {
                                if let Some(ty) = self.symbols().get(sym).ty {
                                    self.check_channel_sendable_in_ty(ty, idx.span);
                                }
                            }
                        }
                    }
                }
            }
            DeclKind::Enum(en) => {
                for v in &en.variants {
                    if let EnumVariant::Tuple { span, .. } = v {
                        if let Some(&v_sym) = self.collected.member_symbols.get(span) {
                            let payloads = match &self.symbols().get(v_sym).kind {
                                SymbolKind::EnumVariant { payload_types, .. } => {
                                    payload_types.clone()
                                }
                                _ => Vec::new(),
                            };
                            for (_, p_ty) in payloads {
                                self.check_channel_sendable_in_ty(p_ty, *span);
                            }
                        }
                    }
                }
            }
            DeclKind::TypeAlias(ta) => {
                if let Some(&sym) = self.collected.decl_symbols.get(&decl.id) {
                    if let Some(ty) = self.symbols().get(sym).ty {
                        self.check_channel_sendable_in_ty(ty, ta.span);
                    }
                }
            }
            DeclKind::Variable(vs) => {
                for vd in &vs.declarations {
                    self.check_channel_sendable_in_var_decl(vd);
                }
            }
            DeclKind::Using(us) => {
                if let Some(sym) = self.module().span_symbol(us.name.span) {
                    if let Some(ty) = self.symbols().get(sym).ty {
                        self.check_channel_sendable_in_ty(ty, us.span);
                    }
                }
                self.check_channel_sendable_in_expr(&us.init);
            }
            DeclKind::Error => {}
        }
    }

    /// Checks `Channel<T>` element types on a variable declarator and its initializer.
    fn check_channel_sendable_in_var_decl(&mut self, vd: &VariableDecl) {
        let mut bound_spans = Vec::new();
        crate::pattern::collect_target_binding_spans(&vd.target, &mut bound_spans);
        for (_, bspan) in bound_spans {
            if let Some(sym) = self.module().span_symbol(bspan) {
                if let Some(ty) = self.symbols().get(sym).ty {
                    self.check_channel_sendable_in_ty(ty, vd.span);
                }
            }
        }
        if let Some(init) = &vd.init {
            self.check_channel_sendable_in_expr(init);
        }
    }

    /// Checks `Channel<T>` element types inside a block.
    fn check_channel_sendable_in_block(&mut self, block: &Block) {
        for stmt in &block.statements {
            self.check_channel_sendable_in_stmt(stmt);
        }
    }

    /// Checks `Channel<T>` element types inside a statement.
    fn check_channel_sendable_in_stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Block(b) => self.check_channel_sendable_in_block(b),
            StmtKind::Unsafe(u) => self.check_channel_sendable_in_block(&u.block),
            StmtKind::Variable(vs) => {
                for vd in &vs.declarations {
                    self.check_channel_sendable_in_var_decl(vd);
                }
            }
            StmtKind::Using(us) => {
                if let Some(sym) = self.module().span_symbol(us.name.span) {
                    if let Some(ty) = self.symbols().get(sym).ty {
                        self.check_channel_sendable_in_ty(ty, us.span);
                    }
                }
                self.check_channel_sendable_in_expr(&us.init);
            }
            StmtKind::If(i) => {
                self.check_channel_sendable_in_expr(&i.condition);
                self.check_channel_sendable_in_stmt(&i.then_branch);
                if let Some(eb) = &i.else_branch {
                    self.check_channel_sendable_in_stmt(eb);
                }
            }
            StmtKind::While(w) => {
                self.check_channel_sendable_in_expr(&w.condition);
                self.check_channel_sendable_in_stmt(&w.body);
            }
            StmtKind::DoWhile(dw) => {
                self.check_channel_sendable_in_stmt(&dw.body);
                self.check_channel_sendable_in_expr(&dw.condition);
            }
            StmtKind::For(fs) => match fs.as_ref() {
                ForStmt::Standard {
                    init,
                    test,
                    update,
                    body,
                } => {
                    if let Some(fi) = init {
                        match fi {
                            ForInit::Let(decls) | ForInit::Const(decls) => {
                                for vd in decls {
                                    self.check_channel_sendable_in_var_decl(vd);
                                }
                            }
                            ForInit::Expr(es) => {
                                for e in es {
                                    self.check_channel_sendable_in_expr(e);
                                }
                            }
                        }
                    }
                    if let Some(t) = test {
                        self.check_channel_sendable_in_expr(t);
                    }
                    if let Some(upd) = update {
                        for e in upd {
                            self.check_channel_sendable_in_expr(e);
                        }
                    }
                    self.check_channel_sendable_in_stmt(body);
                }
                ForStmt::Iteration {
                    target,
                    iterable,
                    body,
                    ..
                } => {
                    let mut bound_spans = Vec::new();
                    crate::pattern::collect_target_binding_spans(target, &mut bound_spans);
                    for (_, bspan) in bound_spans {
                        if let Some(sym) = self.module().span_symbol(bspan) {
                            if let Some(ty) = self.symbols().get(sym).ty {
                                self.check_channel_sendable_in_ty(ty, bspan);
                            }
                        }
                    }
                    self.check_channel_sendable_in_expr(iterable);
                    self.check_channel_sendable_in_stmt(body);
                }
            },
            StmtKind::Labeled(ls) => self.check_channel_sendable_in_stmt(&ls.statement),
            StmtKind::Return(r) => {
                if let Some(v) = &r.value {
                    self.check_channel_sendable_in_expr(v);
                }
            }
            StmtKind::Defer(d) => self.check_channel_sendable_in_stmt(&d.statement),
            StmtKind::Expr(e) => self.check_channel_sendable_in_expr(e),
            StmtKind::Switch(sw) => {
                self.check_channel_sendable_in_expr(&sw.target);
                for case in &sw.cases {
                    match case {
                        SwitchCase::Case { guard, body, .. } => {
                            if let Some(g) = guard {
                                self.check_channel_sendable_in_expr(g);
                            }
                            for s in body {
                                self.check_channel_sendable_in_stmt(s);
                            }
                        }
                        SwitchCase::Default { body, .. } => {
                            for s in body {
                                self.check_channel_sendable_in_stmt(s);
                            }
                        }
                    }
                }
            }
            StmtKind::Decl(d) => self.check_channel_sendable_in_decl(d),
            _ => {}
        }
    }

    /// Checks `Channel<T>` element types inside expressions (`new`, `call`, `as`, `is`, arrows, object literals).
    fn check_channel_sendable_in_expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::New { .. } | ExprKind::Call { .. } | ExprKind::Cast { .. } => {
                if let Some(ty) = self.module().node_type(expr.id) {
                    self.check_channel_sendable_in_ty(ty, expr.span);
                }
            }
            ExprKind::TypeTest { .. } => {
                if let Some(Resolution::Type(target_ty)) = self.module().resolution(expr.id) {
                    self.check_channel_sendable_in_ty(target_ty, expr.span);
                }
            }
            ExprKind::ArrowFunction(arrow) => {
                if let Some(ty) = self.module().node_type(expr.id) {
                    self.check_channel_sendable_in_ty(ty, expr.span);
                }
                match &arrow.body {
                    ArrowBody::Expr(e) => self.check_channel_sendable_in_expr(e),
                    ArrowBody::Block(b) => self.check_channel_sendable_in_block(b),
                }
                return;
            }
            ExprKind::Object(members) => {
                if let Some(ty) = self.module().node_type(expr.id) {
                    self.check_channel_sendable_in_ty(ty, expr.span);
                }
                for m in members {
                    match m {
                        ObjectMember::Property { value, .. } => {
                            self.check_channel_sendable_in_expr(value);
                        }
                        ObjectMember::Spread { expr, .. } => {
                            self.check_channel_sendable_in_expr(expr);
                        }
                        ObjectMember::Method(om) => {
                            self.check_channel_sendable_in_block(&om.body);
                        }
                        ObjectMember::Shorthand { .. } => {}
                    }
                }
                return;
            }
            _ => {}
        }
        for_each_immediate_child_expr(expr, &mut |child| {
            self.check_channel_sendable_in_expr(child);
        });
    }

    /// Recursively scans `ty` for any `Channel<elem>` whose concrete `elem` is not `Sendable`.
    fn check_channel_sendable_in_ty(&mut self, ty: TyId, span: Span) {
        let mut seen = HashSet::new();
        self.check_channel_sendable_in_ty_inner(ty, span, &mut seen);
    }

    /// Inner cycle-guarded traversal for [`Self::check_channel_sendable_in_ty`].
    fn check_channel_sendable_in_ty_inner(
        &mut self,
        ty: TyId,
        span: Span,
        seen: &mut HashSet<TyId>,
    ) {
        if ty.is_dummy() || !seen.insert(ty) {
            return;
        }
        if let Some(elem_ty) = self.prelude().as_channel(self.types(), ty) {
            if !self.is_sendable_ty(elem_ty, &HashMap::new(), &mut HashSet::new()) {
                let elem_str = self.types().format_ty(elem_ty, self.symbols());
                self.emit_not_sendable(
                    span,
                    format!("Channel element type `{}` is not `Sendable`", elem_str),
                );
            }
            self.check_channel_sendable_in_ty_inner(elem_ty, span, seen);
            return;
        }
        match self.types().get(ty).clone() {
            Ty::Pointer { elem, .. } | Ty::Reference { elem, .. } | Ty::FixedArray { elem, .. } => {
                self.check_channel_sendable_in_ty_inner(elem, span, seen);
            }
            Ty::Tuple(elems) => {
                for e in elems {
                    self.check_channel_sendable_in_ty_inner(e, span, seen);
                }
            }
            Ty::AnonymousStruct {
                fields, methods, ..
            } => {
                for f in fields {
                    self.check_channel_sendable_in_ty_inner(f.ty, span, seen);
                }
                for m in methods {
                    self.check_channel_sendable_in_ty_inner(m.sig, span, seen);
                }
            }
            Ty::Function(func) => {
                self.check_channel_sendable_in_ty_inner(func.ret, span, seen);
                for p in func.params {
                    self.check_channel_sendable_in_ty_inner(p.ty, span, seen);
                }
            }
            Ty::Named { type_args, .. } => {
                for a in type_args {
                    self.check_channel_sendable_in_ty_inner(a, span, seen);
                }
            }
            Ty::Primitive(_)
            | Ty::TypeParam { .. }
            | Ty::SelfType
            | Ty::IntLiteral(_)
            | Ty::TypeVar(_)
            | Ty::Error => {}
        }
    }

    /// Collects local variable/parameter symbols mutated anywhere inside `stmt` (including nested closures).
    fn collect_mutated_locals_in_stmt(&self, stmt: &Stmt, out: &mut HashSet<SymbolId>) {
        walk_exprs_in_stmt(stmt, &mut |e| self.record_mutated_local_expr(e, out));
    }

    /// Collects local variable/parameter symbols mutated anywhere inside `expr` (including nested closures).
    fn collect_mutated_locals_in_expr(&self, expr: &Expr, out: &mut HashSet<SymbolId>) {
        walk_expr_all(expr, &mut |e| self.record_mutated_local_expr(e, out));
    }

    /// Collects local variable/parameter symbols mutated anywhere inside `block` (including nested closures).
    fn collect_mutated_locals_in_block(&self, block: &Block, out: &mut HashSet<SymbolId>) {
        walk_exprs_in_block(block, true, &mut |e| self.record_mutated_local_expr(e, out));
    }

    /// Records the root local symbol of a single expression if it assigns, inc/decs, takes `&mut`, or calls a mutating value method.
    fn record_mutated_local_expr(&self, expr: &Expr, out: &mut HashSet<SymbolId>) {
        match &expr.kind {
            ExprKind::Assign { target, .. } => {
                self.record_value_root_local_sym(target, out);
            }
            ExprKind::UnaryPrefix {
                op: PrefixUnaryOp::PreInc | PrefixUnaryOp::PreDec | PrefixUnaryOp::AddressOf,
                target,
            } => {
                if let ExprKind::UnaryPrefix {
                    op: PrefixUnaryOp::AddressOf,
                    ..
                } = &expr.kind
                {
                    if let Some(res_ty) = self.module().node_type(expr.id) {
                        if matches!(
                            self.types().get(res_ty),
                            Ty::Reference { is_const: true, .. }
                        ) {
                            return;
                        }
                    }
                }
                self.record_value_root_local_sym(target, out);
            }
            ExprKind::UnaryPostfix {
                op: PostfixUnaryOp::PostInc | PostfixUnaryOp::PostDec,
                target,
            } => {
                self.record_value_root_local_sym(target, out);
            }
            ExprKind::Call { callee, .. } => {
                let inner = unwrap_parens(callee);
                if let ExprKind::Member {
                    target: recv,
                    property: MemberProperty::Ident(prop),
                    is_optional: false,
                } = &inner.kind
                {
                    let is_mut = match self.module().resolution(inner.id) {
                        Some(Resolution::Member(m_sym)) => self.model.is_mutating_method(m_sym),
                        Some(Resolution::AnonMethod(_)) => {
                            self.is_mutating_anon_method_call(recv, prop.as_str())
                        }
                        _ => false,
                    };
                    if is_mut {
                        self.record_value_root_local_sym(recv, out);
                    }
                }
            }
            _ => {}
        }
    }

    /// Inserts the root local variable symbol of `expr`, stopping before heap-reference indirections.
    fn record_value_root_local_sym(&self, expr: &Expr, out: &mut HashSet<SymbolId>) {
        match &expr.kind {
            ExprKind::Parenthesized(inner) => self.record_value_root_local_sym(inner, out),
            ExprKind::Ident(_) => {
                if let Some(Resolution::Symbol(sym)) = self.module().resolution(expr.id) {
                    if matches!(
                        self.symbols().get(sym).kind,
                        SymbolKind::Variable {
                            is_global: false,
                            ..
                        }
                    ) {
                        out.insert(sym);
                    }
                }
            }
            ExprKind::Member { target, .. } | ExprKind::Index { target, .. } => {
                let target_is_heap_ref = self.module().node_type(target.id).is_some_and(|ty| {
                    match self.types().get(ty) {
                        Ty::Pointer { .. } | Ty::Reference { .. } => true,
                        Ty::Named { symbol, .. } => matches!(
                            self.symbols().get(*symbol).kind,
                            SymbolKind::Class { .. } | SymbolKind::Interface { .. }
                        ),
                        _ => false,
                    }
                });
                if !target_is_heap_ref {
                    self.record_value_root_local_sym(target, out);
                }
            }
            _ => {}
        }
    }

    /// Validates `spawn` tasks inside a top-level [`SourceElement`].
    fn check_spawn_in_element(&mut self, elem: &SourceElement, top_mutated: &HashSet<SymbolId>) {
        match elem {
            SourceElement::Decl(d) => self.check_spawn_in_decl(d, top_mutated),
            SourceElement::Export(exp) => match &exp.kind {
                ExportKind::Decl(d) => self.check_spawn_in_decl(d, top_mutated),
                ExportKind::Default(e) => self.check_spawn_in_expr(e, top_mutated, None),
                ExportKind::Named { .. } => {}
            },
            SourceElement::Stmt(stmt) => self.check_spawn_in_stmt(stmt, top_mutated, None),
            SourceElement::Import(_) => {}
        }
    }

    /// Validates `spawn` tasks inside a declaration, building per-body mutated-local sets.
    fn check_spawn_in_decl(&mut self, decl: &Decl, outer_mutated: &HashSet<SymbolId>) {
        match &decl.kind {
            DeclKind::Function(f) => {
                if let Some(body) = &f.body {
                    let mut mutated = HashSet::new();
                    self.collect_mutated_locals_in_block(body, &mut mutated);
                    self.check_spawn_in_block(body, &mutated, None);
                }
            }
            DeclKind::SingleExtern(se) => {
                if let Some(body) = &se.body {
                    let mut mutated = HashSet::new();
                    self.collect_mutated_locals_in_block(body, &mut mutated);
                    self.check_spawn_in_block(body, &mutated, None);
                }
            }
            DeclKind::Struct(st) => {
                let owner_ty = self
                    .collected
                    .decl_symbols
                    .get(&decl.id)
                    .and_then(|&s| self.symbols().get(s).ty);
                for m in &st.members {
                    match m {
                        StructMember::Field(f) => {
                            if let Some(init) = &f.init {
                                let mut mutated = HashSet::new();
                                self.collect_mutated_locals_in_expr(init, &mut mutated);
                                self.check_spawn_in_expr(init, &mutated, None);
                            }
                        }
                        StructMember::Constructor(c) => {
                            let mut mutated = HashSet::new();
                            self.collect_mutated_locals_in_block(&c.body, &mut mutated);
                            self.check_spawn_in_block(
                                &c.body,
                                &mutated,
                                owner_ty.map(|t| (t, true)),
                            );
                        }
                        StructMember::Method(mt) => {
                            let mut mutated = HashSet::new();
                            self.collect_mutated_locals_in_block(&mt.body, &mut mutated);
                            let this_info = if mt.is_static {
                                None
                            } else {
                                owner_ty.map(|t| (t, true))
                            };
                            self.check_spawn_in_block(&mt.body, &mutated, this_info);
                        }
                    }
                }
            }
            DeclKind::Class(cls) => {
                let owner_ty = self
                    .collected
                    .decl_symbols
                    .get(&decl.id)
                    .and_then(|&s| self.symbols().get(s).ty);
                for m in &cls.members {
                    match m {
                        ClassMember::Field(f) => {
                            if let Some(init) = &f.init {
                                let mut mutated = HashSet::new();
                                self.collect_mutated_locals_in_expr(init, &mut mutated);
                                self.check_spawn_in_expr(init, &mutated, None);
                            }
                        }
                        ClassMember::Constructor(c) => {
                            let mut mutated = HashSet::new();
                            self.collect_mutated_locals_in_block(&c.body, &mut mutated);
                            self.check_spawn_in_block(
                                &c.body,
                                &mutated,
                                owner_ty.map(|t| (t, false)),
                            );
                        }
                        ClassMember::Method(mt) => {
                            let mut mutated = HashSet::new();
                            self.collect_mutated_locals_in_block(&mt.body, &mut mutated);
                            let this_info = if mt.is_static {
                                None
                            } else {
                                owner_ty.map(|t| (t, false))
                            };
                            self.check_spawn_in_block(&mt.body, &mutated, this_info);
                        }
                        ClassMember::GetterSetter(gs) => {
                            let mut mutated = HashSet::new();
                            self.collect_mutated_locals_in_block(&gs.body, &mut mutated);
                            let this_info = if gs.is_static {
                                None
                            } else {
                                owner_ty.map(|t| (t, false))
                            };
                            self.check_spawn_in_block(&gs.body, &mutated, this_info);
                        }
                    }
                }
            }
            DeclKind::Variable(vs) => {
                for vd in &vs.declarations {
                    if let Some(init) = &vd.init {
                        self.check_spawn_in_expr(init, outer_mutated, None);
                    }
                }
            }
            DeclKind::Using(us) => {
                self.check_spawn_in_expr(&us.init, outer_mutated, None);
            }
            _ => {}
        }
    }

    /// Validates `spawn` tasks inside a block.
    fn check_spawn_in_block(
        &mut self,
        block: &Block,
        mutated_locals: &HashSet<SymbolId>,
        enclosing_this: Option<(TyId, bool)>,
    ) {
        for stmt in &block.statements {
            self.check_spawn_in_stmt(stmt, mutated_locals, enclosing_this);
        }
    }

    /// Validates `spawn` tasks inside a statement.
    fn check_spawn_in_stmt(
        &mut self,
        stmt: &Stmt,
        mutated_locals: &HashSet<SymbolId>,
        enclosing_this: Option<(TyId, bool)>,
    ) {
        match &stmt.kind {
            StmtKind::Block(b) => self.check_spawn_in_block(b, mutated_locals, enclosing_this),
            StmtKind::Unsafe(u) => {
                self.check_spawn_in_block(&u.block, mutated_locals, enclosing_this)
            }
            StmtKind::Variable(vs) => {
                for vd in &vs.declarations {
                    if let Some(init) = &vd.init {
                        self.check_spawn_in_expr(init, mutated_locals, enclosing_this);
                    }
                }
            }
            StmtKind::Using(us) => {
                self.check_spawn_in_expr(&us.init, mutated_locals, enclosing_this);
            }
            StmtKind::If(i) => {
                self.check_spawn_in_expr(&i.condition, mutated_locals, enclosing_this);
                self.check_spawn_in_stmt(&i.then_branch, mutated_locals, enclosing_this);
                if let Some(eb) = &i.else_branch {
                    self.check_spawn_in_stmt(eb, mutated_locals, enclosing_this);
                }
            }
            StmtKind::While(w) => {
                self.check_spawn_in_expr(&w.condition, mutated_locals, enclosing_this);
                self.check_spawn_in_stmt(&w.body, mutated_locals, enclosing_this);
            }
            StmtKind::DoWhile(dw) => {
                self.check_spawn_in_stmt(&dw.body, mutated_locals, enclosing_this);
                self.check_spawn_in_expr(&dw.condition, mutated_locals, enclosing_this);
            }
            StmtKind::For(fs) => match fs.as_ref() {
                ForStmt::Standard {
                    init,
                    test,
                    update,
                    body,
                } => {
                    if let Some(fi) = init {
                        match fi {
                            ForInit::Let(decls) | ForInit::Const(decls) => {
                                for vd in decls {
                                    if let Some(ie) = &vd.init {
                                        self.check_spawn_in_expr(
                                            ie,
                                            mutated_locals,
                                            enclosing_this,
                                        );
                                    }
                                }
                            }
                            ForInit::Expr(es) => {
                                for e in es {
                                    self.check_spawn_in_expr(e, mutated_locals, enclosing_this);
                                }
                            }
                        }
                    }
                    if let Some(t) = test {
                        self.check_spawn_in_expr(t, mutated_locals, enclosing_this);
                    }
                    if let Some(upd) = update {
                        for e in upd {
                            self.check_spawn_in_expr(e, mutated_locals, enclosing_this);
                        }
                    }
                    self.check_spawn_in_stmt(body, mutated_locals, enclosing_this);
                }
                ForStmt::Iteration { iterable, body, .. } => {
                    self.check_spawn_in_expr(iterable, mutated_locals, enclosing_this);
                    self.check_spawn_in_stmt(body, mutated_locals, enclosing_this);
                }
            },
            StmtKind::Labeled(ls) => {
                self.check_spawn_in_stmt(&ls.statement, mutated_locals, enclosing_this);
            }
            StmtKind::Return(r) => {
                if let Some(v) = &r.value {
                    self.check_spawn_in_expr(v, mutated_locals, enclosing_this);
                }
            }
            StmtKind::Defer(d) => {
                self.check_spawn_in_stmt(&d.statement, mutated_locals, enclosing_this);
            }
            StmtKind::Expr(e) => self.check_spawn_in_expr(e, mutated_locals, enclosing_this),
            StmtKind::Switch(sw) => {
                self.check_spawn_in_expr(&sw.target, mutated_locals, enclosing_this);
                for case in &sw.cases {
                    match case {
                        SwitchCase::Case { guard, body, .. } => {
                            if let Some(g) = guard {
                                self.check_spawn_in_expr(g, mutated_locals, enclosing_this);
                            }
                            for s in body {
                                self.check_spawn_in_stmt(s, mutated_locals, enclosing_this);
                            }
                        }
                        SwitchCase::Default { body, .. } => {
                            for s in body {
                                self.check_spawn_in_stmt(s, mutated_locals, enclosing_this);
                            }
                        }
                    }
                }
            }
            StmtKind::Decl(d) => self.check_spawn_in_decl(d, mutated_locals),
            _ => {}
        }
    }

    /// Validates `spawn` expressions, captures, return types, and global/`static` accesses inside `expr`.
    fn check_spawn_in_expr(
        &mut self,
        expr: &Expr,
        mutated_locals: &HashSet<SymbolId>,
        enclosing_this: Option<(TyId, bool)>,
    ) {
        match &expr.kind {
            ExprKind::UnaryPrefix {
                op: PrefixUnaryOp::Spawn,
                target,
            } => {
                self.validate_spawn_expr(expr, target, mutated_locals, enclosing_this);
            }
            ExprKind::Object(members) => {
                let obj_ty = self.module().node_type(expr.id);
                for m in members {
                    match m {
                        ObjectMember::Property { value, .. } => {
                            self.check_spawn_in_expr(value, mutated_locals, enclosing_this);
                        }
                        ObjectMember::Spread { expr, .. } => {
                            self.check_spawn_in_expr(expr, mutated_locals, enclosing_this);
                        }
                        ObjectMember::Method(om) => {
                            let mut inner_mutated = HashSet::new();
                            self.collect_mutated_locals_in_block(&om.body, &mut inner_mutated);
                            self.check_spawn_in_block(
                                &om.body,
                                &inner_mutated,
                                obj_ty.map(|t| (t, true)),
                            );
                        }
                        ObjectMember::Shorthand { .. } => {}
                    }
                }
            }
            ExprKind::ArrowFunction(arrow) => match &arrow.body {
                ArrowBody::Expr(e) => {
                    self.check_spawn_in_expr(e, mutated_locals, enclosing_this);
                }
                ArrowBody::Block(b) => {
                    self.check_spawn_in_block(b, mutated_locals, enclosing_this);
                }
            },
            _ => for_each_immediate_child_expr(expr, &mut |child| {
                self.check_spawn_in_expr(child, mutated_locals, enclosing_this);
            }),
        }
    }

    /// Validates a single `spawn target` expression against static `Sendable` and capture rules.
    fn validate_spawn_expr(
        &mut self,
        spawn_expr: &Expr,
        target: &Expr,
        mutated_locals: &HashSet<SymbolId>,
        enclosing_this: Option<(TyId, bool)>,
    ) {
        // 1. Validate flattened return type is `Sendable` (allowing `void` / `never`).
        if let Some(spawn_ty) = self.module().node_type(spawn_expr.id) {
            if let Some(ret_inner) = self.prelude().as_promise(self.types(), spawn_ty) {
                if ret_inner != self.types().void()
                    && ret_inner != self.types().never()
                    && !self.types().is_error(ret_inner)
                    && !self.is_sendable_ty(ret_inner, &HashMap::new(), &mut HashSet::new())
                {
                    let ret_str = self.types().format_ty(ret_inner, self.symbols());
                    self.emit_not_sendable(
                        spawn_expr.span,
                        format!(
                            "Return type `{}` of `spawn` task is not `Sendable`",
                            ret_str
                        ),
                    );
                }
            }
        }

        // 2. Restrict operand to a direct closure literal or top-level/static function reference.
        let inner = unwrap_parens(target);
        match &inner.kind {
            ExprKind::ArrowFunction(arrow) => {
                let captures = self
                    .module()
                    .closure_captures(inner.id)
                    .map(|s| s.to_vec())
                    .unwrap_or_default();
                for cap in captures {
                    match cap.target {
                        CaptureTarget::Local(sym_id) => {
                            let (sym_name, sym_ty, is_mutable_binding) = {
                                let info = self.symbols().get(sym_id);
                                let is_mut = matches!(
                                    info.kind,
                                    SymbolKind::Variable {
                                        binding: BindingKind::Let
                                            | BindingKind::Param
                                            | BindingKind::RestParam,
                                        ..
                                    }
                                );
                                (info.name.clone(), info.ty, is_mut)
                            };
                            if let Some(cap_ty) = sym_ty {
                                if !self.is_sendable_ty(
                                    cap_ty,
                                    &HashMap::new(),
                                    &mut HashSet::new(),
                                ) {
                                    let ty_str = self.types().format_ty(cap_ty, self.symbols());
                                    self.emit_not_sendable(
                                        cap.span,
                                        format!(
                                            "Cannot capture non-`Sendable` variable `{}` of type `{}` in `spawn`",
                                            sym_name, ty_str
                                        ),
                                    );
                                }
                            }
                            if is_mutable_binding && mutated_locals.contains(&sym_id) {
                                self.emit_not_sendable(
                                    cap.span,
                                    format!(
                                        "Cannot capture mutable variable `{}` that is reassigned or mutated across a `spawn` boundary",
                                        sym_name
                                    ),
                                );
                            }
                        }
                        CaptureTarget::This { .. } => {
                            let allowed = enclosing_this.is_some_and(|(owner_ty, is_value)| {
                                is_value
                                    && self.is_sendable_ty(
                                        owner_ty,
                                        &HashMap::new(),
                                        &mut HashSet::new(),
                                    )
                            });
                            if !allowed {
                                self.emit_not_sendable(
                                    cap.span,
                                    "Cannot capture non-`Sendable` `this` across a `spawn` boundary"
                                        .to_string(),
                                );
                            }
                        }
                    }
                }

                // Check direct global/`static` accesses inside the spawned closure (including nested closures).
                let mut violations: Vec<(Span, String)> = Vec::new();
                let check_expr = |e: &Expr, out: &mut Vec<(Span, String)>| {
                    self.check_spawn_shared_state_expr(e, out);
                };
                match &arrow.body {
                    ArrowBody::Expr(e) => {
                        walk_expr_all(e, &mut |ex| check_expr(ex, &mut violations))
                    }
                    ArrowBody::Block(b) => {
                        walk_exprs_in_block(b, true, &mut |ex| check_expr(ex, &mut violations))
                    }
                }
                for (span, msg) in violations {
                    self.emit_not_sendable(span, msg);
                }

                // Also recurse to validate any nested `spawn` inside the spawned closure body.
                match &arrow.body {
                    ArrowBody::Expr(e) => {
                        self.check_spawn_in_expr(e, mutated_locals, enclosing_this);
                    }
                    ArrowBody::Block(b) => {
                        self.check_spawn_in_block(b, mutated_locals, enclosing_this);
                    }
                }
            }
            ExprKind::Ident(_) => {
                let is_top_level_fn = matches!(
                    self.module().resolution(inner.id),
                    Some(Resolution::Symbol(sym))
                        if matches!(self.symbols().get(sym).kind, SymbolKind::Function { .. })
                );
                if !is_top_level_fn {
                    self.maybe_emit_indirect_spawn_error(inner);
                }
            }
            ExprKind::Member {
                is_optional: false, ..
            } => {
                let is_static_method = matches!(
                    self.module().resolution(inner.id),
                    Some(Resolution::Member(sym))
                        if matches!(
                            self.symbols().get(sym).kind,
                            SymbolKind::Method { is_static: true, .. }
                        )
                );
                if !is_static_method {
                    self.maybe_emit_indirect_spawn_error(inner);
                }
            }
            _ => {
                self.maybe_emit_indirect_spawn_error(inner);
                self.check_spawn_in_expr(target, mutated_locals, enclosing_this);
            }
        }
    }

    /// Emits `E3009` if `inner` is a valid zero-argument function value that is not a direct closure or top-level/static function ref.
    fn maybe_emit_indirect_spawn_error(&mut self, inner: &Expr) {
        let Some(ty) = self.module().node_type(inner.id) else {
            return;
        };
        if let Ty::Function(f) = self.types().get(ty) {
            if f.type_param_count == 0 && f.params.is_empty() && !f.is_variadic {
                self.emit_not_sendable(
                    inner.span,
                    "`spawn` requires a direct closure literal or top-level/static function reference so captures can be statically verified as `Sendable`"
                        .to_string(),
                );
            }
        }
    }

    /// Checks a single expression inside a `spawn` body for illegal global or `static` field accesses.
    fn check_spawn_shared_state_expr(&self, expr: &Expr, out: &mut Vec<(Span, String)>) {
        match &expr.kind {
            ExprKind::Ident(_) => {
                let Some(Resolution::Symbol(sym_id)) = self.module().resolution(expr.id) else {
                    return;
                };
                if sym_id == self.prelude().console {
                    return;
                }
                let info = self.symbols().get(sym_id);
                match &info.kind {
                    SymbolKind::Variable {
                        binding: BindingKind::Let,
                        is_global: true,
                    } => {
                        out.push((
                            expr.span,
                            format!(
                                "Cannot access mutable global variable `{}` inside `spawn`",
                                info.name
                            ),
                        ));
                    }
                    SymbolKind::Variable {
                        binding: BindingKind::Const | BindingKind::Using,
                        is_global: true,
                    } => {
                        if let Some(gty) = info.ty {
                            if !self.is_sendable_ty(gty, &HashMap::new(), &mut HashSet::new()) {
                                let ty_str = self.types().format_ty(gty, self.symbols());
                                out.push((
                                    expr.span,
                                    format!(
                                        "Cannot access non-`Sendable` global variable `{}` of type `{}` inside `spawn`",
                                        info.name, ty_str
                                    ),
                                ));
                            }
                        }
                    }
                    SymbolKind::ExternVar {
                        is_const: false, ..
                    } => {
                        out.push((
                            expr.span,
                            format!(
                                "Cannot access mutable `extern` variable `{}` inside `spawn`",
                                info.name
                            ),
                        ));
                    }
                    SymbolKind::ExternVar { is_const: true, .. } => {
                        if let Some(gty) = info.ty {
                            if !self.is_sendable_ty(gty, &HashMap::new(), &mut HashSet::new()) {
                                let ty_str = self.types().format_ty(gty, self.symbols());
                                out.push((
                                    expr.span,
                                    format!(
                                        "Cannot access non-`Sendable` `extern` variable `{}` of type `{}` inside `spawn`",
                                        info.name, ty_str
                                    ),
                                ));
                            }
                        }
                    }
                    _ => {}
                }
            }
            ExprKind::Member { .. } => {
                if let Some(Resolution::Member(sym_id)) = self.module().resolution(expr.id) {
                    let info = self.symbols().get(sym_id);
                    if let SymbolKind::Field {
                        is_static: true,
                        is_readonly,
                        ..
                    } = &info.kind
                    {
                        if !*is_readonly {
                            out.push((
                                expr.span,
                                format!(
                                    "Cannot access mutable `static` field `{}` inside `spawn`",
                                    info.name
                                ),
                            ));
                        } else if let Some(fty) = info.ty {
                            if !self.is_sendable_ty(fty, &HashMap::new(), &mut HashSet::new()) {
                                let ty_str = self.types().format_ty(fty, self.symbols());
                                out.push((
                                    expr.span,
                                    format!(
                                        "Cannot access non-`Sendable` `static` field `{}` of type `{}` inside `spawn`",
                                        info.name, ty_str
                                    ),
                                ));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // -----------------------------------------------------------------------
    // Generic AST Walk Helpers
    // -----------------------------------------------------------------------

    /// Visits all expressions within a top-level [`SourceElement`].
    fn visit_stmts_and_exprs_in_element(&self, elem: &SourceElement, f: &mut dyn FnMut(&Expr)) {
        match elem {
            SourceElement::Decl(d) => self.visit_exprs_in_decl(d, f),
            SourceElement::Export(exp) => match &exp.kind {
                ExportKind::Decl(d) => self.visit_exprs_in_decl(d, f),
                ExportKind::Default(e) => walk_expr_all(e, f),
                ExportKind::Named { .. } => {}
            },
            SourceElement::Stmt(s) => walk_exprs_in_stmt(s, f),
            SourceElement::Import(_) => {}
        }
    }

    /// Visits all expressions within a declaration.
    fn visit_exprs_in_decl(&self, decl: &Decl, f: &mut dyn FnMut(&Expr)) {
        match &decl.kind {
            DeclKind::Function(func) => {
                if let Some(body) = &func.body {
                    walk_exprs_in_block(body, true, f);
                }
            }
            DeclKind::SingleExtern(se) => {
                if let Some(body) = &se.body {
                    walk_exprs_in_block(body, true, f);
                }
            }
            DeclKind::Struct(st) => {
                for m in &st.members {
                    match m {
                        StructMember::Field(fl) => {
                            if let Some(init) = &fl.init {
                                walk_expr_all(init, f);
                            }
                        }
                        StructMember::Constructor(c) => walk_exprs_in_block(&c.body, true, f),
                        StructMember::Method(mt) => walk_exprs_in_block(&mt.body, true, f),
                    }
                }
            }
            DeclKind::Class(cls) => {
                for m in &cls.members {
                    match m {
                        ClassMember::Field(fl) => {
                            if let Some(init) = &fl.init {
                                walk_expr_all(init, f);
                            }
                        }
                        ClassMember::Constructor(c) => walk_exprs_in_block(&c.body, true, f),
                        ClassMember::Method(mt) => walk_exprs_in_block(&mt.body, true, f),
                        ClassMember::GetterSetter(gs) => walk_exprs_in_block(&gs.body, true, f),
                    }
                }
            }
            DeclKind::Variable(vs) => {
                for vd in &vs.declarations {
                    if let Some(init) = &vd.init {
                        walk_expr_all(init, f);
                    }
                }
            }
            DeclKind::Using(us) => walk_expr_all(&us.init, f),
            _ => {}
        }
    }
}

/// Mutability classification of a method receiver expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ReceiverMutability {
    Mutable,
    Immutable(&'static str),
    Temporary,
}

/// Control-flow summary returned by Sub-pass 4D statement analyzers.
#[derive(Debug, Clone)]
struct StmtFlow {
    falls_through: bool,
    breaks_to: HashSet<Option<String>>,
}

impl StmtFlow {
    /// Creates a summary representing normal fall-through with no pending breaks.
    #[inline]
    fn falls() -> Self {
        Self {
            falls_through: true,
            breaks_to: HashSet::new(),
        }
    }

    /// Creates a summary representing a diverging statement (`return`, `continue`, `never`).
    #[inline]
    fn diverges() -> Self {
        Self {
            falls_through: false,
            breaks_to: HashSet::new(),
        }
    }

    /// Removes unlabeled and matching labeled breaks for an enclosing loop, returning `true` if any matched.
    fn consume_breaks(&mut self, active_label: Option<&str>) -> bool {
        let mut matched = self.breaks_to.remove(&None);
        if let Some(lbl) = active_label {
            if self.breaks_to.remove(&Some(lbl.to_string())) {
                matched = true;
            }
        }
        matched
    }
}

// ---------------------------------------------------------------------------
// NLL-Style Local Borrow Exclusivity Analyzer
// ---------------------------------------------------------------------------

/// A single projection step in a tracked [`BorrowPlace`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum PlaceStep {
    Field(String),
    TupleIndex(u64),
    ArrayElem,
}

/// Root variable plus projection path identifying a borrowed memory region.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct BorrowPlace {
    root: SymbolId,
    steps: Vec<PlaceStep>,
}

impl BorrowPlace {
    /// Returns `true` if `self` and `other` can refer to overlapping memory locations.
    fn overlaps(&self, other: &Self) -> bool {
        if self.root != other.root {
            return false;
        }
        for (a, b) in self.steps.iter().zip(other.steps.iter()) {
            match (a, b) {
                (PlaceStep::Field(f1), PlaceStep::Field(f2)) => {
                    if f1 != f2 {
                        return false;
                    }
                }
                (PlaceStep::TupleIndex(i1), PlaceStep::TupleIndex(i2)) => {
                    if i1 != i2 {
                        return false;
                    }
                }
                (PlaceStep::ArrayElem, _) | (_, PlaceStep::ArrayElem) => {}
                _ => {}
            }
        }
        true
    }
}

/// Kind of access recorded at a monotonic tick inside a function body.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AccessKind {
    Read,
    WriteOrResize,
    Borrow { is_mut: bool },
}

/// A local borrow variable tracked with an NLL-style `[decl_tick, last_use_tick]` interval.
#[derive(Debug, Clone)]
struct TrackedBorrow {
    borrow_sym: SymbolId,
    origin: BorrowPlace,
    is_mut: bool,
    parent: Option<SymbolId>,
    decl_tick: u32,
    last_use_tick: u32,
}

/// A single memory access recorded against a [`BorrowPlace`].
#[derive(Debug, Clone)]
struct AccessEvent {
    tick: u32,
    place: BorrowPlace,
    kind: AccessKind,
    span: Span,
    via_borrow_sym: Option<SymbolId>,
    skip_borrow_sym: Option<SymbolId>,
}

/// Collected borrow operand inside a single call expression.
struct CallBorrow {
    place: BorrowPlace,
    is_mut: bool,
    is_receiver: bool,
}

/// Stateful per-body analyzer implementing same-call aliasing and NLL local borrow checks (`E3008`).
struct NllContext<'a> {
    model: &'a SemanticModel,
    module_id: ModuleId,
    file_id: FileId,
    diagnostics: &'a mut DiagnosticBag,
    tick: u32,
    loop_ranges: Vec<(u32, u32)>,
    borrows: Vec<TrackedBorrow>,
    borrow_index: HashMap<SymbolId, usize>,
    accesses: Vec<AccessEvent>,
}

impl<'a> NllContext<'a> {
    /// Creates an empty [`NllContext`] for a single callable body or top-level script.
    fn new(
        model: &'a SemanticModel,
        module_id: ModuleId,
        file_id: FileId,
        diagnostics: &'a mut DiagnosticBag,
    ) -> Self {
        Self {
            model,
            module_id,
            file_id,
            diagnostics,
            tick: 0,
            loop_ranges: Vec::new(),
            borrows: Vec::new(),
            borrow_index: HashMap::new(),
            accesses: Vec::new(),
        }
    }

    /// Returns the active module side-table.
    #[inline]
    fn module(&self) -> &ModuleSema {
        self.model
            .module(self.module_id)
            .expect("entry module must exist during Pass 4")
    }

    /// Advances and returns the next monotonic program-point tick.
    #[inline]
    fn next_tick(&mut self) -> u32 {
        self.tick += 1;
        self.tick
    }

    /// Visits a statement, recording ticks, loop ranges, borrow declarations, and accesses.
    fn visit_stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Block(b) => {
                for s in &b.statements {
                    self.visit_stmt(s);
                }
            }
            StmtKind::Unsafe(u) => {
                for s in &u.block.statements {
                    self.visit_stmt(s);
                }
            }
            StmtKind::Variable(vs) => {
                for vd in &vs.declarations {
                    self.visit_var_decl(vd);
                }
            }
            StmtKind::Using(us) => self.visit_expr(&us.init, AccessKind::Read),
            StmtKind::If(i) => {
                self.visit_expr(&i.condition, AccessKind::Read);
                self.visit_stmt(&i.then_branch);
                if let Some(eb) = &i.else_branch {
                    self.visit_stmt(eb);
                }
            }
            StmtKind::While(w) => {
                let start = self.next_tick();
                self.visit_expr(&w.condition, AccessKind::Read);
                self.visit_stmt(&w.body);
                let end = self.next_tick();
                self.loop_ranges.push((start, end));
            }
            StmtKind::DoWhile(dw) => {
                let start = self.next_tick();
                self.visit_stmt(&dw.body);
                self.visit_expr(&dw.condition, AccessKind::Read);
                let end = self.next_tick();
                self.loop_ranges.push((start, end));
            }
            StmtKind::For(fs) => match fs.as_ref() {
                ForStmt::Standard {
                    init,
                    test,
                    update,
                    body,
                } => {
                    if let Some(fi) = init {
                        match fi {
                            ForInit::Let(decls) | ForInit::Const(decls) => {
                                for vd in decls {
                                    self.visit_var_decl(vd);
                                }
                            }
                            ForInit::Expr(es) => {
                                for e in es {
                                    self.visit_expr(e, AccessKind::Read);
                                }
                            }
                        }
                    }
                    let start = self.next_tick();
                    if let Some(t) = test {
                        self.visit_expr(t, AccessKind::Read);
                    }
                    self.visit_stmt(body);
                    if let Some(upd) = update {
                        for e in upd {
                            self.visit_expr(e, AccessKind::Read);
                        }
                    }
                    let end = self.next_tick();
                    self.loop_ranges.push((start, end));
                }
                ForStmt::Iteration { iterable, body, .. } => {
                    self.visit_expr(iterable, AccessKind::Read);
                    let start = self.next_tick();
                    self.visit_stmt(body);
                    let end = self.next_tick();
                    self.loop_ranges.push((start, end));
                }
            },
            StmtKind::Labeled(ls) => self.visit_stmt(&ls.statement),
            StmtKind::Return(r) => {
                if let Some(v) = &r.value {
                    self.visit_expr(v, AccessKind::Read);
                }
            }
            StmtKind::Defer(d) => self.visit_stmt(&d.statement),
            StmtKind::Expr(e) => self.visit_expr(e, AccessKind::Read),
            StmtKind::Switch(sw) => {
                self.visit_expr(&sw.target, AccessKind::Read);
                for case in &sw.cases {
                    match case {
                        SwitchCase::Case { guard, body, .. } => {
                            if let Some(g) = guard {
                                self.visit_expr(g, AccessKind::Read);
                            }
                            for s in body {
                                self.visit_stmt(s);
                            }
                        }
                        SwitchCase::Default { body, .. } => {
                            for s in body {
                                self.visit_stmt(s);
                            }
                        }
                    }
                }
            }
            StmtKind::Decl(d) => match &d.kind {
                DeclKind::Variable(vs) => {
                    for vd in &vs.declarations {
                        self.visit_var_decl(vd);
                    }
                }
                DeclKind::Using(us) => self.visit_expr(&us.init, AccessKind::Read),
                _ => {}
            },
            StmtKind::Break(_)
            | StmtKind::Continue(_)
            | StmtKind::Debugger
            | StmtKind::Empty
            | StmtKind::Error => {}
        }
    }

    /// Visits a local variable declarator, registering tracked borrows initialized by borrow expressions.
    fn visit_var_decl(&mut self, vd: &VariableDecl) {
        let Some(init) = &vd.init else {
            return;
        };
        if let BindingTarget::Ident(ident) = &vd.target {
            if let Some(sym) = self.module().span_symbol(ident.span) {
                if let Some(var_ty) = self.model.symbols.get(sym).ty {
                    if self
                        .model
                        .prelude
                        .is_second_class_borrow(&self.model.types, var_ty)
                    {
                        let is_mut = self.is_mutable_borrow_ty(var_ty);
                        if let Some((origin, parent)) = self.extract_borrow_origin(init) {
                            let decl_tick = self.next_tick();
                            // Record child reborrow creation while skipping false self-conflict with `parent`.
                            self.accesses.push(AccessEvent {
                                tick: decl_tick,
                                place: origin.clone(),
                                kind: AccessKind::Borrow { is_mut },
                                span: init.span,
                                via_borrow_sym: Some(sym),
                                skip_borrow_sym: parent,
                            });
                            let idx = self.borrows.len();
                            self.borrows.push(TrackedBorrow {
                                borrow_sym: sym,
                                origin,
                                is_mut,
                                parent,
                                decl_tick,
                                last_use_tick: decl_tick,
                            });
                            self.borrow_index.insert(sym, idx);
                            return;
                        }
                    }
                }
            }
        }
        self.visit_expr(init, AccessKind::Read);
    }

    /// Visits an expression, recording accesses, borrow uses, and checking same-call aliasing.
    fn visit_expr(&mut self, expr: &Expr, ctx: AccessKind) {
        match &expr.kind {
            ExprKind::Parenthesized(inner) => self.visit_expr(inner, ctx),
            ExprKind::Ident(_) => {
                if let Some(Resolution::Symbol(sym)) = self.module().resolution(expr.id) {
                    let t = self.next_tick();
                    if let Some(&bidx) = self.borrow_index.get(&sym) {
                        self.borrows[bidx].last_use_tick = self.borrows[bidx].last_use_tick.max(t);
                        let origin = self.borrows[bidx].origin.clone();
                        self.accesses.push(AccessEvent {
                            tick: t,
                            place: origin,
                            kind: ctx,
                            span: expr.span,
                            via_borrow_sym: Some(sym),
                            skip_borrow_sym: None,
                        });
                    } else {
                        self.accesses.push(AccessEvent {
                            tick: t,
                            place: BorrowPlace {
                                root: sym,
                                steps: Vec::new(),
                            },
                            kind: ctx,
                            span: expr.span,
                            via_borrow_sym: None,
                            skip_borrow_sym: None,
                        });
                    }
                }
            }
            ExprKind::Member {
                target: recv,
                is_optional: false,
                ..
            } => {
                if let Some((place, via)) = self.extract_place_with_via(expr) {
                    let t = self.next_tick();
                    if let Some(b_sym) = via {
                        if let Some(&bidx) = self.borrow_index.get(&b_sym) {
                            self.borrows[bidx].last_use_tick =
                                self.borrows[bidx].last_use_tick.max(t);
                        }
                    }
                    self.accesses.push(AccessEvent {
                        tick: t,
                        place,
                        kind: ctx,
                        span: expr.span,
                        via_borrow_sym: via,
                        skip_borrow_sym: None,
                    });
                } else {
                    self.visit_expr(recv, AccessKind::Read);
                }
            }
            ExprKind::Member {
                target: recv,
                is_optional: true,
                ..
            } => {
                self.visit_expr(recv, AccessKind::Read);
            }
            ExprKind::Index {
                target: recv,
                index,
                is_optional: false,
            } => {
                if let Some((place, via)) = self.extract_place_with_via(expr) {
                    let t = self.next_tick();
                    if let Some(b_sym) = via {
                        if let Some(&bidx) = self.borrow_index.get(&b_sym) {
                            self.borrows[bidx].last_use_tick =
                                self.borrows[bidx].last_use_tick.max(t);
                        }
                    }
                    self.accesses.push(AccessEvent {
                        tick: t,
                        place,
                        kind: ctx,
                        span: expr.span,
                        via_borrow_sym: via,
                        skip_borrow_sym: None,
                    });
                } else {
                    self.visit_expr(recv, ctx);
                }
                self.visit_expr(index, AccessKind::Read);
            }
            ExprKind::Index {
                target: recv,
                index,
                is_optional: true,
            } => {
                self.visit_expr(recv, AccessKind::Read);
                self.visit_expr(index, AccessKind::Read);
            }
            ExprKind::Assign { op, target, value } => {
                // Evaluate RHS first so `arr[0] = sp[0]` uses `sp` before mutating `arr`.
                self.visit_expr(value, AccessKind::Read);
                let lhs_kind = AccessKind::WriteOrResize;
                self.visit_expr(target, lhs_kind);
                // Reassigning a borrow variable updates its origin to the new RHS if possible.
                if *op == AssignOp::Assign {
                    if let Some(Resolution::Symbol(sym)) =
                        self.module().resolution(unwrap_parens(target).id)
                    {
                        if self.borrow_index.contains_key(&sym) {
                            if let Some((new_origin, new_parent)) =
                                self.extract_borrow_origin(value)
                            {
                                let t = self.next_tick();
                                let idx = self.borrow_index[&sym];
                                self.borrows[idx].origin = new_origin;
                                self.borrows[idx].parent = new_parent;
                                self.borrows[idx].decl_tick = t;
                                self.borrows[idx].last_use_tick = t;
                            }
                        }
                    }
                }
            }
            ExprKind::UnaryPrefix { op, target } => match op {
                PrefixUnaryOp::PreInc | PrefixUnaryOp::PreDec => {
                    self.visit_expr(target, AccessKind::WriteOrResize);
                }
                PrefixUnaryOp::AddressOf => {
                    let is_mut = self.module().node_type(expr.id).is_some_and(|ty| {
                        matches!(
                            self.model.types.get(ty),
                            Ty::Reference {
                                is_const: false,
                                ..
                            } | Ty::Pointer {
                                is_const: false,
                                ..
                            }
                        )
                    });
                    self.visit_expr(target, AccessKind::Borrow { is_mut });
                }
                PrefixUnaryOp::Deref => {
                    self.visit_expr(target, ctx);
                }
                _ => self.visit_expr(target, AccessKind::Read),
            },
            ExprKind::UnaryPostfix { op, target } => match op {
                PostfixUnaryOp::PostInc | PostfixUnaryOp::PostDec => {
                    self.visit_expr(target, AccessKind::WriteOrResize);
                }
                PostfixUnaryOp::NonNull => self.visit_expr(target, AccessKind::Read),
            },
            ExprKind::Call { callee, args, .. } => {
                self.check_same_call_aliasing(expr.span, callee, args);

                let inner = unwrap_parens(callee);
                let mut is_mut_method_recv = false;
                let mut is_resize_recv = false;
                if let ExprKind::Member {
                    target: recv,
                    property: MemberProperty::Ident(prop),
                    is_optional: false,
                } = &inner.kind
                {
                    let name = prop.as_str();
                    if let Some(Resolution::Member(sym)) = self.module().resolution(inner.id) {
                        let p = &self.model.prelude;
                        if sym == p.array_push
                            || sym == p.array_pop
                            || sym == p.array_swap
                            || sym == p.span_swap
                            || sym == p.map_clear
                        {
                            is_resize_recv = true;
                        } else if self.model.is_mutating_method(sym) || sym == p.array_as_span {
                            is_mut_method_recv = true;
                        }
                    } else if name == "push" || name == "pop" || name == "swap" {
                        is_resize_recv = true;
                    }
                    let recv_access = if is_resize_recv || is_mut_method_recv {
                        AccessKind::WriteOrResize
                    } else {
                        AccessKind::Read
                    };
                    self.visit_expr(recv, recv_access);
                } else {
                    self.visit_expr(callee, AccessKind::Read);
                }

                for arg in args {
                    self.visit_expr(&arg.expr, AccessKind::Read);
                }
            }
            ExprKind::Binary { left, right, .. } => {
                self.visit_expr(left, AccessKind::Read);
                self.visit_expr(right, AccessKind::Read);
            }
            ExprKind::Ternary {
                condition,
                then_expr,
                else_expr,
            } => {
                self.visit_expr(condition, AccessKind::Read);
                self.visit_expr(then_expr, AccessKind::Read);
                self.visit_expr(else_expr, AccessKind::Read);
            }
            ExprKind::Array(els) => {
                for el in els {
                    self.visit_expr(&el.expr, AccessKind::Read);
                }
            }
            ExprKind::Object(members) => {
                for m in members {
                    match m {
                        ObjectMember::Property { value, .. } => {
                            self.visit_expr(value, AccessKind::Read);
                        }
                        ObjectMember::Spread { expr, .. } => {
                            self.visit_expr(expr, AccessKind::Read);
                        }
                        ObjectMember::Method(_) | ObjectMember::Shorthand { .. } => {}
                    }
                }
            }
            ExprKind::StructInstantiation(si) => {
                for field in &si.fields {
                    match field {
                        StructFieldInit::Field { value: Some(v), .. } => {
                            self.visit_expr(v, AccessKind::Read);
                        }
                        StructFieldInit::Spread { expr, .. } => {
                            self.visit_expr(expr, AccessKind::Read);
                        }
                        StructFieldInit::Field { value: None, .. } => {}
                    }
                }
            }
            ExprKind::Switch { target, arms } => {
                self.visit_expr(target, AccessKind::Read);
                for arm in arms {
                    match arm {
                        SwitchExprArm::Case { guard, body, .. } => {
                            if let Some(g) = guard {
                                self.visit_expr(g, AccessKind::Read);
                            }
                            self.visit_expr(body, AccessKind::Read);
                        }
                        SwitchExprArm::Default { body, .. } => {
                            self.visit_expr(body, AccessKind::Read);
                        }
                    }
                }
            }
            ExprKind::TemplateString(parts) => {
                for p in parts {
                    if let TemplateStringPart::Expr(e) = p {
                        self.visit_expr(e, AccessKind::Read);
                    }
                }
            }
            ExprKind::Sequence(es) => {
                for e in es {
                    self.visit_expr(e, AccessKind::Read);
                }
            }
            ExprKind::Cast { expr: inner, .. } | ExprKind::TypeTest { expr: inner, .. } => {
                self.visit_expr(inner, AccessKind::Read);
            }
            ExprKind::New { callee, args, .. } => {
                self.visit_expr(callee, AccessKind::Read);
                if let Some(list) = args {
                    for a in list {
                        self.visit_expr(&a.expr, AccessKind::Read);
                    }
                }
            }
            ExprKind::Unsafe(b) => {
                for s in &b.statements {
                    self.visit_stmt(s);
                }
            }
            ExprKind::ArrowFunction(_)
            | ExprKind::Literal(_)
            | ExprKind::This
            | ExprKind::Super
            | ExprKind::Sizeof(_)
            | ExprKind::PredefinedTypeMember { .. }
            | ExprKind::Error => {}
        }
    }

    /// Detects overlapping borrows within a single function/method call (`E3008`).
    fn check_same_call_aliasing(&mut self, call_span: Span, callee: &Expr, args: &[Argument]) {
        let mut call_borrows: Vec<CallBorrow> = Vec::new();
        let inner = unwrap_parens(callee);

        // Include receiver borrow when calling a mutating method or Span projection method.
        if let ExprKind::Member {
            target: recv,
            is_optional: false,
            ..
        } = &inner.kind
        {
            if let Some(Resolution::Member(sym)) = self.module().resolution(inner.id) {
                let p = &self.model.prelude;
                let recv_mut = if self.model.is_mutating_method(sym)
                    || sym == p.array_push
                    || sym == p.array_pop
                    || sym == p.array_swap
                    || sym == p.array_as_span
                    || sym == p.span_swap
                    || sym == p.map_clear
                {
                    Some(true)
                } else if sym == p.array_as_readonly_span
                    || sym == p.readonly_array_as_readonly_span
                {
                    Some(false)
                } else {
                    None
                };
                if let Some(is_mut) = recv_mut {
                    if let Some((place, _)) = self.extract_place_with_via(recv) {
                        call_borrows.push(CallBorrow {
                            place,
                            is_mut,
                            is_receiver: true,
                        });
                    }
                }
            }
        }

        // Collect all borrow arguments (explicit `&expr`, `.asSpan()`, `.asReadonlySpan()`, `.sliceView()`, or borrow locals).
        let callee_params = self.callee_param_tys(inner);
        for (idx, arg) in args.iter().enumerate() {
            let param_ty = callee_params.get(idx).copied();
            if let Some((place, is_mut)) = self.extract_call_arg_borrow(&arg.expr, param_ty) {
                call_borrows.push(CallBorrow {
                    place,
                    is_mut,
                    is_receiver: false,
                });
            }
        }

        for i in 0..call_borrows.len() {
            for j in (i + 1)..call_borrows.len() {
                let a = &call_borrows[i];
                let b = &call_borrows[j];
                if (a.is_mut || b.is_mut) && a.place.overlaps(&b.place) {
                    let root_name = self.model.symbols.get(a.place.root).name.clone();
                    let detail = if a.is_receiver || b.is_receiver {
                        format!(
                            "Conflicting borrow of `{}`: cannot borrow while mutating receiver in the same call",
                            root_name
                        )
                    } else {
                        format!(
                            "Conflicting overlapping borrows of `{}` in the same call (at least one is mutable)",
                            root_name
                        )
                    };
                    self.diagnostics.push(diagnostic::borrow_conflict(
                        self.file_id,
                        call_span,
                        detail,
                    ));
                }
            }
        }
    }

    /// Returns parameter types for a direct call callee if available.
    fn callee_param_tys(&self, callee: &Expr) -> Vec<TyId> {
        let Some(ty) = self.module().node_type(callee.id) else {
            return Vec::new();
        };
        match self.model.types.get(ty) {
            Ty::Function(f) => f.params.iter().map(|p| p.ty).collect(),
            _ => Vec::new(),
        }
    }

    /// Extracts `(origin_place, is_mut)` if `arg_expr` passes a borrow into a call.
    fn extract_call_arg_borrow(
        &self,
        arg_expr: &Expr,
        param_ty: Option<TyId>,
    ) -> Option<(BorrowPlace, bool)> {
        let inner = unwrap_parens(arg_expr);
        if let ExprKind::UnaryPrefix {
            op: PrefixUnaryOp::AddressOf,
            target,
        } = &inner.kind
        {
            let (place, _) = self.extract_place_with_via(target)?;
            let is_mut = param_ty
                .or_else(|| self.module().node_type(inner.id))
                .is_some_and(|t| self.is_mutable_borrow_ty(t));
            return Some((place, is_mut));
        }
        let arg_ty = self.module().node_type(inner.id)?;
        if self
            .model
            .prelude
            .is_second_class_borrow(&self.model.types, arg_ty)
        {
            let (place, _) = self.extract_borrow_origin(inner)?;
            let is_mut = param_ty
                .filter(|&pt| {
                    self.model
                        .prelude
                        .is_second_class_borrow(&self.model.types, pt)
                })
                .map_or_else(
                    || self.is_mutable_borrow_ty(arg_ty),
                    |pt| self.is_mutable_borrow_ty(pt),
                );
            return Some((place, is_mut));
        }
        None
    }

    /// Extracts `(origin_place, parent_borrow_sym)` from a borrow-producing expression.
    fn extract_borrow_origin(&self, expr: &Expr) -> Option<(BorrowPlace, Option<SymbolId>)> {
        let inner = unwrap_parens(expr);
        match &inner.kind {
            ExprKind::UnaryPrefix {
                op: PrefixUnaryOp::AddressOf,
                target,
            } => {
                let target_inner = unwrap_parens(target);
                if let ExprKind::UnaryPrefix {
                    op: PrefixUnaryOp::Deref,
                    target: ptr,
                } = &target_inner.kind
                {
                    return self.extract_borrow_origin(ptr);
                }
                self.extract_place_with_via(target)
            }
            ExprKind::Call { callee, .. } => {
                let c_inner = unwrap_parens(callee);
                if let ExprKind::Member {
                    target: recv,
                    is_optional: false,
                    ..
                } = &c_inner.kind
                {
                    if let Some(Resolution::Member(sym)) = self.module().resolution(c_inner.id) {
                        let p = &self.model.prelude;
                        if sym == p.array_as_span
                            || sym == p.array_as_readonly_span
                            || sym == p.readonly_array_as_readonly_span
                            || sym == p.span_slice_view
                            || sym == p.readonly_span_slice_view
                        {
                            return self.extract_place_with_via(recv);
                        }
                    }
                }
                None
            }
            ExprKind::Ident(_) => {
                let Some(Resolution::Symbol(sym)) = self.module().resolution(inner.id) else {
                    return None;
                };
                if let Some(&bidx) = self.borrow_index.get(&sym) {
                    return Some((self.borrows[bidx].origin.clone(), Some(sym)));
                }
                None
            }
            _ => None,
        }
    }

    /// Resolves `expr` into a [`BorrowPlace`] plus the immediate local borrow variable it traverses, if any.
    fn extract_place_with_via(&self, expr: &Expr) -> Option<(BorrowPlace, Option<SymbolId>)> {
        let inner = unwrap_parens(expr);
        match &inner.kind {
            ExprKind::Ident(_) => {
                let Some(Resolution::Symbol(sym)) = self.module().resolution(inner.id) else {
                    return None;
                };
                if let Some(&bidx) = self.borrow_index.get(&sym) {
                    Some((self.borrows[bidx].origin.clone(), Some(sym)))
                } else {
                    Some((
                        BorrowPlace {
                            root: sym,
                            steps: Vec::new(),
                        },
                        None,
                    ))
                }
            }
            ExprKind::Member {
                target,
                property: MemberProperty::Ident(prop),
                is_optional: false,
            } => {
                let (mut place, via) = self.extract_place_with_via(target)?;
                place
                    .steps
                    .push(PlaceStep::Field(prop.as_str().to_string()));
                Some((place, via))
            }
            ExprKind::Index {
                target,
                index,
                is_optional: false,
            } => {
                let (mut place, via) = self.extract_place_with_via(target)?;
                let target_ty = self.module().node_type(target.id);
                let is_tuple = target_ty.is_some_and(|t| {
                    let unwrapped = match self.model.types.get(t) {
                        Ty::Reference { elem, .. } | Ty::Pointer { elem, .. } => *elem,
                        _ => t,
                    };
                    matches!(self.model.types.get(unwrapped), Ty::Tuple(_))
                });
                if is_tuple {
                    if let ExprKind::Literal(lit) = &unwrap_parens(index).kind {
                        if let LiteralKind::Integer(int_lit) = &lit.kind {
                            place.steps.push(PlaceStep::TupleIndex(int_lit.value));
                            return Some((place, via));
                        }
                    }
                }
                place.steps.push(PlaceStep::ArrayElem);
                Some((place, via))
            }
            ExprKind::UnaryPrefix {
                op: PrefixUnaryOp::Deref,
                target,
            } => self.extract_place_with_via(target),
            _ => None,
        }
    }

    /// Returns `true` if `ty` is a mutable second-class borrow (`&T` or `Span<T>`).
    #[inline]
    fn is_mutable_borrow_ty(&self, ty: TyId) -> bool {
        matches!(
            self.model.types.get(ty),
            Ty::Reference {
                is_const: false,
                ..
            } | Ty::Pointer {
                is_const: false,
                ..
            }
        ) || self.model.prelude.as_span(&self.model.types, ty).is_some()
    }

    /// Extends borrow `last_use_tick` to loop end when declared before a loop and used inside it.
    fn extend_borrows_for_loops(&mut self) {
        let mut changed = true;
        while changed {
            changed = false;
            for b in &mut self.borrows {
                for &(start, end) in &self.loop_ranges {
                    if b.decl_tick < start && b.last_use_tick >= start && b.last_use_tick < end {
                        b.last_use_tick = end;
                        changed = true;
                    }
                }
            }
        }
    }

    /// Checks every recorded access against active borrow lifetimes (`E3008`).
    fn check_conflicts(&mut self) {
        let mut reported: HashSet<(Span, SymbolId)> = HashSet::new();
        for acc in &self.accesses {
            for b in &self.borrows {
                if !(b.decl_tick < acc.tick && acc.tick <= b.last_use_tick) {
                    continue;
                }
                if acc.via_borrow_sym == Some(b.borrow_sym)
                    || acc.skip_borrow_sym == Some(b.borrow_sym)
                {
                    continue;
                }
                // Ignore the creation event of a borrow itself.
                if acc.tick == b.decl_tick && acc.via_borrow_sym == Some(b.borrow_sym) {
                    continue;
                }
                if !b.origin.overlaps(&acc.place) {
                    continue;
                }
                let conflict = if b.is_mut {
                    true
                } else {
                    matches!(
                        acc.kind,
                        AccessKind::WriteOrResize | AccessKind::Borrow { is_mut: true }
                    )
                };
                if conflict && reported.insert((acc.span, b.borrow_sym)) {
                    let root_name = self.model.symbols.get(b.origin.root).name.clone();
                    let borrow_name = self.model.symbols.get(b.borrow_sym).name.clone();
                    let kind_label = if b.is_mut { "mutable" } else { "immutable" };
                    self.diagnostics.push(diagnostic::borrow_conflict(
                        self.file_id,
                        acc.span,
                        format!(
                            "Cannot access `{}` while {} borrow `{}` is still active",
                            root_name, kind_label, borrow_name
                        ),
                    ));
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Standalone AST Traversal Helpers
// ---------------------------------------------------------------------------

/// Strips surrounding parentheses from `expr`.
fn unwrap_parens(mut expr: &Expr) -> &Expr {
    while let ExprKind::Parenthesized(inner) = &expr.kind {
        expr = inner;
    }
    expr
}

/// Walks all statements in `block`, optionally recursing into nested arrows/object methods.
fn walk_exprs_in_block(block: &Block, descend_callables: bool, f: &mut dyn FnMut(&Expr)) {
    for stmt in &block.statements {
        walk_exprs_in_stmt_inner(stmt, descend_callables, f);
    }
}

/// Walks all expressions in `stmt`, recursing into nested callables.
fn walk_exprs_in_stmt(stmt: &Stmt, f: &mut dyn FnMut(&Expr)) {
    walk_exprs_in_stmt_inner(stmt, true, f);
}

/// Records anonymous-struct variable origins for a single variable declarator.
fn record_anon_var_origin_vd(
    vd: &VariableDecl,
    module: &ModuleSema,
    origins: &mut HashMap<SymbolId, NodeId>,
) {
    if let (BindingTarget::Ident(id), Some(init)) = (&vd.target, &vd.init) {
        let Some(sym) = module.span_symbol(id.span) else {
            return;
        };
        let inner = unwrap_parens(init);
        match &inner.kind {
            ExprKind::Object(_) => {
                origins.insert(sym, inner.id);
            }
            ExprKind::Ident(_) => {
                if let Some(Resolution::Symbol(src_sym)) = module.resolution(inner.id) {
                    if let Some(&orig) = origins.get(&src_sym) {
                        origins.insert(sym, orig);
                    }
                }
            }
            _ => {}
        }
    }
}

/// Records anonymous-struct variable origins inside `decl`.
fn record_anon_var_origins_in_decl(
    decl: &Decl,
    module: &ModuleSema,
    origins: &mut HashMap<SymbolId, NodeId>,
) {
    match &decl.kind {
        DeclKind::Variable(vs) => {
            for vd in &vs.declarations {
                record_anon_var_origin_vd(vd, module, origins);
            }
        }
        DeclKind::Function(f) => {
            if let Some(body) = &f.body {
                for s in &body.statements {
                    record_anon_var_origins_in_stmt(s, module, origins);
                }
            }
        }
        DeclKind::SingleExtern(se) => {
            if let Some(body) = &se.body {
                for s in &body.statements {
                    record_anon_var_origins_in_stmt(s, module, origins);
                }
            }
        }
        DeclKind::Struct(st) => {
            for m in &st.members {
                let body = match m {
                    StructMember::Constructor(c) => &c.body,
                    StructMember::Method(mt) => &mt.body,
                    StructMember::Field(_) => continue,
                };
                for s in &body.statements {
                    record_anon_var_origins_in_stmt(s, module, origins);
                }
            }
        }
        DeclKind::Class(cls) => {
            for m in &cls.members {
                let body = match m {
                    ClassMember::Constructor(c) => &c.body,
                    ClassMember::Method(mt) => &mt.body,
                    ClassMember::GetterSetter(gs) => &gs.body,
                    ClassMember::Field(_) => continue,
                };
                for s in &body.statements {
                    record_anon_var_origins_in_stmt(s, module, origins);
                }
            }
        }
        _ => {}
    }
}

/// Records anonymous-struct variable origins inside `stmt`.
fn record_anon_var_origins_in_stmt(
    stmt: &Stmt,
    module: &ModuleSema,
    origins: &mut HashMap<SymbolId, NodeId>,
) {
    match &stmt.kind {
        StmtKind::Variable(vs) => {
            for vd in &vs.declarations {
                record_anon_var_origin_vd(vd, module, origins);
            }
        }
        StmtKind::Block(b) => {
            for s in &b.statements {
                record_anon_var_origins_in_stmt(s, module, origins);
            }
        }
        StmtKind::Unsafe(u) => {
            for s in &u.block.statements {
                record_anon_var_origins_in_stmt(s, module, origins);
            }
        }
        StmtKind::If(i) => {
            record_anon_var_origins_in_stmt(&i.then_branch, module, origins);
            if let Some(eb) = &i.else_branch {
                record_anon_var_origins_in_stmt(eb, module, origins);
            }
        }
        StmtKind::While(w) => record_anon_var_origins_in_stmt(&w.body, module, origins),
        StmtKind::DoWhile(dw) => record_anon_var_origins_in_stmt(&dw.body, module, origins),
        StmtKind::For(fs) => match fs.as_ref() {
            ForStmt::Standard { body, .. } | ForStmt::Iteration { body, .. } => {
                record_anon_var_origins_in_stmt(body, module, origins);
            }
        },
        StmtKind::Labeled(ls) => record_anon_var_origins_in_stmt(&ls.statement, module, origins),
        StmtKind::Defer(d) => record_anon_var_origins_in_stmt(&d.statement, module, origins),
        StmtKind::Switch(sw) => {
            for case in &sw.cases {
                let body = match case {
                    SwitchCase::Case { body, .. } | SwitchCase::Default { body, .. } => body,
                };
                for s in body {
                    record_anon_var_origins_in_stmt(s, module, origins);
                }
            }
        }
        StmtKind::Decl(d) => record_anon_var_origins_in_decl(d, module, origins),
        _ => {}
    }
}

/// Invokes `f` on every direct child expression of `expr`.
fn for_each_immediate_child_expr<'ast>(expr: &'ast Expr, f: &mut dyn FnMut(&'ast Expr)) {
    match &expr.kind {
        ExprKind::Parenthesized(inner)
        | ExprKind::UnaryPrefix { target: inner, .. }
        | ExprKind::UnaryPostfix { target: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TypeTest { expr: inner, .. } => f(inner),
        ExprKind::Sequence(es) => {
            for e in es {
                f(e);
            }
        }
        ExprKind::Array(els) => {
            for el in els {
                f(&el.expr);
            }
        }
        ExprKind::Object(members) => {
            for m in members {
                match m {
                    ObjectMember::Property { value, .. } => f(value),
                    ObjectMember::Spread { expr, .. } => f(expr),
                    ObjectMember::Method(_) | ObjectMember::Shorthand { .. } => {}
                }
            }
        }
        ExprKind::StructInstantiation(si) => {
            for field in &si.fields {
                match field {
                    StructFieldInit::Field { value: Some(v), .. } => f(v),
                    StructFieldInit::Spread { expr, .. } => f(expr),
                    StructFieldInit::Field { value: None, .. } => {}
                }
            }
        }
        ExprKind::Switch { target, arms } => {
            f(target);
            for arm in arms {
                match arm {
                    SwitchExprArm::Case { guard, body, .. } => {
                        if let Some(g) = guard {
                            f(g);
                        }
                        f(body);
                    }
                    SwitchExprArm::Default { body, .. } => f(body),
                }
            }
        }
        ExprKind::TemplateString(parts) => {
            for p in parts {
                if let TemplateStringPart::Expr(e) = p {
                    f(e);
                }
            }
        }
        ExprKind::Index { target, index, .. } => {
            f(target);
            f(index);
        }
        ExprKind::Member { target, .. } => f(target),
        ExprKind::Call { callee, args, .. } => {
            f(callee);
            for a in args {
                f(&a.expr);
            }
        }
        ExprKind::New { callee, args, .. } => {
            f(callee);
            if let Some(list) = args {
                for a in list {
                    f(&a.expr);
                }
            }
        }
        ExprKind::Binary { left, right, .. } => {
            f(left);
            f(right);
        }
        ExprKind::Assign { target, value, .. } => {
            f(target);
            f(value);
        }
        ExprKind::Ternary {
            condition,
            then_expr,
            else_expr,
        } => {
            f(condition);
            f(then_expr);
            f(else_expr);
        }
        ExprKind::Literal(_)
        | ExprKind::Ident(_)
        | ExprKind::This
        | ExprKind::Super
        | ExprKind::ArrowFunction(_)
        | ExprKind::Unsafe(_)
        | ExprKind::Sizeof(_)
        | ExprKind::PredefinedTypeMember { .. }
        | ExprKind::Error => {}
    }
}

/// Visits `expr` either descending into nested callables or keeping traversal shallow.
#[inline]
fn walk_expr_mode(expr: &Expr, descend_callables: bool, f: &mut dyn FnMut(&Expr)) {
    if descend_callables {
        walk_expr_all(expr, f);
    } else {
        walk_expr_shallow_callables(expr, f);
    }
}

/// Walks all expressions in `stmt`, optionally descending into nested arrow/object method bodies.
fn walk_exprs_in_stmt_inner(stmt: &Stmt, descend_callables: bool, f: &mut dyn FnMut(&Expr)) {
    match &stmt.kind {
        StmtKind::Block(b) => walk_exprs_in_block(b, descend_callables, f),
        StmtKind::Unsafe(u) => walk_exprs_in_block(&u.block, descend_callables, f),
        StmtKind::Variable(vs) => {
            for vd in &vs.declarations {
                if let Some(init) = &vd.init {
                    walk_expr_mode(init, descend_callables, f);
                }
            }
        }
        StmtKind::Using(us) => walk_expr_mode(&us.init, descend_callables, f),
        StmtKind::If(i) => {
            walk_expr_mode(&i.condition, descend_callables, f);
            walk_exprs_in_stmt_inner(&i.then_branch, descend_callables, f);
            if let Some(eb) = &i.else_branch {
                walk_exprs_in_stmt_inner(eb, descend_callables, f);
            }
        }
        StmtKind::While(w) => {
            walk_expr_mode(&w.condition, descend_callables, f);
            walk_exprs_in_stmt_inner(&w.body, descend_callables, f);
        }
        StmtKind::DoWhile(dw) => {
            walk_exprs_in_stmt_inner(&dw.body, descend_callables, f);
            walk_expr_mode(&dw.condition, descend_callables, f);
        }
        StmtKind::For(fs) => match fs.as_ref() {
            ForStmt::Standard {
                init,
                test,
                update,
                body,
            } => {
                if let Some(fi) = init {
                    match fi {
                        ForInit::Let(decls) | ForInit::Const(decls) => {
                            for vd in decls {
                                if let Some(ie) = &vd.init {
                                    walk_expr_mode(ie, descend_callables, f);
                                }
                            }
                        }
                        ForInit::Expr(es) => {
                            for e in es {
                                walk_expr_mode(e, descend_callables, f);
                            }
                        }
                    }
                }
                if let Some(t) = test {
                    walk_expr_mode(t, descend_callables, f);
                }
                if let Some(upd) = update {
                    for e in upd {
                        walk_expr_mode(e, descend_callables, f);
                    }
                }
                walk_exprs_in_stmt_inner(body, descend_callables, f);
            }
            ForStmt::Iteration { iterable, body, .. } => {
                walk_expr_mode(iterable, descend_callables, f);
                walk_exprs_in_stmt_inner(body, descend_callables, f);
            }
        },
        StmtKind::Labeled(ls) => walk_exprs_in_stmt_inner(&ls.statement, descend_callables, f),
        StmtKind::Return(r) => {
            if let Some(v) = &r.value {
                walk_expr_mode(v, descend_callables, f);
            }
        }
        StmtKind::Defer(d) => walk_exprs_in_stmt_inner(&d.statement, descend_callables, f),
        StmtKind::Expr(e) => walk_expr_mode(e, descend_callables, f),
        StmtKind::Switch(sw) => {
            walk_expr_mode(&sw.target, descend_callables, f);
            for case in &sw.cases {
                match case {
                    SwitchCase::Case { guard, body, .. } => {
                        if let Some(g) = guard {
                            walk_expr_mode(g, descend_callables, f);
                        }
                        for s in body {
                            walk_exprs_in_stmt_inner(s, descend_callables, f);
                        }
                    }
                    SwitchCase::Default { body, .. } => {
                        for s in body {
                            walk_exprs_in_stmt_inner(s, descend_callables, f);
                        }
                    }
                }
            }
        }
        StmtKind::Decl(d) => {
            if let DeclKind::Variable(vs) = &d.kind {
                for vd in &vs.declarations {
                    if let Some(init) = &vd.init {
                        walk_expr_mode(init, descend_callables, f);
                    }
                }
            } else if let DeclKind::Using(us) = &d.kind {
                walk_expr_mode(&us.init, descend_callables, f);
            }
        }
        StmtKind::Break(_)
        | StmtKind::Continue(_)
        | StmtKind::Debugger
        | StmtKind::Empty
        | StmtKind::Error => {}
    }
}

/// Visits `expr` and all nested subexpressions including arrow and object method bodies.
fn walk_expr_all(expr: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(expr);
    walk_expr_children(expr, true, f);
}

/// Visits `expr` and subexpressions without descending into nested arrow/object method bodies.
fn walk_expr_shallow_callables(expr: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(expr);
    walk_expr_children(expr, false, f);
}

/// Recursively visits child expressions of `expr`, optionally entering nested callable bodies.
fn walk_expr_children(expr: &Expr, descend_callables: bool, f: &mut dyn FnMut(&Expr)) {
    match &expr.kind {
        ExprKind::Parenthesized(inner)
        | ExprKind::UnaryPrefix { target: inner, .. }
        | ExprKind::UnaryPostfix { target: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TypeTest { expr: inner, .. } => walk_expr_mode(inner, descend_callables, f),
        ExprKind::Sequence(es) => {
            for e in es {
                walk_expr_mode(e, descend_callables, f);
            }
        }
        ExprKind::Array(els) => {
            for el in els {
                walk_expr_mode(&el.expr, descend_callables, f);
            }
        }
        ExprKind::Object(members) => {
            for m in members {
                match m {
                    ObjectMember::Property { value, .. } => {
                        walk_expr_mode(value, descend_callables, f);
                    }
                    ObjectMember::Spread { expr, .. } => {
                        walk_expr_mode(expr, descend_callables, f);
                    }
                    ObjectMember::Method(om) if descend_callables => {
                        walk_exprs_in_block(&om.body, true, f);
                    }
                    ObjectMember::Method(_) | ObjectMember::Shorthand { .. } => {}
                }
            }
        }
        ExprKind::StructInstantiation(si) => {
            for field in &si.fields {
                match field {
                    StructFieldInit::Field { value: Some(v), .. } => {
                        walk_expr_mode(v, descend_callables, f);
                    }
                    StructFieldInit::Spread { expr, .. } => {
                        walk_expr_mode(expr, descend_callables, f);
                    }
                    StructFieldInit::Field { value: None, .. } => {}
                }
            }
        }
        ExprKind::ArrowFunction(arrow) if descend_callables => match &arrow.body {
            ArrowBody::Expr(e) => walk_expr_all(e, f),
            ArrowBody::Block(b) => walk_exprs_in_block(b, true, f),
        },
        ExprKind::Switch { target, arms } => {
            walk_expr_mode(target, descend_callables, f);
            for arm in arms {
                match arm {
                    SwitchExprArm::Case { guard, body, .. } => {
                        if let Some(g) = guard {
                            walk_expr_mode(g, descend_callables, f);
                        }
                        walk_expr_mode(body, descend_callables, f);
                    }
                    SwitchExprArm::Default { body, .. } => {
                        walk_expr_mode(body, descend_callables, f);
                    }
                }
            }
        }
        ExprKind::Unsafe(b) => walk_exprs_in_block(b, descend_callables, f),
        ExprKind::TemplateString(parts) => {
            for p in parts {
                if let TemplateStringPart::Expr(e) = p {
                    walk_expr_mode(e, descend_callables, f);
                }
            }
        }
        ExprKind::Index { target, index, .. } => {
            walk_expr_mode(target, descend_callables, f);
            walk_expr_mode(index, descend_callables, f);
        }
        ExprKind::Member { target, .. } => walk_expr_mode(target, descend_callables, f),
        ExprKind::Call { callee, args, .. } => {
            walk_expr_mode(callee, descend_callables, f);
            for a in args {
                walk_expr_mode(&a.expr, descend_callables, f);
            }
        }
        ExprKind::New { callee, args, .. } => {
            walk_expr_mode(callee, descend_callables, f);
            if let Some(list) = args {
                for a in list {
                    walk_expr_mode(&a.expr, descend_callables, f);
                }
            }
        }
        ExprKind::Binary { left, right, .. } => {
            walk_expr_mode(left, descend_callables, f);
            walk_expr_mode(right, descend_callables, f);
        }
        ExprKind::Assign { target, value, .. } => {
            walk_expr_mode(target, descend_callables, f);
            walk_expr_mode(value, descend_callables, f);
        }
        ExprKind::Ternary {
            condition,
            then_expr,
            else_expr,
        } => {
            walk_expr_mode(condition, descend_callables, f);
            walk_expr_mode(then_expr, descend_callables, f);
            walk_expr_mode(else_expr, descend_callables, f);
        }
        ExprKind::ArrowFunction(_)
        | ExprKind::Literal(_)
        | ExprKind::Ident(_)
        | ExprKind::This
        | ExprKind::Super
        | ExprKind::Sizeof(_)
        | ExprKind::PredefinedTypeMember { .. }
        | ExprKind::Error => {}
    }
}
