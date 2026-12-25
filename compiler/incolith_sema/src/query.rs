// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Read-only LSP and MCP query API over a parsed [`Program`] and [`SemanticModel`].
//!
//! Queries reuse AST spans directly to avoid bloating [`ModuleSema`] side-tables while
//! exposing hover details, cross-module go-to-definition, structured symbol inspection,
//! and lexical/member code completions.

use std::collections::HashSet;

use incolith_ast::{
    Argument, ArrayElement, ArrowBody, BindingTarget, Block, ClassMember, Decl, DeclKind,
    ExportKind, Expr, ExprKind, ForInit, ForStmt, ImportClause, InterfaceMember, NodeId,
    ObjectMatchProp, ObjectMember, ObjectPatternProp, ParameterList, Pattern, PatternKind, Program,
    PropertyName, ReturnType, SizeofTarget, SourceElement, Stmt, StmtKind, StructFieldInit,
    StructFieldPattern, StructMember, SwitchCase, SwitchExprArm, TemplateStringPart, Type,
    TypeKind, TypeReference,
};
use incolith_diag::FileId;

use crate::model::{ExternMeta, ModuleSema, Resolution, SemanticModel, StructRepr};
use crate::subtype;
use crate::symbol::{BindingKind, ModuleId, Symbol, SymbolId, SymbolKind, Visibility};
use crate::types::{PrimitiveTy, Ty, TyId};

/// Simplified symbol classification tag exposed to LSP and MCP consumers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SymbolKindTag {
    Variable,
    Function,
    Struct,
    Class,
    Interface,
    Enum,
    EnumVariant,
    TypeAlias,
    Field,
    Method,
    Constructor,
    Accessor,
    AccessorFunc,
    TypeParam,
    ExternVar,
    ModuleNamespace,
}

impl SymbolKindTag {
    /// Maps a [`SymbolKind`] descriptor into its compact [`SymbolKindTag`].
    #[inline]
    pub const fn from_kind(kind: &SymbolKind) -> Self {
        match kind {
            SymbolKind::Variable { .. } => Self::Variable,
            SymbolKind::Function { .. } => Self::Function,
            SymbolKind::Struct { .. } => Self::Struct,
            SymbolKind::Class { .. } => Self::Class,
            SymbolKind::Interface { .. } => Self::Interface,
            SymbolKind::Enum { .. } => Self::Enum,
            SymbolKind::EnumVariant { .. } => Self::EnumVariant,
            SymbolKind::TypeAlias { .. } => Self::TypeAlias,
            SymbolKind::Field { .. } => Self::Field,
            SymbolKind::Method { .. } => Self::Method,
            SymbolKind::Constructor { .. } => Self::Constructor,
            SymbolKind::Accessor { .. } => Self::Accessor,
            SymbolKind::AccessorFunc { .. } => Self::AccessorFunc,
            SymbolKind::TypeParam { .. } => Self::TypeParam,
            SymbolKind::ExternVar { .. } => Self::ExternVar,
            SymbolKind::ModuleNamespace { .. } => Self::ModuleNamespace,
        }
    }
}

/// Hover payload returned for a source byte offset.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HoverInfo {
    pub span: incolith_ast::Span,
    pub ty: Option<TyId>,
    pub ty_display: String,
    pub symbol: Option<SymbolId>,
    pub symbol_name: Option<String>,
    pub symbol_kind: Option<SymbolKindTag>,
    pub signature: String,
    pub is_mutating_method: bool,
}

/// Resolved target location for go-to-definition queries.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefinitionTarget {
    pub symbol: SymbolId,
    pub module_id: ModuleId,
    pub file_id: FileId,
    pub span: incolith_ast::Span,
    pub is_builtin: bool,
    pub name: String,
}

/// Summary entry describing a member inside a [`SymbolInspection`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemberSummary {
    pub name: String,
    pub symbol: SymbolId,
    pub kind: SymbolKindTag,
    pub visibility: Visibility,
    pub signature: String,
    pub is_static: bool,
    pub is_readonly: bool,
    pub is_mutating: bool,
}

/// Summary entry describing an enum variant inside a [`SymbolInspection`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VariantSummary {
    pub name: String,
    pub symbol: SymbolId,
    pub payload_types: Vec<(Option<String>, String)>,
    pub discriminant: Option<i128>,
}

/// Structured symbol metadata tailored for MCP `incolith_inspect_symbol` and IDE outlines.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymbolInspection {
    pub symbol: SymbolId,
    pub name: String,
    pub kind: SymbolKindTag,
    pub module_id: ModuleId,
    pub file_id: FileId,
    pub span: incolith_ast::Span,
    pub visibility: Visibility,
    pub is_exported: bool,
    pub is_builtin: bool,
    pub ty: Option<TyId>,
    pub signature: String,
    pub base_class: Option<String>,
    pub implements: Vec<String>,
    pub type_params: Vec<String>,
    pub members: Vec<MemberSummary>,
    pub variants: Vec<VariantSummary>,
    pub struct_repr: Option<StructRepr>,
    pub extern_meta: Option<ExternMeta>,
}

/// Classification of a completion item for editor display icons and ranking.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CompletionItemKind {
    Variable,
    Function,
    Type,
    Field,
    Method,
    Property,
    EnumVariant,
    Module,
    TypeParam,
}

/// A single code completion candidate returned by [`completions_at`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompletionItem {
    pub label: String,
    pub kind: CompletionItemKind,
    pub detail: String,
    pub symbol: Option<SymbolId>,
    pub is_mutating: bool,
}

/// Candidate AST target captured while locating the narrowest node covering a cursor offset.
#[derive(Debug, Clone, Copy)]
enum HitTarget {
    Node {
        span: incolith_ast::Span,
        id: NodeId,
    },
    SpanSymbol {
        span: incolith_ast::Span,
        symbol: SymbolId,
    },
}

impl HitTarget {
    /// Returns the source span associated with this hit candidate.
    #[inline]
    fn span(self) -> incolith_ast::Span {
        match self {
            Self::Node { span, .. } | Self::SpanSymbol { span, .. } => span,
        }
    }
}

/// Tracks the best strict (`start <= offset < end`) and boundary (`offset == end`) cursor hits.
struct CursorFinder<'a> {
    offset: usize,
    module: &'a ModuleSema,
    best_strict: Option<(usize, HitTarget)>,
    best_boundary: Option<(usize, HitTarget)>,
}

impl<'a> CursorFinder<'a> {
    /// Creates a new [`CursorFinder`] searching for `offset` within `module`.
    fn new(offset: usize, module: &'a ModuleSema) -> Self {
        Self {
            offset,
            module,
            best_strict: None,
            best_boundary: None,
        }
    }

    /// Returns `true` if `span` can contain the target offset (strict or trailing boundary).
    #[inline]
    fn contains(&self, span: incolith_ast::Span) -> bool {
        !span.is_dummy() && span.start <= self.offset && self.offset <= span.end
    }

    /// Offers a candidate hit target, preferring strict interior matches and narrower spans.
    fn offer(&mut self, target: HitTarget) {
        let span = target.span();
        if span.is_dummy() {
            return;
        }
        let len = span.len();
        if span.start <= self.offset && self.offset < span.end {
            match self.best_strict {
                None => self.best_strict = Some((len, target)),
                Some((best_len, _)) if len <= best_len => self.best_strict = Some((len, target)),
                _ => {}
            }
        } else if self.offset == span.end && span.start <= self.offset {
            match self.best_boundary {
                None => self.best_boundary = Some((len, target)),
                Some((best_len, _)) if len <= best_len => {
                    self.best_boundary = Some((len, target));
                }
                _ => {}
            }
        }
    }

    /// Offers a sub-node span if `module.span_symbol(span)` is recorded.
    fn offer_span_symbol(&mut self, span: incolith_ast::Span) {
        if self.contains(span) {
            if let Some(sym) = self.module.span_symbol(span) {
                self.offer(HitTarget::SpanSymbol { span, symbol: sym });
            }
        }
    }

    /// Returns the winning hit target (strict interior hit takes priority over trailing boundary).
    fn finish(self) -> Option<HitTarget> {
        self.best_strict
            .or(self.best_boundary)
            .map(|(_, target)| target)
    }

    /// Visits every element in `program` that covers `self.offset`.
    fn visit_program(&mut self, program: &Program) {
        for elem in &program.elements {
            if !self.contains(elem.span()) {
                continue;
            }
            match elem {
                SourceElement::Import(imp) => {
                    if let Some(clause) = &imp.clause {
                        match clause {
                            ImportClause::Named(specs) => {
                                for spec in specs {
                                    self.offer_span_symbol(
                                        spec.alias
                                            .as_ref()
                                            .map(|a| a.span)
                                            .unwrap_or(spec.name.span),
                                    );
                                    self.offer_span_symbol(spec.name.span);
                                }
                            }
                            ImportClause::Namespace(id) => self.offer_span_symbol(id.span),
                            ImportClause::Default {
                                default_name,
                                named,
                            } => {
                                self.offer_span_symbol(default_name.span);
                                for spec in named {
                                    self.offer_span_symbol(
                                        spec.alias
                                            .as_ref()
                                            .map(|a| a.span)
                                            .unwrap_or(spec.name.span),
                                    );
                                    self.offer_span_symbol(spec.name.span);
                                }
                            }
                        }
                    }
                }
                SourceElement::Export(exp) => match &exp.kind {
                    ExportKind::Decl(decl) => self.visit_decl(decl),
                    ExportKind::Named { specifiers, .. } => {
                        for spec in specifiers {
                            self.offer_span_symbol(spec.name.span);
                            if let Some(alias) = &spec.alias {
                                self.offer_span_symbol(alias.span);
                            }
                        }
                    }
                    ExportKind::Default(expr) => self.visit_expr(expr),
                },
                SourceElement::Decl(decl) => self.visit_decl(decl),
                SourceElement::Stmt(stmt) => self.visit_stmt(stmt),
            }
        }
    }

    /// Visits a declaration node looking for the narrowest target covering `self.offset`.
    fn visit_decl(&mut self, decl: &Decl) {
        if !self.contains(decl.span) {
            return;
        }
        // Offer declaration-level symbols only for non-container bindings or name spans.
        match &decl.kind {
            DeclKind::Function(f) => {
                self.offer_span_symbol(f.name.span);
                if let Some(tps) = &f.type_parameters {
                    for tp in &tps.params {
                        self.offer_span_symbol(tp.name.span);
                        if let Some(c) = &tp.constraint {
                            self.visit_type(c);
                        }
                        if let Some(d) = &tp.default {
                            self.visit_type(d);
                        }
                    }
                }
                self.visit_param_list(&f.params);
                if let Some(rt) = &f.return_type {
                    self.visit_return_type(rt);
                }
                if let Some(body) = &f.body {
                    self.visit_block(body);
                }
            }
            DeclKind::Struct(st) => {
                self.offer_span_symbol(st.name.span);
                if let Some(tps) = &st.type_parameters {
                    for tp in &tps.params {
                        self.offer_span_symbol(tp.name.span);
                        if let Some(c) = &tp.constraint {
                            self.visit_type(c);
                        }
                        if let Some(d) = &tp.default {
                            self.visit_type(d);
                        }
                    }
                }
                for imp in &st.implements {
                    self.visit_type_reference(imp);
                }
                for member in &st.members {
                    match member {
                        StructMember::Field(field) => {
                            self.offer_span_symbol(field.name.span);
                            if let Some(ty) = &field.ty {
                                self.visit_type(ty);
                            }
                            if let Some(init) = &field.init {
                                self.visit_expr(init);
                            }
                        }
                        StructMember::Constructor(ctor) => {
                            self.visit_param_list(&ctor.params);
                            self.visit_block(&ctor.body);
                        }
                        StructMember::Method(m) => {
                            self.offer_span_symbol(m.name.span);
                            if let Some(tps) = &m.type_parameters {
                                for tp in &tps.params {
                                    self.offer_span_symbol(tp.name.span);
                                    if let Some(c) = &tp.constraint {
                                        self.visit_type(c);
                                    }
                                    if let Some(d) = &tp.default {
                                        self.visit_type(d);
                                    }
                                }
                            }
                            self.visit_param_list(&m.params);
                            if let Some(rt) = &m.return_type {
                                self.visit_return_type(rt);
                            }
                            self.visit_block(&m.body);
                        }
                    }
                }
            }
            DeclKind::Class(cls) => {
                self.offer_span_symbol(cls.name.span());
                if let Some(tps) = &cls.type_parameters {
                    for tp in &tps.params {
                        self.offer_span_symbol(tp.name.span);
                        if let Some(c) = &tp.constraint {
                            self.visit_type(c);
                        }
                        if let Some(d) = &tp.default {
                            self.visit_type(d);
                        }
                    }
                }
                if let Some(ext) = &cls.extends {
                    self.visit_type_reference(ext);
                }
                for imp in &cls.implements {
                    self.visit_type_reference(imp);
                }
                for member in &cls.members {
                    match member {
                        ClassMember::Field(field) => {
                            self.offer_span_symbol(field.name.span());
                            if let Some(ty) = &field.ty {
                                self.visit_type(ty);
                            }
                            if let Some(init) = &field.init {
                                self.visit_expr(init);
                            }
                        }
                        ClassMember::Constructor(ctor) => {
                            self.visit_param_list(&ctor.params);
                            self.visit_block(&ctor.body);
                        }
                        ClassMember::Method(m) => {
                            self.offer_span_symbol(m.name.span());
                            if let Some(tps) = &m.type_parameters {
                                for tp in &tps.params {
                                    self.offer_span_symbol(tp.name.span);
                                    if let Some(c) = &tp.constraint {
                                        self.visit_type(c);
                                    }
                                    if let Some(d) = &tp.default {
                                        self.visit_type(d);
                                    }
                                }
                            }
                            self.visit_param_list(&m.params);
                            if let Some(rt) = &m.return_type {
                                self.visit_return_type(rt);
                            }
                            self.visit_block(&m.body);
                        }
                        ClassMember::GetterSetter(gs) => {
                            self.offer_span_symbol(gs.name.span());
                            self.visit_param_list(&gs.params);
                            if let Some(rt) = &gs.return_type {
                                self.visit_type(rt);
                            }
                            self.visit_block(&gs.body);
                        }
                    }
                }
            }
            DeclKind::Interface(iface) => {
                self.offer_span_symbol(iface.name.span);
                if let Some(tps) = &iface.type_parameters {
                    for tp in &tps.params {
                        self.offer_span_symbol(tp.name.span);
                        if let Some(c) = &tp.constraint {
                            self.visit_type(c);
                        }
                        if let Some(d) = &tp.default {
                            self.visit_type(d);
                        }
                    }
                }
                for ext in &iface.extends {
                    self.visit_type_reference(ext);
                }
                for member in &iface.members {
                    match member {
                        InterfaceMember::Property(p) => {
                            self.offer_span_symbol(p.name.span);
                            self.visit_type(&p.ty);
                        }
                        InterfaceMember::Method(m) => {
                            self.offer_span_symbol(m.name.span);
                            if let Some(tps) = &m.type_parameters {
                                for tp in &tps.params {
                                    self.offer_span_symbol(tp.name.span);
                                    if let Some(c) = &tp.constraint {
                                        self.visit_type(c);
                                    }
                                    if let Some(d) = &tp.default {
                                        self.visit_type(d);
                                    }
                                }
                            }
                            self.visit_param_list(&m.params);
                            self.visit_return_type(&m.return_type);
                        }
                        InterfaceMember::Index(idx) => {
                            self.visit_type(&idx.value_type);
                        }
                    }
                }
            }
            DeclKind::Enum(en) => {
                self.offer_span_symbol(en.name.span);
                if let Some(tps) = &en.type_parameters {
                    for tp in &tps.params {
                        self.offer_span_symbol(tp.name.span);
                        if let Some(c) = &tp.constraint {
                            self.visit_type(c);
                        }
                        if let Some(d) = &tp.default {
                            self.visit_type(d);
                        }
                    }
                }
                for v in &en.variants {
                    match v {
                        incolith_ast::EnumVariant::Tuple { name, payload, .. } => {
                            self.offer_span_symbol(name.span);
                            for p in payload {
                                self.visit_type(&p.ty);
                            }
                        }
                        incolith_ast::EnumVariant::Value { name, value, .. } => {
                            self.offer_span_symbol(name.span);
                            if let Some(val) = value {
                                self.visit_expr(val);
                            }
                        }
                    }
                }
            }
            DeclKind::TypeAlias(ta) => {
                self.offer_span_symbol(ta.name.span);
                if let Some(tps) = &ta.type_parameters {
                    for tp in &tps.params {
                        self.offer_span_symbol(tp.name.span);
                        if let Some(c) = &tp.constraint {
                            self.visit_type(c);
                        }
                        if let Some(d) = &tp.default {
                            self.visit_type(d);
                        }
                    }
                }
                self.visit_type(&ta.ty);
            }
            DeclKind::Variable(vs) => {
                for vd in &vs.declarations {
                    self.visit_binding_target(&vd.target);
                    if let Some(ty) = &vd.ty {
                        self.visit_type(ty);
                    }
                    if let Some(init) = &vd.init {
                        self.visit_expr(init);
                    }
                }
            }
            DeclKind::Using(us) => {
                self.offer_span_symbol(us.name.span);
                if let Some(ty) = &us.ty {
                    self.visit_type(ty);
                }
                self.visit_expr(&us.init);
            }
            DeclKind::ExternBlock(eb) => {
                for member in &eb.members {
                    match member {
                        incolith_ast::ExternMember::Function(ef) => {
                            self.offer_span_symbol(ef.name.span);
                            for p in &ef.params.params {
                                self.visit_binding_target(&p.target);
                                if let Some(ty) = &p.ty {
                                    self.visit_type(ty);
                                }
                            }
                            if let Some(rest) = &ef.params.rest {
                                self.offer_span_symbol(rest.name.span);
                                if let Some(ty) = &rest.ty {
                                    self.visit_type(ty);
                                }
                            }
                            if let Some(rt) = &ef.return_type {
                                self.visit_type(rt);
                            }
                        }
                        incolith_ast::ExternMember::Variable(ev) => {
                            self.offer_span_symbol(ev.name.span);
                            self.visit_type(&ev.ty);
                        }
                    }
                }
            }
            DeclKind::SingleExtern(se) => {
                self.offer_span_symbol(se.name.span);
                for p in &se.params.params {
                    self.visit_binding_target(&p.target);
                    if let Some(ty) = &p.ty {
                        self.visit_type(ty);
                    }
                }
                if let Some(rest) = &se.params.rest {
                    self.offer_span_symbol(rest.name.span);
                    if let Some(ty) = &rest.ty {
                        self.visit_type(ty);
                    }
                }
                if let Some(rt) = &se.return_type {
                    self.visit_type(rt);
                }
                if let Some(body) = &se.body {
                    self.visit_block(body);
                }
            }
            DeclKind::Error => {}
        }
    }

    /// Visits a parameter list and its types and default expressions.
    fn visit_param_list(&mut self, params: &ParameterList) {
        if !self.contains(params.span) {
            return;
        }
        for p in &params.params {
            self.visit_binding_target(&p.target);
            if let Some(ty) = &p.ty {
                self.visit_type(ty);
            }
            if let Some(def) = &p.default {
                self.visit_expr(def);
            }
        }
        if let Some(rest) = &params.rest {
            self.offer_span_symbol(rest.name.span);
            if let Some(ty) = &rest.ty {
                self.visit_type(ty);
            }
        }
    }

    /// Visits a destructuring binding target and records any bound identifier spans.
    fn visit_binding_target(&mut self, target: &BindingTarget) {
        if !self.contains(target.span()) {
            return;
        }
        match target {
            BindingTarget::Ident(id) => self.offer_span_symbol(id.span),
            BindingTarget::Wildcard(_) => {}
            BindingTarget::Tuple { elements, .. } => {
                for elem in elements {
                    self.visit_pattern(&elem.pattern);
                }
            }
            BindingTarget::Object { props, .. } => {
                for prop in props {
                    match prop {
                        ObjectPatternProp::Property {
                            name,
                            target,
                            default,
                            ..
                        } => {
                            if let Some(sub) = target {
                                self.visit_binding_target(sub);
                            } else {
                                self.offer_span_symbol(name.span);
                            }
                            if let Some(def) = default {
                                self.visit_expr(def);
                            }
                        }
                        ObjectPatternProp::Rest { target, .. } => {
                            self.offer_span_symbol(target.span);
                        }
                    }
                }
            }
        }
    }

    /// Visits a block statement.
    fn visit_block(&mut self, block: &Block) {
        if !self.contains(block.span) {
            return;
        }
        for stmt in &block.statements {
            self.visit_stmt(stmt);
        }
    }

    /// Visits a statement node.
    fn visit_stmt(&mut self, stmt: &Stmt) {
        if !self.contains(stmt.span) {
            return;
        }
        match &stmt.kind {
            StmtKind::Block(b) => self.visit_block(b),
            StmtKind::Variable(vs) => {
                for vd in &vs.declarations {
                    self.visit_binding_target(&vd.target);
                    if let Some(ty) = &vd.ty {
                        self.visit_type(ty);
                    }
                    if let Some(init) = &vd.init {
                        self.visit_expr(init);
                    }
                }
            }
            StmtKind::Using(us) => {
                self.offer_span_symbol(us.name.span);
                if let Some(ty) = &us.ty {
                    self.visit_type(ty);
                }
                self.visit_expr(&us.init);
            }
            StmtKind::If(ifs) => {
                self.visit_expr(&ifs.condition);
                self.visit_stmt(&ifs.then_branch);
                if let Some(el) = &ifs.else_branch {
                    self.visit_stmt(el);
                }
            }
            StmtKind::DoWhile(dw) => {
                self.visit_stmt(&dw.body);
                self.visit_expr(&dw.condition);
            }
            StmtKind::While(w) => {
                self.visit_expr(&w.condition);
                self.visit_stmt(&w.body);
            }
            StmtKind::For(fs) => match fs.as_ref() {
                ForStmt::Standard {
                    init,
                    test,
                    update,
                    body,
                } => {
                    if let Some(init) = init {
                        match init {
                            ForInit::Let(decls) | ForInit::Const(decls) => {
                                for vd in decls {
                                    self.visit_binding_target(&vd.target);
                                    if let Some(ty) = &vd.ty {
                                        self.visit_type(ty);
                                    }
                                    if let Some(e) = &vd.init {
                                        self.visit_expr(e);
                                    }
                                }
                            }
                            ForInit::Expr(exprs) => {
                                for e in exprs {
                                    self.visit_expr(e);
                                }
                            }
                        }
                    }
                    if let Some(t) = test {
                        self.visit_expr(t);
                    }
                    if let Some(upd) = update {
                        for e in upd {
                            self.visit_expr(e);
                        }
                    }
                    self.visit_stmt(body);
                }
                ForStmt::Iteration {
                    target,
                    iterable,
                    body,
                    ..
                } => {
                    self.visit_binding_target(target);
                    self.visit_expr(iterable);
                    self.visit_stmt(body);
                }
            },
            StmtKind::Switch(sw) => {
                self.visit_expr(&sw.target);
                for case in &sw.cases {
                    match case {
                        SwitchCase::Case {
                            pattern,
                            guard,
                            body,
                            ..
                        } => {
                            self.visit_pattern(pattern);
                            if let Some(g) = guard {
                                self.visit_expr(g);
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
            StmtKind::Return(r) => {
                if let Some(val) = &r.value {
                    self.visit_expr(val);
                }
            }
            StmtKind::Defer(d) => self.visit_stmt(&d.statement),
            StmtKind::Unsafe(u) => self.visit_block(&u.block),
            StmtKind::Decl(d) => self.visit_decl(d),
            StmtKind::Labeled(ls) => self.visit_stmt(&ls.statement),
            StmtKind::Expr(e) => self.visit_expr(e),
            StmtKind::Break(_)
            | StmtKind::Continue(_)
            | StmtKind::Debugger
            | StmtKind::Empty
            | StmtKind::Error => {}
        }
    }

    /// Visits an expression node and offers it (or its property span) as a hit candidate.
    fn visit_expr(&mut self, expr: &Expr) {
        if !self.contains(expr.span) {
            return;
        }
        // For member expressions, map cursor positions on the property identifier to the member node itself.
        if let ExprKind::Member {
            target, property, ..
        } = &expr.kind
        {
            if self.contains(property.span()) {
                self.offer(HitTarget::Node {
                    span: property.span(),
                    id: expr.id,
                });
                return;
            }
            if self.contains(target.span) {
                self.visit_expr(target);
                return;
            }
            self.offer(HitTarget::Node {
                span: expr.span,
                id: expr.id,
            });
            return;
        }

        self.offer(HitTarget::Node {
            span: expr.span,
            id: expr.id,
        });

        match &expr.kind {
            ExprKind::Literal(_)
            | ExprKind::Ident(_)
            | ExprKind::This
            | ExprKind::Super
            | ExprKind::PredefinedTypeMember { .. }
            | ExprKind::Error => {}
            ExprKind::Parenthesized(inner) => self.visit_expr(inner),
            ExprKind::Sequence(exprs) => {
                for e in exprs {
                    self.visit_expr(e);
                }
            }
            ExprKind::Array(elems) => {
                for ArrayElement { expr: e, .. } in elems {
                    self.visit_expr(e);
                }
            }
            ExprKind::Object(members) => {
                for m in members {
                    match m {
                        ObjectMember::Property { name, value, .. } => {
                            if let PropertyName::Computed(k) = name {
                                self.visit_expr(k);
                            }
                            self.visit_expr(value);
                        }
                        ObjectMember::Shorthand { name, .. } => {
                            self.offer_span_symbol(name.span);
                        }
                        ObjectMember::Spread { expr: e, .. } => self.visit_expr(e),
                        ObjectMember::Method(om) => {
                            self.visit_param_list(&om.params);
                            if let Some(rt) = &om.return_type {
                                self.visit_return_type(rt);
                            }
                            self.visit_block(&om.body);
                        }
                    }
                }
            }
            ExprKind::StructInstantiation(si) => {
                if self.contains(si.struct_name.span) {
                    self.offer(HitTarget::Node {
                        span: si.struct_name.span,
                        id: expr.id,
                    });
                }
                if let Some(targs) = &si.type_arguments {
                    for ty in &targs.args {
                        self.visit_type(ty);
                    }
                }
                for field in &si.fields {
                    match field {
                        StructFieldInit::Field { value, .. } => {
                            if let Some(v) = value {
                                self.visit_expr(v);
                            }
                        }
                        StructFieldInit::Spread { expr: e, .. } => self.visit_expr(e),
                    }
                }
            }
            ExprKind::ArrowFunction(arrow) => {
                self.visit_param_list(&arrow.params);
                if let Some(rt) = &arrow.return_type {
                    self.visit_return_type(rt);
                }
                match &arrow.body {
                    ArrowBody::Expr(e) => self.visit_expr(e),
                    ArrowBody::Block(b) => self.visit_block(b),
                }
            }
            ExprKind::Switch { target, arms } => {
                self.visit_expr(target);
                for arm in arms {
                    match arm {
                        SwitchExprArm::Case {
                            pattern,
                            guard,
                            body,
                            ..
                        } => {
                            self.visit_pattern(pattern);
                            if let Some(g) = guard {
                                self.visit_expr(g);
                            }
                            self.visit_expr(body);
                        }
                        SwitchExprArm::Default { body, .. } => self.visit_expr(body),
                    }
                }
            }
            ExprKind::Unsafe(b) => self.visit_block(b),
            ExprKind::Sizeof(target) => match target {
                SizeofTarget::Type(ty) => self.visit_type(ty),
                SizeofTarget::Expr(e) => self.visit_expr(e),
            },
            ExprKind::TemplateString(parts) => {
                for part in parts {
                    if let TemplateStringPart::Expr(e) = part {
                        self.visit_expr(e);
                    }
                }
            }
            ExprKind::Index { target, index, .. } => {
                self.visit_expr(target);
                self.visit_expr(index);
            }
            ExprKind::Member { .. } => unreachable!("handled above"),
            ExprKind::Call {
                callee,
                type_arguments,
                args,
            } => {
                self.visit_expr(callee);
                if let Some(targs) = type_arguments {
                    for ty in &targs.args {
                        self.visit_type(ty);
                    }
                }
                for Argument { expr: a, .. } in args {
                    self.visit_expr(a);
                }
            }
            ExprKind::UnaryPostfix { target, .. } | ExprKind::UnaryPrefix { target, .. } => {
                self.visit_expr(target);
            }
            ExprKind::New {
                callee,
                type_arguments,
                args,
            } => {
                self.visit_expr(callee);
                if let Some(targs) = type_arguments {
                    for ty in &targs.args {
                        self.visit_type(ty);
                    }
                }
                if let Some(args) = args {
                    for Argument { expr: a, .. } in args {
                        self.visit_expr(a);
                    }
                }
            }
            ExprKind::Cast { expr: e, ty } | ExprKind::TypeTest { expr: e, ty } => {
                self.visit_expr(e);
                self.visit_type(ty);
            }
            ExprKind::Binary { left, right, .. } => {
                self.visit_expr(left);
                self.visit_expr(right);
            }
            ExprKind::Ternary {
                condition,
                then_expr,
                else_expr,
            } => {
                self.visit_expr(condition);
                self.visit_expr(then_expr);
                self.visit_expr(else_expr);
            }
            ExprKind::Assign { target, value, .. } => {
                self.visit_expr(target);
                self.visit_expr(value);
            }
        }
    }

    /// Visits a pattern node.
    fn visit_pattern(&mut self, pattern: &Pattern) {
        if !self.contains(pattern.span) {
            return;
        }
        self.offer(HitTarget::Node {
            span: pattern.span,
            id: pattern.id,
        });
        match &pattern.kind {
            PatternKind::Wildcard | PatternKind::Literal(_) | PatternKind::Error => {}
            PatternKind::Var { name, .. } => self.offer_span_symbol(name.span),
            PatternKind::Struct { fields, .. } => {
                for f in fields {
                    match f {
                        StructFieldPattern::Field { pattern: sub, .. } => {
                            self.visit_pattern(sub);
                        }
                        StructFieldPattern::Binding { name, .. } => {
                            self.offer_span_symbol(name.span);
                        }
                        StructFieldPattern::Rest(_) => {}
                    }
                }
            }
            PatternKind::Variant { payload, .. } => {
                for sub in payload {
                    self.visit_pattern(sub);
                }
            }
            PatternKind::Tuple(elems) => {
                for elem in elems {
                    self.visit_pattern(&elem.pattern);
                }
            }
            PatternKind::Object(props) => {
                for prop in props {
                    match prop {
                        ObjectMatchProp::Field {
                            pattern: sub,
                            default,
                            ..
                        } => {
                            self.visit_pattern(sub);
                            if let Some(d) = default {
                                self.visit_expr(d);
                            }
                        }
                        ObjectMatchProp::Binding { name, default, .. } => {
                            self.offer_span_symbol(name.span);
                            if let Some(d) = default {
                                self.visit_expr(d);
                            }
                        }
                        ObjectMatchProp::Rest { target, .. } => {
                            if let Some(id) = target {
                                self.offer_span_symbol(id.span);
                            }
                        }
                    }
                }
            }
        }
    }

    /// Visits a return type annotation or type predicate.
    fn visit_return_type(&mut self, rt: &ReturnType) {
        match rt {
            ReturnType::Type(ty) => self.visit_type(ty),
            ReturnType::Predicate(pred) => {
                self.visit_type(&pred.ty);
            }
        }
    }

    /// Visits a type reference's generic type arguments.
    fn visit_type_reference(&mut self, tref: &TypeReference) {
        if !self.contains(tref.span) {
            return;
        }
        if let Some(targs) = &tref.type_arguments {
            for ty in &targs.args {
                self.visit_type(ty);
            }
        }
    }

    /// Visits a type annotation AST node.
    fn visit_type(&mut self, ty: &Type) {
        if !self.contains(ty.span) {
            return;
        }
        self.offer(HitTarget::Node {
            span: ty.span,
            id: ty.id,
        });
        match &ty.kind {
            TypeKind::Predefined(_) | TypeKind::This | TypeKind::Error => {}
            TypeKind::Reference(tref) => self.visit_type_reference(tref),
            TypeKind::Pointer { elem, .. }
            | TypeKind::ReferenceType { elem, .. }
            | TypeKind::DynamicArray(elem)
            | TypeKind::Readonly(elem)
            | TypeKind::Optional(elem)
            | TypeKind::Parenthesized(elem) => self.visit_type(elem),
            TypeKind::FixedArray { elem, size } => {
                self.visit_type(elem);
                if let incolith_ast::ArraySize::Expr(e) = size {
                    self.visit_expr(e);
                }
            }
            TypeKind::Tuple(elems) => {
                for e in elems {
                    self.visit_type(e);
                }
            }
            TypeKind::AnonymousStruct(members) => {
                for m in members {
                    match m {
                        incolith_ast::AnonymousStructMember::Field(f) => self.visit_type(&f.ty),
                        incolith_ast::AnonymousStructMember::Method(m) => {
                            self.visit_return_type(&m.return_type);
                            self.visit_param_list(&m.params);
                        }
                    }
                }
            }
            TypeKind::Function(ft) => {
                for p in &ft.params {
                    self.visit_type(&p.ty);
                }
                self.visit_return_type(&ft.return_type);
            }
        }
    }
}

/// Member-completion context detected when the cursor sits after a dot on a receiver expression.
struct MemberContext<'a> {
    target: &'a Expr,
    enclosing_type: Option<SymbolId>,
}

/// Searches `program` for a member access expression whose dot/property covers `offset`.
fn find_member_context<'a>(
    module: &ModuleSema,
    program: &'a Program,
    offset: usize,
) -> Option<MemberContext<'a>> {
    for elem in &program.elements {
        if elem.span().start > offset || offset > elem.span().end {
            continue;
        }
        match elem {
            SourceElement::Export(exp) => match &exp.kind {
                ExportKind::Decl(d) => {
                    if let Some(ctx) = find_member_in_decl(module, d, offset, None) {
                        return Some(ctx);
                    }
                }
                ExportKind::Default(e) => {
                    if let Some(ctx) = find_member_in_expr(module, e, offset, None) {
                        return Some(ctx);
                    }
                }
                ExportKind::Named { .. } => {}
            },
            SourceElement::Decl(d) => {
                if let Some(ctx) = find_member_in_decl(module, d, offset, None) {
                    return Some(ctx);
                }
            }
            SourceElement::Stmt(s) => {
                if let Some(ctx) = find_member_in_stmt(module, s, offset, None) {
                    return Some(ctx);
                }
            }
            SourceElement::Import(_) => {}
        }
    }
    None
}

/// Recursively searches a declaration for a member-completion site at `offset`.
fn find_member_in_decl<'a>(
    module: &ModuleSema,
    decl: &'a Decl,
    offset: usize,
    enclosing: Option<SymbolId>,
) -> Option<MemberContext<'a>> {
    if decl.span.start > offset || offset > decl.span.end {
        return None;
    }
    let owner_sym = match &decl.kind {
        DeclKind::Class(_) | DeclKind::Struct(_) => match module.resolution(decl.id) {
            Some(Resolution::Symbol(s)) => Some(s),
            _ => enclosing,
        },
        _ => enclosing,
    };
    match &decl.kind {
        DeclKind::Function(f) => f
            .body
            .as_ref()
            .and_then(|b| find_member_in_block(module, b, offset, enclosing)),
        DeclKind::Struct(st) => st.members.iter().find_map(|m| match m {
            StructMember::Field(f) => f
                .init
                .as_ref()
                .and_then(|e| find_member_in_expr(module, e, offset, owner_sym)),
            StructMember::Constructor(c) => {
                find_member_in_block(module, &c.body, offset, owner_sym)
            }
            StructMember::Method(m) => find_member_in_block(module, &m.body, offset, owner_sym),
        }),
        DeclKind::Class(cls) => cls.members.iter().find_map(|m| match m {
            ClassMember::Field(f) => f
                .init
                .as_ref()
                .and_then(|e| find_member_in_expr(module, e, offset, owner_sym)),
            ClassMember::Constructor(c) => find_member_in_block(module, &c.body, offset, owner_sym),
            ClassMember::Method(m) => find_member_in_block(module, &m.body, offset, owner_sym),
            ClassMember::GetterSetter(gs) => {
                find_member_in_block(module, &gs.body, offset, owner_sym)
            }
        }),
        DeclKind::Variable(vs) => vs.declarations.iter().find_map(|vd| {
            vd.init
                .as_ref()
                .and_then(|e| find_member_in_expr(module, e, offset, enclosing))
        }),
        DeclKind::Using(us) => find_member_in_expr(module, &us.init, offset, enclosing),
        DeclKind::SingleExtern(se) => se
            .body
            .as_ref()
            .and_then(|b| find_member_in_block(module, b, offset, enclosing)),
        DeclKind::Interface(_)
        | DeclKind::Enum(_)
        | DeclKind::TypeAlias(_)
        | DeclKind::ExternBlock(_)
        | DeclKind::Error => None,
    }
}

/// Recursively searches a block for a member-completion site at `offset`.
fn find_member_in_block<'a>(
    module: &ModuleSema,
    block: &'a Block,
    offset: usize,
    enclosing: Option<SymbolId>,
) -> Option<MemberContext<'a>> {
    if block.span.start > offset || offset > block.span.end {
        return None;
    }
    block
        .statements
        .iter()
        .find_map(|s| find_member_in_stmt(module, s, offset, enclosing))
}

/// Recursively searches a statement for a member-completion site at `offset`.
fn find_member_in_stmt<'a>(
    module: &ModuleSema,
    stmt: &'a Stmt,
    offset: usize,
    enclosing: Option<SymbolId>,
) -> Option<MemberContext<'a>> {
    if stmt.span.start > offset || offset > stmt.span.end {
        return None;
    }
    match &stmt.kind {
        StmtKind::Block(b) => find_member_in_block(module, b, offset, enclosing),
        StmtKind::Variable(vs) => vs.declarations.iter().find_map(|vd| {
            vd.init
                .as_ref()
                .and_then(|e| find_member_in_expr(module, e, offset, enclosing))
        }),
        StmtKind::Using(us) => find_member_in_expr(module, &us.init, offset, enclosing),
        StmtKind::If(ifs) => find_member_in_expr(module, &ifs.condition, offset, enclosing)
            .or_else(|| find_member_in_stmt(module, &ifs.then_branch, offset, enclosing))
            .or_else(|| {
                ifs.else_branch
                    .as_ref()
                    .and_then(|el| find_member_in_stmt(module, el, offset, enclosing))
            }),
        StmtKind::DoWhile(dw) => find_member_in_stmt(module, &dw.body, offset, enclosing)
            .or_else(|| find_member_in_expr(module, &dw.condition, offset, enclosing)),
        StmtKind::While(w) => find_member_in_expr(module, &w.condition, offset, enclosing)
            .or_else(|| find_member_in_stmt(module, &w.body, offset, enclosing)),
        StmtKind::For(fs) => match fs.as_ref() {
            ForStmt::Standard {
                init,
                test,
                update,
                body,
            } => init
                .as_ref()
                .and_then(|fi| match fi {
                    ForInit::Let(decls) | ForInit::Const(decls) => decls.iter().find_map(|vd| {
                        vd.init
                            .as_ref()
                            .and_then(|e| find_member_in_expr(module, e, offset, enclosing))
                    }),
                    ForInit::Expr(exprs) => exprs
                        .iter()
                        .find_map(|e| find_member_in_expr(module, e, offset, enclosing)),
                })
                .or_else(|| {
                    test.as_ref()
                        .and_then(|e| find_member_in_expr(module, e, offset, enclosing))
                })
                .or_else(|| {
                    update.as_ref().and_then(|es| {
                        es.iter()
                            .find_map(|e| find_member_in_expr(module, e, offset, enclosing))
                    })
                })
                .or_else(|| find_member_in_stmt(module, body, offset, enclosing)),
            ForStmt::Iteration { iterable, body, .. } => {
                find_member_in_expr(module, iterable, offset, enclosing)
                    .or_else(|| find_member_in_stmt(module, body, offset, enclosing))
            }
        },
        StmtKind::Switch(sw) => {
            find_member_in_expr(module, &sw.target, offset, enclosing).or_else(|| {
                sw.cases.iter().find_map(|c| match c {
                    SwitchCase::Case { guard, body, .. } => guard
                        .as_ref()
                        .and_then(|g| find_member_in_expr(module, g, offset, enclosing))
                        .or_else(|| {
                            body.iter()
                                .find_map(|s| find_member_in_stmt(module, s, offset, enclosing))
                        }),
                    SwitchCase::Default { body, .. } => body
                        .iter()
                        .find_map(|s| find_member_in_stmt(module, s, offset, enclosing)),
                })
            })
        }
        StmtKind::Return(r) => r
            .value
            .as_ref()
            .and_then(|e| find_member_in_expr(module, e, offset, enclosing)),
        StmtKind::Defer(d) => find_member_in_stmt(module, &d.statement, offset, enclosing),
        StmtKind::Unsafe(u) => find_member_in_block(module, &u.block, offset, enclosing),
        StmtKind::Decl(d) => find_member_in_decl(module, d, offset, enclosing),
        StmtKind::Labeled(ls) => find_member_in_stmt(module, &ls.statement, offset, enclosing),
        StmtKind::Expr(e) => find_member_in_expr(module, e, offset, enclosing),
        StmtKind::Break(_)
        | StmtKind::Continue(_)
        | StmtKind::Debugger
        | StmtKind::Empty
        | StmtKind::Error => None,
    }
}

/// Recursively searches an expression for a member-completion site at `offset`.
fn find_member_in_expr<'a>(
    module: &ModuleSema,
    expr: &'a Expr,
    offset: usize,
    enclosing: Option<SymbolId>,
) -> Option<MemberContext<'a>> {
    if expr.span.start > offset || offset > expr.span.end {
        return None;
    }
    match &expr.kind {
        ExprKind::Member {
            target, property, ..
        } => {
            if offset >= target.span.end && offset <= expr.span.end {
                let prop_span = property.span();
                if prop_span.is_dummy() || offset >= target.span.end {
                    return Some(MemberContext {
                        target,
                        enclosing_type: enclosing,
                    });
                }
            }
            find_member_in_expr(module, target, offset, enclosing)
        }
        ExprKind::Parenthesized(inner)
        | ExprKind::UnaryPrefix { target: inner, .. }
        | ExprKind::UnaryPostfix { target: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TypeTest { expr: inner, .. } => {
            find_member_in_expr(module, inner, offset, enclosing)
        }
        ExprKind::Sequence(exprs) => exprs
            .iter()
            .find_map(|e| find_member_in_expr(module, e, offset, enclosing)),
        ExprKind::Array(elems) => elems
            .iter()
            .find_map(|el| find_member_in_expr(module, &el.expr, offset, enclosing)),
        ExprKind::Object(members) => members.iter().find_map(|m| match m {
            ObjectMember::Property { value, .. } => {
                find_member_in_expr(module, value, offset, enclosing)
            }
            ObjectMember::Spread { expr: e, .. } => {
                find_member_in_expr(module, e, offset, enclosing)
            }
            ObjectMember::Method(om) => find_member_in_block(module, &om.body, offset, enclosing),
            ObjectMember::Shorthand { .. } => None,
        }),
        ExprKind::StructInstantiation(si) => si.fields.iter().find_map(|f| match f {
            StructFieldInit::Field { value, .. } => value
                .as_ref()
                .and_then(|v| find_member_in_expr(module, v, offset, enclosing)),
            StructFieldInit::Spread { expr: e, .. } => {
                find_member_in_expr(module, e, offset, enclosing)
            }
        }),
        ExprKind::ArrowFunction(arrow) => match &arrow.body {
            ArrowBody::Expr(e) => find_member_in_expr(module, e, offset, enclosing),
            ArrowBody::Block(b) => find_member_in_block(module, b, offset, enclosing),
        },
        ExprKind::Switch { target, arms } => find_member_in_expr(module, target, offset, enclosing)
            .or_else(|| {
                arms.iter().find_map(|arm| match arm {
                    SwitchExprArm::Case { guard, body, .. } => guard
                        .as_ref()
                        .and_then(|g| find_member_in_expr(module, g, offset, enclosing))
                        .or_else(|| find_member_in_expr(module, body, offset, enclosing)),
                    SwitchExprArm::Default { body, .. } => {
                        find_member_in_expr(module, body, offset, enclosing)
                    }
                })
            }),
        ExprKind::Unsafe(b) => find_member_in_block(module, b, offset, enclosing),
        ExprKind::Sizeof(SizeofTarget::Expr(e)) => {
            find_member_in_expr(module, e, offset, enclosing)
        }
        ExprKind::TemplateString(parts) => parts.iter().find_map(|p| match p {
            TemplateStringPart::Expr(e) => find_member_in_expr(module, e, offset, enclosing),
            TemplateStringPart::String(_) => None,
        }),
        ExprKind::Index { target, index, .. } => {
            find_member_in_expr(module, target, offset, enclosing)
                .or_else(|| find_member_in_expr(module, index, offset, enclosing))
        }
        ExprKind::Call { callee, args, .. } => {
            find_member_in_expr(module, callee, offset, enclosing).or_else(|| {
                args.iter()
                    .find_map(|a| find_member_in_expr(module, &a.expr, offset, enclosing))
            })
        }
        ExprKind::New { callee, args, .. } => {
            find_member_in_expr(module, callee, offset, enclosing).or_else(|| {
                args.as_ref().and_then(|list| {
                    list.iter()
                        .find_map(|a| find_member_in_expr(module, &a.expr, offset, enclosing))
                })
            })
        }
        ExprKind::Binary { left, right, .. } => {
            find_member_in_expr(module, left, offset, enclosing)
                .or_else(|| find_member_in_expr(module, right, offset, enclosing))
        }
        ExprKind::Ternary {
            condition,
            then_expr,
            else_expr,
        } => find_member_in_expr(module, condition, offset, enclosing)
            .or_else(|| find_member_in_expr(module, then_expr, offset, enclosing))
            .or_else(|| find_member_in_expr(module, else_expr, offset, enclosing)),
        ExprKind::Assign { target, value, .. } => {
            find_member_in_expr(module, target, offset, enclosing)
                .or_else(|| find_member_in_expr(module, value, offset, enclosing))
        }
        _ => None,
    }
}

/// Resolves a [`HitTarget`] to its underlying [`SymbolId`], if one exists.
fn resolve_hit_symbol(
    model: &SemanticModel,
    module: &ModuleSema,
    hit: HitTarget,
) -> Option<SymbolId> {
    match hit {
        HitTarget::SpanSymbol { symbol, .. } => Some(symbol),
        HitTarget::Node { id, .. } => match module.resolution(id)? {
            Resolution::Symbol(s) | Resolution::EnumVariant(s) | Resolution::Member(s) => Some(s),
            Resolution::Type(ty) => match model.types.get(ty) {
                Ty::Named { symbol, .. } | Ty::TypeParam { symbol, .. } => Some(*symbol),
                _ => None,
            },
            Resolution::AnonField(_)
            | Resolution::AnonMethod(_)
            | Resolution::MapKey
            | Resolution::Primitive(_)
            | Resolution::Error => None,
        },
    }
}

/// Formats a single-line human-readable signature for `sym`.
pub fn format_symbol_signature(model: &SemanticModel, sym_id: SymbolId) -> String {
    let sym = model.symbols.get(sym_id);
    let ty_str = sym
        .ty
        .map(|t| model.types.format_ty(t, &model.symbols))
        .unwrap_or_else(|| "<unknown>".to_string());

    match &sym.kind {
        SymbolKind::Variable { binding, .. } => {
            let kw = match binding {
                BindingKind::Let => "let",
                BindingKind::Const => "const",
                BindingKind::Using => "using",
                BindingKind::Param => "param",
                BindingKind::RestParam => "...param",
            };
            format!("{} {}: {}", kw, sym.name, ty_str)
        }
        SymbolKind::Function {
            is_async,
            is_extern,
            abi,
            type_params,
            ..
        } => {
            let prefix = if *is_extern {
                format!("extern \"{}\" ", abi.as_deref().unwrap_or("C"))
            } else if *is_async {
                "async ".to_string()
            } else {
                String::new()
            };
            let tps = format_type_param_names(model, type_params);
            let params_ret = sym
                .ty
                .map(|t| format_callable_tail(model, t))
                .unwrap_or_else(|| "()".to_string());
            format!("{}function {}{}{}", prefix, sym.name, tps, params_ret)
        }
        SymbolKind::Struct { type_params, .. } => {
            format!(
                "struct {}{}",
                sym.name,
                format_type_param_names(model, type_params)
            )
        }
        SymbolKind::Class { type_params, .. } => {
            format!(
                "class {}{}",
                sym.name,
                format_type_param_names(model, type_params)
            )
        }
        SymbolKind::Interface { type_params, .. } => {
            format!(
                "interface {}{}",
                sym.name,
                format_type_param_names(model, type_params)
            )
        }
        SymbolKind::Enum { type_params, .. } => {
            format!(
                "enum {}{}",
                sym.name,
                format_type_param_names(model, type_params)
            )
        }
        SymbolKind::EnumVariant {
            parent_enum,
            payload_types,
            discriminant,
            ..
        } => {
            let parent_name = &model.symbols.get(*parent_enum).name;
            if !payload_types.is_empty() {
                let parts: Vec<String> = payload_types
                    .iter()
                    .map(|(n, t)| {
                        let ts = model.types.format_ty(*t, &model.symbols);
                        match n {
                            Some(name) => format!("{}: {}", name, ts),
                            None => ts,
                        }
                    })
                    .collect();
                format!("{}.{}({})", parent_name, sym.name, parts.join(", "))
            } else if let Some(val) = discriminant {
                format!("{}.{} = {}", parent_name, sym.name, val)
            } else {
                format!("{}.{}", parent_name, sym.name)
            }
        }
        SymbolKind::TypeAlias {
            type_params,
            target,
        } => {
            let target_str = target
                .map(|t| model.types.format_ty(t, &model.symbols))
                .unwrap_or(ty_str);
            format!(
                "type {}{} = {}",
                sym.name,
                format_type_param_names(model, type_params),
                target_str
            )
        }
        SymbolKind::Field {
            is_static,
            is_readonly,
            is_optional,
            ..
        } => {
            let st = if *is_static { "static " } else { "" };
            let ro = if *is_readonly { "readonly " } else { "" };
            let opt = if *is_optional { "?" } else { "" };
            format!("{}{}field {}{}: {}", st, ro, sym.name, opt, ty_str)
        }
        SymbolKind::Method {
            is_static,
            is_async,
            type_params,
            ..
        } => {
            let st = if *is_static { "static " } else { "" };
            let as_ = if *is_async { "async " } else { "" };
            let tps = format_type_param_names(model, type_params);
            let params_ret = sym
                .ty
                .map(|t| format_callable_tail(model, t))
                .unwrap_or_else(|| "()".to_string());
            format!("{}{}method {}{}{}", st, as_, sym.name, tps, params_ret)
        }
        SymbolKind::Constructor { owner, .. } => {
            let owner_name = &model.symbols.get(*owner).name;
            let params_ret = sym
                .ty
                .map(|t| format_callable_tail(model, t))
                .unwrap_or_else(|| "()".to_string());
            format!("constructor {}{}", owner_name, params_ret)
        }
        SymbolKind::Accessor { is_static, .. } => {
            let st = if *is_static { "static " } else { "" };
            format!("{}accessor {}: {}", st, sym.name, ty_str)
        }
        SymbolKind::AccessorFunc {
            kind, is_static, ..
        } => {
            let st = if *is_static { "static " } else { "" };
            let kw = match kind {
                incolith_ast::AccessorKind::Get => "get",
                incolith_ast::AccessorKind::Set => "set",
            };
            format!("{}{} {}: {}", st, kw, sym.name, ty_str)
        }
        SymbolKind::TypeParam { constraint, .. } => match constraint {
            Some(bound) => format!(
                "{} extends {}",
                sym.name,
                model.types.format_ty(*bound, &model.symbols)
            ),
            None => sym.name.clone(),
        },
        SymbolKind::ExternVar { abi, is_const, .. } => {
            let kw = if *is_const { "const" } else { "let" };
            format!("extern \"{}\" {} {}: {}", abi, kw, sym.name, ty_str)
        }
        SymbolKind::ModuleNamespace { target_module, .. } => {
            let mod_name = model
                .module(*target_module)
                .map(|m| m.name.as_str())
                .unwrap_or("<module>");
            format!("module {} = \"{}\"", sym.name, mod_name)
        }
    }
}

/// Formats generic type parameter names as `<T, U>` or empty string when none exist.
fn format_type_param_names(model: &SemanticModel, type_params: &[SymbolId]) -> String {
    if type_params.is_empty() {
        return String::new();
    }
    let names: Vec<&str> = type_params
        .iter()
        .map(|&id| model.symbols.get(id).name.as_str())
        .collect();
    format!("<{}>", names.join(", "))
}

/// Formats a function [`Ty`] as `(params): ret` for declaration signatures.
fn format_callable_tail(model: &SemanticModel, ty: TyId) -> String {
    match model.types.get(ty) {
        Ty::Function(func) => {
            let mut parts: Vec<String> = func
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    let rest = if p.is_rest { "..." } else { "" };
                    let opt = if p.is_optional { "?" } else { "" };
                    format!(
                        "{}arg{}{}: {}",
                        rest,
                        i,
                        opt,
                        model.types.format_ty(p.ty, &model.symbols)
                    )
                })
                .collect();
            if func.is_variadic {
                parts.push("...".to_string());
            }
            let ret_str = match &func.type_predicate {
                Some(pred) => format!(
                    "arg{} is {}",
                    pred.param_index,
                    model.types.format_ty(pred.target_ty, &model.symbols)
                ),
                None => model.types.format_ty(func.ret, &model.symbols),
            };
            format!("({}): {}", parts.join(", "), ret_str)
        }
        _ => format!(": {}", model.types.format_ty(ty, &model.symbols)),
    }
}

/// Returns hover information for the narrowest semantic target at byte `offset`.
pub fn hover_at(
    model: &SemanticModel,
    module_id: ModuleId,
    program: &Program,
    offset: usize,
) -> Option<HoverInfo> {
    let module = model.module(module_id)?;
    let mut finder = CursorFinder::new(offset, module);
    finder.visit_program(program);
    let hit = finder.finish()?;

    let span = hit.span();
    let sym_id = resolve_hit_symbol(model, module, hit);
    let sym = sym_id.map(|s| model.symbols.get(s));

    // Prefer flow-narrowed node types recorded on expression nodes over declared symbol types.
    let ty = match hit {
        HitTarget::Node { id, .. } => module.node_type(id).or_else(|| sym.and_then(|s| s.ty)),
        HitTarget::SpanSymbol { .. } => sym.and_then(|s| s.ty),
    };

    let ty_display = ty
        .map(|t| model.types.format_ty(t, &model.symbols))
        .unwrap_or_else(|| "<unknown>".to_string());

    let signature = if let Some(sid) = sym_id {
        let base_sig = format_symbol_signature(model, sid);
        if let (Some(node_ty), Some(s)) = (ty, sym) {
            if s.ty.is_some()
                && s.ty != Some(node_ty)
                && matches!(s.kind, SymbolKind::Variable { .. })
            {
                format!("{} (narrowed: {})", base_sig, ty_display)
            } else {
                base_sig
            }
        } else {
            base_sig
        }
    } else {
        ty_display.clone()
    };

    let is_mutating_method = sym_id.is_some_and(|s| model.is_mutating_method(s));

    Some(HoverInfo {
        span,
        ty,
        ty_display,
        symbol: sym_id,
        symbol_name: sym.map(|s| s.name.clone()),
        symbol_kind: sym.map(|s| SymbolKindTag::from_kind(&s.kind)),
        signature,
        is_mutating_method,
    })
}

/// Resolves the defining declaration location for the symbol at byte `offset`.
pub fn goto_definition_at(
    model: &SemanticModel,
    module_id: ModuleId,
    program: &Program,
    offset: usize,
) -> Option<DefinitionTarget> {
    let module = model.module(module_id)?;
    let mut finder = CursorFinder::new(offset, module);
    finder.visit_program(program);
    let hit = finder.finish()?;
    let raw_sym_id = resolve_hit_symbol(model, module, hit)?;
    let sym = model.symbols.get(raw_sym_id);

    // If an accessor slot lacks a span, jump to its getter (or setter) declaration.
    let target_sym_id = match &sym.kind {
        SymbolKind::Accessor { getter, setter, .. } if sym.span.is_dummy() && !sym.is_builtin => {
            getter.or(*setter).unwrap_or(raw_sym_id)
        }
        _ => raw_sym_id,
    };
    let target = model.symbols.get(target_sym_id);

    Some(DefinitionTarget {
        symbol: target_sym_id,
        module_id: target.module_id,
        file_id: target.file_id,
        span: target.span,
        is_builtin: target.is_builtin,
        name: target.name.clone(),
    })
}

/// Builds a structured [`SymbolInspection`] snapshot for `sym_id`.
pub fn inspect_symbol(model: &SemanticModel, sym_id: SymbolId) -> SymbolInspection {
    let sym = model.symbols.get(sym_id);
    let kind = SymbolKindTag::from_kind(&sym.kind);
    let signature = format_symbol_signature(model, sym_id);

    let mut base_class = None;
    let mut implements = Vec::new();
    let mut type_params = Vec::new();
    let mut members = Vec::new();
    let mut variants = Vec::new();

    match &sym.kind {
        SymbolKind::Struct {
            type_params: tps,
            member_scope,
            implements: impls,
            ..
        } => {
            type_params = tps
                .iter()
                .map(|&id| model.symbols.get(id).name.clone())
                .collect();
            implements = impls
                .iter()
                .map(|&t| model.types.format_ty(t, &model.symbols))
                .collect();
            members = collect_member_summaries(model, *member_scope);
        }
        SymbolKind::Class {
            type_params: tps,
            member_scope,
            base_class: base,
            implements: impls,
            ..
        } => {
            type_params = tps
                .iter()
                .map(|&id| model.symbols.get(id).name.clone())
                .collect();
            base_class = base.map(|t| model.types.format_ty(t, &model.symbols));
            implements = impls
                .iter()
                .map(|&t| model.types.format_ty(t, &model.symbols))
                .collect();
            members = collect_member_summaries(model, *member_scope);
        }
        SymbolKind::Interface {
            type_params: tps,
            member_scope,
            extends,
            ..
        } => {
            type_params = tps
                .iter()
                .map(|&id| model.symbols.get(id).name.clone())
                .collect();
            implements = extends
                .iter()
                .map(|&t| model.types.format_ty(t, &model.symbols))
                .collect();
            members = collect_member_summaries(model, *member_scope);
        }
        SymbolKind::Enum {
            type_params: tps,
            member_scope,
            ..
        } => {
            type_params = tps
                .iter()
                .map(|&id| model.symbols.get(id).name.clone())
                .collect();
            let mut sorted_entries: Vec<(&String, &SymbolId)> = model
                .symbols
                .scope(*member_scope)
                .bindings()
                .iter()
                .collect();
            sorted_entries.sort_by(|a, b| a.0.cmp(b.0));
            for (_, &m_id) in sorted_entries {
                let m = model.symbols.get(m_id);
                if let SymbolKind::EnumVariant {
                    payload_types,
                    discriminant,
                    ..
                } = &m.kind
                {
                    let formatted_payload = payload_types
                        .iter()
                        .map(|(name, ty)| {
                            (name.clone(), model.types.format_ty(*ty, &model.symbols))
                        })
                        .collect();
                    variants.push(VariantSummary {
                        name: m.name.clone(),
                        symbol: m_id,
                        payload_types: formatted_payload,
                        discriminant: *discriminant,
                    });
                } else {
                    members.push(build_member_summary(model, m));
                }
            }
        }
        SymbolKind::Function {
            type_params: tps, ..
        }
        | SymbolKind::Method {
            type_params: tps, ..
        }
        | SymbolKind::TypeAlias {
            type_params: tps, ..
        } => {
            type_params = tps
                .iter()
                .map(|&id| model.symbols.get(id).name.clone())
                .collect();
        }
        _ => {}
    }

    SymbolInspection {
        symbol: sym_id,
        name: sym.name.clone(),
        kind,
        module_id: sym.module_id,
        file_id: sym.file_id,
        span: sym.span,
        visibility: sym.visibility,
        is_exported: sym.is_exported,
        is_builtin: sym.is_builtin,
        ty: sym.ty,
        signature,
        base_class,
        implements,
        type_params,
        members,
        variants,
        struct_repr: model.struct_repr(sym_id),
        extern_meta: model.extern_meta(sym_id).cloned(),
    }
}

/// Collects sorted [`MemberSummary`] records from a type's `member_scope`.
fn collect_member_summaries(
    model: &SemanticModel,
    member_scope: crate::symbol::ScopeId,
) -> Vec<MemberSummary> {
    let mut entries: Vec<(&String, &SymbolId)> = model
        .symbols
        .scope(member_scope)
        .bindings()
        .iter()
        .collect();
    entries.sort_by(|a, b| a.0.cmp(b.0));
    entries
        .into_iter()
        .map(|(_, &m_id)| build_member_summary(model, model.symbols.get(m_id)))
        .collect()
}

/// Converts a single member [`Symbol`] into a [`MemberSummary`].
fn build_member_summary(model: &SemanticModel, sym: &Symbol) -> MemberSummary {
    let (is_static, is_readonly) = match &sym.kind {
        SymbolKind::Field {
            is_static,
            is_readonly,
            ..
        } => (*is_static, *is_readonly),
        SymbolKind::Method { is_static, .. }
        | SymbolKind::Accessor { is_static, .. }
        | SymbolKind::AccessorFunc { is_static, .. } => (*is_static, false),
        _ => (false, false),
    };
    MemberSummary {
        name: sym.name.clone(),
        symbol: sym.id,
        kind: SymbolKindTag::from_kind(&sym.kind),
        visibility: sym.visibility,
        signature: format_symbol_signature(model, sym.id),
        is_static,
        is_readonly,
        is_mutating: model.is_mutating_method(sym.id),
    }
}

/// Finds all non-type-parameter symbols whose name matches `name`, sorted by `(module_id, span.start, symbol)`.
pub fn find_symbols_by_name(model: &SemanticModel, name: &str) -> Vec<SymbolInspection> {
    let mut matches: Vec<SymbolId> = (0..model.symbols.symbol_count())
        .map(|i| SymbolId::new(i as u32))
        .filter(|&id| {
            let sym = model.symbols.get(id);
            sym.name == name && !matches!(sym.kind, SymbolKind::TypeParam { .. })
        })
        .collect();
    matches.sort_by_key(|&id| {
        let sym = model.symbols.get(id);
        (sym.module_id, sym.span.start, id)
    });
    matches
        .into_iter()
        .map(|id| inspect_symbol(model, id))
        .collect()
}

/// Returns structured inspections for all named exports of `module_id`, sorted by export name.
pub fn module_exported_symbols(
    model: &SemanticModel,
    module_id: ModuleId,
) -> Vec<SymbolInspection> {
    let Some(module) = model.module(module_id) else {
        return Vec::new();
    };
    let mut entries: Vec<(&String, &SymbolId)> = module.exports().iter().collect();
    entries.sort_by(|a, b| a.0.cmp(b.0));
    entries
        .into_iter()
        .map(|(_, &sym_id)| inspect_symbol(model, sym_id))
        .collect()
}

/// Returns lexical or member code completions valid at byte `offset` in `module_id`.
pub fn completions_at(
    model: &SemanticModel,
    module_id: ModuleId,
    program: &Program,
    offset: usize,
) -> Vec<CompletionItem> {
    let Some(module) = model.module(module_id) else {
        return Vec::new();
    };

    if let Some(member_ctx) = find_member_context(module, program, offset) {
        return member_completions_for_expr(model, module, member_ctx);
    }

    let start_scope = module.innermost_scope_at(offset);
    lexical_completions_from_scope(model, start_scope)
}

/// Produces completion items for a member access receiver expression.
fn member_completions_for_expr(
    model: &SemanticModel,
    module: &ModuleSema,
    ctx: MemberContext<'_>,
) -> Vec<CompletionItem> {
    if let Some(res) = module.resolution(ctx.target.id) {
        match res {
            Resolution::Symbol(sym_id) => {
                let sym = model.symbols.get(sym_id);
                if let SymbolKind::ModuleNamespace { target_module, .. } = sym.kind {
                    return namespace_completions(model, target_module);
                }
                if is_type_name_expr(model, ctx.target, sym_id) {
                    return static_or_enum_completions(model, sym_id, ctx.enclosing_type);
                }
            }
            Resolution::Primitive(prim) if is_primitive_type_expr(ctx.target) => {
                if prim == PrimitiveTy::String {
                    return static_or_enum_completions(
                        model,
                        model.prelude.string_type_sym,
                        ctx.enclosing_type,
                    );
                }
                return Vec::new();
            }
            _ => {}
        }
    }

    if let Some(ty) = module.node_type(ctx.target.id) {
        return member_completions_for_type(model, ty, ctx.enclosing_type);
    }
    Vec::new()
}

/// Returns `true` when an expression directly names a nominal type rather than a value binding.
fn is_type_name_expr(model: &SemanticModel, expr: &Expr, sym_id: SymbolId) -> bool {
    let sym = model.symbols.get(sym_id);
    if !matches!(
        sym.kind,
        SymbolKind::Struct { .. } | SymbolKind::Class { .. } | SymbolKind::Enum { .. }
    ) {
        return false;
    }
    matches!(expr.kind, ExprKind::Ident(_) | ExprKind::Member { .. })
}

/// Returns `true` if `expr` is a predefined primitive type identifier node.
fn is_primitive_type_expr(expr: &Expr) -> bool {
    matches!(expr.kind, ExprKind::PredefinedTypeMember { .. })
}

/// Collects sorted exported completions from a `ModuleNamespace` target module.
fn namespace_completions(model: &SemanticModel, target_module: ModuleId) -> Vec<CompletionItem> {
    let Some(target) = model.module(target_module) else {
        return Vec::new();
    };
    let mut items: Vec<CompletionItem> = target
        .exports()
        .iter()
        .map(|(name, &sym_id)| symbol_to_completion(model, name.clone(), sym_id))
        .collect();
    items.sort_by(|a, b| a.label.cmp(&b.label));
    items
}

/// Collects static members (or enum variants) declared on a nominal type symbol.
fn static_or_enum_completions(
    model: &SemanticModel,
    type_sym: SymbolId,
    enclosing_type: Option<SymbolId>,
) -> Vec<CompletionItem> {
    let member_scope = match &model.symbols.get(type_sym).kind {
        SymbolKind::Struct { member_scope, .. }
        | SymbolKind::Class { member_scope, .. }
        | SymbolKind::Interface { member_scope, .. }
        | SymbolKind::Enum { member_scope, .. } => *member_scope,
        _ => return Vec::new(),
    };

    let mut items = Vec::new();
    for (name, &m_id) in model.symbols.scope(member_scope).bindings() {
        let sym = model.symbols.get(m_id);
        let is_static_or_variant = match &sym.kind {
            SymbolKind::EnumVariant { .. } => true,
            SymbolKind::Field { is_static, .. }
            | SymbolKind::Method { is_static, .. }
            | SymbolKind::Accessor { is_static, .. }
            | SymbolKind::AccessorFunc { is_static, .. } => *is_static,
            _ => false,
        };
        if !is_static_or_variant {
            continue;
        }
        if !subtype::is_member_accessible(
            &model.types,
            &model.symbols,
            &model.prelude,
            sym.visibility,
            type_sym,
            enclosing_type,
            None,
            true,
        ) {
            continue;
        }
        items.push(symbol_to_completion(model, name.clone(), m_id));
    }
    items.sort_by(|a, b| a.label.cmp(&b.label));
    items
}

/// Collects accessible instance member completions for a concrete receiver type `ty`.
pub fn member_completions_for_type(
    model: &SemanticModel,
    ty: TyId,
    enclosing_type: Option<SymbolId>,
) -> Vec<CompletionItem> {
    if ty.is_dummy() || model.types.is_error(ty) {
        return Vec::new();
    }

    let mut seen: HashSet<String> = HashSet::new();
    let mut items: Vec<CompletionItem> = Vec::new();

    match model.types.get(ty).clone() {
        Ty::Named { symbol, .. } => {
            collect_nominal_instance_members(
                model,
                symbol,
                Some(ty),
                enclosing_type,
                &mut seen,
                &mut items,
            );
            // Non-borrow nominal types conceptually inherit `Object` members.
            if !model.prelude.is_second_class_borrow(&model.types, ty)
                && symbol != model.prelude.object
            {
                collect_nominal_instance_members(
                    model,
                    model.prelude.object,
                    Some(ty),
                    enclosing_type,
                    &mut seen,
                    &mut items,
                );
            }
        }
        Ty::AnonymousStruct { fields, methods } => {
            for f in fields {
                if seen.insert(f.name.clone()) {
                    let detail = format!(
                        "{}{}: {}",
                        if f.is_readonly { "readonly " } else { "" },
                        f.name,
                        model.types.format_ty(f.ty, &model.symbols)
                    );
                    items.push(CompletionItem {
                        label: f.name,
                        kind: CompletionItemKind::Field,
                        detail,
                        symbol: None,
                        is_mutating: false,
                    });
                }
            }
            for m in methods {
                if seen.insert(m.name.clone()) {
                    let detail = format!(
                        "{}: {}",
                        m.name,
                        model.types.format_ty(m.sig, &model.symbols)
                    );
                    items.push(CompletionItem {
                        label: m.name,
                        kind: CompletionItemKind::Method,
                        detail,
                        symbol: None,
                        is_mutating: false,
                    });
                }
            }
            collect_nominal_instance_members(
                model,
                model.prelude.object,
                Some(ty),
                enclosing_type,
                &mut seen,
                &mut items,
            );
        }
        Ty::Primitive(PrimitiveTy::String) => {
            collect_nominal_instance_members(
                model,
                model.prelude.string_type_sym,
                Some(ty),
                enclosing_type,
                &mut seen,
                &mut items,
            );
            collect_nominal_instance_members(
                model,
                model.prelude.object,
                Some(ty),
                enclosing_type,
                &mut seen,
                &mut items,
            );
        }
        Ty::Primitive(prim)
            if !matches!(
                prim,
                PrimitiveTy::Rawptr | PrimitiveTy::Void | PrimitiveTy::Never
            ) =>
        {
            collect_nominal_instance_members(
                model,
                model.prelude.object,
                Some(ty),
                enclosing_type,
                &mut seen,
                &mut items,
            );
        }
        Ty::FixedArray { elem, .. } => {
            let elem_str = model.types.format_ty(elem, &model.symbols);
            for (label, kind, detail) in [
                (
                    "length",
                    CompletionItemKind::Field,
                    "readonly length: int".to_string(),
                ),
                (
                    "slice",
                    CompletionItemKind::Method,
                    format!("slice(start: int, end?: int): {}[]", elem_str),
                ),
                (
                    "asSpan",
                    CompletionItemKind::Method,
                    format!("asSpan(): Span<{}>", elem_str),
                ),
                (
                    "asReadonlySpan",
                    CompletionItemKind::Method,
                    format!("asReadonlySpan(): ReadonlySpan<{}>", elem_str),
                ),
            ] {
                if seen.insert(label.to_string()) {
                    items.push(CompletionItem {
                        label: label.to_string(),
                        kind,
                        detail,
                        symbol: None,
                        is_mutating: false,
                    });
                }
            }
        }
        Ty::TypeParam { symbol, .. } => {
            if let SymbolKind::TypeParam {
                constraint: Some(bound),
                ..
            } = model.symbols.get(symbol).kind
            {
                return member_completions_for_type(model, bound, enclosing_type);
            }
        }
        _ => {}
    }

    items.sort_by(|a, b| a.label.cmp(&b.label));
    items
}

/// Walks a nominal type and its base-class / interface chain to gather accessible instance members.
fn collect_nominal_instance_members(
    model: &SemanticModel,
    root_sym: SymbolId,
    recv_ty: Option<TyId>,
    enclosing_type: Option<SymbolId>,
    seen: &mut HashSet<String>,
    out: &mut Vec<CompletionItem>,
) {
    let mut visited: HashSet<SymbolId> = HashSet::new();
    let mut queue: Vec<SymbolId> = vec![root_sym];

    while let Some(owner_sym) = queue.pop() {
        if !visited.insert(owner_sym) {
            continue;
        }
        let member_scope = match &model.symbols.get(owner_sym).kind {
            SymbolKind::Struct { member_scope, .. } => Some(*member_scope),
            SymbolKind::Class {
                member_scope,
                base_class,
                ..
            } => {
                if let Some(base_ty) = base_class {
                    if let Ty::Named {
                        symbol: base_sym, ..
                    } = model.types.get(*base_ty)
                    {
                        queue.push(*base_sym);
                    }
                }
                Some(*member_scope)
            }
            SymbolKind::Interface {
                member_scope,
                extends,
                ..
            } => {
                for ext_ty in extends {
                    if let Ty::Named {
                        symbol: ext_sym, ..
                    } = model.types.get(*ext_ty)
                    {
                        queue.push(*ext_sym);
                    }
                }
                Some(*member_scope)
            }
            SymbolKind::Enum { member_scope, .. } => Some(*member_scope),
            _ => None,
        };

        let Some(scope_id) = member_scope else {
            continue;
        };
        let mut entries: Vec<(&String, &SymbolId)> =
            model.symbols.scope(scope_id).bindings().iter().collect();
        entries.sort_by(|a, b| a.0.cmp(b.0));

        for (name, &m_id) in entries {
            let sym = model.symbols.get(m_id);
            let is_instance = match &sym.kind {
                SymbolKind::Field { is_static, .. }
                | SymbolKind::Method { is_static, .. }
                | SymbolKind::Accessor { is_static, .. }
                | SymbolKind::AccessorFunc { is_static, .. } => !*is_static,
                _ => false,
            };
            if !is_instance {
                continue;
            }
            if !subtype::is_member_accessible(
                &model.types,
                &model.symbols,
                &model.prelude,
                sym.visibility,
                owner_sym,
                enclosing_type,
                recv_ty,
                false,
            ) {
                continue;
            }
            if seen.insert(name.clone()) {
                out.push(symbol_to_completion(model, name.clone(), m_id));
            }
        }
    }
}

/// Walks upward from `start_scope` through parent scopes collecting visible lexical symbols.
fn lexical_completions_from_scope(
    model: &SemanticModel,
    start_scope: crate::symbol::ScopeId,
) -> Vec<CompletionItem> {
    let mut seen: HashSet<String> = HashSet::new();
    let mut items: Vec<CompletionItem> = Vec::new();
    let mut cursor = Some(start_scope);

    while let Some(scope_id) = cursor {
        let scope = model.symbols.scope(scope_id);
        let mut entries: Vec<(&String, &SymbolId)> = scope.bindings().iter().collect();
        entries.sort_by(|a, b| a.0.cmp(b.0));
        for (name, &sym_id) in entries {
            if seen.insert(name.clone()) {
                items.push(symbol_to_completion(model, name.clone(), sym_id));
            }
        }
        cursor = scope.parent;
    }

    items.sort_by(|a, b| a.label.cmp(&b.label));
    items
}

/// Converts a symbol binding into a [`CompletionItem`].
fn symbol_to_completion(model: &SemanticModel, label: String, sym_id: SymbolId) -> CompletionItem {
    let sym = model.symbols.get(sym_id);
    let kind = match &sym.kind {
        SymbolKind::Variable { .. } | SymbolKind::ExternVar { .. } => CompletionItemKind::Variable,
        SymbolKind::Function { .. } => CompletionItemKind::Function,
        SymbolKind::Struct { .. }
        | SymbolKind::Class { .. }
        | SymbolKind::Interface { .. }
        | SymbolKind::Enum { .. }
        | SymbolKind::TypeAlias { .. } => CompletionItemKind::Type,
        SymbolKind::EnumVariant { .. } => CompletionItemKind::EnumVariant,
        SymbolKind::Field { .. } => CompletionItemKind::Field,
        SymbolKind::Method { .. } | SymbolKind::Constructor { .. } => CompletionItemKind::Method,
        SymbolKind::Accessor { .. } | SymbolKind::AccessorFunc { .. } => {
            CompletionItemKind::Property
        }
        SymbolKind::TypeParam { .. } => CompletionItemKind::TypeParam,
        SymbolKind::ModuleNamespace { .. } => CompletionItemKind::Module,
    };
    CompletionItem {
        label,
        kind,
        detail: format_symbol_signature(model, sym_id),
        symbol: Some(sym_id),
        is_mutating: model.is_mutating_method(sym_id),
    }
}
