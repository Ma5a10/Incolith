// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Pass 1: Name collection, scope construction, and duplicate-definition checking.

use std::collections::HashMap;

use incolith_ast::{
    Attribute, AttributeInput, BindingTarget, ClassDecl, ClassElementName, ClassMember,
    ConstructorDecl, Decl, DeclKind, EnumDecl, ExportKind, ExprKind, ExternBlockDecl,
    ExternFunctionDecl, ExternMember, ExternParameterList, ExternVariableDecl, FunctionDecl,
    GetterSetterDecl, Ident, InterfaceDecl, InterfaceMember, LiteralKind, MethodDecl, NodeId,
    Parameter, ParameterList, Pattern, PatternKind, Program, RestParameter, SingleExternDecl,
    SourceElement, Span, StmtKind, StructDecl, StructMember, TypeAliasDecl, TypeParameters,
    UsingStmt, VarModifier, VariableStmt,
};
use incolith_diag::{DiagnosticBag, FileId};

use crate::diagnostic;
use crate::model::{ModuleSema, Resolution, SemanticModel};
use crate::symbol::{
    BindingKind, ModuleId, ScopeId, ScopeKind, Symbol, SymbolId, SymbolKind, SymbolTable,
    Visibility,
};

/// Metadata collected during Pass 1 to drive Pass 2 resolution without mutating the AST.
#[derive(Debug, Default)]
pub(crate) struct CollectedModule {
    /// Maps declaration `NodeId` to its allocated [`SymbolId`].
    pub decl_symbols: HashMap<NodeId, SymbolId>,
    /// Maps a generic declaration or function/method [`SymbolId`] to its type-parameter scope.
    pub type_param_scopes: HashMap<SymbolId, ScopeId>,
    /// Maps member AST `Span`s (fields, methods, constructors, accessors, variants) to symbols.
    pub member_symbols: HashMap<Span, SymbolId>,
    /// Maps constructor parameter `Span`s with `accessibility`/`readonly` to auto-declared field symbols.
    pub param_prop_fields: HashMap<Span, SymbolId>,
    /// Ordered list of nominal type / alias / function / extern symbols declared in this module.
    pub ordered_decls: Vec<SymbolId>,
}

/// Executes Pass 1 over `program`, populating `model` and `diagnostics` for `module_id`.
pub(crate) fn collect_module(
    model: &mut SemanticModel,
    diagnostics: &mut DiagnosticBag,
    module_id: ModuleId,
    file_id: FileId,
    program: &Program,
) -> CollectedModule {
    let mut collected = CollectedModule::default();
    let Some((_, symbols, _, module)) = model.split_mut_with_module(module_id) else {
        return collected;
    };

    let mut collector = Collector {
        symbols,
        module,
        diagnostics,
        module_id,
        file_id,
        root_scope: ScopeId::DUMMY,
        collected: &mut collected,
    };
    collector.root_scope = collector.module.root_scope;

    for element in &program.elements {
        collector.collect_source_element(element);
    }

    collected
}

struct Collector<'a> {
    symbols: &'a mut SymbolTable,
    module: &'a mut ModuleSema,
    diagnostics: &'a mut DiagnosticBag,
    module_id: ModuleId,
    file_id: FileId,
    root_scope: ScopeId,
    collected: &'a mut CollectedModule,
}

impl<'a> Collector<'a> {
    /// Dispatches a top-level source element to collect declarations and global bindings.
    fn collect_source_element(&mut self, element: &SourceElement) {
        match element {
            SourceElement::Import(_) => {
                // Single-file Phase 2 skips `import` statements; Phase 6 (`module.rs`) handles them.
            }
            SourceElement::Export(export_stmt) => match &export_stmt.kind {
                ExportKind::Decl(decl) => self.collect_decl(decl, true),
                ExportKind::Named { .. } | ExportKind::Default(_) => {
                    // Local `export { ... }` is validated in Pass 2 after all names are collected.
                }
            },
            SourceElement::Decl(decl) => self.collect_decl(decl, false),
            SourceElement::Stmt(stmt) => match &stmt.kind {
                StmtKind::Decl(decl) => self.collect_decl(decl, false),
                StmtKind::Variable(var_stmt) => {
                    self.collect_variable_stmt(var_stmt, false, self.root_scope, true);
                }
                StmtKind::Using(using_stmt) => {
                    self.collect_using_stmt(using_stmt, false, self.root_scope, true);
                }
                _ => {}
            },
        }
    }

    /// Returns `Public` for exported declarations and `ModulePrivate` otherwise.
    fn module_visibility(is_exported: bool) -> Visibility {
        if is_exported {
            Visibility::Public
        } else {
            Visibility::ModulePrivate
        }
    }

    /// Dispatches a declaration node to its kind-specific name collection routine.
    fn collect_decl(&mut self, decl: &Decl, is_exported: bool) {
        match &decl.kind {
            DeclKind::Function(func) => self.collect_function(decl.id, func, is_exported),
            DeclKind::Struct(st) => self.collect_struct(decl.id, st, is_exported),
            DeclKind::Class(cls) => self.collect_class(decl.id, cls, is_exported),
            DeclKind::Interface(iface) => self.collect_interface(decl.id, iface, is_exported),
            DeclKind::Enum(en) => self.collect_enum(decl.id, en, is_exported),
            DeclKind::TypeAlias(ta) => self.collect_type_alias(decl.id, ta, is_exported),
            DeclKind::Variable(var_stmt) => {
                self.collect_variable_stmt(var_stmt, is_exported, self.root_scope, true);
            }
            DeclKind::Using(using_stmt) => {
                self.collect_using_stmt(using_stmt, is_exported, self.root_scope, true);
            }
            DeclKind::ExternBlock(eb) => self.collect_extern_block(eb, is_exported),
            DeclKind::SingleExtern(se) => self.collect_single_extern(decl.id, se, is_exported),
            DeclKind::Error => {}
        }
    }

    /// Registers a top-level symbol in the module scope and reports duplicates.
    fn declare_top_level(&mut self, symbol: Symbol, name_span: Span) -> Option<SymbolId> {
        let name = symbol.name.clone();
        match self.symbols.declare(self.root_scope, symbol) {
            Ok(id) => {
                self.module.set_span_symbol(name_span, id);
                self.collected.ordered_decls.push(id);
                Some(id)
            }
            Err(err) => {
                let prev = self.symbols.get(err.existing);
                self.diagnostics.push(diagnostic::duplicate_definition(
                    self.file_id,
                    name_span,
                    &name,
                    prev.file_id,
                    prev.span,
                ));
                None
            }
        }
    }

    /// Registers a type member in `member_scope` and reports duplicate member collisions.
    fn declare_member(
        &mut self,
        member_scope: ScopeId,
        owner_name: &str,
        symbol: Symbol,
        name_span: Span,
    ) -> Option<SymbolId> {
        let member_name = symbol.name.clone();
        match self.symbols.declare(member_scope, symbol) {
            Ok(id) => {
                self.module.set_span_symbol(name_span, id);
                Some(id)
            }
            Err(err) => {
                let prev = self.symbols.get(err.existing);
                self.diagnostics.push(diagnostic::duplicate_member(
                    self.file_id,
                    name_span,
                    owner_name,
                    &member_name,
                    prev.file_id,
                    prev.span,
                ));
                None
            }
        }
    }

    /// Creates a type-parameter scope for `owner` and collects its generic parameter symbols.
    fn collect_type_params(
        &mut self,
        owner: SymbolId,
        parent_scope: ScopeId,
        type_parameters: Option<&TypeParameters>,
    ) -> (ScopeId, Vec<SymbolId>) {
        let tp_scope = self
            .symbols
            .create_scope(ScopeKind::Type(owner), Some(parent_scope));
        self.collected.type_param_scopes.insert(owner, tp_scope);

        let Some(tp_list) = type_parameters else {
            return (tp_scope, Vec::new());
        };

        let mut tp_syms = Vec::with_capacity(tp_list.params.len());
        for (idx, tp) in tp_list.params.iter().enumerate() {
            let sym = Symbol::new(
                tp.name.as_str(),
                SymbolKind::TypeParam {
                    owner,
                    index: idx as u32,
                    constraint: None,
                    default: None,
                },
                self.module_id,
                self.file_id,
                tp.name.span,
                Visibility::ModulePrivate,
            );
            match self.symbols.declare(tp_scope, sym) {
                Ok(tp_id) => {
                    self.module.set_span_symbol(tp.name.span, tp_id);
                    tp_syms.push(tp_id);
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

        (tp_scope, tp_syms)
    }

    /// Collects a top-level function declaration along with its type parameters and parameter bindings.
    fn collect_function(&mut self, node_id: NodeId, func: &FunctionDecl, is_exported: bool) {
        let sym = Symbol::new(
            func.name.as_str(),
            SymbolKind::Function {
                is_async: func.is_async,
                is_extern: false,
                abi: None,
                type_params: Vec::new(),
                params: Vec::new(),
                body_scope: None,
            },
            self.module_id,
            self.file_id,
            func.name.span,
            Self::module_visibility(is_exported),
        )
        .with_exported(is_exported);

        let Some(fn_id) = self.declare_top_level(sym, func.name.span) else {
            return;
        };
        self.collected.decl_symbols.insert(node_id, fn_id);
        self.module
            .set_resolution(node_id, Resolution::Symbol(fn_id));

        let (tp_scope, type_params) =
            self.collect_type_params(fn_id, self.root_scope, func.type_parameters.as_ref());
        let body_scope = self
            .symbols
            .create_scope(ScopeKind::Function(fn_id), Some(tp_scope));
        self.module.record_scope_span(func.span, body_scope);
        if let Some(body) = &func.body {
            self.module.record_scope_span(body.span, body_scope);
        }
        let params = self.collect_parameter_list(body_scope, &func.params, None);

        if let SymbolKind::Function {
            type_params: tp_out,
            params: p_out,
            body_scope: bs_out,
            ..
        } = &mut self.symbols.get_mut(fn_id).kind
        {
            *tp_out = type_params;
            *p_out = params;
            *bs_out = Some(body_scope);
        }
    }

    /// Collects a `struct` declaration and its fields, constructor, and methods.
    fn collect_struct(&mut self, node_id: NodeId, st: &StructDecl, is_exported: bool) {
        let dummy_member_scope = self
            .symbols
            .create_scope(ScopeKind::Type(SymbolId::DUMMY), None);
        let sym = Symbol::new(
            st.name.as_str(),
            SymbolKind::Struct {
                type_params: Vec::new(),
                member_scope: dummy_member_scope,
                fields: Vec::new(),
                implements: Vec::new(),
                constructor: None,
            },
            self.module_id,
            self.file_id,
            st.name.span,
            Self::module_visibility(is_exported),
        )
        .with_exported(is_exported);

        let Some(struct_id) = self.declare_top_level(sym, st.name.span) else {
            return;
        };
        self.collected.decl_symbols.insert(node_id, struct_id);
        self.module
            .set_resolution(node_id, Resolution::Symbol(struct_id));

        let (tp_scope, type_params) =
            self.collect_type_params(struct_id, self.root_scope, st.type_parameters.as_ref());
        self.module.record_scope_span(st.span, tp_scope);
        self.symbols.scope_mut(dummy_member_scope).kind = ScopeKind::Type(struct_id);
        self.symbols.scope_mut(dummy_member_scope).parent = Some(tp_scope);

        if let SymbolKind::Struct {
            type_params: tp_out,
            ..
        } = &mut self.symbols.get_mut(struct_id).kind
        {
            *tp_out = type_params;
        }

        let owner_name = st.name.as_str();
        let mut ordered_fields = Vec::new();
        for member in &st.members {
            match member {
                StructMember::Field(field) => {
                    let vis = Visibility::from_ast_accessibility(field.accessibility, false);
                    let f_sym = Symbol::new(
                        field.name.as_str(),
                        SymbolKind::Field {
                            owner: struct_id,
                            is_static: field.is_static,
                            is_readonly: field.is_readonly,
                            is_optional: false,
                            is_private_ident: false,
                        },
                        self.module_id,
                        self.file_id,
                        field.name.span,
                        vis,
                    );
                    if let Some(f_id) =
                        self.declare_member(dummy_member_scope, owner_name, f_sym, field.name.span)
                    {
                        self.collected.member_symbols.insert(field.span, f_id);
                        if !field.is_static {
                            ordered_fields.push(f_id);
                        }
                    }
                }
                StructMember::Constructor(ctor) => {
                    self.collect_constructor(
                        struct_id,
                        owner_name,
                        tp_scope,
                        dummy_member_scope,
                        ctor,
                        true,
                    );
                    for param in &ctor.params.params {
                        if let Some(&field_id) = self.collected.param_prop_fields.get(&param.span) {
                            ordered_fields.push(field_id);
                        }
                    }
                }
                StructMember::Method(method) => {
                    self.collect_struct_method(
                        struct_id,
                        owner_name,
                        tp_scope,
                        dummy_member_scope,
                        method,
                    );
                }
            }
        }
        if let SymbolKind::Struct { fields, .. } = &mut self.symbols.get_mut(struct_id).kind {
            *fields = ordered_fields;
        }
    }

    /// Collects a `struct` method symbol together with its generic and parameter scopes.
    fn collect_struct_method(
        &mut self,
        owner_id: SymbolId,
        owner_name: &str,
        owner_tp_scope: ScopeId,
        member_scope: ScopeId,
        method: &MethodDecl,
    ) {
        let vis = Visibility::from_ast_accessibility(method.accessibility, false);
        let m_sym = Symbol::new(
            method.name.as_str(),
            SymbolKind::Method {
                owner: owner_id,
                is_static: method.is_static,
                is_async: method.is_async,
                is_private_ident: false,
                type_params: Vec::new(),
                params: Vec::new(),
                body_scope: None,
            },
            self.module_id,
            self.file_id,
            method.name.span,
            vis,
        );
        let Some(m_id) = self.declare_member(member_scope, owner_name, m_sym, method.name.span)
        else {
            return;
        };
        self.collected.member_symbols.insert(method.span, m_id);

        let (m_tp_scope, type_params) =
            self.collect_type_params(m_id, owner_tp_scope, method.type_parameters.as_ref());
        let body_scope = self
            .symbols
            .create_scope(ScopeKind::Function(m_id), Some(m_tp_scope));
        self.module.record_scope_span(method.span, body_scope);
        self.module.record_scope_span(method.body.span, body_scope);
        let params = self.collect_parameter_list(body_scope, &method.params, None);

        if let SymbolKind::Method {
            type_params: tp_out,
            params: p_out,
            body_scope: bs_out,
            ..
        } = &mut self.symbols.get_mut(m_id).kind
        {
            *tp_out = type_params;
            *p_out = params;
            *bs_out = Some(body_scope);
        }
    }

    /// Collects a `class` declaration and its fields, constructor, methods, and accessors.
    fn collect_class(&mut self, node_id: NodeId, cls: &ClassDecl, is_exported: bool) {
        let (class_name, name_span) = match &cls.name {
            ClassElementName::Ident(id) => (id.as_str(), id.span),
            ClassElementName::Private(pid) => {
                self.diagnostics.push(diagnostic::invalid_declaration(
                    self.file_id,
                    pid.span,
                    "Class declaration name cannot be a private `#` identifier",
                ));
                return;
            }
        };

        let dummy_member_scope = self
            .symbols
            .create_scope(ScopeKind::Type(SymbolId::DUMMY), None);
        let sym = Symbol::new(
            class_name,
            SymbolKind::Class {
                type_params: Vec::new(),
                member_scope: dummy_member_scope,
                base_class: None,
                implements: Vec::new(),
                constructor: None,
            },
            self.module_id,
            self.file_id,
            name_span,
            Self::module_visibility(is_exported),
        )
        .with_exported(is_exported);

        let Some(class_id) = self.declare_top_level(sym, name_span) else {
            return;
        };
        self.collected.decl_symbols.insert(node_id, class_id);
        self.module
            .set_resolution(node_id, Resolution::Symbol(class_id));

        let (tp_scope, type_params) =
            self.collect_type_params(class_id, self.root_scope, cls.type_parameters.as_ref());
        self.module.record_scope_span(cls.span, tp_scope);
        self.symbols.scope_mut(dummy_member_scope).kind = ScopeKind::Type(class_id);
        self.symbols.scope_mut(dummy_member_scope).parent = Some(tp_scope);

        if let SymbolKind::Class {
            type_params: tp_out,
            ..
        } = &mut self.symbols.get_mut(class_id).kind
        {
            *tp_out = type_params;
        }

        for member in &cls.members {
            match member {
                ClassMember::Field(field) => {
                    let (f_name, f_span, is_priv) = class_elem_parts(&field.name);
                    let vis = Visibility::from_ast_accessibility(field.accessibility, is_priv);
                    let f_sym = Symbol::new(
                        f_name,
                        SymbolKind::Field {
                            owner: class_id,
                            is_static: field.is_static,
                            is_readonly: field.is_readonly,
                            is_optional: false,
                            is_private_ident: is_priv,
                        },
                        self.module_id,
                        self.file_id,
                        f_span,
                        vis,
                    );
                    if let Some(f_id) =
                        self.declare_member(dummy_member_scope, class_name, f_sym, f_span)
                    {
                        self.collected.member_symbols.insert(field.span, f_id);
                    }
                }
                ClassMember::Constructor(ctor) => {
                    self.collect_constructor(
                        class_id,
                        class_name,
                        tp_scope,
                        dummy_member_scope,
                        ctor,
                        false,
                    );
                }
                ClassMember::Method(method) => {
                    let (m_name, m_span, is_priv) = class_elem_parts(&method.name);
                    let vis = Visibility::from_ast_accessibility(method.accessibility, is_priv);
                    let m_sym = Symbol::new(
                        m_name,
                        SymbolKind::Method {
                            owner: class_id,
                            is_static: method.is_static,
                            is_async: method.is_async,
                            is_private_ident: is_priv,
                            type_params: Vec::new(),
                            params: Vec::new(),
                            body_scope: None,
                        },
                        self.module_id,
                        self.file_id,
                        m_span,
                        vis,
                    );
                    if let Some(m_id) =
                        self.declare_member(dummy_member_scope, class_name, m_sym, m_span)
                    {
                        self.collected.member_symbols.insert(method.span, m_id);
                        let (m_tp_scope, type_params) = self.collect_type_params(
                            m_id,
                            tp_scope,
                            method.type_parameters.as_ref(),
                        );
                        let body_scope = self
                            .symbols
                            .create_scope(ScopeKind::Function(m_id), Some(m_tp_scope));
                        self.module.record_scope_span(method.span, body_scope);
                        self.module.record_scope_span(method.body.span, body_scope);
                        let params = self.collect_parameter_list(body_scope, &method.params, None);
                        if let SymbolKind::Method {
                            type_params: tp_out,
                            params: p_out,
                            body_scope: bs_out,
                            ..
                        } = &mut self.symbols.get_mut(m_id).kind
                        {
                            *tp_out = type_params;
                            *p_out = params;
                            *bs_out = Some(body_scope);
                        }
                    }
                }
                ClassMember::GetterSetter(gs) => {
                    self.collect_getter_setter(
                        class_id,
                        class_name,
                        tp_scope,
                        dummy_member_scope,
                        gs,
                    );
                }
            }
        }
    }

    /// Collects a single `struct` or `class` constructor and any parameter-property fields.
    fn collect_constructor(
        &mut self,
        owner_id: SymbolId,
        owner_name: &str,
        owner_tp_scope: ScopeId,
        member_scope: ScopeId,
        ctor: &ConstructorDecl,
        is_struct: bool,
    ) {
        let existing_ctor = match &self.symbols.get(owner_id).kind {
            SymbolKind::Struct { constructor, .. } | SymbolKind::Class { constructor, .. } => {
                *constructor
            }
            _ => None,
        };

        if let Some(prev_ctor_id) = existing_ctor {
            let prev = self.symbols.get(prev_ctor_id);
            self.diagnostics.push(diagnostic::duplicate_member(
                self.file_id,
                ctor.span,
                owner_name,
                "constructor",
                prev.file_id,
                prev.span,
            ));
            return;
        }

        let vis = Visibility::from_ast_accessibility(ctor.accessibility, false);
        let mut ctor_sym = Symbol::new(
            "constructor",
            SymbolKind::Constructor {
                owner: owner_id,
                params: Vec::new(),
                body_scope: None,
            },
            self.module_id,
            self.file_id,
            ctor.span,
            vis,
        );
        ctor_sym.scope_id = member_scope;
        let ctor_id = self.symbols.declare_unbound(ctor_sym);
        self.collected.member_symbols.insert(ctor.span, ctor_id);
        self.module.set_span_symbol(ctor.span, ctor_id);

        if is_struct {
            if let SymbolKind::Struct { constructor, .. } = &mut self.symbols.get_mut(owner_id).kind
            {
                *constructor = Some(ctor_id);
            }
        } else if let SymbolKind::Class { constructor, .. } =
            &mut self.symbols.get_mut(owner_id).kind
        {
            *constructor = Some(ctor_id);
        }

        let body_scope = self
            .symbols
            .create_scope(ScopeKind::Function(ctor_id), Some(owner_tp_scope));
        self.module.record_scope_span(ctor.span, body_scope);
        self.module.record_scope_span(ctor.body.span, body_scope);
        let params = self.collect_parameter_list(
            body_scope,
            &ctor.params,
            Some((owner_id, owner_name, member_scope)),
        );

        if let SymbolKind::Constructor {
            params: p_out,
            body_scope: bs_out,
            ..
        } = &mut self.symbols.get_mut(ctor_id).kind
        {
            *p_out = params;
            *bs_out = Some(body_scope);
        }
    }

    /// Collects a `class` getter or setter accessor and pairs it with any matching counterpart.
    fn collect_getter_setter(
        &mut self,
        owner_id: SymbolId,
        owner_name: &str,
        owner_tp_scope: ScopeId,
        member_scope: ScopeId,
        gs: &GetterSetterDecl,
    ) {
        let (acc_name, acc_span, is_priv) = class_elem_parts(&gs.name);
        let vis = Visibility::from_ast_accessibility(gs.accessibility, is_priv);

        let func_sym = Symbol::new(
            acc_name,
            SymbolKind::AccessorFunc {
                owner: owner_id,
                accessor: SymbolId::DUMMY,
                kind: gs.kind,
                is_static: gs.is_static,
                params: Vec::new(),
                body_scope: None,
            },
            self.module_id,
            self.file_id,
            acc_span,
            vis,
        );

        match self.symbols.declare_accessor(
            member_scope,
            owner_id,
            acc_name.to_string(),
            gs.kind,
            gs.is_static,
            is_priv,
            vis,
            func_sym,
        ) {
            Ok((acc_slot_id, func_id)) => {
                self.collected.member_symbols.insert(gs.span, func_id);
                self.module.set_span_symbol(acc_span, acc_slot_id);

                let body_scope = self
                    .symbols
                    .create_scope(ScopeKind::Function(func_id), Some(owner_tp_scope));
                self.module.record_scope_span(gs.span, body_scope);
                self.module.record_scope_span(gs.body.span, body_scope);
                let params = self.collect_parameter_list(body_scope, &gs.params, None);
                if let SymbolKind::AccessorFunc {
                    params: p_out,
                    body_scope: bs_out,
                    ..
                } = &mut self.symbols.get_mut(func_id).kind
                {
                    *p_out = params;
                    *bs_out = Some(body_scope);
                }
            }
            Err(err) => {
                let prev = self.symbols.get(err.existing);
                self.diagnostics.push(diagnostic::duplicate_member(
                    self.file_id,
                    acc_span,
                    owner_name,
                    acc_name,
                    prev.file_id,
                    prev.span,
                ));
            }
        }
    }

    /// Collects an `interface` declaration along with its property and method members.
    fn collect_interface(&mut self, node_id: NodeId, iface: &InterfaceDecl, is_exported: bool) {
        let dummy_member_scope = self
            .symbols
            .create_scope(ScopeKind::Type(SymbolId::DUMMY), None);
        let sym = Symbol::new(
            iface.name.as_str(),
            SymbolKind::Interface {
                type_params: Vec::new(),
                member_scope: dummy_member_scope,
                extends: Vec::new(),
                index_signatures: Vec::new(),
            },
            self.module_id,
            self.file_id,
            iface.name.span,
            Self::module_visibility(is_exported),
        )
        .with_exported(is_exported);

        let Some(iface_id) = self.declare_top_level(sym, iface.name.span) else {
            return;
        };
        self.collected.decl_symbols.insert(node_id, iface_id);
        self.module
            .set_resolution(node_id, Resolution::Symbol(iface_id));

        let (tp_scope, type_params) =
            self.collect_type_params(iface_id, self.root_scope, iface.type_parameters.as_ref());
        self.module.record_scope_span(iface.span, tp_scope);
        self.symbols.scope_mut(dummy_member_scope).kind = ScopeKind::Type(iface_id);
        self.symbols.scope_mut(dummy_member_scope).parent = Some(tp_scope);

        if let SymbolKind::Interface {
            type_params: tp_out,
            ..
        } = &mut self.symbols.get_mut(iface_id).kind
        {
            *tp_out = type_params;
        }

        let owner_name = iface.name.as_str();
        for member in &iface.members {
            match member {
                InterfaceMember::Property(prop) => {
                    let f_sym = Symbol::new(
                        prop.name.as_str(),
                        SymbolKind::Field {
                            owner: iface_id,
                            is_static: false,
                            is_readonly: prop.is_readonly,
                            is_optional: prop.is_optional,
                            is_private_ident: false,
                        },
                        self.module_id,
                        self.file_id,
                        prop.name.span,
                        Visibility::Public,
                    );
                    if let Some(f_id) =
                        self.declare_member(dummy_member_scope, owner_name, f_sym, prop.name.span)
                    {
                        self.collected.member_symbols.insert(prop.span, f_id);
                    }
                }
                InterfaceMember::Method(method) => {
                    let m_sym = Symbol::new(
                        method.name.as_str(),
                        SymbolKind::Method {
                            owner: iface_id,
                            is_static: false,
                            is_async: false,
                            is_private_ident: false,
                            type_params: Vec::new(),
                            params: Vec::new(),
                            body_scope: None,
                        },
                        self.module_id,
                        self.file_id,
                        method.name.span,
                        Visibility::Public,
                    );
                    if let Some(m_id) =
                        self.declare_member(dummy_member_scope, owner_name, m_sym, method.name.span)
                    {
                        self.collected.member_symbols.insert(method.span, m_id);
                        let (m_tp_scope, type_params) = self.collect_type_params(
                            m_id,
                            tp_scope,
                            method.type_parameters.as_ref(),
                        );
                        let param_scope = self
                            .symbols
                            .create_scope(ScopeKind::Function(m_id), Some(m_tp_scope));
                        let params = self.collect_parameter_list(param_scope, &method.params, None);
                        if let SymbolKind::Method {
                            type_params: tp_out,
                            params: p_out,
                            body_scope: bs_out,
                            ..
                        } = &mut self.symbols.get_mut(m_id).kind
                        {
                            *tp_out = type_params;
                            *p_out = params;
                            *bs_out = Some(param_scope);
                        }
                    }
                }
                InterfaceMember::Index(_) => {
                    // Index signatures do not introduce named member bindings; resolved in Pass 2.
                }
            }
        }
    }

    /// Collects an `enum` declaration and registers its variants in its member scope.
    fn collect_enum(&mut self, node_id: NodeId, en: &EnumDecl, is_exported: bool) {
        let dummy_member_scope = self
            .symbols
            .create_scope(ScopeKind::Type(SymbolId::DUMMY), None);
        let sym = Symbol::new(
            en.name.as_str(),
            SymbolKind::Enum {
                type_params: Vec::new(),
                member_scope: dummy_member_scope,
                tag_type: None,
                is_numeric_only: false,
            },
            self.module_id,
            self.file_id,
            en.name.span,
            Self::module_visibility(is_exported),
        )
        .with_exported(is_exported);

        let Some(enum_id) = self.declare_top_level(sym, en.name.span) else {
            return;
        };
        self.collected.decl_symbols.insert(node_id, enum_id);
        self.module
            .set_resolution(node_id, Resolution::Symbol(enum_id));

        let (tp_scope, type_params) =
            self.collect_type_params(enum_id, self.root_scope, en.type_parameters.as_ref());
        self.module.record_scope_span(en.span, tp_scope);
        self.symbols.scope_mut(dummy_member_scope).kind = ScopeKind::Type(enum_id);
        self.symbols.scope_mut(dummy_member_scope).parent = Some(tp_scope);

        if let SymbolKind::Enum {
            type_params: tp_out,
            ..
        } = &mut self.symbols.get_mut(enum_id).kind
        {
            *tp_out = type_params;
        }

        let owner_name = en.name.as_str();
        for (idx, variant) in en.variants.iter().enumerate() {
            let (v_name, v_span) = match variant {
                incolith_ast::EnumVariant::Tuple { name, .. }
                | incolith_ast::EnumVariant::Value { name, .. } => (name.as_str(), name.span),
            };
            let v_sym = Symbol::new(
                v_name,
                SymbolKind::EnumVariant {
                    parent_enum: enum_id,
                    variant_index: idx as u32,
                    payload_types: Vec::new(),
                    discriminant: None,
                },
                self.module_id,
                self.file_id,
                v_span,
                Visibility::Public,
            );
            if let Some(v_id) = self.declare_member(dummy_member_scope, owner_name, v_sym, v_span) {
                self.collected.member_symbols.insert(variant.span(), v_id);
            }
        }
    }

    /// Collects a `type` alias declaration and its generic type parameters.
    fn collect_type_alias(&mut self, node_id: NodeId, ta: &TypeAliasDecl, is_exported: bool) {
        let sym = Symbol::new(
            ta.name.as_str(),
            SymbolKind::TypeAlias {
                type_params: Vec::new(),
                target: None,
            },
            self.module_id,
            self.file_id,
            ta.name.span,
            Self::module_visibility(is_exported),
        )
        .with_exported(is_exported);

        let Some(alias_id) = self.declare_top_level(sym, ta.name.span) else {
            return;
        };
        self.collected.decl_symbols.insert(node_id, alias_id);
        self.module
            .set_resolution(node_id, Resolution::Symbol(alias_id));

        let (_, type_params) =
            self.collect_type_params(alias_id, self.root_scope, ta.type_parameters.as_ref());
        if let SymbolKind::TypeAlias {
            type_params: tp_out,
            ..
        } = &mut self.symbols.get_mut(alias_id).kind
        {
            *tp_out = type_params;
        }
    }

    /// Collects variable bindings from a `let` or `const` statement and checks for missing initializers.
    fn collect_variable_stmt(
        &mut self,
        var_stmt: &VariableStmt,
        is_exported: bool,
        scope_id: ScopeId,
        is_global: bool,
    ) {
        let binding = match var_stmt.modifier {
            VarModifier::Let => BindingKind::Let,
            VarModifier::Const => BindingKind::Const,
        };
        let vis = Self::module_visibility(is_exported);

        for vd in &var_stmt.declarations {
            if var_stmt.modifier == VarModifier::Const && vd.init.is_none() {
                self.diagnostics.push(diagnostic::invalid_declaration(
                    self.file_id,
                    vd.span,
                    "`const` declarations must be initialized",
                ));
            }
            self.collect_binding_target(&vd.target, scope_id, binding, is_global, is_exported, vis);
        }
    }

    /// Collects a `using` resource binding into the target scope.
    fn collect_using_stmt(
        &mut self,
        using_stmt: &UsingStmt,
        is_exported: bool,
        scope_id: ScopeId,
        is_global: bool,
    ) {
        let vis = Self::module_visibility(is_exported);
        let sym = Symbol::new(
            using_stmt.name.as_str(),
            SymbolKind::Variable {
                binding: BindingKind::Using,
                is_global,
            },
            self.module_id,
            self.file_id,
            using_stmt.name.span,
            vis,
        )
        .with_exported(is_exported);
        self.declare_var_symbol(scope_id, sym, using_stmt.name.span);
    }

    /// Collects all foreign function and variable declarations inside an `extern` block.
    fn collect_extern_block(&mut self, eb: &ExternBlockDecl, is_exported: bool) {
        for member in &eb.members {
            match member {
                ExternMember::Function(ef) => {
                    self.collect_extern_function(ef, &eb.abi.value, is_exported);
                }
                ExternMember::Variable(ev) => {
                    self.collect_extern_variable(ev, &eb.abi.value, is_exported);
                }
            }
        }
    }

    /// Collects an external function declaration from an `extern` block.
    fn collect_extern_function(&mut self, ef: &ExternFunctionDecl, abi: &str, is_exported: bool) {
        let sym = Symbol::new(
            ef.name.as_str(),
            SymbolKind::Function {
                is_async: false,
                is_extern: true,
                abi: Some(abi.to_string()),
                type_params: Vec::new(),
                params: Vec::new(),
                body_scope: None,
            },
            self.module_id,
            self.file_id,
            ef.name.span,
            Self::module_visibility(is_exported),
        )
        .with_exported(is_exported);

        let Some(fn_id) = self.declare_top_level(sym, ef.name.span) else {
            return;
        };
        self.collected.member_symbols.insert(ef.span, fn_id);

        let (tp_scope, type_params) =
            self.collect_type_params(fn_id, self.root_scope, ef.type_parameters.as_ref());
        let param_scope = self
            .symbols
            .create_scope(ScopeKind::Function(fn_id), Some(tp_scope));
        let params = self.collect_extern_parameter_list(param_scope, &ef.params);

        if let SymbolKind::Function {
            type_params: tp_out,
            params: p_out,
            body_scope: bs_out,
            ..
        } = &mut self.symbols.get_mut(fn_id).kind
        {
            *tp_out = type_params;
            *p_out = params;
            *bs_out = Some(param_scope);
        }
    }

    /// Collects an external global variable declaration from an `extern` block.
    fn collect_extern_variable(&mut self, ev: &ExternVariableDecl, abi: &str, is_exported: bool) {
        let link_name = extract_link_name(&ev.attributes);
        let sym = Symbol::new(
            ev.name.as_str(),
            SymbolKind::ExternVar {
                abi: abi.to_string(),
                is_const: ev.is_const,
                link_name,
            },
            self.module_id,
            self.file_id,
            ev.name.span,
            Self::module_visibility(is_exported),
        )
        .with_exported(is_exported);

        if let Some(ev_id) = self.declare_top_level(sym, ev.name.span) {
            self.collected.member_symbols.insert(ev.span, ev_id);
        }
    }

    /// Collects a standalone `extern` function declaration.
    fn collect_single_extern(&mut self, node_id: NodeId, se: &SingleExternDecl, is_exported: bool) {
        let sym = Symbol::new(
            se.name.as_str(),
            SymbolKind::Function {
                is_async: false,
                is_extern: true,
                abi: Some(se.abi.value.clone()),
                type_params: Vec::new(),
                params: Vec::new(),
                body_scope: None,
            },
            self.module_id,
            self.file_id,
            se.name.span,
            Self::module_visibility(is_exported),
        )
        .with_exported(is_exported);

        let Some(fn_id) = self.declare_top_level(sym, se.name.span) else {
            return;
        };
        self.collected.decl_symbols.insert(node_id, fn_id);
        self.module
            .set_resolution(node_id, Resolution::Symbol(fn_id));

        let (tp_scope, type_params) =
            self.collect_type_params(fn_id, self.root_scope, se.type_parameters.as_ref());
        let body_scope = self
            .symbols
            .create_scope(ScopeKind::Function(fn_id), Some(tp_scope));
        let params = self.collect_extern_parameter_list(body_scope, &se.params);

        if let SymbolKind::Function {
            type_params: tp_out,
            params: p_out,
            body_scope: bs_out,
            ..
        } = &mut self.symbols.get_mut(fn_id).kind
        {
            *tp_out = type_params;
            *p_out = params;
            *bs_out = Some(body_scope);
        }
    }

    /// Collects regular and rest parameters from a standard parameter list into `body_scope`.
    fn collect_parameter_list(
        &mut self,
        body_scope: ScopeId,
        param_list: &ParameterList,
        ctor_owner: Option<(SymbolId, &str, ScopeId)>,
    ) -> Vec<SymbolId> {
        let mut out =
            Vec::with_capacity(param_list.params.len() + usize::from(param_list.rest.is_some()));
        for param in &param_list.params {
            let param_sym = self.collect_single_param(body_scope, param, ctor_owner);
            out.push(param_sym);
        }
        if let Some(rest) = &param_list.rest {
            out.push(self.collect_rest_param(body_scope, rest));
        }
        out
    }

    /// Collects regular and rest parameters from an `extern` parameter list into `body_scope`.
    fn collect_extern_parameter_list(
        &mut self,
        body_scope: ScopeId,
        param_list: &ExternParameterList,
    ) -> Vec<SymbolId> {
        let mut out =
            Vec::with_capacity(param_list.params.len() + usize::from(param_list.rest.is_some()));
        for param in &param_list.params {
            let param_sym = self.collect_single_param(body_scope, param, None);
            out.push(param_sym);
        }
        if let Some(rest) = &param_list.rest {
            out.push(self.collect_rest_param(body_scope, rest));
        }
        out
    }

    /// Collects a single parameter, validating modifiers and declaring any constructor parameter property.
    fn collect_single_param(
        &mut self,
        body_scope: ScopeId,
        param: &Parameter,
        ctor_owner: Option<(SymbolId, &str, ScopeId)>,
    ) -> SymbolId {
        if param.accessibility.is_some() || param.is_readonly {
            if let Some((owner_id, owner_name, member_scope)) = ctor_owner {
                if let BindingTarget::Ident(ident) = &param.target {
                    let vis = Visibility::from_ast_accessibility(param.accessibility, false);
                    let f_sym = Symbol::new(
                        ident.as_str(),
                        SymbolKind::Field {
                            owner: owner_id,
                            is_static: false,
                            is_readonly: param.is_readonly,
                            is_optional: param.is_optional,
                            is_private_ident: false,
                        },
                        self.module_id,
                        self.file_id,
                        ident.span,
                        vis,
                    );
                    if let Some(field_id) =
                        self.declare_member(member_scope, owner_name, f_sym, ident.span)
                    {
                        self.collected
                            .param_prop_fields
                            .insert(param.span, field_id);
                        self.collected.member_symbols.insert(param.span, field_id);
                        self.module.set_param_prop_field(param.span, field_id);
                    }
                } else {
                    self.diagnostics.push(diagnostic::invalid_declaration(
                        self.file_id,
                        param.span,
                        "Constructor parameter properties require a simple identifier",
                    ));
                }
            } else {
                self.diagnostics.push(diagnostic::invalid_declaration(
                    self.file_id,
                    param.span,
                    "Parameter visibility and `readonly` modifiers are only allowed on constructors",
                ));
            }
        }

        match &param.target {
            BindingTarget::Ident(ident) => {
                let sym = Symbol::new(
                    ident.as_str(),
                    SymbolKind::Variable {
                        binding: BindingKind::Param,
                        is_global: false,
                    },
                    self.module_id,
                    self.file_id,
                    ident.span,
                    Visibility::ModulePrivate,
                );
                self.declare_var_symbol(body_scope, sym, ident.span)
                    .unwrap_or_else(|| self.declare_anon_param(param.span))
            }
            _ => {
                self.collect_binding_target(
                    &param.target,
                    body_scope,
                    BindingKind::Param,
                    false,
                    false,
                    Visibility::ModulePrivate,
                );
                self.declare_anon_param(param.span)
            }
        }
    }

    /// Collects a `...rest` parameter into `body_scope`.
    fn collect_rest_param(&mut self, body_scope: ScopeId, rest: &RestParameter) -> SymbolId {
        let sym = Symbol::new(
            rest.name.as_str(),
            SymbolKind::Variable {
                binding: BindingKind::RestParam,
                is_global: false,
            },
            self.module_id,
            self.file_id,
            rest.name.span,
            Visibility::ModulePrivate,
        );
        self.declare_var_symbol(body_scope, sym, rest.name.span)
            .unwrap_or_else(|| self.declare_anon_param(rest.span))
    }

    /// Allocates an unbound placeholder parameter symbol for destructured or recovery parameters.
    fn declare_anon_param(&mut self, span: Span) -> SymbolId {
        self.symbols.declare_unbound(Symbol::new(
            "<pattern>",
            SymbolKind::Variable {
                binding: BindingKind::Param,
                is_global: false,
            },
            self.module_id,
            self.file_id,
            span,
            Visibility::ModulePrivate,
        ))
    }

    /// Declares a variable or parameter symbol in `scope_id` and records its span mapping.
    fn declare_var_symbol(
        &mut self,
        scope_id: ScopeId,
        symbol: Symbol,
        name_span: Span,
    ) -> Option<SymbolId> {
        let name = symbol.name.clone();
        match self.symbols.declare(scope_id, symbol) {
            Ok(id) => {
                self.module.set_span_symbol(name_span, id);
                Some(id)
            }
            Err(err) => {
                let prev = self.symbols.get(err.existing);
                self.diagnostics.push(diagnostic::duplicate_definition(
                    self.file_id,
                    name_span,
                    &name,
                    prev.file_id,
                    prev.span,
                ));
                None
            }
        }
    }

    /// Recursively collects bound variable identifiers from a destructuring `BindingTarget`.
    fn collect_binding_target(
        &mut self,
        target: &BindingTarget,
        scope_id: ScopeId,
        binding: BindingKind,
        is_global: bool,
        is_exported: bool,
        vis: Visibility,
    ) {
        match target {
            BindingTarget::Ident(ident) => {
                self.bind_ident_var(ident, scope_id, binding, is_global, is_exported, vis);
            }
            BindingTarget::Wildcard(_) => {}
            BindingTarget::Tuple { elements, .. } => {
                for elem in elements {
                    self.collect_pattern_vars(
                        &elem.pattern,
                        scope_id,
                        binding,
                        is_global,
                        is_exported,
                        vis,
                    );
                }
            }
            BindingTarget::Object { props, .. } => {
                for prop in props {
                    match prop {
                        incolith_ast::ObjectPatternProp::Property { name, target, .. } => {
                            if let Some(sub_target) = target {
                                self.collect_binding_target(
                                    sub_target,
                                    scope_id,
                                    binding,
                                    is_global,
                                    is_exported,
                                    vis,
                                );
                            } else {
                                self.bind_ident_var(
                                    name,
                                    scope_id,
                                    binding,
                                    is_global,
                                    is_exported,
                                    vis,
                                );
                            }
                        }
                        incolith_ast::ObjectPatternProp::Rest { target, .. } => {
                            self.bind_ident_var(
                                target,
                                scope_id,
                                binding,
                                is_global,
                                is_exported,
                                vis,
                            );
                        }
                    }
                }
            }
        }
    }

    /// Recursively collects bound variable identifiers inside a nested destructuring `Pattern`.
    fn collect_pattern_vars(
        &mut self,
        pattern: &Pattern,
        scope_id: ScopeId,
        binding: BindingKind,
        is_global: bool,
        is_exported: bool,
        vis: Visibility,
    ) {
        match &pattern.kind {
            PatternKind::Var { name, .. } => {
                self.bind_ident_var(name, scope_id, binding, is_global, is_exported, vis);
            }
            PatternKind::Tuple(elements) => {
                for elem in elements {
                    self.collect_pattern_vars(
                        &elem.pattern,
                        scope_id,
                        binding,
                        is_global,
                        is_exported,
                        vis,
                    );
                }
            }
            PatternKind::Object(props) => {
                for prop in props {
                    match prop {
                        incolith_ast::ObjectMatchProp::Field { pattern, .. } => {
                            self.collect_pattern_vars(
                                pattern,
                                scope_id,
                                binding,
                                is_global,
                                is_exported,
                                vis,
                            );
                        }
                        incolith_ast::ObjectMatchProp::Binding { name, .. } => {
                            self.bind_ident_var(
                                name,
                                scope_id,
                                binding,
                                is_global,
                                is_exported,
                                vis,
                            );
                        }
                        incolith_ast::ObjectMatchProp::Rest { target, .. } => {
                            if let Some(ident) = target {
                                self.bind_ident_var(
                                    ident,
                                    scope_id,
                                    binding,
                                    is_global,
                                    is_exported,
                                    vis,
                                );
                            }
                        }
                    }
                }
            }
            PatternKind::Struct { fields, .. } => {
                for f in fields {
                    match f {
                        incolith_ast::StructFieldPattern::Field { pattern, .. } => {
                            self.collect_pattern_vars(
                                pattern,
                                scope_id,
                                binding,
                                is_global,
                                is_exported,
                                vis,
                            );
                        }
                        incolith_ast::StructFieldPattern::Binding { name, .. } => {
                            self.bind_ident_var(
                                name,
                                scope_id,
                                binding,
                                is_global,
                                is_exported,
                                vis,
                            );
                        }
                        incolith_ast::StructFieldPattern::Rest(_) => {}
                    }
                }
            }
            PatternKind::Variant { payload, .. } => {
                for sub in payload {
                    self.collect_pattern_vars(sub, scope_id, binding, is_global, is_exported, vis);
                }
            }
            PatternKind::Wildcard | PatternKind::Literal(_) | PatternKind::Error => {}
        }
    }

    /// Creates and declares a variable symbol for a single bound identifier.
    fn bind_ident_var(
        &mut self,
        ident: &Ident,
        scope_id: ScopeId,
        binding: BindingKind,
        is_global: bool,
        is_exported: bool,
        vis: Visibility,
    ) {
        let sym = Symbol::new(
            ident.as_str(),
            SymbolKind::Variable { binding, is_global },
            self.module_id,
            self.file_id,
            ident.span,
            vis,
        )
        .with_exported(is_exported);
        self.declare_var_symbol(scope_id, sym, ident.span);
    }
}

/// Extracts the name slice, span, and `#private` flag from a `ClassElementName`.
fn class_elem_parts(name: &ClassElementName) -> (&str, Span, bool) {
    match name {
        ClassElementName::Ident(id) => (id.as_str(), id.span, false),
        ClassElementName::Private(pid) => (pid.as_str(), pid.span, true),
    }
}

/// Extracts the string argument of a `#[link_name = "..."]` attribute if present.
fn extract_link_name(attributes: &[Attribute]) -> Option<String> {
    for attr in attributes {
        if attr.name.as_str() == "link_name" {
            if let AttributeInput::Value(expr) = &attr.input {
                if let ExprKind::Literal(lit) = &expr.kind {
                    if let LiteralKind::String(s) = &lit.kind {
                        return Some(s.value.clone());
                    }
                }
            }
        }
    }
    None
}
