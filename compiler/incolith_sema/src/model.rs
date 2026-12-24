// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Side-table semantic output (`SemanticModel`) keyed by per-module `NodeId` and `Span`.

use std::collections::{HashMap, HashSet};

use incolith_ast::{NodeId, Span};
use incolith_diag::FileId;

use crate::prelude::PreludeSymbols;
use crate::symbol::{ModuleId, ScopeId, ScopeKind, SymbolId, SymbolTable};
use crate::types::{PrimitiveTy, TyId, TypeInterner};

/// Target entity resolved for an AST expression, pattern, or type reference node.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Resolution {
    /// Variable, parameter, function, type, or namespace symbol.
    Symbol(SymbolId),
    /// Enum variant resolved in expression or pattern position.
    EnumVariant(SymbolId),
    /// Field, method, constructor, or accessor resolved on a receiver.
    Member(SymbolId),
    /// Field resolved by sorted index on an anonymous struct type.
    AnonField(usize),
    /// Method resolved by sorted index on an anonymous struct type.
    AnonMethod(usize),
    /// Dynamic string key accessed via dot notation on `Map<string, V>` or `ReadonlyMap<string, V>`.
    MapKey,
    /// Resolved semantic type (for type annotation or cast target nodes).
    Type(TyId),
    /// Built-in primitive keyword type.
    Primitive(PrimitiveTy),
    /// Error sentinel when name resolution failed.
    Error,
}

/// Strategy used by a closure to capture an outer lexical variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CaptureMode {
    /// Immutable value/reference snapshot (`const` binding).
    ByValue,
    /// Shared mutable environment cell (`let` binding).
    ByRef,
}

/// Entity targeted by a closure capture.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CaptureTarget {
    /// Captured outer local variable or parameter.
    Local(SymbolId),
    /// Captured enclosing `this` receiver (`ByValue` snapshot in `struct`, reference in `class`).
    This { owner: SymbolId, self_ty: TyId },
}

/// Captured outer variable or receiver recorded for an arrow-function expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct CaptureInfo {
    pub target: CaptureTarget,
    pub mode: CaptureMode,
    pub span: Span,
}

/// Per-module semantic side-table keeping `NodeId` and `Span` maps isolated per file.
#[derive(Debug, Clone)]
pub struct ModuleSema {
    pub module_id: ModuleId,
    pub file_id: FileId,
    pub name: String,
    pub root_scope: ScopeId,
    node_types: Vec<Option<TyId>>,
    node_resolutions: HashMap<NodeId, Resolution>,
    span_symbols: HashMap<Span, SymbolId>,
    param_prop_fields: HashMap<Span, SymbolId>,
    generic_instantiations: HashMap<NodeId, Vec<TyId>>,
    closure_captures: HashMap<NodeId, Vec<CaptureInfo>>,
    exhaustive_switches: HashSet<NodeId>,
}

impl ModuleSema {
    /// Creates an empty [`ModuleSema`] side-table for a module.
    pub fn new(
        module_id: ModuleId,
        file_id: FileId,
        name: impl Into<String>,
        root_scope: ScopeId,
    ) -> Self {
        Self {
            module_id,
            file_id,
            name: name.into(),
            root_scope,
            node_types: Vec::new(),
            node_resolutions: HashMap::new(),
            span_symbols: HashMap::new(),
            param_prop_fields: HashMap::new(),
            generic_instantiations: HashMap::new(),
            closure_captures: HashMap::new(),
            exhaustive_switches: HashSet::new(),
        }
    }

    /// Associates a resolved [`TyId`] with `id` in `O(1)` amortized time.
    ///
    /// Ignores [`NodeId::DUMMY`].
    pub fn set_node_type(&mut self, id: NodeId, ty: TyId) {
        if id.is_dummy() {
            return;
        }
        let idx = id.as_usize();
        if idx >= self.node_types.len() {
            self.node_types.resize(idx + 1, None);
        }
        self.node_types[idx] = Some(ty);
    }

    /// Returns the resolved [`TyId`] for `id`, or `None` if unrecorded or `NodeId::DUMMY`.
    #[inline]
    pub fn node_type(&self, id: NodeId) -> Option<TyId> {
        if id.is_dummy() {
            return None;
        }
        self.node_types.get(id.as_usize()).copied().flatten()
    }

    /// Returns the raw slice of `NodeId`-indexed types for inspection or validation.
    #[inline]
    pub fn node_types(&self) -> &[Option<TyId>] {
        &self.node_types
    }

    /// Records the [`Resolution`] target for AST node `id` (ignores `NodeId::DUMMY`).
    #[inline]
    pub fn set_resolution(&mut self, id: NodeId, res: Resolution) {
        if !id.is_dummy() {
            self.node_resolutions.insert(id, res);
        }
    }

    /// Returns the [`Resolution`] recorded for AST node `id`.
    #[inline]
    pub fn resolution(&self, id: NodeId) -> Option<Resolution> {
        if id.is_dummy() {
            return None;
        }
        self.node_resolutions.get(&id).copied()
    }

    /// Associates a sub-node [`Span`] (e.g., parameter, field, binding target) with `sym`.
    #[inline]
    pub fn set_span_symbol(&mut self, span: Span, sym: SymbolId) {
        if !span.is_dummy() {
            self.span_symbols.insert(span, sym);
        }
    }

    /// Returns the [`SymbolId`] recorded at `span`.
    #[inline]
    pub fn span_symbol(&self, span: Span) -> Option<SymbolId> {
        if span.is_dummy() {
            return None;
        }
        self.span_symbols.get(&span).copied()
    }

    /// Associates a constructor parameter-property [`Span`] with its generated field [`SymbolId`].
    #[inline]
    pub fn set_param_prop_field(&mut self, span: Span, field_sym: SymbolId) {
        if !span.is_dummy() {
            self.param_prop_fields.insert(span, field_sym);
        }
    }

    /// Returns the generated field [`SymbolId`] for a constructor parameter property at `span`.
    #[inline]
    pub fn param_prop_field(&self, span: Span) -> Option<SymbolId> {
        if span.is_dummy() {
            return None;
        }
        self.param_prop_fields.get(&span).copied()
    }

    /// Records concrete generic type arguments inferred or supplied for AST node `id`.
    #[inline]
    pub fn set_generic_instantiation(&mut self, id: NodeId, args: Vec<TyId>) {
        if !id.is_dummy() {
            self.generic_instantiations.insert(id, args);
        }
    }

    /// Returns the concrete generic type arguments recorded for AST node `id`.
    #[inline]
    pub fn generic_instantiation(&self, id: NodeId) -> Option<&[TyId]> {
        if id.is_dummy() {
            return None;
        }
        self.generic_instantiations.get(&id).map(Vec::as_slice)
    }

    /// Returns a mutable reference to the concrete generic type arguments recorded for AST node `id`.
    #[inline]
    pub fn generic_instantiation_mut(&mut self, id: NodeId) -> Option<&mut Vec<TyId>> {
        if id.is_dummy() {
            return None;
        }
        self.generic_instantiations.get_mut(&id)
    }

    /// Records outer variable captures collected for an arrow-function AST node `id`.
    #[inline]
    pub fn set_closure_captures(&mut self, id: NodeId, captures: Vec<CaptureInfo>) {
        if !id.is_dummy() {
            self.closure_captures.insert(id, captures);
        }
    }

    /// Returns outer variable captures recorded for an arrow-function AST node `id`.
    #[inline]
    pub fn closure_captures(&self, id: NodeId) -> Option<&[CaptureInfo]> {
        if id.is_dummy() {
            return None;
        }
        self.closure_captures.get(&id).map(Vec::as_slice)
    }

    /// Records whether a `switch` statement AST node `id` is exhaustive according to Pass 3.
    #[inline]
    pub fn set_switch_exhaustive(&mut self, id: NodeId, exhaustive: bool) {
        if id.is_dummy() {
            return;
        }
        if exhaustive {
            self.exhaustive_switches.insert(id);
        } else {
            self.exhaustive_switches.remove(&id);
        }
    }

    /// Returns `true` if `switch` statement AST node `id` was proven exhaustive in Pass 3.
    #[inline]
    pub fn is_switch_exhaustive(&self, id: NodeId) -> bool {
        !id.is_dummy() && self.exhaustive_switches.contains(&id)
    }
}

/// Complete side-table semantic model shared with HIR/MIR lowering, LLVM codegen, LSP, and MCP.
#[derive(Debug, Clone)]
pub struct SemanticModel {
    pub types: TypeInterner,
    pub symbols: SymbolTable,
    pub prelude: PreludeSymbols,
    modules: Vec<ModuleSema>,
    entry_module: Option<ModuleId>,
    mutating_methods: HashSet<SymbolId>,
}

impl SemanticModel {
    /// Creates a new [`SemanticModel`] pre-populated with the built-in Prelude environment.
    pub fn new() -> Self {
        let mut types = TypeInterner::new();
        let mut symbols = SymbolTable::new();
        let prelude = PreludeSymbols::register(&mut symbols, &mut types);

        Self {
            types,
            symbols,
            prelude,
            modules: Vec::new(),
            entry_module: None,
            mutating_methods: HashSet::new(),
        }
    }

    /// Registers a new module with a fresh module scope parented to the Prelude scope.
    ///
    /// The first registered module automatically becomes the entry module.
    pub fn add_module(&mut self, file_id: FileId, name: impl Into<String>) -> ModuleId {
        let module_id = ModuleId::new(self.modules.len() as u32);
        let root_scope = self.symbols.create_scope(
            ScopeKind::Module(module_id),
            Some(self.symbols.prelude_scope()),
        );
        self.modules
            .push(ModuleSema::new(module_id, file_id, name, root_scope));
        if self.entry_module.is_none() {
            self.entry_module = Some(module_id);
        }
        module_id
    }

    /// Returns the entry [`ModuleId`], if at least one module has been added.
    #[inline]
    pub const fn entry_module_id(&self) -> Option<ModuleId> {
        self.entry_module
    }

    /// Returns an immutable reference to the entry [`ModuleSema`].
    #[inline]
    pub fn entry_module(&self) -> Option<&ModuleSema> {
        self.entry_module.and_then(|id| self.module(id))
    }

    /// Returns a mutable reference to the entry [`ModuleSema`].
    #[inline]
    pub fn entry_module_mut(&mut self) -> Option<&mut ModuleSema> {
        self.entry_module.and_then(|id| self.module_mut(id))
    }

    /// Returns an immutable reference to the [`ModuleSema`] for `id`.
    #[inline]
    pub fn module(&self, id: ModuleId) -> Option<&ModuleSema> {
        if id.is_dummy() || id.is_prelude() {
            return None;
        }
        self.modules.get(id.as_usize())
    }

    /// Returns a mutable reference to the [`ModuleSema`] for `id`.
    #[inline]
    pub fn module_mut(&mut self, id: ModuleId) -> Option<&mut ModuleSema> {
        if id.is_dummy() || id.is_prelude() {
            return None;
        }
        self.modules.get_mut(id.as_usize())
    }

    /// Splits disjoint mutable borrows of the shared tables and a single target [`ModuleSema`].
    #[inline]
    pub(crate) fn split_mut_with_module(
        &mut self,
        id: ModuleId,
    ) -> Option<(
        &mut TypeInterner,
        &mut SymbolTable,
        &PreludeSymbols,
        &mut ModuleSema,
    )> {
        if id.is_dummy() || id.is_prelude() {
            return None;
        }
        let module = self.modules.get_mut(id.as_usize())?;
        Some((&mut self.types, &mut self.symbols, &self.prelude, module))
    }

    /// Returns a slice of all user modules registered in this model.
    #[inline]
    pub fn modules(&self) -> &[ModuleSema] {
        &self.modules
    }

    /// Queries the resolved [`TyId`] of `node_id` within `module_id`.
    #[inline]
    pub fn type_of_node(&self, module_id: ModuleId, node_id: NodeId) -> Option<TyId> {
        self.module(module_id).and_then(|m| m.node_type(node_id))
    }

    /// Queries the [`Resolution`] of `node_id` within `module_id`.
    #[inline]
    pub fn resolution_of_node(&self, module_id: ModuleId, node_id: NodeId) -> Option<Resolution> {
        self.module(module_id).and_then(|m| m.resolution(node_id))
    }

    /// Queries the [`SymbolId`] recorded for sub-node `span` within `module_id`.
    #[inline]
    pub fn symbol_at_span(&self, module_id: ModuleId, span: Span) -> Option<SymbolId> {
        self.module(module_id).and_then(|m| m.span_symbol(span))
    }

    /// Queries the generated field [`SymbolId`] for a constructor parameter property at `span` within `module_id`.
    #[inline]
    pub fn param_prop_field_at_span(&self, module_id: ModuleId, span: Span) -> Option<SymbolId> {
        self.module(module_id)
            .and_then(|m| m.param_prop_field(span))
    }

    /// Marks `method_sym` as a mutating `struct` method.
    #[inline]
    pub fn mark_mutating_method(&mut self, method_sym: SymbolId) {
        self.mutating_methods.insert(method_sym);
    }

    /// Returns `true` if `method_sym` is marked as a mutating `struct` method.
    #[inline]
    pub fn is_mutating_method(&self, method_sym: SymbolId) -> bool {
        self.mutating_methods.contains(&method_sym)
    }

    /// Returns the set of all detected mutating `struct` methods.
    #[inline]
    pub fn mutating_methods(&self) -> &HashSet<SymbolId> {
        &self.mutating_methods
    }
}

impl Default for SemanticModel {
    fn default() -> Self {
        Self::new()
    }
}
