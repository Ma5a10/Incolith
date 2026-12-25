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
    pub export_scope: ScopeId,
    node_types: Vec<Option<TyId>>,
    node_resolutions: HashMap<NodeId, Resolution>,
    span_symbols: HashMap<Span, SymbolId>,
    param_prop_fields: HashMap<Span, SymbolId>,
    generic_instantiations: HashMap<NodeId, Vec<TyId>>,
    closure_captures: HashMap<NodeId, Vec<CaptureInfo>>,
    exhaustive_switches: HashSet<NodeId>,
    exports: HashMap<String, SymbolId>,
    default_export: Option<SymbolId>,
    imports: Vec<ModuleId>,
    imported_bindings: HashSet<SymbolId>,
    scope_spans: Vec<(Span, ScopeId)>,
}

impl ModuleSema {
    /// Creates an empty [`ModuleSema`] side-table for a module.
    pub fn new(
        module_id: ModuleId,
        file_id: FileId,
        name: impl Into<String>,
        root_scope: ScopeId,
        export_scope: ScopeId,
    ) -> Self {
        Self {
            module_id,
            file_id,
            name: name.into(),
            root_scope,
            export_scope,
            node_types: Vec::new(),
            node_resolutions: HashMap::new(),
            span_symbols: HashMap::new(),
            param_prop_fields: HashMap::new(),
            generic_instantiations: HashMap::new(),
            closure_captures: HashMap::new(),
            exhaustive_switches: HashSet::new(),
            exports: HashMap::new(),
            default_export: None,
            imports: Vec::new(),
            imported_bindings: HashSet::new(),
            scope_spans: Vec::new(),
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

    /// Returns the public export scope ID for this module.
    #[inline]
    pub const fn export_scope(&self) -> ScopeId {
        self.export_scope
    }

    /// Returns all named exports registered by this module.
    #[inline]
    pub fn exports(&self) -> &HashMap<String, SymbolId> {
        &self.exports
    }

    /// Looks up a named export symbol by its exported name.
    #[inline]
    pub fn export(&self, name: &str) -> Option<SymbolId> {
        self.exports.get(name).copied()
    }

    /// Registers a named export mapping `name -> sym`.
    #[inline]
    pub fn insert_export(&mut self, name: impl Into<String>, sym: SymbolId) {
        self.exports.insert(name.into(), sym);
    }

    /// Returns the `export default` symbol for this module, if declared.
    #[inline]
    pub const fn default_export(&self) -> Option<SymbolId> {
        self.default_export
    }

    /// Sets the `export default` symbol for this module.
    #[inline]
    pub fn set_default_export(&mut self, sym: SymbolId) {
        self.default_export = Some(sym);
    }

    /// Returns the ordered list of directly imported/re-exported dependency modules.
    #[inline]
    pub fn imports(&self) -> &[ModuleId] {
        &self.imports
    }

    /// Records a direct dependency module ID if not already present.
    #[inline]
    pub fn add_import(&mut self, module_id: ModuleId) {
        if !self.imports.contains(&module_id) {
            self.imports.push(module_id);
        }
    }

    /// Returns `true` if `sym` was imported into this module as a read-only live binding.
    #[inline]
    pub fn is_imported_binding(&self, sym: SymbolId) -> bool {
        self.imported_bindings.contains(&sym)
    }

    /// Marks `sym` as an imported read-only binding inside this module.
    #[inline]
    pub fn mark_imported_binding(&mut self, sym: SymbolId) {
        self.imported_bindings.insert(sym);
    }

    /// Records a source byte span covered by lexical or type scope `scope`.
    #[inline]
    pub fn record_scope_span(&mut self, span: Span, scope: ScopeId) {
        if !span.is_dummy() && !scope.is_dummy() {
            self.scope_spans.push((span, scope));
        }
    }

    /// Returns all recorded `(Span, ScopeId)` pairs in this module.
    #[inline]
    pub fn scope_spans(&self) -> &[(Span, ScopeId)] {
        &self.scope_spans
    }

    /// Returns the innermost [`ScopeId`] enclosing byte `offset`, falling back to `root_scope`.
    ///
    /// When multiple spans share the smallest length covering `offset`, the most recently
    /// recorded scope wins so inner blocks and switch arms take precedence.
    pub fn innermost_scope_at(&self, offset: usize) -> ScopeId {
        let mut best: Option<(usize, ScopeId)> = None;
        for &(span, scope) in &self.scope_spans {
            if span.start <= offset && offset <= span.end {
                let len = span.len();
                match best {
                    None => best = Some((len, scope)),
                    Some((best_len, _)) if len <= best_len => best = Some((len, scope)),
                    _ => {}
                }
            }
        }
        best.map(|(_, s)| s).unwrap_or(self.root_scope)
    }
}

/// Memory layout metadata recorded for a `struct` declaration from `#[repr(...)]` attributes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StructRepr {
    /// Standard C ABI field ordering and padding (always `true` unless packed/union overrides).
    pub is_c: bool,
    /// `#[repr(packed)]` — zero inter-field padding.
    pub is_packed: bool,
    /// `#[repr(union)]` — C untagged union with all fields at offset 0.
    pub is_union: bool,
    /// Optional explicit alignment override from `#[repr(align(N))]` (power of two).
    pub align: Option<u32>,
}

impl Default for StructRepr {
    /// Returns the default standard C layout representation.
    #[inline]
    fn default() -> Self {
        Self {
            is_c: true,
            is_packed: false,
            is_union: false,
            align: None,
        }
    }
}

/// FFI linkage and ABI metadata recorded for an `extern` function or variable declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternMeta {
    pub abi: String,
    pub link_libs: Vec<String>,
    pub link_name: Option<String>,
    pub export_name: Option<String>,
    pub has_body: bool,
    pub is_exported: bool,
    pub is_variadic: bool,
    pub has_va_list: bool,
}

/// Complete side-table semantic model shared with HIR/MIR lowering, LLVM codegen, LSP, and MCP.
#[derive(Debug, Clone)]
pub struct SemanticModel {
    pub types: TypeInterner,
    pub symbols: SymbolTable,
    pub prelude: PreludeSymbols,
    modules: Vec<ModuleSema>,
    builtin_module_semas: Vec<ModuleSema>,
    entry_module: Option<ModuleId>,
    module_order: Vec<ModuleId>,
    builtin_modules: HashMap<String, ModuleId>,
    const_int_values: HashMap<SymbolId, i128>,
    mutating_methods: HashSet<SymbolId>,
    struct_reprs: HashMap<SymbolId, StructRepr>,
    extern_metadata: HashMap<SymbolId, ExternMeta>,
}

impl SemanticModel {
    /// Creates a new [`SemanticModel`] pre-populated with default [`crate::SemaOptions`].
    pub fn new() -> Self {
        Self::with_options(crate::SemaOptions::default())
    }

    /// Creates a new [`SemanticModel`] with Prelude and built-in virtual modules configured for `options`.
    pub fn with_options(options: crate::SemaOptions) -> Self {
        let mut types = TypeInterner::new();
        let mut symbols = SymbolTable::new();
        let prelude = PreludeSymbols::register(&mut symbols, &mut types);

        let mut model = Self {
            types,
            symbols,
            prelude,
            modules: Vec::new(),
            builtin_module_semas: Vec::new(),
            entry_module: None,
            module_order: Vec::new(),
            builtin_modules: HashMap::new(),
            const_int_values: HashMap::new(),
            mutating_methods: HashSet::new(),
            struct_reprs: HashMap::new(),
            extern_metadata: HashMap::new(),
        };

        let ffi_mod_id = model.register_builtin_module("incolith:ffi", "incolith:ffi");
        let ffi_export_scope = model.module(ffi_mod_id).unwrap().export_scope();
        let ffi_exports = model.prelude.register_ffi_virtual_module(
            &mut model.symbols,
            &mut model.types,
            ffi_mod_id,
            ffi_export_scope,
            options,
        );
        if let Some(ffi_mod) = model.module_mut(ffi_mod_id) {
            for (name, sym) in ffi_exports {
                ffi_mod.insert_export(name, sym);
            }
        }

        let core_mod_id = model.register_builtin_module("incolith_core", "incolith_core");
        let core_export_scope = model.module(core_mod_id).unwrap().export_scope();
        let core_exports = model.prelude.register_core_virtual_module(
            &mut model.symbols,
            core_mod_id,
            core_export_scope,
        );
        if let Some(core_mod) = model.module_mut(core_mod_id) {
            for (name, sym) in core_exports {
                core_mod.insert_export(name, sym);
            }
        }

        model
    }

    /// Registers a new module with fresh module and export scopes.
    ///
    /// The first registered module automatically becomes the entry module.
    pub fn add_module(&mut self, file_id: FileId, name: impl Into<String>) -> ModuleId {
        let module_id = ModuleId::new(self.modules.len() as u32);
        let root_scope = self.symbols.create_scope(
            ScopeKind::Module(module_id),
            Some(self.symbols.prelude_scope()),
        );
        let export_scope = self
            .symbols
            .create_scope(ScopeKind::ModuleExports(module_id), None);
        self.modules.push(ModuleSema::new(
            module_id,
            file_id,
            name,
            root_scope,
            export_scope,
        ));
        if self.entry_module.is_none() {
            self.entry_module = Some(module_id);
        }
        module_id
    }

    /// Registers a built-in virtual module (e.g. `"incolith:ffi"`) separately from user modules.
    pub fn register_builtin_module(
        &mut self,
        specifier: impl Into<String>,
        name: impl Into<String>,
    ) -> ModuleId {
        let specifier = specifier.into();
        if let Some(&existing) = self.builtin_modules.get(&specifier) {
            return existing;
        }
        let module_id = ModuleId::builtin(self.builtin_module_semas.len() as u32);
        let root_scope = self.symbols.create_scope(
            ScopeKind::Module(module_id),
            Some(self.symbols.prelude_scope()),
        );
        let export_scope = self
            .symbols
            .create_scope(ScopeKind::ModuleExports(module_id), None);
        self.builtin_module_semas.push(ModuleSema::new(
            module_id,
            FileId::DUMMY,
            name,
            root_scope,
            export_scope,
        ));
        self.builtin_modules.insert(specifier, module_id);
        module_id
    }

    /// Looks up a built-in virtual module ID by its import specifier.
    #[inline]
    pub fn builtin_module(&self, specifier: &str) -> Option<ModuleId> {
        self.builtin_modules.get(specifier).copied()
    }

    /// Sets the topological analysis order (`dependencies -> dependents`).
    #[inline]
    pub fn set_module_order(&mut self, order: Vec<ModuleId>) {
        self.module_order = order;
    }

    /// Returns modules in topological analysis order (`dependencies -> dependents`).
    #[inline]
    pub fn module_order(&self) -> &[ModuleId] {
        &self.module_order
    }

    /// Looks up a module side-table by its canonical name (checking user and built-in modules).
    pub fn module_by_name(&self, name: &str) -> Option<&ModuleSema> {
        self.modules
            .iter()
            .chain(self.builtin_module_semas.iter())
            .find(|m| m.name == name)
    }

    /// Records a resolved compile-time integer constant value for cross-module evaluation.
    #[inline]
    pub fn record_const_int(&mut self, sym: SymbolId, value: i128) {
        self.const_int_values.insert(sym, value);
    }

    /// Returns all recorded compile-time integer constant values across analyzed modules.
    #[inline]
    pub fn const_int_values(&self) -> &HashMap<SymbolId, i128> {
        &self.const_int_values
    }

    /// Sets the entry [`ModuleId`] explicitly.
    #[inline]
    pub fn set_entry_module(&mut self, module_id: ModuleId) {
        self.entry_module = Some(module_id);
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
        if let Some(idx) = id.builtin_index() {
            return self.builtin_module_semas.get(idx);
        }
        self.modules.get(id.as_usize())
    }

    /// Returns a mutable reference to the [`ModuleSema`] for `id`.
    #[inline]
    pub fn module_mut(&mut self, id: ModuleId) -> Option<&mut ModuleSema> {
        if id.is_dummy() || id.is_prelude() {
            return None;
        }
        if let Some(idx) = id.builtin_index() {
            return self.builtin_module_semas.get_mut(idx);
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
        let module = if let Some(idx) = id.builtin_index() {
            self.builtin_module_semas.get_mut(idx)?
        } else {
            self.modules.get_mut(id.as_usize())?
        };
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

    /// Records `#[repr(...)]` layout metadata for a `struct` symbol.
    #[inline]
    pub fn set_struct_repr(&mut self, sym: SymbolId, repr: StructRepr) {
        self.struct_reprs.insert(sym, repr);
    }

    /// Returns recorded [`StructRepr`] metadata for `sym`, if any.
    #[inline]
    pub fn struct_repr(&self, sym: SymbolId) -> Option<StructRepr> {
        self.struct_reprs.get(&sym).copied()
    }

    /// Returns all recorded [`StructRepr`] entries across analyzed modules.
    #[inline]
    pub fn struct_reprs(&self) -> &HashMap<SymbolId, StructRepr> {
        &self.struct_reprs
    }

    /// Records FFI linkage/ABI metadata for an `extern` declaration symbol.
    #[inline]
    pub fn set_extern_meta(&mut self, sym: SymbolId, meta: ExternMeta) {
        self.extern_metadata.insert(sym, meta);
    }

    /// Returns recorded [`ExternMeta`] metadata for `sym`, if any.
    #[inline]
    pub fn extern_meta(&self, sym: SymbolId) -> Option<&ExternMeta> {
        self.extern_metadata.get(&sym)
    }

    /// Returns all recorded [`ExternMeta`] entries across analyzed modules.
    #[inline]
    pub fn extern_metadata(&self) -> &HashMap<SymbolId, ExternMeta> {
        &self.extern_metadata
    }
}

impl Default for SemanticModel {
    fn default() -> Self {
        Self::new()
    }
}
