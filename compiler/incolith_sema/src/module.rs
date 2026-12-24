// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Multi-file module resolution, dependency graph construction, topological sorting,
//! and ES Modules-style `import`/`export` binding for `incolith_sema`.

use std::collections::HashMap;
use std::sync::Arc;

use incolith_ast::{ExportKind, ImportClause, ImportSpecifier, Program, SourceElement, Span};
use incolith_diag::{DiagnosticBag, FileId};

use crate::diagnostic;
use crate::model::SemanticModel;
use crate::symbol::{ModuleId, Symbol, SymbolId, SymbolKind, Visibility};

/// Result returned by a [`ModuleResolver`] for an import or re-export specifier.
#[derive(Debug, Clone)]
pub struct ResolvedModule {
    /// Canonical unique module identifier (e.g., normalized workspace-relative path).
    pub canonical_id: String,
    /// Diagnostic [`FileId`] associated with this module's source text.
    pub file_id: FileId,
    /// Parsed AST shared zero-copy across resolver caches and semantic analysis.
    pub program: Arc<Program>,
}

impl ResolvedModule {
    /// Constructs a new [`ResolvedModule`] entry.
    pub fn new(canonical_id: impl Into<String>, file_id: FileId, program: Arc<Program>) -> Self {
        Self {
            canonical_id: canonical_id.into(),
            file_id,
            program,
        }
    }
}

/// Abstract module loader supplying parsed ASTs for external `import` and re-export specifiers.
pub trait ModuleResolver {
    /// Resolves `specifier` imported from module `from_module`.
    fn resolve(&mut self, from_module: &str, specifier: &str) -> Result<ResolvedModule, String>;
}

/// Default single-file resolver that rejects all non-builtin external module specifiers.
#[derive(Debug, Default, Clone, Copy)]
pub struct NullModuleResolver;

impl ModuleResolver for NullModuleResolver {
    /// Always fails with a message indicating single-file mode has no external module resolver.
    fn resolve(&mut self, _from_module: &str, _specifier: &str) -> Result<ResolvedModule, String> {
        Err("no module resolver is configured in single-file analysis mode".to_string())
    }
}

/// In-memory [`ModuleResolver`] suitable for unit tests and embedded compiler drivers.
#[derive(Debug, Default, Clone)]
pub struct InMemoryModuleResolver {
    modules: HashMap<String, ResolvedModule>,
}

impl InMemoryModuleResolver {
    /// Creates an empty [`InMemoryModuleResolver`].
    pub fn new() -> Self {
        Self {
            modules: HashMap::new(),
        }
    }

    /// Registers a parsed module under `canonical_id` (normalized with forward slashes).
    pub fn add_module(
        &mut self,
        canonical_id: impl Into<String>,
        file_id: FileId,
        program: Arc<Program>,
    ) {
        let key = normalize_module_path(&canonical_id.into());
        self.modules
            .insert(key.clone(), ResolvedModule::new(key, file_id, program));
    }

    /// Registers an owned [`Program`] by wrapping it in an [`Arc`].
    pub fn add_owned_module(
        &mut self,
        canonical_id: impl Into<String>,
        file_id: FileId,
        program: Program,
    ) {
        self.add_module(canonical_id, file_id, Arc::new(program));
    }

    /// Looks up a candidate normalized key in the in-memory table.
    fn try_lookup(&self, candidate: &str) -> Option<ResolvedModule> {
        self.modules.get(candidate).cloned()
    }
}

impl ModuleResolver for InMemoryModuleResolver {
    /// Resolves `specifier` by exact key or relative path normalization (with `.inh` / `index.inh` fallback).
    fn resolve(&mut self, from_module: &str, specifier: &str) -> Result<ResolvedModule, String> {
        let raw = specifier.replace('\\', "/");
        if let Some(hit) = self.try_lookup(&raw) {
            return Ok(hit);
        }

        let normalized = normalize_module_path(&raw);
        if let Some(hit) = self.try_lookup(&normalized) {
            return Ok(hit);
        }

        if raw.starts_with("./") || raw.starts_with("../") {
            let base_dir = parent_dir(from_module);
            let joined = if base_dir.is_empty() {
                normalize_module_path(&raw)
            } else {
                normalize_module_path(&format!("{}/{}", base_dir, raw))
            };

            let candidates = [
                joined.clone(),
                format!("{}.inh", joined),
                format!("{}/index.inh", joined),
                format!("./{}", joined),
                format!("./{}.inh", joined),
                format!("./{}/index.inh", joined),
            ];
            for candidate in &candidates {
                if let Some(hit) = self.try_lookup(candidate) {
                    return Ok(hit);
                }
            }
        } else if !raw.ends_with(".inh") {
            if let Some(hit) = self.try_lookup(&format!("{}.inh", normalized)) {
                return Ok(hit);
            }
            if let Some(hit) = self.try_lookup(&format!("{}/index.inh", normalized)) {
                return Ok(hit);
            }
        }

        Err(format!(
            "module `{}` not found (imported from `{}`)",
            specifier, from_module
        ))
    }
}

/// Normalizes a module path by replacing backslashes and resolving `.` and `..` segments.
fn normalize_module_path(path: &str) -> String {
    let replaced = path.replace('\\', "/");
    let mut parts: Vec<&str> = Vec::new();
    for seg in replaced.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                if let Some(last) = parts.last() {
                    if *last != ".." {
                        parts.pop();
                        continue;
                    }
                }
                parts.push("..");
            }
            other => parts.push(other),
        }
    }
    parts.join("/")
}

/// Extracts the parent directory prefix of a normalized module path.
fn parent_dir(path: &str) -> String {
    let norm = normalize_module_path(path);
    match norm.rfind('/') {
        Some(idx) => norm[..idx].to_string(),
        None => String::new(),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VisitState {
    Visiting,
    Visited,
}

/// Metadata and AST retained for each loaded user module in the dependency graph.
#[derive(Debug, Clone)]
pub(crate) struct LoadedModule {
    pub module_id: ModuleId,
    pub canonical_id: String,
    pub file_id: FileId,
    pub program: Arc<Program>,
    pub resolved_specifiers: HashMap<Span, ModuleId>,
}

/// Complete dependency graph and topological analysis order produced prior to Pass 1.
#[derive(Debug, Default)]
pub(crate) struct LoadedModuleGraph {
    pub modules: HashMap<ModuleId, LoadedModule>,
    pub topo_order: Vec<ModuleId>,
}

/// Loads the transitive module dependency graph starting from the entry module and computes
/// a dependency-first topological order while rejecting all cyclic imports (`E5002`).
pub(crate) fn load_module_graph(
    model: &mut SemanticModel,
    diagnostics: &mut DiagnosticBag,
    entry_canonical_id: impl Into<String>,
    entry_file_id: FileId,
    entry_program: Arc<Program>,
    resolver: &mut impl ModuleResolver,
) -> LoadedModuleGraph {
    let entry_raw = entry_canonical_id.into();
    let entry_key = if entry_raw.starts_with('<') {
        entry_raw.clone()
    } else {
        normalize_module_path(&entry_raw)
    };
    let entry_id = model.add_module(entry_file_id, entry_key.clone());
    model.set_entry_module(entry_id);

    let mut loader = GraphLoader {
        model,
        diagnostics,
        resolver,
        canonical_to_id: HashMap::new(),
        loaded: HashMap::new(),
        visit_states: HashMap::new(),
        dfs_stack: Vec::new(),
        topo_order: Vec::new(),
    };
    loader.canonical_to_id.insert(entry_key.clone(), entry_id);
    loader.loaded.insert(
        entry_id,
        LoadedModule {
            module_id: entry_id,
            canonical_id: entry_key.clone(),
            file_id: entry_file_id,
            program: entry_program,
            resolved_specifiers: HashMap::new(),
        },
    );

    loader.visit(entry_id);
    let topo_order = loader.topo_order;
    let modules = loader.loaded;
    model.set_module_order(topo_order.clone());

    LoadedModuleGraph {
        modules,
        topo_order,
    }
}

struct GraphLoader<'a, R: ModuleResolver> {
    model: &'a mut SemanticModel,
    diagnostics: &'a mut DiagnosticBag,
    resolver: &'a mut R,
    canonical_to_id: HashMap<String, ModuleId>,
    loaded: HashMap<ModuleId, LoadedModule>,
    visit_states: HashMap<ModuleId, VisitState>,
    dfs_stack: Vec<(ModuleId, String)>,
    topo_order: Vec<ModuleId>,
}

impl<'a, R: ModuleResolver> GraphLoader<'a, R> {
    /// Performs 3-color DFS over direct imports and re-exports, recording post-order topology.
    fn visit(&mut self, mod_id: ModuleId) {
        let Some(cur) = self.loaded.get(&mod_id) else {
            return;
        };
        let cur_canonical = cur.canonical_id.clone();
        let cur_file_id = cur.file_id;
        let program = Arc::clone(&cur.program);

        self.visit_states.insert(mod_id, VisitState::Visiting);
        self.dfs_stack.push((mod_id, cur_canonical.clone()));

        // Collect all external specifiers referenced by `import` and `export { ... } from "..."`.
        let mut edges: Vec<(Span, String)> = Vec::new();
        for elem in &program.elements {
            match elem {
                SourceElement::Import(imp) => {
                    edges.push((imp.source.span, imp.source.value.clone()));
                }
                SourceElement::Export(exp) => {
                    if let ExportKind::Named {
                        source: Some(src), ..
                    } = &exp.kind
                    {
                        edges.push((src.span, src.value.clone()));
                    }
                }
                SourceElement::Decl(_) | SourceElement::Stmt(_) => {}
            }
        }

        for (span, specifier) in edges {
            // Built-in virtual modules (e.g. `"incolith:ffi"`) bypass the external resolver.
            if let Some(builtin_id) = self.model.builtin_module(&specifier) {
                if let Some(loaded_mod) = self.loaded.get_mut(&mod_id) {
                    loaded_mod.resolved_specifiers.insert(span, builtin_id);
                }
                if let Some(mod_sema) = self.model.module_mut(mod_id) {
                    mod_sema.add_import(builtin_id);
                }
                continue;
            }

            let resolved = match self.resolver.resolve(&cur_canonical, &specifier) {
                Ok(r) => r,
                Err(reason) => {
                    self.diagnostics.push(diagnostic::module_not_found(
                        cur_file_id,
                        span,
                        &specifier,
                        &reason,
                    ));
                    continue;
                }
            };

            let dep_key = if resolved.canonical_id.starts_with('<') {
                resolved.canonical_id.clone()
            } else {
                normalize_module_path(&resolved.canonical_id)
            };

            let dep_id = if let Some(&existing_id) = self.canonical_to_id.get(&dep_key) {
                existing_id
            } else {
                let new_id = self.model.add_module(resolved.file_id, dep_key.clone());
                self.canonical_to_id.insert(dep_key.clone(), new_id);
                self.loaded.insert(
                    new_id,
                    LoadedModule {
                        module_id: new_id,
                        canonical_id: dep_key.clone(),
                        file_id: resolved.file_id,
                        program: resolved.program,
                        resolved_specifiers: HashMap::new(),
                    },
                );
                new_id
            };

            // Reject self-imports and all multi-module cycles to guarantee deterministic init order.
            if self.visit_states.get(&dep_id) == Some(&VisitState::Visiting) {
                let cycle_desc = format_cycle(&self.dfs_stack, dep_id, &dep_key);
                self.diagnostics.push(diagnostic::cyclic_module_dependency(
                    cur_file_id,
                    span,
                    &cycle_desc,
                ));
                continue;
            }

            if let Some(loaded_mod) = self.loaded.get_mut(&mod_id) {
                loaded_mod.resolved_specifiers.insert(span, dep_id);
            }
            if let Some(mod_sema) = self.model.module_mut(mod_id) {
                mod_sema.add_import(dep_id);
            }

            if !self.visit_states.contains_key(&dep_id) {
                self.visit(dep_id);
            }
        }

        self.dfs_stack.pop();
        self.visit_states.insert(mod_id, VisitState::Visited);
        self.topo_order.push(mod_id);
    }
}

/// Formats a human-readable import cycle path starting and ending at `target_id`.
fn format_cycle(stack: &[(ModuleId, String)], target_id: ModuleId, target_name: &str) -> String {
    let start_idx = stack
        .iter()
        .position(|(id, _)| *id == target_id)
        .unwrap_or(0);
    let mut parts: Vec<&str> = stack[start_idx..].iter().map(|(_, s)| s.as_str()).collect();
    parts.push(target_name);
    parts.join(" -> ")
}

/// Binds all `import` declarations of `mod_id` into its root scope from already-analyzed dependencies.
pub(crate) fn bind_imports_for_module(
    model: &mut SemanticModel,
    diagnostics: &mut DiagnosticBag,
    loaded: &LoadedModule,
) {
    let cur_id = loaded.module_id;
    let cur_file_id = loaded.file_id;
    let Some(cur_root_scope) = model.module(cur_id).map(|m| m.root_scope) else {
        return;
    };

    for elem in &loaded.program.elements {
        let SourceElement::Import(imp) = elem else {
            continue;
        };
        let Some(clause) = &imp.clause else {
            // Side-effect import `import "./init";` introduces no local bindings.
            continue;
        };
        let Some(&target_id) = loaded.resolved_specifiers.get(&imp.source.span) else {
            // Resolution error or cycle was already reported during graph loading.
            continue;
        };

        let Some((target_export_scope, target_default, target_exports)) = model
            .module(target_id)
            .map(|m| (m.export_scope(), m.default_export(), m.exports().clone()))
        else {
            continue;
        };

        match clause {
            ImportClause::Named(specs) => {
                for spec in specs {
                    bind_named_import(
                        model,
                        diagnostics,
                        cur_id,
                        cur_file_id,
                        cur_root_scope,
                        &imp.source.value,
                        &target_exports,
                        spec,
                    );
                }
            }
            ImportClause::Namespace(ns_ident) => {
                let ns_sym = Symbol::new(
                    ns_ident.as_str(),
                    SymbolKind::ModuleNamespace {
                        target_module: target_id,
                        export_scope: target_export_scope,
                    },
                    cur_id,
                    cur_file_id,
                    ns_ident.span,
                    Visibility::ModulePrivate,
                );
                match model.symbols.declare(cur_root_scope, ns_sym) {
                    Ok(sym_id) => {
                        if let Some(m) = model.module_mut(cur_id) {
                            m.set_span_symbol(ns_ident.span, sym_id);
                        }
                    }
                    Err(err) => {
                        let prev = model.symbols.get(err.existing);
                        diagnostics.push(diagnostic::duplicate_definition(
                            cur_file_id,
                            ns_ident.span,
                            ns_ident.as_str(),
                            prev.file_id,
                            prev.span,
                        ));
                    }
                }
            }
            ImportClause::Default {
                default_name,
                named,
            } => {
                match target_default {
                    Some(def_sym) => {
                        match model.symbols.bind_existing(
                            cur_root_scope,
                            default_name.as_str(),
                            def_sym,
                        ) {
                            Ok(()) => {
                                if let Some(m) = model.module_mut(cur_id) {
                                    m.set_span_symbol(default_name.span, def_sym);
                                    m.mark_imported_binding(def_sym);
                                }
                            }
                            Err(err) => {
                                let prev = model.symbols.get(err.existing);
                                diagnostics.push(diagnostic::duplicate_definition(
                                    cur_file_id,
                                    default_name.span,
                                    default_name.as_str(),
                                    prev.file_id,
                                    prev.span,
                                ));
                            }
                        }
                    }
                    None => {
                        diagnostics.push(diagnostic::missing_default_export(
                            cur_file_id,
                            default_name.span,
                            &imp.source.value,
                        ));
                    }
                }
                for spec in named {
                    bind_named_import(
                        model,
                        diagnostics,
                        cur_id,
                        cur_file_id,
                        cur_root_scope,
                        &imp.source.value,
                        &target_exports,
                        spec,
                    );
                }
            }
        }
    }
}

/// Binds a single named import specifier (`Foo` or `Bar as Baz`) into `cur_root_scope`.
#[allow(clippy::too_many_arguments)]
fn bind_named_import(
    model: &mut SemanticModel,
    diagnostics: &mut DiagnosticBag,
    cur_id: ModuleId,
    cur_file_id: FileId,
    cur_root_scope: crate::symbol::ScopeId,
    module_specifier: &str,
    target_exports: &HashMap<String, SymbolId>,
    spec: &ImportSpecifier,
) {
    let Some(&sym_id) = target_exports.get(spec.name.as_str()) else {
        diagnostics.push(diagnostic::unresolved_import_from_module(
            cur_file_id,
            spec.name.span,
            spec.name.as_str(),
            module_specifier,
        ));
        return;
    };

    let local_ident = spec.alias.as_ref().unwrap_or(&spec.name);
    match model
        .symbols
        .bind_existing(cur_root_scope, local_ident.as_str(), sym_id)
    {
        Ok(()) => {
            if let Some(m) = model.module_mut(cur_id) {
                m.set_span_symbol(local_ident.span, sym_id);
                if spec.alias.is_some() {
                    m.set_span_symbol(spec.name.span, sym_id);
                }
                m.mark_imported_binding(sym_id);
            }
        }
        Err(err) => {
            let prev = model.symbols.get(err.existing);
            diagnostics.push(diagnostic::duplicate_definition(
                cur_file_id,
                local_ident.span,
                local_ident.as_str(),
                prev.file_id,
                prev.span,
            ));
        }
    }
}

/// Resolves and populates `export` entries (declarations, local lists, and re-exports) for `mod_id`.
pub(crate) fn finalize_module_exports(
    model: &mut SemanticModel,
    diagnostics: &mut DiagnosticBag,
    loaded: &LoadedModule,
) {
    let cur_id = loaded.module_id;
    let cur_file_id = loaded.file_id;
    let Some((cur_root_scope, cur_export_scope)) = model
        .module(cur_id)
        .map(|m| (m.root_scope, m.export_scope()))
    else {
        return;
    };

    let mut exported_spans: HashMap<String, Span> = HashMap::new();

    // 1. Register all symbols declared directly with `export <Decl>`.
    let direct_exports: Vec<(String, SymbolId, Span)> = model
        .symbols
        .scope(cur_root_scope)
        .bindings()
        .iter()
        .filter_map(|(name, &sym_id)| {
            let sym = model.symbols.get(sym_id);
            if sym.module_id == cur_id && sym.is_exported {
                Some((name.clone(), sym_id, sym.span))
            } else {
                None
            }
        })
        .collect();
    let mut direct_exports_sorted = direct_exports;
    direct_exports_sorted.sort_by_key(|(_, sym_id, _)| *sym_id);

    for (name, sym_id, span) in direct_exports_sorted {
        register_export_entry(
            model,
            diagnostics,
            cur_id,
            cur_file_id,
            cur_export_scope,
            &mut exported_spans,
            &name,
            sym_id,
            span,
        );
    }

    // 2. Register local `export { ... }` and remote re-export `export { ... } from "..."` lists.
    let mut seen_default: Option<Span> = None;
    for elem in &loaded.program.elements {
        let SourceElement::Export(exp) = elem else {
            continue;
        };
        match &exp.kind {
            ExportKind::Decl(_) => {}
            ExportKind::Default(_) => {
                if let Some(prev_span) = seen_default {
                    diagnostics.push(diagnostic::duplicate_definition(
                        cur_file_id,
                        exp.span,
                        "default",
                        cur_file_id,
                        prev_span,
                    ));
                } else {
                    seen_default = Some(exp.span);
                }
            }
            ExportKind::Named {
                specifiers,
                source: None,
            } => {
                for spec in specifiers {
                    let export_as = spec.alias.as_ref().unwrap_or(&spec.name);
                    if let Some(sym_id) = model
                        .symbols
                        .lookup_local(cur_root_scope, spec.name.as_str())
                    {
                        // Do not flip `is_exported` on symbols imported from another module.
                        if model.symbols.get(sym_id).module_id == cur_id {
                            model.symbols.get_mut(sym_id).is_exported = true;
                        }
                        if let Some(m) = model.module_mut(cur_id) {
                            m.set_span_symbol(spec.name.span, sym_id);
                        }
                        register_export_entry(
                            model,
                            diagnostics,
                            cur_id,
                            cur_file_id,
                            cur_export_scope,
                            &mut exported_spans,
                            export_as.as_str(),
                            sym_id,
                            export_as.span,
                        );
                    } else {
                        diagnostics.push(diagnostic::unresolved_import_export(
                            cur_file_id,
                            spec.name.span,
                            spec.name.as_str(),
                        ));
                    }
                }
            }
            ExportKind::Named {
                specifiers,
                source: Some(src),
            } => {
                let Some(&target_id) = loaded.resolved_specifiers.get(&src.span) else {
                    continue;
                };
                let Some(target_exports) = model.module(target_id).map(|m| m.exports().clone())
                else {
                    continue;
                };
                for spec in specifiers {
                    let export_as = spec.alias.as_ref().unwrap_or(&spec.name);
                    let Some(&sym_id) = target_exports.get(spec.name.as_str()) else {
                        diagnostics.push(diagnostic::unresolved_import_from_module(
                            cur_file_id,
                            spec.name.span,
                            spec.name.as_str(),
                            &src.value,
                        ));
                        continue;
                    };
                    if let Some(m) = model.module_mut(cur_id) {
                        m.set_span_symbol(spec.name.span, sym_id);
                    }
                    register_export_entry(
                        model,
                        diagnostics,
                        cur_id,
                        cur_file_id,
                        cur_export_scope,
                        &mut exported_spans,
                        export_as.as_str(),
                        sym_id,
                        export_as.span,
                    );
                }
            }
        }
    }
}

/// Inserts a single exported name into both `ModuleSema::exports` and `export_scope`, checking duplicates.
#[allow(clippy::too_many_arguments)]
fn register_export_entry(
    model: &mut SemanticModel,
    diagnostics: &mut DiagnosticBag,
    cur_id: ModuleId,
    cur_file_id: FileId,
    cur_export_scope: crate::symbol::ScopeId,
    exported_spans: &mut HashMap<String, Span>,
    export_name: &str,
    sym_id: SymbolId,
    span: Span,
) {
    if let Some(&prev_span) = exported_spans.get(export_name) {
        diagnostics.push(diagnostic::duplicate_definition(
            cur_file_id,
            span,
            export_name,
            cur_file_id,
            prev_span,
        ));
        return;
    }
    exported_spans.insert(export_name.to_string(), span);
    let _ = model
        .symbols
        .bind_existing(cur_export_scope, export_name, sym_id);
    if let Some(m) = model.module_mut(cur_id) {
        m.insert_export(export_name, sym_id);
    }
}
