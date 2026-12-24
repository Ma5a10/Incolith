// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Symbol definitions, lexical scope hierarchy, and symbol table arena for `incolith_sema`.

use std::collections::HashMap;

use incolith_ast::{Accessibility, AccessorKind, Span};
use incolith_diag::FileId;

use crate::types::{PrimitiveTy, TyId};

/// Unique identifier for a compilation module.
///
/// User modules are assigned consecutive indices starting at `0`, while
/// [`ModuleId::PRELUDE`] reserves `u32::MAX - 1` so user module IDs directly index
/// `SemanticModel::modules`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ModuleId(pub u32);

impl ModuleId {
    /// Reserved module identifier owning built-in Prelude declarations.
    pub const PRELUDE: Self = Self(u32::MAX - 1);
    /// Starting high ID allocated downward for built-in virtual modules (e.g. `"incolith:ffi"`).
    pub const BUILTIN_BASE: u32 = u32::MAX - 2;
    /// Sentinel identifier for an unattached or synthetic module slot.
    pub const DUMMY: Self = Self(u32::MAX);

    /// Creates a [`ModuleId`] from a raw `u32` index.
    #[inline]
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    /// Creates a reserved [`ModuleId`] for the `idx`-th built-in virtual module.
    #[inline]
    pub const fn builtin(idx: u32) -> Self {
        Self(Self::BUILTIN_BASE - idx)
    }

    /// Returns the index into `SemanticModel::builtin_module_semas` if this is a built-in virtual module.
    #[inline]
    pub const fn builtin_index(self) -> Option<usize> {
        if self.0 <= Self::BUILTIN_BASE && self.0 > Self::BUILTIN_BASE - 1024 {
            Some((Self::BUILTIN_BASE - self.0) as usize)
        } else {
            None
        }
    }

    /// Returns the underlying `u32` value.
    #[inline]
    pub const fn as_u32(self) -> u32 {
        self.0
    }

    /// Returns the underlying index as `usize`.
    #[inline]
    pub const fn as_usize(self) -> usize {
        self.0 as usize
    }

    /// Returns `true` if this is [`ModuleId::PRELUDE`].
    #[inline]
    pub const fn is_prelude(self) -> bool {
        self.0 == Self::PRELUDE.0
    }

    /// Returns `true` if this is a built-in virtual module ID.
    #[inline]
    pub const fn is_builtin_virtual(self) -> bool {
        self.builtin_index().is_some()
    }

    /// Returns `true` if this is the sentinel [`ModuleId::DUMMY`].
    #[inline]
    pub const fn is_dummy(self) -> bool {
        self.0 == Self::DUMMY.0
    }
}

impl Default for ModuleId {
    #[inline]
    fn default() -> Self {
        Self::DUMMY
    }
}

/// Unique identifier for a declared symbol in [`SymbolTable`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SymbolId(pub u32);

impl SymbolId {
    /// Sentinel identifier for an unresolved or synthetic symbol slot.
    pub const DUMMY: Self = Self(u32::MAX);

    /// Creates a [`SymbolId`] from a raw `u32` index.
    #[inline]
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    /// Returns the underlying `u32` value.
    #[inline]
    pub const fn as_u32(self) -> u32 {
        self.0
    }

    /// Returns the underlying index as `usize`.
    #[inline]
    pub const fn as_usize(self) -> usize {
        self.0 as usize
    }

    /// Returns `true` if this is the sentinel [`SymbolId::DUMMY`].
    #[inline]
    pub const fn is_dummy(self) -> bool {
        self.0 == Self::DUMMY.0
    }
}

impl Default for SymbolId {
    #[inline]
    fn default() -> Self {
        Self::DUMMY
    }
}

/// Unique identifier for a lexical or member scope in [`SymbolTable`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ScopeId(pub u32);

impl ScopeId {
    /// Sentinel identifier for an unassigned scope slot.
    pub const DUMMY: Self = Self(u32::MAX);

    /// Creates a [`ScopeId`] from a raw `u32` index.
    #[inline]
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    /// Returns the underlying `u32` value.
    #[inline]
    pub const fn as_u32(self) -> u32 {
        self.0
    }

    /// Returns the underlying index as `usize`.
    #[inline]
    pub const fn as_usize(self) -> usize {
        self.0 as usize
    }

    /// Returns `true` if this is the sentinel [`ScopeId::DUMMY`].
    #[inline]
    pub const fn is_dummy(self) -> bool {
        self.0 == Self::DUMMY.0
    }
}

impl Default for ScopeId {
    #[inline]
    fn default() -> Self {
        Self::DUMMY
    }
}

/// Access visibility level for declarations and type members.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Visibility {
    /// Accessible everywhere (`public` or default class/struct member).
    Public,
    /// Accessible within the defining class and its subclasses (`protected`).
    Protected,
    /// Accessible only within the defining class/struct (`private` or `#ident`).
    Private,
    /// Accessible only within the defining module unless `export`ed.
    ModulePrivate,
}

impl Visibility {
    /// Maps an optional AST [`Accessibility`] modifier and `#private` flag to [`Visibility`].
    ///
    /// Class/struct members without an explicit modifier default to [`Visibility::Public`],
    /// while `#ident` members are always [`Visibility::Private`].
    #[inline]
    pub const fn from_ast_accessibility(
        acc: Option<Accessibility>,
        is_private_ident: bool,
    ) -> Self {
        if is_private_ident {
            return Self::Private;
        }
        match acc {
            Some(Accessibility::Public) | None => Self::Public,
            Some(Accessibility::Protected) => Self::Protected,
            Some(Accessibility::Private) => Self::Private,
        }
    }
}

/// Mutability and declaration form of a local or module variable binding.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BindingKind {
    Let,
    Const,
    Using,
    Param,
    RestParam,
}

/// Kind-specific semantic metadata for a [`Symbol`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SymbolKind {
    /// Local, module, or parameter variable binding.
    Variable {
        binding: BindingKind,
        is_global: bool,
    },
    /// Top-level, local, or `extern` function declaration.
    Function {
        is_async: bool,
        is_extern: bool,
        abi: Option<String>,
        type_params: Vec<SymbolId>,
        params: Vec<SymbolId>,
        body_scope: Option<ScopeId>,
    },
    /// Stack-allocated value-type `struct`.
    Struct {
        type_params: Vec<SymbolId>,
        member_scope: ScopeId,
        fields: Vec<SymbolId>,
        implements: Vec<TyId>,
        constructor: Option<SymbolId>,
    },
    /// Heap-allocated ORC-managed `class`.
    Class {
        type_params: Vec<SymbolId>,
        member_scope: ScopeId,
        base_class: Option<TyId>,
        implements: Vec<TyId>,
        constructor: Option<SymbolId>,
    },
    /// Structural `interface`.
    Interface {
        type_params: Vec<SymbolId>,
        member_scope: ScopeId,
        extends: Vec<TyId>,
        index_signatures: Vec<(PrimitiveTy, TyId)>,
    },
    /// Tagged union / ADT or numeric `enum`.
    Enum {
        type_params: Vec<SymbolId>,
        member_scope: ScopeId,
        tag_type: Option<PrimitiveTy>,
        is_numeric_only: bool,
    },
    /// Variant of an `enum` declaration.
    EnumVariant {
        parent_enum: SymbolId,
        variant_index: u32,
        payload_types: Vec<(Option<String>, TyId)>,
        discriminant: Option<i128>,
    },
    /// `type` alias declaration.
    TypeAlias {
        type_params: Vec<SymbolId>,
        target: Option<TyId>,
    },
    /// Field member of a `struct`, `class`, `interface`, or built-in type.
    Field {
        owner: SymbolId,
        is_static: bool,
        is_readonly: bool,
        is_optional: bool,
        is_private_ident: bool,
    },
    /// Method member of a `struct`, `class`, `interface`, `enum`, or built-in type.
    Method {
        owner: SymbolId,
        is_static: bool,
        is_async: bool,
        is_private_ident: bool,
        type_params: Vec<SymbolId>,
        params: Vec<SymbolId>,
        body_scope: Option<ScopeId>,
    },
    /// Constructor of a `struct` or `class`.
    Constructor {
        owner: SymbolId,
        params: Vec<SymbolId>,
        body_scope: Option<ScopeId>,
    },
    /// Unified `get`/`set` accessor slot bound in a class's `member_scope`.
    Accessor {
        owner: SymbolId,
        is_static: bool,
        is_private_ident: bool,
        getter: Option<SymbolId>,
        setter: Option<SymbolId>,
    },
    /// Individual getter or setter implementation referenced by [`SymbolKind::Accessor`].
    AccessorFunc {
        owner: SymbolId,
        accessor: SymbolId,
        kind: AccessorKind,
        is_static: bool,
        params: Vec<SymbolId>,
        body_scope: Option<ScopeId>,
    },
    /// Generic type parameter (`T` in `<T extends Bound>`).
    TypeParam {
        owner: SymbolId,
        index: u32,
        constraint: Option<TyId>,
        default: Option<TyId>,
    },
    /// External C global variable inside an `extern` block.
    ExternVar {
        abi: String,
        is_const: bool,
        link_name: Option<String>,
    },
    /// Namespace binding produced by `import * as Ns from "..."`.
    ModuleNamespace {
        target_module: ModuleId,
        export_scope: ScopeId,
    },
}

/// Entry stored in [`SymbolTable`] representing a declared entity.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Symbol {
    pub id: SymbolId,
    pub name: String,
    pub kind: SymbolKind,
    pub module_id: ModuleId,
    pub file_id: FileId,
    pub span: Span,
    pub scope_id: ScopeId,
    pub visibility: Visibility,
    pub is_exported: bool,
    pub is_builtin: bool,
    pub ty: Option<TyId>,
}

impl Symbol {
    /// Constructs a new [`Symbol`] with `SymbolId::DUMMY` and `ScopeId::DUMMY` prior to table insertion.
    pub fn new(
        name: impl Into<String>,
        kind: SymbolKind,
        module_id: ModuleId,
        file_id: FileId,
        span: Span,
        visibility: Visibility,
    ) -> Self {
        Self {
            id: SymbolId::DUMMY,
            name: name.into(),
            kind,
            module_id,
            file_id,
            span,
            scope_id: ScopeId::DUMMY,
            visibility,
            is_exported: false,
            is_builtin: module_id.is_prelude(),
            ty: None,
        }
    }

    /// Attaches a resolved semantic type [`TyId`] to this symbol.
    #[inline]
    pub const fn with_ty(mut self, ty: TyId) -> Self {
        self.ty = Some(ty);
        self
    }

    /// Marks whether this symbol is exported from its module.
    #[inline]
    pub const fn with_exported(mut self, is_exported: bool) -> Self {
        self.is_exported = is_exported;
        self
    }

    /// Marks whether this symbol is a built-in Prelude definition.
    #[inline]
    pub const fn with_builtin(mut self, is_builtin: bool) -> Self {
        self.is_builtin = is_builtin;
        self
    }
}

/// Classification of a lexical or member [`Scope`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ScopeKind {
    /// Root built-in Prelude scope.
    Prelude,
    /// Top-level scope of a compilation module.
    Module(ModuleId),
    /// Public export surface scope of a compilation module (no parent).
    ModuleExports(ModuleId),
    /// Member scope of a `struct`, `class`, `interface`, or `enum`.
    Type(SymbolId),
    /// Function/method/constructor/accessor scope holding parameters and top-level body bindings.
    Function(SymbolId),
    /// Lexical block `{ ... }`.
    Block,
    /// Loop statement scope (`for`, `while`, `do..while`).
    Loop,
    /// `switch` case arm scope holding pattern bindings.
    SwitchArm,
}

/// Lexical or member scope storing a single unified namespace (`name -> SymbolId`).
#[derive(Debug, Clone)]
pub struct Scope {
    pub id: ScopeId,
    pub kind: ScopeKind,
    pub parent: Option<ScopeId>,
    bindings: HashMap<String, SymbolId>,
}

impl Scope {
    /// Returns an immutable view of all bindings declared directly in this scope.
    #[inline]
    pub fn bindings(&self) -> &HashMap<String, SymbolId> {
        &self.bindings
    }
}

/// Error returned when inserting a duplicate binding into the same [`Scope`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DuplicateBindingError {
    pub name: String,
    pub existing: SymbolId,
}

/// Arena storing all symbols and lexical scopes across analyzed modules.
#[derive(Debug, Clone)]
pub struct SymbolTable {
    symbols: Vec<Symbol>,
    scopes: Vec<Scope>,
    prelude_scope: ScopeId,
}

impl SymbolTable {
    /// Creates a new [`SymbolTable`] initialized with the root [`ScopeKind::Prelude`] scope.
    pub fn new() -> Self {
        let prelude_scope = ScopeId::new(0);
        let root = Scope {
            id: prelude_scope,
            kind: ScopeKind::Prelude,
            parent: None,
            bindings: HashMap::new(),
        };
        Self {
            symbols: Vec::new(),
            scopes: vec![root],
            prelude_scope,
        }
    }

    /// Returns the root [`ScopeKind::Prelude`] scope ID.
    #[inline]
    pub const fn prelude_scope(&self) -> ScopeId {
        self.prelude_scope
    }

    /// Creates a new scope with `kind` and optional `parent`.
    pub fn create_scope(&mut self, kind: ScopeKind, parent: Option<ScopeId>) -> ScopeId {
        let id = ScopeId::new(self.scopes.len() as u32);
        self.scopes.push(Scope {
            id,
            kind,
            parent,
            bindings: HashMap::new(),
        });
        id
    }

    /// Declares `symbol` in `scope_id`, failing if `symbol.name` is already bound in `scope_id`.
    ///
    /// On collision, the existing binding in `scope_id` is preserved unchanged.
    pub fn declare(
        &mut self,
        scope_id: ScopeId,
        mut symbol: Symbol,
    ) -> Result<SymbolId, DuplicateBindingError> {
        if let Some(&existing) = self.scopes[scope_id.as_usize()].bindings.get(&symbol.name) {
            return Err(DuplicateBindingError {
                name: symbol.name,
                existing,
            });
        }

        let id = SymbolId::new(self.symbols.len() as u32);
        symbol.id = id;
        symbol.scope_id = scope_id;
        let name = symbol.name.clone();
        self.symbols.push(symbol);
        self.scopes[scope_id.as_usize()].bindings.insert(name, id);
        Ok(id)
    }

    /// Inserts `symbol` into the symbol arena without registering its name in any scope map.
    ///
    /// Used for constructors, individual getter/setter bodies, and built-in internal descriptors.
    pub fn declare_unbound(&mut self, mut symbol: Symbol) -> SymbolId {
        let id = SymbolId::new(self.symbols.len() as u32);
        symbol.id = id;
        self.symbols.push(symbol);
        id
    }

    /// Binds an already-allocated `sym_id` under `name` inside `scope_id`.
    ///
    /// Fails without overwriting if `name` is already bound in `scope_id`.
    pub fn bind_existing(
        &mut self,
        scope_id: ScopeId,
        name: impl Into<String>,
        sym_id: SymbolId,
    ) -> Result<(), DuplicateBindingError> {
        let name = name.into();
        let bindings = &mut self.scopes[scope_id.as_usize()].bindings;
        if let Some(&existing) = bindings.get(&name) {
            return Err(DuplicateBindingError { name, existing });
        }
        bindings.insert(name, sym_id);
        Ok(())
    }

    /// Declares or pairs a `get`/`set` accessor member on a class `member_scope`.
    ///
    /// Returns `(accessor_slot_id, accessor_func_id)` on success. A `get x` and `set x` with
    /// matching `is_static` share a single [`SymbolKind::Accessor`] slot in `class_scope`,
    /// while duplicate getters/setters, static/instance mismatches, or collisions with fields
    /// or methods return [`DuplicateBindingError`].
    #[allow(clippy::too_many_arguments)]
    pub fn declare_accessor(
        &mut self,
        class_scope: ScopeId,
        owner: SymbolId,
        name: String,
        kind: AccessorKind,
        is_static: bool,
        is_private_ident: bool,
        visibility: Visibility,
        mut func_symbol: Symbol,
    ) -> Result<(SymbolId, SymbolId), DuplicateBindingError> {
        if let Some(&existing) = self.scopes[class_scope.as_usize()].bindings.get(&name) {
            let can_pair = match &self.symbols[existing.as_usize()].kind {
                SymbolKind::Accessor {
                    is_static: existing_static,
                    getter,
                    setter,
                    ..
                } if *existing_static == is_static => match kind {
                    AccessorKind::Get => getter.is_none(),
                    AccessorKind::Set => setter.is_none(),
                },
                _ => false,
            };

            if !can_pair {
                return Err(DuplicateBindingError { name, existing });
            }

            func_symbol.scope_id = class_scope;
            if let SymbolKind::AccessorFunc { accessor, .. } = &mut func_symbol.kind {
                *accessor = existing;
            }
            let func_id = self.declare_unbound(func_symbol);

            if let SymbolKind::Accessor { getter, setter, .. } =
                &mut self.symbols[existing.as_usize()].kind
            {
                match kind {
                    AccessorKind::Get => *getter = Some(func_id),
                    AccessorKind::Set => *setter = Some(func_id),
                }
            }
            return Ok((existing, func_id));
        }

        let module_id = func_symbol.module_id;
        let file_id = func_symbol.file_id;
        let span = func_symbol.span;
        let is_builtin = func_symbol.is_builtin;
        let accessor_ty = if kind == AccessorKind::Get {
            func_symbol.ty
        } else {
            None
        };

        let mut accessor_sym = Symbol::new(
            name,
            SymbolKind::Accessor {
                owner,
                is_static,
                is_private_ident,
                getter: None,
                setter: None,
            },
            module_id,
            file_id,
            span,
            visibility,
        )
        .with_builtin(is_builtin);
        accessor_sym.ty = accessor_ty;

        let accessor_id = self.declare(class_scope, accessor_sym)?;

        func_symbol.scope_id = class_scope;
        if let SymbolKind::AccessorFunc { accessor, .. } = &mut func_symbol.kind {
            *accessor = accessor_id;
        }
        let func_id = self.declare_unbound(func_symbol);

        if let SymbolKind::Accessor { getter, setter, .. } =
            &mut self.symbols[accessor_id.as_usize()].kind
        {
            match kind {
                AccessorKind::Get => *getter = Some(func_id),
                AccessorKind::Set => *setter = Some(func_id),
            }
        }

        Ok((accessor_id, func_id))
    }

    /// Resolves `name` by walking outward from `start_scope` through parent scopes.
    pub fn lookup(&self, start_scope: ScopeId, name: &str) -> Option<SymbolId> {
        let mut cursor = Some(start_scope);
        while let Some(scope_id) = cursor {
            let scope = &self.scopes[scope_id.as_usize()];
            if let Some(&sym_id) = scope.bindings.get(name) {
                return Some(sym_id);
            }
            cursor = scope.parent;
        }
        None
    }

    /// Resolves `name` strictly within `scope_id` without traversing parent scopes.
    #[inline]
    pub fn lookup_local(&self, scope_id: ScopeId, name: &str) -> Option<SymbolId> {
        self.scopes[scope_id.as_usize()].bindings.get(name).copied()
    }

    /// Looks up a member `name` declared directly on nominal type `type_sym`.
    ///
    /// Note: `#private` members are stored under their `#name` key (from `PrivateIdent::as_str()`),
    /// keeping them distinct from public `name` members in the same `member_scope`.
    pub fn lookup_member(&self, type_sym: SymbolId, name: &str) -> Option<SymbolId> {
        let member_scope = match &self.symbols[type_sym.as_usize()].kind {
            SymbolKind::Struct { member_scope, .. }
            | SymbolKind::Class { member_scope, .. }
            | SymbolKind::Interface { member_scope, .. }
            | SymbolKind::Enum { member_scope, .. } => *member_scope,
            _ => return None,
        };
        self.lookup_local(member_scope, name)
    }

    /// Returns an immutable reference to symbol `id`.
    #[inline]
    pub fn get(&self, id: SymbolId) -> &Symbol {
        &self.symbols[id.as_usize()]
    }

    /// Returns a mutable reference to symbol `id`.
    #[inline]
    pub fn get_mut(&mut self, id: SymbolId) -> &mut Symbol {
        &mut self.symbols[id.as_usize()]
    }

    /// Returns an immutable reference to scope `id`.
    #[inline]
    pub fn scope(&self, id: ScopeId) -> &Scope {
        &self.scopes[id.as_usize()]
    }

    /// Returns a mutable reference to scope `id`.
    #[inline]
    pub fn scope_mut(&mut self, id: ScopeId) -> &mut Scope {
        &mut self.scopes[id.as_usize()]
    }

    /// Returns `true` if `scope` equals `ancestor` or descends from `ancestor` via parent links.
    pub fn is_scope_descendant(&self, scope: ScopeId, ancestor: ScopeId) -> bool {
        if scope.is_dummy() || ancestor.is_dummy() {
            return false;
        }
        let mut cursor = Some(scope);
        while let Some(id) = cursor {
            if id == ancestor {
                return true;
            }
            cursor = self.scopes.get(id.as_usize()).and_then(|s| s.parent);
        }
        false
    }

    /// Returns the total number of allocated symbols.
    #[inline]
    pub fn symbol_count(&self) -> usize {
        self.symbols.len()
    }

    /// Returns the total number of allocated scopes.
    #[inline]
    pub fn scope_count(&self) -> usize {
        self.scopes.len()
    }
}

impl Default for SymbolTable {
    fn default() -> Self {
        Self::new()
    }
}
