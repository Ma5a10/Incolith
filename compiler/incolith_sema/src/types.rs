// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Internal normalized type representation and type interner for `incolith_sema`.

use std::collections::HashMap;
use std::fmt;

use incolith_ast::PredefinedType;

use crate::symbol::{SymbolId, SymbolTable};

/// Interned identifier for a normalized semantic type stored in [`TypeInterner`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TyId(pub u32);

impl TyId {
    /// Sentinel identifier for an uninitialized or invalid type slot.
    pub const DUMMY: Self = Self(u32::MAX);

    /// Creates a [`TyId`] from a raw `u32` index.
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

    /// Returns `true` if this is the sentinel [`TyId::DUMMY`].
    #[inline]
    pub const fn is_dummy(self) -> bool {
        self.0 == Self::DUMMY.0
    }
}

impl Default for TyId {
    #[inline]
    fn default() -> Self {
        Self::DUMMY
    }
}

/// Identifier for a type or integer-literal inference variable within a local inference scope.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InferVarId(pub u32);

impl InferVarId {
    /// Sentinel identifier for an unassigned inference variable.
    pub const DUMMY: Self = Self(u32::MAX);

    /// Creates an [`InferVarId`] from a raw `u32` index.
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

    /// Returns `true` if this is the sentinel [`InferVarId::DUMMY`].
    #[inline]
    pub const fn is_dummy(self) -> bool {
        self.0 == Self::DUMMY.0
    }
}

impl Default for InferVarId {
    #[inline]
    fn default() -> Self {
        Self::DUMMY
    }
}

/// Canonicalized built-in primitive types in Incolith.
///
/// Synonyms (e.g. `int` / `i32`, `double` / `f64`, `size_t` / `usize`) are normalized
/// to a single variant so type identity comparisons are `O(1)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PrimitiveTy {
    /// 8-bit signed integer (`byte` / `i8`).
    I8,
    /// 16-bit signed integer (`short` / `i16`).
    I16,
    /// 32-bit signed integer (`int` / `i32`).
    I32,
    /// 64-bit signed integer (`long` / `i64`).
    I64,
    /// Pointer-sized signed integer (`isize`).
    Isize,
    /// 8-bit unsigned integer (`ubyte` / `u8`).
    U8,
    /// 16-bit unsigned integer (`ushort` / `u16`).
    U16,
    /// 32-bit unsigned integer (`uint` / `u32`).
    U32,
    /// 64-bit unsigned integer (`ulong` / `u64`).
    U64,
    /// Pointer-sized unsigned integer (`size_t` / `usize`).
    Usize,
    /// 32-bit IEEE 754 floating-point number (`float` / `f32`).
    F32,
    /// 64-bit IEEE 754 floating-point number (`double` / `f64`).
    F64,
    /// Boolean (`bool`).
    Bool,
    /// Unicode scalar value (`char`, 32-bit).
    Char,
    /// Flexible heap-allocated ORC-managed string (`string`).
    String,
    /// Untyped raw C pointer (`rawptr` / `void*`).
    Rawptr,
    /// Unit / absence of a return value (`void`).
    Void,
    /// Bottom / uninhabited diverging type (`never`).
    Never,
}

impl PrimitiveTy {
    /// Converts an AST [`PredefinedType`] into its canonical [`PrimitiveTy`].
    #[inline]
    pub const fn from_ast(pt: PredefinedType) -> Self {
        match pt {
            PredefinedType::Byte => Self::I8,
            PredefinedType::Short => Self::I16,
            PredefinedType::Int => Self::I32,
            PredefinedType::Long => Self::I64,
            PredefinedType::Isize => Self::Isize,
            PredefinedType::Ubyte => Self::U8,
            PredefinedType::Ushort => Self::U16,
            PredefinedType::Uint => Self::U32,
            PredefinedType::Ulong => Self::U64,
            PredefinedType::SizeT => Self::Usize,
            PredefinedType::Float => Self::F32,
            PredefinedType::Double => Self::F64,
            PredefinedType::Bool => Self::Bool,
            PredefinedType::Char => Self::Char,
            PredefinedType::String => Self::String,
            PredefinedType::Rawptr => Self::Rawptr,
            PredefinedType::Void => Self::Void,
            PredefinedType::Never => Self::Never,
        }
    }

    /// Resolves a primitive keyword or synonym name (e.g. `"int"`, `"i32"`, `"usize"`).
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "byte" | "i8" => Some(Self::I8),
            "short" | "i16" => Some(Self::I16),
            "int" | "i32" => Some(Self::I32),
            "long" | "i64" => Some(Self::I64),
            "isize" => Some(Self::Isize),
            "ubyte" | "u8" => Some(Self::U8),
            "ushort" | "u16" => Some(Self::U16),
            "uint" | "u32" => Some(Self::U32),
            "ulong" | "u64" => Some(Self::U64),
            "size_t" | "usize" => Some(Self::Usize),
            "float" | "f32" => Some(Self::F32),
            "double" | "f64" => Some(Self::F64),
            "bool" => Some(Self::Bool),
            "char" => Some(Self::Char),
            "string" => Some(Self::String),
            "rawptr" => Some(Self::Rawptr),
            "void" => Some(Self::Void),
            "never" => Some(Self::Never),
            _ => None,
        }
    }

    /// Returns the canonical Incolith source name for this primitive type.
    #[inline]
    pub const fn canonical_name(self) -> &'static str {
        match self {
            Self::I8 => "byte",
            Self::I16 => "short",
            Self::I32 => "int",
            Self::I64 => "long",
            Self::Isize => "isize",
            Self::U8 => "ubyte",
            Self::U16 => "ushort",
            Self::U32 => "uint",
            Self::U64 => "ulong",
            Self::Usize => "size_t",
            Self::F32 => "float",
            Self::F64 => "double",
            Self::Bool => "bool",
            Self::Char => "char",
            Self::String => "string",
            Self::Rawptr => "rawptr",
            Self::Void => "void",
            Self::Never => "never",
        }
    }

    /// Returns `true` if this is a signed integer primitive.
    #[inline]
    pub const fn is_signed_int(self) -> bool {
        matches!(
            self,
            Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::Isize
        )
    }

    /// Returns `true` if this is an unsigned integer primitive.
    #[inline]
    pub const fn is_unsigned_int(self) -> bool {
        matches!(
            self,
            Self::U8 | Self::U16 | Self::U32 | Self::U64 | Self::Usize
        )
    }

    /// Returns `true` if this is any signed or unsigned integer primitive.
    #[inline]
    pub const fn is_integer(self) -> bool {
        self.is_signed_int() || self.is_unsigned_int()
    }

    /// Returns `true` if this is a floating-point primitive (`float` or `double`).
    #[inline]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }

    /// Returns `true` if this is a numeric primitive (integer or floating-point).
    #[inline]
    pub const fn is_numeric(self) -> bool {
        self.is_integer() || self.is_float()
    }

    /// Returns `true` if this primitive has stack/inline value semantics.
    ///
    /// Note that `string` is an ORC-managed heap reference type and returns `false`.
    #[inline]
    pub const fn is_value_type(self) -> bool {
        !matches!(self, Self::String | Self::Void | Self::Never)
    }
}

impl fmt::Display for PrimitiveTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.canonical_name())
    }
}

/// Normalized field member of a [`Ty::AnonymousStruct`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AnonFieldTy {
    pub name: String,
    pub ty: TyId,
    pub is_readonly: bool,
    pub is_optional: bool,
}

/// Normalized method signature member of a [`Ty::AnonymousStruct`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AnonMethodTy {
    pub name: String,
    /// Must refer to an interned [`Ty::Function`].
    pub sig: TyId,
    pub is_optional: bool,
}

/// Normalized parameter of a [`FunctionTy`].
///
/// Parameter names are excluded so structurally identical function types share the same [`TyId`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct FnParamTy {
    pub ty: TyId,
    pub is_optional: bool,
    pub is_question_optional: bool,
    pub is_rest: bool,
    pub is_readonly: bool,
}

impl FnParamTy {
    /// Creates a required, non-rest, non-readonly parameter descriptor.
    #[inline]
    pub const fn required(ty: TyId) -> Self {
        Self {
            ty,
            is_optional: false,
            is_question_optional: false,
            is_rest: false,
            is_readonly: false,
        }
    }
}

/// User-defined type guard predicate attached to a function signature (`param is TargetTy`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TypePredicateTy {
    pub param_index: usize,
    pub target_ty: TyId,
}

/// Normalized function / method / closure signature type.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct FunctionTy {
    pub type_param_count: usize,
    pub params: Vec<FnParamTy>,
    pub is_variadic: bool,
    pub ret: TyId,
    pub type_predicate: Option<TypePredicateTy>,
}

/// Internal semantic type representation stored in [`TypeInterner`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Ty {
    /// Built-in primitive type (canonicalized across synonyms).
    Primitive(PrimitiveTy),
    /// Raw pointer (`*T` or `*const T`).
    Pointer { is_const: bool, elem: TyId },
    /// Second-class stack reference (`&T` or `&const T`).
    Reference { is_const: bool, elem: TyId },
    /// Stack-allocated fixed-size array (`T[N]`).
    FixedArray { elem: TyId, len: u64 },
    /// Fixed-arity heterogeneous tuple (`[T, U, ...]`).
    Tuple(Vec<TyId>),
    /// Stack-allocated anonymous struct (`{ x: int, y: double }`).
    ///
    /// Fields and methods are kept sorted by `name` in [`TypeInterner`] for order-independent equality.
    AnonymousStruct {
        fields: Vec<AnonFieldTy>,
        methods: Vec<AnonMethodTy>,
    },
    /// Function, method, or closure signature.
    Function(FunctionTy),
    /// Nominal or built-in generic type (`struct`, `class`, `interface`, `enum`, `Option<T>`, `Array<T>`, `Map<K, V>`).
    ///
    /// Syntactic sugar forms (`T?`, `T[]`, `object`) normalize into `Named` with the corresponding Prelude symbol.
    Named {
        symbol: SymbolId,
        type_args: Vec<TyId>,
    },
    /// Generic type parameter (`T`).
    TypeParam { symbol: SymbolId, index: u32 },
    /// Polymorphic `Self` / `this` type within an `interface` definition.
    SelfType,
    /// Unconstrained integer literal (`{integer}`) prior to reverse inference or `double` fallback.
    IntLiteral(InferVarId),
    /// General local type inference variable (`?T`).
    TypeVar(InferVarId),
    /// Error recovery sentinel suppressing cascading diagnostics.
    Error,
}

/// Deduplicating arena for semantic types enabling `O(1)` equality checks via [`TyId`].
#[derive(Debug, Clone)]
pub struct TypeInterner {
    types: Vec<Ty>,
    map: HashMap<Ty, TyId>,
    error_id: TyId,
    i8_id: TyId,
    i16_id: TyId,
    i32_id: TyId,
    i64_id: TyId,
    isize_id: TyId,
    u8_id: TyId,
    u16_id: TyId,
    u32_id: TyId,
    u64_id: TyId,
    usize_id: TyId,
    f32_id: TyId,
    f64_id: TyId,
    bool_id: TyId,
    char_id: TyId,
    string_id: TyId,
    rawptr_id: TyId,
    void_id: TyId,
    never_id: TyId,
    self_type_id: TyId,
}

impl TypeInterner {
    /// Creates a new [`TypeInterner`] pre-populated with `Ty::Error` and all [`PrimitiveTy`] variants.
    pub fn new() -> Self {
        let mut types = Vec::with_capacity(64);
        let mut map = HashMap::with_capacity(64);

        let mut pre_intern = |ty: Ty| -> TyId {
            let id = TyId::new(types.len() as u32);
            map.insert(ty.clone(), id);
            types.push(ty);
            id
        };

        let error_id = pre_intern(Ty::Error);
        let i8_id = pre_intern(Ty::Primitive(PrimitiveTy::I8));
        let i16_id = pre_intern(Ty::Primitive(PrimitiveTy::I16));
        let i32_id = pre_intern(Ty::Primitive(PrimitiveTy::I32));
        let i64_id = pre_intern(Ty::Primitive(PrimitiveTy::I64));
        let isize_id = pre_intern(Ty::Primitive(PrimitiveTy::Isize));
        let u8_id = pre_intern(Ty::Primitive(PrimitiveTy::U8));
        let u16_id = pre_intern(Ty::Primitive(PrimitiveTy::U16));
        let u32_id = pre_intern(Ty::Primitive(PrimitiveTy::U32));
        let u64_id = pre_intern(Ty::Primitive(PrimitiveTy::U64));
        let usize_id = pre_intern(Ty::Primitive(PrimitiveTy::Usize));
        let f32_id = pre_intern(Ty::Primitive(PrimitiveTy::F32));
        let f64_id = pre_intern(Ty::Primitive(PrimitiveTy::F64));
        let bool_id = pre_intern(Ty::Primitive(PrimitiveTy::Bool));
        let char_id = pre_intern(Ty::Primitive(PrimitiveTy::Char));
        let string_id = pre_intern(Ty::Primitive(PrimitiveTy::String));
        let rawptr_id = pre_intern(Ty::Primitive(PrimitiveTy::Rawptr));
        let void_id = pre_intern(Ty::Primitive(PrimitiveTy::Void));
        let never_id = pre_intern(Ty::Primitive(PrimitiveTy::Never));
        let self_type_id = pre_intern(Ty::SelfType);

        Self {
            types,
            map,
            error_id,
            i8_id,
            i16_id,
            i32_id,
            i64_id,
            isize_id,
            u8_id,
            u16_id,
            u32_id,
            u64_id,
            usize_id,
            f32_id,
            f64_id,
            bool_id,
            char_id,
            string_id,
            rawptr_id,
            void_id,
            never_id,
            self_type_id,
        }
    }

    /// Interns `ty`, returning an existing [`TyId`] if an identical canonical type exists.
    ///
    /// For [`Ty::AnonymousStruct`], fields and methods are sorted by `name` before lookup.
    pub fn intern(&mut self, mut ty: Ty) -> TyId {
        if let Ty::AnonymousStruct { fields, methods } = &mut ty {
            fields.sort_by(|a, b| a.name.cmp(&b.name));
            methods.sort_by(|a, b| a.name.cmp(&b.name));
        }

        if let Some(&existing) = self.map.get(&ty) {
            return existing;
        }

        let id = TyId::new(self.types.len() as u32);
        self.map.insert(ty.clone(), id);
        self.types.push(ty);
        id
    }

    /// Returns the pre-interned [`TyId`] for `Ty::Error`.
    #[inline]
    pub const fn error(&self) -> TyId {
        self.error_id
    }

    /// Returns the pre-interned [`TyId`] for `byte` / `i8`.
    #[inline]
    pub const fn i8(&self) -> TyId {
        self.i8_id
    }

    /// Returns the pre-interned [`TyId`] for `short` / `i16`.
    #[inline]
    pub const fn i16(&self) -> TyId {
        self.i16_id
    }

    /// Returns the pre-interned [`TyId`] for `int` / `i32`.
    #[inline]
    pub const fn i32(&self) -> TyId {
        self.i32_id
    }

    /// Returns the pre-interned [`TyId`] for `long` / `i64`.
    #[inline]
    pub const fn i64(&self) -> TyId {
        self.i64_id
    }

    /// Returns the pre-interned [`TyId`] for `isize`.
    #[inline]
    pub const fn isize(&self) -> TyId {
        self.isize_id
    }

    /// Returns the pre-interned [`TyId`] for `ubyte` / `u8`.
    #[inline]
    pub const fn u8(&self) -> TyId {
        self.u8_id
    }

    /// Returns the pre-interned [`TyId`] for `ushort` / `u16`.
    #[inline]
    pub const fn u16(&self) -> TyId {
        self.u16_id
    }

    /// Returns the pre-interned [`TyId`] for `uint` / `u32`.
    #[inline]
    pub const fn u32(&self) -> TyId {
        self.u32_id
    }

    /// Returns the pre-interned [`TyId`] for `ulong` / `u64`.
    #[inline]
    pub const fn u64(&self) -> TyId {
        self.u64_id
    }

    /// Returns the pre-interned [`TyId`] for `size_t` / `usize`.
    #[inline]
    pub const fn usize(&self) -> TyId {
        self.usize_id
    }

    /// Returns the pre-interned [`TyId`] for `float` / `f32`.
    #[inline]
    pub const fn f32(&self) -> TyId {
        self.f32_id
    }

    /// Returns the pre-interned [`TyId`] for `double` / `f64`.
    #[inline]
    pub const fn f64(&self) -> TyId {
        self.f64_id
    }

    /// Returns the pre-interned [`TyId`] for `bool`.
    #[inline]
    pub const fn bool(&self) -> TyId {
        self.bool_id
    }

    /// Returns the pre-interned [`TyId`] for `char`.
    #[inline]
    pub const fn char(&self) -> TyId {
        self.char_id
    }

    /// Returns the pre-interned [`TyId`] for `string`.
    #[inline]
    pub const fn string(&self) -> TyId {
        self.string_id
    }

    /// Returns the pre-interned [`TyId`] for `rawptr`.
    #[inline]
    pub const fn rawptr(&self) -> TyId {
        self.rawptr_id
    }

    /// Returns the pre-interned [`TyId`] for `void`.
    #[inline]
    pub const fn void(&self) -> TyId {
        self.void_id
    }

    /// Returns the pre-interned [`TyId`] for `never`.
    #[inline]
    pub const fn never(&self) -> TyId {
        self.never_id
    }

    /// Returns the pre-interned [`TyId`] for `Ty::SelfType` (`Self` / `this` in interfaces).
    #[inline]
    pub const fn self_type(&self) -> TyId {
        self.self_type_id
    }

    /// Returns the pre-interned [`TyId`] for a [`PrimitiveTy`].
    #[inline]
    pub const fn primitive(&self, prim: PrimitiveTy) -> TyId {
        match prim {
            PrimitiveTy::I8 => self.i8_id,
            PrimitiveTy::I16 => self.i16_id,
            PrimitiveTy::I32 => self.i32_id,
            PrimitiveTy::I64 => self.i64_id,
            PrimitiveTy::Isize => self.isize_id,
            PrimitiveTy::U8 => self.u8_id,
            PrimitiveTy::U16 => self.u16_id,
            PrimitiveTy::U32 => self.u32_id,
            PrimitiveTy::U64 => self.u64_id,
            PrimitiveTy::Usize => self.usize_id,
            PrimitiveTy::F32 => self.f32_id,
            PrimitiveTy::F64 => self.f64_id,
            PrimitiveTy::Bool => self.bool_id,
            PrimitiveTy::Char => self.char_id,
            PrimitiveTy::String => self.string_id,
            PrimitiveTy::Rawptr => self.rawptr_id,
            PrimitiveTy::Void => self.void_id,
            PrimitiveTy::Never => self.never_id,
        }
    }

    /// Interns a pointer type (`*T` or `*const T`).
    pub fn intern_pointer(&mut self, elem: TyId, is_const: bool) -> TyId {
        self.intern(Ty::Pointer { is_const, elem })
    }

    /// Interns a reference type (`&T` or `&const T`).
    pub fn intern_reference(&mut self, elem: TyId, is_const: bool) -> TyId {
        self.intern(Ty::Reference { is_const, elem })
    }

    /// Interns a fixed-length array type (`T[N]`).
    pub fn intern_fixed_array(&mut self, elem: TyId, len: u64) -> TyId {
        self.intern(Ty::FixedArray { elem, len })
    }

    /// Interns a tuple type (`[T, U, ...]`).
    pub fn intern_tuple(&mut self, elems: Vec<TyId>) -> TyId {
        self.intern(Ty::Tuple(elems))
    }

    /// Interns an anonymous struct type, canonicalizing member order by name.
    pub fn intern_anonymous_struct(
        &mut self,
        fields: Vec<AnonFieldTy>,
        methods: Vec<AnonMethodTy>,
    ) -> TyId {
        self.intern(Ty::AnonymousStruct { fields, methods })
    }

    /// Interns a function signature type.
    pub fn intern_function(&mut self, func: FunctionTy) -> TyId {
        self.intern(Ty::Function(func))
    }

    /// Interns a nominal or generic type reference.
    pub fn intern_named(&mut self, symbol: SymbolId, type_args: Vec<TyId>) -> TyId {
        self.intern(Ty::Named { symbol, type_args })
    }

    /// Interns a generic type parameter.
    pub fn intern_type_param(&mut self, symbol: SymbolId, index: u32) -> TyId {
        self.intern(Ty::TypeParam { symbol, index })
    }

    /// Interns an unconstrained integer literal type variable (`{integer}`).
    pub fn intern_int_literal(&mut self, var: InferVarId) -> TyId {
        self.intern(Ty::IntLiteral(var))
    }

    /// Interns a general local type inference variable.
    pub fn intern_type_var(&mut self, var: InferVarId) -> TyId {
        self.intern(Ty::TypeVar(var))
    }

    /// Returns the [`Ty`] associated with `id`.
    #[inline]
    pub fn get(&self, id: TyId) -> &Ty {
        &self.types[id.as_usize()]
    }

    /// Returns the total number of distinct interned types.
    #[inline]
    pub fn len(&self) -> usize {
        self.types.len()
    }

    /// Returns `true` if no types are stored (always `false` after [`TypeInterner::new`]).
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.types.is_empty()
    }

    /// Returns `true` if `id` refers to `Ty::Error`.
    #[inline]
    pub fn is_error(&self, id: TyId) -> bool {
        id == self.error_id
    }

    /// Returns `true` if `id` refers to an unresolved inference variable (`IntLiteral` or `TypeVar`).
    #[inline]
    pub fn is_unresolved(&self, id: TyId) -> bool {
        matches!(self.get(id), Ty::IntLiteral(_) | Ty::TypeVar(_))
    }

    /// Returns `true` if `id` or any nested component type contains an unresolved inference variable.
    pub fn contains_unresolved(&self, id: TyId) -> bool {
        if id.is_dummy() {
            return false;
        }
        match self.get(id) {
            Ty::IntLiteral(_) | Ty::TypeVar(_) => true,
            Ty::Pointer { elem, .. } | Ty::Reference { elem, .. } | Ty::FixedArray { elem, .. } => {
                self.contains_unresolved(*elem)
            }
            Ty::Tuple(elems) => elems.iter().any(|&e| self.contains_unresolved(e)),
            Ty::AnonymousStruct { fields, methods } => {
                fields.iter().any(|f| self.contains_unresolved(f.ty))
                    || methods.iter().any(|m| self.contains_unresolved(m.sig))
            }
            Ty::Function(func) => {
                func.params.iter().any(|p| self.contains_unresolved(p.ty))
                    || self.contains_unresolved(func.ret)
                    || func
                        .type_predicate
                        .as_ref()
                        .is_some_and(|p| self.contains_unresolved(p.target_ty))
            }
            Ty::Named { type_args, .. } => type_args.iter().any(|&a| self.contains_unresolved(a)),
            Ty::Primitive(_) | Ty::TypeParam { .. } | Ty::SelfType | Ty::Error => false,
        }
    }

    /// Formats `id` into a human-readable type string using `symbols` for nominal names.
    pub fn format_ty(&self, id: TyId, symbols: &SymbolTable) -> String {
        if id.is_dummy() {
            return "<unknown>".to_string();
        }
        match self.get(id) {
            Ty::Primitive(prim) => prim.canonical_name().to_string(),
            Ty::Pointer { is_const, elem } => {
                if *is_const {
                    format!("*const {}", self.format_ty(*elem, symbols))
                } else {
                    format!("*{}", self.format_ty(*elem, symbols))
                }
            }
            Ty::Reference { is_const, elem } => {
                if *is_const {
                    format!("&const {}", self.format_ty(*elem, symbols))
                } else {
                    format!("&{}", self.format_ty(*elem, symbols))
                }
            }
            Ty::FixedArray { elem, len } => {
                format!("{}[{}]", self.format_ty_atom(*elem, symbols), len)
            }
            Ty::Tuple(elems) => {
                let parts: Vec<String> =
                    elems.iter().map(|&e| self.format_ty(e, symbols)).collect();
                format!("[{}]", parts.join(", "))
            }
            Ty::AnonymousStruct { fields, methods } => {
                if fields.is_empty() && methods.is_empty() {
                    return "{}".to_string();
                }
                let mut parts = Vec::with_capacity(fields.len() + methods.len());
                for f in fields {
                    let prefix = if f.is_readonly { "readonly " } else { "" };
                    let opt = if f.is_optional { "?" } else { "" };
                    parts.push(format!(
                        "{}{}{}: {}",
                        prefix,
                        f.name,
                        opt,
                        self.format_ty(f.ty, symbols)
                    ));
                }
                for m in methods {
                    let opt = if m.is_optional { "?" } else { "" };
                    let sig_str = self.format_ty(m.sig, symbols);
                    parts.push(format!("{}{}: {}", m.name, opt, sig_str));
                }
                format!("{{ {} }}", parts.join(", "))
            }
            Ty::Function(func) => {
                let mut params: Vec<String> = func
                    .params
                    .iter()
                    .enumerate()
                    .map(|(idx, p)| {
                        let rest = if p.is_rest { "..." } else { "" };
                        let ro = if p.is_readonly { "readonly " } else { "" };
                        let opt = if p.is_optional { "?" } else { "" };
                        let ty_str = if p.is_question_optional {
                            match self.get(p.ty) {
                                Ty::Named { symbol, type_args }
                                    if symbols.get(*symbol).is_builtin
                                        && symbols.get(*symbol).name == "Option"
                                        && type_args.len() == 1 =>
                                {
                                    self.format_ty(type_args[0], symbols)
                                }
                                _ => self.format_ty(p.ty, symbols),
                            }
                        } else {
                            self.format_ty(p.ty, symbols)
                        };
                        format!("{}{}arg{}{}: {}", rest, ro, idx, opt, ty_str)
                    })
                    .collect();
                if func.is_variadic {
                    params.push("...".to_string());
                }
                let tparams = if func.type_param_count > 0 {
                    format!("<{}>", func.type_param_count)
                } else {
                    String::new()
                };
                let ret_str = match &func.type_predicate {
                    Some(pred) => {
                        format!(
                            "arg{} is {}",
                            pred.param_index,
                            self.format_ty(pred.target_ty, symbols)
                        )
                    }
                    None => self.format_ty(func.ret, symbols),
                };
                format!("{}({}) => {}", tparams, params.join(", "), ret_str)
            }
            Ty::Named { symbol, type_args } => {
                let sym = symbols.get(*symbol);
                if sym.is_builtin && sym.name == "Option" && type_args.len() == 1 {
                    return format!("{}?", self.format_ty_atom(type_args[0], symbols));
                }
                if sym.is_builtin && sym.name == "Array" && type_args.len() == 1 {
                    return format!("{}[]", self.format_ty_atom(type_args[0], symbols));
                }
                if sym.is_builtin && sym.name == "ReadonlyArray" && type_args.len() == 1 {
                    return format!("readonly {}[]", self.format_ty_atom(type_args[0], symbols));
                }
                if type_args.is_empty() {
                    sym.name.clone()
                } else {
                    let args: Vec<String> = type_args
                        .iter()
                        .map(|&a| self.format_ty(a, symbols))
                        .collect();
                    format!("{}<{}>", sym.name, args.join(", "))
                }
            }
            Ty::TypeParam { symbol, .. } => symbols.get(*symbol).name.clone(),
            Ty::SelfType => "Self".to_string(),
            Ty::IntLiteral(_) => "{integer}".to_string(),
            Ty::TypeVar(var) => format!("?T{}", var.as_u32()),
            Ty::Error => "<error>".to_string(),
        }
    }

    /// Formats a type as an atomic postfix base (wrapping complex prefix/function types in `(...)`).
    fn format_ty_atom(&self, id: TyId, symbols: &SymbolTable) -> String {
        if id.is_dummy() {
            return "<unknown>".to_string();
        }
        match self.get(id) {
            Ty::Function(_) | Ty::Pointer { .. } | Ty::Reference { .. } => {
                format!("({})", self.format_ty(id, symbols))
            }
            Ty::Named { symbol, type_args }
                if symbols.get(*symbol).is_builtin
                    && symbols.get(*symbol).name == "ReadonlyArray"
                    && type_args.len() == 1 =>
            {
                format!("({})", self.format_ty(id, symbols))
            }
            _ => self.format_ty(id, symbols),
        }
    }
}

impl Default for TypeInterner {
    fn default() -> Self {
        Self::new()
    }
}
