// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Semantic-to-LLVM type lowering, caching, and struct layout storage.

use std::collections::{HashMap, HashSet};

use inkwell::context::Context;
use inkwell::types::{BasicMetadataTypeEnum, BasicType, BasicTypeEnum, FunctionType, StructType};
use inkwell::AddressSpace;
use incolith_ast::Span;
use incolith_sema::{
    FunctionTy, PointerWidth, PrimitiveTy, SemanticModel, SymbolId, SymbolKind, Ty, TyId,
};

use crate::error::CodegenError;
use crate::mangle;

/// Classification of a lowered Incolith type without exposing `inkwell` types in public APIs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LoweredTypeKind {
    /// Concrete LLVM first-class basic type usable in variables, parameters, and fields.
    Basic,
    /// Unit `void` return type (not valid in value positions).
    Void,
    /// Diverging `never` return type (not valid in value positions).
    Never,
}

/// Publicly inspectable description of a lowered LLVM type for diagnostics and tests.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoweredTypeDesc {
    /// Printed LLVM IR type syntax (e.g. `"i32"`, `"double"`, `"ptr"`, `"void"`).
    pub llvm_ir: String,
    /// Classification distinguishing value types from `void` and `never`.
    pub kind: LoweredTypeKind,
}

/// Internal lowered LLVM type representation used inside `incolith_codegen_llvm`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LoweredType<'ctx> {
    /// First-class LLVM basic type.
    Basic(BasicTypeEnum<'ctx>),
    /// Unit `void` return type.
    Void,
    /// Diverging `never` return type.
    Never,
}

/// Deterministic field layout and LLVM struct type metadata for a value-type `struct`.
#[derive(Debug, Clone)]
pub(crate) struct StructLayout<'ctx> {
    pub llvm_ty: StructType<'ctx>,
    pub field_indices: HashMap<SymbolId, u32>,
    pub field_order: Vec<SymbolId>,
    pub field_types: Vec<TyId>,
    pub field_llvm_tys: Vec<BasicTypeEnum<'ctx>>,
}

/// Cached converter mapping Incolith [`TyId`] values to LLVM IR types.
pub(crate) struct TypeMapper<'ctx, 'a> {
    context: &'ctx Context,
    model: &'a SemanticModel,
    pointer_width: PointerWidth,
    cache: HashMap<TyId, LoweredType<'ctx>>,
    struct_layouts: HashMap<SymbolId, StructLayout<'ctx>>,
    visiting_structs: HashSet<SymbolId>,
}

impl<'ctx, 'a> TypeMapper<'ctx, 'a> {
    /// Creates a new [`TypeMapper`] for `context`, `model`, and target `pointer_width`.
    pub(crate) fn new(
        context: &'ctx Context,
        model: &'a SemanticModel,
        pointer_width: PointerWidth,
    ) -> Self {
        Self {
            context,
            model,
            pointer_width,
            cache: HashMap::new(),
            struct_layouts: HashMap::new(),
            visiting_structs: HashSet::new(),
        }
    }

    /// Ensures a deterministic non-packed [`StructLayout`] is lowered and cached for `symbol`.
    ///
    /// Returns the cached layout if already constructed; otherwise validates that `symbol` refers
    /// to a non-generic `SymbolKind::Struct` (rejecting generics with `E6001` and invalid symbols
    /// or unresolved fields with `E6002`). Tracks active symbols in `visiting_structs` to detect
    /// cyclic value recursion (`E6002`) while always cleaning up on error, lowers fields in
    /// semantic declaration order (`fields`) so forward-referenced nested structs resolve cleanly
    /// (pointer/reference fields lower to opaque `ptr` without recursing), and emits a named,
    /// non-packed C-ABI LLVM `StructType` (yielding `{}` for empty structs).
    pub(crate) fn ensure_struct_layout(
        &mut self,
        symbol: SymbolId,
        span: Span,
    ) -> Result<StructLayout<'ctx>, CodegenError> {
        if let Some(existing) = self.struct_layouts.get(&symbol) {
            return Ok(existing.clone());
        }
        if symbol.is_dummy() || symbol.as_usize() >= self.model.symbols.symbol_count() {
            return Err(CodegenError::semantic_inconsistency(
                format!(
                    "invalid or dummy `SymbolId` ({}) in struct layout",
                    symbol.as_u32()
                ),
                span,
            ));
        }

        let sym = self.model.symbols.get(symbol);
        let sym_name = sym.name.clone();
        let (type_params_empty, fields) = match &sym.kind {
            SymbolKind::Struct {
                type_params,
                fields,
                ..
            } => (type_params.is_empty(), fields.clone()),
            _ => {
                return Err(CodegenError::semantic_inconsistency(
                    format!("symbol `{sym_name}` is not a `struct`"),
                    span,
                ));
            }
        };

        if !type_params_empty {
            return Err(CodegenError::unsupported(
                format!("generic `struct {sym_name}` is not supported in codegen MVP"),
                span,
            ));
        }
        if !self.visiting_structs.insert(symbol) {
            return Err(CodegenError::semantic_inconsistency(
                format!("cyclic value `struct {sym_name}` reached code generation"),
                span,
            ));
        }

        let build_res = (|| -> Result<StructLayout<'ctx>, CodegenError> {
            let llvm_ty = self
                .context
                .opaque_struct_type(&mangle::mangle_struct_type(&sym_name));

            let mut field_indices = HashMap::with_capacity(fields.len());
            let mut field_order = Vec::with_capacity(fields.len());
            let mut field_types = Vec::with_capacity(fields.len());
            let mut field_llvm_tys = Vec::with_capacity(fields.len());

            for (idx, &field_sym) in fields.iter().enumerate() {
                if field_sym.is_dummy() || field_sym.as_usize() >= self.model.symbols.symbol_count()
                {
                    return Err(CodegenError::semantic_inconsistency(
                        format!(
                            "invalid field symbol ({}) in `struct {sym_name}`",
                            field_sym.as_u32()
                        ),
                        span,
                    ));
                }
                let f_sym = self.model.symbols.get(field_sym);
                let field_ty = f_sym.ty.ok_or_else(|| {
                    CodegenError::semantic_inconsistency(
                        format!(
                            "field `{}.{}` has no resolved semantic type",
                            sym_name, f_sym.name
                        ),
                        span,
                    )
                })?;
                let field_llvm_ty = self.lower_basic_type(field_ty, span)?;
                field_indices.insert(field_sym, idx as u32);
                field_order.push(field_sym);
                field_types.push(field_ty);
                field_llvm_tys.push(field_llvm_ty);
            }

            // Use non-packed layout matching C-ABI struct alignment rules.
            llvm_ty.set_body(&field_llvm_tys, false);

            Ok(StructLayout {
                llvm_ty,
                field_indices,
                field_order,
                field_types,
                field_llvm_tys,
            })
        })();

        self.visiting_structs.remove(&symbol);
        let layout = build_res?;
        self.struct_layouts.insert(symbol, layout.clone());
        Ok(layout)
    }

    /// Lowers `ty_id` to an internal [`LoweredType`], rejecting unsupported or unresolved types.
    pub(crate) fn lower_type(
        &mut self,
        ty_id: TyId,
        span: Span,
    ) -> Result<LoweredType<'ctx>, CodegenError> {
        let mut active_aliases = HashSet::new();
        self.lower_type_inner(ty_id, span, &mut active_aliases)
    }

    /// Lowers `ty_id` to a first-class [`BasicTypeEnum`], rejecting `void` and `never`.
    pub(crate) fn lower_basic_type(
        &mut self,
        ty_id: TyId,
        span: Span,
    ) -> Result<BasicTypeEnum<'ctx>, CodegenError> {
        match self.lower_type(ty_id, span)? {
            LoweredType::Basic(basic) => Ok(basic),
            LoweredType::Void => Err(CodegenError::semantic_inconsistency(
                "`void` cannot be used as a value, parameter, or field type",
                span,
            )),
            LoweredType::Never => Err(CodegenError::semantic_inconsistency(
                "`never` cannot be used as a value, parameter, or field type",
                span,
            )),
        }
    }

    /// Lowers a semantic [`FunctionTy`] signature into an LLVM [`FunctionType`].
    pub(crate) fn lower_function_type(
        &mut self,
        fn_ty: &FunctionTy,
        span: Span,
    ) -> Result<FunctionType<'ctx>, CodegenError> {
        self.lower_fn_signature(fn_ty, false, span)
    }

    /// Lowers a semantic [`FunctionTy`] method or constructor signature, prepending `ptr %this` when `has_this`.
    pub(crate) fn lower_method_type(
        &mut self,
        fn_ty: &FunctionTy,
        has_this: bool,
        span: Span,
    ) -> Result<FunctionType<'ctx>, CodegenError> {
        self.lower_fn_signature(fn_ty, has_this, span)
    }

    /// Shared helper lowering a [`FunctionTy`] into an LLVM [`FunctionType`], optionally prepending `ptr %this`.
    fn lower_fn_signature(
        &mut self,
        fn_ty: &FunctionTy,
        has_this: bool,
        span: Span,
    ) -> Result<FunctionType<'ctx>, CodegenError> {
        if fn_ty.type_param_count > 0 {
            return Err(CodegenError::unsupported(
                "generic functions are not supported in codegen MVP",
                span,
            ));
        }
        if fn_ty.is_variadic {
            return Err(CodegenError::unsupported(
                "variadic functions are not supported in codegen MVP",
                span,
            ));
        }

        let mut param_tys: Vec<BasicMetadataTypeEnum<'ctx>> =
            Vec::with_capacity(fn_ty.params.len() + usize::from(has_this));
        if has_this {
            param_tys.push(self.context.ptr_type(AddressSpace::default()).into());
        }
        for param in &fn_ty.params {
            if param.is_rest {
                return Err(CodegenError::unsupported(
                    "rest parameters are not supported in codegen MVP",
                    span,
                ));
            }
            let basic = self.lower_basic_type(param.ty, span)?;
            param_tys.push(basic.into());
        }

        match self.lower_type(fn_ty.ret, span)? {
            LoweredType::Basic(ret_ty) => Ok(ret_ty.fn_type(&param_tys, false)),
            LoweredType::Void | LoweredType::Never => {
                Ok(self.context.void_type().fn_type(&param_tys, false))
            }
        }
    }

    /// Lowers `ty_id` and returns a facade [`LoweredTypeDesc`] suitable for external callers.
    pub(crate) fn describe_type(
        &mut self,
        ty_id: TyId,
        span: Span,
    ) -> Result<LoweredTypeDesc, CodegenError> {
        match self.lower_type(ty_id, span)? {
            LoweredType::Basic(basic) => Ok(LoweredTypeDesc {
                llvm_ir: basic.print_to_string().to_string(),
                kind: LoweredTypeKind::Basic,
            }),
            LoweredType::Void => Ok(LoweredTypeDesc {
                llvm_ir: "void".to_string(),
                kind: LoweredTypeKind::Void,
            }),
            LoweredType::Never => Ok(LoweredTypeDesc {
                llvm_ir: "void".to_string(),
                kind: LoweredTypeKind::Never,
            }),
        }
    }

    /// Recursively lowers `ty_id` while guarding against cyclic type aliases.
    fn lower_type_inner(
        &mut self,
        ty_id: TyId,
        span: Span,
        active_aliases: &mut HashSet<SymbolId>,
    ) -> Result<LoweredType<'ctx>, CodegenError> {
        if let Some(&cached) = self.cache.get(&ty_id) {
            return Ok(cached);
        }

        let ty = self.lookup_ty(ty_id, span)?.clone();
        let lowered = match &ty {
            Ty::Primitive(prim) => self.lower_primitive(*prim, span)?,
            Ty::Pointer { elem, .. } | Ty::Reference { elem, .. } => {
                self.validate_pointee_type(*elem, span)?;
                LoweredType::Basic(self.context.ptr_type(AddressSpace::default()).into())
            }
            Ty::Named { symbol, type_args } => {
                if !type_args.is_empty() {
                    return Err(CodegenError::unsupported(
                        "generic nominal types are not supported in codegen MVP",
                        span,
                    ));
                }
                self.lower_named_type(*symbol, span, active_aliases)?
            }
            Ty::FixedArray { .. } => {
                return Err(CodegenError::unsupported(
                    "fixed-size array types are not supported in codegen MVP",
                    span,
                ));
            }
            Ty::Tuple(_) => {
                return Err(CodegenError::unsupported(
                    "tuple types are not supported in codegen MVP",
                    span,
                ));
            }
            Ty::AnonymousStruct { .. } => {
                return Err(CodegenError::unsupported(
                    "anonymous struct types are not supported in codegen MVP",
                    span,
                ));
            }
            Ty::Function(_) => {
                return Err(CodegenError::unsupported(
                    "first-class function and closure values are not supported in codegen MVP",
                    span,
                ));
            }
            Ty::TypeParam { .. } => {
                return Err(CodegenError::unsupported(
                    "generic type parameters are not supported in codegen MVP",
                    span,
                ));
            }
            Ty::SelfType => {
                return Err(CodegenError::unsupported(
                    "`Self` type is not supported in codegen MVP",
                    span,
                ));
            }
            Ty::Error | Ty::TypeVar(_) | Ty::IntLiteral(_) => {
                return Err(CodegenError::semantic_inconsistency(
                    "unresolved or erroneous semantic type reached code generation",
                    span,
                ));
            }
        };

        self.cache.insert(ty_id, lowered);
        Ok(lowered)
    }

    /// Looks up `ty_id` in the semantic [`TypeInterner`] with bounds validation.
    fn lookup_ty(&self, ty_id: TyId, span: Span) -> Result<&Ty, CodegenError> {
        if ty_id.is_dummy() || ty_id.as_usize() >= self.model.types.len() {
            return Err(CodegenError::semantic_inconsistency(
                format!(
                    "invalid or dummy `TyId` ({}) in semantic model",
                    ty_id.as_u32()
                ),
                span,
            ));
        }
        Ok(self.model.types.get(ty_id))
    }

    /// Validates that a pointer or reference pointee type is resolved in the semantic model.
    fn validate_pointee_type(&self, elem: TyId, span: Span) -> Result<(), CodegenError> {
        let elem_ty = self.lookup_ty(elem, span)?;
        if matches!(elem_ty, Ty::Error | Ty::TypeVar(_) | Ty::IntLiteral(_)) {
            return Err(CodegenError::semantic_inconsistency(
                "pointer or reference target has an unresolved semantic type",
                span,
            ));
        }
        Ok(())
    }

    /// Lowers a canonical [`PrimitiveTy`] to its LLVM representation.
    fn lower_primitive(
        &self,
        prim: PrimitiveTy,
        span: Span,
    ) -> Result<LoweredType<'ctx>, CodegenError> {
        let lowered = match prim {
            PrimitiveTy::I8 | PrimitiveTy::U8 => LoweredType::Basic(self.context.i8_type().into()),
            PrimitiveTy::I16 | PrimitiveTy::U16 => {
                LoweredType::Basic(self.context.i16_type().into())
            }
            PrimitiveTy::I32 | PrimitiveTy::U32 => {
                LoweredType::Basic(self.context.i32_type().into())
            }
            PrimitiveTy::I64 | PrimitiveTy::U64 => {
                LoweredType::Basic(self.context.i64_type().into())
            }
            PrimitiveTy::Isize | PrimitiveTy::Usize => {
                let int_ty = match self.pointer_width {
                    PointerWidth::Bits32 => self.context.i32_type(),
                    PointerWidth::Bits64 => self.context.i64_type(),
                };
                LoweredType::Basic(int_ty.into())
            }
            PrimitiveTy::F32 => LoweredType::Basic(self.context.f32_type().into()),
            PrimitiveTy::F64 => LoweredType::Basic(self.context.f64_type().into()),
            PrimitiveTy::Bool => LoweredType::Basic(self.context.bool_type().into()),
            PrimitiveTy::Char => LoweredType::Basic(self.context.i32_type().into()),
            PrimitiveTy::Rawptr => {
                LoweredType::Basic(self.context.ptr_type(AddressSpace::default()).into())
            }
            PrimitiveTy::Void => LoweredType::Void,
            PrimitiveTy::Never => LoweredType::Never,
            PrimitiveTy::String => {
                return Err(CodegenError::unsupported(
                    "`string` type is not supported in codegen MVP",
                    span,
                ));
            }
        };
        Ok(lowered)
    }

    /// Lowers a nominal or alias symbol reference into an LLVM type.
    fn lower_named_type(
        &mut self,
        symbol: SymbolId,
        span: Span,
        active_aliases: &mut HashSet<SymbolId>,
    ) -> Result<LoweredType<'ctx>, CodegenError> {
        if symbol.is_dummy() || symbol.as_usize() >= self.model.symbols.symbol_count() {
            return Err(CodegenError::semantic_inconsistency(
                format!(
                    "invalid or dummy `SymbolId` ({}) in nominal type reference",
                    symbol.as_u32()
                ),
                span,
            ));
        }

        let sym = self.model.symbols.get(symbol);
        let sym_name = sym.name.as_str();
        match &sym.kind {
            SymbolKind::Struct { .. } => {
                let layout = self.ensure_struct_layout(symbol, span)?;
                Ok(LoweredType::Basic(layout.llvm_ty.into()))
            }
            SymbolKind::TypeAlias {
                target: Some(target_ty),
                ..
            } => {
                let target_ty = *target_ty;
                if !active_aliases.insert(symbol) {
                    return Err(CodegenError::semantic_inconsistency(
                        format!("cyclic type alias `{sym_name}` reached code generation"),
                        span,
                    ));
                }
                let result = self.lower_type_inner(target_ty, span, active_aliases);
                active_aliases.remove(&symbol);
                result
            }
            SymbolKind::TypeAlias { target: None, .. } => {
                Err(CodegenError::semantic_inconsistency(
                    format!("type alias `{sym_name}` has no resolved target type"),
                    span,
                ))
            }
            SymbolKind::Class { .. } => Err(CodegenError::unsupported(
                format!("`class {sym_name}` is not supported in codegen MVP"),
                span,
            )),
            SymbolKind::Interface { .. } => Err(CodegenError::unsupported(
                format!("`interface {sym_name}` is not supported in codegen MVP"),
                span,
            )),
            SymbolKind::Enum { .. } => Err(CodegenError::unsupported(
                format!("`enum {sym_name}` is not supported in codegen MVP"),
                span,
            )),
            _ => Err(CodegenError::semantic_inconsistency(
                format!("symbol `{sym_name}` is not a valid codegen type"),
                span,
            )),
        }
    }
}
