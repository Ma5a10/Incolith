// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Diagnostic code taxonomy and builder helpers for `incolith_sema`.

use std::fmt;

use incolith_ast::Span;
use incolith_diag::{Diagnostic, FileId};

/// Categorized diagnostic codes emitted by `incolith_sema`.
///
/// Code ranges:
/// - `E1xxx`: Name & scope resolution
/// - `E2xxx`: Type resolution, inference & subtyping
/// - `E3xxx`: Control flow, mutability & safety
/// - `E4xxx`: C-FFI & `unsafe`
/// - `E5xxx`: Module system & compiler limits
/// - `W1xxx`: Semantic warnings
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SemaErrorCode {
    // E1xxx: Name & Scope Resolution
    UndefinedSymbol,
    UndefinedType,
    DuplicateDefinition,
    DuplicateMember,
    InaccessibleMember,
    UndefinedMember,
    InvalidSelfOrSuper,
    InvalidDeclaration,

    // E2xxx: Type Resolution, Inference & Subtyping
    TypeMismatch,
    CyclicTypeAlias,
    CyclicInheritance,
    RecursiveValueType,
    InvalidCastOrOperator,
    ArgumentCountMismatch,
    MissingTypeAnnotation,
    CannotInferWithoutContext,
    GenericArgumentError,
    InterfaceConformanceError,
    IntegerLiteralOutOfRange,
    InvalidFixedArraySize,
    InvalidObjectOrDictLiteral,

    // E3xxx: Control Flow, Mutability & Safety
    UseBeforeAssignment,
    ImmutableMutation,
    MutatingMethodOnConst,
    NonExhaustiveSwitch,
    MissingReturn,
    InvalidControlFlowContext,
    ReferenceEscape,
    BorrowConflict,
    NotSendable,

    // E4xxx: C-FFI & unsafe
    UnsafeRequired,
    NotFfiSafe,
    ClosureInFfiCallback,
    InvalidExternOrAttribute,
    CStringSafetyViolation,

    // E5xxx: Module System & Limits
    ModuleNotFound,
    CyclicModuleDependency,
    UnresolvedImportExport,
    LimitExceeded,

    // W1xxx: Warnings
    UnusedBinding,
    UnreachableCode,
}

impl SemaErrorCode {
    /// Returns the string code (e.g. `"E1001"`, `"W1001"`).
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::UndefinedSymbol => "E1001",
            Self::UndefinedType => "E1002",
            Self::DuplicateDefinition => "E1003",
            Self::DuplicateMember => "E1004",
            Self::InaccessibleMember => "E1005",
            Self::UndefinedMember => "E1006",
            Self::InvalidSelfOrSuper => "E1007",
            Self::InvalidDeclaration => "E1008",

            Self::TypeMismatch => "E2001",
            Self::CyclicTypeAlias => "E2002",
            Self::CyclicInheritance => "E2003",
            Self::RecursiveValueType => "E2004",
            Self::InvalidCastOrOperator => "E2005",
            Self::ArgumentCountMismatch => "E2006",
            Self::MissingTypeAnnotation => "E2007",
            Self::CannotInferWithoutContext => "E2008",
            Self::GenericArgumentError => "E2009",
            Self::InterfaceConformanceError => "E2010",
            Self::IntegerLiteralOutOfRange => "E2011",
            Self::InvalidFixedArraySize => "E2012",
            Self::InvalidObjectOrDictLiteral => "E2013",

            Self::UseBeforeAssignment => "E3001",
            Self::ImmutableMutation => "E3002",
            Self::MutatingMethodOnConst => "E3003",
            Self::NonExhaustiveSwitch => "E3004",
            Self::MissingReturn => "E3005",
            Self::InvalidControlFlowContext => "E3006",
            Self::ReferenceEscape => "E3007",
            Self::BorrowConflict => "E3008",
            Self::NotSendable => "E3009",

            Self::UnsafeRequired => "E4001",
            Self::NotFfiSafe => "E4002",
            Self::ClosureInFfiCallback => "E4003",
            Self::InvalidExternOrAttribute => "E4004",
            Self::CStringSafetyViolation => "E4005",

            Self::ModuleNotFound => "E5001",
            Self::CyclicModuleDependency => "E5002",
            Self::UnresolvedImportExport => "E5003",
            Self::LimitExceeded => "E5004",

            Self::UnusedBinding => "W1001",
            Self::UnreachableCode => "W1002",
        }
    }
}

impl fmt::Display for SemaErrorCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Builds an error-level [`Diagnostic`] with a primary span in `file_id`.
#[inline]
pub fn error(
    code: SemaErrorCode,
    file_id: FileId,
    span: Span,
    message: impl Into<String>,
) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(code.as_str())
        .with_primary_span(file_id, span)
}

/// Builds a warning-level [`Diagnostic`] with a primary span in `file_id`.
#[inline]
pub fn warning(
    code: SemaErrorCode,
    file_id: FileId,
    span: Span,
    message: impl Into<String>,
) -> Diagnostic {
    Diagnostic::warning(message)
        .with_code(code.as_str())
        .with_primary_span(file_id, span)
}

/// Builds a duplicate definition error (`E1003`) pointing to both the redeclaration and prior declaration.
pub fn duplicate_definition(
    file_id: FileId,
    span: Span,
    name: &str,
    prev_file_id: FileId,
    prev_span: Span,
) -> Diagnostic {
    let mut diag = Diagnostic::error(format!("Duplicate definition of `{}`", name))
        .with_code(SemaErrorCode::DuplicateDefinition.as_str())
        .with_primary_label(file_id, span, format!("`{}` redefined here", name));
    if !prev_span.is_dummy() {
        diag = diag.with_secondary_label(
            prev_file_id,
            prev_span,
            format!("previous definition of `{}` is here", name),
        );
    }
    diag
}

/// Builds an undefined symbol error (`E1001`).
pub fn undefined_symbol(file_id: FileId, span: Span, name: &str) -> Diagnostic {
    Diagnostic::error(format!("Cannot find symbol `{}` in this scope", name))
        .with_code(SemaErrorCode::UndefinedSymbol.as_str())
        .with_primary_label(file_id, span, "not found in this scope")
}

/// Builds an undefined type error (`E1002`).
pub fn undefined_type(file_id: FileId, span: Span, name: &str) -> Diagnostic {
    Diagnostic::error(format!("Cannot find type `{}` in this scope", name))
        .with_code(SemaErrorCode::UndefinedType.as_str())
        .with_primary_label(file_id, span, "unknown type")
}

/// Builds a type mismatch error (`E2001`).
pub fn type_mismatch(file_id: FileId, span: Span, expected: &str, found: &str) -> Diagnostic {
    Diagnostic::error(format!(
        "Type mismatch: expected `{}`, found `{}`",
        expected, found
    ))
    .with_code(SemaErrorCode::TypeMismatch.as_str())
    .with_primary_label(
        file_id,
        span,
        format!("expected `{}`, found `{}`", expected, found),
    )
}

/// Builds a duplicate member error (`E1004`) pointing to both the redeclaration and prior member.
pub fn duplicate_member(
    file_id: FileId,
    span: Span,
    owner_name: &str,
    member_name: &str,
    prev_file_id: FileId,
    prev_span: Span,
) -> Diagnostic {
    let mut diag = Diagnostic::error(format!(
        "Duplicate member `{}` in `{}`",
        member_name, owner_name
    ))
    .with_code(SemaErrorCode::DuplicateMember.as_str())
    .with_primary_label(file_id, span, format!("`{}` redeclared here", member_name));
    if !prev_span.is_dummy() {
        diag = diag.with_secondary_label(
            prev_file_id,
            prev_span,
            format!("previous declaration of `{}` is here", member_name),
        );
    }
    diag
}

/// Builds a missing type annotation error (`E2007`).
pub fn missing_type_annotation(file_id: FileId, span: Span, subject: &str) -> Diagnostic {
    Diagnostic::error(format!("Missing type annotation for {}", subject))
        .with_code(SemaErrorCode::MissingTypeAnnotation.as_str())
        .with_primary_label(file_id, span, "explicit type annotation is required here")
}

/// Builds a cyclic type alias error (`E2002`).
pub fn cyclic_type_alias(file_id: FileId, span: Span, cycle_desc: &str) -> Diagnostic {
    Diagnostic::error(format!("Cyclic type alias detected: {}", cycle_desc))
        .with_code(SemaErrorCode::CyclicTypeAlias.as_str())
        .with_primary_label(file_id, span, "cyclic type alias")
        .with_hint("Use a nominal `class`, `struct`, `interface`, or `enum` for recursive types.")
}

/// Builds a cyclic inheritance error (`E2003`).
pub fn cyclic_inheritance(file_id: FileId, span: Span, cycle_desc: &str) -> Diagnostic {
    Diagnostic::error(format!("Cyclic inheritance detected: {}", cycle_desc))
        .with_code(SemaErrorCode::CyclicInheritance.as_str())
        .with_primary_label(file_id, span, "inheritance cycle involves this type")
}

/// Builds a recursive value-type error (`E2004`).
pub fn recursive_value_type(
    file_id: FileId,
    span: Span,
    type_name: &str,
    detail: &str,
) -> Diagnostic {
    Diagnostic::error(format!(
        "Recursive value type `{}` has infinite size: {}",
        type_name, detail
    ))
    .with_code(SemaErrorCode::RecursiveValueType.as_str())
    .with_primary_label(file_id, span, "recursive inline value containment here")
    .with_hint(
        "Break the cycle with a `class`, raw pointer (`*T`), dynamic array (`T[]`), or `Box<T>`.",
    )
}

/// Builds a generic argument / type parameter error (`E2009`).
pub fn generic_argument_error(
    file_id: FileId,
    span: Span,
    message: impl Into<String>,
) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::GenericArgumentError.as_str())
        .with_primary_label(file_id, span, "invalid generic type arguments")
}

/// Builds an invalid fixed-length array size error (`E2012`).
pub fn invalid_fixed_array_size(
    file_id: FileId,
    span: Span,
    message: impl Into<String>,
) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::InvalidFixedArraySize.as_str())
        .with_primary_label(file_id, span, "invalid fixed-length array size")
}

/// Builds an invalid `this` / `Self` / `super` usage error (`E1007`).
pub fn invalid_self_or_super(
    file_id: FileId,
    span: Span,
    message: impl Into<String>,
) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::InvalidSelfOrSuper.as_str())
        .with_primary_label(file_id, span, "invalid `Self`/`this` type usage")
}

/// Builds an invalid declaration or modifier error (`E1008`).
pub fn invalid_declaration(file_id: FileId, span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::InvalidDeclaration.as_str())
        .with_primary_span(file_id, span)
}

/// Builds an unresolved import/export symbol error (`E5003`).
pub fn unresolved_import_export(file_id: FileId, span: Span, name: &str) -> Diagnostic {
    Diagnostic::error(format!(
        "Cannot find exported symbol `{}` in this module",
        name
    ))
    .with_code(SemaErrorCode::UnresolvedImportExport.as_str())
    .with_primary_label(file_id, span, "not declared in this module")
}

/// Builds a module-not-found error (`E5001`) when resolving an import or re-export specifier.
pub fn module_not_found(file_id: FileId, span: Span, specifier: &str, reason: &str) -> Diagnostic {
    let mut diag = Diagnostic::error(format!("Cannot find module `{}`", specifier))
        .with_code(SemaErrorCode::ModuleNotFound.as_str())
        .with_primary_label(file_id, span, "module could not be resolved");
    if !reason.is_empty() {
        diag = diag.with_note(reason.to_string());
    }
    diag
}

/// Builds a cyclic module dependency error (`E5002`).
pub fn cyclic_module_dependency(file_id: FileId, span: Span, cycle_desc: &str) -> Diagnostic {
    Diagnostic::error(format!("Cyclic module dependency detected: {}", cycle_desc))
        .with_code(SemaErrorCode::CyclicModuleDependency.as_str())
        .with_primary_label(file_id, span, "cyclic import here")
        .with_hint(
            "Break the circular dependency by moving shared declarations into a separate module.",
        )
}

/// Builds an unresolved named import/re-export error (`E5003`) targeting another module.
pub fn unresolved_import_from_module(
    file_id: FileId,
    span: Span,
    name: &str,
    module_specifier: &str,
) -> Diagnostic {
    Diagnostic::error(format!(
        "Module `{}` does not export `{}`",
        module_specifier, name
    ))
    .with_code(SemaErrorCode::UnresolvedImportExport.as_str())
    .with_primary_label(
        file_id,
        span,
        format!("`{}` is not exported by `{}`", name, module_specifier),
    )
}

/// Builds a missing default export error (`E5003`) when importing a default binding.
pub fn missing_default_export(file_id: FileId, span: Span, module_specifier: &str) -> Diagnostic {
    Diagnostic::error(format!(
        "Module `{}` does not have a default export",
        module_specifier
    ))
    .with_code(SemaErrorCode::UnresolvedImportExport.as_str())
    .with_primary_label(
        file_id,
        span,
        format!("no `export default` in `{}`", module_specifier),
    )
}

/// Builds an undefined member error (`E1006`).
pub fn undefined_member(
    file_id: FileId,
    span: Span,
    ty_name: &str,
    member_name: &str,
) -> Diagnostic {
    Diagnostic::error(format!(
        "Property or method `{}` does not exist on type `{}`",
        member_name, ty_name
    ))
    .with_code(SemaErrorCode::UndefinedMember.as_str())
    .with_primary_label(
        file_id,
        span,
        format!("unknown member `{}` on `{}`", member_name, ty_name),
    )
}

/// Builds an invalid cast or operator usage error (`E2005`).
pub fn invalid_cast_or_operator(
    file_id: FileId,
    span: Span,
    message: impl Into<String>,
) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::InvalidCastOrOperator.as_str())
        .with_primary_span(file_id, span)
}

/// Builds an argument count mismatch error (`E2006`).
pub fn argument_count_mismatch(
    file_id: FileId,
    span: Span,
    message: impl Into<String>,
) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::ArgumentCountMismatch.as_str())
        .with_primary_span(file_id, span)
}

/// Builds a type inference failure error when context is missing (`E2008`).
pub fn cannot_infer_without_context(
    file_id: FileId,
    span: Span,
    message: impl Into<String>,
) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::CannotInferWithoutContext.as_str())
        .with_primary_label(file_id, span, "type annotation or context required")
}

/// Builds an integer literal out-of-range error (`E2011`).
pub fn integer_literal_out_of_range(
    file_id: FileId,
    span: Span,
    val: i128,
    ty_name: &str,
    min: i128,
    max: i128,
) -> Diagnostic {
    Diagnostic::error(format!(
        "Integer literal `{}` is out of range for `{}` ({}..={})",
        val, ty_name, min, max
    ))
    .with_code(SemaErrorCode::IntegerLiteralOutOfRange.as_str())
    .with_primary_label(
        file_id,
        span,
        format!("value `{}` does not fit in `{}`", val, ty_name),
    )
}

/// Builds an immutable mutation error (`E3002`).
pub fn immutable_mutation(file_id: FileId, span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::ImmutableMutation.as_str())
        .with_primary_span(file_id, span)
}

/// Builds an inaccessible member error (`E1005`) pointing to the member access and optional declaration.
pub fn inaccessible_member(
    file_id: FileId,
    span: Span,
    owner_name: &str,
    member_name: &str,
    vis_label: &str,
    decl_file_id: FileId,
    decl_span: Span,
) -> Diagnostic {
    let mut diag = Diagnostic::error(format!(
        "Member `{}` of `{}` is {} and not accessible here",
        member_name, owner_name, vis_label
    ))
    .with_code(SemaErrorCode::InaccessibleMember.as_str())
    .with_primary_label(
        file_id,
        span,
        format!("{} member `{}` cannot be accessed", vis_label, member_name),
    );
    if !decl_span.is_dummy() {
        diag = diag.with_secondary_label(
            decl_file_id,
            decl_span,
            format!("`{}` declared {} here", member_name, vis_label),
        );
    }
    diag
}

/// Builds an interface conformance or object-safety error (`E2010`).
pub fn interface_conformance_error(
    file_id: FileId,
    span: Span,
    message: impl Into<String>,
) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::InterfaceConformanceError.as_str())
        .with_primary_span(file_id, span)
}

/// Builds an invalid control-flow statement context error (`E3006`).
pub fn invalid_control_flow(file_id: FileId, span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::InvalidControlFlowContext.as_str())
        .with_primary_span(file_id, span)
}

/// Builds a compiler limit exceeded error (`E5004`), e.g. when recursion depth overflows.
pub fn limit_exceeded(file_id: FileId, span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::LimitExceeded.as_str())
        .with_primary_span(file_id, span)
}

/// Builds a non-exhaustive `switch` error (`E3004`).
pub fn non_exhaustive_switch(
    file_id: FileId,
    span: Span,
    message: impl Into<String>,
) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::NonExhaustiveSwitch.as_str())
        .with_primary_span(file_id, span)
}

/// Builds an unreachable code or match arm warning (`W1002`).
pub fn unreachable_code(file_id: FileId, span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::warning(message)
        .with_code(SemaErrorCode::UnreachableCode.as_str())
        .with_primary_span(file_id, span)
}

/// Builds a use-before-assignment error (`E3001`).
pub fn use_before_assignment(file_id: FileId, span: Span, name: &str) -> Diagnostic {
    Diagnostic::error(format!(
        "Variable `{}` is used before being definitely assigned",
        name
    ))
    .with_code(SemaErrorCode::UseBeforeAssignment.as_str())
    .with_primary_label(file_id, span, "used before definite assignment")
}

/// Builds a mutating-method-on-immutable-receiver error (`E3003`).
pub fn mutating_method_on_const(
    file_id: FileId,
    span: Span,
    message: impl Into<String>,
) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::MutatingMethodOnConst.as_str())
        .with_primary_span(file_id, span)
}

/// Builds a missing-return error (`E3005`) for a non-`void` or `never` callable.
pub fn missing_return(file_id: FileId, span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::MissingReturn.as_str())
        .with_primary_span(file_id, span)
}

/// Builds a second-class borrow escape error (`E3007`).
pub fn reference_escape(file_id: FileId, span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::ReferenceEscape.as_str())
        .with_primary_span(file_id, span)
}

/// Builds a local borrow exclusivity / aliasing conflict error (`E3008`).
pub fn borrow_conflict(file_id: FileId, span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::BorrowConflict.as_str())
        .with_primary_span(file_id, span)
}

/// Builds a thread-safety / `Sendable` violation error (`E3009`).
pub fn not_sendable(file_id: FileId, span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::NotSendable.as_str())
        .with_primary_span(file_id, span)
}

/// Builds an `unsafe`-required error (`E4001`) for an unsafe FFI, pointer, or union operation.
pub fn unsafe_required(file_id: FileId, span: Span, operation: &str) -> Diagnostic {
    Diagnostic::error(format!("{} requires an `unsafe` block", operation))
        .with_code(SemaErrorCode::UnsafeRequired.as_str())
        .with_primary_label(file_id, span, "unsafe operation outside `unsafe` block")
        .with_hint("Wrap this operation in `unsafe { ... }`.")
}

/// Builds a non-FFI-safe type error (`E4002`) for `extern`, `VaList`, variadic, or `#[repr(union)]` boundaries.
pub fn not_ffi_safe(file_id: FileId, span: Span, ty_name: &str, reason: &str) -> Diagnostic {
    Diagnostic::error(format!("Type `{}` is not FFI-safe: {}", ty_name, reason))
        .with_code(SemaErrorCode::NotFfiSafe.as_str())
        .with_primary_label(file_id, span, "not FFI-safe")
}

/// Builds a capturing-closure-in-FFI-callback error (`E4003`).
pub fn closure_in_ffi_callback(
    file_id: FileId,
    span: Span,
    message: impl Into<String>,
) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::ClosureInFfiCallback.as_str())
        .with_primary_label(file_id, span, "capturing closure cannot cross C ABI")
        .with_hint(
            "Pass a non-capturing function or arrow, and thread state through `rawptr` using `FFI.intoRaw` / `FFI.borrowRaw`.",
        )
}

/// Builds an invalid `extern`, ABI, `VaList`, or attribute error (`E4004`).
pub fn invalid_extern_or_attribute(
    file_id: FileId,
    span: Span,
    message: impl Into<String>,
) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::InvalidExternOrAttribute.as_str())
        .with_primary_span(file_id, span)
}

/// Builds a `CString` lifetime or `c"..."` literal safety error (`E4005`).
pub fn cstring_safety_violation(
    file_id: FileId,
    span: Span,
    message: impl Into<String>,
) -> Diagnostic {
    Diagnostic::error(message)
        .with_code(SemaErrorCode::CStringSafetyViolation.as_str())
        .with_primary_label(file_id, span, "dangling or invalid C string pointer")
}
