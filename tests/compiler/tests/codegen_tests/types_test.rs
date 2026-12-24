// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Tests for LLVM type lowering, symbol mangling, `E6xxx` diagnostics, and Phase 1 compilation.

use incolith_ast::{NodeId, Span};
use incolith_codegen_llvm::mangle::{
    mangle_function, mangle_global, mangle_struct_ctor, mangle_struct_method,
    mangle_struct_static_field, mangle_struct_static_method, mangle_struct_type, MAIN_FN,
    MODULE_INIT_DONE_GLOBAL, MODULE_INIT_FN,
};
use incolith_codegen_llvm::{
    compile_and_verify, compile_to_ir, CodeGenerator, CodegenErrorCode, CodegenOptions,
    LoweredTypeKind,
};
use incolith_diag::{render_diagnostic, ColorMode, FileId, RenderConfig};
use incolith_sema::{
    FnParamTy, FunctionTy, InferVarId, ModuleId, PointerWidth, ScopeId, SemanticModel, Symbol,
    SymbolKind, Visibility,
};

use crate::analyze_source;

/// Verifies LLVM type mappings for all primitive types under default 64-bit pointer width.
#[test]
fn test_primitive_type_mappings_64bit() {
    let model = SemanticModel::new();
    let codegen = CodeGenerator::new();
    let t = &model.types;

    let cases = [
        (t.i8(), "i8", LoweredTypeKind::Basic),
        (t.u8(), "i8", LoweredTypeKind::Basic),
        (t.i16(), "i16", LoweredTypeKind::Basic),
        (t.u16(), "i16", LoweredTypeKind::Basic),
        (t.i32(), "i32", LoweredTypeKind::Basic),
        (t.u32(), "i32", LoweredTypeKind::Basic),
        (t.i64(), "i64", LoweredTypeKind::Basic),
        (t.u64(), "i64", LoweredTypeKind::Basic),
        (t.isize(), "i64", LoweredTypeKind::Basic),
        (t.usize(), "i64", LoweredTypeKind::Basic),
        (t.f32(), "float", LoweredTypeKind::Basic),
        (t.f64(), "double", LoweredTypeKind::Basic),
        (t.bool(), "i1", LoweredTypeKind::Basic),
        (t.char(), "i32", LoweredTypeKind::Basic),
        (t.rawptr(), "ptr", LoweredTypeKind::Basic),
        (t.void(), "void", LoweredTypeKind::Void),
        (t.never(), "void", LoweredTypeKind::Never),
    ];

    for (ty_id, expected_ir, expected_kind) in cases {
        let desc = codegen
            .describe_type(ty_id, &model)
            .expect("primitive type lowering should succeed");
        assert_eq!(desc.llvm_ir, expected_ir);
        assert_eq!(desc.kind, expected_kind);
    }
}

/// Verifies that `isize` and `size_t`/`usize` map to `i32` when configured for 32-bit targets.
#[test]
fn test_pointer_sized_primitives_32bit() {
    let model = SemanticModel::new();
    let codegen =
        CodeGenerator::with_options(CodegenOptions::new().with_pointer_width(PointerWidth::Bits32));

    let isize_desc = codegen
        .describe_type(model.types.isize(), &model)
        .expect("isize lowering should succeed");
    let usize_desc = codegen
        .describe_type(model.types.usize(), &model)
        .expect("usize lowering should succeed");

    assert_eq!(isize_desc.llvm_ir, "i32");
    assert_eq!(usize_desc.llvm_ir, "i32");
}

/// Verifies that pointers and stack references map to LLVM opaque `ptr` and reject unresolved targets.
#[test]
fn test_pointer_and_reference_mappings() {
    let mut model = SemanticModel::new();
    let codegen = CodeGenerator::new();

    let ptr_int = model.types.intern_pointer(model.types.i32(), false);
    let ptr_const_double = model.types.intern_pointer(model.types.f64(), true);
    let ref_bool = model.types.intern_reference(model.types.bool(), false);
    let ptr_void = model.types.intern_pointer(model.types.void(), false);

    for ty_id in [ptr_int, ptr_const_double, ref_bool, ptr_void] {
        let desc = codegen
            .describe_type(ty_id, &model)
            .expect("pointer/reference lowering should succeed");
        assert_eq!(desc.llvm_ir, "ptr");
        assert_eq!(desc.kind, LoweredTypeKind::Basic);
    }

    let ptr_err = model.types.intern_pointer(model.types.error(), false);
    let tv = model.types.intern_type_var(InferVarId::new(0));
    let ref_tv = model.types.intern_reference(tv, false);

    for bad_ty in [ptr_err, ref_tv] {
        let err = codegen
            .describe_type(bad_ty, &model)
            .expect_err("unresolved pointee should fail with E6002");
        assert_eq!(err.code, CodegenErrorCode::SemanticInconsistency);
    }
}

/// Verifies that `void` and `never` are rejected with `E6002` in value positions.
#[test]
fn test_void_and_never_rejected_in_value_position() {
    let model = SemanticModel::new();
    let codegen = CodeGenerator::new();

    for ty_id in [model.types.void(), model.types.never()] {
        let err = codegen
            .describe_basic_type(ty_id, &model)
            .expect_err("non-value type should fail in value position");
        assert_eq!(err.code, CodegenErrorCode::SemanticInconsistency);
    }
}

/// Verifies LLVM function signature lowering and rejection of generic/variadic functions.
#[test]
fn test_function_type_lowering() {
    let model = SemanticModel::new();
    let codegen = CodeGenerator::new();

    let sig1 = FunctionTy {
        type_param_count: 0,
        params: vec![
            FnParamTy::required(model.types.i32()),
            FnParamTy::required(model.types.f64()),
        ],
        is_variadic: false,
        ret: model.types.bool(),
        type_predicate: None,
    };
    let ir1 = codegen
        .describe_function_type(&sig1, &model)
        .expect("simple function signature should lower");
    assert_eq!(ir1, "i1 (i32, double)");

    let sig_void = FunctionTy {
        type_param_count: 0,
        params: Vec::new(),
        is_variadic: false,
        ret: model.types.void(),
        type_predicate: None,
    };
    assert_eq!(
        codegen
            .describe_function_type(&sig_void, &model)
            .expect("void return function signature should lower"),
        "void ()"
    );

    let sig_never = FunctionTy {
        type_param_count: 0,
        params: vec![FnParamTy::required(model.types.i32())],
        is_variadic: false,
        ret: model.types.never(),
        type_predicate: None,
    };
    assert_eq!(
        codegen
            .describe_function_type(&sig_never, &model)
            .expect("never return function signature should lower"),
        "void (i32)"
    );

    let sig_generic = FunctionTy {
        type_param_count: 1,
        params: Vec::new(),
        is_variadic: false,
        ret: model.types.void(),
        type_predicate: None,
    };
    assert_eq!(
        codegen
            .describe_function_type(&sig_generic, &model)
            .expect_err("generic function should fail with E6001")
            .code,
        CodegenErrorCode::UnsupportedFeature
    );

    let sig_variadic = FunctionTy {
        type_param_count: 0,
        params: Vec::new(),
        is_variadic: true,
        ret: model.types.void(),
        type_predicate: None,
    };
    assert_eq!(
        codegen
            .describe_function_type(&sig_variadic, &model)
            .expect_err("variadic function should fail with E6001")
            .code,
        CodegenErrorCode::UnsupportedFeature
    );
}

/// Verifies that MVP-excluded types return `E6001` cleanly without panicking.
#[test]
fn test_unsupported_types_emit_e6001() {
    let mut model = SemanticModel::new();
    let codegen = CodeGenerator::new();

    let fixed_arr = model.types.intern_fixed_array(model.types.i32(), 4);
    let tuple_ty = model
        .types
        .intern_tuple(vec![model.types.i32(), model.types.bool()]);
    let anon_struct = model.types.intern_anonymous_struct(Vec::new(), Vec::new());
    let fn_val = model.types.intern_function(FunctionTy {
        type_param_count: 0,
        params: Vec::new(),
        is_variadic: false,
        ret: model.types.void(),
        type_predicate: None,
    });
    let tp_sym = model.symbols.declare_unbound(Symbol::new(
        "T",
        SymbolKind::TypeParam {
            owner: model.prelude.object,
            index: 0,
            constraint: None,
            default: None,
        },
        ModuleId::PRELUDE,
        FileId::DUMMY,
        Span::DUMMY,
        Visibility::Public,
    ));
    let tp_ty = model.types.intern_type_param(tp_sym, 0);

    let enum_sym = model.symbols.declare_unbound(Symbol::new(
        "Color",
        SymbolKind::Enum {
            type_params: Vec::new(),
            member_scope: ScopeId::DUMMY,
            tag_type: None,
            is_numeric_only: true,
        },
        ModuleId::new(0),
        FileId::new(0),
        Span::DUMMY,
        Visibility::Public,
    ));
    let enum_ty = model.types.intern_named(enum_sym, Vec::new());

    let unsupported = [
        model.types.string(),
        model.prelude.object_ty,
        fixed_arr,
        tuple_ty,
        anon_struct,
        fn_val,
        tp_ty,
        enum_ty,
        model.types.self_type(),
    ];

    for ty_id in unsupported {
        let err = codegen
            .describe_type(ty_id, &model)
            .expect_err("MVP-excluded type should fail with E6001");
        assert_eq!(err.code, CodegenErrorCode::UnsupportedFeature);
    }
}

/// Verifies that unresolved or erroneous semantic types return `E6002`.
#[test]
fn test_unresolved_types_emit_e6002() {
    let mut model = SemanticModel::new();
    let codegen = CodeGenerator::new();

    let tv = model.types.intern_type_var(InferVarId::new(0));
    let il = model.types.intern_int_literal(InferVarId::new(1));

    for ty_id in [model.types.error(), tv, il] {
        let err = codegen
            .describe_type(ty_id, &model)
            .expect_err("unresolved semantic type should fail with E6002");
        assert_eq!(err.code, CodegenErrorCode::SemanticInconsistency);
    }
}

/// Verifies that empty programs and compile-time `type` aliases compile and verify cleanly.
#[test]
fn test_empty_program_and_type_alias_compile_to_valid_ir() {
    for src in ["", "type MyInt = int;\n"] {
        let (_sources, _fid, program, sema_out) = analyze_source(src);
        let output = compile_and_verify(&program, &sema_out.model)
            .expect("empty program / type alias should verify cleanly");
        assert_eq!(output.module_name, "incolith_module");
        assert!(output.ir.contains("ModuleID = 'incolith_module'"));
    }
}

/// Verifies that unsupported top-level constructs emit `E6001` with non-dummy `Span` and render cleanly.
#[test]
fn test_unsupported_top_level_constructs_emit_e6001_diagnostic() {
    let cases = [
        ("class Foo { x: int = 1; }\n", "class"),
        ("interface Drawable { draw(): void; }\n", "interface"),
        ("enum Color { Red, Blue }\n", "enum"),
        ("struct Box<T> { val: T; }\n", "generic struct"),
    ];

    for (src, label) in cases {
        let (sources, fid, program, sema_out) = analyze_source(src);
        let err = compile_to_ir(&program, &sema_out.model)
            .expect_err(&format!("{label} should emit E6001 in codegen MVP"));
        assert_eq!(err.code, CodegenErrorCode::UnsupportedFeature);
        assert_eq!(err.file_id, Some(fid));
        let span = err.span.expect("E6001 should carry a source span");
        assert!(!span.is_dummy(), "span for {label} must not be dummy");

        let diag = err.to_diagnostic(fid);
        assert_eq!(diag.code, Some("E6001"));
        let rendered = render_diagnostic(
            &diag,
            &sources,
            &RenderConfig::new().with_color(ColorMode::Never),
        );
        assert!(
            rendered.contains("error[E6001]"),
            "missing rendered E6001 header for {label}:\n{rendered}"
        );
        assert!(
            rendered.contains("test.inh:1:"),
            "missing source location in rendered diagnostic for {label}:\n{rendered}"
        );
    }

    // Ensure `NodeId` and `Span` bounds remain sound on empty semantic models without entry modules.
    let empty_model = SemanticModel::new();
    let empty_prog = incolith_ast::Program::empty(Span::DUMMY);
    let _ = NodeId::DUMMY;
    let err = compile_to_ir(&empty_prog, &empty_model)
        .expect_err("model without entry module should return E6002");
    assert_eq!(err.code, CodegenErrorCode::SemanticInconsistency);
}

/// Verifies deterministic symbol mangling rules and module-init constants.
#[test]
fn test_symbol_mangling_conventions() {
    assert_eq!(MAIN_FN, "main");
    assert_eq!(MODULE_INIT_FN, "__incolith_module_init");
    assert_eq!(MODULE_INIT_DONE_GLOBAL, "__incolith_module_init_done");

    assert_eq!(mangle_function("main"), "main");
    assert_eq!(mangle_function("fib"), "__ih_f3_fib");
    assert_eq!(mangle_global("count"), "__ih_g5_count");
    assert_eq!(mangle_struct_type("Point"), "__ih_s5_Point");
    assert_eq!(mangle_struct_ctor("Point"), "__ih_s5_Point_c");
    assert_eq!(mangle_struct_method("Point", "len"), "__ih_s5_Point_m3_len");
    assert_eq!(
        mangle_struct_static_method("Point", "zero"),
        "__ih_s5_Point_sm4_zero"
    );
    assert_eq!(
        mangle_struct_static_field("Config", "count"),
        "__ih_s6_Config_sf5_count"
    );

    // Ensure collision-prone names map to distinct LLVM symbols.
    assert_ne!(
        mangle_struct_ctor("Foo"),
        mangle_struct_method("Foo", "ctor")
    );
    assert_ne!(
        mangle_struct_static_method("Foo", "bar"),
        mangle_struct_method("Foo", "static__bar")
    );
    assert_ne!(
        mangle_struct_static_method("A", "b"),
        mangle_struct_method("A__static", "b")
    );
    assert_ne!(mangle_function("main"), mangle_global("main"));
}

/// Verifies that `CodeGenerator::describe_type` lowers a concrete `struct` type to `%__ih_s<len>_...`.
#[test]
fn test_describe_concrete_struct_type() {
    let src = r#"
struct Vec2 {
    x: double;
    y: double;
}
"#;
    let (_sources, _fid, _program, sema_out) = analyze_source(src);
    let entry = sema_out.model.entry_module().unwrap();
    let vec_sym = sema_out
        .model
        .symbols
        .lookup(entry.root_scope, "Vec2")
        .unwrap();
    let vec_ty = sema_out.model.symbols.get(vec_sym).ty.unwrap();
    let desc = CodeGenerator::new()
        .describe_type(vec_ty, &sema_out.model)
        .expect("concrete struct type lowering should succeed");
    assert_eq!(desc.kind, LoweredTypeKind::Basic);
    assert_eq!(desc.llvm_ir, "%__ih_s4_Vec2 = type { double, double }");
}

/// Verifies that non-C-ABI `main` signatures fail cleanly with `E6001` in MVP codegen.
#[test]
fn test_invalid_main_signature_emits_e6001() {
    for src in [
        "function main(x: int): int { return x; }\n",
        "function main(): double { return 1.0; }\n",
    ] {
        let (_sources, fid, program, sema_out) = analyze_source(src);
        let err = compile_to_ir(&program, &sema_out.model)
            .expect_err("invalid `main` signature should fail with E6001");
        assert_eq!(err.code, CodegenErrorCode::UnsupportedFeature);
        assert_eq!(err.file_id, Some(fid));
        assert!(err.span.is_some_and(|s| !s.is_dummy()));
    }
}

/// Verifies that `with_jit` rejects pointer widths that differ from the host with `E6005`.
#[test]
fn test_with_jit_rejects_mismatched_pointer_width_with_e6005() {
    let mismatched_width = if std::mem::size_of::<usize>() == 8 {
        PointerWidth::Bits32
    } else {
        PointerWidth::Bits64
    };
    let src = "function answer(): int { return 42; }\n";
    let (_sources, fid, program, sema_out) = analyze_source(src);
    let cg =
        CodeGenerator::with_options(CodegenOptions::new().with_pointer_width(mismatched_width));

    // IR compilation for non-host pointer widths must still succeed.
    cg.compile_and_verify(&program, &sema_out.model)
        .expect("cross-width IR verification should remain enabled");

    // JIT execution must be rejected before instantiating an ExecutionEngine.
    let err = cg
        .with_jit(&program, &sema_out.model, |_jit| -> Result<(), _> {
            panic!("JIT closure must not be invoked when pointer width mismatches host");
        })
        .expect_err("with_jit with non-host pointer width must fail with E6005");
    assert_eq!(err.code, CodegenErrorCode::JitExecutionFailed);
    assert_eq!(err.file_id, Some(fid));
}
