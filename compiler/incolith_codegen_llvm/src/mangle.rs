// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Deterministic, collision-free LLVM symbol name mangling using length-prefixed identifiers.

/// Unmangled entry point function name expected by the native linker and JIT runner.
pub const MAIN_FN: &str = "main";

/// Synthesized module initialization function executing top-level bindings and statements.
pub const MODULE_INIT_FN: &str = "__incolith_module_init";

/// Guard flag preventing duplicate execution of [`MODULE_INIT_FN`].
pub const MODULE_INIT_DONE_GLOBAL: &str = "__incolith_module_init_done";

/// Returns the LLVM symbol name for a top-level Incolith function.
///
/// Preserves `"main"` as the entry point while encoding all other functions with
/// length-prefixed `__ih_f<len>_<name>` to prevent symbol collisions.
#[inline]
pub fn mangle_function(name: &str) -> String {
    if name == MAIN_FN {
        MAIN_FN.to_string()
    } else {
        format!("__ih_f{}_{name}", name.len())
    }
}

/// Returns the LLVM global variable symbol name for a module-level `let` or `const` binding.
#[inline]
pub fn mangle_global(name: &str) -> String {
    format!("__ih_g{}_{name}", name.len())
}

/// Returns the named LLVM struct type identifier for a Incolith `struct` declaration.
#[inline]
pub fn mangle_struct_type(struct_name: &str) -> String {
    format!("__ih_s{}_{struct_name}", struct_name.len())
}

/// Returns the LLVM symbol name for a `struct` constructor (`void(ptr %this, ...)`).
#[inline]
pub fn mangle_struct_ctor(struct_name: &str) -> String {
    format!("__ih_s{}_{struct_name}_c", struct_name.len())
}

/// Returns the LLVM symbol name for a `struct` instance method (`Ret(ptr %this, ...)`).
#[inline]
pub fn mangle_struct_method(struct_name: &str, method_name: &str) -> String {
    format!(
        "__ih_s{}_{struct_name}_m{}_{method_name}",
        struct_name.len(),
        method_name.len()
    )
}

/// Returns the LLVM symbol name for a `struct` static method.
#[inline]
pub fn mangle_struct_static_method(struct_name: &str, method_name: &str) -> String {
    format!(
        "__ih_s{}_{struct_name}_sm{}_{method_name}",
        struct_name.len(),
        method_name.len()
    )
}

/// Returns the LLVM global variable symbol name for a `struct` static field.
#[inline]
pub fn mangle_struct_static_field(struct_name: &str, field_name: &str) -> String {
    format!(
        "__ih_s{}_{struct_name}_sf{}_{field_name}",
        struct_name.len(),
        field_name.len()
    )
}
