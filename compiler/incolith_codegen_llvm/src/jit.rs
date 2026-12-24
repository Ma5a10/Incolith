// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Thread-safe LLVM native target initialization and `ExecutionEngine` JIT session facade.

use std::sync::OnceLock;

use inkwell::execution_engine::{ExecutionEngine, UnsafeFunctionPointer};
use inkwell::module::Module;
use inkwell::targets::{InitializationConfig, Target};

use crate::error::CodegenError;
use crate::{mangle, OptLevel};

static NATIVE_TARGET_INIT: OnceLock<Result<(), String>> = OnceLock::new();

/// Initializes the host native LLVM target once across all threads in the process.
pub fn init_native_target() -> Result<(), CodegenError> {
    let result = NATIVE_TARGET_INIT.get_or_init(|| {
        Target::initialize_native(&InitializationConfig::default()).map_err(|err| err.to_string())
    });

    match result {
        Ok(()) => Ok(()),
        Err(err) => Err(CodegenError::jit_error(format!(
            "failed to initialize native LLVM target: {err}"
        ))),
    }
}

/// Encapsulated LLVM JIT execution session hiding `inkwell` lifetimes from callers.
pub struct JitSession<'ctx> {
    execution_engine: ExecutionEngine<'ctx>,
}

impl<'ctx> JitSession<'ctx> {
    /// Creates a [`JitSession`] from a verified LLVM [`Module`] at the requested optimization level.
    pub(crate) fn from_module(
        module: &Module<'ctx>,
        opt_level: OptLevel,
    ) -> Result<Self, CodegenError> {
        init_native_target()?;
        let execution_engine = module
            .create_jit_execution_engine(opt_level.to_inkwell())
            .map_err(|err| {
                CodegenError::jit_error(format!("failed to create JIT execution engine: {err}"))
            })?;
        Ok(Self { execution_engine })
    }

    /// Returns `true` if `symbol` is defined and addressable in this JIT session.
    pub fn has_symbol(&self, symbol: &str) -> bool {
        self.execution_engine.get_function_address(symbol).is_ok()
    }

    /// Executes the synthesized `__incolith_module_init` function when present in the module.
    ///
    /// # Safety
    /// Executing `__incolith_module_init` runs generated JIT code that initializes module globals.
    pub unsafe fn run_module_init(&self) -> Result<(), CodegenError> {
        // SAFETY: `__incolith_module_init` is generated with signature `void()`.
        unsafe { self.call_raw_0::<()>(mangle::MODULE_INIT_FN) }
    }

    /// Looks up a zero-argument Incolith function by its source name and executes it.
    ///
    /// # Safety
    /// The caller must ensure `Return` matches the LLVM ABI return type of `incolith_name`.
    pub unsafe fn call_0<Return>(&self, incolith_name: &str) -> Result<Return, CodegenError>
    where
        unsafe extern "C" fn() -> Return: UnsafeFunctionPointer,
    {
        let symbol = mangle::mangle_function(incolith_name);
        // SAFETY: Caller guarantees `Return` matches the compiled function signature.
        unsafe { self.call_raw_0(&symbol) }
    }

    /// Looks up a one-argument Incolith function by its source name and executes it.
    ///
    /// # Safety
    /// The caller must ensure `Arg1` and `Return` match the LLVM ABI signature of `incolith_name`.
    pub unsafe fn call_1<Arg1, Return>(
        &self,
        incolith_name: &str,
        a1: Arg1,
    ) -> Result<Return, CodegenError>
    where
        unsafe extern "C" fn(Arg1) -> Return: UnsafeFunctionPointer,
    {
        let symbol = mangle::mangle_function(incolith_name);
        // SAFETY: Caller guarantees `(Arg1) -> Return` matches the compiled function signature.
        unsafe { self.call_raw_1(&symbol, a1) }
    }

    /// Looks up a two-argument Incolith function by its source name and executes it.
    ///
    /// # Safety
    /// The caller must ensure `Arg1`, `Arg2`, and `Return` match the LLVM ABI signature of `incolith_name`.
    pub unsafe fn call_2<Arg1, Arg2, Return>(
        &self,
        incolith_name: &str,
        a1: Arg1,
        a2: Arg2,
    ) -> Result<Return, CodegenError>
    where
        unsafe extern "C" fn(Arg1, Arg2) -> Return: UnsafeFunctionPointer,
    {
        let symbol = mangle::mangle_function(incolith_name);
        // SAFETY: Caller guarantees `(Arg1, Arg2) -> Return` matches the compiled function signature.
        unsafe { self.call_raw_2(&symbol, a1, a2) }
    }

    /// Looks up a three-argument Incolith function by its source name and executes it.
    ///
    /// # Safety
    /// The caller must ensure `Arg1`, `Arg2`, `Arg3`, and `Return` match the LLVM ABI signature of `incolith_name`.
    pub unsafe fn call_3<Arg1, Arg2, Arg3, Return>(
        &self,
        incolith_name: &str,
        a1: Arg1,
        a2: Arg2,
        a3: Arg3,
    ) -> Result<Return, CodegenError>
    where
        unsafe extern "C" fn(Arg1, Arg2, Arg3) -> Return: UnsafeFunctionPointer,
    {
        let symbol = mangle::mangle_function(incolith_name);
        // SAFETY: Caller guarantees `(Arg1, Arg2, Arg3) -> Return` matches the compiled function signature.
        unsafe { self.call_raw_3(&symbol, a1, a2, a3) }
    }

    /// Looks up a zero-argument function by its raw LLVM symbol name and executes it.
    ///
    /// # Safety
    /// The caller must ensure `Return` matches the LLVM ABI return type of `symbol`.
    pub unsafe fn call_raw_0<Return>(&self, symbol: &str) -> Result<Return, CodegenError>
    where
        unsafe extern "C" fn() -> Return: UnsafeFunctionPointer,
    {
        // SAFETY: Caller guarantees `unsafe extern "C" fn() -> Return` matches `symbol`.
        let func = unsafe { self.lookup_fn::<unsafe extern "C" fn() -> Return>(symbol)? };
        // SAFETY: Verified JIT function pointer matches the declared signature.
        Ok(unsafe { func.call() })
    }

    /// Looks up a one-argument function by its raw LLVM symbol name and executes it.
    ///
    /// # Safety
    /// The caller must ensure `Arg1` and `Return` match the LLVM ABI signature of `symbol`.
    pub unsafe fn call_raw_1<Arg1, Return>(
        &self,
        symbol: &str,
        a1: Arg1,
    ) -> Result<Return, CodegenError>
    where
        unsafe extern "C" fn(Arg1) -> Return: UnsafeFunctionPointer,
    {
        // SAFETY: Caller guarantees `unsafe extern "C" fn(Arg1) -> Return` matches `symbol`.
        let func = unsafe { self.lookup_fn::<unsafe extern "C" fn(Arg1) -> Return>(symbol)? };
        // SAFETY: Verified JIT function pointer matches the declared signature.
        Ok(unsafe { func.call(a1) })
    }

    /// Looks up a two-argument function by its raw LLVM symbol name and executes it.
    ///
    /// # Safety
    /// The caller must ensure `Arg1`, `Arg2`, and `Return` match the LLVM ABI signature of `symbol`.
    pub unsafe fn call_raw_2<Arg1, Arg2, Return>(
        &self,
        symbol: &str,
        a1: Arg1,
        a2: Arg2,
    ) -> Result<Return, CodegenError>
    where
        unsafe extern "C" fn(Arg1, Arg2) -> Return: UnsafeFunctionPointer,
    {
        // SAFETY: Caller guarantees `unsafe extern "C" fn(Arg1, Arg2) -> Return` matches `symbol`.
        let func = unsafe { self.lookup_fn::<unsafe extern "C" fn(Arg1, Arg2) -> Return>(symbol)? };
        // SAFETY: Verified JIT function pointer matches the declared signature.
        Ok(unsafe { func.call(a1, a2) })
    }

    /// Looks up a three-argument function by its raw LLVM symbol name and executes it.
    ///
    /// # Safety
    /// The caller must ensure `Arg1`, `Arg2`, `Arg3`, and `Return` match the LLVM ABI signature of `symbol`.
    pub unsafe fn call_raw_3<Arg1, Arg2, Arg3, Return>(
        &self,
        symbol: &str,
        a1: Arg1,
        a2: Arg2,
        a3: Arg3,
    ) -> Result<Return, CodegenError>
    where
        unsafe extern "C" fn(Arg1, Arg2, Arg3) -> Return: UnsafeFunctionPointer,
    {
        // SAFETY: Caller guarantees `unsafe extern "C" fn(Arg1, Arg2, Arg3) -> Return` matches `symbol`.
        let func =
            unsafe { self.lookup_fn::<unsafe extern "C" fn(Arg1, Arg2, Arg3) -> Return>(symbol)? };
        // SAFETY: Verified JIT function pointer matches the declared signature.
        Ok(unsafe { func.call(a1, a2, a3) })
    }

    /// Resolves a typed JIT function handle for `symbol`.
    ///
    /// # Safety
    /// The caller must ensure `F` matches the target function's LLVM ABI signature.
    unsafe fn lookup_fn<F: UnsafeFunctionPointer>(
        &self,
        symbol: &str,
    ) -> Result<inkwell::execution_engine::JitFunction<'_, F>, CodegenError> {
        // SAFETY: Delegated to caller's signature invariant.
        unsafe { self.execution_engine.get_function::<F>(symbol) }.map_err(|err| {
            CodegenError::jit_error(format!("failed to look up JIT symbol `{symbol}`: {err:?}"))
        })
    }
}
