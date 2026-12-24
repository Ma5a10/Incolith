// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

use std::env;
use std::path::PathBuf;
use std::process::Command;

/// Configures MSVC linking against `LLVM-C.lib` when `llvm-sys` auto-linking is disabled.
fn main() {
    println!("cargo:rerun-if-env-changed=LLVM_SYS_231_PREFIX");

    if env::var("CARGO_CFG_TARGET_ENV").as_deref() != Ok("msvc") {
        return;
    }

    let lib_dir = resolve_llvm_lib_dir().expect(
        "failed to locate LLVM `lib` directory; set `LLVM_SYS_231_PREFIX` or add `llvm-config.exe` to `PATH`",
    );
    let llvm_c_lib = lib_dir.join("LLVM-C.lib");
    assert!(
        llvm_c_lib.exists(),
        "expected `{}` to exist for MSVC dynamic linking",
        llvm_c_lib.display()
    );

    println!("cargo:rustc-link-search=native={}", lib_dir.display());
    println!("cargo:rustc-link-lib=dylib=LLVM-C");
}

/// Resolves the LLVM `lib` directory from `LLVM_SYS_231_PREFIX` or `llvm-config --libdir`.
fn resolve_llvm_lib_dir() -> Option<PathBuf> {
    if let Some(prefix) = env::var_os("LLVM_SYS_231_PREFIX") {
        let candidate = PathBuf::from(prefix).join("lib");
        if candidate.is_dir() {
            return Some(candidate);
        }
    }

    let output = Command::new("llvm-config").arg("--libdir").output().ok()?;
    if !output.status.success() {
        return None;
    }
    let dir = String::from_utf8(output.stdout).ok()?;
    let trimmed = dir.trim();
    if trimmed.is_empty() {
        None
    } else {
        Some(PathBuf::from(trimmed))
    }
}
