// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Integration and unit test suite entry point for `incolith_sema`.
//!
//! All semantic analysis tests live under `tests/compiler/tests/sema_tests/`.

mod async_concurrency_test;
mod check_core_test;
mod collect_test;
mod collections_objects_test;
mod data_oriented_foundation_test;
mod diagnostic_test;
mod error_optional_resource_test;
mod ffi_unsafe_test;
mod flow_safety_test;
mod generics_closures_test;
mod infer_test;
mod lsp_mcp_query_test;
mod model_test;
mod module_resolution_test;
mod negative_recovery_test;
mod pattern_switch_test;
mod prelude_test;
mod resolve_test;
mod sema_core_test;
mod side_table_completeness_test;
mod spec_samples_test;
mod subtype_interface_test;
mod symbol_test;
mod types_test;
