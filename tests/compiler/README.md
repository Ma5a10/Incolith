# Compiler Tests (`compiler_tests`)

This crate provides integration and unit tests for the Incolith compiler crates (`incolith_lexer`, `incolith_parse`, `incolith_sema`, `incolith_codegen_llvm`, `incolith_driver`).

## Structure

- `src/lib.rs`: Common test utilities and helper functions (e.g. `tokenize`).
- `tests/`: Integration test suites.
  - `ast_test.rs`: AST node and type representation tests.
  - `diag_test.rs`: Shared diagnostic infrastructure and rendering tests.
  - `lexer_test.rs`: Lexer tests.
  - `parser_test.rs`: Parser tests.
  - `sema_tests/`: Semantic analysis (`incolith_sema`) test suite (`main.rs` + feature-specific test modules).

## Running Tests

Run all tests across the workspace:
```powershell
cargo test --workspace
```

Run only compiler integration tests:
```powershell
cargo test -p compiler_tests
```

Run a specific test:
```powershell
cargo test -p compiler_tests --test lexer_test
```

