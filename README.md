# Incolith Programming Language (IncolithLang)

Incolith is a modern statically typed systems programming language designed to combine TypeScript-like developer ergonomics with C/Rust-grade native execution performance.  
Targeting LLVM AOT compilation, it features bidirectional local type inference, a hybrid type system (`class` / `struct` / `interface`), deterministic memory management via Nim-inspired ORC (Optimistic Reference Counting), and zero-cost C-FFI.

> **Project Status**: Early development (Stage 0 bootstrap compiler in Rust). The language specification, ANTLR v4 reference grammar, AST, Lexer, and handcrafted Parser are implemented and tested. Semantic analysis (`incolith_sema`) is the next milestone.

---

## ✨ Language Highlights

* **TypeScript-Like Syntax, Native Speed**: Familiar `let`/`const`, `class`, `interface`, arrow functions, ES Modules (`import`/`export`), and Swift-style optional semicolons compiled ahead of time via LLVM.
* **Hybrid Type System**: Heap-allocated nominal `class` (ORC-managed), stack-allocated C-ABI value `struct`, and structurally typed `interface` with monomorphized generics or auto-boxed dynamic dispatch.
* **Bidirectional Local Type Inference**: Contextual typing and reverse inference from subsequent usage, with unconstrained numeric literals defaulting cleanly to `double`.
* **No Stop-The-World GC**: Nim-inspired ORC (thread-local ARC + cycle collector) alongside deterministic RAII destructors, `using`, and `defer`.
* **Explicit Error Handling & Pattern Matching**: Zero-cost `Result<T, E>` with `try` propagation, algebraic `enum` types, and modernized `switch` statements/expressions with `when` guards and no implicit fallthrough.
* **First-Class Low-Level & Async Support**: Direct `extern "C"` C-FFI, raw pointers (`*T`, `rawptr`) gated by `unsafe`, plus `async`/`await`, `spawn`, and ownership-moving `Channel<T>`.

### Quick Example

```ts
// Structural interface (satisfied by both structs and classes)
interface Positioned {
    x: double
    y: double
}

// Value type (stack-allocated, C-ABI compatible)
struct Vec2 {
    x: double
    y: double
}

// Reference type (heap-allocated, managed by Nim-inspired ORC)
class Player {
    name: string
    x: double
    y: double

    constructor(name: string, x: double, y: double) {
        this.name = name
        this.x = x
        this.y = y
    }
}

// Pattern matching with `switch` expressions and `when` guards
function describe(pos: Positioned): Result<string, string> {
    const label = switch ([pos.x, pos.y]) {
        case [0.0, 0.0] => "origin",
        case [x, y] when x > 0.0 && y > 0.0 => `Q1 (${x}, ${y})`,
        default => `(${pos.x}, ${pos.y})`,
    }
    return Ok(label)
}

// Explicit zero-cost error propagation with `try`
function report(hero: Player): Result<string, string> {
    const start = try describe(Vec2 { x: 0.0, y: 0.0 })
    const current = try describe(hero)
    return Ok(`${hero.name}: ${start} -> ${current}`)
}
```

---

## 📁 Repository Structure & Crate Status

The repository is organized as a modular Rust workspace following a "Compiler as a Library" architecture for maintainability, future LSP/tooling integration, and eventual self-hosting.

```mermaid
graph TD
    Root["IncolithLang (Root)"]

    Compiler["compiler/ (Rust Stage 0 Workspace)"]
    Tests["tests/ (Compiler Test Suite)"]
    Design["design/ (Language Specifications & Grammar)"]

    Root --> Compiler
    Root --> Tests
    Root --> Design

    Compiler --> C_AST["incolith_ast (AST & Span/NodeId)"]
    Compiler --> C_Lexer["incolith_lexer (Lexical Analysis)"]
    Compiler --> C_Parse["incolith_parse (Recursive-Descent + Pratt Parser)"]
    Compiler --> C_Sema["incolith_sema (Semantic Analysis & Type Inference)"]
    Compiler --> C_Codegen["incolith_codegen_llvm (LLVM IR Codegen)"]
    Compiler --> C_Driver["incolith_driver (CLI Driver)"]
    Tests --> T_Compiler["tests/compiler (Lexer & Parser Tests)"]
```

### Workspace Crates & Directories

| Path | Role | Status |
| :--- | :--- | :--- |
| [`compiler/incolith_ast`](./compiler/incolith_ast) | AST definitions (`Program`, `Decl`, `Stmt`, `Expr`, `Type`, `Pattern`, `Literal`), `Span`, and `NodeId` | **Implemented** |
| [`compiler/incolith_lexer`](./compiler/incolith_lexer) | Handcrafted lexer matching `incolith_lex_grammar.g4` | **Implemented** |
| [`compiler/incolith_parse`](./compiler/incolith_parse) | Fault-tolerant handcrafted recursive-descent + Pratt parser matching `incolith_syntax_grammar.g4` | **Implemented** |
| [`compiler/incolith_sema`](./compiler/incolith_sema) | Semantic analysis, bidirectional type inference, flow/FFI checks | **Planned** (stub; design plan ready) |
| [`compiler/incolith_codegen_llvm`](./compiler/incolith_codegen_llvm) | LLVM IR code generation and ORC memory management insertion | **Planned** (stub) |
| [`compiler/incolith_driver`](./compiler/incolith_driver) | Unified `incolith` CLI entry point | **Planned** (placeholder CLI) |
| [`tests/compiler`](./tests/compiler) | Integration test suites for the compiler (`lexer_test`, `parser_test`) | **Active** |
| [`design/`](./design) | Language specifications and authoritative ANTLR v4 grammar (`.g4`) | **Active** |

---

## 📚 Design Specifications

Refer to [`design/`](./design) for detailed language specifications and architecture documents:

* [Language Design Document (`design/design.md`)](./design/design.md) - Overall language syntax, type system, ORC memory model, error handling, and concurrency.
* [ANTLR v4 Formal Grammar (`design/grammer/`)](./design/grammer) - Authoritative lexical (`incolith_lex_grammar.g4`) and syntactic (`incolith_syntax_grammar.g4`) grammar definitions.
* [Bidirectional Type Inference Specification (`design/design_type_inference.md`)](./design/design_type_inference.md) - Local type inference, contextual typing, reverse inference, and `double` fallback.
* [C-FFI Specification (`design/design_ffi.md`)](./design/design_ffi.md) - Foreign Function Interface, C-ABI compatibility, and raw pointers.
* [Tooling & Ecosystem Architecture (`design/design_tool.md`)](./design/design_tool.md) - Compiler architecture, LLVM ORC JIT (REPL), LSP server, CLI, and MCP server.
* [Object Literal Interpretation (`design/design_dictionaries_type.md`)](./design/design_dictionaries_type.md) - Anonymous structs vs. dictionary types.

---

## 🛠️ Building & Testing (Stage 0)

### Prerequisites

* Rust toolchain (2021 edition)
* LLVM *(not yet required — will be needed once `incolith_codegen_llvm` backend implementation begins)*

> **Note**: At the current stage, the `incolith` CLI (`incolith_driver`) is a placeholder that prints the compiler version. Frontend functionality (lexing and parsing) is exercised primarily through the workspace test suite.

```bash
# Check compilation across all workspace crates
cargo check --workspace

# Run unit and integration test suites (Lexer & Parser)
cargo test --workspace

# Build the compiler binary (incolith CLI)
cargo build --package incolith_driver

# Build optimized release binary
cargo build --release
```

---

## 🗺️ Roadmap

1. **Stage 0: Bootstrap Compiler in Rust**
   - [x] Initial language architecture and ANTLR v4 grammar specifications (`design/`)
   - [x] AST (`incolith_ast`), Lexer (`incolith_lexer`), and handcrafted Parser (`incolith_parse`)
   - [ ] Shared diagnostics (`incolith_diag`) and semantic analyzer / bidirectional type inference (`incolith_sema`)
   - [ ] LLVM IR codegen (`incolith_codegen_llvm`) and C-FFI
   - [ ] Unified CLI driver (`incolith_driver`) and tooling (REPL, LSP, MCP)
2. **Stage 1: Self-Hosting in Incolith**
   - Implement the Incolith compiler in Incolith itself and compile it with the Stage 0 compiler
3. **Stage 2: Full Bootstrap Verification**
   - Compile the Stage 1 compiler using itself to produce Stage 2 and verify identical binary outputs

---

## 📄 License

* Mozilla Public License 2.0

---

## ⚠️ Warning !!

1. Developed with the assistance of AI. If you view AI support as a risk, recommend turn back from this page now.
2. The author is not well in English. In accordance with a personal beliefs, source code comments and the README file are written in English with the assistance of AI.