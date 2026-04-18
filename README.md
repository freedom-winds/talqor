# Talqor

[Chinese version](README.zh-CN.md)

Talqor is a native compiled high-level language implemented in Rust. The current repository contains the full v1 compiler pipeline, a Cranelift JIT/AOT path, an LLVM backend, async/task runtime support, toolchain commands, and an embedded CPython bridge.

## Status

Talqor v1 core is implemented in this repository.

Implemented today:

- Handwritten lexer, parser, AST, HIR, and MIR pipeline
- Cranelift JIT and AOT compilation
- LLVM backend for native object generation
- Modules, embedded stdlib, classes, structures, closures, iterators, exceptions
- Async/await lowering, task scheduler, timer, and basic async I/O future
- C ABI interop and embedded Python bridge
- CLI commands: `run`, `build`, `repl`, `test`, `fmt`, `doc`, `lsp`
- Tree-sitter grammar and a minimal LSP server

This is still an early-stage language project. APIs, runtime details, and tooling ergonomics may continue to change, but the repository is organized around the v1 boundary documented in [`docs/tech/v1-boundary.md`](docs/tech/v1-boundary.md).

## Repository Layout

```text
crates/
  talqor/        Compiler library: lexer -> parser -> AST -> HIR -> MIR -> codegen
  talqor-cli/    CLI frontend and tooling commands
  talqor-rt/     Runtime library used by AOT output
docs/            Specs, ADRs, architecture notes, and v1 boundary
examples/        Example Talqor programs and test fixtures
stdlib/          Embedded stdlib source modules
tools/           Editor tooling, including tree-sitter-talqor
bench/           Benchmarks and comparison scripts
tests/           Project test area
```

## Build Requirements

Base requirements:

- Rust toolchain with Cargo
- A C/C++ toolchain usable by `rustc`

Optional requirements:

- LLVM 18 when building the LLVM backend with `--features llvm`
- Python 3.8+ with development libraries when building the Python bridge with `--features python`
- Node.js only if you want to regenerate or test the Tree-sitter package under `tools/tree-sitter-talqor`

## Quick Start

Run an example with the default Cranelift JIT:

```powershell
cargo run -p talqor-cli -- run examples\hello.tq
```

Build a native executable:

```powershell
cargo run -p talqor-cli -- build examples\hello.tq -o hello
```

Run the built-in Talqor test set:

```powershell
cargo run -p talqor-cli -- test
```

Generate Markdown docs for Talqor modules:

```powershell
cargo run -p talqor-cli -- doc examples\hello.tq
```

Start the language server over stdio:

```powershell
cargo run -p talqor-cli -- lsp
```

## LLVM Backend

Build the CLI with LLVM support:

```powershell
cargo build -p talqor-cli --features llvm
```

Then compile with the LLVM backend:

```powershell
cargo run -p talqor-cli --features llvm -- build examples\hello.tq --backend=llvm -o hello_llvm
```

## Python Bridge

Talqor does not parse Python syntax directly. Instead, it embeds CPython and exposes an explicit bridge API through built-in `py_*` functions.

Example:

```talqor
let math = py_import("math");
let root = py_call(math, "sqrt", [81.0]);
print(py_to_float(root));
```

Build with Python support:

```powershell
cargo build -p talqor-cli --features python
```

Run the Python example:

```powershell
cargo run -p talqor-cli --features python -- run examples\test_python.tq
```

You can also combine both optional backends:

```powershell
cargo build -p talqor-cli --features "llvm python"
```

## Tooling Commands

- `talqor run <file.tq>`: JIT-compile and run a Talqor source file
- `talqor build <file.tq>`: Compile to a native executable
- `talqor repl`: Start the interactive REPL
- `talqor test [paths...]`: Run Talqor `.tq` tests
- `talqor fmt [paths...]`: Format Talqor source files
- `talqor doc [paths...]`: Generate Markdown API docs
- `talqor lsp`: Run the Talqor LSP server

## Current Limitations

- `talqor fmt` is AST-based and currently refuses to rewrite files that contain comments, because comment-preserving trivia formatting is not implemented yet.
- The current LSP implementation is usable, but symbol indexing and rename/reference behavior are still lightweight compared with mature project-wide language servers.
- The async runtime is intentionally minimal for v1. Advanced schedulers and deeper I/O integration are deferred.

## Key Documents

- [`docs/tech/v1-boundary.md`](docs/tech/v1-boundary.md)
- [`docs/tech/architecture.md`](docs/tech/architecture.md)
- [`docs/spec/grammar.md`](docs/spec/grammar.md)
- [`docs/spec/semantics.md`](docs/spec/semantics.md)
- [`docs/adr/0002-llvm-backend-strategy.md`](docs/adr/0002-llvm-backend-strategy.md)
- [`docs/adr/0003-async-await-model.md`](docs/adr/0003-async-await-model.md)
- [`docs/adr/0004-python-embedding-strategy.md`](docs/adr/0004-python-embedding-strategy.md)

## License

MIT.
