# Talqor

[中文说明](README.zh-CN.md)

Talqor is a native compiled high-level language implemented in Rust. This repository contains the compiler, runtime, CLI, editor tooling, embedded standard library, and the first 1.1 ecosystem foundation: built-in host-backed modules, a package manager, a self-hostable registry, and Talqor-native scientific packages.

## Current Scope

Talqor v1 core is implemented in this repository.

Implemented today:

- Handwritten lexer, parser, AST, HIR, and MIR pipeline
- Cranelift JIT and AOT compilation
- LLVM backend for native object generation
- Modules, embedded stdlib, classes, structures, closures, iterators, and exceptions
- Async/await lowering, task scheduler, timer, and basic async I/O future
- C ABI import support and an embedded CPython bridge
- CLI commands for `run`, `build`, `repl`, `test`, `fmt`, `doc`, `lsp`
- Tree-sitter grammar and a minimal LSP server
- 1.1 ecosystem foundation:
  - built-in modules such as `json`, `argparse`, `fs`, `time`, `hashlib`, and `brook`
  - package workflow with `talqor.toml` and `talqor.lock`
  - package commands including `install`, `uninstall`, `search`, `publish`, and `registry`
  - Talqor-native `numpy`, `scipy`, and `pandas` starter packages

Talqor is still early-stage software. APIs, runtime details, and tooling ergonomics will continue to evolve, but the repository is organized around a documented compiler/runtime boundary rather than a loose prototype.

The active long-term direction after the shipped v1 core and 1.1 ecosystem
bootstrap is Talqor 2.0 as an AI-native execution platform. See
[`docs/tech/2.0-long-term-goal.md`](docs/tech/2.0-long-term-goal.md),
[`docs/tech/2.0-ai-roadmap.md`](docs/tech/2.0-ai-roadmap.md), and
[`docs/tech/2.0-execution-plan.md`](docs/tech/2.0-execution-plan.md).

## Native Interop and Python

Talqor currently has two different interoperability layers. They solve different problems.

### C ABI today

Talqor supports `extern "C"` imports. In v1/v1.1, that boundary is deliberately small:

- import-only
- scalar-only
- supported types: `Int64`, `Float64`, `Bool`, `String`, `Void`

`String` is passed as a Talqor-managed heap pointer, not a raw `char*`. Talqor does not yet expose a stable structured ABI for lists, dicts, classes, or closures.

Talqor's built-in native modules are implemented through the same idea: compiler-visible functions are lowered to host runtime symbols with `extern "C"`-style signatures. That is how modules such as `json`, `time`, and `brook` stay native without changing the surface language.

### Python bridge today

Talqor can embed CPython through explicit `py_*` builtins:

```talqor
let math = py_import("math");
let root = py_call(math, "sqrt", [81.0]);
print(py_to_float(root));
```

This is an interoperability layer, not an acceleration layer. Calling Python from Talqor still executes Python code inside CPython. It is useful for ecosystem access, but it does not make NumPy, SciPy, or Pandas faster by itself.

For that reason, the 1.1 scientific stack in this repository is Talqor-native rather than a thin wrapper over Python packages.

## Built-in Standard Library

Embedded stdlib modules currently include:

- `math`
- `string`
- `io`
- `json`
- `sys`
- `path`
- `fs`
- `time`
- `hashlib`
- `argparse`
- `brook`

Highlights:

- `json`: statically shaped object/array parsing and JSON emission
- `fs`: convenience wrappers over text and JSON file operations
- `argparse`: simple CLI flag/value parsing
- `time`: host clock and sleep helpers
- `hashlib`: `sha1` and `sha256`
- `brook`: a small Flask-like development web helper with static text/HTML/JSON routes

`brook` currently serves predeclared responses. Dynamic request handlers and callback-style routing are intentionally deferred until Talqor has a stable native callback ABI.

## Package Ecosystem

Talqor 1.1 adds an ecosystem layer above the embedded stdlib.

### Project files

Projects use:

- `talqor.toml` for package metadata, dependencies, and registry configuration
- `talqor.lock` for resolved versions and checksums

Installed packages are materialized under:

```text
.talqor/
  packages/
    <name>/
      <version>/
```

### Package manager commands

The CLI now supports:

- `talqor init [dir]`
- `talqor install`
- `talqor install <package> [version] [--registry ...]`
- `talqor add <package> [version] [--registry ...]`
- `talqor uninstall <package>`
- `talqor search [query] [--registry ...]`
- `talqor publish [dir] [--registry ...]`
- `talqor registry serve [--root dir] [--addr host:port]`
- `talqor registry index [--url ...]`

The intended flow is close to `pip`, but still Talqor-first:

```powershell
talqor init demo
cd demo
talqor install numpy --registry http://127.0.0.1:9913
talqor install scipy --registry http://127.0.0.1:9913
talqor run src\main.tq
```

### Registry backend

The first registry backend is intentionally simple:

- HTTP + JSON
- self-hostable
- disk-backed metadata and artifacts
- suitable for local teams and early hosted deployment

It is not intended to be a final large-scale public registry design yet.

## Scientific Packages

The repository now includes Talqor-native starter packages under [`packages/`](packages):

- `numpy`
- `scipy`
- `pandas`

They are not vendored Python code. They are Talqor packages backed by native runtime kernels and Talqor source modules.

Current examples of exposed surface:

- `numpy`: array construction, reductions, dot products, scaling, variance
- `numpy.linalg`: norms and distances
- `numpy.stats`: mean, standard deviation, variance
- `scipy`: basic vector norms and distances
- `scipy.spatial`: cosine similarity and Euclidean distance
- `pandas`: numeric series-style helpers
- `pandas.stats`: lightweight `describe`
- `pandas.io`: JSON series read/write helpers

## Quick Start

Run an example with the default Cranelift JIT:

```powershell
cargo run -p talqor-cli -- run examples\hello.tq
```

Build a native executable:

```powershell
cargo run -p talqor-cli -- build examples\hello.tq -o hello
```

Run the stdlib smoke:

```powershell
cargo run -p talqor-cli -- run examples\test_v11_stdlib.tq
```

Run the Talqor test set:

```powershell
cargo run -p talqor-cli -- test
```

Generate Markdown docs:

```powershell
cargo run -p talqor-cli -- doc examples\hello.tq
```

Start the language server:

```powershell
cargo run -p talqor-cli -- lsp
```

## Optional Backends

### LLVM backend

```powershell
cargo build -p talqor-cli --features llvm
cargo run -p talqor-cli --features llvm -- build examples\hello.tq --backend=llvm -o hello_llvm
```

### Python bridge

```powershell
cargo build -p talqor-cli --features python
cargo run -p talqor-cli --features python -- run examples\test_python.tq
```

You can also combine both:

```powershell
cargo build -p talqor-cli --features "llvm python"
```

## Repository Layout

```text
crates/
  talqor/        Compiler library: lexer -> parser -> AST -> HIR -> MIR -> codegen
  talqor-cli/    CLI frontend, package manager, registry client/server, tooling commands
  talqor-rt/     Runtime library used by AOT output
docs/            Specs, ADRs, architecture notes, and ecosystem design docs
examples/        Example Talqor programs and smoke fixtures
packages/        Talqor-native installable packages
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

- LLVM 18 for the LLVM backend (`--features llvm`)
- Python 3.8+ with development libraries for the CPython bridge (`--features python`)
- Node.js if you want to regenerate or test `tools/tree-sitter-talqor`

## Current Limitations

- `talqor fmt` is AST-based and currently refuses to rewrite files with comments, because comment-preserving trivia formatting is not implemented yet.
- The LSP server is usable, but project-wide symbol indexing and rename/reference precision are still lightweight compared with mature language servers.
- The C ABI is intentionally narrow in 1.1; complex Talqor heap structures do not yet cross the boundary directly.
- The package registry is a practical first backend, not a final public-package infrastructure.
- `brook` is a development microframework with static responses, not yet a full async web framework.

## Key Documents

- [`docs/tech/v1-boundary.md`](docs/tech/v1-boundary.md)
- [`docs/tech/1.1-ecosystem.md`](docs/tech/1.1-ecosystem.md)
- [`docs/tech/2.0-long-term-goal.md`](docs/tech/2.0-long-term-goal.md)
- [`docs/tech/2.0-ai-roadmap.md`](docs/tech/2.0-ai-roadmap.md)
- [`docs/tech/2.0-execution-plan.md`](docs/tech/2.0-execution-plan.md)
- [`docs/tech/architecture.md`](docs/tech/architecture.md)
- [`docs/archive/v1/README.md`](docs/archive/v1/README.md)
- [`docs/spec/grammar.md`](docs/spec/grammar.md)
- [`docs/spec/semantics.md`](docs/spec/semantics.md)
- [`docs/adr/0001-c-abi-extern-declarations.md`](docs/adr/0001-c-abi-extern-declarations.md)
- [`docs/adr/0002-llvm-backend-strategy.md`](docs/adr/0002-llvm-backend-strategy.md)
- [`docs/adr/0003-async-await-model.md`](docs/adr/0003-async-await-model.md)
- [`docs/adr/0004-python-embedding-strategy.md`](docs/adr/0004-python-embedding-strategy.md)
- [`docs/adr/0005-ecosystem-package-registry-and-native-libraries.md`](docs/adr/0005-ecosystem-package-registry-and-native-libraries.md)

## License

MIT.
