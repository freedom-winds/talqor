# Talqor

[中文说明](README.zh-CN.md)

Talqor is a native compiled high-level language implemented in Rust.

This repository contains the Talqor compiler, runtime, CLI, language tooling,
embedded standard library, package workflow, self-hostable registry, and the
first Talqor-native scientific package layer. The current line is Talqor
v1.7, focused on persistent typed MIR/LowMIR optimization, ownership-aware
runtime values, async fast paths, and LLVM ThinLTO performance.

## Project Status

Talqor is no longer a loose prototype. The repository now has:

- a documented compiler pipeline from source to native code
- Cranelift JIT and AOT execution paths
- an LLVM backend for release-oriented native builds
- embedded stdlib modules and a package/registry workflow
- native interop, Python embedding, and editor tooling
- benchmark-driven v1.2 CPU optimization work

Talqor is still early-stage software. Surface syntax, runtime details, package
APIs, and tooling ergonomics will continue to evolve, but the repository is
organized around explicit specs, ADRs, and a real compiler/runtime boundary.

## What v1.7 Adds

Talqor v1.7 is a performance release focused on GCC -O2-class native code
across scalar, vector, string, container, service, and async workloads.

Main optimization tracks:

- direct counting-loop lowering for `for ... in range(...)`
- SSA-based scalar optimization for hot MIR paths
- scalar loop optimization for nested and branchy numeric workloads
- packed vector runtime fast paths for CPU-side math kernels
- explicit LLVM CPU tuning flags such as `--llvm-opt`, `--cpu`, and
  `--fast-math`
- benchmark suites for Talqor v1.0 vs v1.2 vs C++ vs Python

In practice, this release is about reducing runtime/iterator overhead,
improving middle-end scalar optimization quality, and making AOT output more
competitive on real CPUs.

Relevant documents and reports:

- [`docs/optimize_v12.md`](docs/optimize_v12.md)
- [`bench/cross/v12_targeted_report.md`](bench/cross/v12_targeted_report.md)
- [`bench/cross/v12_scaling_report.md`](bench/cross/v12_scaling_report.md)

## Why Talqor

Talqor is trying to occupy a specific space:

- higher-level than C/C++
- native-compiled rather than VM-first
- explicit compiler architecture rather than ad hoc transpilation
- practical interop with host/runtime systems
- a path from general-purpose language tooling to future AI-native execution

That means Talqor cares about both language features and the full delivery
stack around them: native codegen, stdlib, CLI tooling, packages, registry,
docs, and benchmark evidence.

## Feature Overview

Implemented today:

- handwritten lexer, parser, AST, HIR, MIR, and codegen pipeline
- modules, closures, iterators, classes, structures, exceptions
- async/await lowering, task scheduler, timer, and basic async I/O future
- Cranelift JIT, Cranelift AOT, and LLVM AOT
- C ABI import support
- embedded CPython bridge
- CLI commands for `run`, `build`, `repl`, `test`, `fmt`, `doc`, `lsp`
- package workflow based on `talqor.toml` and `talqor.lock`
- self-hostable package registry
- built-in native modules such as `json`, `fs`, `time`, `hashlib`, and
  `brook`
- Talqor-native starter packages such as `numpy`, `scipy`, and `pandas`
- tree-sitter grammar and a minimal LSP server

## Quick Example

```talqor
from math import sqrt;

let acc = 0.0;

for i in range(1000000) run {
    acc = acc + sqrt((i * 0.000001) + 1.0);
}

print(acc);
```

Run it with the default JIT:

```powershell
cargo run -p talqor-cli -- run examples\hello.tq
```

Build a native executable:

```powershell
cargo run -p talqor-cli -- build examples\hello.tq -o hello
```

Build an LLVM-tuned native executable:

```powershell
cargo run -p talqor-cli --features llvm -- build bench\cross\cases\nested_numeric_loop.tq --backend=llvm --llvm-opt=O3 --cpu=native -o nested_numeric_loop_native
```

## Getting Started

### Requirements

Base requirements:

- Rust toolchain with Cargo
- a C/C++ toolchain usable by `rustc`

Optional requirements:

- LLVM 18 for the LLVM backend (`--features llvm`)
- Python 3.8+ with development libraries for the CPython bridge
  (`--features python`)
- Node.js if you want to work on `tools/tree-sitter-talqor`

### Common Commands

Run an example:

```powershell
cargo run -p talqor-cli -- run examples\hello.tq
```

Run the Talqor test set:

```powershell
cargo run -p talqor-cli -- test
```

Format Talqor source:

```powershell
cargo run -p talqor-cli -- fmt examples\hello.tq
```

Generate Markdown docs:

```powershell
cargo run -p talqor-cli -- doc examples\hello.tq
```

Start the language server:

```powershell
cargo run -p talqor-cli -- lsp
```

Run the stdlib / ecosystem smoke:

```powershell
cargo run -p talqor-cli -- run examples\test_v11_stdlib.tq
```

## Compilation Modes

### Cranelift JIT

Best for fast edit/run iteration.

- command: `talqor run`
- includes parsing, lowering, and JIT startup cost
- good default for development

### Cranelift AOT

Best for simple native executable generation and baseline AOT comparison.

- command: `talqor build --backend=cranelift`
- used heavily in benchmark panels for v1.0 vs v1.2 comparison

### LLVM AOT

Best for CPU-heavy release builds.

- feature gate: `cargo build -p talqor-cli --features llvm`
- command: `talqor build --backend=llvm`
- tuning flags:
  - `--llvm-opt=O2|O3`
  - `--cpu=generic|native|...`
  - `--fast-math`

Current recommendation:

- use Cranelift JIT while iterating
- use LLVM AOT for release-oriented CPU benchmarks and native binaries

### Python Bridge

Talqor can embed CPython through explicit `py_*` builtins:

```talqor
let math = py_import("math");
let root = py_call(math, "sqrt", [81.0]);
print(py_to_float(root));
```

This is an interoperability layer, not an acceleration layer.

## Standard Library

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

- `math`: intrinsic lowering for common numeric functions
- `json`: statically shaped object/array parsing and emission
- `fs`: convenience wrappers over text and JSON file operations
- `argparse`: simple CLI flag/value parsing
- `time`: host clock and sleep helpers
- `hashlib`: `sha1` and `sha256`
- `brook`: a small Flask-like development helper with static text/HTML/JSON
  routes

`brook` currently serves predeclared responses. Dynamic request handlers and
callback-style routing are intentionally deferred until Talqor has a stable
native callback ABI.

## Package Ecosystem

Talqor 1.1 introduced the ecosystem layer above the embedded stdlib.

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

Core package commands:

- `talqor init [dir]`
- `talqor install`
- `talqor install <package> [version] [--registry ...]`
- `talqor add <package> [version] [--registry ...]`
- `talqor uninstall <package>`
- `talqor search [query] [--registry ...]`
- `talqor publish [dir] [--registry ...]`
- `talqor registry serve [--root dir] [--addr host:port]`
- `talqor registry index [--url ...]`

Example local workflow:

```powershell
talqor init demo
cd demo
talqor install numpy --registry http://127.0.0.1:9913
talqor install scipy --registry http://127.0.0.1:9913
talqor run src\main.tq
```

The first registry backend is intentionally simple:

- HTTP + JSON
- self-hostable
- disk-backed metadata and artifacts
- suitable for local teams and early hosted deployment

## Scientific Packages

The repository includes Talqor-native starter packages under
[`packages/`](packages):

- `numpy`
- `scipy`
- `pandas`

These are not vendored Python packages. They are Talqor packages backed by
native runtime kernels and Talqor source modules.

Examples of exposed surface:

- `numpy`: vector construction, reductions, dot products, scaling, variance
- `numpy.linalg`: norms and distances
- `numpy.stats`: mean, standard deviation, variance
- `scipy`: vector norms and distances
- `scipy.spatial`: cosine similarity and Euclidean distance
- `pandas`: numeric series-style helpers
- `pandas.stats`: lightweight `describe`
- `pandas.io`: JSON series read/write helpers

## Performance and Benchmarks

Talqor v1.2 is the first release in this repository with an explicit
benchmark-driven CPU optimization track.

The benchmark area lives under [`bench/`](bench), with cross-language reports
and plotting scripts under [`bench/cross/`](bench/cross).

Current benchmark assets include:

- targeted v1.2 comparison suite:
  [`bench/cross/v12_targeted_report.md`](bench/cross/v12_targeted_report.md)
- scaling suite with error-bar plots:
  [`bench/cross/v12_scaling_report.md`](bench/cross/v12_scaling_report.md)
- no-Python comparison plots:
  [`bench/cross/v12_scaling_report_no_python.md`](bench/cross/v12_scaling_report_no_python.md)

The v1.2 optimization work is primarily validated on:

- scalar hot loops
- nested numeric loops
- branch-heavy numeric control flow
- packed vector kernels
- LLVM AOT CPU tuning behavior

## Native Interop

Talqor currently has two different interoperability layers.

### C ABI

Talqor supports `extern "C"` imports. In the current 1.x line, that boundary
is intentionally narrow:

- import-only
- scalar-first
- supported types: `Int64`, `Float64`, `Bool`, `String`, `Void`

`String` is passed as a Talqor-managed heap pointer, not a raw `char*`.
Complex Talqor heap structures do not yet cross the C boundary directly.

Talqor's built-in native modules are implemented through the same idea:
compiler-visible functions are lowered to host runtime symbols with
`extern "C"`-style signatures.

### Python Embedding

Talqor can embed CPython through explicit `py_*` builtins. This is useful for
ecosystem access, but it does not make Python code itself faster.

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
bench/           Benchmarks, comparison scripts, and reports
tests/           Project test area
```

## Documentation Map

Core entry points:

- [`docs/tech/v1-boundary.md`](docs/tech/v1-boundary.md)
- [`docs/tech/1.1-ecosystem.md`](docs/tech/1.1-ecosystem.md)
- [`docs/optimize_v12.md`](docs/optimize_v12.md)
- [`docs/tech/architecture.md`](docs/tech/architecture.md)
- [`docs/spec/grammar.md`](docs/spec/grammar.md)
- [`docs/spec/semantics.md`](docs/spec/semantics.md)

Key ADRs:

- [`docs/adr/0001-c-abi-extern-declarations.md`](docs/adr/0001-c-abi-extern-declarations.md)
- [`docs/adr/0002-llvm-backend-strategy.md`](docs/adr/0002-llvm-backend-strategy.md)
- [`docs/adr/0003-async-await-model.md`](docs/adr/0003-async-await-model.md)
- [`docs/adr/0004-python-embedding-strategy.md`](docs/adr/0004-python-embedding-strategy.md)
- [`docs/adr/0005-ecosystem-package-registry-and-native-libraries.md`](docs/adr/0005-ecosystem-package-registry-and-native-libraries.md)

Long-term direction:

- [`docs/tech/2.0-long-term-goal.md`](docs/tech/2.0-long-term-goal.md)
- [`docs/tech/2.0-ai-roadmap.md`](docs/tech/2.0-ai-roadmap.md)
- [`docs/tech/2.0-execution-plan.md`](docs/tech/2.0-execution-plan.md)

Historical archive:

- [`docs/archive/v1/README.md`](docs/archive/v1/README.md)

## Current Limitations

- `talqor fmt` is AST-based and currently refuses to rewrite files with
  comments, because comment-preserving trivia formatting is not implemented.
- the LSP server is usable, but still lightweight compared with mature
  ecosystem language servers
- the C ABI is intentionally narrow in 1.x
- the package registry is practical, but not yet a final large-scale public
  registry design
- `brook` is a development microframework, not yet a full async web framework
- tensor/AI acceleration is part of the 2.0 direction, not part of the v1.2
  CPU optimization scope

## Roadmap

The shipped path so far is:

- v1 core language/runtime/compiler
- v1.1 ecosystem foundation
- v1.2 CPU optimization and benchmark track

The active long-term direction after that is Talqor 2.0 as an AI-native
execution platform. See:

- [`docs/tech/2.0-long-term-goal.md`](docs/tech/2.0-long-term-goal.md)
- [`docs/tech/2.0-ai-roadmap.md`](docs/tech/2.0-ai-roadmap.md)
- [`docs/tech/2.0-execution-plan.md`](docs/tech/2.0-execution-plan.md)

## License

MIT.
