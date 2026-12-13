# Talqor

[中文说明](README.zh-CN.md)

Talqor is a native-compiled high-level programming language implemented in Rust.

This repository contains the Talqor compiler, runtime, CLI, language tooling (`fmt`, `doc`, `test`, `lsp`, and `tree-sitter`), 11 embedded standard library modules, a self-hostable package registry, and 10 first-party scientific and machine learning packages. The active line is **Talqor v1.8 (AI-Better)**, designed around concise LLM-friendly syntax, compositional static type checking in HIR, and native execution via Cranelift JIT/AOT and LLVM 18 AOT + ThinLTO.

## Talqor v1.8: AI-Better Design Philosophy

Talqor v1.8 targets the intersection of **LLM Token Efficiency × Native Performance × High First-Try Accuracy** while preserving explicit structural boundaries and full source compatibility with earlier 1.x code:

1. **LLM Token Efficiency ([ADR 0012](docs/adr/0012-ai-better-syntax-and-typed-hir.md))**
   - **Progressive short syntax**: `fn`, `async fn`, `extern "C" fn`, `class`, `struct`, `enum`, and `iter` declarations; single-token contextual types (`int`, `float`, `bool`, `str`, `list[T]`, `vec`, `dict`, `tuple`, `tensor`, and nullable `T?`); `new`-free construction (`Point(1.0, 2.0)`); concise fields (`x: float`, `gain = 1.0`); half-open integer ranges (`for i in 0..n`); list repeat/fill (`[val; n]`); single-lvalue compound assignments (`+=`, `-=`, `*=`, `/=`, `%=`, `<<=`, `>>=`); optional condition parentheses (`if`, `elif` / `else if`, `while`); and optional semicolons with deterministic newline disambiguation.
   - **Local, field, and return inference**: Type annotations are inferred automatically for initialized variables, fields with default values, and simple non-recursive functions.
   - **Explicit structure & 100% backward compatibility**: Mandatory `{ }` blocks (eliminating indentation sensitivity and dangling-`else` hazards), mandatory explicit `self.<member>` access inside methods, and **100% backward compatibility** with all v1.0–v1.7 `.tq` programs (`def func`, `def class`, `def structure`, `Number.int64`, `Dataset.list`, `for ... in range(...) run`, etc.).

2. **Native Performance**
   - **Dual-backend compiler pipeline**:
     `Source -> Lexer -> Parser -> AST -> Typed HIR -> MIR -> MidMIR / LowMIR -> Cranelift JIT/AOT & LLVM 18 AOT (+ ThinLTO)`.
   - **Deterministic memory & low-overhead primitives**: Single-threaded non-atomic Automatic Reference Counting (ARC, [ADR 0011](docs/adr/0011-owned-runtime-values.md)) with owned runtime values, unboxed 64-bit scalar registers (`i64` / `f64`), distinct value-type `struct` vs reference-type `class` semantics, allocation-free `0..n` scalar counting loops, and 40+ middle-end optimization passes across `-O0`, `-O1`, and `-O2`.

3. **High First-Try Accuracy**
   - **Scoped Typed HIR**: Pure lexically scoped, thread-safe HIR lowering (no `thread_local!` side-tables) with parameterized homogeneous `list[T]`, nominal `Class(Name)` preservation, compositional member and element type propagation across arbitrary chains (`a.b.c`, `a.f().g()`, `xs[i].x`), explicit `T?` nullability with flow-sensitive non-null narrowing (`if x != none`, `while cur != none`, early-return guards), explicit `(T)(expr)` cast lowering, and table-driven stdlib intrinsics.
   - **Fail-fast static diagnostics**: Undeclared identifiers, missing `self.`, type or arity mismatches, nullability violations, `@private` access errors, and `const` mutations report exact half-open byte `Span`s (`line:col`) and halt compilation cleanly before MIR lowering—zero silent fallbacks.

## Quick Example

Idiomatic Talqor v1.8 (`AI-Better`) syntax:

```talqor
from math import sqrt

struct Vec2 {
    x: float
    y: float

    fn norm() -> float {
        return sqrt(self.x * self.x + self.y * self.y)
    }
}

class Trajectory {
    samples: list[float]
    gain = 1.0

    fn _init(n: int, gain: float) {
        self.samples = [0.0; n]
        self.gain = gain
    }

    fn populate(step: float) -> float {
        let total = 0.0
        let n = len(self.samples)
        for i in 0..n {
            let p = Vec2(float(i) * step, 1.0)
            let val = p.norm() * self.gain
            self.samples[i] = val
            if val > 1.0 {
                total += val
            }
        }
        return total
    }
}

let tr = Trajectory(1000, 1.25)
print(tr.populate(0.01))
```

> **Backward Compatibility**: Legacy v1.0–v1.7 syntax—including `def func`, `def class`, `def structure`, qualified types (`Number.int64`, `Number.float64`, `Const.bool`, `Character.string`, `Dataset.list`), `new Type(...)`, `for i in range(n) run { ... }`, parenthesized conditions, and explicit `;`—lowers to the exact same HIR/MIR constructs and remains 100% supported.

Run immediately with Cranelift JIT or compile to an optimized native executable:

```powershell
# Fast edit-run cycle via Cranelift JIT
cargo run -p talqor-cli -- run examples/hello.tq

# Native AOT binary via Cranelift (-O2 default)
cargo run -p talqor-cli -- build examples/hello.tq -o hello

# Release native AOT binary via LLVM 18 + ThinLTO
cargo run -p talqor-cli --features llvm -- build examples/hello.tq --backend=llvm -O2 --thinlto -o hello_llvm
```

## Official Benchmark Suite: Are We Fast Yet? (`bench/awfy/`)

Talqor v1.8 includes an automated, reproducible **Performance × LLM Token Efficiency** evaluation suite under [`bench/awfy/`](bench/awfy/README.md), built on the standard held-out **Are We Fast Yet? (AWFY)** benchmark suite.

- **Evaluated compiler & runtime lanes**:
  - **Talqor LLVM 18 AOT**: `talqor build --backend=llvm -O2 --thinlto`
  - **Talqor Cranelift AOT**: `talqor build --backend=cranelift -O2`
  - **C++17 Native Baselines**: GCC 16.2 (`-O2 -std=c++17`) and Clang 18.1 (`-O2 -std=c++17`)
  - **Python Baseline**: CPython 3.10
- **Workloads & verification**: 9 microbenchmarks (`Mandelbrot`, `NBody`, `Sieve`, `Permute`, `Queens`, `Towers`, `Bounce`, `List`, `Storage`) plus 5 Phase-4 macrobenchmark entries (`Json`, `Havlak`, `CD`, `Richards`, `DeltaBlue`) declared in [`bench/awfy/suite.py`](bench/awfy/suite.py). Every benchmark verifies its official AWFY checksum in-process on every warmup and measured iteration.
- **Fair LLM token accounting ([`bench/awfy/tokens.py`](bench/awfy/tokens.py))**: Measures core algorithm source tokens under both `tiktoken` `o200k_base` and `cl100k_base` alongside stripped non-empty LOC, excluding shared harness and RNG boilerplate identically across C++, Python, and Talqor while preserving explicit `self.` intact.

One-command reproduction (using a Python 3.10+ environment with `tiktoken` and `matplotlib`, such as `bench/awfy/.venv`):

```powershell
# 1. Measure core LLM tokens (o200k_base & cl100k_base) and stripped LOC across C++, Python, and Talqor
.\bench\awfy\.venv\Scripts\python.exe bench\awfy\tokens.py

# 2. Compile, verify checksums, benchmark all lanes, and emit JSON/Markdown + Pareto chart
.\bench\awfy\.venv\Scripts\python.exe bench\awfy\run_awfy.py

# 3. Re-render the 3-panel Performance x Token Pareto frontier chart from a result JSON
.\bench\awfy\.venv\Scripts\python.exe bench\awfy\plot_pareto.py `
  --input bench\awfy\results\latest.json `
  --output bench\awfy\results\pareto_latest.png
```

See [`bench/awfy/README.md`](bench/awfy/README.md) for `--suite`, `--benchmarks`, `--lanes`, and custom binary flags, and [`bench/cross/README.md`](bench/cross/README.md) for historical v1.2–v1.7 internal regression suites.

## Getting Started & CLI Workflow

### Requirements

Base requirements:

- Rust toolchain (`rustc` and `cargo`)
- A host C/C++ toolchain and system linker usable by `rustc` (e.g., Visual Studio 2022 `vcvars64.bat` on Windows MSVC, or `cc` on Linux/macOS)

Optional requirements:

- **LLVM 18 + `clang`** for the LLVM AOT backend (`--features llvm`); run [`crates/talqor-rt/build-thinlto.ps1`](crates/talqor-rt/build-thinlto.ps1) once to prebuild the ThinLTO runtime archive for `--thinlto`
- **Python 3.8+ development libraries** for the embedded CPython bridge (`--features python`)
- **Python 3.10+ with `tiktoken` and `matplotlib`** for running [`bench/awfy/`](bench/awfy/README.md)
- **Node.js** for regenerating or testing [`tools/tree-sitter-talqor`](tools/tree-sitter-talqor)

### Compilation Modes

| Mode | Command | Default MIR Opt | Best For |
|---|---|---|---|
| **Cranelift JIT** | `talqor run <file.tq>` (or `talqor <file.tq>`) | `-O1` | Instant edit-run development and scripting |
| **Cranelift AOT** | `talqor build <file.tq> --backend=cranelift -O2` | `-O2` | Fast standalone native binary builds without LLVM |
| **LLVM 18 AOT** | `talqor build <file.tq> --backend=llvm -O2 --thinlto` | `-O2` | Maximum CPU performance and cross-runtime LTO inlining |

Additional `talqor build --backend=llvm` tuning flags include `--llvm-opt=O2|O3`, `--cpu=generic|native`, `--fast-math`, `--lto`, `--thinlto`, and `--pgo-generate` / `--pgo-use`.

### Developer & Tooling Commands

```powershell
# Run a program with the JIT (supports -O0, -O1, -O2, --timings, --mir-stats)
cargo run -p talqor-cli -- run examples/hello.tq

# Start the interactive JIT REPL
cargo run -p talqor-cli -- repl

# Build a release AOT executable with LLVM 18 and ThinLTO
cargo run -p talqor-cli --features llvm -- build examples/hello.tq --backend=llvm -O2 --thinlto -o hello

# Run the Talqor convention test suite (positive tests and *_fail.tq diagnostics)
cargo run -p talqor-cli -- test

# Format Talqor source files (or verify formatting in CI with --check)
cargo run -p talqor-cli -- fmt --check examples/hello.tq

# Generate Markdown API documentation (default output: target/talqor-docs)
cargo run -p talqor-cli -- doc examples/hello.tq -o target/talqor-docs

# Launch the Talqor Language Server Protocol (LSP) server over stdio
cargo run -p talqor-cli -- lsp
```

The CLI also provides `talqor import` (for converting external ML/data assets into Talqor JSON assets) and `talqor translate` (for translating a restricted pure-Python package subset into a local Talqor package scaffold).

## Embedded Standard Library & First-Party Packages

### Embedded Standard Library (11 Modules)

All 11 modules under [`stdlib/`](stdlib) are embedded directly into the compiler binary and backed by compiler intrinsics or native runtime symbols:

- `math` — numeric constants and math intrinsics (`sqrt`, `sin`, `cos`, `tan`, `abs`, `floor`, `ceil`, `pow`, `log`, `exp`, etc.)
- `string` — string inspection, searching, trimming, splitting, joining, replacement, and case conversion
- `io` — console and file stream reading/writing helpers, including async line I/O
- `json` — structured JSON parsing and serialization
- `sys` — CLI argument inspection, environment variables, and process exit helpers
- `path` — cross-platform path joining, normalization, directory, basename, and extension helpers
- `fs` — convenience wrappers for text/JSON file operations, directory management, and path checks
- `time` — host clock timestamps (`now_ms`) and sleep helpers
- `hashlib` — native `sha1` and `sha256` cryptographic digests
- `argparse` — declarative CLI flag, option, and positional argument parsing
- `brook` — lightweight Flask-style development HTTP microframework serving static text, HTML, and JSON routes

### First-Party Packages (10 Packages)

The repository ships 10 Talqor-native installable packages under [`packages/`](packages), implemented in Talqor over native runtime and tensor kernels (not vendored Python wrappers):

- **Scientific & Data Computing**:
  - [`numpy`](packages/numpy) — vector/array construction, elementwise math, reductions, dot products, linear algebra (`numpy.linalg`), and summary statistics (`numpy.stats`)
  - [`scipy`](packages/scipy) — vector norms and spatial distance/similarity routines (`scipy.spatial`)
  - [`pandas`](packages/pandas) — numeric series helpers, descriptive statistics (`pandas.stats`), and JSON series I/O (`pandas.io`)
- **Tensor & Machine Learning**:
  - [`tensor`](packages/tensor) — N-dimensional tensor creation, views/reshaping, matrix/convolution kernels, activations, dynamic reverse-mode autograd, and device/backend controls
  - [`nn`](packages/nn) — neural network modules (`Linear`, `Embedding`, `LayerNorm`, `RMSNorm`, `Dropout`, `Sequential`) and functional activations (`relu`, `gelu`, `silu`, `softmax`)
  - [`optim`](packages/optim) — gradient optimizers (`SGD`, `Momentum`, `Adam`, `AdamW`)
  - [`losses`](packages/losses) — training objectives (`mse_loss`, `bce_loss`, `cross_entropy_loss`)
  - [`metrics`](packages/metrics) — evaluation metrics (`mse_value`, `binary_accuracy`)
  - [`data`](packages/data) — dataset and mini-batch iteration utilities (`Batch`, `TensorDataset`, `DataLoader`)
  - [`random`](packages/random) — seeded random tensor initialization and dropout helpers (`randn_tensor`, `dropout_tensor`)

### Package & Registry Workflow

Projects declare metadata, dependencies, and registries in `talqor.toml`, with deterministic versions and SHA-256 checksums pinned in `talqor.lock` and materialized under `.talqor/packages/<name>/<version>/`.

Supported package and registry commands:

- `talqor init [dir]`
- `talqor add <package> [version] [--registry ...]`
- `talqor install` / `talqor install <package> [version] [--registry ...]`
- `talqor uninstall <package>`
- `talqor search [query] [--registry ...]`
- `talqor publish [dir] [--registry ...]`
- `talqor registry serve [--root dir] [--addr host:port]`
- `talqor registry index [--url ...]`

Example local project workflow:

```powershell
talqor init demo
cd demo
talqor add numpy --registry http://127.0.0.1:9913
talqor add tensor --registry http://127.0.0.1:9913
talqor run src/main.tq
```

## Native Interop

Talqor provides two explicit host interoperability boundaries:

### C ABI (`extern "C"`)

Talqor supports `extern "C" fn` declarations (as well as legacy `extern "C" def func`; [ADR 0001](docs/adr/0001-c-abi-extern-declarations.md)). In the 1.x line, the C ABI boundary is intentionally import-only and scalar-first:

- Supported types: `int` (`Int64`), `float` (`Float64`), `bool` (`Bool`), `str` (`String`), and `Void`
- `str` crosses the boundary as an opaque ARC-managed `TalqorString` pointer rather than a raw `char*`
- Exceptions (`raise` / `giveup`) do not unwind across `extern "C"` frames

### Python Embedding (`--features python`)

When built with `--features python`, Talqor embeds CPython via explicit `py_*` builtins ([ADR 0004](docs/adr/0004-python-embedding-strategy.md)):

```talqor
let py_math = py_import("math")
let root = py_call(py_math, "sqrt", [81.0])
print(py_to_float(root))
```

This bridge provides ecosystem interoperability with host Python libraries rather than native speedups for Python code.

## Repository Layout

```text
crates/
  talqor/                 Core compiler library (lexer -> parser -> AST -> Typed HIR -> MIR/MidMIR/LowMIR -> Cranelift/LLVM) & embedded runtime
  talqor-cli/             CLI frontend (run/build/repl/test/fmt/doc/lsp/import/translate), package manager, and HTTP registry
  talqor-rt/              Static runtime library linked into AOT executables (including build-thinlto.ps1)
stdlib/                   11 compile-time embedded standard library modules (.tq)
packages/                 10 first-party Talqor-native scientific and ML packages
examples/                 Example programs, language smoke tests (test_*.tq), and negative diagnostic fixtures (*_fail.tq)
bench/
  awfy/                   Official v1.8 Are We Fast Yet? (Performance x LLM Token) cross-language benchmark suite
  cross/                  Historical v1.2-v1.7 microbenchmark and regression suites
tools/
  tree-sitter-talqor/     Tree-sitter grammar and syntax highlighting queries for Talqor (including v1.8 syntax)
paper/                    Technical papers and release reports
docs/                     Language specifications, v1.8 planning/handoff docs, ADRs, architecture notes, and historical archives
```

## Documentation Map

### v1.8 (AI-Better) Architecture & Roadmap

- [`docs/v18/README.md`](docs/v18/README.md) — v1.8 documentation entry point
- [`docs/v18/PROJECT_OVERVIEW.md`](docs/v18/PROJECT_OVERVIEW.md) — full workspace map, compiler/runtime internals, and toolchain setup
- [`docs/v18/AI_BETTER_PLAN.md`](docs/v18/AI_BETTER_PLAN.md) — v1.8 North Star metrics, locked architectural decisions, and Phase 0–4 roadmap
- [`docs/v18/CURRENT_STATE.md`](docs/v18/CURRENT_STATE.md) — baseline audit, test inventory, and AWFY measurements

### Language Specification

- [`docs/spec/grammar.md`](docs/spec/grammar.md) — normative lexical and EBNF surface grammar (v1.0–v1.8)
- [`docs/spec/semantics.md`](docs/spec/semantics.md) — frozen static typing, ownership, inference, and runtime semantic rules

### Architecture Decision Records (ADRs 0001–0012)

- [`docs/adr/0001-c-abi-extern-declarations.md`](docs/adr/0001-c-abi-extern-declarations.md)
- [`docs/adr/0002-llvm-backend-strategy.md`](docs/adr/0002-llvm-backend-strategy.md)
- [`docs/adr/0003-async-await-model.md`](docs/adr/0003-async-await-model.md)
- [`docs/adr/0004-python-embedding-strategy.md`](docs/adr/0004-python-embedding-strategy.md)
- [`docs/adr/0005-ecosystem-package-registry-and-native-libraries.md`](docs/adr/0005-ecosystem-package-registry-and-native-libraries.md)
- [`docs/adr/0006-tensor-memory-model.md`](docs/adr/0006-tensor-memory-model.md)
- [`docs/adr/0007-backend-adapter-abi.md`](docs/adr/0007-backend-adapter-abi.md)
- [`docs/adr/0008-autograd-model.md`](docs/adr/0008-autograd-model.md)
- [`docs/adr/0009-device-abstraction.md`](docs/adr/0009-device-abstraction.md)
- [`docs/adr/0010-ecosystem-format-compatibility.md`](docs/adr/0010-ecosystem-format-compatibility.md)
- [`docs/adr/0011-owned-runtime-values.md`](docs/adr/0011-owned-runtime-values.md)
- [`docs/adr/0012-ai-better-syntax-and-typed-hir.md`](docs/adr/0012-ai-better-syntax-and-typed-hir.md)

### Architecture, Ecosystem, & Long-Term 2.0 Notes

- [`docs/tech/architecture.md`](docs/tech/architecture.md)
- [`docs/tech/v1-boundary.md`](docs/tech/v1-boundary.md)
- [`docs/tech/1.1-ecosystem.md`](docs/tech/1.1-ecosystem.md)
- [`docs/tech/2.0-long-term-goal.md`](docs/tech/2.0-long-term-goal.md)
- [`docs/tech/2.0-ai-roadmap.md`](docs/tech/2.0-ai-roadmap.md)
- [`docs/tech/2.0-execution-plan.md`](docs/tech/2.0-execution-plan.md)
- [`docs/archive/v1/README.md`](docs/archive/v1/README.md)

## Current Limitations

- `talqor fmt` formats AST structure into canonical v1.8 syntax and currently refuses to rewrite files containing comments until comment-preserving trivia formatting is implemented.
- `enum` declarations currently lower unit variants with integer discriminants; payload tagged-union variants (`Variant(T1, T2)`) and `match` are reserved in the AST for v1.8 Phase 4.
- Built-in parameterized container typing currently covers `list[T]` (and nullable `T?`); user-defined generic functions/types and parameterized `dict[K, V]` / `tuple[...]` are deferred.
- `extern "C"` in 1.x is import-only and scalar-first; complex Talqor heap containers do not cross the C ABI directly.
- `brook` is a lightweight development helper serving predeclared static routes rather than dynamic callback handlers.
- `talqor lsp` provides diagnostics, document symbols, hover, completion, and go-to-definition, while cross-workspace refactoring remains lightweight.

## License

MIT.
