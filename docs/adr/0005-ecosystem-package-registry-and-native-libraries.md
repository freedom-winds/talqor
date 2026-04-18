# ADR 0005: 1.1 Ecosystem, Package Registry, and Native Library Strategy

- Status: Accepted
- Classification: v1.1-foundation
- Date: 2026-04-18

## Context

Talqor v1 shipped a compiler/runtime/toolchain core plus an embedded CPython
bridge (ADR 0004). That bridge is useful for compatibility, but it does not
accelerate Python scientific workloads because execution still happens inside
CPython under the GIL.

The 1.1 goal is to establish a first real ecosystem layer:

1. a broader built-in standard library for everyday applications;
2. installable Talqor packages for scientific computing;
3. a `pip`-like package workflow and a registry backend;
4. a path to native acceleration via Talqor code and C ABI kernels.

## Current Constraints

### C ABI today

`extern "C"` in Talqor is currently **import-only** and supports only:

- `Int64`
- `Float64`
- `Bool`
- `String` as an opaque Talqor heap pointer, not `char*`
- `Void`

This means Talqor can call native kernels directly, but v1 does **not** yet
provide a general-purpose structured ABI for Talqor objects, lists, dicts, or
closures.

### Python bridge today

`py_import`, `py_call`, and related builtins embed CPython. They are an
interoperability layer, not a performance strategy. Scientific acceleration in
1.1 must therefore come from native Talqor/runtime implementations, not from
delegating into CPython.

## Decision

### 1. Two library classes: built-in stdlib vs installable packages

Talqor 1.1 will distinguish:

- **built-in stdlib modules**: embedded into the compiler/runtime and available
  without installation;
- **installable packages**: resolved from a project manifest and fetched into a
  local package cache.

Built-ins are reserved for functionality that is:

- universally expected;
- tightly coupled to the host runtime;
- or needed to bootstrap the package ecosystem itself.

Initial 1.1 built-ins include:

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

### 2. Project manifest and lockfile

Each Talqor project root is identified by `talqor.toml`.

Baseline shape:

```toml
[package]
name = "demo"
version = "0.1.0"
entry = "src/main.tq"

[dependencies]
numpy = "^0.1"
scipy = "^0.1"
pandas = "^0.1"
```

Resolved versions are recorded in `talqor.lock`.

### 3. Import resolution grows a package layer

The language `import` syntax does not change.

Resolution order becomes:

1. embedded stdlib modules;
2. project-local files relative to the importing module;
3. project `stdlib/` overrides;
4. installed package module roots from the resolved dependency set.

This keeps the parser stable and moves package semantics into CLI project
context plus HIR import resolution.

### 4. Local cache layout

Installed packages live under a project cache:

```text
.talqor/
  packages/
    <name>/
      <version>/
        talqor.toml
        src/
```

The compiler only consumes resolved package roots. Version solving, fetching,
publishing, and cache population are CLI responsibilities.

### 5. Registry protocol

Talqor 1.1 uses a simple HTTP JSON registry API:

- `GET /api/v1/health`
- `GET /api/v1/index`
- `GET /api/v1/packages/<name>`
- `GET /api/v1/download/<name>/<version>`
- `POST /api/v1/publish`

The first backend is intentionally simple: disk-backed metadata and source
payloads, suitable for self-hosted registries and future hosted rollout.

### 6. Scientific packages are Talqor-native, not Python wrappers

Initial `numpy`, `scipy`, and `pandas` packages are published as ordinary
Talqor packages and may call:

- Talqor native runtime intrinsics;
- stable `extern "C"` kernels;
- later, dedicated SIMD/native extensions without changing package UX.

This keeps user imports Python-like while allowing Talqor-native execution.

### 7. Brook web library

`brook` is the first built-in web helper. In 1.1 it provides:

- declarative static routes for text, HTML, and JSON responses;
- method-specific route registration for a small Flask-like development flow.

Dynamic callback handlers are deferred until Talqor has a stable native
callback ABI for host event loops.

## Consequences

### Good

- Talqor gets a coherent ecosystem story instead of ad hoc compiler-embedded
  modules.
- Scientific packages can pursue real acceleration paths.
- Package UX can stay close to `pip` without forcing Python as the runtime.
- The parser and grammar stay stable.

### Costs

- CLI complexity increases materially: manifest parsing, resolution, install,
  publish, and registry operations.
- Import resolution must now understand project context.
- Built-in `json` remains statically shaped in 1.1: parsing uses explicit
  object/array entry points because Talqor does not yet expose a first-class
  tagged sum type in the surface language.
- `brook` starts as a development server, not a full async web framework.

## References

- `docs/adr/0001-c-abi-extern-declarations.md`
- `docs/adr/0004-python-embedding-strategy.md`
- `docs/tech/v1-boundary.md`
