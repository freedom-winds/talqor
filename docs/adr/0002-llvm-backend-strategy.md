# ADR 0002: LLVM Backend Strategy

- Status: Accepted
- Classification: v1-core
- Date: 2026-04-11

## Context

Phase 3 of the v1 boundary lists an LLVM backend (`docs/tech/v1-boundary.md`,
section "Phase 3"). Tech route section S4.6 and architecture.md both declare
that "Talqor semantics are already fixed at the MIR layer", so LLVM adoption is
a pure backend decision — it does not change HIR, MIR, the runtime ABI, or the
stdlib contract.

Two orthogonal questions must be settled before writing code:

1. **Which Rust binding to LLVM?** — `inkwell` (safe wrapper) vs `llvm-sys`
   (raw FFI). Each constrains the build chain, MSRV, and CI cost differently.
2. **Coexist or replace Cranelift?** — does LLVM become the single backend,
   replacing `JitCompiler` and `AotCompiler`, or does it sit beside Cranelift
   selected by a build flag?

Both questions are load-bearing for Phase 3 shipping and for downstream tooling
(LSP, CI, release artefacts). They are also effectively irreversible once code
and CI assume a given answer, which is why an ADR is written before any code.

## Decision

### 1. Use `inkwell` as the Rust binding

Adopt the `inkwell` crate, pinned to a single LLVM major version, as the Rust
binding to LLVM. Concretely, v1 targets **LLVM 18** via `inkwell` with the
`llvm18-0` feature (subject to bump if a newer stable LLVM is required before
v1 release).

Reasoning:

- `inkwell` wraps `llvm-sys` in a safe, idiomatic Rust API — type-checked
  builders, borrow-checked context lifetimes, and enums for opcodes. This
  matches the rest of the codebase (Cranelift is also used via a safe wrapper).
- Developer cost to write and review IR-building code with raw `llvm-sys` is
  high enough that it would slow all future backend work, including diagnostic
  improvements and inlining tuning.
- `inkwell`'s version-pinning via cargo features is strict but predictable. We
  pay the cost of one upgrade step whenever LLVM majors bump; in exchange we
  do not need to maintain our own safe wrappers around every new IR construct.
- `llvm-sys` remains available as an escape hatch for constructs not yet
  exposed by `inkwell`, but no code should reach for it without a paired issue
  and comment explaining why.

### 2. Coexist with Cranelift (flag-selected)

LLVM is added **beside** Cranelift, not in place of it. The two backends share
everything above MIR and the same runtime, and diverge only in the
`codegen/` subtree:

- `JitCompiler` and `AotCompiler` continue to use Cranelift and remain the
  default for `talqor run`, `talqor repl`, and `talqor build` without flags.
- A new `LlvmCompiler` type provides `compile_to_object(&mir, &Path)`. It is
  invoked only when the user passes `talqor build --backend=llvm`.
- `talqor run` / `talqor repl` stay on Cranelift in v1. LLVM JIT (ORC / MCJIT)
  is not wired up; a later ADR can revisit this once the AOT path is stable.
- LLVM is an **optional** cargo feature of the `talqor` crate, gated behind
  `features = ["llvm"]`. Default builds still only depend on Cranelift, so
  contributors who do not have LLVM installed can still build and test.

Reasoning:

- Cranelift's strengths (fast startup, pure Rust, clean cargo integration) are
  exactly what the interactive `run`/`repl` paths need. Replacing it would
  regress REPL latency, bloat build times, and tie contributor onboarding to a
  system LLVM install — an unacceptable cost for a compiler still finding its
  audience.
- LLVM's strengths (mature optimizer, richer target coverage, `-O3`-class
  codegen) are exactly what future `talqor build --release` should offer. A
  flag-selected second backend gives us both without cross-contamination.
- Keeping both backends also forces MIR to remain genuinely backend-agnostic.
  If only one backend ever exists, the MIR contract drifts toward whatever
  that backend happens to accept. This is a structural benefit that persists
  independent of the feature itself.

### 3. MIR stays the contract; runtime ABI stays unchanged

LLVM codegen consumes `MirModule` directly and emits IR with **the same C ABI
signatures** as Cranelift:

- Runtime functions (`talqor_*`) are declared as `extern` functions in the
  LLVM module; symbol resolution at AOT time goes through the system linker
  against `talqor-rt` (same staticlib as the Cranelift AOT path).
- User-declared `extern "C"` functions (ADR 0001) are declared as LLVM extern
  functions with the same signature rules — primitive types only, C calling
  convention, no exception propagation across the boundary.
- `__talqor_main` is emitted with `external` linkage, matching the Cranelift
  AOT path so the existing Rust-driven linker wrapper works unchanged.

MIR changes required by LLVM are explicitly out of scope for this ADR. If the
first implementation spike needs to add a MIR field or opcode, a follow-up
ADR must be written rather than lowering the change in-place.

## Consequences

- The `talqor` crate gains an optional `llvm` feature. CI matrix expands to
  two jobs: `--features llvm` (requires LLVM 18 installed) and default (no
  LLVM). The LLVM job is allowed to be slower but must be blocking for
  release builds.
- `crates/talqor/src/codegen/mod.rs` will be split: the shared
  `CraneliftCompiler` stays, and a sibling `codegen/llvm.rs` module is added
  under the feature flag. The public `lib.rs` surface gains
  `compile_to_object_llvm()` gated on the feature.
- Release artefacts for v1 ship with LLVM enabled by default. Source builds
  remain possible without LLVM at the cost of losing `--backend=llvm`.
- Cranelift's continued presence fixes the MIR-contract drift risk mentioned
  above but also means any new MIR opcode must be implemented in **both**
  backends before it can be merged. This is a real ongoing tax and must be
  accepted.
- Diagnostic quality is unaffected: all diagnostics still come from HIR /
  MIR, never from the backend.

## Rejected alternatives

- **Replace Cranelift with LLVM.** Would simplify `codegen/` at the cost of
  REPL/JIT latency, contributor onboarding, and MIR contract drift. Not worth
  the simplification.
- **Use `llvm-sys` directly.** Faster dependency resolution and no version
  coupling to `inkwell` releases, but far higher review and maintenance cost
  per line of codegen. Rejected.
- **Build a custom LLVM IR emitter over `llvm-sys`.** Equivalent to reinventing
  the wrapped parts of `inkwell`. Rejected.
- **Wait for MLIR.** MLIR is a plausible *additional* backend in the Phase 5+
  timeframe (see v1-boundary.md "post-v1-compatible: GPU / MLIR backend"), but
  does not replace LLVM for scalar CPU codegen on v1's schedule. Deferred.
- **JIT via LLVM ORC for `talqor run`.** Cranelift JIT already covers this
  path adequately. Adding ORC in v1 duplicates work for no user-visible gain.
  Revisit if and only if profile data shows `talqor run` is compile-time
  bound on hot loops.

## Open questions (deferred)

1. Minimum supported LLVM version for the v1 release. Locked to LLVM 18 here,
   but may bump once before v1 ships if a compelling reason appears (e.g. a
   fix in an opt pipeline relevant to Talqor workloads).
2. Whether `talqor build` without flags should auto-promote to LLVM at `-O3`.
   The current answer is "no — user must pass `--backend=llvm` explicitly".
   Revisit after benchmarks compare Cranelift AOT vs LLVM `-O2`/`-O3` on
   representative programs.
3. LLVM-side LTO and PGO. Both are post-v1 — not blocked by this ADR but not
   committed to either.
4. Windows LLVM install story. Linux and macOS packaging is straightforward;
   Windows may require documenting a specific LLVM install path or shipping
   a prebuilt bundle. Tracked as a Phase 3.5 tooling follow-up.

## Classification

v1-core. Required for the LLVM backend milestone of Phase 3.
