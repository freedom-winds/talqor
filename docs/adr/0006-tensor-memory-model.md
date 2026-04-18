# ADR 0006: Tensor Memory Model

- Status: Accepted
- Classification: 2.0-foundation
- Date: 2026-04-18

## Context

Talqor 2.0 requires a first-class `Tensor` model. The current numeric substrate
is `Vector`-centric and is not suitable for training runtimes, autograd, or
GPU execution.

The 2.0 roadmap requires us to freeze:

1. runtime tensor representation;
2. ownership and lifetime rules;
3. view/copy semantics;
4. relationship between tensor metadata and backend storage.

Without this freeze, backend adapter work and AI package APIs will drift.

## Decision

### 1. Tensor is a first-class owned handle

Talqor introduces a first-class `Tensor` type in the type system
(`TyKind::Tensor`).

A `Tensor` value is an ARC-managed handle to runtime-managed tensor state. It
is not an inline value type.

### 2. Runtime tensor metadata is mandatory

Every runtime tensor handle stores:

- `dtype`
- `rank`
- `shape`
- `stride`
- `device`
- `storage_handle`
- `offset`
- `requires_grad`

This metadata exists even when backend execution is delegated (ATen, ONNX
Runtime, future native backend).

### 3. Storage and view model

Tensor data ownership is split from tensor view metadata:

- `TensorStorage`: owns the actual bytes and device allocation;
- `TensorHandle`: references storage plus view metadata (`shape`, `stride`,
  `offset`).

`reshape`, `view`, `transpose`, and `slice` create new handles that can share
the same `TensorStorage` when layout rules allow.

`contiguous` and explicit copy operations allocate new storage when needed.

### 4. Ownership and lifetime

- `TensorHandle` is ARC-managed with a dedicated runtime tag (`TAG_TENSOR`).
- `TensorStorage` is ref-counted independently because one storage can be
  referenced by many views.
- Releasing the last `TensorHandle` reference decrements storage ownership.
- Releasing the last `TensorStorage` reference frees backend memory on its
  owning device.

### 5. Mutation model

Default tensor APIs are out-of-place (functional style).

In-place ops are allowed only through explicit in-place entry points (for
example `_`-suffixed APIs in higher layers) and must participate in autograd
version checks (ADR 0008).

### 6. Dtype baseline

Phase 1 baseline dtypes are frozen as:

- `f32`
- `f64`
- `i32`
- `i64`
- `bool`

`f16` and `bf16` are deferred to transformer/mixed-precision phases.

### 7. Device coupling

Tensor storage is always device-owned and device-explicit. Cross-device tensor
transfers are explicit API calls (`to(device)`), with no hidden migration.
Device naming and dispatch are frozen in ADR 0009.

## Consequences

### Good

- Compiler, runtime, and backend work can converge on one tensor contract.
- View operations are cheap and compatible with mature backend semantics.
- Autograd graph nodes can point at stable tensor handles.

### Costs

- Runtime complexity increases: two-layer ownership (`TensorHandle` +
  `TensorStorage`) must remain consistent.
- Reference counting and aliasing correctness become core correctness risks.
- Additional ABI work is required for backend adapters (ADR 0007).

## Rejected Alternatives

- Reusing `Vector` as the AI tensor substrate: rejected; missing rank/stride/
  device/storage semantics.
- Inline tensor values in stack slots: rejected; cannot represent shared device
  buffers and view aliasing safely.
- Copy-on-view semantics only: rejected; too expensive and not compatible with
  mainstream tensor runtime behavior.

## Open Questions (deferred)

1. Pinned host memory policy for high-throughput host<->device transfers.
2. Memory pool behavior and allocator tuning per backend.
3. Whether sparse tensor storage joins Phase 6+ or remains post-2.0.

## References

- `docs/tech/2.0-ai-roadmap.md` (Phase 0, Phase 1)
- `docs/tech/2.0-long-term-goal.md` (Success Criteria)
- `docs/tech/2.0-execution-plan.md` (Workstream A, B)
