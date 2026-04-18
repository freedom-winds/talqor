# ADR 0007: Backend Adapter ABI

- Status: Accepted
- Classification: 2.0-foundation
- Date: 2026-04-18

## Context

Talqor 2.0 must run tensor workloads on mature native runtimes instead of
rebuilding full frameworks. Phase 0 requires freezing the backend adapter
boundary before broad tensor and package API work.

Current constraints:

- existing `extern "C"` user ABI is scalar-only (ADR 0001);
- Talqor runtime and compiler are currently in `crates/talqor` with
  `talqor-rt` static re-exports;
- no tensor/backend ABI exists yet.

## Decision

### 1. Freeze a three-layer runtime boundary

Talqor 2.0 freezes the execution layering as:

```text
talqor-ai-api
  -> talqor-ai-runtime
    -> backend adapters
```

Interpretation for current repository:

- language/compiler/HIR/MIR/codegen stays in the existing compiler layer;
- backend-neutral tensor runtime responsibilities are carved into an AI runtime
  boundary;
- backend implementations are isolated adapters (`backend-aten`,
  `backend-onnxruntime`, future `backend-native`).

The concrete crate split can be incremental, but new tensor/runtime code must
target this boundary from day one.

### 2. Backend adapter contract is handle-based

Backend interaction uses opaque handles, not raw pointers to backend internals.

Required operation groups:

1. tensor creation and destruction;
2. metadata query (dtype, shape, stride, device);
3. host<->device transfer;
4. core op dispatch;
5. module/graph execution;
6. autograd hooks (`backward`, gradient node execution);
7. error/status reporting.

### 3. ABI surface style

The frozen shape is a versioned adapter interface with:

- opaque tensor/module/stream handles (`u64`/pointer-sized opaque ids);
- explicit status return codes;
- runtime-owned error string/message transport;
- explicit adapter version negotiation (`abi_version`).

Rust trait wrappers are allowed internally, but the stable boundary is defined
as a versioned function-table style ABI to keep dynamic or static adapter
loading possible.

### 4. Backend roles are frozen

- `backend-aten`: primary training and eager tensor execution backend.
- `backend-onnxruntime`: first inference/import backend for ONNX graphs.

ONNX Runtime is not the primary training backend.

### 5. Dispatch and ownership

- Device naming/dispatch follows ADR 0009 (`cpu`, `cuda:N`).
- Tensor handle ownership follows ADR 0006.
- Adapters must not implicitly move tensors between devices.
- Copy/move semantics are explicit API calls.

### 6. Failure semantics

Every adapter call returns a status code. On failure:

- adapter populates a runtime-visible error payload;
- Talqor runtime turns it into language-level exception/error propagation;
- no backend-specific panic/abort behavior is allowed as normal control flow.

## Consequences

### Good

- Compiler/runtime and backend implementations can progress independently.
- ATen and ONNX Runtime can be integrated quickly without leaking backend
  internals into Talqor language APIs.
- ABI versioning reduces long-term breakage risk.

### Costs

- Adapter authoring overhead increases versus direct backend calls.
- Marshaling and status handling adds engineering complexity.
- Versioning discipline becomes mandatory from Phase 2 onward.

## Rejected Alternatives

- Directly calling ATen APIs from compiler/runtime code paths: rejected due to
  tight coupling and poor replaceability.
- Freezing only Rust trait interfaces without ABI versioning: rejected because
  it blocks robust dynamic/static adapter evolution.
- Using ONNX Runtime as universal backend: rejected because training/autograd
  requirements are not its primary design target.

## Open Questions (deferred)

1. Whether adapter loading is linked-only in 2.0 GA or includes plugin loading.
2. Stream/event API depth needed for early multi-GPU support.
3. Minimum compatible versions of LibTorch and ONNX Runtime for release builds.

## References

- `docs/tech/2.0-ai-roadmap.md` (Phase 0, Phase 2)
- `docs/tech/2.0-execution-plan.md` (Workstream B)
- `docs/adr/0006-tensor-memory-model.md`
- `docs/adr/0009-device-abstraction.md`
