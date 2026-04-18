# ADR 0009: Device Abstraction

- Status: Accepted
- Classification: 2.0-foundation
- Date: 2026-04-18

## Context

Talqor 2.0 requires explicit CPU/GPU tensor execution with predictable dispatch
and ownership behavior. Without a frozen device model, backend integration and
autograd correctness will diverge.

## Decision

### 1. Canonical device identifiers

Talqor 2.0 freezes canonical device strings as:

- `cpu`
- `cuda:<index>` where `<index>` is `0..n`

Examples: `cpu`, `cuda:0`, `cuda:1`.

### 2. Device is first-class tensor metadata

Every tensor handle records its device identity. Device is not inferred from
ambient execution context.

### 3. Default and explicit placement

- default tensor creation target: `cpu`;
- explicit placement APIs are required for non-default devices;
- user-visible APIs should support `to(device)` and equivalent explicit
  transfer calls.

### 4. No implicit cross-device movement

Talqor runtime and backend adapters must not silently move tensors between
devices during ordinary op dispatch.

Cross-device copies are explicit operations with defined ownership outcomes.

### 5. Dispatch policy

- `cpu` dispatches to CPU-capable backend execution.
- `cuda:<index>` dispatches to CUDA-capable backend execution.
- If requested device is unavailable, runtime returns deterministic error rather
  than silently downgrading to `cpu`.

### 6. Capability query surface

Runtime exposes device enumeration and capability checks as stable service
functions (device count, availability, memory query baseline). Higher-level
APIs can wrap these for user ergonomics.

### 7. Extension rule

Additional device kinds (for example `rocm`, `mps`, `xpu`) require a follow-up
ADR and cannot be introduced ad hoc.

## Consequences

### Good

- Device behavior is predictable and testable.
- Backend adapter implementations can share one dispatch contract.
- Multi-GPU/distributed phases have a stable foundation.

### Costs

- Users must be explicit about placement for performance-sensitive code.
- Some convenience behaviors (implicit fallback) are intentionally disallowed.

## Rejected Alternatives

- Implicit device migration: rejected due to hidden copy costs and debugging
  complexity.
- Stringly ungoverned device naming: rejected; too brittle for ecosystem and
  package compatibility.
- Immediate multi-vendor identifier expansion in Phase 0: rejected to keep
  early implementation bounded.

## Open Questions (deferred)

1. Stream/queue abstractions and synchronization semantics.
2. Pinned-memory APIs and transfer overlap behavior.
3. Device-affinity defaults for dataloader workers in future phases.

## References

- `docs/tech/2.0-ai-roadmap.md` (Phase 0, Phase 2, Phase 8)
- `docs/tech/2.0-execution-plan.md` (Workstream B)
- `docs/adr/0006-tensor-memory-model.md`
- `docs/adr/0007-backend-adapter-abi.md`
