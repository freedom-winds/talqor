# ADR 0008: Autograd Model

- Status: Accepted
- Classification: 2.0-foundation
- Date: 2026-04-18

## Context

Talqor 2.0 must support native training loops. This requires a frozen autograd
model before building `nn`, `optim`, and large tensor API surfaces.

Current state:

- no first-class `Tensor` yet;
- no gradient graph/tape;
- no optimizer-facing gradient contract.

## Decision

### 1. Use reverse-mode dynamic autograd as the primary model

Talqor 2.0 adopts eager reverse-mode autograd (dynamic graph/tape), aligned
with mainstream tensor frameworks.

Forward-mode AD and compile-time symbolic differentiation are deferred.

### 2. Tensor autograd fields

Runtime tensor handles include:

- `requires_grad: bool`
- `grad: Option<TensorHandle>`
- `grad_fn: Option<NodeHandle>`
- `version_counter: u64` (for in-place mutation safety)

`requires_grad` defaults to `false`.

### 3. Graph recording rules

When an op executes with at least one differentiable input:

1. a backward node is created;
2. parent edges are recorded;
3. output tensor stores `grad_fn` and graph metadata.

When all inputs are non-differentiable, no backward node is recorded.

### 4. Backward entry contract

`backward(tensor)` is valid when:

- target is scalar-like, or
- caller provides an explicit upstream gradient seed.

Gradient accumulation is additive into `.grad`.

### 5. In-place op safety

In-place ops are allowed only when autograd invariants hold. Runtime checks:

- increment `version_counter` on mutation;
- detect stale graph captures across mutation boundaries;
- raise deterministic runtime errors when invalid in-place modification would
  corrupt gradient correctness.

### 6. Module and parameter behavior

- `Parameter` is a tensor wrapper that defaults to `requires_grad = true`.
- `Module` parameter traversal returns stable parameter handles.
- Optimizers consume parameter handles and read accumulated `.grad`.

### 7. Backend participation

Backward-node execution delegates kernel work through the backend adapter ABI
(ADR 0007). Talqor runtime owns graph orchestration and edge traversal;
backends own math kernels.

## Consequences

### Good

- Training semantics are frozen early and compatible with ATen-backed execution.
- `nn`/`optim` package design can proceed without guessing gradient behavior.
- Explicit mutation checks prevent silent gradient corruption.

### Costs

- Runtime graph bookkeeping introduces overhead that must be profiled later.
- Mutation/version tracking increases implementation complexity.
- Higher-order gradients are out-of-scope initially.

## Rejected Alternatives

- Pure static graph autograd first: rejected; too restrictive for early Talqor
  ergonomics and not aligned with phased rollout.
- Optimizer-managed manual gradients only: rejected; does not satisfy 2.0
  direct-training success criteria.
- Allowing unrestricted in-place mutation: rejected; high risk of silent wrong
  gradients.

## Open Questions (deferred)

1. Scope of higher-order gradient support (`create_graph`) in 2.x.
2. Checkpointing/recompute policy in long-sequence transformer training.
3. Gradient sparsity and memory-optimized accumulation formats.

## References

- `docs/tech/2.0-ai-roadmap.md` (Phase 0, Phase 3)
- `docs/tech/2.0-execution-plan.md` (Workstream B, C)
- `docs/adr/0006-tensor-memory-model.md`
- `docs/adr/0007-backend-adapter-abi.md`
