# ADR 0003: Async / Await Model and Task Scheduler

- Status: Accepted
- Classification: v1-core
- Date: 2026-04-12

## Context

Phase 4 of the v1 boundary locks in async / await. Unlike most "we'll
add it later" language features, the v1 semantic freeze
(`docs/spec/semantics.md` §11) explicitly makes async a **core**, not
auxiliary, feature. The frozen rules are:

1. async functions are semantically lowered into state machines
2. `await` is a suspension point
3. local state must be recoverable across suspension
4. both completion and error results must be recoverable
5. task objects are heap objects managed by ARC

Grammar §15 further specifies:

- `async def func` declares an async function
- calling an async function produces `Extended.AsyncTask`
- the declared return type is the **final** result type, not the task
- `await` may appear only inside async-function bodies
- task exceptions are rethrown at `await` time
- no top-level `await` in v1 (§12 locks this for post-v1)

These are the contract surfaces we must not break. Everything below is
implementation strategy.

## Decision

### 1. Two-function lowering per async declaration

Every `async def func f(params) -> T { body }` compiles into two
MIR-level functions:

1. **`f`** — the constructor. Normal function, signature
   `f(params) -> i64` (returns a task pointer). Its body is fixed:
   allocate a `TalqorTask` sized for the body's locals, spill params
   into the task's local slots, return the task pointer.

2. **`f__resume`** — the state machine. Signature
   `f__resume(task: i64) -> i32` (returns a status code:
   `TASK_PENDING = 0`, `TASK_READY = 1`, `TASK_ERROR = 2`). Its body is
   the original function body, with each `await` site split into a
   suspend block + a resume block, and with a state-dispatch prelude
   at the entry.

The compiler never exposes `f__resume` as a callable symbol — it is
invoked only via a function pointer stored inside the task.

Both functions share the same MIR pipeline. The `__resume` split is
performed during HIR → MIR lowering; downstream MIR and codegen are
unchanged except for three new runtime intrinsics.

### 2. State-dispatch prelude

At the top of every `f__resume`, the MIR builder emits:

```
entry:
  state = talqor_task_get_state(self_task)
  if state == 0 goto body_entry
  else goto resume_N0
resume_N0:
  if state == 1 goto resume_after_await_1
  else goto resume_N1
...
```

`state == 0` means "first entry, run the original body from the
top". Each subsequent state ID corresponds to the resume block after
the Nth await point.

### 3. Local spill / reload across `await`

To satisfy semantic rule (3) ("local state recoverable across
suspension"), v1 implements the **naive** strategy:

- Every named MIR local is assigned a task-local slot index.
- Before each `await` suspend, the MIR builder emits RuntimeCall
  `talqor_task_set_local_i64` / `talqor_task_set_local_f64` for every
  named local, spilling them into the task's slot table.
- After each `await` resume, the MIR builder emits the mirror
  `talqor_task_get_local_*` calls to reload every named local.

This is wasteful — many locals are not live across the await — but
correct, and does not require a liveness analysis pass. Optimization
(spill only live-across-await) is explicitly **post-v1**; it does not
change the ABI, so later passes can drop the redundant spills without
breaking anything.

**Pointer locals (string / list / object / etc.) are not
spill/reloaded in the v1 drop** — async bodies in v1 can only carry
scalar locals (`int64`, `float64`, `bool`) across an await. Attempting
to hold a pointer value across an await is a **diagnosed error** at
HIR lowering time. This constraint is v1-only; the plan for generic
pointer spill + ARC hand-off lives in a follow-up ADR.

#### 3a. ARC ownership for inner task values

An `await inner(...)` site evaluates its child expression to a fresh
`Task`-typed temporary. That temporary's pointer is then handed to
`talqor_task_set_awaiting(self, child)`, which **transfers ownership
without retaining** — the parent's `awaiting` slot becomes the sole
strong reference, and the child is released when the parent clears
`awaiting` after a READY/ERROR resume.

Two ownership rules follow from this, and both are enforced by the
MIR builder (see `MirBuilder::moved_locals` and
`mark_moved_if_pointer_temp`):

1. The temp holding `child` at the suspend site is marked **moved**
   so the function-exit cleanup does not release it when the resume
   returns `TASK_PENDING`. Releasing it would drop `ref_count` to 0
   and free the child while `parent.awaiting` still pointed at it.
2. The temp produced by `talqor_task_get_awaiting` inside the resume
   block is marked moved as well — it is a *borrow*, not a fresh
   strong reference. Cleanup must not double-release a pointer the
   `awaiting` slot already owns.

The same mechanism protects the general pattern `let x = expr` where
`expr` produces a fresh pointer temp (any ARC type): the temp is
marked moved so only the receiving named local releases its ref at
cleanup. This is the minimum coherent ARC ownership discipline until
a full liveness-based move/copy analysis lands post-v1.

### 4. `await` position restriction

v1 only allows `await` in three positions:

- `let x = await e;`
- `x = await e;`
- `return await e;`

Any other position (nested inside an expression, e.g. `f(await g())`)
is rejected by the HIR lowering with a clear diagnostic. This is a
**v1-only restriction**. The semantic rules (await = suspension point,
errors rethrown) are unaffected, and the general case can be added
later by applying the same suspend/resume pattern at arbitrary
positions.

**Rationale**: restricting `await` to statement-level positions means
the MIR builder only has to split basic blocks at statement
boundaries, not in the middle of an expression evaluation. This
cuts the implementation surface dramatically without shrinking the
semantic contract.

### 5. Task scheduler — single-threaded cooperative loop

v1 ships one scheduler: a **single-threaded, cooperative run loop**
that drives a single root task until it completes. Concretely:

- `talqor_task_run(root_task)` enters the loop
- the loop repeatedly calls `talqor_task_poll(task)` on the root
- `talqor_task_poll`:
  1. if task is already READY or ERROR, return its status
  2. if task is waiting on a child task (`task->awaiting != 0`), poll
     the child first; if the child is PENDING, return PENDING; if
     ready, clear `awaiting` and drop into the resume function
  3. if task has a pending timer deadline in the future, return
     PENDING
  4. otherwise call `(task->resume_fn)(task)` and return its status

- when the top-level poll returns PENDING, the scheduler scans for
  the earliest timer deadline across the wait chain and blocks the
  host thread until that deadline (via `std::thread::sleep`). Then it
  re-polls.

This is the minimum viable scheduler that honours semantic rules 1-5
without committing to any particular async I/O strategy. It is
deliberately **not** layered on top of `tokio` / `libuv` — those are
post-v1 optional layers on top of the frozen Task ABI.

### 6. Task memory model

The v1 task struct (`TalqorTask` in `runtime.rs`) has this shape:

```rust
pub struct TalqorTask {
    pub ref_count: i64,
    pub state: i32,
    pub status: i32,            // TASK_PENDING / READY / ERROR
    pub result_tag: i64,
    pub result_val: i64,        // bits-packed i64/f64/bool
    pub error_tag: i64,
    pub error_val: i64,         // bits-packed error value
    pub awaiting: i64,          // child task pointer, or 0
    pub resume_fn: i64,         // function pointer to f__resume
    pub locals_i64: Vec<i64>,   // spilled scalar locals (int/bool slot pool)
    pub locals_f64: Vec<f64>,   // spilled scalar locals (float slot pool)
    pub timer_deadline_ms: i64, // 0 = no timer
}
```

Tasks are ARC-managed using the existing `talqor_arc_retain` /
`talqor_arc_release` machinery. A new type tag `TAG_TASK = 12` is
added. `TyKind::Task` joins the `TyKind` enum.

### 7. Exception propagation through `await`

Semantic rule (6) ("task exceptions are rethrown at await time")
is honoured by `talqor_task_await_result`, which is called at each
resume site:

- If the awaited child task is in status READY, the result is loaded
  into the caller's slot and lowering continues.
- If the awaited child task is in status ERROR, the error payload is
  copied into the self-task's error slot, the self-task's status is
  set to ERROR, and the resume function returns
  `TASK_ERROR`. This propagates the failure upward through the poll
  chain until some outer `await` or `talqor_task_run` handles it.

v1 does not expose catch-at-await syntax. The error surfaces as the
root task's error result, which `talqor_task_run` returns and the
top-level entry prints / propagates.

### 8. Stdlib intrinsics added in Phase 4

- **`timer_sleep(ms: Number.int64) -> Extended.AsyncTask`**: returns
  a task whose only effect is to become ready once `ms` milliseconds
  have elapsed, driven by the scheduler's timer wheel.
- **`io_read_line_async() -> Extended.AsyncTask`**: returns a task
  that eagerly reads a line from stdin (synchronous stub in v1, which
  exercises the task ABI). True non-blocking stdin reads are post-v1.
- **`run_task(task: Extended.AsyncTask) -> T`**: blocking driver for
  non-async contexts. Calls the scheduler, waits for completion, and
  returns the result. Exists because v1 disallows top-level `await`
  but users still need to retrieve a task's result from `main`.

### 9. Backend neutrality

All async lowering happens above MIR. Codegen (`codegen/mod.rs` for
Cranelift; `codegen/llvm.rs` for LLVM) only has to:

1. declare the new `talqor_task_*` runtime functions in its runtime
   table
2. register their pointers in the JIT symbol map

No backend-specific CFG splitting, no coroutine intrinsic, no target
runtime dependency.

## Alternatives considered

### A. Stackful fibers (ucontext / Windows Fibers)

Rejected. Each task would own a 64KB stack, cross-platform fiber
APIs are inconsistent, and — most critically — the semantic freeze
says "async functions are semantically lowered into **state
machines**." Fibers would violate the spec even if they would work.

### B. LLVM coroutine intrinsics

Rejected for v1. Would tie the async feature to the LLVM backend,
violating backend neutrality. MIR must stay the semantic boundary.
Reconsider post-v1 if LLVM becomes the default backend.

### C. Tokio / libuv / io_uring layered runtime

Deferred. These are sources of async *readiness*, orthogonal to the
state-machine lowering we are freezing. A `Task` whose `resume_fn`
reads from a `tokio::oneshot` is the same MIR shape as one driven by
our toy scheduler. Keeping the v1 scheduler trivial makes the contract
legible; a richer scheduler can replace it later without touching the
state-machine lowering.

### D. Full liveness-based spill

Deferred. A liveness analysis over the HIR CFG (or MIR after
lowering) would tell us exactly which locals must cross each await.
For v1, we spill everything. This is wasteful per await site but
correct, and has zero effect on the runtime ABI. The future
optimisation is a pure compiler improvement.

## Consequences

**Good**:
- Matches the semantic freeze line-by-line.
- Implementation is one MIR pass + one runtime module + ~10 runtime
  functions. Shippable in a single Phase 4 iteration.
- Backend-agnostic. Cranelift JIT, Cranelift AOT, and the LLVM
  scaffold all pick it up for free.
- Future performance work (liveness-based spill, real I/O drivers,
  cross-task cancellation) is additive — none of it breaks the v1 ABI.

**Costs / trade-offs**:
- The naive spill/reload is noisy in generated code. Optimised later.
- Pointer locals cannot cross an `await` in v1. Async functions that
  need to hold a list / object through a suspension need a post-v1
  ADR that adds ARC-safe pointer spill.
- `await` is restricted to three statement positions in v1. Nested
  expression positions (e.g. `f(await g(), await h())`) are a
  diagnosed error. Raising this restriction is additive.
- No cooperative multi-task scheduling (no `Task.all`, no parallel
  joins). Single-root-task model is intentional for v1.

## References

- `docs/spec/grammar.md` §15 (Async Functions)
- `docs/spec/semantics.md` §11 (Minimal Frozen Boundary of async)
- `docs/tech/v1-boundary.md` — Phase 4 list
- `docs/adr/0002-llvm-backend-strategy.md` — why MIR is the semantic
  boundary below the backend
