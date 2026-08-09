# ADR 0011: Owned Runtime Values And ARC Boundaries

Status: Accepted for the v1.7 optimization line

## Context

Talqor passes pointer-shaped values through an `i64` C ABI. Containers and
tasks already carried reference counts, but strings were raw `Box<String>`
allocations and `talqor_arc_retain`/`talqor_arc_release` ignored
`TAG_STRING`. Aggregate destruction also did not release pointer elements.
That made aliasing, overwrite, return, capture, and async result lifetime
dependent on leaks.

## Decision

Runtime pointer values have four ownership states:

- **owned**: one ARC reference must eventually be transferred or released;
- **borrowed**: valid only while its owner remains alive and cannot be
  independently released;
- **consumed**: ownership was transferred and the source cleanup is disabled;
- **immortal**: a future static allocation class on which retain/release are
  no-ops. v1.7 does not yet emit immortal strings.

Function pointer parameters use a borrowed ABI. MIR retains pointer parameters
on entry, making their function-local bindings owned; both backends release
those bindings on exit. A returned owned local transfers its reference to the
caller. Copying a named pointer local retains it, while assigning from a fresh
temporary moves it. Reassignment retains the new value before releasing the
overwritten value.

Aggregate storage is owning. List, tuple, dictionary, object-field, closure
capture, task result/error, and async pointer-slot stores retain the incoming
pointer and release an overwritten pointer. Aggregate destruction recursively
releases tagged elements. Getter functions that cross the generated-code ABI
return an owned copy unless their name and contract explicitly say the result
is borrowed. `talqor_task_get_local_ptr` is such a borrowed getter.

Strings use a `TalqorString` allocation containing the string payload and an
ARC count. The payload remains the first field for compatibility with existing
runtime-only string borrows; generated code treats the pointer as opaque.
String builders use the same allocation and therefore materialize into an
ordinary owned string without copying.

Async pointer spill slots are tagged and owning. `set_local_ptr` retains the
new value and releases the previous value, `get_local_ptr` borrows, and task
destruction releases every occupied slot.

## Consequences

- Pointer values can be reclaimed instead of deliberately leaked.
- Aggregate and closure lifetimes are recursive and overwrite-safe.
- Retain/release traffic is temporarily higher at conservative copy and
  parameter boundaries. Ownership-SSA cleanup may remove a pair only when no
  consuming, escaping, or identity-visible operation occurs between it.
- Raw construction that bypasses owning store functions is forbidden for
  pointer-tagged aggregate elements.
- Cycle collection is not provided; cyclic object graphs remain a documented
  limitation of ARC.

