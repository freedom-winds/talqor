# ADR 0004: Python Embedding Strategy

- Status: Accepted
- Classification: v1-core
- Date: 2026-04-12

## Context

The tech route (Section 12.3) mandates embedded CPython as a v1
deliverable. The frozen scope is:

- importing Python modules
- calling Python functions
- reading / writing object attributes
- catching Python exceptions
- basic type mappings: int / float / bool / str / bytes / list / dict

Deferred (post-v1):
- exporting Talqor as a Python extension module
- deep NumPy / SciPy bridging
- complex object-model interconversion

Phase 3 landed the `extern "C"` infrastructure (ADR 0001) and the
runtime intrinsic pipeline (`HirExpr::RuntimeIntrinsic` →
`MirRValue::RuntimeCall`). Python embedding reuses both mechanisms.

## Decision

### 1. Binding crate: pyo3 behind a cargo feature

Use **pyo3 0.23+** with `auto-initialize` in embedding mode. The
`python` cargo feature gates all Python-specific code, following the
same pattern as the `llvm` feature (ADR 0002).

```toml
# crates/talqor/Cargo.toml
[features]
python = ["dep:pyo3"]

[dependencies]
pyo3 = { version = "0.23", features = ["auto-initialize"], optional = true }
```

Rationale: pyo3 manages the GIL, reference counting, type marshalling,
and error conversion. Raw FFI (`Py_Initialize`, `PyObject_Call`, etc.)
would duplicate all of this and introduce manual refcount bugs. The
`cpython` crate is less actively maintained.

### 2. No grammar changes — runtime intrinsic API

Python interaction is exposed through **builtin functions** recognized
in HIR `lower_stdlib_intrinsic`, not through new syntax. The user-facing
API:

```talqor
let np = py_import("numpy");
let arr = py_call(np, "array", [1, 2, 3]);
let shape = py_getattr(arr, "shape");
py_setattr(obj, "name", "hello");
let x = py_to_int(some_py_obj);
```

Rationale:
- No grammar change means no ADR for new syntax, no parser/AST/spec
  risk. The grammar's `import` system is tightly bound to Talqor module
  resolution — Python modules cannot be parsed as Talqor source.
- Syntactic sugar (`from python import numpy`) can be added post-v1 as
  a desugaring to these calls, with zero ABI or semantic impact.
- The existing `HirExpr::RuntimeIntrinsic` → `MirRValue::RuntimeCall`
  pipeline handles the lowering for free. MIR needs no changes.

### 3. Type representation: `TyKind::PyObject` + `TAG_PYOBJECT = 13`

A new `TyKind::PyObject` variant is added **unconditionally** to the
`TyKind` enum (the type concept exists regardless of the cargo feature).
A new tag constant `TAG_PYOBJECT = 13` is added to `runtime.rs`
(unconditional). At the Cranelift level, a PyObject is `I64` (an opaque
pointer to a heap-allocated `TalqorPyObject` wrapper).

The runtime wrapper struct:

```rust
#[cfg(feature = "python")]
pub struct TalqorPyObject {
    pub ref_count: i64,
    pub inner: pyo3::Py<pyo3::PyAny>,
}
```

`Py<PyAny>` is a GIL-independent owned reference. When
`TalqorPyObject` is dropped, its `Py<PyAny>` automatically decrements
the CPython reference count.

ARC integration: `TAG_PYOBJECT` arms are added to `talqor_arc_retain`
and `talqor_arc_release`, with the body gated by
`#[cfg(feature = "python")]`.

### 4. Runtime C ABI functions

All are `#[no_mangle] pub extern "C"`, gated with
`#[cfg(feature = "python")]`. Each acquires the GIL via
`Python::with_gil` and on Python exception calls `talqor_raise`.

| Function | Signature | Purpose |
|---|---|---|
| `talqor_py_import` | `(name: i64) -> i64` | Import module |
| `talqor_py_call` | `(obj: i64, method: i64, args: i64) -> i64` | `obj.method(*args)` |
| `talqor_py_call_func` | `(func: i64, args: i64) -> i64` | Call callable |
| `talqor_py_getattr` | `(obj: i64, name: i64) -> i64` | Get attribute |
| `talqor_py_setattr` | `(obj: i64, name: i64, val: i64) -> i64` | Set attribute |
| `talqor_py_to_int` | `(obj: i64) -> i64` | PyObject → i64 |
| `talqor_py_to_float` | `(obj: i64) -> f64` | PyObject → f64 |
| `talqor_py_to_str` | `(obj: i64) -> i64` | PyObject → string |
| `talqor_py_to_bool` | `(obj: i64) -> i64` | PyObject → bool |
| `talqor_py_to_list` | `(obj: i64) -> i64` | PyList → TalqorList |
| `talqor_py_to_dict` | `(obj: i64) -> i64` | PyDict → TalqorDict |
| `talqor_py_from_int` | `(val: i64) -> i64` | i64 → PyObject |
| `talqor_py_from_float` | `(val: f64) -> i64` | f64 → PyObject |
| `talqor_py_from_str` | `(str: i64) -> i64` | string → PyObject |
| `talqor_py_from_bool` | `(val: i64) -> i64` | bool → PyObject |
| `talqor_py_from_list` | `(list: i64) -> i64` | TalqorList → PyList |
| `talqor_py_from_dict` | `(dict: i64) -> i64` | TalqorDict → PyDict |

### 5. HIR dispatch for PyObject method/attribute access

When the receiver of a method call or field access is `TyKind::PyObject`,
HIR emits a `RuntimeIntrinsic` to `talqor_py_call` or
`talqor_py_getattr` instead of static class dispatch. This makes Python
objects feel natural:

```talqor
let np = py_import("numpy");
let arr = py_call(np, "zeros", [10]);
```

### 6. Exception bridge

Python exceptions are caught inside each `talqor_py_*` function and
converted to Talqor exceptions via `talqor_raise(msg_ptr)`. The
existing try/except mechanism (MIR codegen checks
`talqor_has_exception()` after every runtime call) propagates them
unchanged.

### 7. Backend neutrality

All Python lowering happens above MIR. Cranelift and LLVM codegens
only need to declare the `talqor_py_*` C ABI symbols (gated with
`#[cfg(feature = "python")]`) and register JIT symbols.

### 8. Feature gating — diagnostic for missing feature

If the `python` feature is disabled, `is_stdlib_intrinsic` does not
recognize `py_*` names. The HIR lowering reports "unknown function
'py_import'" — a clear compile-time diagnostic, not a link-time crash.

## Alternatives considered

### A. Raw CPython C API

Rejected. Manual `Py_INCREF` / `Py_DECREF`, GIL management, and error
checking would triple the code and introduce memory-safety risks that
pyo3 already handles.

### B. Grammar extension (`from python import numpy`)

Deferred to post-v1. The current `import` system parses the imported
file as Talqor source. Supporting Python modules would require a second
resolution path and a new AST node. The runtime-intrinsic approach
achieves the same capability without grammar risk, and syntactic sugar
can be added later as a pure desugaring.

### C. cpython crate

Rejected. Less active maintenance than pyo3, smaller ecosystem. pyo3
is the Rust community standard for Python embedding.

## Consequences

**Good**:
- Python interop ships without grammar changes, no parser/AST risk
- The `python` cargo feature keeps builds clean for users without Python
- Exception bridge reuses existing try/except — zero new error model
- MIR pipeline unchanged — all Python FFI is runtime-level
- Type mapping is explicit (no implicit coercions), clear to users

**Costs / trade-offs**:
- pyo3 adds ~5s to build time when the `python` feature is on
- GIL contention with async: v1 is single-threaded (ADR 0003), so
  acceptable. Multi-threaded schedulers post-v1 need GIL-release
  strategy
- v1 strings are leaked (no refcount); Python→Talqor string conversion
  inherits this (consistent, not a new issue)
- AOT linking requires `python3XX.lib` on the link line

## References

- `docs/talqor_tech_route_v1_complete_en.md` §12.3 (Python Strategy)
- `docs/spec/semantics.md` §10 (FFI Boundary Rulings)
- `docs/adr/0001-c-abi-extern-declarations.md`
- `docs/tech/v1-boundary.md` — Phase 5 list
