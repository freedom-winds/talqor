# Talqor v1 Supplementary Notes on Semantic Freeze

## 0. Purpose of This Document

This document supplements two categories of content:

1. Semantics that are not suitable for detailed expansion in the grammar document, but must be frozen;
2. Low-level decisions mentioned in the technical route document that must be fixed in advance.

This document is not a tutorial. It is a normative supplement.

---

## 1. Final Ruling on Boolean and Bitwise Operations

### 1.1 Boolean Operations

- `&&`: logical AND
- `||`: logical OR
- `!`: logical NOT

Operands must be of type `Const.bool`.

### 1.2 Bitwise Operations

- `&`: bitwise AND
- `|`: bitwise OR
- `^^`: bitwise XOR
- `~`: bitwise NOT
- `<<`: left shift
- `>>`: right shift

Operands must be integer Number types.

### 1.3 Automatic Mixing Is Forbidden

The following behaviors are forbidden in v1:

- treating integers as `Const.bool` for `&&` / `||`;
- relying on the implicit rule that “non-zero means true.”

If conversion is needed, it must be explicit.

---

## 2. `none` and Nullable Types

## 2.1 Bare `none`

The bare literal `none` has the fixed type `Const.none`.

## 2.2 `T?`

`T?` denotes a nullable type.  
Its semantics are:

- it can store `T`
- it can also store `none`

## 2.3 Category Null Constants

`Number.none`, `Character.none`, `Dataset.none`, `Extended.none`, and `Exception.none` are mainly used for:

- standard library interfaces
- FFI wrappers
- clearly distinguishing the source of null values inside the compiler and runtime

In ordinary user-level code, `T?` + `none` should be preferred.

---

## 3. Parameter Binding and Default Values

## 3.1 Positional Parameters and Named Parameters

Binding order at call time:

1. fill slots from left to right using positional arguments first;
2. then process named arguments;
3. then process variadic arguments;
4. if required parameters are still unbound, report an error.

## 3.2 Evaluation Timing of Default Values

Default values are evaluated once when the module containing the function definition is initialized.  
Therefore, it is not recommended to use mutable containers as default values.

If this were changed in the future to “recompute on every call,” it would affect the ABI and function object initialization, so v1 freezes the rule as “evaluate once at definition time.”

---

## 4. The Fundamental Difference Between `class` and `structure`

## 4.1 class

- reference semantics
- heap object by default
- low-cost handle copying
- suitable for behavior encapsulation and shared state

## 4.2 structure

- value semantics
- suitable for small numeric structures and data aggregation
- can be inlined
- suitable for FFI layout mapping

## 4.3 Why They Must Not Be Made the Same Kind of Object

If `class` and `structure` differed only in syntax while both used the same dynamic object model underneath, this would lead to:

- degraded performance in numeric scenarios
- unstable FFI layout
- increased ARC pressure
- MIR being unable to distinguish move operations effectively from reference-handle operations

Therefore, v1 explicitly distinguishes the two.

---

## 5. Unified Ruling on `_init`

The constructor name is uniformly `_init`.  
All documents, examples, and compiler implementations must use `_init`.  
`init` is no longer accepted as the formal name.

---

## 6. Whether Dynamic Addition of class Fields Is Allowed

It is not allowed in v1.  
Reasons:

1. it conflicts with fixed object layout;
2. it conflicts with optimization;
3. it conflicts with a stable ABI;
4. it conflicts with the goal of a lightweight runtime.

If support for something like a “dynamic property table” is needed in the future, it may only be introduced as an additional standard-library object type, and must not retroactively modify v1 `class` semantics.

---

## 7. Frozen Rules for Closure Capture

In v1, closures capture by lexical scope by default.  
The implementation ruling is:

1. if a value is read-only and can be statically proven not to escape, it may be captured directly by value;
2. if it may be shared or escape, it is promoted to a heap-allocated closure environment;
3. the closure environment is managed with ARC;
4. the closure environment is invisible to the user;
5. v1 does not provide an explicit capture list.

This means that how a closure captures variables is determined by the compiler, but the external semantics are stable.

---

## 8. `raise` and `giveup`

## 8.1 `raise`

Used for recoverable exceptions and participates in the normal exception propagation chain.

## 8.2 `giveup`

Used for unrecoverable errors.  
The design goals are:

- to clearly distinguish business exceptions from fatal errors;
- to avoid collapsing all errors into a single layer.

## 8.3 `finally`

`finally` is executed regardless of how control leaves the `try` block.  
Exit paths include:

- normal fallthrough
- `return`
- `break`
- `continue`
- `raise`
- `giveup`

---

## 9. Module Initialization

Frozen rules for v1:

1. a module is initialized upon first import;
2. initialization occurs at most once;
3. if circular imports exist, module states are divided into:
   - not started
   - initializing
   - completed
4. if an unfinished symbol of a module in the “initializing” state is accessed, a module-initialization error is reported at runtime.

---

## 10. FFI Boundary Rulings

## 10.1 class

`class` instances are not exposed directly as stable C ABI objects.  
When crossing the C ABI boundary, one should pass:

- a handle pointer
- or a converted plain structure / slice / primitive

## 10.2 structure

A `structure` may participate in FFI as a stable-layout object, provided that:

- field order is fixed
- field types are all ABI-representable
- it contains no hidden heap-object fields (or such fields are explicitly wrapped)

## 10.3 string / slice

For v1, it is recommended to represent them uniformly across boundaries using:

- `ptr + len`
- plus `cap` when necessary (only for writable buffers)

as the cross-boundary representation.

---

## 11. The Minimal Frozen Boundary of async

v1 is not “no async at all for now, decide later.”  
v1 must at minimum freeze the following:

1. async functions are semantically lowered into state machines;
2. `await` is a suspension point;
3. local state must be recoverable across suspension;
4. both completion results and error results must be recoverable;
5. task objects are heap objects managed by ARC.

High-level networking libraries may be added later, but this state-machine boundary must not be changed afterward.

---

## 12. Things That May Be Added Later, But Must Not Retroactively Alter v1

If the following capabilities are added in the future, they must be layered on top of the existing v1 boundaries rather than retroactively altering v1:

- generics
- trait / interface
- macro system
- pattern matching
- top-level await
- more complex schedulers
- deeper Python object interconversion
- automatic C++ binding
- GPU / MLIR backend

---

## 13. Final Summary of Rulings

The key frozen points of Talqor v1 are as follows:

1. bool is `Const.bool`
2. Boolean operations are `&& || !`
3. Bitwise operations are `& | ^^ ~ << >>`
4. `class` = fixed-layout reference type
5. `structure` = fixed-layout value type
6. `_init` is the only formal constructor name
7. `T?` is the nullable type notation
8. closures have stable capture semantics
9. exceptions may not cross the C ABI boundary directly
10. async semantics belong to the core of v1, not to an auxiliary feature to be decided later
