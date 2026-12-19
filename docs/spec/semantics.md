# Talqor v1.8 Supplementary Notes on Semantic Freeze

## 0. Purpose of This Document

This document supplements two categories of normative semantics for Talqor v1 (through v1.8 "AI-Better", ADR 0012 and ADR 0013):

1. Semantics that are not suitable for detailed expansion in the grammar document (`docs/spec/grammar.md`), including evaluation order, ownership, type inference, and static HIR type checking;
2. Low-level runtime, memory, and ABI invariants that must remain frozen across minor releases.

This document is not a tutorial. It is a normative specification supplement.

### 0.1 Progressive Type and Keyword Equivalence (v1.0–v1.8)

In all semantic rules below, the concise v1.8 forms and the qualified v1.0–v1.7 forms denote the **exact same language constructs and static/runtime types**:

- Declarations: `fn` <-> `def func`, `async fn` <-> `async def func`, `extern "C" fn` <-> `extern "C" def func`, `class` <-> `def class`, `struct` <-> `def structure`, `iter` <-> `def iter`.
- Primitive types: `int` / `i64` <-> `Number.int64`, `float` / `f64` <-> `Number.float64`, `bool` <-> `Const.bool`, `str` / `string` <-> `Character.string`.
- Container and tensor types: `list[T]` (parameterized homogeneous list), `list` <-> `Dataset.list` (unparameterized `list[any]`), `vec` / `vector` <-> `Dataset.vector`, `dict` <-> `Dataset.dict`, `tuple` <-> `Dataset.tuple`, `tensor` <-> `Dataset.tensor` / `Extended.Tensor`, and nullable `T?`.

---

## 1. Final Ruling on Boolean and Bitwise Operations

### 1.1 Boolean Operations

- `&&` (or `and`): logical AND (short-circuiting)
- `||` (or `or`): logical OR (short-circuiting)
- `!` (or `not`): logical NOT

Operands must be of type `bool` (`Const.bool`). Branch and loop conditions (`if`, `elif`, `else if`, `while`) likewise require `bool`.

### 1.2 Bitwise Operations

- `&`: bitwise AND
- `|`: bitwise OR
- `^^`: bitwise XOR
- `~`: bitwise NOT
- `<<`: left shift
- `>>`: right shift

Operands must be integer types (`int` / `Number.int*` / `Number.uint*`).

### 1.3 Automatic Mixing Is Forbidden

The following behaviors are forbidden:

- treating integers as `bool` (`Const.bool`) for `&&`, `||`, `!`, `if`, or `while`;
- relying on the implicit rule that “non-zero means true.”

If conversion is needed, it must be explicit (for example, `x != 0`).

---

## 2. `none` and Nullable Types

## 2.1 Bare `none`

The bare literal `none` has the fixed type `Const.none`.

## 2.2 `T?`

`T?` denotes a nullable type (`TyKind::Nullable(Box<TyKind>)` in HIR).
Its semantics are:

- it can store a value of type `T`;
- it can also store `none`;
- a value of type `T` widens implicitly to `T?`, whereas assigning `none` or `T?` into a non-nullable `T` binding is a compile-time error.

## 2.3 Category Null Constants

`Number.none`, `Character.none`, `Dataset.none`, `Extended.none`, and `Exception.none` are mainly used for:

- standard library interfaces
- FFI wrappers
- clearly distinguishing the source of null values inside the compiler and runtime

In ordinary user-level code, `T?` + `none` should be preferred.

---

## 3. Parameter Binding and Default Values

## 3.1 Positional Parameters and Named Parameters

Binding order at call time for any `fn` (`def func`) or method:

1. fill slots from left to right using positional arguments first;
2. then process named arguments;
3. then process variadic arguments;
4. if required parameters are still unbound, report a compile-time error.

## 3.2 Evaluation Timing of Default Values

Default values are evaluated once when the module containing the function definition is initialized.
Therefore, it is not recommended to use mutable containers as default values.

If this were changed in the future to “recompute on every call,” it would affect the ABI and function object initialization, so v1 freezes the rule as “evaluate once at definition time.”

---

## 4. The Fundamental Difference Between `class` and `struct` (`structure`)

## 4.1 `class` (`def class`)

- reference semantics backed by a single contiguous fixed-offset ARC heap allocation (`24`-byte header + inline field slots described by static `TalqorTypeMeta`, ADR 0011 and ADR 0013)
- low-cost handle copying: `let b = a`, `b = a`, argument passing, and function return copy the reference handle and retain/transfer ARC ownership, so field mutations through `b` are observable through `a`
- cycle-safe ARC ownership via `weak` nullable references (`weak parent: Node?`, which read back as `Node?` and yield `none` once the target's strong count drops to `0`) backed up by a lightweight trial-deletion cycle collector and explicit `gc_collect() -> int` hook for unreachable reference cycles (§16)
- suitable for behavior encapsulation, recursive graphs/trees, and shared mutable state

## 4.2 `struct` (`def structure`)

- true value semantics backed by a headerless fixed-offset slot layout stored inline in function stack slots, inline inside enclosing `class` / `struct` fields, and inline inside homogeneous `list[Struct]` buffers (ADR 0013)
- independent copy isolation: `let b = a`, `b = a`, and `[s; n]` copy all field slots into independent storage (retaining incoming and releasing overwritten inner ARC pointer fields per ADR 0011), so mutating `b.field` never mutates `a.field`
- boundary preservation: crossing type-erased or heap-escaping boundaries (`Any`, nullable `Struct?`, untyped `list` / `Dataset.list`, `tuple`, `dict`, heap-promoted closure captures, or `async` suspension spills) automatically boxes and unboxes independent value copies
- suitable for small numeric structures, data aggregation, scalar replacement (`SROA` / `Mem2Reg`), and FFI layout mapping

## 4.3 Shared Ergonomics, Distinct Runtime Semantics

In v1.8, both `class` and `struct` support concise bare fields (`x: float` or `x = 0.0`, which are mutable and equivalent to `let x: float` / `let x = 0.0`), immutable `const` fields, `fn` methods, mandatory explicit `self.<member>` access inside non-static methods, and `new`-free constructor calls (`Point(1.0, 2.0)` alongside `new Point(1.0, 2.0)`).

Despite sharing surface declaration ergonomics, `class` and `struct` must never be collapsed into the same underlying dynamic object model because doing so would cause:

- degraded performance in numeric scenarios
- unstable FFI layout
- increased ARC pressure
- MIR being unable to distinguish value/move operations from reference-handle operations

Therefore, v1 permanently distinguishes reference-type `class` from value-type `struct`.

## 4.4 Parameter Passing, Method `self` Receiver, and Return Semantics

1. **Non-`self` `struct` parameters (`fn step(v: Vec3)`)**: strictly **pass-by-value**. The callee receives an independent value copy of `v` (retaining any inner ARC pointer fields on entry and releasing them on exit per ADR 0011). Mutating `v.x` inside `step` never mutates the caller's argument variable, even if the caller passes the same variable to multiple parameters. By contrast, passing a `class` argument passes a reference handle to the shared heap instance.
2. **Method receiver `self` (`_init` and non-static methods)**: inside a `struct`'s `_init` constructor and non-static methods, `self` binds as a direct borrowed pointer to the receiver's storage (local stack slot, enclosing `class` / `struct` field offset, or addressable `list[Struct]` element slot), allowing `_init` to initialize fields in place and mutating methods (`self.x += dx`) to modify the receiver in place without heap allocation.
3. **Returning a `struct` (`fn add(a: Vec3, b: Vec3) -> Vec3`)**: writes the returned value directly into caller-allocated stack storage (`sret`), transferring ownership of any inner ARC pointer fields to the caller with zero heap allocation and zero dangling-stack-pointer risk.

## 4.5 Equality Semantics (`==` and `!=`)

1. **`class` and `class?` pointer reference identity**:
   - For nominal `class` types (`C` and nullable `C?`), `a == b` and `a != b` test **pointer reference identity**—`a == b` is `true` if and only if `a` and `b` address the exact same heap allocation (identical ARC object pointer) or are both `none`, and `a != b` is `!(a == b)`.
   - Comparing a `C` or `C?` value against bare `none` (`a == none`, `none == a`, `a != none`, `none != a`) is statically typed as `bool` (`Const.bool`) and performs a direct null-handle check without dereferencing instance fields.
   - Two distinct heap allocations of `C` (`let x = Node(1); let y = Node(1)`) compare unequal (`x == y` is `false`, `x != y` is `true`) even when all field values match, whereas an aliased reference (`let z = x`) compares equal (`x == z` is `true`).
   - **Subtype-compatible identity**: Two nominal `class` operands `A` and `B` (including nullable `A?` / `B?`) may be compared with `==` and `!=` if and only if one is a subtype of or equal to the other (`A <: B` or `B <: A` along the single-inheritance chain); at runtime this remains a single raw-pointer comparison with zero allocation or ARC overhead.
   - Comparing two statically unrelated nominal `class` types (`SubA == SubB` where neither inherits from the other), or comparing a `class` against a `struct` or primitive scalar, is a compile-time error with an exact source `Span`.
2. **`struct` and `struct?` structural value equality**:
   - By contrast, value-type `struct` instances carry no heap object identity. For nominal `struct` types (`S` and nullable `S?`, including comparisons of `S?` against `none`), `a == b` and `a != b` test **field-wise structural value equality** recursively across all declared fields in declaration order (`int`, `bool`, and unit `enum` value equality; IEEE-754 `float` equality where `-0.0 == +0.0` is `true` and `NaN == NaN` is `false`; `str` UTF-8 byte-content equality; nested `struct` structural equality; inner `class` field pointer-identity equality; and `T?` nullability plus payload equality). Two independently constructed `Vec2(1.0, 2.0) == Vec2(1.0, 2.0)` evaluate to `true`. Comparing two distinct nominal `struct` types is a compile-time error.

## 4.6 Prohibition of Infinite-Size Recursive Value Structs

A `struct` may embed another `struct` directly by value (flattening its slots contiguously in place) if and only if the direct value-containment graph across all `struct` declarations is acyclic. Any direct value self-recursion (`struct Node { next: Node }`) or mutual value recursion (`struct A { b: B }` and `struct B { a: A }`) without indirection has infinite static size and is rejected at compile time during HIR checking with an exact source `Span` diagnostic. Recursive data types must break infinite size via indirection (`Node?`, `list[Node]`, or reference-type `class`).

## 4.7 Nominal Single Inheritance, `override`, `super`, and Virtual Dispatch (ADR 0015)

1. **`class`-only single inheritance & prefix slot layout**:
   - A `class` may declare at most one base `class` (`class Sub : Base { ... }`). Value `struct` declarations cannot inherit from any type and cannot be subclassed; cyclic class hierarchies and unknown/non-class base types are rejected at compile time with an exact source `Span`.
   - Every `Sub` instance occupies a single contiguous heap block (`24 + 8 * (K + M)` bytes) whose header and first `K` field slots (`0..K`) are byte-for-byte identical to `Base`, followed by `Sub`'s own newly declared slots (`K..K+M`). Declaring a field in `Sub` with the same name as any inherited ancestor field is rejected at compile time.
2. **Zero-cost upcasts & `list[T]` invariance**:
   - Upcasts `Sub -> Base`, `Sub? -> Base?`, `Sub -> Base?`, and `Sub -> Object` are implicit zero-cost pointer identity conversions requiring no allocation or pointer adjustment.
   - Mutable `list[T]` is strictly **invariant**: assigning `list[Sub]` to `list[Base]` (or `list[Sub?]` to `list[Base?]`) is rejected at compile time to prevent heap-type pollution, while upcasting individual elements (e.g., `append(base_list, sub)` or `[sub1, sub2]` typed as `list[Base]`) is permitted.
   - `weak` subtype widening (`weak base: Base? = sub`) is permitted because `Sub -> Base?` upcasts cleanly before taking the weak reference.
3. **Explicit `override` and static signature invariance**:
   - Re-declaring an inherited instance method in a derived class requires the contextual `override` modifier (`override fn m(...)`); omitting `override` on an inherited method or placing `override` on a method with no matching ancestor method is a compile-time error.
   - `_init` constructors and `@static` methods are non-virtual and cannot be marked `override`.
   - Overriding methods must preserve exact parameter arity, invariant parameter `TyKind`s, invariant return `TyKind`, and `async`-ness, and may not tighten visibility (`private override` cannot override a non-private base method). `private` fields and methods remain strictly class-private to their declaring class.
4. **Static `super.m(...)` / `super._init(...)` and dynamic dispatch during `_init`**:
   - Inside an instance method or `_init` of a derived class `Sub : Base`, `super.m(args...)` and `super._init(args...)` statically resolve `m` / `_init` on the immediate superclass chain and perform a direct non-virtual call without vtable indirection. Standalone `super` values, `super.field` access, `super` outside a derived instance method/`_init`, and local variables or parameters named `super` inside a derived class are rejected at compile time.
   - On `Sub(...)` allocation, the instance's `vtable_ptr` points to `Sub`'s static `TalqorTypeMeta` vtable from the moment of allocation (so virtual calls made during `_init` dispatch to `Sub`'s overrides). Inherited and own field defaults run before constructor body statements without clobbering `Sub`'s defaults when `super._init(...)` executes.
   - Non-`super` instance method calls on a class receiver dispatch dynamically through the receiver's `TalqorTypeMeta` vtable (masking low GC/weak header flag bits with `& !7`), and may be devirtualized transparently to direct calls by closed-world CHA/RTA analysis when only one target implementation is reachable.

---

## 5. Unified Ruling on `_init`

The constructor name is uniformly `_init`.
All documents, examples, and compiler implementations must use `_init`.
`init` is not accepted as the formal constructor name. Both `ClassName(args)` and `new ClassName(args)` invoke `_init` with identical initialization semantics.

---

## 6. Whether Dynamic Addition of `class` or `struct` Fields Is Allowed

It is not allowed.
Reasons:

1. it conflicts with fixed object layout and compile-time field-offset resolution;
2. it conflicts with MIR optimization and SROA;
3. it conflicts with a stable ABI;
4. it conflicts with the goal of a lightweight runtime.

Reading or assigning an undeclared field on a statically typed `class` or `struct` is rejected at compile time during HIR lowering. If a dynamic property map is needed, use `dict` (`Dataset.dict`).

---

## 7. Frozen Rules for Closure Capture

Closures (`fn (...) { ... }`, `def func (...) { ... }`, and `(params) => expr`) capture by lexical scope by default.
The implementation ruling is:

1. if a value is read-only and can be statically proven not to escape, it may be captured directly by value;
2. if it may be shared or escape, it is promoted to a heap-allocated closure environment;
3. the closure environment is managed with ARC (ADR 0011);
4. the closure environment is invisible to the user;
5. v1 does not provide an explicit capture list.

How a closure captures variables is determined by the compiler, while observable lexical semantics remain stable.

### 7.1 Typed Function / Closure Signatures and Object-Field Storage (Milestone 4B)

1. **Type representation and backward compatibility**: `fn(T1, ..., Tn) -> R` (and void `fn(T1, ..., Tn)`) denote statically typed function/closure types (`TyKind::Func { params, ret }`) backed by a single 1-word `TAG_CLOSURE` ARC pointer slot in locals, parameters, returns, `list[...]` elements, `class` fields, and `struct` fields. Nullable function types are written `(fn(T1, ...) -> R)?` (`0` represents `none`), while unparenthesized trailing `?` binds to the return type (`fn(T1) -> R?`). Unparameterized `Extended.Function` (`TyKind::Closure`) remains supported for legacy code.
2. **Assignability and casts**:
   - Assigning or passing a `TyKind::Func` value to another `TyKind::Func` requires exact parameter-type and return-type match (preventing indirect ABI mismatch across `int` / `float` / `void` / pointer registers);
   - Assigning a closure literal (`ClosureCreate`) or `Extended.Function` variable with a statically known signature to `fn(T1, ...) -> R` succeeds iff its exact parameter and return types match; unannotated `Extended.Function` values with unknown signatures require an explicit `(fn(T1, ...) -> R)(f)` cast;
   - Any `TyKind::Func` widens implicitly to unparameterized `Extended.Function` and to its own nullable `(fn(...) -> R)?`, and compares for pointer identity with `==` / `!=` (including against `none`).
3. **Direct field invocation**: On a `class` or `struct` receiver `obj`, `obj.fn_field(args)` resolves instance methods first and, if no method matches, checks declared fields of type `fn(...) -> R` or `Extended.Function`, lowering directly to `ClosureCall` on the loaded field value (parenthesized `(obj.fn_field)(args)` is identically supported). Calling a nullable function field `(fn(...) -> R)?` directly without prior null narrowing into a local binding is a compile-time error.
4. **Cycle-collector soundness**: Because a function type signature does not bound what types a closure captures in its environment, `TyKind::Func` maps to the universal cycle-capable vertex `v_top` (`SCC_ID_UNIVERSAL = 0`) in `type_scc.rs`. Any `class` (or boxed `struct`) holding a strong `fn(...) -> R` field therefore sets `META_MAY_CYCLE` and emits SSCC write barriers when mutated after escape, guaranteeing reclamation of cross-closure strong cycles (such as `Scheduler -> TaskControlBlock -> Closure -> Scheduler`).
5. **`weak` restriction**: Consistent with §16.1, `weak` continues to apply only to nullable nominal `class` types (`C?`), not function/closure types.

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

## 9. Module Initialization and Module-Level `const` Semantics

### 9.1 Once-Only Module Initialization

Frozen rules for v1:

1. a module is initialized upon first import (or at program startup for the root module);
2. initialization occurs at most once, evaluating top-level declarations and initializers in top-to-bottom source order;
3. if circular imports exist, module states are divided into:
   - not started
   - initializing
   - completed
4. if an unfinished symbol of a module in the “initializing” state is accessed, a module-initialization error is reported at runtime.

### 9.2 Cross-Function and Cross-Module `const` Semantics (ADR 0013 §4.1)

1. **Cross-function visibility**: A top-level `const NAME [: TypeRef] = expr` binding is visible across every function (`fn` / `def func`), `class` / `struct` method, `iter` generator, closure, and subsequent top-level expression in the declaring module. Local parameters or local variables in an inner scope may lexically shadow a module-level `const` without mutating it.
2. **Cross-module export and import**: Top-level constants may be exported inline via `export const NAME [: TypeRef] = expr` or via a separate `export NAME` list (100% compatible with v1.0–v1.7). Importing modules may bind exported constants via `from mod import NAME` (including `strict` / `loose` and `*`) or read them via qualified `mod.NAME` after `import mod [as alias]`, preserving the constant's full static HIR type. Inline `export` is illegal on mutable variable declarations (`let`, `global`, `local`) and inside block scopes.
3. **Compile-time constant folding vs once-evaluated module initialization**:
   - **Compile-time constant folding**: When a `const` initializer is a pure compile-time constant expression composed of primitive literals (`int`, `float`, `bool`, `str`), unit `enum` discriminants, and pure unary/binary arithmetic, bitwise, boolean, or comparison operators over literals and previously folded `const` bindings (for example, `const PI = 3.141592653589793` and `const SOLAR_MASS = 4.0 * PI * PI`), the compiler folds the expression at compile time and inlines the folded constant directly at use sites across functions and importing modules.
   - **Once-evaluated module initialization**: When a top-level `const` initializer is not compile-time foldable (for example, `const ORIGIN = Vec3(0.0, 0.0, 0.0)` or a runtime function call), it is evaluated **at most once** during module initialization in source order and stored in an immutable module slot; reading the constant inside hot functions or loops loads the initialized value without re-running the initializer.
4. **Compile-time `const` mutability semantics**:
   - **Binding immutability**: Every `const` binding—whether block-local, module-top-level (`const` or `export const`), imported via `from mod import NAME`, or accessed as `mod.NAME`—enforces strict **binding immutability**. Direct assignment (`NAME = v`, `mod.NAME = v`) and compound assignment (`NAME += v`, `mod.NAME += v`, and all other `op=` forms) are compile-time errors rejected during HIR checking with an exact source `Span` diagnostic.
   - **Value `struct` deep place immutability**: Because `struct` (`def structure`) is a true inline value type (§4.2), `const` bindings of `struct` type are **deeply immutable as places**. Direct or compound field assignment on any place rooted at a `const` `struct` binding (`ORIGIN.x = v`, `ORIGIN.x += v`, `mod.ORIGIN.x = v`, or nested value-`struct` projections) and invoking mutating `struct` methods (non-static methods that assign to `self.<field>` or invoke another mutating method on `self`) on a `const` `struct` place (`ORIGIN.translate(dx, dy)`) are rejected at compile time with an exact source `Span` diagnostic. By contrast, copying a `const` `struct` into a mutable binding (`let p = ORIGIN`) materializes an independent mutable value copy whose fields and mutating methods may be mutated freely without affecting `ORIGIN`.
   - **Direct `const`-rooted container mutations vs reference semantics**: Direct in-place container mutations rooted directly on a `const` binding—across both module-level and block-local `const` bindings (as well as imported or module-qualified `const` bindings), such as index assignment (`LUT[i] = v`, `mod.LUT[i] = v`), compound index assignment (`LUT[i] += v`), and mutating container intrinsics (`append(LUT, v)`)—are rejected at compile time with an exact source `Span` diagnostic. Conversely, `const` does not alter reference semantics (§4.1, §12.2): mutable instance fields on reference-semantics `class` objects (excluding `const` class fields) and shared container handles accessed through mutable bindings, parameters, or `class` fields obey standard reference semantics.

---

## 10. FFI Boundary Rulings

## 10.1 `class`

`class` instances are not exposed directly as stable C ABI structs.
When crossing the `extern "C"` boundary (ADR 0001), one should pass:

- an opaque handle pointer
- or a converted plain `struct` / slice / primitive

## 10.2 `struct` (`structure`)

A `struct` may participate in FFI as a stable-layout object, provided that:

- field order is fixed
- field types are all ABI-representable
- it contains no hidden heap-object fields (or such fields are explicitly wrapped)

## 10.3 `str` (`Character.string`) / slice

Across native C ABI boundaries:

- `str` values in `extern "C" fn` declarations pass the opaque `TalqorString` heap pointer as specified in ADR 0001 and ADR 0011;
- explicit buffer/slice FFI wrappers should pass `ptr + len` (plus `cap` for writable buffers).

---

## 11. The Minimal Frozen Boundary of `async`

v1 freezes the core state-machine contract for `async fn` (`async def func`):

1. async functions are semantically lowered into state machines;
2. `await` is a suspension point;
3. local state (including ARC-owned pointer spill slots per ADR 0011) must be recoverable across suspension;
4. both completion results and error results must be recoverable;
5. task objects (`Extended.AsyncTask`) are heap objects managed by ARC.

High-level networking and I/O libraries layer on top of this boundary without altering the state-machine ABI.

---

## 12. Compound Assignment, List Fill (`[val; n]`), and Half-Open Range (`start..end`) Semantics

### 12.1 Compound Assignment Single-Lvalue Evaluation

Talqor v1.8 supports `+=`, `-=`, `*=`, `/=`, `%=`, `<<=`, and `>>=` on mutable variables, mutable object/struct fields, and mutable indexable containers:

1. **Variable target (`x op= rhs`)**: reads the current value of `x`, evaluates `rhs`, computes `old op rhs` using the exact typing rules of the underlying binary operator `op` (`+` supports numeric addition and `str` concatenation; `-`, `*`, `/`, `%` require numeric operands; `<<`, `>>` require integer operands), and stores the result into `x`. Reassigning a `const` variable or read-only `for` loop variable is a compile-time error.
2. **Member target (`recv.field op= rhs`)**: evaluates `recv` **exactly once**, reads `field` from that evaluated receiver, evaluates `rhs`, computes `old op rhs`, and writes the updated value back to `field` on the same receiver. Side-effecting receiver expressions (such as `next_bucket().count += 1` or `items[i].score += delta`) are guaranteed not to execute `recv` twice.
3. **Index target (`container[idx] op= rhs`)**: evaluates `container` **exactly once** and `idx` **exactly once** (left-to-right), reads the element at `idx`, evaluates `rhs`, computes `old op rhs`, and writes the result back to `container[idx]`.
4. **ARC safety**: When compound assignment updates an ARC-managed pointer slot (for example, `s += "_suffix"` on a `str` variable, field, or `list[str]` slot), the newly materialized pointer is retained/owned before the overwritten pointer is released (ADR 0011).

### 12.2 List Repeat / Fill (`[val; n]`) Ownership and Fill Semantics

The list repeat expression `[val; n]` constructs a mutable list of length `n` initialized with `val`:

1. **Evaluation order**: `val` is evaluated **once**, followed by `n`, which is evaluated **once** and must have static integer type `int` (`Number.int*`).
2. **Length rules**:
   - if `n == 0`, `[val; 0]` produces a newly allocated empty `list[T]` (where `T` is the static type of `val`), after still evaluating `val` once;
   - if `n > 0`, `[val; n]` allocates a `list[T]` of capacity and length `n` and initializes all `n` slots with the result of `val`;
   - if `n < 0` at runtime, the runtime raises/traps on an invalid negative list length.
3. **Value vs ARC pointer fill semantics (ADR 0011)**:
   - if `T` is a scalar or value type (`int`, `float`, `bool`, or value `struct`), each of the `n` slots receives an independent value copy;
   - if `T` is an ARC-managed reference/pointer type (`str`, `class` instance, nested `list`, `dict`, `tuple`, `vec`, `tensor`, closure, or task), `[val; n]` does **not** implicitly deep-clone the heap object. Instead, every slot `0..n` stores the evaluated handle and **retains its own ARC ownership reference** (so the container owns `n` references, and the temporary value from `val` is cleanly consumed or released). Consequently, mutating a mutable `class` or inner `list` through slot `0` is visible through slot `1`, while overwriting individual slots or dropping the outer list releases each slot independently without leaks or double frees.

### 12.3 Half-Open Integer Range (`start..end`) Semantics

The binary range operator `start..end` defines a half-open integer interval:

1. **Static typing**: Both `start` and `end` must be integer expressions (`int` / `Number.int*`), evaluated once from left to right (`start` then `end`). Non-integer bounds are rejected at compile time.
2. **Bounds and stride**: `start..end` yields consecutive `int` (`i64`) values $i$ satisfying $\text{start} \le i < \text{end}$ with fixed step `+1`. If `start >= end`, the range is empty and yields zero elements.
3. **Loop lowering**: In `for i in start..end { ... }` (and `for i in start..end run { ... }`), `i` has static type `int`, is read-only inside the loop body, and lowers directly to an allocation-free scalar loop (`ForRange`) whose `end` bound is evaluated once prior to entering the loop.

---

## 13. Type Inference Rules (Local, Field, and Simple Return)

### 13.1 Local and Module Variable Inference

When `: TypeRef` is omitted in `let`, `const`, `global`, or `local` declarations:

1. An initializer `= expr` is required, and the binding's static type is inferred directly from `expr`:
   - unsuffixed integer literals infer `int` (`Number.int64`);
   - unsuffixed floating-point literals infer `float` (`Number.float64`);
   - `true` / `false` infer `bool` (`Const.bool`);
   - string literals infer `str` (`Character.string`);
   - non-empty homogeneous list literals `[e1, e2, ...]` infer `list[T]` (unifying numeric `int` and `float` elements to `list[float]`, or `T` and `none` to `list[T?]`);
   - list fill `[val; n]` infers `list[T]` where `T` is `val`'s static type;
   - constructor calls `ClassName(...)`, `new ClassName(...)`, and `StructName { ... }` infer nominal type `ClassName` / `StructName`.
2. Empty list literals without an annotation (`let xs = []`) infer unparameterized `list` (`list[any]`); write `let xs: list[T] = []` to establish a statically typed element `T`.
3. Bare `none` without a target type (`let x = none`) is rejected at compile time because `Const.none` does not determine the inner type `T` of `T?`; write `let x: T? = none`.
4. Once inferred at declaration, a variable's static type cannot change on subsequent assignments.

### 13.2 Class and Struct Field Inference

Inside `class` and `struct` declarations:

1. A field may omit `: TypeRef` when a default initializer expression `= expr` is provided (`x = 0.0`, `let count = 0`, `const tag = "v1"`). The field's static type is inferred from `expr` during class/struct header registration before method bodies are type-checked.
2. Bare fields without `let` or `const` (`x: float` or `x = 0.0`) are mutable instance fields equivalent to `let`.
3. A field declaration that omits both `: TypeRef` and `= expr` is a compile-time error.

### 13.3 Simple Non-Recursive Return Type Inference

Function and method parameter lists always require explicit `: TypeRef` annotations. When `-> TypeRef` is omitted on a `fn` / `def func` declaration or method (other than `_init`, which is always `Void`):

1. **Void default**: If the function body (excluding nested anonymous functions/closures) contains no `return expr` statement, its return type is `Void`.
2. **Value return unification**: If the body contains one or more `return expr` statements and does not call itself recursively before its return type is resolved, HIR infers the return type by unifying the static types of all `return expr` operands (permitting `int` -> `float` numeric promotion and `T` + `none` -> `T?` nullable widening).
3. **Compile-time rejection**: Mixing `return expr` and bare `return` in the same function, returning incompatible types across branches, or recursively calling a function whose `-> TypeRef` is omitted is a compile-time error.

---

## 14. Static Typing, Typed HIR Propagation, and Fail-Fast Diagnostics

### 14.1 Structured Static Types in HIR

Per ADR 0012 (Milestone 1B), HIR represents types structurally (`hir::TyKind`) rather than erasing user types to `Object` or list elements to untyped `List`:

- **Nominal classes and structs (`TyKind::Class(Name)`)**: Every variable, parameter, field, return value, and expression of a user-defined `class` or `struct` retains its exact nominal type name in HIR while lowering to the appropriate reference (`TAG_OBJECT`) or value representation in MIR.
- **Unit enumerations (`enum`)**: Phase 1 unit `enum` variants resolve statically to `int` (`i64`) discriminant values via `EnumName.Variant`; accessing an unknown variant on `EnumName` is a compile-time error.
- **Parameterized homogeneous lists (`TyKind::List(Box<TyKind>)`)**: `list[T]` statically checks element types across literals, `[val; n]`, `append(xs, v)`, index reads `xs[i]` (producing static type `T`), index assignments `xs[i] = v`, slices `xs[a:b]` (producing `list[T]`), and `for x in xs` loops (binding `x: T`).
- **Legacy dynamic lists (`TyKind::List(Box::new(TyKind::Any))`)**: Unparameterized `list` and `Dataset.list` use `TyKind::Any` as their element type so existing v1.0–v1.7 heterogeneous list code remains 100% compatible. Indexing a `list[any]` yields `TyKind::Any` rather than fabricating a nominal class; accessing class members on a `list[any]` element requires an explicit cast `(MyClass)(xs[i])` or typed `list[MyClass]` annotation.
- **Explicit nullability (`TyKind::Nullable(Box<TyKind>)`)**: `T?` is preserved in HIR so nullability violations (`let s: str = none`, passing `int?` to a non-nullable `int` parameter) are caught statically.

### 14.2 Lexical Scope Isolation and Compositional Type Propagation

1. **Pure lexical scoping (no global side-tables)**: Variable and closure type environments are owned per-lowering-session and follow nested block/function scopes strictly. Shadowing an identifier in an inner block or another function with a different class or primitive type never collides with outer or sibling bindings.
2. **Mandatory `self.` for instance members**: Unqualified identifiers resolve strictly through local scopes, outer lexical closure scopes, module top-level declarations, and imports. Instance fields and instance methods of the enclosing `class` or `struct` are never implicitly in scope; omitting `self.` (writing `x` instead of `self.x`) fails name lookup at compile time unless a lexical/module binding `x` exists.
3. **Compositional expression propagation**: Because every lowered `HirExpr` computes a full `TyKind`, nominal and element types propagate across arbitrary expression chains:
   - chained field access: `a.b.c` resolves `a`'s class `A`, field `b`'s class `B`, and field `c`'s offset and type on `B`;
   - chained method calls: `a.f().g()` resolves `A::f`'s return type `B` and dispatches `B::g` statically;
   - indexed element members: `xs[i].x` and `xs[i].norm2()` on `xs: list[Point]` project `xs[i]` to `TyKind::Class("Point")` and statically resolve `.x` and `.norm2()`.
4. **Explicit casts (`(TypeRef)(expr)`)**: HIR lowers `(T)(expr)` explicitly for numeric conversions (`int` <-> `float`), string formatting (`(str)(x)`), nullable widening (`(T?)(x)`), dynamic element narrowing from `Any`, and identity casts, while rejecting nonsensical conversions (such as unrelated classes or `list` <-> `vec`).

### 14.3 Fail-Fast Diagnostics with Exact Source Spans

1. **Zero silent fallbacks**: Static errors—undeclared names, missing `self.`, unknown fields or methods, `@private` access violations, incompatible binary/compound operands, type mismatches in assignments/arguments/returns, non-boolean conditions, arity mismatches in user or stdlib intrinsic calls, and invalid casts—must emit a compile-time error diagnostic rather than silently defaulting to `Void` or `int`.
2. **Exact source `Span`**: Every HIR and parser diagnostic must carry the exact half-open byte `Span` (`[start, end)`) of the offending AST token or expression (never a dummy `0..0` span) so diagnostics point directly to the user's source line and column.
3. **Fail-fast stage boundary**: If any error diagnostic is recorded during lexing, parsing, or HIR type-checking, compilation terminates cleanly before MIR lowering and code generation.

---

## 15. UTF-8 `str` Primitives and Indexing / Slicing Boundary Rules

### 15.1 Contiguous UTF-8 Representation

`str` (`string` / `Character.string`) is an immutable, ARC-managed contiguous UTF-8 byte sequence (`TalqorString`). Every valid `str` value is guaranteed to contain well-formed UTF-8 bytes at all times:

- `len(s)` returns the UTF-8 byte length of `s` as `int` (`i64`) in $O(1)$ time;
- `a == b` and `a != b` compare exact UTF-8 byte equality, and `a + b` (or `s += suffix`) concatenates valid UTF-8 byte buffers into a valid UTF-8 `str`.

### 15.2 $O(1)$ Byte Inspection and Explicit Byte-Range Slicing

For zero-allocation lexical scanning, parsing, and protocol handling, Talqor v1.8 (ADR 0013 §4.3) provides both free built-in functions and `str` methods:

1. **`str_byte_len(s: str) -> int` / `s.byte_len() -> int`**:
   - Returns the UTF-8 byte length of `s` in $O(1)$ time with zero allocation (identical to `len(s)` on statically typed `str`).
2. **`str_byte_at(s: str, idx: int) -> int` / `s.byte_at(idx: int) -> int`**:
   - Reads the raw unsigned byte (`0..=255`, returned as `int`) at zero-based byte offset `idx` in $O(1)$ time with **zero heap allocation**.
   - `idx` does not need to lie on a UTF-8 code-point boundary (continuation bytes `0x80..=0xBF` may be inspected directly).
   - Negative offsets are normalized as `byte_len + idx`; if the resulting offset lies outside `[0, byte_len)`, a runtime bounds error/trap is raised.
3. **`str_slice(s: str, start: int, end: int) -> str` / `s.byte_slice(start: int, end: int) -> str`**:
   - Extracts the half-open UTF-8 byte range `[start, end)` as a `str`.
   - Enforces `0 <= start <= end <= byte_len` (after negative-offset normalization if applicable) **and** requires both `start` and `end` to fall on valid UTF-8 code-point boundaries (`0`, `byte_len`, or a byte offset whose byte is not a UTF-8 continuation byte `0b10xxxxxx`).
   - Out-of-range bounds (`start < 0`, `end > byte_len`, `start > end`) or offsets that split a multi-byte UTF-8 code point fail fast with a deterministic runtime error rather than constructing ill-formed UTF-8.

### 15.3 Subscript Indexing `s[i]` and Slicing `s[a:b]` UTF-8 Boundary Rules

1. **Single-index `s[i]` (`str`)**:
   - `i` (`int`) is a UTF-8 byte offset into `s` (if `i < 0`, normalized to `byte_len + i`).
   - If the normalized offset `idx` is out of bounds (`idx < 0` or `idx >= byte_len`) or points to a UTF-8 continuation byte (`(byte & 0xC0) == 0x80`, i.e. the interior of a multi-byte UTF-8 scalar value), execution fails at runtime with an index/UTF-8-boundary error.
   - When `idx` lies on a valid UTF-8 code-point boundary, `s[i]` returns a `str` containing the complete UTF-8 code point starting at `idx` (`1` to `4` bytes).
2. **Range slice `s[start:end]` (`str`)**:
   - `s[start:end]` (including omitted bounds `s[:end]`, `s[start:]`, `s[:]`) slices `s` by UTF-8 byte offsets (normalizing negative bounds relative to `byte_len` and clamping standard slice bounds to `[0, byte_len]`).
   - Both effective slice endpoints must lie on valid UTF-8 code-point boundaries; slicing across the middle of a multi-byte UTF-8 code point fails at runtime with a UTF-8 boundary error.

---

## 16. Dual-Insurance ARC Cycle Safety: `weak` Reference Modifier, Cycle Collector, and `gc_collect()`

Per ADR 0013 §5 (Milestone 2D), Talqor pairs deterministic zero-pause `weak` references with an automatic synchronous trial-deletion cycle collector so cyclic object graphs (`parent <-> child` trees, control-flow graphs, constraint networks) neither leak memory nor sacrifice deterministic ARC destruction.

### 16.1 `weak` Static Typing and Placement Rules

1. **Nullable reference-`class` types only (`C?`)**:
   - A `weak` field or `weak` binding must have static type `C?` (`TyKind::Nullable(Box::new(TyKind::Class(C)))`) where `C` is a user-defined reference `class` (`class` / `def class`, **not** a value `struct`).
   - When `: TypeRef` is omitted (`let weak p = curr` or `weak parent = root`), if the initializer has non-nullable `class` type `C` or nullable `class` type `C?`, the `weak` binding/field infers nullable `C?`; bare `none` without `: C?` (`let weak p = none`) cannot determine `C` and is a compile-time error.
2. **Permitted declaration positions**:
   - **`class` fields**: `[private] weak name[: C?][ = expr]`, `[private] let weak name[: C?][ = expr]`, and `[private] const weak name[: C?][ = expr]` (where `@private` and `private` both enforce class-private visibility, and `const weak` prevents reassigning the field after `_init`).
   - **Local bindings**: `let weak name[: C?] = expr`, `const weak name[: C?] = expr`, and bare `weak name[: C?] = expr` (equivalent to `let weak`).
3. **Compile-time rejections (with exact source `Span` diagnostics)**:
   - Applying `weak` to a **non-nullable `class` type `C`** (`weak parent: TreeNode`) is a compile-time error because the target may be deallocated while the weak reference is still in scope, so reading a weak reference can always yield `none`.
   - Applying `weak` to a **value `struct` or nullable `struct?`** (`weak v: Vec3`, `weak v: Vec3?`) or declaring **any `weak` field inside a `struct`** (`struct S { weak node: Node? = none }`) is rejected at compile time.
   - Applying `weak` to **primitives, enums, and scalar nullables** (`int`, `int?`, `float`, `float?`, `bool`, `bool?`, unit or payload `enum`, `enum?`, `Character.char`), **strings and containers** (`str`, `str?`, `list[T]`, `list[T]?`, `list`, `vec`, `dict`, `tuple`, `tensor`, and their nullable forms), **closures / iterators / tasks** (`Extended.Function`, `Extended.Iterator`, `Extended.AsyncTask`), or **dynamic `Extended.Any`** (`Any`) is rejected at compile time.
   - Applying `weak` to **module-level `const` / `export const`**, inline `export` declarations (`export weak`, `export let weak`, `export const weak`), or `global` / `local` declarations (`global weak`, `local weak`) is rejected at compile time.

### 16.2 Runtime Weak Control Block and Upgrade-on-Load Semantics

1. **Non-owning lifetime**: Storing an object handle into a `weak` field or `weak` local binding does **not** increment the target's strong `ref_count` and does **not** prevent deallocation. When the last strong reference to the target drops (`ref_count` reaches `0`), the runtime immediately zeroes the weak control entry's target pointer, releases the target's outgoing strong fields, and frees the target instance.
2. **Zero overhead on non-weak objects**: A `class` instance that never has a `weak` reference taken allocates only its contiguous `24 + 8 * num_slots` block; the compact `WeakControlBlock` is associated lazily upon the first non-null weak store and freed once all weak handles referencing it drop (`weak_count == 0`).
3. **Upgrade-on-load (`C?`)**: Every read of a `weak` field (`node.parent`) or `weak` local (`prev`) upgrades the weak handle on load:
   - if the target object is still alive (strong `ref_count > 0`), the load increments the target's strong `ref_count` and produces an **owned strong `C?` reference** (which participates normally in control-flow null narrowing `if p != none { ... }` and keeps the target alive for the lifetime of that upgraded strong value);
   - if the target has already been destroyed—or if the weak slot holds `none`—the load deterministically evaluates to `none` with zero dangling-pointer or use-after-free hazard;
   - flow-sensitive non-null narrowing does **not** narrow a `weak` binding directly (since subsequent reads re-load the weak reference and may observe `none`); upgrading into a strong local binding (`let p = w; if p != none { ... }`) narrows `p` and pins the target alive across the branch.

### 16.3 Trial-Deletion Cycle Collector and Built-In `gc_collect() -> int`

1. **Automatic safety net for strong cycles**: When code omits `weak` on a cyclic reference graph, a lightweight synchronous **trial-deletion cycle collector** (without conservative stack scanning) reclaims unreachable strong cycles:
   - **Zero tracking for acyclic values**: Only cycle-capable heap objects participate—`class` instances whose `TalqorTypeMeta.flags` sets `META_MAY_CYCLE` (classes with at least one strong `class`, `Any`, `Closure`, or mutable pointer-container slot), mutable pointer-capable containers (`list[Class]`, `list[any]`, nested pointer lists, `dict`, pointer-bearing `tuple`), and heap `Closure` environments. Purely scalar `class` instances, `list[int]`, `list[float]`, `list[bool]`, `str`, `vec`, `tensor`, and stack `struct` values never enter the collector.
   - **Decrement-triggered buffering & three-phase collection**: Cycle-capable objects whose strong `ref_count` is decremented to a value still `> 0` are buffered as candidate roots. During collection (**Mark Gray** -> **Scan & Rescue Black** -> **Collect White**), the collector traverses strong outgoing slots (skipping `SLOT_TAG_WEAK` and scalar slots), restores trial counts for subgraphs still reachable from external strong owners (stack locals, registers, module globals, active tasks), invalidates any `WeakControlBlock` targeting unreachable white nodes, clears intra-cycle strong links, and frees all white cyclic objects.
2. **Built-in `gc_collect() -> int`**:
   - Signature: `gc_collect() -> int` (zero arguments; calling `gc_collect` with arguments is a compile-time arity error).
   - Semantics: Synchronously executes a full trial-deletion cycle-collection pass over buffered cycle candidates and returns as `int` (`i64`) the exact count of cyclic heap objects reclaimed during that invocation (`0` if no unreachable cycles were present).

### 16.4 Closed Tagged-Union `enum` and Exhaustive `match` (Milestone 4A)

1. **Unit `enum` backward compatibility**:
   - An `enum` whose variants all carry zero payload fields remains a zero-overhead `int` (`i64`) scalar representation (`list[UnitEnum]` stays unboxed 8-byte `TAG_INT`).
   - Exhaustive `match` on a unit `enum` validates that all variant arms belong to the same unit `enum`, rejects duplicate variants and unreachable arms after `_`, and requires either all variants or a wildcard `_` arm.
2. **Closed tagged-union payload `enum`**:
   - An `enum` with at least one payload variant `Variant(T1, ..., Tk)` defines a closed nominal immutable tagged union (`TyKind::Enum(Name)`), allocated as an immutable ARC-managed heap object carrying its integer discriminant and statically typed variant payloads (`Enum?` is a single-slot nullable pointer supporting `== none` / `!= none` and flow-sensitive non-null narrowing `if e != none { match e { ... } }`; `list[Enum]` uses a tagless `TAG_OBJECT` typed list).
   - **Immutability and `weak` prohibition**: Payload enum instances are immutable after construction; applying `weak` to `Enum` or `Enum?` is rejected at compile time.
   - **ARC & SSCC ownership**: Variant payloads are evaluated before allocation and retained/released deterministically via the enum's static `TalqorTypeMeta`. Closed recursive enums (such as `enum JsonValue { Array(list[JsonValue]), Object(JsonObject) }`) emit exact strong-reference edges in the closed-world type-SCC graph rather than falling back to the universal open SCC.
   - **Value-`struct` payload isolation**: Constructing a payload variant with a value `struct` (`RbKey.Voxel(v)`) copies the `struct` by value into the variant payload; destructuring it in `match` (`RbKey.Voxel(u) => ...`) unboxes an independent value copy into `u`, preserving strict value-type isolation with zero aliasing.
3. **Exhaustive `match` rules**:
   - Scrutinees of payload `enum` type must match only variants of that enum (or `_`); variant binding arity must match the variant declaration; `_` in a binding position discards that payload without introducing a local variable; non-`_` bindings within a single pattern must be unique.
   - Duplicate variant patterns, duplicate literal patterns, unreachable arms after `_`, and non-exhaustive arm sets are rejected at compile time with exact source `Span` diagnostics.
   - Expression-form `match` (`let r = match x { ... }`) requires all non-diverging arms to unify to a single result type (supporting `T` + `none` -> `T?` and numeric widening where applicable).
   - Cross-module `export` / `import` preserves full payload enum metadata (variant discriminants, payload types, and transitively referenced payload classes/structs/enums).

---

## 17. Things That May Be Added Later, But Must Not Retroactively Alter v1

If the following capabilities are added in future milestones (such as Talqor 2.0 Phases 4–5), they must layer cleanly on top of frozen v1.0–v1.8 semantics:

- user-defined generic functions, classes, and structs (extending built-in `list[T]`)
- trait / interface polymorphism
- macro system
- top-level `await`
- more complex async work-stealing schedulers
- deeper Python object interconversion
- automatic C++ binding generation
- GPU / MLIR compilation backends

---

## 18. Final Summary of Rulings

The key frozen semantic invariants of Talqor v1 (through v1.8) are:

1. Boolean type is `bool` (`Const.bool`); Boolean operations are `&& || !` (`and or not`) with no implicit integer truthiness
2. Bitwise operations are `& | ^^ ~ << >>` on integer types only
3. `class` (`def class`) = fixed-offset ARC reference type supporting nominal single inheritance (`class Sub : Base`), contiguous prefix field layout, explicit invariant `override` virtual methods, direct `super.m(...)`/`super._init(...)` calls, zero-cost upcasts (`Sub -> Base`, `Sub? -> Base?`), strictly invariant `list[T]`, subtype-compatible pointer-identity `==`/`!=`, and cycle safety via `weak` nullable references + runtime cycle reclamation; `struct` (`def structure`) = headerless stack-inline true value type (no inheritance, independent slot-copying assignment, pass-by-value non-`self` parameters, in-place borrowed `self` receiver, caller-slot `sret` return, field-wise structural `==`/`!=`, and compile-time rejection of unindirected recursive value structs)
4. `_init` is the sole formal constructor name, invoked by both `Type(args)` and `new Type(args)`
5. Explicit `{ ... }` blocks and explicit `self.<member>` access for instance fields/methods are mandatory
6. `T?` is the statically enforced nullable type notation; bare `none` is `Const.none`
7. Compound assignments (`+=`, `-=`, `*=`, `/=`, `%=`, `<<=`, `>>=`) evaluate lvalue receivers and indices at most once
8. `[val; n]` evaluates `val` and `n` once, copying independent values per slot for scalars and value `struct`s and retaining an owned ARC reference per slot for pointer elements; homogeneous `list[T]` uses an unboxed contiguous buffer distinct from dynamic `list` (`list[any]`)
9. `start..end` is a half-open integer range `[start, end)` with step `+1`
10. Top-level `const` and `export const` bindings are visible across functions and importing modules, compile-time folded when pure or evaluated at most once during module initialization, and enforce compile-time binding immutability, deep value-`struct` place immutability, and compile-time rejection of direct `const`-rooted container mutations; local variables, fields with defaults, and simple non-recursive functions infer types deterministically; HIR propagates `list[T]`, `Class(Name)`, and `T?` compositionally and fails fast with exact source `Span` diagnostics
11. `str` (`Character.string`) guarantees well-formed UTF-8, exposes $O(1)$ zero-allocation byte primitives (`str_byte_len` / `byte_len`, `str_byte_at` / `byte_at`) plus boundary-checked `str_slice` / `byte_slice`, and enforces UTF-8 code-point boundaries on `s[i]` and `s[a:b]`
12. `weak` is restricted statically to nullable reference-`class` types (`C?`) on `class` fields and local bindings (rejected on non-nullable `C`, `struct`/`struct?`, `struct` fields, `enum`/`enum?`, scalars, containers, closures, `Any`, and module `const`), does not prevent deterministic strong-count deallocation, and upgrades on load to an owned strong `C?` (or `none` once destroyed); unreachable strong cycles are reclaimed by the trial-deletion cycle collector and explicitly queryable via `gc_collect() -> int`
13. Unit `enum`s remain zero-overhead `i64` scalars (`list[UnitEnum]` unboxed), while payload `enum`s are immutable closed tagged unions with ARC-managed payloads, value-copied `struct` payload isolation, nullable narrowing (`Enum?`), and compile-time exhaustive `match` (statement and expression forms)
14. Closures have stable lexical capture semantics with compiler-managed ARC environments
15. Exceptions (`raise` / `giveup`) may not cross the `extern "C"` ABI boundary directly
16. `async fn` (`async def func`) state-machine semantics belong to the core v1 ABI
