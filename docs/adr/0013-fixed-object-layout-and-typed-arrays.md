# ADR 0013: Fixed-Offset Object Layout, True-Value Structs, and Unboxed Typed Arrays

- Status: Accepted
- Classification: v1.8-core
- Date: 2026-12-14

## Context

Phase 1 of Talqor v1.8 (ADR 0012) delivered progressive short syntax and a thread-safe Typed HIR (`TyKind::Class(String)`, `TyKind::List(Box<TyKind>)`, `TyKind::Nullable(Box<TyKind>)`), reducing core LLM token count across the 9 Are We Fast Yet? (AWFY) microbenchmarks to `0.732x` of C++ (`o200k_base`) while keeping `100%` backward compatibility with v1.0–v1.7 code. However, benchmark profiling at the Phase 1 Exit Gate exposed a stark divide in native execution speed:

- On pure scalar register loops (`Mandelbrot`), Talqor LLVM `-O2` + ThinLTO already achieved **`1.03x` of Clang `-O2`** (`30.4x` faster than CPython), proving that the native code generation backends themselves are competitive with C++.
- Across the remaining 8 object- and array-intensive microbenchmarks, Talqor still suffered a **`10x–106x` performance gap** versus Clang `-O2` (`Storage 3.40x`, `NBody 15.75x`, `Sieve 17.10x`, `Permute 19.34x`, `Bounce 19.88x`, `List 27.94x`, `Queens 31.65x`, `Towers 106.44x`; 9-benchmark geometric mean `14.80x` Clang `-O2`), despite HIR knowing every static class, struct, and list element type at compile time.

Root-cause analysis traced over `80%` of that gap—plus two semantic correctness hazards—directly to the v1.0–v1.7 runtime data representations inherited beneath Typed HIR:

1. **Dynamic multi-allocation `TalqorObject` and C-ABI field calls.** In v1.0–v1.7, every `class` or `struct` instance allocated a `Box<TalqorObject>` containing `ref_count: i64`, `class_id: i64`, `is_structure: bool`, `fields: Vec<i64>`, and `field_tags: Vec<i64>`—**three separate heap allocations** and two pointer indirections per object. Reading or writing even a statically typed `float` or `int` field (`body.x`, `pile.next`) emitted opaque C-ABI runtime calls (`talqor_obj_get`, `talqor_obj_get_f64`, `talqor_obj_set`, `talqor_obj_set_f64`, `talqor_obj_set_tag`) that executed null checks, negative-index checks, `Vec` bounds checks, `f64::to_bits`/`from_bits` bit-casting, tag-vector updates, and unconditional `talqor_arc_retain`/`talqor_arc_release` dispatch. Because every field access crossed an external C call, neither Cranelift nor LLVM could keep object fields in registers, hoist invariant loads (LICM), eliminate redundant loads (GVN), or inline small getters/setters.
2. **Heap-aliased `struct` breaking value semantics.** Although `docs/spec/semantics.md` (§4) designated `struct` (`def structure`) as a value type distinct from reference-type `class`, `talqor_struct_new` still allocated a heap `Box<TalqorObject>` with `is_structure: true`. Variable assignments (`let b = a`), function arguments, and `[s; n]` list fills copied the heap pointer rather than the fields, causing silent reference aliasing on mutation and preventing stack allocation or LLVM `SROA` / `Mem2Reg` scalar promotion on numerical aggregates (`Body` in `NBody`, `Vector2D` / `Vector3D` in `CD`).
3. **Dual-vector boxed `TalqorList` and C-ABI element calls.** `TalqorList` stored parallel `tags: Vec<i64>` and `data: Vec<i64>` heap buffers (`16` payload bytes per element plus header overhead) even for statically homogeneous `list[int]`, `list[float]`, `list[bool]`, and `list[Class]`. Every subscript access crossed `talqor_list_get_data*` / `talqor_list_set*`, and `[val; n]` executed an $O(n)$ loop of per-element C `talqor_list_push*` calls.
4. **Macrobenchmark primitives and cyclic ARC leaks.** Unlocking the 5 AWFY macrobenchmarks (`Json`, `Havlak`, `CD`, `Richards`, `DeltaBlue`) and real-world LLM-generated graph/tree programs requires cross-function module `const` bindings, $O(1)$ reference-identity `==`/`!=` on `class` instances, $O(1)$ byte-level `str` indexing/slicing without per-character heap allocation, and a deterministic solution to cyclic object graphs—closing the cyclic-leak limitation explicitly deferred by ADR 0011.

Phase 2 replaces the dynamic `Vec`-backed object and list representations with deterministic compile-time memory layouts while preserving `100%` backward compatibility with legacy dynamically typed `Dataset.list` (`list[any]`) and erased `Extended.Class` (`TyKind::Object`) paths.

## Decision

### 1. Fixed-Offset `#[repr(C)]` `class` Layout and Static `TalqorTypeMeta` (Milestone 2A)

#### 1.1 Contiguous Single-Allocation Instance Layout

Every `class` (`def class`) instance is allocated as a **single contiguous 8-byte-aligned heap block** of `24 + 8 * num_slots` bytes with a fixed 3-word (`24`-byte) `#[repr(C)]` object header followed immediately by inline 8-byte payload slots:

```text
Byte Offset   Field         Type / Role
+0            ref_count     i64   (strong ARC count; initialized to 1; header flags/weak state coordinated via runtime)
+8            type_id       i64   (deterministic nominal class identifier)
+16           vtable_ptr    i64   (non-null pointer to module-emitted read-only TalqorTypeMeta)
+24           slot_0        u64   (first 8-byte field payload word)
+32           slot_1        u64   (second 8-byte field payload word)
...           ...           ...
+24 + 8*k     slot_k        u64   (k-th 8-byte field payload word, 0 <= k < num_slots)
```

Collapsing `Box<TalqorObject>` + `fields: Vec<i64>` + `field_tags: Vec<i64>` into one flat allocation eliminates two heap allocations and two pointer indirections per object construction and destruction.

#### 1.2 Module-Emitted Read-Only `TalqorTypeMeta` Descriptor

`vtable_ptr` at offset `+16` points directly to a compiler-emitted, module-static, read-only `#[repr(C)] TalqorTypeMeta` global constant rather than indexing into a mutable runtime registry:

```text
#[repr(C)] TalqorTypeMeta (read-only static global per nominal type):
  +0                      type_id: i64
  +8                      num_slots: i64
  +16                     flags: i64            (META_IS_STRUCTURE, META_HAS_DYNAMIC_TAGS, META_NO_ARC_SLOTS, META_MAY_CYCLE)
  +24                     vtable_len: i64       (0 in Phase 2; method dispatch slot count in Phase 4)
  +32                     slot_tags: [i64; num_slots]
  +32 + 8 * num_slots     vtable_fn_ptrs: [usize; vtable_len]
```

`TalqorTypeMeta.flags` matches the runtime bitmask constants in `runtime.rs`: `META_IS_STRUCTURE` (`1 << 0`, value `struct` vs reference `class`), `META_HAS_DYNAMIC_TAGS` (`1 << 1`, legacy dynamic tag vector vs static `slot_tags`), `META_NO_ARC_SLOTS` (`1 << 2`, fast-path ARC destructor skip when all slots are non-ARC scalars), and `META_MAY_CYCLE` (`1 << 3`, cycle-collector eligibility in §5.2).

Emitting `TalqorTypeMeta` as an immutable per-module symbol achieves three architectural properties simultaneously:

1. **Forward-compatible Phase 4 vtable ABI**: `vtable_ptr` already occupies `+16` and trails `vtable_fn_ptrs` directly inside `TalqorTypeMeta`, so Phase 4 single inheritance and virtual method dispatch (`DeltaBlue`) require zero object-header changes.
2. **Lock-free parallel JIT safety**: Independent Cranelift JIT instances and concurrent Rust test threads never contend on or collide in a global `ClassId -> Layout` table because every object carries a self-describing pointer to its own `TalqorTypeMeta`.
3. **ThinLTO constant folding**: In AOT builds (`--features llvm`), LLVM ThinLTO sees the constant `TalqorTypeMeta` definition across user bitcode and `talqor_rt_thinlto`, enabling constant folding and loop unrolling of `num_slots` and `slot_tags` inside ARC release paths.

#### 1.3 Deterministic Slot Assignment Rules

During HIR/MIR layout computation, each declared field of a `class` (or `struct`) is assigned a deterministic starting slot index `slot_idx` in declaration order:

| Field Static Type (`TyKind`) | Slots (`8`-byte words) | Representation in `slot_k` (and `slot_{k+1}`) | `slot_tags` Entry in `TalqorTypeMeta` |
|---|---:|---|---|
| Scalar primitives: `int` (`i8..u64`), `float` (`f32`/`f64`), `bool`, unit `enum` | `1` (`8` B) | Native unboxed `i64` or IEEE-754 `f64` bits (`bool` as `0`/`1`) | `TAG_INT` / `TAG_FLOAT` / `TAG_BOOL` (no ARC) |
| Owned ARC pointers: `str`, `class`, `list[T]`, `list`, `vec`, `dict`, `tuple`, `tensor`, `Closure`, `Iterator`, `Task`, `PyObject` | `1` (`8` B) | Raw heap pointer as `i64` (`0` while uninitialized before `_init` stores) | Corresponding pointer `TAG_*` (`TAG_STRING`, `TAG_OBJECT`, `TAG_LIST`, ...) |
| Pointer nullables: `T?` where `T` is any ARC pointer type above | `1` (`8` B) | Null pointer `0` for `none`; non-null heap pointer for active `T` | Corresponding pointer `TAG_*` (ARC retain/release treats `0` as no-op) |
| Weak class reference: `weak C?` | `1` (`8` B) | Weak control-entry pointer (`0` for `none`) | `SLOT_TAG_WEAK` (releases weak count on drop; skipped by strong cycle traversal) |
| Embedded non-nullable value `struct S` (`M` slots) | `M` (`8*M` B) | All `M` slots of `S` flattened contiguously in place | Flattened `M` `slot_tags` entries of `S` |
| Scalar nullables (`int?`, `float?`, `bool?`, unit `enum?`) and dynamic `Any` | `2` (`16` B) | `slot_k`: raw `i64`/`f64`/ptr payload; `slot_{k+1}`: runtime `TAG_*` (`TAG_NONE` when `none`) | `[SLOT_TAG_DYNAMIC_PAYLOAD, SLOT_TAG_DYNAMIC_TAG]` (destructor inspects `slot_{k+1}`) |

Using `2` slots (`payload`, `tag`) for scalar nullables (`int?`, `float?`, `bool?`) and `Any` preserves **every** 64-bit integer value (`i64::MIN..=i64::MAX`, `u64::MAX`) and **every** IEEE-754 `f64` bit pattern (including `-0.0` and all quiet/signaling `NaN` payloads) without sentinel stealing or NaN-boxing hazards. Because embedded value `struct` fields inline their `M` slots contiguously, chained access such as `a.b.c` where `b` is a `struct` folds at compile time to a single constant byte offset from `a`.

#### 1.4 Field Access Codegen and Legacy `TyKind::Object` Compatibility

For any statically typed `class` expression `TyKind::Class(C)`:

- **Receiver null guard**: Dereferencing `obj.field` verifies `obj_ptr != 0` (branching to a cold deterministic null-dereference trap/error block if `0`, eliminated once proven non-null in a basic block or after `self` binding).
- **Scalar field load / store**: Emits a single native `i64` or `f64` memory `load` / `store` at `obj_ptr + 24 + 8 * slot_idx` (LLVM `getelementptr` + `load`/`store`; Cranelift offset `load`/`store`) with **zero C runtime calls** and **zero ARC traffic**.
- **Pointer field load**: Loads the `i64` pointer at `obj_ptr + 24 + 8 * slot_idx` and retains it (`talqor_arc_retain` or inline non-null `ref_count` increment) so the resulting SSA temporary satisfies ADR 0011's owned-value contract.
- **Pointer field store**: Enforces **retain-before-release** ordering—retains the incoming pointer first (elided when moving a fresh unaliased temporary per ADR 0011), loads the previous pointer from `obj_ptr + 24 + 8 * slot_idx`, stores the new pointer, and releases the previous pointer. Self-assignments (`node.next = node.next`) are therefore unconditionally memory-safe.
- **2-slot nullable scalar / `Any` load and store**: Reads or writes `(payload, tag)` at `+24 + 8 * slot_idx` and `+24 + 8 * (slot_idx + 1)` (retaining/releasing according to the dynamic runtime `tag` when storing `Any`).
- **Legacy `Extended.Class` (`TyKind::Object`) compatibility**: Type-erased `TyKind::Object` handles continue to work unchanged; generic runtime helpers and `talqor_arc_release(TAG_OBJECT, ptr)` read `vtable_ptr -> TalqorTypeMeta` (`num_slots` and `slot_tags`) to inspect fields or release owned pointer slots recursively.

---

### 2. True-Value `struct` Semantics and Stack-Inline Layout (Milestone 2A)

#### 2.1 Headerless Stack-Inline Layout

A `struct` (`struct Name` / `def structure Name`) instance has **zero object header**:

```text
Byte Offset   Field         Type / Role
+0            slot_0        u64   (first 8-byte field payload word)
+8            slot_1        u64   (second 8-byte field payload word)
...           ...           ...
+8*k          slot_k        u64   (k-th 8-byte field payload word, 0 <= k < num_slots)
```

Inline payload size is `8 * num_slots` bytes using the exact slot-assignment table of §1.3: zero-field unit `struct`s (ZSTs) have `num_slots = 0` and occupy **`0` inline slots (`0` bytes)** when embedded inside an enclosing `class` or `struct` (`M = 0`), while standalone stack allocations (`StructStackAlloc` / Cranelift `StackSlot` / LLVM `alloca`) clamp the allocated stack slot to `max(8, 8 * num_slots)` bytes (`8`-byte minimum) so standalone stack addresses remain non-zero and 8-byte aligned.

Local `struct` variables and expression temporaries are allocated solely via **function-prologue `StackSlot`s** in Cranelift and **entry-block `alloca`s** in LLVM:

- Stack storage is hoisted to the function entry block rather than allocated dynamically at statement execution points, **preventing unbounded stack growth inside loops**.
- Because LLVM entry-block `alloca`s have fixed offsets and no heap escape in scalar loops, LLVM `SROA` / `Mem2Reg` (and Phase 3 MidMIR SROA) directly promote `struct` fields (`Vec3.x`, `Vec3.y`, `Vec3.z`) into scalar CPU/FPU registers.

#### 2.2 Frozen Value Semantics Across All Operations

`struct` enforces true value isolation across every language construct:

1. **Initialization and assignment (`let b = a`, `b = a`)**: Copies all `M` slots from `a` into `b`'s independent stack (or field/array) storage. If the `struct` contains inner ARC pointer slots (such as a `str` label or a `class` reference), copying retains each incoming pointer slot before releasing any overwritten pointer slot in `b`, and scope exit releases all owned pointer slots of live local `struct` slots. Mutating `b.field` never mutates `a.field`.
2. **Function parameters vs method `self` receiver**:
   - **Non-`self` `struct` parameters (`fn advance(b: Body, dt: float)`)**: Use **pass-by-value** semantics. The callee operates on an independent `M`-slot value copy (copied into caller/callee stack storage with inner ARC pointer slots retained on entry and released on exit per ADR 0011). Mutating `b.x` inside `advance` never aliases or mutates the caller's variable, even if the caller passes the same variable to two parameters (`fn dot(a: Vec3, b: Vec3)`).
   - **Method receiver `self` (`_init` and instance methods on `struct`)**: Passes a direct **borrowed pointer** to the receiver's storage (`StackSlot` / `alloca`, outer enclosing object/struct offset, or addressable `list[Struct]` element slot once Milestone 2B lands). Consequently, `_init` initializes the target slots in place and mutating methods (`self.x += dx`) update the receiver directly in place without heap allocation. (Calling a mutating method on an ephemeral rvalue temporary mutates its temporary stack slot and discards it on statement end.)
3. **Hidden `sret` return-slot ABI (`fn add(a: Vec3, b: Vec3) -> Vec3`)**: Functions returning a `struct` receive a caller-allocated hidden first pointer parameter (`sret: *mut u8`) addressing the destination stack slot in the caller frame. The callee writes the returned `M` slots directly into `*sret` (transferring ownership of any inner ARC pointer slots to the caller without extra retain/release pairs). A callee **never** returns a raw pointer to its own expiring stack frame, guaranteeing zero heap allocation and zero dangling-stack-pointer UB.
4. **List elements and repeat fill (`list[Struct]`, `[s; n]`)**: In Milestone 2A (prior to Milestone 2B's unboxed typed arrays), `list[Struct]` stores **independent boxed heap copies** per list element (boxing a fresh copy of `s` for each of the `n` elements in `[s; n]` and unboxing an independent stack copy on element read). Flat contiguous headerless `list[Struct]` storage (`n * M` inline words copied in place, §3) lands in **Milestone 2B**. In both milestones, `xs[0]` through `xs[n - 1]` are completely independent value copies.
5. **Structural value equality (`a == b`, `a != b`)**: Compares two values of the same nominal `struct` type recursively slot-by-slot in declaration order:
   - `int`, `bool`, unit `enum`: 64-bit integer value equality;
   - `float`: IEEE-754 floating-point equality (`-0.0 == +0.0` is `true`, `NaN == NaN` is `false`, `a != b` is `!(a == b)`);
   - `str`: UTF-8 byte-content equality (`talqor_str_eq`);
   - nested value `struct`: recursive field-wise structural equality;
   - inner `class` reference field: pointer reference identity (`ptr_a == ptr_b`);
   - nullable `T?`: `true` if both are `none`, `false` if only one is `none`, otherwise inner `T` equality.
   Comparing two different nominal `struct` types with `==` or `!=` is rejected at compile time.
6. **Compile-time rejection of infinite-size recursive value structs**: Before computing slot offsets, HIR builds the direct value-containment graph across all `struct` declarations (`S1 -> S2` whenever `S1` has a non-nullable, non-container field of value-struct type `S2`). Any cycle (`struct Node { next: Node }` or mutual `A -> B -> A`) has infinite static size and is rejected at compile time with an exact source `Span` diagnostic instructing the author to add indirection (`Node?`, `list[Node]`, or reference-type `class`).
7. **Automatic boxing and unboxing at dynamic / escaping boundaries**: Whenever a `struct` crosses a type-erased or heap-escaping representation—coercion to `Any`, nullable `Struct?` (`0` for `none`, heap-boxed `Struct` copy for non-null), dynamic untyped containers (`list` / `Dataset.list`, `tuple`, `dict`, plus `list[Struct]` element storage in Milestone 2A prior to Milestone 2B's flat contiguous representation), heap-allocated closure environments, or `async fn` spill slots across `await`—generated code boxes an **independent heap copy** (prefixed with the 24-byte `TalqorObjectHeader` referencing `TalqorTypeMeta` with `META_IS_STRUCTURE`) on entry and unboxes an **independent stack copy** on read/narrowing, preserving strict value semantics across every boundary.

---

### 3. Unboxed Contiguous Typed Arrays `list[T]` (Milestone 2B)

#### 3.1 Offset-Compatible Tagless Typed Array Header

Statically typed homogeneous lists `list[T]` (`TyKind::List(Box<TyKind>)` where `T != TyKind::Any`) use a unified `#[repr(C)]` header whose first three 64-bit fields preserve exact byte-offset compatibility (`+0 ref_count`, `+8 len`, `+16 data_ptr`) with existing `TalqorList` and `TalqorVector` fast paths:

```text
Byte Offset   Field         Type        Role
+0            ref_count     i64         Strong ARC reference count (initialized to 1)
+8            len           i64         Active element count (0 <= len <= cap)
+16           data_ptr      *mut u8     Raw pointer to contiguous unboxed element buffer
+24           cap           i64         Allocated element capacity
+32           elem_kind     i64         Element storage & ARC descriptor (scalar / ARC tag / inline struct meta / dynamic Any)
+40           elem_stride   i64         Byte stride per element (8 for 1-slot scalars & pointers, 8*M for M-slot struct, 16 for 2-slot T?)
```

Contiguous element buffer layout pointed to by `data_ptr`:

- **`list[int]`, `list[float]`, `list[bool]`, `list[Enum]`**: Tightly packed 8-byte unboxed words (`i64` or `f64`, `elem_stride = 8`, zero tag vector). Cuts per-element memory from `16` bytes (`tags` + `data`) to `8` bytes and makes `data_ptr` a raw `*mut i64` / `*mut f64` slice amenable to hardware prefetching and SIMD vectorization.
- **`list[Class]`, `list[str]`, `list[list[U]]`, `list[Class?]`**: Tightly packed 8-byte ARC pointer words (`elem_stride = 8`, zero per-element tag vector). `elem_kind` encodes the static pointer `TAG_*` so overwrite, `pop`, `slice`, and container `drop` retain/release elements without reading a separate tag buffer.
- **`list[Struct]` (Milestone 2B, upgrading Milestone 2A's per-element boxed copies)**: Flat contiguous array of headerless `M`-slot structs (`elem_stride = 8 * M`), storing `n` instances of `Body` or `Vector3D` in a single allocation with zero per-element object headers or pointer chases.
- **`list[int?]`, `list[float?]`, `list[bool?]`**: Contiguous 16-byte `(payload, tag)` pairs (`elem_stride = 16`).
- **Dynamic `list` (`list[any]` / `Dataset.list`)**: Sets `elem_kind = ELEM_KIND_ANY` (backed by dynamic tagged storage), preserving `100%` backward compatibility for heterogeneous lists (`[1, "two", true]`).

#### 3.2 Inline Bounds-Checked Pointer-Offset Codegen and $O(n)$ Bulk `[val; n]`

For statically typed `xs: list[T]` (`T != Any`):

1. **Inline index read (`xs[i]`) and write (`xs[i] = val`)**:
   - Guards `xs != 0`, loads `len` from `[xs + 8]`, normalizes negative indices inline (`norm = select(idx < 0, idx + len, idx)`), and executes a **single unsigned comparison** `(norm as u64) < (len as u64)` (branching on failure to a cold out-of-bounds runtime error handler).
   - Loads `data_ptr` from `[xs + 16]` and addresses `elem_addr = data_ptr + norm * elem_stride`:
     - Scalar `int` / `float` / `bool` / `Enum`: emits a single native `i64` or `f64` `load` / `store` at `elem_addr`—**zero C runtime calls** and **zero ARC calls**.
     - Pointer `T`: emits inline `load` + ARC retain on read; retain-before-release + inline `store` on write.
     - Value `Struct`: copies `M` slots to/from stack storage (with inner pointer retain/release if `Struct` owns pointers), and projects chained read access `xs[i].field` directly to `elem_addr + 8 * field_slot` without copying unreferenced sibling fields.
   - Because `len`, `data_ptr`, the unsigned bounds check, and the raw load/store are explicit IR instructions rather than opaque C calls, Phase 3 `MidLICM` and general Bounds Check Elimination (BCE) can hoist `len`/`data_ptr` out of loops and remove proven in-bounds checks entirely.
2. **Inline fast-path `append(xs, val)`**: Checks `len < cap` inline; when capacity is available, writes `val` directly at `data_ptr + len * elem_stride` (retaining pointer elements) and stores `len + 1` to `[xs + 8]`, calling the runtime realloc helper only on cold capacity growth (`len == cap`).
3. **$O(n)$ bulk `[val; n]` initialization**: Allocates the header and contiguous `n * elem_stride` buffer in a single runtime helper (`talqor_typed_list_fill_*`), validates `n >= 0`, fills all `n` slots in one tight native memory loop (`0`-fill via `alloc_zeroed` when `val` is zero, word fill for scalars, `M`-word stride copy for `struct`, and single batched `ref_count += n` retain for ARC pointers), eliminating $n$ C-ABI push calls.
4. **Explicit boundary conversion with `list` (`list[any]`)**: Static HIR typing rejects implicit aliasing between `list[T]` and `list` (`list[any]`) so dynamic code can never push a `str` into an unboxed `list[float]` buffer. Explicit casts `(list)(typed_xs)` and `(list[T])(dyn_xs)` materialize a converted list copy at the boundary (verifying every element's runtime tag when narrowing `list[any] -> list[T]` and raising a runtime type error on mismatch), while polymorphic read-only runtime operations (`len`, `print`, JSON serialization) dispatch transparently on `elem_kind`.

---

### 4. Cross-Function Module `const`, Reference Identity `==`/`!=`, and `String` $O(1)$ Byte Primitives (Milestone 2C)

To complete the data-representation foundation required by the 5 AWFY macrobenchmarks without introducing benchmark-specific compiler hacks:

1. **Cross-function module-level `const` bindings**:
   - Top-level `const NAME [: T] = expr` declarations are visible across all functions, methods, and closures within the defining module (and across modules when marked `export const`) without `global` boilerplate.
   - Compile-time literal constants (`int`, `float`, `bool`, unit `enum`, and immortal `str` literals, plus pure constant-folded arithmetic/bitwise expressions over them) lower directly to inline MIR constants in every referencing function with zero global load overhead.
   - Non-trivial once-evaluated module `const` bindings (such as precomputed lookup arrays or singleton sentinel class instances in `DeltaBlue`) are stored in read-only module global slots initialized once during module initialization (`docs/spec/semantics.md` §9), retaining ARC ownership for module lifetime; any attempt to reassign a `const` binding anywhere in the module is rejected at compile time with an exact `Span`.
2. **Reference identity `==` and `!=` on `class` and `class?`**:
   - For any nominal `class` type `C` (`!is_structure`) and nullable `C?`, `a == b` and `a != b` evaluate **pointer reference identity** (`ptr_a == ptr_b`, lowered to a single integer `icmp eq` / `icmp ne` instruction with zero runtime calls and zero ARC retain/release), naturally unifying object identity checks (`node_a == node_b` in `Havlak` / `CD` / `DeltaBlue`) with null checks (`node == none`).
   - Comparing two statically unrelated nominal `class` types (`ClassA == ClassB` with no subtyping relation) is rejected at compile time in HIR.
3. **$O(1)$ `String` byte-indexing and byte-slicing intrinsics**:
   - Because `TalqorString` wraps contiguous UTF-8 bytes, Phase 2 provides zero-allocation $O(1)$ byte inspection and $O(k)$ byte slicing for lexer/parser workloads (`Json`):
     - `str_byte_len(s: str) -> int` (`talqor_str_byte_len`): returns the exact UTF-8 byte length in $O(1)$.
     - `str_byte_at(s: str, idx: int) -> int` (`talqor_str_byte_at`): normalizes negative indices against byte length, bounds-checks `0 <= norm < byte_len` (raising/trapping on out-of-bounds), and returns the unsigned byte `0..=255` as `int` with zero heap allocation.
     - `str_slice(s: str, start: int, end: int) -> str` (`talqor_str_byte_slice`): normalizes/clamps or bounds-checks `[start, end)` on valid UTF-8 codepoint boundaries (raising a deterministic runtime error if `start` or `end` splits a multi-byte UTF-8 sequence) and allocates one owned `TalqorString` of `end - start` bytes.

---

### 5. Dual-Insurance ARC Cycle Safety: `weak` Reference Modifier and Lightweight Trial-Deletion Cycle Collector (Milestone 2D)

ADR 0011 explicitly left cyclic reference graphs (`parent <-> child` in red-black trees, control-flow graphs in `Havlak`, constraint networks in `DeltaBlue`) as an unsolved ARC leak limitation. Phase 2 closes this gap with a **dual-insurance** architecture that pairs deterministic zero-pause weak references with an automatic cycle-collecting safety net:

#### 5.1 Layer 1: `weak` Reference Modifier (Deterministic Zero-Pause Reclamation)

- **Grammar and static typing**: `weak` is accepted as a contextual/field/binding modifier on nullable `class` references:
  - `class` fields: `weak parent: TreeNode? = none` (or `let weak parent: TreeNode? = none`);
  - local bindings: `let weak prev: Node? = curr`.
  Applying `weak` to a non-nullable type (`weak parent: TreeNode`), a primitive (`weak x: int?`), a container (`weak xs: list[int]?`), or a value `struct` (`weak v: Vec3?`) is a compile-time error with an exact source `Span` diagnostic: because a weakly referenced object can be deallocated whenever its last strong owner drops, reading a weak reference always yields nullable `C?`.
- **Lazy weak control block (zero overhead on non-weak objects)**:
  - Objects that never have a `weak` reference taken allocate nothing beyond their standard `24 + 8 * num_slots` block.
  - On the first `talqor_weak_store` / `talqor_weak_downgrade(obj_ptr)`, the runtime associates `obj_ptr` with a compact `WeakControlBlock { target_ptr: i64, weak_count: i64 }` (setting `HDR_FLAG_HAS_WEAK` in the object tracking metadata).
  - When the target's strong `ref_count` drops to `0`, `talqor_arc_release` immediately zeroes `WeakControlBlock.target_ptr`, releases all outgoing strong fields of the target, and frees the target object's heap memory; the 16-byte `WeakControlBlock` itself is freed once `weak_count` drops to `0`.
  - **Upgrade-on-load (`talqor_weak_load`)**: Reading a `weak` field or local inspects `WeakControlBlock.target_ptr`: if non-zero (strong `ref_count > 0`), it increments the target's strong `ref_count` and returns an **owned strong `C?` pointer** (which integrates seamlessly with Talqor's control-flow null narrowing `if p != none { ... }`); if `0`, it returns `none` (`0`) deterministically with zero use-after-free possibility.

#### 5.2 Layer 2: Lightweight Trial-Deletion Cycle Collector (Automatic AI Safety Net)

When an LLM or user omits `weak` on a cyclic object/container graph, a lightweight synchronous **trial-deletion cycle collector** (modeled on Bacon & Rajan 2001 / CPython's generational container GC, without stack scanning) reclaims unreachable cycles automatically:

1. **Zero tracking overhead for acyclic types**: Only heap allocations capable of forming strong reference cycles participate:
   - `class` instances whose `TalqorTypeMeta.flags` has `META_MAY_CYCLE` set (computed at compile time: `true` iff the class contains at least one strong `class`, `Any`, `Closure`, or mutable container slot);
   - mutable pointer-capable containers (`list[Class]`, `list[any]`, `list[list[T]]`, `dict`, `tuple` containing pointers, and heap `Closure` environments).
   Purely scalar `class` instances (`Bounce` `Ball`, `Storage` leaf nodes if scalar), `list[int]`, `list[float]`, `list[bool]`, `TalqorString`, `TalqorVector`, `TalqorTensor`, and stack `struct` values **never** touch the cycle collector.
2. **Decrement-triggered candidate buffering ("purple" roots)**: Newly allocated objects are not immediately scanned. An eligible cycle-capable node is recorded in the thread-local candidate buffer **only when `talqor_arc_release` decrements its strong `ref_count` to a value still `> 0`**—the necessary condition for creating an isolated reference cycle—deduplicated via a per-candidate registration bit/slot.
3. **Three-phase trial deletion (`talqor_gc_collect`)**: Triggered only at safe allocation/decrement thresholds (outside tight non-allocating numeric loops) and on explicit `gc_collect()` / test verification hooks:
   - **Mark Gray**: Starting from live buffered candidates, traverse outgoing strong edges (using `TalqorTypeMeta.slot_tags` and container `elem_kind`, skipping `SLOT_TAG_WEAK` and scalar slots) and subtract `1` from each reached node's trial reference count.
   - **Scan & Rescue Black**: Any visited node whose trial count remains `> 0` is still anchored by at least one external strong reference (such as an active CPU register, native stack local, module global, or `async` task frame); recursively restore trial counts across its reachable subgraph so live objects are untouched.
   - **Collect White**: Nodes whose trial count reached `0` form a closed, externally unreachable garbage cycle. The collector first clears any `WeakControlBlock.target_ptr` pointing to white nodes and zeroes intra-cycle strong pointer slots (preventing cascading double-decrements), then frees every white allocation and updates `ARC_DEALLOCATIONS`.

## Consequences

### Good

- **Eliminates the primary native performance bottleneck**: Scalar field accesses on `class` and `struct` and element accesses on `list[int]`, `list[float]`, `list[bool]`, `list[Class]`, and `list[Struct]` compile to inline offset arithmetic and native memory `load`/`store` instructions with zero C runtime calls, driving the 9 AWFY microbenchmarks from `14.80x` down to the Phase 2 exit gate (`<= 2.5x` Clang `-O2`) and providing the exact memory representation needed by Phase 3 native `LowMIR` GEP, LICM, SROA, and BCE passes (`<= 1.50x` Clang `-O2`).
- **3x lower object allocator pressure and 2x denser typed arrays**: `class` instances shrink from 3 heap allocations to 1, `struct` locals shrink from 3 heap allocations to 0 (stack-allocated and register-promotable), and scalar/pointer `list[T]` buffers drop their parallel `tags: Vec<i64>` allocation (`8` bytes/element instead of `16` bytes/element) with $O(n)$ bulk `[val; n]` initialization.
- **Sound, predictable `struct` value semantics**: Eliminates silent reference aliasing on `struct` assignment, function calls, returns (`sret`), and `[s; n]`, defines structural `==`/`!=` cleanly against `class` pointer identity `==`/`!=`, and catches infinite-size recursive value structs at compile time with exact `Span` diagnostics.
- **Complete macrobenchmark and cycle-safety foundation**: Module-level `const`, `class` identity `==`/`!=`, $O(1)$ `str` byte primitives, `TalqorTypeMeta` vtable reservation, `weak` references, and trial-deletion cycle collection unblock all 5 AWFY macrobenchmarks (`Json`, `Havlak`, `CD`, `Richards`, `DeltaBlue`) while guaranteeing zero cyclic memory leaks even when LLM-generated code omits `weak`.
- **100% backward compatibility**: Existing v1.0–v1.7 programs using `Dataset.list` (`list[any]`) and `Extended.Class` (`TyKind::Object`) continue to execute with unchanged observable semantics.

### Costs

- Scalar nullables (`int?`, `float?`, `bool?`) and `Any` fields consume `16` bytes (`2` slots) inside `class` and `struct` layouts rather than `8` bytes, trading `8` extra bytes on explicitly nullable scalar fields for lossless 64-bit integer and IEEE-754 `NaN` fidelity.
- Changing field declarations of an exported `class` or `struct` changes its compile-time slot offsets and `TalqorTypeMeta`, requiring dependent Talqor modules to be recompiled together (consistent with the frozen no-dynamic-fields rule in `docs/spec/semantics.md` §6).
- `talqor_arc_release` on `META_MAY_CYCLE` objects performs a lightweight branch when a decremented `ref_count` remains `> 0` to buffer potential cycle roots, and `list[T] <-> list[any]` boundary casts materialize converted copies rather than aliasing raw buffers.

## Rejected Alternatives

- **NaN-boxing or `i64::MIN` sentinel stealing to pack `int?`, `float?`, and `Any` into a single 8-byte slot**: Rejected because stealing `i64::MIN` silently corrupts legitimate 64-bit signed/bitwise arithmetic, and NaN-boxing adds bit-masking overhead on every floating-point/pointer load while losing arbitrary IEEE-754 `NaN` payloads in numerical and tensor code.
- **Mutable runtime global `ClassId -> Layout` table instead of module-static `TalqorTypeMeta`**: Rejected because global locks/tables create race/collision hazards across concurrent Cranelift JIT sessions, add indirection on destructor and vtable lookup, and prevent LLVM ThinLTO from constant-folding type metadata.
- **Implicit aliased pointer passing for non-`self` `struct` parameters**: Rejected because mutating a `struct` parameter in the callee (or passing the same local to two parameters while mutating another alias) would leak mutations back to the caller, violating value semantics. Phase 3 MidMIR may elide copies into read-only borrows only when escape/mutation analysis proves the optimization completely unobservable.
- **Tracing stop-the-world stack-scanning GC instead of ARC + `weak` + trial-deletion cycle collector**: Rejected because conservative stack scanning sacrifices deterministic destruction, complicates zero-copy C and Tensor FFI ownership (ADR 0001, ADR 0006, ADR 0011), and introduces unpredictable latency spikes.
- **`weak`-only or cycle-collector-only**: `weak`-only leaks memory whenever an LLM forgets `weak` on cyclic graphs (`Havlak`, `DeltaBlue`), undermining AI one-shot reliability; cycle-collector-only pays periodic graph-traversal overhead on hot tree structures (`CD` red-black trees) where `weak parent` yields deterministic $O(1)$ zero-pause reclamation.

## Open Questions (deferred)

1. Populating `TalqorTypeMeta.vtable_fn_ptrs` for single inheritance, `override` validation, subtype `class` identity comparisons, and `LowMIR` virtual dispatch in Phase 4 (`DeltaBlue`).
2. Read-only `const` borrow elision for large non-mutated `struct` parameters in Phase 3 `MidMIR` copy/ownership optimization once alias analysis proves zero mutation.
3. Packing sub-64-bit scalar fields (`i8`, `u8`, `i16`, `i32`, `f32`, `bool`) below 8-byte slot granularity under an explicit `@repr_c` FFI layout attribute in v1.9 while keeping default Talqor slots uniformly 8-byte aligned.

## References

- `docs/spec/grammar.md`
- `docs/spec/semantics.md`
- `docs/adr/0001-c-abi-extern-declarations.md`
- `docs/adr/0002-llvm-backend-strategy.md`
- `docs/adr/0011-owned-runtime-values.md`
- `docs/adr/0012-ai-better-syntax-and-typed-hir.md`
- `docs/v18/AI_BETTER_PLAN.md`
