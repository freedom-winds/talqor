# ADR 0015: Single Inheritance, Static Vtable Dispatch, and Closed-World Devirtualization

- Status: Proposed
- Classification: v1.8-core (Milestone 4C)
- Date: 2026-12-19

## Context

Milestones 4A and 4B unlock closed tagged-union `enum` + `match` (`Json`, `Havlak`, `CD`) and typed closure fields (`Richards`). The final remaining language feature required to complete all 14 *Are We Fast Yet?* (AWFY) benchmarks (`DeltaBlue`, `bench/awfy/talqor/deltablue.tq`)—and idiomatic object-oriented class hierarchies in AI-generated Talqor programs—is **nominal single inheritance with explicit `override` methods and virtual dispatch** over reference-type `class` declarations.

Crucially, both earlier v1.8 architecture decisions already reserved the exact ABI and static-analysis hooks needed so Milestone 4C requires **zero object-header changes** and **zero regressions** on existing scalar, struct, typed-list, or SSCC code:

1. **Reserved vtable metadata ABI (ADR 0013 §1.2, `runtime.rs:1746-1751`):** Every `class` instance already stores an 8-byte-aligned `vtable_ptr` at object offset `+16` pointing to a module-static read-only `TalqorTypeMeta` header (`+0 type_id`, `+8 num_slots`, `+16 flags`, `+24 vtable_len`), followed by `slot_tags: [i64; num_slots]` at `+32` and a reserved `vtable_fn_ptrs: [usize; vtable_len]` table at `+32 + 8 * num_slots`.
2. **Reserved subtype-graph & verifier hooks (ADR 0014 §1.3 & §3.2):** The closed-world strong-reference type graph `G_T` (`crates/talqor/src/mir/opt/type_scc.rs`) already reserves one-way `(v_Base, v_Sub)` subtype edges so polymorphic base-typed fields remain cycle-safe without poisoning unrelated leaf classes, and `MayNotAliasReason::NullOrDisjointTypes` (`crates/talqor/src/mir/low.rs:6841-6862`) explicitly requires excluding subtype overlap before proving two classes disjoint.
3. **End-to-end `LowMIR` parity requirement (ADR 0014 §4):** Virtual dispatch must be represented natively in `MidMIR` and `LowMIR`, verified by `LowVerifier` rules R1–R10, and lowered directly in both Cranelift (`low_clif.rs`) and LLVM 18 (`low_llvm.rs`), maintaining **`LowMIR coverage = 100%`** and **`Semantic MIR fallback = 0`**.

---

## Decision

### 1. Surface Syntax, Contextual Keywords, and Static Inheritance Rules

#### 1.1 Grammar

Talqor adds single inheritance exclusively on reference-type `class` declarations:

```ebnf
class_decl     ::= annotation* 'class' IDENT (':' IDENT)? '{' class_member* '}'
class_member   ::= annotation* 'private'? (field_decl | 'override'? method_decl)
super_call     ::= 'super' '.' IDENT '(' arg_list? ')'
```

- **Contextual `override` modifier:** Mirroring `private` in `crates/talqor/src/parser/mod.rs:815-834`, `override` is parsed contextually as `TokenKind::Identifier` with text `"override"` immediately preceding `fn`, `def func`, or `async` (`fn`/`def func`) inside a `class` body. It is **not** reserved as a global lexer keyword, avoiding breakage of existing identifiers (and variables such as `overridden` in `deltablue.tq:126`).
- **Contextual `super` call target:** `super.method(args...)` and `super._init(args...)` are accepted as non-virtual base-class method invocations strictly inside an instance method or `_init` of a derived `class`. Standalone `super` values (e.g., `let x = super`, `return super`, `super.field` access, or `super` outside a derived class) are rejected at compile time with an exact `Span` diagnostic. Keeping `super` contextual—while rejecting local variables or parameters named `super` inside derived classes—eliminates shadowing ambiguity without breaking unrelated code that does not use inheritance.
- **No reserved `var` keyword:** Parameter names such as `fn change(var: Variable, ...)` (`deltablue.tq:504`) remain valid.

#### 1.2 Compile-Time Validation Matrix

Every rule below produces a deterministic diagnostic with an exact source `Span` during HIR registration/lowering (Pass 1 / Pass 2 in `crates/talqor/src/hir/lower.rs`):

| Rule | Invalid Construct | Required Diagnostic |
|---|---|---|
| No `struct` inheritance | `struct S : Base { ... }` or `class C : ValueStruct { ... }` | Reject: value `struct` types cannot inherit or be subclassed (headerless stack layout has no `vtable_ptr`). |
| Valid base class | `class Sub : Unknown` or `class Sub : EnumOrFn` | Reject: base type must name an in-scope `class` declaration. |
| Acyclic hierarchy | `class A : A` or `class A : B` + `class B : A` | Reject: cyclic class inheritance detected (report full cycle chain). |
| No field shadowing | `Sub` declares field `f` when any ancestor declares `f` | Reject: field `f` in `Sub` collides with inherited field from `Ancestor` (preserving unambiguous slot indices). |
| Required `override` | `Sub` declares instance method `m` matching an ancestor instance method without `override` | Reject: method `m` overrides inherited method from `Ancestor`; add explicit `override` modifier. |
| Spurious `override` | `Sub` marks `m` as `override` with no ancestor instance method `m` | Reject: method `m` marked `override` does not override any ancestor method. |
| No `_init` / `@static` override | `override fn _init(...)` or `override @static fn m(...)` | Reject: constructors (`_init`) and `@static` methods are not virtual and cannot be marked `override`. |
| Visibility non-tightening | `private override fn m(...)` overriding a non-private ancestor method | Reject: override cannot reduce visibility of inherited method. |
| Invariant signature | `override fn m(...)` differs from ancestor in arity, parameter `TyKind`, return `TyKind`, or `is_async` | Reject: override signature mismatch (show expected vs. found signature). Parameter and return types are strictly **invariant** in Milestone 4C so every vtable slot shares one uniform ABI without trampoline thunks. |
| Base method `super` validity | `super.m(...)` in root class, `@static` method, top-level fn, or `m` missing on ancestor chain | Reject with exact `Span`. |
| Inherited `private` enforcement | `Sub` directly reads/calls a `private` field/method declared on `Base` | Reject: `private` stays class-private (`current_class == declaring_class`), while `Sub` can still invoke public/non-private `super` methods. |
| No `list[T]` covariance | Assigning `list[Sub]` to `list[Base]` or `list[Sub?]` to `list[Base?]` | Reject: `list[T]` is **invariant** to prevent heap-type pollution (inserting a `SiblingSub` into a `list[Base]` alias of `list[Sub]`). Element upcast (`append(base_list, sub)` and `[sub1, sub2]` typed as `list[Base]`) **is** allowed. |
| Unrelated class equality | `SubA == SubB` where neither `SubA <: SubB` nor `SubB <: SubA` | Reject: preserve ADR 0013 §4.2 compile-time rejection of unrelated nominal classes. |
| `weak` subtype rules | `weak base: Base? = sub` | Allowed (`Sub -> Base?` upcast followed by `weak` downgrade; `weak` on non-nullable `Base` or `struct` remains rejected per ADR 0013 §5.1). |

#### 1.3 Construction, Field Defaults, and `super._init`

When instantiating a derived class `Sub`:

1. Allocate one zero-initialized contiguous heap block of `24 + 8 * (K + M)` bytes referencing `Sub`'s `TalqorTypeMeta` (so `vtable_ptr` points to **`Sub`'s** vtable from the moment of allocation, matching `DeltaBlue` and Python/Java/TS semantics).
2. Run **all default field initializers** across slots `0..K+M` in root-to-leaf slot order (`for field_layout in &layout.fields`) immediately after allocation and *before* entering `Sub._init`, matching `init_new_object_fields` in `crates/talqor/src/mir/mod.rs:8951-8976`. Consequently, `super._init(...)` executes **only** `Base._init`'s body without double-running base field defaults (so it cannot clobber already-initialized defaults or re-run side-effecting default expressions), and `Sub`'s defaulted fields are initialized even before `super._init` executes.
3. If `Sub` declares no `_init`, it may be constructed with zero arguments (or synthesize a no-op default init after root-to-leaf field defaults run). Note that in `deltablue.tq`, every subclass constructor (`BinaryConstraint`, `UnaryConstraint`, `EditConstraint`, `StayConstraint`, `EqualityConstraint`, `ScaleConstraint`) explicitly calls `super._init(...)`.
4. **Virtual dispatch during `_init`:** Because `header.vtable_ptr` is already installed to `Sub`'s `TalqorTypeMeta`, calling `self.add_constraint(planner)` inside `EditConstraint._init` (`deltablue.tq:285`), `StayConstraint._init` (`deltablue.tq:294`), `EqualityConstraint._init` (`deltablue.tq:301`), or `ScaleConstraint._init` (`deltablue.tq:321`) dispatches `self.add_to_graph()` and `self.is_input()` to the concrete subclass override (`EditConstraint.is_input() -> true`, `ScaleConstraint.add_to_graph()`). (Per `#85`, `UnaryConstraint._init` no longer takes `planner` or calls `add_constraint`, matching `BinaryConstraint._init`.) Non-null `self` fields are already zero-initialized (`0`) before defaults run, and `ScaleConstraint._init` sets `self.scale` and `self.offset` before calling `self.add_constraint(planner)`.
5. **`super.m(...)` resolution:** Resolves `m` statically against the **immediate superclass** `Base` (walking upward through `Base`'s ancestors to the nearest concrete definition `Ancestor_m`). It lowers to a **direct** non-virtual call `MidRValue::Call { func: "Ancestor_m", args: [self, ...], ... }` (never a vtable load), avoiding infinite recursion when `override fn m` calls `super.m(...)`.

#### 1.4 Cross-Module Inheritance (`hir/modules.rs`)

When module `B` exports `class Sub : Base` (or exports a function/field referencing `Sub`), `enqueue_ty_classes` and module class-import closure in `crates/talqor/src/hir/modules.rs:89-95` must transitively enqueue `Base` (and every ancestor up to the root) along with all ancestor field types, inherited method implementations, and `super` targets, assigning unique `class_id`s across the linked module.

---

### 2. Fixed Prefix Field Slot Layout, Zero-Cost Upcasts, and Subtype Identity

#### 2.1 Contiguous Prefix Layout

For any inheritance chain `Root <: ... <: Base <: Sub`:

```text
Sub instance (single contiguous 8-byte-aligned heap block, 24 + 8*(K + M) bytes):
  +0                  ref_count    i64   (ARC strong count)
  +8                  type_id      i64   (Sub's nominal type_id)
  +16                 vtable_ptr   i64   (pointer to Sub's TalqorTypeMeta | low 3 GC/weak flags)
  +24 .. +24+8*K      slot_0..K-1  u64   (Base's exact prefix slots, identical offsets & slot_tags)
  +24+8*K .. +24+8*N  slot_K..N-1  u64   (Sub's newly declared slots, N = K + M)
```

Because `Sub`'s header and first `K` payload slots (`0..K`) are **byte-for-byte identical** to `Base` (including flattened `InlineStruct` fields, 2-slot `ScalarNullable`/`DynamicAny`, and `WeakPtr` slots):

- **Zero-cost upcast:** `Sub -> Base`, `Sub? -> Base?`, `Sub -> Base?`, and `Sub -> Object` are identity operations on the 8-byte pointer value (`Use(operand)` / no-op `BitCast`), requiring **zero allocation**, **zero `this`-pointer offset adjustment**, and **zero thunk code**.
- **Shared field access codegen:** Reading or writing a field `f` declared on `Base` at `slot_idx` (`0 <= slot_idx < K`) emits the exact same fixed offset load/store `+24 + 8 * slot_idx` whether the static type is `Base` or `Sub`.
- **Uniform `self` receiver ABI:** Passing `self: Sub` into an inherited method `Base_m(self: Base, ...)` or invoking an override `Sub_m(self: Sub, ...)` through `Base`'s vtable slot passes the exact same unadjusted heap pointer.

#### 2.2 Subtype-Compatible Pointer Identity (`==` / `!=`)

In `crates/talqor/src/hir/lower.rs:8010-8031`, `are_equality_comparable` currently accepts two `TyKind::Class` operands only when `lty == rty` (plus `Class` vs `Object` / `None`). Milestone 4C extends this with:

```rust
fn is_subtype_or_eq(&self, sub: &str, sup: &str) -> bool // walks ClassInfo.super_class (cycle-guarded)
```

For `(TyKind::Class(a), TyKind::Class(b))` where neither is a value `struct`, `a == b` and `a != b` are valid iff `is_subtype_or_eq(a, b) || is_subtype_or_eq(b, a)` (and recursively through `Nullable`, unifying `AbstractConstraint? == BinaryConstraint` and `self.constraints[i] != c` / `self.determined_by == c` in `deltablue.tq:76, 81`). Runtime evaluation remains a single `icmp eq` / `icmp ne` on raw pointers with zero runtime calls and zero ARC retain/release.

#### 2.3 `MirTypeLayout` Extension and Verifier Checks

Extend `MirTypeLayout` (`crates/talqor/src/mir/mod.rs:52-62`) with two fields:

```rust
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirVtableSlot {
    pub slot_idx: usize,
    pub method_name: String,       // unqualified name, e.g. "execute"
    pub target_func: String,       // mangled symbol, e.g. "ScaleConstraint_execute"
    pub declaring_class: String,   // root class that introduced this slot
}

pub struct MirTypeLayout {
    // ... existing fields unchanged ...
    pub super_class: Option<String>,
    pub vtable_slots: Vec<MirVtableSlot>,
}
```

Extend `verify_type_layouts` (`crates/talqor/src/mir/low.rs:1723-1956`) to enforce:

1. If `layout.super_class == Some(base_name)`: `!layout.is_structure`, `base_name` exists in `layouts`, `!base_layout.is_structure`, and the `super_class` chain is strictly acyclic.
2. **Prefix layout invariant:** `layout.fields.len() >= base.fields.len()`, `layout.num_slots >= base.num_slots`, and for every `i < base.fields.len()`, `layout.fields[i]` matches `base.fields[i]` exactly (`name`, `ty`, `slot_offset`, `num_slots`, `byte_offset`, `storage`), and `layout.slot_tags[..base.num_slots] == base.slot_tags[..]`.
3. **Vtable prefix invariant:** `layout.vtable_slots.len() >= base.vtable_slots.len()`, and for every `v < base.vtable_slots.len()`, `layout.vtable_slots[v]` has identical `slot_idx == v`, `method_name`, and `declaring_class` as `base.vtable_slots[v]`.
4. **Root/struct invariant:** Every value `struct` has `super_class == None` and `vtable_slots.is_empty()`.

*(Note: `HirClass` at `hir/nodes.rs:52-61` gains `super_class: Option<String>`, `vtable_slots: Vec<HirVtableSlot>`, and `HirFunction` / `ClassInfo` tracks `overridden_methods` and `declaring_class` so `build_type_layouts` in `mir/mod.rs:154-304` emits `super_class` and `vtable_slots` deterministically.)*

---

### 3. Static `TalqorTypeMeta` Vtable Layout and Uniform Virtual Dispatch ABI

#### 3.1 Preserving Frozen ADR 0013 §1.2 `TalqorTypeMeta` Layout

Milestone 4C keeps the exact `#[repr(C)] TalqorTypeMeta` memory layout frozen by ADR 0013 §1.2 and `runtime.rs:1746-1751`:

```text
#[repr(C)] TalqorTypeMeta (8-byte aligned, read-only static global per nominal class):
  +0                       type_id: i64
  +8                       num_slots: i64
  +16                      flags: i64
  +24                      vtable_len: i64              (= layout.vtable_slots.len() as i64)
  +32                      slot_tags: [i64; num_slots]
  +32 + 8 * num_slots      vtable_fn_ptrs: [usize; vtable_len]
```

- Legacy dynamic inline objects (`alloc_dynamic_tagged_object`, `runtime.rs:1901`) retain `vtable_len = 0`.
- Value `struct`s retain `vtable_len = 0` (methods are statically resolved, never virtual).
- Add a tiny read-only helper `meta_vtable_ptrs_ptr(meta: *const TalqorTypeMeta) -> *const usize` in `runtime.rs` alongside `meta_static_tags_ptr` (`runtime.rs:1784-1786`), computing `(meta as *const u8).add(TALQOR_TYPE_META_HEADER_BYTES + 8 * meta.num_slots.max(0) as usize) as *const usize` (used for diagnostics and unit tests; compiled virtual dispatch reads the pointer inline with zero runtime calls).
- **Root-to-leaf deterministic slot assignment:**
  1. If `C` has no `super_class`, `vtable` starts empty; otherwise clone `Base`'s `vtable` verbatim (`0..V_base`).
  2. For each instance method `m` declared directly on `C` (excluding `_init` and `@static`), sorted deterministically by declaration order:
     - If `m` overrides an existing slot `s` in `vtable`, replace `vtable[s].target_func = "C_m"` (preserving `s`, `method_name`, and `declaring_class`).
     - Otherwise append `MirVtableSlot { slot_idx: vtable.len(), method_name: m, target_func: "C_m", declaring_class: C }`.
  3. **Optional lean vtable trimming:** Methods that belong to a root class with zero subclasses *and* are never invoked virtually still remain in `vtable_slots` only if desired for reflection/debugging, OR may be kept unconditionally in 4C (simpler: a few extra `.rodata` pointers cost tens of bytes and keep `verify_type_layouts` trivial).

#### 3.2 Relocatable Function-Pointer Emission (Critical Backend Ordering Fix)

Currently, `build_type_meta_words(layout)` (`codegen/mod.rs:2333-2349`) emits a pure integer `Vec<i64>` with `vtable_len = 0`, and **both** backends declare `TalqorTypeMeta` **before** declaring user functions (`codegen/mod.rs:152-166` and `codegen/low_llvm.rs:84-87`). Raw integer bytes cannot carry relocatable function addresses under JIT, PIC, COFF, ELF, or ThinLTO.

Milestone 4C makes both backends emit genuinely relocatable vtables:

1. **Declare user functions BEFORE `TalqorTypeMeta`:**
   - In `codegen/mod.rs:150-167` (`compile_low_module`), move the `declare_low_function` loop ahead of `declare_type_metadata_layouts`.
   - In `codegen/low_llvm.rs:83-88` (`lower_low_module_in_context`), move `lowering.declare_user_functions(low_mod)` ahead of `lowering.declare_type_metadata(&low_mod.type_layouts)`.
2. **Cranelift (`codegen/mod.rs:190-217`):**
   - Set word `+24` (`vtable_len`) to `layout.vtable_slots.len() as i64` in `build_type_meta_words`.
   - Allocate `bytes` of size `(4 + num_slots + vtable_len) * 8` (zero-initializing the trailing `vtable_len` words).
   - After `desc.define(bytes.into_boxed_slice())`, for each `slot` in `&layout.vtable_slots`, resolve `func_id = self.compiled_funcs[&slot.target_func]`, call `let func_ref = self.module.declare_func_in_data(func_id, &mut desc)`, and invoke `desc.write_function_addr(((4 + num_slots + slot.slot_idx) * 8) as u32, func_ref)`. (Works identically in Cranelift JIT and AOT object emission.)
3. **LLVM 18 (`codegen/low_llvm.rs:256-278`):**
   - When `layout.vtable_slots.is_empty()`, keep the existing `[4 + num_slots x i64]` constant array unchanged.
   - When `!layout.vtable_slots.is_empty()`, construct an immutable 8-byte-aligned literal struct global `{ [4 + num_slots x i64], [vtable_len x ptr] }` whose second field holds each target `FunctionValue::as_global_value().as_pointer_value()` (using `Linkage::Internal`, `set_constant(true)`, `set_unnamed_addr(true)`, `set_alignment(8)`). Because both fields are arrays of 8-byte elements, field 1 starts at exact byte offset `32 + 8 * num_slots` on all 64-bit targets, and LLVM emits native PIC/COFF/ELF/Mach-O relocations cleanly under `-O2` and ThinLTO.
   - Any codegen unit test referencing `build_type_meta_words` continues to pass verbatim for non-inherited classes (`vtable_len == 0`), and new tests verify `vtable_len > 0` and live indirect dispatch on both Cranelift JIT and LLVM 18.

#### 3.3 IR Representation (`MidMIR` & `LowMIR`) and Dual-Backend Virtual Call Sequence

Add virtual dispatch cleanly as a first-class IR callee (mirroring `LowCallee::Closure` at `low.rs:607-611`, `low_clif.rs:1347-1379`, and `low_llvm.rs:1985-2020`):

- **`MirRValue` (`mir/mod.rs`):** Add `VirtualCall { receiver: MirOperand, base_class: String, vtable_slot: usize, args: Vec<MirOperand>, ret_ty: TyKind }` (where `args[0]` is `receiver` — matching the direct method convention so `self` sits at parameter index `0`!). Note: `sret` methods returning a value `struct` place `sret` at index `0` and `receiver` at index `1`, with `ret_ty == TyKind::Void`, matching `lower_method_call` (`mir/mod.rs:12171-12186`).
- **`MidRValue` (`mir/mid.rs:151-190`):** Add matching `VirtualCall { receiver: MidOperand, base_class: String, vtable_slot: usize, args: Vec<MidOperand>, arg_types: Vec<TyKind>, ret_ty: TyKind }` with effect `MidEffectKind::Unknown` (unless tightened to `Read`/`Write` by a closed-world CHA effect join over all possible overrides in `base_class`'s subtree!).
- **`LowCallee` (`mir/low.rs:607-611`):**
  ```rust
  pub enum LowCallee {
      Direct(String),
      Runtime(String),
      Closure(LowOperand),
      Virtual {
          receiver: LowOperand,
          base_class: String,
          vtable_slot: usize,
      },
  }
  ```
- **Exact lowered virtual dispatch sequence (zero C runtime calls, `LowMIR coverage = 100%`, `fallback = 0`):**
  Given `receiver_ptr` (non-null checked, branching to cold `talqor_null_obj_error` if `0` unless already proven non-null):
  ```c
  int64_t  raw_vt    = *(int64_t*)(receiver_ptr + 16);        // non-invariant load! (low 3 bits mutate under GC/weak)
  uintptr_t meta     = (uintptr_t)(raw_vt & ~7LL);            // HDR_VTABLE_PTR_MASK = !7 (MANDATORY!)
  int64_t  num_slots = *(int64_t*)(meta + 8);                 // immutable .rodata (!invariant.load)
  void*    fn_ptr    = *(void**)(meta + 32 + 8 * num_slots + 8 * vtable_slot); // immutable .rodata (!invariant.load)
  result             = ((FnSig)fn_ptr)(args...);              // Cranelift call_indirect / LLVM build_indirect_call
  ```
  - **Mandatory `HDR_VTABLE_PTR_MASK` (`& !7`):** Forgetting to mask bits 0–2 faults immediately on any object with `HDR_VTABLE_FLAG_ACYCLIC` (bit 2 under `br-*`), `HDR_VTABLE_FLAG_HAS_WEAK` (bit 1), or `HDR_VTABLE_FLAG_PURPLE` / `IN_WITNESS` (bit 0).
  - **TBAA / invariance rule (ADR 0014 §3.3):** The load of `[receiver_ptr + 16]` MUST **never** carry `!invariant.load` (low flag bits mutate across barriers and GC), while `[meta + 8]` and `[meta + 32 + 8*num_slots + 8*slot]` point into immutable `.rodata` and MAY carry `!invariant.load` + read-only TBAA tags so LLVM can LICM/CSE repeated virtual lookups on an invariant `self` inside loops.

#### 3.4 Uniform Vtable-Slot `CallAbi` Contract (ADR 0014 §4.2 Soundness)

When `low_prepare.rs` infers `CallAbi` (`argument_access`, `param_ownership`, `return_ownership`, `effects`) for direct functions, **two overrides sharing vtable slot `(DeclaringClass, vtable_slot)` can have different bodies** (e.g., `AbstractConstraint.add_to_graph` is an empty no-op while `ScaleConstraint.add_to_graph` stores `self` into four `Variable.constraints` lists!).

To prevent ABI or ownership-linearity mismatches across overrides:

1. Compute a **slot-level canonical `LowSignature`** for every vtable slot by joining (`⊔`) `CallAbi` across all implementations in the slot's closed-world override set (defaulting conservatively whenever an override is unanalyzed or missing):
   - Every pointer parameter `i` (including `self` at index `0`, or index `1` for `sret`) defaults to `ParamOwnership::Borrowed` with `ArgumentAccess` equal to the lattice join across all overrides (failing closed to `ArgumentAccess::Capture` if any override captures the parameter—e.g. `BinaryConstraint.add_to_graph` capturing `self` into `v1`/`v2`).
   - Pointer return values use `ReturnOwnership::Owned` (never `Fresh` unless *every* override returns `Fresh`!).
   - Scalar/void parameters and returns use `ParamOwnership::None` / `ReturnOwnership::None`.
   - Every `class` method that occupies a vtable slot **must** compile with its canonical slot-level entry ABI (so an indirect `Virtual` caller and every target `Sub_m` agree 100% on retain/release responsibilities!).
2. While `Sub_m` remains live (address-taken) in any live vtable slot, its compiled entry ABI (`ParamOwnership` and `ReturnOwnership`) **remains pinned** to that canonical slot-level ABI for **both** `Virtual` callers and non-inlined devirtualized `Direct("Sub_m")` callers (preventing double-free, use-after-free, or leaks from caller/callee disagreement such as `Borrowed` vs `Move`/`MoveUnique` or `Owned` vs `Fresh`).
   - Non-inlined devirtualized `Direct("Sub_m")` callers may still safely consume `Sub_m`'s sharper `ArgumentAccess` and `MidEffectKind` summaries (which do not alter the callee's entry retain/release convention).
   - Call sites inlined by `MidInliner` eliminate the call boundary and entry ABI entirely.
   - Specialized `ParamOwnership`/`ReturnOwnership` on `Sub_m` is allowed **only** when zero live `VirtualCall` sites can target the slot (or via a separate non-vtable clone).

---

### 4. Closed-World CHA and RTA Devirtualization in `MidMIR` / `LowMIR`

Because Talqor links whole modules into a single `MirModule` (`type_layouts` + all reachable `functions`), Milestone 4C adds a lightweight, sound **closed-world CHA/RTA devirtualization pass** running in `MidMIR` (`crates/talqor/src/mir/opt/devirt.rs`, invoked right before `mid_inline.rs` and `ownership_ssa.rs`):

1. **Class Hierarchy Analysis (CHA):** Build `subclasses: BTreeMap<String, Vec<String>>` from `MirTypeLayout.super_class` across `module.type_layouts`. For a `VirtualCall { base_class, vtable_slot, .. }`, let `cha_targets(base_class, vtable_slot)` be the deduplicated set of `layout.vtable_slots[vtable_slot].target_func` across `base_class` and all transitive subclasses in `subclasses`.
2. **Rapid Type Analysis (RTA):** Collect `instantiated: BTreeSet<String>` of all nominal classes constructed anywhere in the linked `MirModule` by scanning **every `MirFunction` body** (including `__main__`, closures, field default initializers, and default parameter expressions) as well as module `const` initializers for `NewObject` / `talqor_obj_alloc_meta` sites (not only `HirClass` constructors). **Fail-closed condition:** If any dynamic `talqor_obj_new` (erased `META_HAS_DYNAMIC_TAGS`) or external/FFI object-returning call can materialize an unknown class, disable RTA filtering (fall back to pure CHA!).
   - Let `live_targets(base_class, vtable_slot)` be the deduplicated set of `target_func` across `{ C in {base_class} ∪ transitive_subclasses(base_class) | C ∈ instantiated }`.
3. **Exact Devirtualization Rewrite:**
   - **Rule D1 (Receiver exact dynamic type):** If `strip_copy_aliases(receiver)` traces directly to a `talqor_obj_alloc_meta(C)` allocation (or, for a phi/merge node, every incoming value traces through `strip_copy_aliases` to an allocation of the exact same class `C`)—not merely being dominated by an allocation—rewrite `VirtualCall` unconditionally to `MidRValue::Call { func: C.vtable_slots[vtable_slot].target_func, ... }`.
   - **Rule D2 (Monomorphic CHA/RTA singleton):** If `live_targets(base_class, vtable_slot)` has cardinality **`1`** (say `{"Foo_m"}` — e.g., leaf class, non-overridden method like `AbstractConstraint.add_constraint` / `destroy_constraint` / `satisfy`, or a method where only one subclass is ever instantiated), rewrite `VirtualCall` to `MidRValue::Call { func: "Foo_m", ... }`. **Null-receiver guard preservation:** When `receiver` is not statically proven non-null, retain the explicit null check (`talqor_null_obj_error` trap), because a no-op override (e.g., `AbstractConstraint.execute() {}`) does not dereference `self` and would otherwise silently succeed on `null`.
   - **Rule D3 (Dead call / zero live targets):** Leave un-rewritten (unreachable unless receiver is `null`, which still triggers the null-receiver guard deterministically).
4. **Effect & Call-Graph Integration:**
   - Devirtualized calls become ordinary `MidRValue::Call` instructions, so `mid_inline.rs` immediately inlines small helpers (`AbstractConstraint.add_constraint`, `EditConstraint.is_input` when monomorphic), `ownership_ssa.rs` gets exact callee effects (while respecting §3.4's pinned slot-level `ParamOwnership`/`ReturnOwnership` ABI for non-inlined calls to still-live vtable methods), and `call_graph.rs` tracks direct edges accurately.
   - Residual polymorphic `VirtualCall` instructions (e.g., `plan[i].execute()` in `DeltaBlue` where both `EqualityConstraint` and `ScaleConstraint` are instantiated) stay `LowCallee::Virtual` with a conservative `MidEffectKind` equal to the join of `live_targets`'s effects (or `Unknown` if unanalyzed).
5. **Fixed-point interaction with `MidInliner`:** Running `devirt` -> `mid_inline` -> `devirt` (bounded to 2 iterations) lets an inlined `EditConstraint._init` / `StayConstraint._init` expose the exact subclass allocation site of `self` through `self.add_constraint(planner)`, devirtualizing even `self.is_input()` inside `recalculate()`!

---

### 5. Subtype-Aware `type_scc.rs`, `LowVerifier`, and SSCC Soundness

#### 5.1 One-Way `(v_Base, v_Sub)` Edges in `type_scc.rs`

Per ADR 0014 §1.3, extend `collect_layout_edges` in `crates/talqor/src/mir/opt/type_scc.rs:498-556`:

- For every `layout` with `super_class: Some(base_name)`:
  - If `base_name` is missing from `layouts` or has `META_HAS_DYNAMIC_TAGS`, add `(v_Sub, v_top)` (and if `base_name` exists, add `(v_Base, v_Sub)`).
  - Otherwise add the **single one-way directed edge `(v_Base, v_Sub)`** into `adj_sets`.

**Why one-way `(v_Base, v_Sub)` is both sound and sharp:**

1. **Soundness (Lemma 2.0 preserved):** Every strong heap slot of static type `Base` can hold a runtime instance of `Sub`, so adding `(v_Base, v_Sub)` ensures any strong path `u -> Base` has a corresponding graph path `v_u -> v_Base -> v_Sub` in `G_T`. Meanwhile, `Sub`'s `MirTypeLayout.fields` already contains all inherited prefix fields `0..K` from `Base`, so `collect_layout_edges` on `v_Sub` already emits every outgoing edge of `Base` (including any path back to `Base` or `u`!).
2. **Upward universal propagation:** If any subclass `Sub` has a `DynamicAny` field or reaches `v_top`, then `v_Base -> v_Sub -> v_top` forces `v_Base` into `SCC_ID_UNIVERSAL = 0` automatically (soundly accounting for a `Base`-typed slot holding a `Sub` instance at runtime).
3. **Sharp leaf precision:** If `Base` has a pure-scalar subclass `PlainSub : Base { x: int }` alongside a cyclic subclass `CycSub : Base { next: Base? }`, `Base` and `CycSub` correctly merge into a non-trivial cyclic SCC (`META_MAY_CYCLE` set), while `PlainSub` has no outgoing edge to `Base` and stays an acyclic `Leaf` (`META_MAY_CYCLE = 0`).
4. **`DeltaBlue` SCC outcome:**
   - `{AbstractConstraint, BinaryConstraint, UnaryConstraint, EditConstraint, StayConstraint, EqualityConstraint, ScaleConstraint, Variable, list[AbstractConstraint]}` form **one closed non-trivial SCC** disjoint from `SCC_ID_UNIVERSAL = 0`.
   - `Planner`, `DeltaBlue`, `list[Variable]`, and all enums (`StrengthSym`, `Direction`) remain **acyclic** (`META_MAY_CYCLE = 0` on heap classes `Planner` and `DeltaBlue`; `Strength` is a value `struct` stored inline as a scalar slot with no heap header or vtable; note `list[Variable]` reaches `Variable`'s cyclic SCC via one-way edge without joining it!).

**CRITICAL `DiffScc` soundness rule under one-way `(v_Base, v_Sub)` edges:**

Consider the valid 4C program:

```talqor
class Base { next: Sub? }
class Sub : Base {}
fn make_cycle(a: Base, b: Sub) { a.next = b }  // called with make_cycle(s, s)!
```

(And the 2-cycle variant: `class Base { f: Peer? }`, `class Sub : Base {}`, `class Peer { back: Sub? }`, calling `link(s, p)` with `link(a: Base, p: Peer)`.)

Under one-way `(v_Base, v_Sub)` edges, `G_T` contains `(v_Base, v_Sub)` and `(v_Sub, v_Sub)` with **no** edge `v_Sub -> v_Base`, so `SCC(Base) = {Base}` (`scc_id = 1, is_cyclic = false`) while `SCC(Sub) = {Sub}` (`scc_id = 2, is_cyclic = true`). Checking only the static receiver type `T_receiver = Base` accepts `DiffScc` (`false && true && 1 == 2` is `false`, and neither SCC is `SCC_ID_UNIVERSAL`), eliding the SSCC barrier on `a.next = b`. Calling `make_cycle(s, s)` then creates a self-cycle `s -> s` with `W = ∅`, leaking permanently and violating the SSCC DFVS invariant!

**Exact subtype-quantified `DiffScc` rule (preserves `PlainSub` `META_MAY_CYCLE = 0`):** Any runtime cycle formed by `u.f = v` (with $R' \le: T_{\mathrm{receiver}}$ and $V' \le: T_{\mathrm{value}} \le: T_f$) yields a path $v_{R'} \to v_{T_f} \rightsquigarrow v_{T_{\mathrm{value}}} \rightsquigarrow v_{V'} \rightsquigarrow v_{R'}$ in `G_T`, forcing $\mathrm{scc\_id}(R') = \mathrm{scc\_id}(T_{\mathrm{value}})$. Therefore, **both** `acyclic_witness.rs:480-509` and `LowVerifier` R2 (`low.rs:3357-3408`) **must reject `DiffScc`** unless `exp_val_scc != SCC_ID_UNIVERSAL` **and every subtype $R' \le: T_{\mathrm{receiver}}$** (including $T_{\mathrm{receiver}}$ itself; failing closed if `receiver`'s `source_ty` is missing/open) satisfies:

- `scc_id(R') != SCC_ID_UNIVERSAL`, AND
- `!(is_cyclic(R') && is_cyclic(T_value) && scc_id(R') == scc_id(T_value))`.

Because `G_T` itself remains one-way `(v_Base, v_Sub)` with no `(v_Sub, v_Base)` back-edge, `PlainSub` keeps `META_MAY_CYCLE = 0`, while `make_cycle(a, b)` is caught by `R' = Sub` (`is_cyclic(Sub) && is_cyclic(Sub) && scc_id(Sub) == scc_id(Sub)`) and `link(a, p)` is caught by `R' = Sub` sharing `Peer`'s cyclic SCC.

#### 5.2 Subtype-Aware `MayNotAliasReason::NullOrDisjointTypes`

In `crates/talqor/src/mir/low.rs:6841-6862` (and mirrored in `crates/talqor/src/mir/opt/acyclic_witness.rs:1496-1511`), replace:

```rust
(TyKind::Class(na), TyKind::Class(nb)) => na != nb,
```

with:

```rust
(TyKind::Class(na), TyKind::Class(nb)) => {
    !is_subtype_or_eq(na, nb, layouts) && !is_subtype_or_eq(nb, na, layouts)
}
```

where `is_subtype_or_eq(sub, sup, layouts)` returns `true` iff `sub == sup` or walking `layouts[cur].super_class` reaches `sup` (with a visited guard that returns `true`—failing closed to *not disjoint*—if a malformed/cyclic chain or missing ancestor is encountered, even though `verify_type_layouts` rejects such layouts upstream).

- `AbstractConstraint` vs `BinaryConstraint`: **NOT disjoint** (rejects `NullOrDisjointTypes` — prevents self-cycle bypass `c.next = c` via upcasted alias!).
- `BinaryConstraint` vs `UnaryConstraint`: **disjoint** (neither inherits from the other; single inheritance guarantees disjoint concrete instance sets!).
- `list[Base]` vs `list[Sub]`: **NOT disjoint** (conservatively fail-closed `false`, matching `crates/talqor/src/mir/low.rs:6859`, where `(TyKind::List(ea), TyKind::List(eb)) => concrete_types_disjoint(ea, eb, layouts)` returns `false` once `(TyKind::Class(Base), TyKind::Class(Sub))` returns `false`; unrelated sibling lists such as `list[BinaryConstraint]` vs `list[UnaryConstraint]` remain disjoint, and `list[any]` stays excluded by `is_open_scc_type`).

#### 5.3 Leaf Consistency and `LowVerifier` Rules R1–R10

1. **`ty_is_leaf` consistency (`low.rs:5929` and `acyclic_witness.rs:860`):** Currently, checking `(layout.flags & META_MAY_CYCLE) == 0` and inspecting only `layout.fields` could misclassify a fieldless `Base` class as `Leaf` even when a subclass `Sub : Base` carries a non-leaf strong pointer field (`other: Other?`). Both `LowVerifier::ty_is_leaf` and `acyclic_witness::ty_is_leaf` must delegate to `TypeSccGraph::is_leaf_ty` (so `v_Base -> v_Sub -> v_Other` makes `Base` non-`Leaf` consistently everywhere).
2. **`LowVerifier` validation of `LowCallee::Virtual`:**
   - **R1 / signature check:** Verify `receiver` has `LowType::Pointer(LowPointerKind::Object)`, `base_class` exists in `type_layouts` and `!is_structure`, `vtable_slot < base_layout.vtable_slots.len()`, `args` contains `receiver` at the exact receiver index (`0`, or `1` when `sret` is present), and `abi` matches the canonical slot-level `LowSignature` (including `ParamOwnership`/`ReturnOwnership` linearity under R8).
   - **Subtype check:** Verify `receiver`'s `source_ty` (when present) is `Object` or a subtype of `base_class` (unwrapping `Nullable`).
   - **Effect & ownership check (`ownership_ssa.rs`):** For `LowCallee::Virtual`, apply the canonical slot-level `param_ownership`/`argument_access` to all arguments (demoting captured arguments to `Shared` before subsequent stores so Guardrail A remains airtight).
   - **R2 (`DiffScc`):** Enforce the subtype-quantified `DiffScc` rule from §5.1 in both `acyclic_witness.rs:480-509` and `LowVerifier` R2 (`low.rs:3357-3408`): reject `DiffScc` unless `exp_val_scc != SCC_ID_UNIVERSAL` and **every** subtype $R' \le: T_{\mathrm{receiver}}$ satisfies `scc_id(R') != SCC_ID_UNIVERSAL` and `!(is_cyclic(R') && is_cyclic(T_value) && scc_id(R') == scc_id(T_value))`.
   - **R9 / R10 unchanged:** Inherited field accesses still use verified fixed offsets `0..K` inside `0..N` and remain subject to `acyclic_witness` (R1–R9) and bounds checks (R10).
3. **GC / `weak` flag orthogonality:** Both `br-*` (`PURPLE | HAS_WEAK | ACYCLIC`) and `sscc` (`IN_WITNESS | HAS_WEAK | IN_COMPRESSED_SCC`) live exclusively in bits 0–2 of `vtable_ptr`. Virtual dispatch masks `& !7`, so zero conflict exists with Bacon-Rajan, `weak`, or SSCC.

---

### 6. `DeltaBlue` End-to-End Walkthrough & Tooling Sync

Tracing `bench/awfy/talqor/deltablue.tq` (`inner=1200, batch=5 -> true`) through the complete Milestone 4C stack:

- **Class hierarchy (3 levels):** `AbstractConstraint` (root, 1 inline `Strength` slot: `strength`, 14 vtable methods: 11 virtual hooks + 3 template methods `add_constraint`, `destroy_constraint`, `satisfy`) -> `BinaryConstraint` (4 slots, overrides 9), `UnaryConstraint` (3 slots, overrides 7) -> `EditConstraint` (3 slots, overrides `is_input`), `StayConstraint` (3 slots, overrides 0), `EqualityConstraint` (4 slots, overrides `execute`), `ScaleConstraint` (6 slots, overrides 6). `Strength` is a value `struct` (inline 1-slot scalar, zero heap allocation or vtable, statically dispatched methods `same_as`, `stronger`, `weaker`, `weakest`).
- **Zero-cost polymorphism:** `Variable.constraints: list[AbstractConstraint]`, `Variable.determined_by: AbstractConstraint?`, `plan: list[AbstractConstraint]`, and `self.v1.add_constraint(self)` store raw 8-byte pointers with zero boxing and zero offset thunks.
- **Subtype identity:** `self.constraints[i] != c` (`deltablue.tq:76`) and `self.determined_by == c` (`deltablue.tq:81`) compile to single `icmp ne` / `icmp eq` instructions.
- **Constructor delegation & virtual init:** Root-to-leaf field defaults across `0..K+M` run before `_init` (`mir/mod.rs:8951-8976`), and `super._init(...)` lowers to direct body-only calls (`BinaryConstraint_init -> AbstractConstraint_init`, `ScaleConstraint_init -> BinaryConstraint_init`, without re-running base defaults). Per `#85`, `UnaryConstraint._init` no longer takes `planner` or calls `add_constraint`; leaf constructors `EditConstraint._init` (`deltablue.tq:285`), `StayConstraint._init` (`deltablue.tq:294`), `EqualityConstraint._init` (`deltablue.tq:301`), and `ScaleConstraint._init` (`deltablue.tq:321`) call `self.add_constraint(planner)` after setting their own fields (`self.scale`/`self.offset` on `ScaleConstraint`).
- **CHA/RTA devirtualization wins:**
  - `Strength.{same_as, stronger, weaker, weakest}` are statically dispatched value-`struct` methods (no vtable); `Variable.{add_constraint, remove_constraint}`, `Planner.*`, and `DeltaBlue.*` are classes with zero subclasses -> **100% direct + eligible for `MidInliner`**.
  - `AbstractConstraint.{add_constraint, destroy_constraint, satisfy}` are never overridden -> **100% direct + eligible for `MidInliner`**.
  - `EditConstraint.is_input()` / `StayConstraint` calls on freshly allocated receivers (Rule D1, via `strip_copy_aliases`) and `choose_method` / `mark_unsatisfied` / `get_output` inside `BinaryConstraint` / `UnaryConstraint` methods devirtualize whenever `live_targets` collapses to 1 (retaining null-receiver guards when non-nullness is unproven).
  - Polymorphic loop calls (`plan[i].execute()`, `c.recalculate()`, `c.get_output()`) use inline `LowCallee::Virtual` (`mask & !7`, load `num_slots`, load `vtable_fn_ptrs[slot]`, indirect call) — **zero C runtime calls**.
- **Cycle safety:** `type_scc.rs` merges `{AbstractConstraint, BinaryConstraint, UnaryConstraint, EditConstraint, StayConstraint, EqualityConstraint, ScaleConstraint, Variable, list[AbstractConstraint]}` into one closed non-universal SCC (reclaimed cleanly by SSCC or `br-*`), while `Planner` and `DeltaBlue` stay `META_MAY_CYCLE = 0` (`Strength` is an inline value `struct`).
- **Tooling & Spec Sync:** Update `docs/spec/grammar.md`, `docs/spec/semantics.md`, `crates/talqor-cli/src/{pretty.rs,lsp.rs,symbols.rs,doc_tool.rs}`, and `tools/tree-sitter-talqor/grammar.js` for `class Sub : Base`, `override`, and `super.m(...)`.

---

## Consequences

### Good

- **Zero object-header or ADR 0013 layout breakage:** Reuses the exact `TalqorObjectHeader::vtable_ptr` (`+16`) and `TalqorTypeMeta` (`+24 vtable_len`, `+32 + 8*num_slots vtable_fn_ptrs`) ABI reserved in ADR 0013 §1.2, requiring zero changes to `talqor_obj_alloc_meta`, slab allocation, `weak`, or SSCC header bits.
- **Zero-cost single inheritance & fast dispatch:** Prefix slot layout yields zero-instruction upcasts and unadjusted `self` pointers; static vtables compile virtual calls to 4 machine instructions + indirect call with no hash/name lookup or runtime helper calls.
- **Whole-program speed via CHA/RTA:** Monomorphic and unoverridden methods devirtualize directly to `MidRValue::Call` / `LowCallee::Direct`, unlocking sharper `ArgumentAccess`/`MidEffectKind`, `MidInliner` inlining, and specialized `ParamOwnership`/`ReturnOwnership` once zero live `VirtualCall` sites target the slot.
- **Soundness across ARC, `LowVerifier`, and SSCC:** One-way `(v_Base, v_Sub)` edges, subtype-aware `NullOrDisjointTypes`, `TypeSccGraph::is_leaf_ty`, and canonical slot-level `CallAbi` eliminate subtle aliasing, cycle-leak, and ownership-linearity hazards by construction.
- **Unlocks `DeltaBlue` (14/14 AWFY macrobenchmarks):** Maintains `LowMIR coverage = 100%` and `Semantic MIR fallback = 0` on both Cranelift and LLVM 18.

### Costs

- **One dependent load for `num_slots` per un-devirtualized virtual call:** Keeping `slot_tags` before `vtable_fn_ptrs` (preserving ADR 0013 §1.2 verbatim) loads `[meta + 8]` before indexing `[meta + 32 + 8*num_slots + 8*slot]`. Both reside in the same 64-byte cache line for classes with `<= 4` fields, and CHA/RTA eliminates most hot calls.
- **Conservative canonical slot `CallAbi` for polymorphic slots:** Overrides sharing a vtable slot must agree on a single joined `CallAbi`, leaving un-devirtualized polymorphic calls conservatively `Borrowed`/`Capture` when any override captures `self` or an argument.
- **Compile-time whole-module assumption for RTA:** Dynamic `talqor_obj_new` or opaque external class producers disable RTA pruning cleanly (falling back to CHA); cross-library separate compilation requires serialized vtable/CHA summaries (deferred).

---

## Rejected Alternatives

- **Multiple inheritance or mixins:** Rejected because multiple base classes require secondary vtable pointers, `this`-pointer adjustment thunks, diamond-layout rules, and break single-pointer identity `==`/`!=` and prefix slot layout.
- **Moving `vtable_fn_ptrs` ahead of `slot_tags` in `TalqorTypeMeta`:** Rejected for Milestone 4C because it breaks frozen ADR 0013 §1.2, `meta_static_tags_ptr` (`runtime.rs:1784`), and existing unit tests (`runtime.rs:11528-11539`, `codegen/mod.rs:6196-6217`). May be revisited in v1.9 only if profiling shows the cached `+8` load matters.
- **Covariant `list[Sub] -> list[Base]`:** Rejected because mutable `list[T]` covariance allows inserting an incompatible sibling subclass through a `list[Base]` alias, violating static type safety.
- **Implicit method overriding without `override`:** Rejected because silent typo/signature bugs undermine AI one-shot reliability; requiring explicit `override` (with exact signature checks) catches mistakes at compile time with zero token bloat.
- **Inheritance on value `struct`s:** Rejected because headerless stack-inline `struct`s have no `vtable_ptr` and pass by value (slicing semantics).
- **Mutable runtime `ClassId -> Vtable` hash map:** Rejected because it breaks lock-free concurrent JIT tests, adds indirection, and defeats LLVM ThinLTO constant folding.
- **Speculative polymorphic inline caches (PICs) in Milestone 4C:** Rejected as premature complexity before measuring post-CHA/RTA residual virtual-call overhead on `DeltaBlue`.

---

## Open Questions (deferred)

1. **`abstract class` / abstract methods and `interface` (trait) dispatch:** Pure virtual contracts and multi-interface fat-pointer/itable dispatch (post-v1.8).
2. **Checked runtime downcasts (`is` / `as`):** Type-tag / subtype-table range checks (`Cohen` / display-array subclass numbering in `TalqorTypeMeta`) once needed beyond `enum`/`match` (post-v1.8).
3. **Speculative devirtualization / guarded PICs:** Guarding `raw_vt == &Sub_meta` for bimorphic hot sites (`plan[i].execute()` in `DeltaBlue`) if profiling shows residual indirect-call cost relative to `Clang -O2`.
4. **Separate-compilation vtable & CHA summaries:** Exporting `super_class`, `vtable_slots`, and instantiated-class sets in module interfaces when linking precompiled `.tq` libraries.
5. **Fixed-offset `vtable_fn_ptrs` header layout:** Evaluating whether relocating `vtable_len`/`vtable_fn_ptrs` before `slot_tags` pays off measurably in v1.9 benchmarks.

---

## Surgical Milestone 4C Implementation Checklist

| Layer | File & Lines | Required Change |
|---|---|---|
| Spec | `docs/spec/grammar.md`, `docs/spec/semantics.md` | Document `class Sub : Base`, contextual `override`, `super.m(...)` / `super._init(...)`, prefix layout, invariance of `list[T]`, subtype `==`/`!=`, and dynamic dispatch during `_init`. |
| AST | `crates/talqor/src/ast/mod.rs:168-179` | Add `super_class: Option<Spanned<String>>` to `ClassDecl`; add `is_override: bool` to `FunctionDecl` (or `ClassMember::Method` wrapper). |
| Parser | `crates/talqor/src/parser/mod.rs:815-931` | Parse optional `: BaseIdent` in `parse_class_decl` (`L910-931`); reject `: Base` in `parse_structure_decl` (`L933-954`) with clear diagnostic; parse contextual `"override"` before `fn`/`def func`/`async` in `parse_type_body_members` (`L815-906`, mirroring `"private"`). |
| HIR Nodes | `crates/talqor/src/hir/nodes.rs:52-61, 234-240, 517-520` | Add `super_class: Option<String>` and `vtable_slots: Vec<HirVtableSlot>` to `HirClass` / `ClassInfo`; add `VirtualCall` metadata or `HirExpr::VirtualMethodCall` + `declaring_class` / `vtable_slot`. |
| HIR Lowering | `crates/talqor/src/hir/lower.rs:1025-1048, 2130-2210, 2523-2636, 6134-6310, 7042-7110, 7767-7805, 8010-8031` | Record `super_class` in Pass 1 (`pre_register_class_name` / `register_class`), validate non-struct/acyclic inheritance, flatten inherited prefix fields `0..K`, reject field shadowing, enforce `override` rules & invariant signatures, assign deterministic `vtable_slots`, resolve `super.m(...)` / `super._init(...)` statically to direct ancestor calls (body-only for `super._init` since `mir/mod.rs:8951-8976` initializes all `0..K+M` defaults root-to-leaf before `_init`), add `is_subtype_or_eq` for `is_assignable_to` (`L7767`, keeping `list[T]` invariant!) / `coerce_expr_to` (`L7799`) / `are_equality_comparable` (`L8010`), emit virtual dispatch on non-static non-`super` instance method calls on classes with subclasses (or direct calls when leaf/unoverridden), and enforce `private` against declaring class. |
| HIR Modules | `crates/talqor/src/hir/modules.rs:89-95` | Transitively enqueue `super_class` ancestors (and their field/vtable types) when importing a derived `class`. |
| Runtime | `crates/talqor/src/runtime.rs:1746-1786, 1901` | Add `meta_vtable_ptrs_ptr(meta)` helper right below `meta_static_tags_ptr` (`L1784-1786`); leave `TalqorTypeMeta` header and `alloc_dynamic_tagged_object` (`vtable_len = 0`) unchanged. |
| MIR Layout | `crates/talqor/src/mir/mod.rs:52-62, 154-304, 5392-5440, 12137-12220` | Add `MirVtableSlot`, `super_class`, and `vtable_slots` to `MirTypeLayout`; copy `super_class` and `vtable_slots` in `build_type_layouts`; add `MirRValue::VirtualCall` and lower `HirExpr::VirtualMethodCall` (incl. `sret` placement). |
| Type SCC | `crates/talqor/src/mir/opt/type_scc.rs:498-556` | Add one-way `(v_Base, v_Sub)` edges (and `(v_Sub, v_top)` if `Base` missing or `META_HAS_DYNAMIC_TAGS`). Add unit tests verifying `DeltaBlue` forms one closed non-universal SCC while `Planner`/`DeltaBlue`/pure-scalar subclasses remain `META_MAY_CYCLE = 0` (`Strength` is a value `struct`). |
| MidMIR & Opt | `crates/talqor/src/mir/mid.rs:151-190`, new `mir/opt/devirt.rs`, `mir/opt/call_graph.rs`, `mir/opt/mid_inline.rs`, `mir/opt/ownership_ssa.rs` | Add `MidRValue::VirtualCall`; implement closed-world CHA/RTA devirtualization (`D1` exact `strip_copy_aliases` / phi-all-exact alloc receiver, `D2` singleton `live_targets` preserving null-receiver guard when non-nullness is unproven, whole-`MirModule` RTA scan over all `MirFunction` bodies + `const`s, fail-closed if `talqor_obj_new` present); run `devirt -> mid_inline -> devirt`; keep `ParamOwnership`/`ReturnOwnership` pinned to canonical slot-level ABI while live in any vtable slot (allowing sharper `ArgumentAccess`/`MidEffectKind` on direct non-inlined callers). |
| LowMIR & Verifier | `crates/talqor/src/mir/low.rs:607-611, 1723-1956, 3357-3408, 3674-3703, 5929-5965, 6841-6862`, `mir/opt/acyclic_witness.rs:480-509, 860-896, 1496-1511`, `mir/low_prepare.rs` | Add `LowCallee::Virtual { receiver, base_class, vtable_slot }`; verify `super_class`/prefix/`vtable_slots` in `verify_type_layouts`; enforce subtype-quantified `DiffScc` in both `acyclic_witness.rs:480-509` and `LowVerifier` R2 (`low.rs:3357-3408`) over all $R' \le: T_{\mathrm{receiver}}$; enforce subtype-aware `concrete_types_disjoint` (preventing `AbstractConstraint` vs `BinaryConstraint` false disjointness while keeping `list[Base]` vs `list[Sub]` fail-closed `false` per `low.rs:6859`); delegate `ty_is_leaf` to `TypeSccGraph::is_leaf_ty`; validate `LowCallee::Virtual` receiver subtype, slot bounds, and pinned canonical slot-level `CallAbi` (R1–R10). |
| Cranelift Backend | `crates/talqor/src/codegen/mod.rs:150-217, 2333-2349`, `crates/talqor/src/codegen/low_clif.rs:1347-1379` | Declare `compiled_funcs` **before** `declare_type_metadata_layouts`; set `vtable_len` word in `build_type_meta_words` and patch entries via `desc.write_function_addr`; emit inline `LowCallee::Virtual` (null check, `& !7` mask, load `num_slots`, load `vtable_fn_ptrs[slot]`, `call_indirect`). |
| LLVM 18 Backend | `crates/talqor/src/codegen/low_llvm.rs:83-91, 256-278, 1985-2020` | Call `declare_user_functions` **before** `declare_type_metadata`; emit `{ [4 + num_slots x i64], [vtable_len x ptr] }` literal struct constant when `vtable_len > 0` (preserving `[N x i64]` when `0`); emit inline `LowCallee::Virtual` with non-invariant `vtable_ptr` load, `& !7` mask, invariant `num_slots` + fn ptr loads, and `build_indirect_call`. |
| CLI & Tree-Sitter | `crates/talqor-cli/src/{pretty.rs:329-339,1240-1254, lsp.rs:514-635, symbols.rs:94-108, doc_tool.rs:278-288}`, `tools/tree-sitter-talqor/grammar.js:182-187` | Format/index/document `: Base`, `override`, and `super`; update `class_declaration` grammar rule + corpus tests. |
| Verification | `cargo test --workspace --features llvm`, `bench/awfy/talqor/deltablue.tq` | Positive/negative compiler tests (`struct` inherit, cycles, shadowing, missing/spurious/mismatched `override`, `list` invariance, `super._init`, dynamic dispatch in `_init`, subtype `==`/`!=`, GC/weak bit-mask safety, `make_cycle(a: Base, b: Sub)` + 2-cycle `DiffScc` rejection, `NullOrDisjointTypes` rejection on `Base` vs `Sub` and `list[Base]` vs `list[Sub]`, mixed virtual + non-inlined direct canonical ownership ABI, CHA/RTA devirt + null-guard assertions, `LowMIR coverage = 100%`, `fallback = 0`); execute `deltablue.tq` (`inner=1200, batch=5 -> true`) on both Cranelift and LLVM 18. |

---

## References

- `docs/adr/0013-fixed-object-layout-and-typed-arrays.md` (§1.2 `TalqorTypeMeta`, §4.2 `class` identity `==`/`!=`, §5.1 `weak`)
- `docs/adr/0014-unified-ownership-and-sscc.md` (§1.3 `(v_Base, v_Sub)` in `G_T`, §3.2 `NullOrDisjointTypes`, §3.3 `vtable_ptr` low bits & TBAA, §4.2 `CallAbi`)
- `bench/awfy/talqor/deltablue.tq`
- `crates/talqor/src/runtime.rs` (`TalqorTypeMeta`, `HDR_VTABLE_PTR_MASK`, `meta_static_tags_ptr`)
- `crates/talqor/src/mir/opt/type_scc.rs`
- `crates/talqor/src/mir/low.rs`, `crates/talqor/src/codegen/mod.rs`, `crates/talqor/src/codegen/low_clif.rs`, `crates/talqor/src/codegen/low_llvm.rs`
