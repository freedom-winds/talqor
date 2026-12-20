# ADR 0014: Unified Ownership SSA, Store-Side Cycle Collection (SSCC), and Verified MidMIR/LowMIR Contract

- Status: Accepted (Normative Formal Proof Synced 2026-12-19 — Milestone 4.0b; Phase 5A v1.1, Phase 6A v1.2 @ `8e880a6`, & Phase 6B/6C v1.3 Synced 2026-12-20 — see `formal/sscc/SPEC.md`)
- Classification: v1.8-core
- Date: 2026-12-17 (Updated 2026-12-19, 2026-12-20)

## Context

Phases 1 and 2 of Talqor v1.8 (ADR 0012 and ADR 0013, completed at `main` `b5872a7` / `02f21dc`) delivered progressive short syntax, a thread-safe Typed HIR, contiguous single-allocation `#[repr(C)]` `class` objects backed by static `TalqorTypeMeta`, headerless stack-inline true-value `struct`s, unboxed contiguous typed arrays `list[T]`, cross-module `const`, pointer-identity `==`/`!=`, $O(1)$ `str` byte primitives, and dual-insurance ARC cycle safety pairing `weak` nullable references with a synchronous 3-phase Bacon-Rajan trial-deletion collector (`GC_PURPLE_THRESHOLD = 4096`).

Across the 9 *Are We Fast Yet?* (AWFY) microbenchmarks, Phase 2D narrowed the gap against same-LLVM-18 `Clang -O2` from `14.80x` to `1.81x` (5-lane official baseline; `1.68x` in the 7-language / 10-runtime session, `47.5x` faster than CPython, ahead of Node.js v20 V8 at `1.93x`), while keeping core `o200k_base` token count at `4,408` (`0.730x` C++), standalone LLVM binary size at `242 KB`, idle RSS at `5.2 MB`, and `Storage x60` RSS flat at `5.8 MB`. However, empirical profiling with `--runtime-counters-json`, codebase auditing, and the Phase 2D Kill-Switch #2 experiment exposed **three distinct, independent bottlenecks** that prevent Talqor from reaching `<= 1.05x Clang -O2` (ideal `<= 0.95x`) and scaling cleanly to large ($N = 10^4\text{--}10^6$) recursive mutable object graphs:

1. **Layer 1 — Dynamic `TalqorList` allocation overhead, missing `TAG_LIST` inline release, and system `malloc`:** In `Storage` (`3.34x–4.19x` Clang), every dynamic tree node (`talqor_list_fill_dynamic(TAG_NONE, 0, n)`) performs **2 separate heap allocations** (96 B `Box<TalqorList>` + `data: Vec<i64>`, plus 3 allocations in `talqor_list_with_capacity` due to `tags: Vec<i64>`) along with `LIVE_LIST_PTRS` TLS `HashSet` insert/lookup/remove traffic (`~137 B/node`, `54,626` allocations at `batch=10`). Simultaneously, `codegen/llvm.rs` emits an inline fast decrement only for `TAG_OBJECT`, sending every `TAG_LIST` release through `talqor_arc_release`, and Windows default `malloc`/`free` dominates short-lived small-object churn.
2. **Layer 2 — Missing cross-function `Move`/`Borrowed` ABI, fragmented IR pipeline, and latent `ownership_ssa.rs` gaps:** In `Towers` (`4.61x–4.95x` Clang), `batch=10` executes **`488,356` `arc_release_calls` and `82,050` `arc_retain_calls`** for just 14 `Disk` objects—`talqor_gc_collect()` *never fires* (`14 << 4096`). The root cause is conservative retain/release traffic across function boundaries (ADR 0011 default borrowed-parameter + entry-retain + exit-release ABI) and lack of cross-block SROA / stack promotion. Meanwhile, `MidMIR` (`crates/talqor/src/mir/mid.rs`) and `LowMIR` (`crates/talqor/src/mir/low.rs`) only verify and round-trip pure scalar functions back to `MirFunction` (because `LowType::from_tykind` erases `Class(_)`, `List(_)`, `Nullable(_)`, and `Any` to `I64`, and `ScalarSsaFunction` excludes pointers), leaving pointer-bearing code on legacy `Semantic MIR` fallback.
3. **Layer 3 — Decrement-side Bacon-Rajan false-positive cliff on large acyclic mutable graphs:** Kill-Switch #2 measured a single read-only iterative traversal (explicit `list[Node?]` work stack generating transient `rc: 2 -> 1`) over a purely acyclic mutable binary tree (`class Node { val: int; left: Node?; right: Node? }`):
   - `depth=12` (`4,095` nodes): `0 ms` (`< 200 ns/node`)
   - `depth=13` (`8,191` nodes): `17 ms` (`~2,075 ns/node`)
   - `depth=14` (`16,383` nodes): `44 ms` (`~2,686 ns/node`)
   - `depth=15` (`32,767` nodes): `113 ms` (`~3,449 ns/node`)
   - `depth=16` (`65,535` nodes): `271 ms` (`~4,135 ns/node`, `>99%` false-positive scanning)
   Because Bacon-Rajan buffers candidates on every non-zero `decref` (`rc > 1 -> rc - 1 >= 1`) and filters only at coarse type-level `META_MAY_CYCLE`, traversing any large cycle-capable-but-acyclic structure repeatedly triggers whole-graph trial deletion. In addition, the inline `TAG_OBJECT` `decref` fast path must load `vtable_ptr` (`+16`) and mask against `HDR_VTABLE_FAST_DEC_MASK = HDR_VTABLE_FLAG_PURPLE | HDR_VTABLE_FLAG_ACYCLIC` (`5`).

**Architectural attribution and thesis.** SSCC does *not* fix `Towers` or `Storage` on its own; rather, Phase 3 cleanly isolates **Layer 1** (compact `TalqorList`, `TAG_LIST` inline release, bounded thread-local slab allocator) from a **single unified ownership-and-reachability fixed-point analysis** over persistent SSA `MidMIR` (with explicit `MidEffectFlow` tokens) that simultaneously drives **Layer 2** (cross-function `Move`/`Borrowed` calling conventions, redundant ARC elimination, cross-block SROA) and **Layer 3** (**Store-Side Cycle Collection (SSCC)** with machine-checked `LowProofKind::AcyclicStoreWitness` write-barrier elision). All three layers remain independently toggleable inside the same compiler alongside both fixed-threshold and adaptive Bacon-Rajan baselines (`br-fixed` and `br-adaptive`).

**Scope boundary.** Consistent with ADR 0011 and `docs/spec/semantics.md`, this ADR specifies Talqor's **single-threaded** deterministic execution model (no Talqor heap objects cross OS threads in v1.8; `std::thread::spawn` in `runtime.rs` carries only internal `Arc<Mutex<TalqorIoReadLineState>>`). Concurrent/multi-threaded SSCC is explicitly deferred. User-visible language semantics (`weak`, `gc_collect() -> int`, `class` vs `struct`, `list[T]`) remain unchanged.

---

## Decision

### 1. Unified Product State Lattice and Closed-World Strong Type-Graph SCCs

```mermaid
flowchart LR
    M["MidMIR (SSA + MidEffectFlow tokens)"] --> TG["Closed-World Strong Type Graph G_T (Tarjan SCC, excl. SLOT_TAG_WEAK)"]
    M --> UA["Unified Product Analysis: O x R (flow-sensitive over MidEffectId)"]
    TG --> UA
    UA --> L2["Layer 2: CallAbi (Move/MoveUnique/Borrowed) + ARC Elim + SROA"]
    UA --> L3["Layer 3: LowProofKind::AcyclicStoreWitness (DiffScc/FreshDisjoint/UniqueOwnedDisjoint/LeafVal)"]
    L2 --> LV["LowVerifier (machine-checked linearity, Guardrails A/B, bounds)"]
    L3 --> LV
    LV --> DEC["Pure Acyclic decref (if rc > 1 { rc -= 1 } else { slow_free })"]
    LV --> WB["Residual Unproved Stores -> S_new / S_old Witnesses (Guardrail C)"]
```

#### 1.1 Concrete ARC Accounting Model, Safe Points, and Micro-Step Atomicity

*(Normative formalization frozen in `formal/sscc/SPEC.md` §1–§2.)*

Let a concrete runtime **safe-point state** (strictly between atomic mutator/collector macro-steps) be $\sigma = (H, R, W_{\text{CB}}, S^{\text{new}}, S^{\text{old}}, \text{alloc\_ctr})$, where $H$ maps live heap addresses $o$ to `(ty, rc, immortal, slots, has_weak, in_witness)`, $R$ is the multiset of **owning** strong root references (owning stack/register locals, owning temporaries, and module globals), $W_{\text{CB}}$ maps live `WeakControlBlock`s to `(target, weak_count)`, $S^{\text{new}} \cap S^{\text{old}} = \emptyset$ are disjoint witness sets ($W(\sigma) := S^{\text{new}} \cup S^{\text{old}}$), and $\text{alloc\_ctr}$ tracks cycle-capable allocations while $S^{\text{old}} \neq \emptyset$. For every non-immortal live $o \in V_{\text{arc}}(\sigma)$:

- $\text{in\_deg}_{\text{heap}}(o) = \deg^-_{\text{heap}}(o)$ is the number of **strong** (non-`SLOT_TAG_WEAK`) heap slots across all live heap allocations in $H$ currently storing $o$;
- $\text{out\_deg}_{\text{heap}}(o) = \deg^+_{\text{heap}}(o)$ is the number of strong heap slots inside $o$ currently storing a non-null heap address $v \in \text{dom}(H)$;
- $\text{in\_deg}_{\text{root}}(o) = \deg^-_{\text{root}}(o)$ is the multiplicity of $o$ in $R$.

Non-owning `Borrowed` handles do **not** appear in $R$ and do **not** increment $\text{rc}(o)$. At every safe point $\sigma$, every non-immortal live object satisfies the **Fundamental ARC Accounting Invariant**:

$$\text{rc}(o) = \deg^-_{\text{heap}}(o) + \deg^-_{\text{root}}(o).$$

**`StoreCopy` vs. `StoreMove` split, receiver anchoring, and atomic intra-transition micro-steps (2026-12-19 Revision ② & ③; Phase 6A E4 Sync):** Strong heap stores are formally split into two distinct small-step transitions (`formal/sscc/SPEC.md` §2.1–§2.4), both carrying the explicit **external-root receiver anchoring precondition** preventing $\mu_4$ (`CascadeRelease` of $z_{\text{old}}$) from transitively freeing $u$ before $\mu_5$ (either $u \in \text{Reach}_{G_3}(\text{supp}(R'))$ along a path independent of the overwritten edge $(u, s, z_{\text{old}})$ [and consumed root $R(y)$ for `StoreMove`], or $y = u$ in `StoreMove(u, s, u)` via the newly written self-edge $(u, s, u)$; enforced at runtime by caller root retention, R8c borrow anchoring, and `INLINE_MUT_PINNED_ROOTS`):
- **`StoreCopy(u, s, y)`** (`retain_new == 1`): keeps $R' = R$ unchanged, retains $y$ at $\mu_1$, overwrites slot $(u, s) \leftarrow y$ at $\mu_3$, cascade-releases $z_{\text{old}}$ at $\mu_4$ (preserving $u \in V(\sigma')$ by receiver anchoring), and runs the witness barrier on $u$ at $\mu_5$.
- **`StoreMove(u, s, y)`** (`retain_new == 0`): requires $y = \text{null}$ or an owning root occurrence $y \in R$ (enforced by `LowVerifier` R8), consumes one root $R' = R \setminus \{y\}$ at $\mu_1$ without retaining ($\Delta\text{rc} = 0$, trading $-1$ root degree for $+1$ heap degree; on null/OOB receiver, releases moved $y$ immediately), overwrites $(u, s) \leftarrow y$ at $\mu_3$, cascade-releases $z_{\text{old}}$ at $\mu_4$ (safe even on self-overwrite $y = z_{\text{old}}$ because $y \in R \land (u, s, y) \in E_{\text{heap}} \implies \text{rc}(y) \ge 2$, and preserving $u \in V(\sigma')$ by receiver anchoring), and runs $\mu_5$.

Intermediate micro-states between $\mu_1$ (retain/consume), $\mu_2$ (load-old), $\mu_3$ (overwrite-slot), $\mu_4$ (release-old), and $\mu_5$ (witness-barrier) transiently violate ARC accounting (between $\mu_1$ and $\mu_4$) or FVS coverage (between $\mu_3$ and $\mu_5$). Under the **Safe-Point Atomicity Axiom** (`formal/sscc/SPEC.md` §2.1), GC (`MinorGC`/`MajorGC`) is strictly prohibited from observing any intermediate micro-state between $\mu_1$ and $\mu_5$, enforced in Phase 5A via the explicit macro-step deferred gate `GC_DEFER_DEPTH + PENDING_GC_KIND (None | Minor | Major)` flushing strictly at outermost safe points after $\mu_5$ and full $\mathrm{WF}(\sigma')$ restoration (experimental `--sscc-compress-scc` is explicitly excluded from Base A1/DFVS guarantees — see `SPEC.md` §2.1 & §6.2).

#### 1.2 Ownership Domain $\mathcal{O}$

The ownership domain upgrades the 4-state `OwnershipState` in `crates/talqor/src/mir/opt/ownership_ssa.rs` to **7 live/terminal states** plus an explicit unreachable bottom `Bottom` ($\bot_{\mathcal{O}}$) for dead/unvisited CFG edges, forming a finite bounded lattice $\mathcal{O}_\bot$ of height `6`:

```text
                    Consumed (⊤: ownership transferred/released; all uses forbidden)
                       |
                    Borrowed (+0: non-owning view; MUST NOT release/move/assume in_deg_heap == 0)
                       |
                     Shared  (+1: owning; may be heap-escaped / aliased; rc >= 1, in_deg_heap >= 0)
                    /      \
                 Owned    Immortal (+0: static immutable; retain/release no-op)
                   |
              UniqueOwned    (+1: owning; rc == 1, in_deg_heap == 0, in_deg_root == 1, has_weak == 0)
                   |
                 Fresh       (+1: owning; local alloc / returns_fresh; rc == 1, in_deg_heap == 0, has_weak == 0, unescaped)
                   |
                Bottom (⊥: unreachable / unvisited CFG edge)
```

Every pair $(a, b) \in \mathcal{O}_\bot^2$ has a unique, commutative, associative, idempotent least upper bound $a \sqcup_{\mathcal{O}} b$ determined strictly by the Hasse diagram above:

- `Fresh ⊑ UniqueOwned ⊑ Owned ⊑ Shared ⊑ Borrowed ⊑ Consumed`
- `Bottom ⊑ Fresh` and `Bottom ⊑ Immortal`
- `Immortal ⊑ Shared` (incomparable with `{Fresh, UniqueOwned, Owned}`)

In particular: `Immortal ⊔ x = Shared` for `x ∈ {Fresh, UniqueOwned, Owned}` — **strictly scoped to `TAG_STRING`** (which has no inline `decref` and routes through `talqor_arc_release`'s `IMMORTAL_STRING_REFCOUNT` check at `runtime.rs:5406`, while `Immortal` is *neither* unique *nor* mutable; if non-string immortals are ever added, inline `decref` MUST guard against decrementing a sentinel refcount such as `i64::MAX`, see §4.4). Furthermore, `Immortal ⊔ Borrowed = Borrowed`, and `x ⊔ Borrowed = Borrowed` for any `x ⊑ Shared`. *(In the Milestone 3A 4-state prototype `ownership_ssa.rs`, `join(Immortal, Owned) -> Borrowed` is strictly more conservative and remains acceptable until Milestone 3B introduces `Shared`.)* When a `MidBlockParam` joins an owning edge (`x ⊑ Shared`) with a `Borrowed` edge, the phi itself carries state `Borrowed` (only read/borrow/re-retain permitted; never direct `release` or `Move`), while the originating owning value on the predecessor edge retains its own release obligation until after the borrow scope ends (or is canonicalized by inserting an edge `retain` to yield a uniform `Shared` owning phi).

**Exact concretization $\gamma_{\mathcal{O}}$** for a pointer-typed SSA value $v$ at `MidEffectId` $\varepsilon$ (when $v$ holds non-null heap address $o$; null `0` satisfies all uniqueness/escape predicates vacuously, except `Consumed` which forbids all uses):

| State | ARC Obligation | Heap / Count Invariant at $\varepsilon$ | Permitted Operations |
|---|---|---|---|
| `Fresh` | `+1` owning | $\text{rc}(o) = 1$, $\text{in\_deg}_{\text{heap}}(o) = 0$, $\text{in\_deg}_{\text{root}}(o) = 1$, `has_weak(o) == 0`. (Does *not* guarantee $\text{out\_deg}_{\text{heap}}(o) = 0$ once fields are initialized.) Defined by a dominating local allocation (or `Call` with `returns_fresh == true`) with no intervening heap-escaping, aliasing, retain, or `weak_downgrade` effect along `MidEffectFlow`. | `FreshDisjoint`, `UniqueOwnedDisjoint`, SROA/stack promotion (if local alloc), in-place reuse, `MoveUnique`, `Move`, `Borrow`, `Release`. |
| `UniqueOwned` | `+1` owning | $\text{rc}(o) = 1$, $\text{in\_deg}_{\text{heap}}(o) = 0$, $\text{in\_deg}_{\text{root}}(o) = 1$, `has_weak(o) == 0`. May originate from `MoveUnique` parameter, `Fresh` after non-escaping `Borrowed` calls/field writes, or join of `Fresh` and `UniqueOwned`. | `UniqueOwnedDisjoint`, in-place reuse, `MoveUnique`, `Move`, `Borrow`, `Release`. |
| `Owned` | `+1` owning | $\text{rc}(o) \ge 1$, $\text{in\_deg}_{\text{heap}}(o) = 0$, `has_weak(o) == 0`. Stack-confined (not escaped to heap/global/unknown), though multiple local stack owning handles (`in_deg_root >= 1`) may exist. | `Move`, `Borrow`, `Release`, whole-alias-group stack SROA. **Does not** emit `AcyclicStoreWitness` without `Fresh`/`UniqueOwned`. |
| `Shared` | `+1` owning | $\text{rc}(o) \ge 1$, $\text{in\_deg}_{\text{heap}}(o) \ge 0$, `has_weak(o) ∈ {0, 1}`. Conservative owning state for any value that may have escaped into the heap, a global, a `weak` handle, or an unanalyzed callee (including `ObjLoadPtr`, `ListGet`, `DictGet`, `ClosureGetEnv`, `talqor_weak_load`, and `Call` with `returns_fresh == false`). | `Move`, `Borrow`, `Release`. Cannot SROA, cannot `MoveUnique`, cannot elide SSCC barriers via receiver uniqueness. |
| `Immortal` | `0` (no-op) | Static read-only allocation (`IMMORTAL_STRING_REFCOUNT`); zero mutable strong slots; `retain`/`release` are no-ops. Requires a verified static definition (e.g. `ImmortalStringLit`). | `Borrow`, `Move` (no-op release), `LeafVal` witness. Cannot be mutated or assigned to a non-static allocation. |
| `Borrowed` | `0` (non-owning) | Valid pointer strictly while its dominating owner remains live; **may** observe $\text{rc}(o) = 1$ with $\text{in\_deg}_{\text{heap}}(o) = 1$ (Guardrail A). | Field/element read & write, `Borrow` forwarding, `retain` (producing a fresh `Shared` owning value). **Forbids** `Release`, `Move`, `MoveUnique`, and receiver-based SSCC barrier elision. |
| `Consumed` | `0` (dead) | Prior `+1` obligation was transferred (`Move`, `MoveUnique`, `retain_new == 0` store/push, `Return`, `TAG_UNKNOWN_ANY_CONSUME`) or released (`talqor_arc_release`). | **None.** Any subsequent use or second consume is a `LowVerifier` error. |

**Flow sensitivity along `MidEffectFlow` (fixing `ownership_ssa.rs`).** Unlike the prototype in `crates/talqor/src/mir/opt/ownership_ssa.rs`, ownership is **not** a single mutable field per `MidValueId`. The analysis computes a map $\text{own} : \text{MidEffectId} \to (\text{MidValueId} \to \mathcal{O}_\bot)$ together with a conservative stack alias-root equivalence class `AliasGroupId` (linking `Copy`/`Use` borrows and local stack retains):

- **Allocation (`ObjAllocFixed`, `talqor_obj_new`, `talqor_list_new`, `talqor_typed_list_with_capacity`, `talqor_dict_new`, `talqor_tuple_new`, `talqor_closure_new`, `StructBox`, `StringLit`, or `Call` with `returns_fresh == true`)** produces `Fresh` in a fresh `AliasGroupId`.
- **Storing a value *into* receiver `x` (`x.f = y`, where `MayNotAlias(x, y)`)** leaves `x`'s `in_deg_heap` unchanged (`x` stays `Fresh`/`UniqueOwned`), while `y` (if retained, `retain_new != 0`) and `y`'s alias group immediately demote to `Shared` (if moved, `retain_new == 0`, `y` becomes `Consumed` and all other live handles in `y`'s alias group demote to `Shared`).
- **Storing `y` into a `weak` reference (`talqor_weak_downgrade(y)`, `talqor_weak_store(..., y)`)** immediately demotes `y` and its entire alias group from `Fresh`/`UniqueOwned`/`Owned` to `Shared` (because a `WeakControlBlock` can later upgrade `rc(y)` from `1` to `2` via `talqor_weak_load`; see §3.1).
- **Retain (`talqor_arc_retain(tag, v)`)** demotes `Fresh`/`UniqueOwned` of `v`'s alias group to `Owned` (if not escaped) or `Shared` (if `v` was `Borrowed`/`Shared`), and upgrades the resulting owning handle to `Shared`/`Owned` strictly at the post-retain `MidEffectId` (never globally across unrelated branches).
- **Reading from heap (`ObjLoadPtr`, `TypedListLoadPtr`, `ListGet`, `DictGet`, `TupleGet`, `ClosureGetEnv`, `talqor_weak_load`, or container `pop`)** yields `Shared` (owning `+1`), **never** `UniqueOwned`, because arbitrary heap slots may have additional incoming heap or stack aliases.
- **Borrowed heap getters (`talqor_task_get_local_ptr`, `talqor_task_get_awaiting`)** yield `Borrowed` (`+0`).
- **Calls (`Call`, `RuntimeCall`, `ClosureCall`)**: for each argument `i`, if `param_ownership[i] ∈ {Move, MoveUnique}`, `args[i]` transitions to `Consumed`; if `param_ownership[i] == Borrowed` and `argument_access[i] == Capture` (including `CallConvention::C`, `ClosureCall`, `PyObject`, `extern "C"`, `TyKind::Any` arguments, or any unknown callee), `args[i]` and its alias group demote to `Shared`; if `param_ownership[i] == Borrowed` and `argument_access[i] ∈ {None, Read}` (non-capturing, read-only, no `weak_downgrade`), `args[i]` preserves `Fresh`/`UniqueOwned`; if `param_ownership[i] == Borrowed` and `argument_access[i] ∈ {Write, ReadWrite}` (non-capturing, no `weak_downgrade`), `args[i]` demotes `Fresh -> UniqueOwned` (preserving `in_deg_heap == 0` while acknowledging the callee may populate outgoing strong fields, keeping any future `FreshVal` extension in Open Question #1 sound). If `effects` is `Unknown`, all non-`Immortal` `{Fresh, UniqueOwned, Owned}` values conservatively demote to `Shared`.
- **Effect merges (`MidEffectParam`)** join predecessor ownership maps point-wise using $\sqcup_{\mathcal{O}}$. Because a value consumed on one predecessor branch and still live-owning on another joins to `Consumed`, `MidMIR` normalization must insert a compensating `release` on the unconsumed branch (or retain before the consume) so no owning `+1` reference is leaked across partial-consumption merges.
- **Value `struct` and `Any` classification:** Because `TyKind::Class(_)` covers both heap `class` and headerless value `struct`, and `TyKind::Any.is_pointer()` returns `false` (`crates/talqor/src/hir/ty.rs:18-19, 121`), ownership tracking must consult `MirTypeLayout.is_structure` and track `Any` / `DynamicAny` payload+tag pairs explicitly; stack-allocated `struct` addresses are never treated as heap ARC allocations.

#### 1.3 Closed-World Strong-Reference Type Graph $G_T$ and Reachability Domain $\mathcal{R}$

Given a whole-program/linked `MirModule` and its `BTreeMap<String, MirTypeLayout>`, build the directed **strong-reference type graph** $G_T = (V_T, E_T)$:

1. **Acyclic leaf types (excluded from $E_T$ targets, mapped directly to `Leaf`):** `Int64` (`i8..u64`), `Float64` (`f32`/`f64`), `Bool`, `None`, `Void`, `String`, `Vector`, `Tensor`, `Exception` (holds only scalar/string fields, matching `crates/talqor/src/mir/mod.rs:303`), unit `enum`, scalar nullables (`int?`, `float?`, `bool?`, unit `enum?`), typed lists whose element type is an acyclic leaf (`list[int]`, `list[float]`, `list[bool]`, `list[str]`, `list[vec]`, `list[tensor]`, `list[int?]`, `list[float?]`, `list[bool?]`), and any `class` (or boxed `struct`) with `META_NO_ARC_SLOTS` or whose strong fields are exclusively acyclic leaf types and `SLOT_TAG_WEAK` fields.
2. **Graph vertices $V_T$:**
   - $v_C$ for each nominal `class` $C$ (and $v_S$ for each `struct` $S$ that may be heap-boxed via `Struct?`, `list[Struct]`, or `Any`, containing at least one non-leaf strong field or `DynamicAny`).
   - $v_{\text{list}[T]}$ for each distinct statically parameterized non-leaf `TyKind::List(T)` appearing in the module (unwrapping top-level `Nullable` on $T$, where $T \ne \text{Any}$).
   - One distinguished **universal cycle-capable vertex** $v_\top$ representing all dynamic/untyped/open cycle-capable types: `TyKind::Any`, `TyKind::Object` (erased `Extended.Class`), `TyKind::List(Any)` (`list` / `Dataset.list`), `TyKind::Dict`, `TyKind::Tuple`, `TyKind::Closure`, `TyKind::Iterator`, `TyKind::Task`, `TyKind::PyObject`, any `class` with `META_HAS_DYNAMIC_TAGS`, and any external/opaque nominal class absent from `module.type_layouts`.
3. **Directed strong edges $E_T$:**
   - **Class/struct fields:** For every field $f$ of $C$ (or $S$) with `storage != MirFieldStorageKind::WeakPtr` (`slot_tag != SLOT_TAG_WEAK` — **`weak` edges are strictly excluded!**):
     - If `ArcPtr` of type $U$ (unwrapping `Nullable`): add $(v_C, \alpha(U)) \in E_T$ whenever $\alpha(U) \in V_T$.
     - If `InlineStruct { struct_name }`: recursively flatten its non-weak fields into $v_C$.
     - If `DynamicAny`: add $(v_C, v_\top) \in E_T$.
   - **Typed lists:** Add $(v_{\text{list}[T]}, \alpha(T)) \in E_T$ whenever $\alpha(T) \in V_T$.
   - **Universal container fan-out:** Add $(v_\top, v_\top) \in E_T$ and $(v_\top, u) \in E_T$ for **every** $u \in V_T$. *(Crucial precision property: because a closed type `Node { left: Node?; right: Node? }` has no outgoing path to $v_\top$, adding $v_\top \to v_{\text{Node}}$ does **not** merge `Node` into $\text{SCC}(v_\top)$! Thus `xs: list[any]; append(xs, node)` stays in distinct SCCs, whereas any `class Box { x: Any }` forms $v_{\text{Box}} \to v_\top \to v_{\text{Box}}$ and joins $\text{SCC}(v_\top)$ automatically.)*
   - **Forward compatibility (Phase 4):** When payload `enum`s and single inheritance (`Sub <: Base`) land in Phase 4, add $(v_{\text{Enum}}, \alpha(P_i))$ for each payload type $P_i$, and add $(v_{\text{Base}}, v_{\text{Sub}})$ for every subtype relation `Sub <: Base` (since a slot of static type `Base` may hold an instance of `Sub`).

Run **Tarjan's SCC algorithm** on $G_T$, assigning deterministic `SccId(u32)` identifiers (reserving `SCC_ID_UNIVERSAL = 0` for the SCC containing $v_\top$, and ordering remaining SCCs canonically by their lexicographically smallest vertex key for reproducible IR and codegen). Call an SCC **non-trivial (cycle-capable)** iff $|K| \ge 2$ or $K = \{u\}$ with self-loop $(u, u) \in E_T$; otherwise $K$ is **trivial (acyclic)**. Update `META_MAY_CYCLE` on `TalqorTypeMeta.flags` in Milestone 3B to be `true` iff $v_C$ lies in a **non-trivial** SCC of $G_T$ (sharpening the over-approximate `ty_reaches_open_or_cycle` helper so wrapper classes like `class Tree { root: Node? }` are acyclic while `Node` remains `META_MAY_CYCLE`; Milestone 3A `verify_type_layouts` continues validating the existing over-approximate 3A flag until 3B sharpening lands).

Define the finite **reachability lattice** $\mathcal{R}_\bot$ (height `3`, attached as an SSA-value-invariant fact `reach: MidValueId -> ReachabilityState`):

- `Bottom` ($\bot_{\mathcal{R}}$): unreachable/dead edge.
- `Leaf`: value is `null` (`ConstInt(0)` / `None` / deterministic `ZeroInit`), `Immortal`, a scalar, or an acyclic leaf type with zero outgoing strong edges to any vertex in $V_T$.
- `DiffScc(SccId)`: value's runtime target belongs to a **trivial (acyclic)** SCC `id` (may hold outgoing strong edges to other SCCs, e.g., `Tree { root: Node? }`, `list[Node?]` when `Node` does not reach `list[Node?]`, but can never participate in any directed cycle).
- `MayCycle(SccId)`: value's runtime target belongs to a **non-trivial** SCC `id` (with `MayCycle(SCC_ID_UNIVERSAL)` as $\top_{\mathcal{R}}$).

Join $\sqcup_{\mathcal{R}}$: $\bot \sqcup r = r$; `Leaf ⊔ r = r`; `r ⊔ r = r`; any two distinct non-leaf SCCs $s_1 \ne s_2$ join to `MayCycle(SCC_ID_UNIVERSAL)`. (Because each `SccId` is uniquely classified as trivial or non-trivial, `DiffScc(s)` and `MayCycle(s)` never coexist for the same `s`.)

The **unified product lattice** is $\mathcal{L} = \mathcal{O}_\bot \times \mathcal{R}_\bot$ with component-wise partial order and join. Finite height (`6` and `3`) and monotone transfer functions guarantee fixed-point termination in polynomial time.

---

### 2. Store-Side Last-Written-Edge Lemma and Completeness Invariant

Consider a single-threaded small-step execution trace $\sigma_0 \to \sigma_1 \to \dots \to \sigma_t$. For each state $\sigma_k$, let $G_{\text{heap}}(\sigma_k) = (V_k, E_k)$ be the directed multigraph of live heap allocations $V_k = \text{dom}(H_k)$ and live **strong** heap edges $E_k = \{(u, s, v) \mid u \in V_k,\; s \text{ is a strong slot of } u,\; H_k(u)[s] = v \ne 0\}$.

- A **strong cycle** in $\sigma_t$ is a simple directed cycle $C = (v_0, v_1, \dots, v_{m-1})$ with $m \ge 1$ distinct vertices and strong edges $e_i = (v_i, s_i, v_{(i+1) \bmod m}) \in E_t$ for $0 \le i < m$ ($m = 1$ denotes a self-cycle $v_0.s_0 \to v_0$).
- For each live edge $e = (u, s, v) \in E_t$, define $\tau(e) \in \{1, \dots, t\}$ as the unique step index of the most recent store transition writing $v$ into slot $s$ of $u$ (bulk operations such as list fill/clone decompose into sequential single-slot writes at distinct timestamps; newly allocated slots are zero-initialized and contain no edges). Because execution is single-threaded and the pairs $(v_i, s_i)$ are pairwise distinct across $C$, the timestamps $\tau(e_0), \dots, \tau(e_{m-1})$ are **strictly distinct**.

**Lemma 2.0 (Type-Graph Soundness).** *For every reachable state $\sigma_k$ and every strong heap edge $(u, s, v) \in E_k$ where $v$ is non-`Leaf`, $\alpha(\text{ty}(u)) \in V_T$, $\alpha(\text{ty}(v)) \in V_T$, and $(\alpha(\text{ty}(u)), \alpha(\text{ty}(v))) \in E_T$ (via either a direct field/element edge or the universal fan-out edge from $v_\top$).*

**Theorem 2.1 (Store-Side Last-Written-Edge Lemma).** *Let $C = (v_0, \dots, v_{m-1})$ ($m \ge 1$) be any strong cycle present in $\sigma_t$ (in particular, any unreachable strong cycle). Let $e^* = (x, f, y) = e_j \in C$ be the unique edge maximizing $\tau(e_i)$, and let $k = \tau(e^*)$ so that $\sigma_{k-1} \to \sigma_k$ executes $x.f \leftarrow y$. Then immediately before the store, in state $\sigma_{k-1}$, all three conditions hold simultaneously:*

1. $\text{SCC}_{G_T}(\alpha(\text{ty}(x))) = \text{SCC}_{G_T}(\alpha(\text{ty}(y)))$, *and this SCC is non-trivial;*
2. $x = y$, *or* $\text{in\_deg}_{\text{heap}}^{(k-1)}(x) \ge 1$;
3. $x = y$, *or* $\text{out\_deg}_{\text{heap}}^{(k-1)}(y) \ge 1$ *(moreover, $y$ is non-`Leaf` and has at least one strong outgoing edge in $\sigma_{k-1}$ into the same non-trivial SCC).*

*Proof.* Because $e^*$ is written at step $k$ and persists unchanged through step $t$, both $x$ and $y$ are live in $V_{k-1}$. For every other edge $e_i \in C \setminus \{e^*\}$, maximality and strict distinctness of $\tau$ yield $\tau(e_i) < k \le t$; since $e_i$ is not overwritten on $[\tau(e_i), t]$, $e_i \in E_{k-1}$ and its endpoints remain live across $[k-1, t]$.

- **Case $m = 1$ (self-cycle):** Then $x = v_0 = y$, so conditions (2) and (3) hold immediately by their first disjunct ($x = y$). Because $e^* = (x, f, x) \in E_k$ writes a self-referential strong slot, $x$ is not `Leaf` and lies in $V_T$; Lemma 2.0 therefore gives $(\alpha(\text{ty}(x)), \alpha(\text{ty}(x))) \in E_T$, so $\alpha(\text{ty}(x))$ belongs to a non-trivial SCC and equals $\alpha(\text{ty}(y))$, establishing (1).
- **Case $m \ge 2$:** Then $x = v_j \ne v_{(j+1) \bmod m} = y$, and the edges $C \setminus \{e^*\}$ form a non-empty directed path
  $$P:\; y = v_{(j+1)\bmod m} \xrightarrow{e_{(j+1)\bmod m}} \cdots \xrightarrow{e_{(j-1)\bmod m}} v_j = x$$
  of length $m - 1 \ge 1$ wholly contained in $E_{k-1}$. Every vertex on $C$ has out-degree $\ge 1$ to another vertex on $C$, so no vertex on $C$ is `Leaf`.
  - The final edge $e_{(j-1)\bmod m} = (v_{(j-1)\bmod m}, s_{(j-1)\bmod m}, x) \in E_{k-1}$ proves $\text{in\_deg}_{\text{heap}}^{(k-1)}(x) \ge 1$, establishing (2).
  - The first edge $e_{(j+1)\bmod m} = (y, s_{(j+1)\bmod m}, v_{(j+2)\bmod m}) \in E_{k-1}$ proves $\text{out\_deg}_{\text{heap}}^{(k-1)}(y) \ge 1$, establishing (3).
  - Applying Lemma 2.0 to every edge of $P$ yields a non-empty path $\alpha(\text{ty}(y)) \to^+_{G_T} \alpha(\text{ty}(x))$; applying Lemma 2.0 to $e^* \in E_k$ yields $\alpha(\text{ty}(x)) \to^+_{G_T} \alpha(\text{ty}(y))$. Hence $\alpha(\text{ty}(x))$ and $\alpha(\text{ty}(y))$ are mutually reachable via non-empty paths in $G_T$ and share a single non-trivial SCC, establishing (1). $\square$

**Corollary 2.2 (Persistent FVS Invariant, Major GC Completeness, and Separation from Scheduling Liveness — 2026-12-19 Revision ① & ④).** *Suppose (a) every strong heap store (`StoreCopy` or `StoreMove`) for which $(1) \land (2) \land (3)$ is not statically falsified inserts $x$ into $S^{\text{new}}$, and (b) a live node $w$ is removed from $W(\sigma) := S^{\text{new}} \cup S^{\text{old}}$ only upon deallocation ($\text{rc}(w) = 0$ or white-set collection) or when $w$ is proven to lie in no directed strong cycle of $G_{\text{heap}}$. Then:*
1. *(Conservative FVS Invariant)* At every safe point $\sigma$, $G_{\text{heap}}(\sigma)[V(\sigma) \setminus W(\sigma)]$ is a DAG (equivalently, every strong cycle $C$ satisfies $V(C) \cap W(\sigma) \neq \emptyset$).
2. *(Major GC Completeness — Scheduling-Independent, `SPEC.md` Unified Theorem 3A & Dirty-Seed Theorem 3C)* For any well-formed safe-point state $\sigma$ and any admissible survivor operator `UpdateSurvivors` ($W' \subseteq D \subseteq V_{\text{cyc}}$ and $\text{IsDFVS}(G_{\text{heap}}[D], W')$, instantiating uniformly for Base SSCC and Major-GC DFS-FVS), both full-drain $\text{MajorGC}(\sigma)$ and 2-tier Dirty-Seed CSR $\text{MajorGC}_{\text{CSR}}(\sigma)$ (`DIRTY_CASCADE_SEEDS` + `CSR_FLAG_IN_OLD`) terminate in at most $\min(|V(\sigma)|, h) + 1$ rounds with **zero unreachable dynamic objects** ($U(\sigma^*) := V_{\text{arc}}(\sigma^*) \setminus \text{Reach}(\sigma^*) = \emptyset$). Both termination branches are proved explicitly in `formal/sscc/SPEC.md` §5.5:
   - *Direct-termination branch ($W(\sigma^*) = \emptyset$, covering initial empty $W$ and the **$D = \emptyset$** round where every marked node is white so the next iteration exits at loop head)*: $G_{\text{heap}}(\sigma^*)$ itself is a DAG, ruling out any non-trivial source SCC $K \subseteq U(\sigma^*)$;
   - *Non-empty final-round branch ($\Gamma = M \setminus D = \emptyset, D = M \neq \emptyset$)*: Phase 2b establishes the exact inclusion **$W(\sigma^*) = W' \subseteq D$** (not equality); any source SCC $K \subseteq U(\sigma^*)$ would contain some $w \in K \cap W(\sigma^*) \subseteq D$, contradicting that every source SCC of $U$ satisfies $\text{trial\_rc} = 0$ and $K \cap D = \emptyset$.
3. *(Pure Automatic Scheduling Liveness — Strictly Separated, `SPEC.md` Theorems 3B & 3B-AI, Phase 6A E6 & Phase 6C Sync)* Eventual automatic reclamation of **persistently strongly unreachable** objects ($\Diamond\text{Reclaimed}(o)$, equivalently $\text{Unreachable}(o) \implies \Diamond(\text{Reclaimed}(o) \lor \text{WeakResurrected}(o))$) is a **temporal property** distinct from Major GC Completeness. Under the baseline coupled threshold $T_{\text{major}} = \max(4096, 2|S^{\text{old}}|, \lfloor L/2 \rfloor)$ (Theorem 3B), it holds under purely automatic fairness assumptions parameterized over cycle-capable allocation count $k$ (sub-critical $|S^{\text{old}}|$ growth slope $\rho < \frac{1}{2}$, cycle-capable allocation fairness when $|S^{\text{old}}| > 0$, and pure automatic small-$S^{\text{new}}$ promotion fairness — with **no** explicit `MajorGC` disjunct in (F3)!), failing in four documented boundary regimes (see `SPEC.md` §5.6; explicit `gc_collect()` serves strictly as a separate quiescence fallback via Theorems 3A/3C, `SPEC.md` Remark 5.1). Under the **Anti-Inversion Decoupled Scheduler** (`--sscc-major-budget=anti-inversion`, `SPEC.md` §5.7 Theorem 3B-AI: $T_{\text{major}}^{\text{AI}} = \max(4096, \min(b_{\text{maj}}, 2^{20}), L_{\text{base}}, \lfloor 2L/3 \rfloor)$ + bounded minor backoff + $W$-nonempty backstop), DFS-FVS compression inversion, `(F1)`/Boundary 3 (even at $\rho = 1$), and `(F3)`/Boundary 1 are **eliminated completely**: pure automatic liveness holds under `FairF2_W` alone!

**Theorem 2.3 (Deletion-Robust Witness Coverage Theorem & DFVS Tight Lower Bound — 2026-12-19 Revision ⑤ & 2026-12-20 Phase 5A Sync).** *Under the general mutable heap-graph adversary model (where any strong edge $(u, s, v)$ may be deleted or overwritten with `null`/`Leaf` without inserting a new witness and without overwrite guards, and external roots may be detached arbitrarily), a witness set $W \subseteq V$ guarantees that every surviving cycle in every edge-deletion subgraph $G' = (V, E')$ ($E' \subseteq E$) remains reachable from $W$ ($\text{DeletionRobustCoverage}(G, W)$) **if and only if** $G[V \setminus W]$ is a DAG (i.e., $W$ is a Directed Feedback Vertex Set of $G$). Consequently:*
- *Design characterization (not a runtime scan-cost bound):* Every deletion-robust witness set satisfies the tight combinatorial lower bound $|W| \ge \tau_{\text{DFVS}}(G)$ (whose exact minimization is NP-hard, motivating Base SSCC's $O(1)$ conservative FVS maintenance + linear Tarjan pruning). Strictly separate $\tau_{\text{DFVS}}(G)$, $|W|$, per-round scan work $|V_i|+|E_i|$, and Major count $k_{\text{major}}$ (`SPEC.md` §3.4).
- *Static-immutability relaxation boundary (`SPEC.md` Corollary 4.2, Phase 6A E1 Sync):* Under mixed mutable/immutable strong edges $(E_{\text{mut}}, E_{\text{imm}})$, ARC-resistant (resp. ARC+Tarjan-resistant) deletion-robust coverage holds **iff** for every simple cycle $C$ of $G$, the minimal cycle-preserving subgraph $G_C = (V, E_{\text{imm}} \cup E(C))$ contains a witness $w \in W$ that reaches $C$ and is reachable from (resp. lies on) a cycle of $G_C$. **Whenever $I = (V, E_{\text{imm}})$ is a DAG**, both characterizations coincide and simplify to the exact sandwich criterion $\forall C,\; W \cap \text{Reach}_I(V(C)) \cap \text{Pred}_I(V(C)) \neq \emptyset$ (verified across `1,206,040` finite cases in `talqor_phase4_check.py`). Non-trivial immutable SCCs are **sufficient** (yielding $\tau_{\text{SCC}}(G)$ when $E_{\text{mut}} = \emptyset$, cf. Verona frozen SCC-RC) though not necessary: under `IsDAG(I)`, a **2-vertex impossibility theorem** proves no graph with $|V| \le 2$ permits $|W| < \tau_{\text{DFVS}}(G)$, making **3 vertices** the sharp minimum (withdrawing the prior 4-vertex-minimal claim), witnessed by two minimal 3-vertex counterexamples ($I = \{b \to w, w \to c\}$, $\tau_{\text{DFVS}}(G) = 2$, $W = \{w\}$): (i) sparsest with self-loop, $E_{\text{mut}} = \{w \to w, b \leftrightarrow c\}$ (8 deletions), and (ii) loop-free $K_3$, $E_{\text{mut}} = \{b \leftrightarrow c, w \to b, c \to w\}$ (16 deletions). The earlier 4-vertex disjoint-2-cycles example ($I = \{b \to w \to c\}, M = \{w \leftrightarrow a, b \leftrightarrow c\}$) and 5-vertex remark ($w$ outside all pure-mutable cycles) remain non-minimal structural remarks, whereas acyclic immutable incoming edges not kept alive by any cycle in $G_C$ still fail under ARC drops. When $E_{\text{imm}} = \emptyset$, $G_C = (V, E(C))$ recovers Theorem 2.3 verbatim. Full proof in `formal/sscc/SPEC.md` §3.4. $\square$

*Note on the dual `Fresh` value case:* Theorem 2.1(3) also admits falsification when $y$ is newly allocated with $\text{out\_deg}_{\text{heap}}(y) = 0$ (`FreshVal`). Phase 3 intentionally restricts `AcyclicStoreWitness` to the 4 core reasons (`DiffScc`, `FreshDisjoint`, `UniqueOwnedDisjoint`, `LeafVal`) to keep `LowVerifier` minimal; `FreshVal` is noted in Open Questions.

---

### 3. Three Mandatory Correctness Guardrails (Machine-Checked by `LowVerifier`)

#### 3.1 Guardrail A: `Borrowed` vs. Runtime `rc == 1` (and Weak-Upgrade Exclusion)

**Hazard (Borrowed receiver with `rc == 1`).** Because `Borrowed` handles do not contribute to $\text{in\_deg}_{\text{root}}(x)$, a borrowed value can observe runtime `x.rc == 1` while its **sole** strong count is held by a heap slot ($\text{in\_deg}_{\text{heap}}(x) = 1$, $\text{in\_deg}_{\text{root}}(x) = 0$):

```talqor
class Node { next: Node? = none }

fn link(a: Node, b: Node) {  // `a` is Borrowed (+0), `b` is Borrowed (+0)
    // Suppose caller owns `root` (rc=1) and `root.next == a` (a.rc == 1, in_deg_heap(a) == 1!).
    a.next = b               // Closes cycle `root -> a -> root`!
}                            // If a dynamic `a.rc == 1` check skipped the barrier, it LEAKS!

fn leak() {
    let root = Node()        // Fresh (rc = 1, in_deg_heap = 0)
    root.next = Node()       // Fresh child moved into root.next; barrier elided by FreshDisjoint.
                             // Now child.rc == 1, in_deg_heap(child) == 1, in_deg_root(child) == 0!
    // Under borrowed-field argument forwarding (passing `root.next` as Borrowed +0 without retain):
    link(root.next, root)    // `a` observes a.rc == 1 while held solely by heap slot `root.next`!
}
```

The exact same hazard applies to borrowed runtime getters (`talqor_task_get_local_ptr` and `talqor_task_get_awaiting`), which return borrowed handles whose sole `+1` strong count lives inside a heap `TalqorTask`.

**Hazard (Hidden `weak` upgrade).** Even on a `Fresh` object `x` with `x.rc == 1` and `in_deg_heap(x) == 0`, minting a `weak` handle `let weak w = x` leaves `x.rc == 1` while allowing a later `talqor_weak_load(w)` to materialize a new strong reference `y == x` (bumping `rc` to `2` or escaping `x` into another heap object) without touching SSA value `x`.

**Normative rules (enforced by `LowVerifier` and codegen):**

1. **No dynamic `rc == 1` barrier elision on `Borrowed` values:** Codegen and `LowVerifier` MUST NEVER elide an SSCC write barrier based on a runtime `x.rc == 1` check on a `Borrowed` value (in Phase 3, `LowProofKind::AcyclicStoreWitness` omits any dynamic-`rc` variant entirely).
2. **Static receiver elision requires `Fresh` or `UniqueOwned`:** Receiver-based barrier elision is permitted **only** when `x` has static ownership `Fresh` (no intervening escaping/aliasing effect along `MidEffectFlow`) or `UniqueOwned` (statically proven $\text{in\_deg}_{\text{heap}}(x) = 0$, $\text{in\_deg}_{\text{root}}(x) = 1$, $\text{rc}(x) = 1$, `has_weak(x) == 0`) at the store's exact input `MidEffectId`.
3. **Weak-downgrade demotion:** Any `talqor_weak_downgrade(x)` or `talqor_weak_store(..., x)` unconditionally demotes `x` and its alias group to `Shared`, permanently revoking `Fresh`/`UniqueOwned` eligibility. Any callee taking `x` as `Borrowed` and calling `talqor_weak_downgrade` on `x` MUST declare `ArgumentAccess::Capture`.

#### 3.2 Guardrail B: Static Non-Aliasing (`x != y`) and Complete Mutable Strong Store Coverage

**Hazard (Self-cycles and indirect aliases).** Because Theorem 2.1(2)–(3) both contain the disjunct $x = y$, a `Fresh` allocation with $\text{in\_deg}_{\text{heap}}(x) = 0$ and $\text{rc}(x) = 1$ can still close a 1-cycle via `x.next = x` or via a local borrow alias `let b = x; x.next = b`.

**Normative non-aliasing rule.** Every `FreshDisjoint` and `UniqueOwnedDisjoint` witness MUST carry a machine-checkable `MayNotAlias(x, y)` proof (`MayNotAliasReason`, §4.3). `MayNotAlias(x, y)` holds at store site $s$ (input effect $\varepsilon_s$) **only** if one of four rules is satisfied:

1. **`NullOrDisjointTypes`**: `y` is statically `null` (`ConstInt(0)` / `TyKind::None`), or `x` and `y` have disjoint concrete nominal types with no subtype overlap. **Explicit exclusion:** `TyKind::List(Any)` and all $v_\top$ dynamic/untyped containers (`Any`, `Object`, `Dict`, `Tuple`, `Closure`, `Iterator`, `Task`, `PyObject`) MUST NEVER be treated as disjoint from typed lists or objects (e.g., `list[Node]` and `list[any]` share `TAG_LIST` and are not disjoint).
2. **`ReceiverFreshAfterValue`**: `x` is `Fresh` at $\varepsilon_s$ defined by an `Allocate` or `returns_fresh` `Call` instruction $d_x$ strictly dominating $s$, and `y` is a live, unconsumed operand defined *strictly prior* to $d_x$ (a function `Parameter`, `ZeroInit`, a `BlockParam` of a block dominating $d_x$'s block [including $d_x$'s own block, which cleanly handles loop prepend `cur = Node(); cur.next = prev_phi` across distinct loop iterations!], or an `Instruction` strictly dominating $d_x$). Because $d_x$ returns a freshly allocated address while `y` is already live, $\text{addr}(x) \ne \text{addr}(y)$.
3. **`ValueFreshAfterReceiver`**: Symmetric to rule 2 with `y` `Fresh` at $d_y$ strictly dominating $s$ and `x` live, unconsumed, and defined strictly prior to $d_y$.
4. **`UniqueReceiverDistinctOwner`**: `x` is `UniqueOwned` (or `Fresh`) at $\varepsilon_s$ (`rc == 1`, `in_deg_root == 1`, `has_weak == 0`), and `y` is a syntactically distinct (`y != x`), simultaneously live **owning** SSA handle (`own(y, ε_s) ∈ {Fresh, UniqueOwned, Owned, Shared}` — **strictly excluding `Borrowed`, `Immortal`, `Consumed`, `ZeroInit`**) that is not an un-retained `Copy` alias of `x`. By the Pigeonhole Principle, if $\text{addr}(x) = \text{addr}(y)$ then $\text{in\_deg}_{\text{root}} \ge 2$, contradicting $\text{rc}(x) = 1$.

**Store-sequence atomicity rule (fixing latent GC-reentrancy hazards).** Every mutable strong heap store MUST follow strict **retain-new $\to$ load-old $\to$ overwrite-slot $\to$ release-old $\to$ SSCC-barrier** ordering (skipping retain when `retain_new == 0` / moved). Six existing runtime setters (`talqor_obj_set`, `talqor_obj_set_f64`, `talqor_tuple_set`, `talqor_dict_set`, `talqor_closure_set_env`, `talqor_task_set_local_ptr`) currently call `talqor_arc_release` on `old_val` *before* overwriting the slot; if collection triggers during that release, the stale slot stays visible and causes `trial_rc` underflow / false collection. All six MUST be reordered before enabling SSCC (and fixed for `br-*` as well). Likewise, for split value/tag runtime calls (`talqor_obj_set` + `talqor_obj_set_tag` and `talqor_closure_set_env` + `talqor_closure_set_env_tag`), the SSCC write barrier and any GC trigger MUST execute **only** after the `*_set_tag` half retains the new value and commits its tag (in Milestone 3C, fuse these into atomic `talqor_obj_set_tagged` / `talqor_closure_set_env_tagged` where emitted by LowMIR).

**Complete Mutable Strong Store Coverage Matrix.** Every site capable of writing a strong heap pointer into a heap allocation is classified below; no unguarded strong heap store may bypass this table under `--cycle-collector=sscc`:

| # | Store Site / Symbol | Barrier Receiver & Runtime Condition | Ownership Effect / Notes |
|---|---|---|---|
| 1 | `ObjStorePtr` (`talqor_intrinsic_obj_store_ptr`) / `LowOp::ObjStore` (static strong ptr slot, incl. `C?`, `Struct?`, `list[T]`) | Receiver `base` when `val != 0` and no `AcyclicStoreWitness` | Excludes `SLOT_TAG_WEAK`. Release moved `val` if `base == 0` (`retain_new == 0`). |
| 2 | Dynamic `Any` 2-slot `ObjStore` (`SLOT_TAG_DYNAMIC_PAYLOAD`/`TAG`) & `talqor_obj_set` + `talqor_obj_set_tag` | Receiver `base` in `*_set_tag` (or after both slots commit) when `val != 0` and `tag` is non-weak cycle-capable ARC | `TyKind::Any` maps to `SCC_ID_UNIVERSAL`. Also covers embedded inline `struct` stores into a heap `class` that contain inner ARC/`Any` slots. |
| 3 | `TypedListStorePtr` (`talqor_intrinsic_typed_list_store_ptr`) / inline `list[T]` ptr store (incl. `list[Struct]` boxed write-back) | Receiver `list` on the **in-bounds** path only, when `val != 0` and no `AcyclicStoreWitness` | OOB store is a no-op (releases moved `val`, no barrier). |
| 4 | `TypedListPushPtr` (`talqor_typed_list_push_ptr`) & inline `ListPushReserved` (ptr elements) | Receiver `list` when `val != 0` and no `AcyclicStoreWitness` | Covers both capacity-fast-path and growth path. |
| 5 | Pointer repeat-fill & bulk list ops: `talqor_typed_list_fill_i64` (when `is_arc_tag(elem_tag)`), `talqor_list_fill_dynamic`, `clone` / `clone_to_*` / `cast_from_tagged` / `slice` / `concat`, plus any in-place mutator (`insert` / `extend`) | Newly allocated result list is `Fresh` (no barrier on the new list itself); in-place mutators **must** run barrier on existing destination list when inserting cycle-capable pointers | Every copied/filled element operand **must** be demoted to `Shared` in ownership analysis because `in_deg_heap(elem) >= 1`. |
| 6 | Dynamic `ListSet` / push: `talqor_list_set`, `talqor_list_push` | Receiver `list` when `data != 0` and runtime `tag` is non-weak cycle-capable ARC (unless `AcyclicStoreWitness`) | Handles dynamic tag promotion (e.g. `TAG_NONE -> TAG_LIST`). |
| 7 | `DictSet`: `talqor_dict_set` (and any dict merge/update helper) | Receiver `dict` when `data != 0` and runtime `tag` is non-weak cycle-capable ARC | Keys are `str` (`Leaf`), never cycle-capable. |
| 8 | Mutable `Tuple` pointer stores: `talqor_tuple_set` | Receiver `tuple` when `data != 0` and runtime `tag` is non-weak cycle-capable ARC (unless `Fresh` constructor init) | Fix `talqor_tuple_set_f64` to release overwritten ARC slot first. |
| 9 | `Closure` environment captures: `talqor_closure_set_env` + `talqor_closure_set_env_tag` | Receiver `closure` in `set_env_tag` (after retain + tag write) when `val != 0` and `tag` is non-weak cycle-capable ARC | Essential for self-referential / mutually recursive closures (`let f; f = fn() { f() }`) mutating `__env`. |
| 10 | `Iterator` creation: `talqor_iter_from_list` | Result iterator is `Fresh` (no barrier on iterator unless later mutated) | Demotes `list_ptr` to `Shared` (`in_deg_heap >= 1`). |
| 11 | Cycle-capable `TaskFrame` / `TalqorTask` stores: `TaskOp::FrameStore`, `talqor_task_set_local_ptr`, `talqor_task_set_awaiting`, `talqor_task_set_result_i64` (and `error_val` if ARC) | Receiver `task` when stored value is non-null and runtime `tag` is non-weak cycle-capable ARC (for `awaiting`, `TAG_TASK` is always cycle-capable) | **3C gap fix:** `TAG_TASK` is currently absent from `runtime.rs:4331-4670`; 3C adds `gc_flags`, `current_strong_ref_count`, `for_each_strong_cycle_edge` (`local_ptr_values`, `result_val`, `error_val`, `awaiting`), `unlink_white_node_slots`, `dealloc_white_node_shell`, `Drop`, and self-assign fix in `talqor_task_set_awaiting`. |
| 12 | Module `global` / `const` stores | **No SSCC barrier** (globals are roots in $R$, not heap objects) | Demotes stored value and its alias group to `Shared` (escapes). |
| 13 | Excluded: scalar stores, `StructBox` fresh alloc, stack-`struct` writes, `SLOT_TAG_WEAK` stores, `val == 0` (base SSCC), `Leaf` values | **No SSCC barrier** in base SSCC | Under opt-in `--sscc-compress-scc`, overwriting a strong slot on a `MayCycle` receiver with `0` or a scalar/leaf **still** triggers the `HDR_FLAG_IN_COMPRESSED_SCC` overwrite guard (§3.3). |

#### 3.3 Guardrail C: Generational Witness Sets (`S_new / S_old`), Completeness, and Figure-8 Split Safety

**Hazard (Figure-8 cycle edge-deletion split).** Suppose a live strongly connected component consists of two cycles $C_1 = (a \to b \to a)$ (witness $a$) and $C_2 = (c \to d \to c)$ (witness $c$) joined by bridges $b \to c$ and $d \to a$ (witness $d$). If naive SCC compression dropped $a$ and $c$ and kept only $d$ in $S_{\text{old}}$, and the mutator later executed `d.g = none` (clearing a link—*not* a cycle-closing store!) and dropped external roots to $\{a, b\}$, then $C_1$ would become an unreachable strong cycle unreachable from $d$ and **leak permanently**.

**Base SSCC (`S_new / S_old`, default when `--cycle-collector=sscc` — NEVER drops live-cycle witnesses).**

- The runtime maintains two thread-local $O(1)$-indexed witness sets `S_NEW` and `S_OLD` (reusing the `PurpleBuffer { nodes: Vec<(i64, usize)>, indices: HashMap<(i64, usize), usize> }` swap-remove layout from `runtime.rs:4131-4167`), plus cached `Cell<usize>` lengths `S_NEW_COUNT` and `S_OLD_COUNT`.
- **Header-bit layout (zero ABI or alignment change):** On `TalqorObjectHeader::vtable_ptr` (`+16`, 8-byte aligned, `HDR_VTABLE_PTR_MASK = !7`), all 3 low bits are already occupied (`PURPLE = 1`, `HAS_WEAK = 2`, `ACYCLIC = 4`). Because `br-*` and `sscc` are mutually exclusive **compile-time** modes (§5.1), under `--cycle-collector=sscc` we alias the bits in place (without altering `dynamic_object_layout`'s 8-byte-aligned `inline_meta` at `24 + 16*n`):
  - Bit 0 (`1`): `HDR_VTABLE_FLAG_IN_WITNESS` (aliases `HDR_VTABLE_FLAG_PURPLE`; set iff `(TAG_OBJECT, ptr) ∈ S_NEW ∪ S_OLD`, preventing duplicate insertion across generations).
  - Bit 1 (`2`): `HDR_VTABLE_FLAG_HAS_WEAK` (unchanged).
  - Bit 2 (`4`): `HDR_FLAG_IN_COMPRESSED_SCC` (aliases `HDR_VTABLE_FLAG_ACYCLIC`; always `0` in base SSCC; `initial_header_vtable_ptr` MUST NOT set `ACYCLIC` under `sscc`, and `talqor_obj_clone` MUST strip bits 0 and 2).
  - On `TalqorList`, `+40 flags: u64` uses `LIST_FLAG_GC_BUFFERED` (bit 1, `2`) as `IN_WITNESS` and reserves `LIST_FLAG_IN_COMPRESSED_SCC` (bit 8, `256`). On `TalqorTuple`, `TalqorDict`, `TalqorClosure`, `TalqorIterator`, and `TalqorTask`, replace `gc_buffered: bool` with `gc_flags: u8` (`GC_FLAG_BUFFERED = 1 << 0`, `GC_FLAG_IN_OLD = 1 << 1`, `GC_FLAG_IN_COMPRESSED_SCC = 1 << 2`).
  - **Codegen TBAA rule:** Because `vtable_ptr` bit 0/2 and `TalqorList.flags` mutate across barriers and GC, neither load may ever be annotated `!invariant.load`.
- **Inline write barrier** (at unproved `TAG_OBJECT` strong store sites, immediately after step 4 of the atomic store sequence, skipped when `y == 0`):
  ```c
  if (y != 0 && (x->vtable_ptr & HDR_VTABLE_FLAG_IN_WITNESS) == 0) {
      talqor_sscc_record_witness(TAG_OBJECT, x); // cold; passes site_id in diag mode
  }
  ```
  `talqor_sscc_record_witness` verifies `is_cycle_capable_node(tag, ptr)` (catching erased `TyKind::Object` and non-object containers), sets `IN_WITNESS`, inserts `(tag, ptr)` into `S_NEW`, increments `sscc_witnesses_inserted`, and triggers minor/major collection only when `ARC_RELEASE_DEPTH == 0 && !IN_GC`.
- **Collection algorithm (Minor vs. Major):**
  - **Minor collection** drains `S_NEW` only (clearing `IN_WITNESS` on drained entries). Entries already in `S_OLD` keep `IN_WITNESS == 1` untouched; whenever survivor promotion considers a node whose `IN_WITNESS` bit is already `1`, skip re-inserting it into `S_OLD` to avoid duplicates across generations.
  - **Major collection** (also invoked by explicit `gc_collect()` and `runtime_counters_reset()`) drains **both** `S_NEW` and `S_OLD` (clearing `IN_WITNESS` on all drained entries).
  - Let $W$ be the drained root list.
    1. **Mark Gray:** BFS over all outgoing strong cycle-capable edges starting from live nodes in $W$, constructing `visited: HashMap<(i64, usize), i64>` initialized to `current_strong_ref_count` and decrementing `trial_rc` by `1` per traversed strong edge. *(Notice `visited` is closed under outgoing strong cycle-capable edges.)*
    2. **Rescue Black:** BFS from all `u ∈ visited` with `trial_rc(u) > 0` across outgoing strong cycle-capable edges inside `visited`, yielding `live_set`. *(Notice `live_set` is also closed under outgoing strong cycle-capable edges.)*
    3. **Survivor classification (Tarjan SCC on induced subgraph `G[live_set]`):** Run linear-time $O(|V_{\text{live}}| + |E_{\text{live}}|)$ Tarjan SCC on `G[live_set]`. For every drained witness $w \in W \cap \text{live\_set}$:
       - If $w$ lies in a **trivial** SCC of `G[live_set]` ($|K| = 1$ and no self-loop): because `live_set` is closed under outgoing strong cycle-capable edges, $w$ lies on **no** strong cycle anywhere in $G_{\text{heap}}$. **Discard $w$ permanently** (leaving `IN_WITNESS = 0`).
       - If $w$ lies in a **non-trivial** SCC of `G[live_set]`: **promote $w$ to `S_OLD`** and re-set `IN_WITNESS = 1` (and `GC_FLAG_IN_OLD` where applicable). **Never drop $w$.**
    4. **Collect White:** Let `white_set = visited \ live_set`. (a) Invalidate `WeakControlBlock`s for all white `TAG_OBJECT`s; (b) zero intra-cycle slots and collect `external_releases`; (c) deallocate all white node shells—removing each freed white node from **both** `S_NEW` and `S_OLD` if its `IN_WITNESS` bit is set (essential so a minor scan never leaves a dangling pointer in `S_OLD`!), and decrementing `LIVE_CYCLE_CAPABLE_OBJECTS`; (d) run `talqor_arc_release` on `external_releases`.
    5. **Fixed-point cascade:** For **major** collections (and explicit `gc_collect()`), repeat steps 1–4 (draining `S_NEW ∪ S_OLD`) while `!white_set.is_empty()`, eliminating the `GC_MAX_CASCADE_ROUNDS = 4` leak cliff (`runtime.rs:4128`) on arbitrarily long bridged cycle chains $C_1 \to T_1 \to C_2 \to \dots \to C_k$ (termination is guaranteed because each non-empty round strictly reduces $|\text{dom}(H)|$).
- **Amortized trigger thresholds:** Let $L = \text{LIVE\_CYCLE\_CAPABLE\_OBJECTS}$ and `SSCC_MIN_THRESHOLD = 4096`.
  - **Minor trigger** (checked in `talqor_sscc_record_witness` when `ARC_RELEASE_DEPTH == 0 && !IN_GC`): fires when $|S_{\text{new}}| \ge \max(4096, \lfloor L / 2 \rfloor)$.
  - **Major trigger** (checked at minor trigger **and** on cycle-capable allocation whenever $|S_{\text{old}}| > 0$ — zero overhead when $|S_{\text{old}}| = 0$!): fires when `cycle_allocs_since_major >= T_major`, where
    $$T_{\text{major}} = \max\!\left(4096,\; 2 \cdot |S_{\text{old}}|,\; \lfloor L / 2 \rfloor\right).$$
    Checking `cycle_allocs_since_major` on cycle-capable allocation guarantees that even if a program detaches an `S_OLD` cycle and subsequently performs only `FreshDisjoint` (zero-barrier) allocations, the detached cycle is reclaimed within $O(L)$ memory while keeping live-cycle rescanning amortized $O(1)$ per allocation.

**Optional Major-GC Safe DFS-FVS Compression (`--sscc-compress-fvs`, default `off`, Milestone 4.0e — 2026-12-19 Revision ⑤).** Guided by Theorem 2.3 (DFVS necessity without overwrite guards), safe witness compression stays strictly inside the space of valid DFVSs during **Major GC only** (`formal/sscc/SPEC.md` §6.1):
1. During Major GC Phase 2b on $G_{\text{cyc}}[\text{live\_set}]$, track an explicit 3-color DFS active-path flag `on_call_stack[v]` (Gray = currently on iterative DFS `call_stack`, **not** Tarjan's `on_stack`, which includes already-finished intra-SCC cross-edges) and record every back-edge target $v$ where `on_call_stack[v] == true`.
2. For each non-trivial live SCC $K \subseteq \text{live\_set}$, let $W_K = W_0 \cap K$ and $F_K = F_{\text{tgt}} \cap K$. By the 3-color DFS finish-time lemma ($f(x) > f(y)$ on all non-back-edges), $F_K$ is a valid DFVS of $G_{\text{cyc}}[K]$. Promote $W'_K = F_K$ if $|F_K| < |W_K|$ else $W_K$ into $S_{\text{old}}$, setting `IN_WITNESS = 1` (and `IN_OLD = 1`) on every node in $W'_K$ (including newly elected nodes $v \in F_K \setminus W_0$).
3. Preserves $G_{\text{heap}}[V \setminus W']$ is a DAG, Soundness, and Major GC Completeness **with zero overwrite guards and zero extra header bits** (`SPEC.md` Theorem 6.2). Evaluated independently in Milestone 4.0e Configuration E; retained as opt-in unless empirical evidence justifies default activation.

**Experimental Single-Witness SCC Compression (`--sscc-compress-scc`, default `off` — Known Split-Failure Counterexamples, Non-Normative).** Single-witness SCC compression (`--sscc-compress-scc`) intentionally breaks the DFVS invariant by retaining only one representative $r \in K$ per non-trivial SCC and attempting to compensate via `HDR_FLAG_IN_COMPRESSED_SCC` + survival-ordered overwrite and cold-free guards (`runtime_sscc.rs:480-509`). Independent review and reproduction on `d8b796a` confirmed **two deterministic completeness-failure counterexamples** under `--sscc-compress-scc` (while Base SSCC has `0` leaks on both; detailed step-by-step traces in `formal/sscc/SPEC.md` §6.2):
1. **Minimal 2-node self-loop (`A -> B`, `B -> A`, `B -> B`):** Major GC #1 elects `A` as sole rep ($S_{\text{old}} = \{A\}$), drops `B`, marks both compressed; deleting `B -> A` hits `old_val = A` already in $S_{\text{old}}$ (overwrite guard no-op); Major GC #2 classifies `{A}` as trivial (discarded + `clear_compressed(A)`) and `{B}` as non-trivial with `drained_in_scc == ∅` (no rep elected!); dropping roots frees `A` (uncompressed, cold-free guard skipped) and **leaks `B` permanently**.
2. **4-node asymmetric SCC split (`A -> B -> C <-> D`, `D -> A`):** Major GC #1 elects `A` (or `B`); deleting `D -> A` hits `old_val = A ∈ S_old` (overwrite guard no-op); Major GC #2 discards trivial `{A}, {B}` with `clear_compressed` and leaves non-trivial `{C, D}` unwitnessed; dropping roots frees `A, B` and **leaks `C <-> D` permanently**.

Consequently, `--sscc-compress-scc` remains **strictly experimental, default `off`, and outside the verified Base SSCC proof boundary** (kept as a permanent regression/ablation artifact alongside both exhaustive-representative counterexamples in Milestone 4.0c). Its legacy 4-step mechanism (for reference only):
1. Retain one representative $r \in K$ in `S_OLD` and set `HDR_FLAG_IN_COMPRESSED_SCC` on all $u \in K$;
2. On strong slot overwrite/removal from compressed $u$, re-insert surviving `old_val` (`rc > 1` before release) into `S_NEW`;
3. On cold-free (`rc(u) == 0`) of compressed $u$, insert surviving strong cycle-capable children into `S_NEW`;
4. On Major GC, clear `HDR_FLAG_IN_COMPRESSED_SCC` on trivial-SCC nodes (which interacted with the unwitnessed-SCC omission above to produce the 2-node and 4-node leaks).

---

### 4. Frozen MidMIR/LowMIR Verification and Codegen Contract

#### 4.1 `MidVerifier` and `LowVerifier` Structural & Arithmetic Parity Invariants

1. **Unassigned locals (`ZeroInit`, replacing `Undef`):** Rename `MidValueDefinition::Undef` (`mid.rs:106`) and `LowValueDefinition::Undef` (`low.rs:159`) to **`MidValueDefinition::ZeroInit`** and **`LowValueDefinition::ZeroInit`**. Because `MirBuilder` relies on zero-initialized locals (e.g., emitting `talqor_arc_release(tag, local)` before first assignment on loop-scoped `let`/`let weak` and returning unassigned temps on default returns), every non-parameter source local has at most one `ZeroInit` SSA value dominating the entire function, representing deterministic all-zero bits: `Int64`/`I64` $\to$ `0`, `Float64`/`F64` $\to$ `+0.0` (`0x0000_0000_0000_0000`), `Bool`/`I1` $\to$ `false`, `None`/`Unit` $\to$ `0`, `Pointer(_)` $\to$ `null` (`0`), `Any` / scalar `Nullable` $\to$ raw `0i64` payload word (not `SENTINEL_*_NONE`; explicit `none` writes the sentinel/tag separately) — **never** LLVM `undef` or `poison`. `Void` `ZeroInit` entries remain permitted in value tables (since `MirLocal` may have `TyKind::Void`), while `MidVerifier::verify_operand` and `LowVerifier::verify_operand` MUST **reject** any operand with `ty == Void`. Every `ZeroInit` must match a valid `source_local`; pointer-typed `ZeroInit` carries runtime value `0` (no-op `retain(0)`/`release(0)`, reachability `Leaf`, never `Fresh` or `UniqueOwned`). `LowVerifier::verify_operand` also enforces exact constant operand types (`ConstInt(_) => I64`, `ConstFloat(_) => F64`, `ConstBool(_) => I1`).
2. **Strict `Branch`, `Guard`, and `Assume` condition types:** `MidVerifier` strictly requires `cond.ty == TyKind::Bool` (exact equality — NOT `mid_value_type_compatible`, which accepted `TyKind::Any`!) on `MidTerminator::Branch`, `MidMemoryOp::Guard`, and `MidMemoryOp::Assume`; `LowVerifier` strictly requires `cond.ty == LowType::I1` on `LowTerminator::Branch`, `LowOp::Guard`, and `LowOp::Assume`, matching `docs/spec/semantics.md §1.3`.
3. **Default zero returns & CFG well-formedness:** Every function has a non-empty entry block `b0` with zero predecessors; unreachable blocks are forbidden; every block ends in an explicit terminator (`Return`, `ReturnVoid`, `Goto`, `Branch`). Because both `codegen/mod.rs:744-749` and `codegen/llvm.rs:4770-4783` assign `TyKind::None` a **non-void `i64` return ABI**, `ReturnVoid` is permitted **strictly** when `return_ty` is `TyKind::Void` (`LowType::Void`) — **never** `TyKind::None` / `LowType::Unit`. All non-`Void` functions (including `None`/`Unit`, returning `0i64`) must emit an explicit ABI-compatible `Return` on every exit (forbidding `Bool <-> non-Bool` mismatches on `Return`); synthesized implicit fallthrough tails must return the deterministic typed zero value (`0`, `+0.0`, `false`, or null `0`). `sret` struct-returning functions write directly to `*sret` and terminate with `ReturnVoid`.
4. **ADR 0013 layout invariants & canonical `LowType` mapping:**
   - Currently `LowType::from_tykind` (`low.rs:66-89`) erases `TyKind::Class(_)`, `TyKind::List(_)`, `TyKind::Nullable(_)`, and `TyKind::Any` to `LowType::I64`. While all pointer-shaped values remain 64-bit on the C ABI (ADR 0011), Phase 3 freezes the **layout-aware `LowType::from_tykind_with_layouts` contract** (eliminating ambiguity for 3B/3C native LowMIR codegen; adding `LowPointerKind::Weak` and `LowPointerKind::StructSlot`):
     - `TyKind::Class(C)` (`!is_structure`) $\to$ `LowType::Pointer(LowPointerKind::Object)`
     - `TyKind::Class(S)` (`is_structure`, stack-allocated) $\to$ `LowType::Pointer(LowPointerKind::StructSlot)` (headerless, `max(8, 8 * num_slots)` bytes, `8`-byte aligned)
     - `TyKind::Nullable(Class(S))` (`is_structure`, i.e. `Struct?`) $\to$ **`LowType::Pointer(LowPointerKind::Object)`** (heap-boxed with `24 B` `TalqorObjectHeader` and `META_IS_STRUCTURE` per ADR 0013 §2.2.7, null = `0` — **not** `Pointer(StructSlot)`)
     - `TyKind::List(_)` $\to$ `LowType::Pointer(LowPointerKind::List)` (both typed `list[T]` and dynamic `list[any]`)
     - `TyKind::Nullable(inner)` where `inner` is an ARC pointer / non-struct `Class` / `List` $\to$ `LowType::Pointer(kind(inner))` (null = `0`)
     - `weak C?` $\to$ `LowType::Pointer(LowPointerKind::Weak)` (`SLOT_TAG_WEAK = 15`, null = `0`)
     - `TyKind::Nullable(scalar)` (`int?`, `float?`, `bool?`) and `TyKind::Any` $\to$ `LowType::I64` payload paired with an explicit sibling `LowType::I64` tag in registers and `2` contiguous 8-byte slots (`SLOT_TAG_DYNAMIC_PAYLOAD`, `SLOT_TAG_DYNAMIC_TAG`) in `class`/`struct` layouts.
   - `LowVerifier` enforces `8`-byte alignment on all object/list/struct header and slot accesses, frozen offsets (`TalqorObjectHeader`: `+0 ref_count`, `+8 type_id`, `+16 vtable_ptr`, `+24 + 8*k slot_k`; `TalqorList`: `+0 ref_count`, `+8 len`, `+16 data_ptr`, `+24 cap`, `+32 elem_tag`, `+40 flags`), and `slot_idx < meta.num_slots` against `MirTypeLayout`. (During the Milestone 3A transition prior to 3C native lowering, legacy `I64` addresses remain accepted solely for `LowType::from_tykind` compatibility where explicitly gated, tightening to strict `Pointer(_)` on typed ops in 3C.)
5. **Deterministic arithmetic & dual-backend semantic parity (`paper/talqor_advice.md` #4):**
   - **Integer `/` (`BinaryOp::Div` on `Int64`):** Truncating toward zero; `rhs == 0` **or** `(lhs == i64::MIN && rhs == -1)` MUST trigger a **deterministic trap** (`@llvm.trap()` on LLVM 18 via `emit_checked_sdiv`, matching Cranelift `sdiv` — never LLVM `sdiv` UB). MIR/MidMIR constant folding MUST NOT fold `x / 0` or `i64::MIN / -1`. When `rhs` is a compile-time constant `c ∉ {0, -1}`, backends may emit direct unguarded `sdiv`.
   - **Integer `%` (`BinaryOp::Mod` on `Int64`):** Truncated remainder; `rhs == 0` MUST trigger a **deterministic trap**; `(lhs == i64::MIN && rhs == -1)` MUST evaluate to **`0`** on **both** Cranelift (`srem`) and LLVM 18 (`emit_checked_srem`). Constant `c == -1` folds to `0`; constant `c ∉ {0, -1}` emits direct unguarded `srem`. Dynamic trap branches carry cold branch weights (`llvm.expect.i1(..., false)` / `!prof`). In `MidMIR`/`LowMIR`, integer `Div` and `Mod` that may trap (i.e., divisor not statically known `∉ {0, -1}`, or `!= 0` for `Mod` when `rhs == -1`) carry effect `Control` (not `Pure`) and MUST NOT be eliminated by dead-code elimination (`dce.rs`).
   - **IEEE-754 `f64` comparisons:** Both backends MUST emit `OEQ` (`==`, `-0.0 == +0.0` true, `NaN == NaN` false), **`UNE`** (`!=`, `NaN != NaN` true, `NaN != 1.0` true, equivalent to `!(a == b)`), and `OLT`/`OLE`/`OGT`/`OGE` (all `false` on `NaN`).
   - **Floating-point `%` (`BinaryOp::Mod` on `Float64`):** Both Cranelift and LLVM 18 MUST call `talqor_fmod(f64, f64) -> f64` (replacing LLVM `build_float_rem` at `codegen/llvm.rs:4325`; `talqor_fmod` is already declared at `llvm.rs:808`), guaranteeing bit-identical parity on `-0.0`, `±Inf`, `NaN`, and `x % 0.0`.
   - **Float constant identity & no fast-math:** All `MidMIR`/`LowMIR` constant-folding, SCCP, GVN, and lattice joins MUST key `ConstFloat(f64)` by `f64::to_bits()` (never derived `f64` `PartialEq`, avoiding `NaN != NaN` non-convergence and `-0.0 == +0.0` collapse). Fast-math flags (`fast`, `reassoc`, `nnan`, `ninf`, `nsz`) and **floating-point induction-variable strength reduction** (currently active in `crates/talqor/src/mir/opt/scalar_loop.rs:1098-1165`) are **strictly forbidden** unless an explicit opt-in `--fast-math` flag is passed.
6. **Verified bounds checks (`paper/talqor_advice.md` #5):** Phase 2 `LowProofKind::BranchBounds` checks only a dominating `Lt(index, upper_bound)` branch without verifying `0 <= index`, `upper_bound <= len(container)`, or absence of critical edges on `guarded_block` (`low.rs:2139-2146` is unsound when `guarded_block` has multiple predecessors). In Milestones 3B–3C, `LowVerifier` requires (a) true-edge dominance (`guarded_block` has unique predecessor `proof.definition.block`), (b) verified lower bound `0 <= index` and upper bound `upper_bound <= len(container)` (ABCD-style monotonic induction variable witness `LowProofKind::IndVarBounds`), and (c) no intervening length-mutating `LowEffectFlow` instruction between the `len` load and the unchecked load/store.

#### 4.2 Layer 2: Cross-Function `Move` / `Borrowed` `CallAbi` and Cross-Block SROA

Keep `ArgumentAccess` (`low.rs:222-228`: `None | Read | Write | ReadWrite | Capture`) strictly focused on memory-access and escape effects (clarifying that `Capture` encompasses heap stores, global stores, escaping returns, `extern "C"`/closure/task captures, and **`talqor_weak_downgrade`**), and add orthogonal `ParamOwnership` and `ReturnOwnership` fields to `CallAbi` (`low.rs:240-247`) and `LowSignature` (`low.rs:112-116`):

```rust
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ParamOwnership {
    /// Non-ARC scalar, Unit, Void, or by-value struct copy (no ARC transfer).
    None,
    /// Non-owning borrowed handle (+0). Caller keeps an owning root live across the call.
    /// Callee MUST NOT release without retaining. Unless `argument_access[i] == Capture`,
    /// callee MUST NOT store into heap/global, return without retaining, or call `talqor_weak_downgrade`.
    Borrowed,
    /// Owning transfer (+1). Caller passes a live owning value (Fresh/UniqueOwned/Owned/Shared/Immortal),
    /// transitioning the caller's binding to `Consumed`. Callee owns release/forwarding on all exits.
    Move,
    /// Exclusive owning transfer (+1, rc == 1, in_deg_heap == 0, has_weak == 0).
    /// Caller MUST pass `Fresh` or `UniqueOwned` (becoming `Consumed`) and MUST NOT pass any
    /// aliasing `Borrowed` argument in another slot of the same call.
    MoveUnique,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ReturnOwnership {
    /// Void, Unit, or non-ARC scalar.
    None,
    /// Caller receives one owning ARC reference (+1); callee transfers ownership (`Shared`/`Owned`).
    Owned,
    /// Caller receives an exclusive newly allocated/unaliased reference (+1, rc == 1,
    /// in_deg_heap == 0, has_weak == 0); equivalent to `returns_fresh == true`.
    Fresh,
    /// Non-owning borrowed handle tied to the lifetime of `param_index` (e.g. `talqor_task_get_local_ptr`).
    /// INVALID if `param_index == Some(i)` and `param_ownership[i] ∈ {Move, MoveUnique}` (would dangle).
    Borrowed { param_index: Option<usize> },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallAbi {
    pub convention: CallConvention,
    pub params: Vec<LowType>,
    pub return_ty: LowType,
    pub argument_access: Vec<ArgumentAccess>,   // len == params.len()
    pub param_ownership: Vec<ParamOwnership>,   // len == params.len()
    pub effects: CallEffects,
    pub returns_fresh: bool,                    // invariant: == matches!(return_ownership, ReturnOwnership::Fresh)
    pub return_ownership: ReturnOwnership,
}
```

**ABI and exclusivity contract:**

- **Direct `CallConvention::Talqor` calls:** `LowVerifier` checks `abi.param_ownership` and `abi.return_ownership` against the callee's canonical `LowSignature`. Internal functions may adopt `Borrowed` (zero entry retain, zero exit release when uncaptured), `Move` (eliminating caller release + callee entry retain, e.g., `Towers::push_disk(self: Borrowed(ReadWrite), d: Move(Capture), pile: None)`), or `MoveUnique` (preserving `UniqueOwned` into the callee).
- **Exported, `FuncAddr` address-taken, `Closure`, and `extern "C"` boundaries:** Retain the frozen ADR 0011 convention (`Borrowed` pointer parameters with `ArgumentAccess::Capture` by default—including `TyKind::Any -> Capture` in Milestone 3A—and `Owned`/`None` return, except explicitly whitelisted borrowed runtime getters such as `talqor_task_get_local_ptr` and `talqor_task_get_awaiting`), using thin wrapper thunks if an exported function also has a direct `Move` internal specialization.
- **Call-site exclusivity:** If `param_ownership[i] == MoveUnique`, `MayNotAlias(args[i], args[j])` MUST hold for all `j != i`. If `param_ownership[i] == Move` and `param_ownership[j] == Borrowed` (`i != j`), `args[j]` MUST NOT borrow from the exact owning handle consumed by `args[i]` (otherwise callee destruction of `args[i]` would dangle `args[j]`; the caller must retain `args[j]` first). `ReturnOwnership::Borrowed { param_index: Some(i) }` is strictly forbidden whenever `param_ownership[i] ∈ {Move, MoveUnique}` (the returned borrow would immediately dangle upon callee drop of parameter `i`).
- **Cross-block SROA and stack promotion:** A local `ObjAllocFixed` (or fixed-length local list) `x` may be stack-promoted or scalar-replaced across blocks iff `x` remains strictly within `{Fresh, UniqueOwned, Owned}` at every reachable `MidEffectId`, never crosses an `await` suspension point, never has `talqor_weak_downgrade` invoked on it, never has its address compared against an escaping pointer without preserving identity, and—if inside a loop—is `Consumed`/dead before the loop back-edge so its storage hoists to a single fixed-size entry-block `StackSlot` / `alloca` (preventing unbounded stack growth). SROA promotes fixed-offset fields directly into SSA `MidBlockParam`s and emits deterministic cleanup for any inner ARC pointer fields on overwrite and scope exit.

#### 4.3 `LowProofKind::AcyclicStoreWitness` and `LowVerifier` Rejection Rules

Extend `crates/talqor/src/mir/low.rs` (`L426-454`) with:

```rust
pub type SccId = u32;
pub const SCC_ID_UNIVERSAL: SccId = 0;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MayNotAliasReason {
    /// Stored value is statically null (`0` / `None`), or receiver and value
    /// have disjoint concrete nominal types (no subtype overlap; excludes
    /// `List(Any)` and all `v_top` dynamic containers).
    NullOrDisjointTypes,
    /// Receiver is `Fresh` at `alloc_site` strictly dominating the store,
    /// and `value` is a live unconsumed operand defined strictly prior to `alloc_site`.
    ReceiverFreshAfterValue,
    /// Stored value is `Fresh` at its defining site strictly dominating the store,
    /// and `receiver` is a live unconsumed operand defined strictly prior to it.
    ValueFreshAfterReceiver,
    /// Receiver is `UniqueOwned`/`Fresh` (`rc == 1`, `in_deg_heap == 0`, `has_weak == 0`)
    /// and `value` is a distinct (`value != receiver`), simultaneously live owning (+1)
    /// handle (`Fresh`/`UniqueOwned`/`Owned`/`Shared`, never `Borrowed`).
    UniqueReceiverDistinctOwner,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AcyclicWitnessReason {
    /// Distinct SCCs in closed-world `G_T`, or at least one trivial (acyclic) SCC.
    /// Falsifies Theorem 2.1(1).
    DiffScc {
        receiver_scc: SccId,
        value_scc: SccId,
        receiver_cyclic: bool,
        value_cyclic: bool,
    },
    /// Receiver is `Fresh` at `effect_token` AND `MayNotAlias(receiver, value)`.
    /// Falsifies Theorem 2.1(2).
    FreshDisjoint {
        alloc_site: LowProofDefinition,
        non_alias: MayNotAliasReason,
    },
    /// Receiver is `UniqueOwned` at `effect_token` AND `MayNotAlias(receiver, value)`.
    /// Falsifies Theorem 2.1(2).
    UniqueOwnedDisjoint {
        non_alias: MayNotAliasReason,
    },
    /// Stored value is `Leaf` (null, scalar, `Immortal`, or zero strong edges into `V_T`).
    /// Falsifies Theorem 2.1(3).
    LeafVal,
}
```

Add the variant to `LowProofKind`:

```rust
AcyclicStoreWitness {
    receiver: LowOperand,
    value: LowOperand,
    effect_token: MidEffectId,
    reason: AcyclicWitnessReason,
},
```

Every strong mutable heap store in `LowOp` (`ObjStore`, `TypedListStorePtr`, `TypedListPushPtr`, `ListSet`, `DictSet`, `TupleSet`, `ClosureSetEnv`, `TaskOp::FrameStore`) carries `acyclic_witness: Option<LowProofId>` (`None` $\implies$ emit SSCC write barrier; `Some(pid)` $\implies$ elide SSCC write barrier in base SSCC).

**Mandatory `LowVerifier` rejection rules (R1–R10):**

- **R1 (Binding, dominance & effect freshness):** Reject if `pid` is out of bounds, not an `AcyclicStoreWitness`, supplied to a non-store unchecked op (e.g. `VectorLoadUnchecked` / `ListLoadUnchecked`), does not dominate the consuming store, mismatches the store's `receiver` or `value` operands, or if `effect_token != store.effect_flow.input` (forbids reusing a stale witness across an intervening effect or loop back-edge). *(In `low.rs:1747-1750`, extend `verify_proofs` so `AcyclicStoreWitness` proofs are validated directly against their defining/consuming store site rather than requiring `LowOp::Guard`.)*
- **R2 (`DiffScc`):** Reject if `receiver_scc == SCC_ID_UNIVERSAL || value_scc == SCC_ID_UNIVERSAL` (since `SCC_ID_UNIVERSAL` collapses supertypes `Any`/`Object` and unknown/erased types together with open containers, which could dynamically alias a member of the same cyclic SCC — e.g. `x: any = n; n.next = x` or `a: any = n.items; append(a, n)`), if `receiver_cyclic && value_cyclic && receiver_scc == value_scc`, or if either `(scc, cyclic)` disagrees with the module's recomputed closed-world Tarjan SCC map (including rejecting any `Any`/`Object`/opaque/missing-`source_ty` operand whose `scc != SCC_ID_UNIVERSAL` or `cyclic != true`).
- **R3 (`LeafVal`):** Reject unless `value` is `ConstInt(0)` / `None` or classified as `Leaf` (or `Immortal`) in the module's reachability map.
- **R4 (`FreshDisjoint` — Guardrail A):** Reject if `receiver` is not a `LowOperandKind::Value(rx)` with `own(rx, effect_token) == Fresh`, if `alloc_site` does not refer to `rx`'s defining `Allocate` or `returns_fresh` `Call`, or if any `LowEffectFlow` path from `alloc_site` to `effect_token` executes an aliasing/capturing/`weak_downgrade`/`Unknown` effect on `rx` (or passes `rx` to a `Capture` argument).
- **R5 (`UniqueOwnedDisjoint` — Guardrail A):** Reject if `own(rx, effect_token) ∉ {Fresh, UniqueOwned}` or if any intervening effect could increment `rc(rx)`, create a heap edge to `rx`, or call `talqor_weak_downgrade(rx)`.
- **R6 (Zero `Borrowed + rc == 1` bypass — Guardrail A):** Reject unconditionally if `own(rx, effect_token) == Borrowed` (even if a dominating `Guard` or `Branch` proves `rx.rc == 1`).
- **R7 (Self-store & `MayNotAlias` — Guardrail B):** For both `FreshDisjoint` and `UniqueOwnedDisjoint`, reject if `receiver == value` or if the `MayNotAliasReason` fails its exact structural check from §3.2 (in particular, rejecting `UniqueReceiverDistinctOwner` whenever `value` is `Borrowed`, `Immortal`, `Consumed`, `ZeroInit`, or an un-retained `Copy` alias of `receiver`).
- **R8 (Ownership linearity & call-site exclusivity):** Reject any use of `Consumed`, double-consume, `Release`/`Move`/`MoveUnique` of `Borrowed`, `Borrowed` escaping its owner's dominating live range, `MoveUnique` aliasing another call argument, `ReturnOwnership::Borrowed { param_index: Some(i) }` referencing a `Move`/`MoveUnique` parameter, `Immortal` without a static definition, or `CallAbi` mismatch against the callee's `LowSignature`.
- **R9 (No unguarded raw strong heap stores — Guardrail B):** Reject any raw `LowOp::Store` targeting a strong pointer or `DynamicAny` slot of a `MayCycle` heap allocation that bypasses the typed `acyclic_witness`-bearing store instruction.
- **R10 (Bounds-proof soundness):** Reject any unchecked list/vector/slice load/store whose `BranchBounds`/`IndVarBounds` proof lacks unique-predecessor true-edge dominance, `0 <= index`, `upper_bound <= len(container)`, or crosses a length-mutating effect.

#### 4.4 Pure Acyclic `decref`, Inline `TAG_LIST` Release, and Diagnostic Missing-`weak` Reporting

1. **Pure acyclic `decref` (`--cycle-collector=sscc`, activated in Milestone 3C):**
   - For **both** `TAG_OBJECT` and `TAG_LIST` across Cranelift AOT and LLVM 18 (all 4 release sites in `codegen/llvm.rs`: `BackendRuntimeFastPath::ArcRelease`, `emit_release_if_nonnull`, `emit_arc_cleanup` locals, and `emit_arc_cleanup` stack-struct slots; and mirrors in `codegen/mod.rs`), inline release collapses to pure acyclic ARC:
     ```c
     if (p != NULL) {
         int64_t rc = p->ref_count;   // +0, !tbaa arc_rc
         if (rc > 1) {
             p->ref_count = rc - 1;
         } else {
             slow_free(p);            // cold talqor_arc_release(tag, p) or dedicated talqor_obj_slow_free(p)
         }
     }
     ```
     This completely eliminates the `+16 vtable_ptr` load, `HDR_VTABLE_FAST_DEC_MASK` (`5`) mask, and second compare on `TAG_OBJECT` (`codegen/llvm.rs:3234-3266`), as well as the `+40 flags` load on `TAG_LIST`. *(Checking `rc > 1` before calling `talqor_arc_release` preserves `debug_assert!(header.ref_count > 0)` at `runtime.rs:5347`; a dedicated cold `talqor_obj_slow_free` may alternatively be invoked after `--p->ref_count == 0`. Note: `TAG_STRING` has no inline `decref` and checks `IMMORTAL_STRING_REFCOUNT` inside `talqor_arc_release`; if non-string immortals are ever added in the future, this inline fast path MUST guard against decrementing a sentinel refcount such as `i64::MAX`.)*
   - Inside `talqor_arc_release`, when `--cycle-collector=sscc` is active (3C+), `rc_after > 0` returns immediately for **all** ARC tags without calling `buffer_object_purple_or_mark_acyclic` or `maybe_buffer_purple_candidate`.
   - **`IN_WITNESS` removal strictly on cold `slow_free`:** Only `destroy_released_object`, `destroy_released_list`, container `Drop`, and `dealloc_white_node_shell` inspect `IN_WITNESS` (`HDR_VTABLE_FLAG_IN_WITNESS` / `LIST_FLAG_GC_BUFFERED` / `GC_FLAG_BUFFERED`) — executing at most once per object lifetime — and remove `(tag, ptr)` from `S_NEW` or `S_OLD` in $O(1)$ without touching TLS when the bit is `0`.
2. **Inline `TAG_LIST` release under `br-fixed` / `br-adaptive` (Layer 1, safe for cyclic lists):**
   - Under `br-fixed` and `br-adaptive` (and in 3A–3B before `sscc` write barriers exist!), the inline `TAG_LIST` release fast path loads `rc` at `+0` (`tbaa.arc_rc`) and `flags` at `+40` (`tbaa.list_hdr`, non-invariant) and fast-decrements iff `(rc > 1) && ((flags & LIST_FLAG_FAST_DEC_MASK) != 0)` (where `LIST_FLAG_FAST_DEC_MASK = LIST_FLAG_GC_BUFFERED | LIST_FLAG_ACYCLIC = 66`, mirroring `HDR_VTABLE_FAST_DEC_MASK`).
   - `LIST_FLAG_ACYCLIC` is set at allocation **only** when `is_static_typed == true` and `!is_cycle_capable_elem_tag(elem_tag)` (`TAG_INT`, `TAG_FLOAT`, `TAG_BOOL`, `TAG_NONE`, `TAG_STRING`, `TAG_VECTOR`, `TAG_TENSOR`, `TAG_WEAK`) — **never** on dynamic lists (`!is_static_typed`, including `[none; 4]`, because `elem_tag` can later mutate `TAG_NONE -> TAG_LIST`), `list[Class]`, or `list[list[T]]`. Thus cyclic lists like `let a = []; append(a, a)` always enter `talqor_arc_release` on their first `rc > 1` decrement and are buffered purple.
   - **AOT counter accuracy:** Inline retain/release fast paths (`codegen/llvm.rs:3186, 3229` and Cranelift AOT `codegen/mod.rs:4240, 4270`) do not increment `ARC_RETAIN_CALLS`/`ARC_RELEASE_CALLS`; when compiling AOT with `--runtime-counters-json` enabled, **both** inline ARC retain and release fast paths MUST be disabled (calling the runtime, matching Cranelift JIT `is_jit == true`) so reported ARC counts are exact.
3. **Diagnostic-mode missing-`weak` witness reporting (`--sscc-diag-cycles`, default `off`):**
   - Each unproved strong store site receives a `u32` `site_id` indexing a read-only module table of `(owner_type, field_or_op, file, line, col)`. When `--sscc-diag-cycles` is enabled (zero overhead when off), `talqor_sscc_record_witness` records `(tag, ptr) -> site_id` in a thread-local side map `WITNESS_SITE`.
   - During `Collect White`, for each reclaimed white SCC, any white witness present in `WITNESS_SITE` is reported as `(Class.field, file:line:col)` (deduplicated with reclaimed-object count). When the site writes a `class` field of type `C` or `C?`, the diagnostic prints a non-blocking hint suggesting `weak field: C?` (respecting `docs/spec/semantics.md §16.1`, which restricts `weak` to nullable `class` references).
   - **Prohibition on silent rewriting:** The compiler MUST **NEVER** silently rewrite a `strong` field or binding to `weak`, as doing so alters object reachability and can cause premature expiration to `none`.

---

### 5. Same-Compiler Baselines, Layer 1 Representation, and 3-Layer Ablation Schema

#### 5.1 CLI, Runtime Configuration, and Bacon-Rajan Baselines (`br-fixed | br-adaptive | sscc`)

Both `talqor run` and `talqor build` expose `RuntimeConfigOptions` via `CompilationOptions` (`crates/talqor/src/lib.rs`), baked into AOT executable startup wrappers via `talqor_rt_configure(cycle_collector, allocator, compact_list)` — a **pure setter with zero environment-variable reads** (keeping the JIT RAII restore guard and unit tests deterministic; `#[cfg(test)]` stores active modes in `thread_local!` `Cell<i64>` so parallel `cargo test` threads never race) — followed once in the AOT startup wrapper by `talqor_rt_apply_env_overrides()`:

- **`--cycle-collector=br-fixed|br-adaptive|sscc`** (`CYCLE_COLLECTOR_BR_FIXED = 0`, `BR_ADAPTIVE = 1`, `SSCC = 2`):
  - `br-fixed` *(default through Milestones 3A–3B; permanently retained, never deleted)*: Phase 2D Bacon-Rajan 3-phase trial deletion with fixed `GC_PURPLE_THRESHOLD = 4096` (preserving existing auto-collection assertions such as `runtime.rs:9894`).
  - `br-adaptive`: Same Bacon-Rajan 3-phase trial deletion, with `LIVE_CYCLE_CAPABLE_OBJECTS` tracked across all cycle-capable allocations (incremented on alloc, decremented in **both** `destroy_released_*` and `dealloc_white_node_shell`; `LIST_FLAG_CYCLE_TRACKED` prevents drift on dynamic tag upgrades). Trigger threshold:
    $$T_{\text{br}} = \max\!\left(\text{ADAPTIVE\_PURPLE\_THRESHOLD},\; \lfloor L / 2 \rfloor,\; 4096\right).$$
    After each non-empty collection: if `reclaimed == 0` (false-positive scan), back off `min(max(cur * 2, L / 2), 1 << 20)`; if `reclaimed * 4 >= scanned`, shrink `max(cur / 2, L / 2, 4096)`; otherwise `min(max(cur, L / 2), 1 << 20)`. Reset to `4096` in `runtime_counters_reset()`. Eliminates the strawman-baseline objection on large live trees.
  - `sscc`: Store-Side Cycle Collection (§2–§4). **3A–3B safety rule:** Before Milestone 3C enables SSCC write barriers, `--cycle-collector=sscc` MUST NOT strip `decref` purple buffering in compiled code; it acts as a safe non-leaking stub (retaining `br-fixed` collection semantics while exposing the `talqor_sscc_record_witness` C-ABI hook) until 3C activates write barriers and pure acyclic `decref` atomically.
  - **Environment-override safety restriction:** `talqor_rt_apply_env_overrides()` reads `TALQOR_CYCLE_COLLECTOR`, `TALQOR_ALLOCATOR`, and `TALQOR_COMPACT_LIST` only (no `TALQOR_RUNTIME_COUNTERS_JSON`, so env-enabling cannot pay atomic counter cost without printing). `TALQOR_CYCLE_COLLECTOR` may switch **only** between `br-fixed` and `br-adaptive`; switching between `br-*` and `sscc` via environment variable is **forbidden** (rejected with a `stderr` warning and ignored, preserving the compiled-in mode) because `sscc` omits `decref` purple buffering in generated code while `br-*` omits SSCC write barriers.
- **`--allocator=system|slab`** (`ALLOCATOR_SYSTEM = 0`, `ALLOCATOR_SLAB = 1`; default `slab` in Milestone 3A alongside `br-fixed` and `compact_list = on`): selects Rust global `std::alloc` vs. bounded thread-local size-class slab (§5.2).
- **Ablation toggles:** `--no-compact-list` (disables inline `TalqorList` tail), `--no-inline-list-release` (disables `TAG_LIST` inline release fast path), `--no-layer1` (umbrella: `system` + `--no-compact-list` + `--no-inline-list-release`), `--no-ownership-opt` / `--no-mid-opt` (Layer 2 ablation in 3B+), `--no-sscc-elision` (emits SSCC barriers on all strong stores in 3C+), `--sscc-compress-fvs` (opt-in Major-GC safe 3-color DFS-FVS witness compression in 4.0e, default `off`), `--sscc-compress-scc` (experimental single-rep SCC compression, default `off`, known split counterexamples), and `--sscc-diag-cycles` (opt-in diagnostic reporting, default `off`).

#### 5.2 Layer 1: Compact Single-Allocation `TalqorList` and Bounded Thread-Local Slab Allocator

1. **Compact `#[repr(C)] TalqorList` (`56 B` header, 8-byte aligned):** Strictly preserves ADR 0013 §3.1 offsets `+0..+32` and deletes the dual `tags: Vec<i64>` / `data: Vec<i64>` allocations:
   ```text
   +0   ref_count: i64           // Frozen ADR 0013 ABI
   +8   len: i64                 // Frozen ADR 0013 ABI (sole source of truth; no shadow Vec::len)
   +16  data_ptr: *mut i64       // Frozen ADR 0013 ABI (inline +56, out-of-line buffer, or NonNull::dangling() when cap == 0)
   +24  cap: i64                 // Frozen ADR 0013 ABI (allocated element capacity)
   +32  elem_tag: i64            // Frozen ADR 0013 ABI (>= 0 homogeneous tagless; -1 = LIST_ELEM_DYNAMIC)
   +40  flags: u64               // TALQOR_LIST_FLAGS_OFFSET = 40
   +48  header_alloc_bytes: u32  // Exact original allocation size of header(+inline) block for dealloc after growth
   +52  _reserved: u32
   ```
   - `flags` bit layout: `LIST_FLAG_STATIC_TYPED = 1 << 0` (`1`), `LIST_FLAG_GC_BUFFERED = 1 << 1` (`2`), `LIST_FLAG_INLINE_BUF = 1 << 2` (`4`), `LIST_FLAG_HAS_TAGS = 1 << 3` (`8`, set iff `elem_tag == LIST_ELEM_DYNAMIC`), `LIST_FLAG_HDR_SLAB = 1 << 4` (`16`), `LIST_FLAG_BUF_SLAB = 1 << 5` (`32`), `LIST_FLAG_ACYCLIC = 1 << 6` (`64`), `LIST_FLAG_CYCLE_TRACKED = 1 << 7` (`128`), and `LIST_FLAG_IN_COMPRESSED_SCC = 1 << 8` (`256`, opt-in 3C+). `LIST_FLAG_FAST_DEC_MASK = 66`.
   - **Single allocation & packed `i8` tags:** Empty lists (`cap == 0`) allocate only the `56 B` header with `data_ptr = NonNull::dangling()` (**never** `null`, avoiding Rust `slice::from_raw_parts(null, 0)` UB). When `1 <= cap <= INLINE_LIST_MAX_CAP` (`64`) and `compact_list == on`, a single raw allocation of `56 + buf_bytes(cap, has_tags)` bytes holds header + payload (`INLINE_BUF = 1`, `data_ptr = hdr + 56`, recorded in `header_alloc_bytes`). Whenever `LIST_FLAG_HAS_TAGS` is set, packed `[i8; cap]` tags (covering all `TAG_*` values `-3..=15`, checked with `debug_assert!(i8::try_from(tag).is_ok())` and sign-extended `i8 as i64` on read; an 8x reduction over `Vec<i64>`) live inside the *same* buffer at `(data_ptr as *mut i8).add(cap * 8)` (`buf_bytes = cap * 8 + align_up_8(cap)`, computed with checked overflow arithmetic).
   - **Growth, `drop`, and safety invariants:** All `TalqorList` constructors (10 in `runtime.rs`, 2 in `runtime_tensor.rs`) and deallocators (`destroy_released_list`, `dealloc_white_node_shell`, and unit tests) must route through the unified alloc/free helpers (never raw `Box::new`/`Box::from_raw` and never constructing a self-referential `TalqorList` by value before moving). Growth or tag-plane promotion (`talqor_list_prepare_tag_write`) allocates a single unified out-of-line buffer, copies elements/tags, frees the old buffer **only** if `!INLINE_BUF && old_cap > 0`, clears `INLINE_BUF`, and preserves `header_alloc_bytes` so final destruction passes the original `Layout`. `LIVE_LIST_PTRS` unregistration MUST execute on every logical free (including before slab recycling) so pooled pointers cannot trigger false-positive `is_live_list_ptr` matches. Any test mock header (`MockTypedListHeader` in `codegen/mod.rs`) accessed by inline release MUST match the full `56 B` layout (`flags: 0, header_alloc_bytes: 56, _reserved: 0`).
2. **Bounded thread-local size-class slab allocator (`--allocator=slab`):**
   - Covers small allocations (size classes up to `256 B`, e.g. multiples of `8`/`16` bytes preserving `>= 8`-byte alignment for `HDR_VTABLE_PTR_MASK = !7` and `TalqorObjectHeader`/`TalqorList` layouts) backed by zero-initialized chunks with an 8-byte slot header storing `chunk_ptr`. **Recycled-slot zeroing:** unlike virgin bump slots, `chunk.free_head` pops are *not* zeroed; `talqor_obj_alloc_meta` and `alloc_dynamic_tagged_object` MUST call `write_bytes(p, 0, layout.size())` on recycled slots so uninitialized pointer fields remain `0` (ADR 0013 §1.3).
   - **Strict RSS cap:** Empty chunks (`live_count == 0`) are cached only up to `SLAB_MAX_IDLE_BYTES = 1 MB` (with per-class cap); excess empty chunks return immediately to `std::alloc::dealloc`, and cached empty chunks are freed on thread exit (`ThreadLocalSlab::drop`; `slab_free` guarded with `try_with` so post-TLS-teardown frees never pass a slab pointer to `std::alloc::dealloc`) and `runtime_counters_reset()`. This keeps `Storage x60` peak RSS at `~6 MB` (well below the `<= 10 MB` gate).
   - **Logical accounting & provenance parity:** `note_allocation` and `note_arc_deallocation` count **logical** object births and frees regardless of slab hit/miss, preserving `allocation_count == arc_deallocations` invariants across all leak tests. Per-block provenance (`LIST_FLAG_HDR_SLAB`/`LIST_FLAG_BUF_SLAB` for lists; `MIXED_ALLOCATOR_MODE` flipped on mode switch while objects/chunks are live, backed by `slab.owns_ptr(ptr)` over active chunk ranges for `TalqorObject`) prevents mismatched `system` vs. `slab` `dealloc` across mid-process mode switches in tests/JIT (with zero overhead in single-mode runs). `dealloc_white_node_shell` MUST route through the exact same slab-aware free path.
   - **ThinLTO + TBAA aliasing guard:** Slab `alloc` and `free` entry points MUST be marked `#[inline(never)]` so LLVM ThinLTO cannot reorder mutually disjoint TBAA accesses (e.g., `obj_field` at `+24` vs. `list_hdr.cap` at `+24` from `codegen/llvm.rs:112-141`) across a recycled slot. Because `validate_thinlto_runtime` (`crates/talqor-cli/src/main.rs:654-727`) does not hash `runtime.rs` source directly, any `TalqorList`/runtime ABI change MUST rebuild in the strict 3-step order (`build-thinlto.ps1` $\to$ `cargo build --release -p talqor-rt` $\to$ `cargo build --release -p talqor-cli --features llvm`).

#### 5.3 3-Layer Ablation Matrix and Scale Benchmark Protocol

All configurations below run on the **exact same Talqor compiler, same LLVM 18 backend, and monotonic `now_ns()` timer** (eliminating `SystemTime::now()` 1 ms quantization; `bench/awfy/talqor/*.tq` edits sit strictly below `// === AWFY HARNESS ===`, preserving `4,408` `o200k_base` core tokens):

| Config | Layer 1 (`compact-list` + inline list rel + `allocator`) | Layer 2 (`MidMIR` opt + `Move`/`Borrowed` + SROA) | Layer 3 (Cycle Collector) | Role in Evaluation |
|---|---|---|---|---|
| `C0` | Off (`--no-layer1`, `system`) | Off (`--no-ownership-opt --no-mid-opt`) | `br-fixed` | Phase 2D same-compiler baseline |
| `C1a` | `compact-list` + inline list rel, `system` | Off | `br-fixed` | Isolates `TalqorList` representation + inline release |
| `C1b` | Full Layer 1 (`slab`) | Off | `br-fixed` | Isolates thread-local slab allocator |
| `C2` | Full Layer 1 (`slab`) | On | `br-fixed` | Isolates unified ownership move/borrow/SROA + MidMIR opt |
| `C2-adapt` | Full Layer 1 (`slab`) | On | `br-adaptive` | Fair non-strawman adaptive Bacon-Rajan baseline |
| `C3-raw` | Full Layer 1 (`slab`) | On | `sscc --no-sscc-elision` | Isolates store-side inversion *without* static barrier elision |
| `C3` | Full Layer 1 (`slab`) | On | `sscc` (full witnesses) | Headline system |
| `C3-comp` | Full Layer 1 (`slab`) | On | `sscc --sscc-compress-scc` | Optional: isolates SCC compression vs. overwrite guard |

Evaluated suites: (1) AWFY 9 microbenchmarks (Phase 3 gate: `<= 1.05x Clang -O2`, worst `<= 1.8x`), (2) AWFY 14/14 including 5 macrobenchmarks (Phase 4 gate: `<= 1.15x Clang -O2`), (3) `bench/scale/` ($N = 10^3\text{--}10^6$: acyclic linked list / binary tree / red-black tree traversal, cyclic mixed graphs, figure-8 split, bridged cycle chains, and **`store-heavy` adversarial mutation workloads** honestly reporting the SSCC vs. `br-adaptive` crossover). Every run reports monotonic latency (median + bootstrap 95% CI, geomean vs. `Clang -O2`), peak RSS (`PeakWorkingSetSize`), standalone binary size (`<= 1.0 MB`), max single GC pause, compile-time overhead, and both static and dynamic barrier elimination rates.

#### 5.4 Frozen `--runtime-counters-json` Counter Schema

All 37 existing `RuntimeCounters` fields (`crates/talqor/src/runtime.rs:31-69`, plus 15 legacy JSON aliases) remain unchanged. Ten mandatory `u64` fields are appended (all initialized to `0`, incurring zero overhead when `RUNTIME_COUNTERS_ENABLED == false`; `runtime_counters_reset()` zeroes all 47 fields, so in the AOT startup wrapper and JIT harness `talqor_rt_record_sscc_compile_stats(...)` is invoked *after* both `talqor_runtime_counters_reset()` and `talqor_runtime_counters_enable(1)` so startup reset cannot wipe static `sscc_barriers_*` counts to `0` and `counter_add` does not drop them while disabled):

| JSON Key (`u64`) | Granularity | Semantics & Update Site |
|---|---|---|
| `gc_collects` | Dynamic | Count of non-empty `talqor_gc_collect()` invocations executed (both `br-*` and `sscc`, minor + major). |
| `gc_cycles_reclaimed` | Dynamic | Total white cyclic heap allocations freed by `talqor_gc_collect()` (matches sum of `gc_collect()` return values). |
| `gc_time_ns` | Dynamic | Cumulative monotonic nanoseconds spent inside `talqor_gc_collect()` (measured with `Instant::now()` only when counters are enabled). |
| `purple_enqueued` | Dynamic | Count of newly inserted roots into `PURPLE_ROOTS` under `br-fixed` / `br-adaptive` (`0` under `sscc`). |
| `sscc_witnesses_inserted` | Dynamic | Count of newly inserted witnesses into `S_NEW` via `talqor_sscc_record_witness` (plus overwrite-guard re-insertions under `--sscc-compress-scc`) under `sscc` (`0` under `br-*`). |
| `sscc_barriers_emitted` | Static | Total mutable strong store sites compiled *with* an SSCC write barrier (`acyclic_witness == None`), supplied at module startup via `talqor_rt_record_sscc_compile_stats(...)` (`0` in 3A). |
| `sscc_barriers_eliminated_diffscc` | Static | Strong store sites whose barrier was elided via `AcyclicWitnessReason::DiffScc`. |
| `sscc_barriers_eliminated_fresh` | Static | Strong store sites whose barrier was elided via `AcyclicWitnessReason::FreshDisjoint`. |
| `sscc_barriers_eliminated_unique` | Static | Strong store sites whose barrier was elided via `AcyclicWitnessReason::UniqueOwnedDisjoint`. |
| `sscc_barriers_eliminated_leaf` | Static | Strong store sites whose barrier was elided via `AcyclicWitnessReason::LeafVal`. |

*AOT binary-size contract:* In `talqor build --runtime-counters-json`, the generated Rust startup wrapper emits `talqor_runtime_counters_reset()` / `talqor_runtime_counters_enable(1)` before `__talqor_main()` and `talqor_runtime_counters_enable(0)` / `talqor_runtime_counters_print_json()` after `__talqor_main()` **only** when `--runtime-counters-json` is specified. `talqor_runtime_counters_print_json()` shares a single `std::fmt::Write` formatter with `runtime_counters_json()` (preserving all 37 base + 15 legacy alias + 10 new keys) and writes `RUNTIME_COUNTERS_JSON {...}` to `stderr` rather than pulling in `serde_json`, so LLD can dead-strip `serde_json` and keep AOT binaries `<= 1.0 MB`.

*Companion 3C/3D dynamic breakdown (additive, non-breaking):* In Milestones 3C–3D, when compiled with `--runtime-counters-json`, the compiler additionally populates `sscc_dyn_barriers_executed`, `sscc_dyn_barriers_eliminated_{diffscc,fresh,unique,leaf}`, `sscc_minor_collects`, `sscc_major_collects`, `sscc_s_old_peak`, and `gc_max_pause_ns` (zero instrumentation emitted in normal uninstrumented `-O2` builds) so the OOPSLA evaluation reports both static and dynamic elimination rates alongside tail pause times.

---

## Phased Rollout and Latent-Bug Remediation Map (Milestones 3A–3D & Phase 5)

| Milestone | Key Deliverables & Mandatory Fixes |
|---|---|
| **3A** | Freeze ADR 0014 (this document); freeze `MidVerifier`/`LowVerifier` (`Undef` $\to$ `ZeroInit`, `Void` operand rejection, strict `Bool`/`I1` `Branch`/`Guard`/`Assume`, `ReturnVoid` strictly `Void`, `Nullable(Struct)` $\to$ `Pointer(Object)`, structural `AcyclicStoreWitness` + orthogonal `CallAbi` types, `LowVerifier` constant-type & critical-edge checks); add `now_ns()` (`OnceLock<Instant>`, clamped to `i64::MAX`) and update `bench/awfy/talqor/*.tq` strictly below harness marker; fix `talqor_advice.md` #4 parity (`llvm.rs` `frem` $\to$ `talqor_fmod`, disable `Float64` strength reduction in `scalar_loop.rs:1098-1165`, trapping int `Div`/`Mod` kept as `Control` in `dce.rs`/`MidMIR`/`LowMIR`, `f64::to_bits()` keying, remove `ConstFloat` branch folding, constant-divisor `sdiv`/`srem` fast path); land Layer 1 (compact `56 B` `TalqorList`, `TAG_LIST` inline release across all 4 sites, bounded slab allocator with recycled-slot zeroing & `MIXED_ALLOCATOR_MODE` provenance); land `--cycle-collector=br-fixed\|br-adaptive\|sscc` (`sscc` delegating safely to `br-fixed`), `--allocator=system\|slab` (default `slab`), pure `talqor_rt_configure` + `talqor_rt_apply_env_overrides`, ablation flags, and 10 new `--runtime-counters-json` fields; reorder release-before-overwrite in the 6 runtime setters (and fix `talqor_tuple_set_f64` / `talqor_intrinsic_obj_store_ptr` null leak). |
| **3B** | MidMIR general optimizer (`MidSCCP` with `to_bits()`, `MidGVN`, `MidLICM`, `MidInliner`, ABCD-style `IndVarBounds` BCE); replace 4-state `ownership_ssa.rs` (3A already fixed `ZeroInit`, `Use(borrowed)`, and conservative `join(Immortal, Owned) -> Borrowed`; 3B fixes flow-insensitive `retain`, insertion-order `last_use` ignoring `Branch.cond`/`block.params`, missing `retain_new == 0` / `TAG_UNKNOWN_ANY_CONSUME` consumes) with the flow-sensitive $\mathcal{O} \times \mathcal{R}$ fixed-point analysis + closed-world Tarjan SCCs (`META_MAY_CYCLE` sharpened); emit Layer 2 `CallAbi` (`Move`/`MoveUnique`/`Borrowed`) + SROA and Layer 3 `AcyclicStoreWitness` (with negative unit tests for `x.f = x`, `Borrowed + rc == 1`, `weak` upgrade, and cross-block aliasing). |
| **3C** | Enforce `LowVerifier` rules R1–R10 (including critical-edge-safe `IndVarBounds` and `LowType` pointer tightening); native LowMIR direct emission in Cranelift and LLVM 18 (`LowMIR coverage = 100%`, `Semantic MIR fallback = 0`, delete `scalar_low_to_backend_mir`); activate full SSCC runtime (pure acyclic `decref`, all store-site barriers, fused `*_set_tagged`, `TAG_TASK` GC integration + `talqor_task_set_awaiting` self-assign fix, `S_new / S_old` with Tarjan survivor classification & fixed-point cascade, `--sscc-diag-cycles`, optional `--sscc-compress-scc`); run randomized cyclic/acyclic/figure-8/self-cycle/`weak` differential stress suite (`allocs == deallocs`, 0 UAF). |
| **3D** | Retire `ScalarSsaFunction` production track (`0`) and legacy overfitting passes (`json_v15`, `text_len`, `container_v15`); execute full 3-layer ablation (`C0..C3`) on AWFY 9 + `bench/scale/` ($N = 10^3\text{--}10^6$ + `store-heavy` adversarial); verify Phase 3 Exit Gate (`<= 1.05x Clang -O2`, `<= 1.0 MB` binary, `<= 10 MB` `Storage x60` RSS). |
| **4.0b** | Freeze normative small-step operational semantics and revised mathematical proofs in `formal/sscc/SPEC.md` (and sync ADR 0014): `StoreCopy`/`StoreMove` ARC accounting split, micro-step vs. safe-point atomicity, Theorem 3A ($W(\sigma^*) \subseteq D$ & $D = \emptyset$ branch) vs. Theorem 3B scheduling liveness separation, Deletion-Robust Witness Coverage Theorem ($|W| \ge \tau_{\text{DFVS}}(G)$ + static-immutability boundary), Major-GC `--sscc-compress-fvs` DFS-FVS soundness, and 2-node/4-node `--sscc-compress-scc` counterexample archive. |
| **Phase 5** | Systematic literature review finalization (`docs/research/literature_review_sscc.md`); 9-module mechanized Lean 4 proof in `formal/sscc/` (`Heap`, `ReferenceCounting`, `CycleCoverage`, `BarrierElimination`, `Collector`, `Soundness`, `Completeness`, `Termination`, `Compression` — zero `sorry`, explicit 3-tier verification boundary) matching `formal/sscc/SPEC.md` 1-to-1; ISMM/OOPSLA manuscript & Zenodo Artifact. |

---

## Consequences

### Good

- **Pure acyclic `decref` without losing automatic cycle safety:** Under `sscc`, every `decref` in the program collapses to `if rc > 1 { rc -= 1 } else { slow_free(p) }` with zero `vtable_ptr` load, zero purple-bit buffering, and zero false-positive GC pauses on arbitrarily large acyclic mutable structures ($N = 10^4\text{--}10^6$).
- **One analysis, two orthogonal wins:** Computing $\mathcal{O} \times \mathcal{R}$ over `MidMIR` + `MidEffectFlow` simultaneously eliminates cross-function `retain`/`release` churn (`Towers`), stack-promotes short-lived allocations, and proves `AcyclicStoreWitness` for store-side barrier elision (`List`, `Storage`, tree/DAG builders).
- **Machine-checked soundness boundary:** `LowVerifier` independently verifies linearity, borrow lifetimes, `CallAbi` exclusivity, and Guardrails A/B before native codegen, insulating both Cranelift and LLVM 18 from optimizer bugs.
- **Zero header-size or alignment inflation:** Base `sscc` and optional `--sscc-compress-scc` reuse the existing 3 low bits of `TalqorObjectHeader::vtable_ptr` (keeping `24`-byte headers and `8`-byte alignment) and compact `TalqorList` (`56 B` header + inline tail) preserves ADR 0013 `+0..+32` offsets verbatim.
- **Honest, publishable scientific methodology:** Retaining `br-fixed`, adding `br-adaptive`, separating Layer 1/2/3 via orthogonal toggles, and emitting full mechanism counters prevent strawman baselines and confounding attribution.

### Costs

- **Unproved `store-heavy` workloads pay a write-barrier check:** Programs that repeatedly overwrite strong pointer fields of already-escaped, same-SCC objects (e.g., dense mutable graph rewiring) execute an inline `IN_WITNESS` bit-test per unproved store and insert candidates into `S_NEW`. The `bench/scale/` adversarial suite explicitly measures this crossover against `br-adaptive`.
- **Two compile-time collector ABIs:** Because `br-*` and `sscc` emit different `decref` and store-barrier code (and reinterpret `vtable_ptr` bit 2), switching between `br-*` and `sscc` requires recompilation rather than an environment variable.
- **Minor collection survivor scan:** Whenever a minor/major SSCC collection runs, live rescued nodes undergo a linear-time Tarjan SCC pass ($O(|V_{\text{live}}| + |E_{\text{live}}|)$) to separate trivial-SCC false positives from non-trivial-SCC witnesses promoted to `S_OLD`.
- **Closed-world SCC assumption:** Optimal `DiffScc` precision requires all participating `class` definitions to be visible in the linked `MirModule` (`type_layouts`); opaque/external types fall back safely to `SCC_ID_UNIVERSAL`.

---

## Rejected Alternatives

- **Deleting Bacon-Rajan once SSCC lands:** Rejected because retaining `br-fixed` and `br-adaptive` in the exact same compiler is essential for regression bisection, 3A–3B safety, and fair non-strawman evaluation.
- **Dynamic `x.rc == 1` store-barrier elision on `Borrowed` parameters:** Rejected because `Borrowed` handles carry `+0` ownership and may observe `rc == 1` while held exclusively by a heap slot ($\text{in\_deg}_{\text{heap}}(x) = 1$), causing silent cyclic leaks (Guardrail A).
- **Enabling `FreshDisjoint` / `UniqueOwnedDisjoint` without `MayNotAlias(x, y)`:** Rejected because self-cycles (`x.next = x`, `x.next = borrow(x)`) satisfy $\text{in\_deg}_{\text{heap}}(x) = 0$ and would leak silently (Guardrail B).
- **Unconditional single-witness SCC compression without overwrite guards:** Rejected because deleting a bridge edge in a figure-8 cycle can detach an unreachable sub-cycle from its sole surviving witness, violating completeness (Guardrail C).
- **Claiming bit 3 of `vtable_ptr` via 16-byte alignment for `HDR_FLAG_IN_COMPRESSED_SCC`:** Rejected because `dynamic_object_layout` places `inline_meta` at offset `24 + 16*n` (only 8-byte aligned) and test fixtures use 8-byte-aligned `[i64; 5]` arrays; aliasing unused bit 2 under `sscc` achieves zero ABI churn.
- **Silent compiler rewriting of `strong -> weak`:** Rejected because changing a strong edge to `weak` alters observable reachability and can prematurely turn valid live references into `none`.
- **Brownbridge/Salkild split strong/weak reference counts or immediate spanning-forest maintenance (*Arborescent GC*):** Rejected to preserve single-count `i64` ARC headers, zero-overhead acyclic `decref`, and simple reuse of Talqor's existing 3-phase trial-deletion engine.
- **Allowing `TALQOR_CYCLE_COLLECTOR` to switch `br-* <-> sscc` at runtime:** Rejected because compiled `br-*` binaries lack write barriers and compiled `sscc` binaries lack `decref` purple checks; mixing them at runtime silently leaks cycles or corrupts `vtable_ptr` flag bits.

---

## Open Questions (deferred)

1. **`AcyclicWitnessReason::FreshVal`:** Extending `AcyclicStoreWitness` to falsify Theorem 2.1(3) when $y$ is newly allocated with $\text{out\_deg}_{\text{heap}}(y) = 0$ (e.g., top-down insertion `parent.next = Node()` where `parent` is `Shared`), once 3D dynamic barrier profiling shows whether the residual barrier rate justifies the extra proof rule.
2. **Concurrent / multi-threaded SSCC:** Extending `rc`, `IN_WITNESS`, and `S_NEW`/`S_OLD` to atomic operations with epoch/hazard-pointer reclamation or snapshot-at-the-beginning quiescence once Talqor introduces shared-heap multithreading (post-v1.8).
3. **Finalizers / user-defined destructors:** Talqor v1.8 has no user-defined destructors (so `release(old_val)` cannot execute arbitrary mutator code or resurrect objects). Any future destructor feature must preserve safe-point witness invariants and prohibit resurrecting white nodes during trial deletion.
4. **Separate-compilation SCC summaries:** Supporting incremental/separate compilation of `.tq` libraries without collapsing cross-library classes into `SCC_ID_UNIVERSAL` by exporting serialized strong-edge interface summaries.
5. **Phase 4 inheritance and payload `enum` integration:** Populating `(v_Base, v_Sub)` subtype edges and `(v_Enum, v_Payload)` variant edges in $G_T$ alongside `DeltaBlue` single inheritance and `Json` tagged unions, plus updating `MayNotAliasReason::NullOrDisjointTypes` for subtyping.
6. **Runtime-counter instrumentation of `TalqorList` inline fast path & `talqor_list_clone_to_dynamic` cycle guard:** Adding a visited-set or depth guard to recursive `talqor_list_clone_to_dynamic` (`runtime.rs:1838-1839`) on self-referential lists (`a = []; append(a, a)`), and refining `LIST_FLAG_ACYCLIC` for `list[Tree]` (trivial-SCC class elements).

---

## References

- `formal/sscc/SPEC.md` (normative **v1.3** small-step operational semantics: E4 receiver external-root anchoring, subtype-closed (I6) & $v_\top$ simulation, Producer–Checker–TCB table + **§4.5 Core-IR R1–R8 checker soundness, observational equivalence & `by decide` tests [E5]**, Unified Theorem 3A, Dirty-Seed Theorem 3C + **§5.5b Cascade-Only Narrow Dirty-Seed Theorem 4B & CE1/CE2 sharpness**, pure-automatic Theorem 3B + Remark 5.1 [E6] + **§5.7 Anti-Inversion Decoupled Theorem 3B-AI**, Deletion-Robust Witness Coverage Theorem + Corollary 4.2 [E1 2-v impossibility & minimal 3-v counterexamples] + **§3.5 General Mixed Coverage without `IsDAG(I)` [4A]**, Major-GC DFS-FVS, and **13-module Lean 4 map [`33,096` LOC, `703` theorems/lemmas (`612` pub, `91` priv), `5,321` audited constants, `C1`–`C14` = `14/14 PASS`]**)
- `docs/adr/0015-single-inheritance-and-vtable-dispatch.md`
- `docs/research/2026-12-19-sscc-review/independent_review_and_disposition.md`
- `docs/research/2026-12-20-phase4-review/independent_review_and_disposition.md` & `talqor_phase4_check.py`
- `docs/spec/semantics.md` (§1, §4, §7, §16)
- `docs/adr/0011-owned-runtime-values.md`
- `docs/adr/0012-ai-better-syntax-and-typed-hir.md`
- `docs/adr/0013-fixed-object-layout-and-typed-arrays.md`
- `docs/v18/AI_BETTER_PLAN.md`
- `docs/v18/CURRENT_STATE.md`
- `docs/research/2026-12-17-oopsla/core_innovation_research.md`
- `docs/research/2026-12-17-oopsla/multilang_empirical_calibration.md`
- `paper/talqor_advice.md` (#1–#6)
- `crates/talqor/src/mir/mid.rs`, `crates/talqor/src/mir/low.rs`, `crates/talqor/src/mir/opt/ownership_ssa.rs`, `crates/talqor/src/runtime.rs`
- D. F. Bacon and V. T. Rajan, *"Concurrent Cycle Collection in Reference Counted Systems,"* ECOOP 2001.
- R. Bodík, R. Gupta, and V. Sarkar, *"ABCD: Eliminating Array Bounds Checks on Demand,"* PLDI 2000.
