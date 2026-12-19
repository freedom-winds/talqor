# Base SSCC Formal Operational Semantics and Proof Specification (`SPEC.md`)

- **Status**: Frozen v1.0 (Milestone 4.0b — Normative Specification for Phase 5 Lean 4 Mechanization & Milestone 4.0c Shadow Graph Oracle)
- **Date**: 2026-12-19
- **Baseline**: Talqor `v1.8.0-dev` (Phase 3D closure `8deaec2` / audit `d8b796a` / 2026-12-19 independent technical review)
- **Scope**: Single-threaded deterministic execution model; **Base SSCC** (`--cycle-collector=sscc`, default) and optional Major-GC **DFS-FVS** compression (`--sscc-compress-fvs`), plus non-normative failure analysis of experimental single-representative compression (`--sscc-compress-scc`, default `off`).
- **Companion Documents**:
  - `docs/adr/0014-unified-ownership-and-sscc.md` (architecture, MidMIR/LowMIR contract, Guardrails A/B/C)
  - `docs/research/2026-12-19-sscc-review/independent_review_and_disposition.md` (external review findings & formal revision resolutions)
  - `docs/v18/AI_BETTER_PLAN.md` (Phase 4–5 roadmap & 9-module Lean 4 verification plan)

---

## Verification Scope & Three-Tier Assurance Boundary

To maintain strict scientific honesty for both formal mechanization (Phase 5 Lean 4, zero `sorry`) and publication, every correctness claim in this specification is assigned to one of three explicit assurance tiers:

| Tier | Boundary | What Is Established |
|---|---|---|
| **Tier 1 (Machine-Verified Core)** | Formal model in `formal/sscc/*.lean` (9 modules) | ARC accounting conservation (`StoreCopy` & `StoreMove`), FVS preservation across all mutator/collector transitions, soundness of all 4 static barrier-elimination rules (`LeafVal`, `DiffScc`, `FreshDisjoint`, `UniqueOwnedDisjoint`) and all 4 `MayNotAlias` rules, collector reachability soundness, Major GC completeness ($W(\sigma^*) \subseteq D$ and $D = \emptyset$ branches), strict termination, **Deletion-Robust Witness Coverage Theorem** ($\mathrm{IsDFVS}(G,W)$ & $|W| \ge \tau_{\mathrm{DFVS}}(G)$), and FVS preservation of Major-GC **DFS-FVS** compression. |
| **Tier 2 (Compiler & Runtime Interface Contracts)** | Correspondence between Rust implementation (`low.rs`, `acyclic_witness.rs`, `type_scc.rs`, `low_llvm.rs`, `low_clif.rs`, `runtime.rs`, `runtime_sscc.rs`) and abstract transitions | Closed-world `MirTypeLayout` accurately describes physical strong/weak object slots; `LowVerifier` R1–R10 enforces static ownership/aliasing/effect preconditions; generated machine code respects atomic micro-step ordering ($\mu_1 \dots \mu_5$) and safe-point GC exclusion (see §2.1 audit note). |
| **Tier 3 (Empirical & Independent Oracle Assurance)** | Finite-state exhaustive checks, independent Python Shadow Graph Oracle (`4.0c`), and randomized differential suites | External exhaustive check of all $65{,}536$ 4-node directed graphs ($5{,}274{,}065$ valid states: $0$ false reclamations, $0$ post-Major-GC leaks, $0$ FVS violations) and all $66{,}064$ 2/3/4-node graphs for DFS-FVS ($0$ FVS violations); per-step Shadow Graph Oracle checks ($V_{\mathrm{runtime}} = \mathrm{Reachable}(G, R)$ after Major GC, $\mathrm{Reachable}(G, R) \subseteq V_{\mathrm{runtime}}$ at every step, debug DAG assertion on $G[V \setminus W]$); exhaustive representative-choice regression tests for `--sscc-compress-scc` counterexamples. |

---

## 1. Preliminaries, Type Graph $G_T$, and Safe-Point State Space (`Heap.lean`)

### 1.1 Basic Domains and Directed Multigraph Notation

Let $\mathrm{ObjId}$, $\mathrm{SlotId}$, $\mathrm{TypeId}$, $\mathrm{SccId}$, and $\mathrm{WeakId}$ be countable discrete identifier types (with distinguished `SCC_ID_UNIVERSAL : SccId := 0`). A **heap slot value** is an element of
$$\mathrm{Val} ::= \mathrm{null} \mid \mathrm{ptr}(o) \quad (o \in \mathrm{ObjId}) \mid \mathrm{scalar}.$$

A finite directed **multigraph** is a pair $G = (V, E)$ where $V$ is a finite set of vertices and $E \subseteq V \times \mathrm{SlotId} \times V$ is a finite set of slot-indexed directed edges (permitting parallel edges $(u, s_1, v), (u, s_2, v)$ with $s_1 \neq s_2$ and self-loops $(u, s, u)$).

- **In-degree and out-degree**: For $o \in V$ and subset $X \subseteq V$:
  $$\deg^-_{X}(o) := |\{(u, s, o) \in E \mid u \in X\}|, \qquad \deg^-_{G}(o) := \deg^-_{V}(o), \qquad \deg^+_{G}(o) := |\{(o, s, v) \in E \mid v \in V\}|.$$
- **Paths and reachability**: Write $u \to_G v$ iff $\exists s,\, (u, s, v) \in E$. Write $u \to^0_G u$, $u \to^+_G v$ for a non-empty directed walk (length $\ge 1$), and $u \to^*_G v$ for a directed walk of length $\ge 0$. For $S \subseteq V$, define $\mathrm{Reach}_G(S) := \{v \in V \mid \exists u \in S,\, u \to^*_G v\}$.
- **Induced subgraph**: For $X \subseteq V$, $G[X] := (X, \{(u, s, v) \in E \mid u \in X \land v \in X\})$.
- **Directed cycle and DAG**: A **simple directed cycle** of length $m \ge 1$ in $G$ is a sequence of $m$ distinct vertices $C = (v_0, v_1, \dots, v_{m-1})$ with edges $e_i = (v_i, s_i, v_{(i+1) \bmod m}) \in E$ for all $0 \le i < m$ ($m = 1$ denotes a self-loop $(v_0, s_0, v_0)$). Denote its vertex set by $V(C) := \{v_0, \dots, v_{m-1}\}$ and edge set by $E(C) := \{e_0, \dots, e_{m-1}\}$. $G$ is a **DAG** (directed acyclic graph), written $\mathrm{IsDAG}(G)$, iff $G$ contains no directed cycle (equivalently, $\forall v \in V,\, \neg(v \to^+_G v)$).
- **Strongly Connected Components (SCCs)**: Two vertices $u, v \in V$ lie in the same SCC of $G$ iff $u \to^*_G v \land v \to^*_G u$. An SCC $K \subseteq V$ is **non-trivial (cyclic)** iff $|K| \ge 2$ or ($K = \{u\}$ and $u \to_G u$); otherwise $K$ is **trivial (acyclic)** ($|K| = 1$ and no self-loop).
- **Directed Feedback Vertex Set (DFVS)**: A subset $W \subseteq V$ is a **DFVS** of $G$, written $\mathrm{IsDFVS}(G, W)$, iff $\mathrm{IsDAG}(G[V \setminus W])$ (equivalently, every directed cycle $C$ of $G$ satisfies $V(C) \cap W \neq \emptyset$). The **DFVS number** of $G$ is:
  $$\tau_{\mathrm{DFVS}}(G) := \min \{ |W| \mid W \subseteq V \land \mathrm{IsDFVS}(G, W) \}.$$

### 1.2 Closed-World Strong-Reference Type Graph $G_T$

Matching `crates/talqor/src/mir/opt/type_scc.rs` and ADR 0014 §1.3, fix a linked program's closed-world strong-reference type graph $G_T = (V_T, E_T)$:

1. **Acyclic leaf types $\mathcal{T}_{\mathrm{leaf}}$**: Scalars (`Int64`, `Float64`, `Bool`, `None`, `Void`), immortal/leaf ARC types (`String`, `Vector`, `Tensor`, `Exception`), scalar nullables, lists of leaf types, and any nominal `class` (or boxed `struct`) with zero transitive strong edges to any non-leaf vertex (weak fields `SLOT_TAG_WEAK` are strictly excluded).
2. **Type vertices $V_T$**:
   - $v_C$ for each nominal `class` $C$ (and heap-boxed `struct` $S$) in `type_layouts`;
   - $v_{\mathrm{list}[T]}$ for each statically parameterized non-leaf `list[T]` appearing in `type_layouts` (unwrapping `Nullable` on $T$);
   - A distinguished **universal cycle-capable vertex** $v_\top \in V_T$ abstracting all open/dynamic types: `Any`, `Object`, `list[any]`, `Dict`, `Tuple`, `Closure`, `Iterator`, `Task`, `PyObject`, classes with `META_HAS_DYNAMIC_TAGS`, and unknown/external classes absent from `type_layouts`.
3. **Strong type edges $E_T$**:
   - For each non-weak strong slot of $C$ (recursively flattening `InlineStruct` fields) of type $U$: add $(v_C, \alpha(U)) \in E_T$ whenever $U \notin \mathcal{T}_{\mathrm{leaf}}$ (mapping `DynamicAny` to $v_\top$).
   - For each parameterized `list[T]` with $T \notin \mathcal{T}_{\mathrm{leaf}}$: add $(v_{\mathrm{list}[T]}, \alpha(T)) \in E_T$.
   - **Universal fan-out**: add $(v_\top, v_\top) \in E_T$ and $(v_\top, u) \in E_T$ for every $u \in V_T$.
4. **Tarjan SCC abstraction**:
   Let $\mathrm{scc}_T : \mathrm{TypeId} \to \mathrm{SccId}$ and $\mathrm{isCyclic}_T : \mathrm{SccId} \to \mathbb{B}$ be the canonical Tarjan SCC decomposition of $G_T$, with $\mathrm{scc}_T(v_\top) = 0 = \mathrm{SCC\_ID\_UNIVERSAL}$ and $\mathrm{isCyclic}_T(0) = \mathrm{true}$. Define the **cycle-capable predicate** on types:
   $$\mathrm{MayCycle}(t) \iff t \notin \mathcal{T}_{\mathrm{leaf}} \;\land\; \mathrm{isCyclic}_T(\mathrm{scc}_T(t)).$$
   *(Remark on trivial-SCC non-leaf wrappers: A wrapper class such as `class Tree { root: Node? }` where `Node` does not reach `Tree` is NOT in $\mathcal{T}_{\mathrm{leaf}}$ because it holds a strong edge to `Node`, yet its SCC in $G_T$ is trivial (`isCyclic_T = false`), so `sharpen_meta_may_cycle` clears `META_MAY_CYCLE` on `Tree` and `MayCycle(Tree) = false`. Section 5 proves that Major GC completeness holds seamlessly across such non-`MayCycle` acyclic bridges via Phase 3 `external_releases` cascades.)*

### 1.3 Safe-Point Runtime State Space

A **safe-point state** is a 6-tuple
$$\sigma = \bigl(H,\; R,\; W_{\mathrm{CB}},\; S^{\mathrm{new}},\; S^{\mathrm{old}},\; \mathrm{alloc\_ctr}\bigr)$$
where:

- $H : \mathrm{ObjId} \rightharpoonup \mathrm{ObjRecord}$ is a finite partial map from live heap object IDs $V(\sigma) := \mathrm{dom}(H)$ to records:
  $$\mathrm{ObjRecord} = \bigl(\mathrm{ty} : \mathrm{TypeId},\; \mathrm{rc} : \mathbb{N},\; \mathrm{immortal} : \mathbb{B},\; \mathrm{slots} : \mathrm{SlotId} \rightharpoonup \mathrm{Val},\; \mathrm{hasWeak} : \mathbb{B},\; \mathrm{inWitness} : \mathbb{B}\bigr),$$
  where $\mathrm{dom}(H(o).\mathrm{slots}) = \mathrm{StrongSlots}(H(o).\mathrm{ty})$ holds only the object's **strong** reference slots (weak reference slots hold `WeakId` handles outside the strong edge set and do not contribute to $\mathrm{rc}$ or $E_{\mathrm{heap}}$).
- $R : \mathrm{Multiset}\;\mathrm{ObjId}$ is the finite multiset of **owning** strong root references (owning stack locals, owning temporaries, module globals). Let $\deg^-_{\mathrm{root}}(o) := R(o) \in \mathbb{N}$ denote the multiplicity of $o$ in $R$. Non-owning `Borrowed` views do **not** appear in $R$ and do **not** increment $\mathrm{rc}$.
- $W_{\mathrm{CB}} : \mathrm{WeakId} \rightharpoonup \mathrm{WeakRecord}$ maps live `WeakControlBlock` IDs to $(\mathrm{target} : \mathrm{Option}\;\mathrm{ObjId},\; \mathrm{weakCount} : \mathbb{N})$.
- $S^{\mathrm{new}}, S^{\mathrm{old}} \subseteq \mathrm{ObjId}$ are finite sets of young-generation and old-generation cycle witnesses. Define the **total witness set**:
  $$W(\sigma) := S^{\mathrm{new}}(\sigma) \cup S^{\mathrm{old}}(\sigma).$$
- $\mathrm{alloc\_ctr} \in \mathbb{N}$ counts cycle-capable allocations since the last Major GC while $S^{\mathrm{old}} \neq \emptyset$ (`cycle_allocs_since_major` in `runtime_sscc.rs`).

From $\sigma$, define the derived graphs and partitions:
- **Live heap vertices**: $V(\sigma) := \mathrm{dom}(H)$, partitioned into non-immortal $V_{\mathrm{arc}}(\sigma)$ and immortal $V_{\mathrm{imm}}(\sigma)$ (where immortal objects are static read-only `TAG_STRING` literals with $\mathrm{StrongSlots} = \emptyset$).
- **Cycle-capable live vertices**: $V_{\mathrm{cyc}}(\sigma) := \{o \in V(\sigma) \mid \mathrm{MayCycle}(H(o).\mathrm{ty})\}$, with cardinality $L(\sigma) := |V_{\mathrm{cyc}}(\sigma)|$.
- **Strong heap multigraph**: $G_{\mathrm{heap}}(\sigma) := (V(\sigma), E_{\mathrm{heap}}(\sigma))$, where
  $$E_{\mathrm{heap}}(\sigma) := \bigl\{(u, s, v) \mid u \in V(\sigma),\; s \in \mathrm{dom}(H(u).\mathrm{slots}),\; H(u).\mathrm{slots}(s) = \mathrm{ptr}(v)\bigr\}.$$
- **Cycle-capable subgraph** (matching `for_each_strong_cycle_edge` in `runtime.rs:6326-6448`):
  $$G_{\mathrm{cyc}}(\sigma) := G_{\mathrm{heap}}(\sigma)[V_{\mathrm{cyc}}(\sigma)] = \bigl(V_{\mathrm{cyc}}(\sigma),\; \{(u, s, v) \in E_{\mathrm{heap}}(\sigma) \mid u, v \in V_{\mathrm{cyc}}(\sigma)\}\bigr).$$
- **Root-reachable and unreachable sets**:
  $$\mathrm{Reach}(\sigma) := \mathrm{Reach}_{G_{\mathrm{heap}}(\sigma)}\bigl(\mathrm{supp}(R)\bigr), \qquad U(\sigma) := V_{\mathrm{arc}}(\sigma) \setminus \mathrm{Reach}(\sigma),$$
  where $\mathrm{supp}(R) := \{o \in \mathrm{ObjId} \mid R(o) \ge 1\}$. *(Static read-only immortal literals $V_{\mathrm{imm}}(\sigma)$ live in program `.rodata` rather than the dynamic ARC heap and are never subject to reclamation; restricting $U(\sigma)$ to $V_{\mathrm{arc}}(\sigma) \setminus \mathrm{Reach}(\sigma)$ ensures every object in $U(\sigma)$ obeys ARC accounting (I1).)*

### 1.4 Global Safe-Point Well-Formedness Invariants $\mathrm{WF}(\sigma)$

A safe-point state $\sigma$ is **well-formed**, written $\mathrm{WF}(\sigma)$, iff all six invariants hold simultaneously:

- **(I1) Fundamental ARC Accounting Invariant**: For every non-immortal $o \in V_{\mathrm{arc}}(\sigma)$,
  $$H(o).\mathrm{rc} = \deg^-_{G_{\mathrm{heap}}(\sigma)}(o) + \deg^-_{\mathrm{root}}(o).$$
  For every immortal $o \in V_{\mathrm{imm}}(\sigma)$, $H(o).\mathrm{ty} \in \mathcal{T}_{\mathrm{leaf}}$, $\mathrm{StrongSlots}(H(o).\mathrm{ty}) = \emptyset$, and $H(o).\mathrm{hasWeak} = \mathrm{false}$.
- **(I2) Live Positivity**: For every $o \in V(\sigma)$, $H(o).\mathrm{rc} \ge 1$.
- **(I3) Heap, Root, and Weak Closure (No Dangling Pointers)**:
  1. $\mathrm{supp}(R) \subseteq V(\sigma)$;
  2. $\forall (u, s, v) \in E_{\mathrm{heap}}(\sigma),\, v \in V(\sigma)$;
  3. $\forall cb \in \mathrm{dom}(W_{\mathrm{CB}}),\, W_{\mathrm{CB}}(cb).\mathrm{weakCount} \ge 1 \land (\forall o,\, W_{\mathrm{CB}}(cb).\mathrm{target} = \mathrm{Some}(o) \implies o \in V_{\mathrm{arc}}(\sigma))$;
  4. $\forall o \in V(\sigma),\, H(o).\mathrm{hasWeak} = \mathrm{true} \iff \exists! cb \in \mathrm{dom}(W_{\mathrm{CB}}),\, W_{\mathrm{CB}}(cb).\mathrm{target} = \mathrm{Some}(o)$.
- **(I4) Witness Integrity, Generational Disjointness, and Header-Bit Bijection**:
  $$S^{\mathrm{new}} \cap S^{\mathrm{old}} = \emptyset, \qquad W(\sigma) \subseteq V_{\mathrm{cyc}}(\sigma) \subseteq V(\sigma), \qquad \forall o \in V(\sigma),\; \bigl(H(o).\mathrm{inWitness} = \mathrm{true} \iff o \in W(\sigma)\bigr).$$
- **(I5) Conservative Feedback Vertex Set (FVS) Invariant**:
  $$\mathrm{IsDFVS}\bigl(G_{\mathrm{heap}}(\sigma),\; W(\sigma)\bigr), \quad \text{i.e.,} \quad G_{\mathrm{heap}}(\sigma)\bigl[V(\sigma) \setminus W(\sigma)\bigr]\text{ is a DAG.}$$
- **(I6) Closed-World Type-Graph Soundness**: For every strong edge $(u, s, v) \in E_{\mathrm{heap}}(\sigma)$ with $H(v).\mathrm{ty} \notin \mathcal{T}_{\mathrm{leaf}}$:
  $$H(u).\mathrm{ty} \notin \mathcal{T}_{\mathrm{leaf}}, \qquad \bigl(\alpha(H(u).\mathrm{ty}),\; \alpha(H(v).\mathrm{ty})\bigr) \in E_T.$$

The initial empty state $\sigma_0 = (\emptyset, \emptyset, \emptyset, \emptyset, \emptyset, 0)$ trivially satisfies $\mathrm{WF}(\sigma_0)$.

---

## 2. Small-Step Operational Semantics: Micro-Steps vs. Safe Points (`ReferenceCounting.lean`)

### 2.1 Explicit Separation of Atomic Micro-Steps and Safe-Point States

A central proof-hygiene requirement (2026-12-19 Review §6) is separating **safe-point states** $\sigma$ (where $\mathrm{WF}(\sigma)$ holds and GC may run) from **intra-transition micro-states** $\hat{\sigma}$ (transient intermediate states inside a single mutator operation where $\mathrm{WF}$ does *not* hold).

Every mutator strong heap store decomposes into an **atomic five-micro-step sequence**:

| Micro-Step | `StoreCopy(u, s, y)` (`retain_new = 1`) | `StoreMove(u, s, y)` (`retain_new = 0`) | Intermediate Invariant Status After Micro-Step |
|---|---|---|---|
| **$\mu_1$ (Retain / Consume)** | If $y = \mathrm{ptr}(o)$ non-immortal: $H(o).\mathrm{rc} \mathrel{+}= 1$. ($R$ unchanged.) | If $y = \mathrm{ptr}(o)$: consume one root occurrence $R \leftarrow R \setminus \{o\}$. ($\mathrm{rc}$ unchanged.) | **I1 temporarily violated**: for `StoreCopy`, $\mathrm{rc}(o) = \deg^-_{\mathrm{heap}} + \deg^-_{\mathrm{root}} + 1$; for `StoreMove`, $\mathrm{rc}(o) = \deg^-_{\mathrm{heap}} + \deg^-_{\mathrm{root}} + 1$ (root removed before heap slot written). |
| **$\mu_2$ (Load Old)** | Read $z_{\mathrm{old}} := H(u).\mathrm{slots}(s)$. | Read $z_{\mathrm{old}} := H(u).\mathrm{slots}(s)$. | Same as $\mu_1$ (pure read). |
| **$\mu_3$ (Overwrite Slot)** | Write $H(u).\mathrm{slots}(s) \leftarrow y$. | Write $H(u).\mathrm{slots}(s) \leftarrow y$. | For $y$: **I1 restored** ($\deg^-_{\mathrm{heap}}(y)$ gained $+1$). For $z_{\mathrm{old}}$ (if non-null): **I1 violated** ($\mathrm{rc}(z_{\mathrm{old}}) = \deg^- + 1$). If $(u,s,y)$ closed a cycle and $u \notin W$: **I5 (FVS) temporarily violated**. |
| **$\mu_4$ (Release Old)** | If $z_{\mathrm{old}} = \mathrm{ptr}(z)$: execute `CascadeRelease(z)` (with `ARC_RELEASE_DEPTH > 0`). | If $z_{\mathrm{old}} = \mathrm{ptr}(z)$: execute `CascadeRelease(z)` (with `ARC_RELEASE_DEPTH > 0`). | **I1–I4 restored** once `CascadeRelease` completes. **I5 (FVS) STILL potentially violated** if $(u,s,y)$ closed a new cycle and $u \notin W$! |
| **$\mu_5$ (Witness Barrier)** | If $y = \mathrm{ptr}(v)$, unproved site, $u \in V_{\mathrm{cyc}}$, $\neg H(u).\mathrm{inWitness}$: set $H(u).\mathrm{inWitness} \leftarrow \mathrm{true}$, $S^{\mathrm{new}} \leftarrow S^{\mathrm{new}} \cup \{u\}$. | Identical to `StoreCopy`. | **ALL invariants I1–I6 ($\mathrm{WF}(\sigma')$) restored.** Safe point reached; automatic `MinorGC` threshold may now be checked. |

**Axiom A1 (Safe-Point Atomicity / GC Exclusion Axiom).** *In any concrete implementation conforming to this specification, neither `MinorGC` nor `MajorGC` may execute or observe heap/witness state at any intermediate micro-state between $\mu_1$ and $\mu_5$ of a store, or mid-loop inside `CascadeRelease`, `Alloc`, `AddRoot`, `DropRoot`, or `Weak*` operations. Automatic GC triggers may fire **strictly after** the enclosing macro-step completes and re-establishes $\mathrm{WF}(\sigma')$.*

> **Runtime-to-Spec Conformance Audit Finding (`runtime.rs:7269-7282` vs. `low_llvm.rs:2994-3004`, Actionable in 4.0c/4.0e):**
> Auditing the Phase 3D runtime against Axiom A1 surfaced one concrete micro-step window in `crates/talqor/src/runtime.rs`:
> - Inside $\mu_4$ (`destroy_released_object` / `destroy_released_list` / `release_other_arc_tag`), `run_under_release_depth_guard` increments `ARC_RELEASE_DEPTH` (`0 -> 1`) to block nested GC during recursive slot drops.
> - However, upon exiting the outermost `destroy_released_*` (`depth_on_entry == 0`, lines `7269-7282`), `run_under_release_depth_guard` currently re-checks `st.needs_major(live)` and `st.needs_minor(live)` and may call `run_sscc_collect` **at the end of $\mu_4$, immediately BEFORE codegen executes $\mu_5$ (`talqor_sscc_record_witness`)** (`low_llvm.rs:2994-3004`).
> - If `dec_live_cycle_capable()` inside $\mu_4$ shrinks $\lfloor L/2 \rfloor$ below an already-accumulated `|S_NEW|` or `cycle_allocs_since_major`, `run_sscc_collect` can enter **between $\mu_3$ and $\mu_5$** while a newly written cycle-closing edge $(u, s, y)$ exists in the heap without its witness $u \in S^{\mathrm{new}}$ — transiently violating **(I5)** at GC entry (and causing a `MajorGC` triggered there to miss an unreachable self-cycle created by `StoreMove(u, s, u)` until $\mu_5$ runs afterward).
> - **Required Conformance Fix (Milestone 4.0e)**: Under Base SSCC (`!compress_scc`), `destroy_released_*` never inserts witnesses into `S_NEW` and never increments `cycle_allocs_since_major`; therefore `run_under_release_depth_guard` MUST NOT invoke `run_sscc_collect` in Base SSCC (leaving automatic GC triggers exclusively at safe points after $\mu_5$ in `record_witness_inner` and after cycle-capable allocation in `inc_live_cycle_capable`), OR $\mu_5$'s witness insertion (`record_witness_no_gc`) must precede $\mu_4$'s GC trigger.

### 2.2 Pure Acyclic `CascadeRelease` Worklist Semantics

Under Base SSCC, decrementing `rc` never enqueues purple candidates (`purple_enqueued == 0`). Given a state $(H, R, W_{\mathrm{CB}}, S^{\mathrm{new}}, S^{\mathrm{old}}, \mathrm{alloc\_ctr})$ and a finite worklist $Q$ of non-immortal object IDs whose incoming edge/root has already been removed (so their current $\mathrm{rc}$ exceeds their true in-degree by the multiplicity in $Q$), define $\mathrm{CascadeRelease}(Q)$ iteratively (zero call-stack recursion, matching Milestone 4.0f):

While $Q \neq \emptyset$, pop one occurrence $z$ from $Q$:
1. Decrement $H(z).\mathrm{rc} \leftarrow H(z).\mathrm{rc} - 1$.
2. If $H(z).\mathrm{rc} > 0$: continue (pure acyclic `decref`: **no witness insertion, no GC trigger**).
3. If $H(z).\mathrm{rc} = 0$:
   - **(a) Unbuffer witness**: Remove $z$ from $S^{\mathrm{new}}$ and $S^{\mathrm{old}}$ (if $S^{\mathrm{old}}$ becomes empty, reset $\mathrm{alloc\_ctr} \leftarrow 0$).
   - **(b) Invalidate weak target**: If $H(z).\mathrm{hasWeak}$, locate the unique $cb \in \mathrm{dom}(W_{\mathrm{CB}})$ with $W_{\mathrm{CB}}(cb).\mathrm{target} = \mathrm{Some}(z)$ and set $W_{\mathrm{CB}}(cb).\mathrm{target} \leftarrow \mathrm{None}$.
   - **(c) Enqueue strong children**: For every $s \in \mathrm{dom}(H(z).\mathrm{slots})$ with $H(z).\mathrm{slots}(s) = \mathrm{ptr}(c)$ and $c \in V_{\mathrm{arc}}$, push $c$ onto $Q$.
   - **(d) Deallocate shell**: Delete $z$ from $\mathrm{dom}(H)$ (removing $z$ and all its outgoing edges from $G_{\mathrm{heap}}$).

**Lemma 1.1 (`CascadeRelease` Soundness, Termination, and Structural Invariant Preservation).**
*Suppose a pre-release state $\hat{\sigma}$ satisfies **(I3), (I4), (I6)**, modified accounting $\forall o \in V_{\mathrm{arc}},\, H(o).\mathrm{rc} = \deg^-_{G_{\mathrm{heap}}}(o) + \deg^-_{\mathrm{root}}(o) + Q(o)$, $H(o).\mathrm{rc} \ge 1$ for all $o \in V$, and $\mathrm{supp}(Q) \subseteq V_{\mathrm{arc}}$. (Crucially, **(I5)** is **not** required as a precondition!) Then $\mathrm{CascadeRelease}(Q)$:*
1. *Terminates in at most $|Q| + |E_{\mathrm{heap}}|$ pops (and at most $|V|$ deallocations);*
2. *Produces a state $\sigma'$ satisfying **(I1), (I2), (I3), (I4), and (I6)**, with $V(\sigma') \subseteq V(\hat{\sigma})$, $E_{\mathrm{heap}}(\sigma') \subseteq E_{\mathrm{heap}}(\hat{\sigma}) \cap (V(\sigma') \times \mathrm{SlotId} \times V(\sigma'))$, $S^{\mathrm{new}}(\sigma') = S^{\mathrm{new}}(\hat{\sigma}) \cap V(\sigma')$, and $S^{\mathrm{old}}(\sigma') = S^{\mathrm{old}}(\hat{\sigma}) \cap V(\sigma')$;*
3. *Never deallocates any object in $\mathrm{Reach}(\hat{\sigma})$ (nor any vertex $u \in V(\hat{\sigma})$ possessing a self-edge $(u, s, u) \in E_{\mathrm{heap}}(\hat{\sigma})$);*
4. *(Parametric DFVS Preservation — proved via Lemma 2.2 in `CycleCoverage.lean`)* *For **any** subset $W^* \subseteq V(\hat{\sigma})$ satisfying $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\hat{\sigma}), W^*)$, the post-release state satisfies $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma'),\; W^* \cap V(\sigma'))$.*

*Proof.* Define the well-founded lexicographic measure $\Phi(\hat{\sigma}, Q) := (|V(\hat{\sigma})|, |Q|) \in \mathbb{N} \times \mathbb{N}$. At each pop of $z \in Q$:
- If $H(z).\mathrm{rc}$ after decrement is $> 0$, $|V|$ is unchanged and $|Q|$ strictly decreases by $1$; both sides of the modified accounting equation decrease by $1$ for $z$ and are unchanged for all other objects.
- If $H(z).\mathrm{rc}$ drops to $0$, then prior to decrement $H(z).\mathrm{rc} = 1$, and $Q(z) \ge 1$, forcing $\deg^-_{G_{\mathrm{heap}}}(z) = 0$, $\deg^-_{\mathrm{root}}(z) = 0$, and $Q(z) = 1$ (no remaining edges, roots, or worklist entries point to $z$). Deleting $z$ strictly decreases $|V|$ by $1$; removing all outgoing edges $(z, s, c)$ decreases $\deg^-_{G_{\mathrm{heap}}}(c)$ by the exact count pushed to $Q$, preserving modified accounting; invalidating $z$'s weak CB and removing $z$ from $S^{\mathrm{new}} \cup S^{\mathrm{old}}$ preserves (I3) and (I4); removing vertex $z$ and its incident edges leaves a subgraph of $G_{\mathrm{heap}}(\hat{\sigma})$, preserving (I6).
- Because $\deg^-_{G_{\mathrm{heap}}}(z) = 0$ and $\deg^-_{\mathrm{root}}(z) = 0$ whenever $z$ is freed, neither any $x \in \mathrm{Reach}(\hat{\sigma})$ nor any self-looping vertex $u$ ($\deg^-_{G_{\mathrm{heap}}}(u) \ge 1$ while $u \in V$) can ever be freed.
When $Q = \emptyset$, modified accounting coincides with **(I1)**, and every surviving $o \in V(\sigma')$ still has $H(o).\mathrm{rc} \ge 1$ **(I2)**, establishing (1)–(3). Clause (4) follows immediately from (2) ($G_{\mathrm{heap}}(\sigma')$ is a subgraph of $G_{\mathrm{heap}}(\hat{\sigma})$) and Deletion Monotonicity (Lemma 2.2). $\square$

### 2.3 Complete Safe-Point Mutator Transition Rules

Each rule below specifies a safe-point macro-step $\sigma \xrightarrow{\ell} \sigma'$ assuming $\mathrm{WF}(\sigma)$:

1. **`Alloc(t)`**: Pick fresh $o \notin V(\sigma)$. Set $H' = H[o \mapsto (\mathrm{ty} = t, \mathrm{rc} = 1, \mathrm{immortal} = \mathrm{false}, \mathrm{slots} = \lambda s \in \mathrm{StrongSlots}(t).\,\mathrm{null}, \mathrm{hasWeak} = \mathrm{false}, \mathrm{inWitness} = \mathrm{false})]$, $R' = R \uplus \{o\}$, $W'_{\mathrm{CB}} = W_{\mathrm{CB}}$, $S^{\mathrm{new}'} = S^{\mathrm{new}}$, $S^{\mathrm{old}'} = S^{\mathrm{old}}$, and $\mathrm{alloc\_ctr}' = \mathrm{alloc\_ctr} + 1$ if $\mathrm{MayCycle}(t) \land S^{\mathrm{old}} \neq \emptyset$ else $\mathrm{alloc\_ctr}$.
2. **`AddRoot(o)`** *(Retain)*: Precondition $o \in V(\sigma)$ (via an owning root or live anchored `Borrowed` handle). Set $R' = R \uplus \{o\}$ and (if $o \in V_{\mathrm{arc}}$) $H'(o).\mathrm{rc} = H(o).\mathrm{rc} + 1$.
3. **`DropRoot(o)`** *(Release)*: Precondition $R(o) \ge 1$. Set $R' = R \setminus \{o\}$; if $o \in V_{\mathrm{arc}}$, execute $\mathrm{CascadeRelease}(\{o\})$.
4. **`StoreCopy(u, s, y, \pi)`** *(`retain_new == 1`)*:
   - *Preconditions*: $u \in V_{\mathrm{arc}}(\sigma)$, $s \in \mathrm{StrongSlots}(H(u).\mathrm{ty})$, $y \in \{\mathrm{null}\} \cup \{\mathrm{ptr}(v) \mid v \in V(\sigma)\}$, type-compatibility $(\forall v,\, y = \mathrm{ptr}(v) \land H(v).\mathrm{ty} \notin \mathcal{T}_{\mathrm{leaf}} \implies (\alpha(H(u).\mathrm{ty}), \alpha(H(v).\mathrm{ty})) \in E_T)$, **Receiver Liveness** ($u$ remains reachable from $R$ or self-anchored after overwriting $(u, s) \leftarrow y$, guaranteed by R8c borrow anchoring), and $\pi \in \{\mathrm{Barrier}\} \cup \{\mathrm{Elide}(\text{valid witness})\}$.
   - *Micro-step effect*:
     - $R' = R$;
     - $\mu_1$: If $y = \mathrm{ptr}(v)$ with $v \in V_{\mathrm{arc}}$, increment $H(v).\mathrm{rc} \mathrel{+}= 1$;
     - $\mu_2$: $z_{\mathrm{old}} := H(u).\mathrm{slots}(s)$;
     - $\mu_3$: $H(u).\mathrm{slots}(s) \leftarrow y$;
     - $\mu_4$: If $z_{\mathrm{old}} = \mathrm{ptr}(z)$ with $z \in V_{\mathrm{arc}}$, execute $\mathrm{CascadeRelease}(\{z\})$;
     - $\mu_5$: If $\pi = \mathrm{Barrier}$, $y = \mathrm{ptr}(v)$ with $v \in V_{\mathrm{cyc}}$ (or conservatively $y = \mathrm{ptr}(v)$), $u \in V_{\mathrm{cyc}}$, and $\neg H(u).\mathrm{inWitness}$: set $H(u).\mathrm{inWitness} \leftarrow \mathrm{true}$ and $S^{\mathrm{new}'} = S^{\mathrm{new}} \cup \{u\}$.
5. **`StoreMove(u, s, y, \pi)`** *(`retain_new == 0`)*:
   - *Preconditions*: Identical to `StoreCopy` except **$y = \mathrm{null}$ OR ($y = \mathrm{ptr}(v)$ with $R(v) \ge 1$ — strictly an owning root occurrence linearly consumed by the move, enforced by `LowVerifier` R8; never a `Borrowed` view!)**. Furthermore, if $u \neq v$, $u$ remains anchored in $R \setminus \{v\}$ (or reachable from $R \setminus \{v\}$ after overwrite); if $u = v$, the new self-edge $(u, s, u)$ keeps $u$ live across $\mu_4$.
   - *Micro-step effect*:
     - $\mu_1$: If $y = \mathrm{ptr}(v)$, consume one root occurrence: $R' = R \setminus \{v\}$ (**NO `rc` increment!**).
     - $\mu_2$: $z_{\mathrm{old}} := H(u).\mathrm{slots}(s)$;
     - $\mu_3$: $H(u).\mathrm{slots}(s) \leftarrow y$;
     - $\mu_4$: If $z_{\mathrm{old}} = \mathrm{ptr}(z)$ with $z \in V_{\mathrm{arc}}$, execute $\mathrm{CascadeRelease}(\{z\})$;
     - $\mu_5$: Identical to `StoreCopy`.
   - *Null / Out-of-Bounds Receiver Sub-Rule (`StoreMoveNullOrOOB(y)`)* (matching `runtime.rs:2260-2263, 3627-3630, 3648-3653`): If $u = \mathrm{null}$ or list index is out of bounds, no heap slot is modified and no witness is inserted, but if $y = \mathrm{ptr}(v)$ ($v \in V_{\mathrm{arc}}$), the consumed root $R' = R \setminus \{v\}$ MUST be released via $\mathrm{CascadeRelease}(\{v\})$.
6. **`ClearSlot(u, s)`**: Identical to `StoreCopy(u, s, null, Elide(LeafVal))`: sets $H(u).\mathrm{slots}(s) \leftarrow \mathrm{null}$, runs $\mathrm{CascadeRelease}(\{z_{\mathrm{old}}\})$ if non-null, and inserts **no** witness.
7. **`WeakDowngrade(o)`**: Precondition $o \in V_{\mathrm{arc}}(\sigma)$. If $\exists cb \in \mathrm{dom}(W_{\mathrm{CB}})$ with target $\mathrm{Some}(o)$, increment $W_{\mathrm{CB}}(cb).\mathrm{weakCount} \mathrel{+}= 1$; else allocate fresh $cb \notin \mathrm{dom}(W_{\mathrm{CB}})$ with $(\mathrm{Some}(o), 1)$ and set $H(o).\mathrm{hasWeak} \leftarrow \mathrm{true}$. Leaves $H(o).\mathrm{rc}, R, E_{\mathrm{heap}}, W$ unchanged.
8. **`WeakUpgrade(cb)`**: Precondition $cb \in \mathrm{dom}(W_{\mathrm{CB}})$. If $W_{\mathrm{CB}}(cb).\mathrm{target} = \mathrm{Some}(o)$ (necessarily $o \in V_{\mathrm{arc}}(\sigma)$ by I3), set $H'(o).\mathrm{rc} = H(o).\mathrm{rc} + 1$ and $R' = R \uplus \{o\}$; if $\mathrm{None}$, state is unchanged (returns $\mathrm{null}$).
9. **`WeakRelease(cb)`**: Precondition $cb \in \mathrm{dom}(W_{\mathrm{CB}})$. Decrement $W_{\mathrm{CB}}(cb).\mathrm{weakCount}$ by $1$; if it hits $0$, remove $cb$ from $W_{\mathrm{CB}}$ and, if its target was $\mathrm{Some}(o)$ ($o \in V$), set $H'(o).\mathrm{hasWeak} \leftarrow \mathrm{false}$.

### 2.4 Theorem 1 — Conservation of ARC Accounting Across `StoreCopy` and `StoreMove`

**Theorem 1 (ARC Accounting & Structural Preservation).** *For every well-formed state $\sigma$ satisfying $\mathrm{WF}(\sigma)$ and every mutator transition $\sigma \xrightarrow{\ell} \sigma'$ in §2.3 (excluding witness-invariant I5, which is proved separately in §3–§4), $\sigma'$ satisfies invariants **(I1), (I2), (I3), (I4), and (I6)**.*

*Proof.* `Alloc`, `AddRoot`, `DropRoot`, `ClearSlot`, `WeakDowngrade`, `WeakUpgrade`, and `WeakRelease` follow immediately from direct calculation and Lemma 1.1. We verify **`StoreCopy`** and **`StoreMove`** exhaustively across all aliasing configurations.

Let $\hat{\sigma}_3$ be the intermediate state right after $\mu_3$ (slot overwrite) and before $\mu_4$ (`CascadeRelease` with worklist $Q = \{z\}$ if $z_{\mathrm{old}} = \mathrm{ptr}(z) \in V_{\mathrm{arc}}$ else $Q = \emptyset$). By Lemma 1.1(1)–(3) (which requires only I3, I4, I6, modified accounting, and live positivity — **never** I5 at $\hat{\sigma}_3$), it suffices to verify that at $\hat{\sigma}_3$: (a) modified accounting $H_3(o).\mathrm{rc} = \deg^-_{G_3}(o) + \deg^-_{R'}(o) + Q(o)$ holds for every $o \in V_{\mathrm{arc}}(\sigma)$, (b) $H_3(o).\mathrm{rc} \ge 1$ for all $o \in V(\sigma)$, and (c) $u \in V(\sigma')$ survives $\mu_4$ so $\mu_5$ never writes a dangling witness.

**Part A — `StoreCopy(u, s, y, π)` ($R' = R$, $\Delta\deg^-_{\mathrm{root}} = 0$ everywhere):**
Write $\Delta\mathrm{rc}(o) := H_3(o).\mathrm{rc} - H(o).\mathrm{rc}$ and $\Delta\deg^-_{\mathrm{heap}}(o) := \deg^-_{G_3}(o) - \deg^-_{G}(o)$.
- **Case A1 ($y = \mathrm{ptr}(v),\, z_{\mathrm{old}} = \mathrm{ptr}(z),\, v \neq z,\, v, z \in V_{\mathrm{arc}}$)**:
  - For $v$: $\Delta\mathrm{rc}(v) = +1$, $\Delta\deg^-_{\mathrm{heap}}(v) = +1$, $Q(v) = 0$ $\implies$ $+1 = +1 + 0 + 0$.
  - For $z$: $\Delta\mathrm{rc}(z) = 0$, $\Delta\deg^-_{\mathrm{heap}}(z) = -1$, $Q(z) = 1$ $\implies$ $0 = -1 + 0 + 1$.
  - For $o \notin \{v, z\}$: all deltas and $Q(o)$ are $0$.
  Note this covers **$v = u$** (self-cycle store $u.s \leftarrow u$ overwriting $z \neq u$) identically because $u$'s slot $s$ is distinct from other slots and $\Delta\deg^-_{\mathrm{heap}}(u) = +1 = \Delta\mathrm{rc}(u)$.
- **Case A2 (Self-overwrite $y = z_{\mathrm{old}} = \mathrm{ptr}(v),\, v \in V_{\mathrm{arc}}$ — including $u = v = z$)**:
  - Because $\mu_1$ retained $v$ BEFORE $\mu_4$, $H_3(v).\mathrm{rc} = H(v).\mathrm{rc} + 1 \ge 2$ ($\Delta\mathrm{rc}(v) = +1$).
  - Overwriting $(u, s, v)$ with $(u, s, v)$ yields $\Delta\deg^-_{\mathrm{heap}}(v) = 0$.
  - $Q(v) = 1$. Hence $\Delta\mathrm{rc}(v) = +1 = 0 + 0 + 1$, and during $\mu_4$ popping $v$ decrements $H_3(v).\mathrm{rc} \ge 2$ to $H(v).\mathrm{rc} \ge 1$ (no premature deallocation!).
- **Case A3 ($y = \mathrm{null}$ or $v \in V_{\mathrm{imm}}$, or $z_{\mathrm{old}} = \mathrm{null}$ or $z \in V_{\mathrm{imm}}$)**:
  - Replacing the corresponding delta with $0$ preserves modified accounting identically; in all cases $H_3(o).\mathrm{rc} \ge H(o).\mathrm{rc} \ge 1$.

**Part B — `StoreMove(u, s, y, π)` ($R' = R \setminus \{v\}$ when $y = \mathrm{ptr}(v)$; $\Delta\mathrm{rc} = 0$ everywhere at $\hat{\sigma}_3$):**
- **Case B0 (`StoreMoveNullOrOOB`)**: $u = \mathrm{null}$ or OOB; $\Delta\deg^-_{\mathrm{heap}} = 0$, $\Delta\deg^-_{\mathrm{root}}(v) = -1$, $Q = \{v\}$ (if $v \in V_{\mathrm{arc}}$) $\implies$ $0 = 0 + (-1) + 1$; Lemma 1.1 restores I1–I4.
- **Case B1 ($y = \mathrm{ptr}(v),\, z_{\mathrm{old}} = \mathrm{ptr}(z),\, v \neq z,\, v, z \in V_{\mathrm{arc}}$)**:
  - For $v$: $\Delta\mathrm{rc}(v) = 0$, $\Delta\deg^-_{\mathrm{heap}}(v) = +1$, $\Delta\deg^-_{\mathrm{root}}(v) = -1$, $Q(v) = 0$ $\implies$ $0 = (+1) + (-1) + 0$.
  - For $z$: $\Delta\mathrm{rc}(z) = 0$, $\Delta\deg^-_{\mathrm{heap}}(z) = -1$, $\Delta\deg^-_{\mathrm{root}}(z) = 0$, $Q(z) = 1$ $\implies$ $0 = (-1) + 0 + 1$.
  - For $o \notin \{v, z\}$: all deltas and $Q(o)$ are $0$.
  - Covers **$v = u$** (`u.s = move(u)` overwriting $z \neq u$): at $\hat{\sigma}_3$, $\deg^-_{G_3}(u) \ge 1$ (from the new self-edge $(u, s, u)$), so $H_3(u).\mathrm{rc} \ge 1$ and $u$ cannot be freed by $\mathrm{CascadeRelease}(\{z\})$!
- **Case B2 (Self-overwrite $y = z_{\mathrm{old}} = \mathrm{ptr}(v),\, v \in V_{\mathrm{arc}}$ — including $u = v = z$)**:
  - Preconditions give BOTH $R(v) \ge 1$ (moved root) AND $(u, s, v) \in E_{\mathrm{heap}}(\sigma)$ (old slot), so by (I1) at $\sigma$:
    $$H(v).\mathrm{rc} = \deg^-_{G}(v) + \deg^-_{R}(v) \ge 1 + 1 = 2.$$
  - At $\hat{\sigma}_3$: $\Delta\mathrm{rc}(v) = 0$, $\Delta\deg^-_{\mathrm{heap}}(v) = 0$, $\Delta\deg^-_{\mathrm{root}}(v) = -1$, $Q(v) = 1$ $\implies$ $0 = 0 + (-1) + 1$.
  - During $\mu_4$, popping $v$ decrements $H_3(v).\mathrm{rc} \ge 2$ to $H(v).\mathrm{rc} - 1 \ge 1$: $v$ survives (never prematurely freed!), matching the surviving slot $(u, s, v)$!
- **Case B3 ($y = \mathrm{null}$ or $v \in V_{\mathrm{imm}}$, or $z_{\mathrm{old}} = \mathrm{null}$ or $z \in V_{\mathrm{imm}}$)**:
  - Each delta vanishes on the null/immortal side; modified accounting holds identically.

**Receiver survival across $\mu_4$ (for $\mu_5$)**: In both Parts A and B, either $u \in \mathrm{Reach}_{G_3}(\mathrm{supp}(R'))$ or $u = v$ in `StoreMove(u, s, u)` with self-edge $(u, s, u) \in E(G_3)$; by Lemma 1.1(3), $u \in V(\sigma')$ in both cases. Hence $\mu_5$ always operates on live $u \in V(\sigma')$, preserving (I4). Type-compatibility ensures (I6). *(Discharging **(I5)** after $\mu_4$–$\mu_5$: for a `Barrier` store with $u \in V_{\mathrm{cyc}}$, Theorem 2.1a(1) and Lemma 2.2 establish $\mathrm{IsDFVS}(G_3, W(\sigma) \cup \{u\})$; instantiating Lemma 1.1(4) with $W^* := W(\sigma) \cup \{u\}$ and noting $u \in V(\sigma')$ yields $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma'), (W(\sigma) \cap V(\sigma')) \cup \{u\}) = \mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma'), W(\sigma'))$! For an elided store, Theorem 2.3 instantiates Lemma 1.1(4) with $W^* := W(\sigma)$.)* $\square$

---

## 3. Cycle Coverage, Last-Written-Edge Lemma, and Deletion-Robust Witness Coverage (`CycleCoverage.lean`)

### 3.1 Type-Graph Soundness for Cycles

**Lemma 2.0 (Cycle Homogeneity in $G_T$).** *Let $\sigma$ satisfy (I6) and let $C = (v_0, \dots, v_{m-1})$ ($m \ge 1$) be any directed strong cycle in $G_{\mathrm{heap}}(\sigma)$. Then every vertex $v_i \in V(C)$ satisfies $H(v_i).\mathrm{ty} \notin \mathcal{T}_{\mathrm{leaf}}$, $\mathrm{MayCycle}(H(v_i).\mathrm{ty}) = \mathrm{true}$ (hence $V(C) \subseteq V_{\mathrm{cyc}}(\sigma)$), and all $\alpha(H(v_i).\mathrm{ty})$ belong to a single non-trivial SCC of $G_T$.*

*Proof.* Every vertex $v_i$ on $C$ has an outgoing strong edge $(v_i, s_i, v_{(i+1)\bmod m}) \in E_{\mathrm{heap}}(\sigma)$. By definition of $\mathcal{T}_{\mathrm{leaf}}$, no vertex of a leaf type can have an outgoing strong edge to a cycle (a simple induction along $C$ rules out any leaf vertex on $C$, since leaf types have zero paths to non-leaf vertices and are acyclic). Applying (I6) to every edge of $C$ produces a closed non-empty directed walk $\alpha(H(v_0).\mathrm{ty}) \to \dots \to \alpha(H(v_0).\mathrm{ty})$ of length $m \ge 1$ in $G_T$. Thus all $\alpha(H(v_i).\mathrm{ty})$ are mutually reachable via non-empty paths in $G_T$, sharing one non-trivial SCC $K_T$, so $\mathrm{isCyclic}_T(K_T) = \mathrm{true}$ and $v_i \in V_{\mathrm{cyc}}(\sigma)$. $\square$

### 3.2 Last-Written-Edge Lemma and Single-Step FVS Edge-Addition Lemma

We give **both** the trace-based Last-Written-Edge formulation (historical intuition in ADR 0014) and the strictly equivalent single-step inductive formulation (directly mechanized in Lean 4 without global edge timestamps):

**Theorem 2.1a (Single-Step FVS Edge-Addition Lemma — Inductive Form).**
*Let $G = (V, E)$ be a well-typed strong heap multigraph satisfying (I6) and $\mathrm{IsDFVS}(G, W)$. Let $G' = (V, E \cup \{(u, s, y)\})$ be obtained by inserting one strong edge $(u, s, y)$ (preserving (I6)). Then:*
1. *(Unconditional witness restoration)* If $u \in V_{\mathrm{cyc}}$ (which holds whenever $(u, s, y)$ can close any cycle), then $\mathrm{IsDFVS}(G', W \cup \{u\})$.
2. *(Necessary conditions for cycle closure avoiding $W$)* If $\neg \mathrm{IsDFVS}(G', W)$, then there exists a simple directed cycle $C$ in $G'$ containing $(u, s, y)$ with $V(C) \cap W = \emptyset$, and in the **pre-store graph $G$**, all three conditions hold simultaneously:
   - **(C1)** $\mathrm{scc}_T(H(u).\mathrm{ty}) = \mathrm{scc}_T(H(y).\mathrm{ty})$, and $\mathrm{isCyclic}_T(\mathrm{scc}_T(H(u).\mathrm{ty})) = \mathrm{true}$;
   - **(C2)** $u = y \;\lor\; \deg^-_{G}(u) \ge 1$;
   - **(C3)** $u = y \;\lor\; \bigl(H(y).\mathrm{ty} \notin \mathcal{T}_{\mathrm{leaf}} \;\land\; \deg^+_{G}(y) \ge 1\bigr)$.

*Proof.*
1. Suppose for contradiction $G'[V \setminus (W \cup \{u\})]$ contains a directed cycle $C$. Since $u \notin V(C)$, $C$ cannot traverse the new edge $(u, s, y)$. Hence $C$ is already a directed cycle in $G[V \setminus W]$, contradicting $\mathrm{IsDFVS}(G, W)$.
2. Suppose $\neg \mathrm{IsDFVS}(G', W)$, so $G'[V \setminus W]$ contains a simple directed cycle $C = (v_0, \dots, v_{m-1})$ ($m \ge 1$) with $V(C) \cap W = \emptyset$. Because $\mathrm{IsDAG}(G[V \setminus W])$, $C$ cannot lie entirely in $G$, so $(u, s, y) \in E(C)$.
   - By Lemma 2.0 applied to $C$ in $G'$, both $u, y \in V(C)$ lie in $V_{\mathrm{cyc}}$ and share a single non-trivial SCC of $G_T$, proving **(C1)**.
   - If $m = 1$, then $u = y$, so **(C2)** and **(C3)** hold immediately by their first disjunct $u = y$.
   - If $m \ge 2$, then $u \neq y$ and $C \setminus \{(u, s, y)\}$ is a non-empty directed path $P: y \to^+_G u$ wholly contained in $G$. The final edge of $P$ enters $u$ in $G$, giving $\deg^-_{G}(u) \ge 1$ **(C2)**. The first edge of $P$ leaves $y$ in $G$ toward another vertex on $C$ (and $H(y).\mathrm{ty} \notin \mathcal{T}_{\mathrm{leaf}}$ by Lemma 2.0), giving $\deg^+_{G}(y) \ge 1$ **(C3)**. $\square$

**Theorem 2.1b (Trace-Level Store-Side Last-Written-Edge Lemma).**
*In any single-threaded trace $\sigma_0 \to \sigma_1 \to \dots \to \sigma_t$, let $C = (v_0, \dots, v_{m-1})$ ($m \ge 1$) be any strong cycle in $G_{\mathrm{heap}}(\sigma_t)$. Because newly allocated objects have null slots and distinct $(v_i, s_i)$ slots are written at strictly distinct single-threaded steps $\tau(e_i) \in \{1, \dots, t\}$, the unique edge $e^* = (u, s, y) \in E(C)$ maximizing $\tau$ satisfies (C1), (C2), and (C3) in pre-store state $\sigma_{\tau(e^*) - 1}$.*

*Proof.* Every $e_i \in E(C) \setminus \{e^*\}$ satisfies $\tau(e_i) < \tau(e^*)$ and persists unchanged on $[\tau(e_i), t]$, so $E(C) \setminus \{e^*\} \subseteq E_{\mathrm{heap}}(\sigma_{\tau(e^*)-1})$. Applying the exact case split ($m = 1$ vs. $m \ge 2$) of Theorem 2.1a yields (C1)–(C3). $\square$

### 3.3 Deletion Monotonicity of DFVS

**Lemma 2.2 (Deletion Monotonicity).** *Let $G = (V, E)$ satisfy $\mathrm{IsDFVS}(G, W)$. For any subgraph $G' = (V', E')$ with $V' \subseteq V$ and $E' \subseteq E \cap (V' \times \mathrm{SlotId} \times V')$, setting $W' := W \cap V'$ yields $\mathrm{IsDFVS}(G', W')$.*

*Proof.* Any directed cycle $C$ in $G'[V' \setminus W']$ satisfies $V(C) \subseteq V' \setminus (W \cap V') = V' \setminus W \subseteq V \setminus W$ and $E(C) \subseteq E' \subseteq E$, so $C$ would be a directed cycle in $G[V \setminus W]$, contradicting $\mathrm{IsDAG}(G[V \setminus W])$. $\square$

### 3.4 Theorem 4 — Deletion-Robust Witness Coverage Theorem & Static-Immutability Boundary

Why does Base SSCC maintain a **Directed Feedback Vertex Set** ($G[V \setminus W]$ is a DAG) rather than keeping only one witness per strongly connected component? We now prove that under the general mutable heap-graph adversary without overwrite guards, **the DFVS condition is not merely sufficient — it is mathematically necessary and tight**.

**Adversary Model (General Mutable Heap-Graph Adversary Without Overwrite Guards).**
Consider any cycle collector whose store-side witness set $W \subseteq V$ is updated ONLY on cycle-capable strong pointer stores, and **never** inserts a new witness upon deleting a strong edge (`ClearSlot` / `null` overwrite / `Leaf` overwrite) or detaching an external root (`DropRoot`), and employs no overwrite guards on deletions.
Starting from a finite directed heap multigraph $G = (V, E)$ and witness set $W \subseteq V$, the adversary may choose:
1. Any edge-deletion subset $E_{\mathrm{del}} \subseteq E$, forming the surviving subgraph $G' = (V, E')$ with $E' := E \setminus E_{\mathrm{del}}$ (without adding any vertex to $W$);
2. Any root-detachment scenario leaving a directed cycle $C$ of $G'$ live ($\forall v \in V(C),\, \deg^-_{G'}(v) \ge 1$) and unreachable from external roots ($R \cap V(C) = \emptyset$, and no external root reaches $C$ in $G'$).

**Definition 3.1 (Deletion-Robust Witness Coverage).**
Given a finite directed multigraph $G = (V, E)$ and $W \subseteq V$, we write $\mathrm{DeletionRobustCoverage}(G, W)$ iff for **every** spanning subgraph $G' = (V, E')$ with $E' \subseteq E$ and **every** directed cycle $C$ in $G'$, there exists a witness $w \in W$ that reaches $C$ in $G'$:
$$\mathrm{DeletionRobustCoverage}(G, W) \;:=\; \forall E' \subseteq E,\; \forall C \text{ cycle in } (V, E'),\; \exists w \in W,\; \exists v \in V(C),\; w \to^*_{(V, E')} v.$$

**Theorem 4 (Deletion-Robust Witness Coverage Theorem).**
*For every finite directed multigraph $G = (V, E)$ and every witness subset $W \subseteq V$:*
$$\mathrm{DeletionRobustCoverage}(G, W) \;\iff\; \mathrm{IsDFVS}(G, W) \;\iff\; G[V \setminus W]\text{ is a DAG.}$$

*Proof.*
- **($\Leftarrow$ Sufficiency)**: Assume $G[V \setminus W]$ is a DAG. Let $E' \subseteq E$ and let $C$ be any directed cycle in $G' = (V, E')$. Since $E' \subseteq E$, $C$ is also a directed cycle in $G$. Because $G[V \setminus W]$ is acyclic, $V(C)$ cannot be contained in $V \setminus W$; hence there exists $w \in W \cap V(C)$. Taking $v := w \in V(C)$ gives $w \to^0_{G'} v$, establishing $\mathrm{DeletionRobustCoverage}(G, W)$. (Indeed, $w \in V(C)$ ensures trial deletion seeded from $W$ visits every vertex of $C$.)
- **($\Rightarrow$ Necessity)**: Assume for contradiction that $G[V \setminus W]$ is **not** a DAG. Then there exists a simple directed cycle $C = (v_0, \dots, v_{m-1})$ ($m \ge 1$) in $G$ such that $V(C) \subseteq V \setminus W$, i.e., $V(C) \cap W = \emptyset$.
  Consider the valid adversary edge-deletion choice $E_{\mathrm{del}} := E \setminus E(C)$, yielding $G' = (V, E')$ with $E' = E(C)$:
  1. $C$ is a directed cycle in $G'$, and every vertex $v \in V(C)$ has $\deg^-_{G'}(v) = 1 \ge 1$ (so $C$ remains live even after all roots to $V(C)$ are dropped!).
  2. Every edge in $E'$ has **both** endpoints in $V(C)$; hence every vertex $u \in V \setminus V(C)$ has $\deg^+_{G'}(u) = 0$.
  3. Since $W \cap V(C) = \emptyset$, we have $W \subseteq V \setminus V(C)$. Therefore, no witness $w \in W$ has any outgoing edge in $G'$, so $\mathrm{Reach}_{G'}(W) = W$ is disjoint from $V(C)$!
  *(Moreover, in the concrete ARC semantics, dropping all roots and clearing all edges in $E \setminus E(C)$ triggers `CascadeRelease` on $V \setminus V(C)$, freeing every vertex in $W \subseteq V \setminus V(C)$ and removing it from $W$ altogether, leaving $C$ live and unreachable with empty witness set $W' = \emptyset$ — causing a permanent memory leak even after an unbounded `MajorGC`!)*
  This contradicts $\mathrm{DeletionRobustCoverage}(G, W)$. Hence $G[V \setminus W]$ MUST be a DAG. $\square$

**Corollary 4.1 (Tight DFVS Lower Bound & Algorithmic Complexity).**
*Under the general mutable heap-graph adversary without overwrite guards:*
1. *(Lower bound)* Every deletion-robust witness set $W$ satisfies $|W| \ge \tau_{\mathrm{DFVS}}(G)$.
2. *(Tightness)* There exists a witness set $W^*$ with $|W^*| = \tau_{\mathrm{DFVS}}(G)$ satisfying $\mathrm{DeletionRobustCoverage}(G, W^*)$.
3. *(Intractability of exact minimization)* Computing a minimum-cardinality deletion-robust witness set on arbitrary live heap graphs is **NP-hard** (Karp's Directed Feedback Vertex Set problem). This justifies Base SSCC's design choice: maintaining a **conservative** DFVS in $O(1)$ per unproved store plus linear-time Tarjan pruning of trivial-SCC witnesses, and optionally shrinking witnesses conservatively via linear-time 3-color **DFS-FVS** (§6.1) rather than attempting optimal DFVS minimization or fragile single-rep SCC compression.

**Corollary 4.2 (Exact Characterization of the Static-Immutability Relaxation Boundary).**
*Suppose the host language partitions strong edges into mutable edges $E_{\mathrm{mut}}$ and **statically immutable, non-null strong edges** $E_{\mathrm{imm}}$ (edges that can never be deleted or overwritten while their source object remains live, such as `final`/non-null immutable fields or frozen regions), so the adversary may delete only $E_{\mathrm{del}} \subseteq E_{\mathrm{mut}}$. Let $G_{\mathrm{imm}} := (V, E_{\mathrm{imm}})$, and for any directed cycle $C$ of $G$, define the minimal cycle-preserving subgraph $G_C := (V, E_{\mathrm{imm}} \cup E(C))$. Then:*
1. *(Acyclic immutable bridges do not suffice alone)* An immutable incoming edge $(w, s, v) \in E_{\mathrm{imm}}$ from an external witness $w$ that is not kept alive by any cycle in $G_C$ fails under ARC drops: detaching roots to $w$ frees $w$ ($\mathrm{rc}(w): 1 \to 0$), destroying $(w, s, v)$ and removing $w$ from $W$, stranding $C$.
2. *(Exact mixed mutable/immutable characterization)*
   - **ARC-resistant deletion-robust coverage** (against arbitrary $E_{\mathrm{del}} \subseteq E_{\mathrm{mut}}$ and root detachment $R = \emptyset$ with ARC `CascadeRelease`) holds **iff** for every directed cycle $C$ of $G$, there exists $w \in W$ such that in $G_C = (V, E_{\mathrm{imm}} \cup E(C))$: (a) $w$ is reachable from some directed cycle of $G_C$ (so $w$ resists ARC `CascadeRelease` when $R = \emptyset$), and (b) $w \to^*_{G_C} V(C)$.
   - **ARC + Tarjan-pruning-resistant deletion-robust coverage** (against an adversary that may also trigger a live Major GC pruning trivial-SCC witnesses before dropping roots) holds **iff** for every directed cycle $C$ of $G$, there exists $w \in W$ that **lies on a directed cycle of $G_C$** (i.e., belongs to a non-trivial SCC of $G_C$) and satisfies $w \to^*_{G_C} V(C)$.
   *(Proof: ($\Leftarrow$) Every legal $G' = (V, E_{\mathrm{imm}} \cup E'_{\mathrm{mut}})$ containing $C$ satisfies $G_C \subseteq G'$, preserving cycle-reachability/cycle-membership of $w$ and $w \to^* V(C)$. ($\Rightarrow$) Choosing the legal adversary deletion $E_{\mathrm{del}} = E_{\mathrm{mut}} \setminus E(C)$ produces $G' = G_C$ exactly.)*
3. *(Special cases & strict non-necessity of immutable SCCs)*
   - **Purely mutable OO heap ($E_{\mathrm{imm}} = \emptyset$)**: $G_C = (V, E(C))$, whose only cyclic/cycle-reachable vertices are $V(C)$ itself; both characterizations collapse **verbatim** to Theorem 4 ($\mathrm{IsDFVS}(G, W)$, $|W| \ge \tau_{\mathrm{DFVS}}(G)$).
   - **Sufficient condition — non-trivial immutable SCCs (Verona endpoint, $E_{\mathrm{mut}} = \emptyset$)**: Whenever $w \in W$ lies in the same non-trivial SCC of $G_{\mathrm{imm}}$ as some $v \in V(C)$, $w$ lies on a cycle of $G_{\mathrm{imm}} \subseteq G_C$ and reaches $C$. When $E_{\mathrm{mut}} = \emptyset$ (deeply frozen/immutable subgraphs, cf. Verona SCC-RC), this suffices to relax the lower bound to one witness per non-trivial SCC ($\tau_{\mathrm{SCC}}(G) \le \tau_{\mathrm{DFVS}}(G)$).
   - **Immutable-DAG sandwich (proving non-trivial immutable SCCs are sufficient, NOT necessary, for $|W| < \tau_{\mathrm{DFVS}}(G)$)**: Consider the 5-vertex graph $V = \{a_1, b_1, a_2, b_2, w\}$ with two disjoint mutable 2-cycles $E_{\mathrm{mut}} = \{(a_1, b_1), (b_1, a_1), (a_2, b_2), (b_2, a_2)\}$ ($\tau_{\mathrm{DFVS}}(G) = 2$) and acyclic immutable edges $E_{\mathrm{imm}} = \{(a_1, w), (w, b_1), (a_2, w), (w, b_2)\}$. Although $G_{\mathrm{imm}}$ is a strictly layered **DAG** (zero non-trivial immutable SCCs!), $W = \{w\}$ has $|W| = 1 < 2 = \tau_{\mathrm{DFVS}}(G)$ and satisfies **both** characterizations in (2): every cycle $C$ of $G$ must use $(b_i, a_i)$ for some $i \in \{1, 2\}$, placing $w$ on the mixed cycle $a_i \xrightarrow{\mathrm{imm}} w \xrightarrow{\mathrm{imm}} b_i \xrightarrow{\mathrm{mut}} a_i$ in $G_C$ (so $w$ resists both ARC drops and Tarjan trivial-SCC pruning while reaching $C$). $\square$

---

## 4. Unified Ownership-Reachability Lattice & Static Barrier Elimination (`BarrierElimination.lean`)

### 4.1 Concretization $\gamma_{\mathcal{O}} \times \gamma_{\mathcal{R}}$ at Safe-Point Effect Tokens

Let $\mathcal{O}_\bot$ be the height-6 ownership lattice (`Bottom ⊑ Fresh ⊑ UniqueOwned ⊑ Owned ⊑ Shared ⊑ Borrowed ⊑ Consumed`, `Bottom ⊑ Immortal ⊑ Shared`) and $\mathcal{R}_\bot$ be the height-3 reachability lattice (`Bottom`, `Leaf`, `DiffScc(id)`, `MayCycle(id)`) from ADR 0014 §1.2–§1.3. At a safe-point state $\sigma$ corresponding to `MidEffectId` $\varepsilon$, the concretization predicate $\gamma_{\mathcal{O}}(v, \text{st}, \sigma)$ holds for a non-null SSA operand $v$ holding runtime object $o \in V(\sigma)$ (null `0` satisfies all uniqueness predicates vacuously except `Consumed`) iff:

| Ownership State | Runtime Heap Predicate $\gamma_{\mathcal{O}}(o, \sigma)$ |
|---|---|
| `Fresh` | $o \in V_{\mathrm{arc}}(\sigma)$, $H(o).\mathrm{rc} = 1$, $\deg^-_{G_{\mathrm{heap}}}(o) = 0$, $\deg^-_{\mathrm{root}}(o) = 1$, $H(o).\mathrm{hasWeak} = \mathrm{false}$, defined by dominating fresh alloc with no intervening escaping/aliasing/retain/weak-downgrade effect. |
| `UniqueOwned` | $o \in V_{\mathrm{arc}}(\sigma)$, $H(o).\mathrm{rc} = 1$, $\deg^-_{G_{\mathrm{heap}}}(o) = 0$, $\deg^-_{\mathrm{root}}(o) = 1$, $H(o).\mathrm{hasWeak} = \mathrm{false}$. (May arise from `MoveUnique` parameter or `Fresh` after non-escaping in-place writes.) |
| `Owned` | $o \in V_{\mathrm{arc}}(\sigma)$, $\deg^-_{G_{\mathrm{heap}}}(o) = 0$, $\deg^-_{\mathrm{root}}(o) \ge 1$, $H(o).\mathrm{hasWeak} = \mathrm{false}$. |
| `Shared` | $o \in V(\sigma)$, $H(o).\mathrm{rc} \ge 1$ (may have $\deg^-_{G_{\mathrm{heap}}}(o) \ge 0$ and arbitrary `hasWeak`). |
| `Immortal` | $o \in V_{\mathrm{imm}}(\sigma)$ (static read-only `TAG_STRING`, $H(o).\mathrm{ty} \in \mathcal{T}_{\mathrm{leaf}}$, zero strong slots). |
| `Borrowed` | $o \in V(\sigma)$ anchored to a live dominating owner across the current use; **NO guarantee on $\deg^-_{G_{\mathrm{heap}}}(o)$ or $\deg^-_{\mathrm{root}}(o)$** (in particular, $\mathrm{rc}(o) = 1$ with $\deg^-_{G_{\mathrm{heap}}}(o) = 1, \deg^-_{\mathrm{root}}(o) = 0$ is permitted!). |
| `Consumed` | Linear ownership already transferred/released; all uses forbidden (R8). |

And for $\gamma_{\mathcal{R}}(v, r, \sigma)$ (when $v$ holds $o \in V(\sigma)$):
- `Leaf`: $v = \mathrm{null} \lor H(o).\mathrm{ty} \in \mathcal{T}_{\mathrm{leaf}} \lor o \in V_{\mathrm{imm}}(\sigma)$ (zero outgoing strong edges to non-leaf vertices; cannot lie on any cycle).
- `DiffScc(id)`: $\mathrm{scc}_T(H(o).\mathrm{ty}) = id \land \mathrm{isCyclic}_T(id) = \mathrm{false}$.
- `MayCycle(id)`: if $id \neq 0$ (`SCC_ID_UNIVERSAL`), $\mathrm{scc}_T(H(o).\mathrm{ty}) = id \land \mathrm{isCyclic}_T(id) = \mathrm{true}$; if $id = 0$, unconstrained (top element).

### 4.2 Soundness of All 4 Static Barrier-Elimination Rules & 4 `MayNotAlias` Rules

**Lemma 2.4 (Soundness of the Four `MayNotAlias` Proof Rules — Guardrail B).**
*At a verified strong store site $u.s \leftarrow y$ (input effect token $\varepsilon$, pre-store state $\sigma$ satisfying $\mathrm{WF}(\sigma)$), each `MayNotAliasReason` guarantees $\mathrm{addr}(u) \neq \mathrm{addr}(y)$ (whenever $u, y$ are non-null):*
1. **`NullOrDisjointTypes`**: Either $y = \mathrm{null}$ (scalar/none), or $u$ and $y$ have distinct closed concrete nominal types with no subtype overlap and neither is an open/universal type (`Any`, `Object`, `list[any]`, erased `i64`, `Dict`, `Tuple`, `Closure`, `Iterator`, `Task`, `PyObject`). Distinct runtime concrete types imply distinct heap allocations: $u \neq y$.
2. **`ReceiverFreshAfterValue`**: $u$ is defined by a fresh allocation instruction $d_u$ strictly dominating the store (unescaped on all paths $d_u \to \varepsilon$), and $y$ is defined strictly prior to $d_u$ (parameter, `ZeroInit`, dominating `BlockParam`, or instruction strictly dominating $d_u$). Because $d_u$ allocates an ID $o_u \notin V(\sigma_{\text{before } d_u})$ while any non-null address in $y$ already belonged to $V(\sigma_{\text{before } d_u})$, $o_u \neq \mathrm{addr}(y)$.
3. **`ValueFreshAfterReceiver`**: Symmetric to Rule 2 with $y$ freshly allocated strictly after $u$'s definition.
4. **`UniqueReceiverDistinctOwner`**: $u$ satisfies $\gamma_{\mathcal{O}}(u, \mathrm{UniqueOwned}, \sigma)$ (or `Fresh`: $\mathrm{rc}(u) = 1, \deg^-_{\mathrm{heap}}(u) = 0, \deg^-_{\mathrm{root}}(u) = 1, \neg\mathrm{hasWeak}(u)$), and $y$ is a syntactically distinct, unconsumed, non-`Copy`-aliased **owning** SSA handle ($\mathrm{own}(y, \varepsilon) \in \{\mathrm{Fresh}, \mathrm{UniqueOwned}, \mathrm{Owned}, \mathrm{Shared}\}$, strictly excluding `Borrowed`, `Immortal`, `Consumed`, `ZeroInit`).
   *Proof (Pigeonhole Principle)*: Because $u$ and $y$ are two distinct live owning root bindings simultaneously occupying distinct slots of the root multiset $R(\sigma)$, if $\mathrm{addr}(u) = \mathrm{addr}(y) = o$, then $\deg^-_{\mathrm{root}}(o) = R(o) \ge 2$. By **(I1)**, $H(o).\mathrm{rc} = \deg^-_{\mathrm{heap}}(o) + \deg^-_{\mathrm{root}}(o) \ge 2$, contradicting $H(o).\mathrm{rc} = 1$. Hence $\mathrm{addr}(u) \neq \mathrm{addr}(y)$. $\square$

**Theorem 2.3 (Soundness of Static Barrier Elimination — All 4 Rules).**
*Let $\sigma$ satisfy $\mathrm{WF}(\sigma)$ (in particular $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma), W(\sigma))$). Executing `StoreCopy(u, s, y, Elide(r))` or `StoreMove(u, s, y, Elide(r))` **without** inserting $u$ into $S^{\mathrm{new}}$ preserves $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma'), W(\sigma'))$ for each of the four `AcyclicWitnessReason` rules:*
1. **`LeafVal`**: $y = \mathrm{null}$ or $H(y).\mathrm{ty} \in \mathcal{T}_{\mathrm{leaf}}$. If $y = \mathrm{null}$, no edge is added (preservation by Lemma 2.2). If $y = \mathrm{ptr}(v)$ with $H(v).\mathrm{ty} \in \mathcal{T}_{\mathrm{leaf}}$, then condition **(C3)** of Theorem 2.1a is falsified (and Lemma 2.0 prohibits $v$ from lying on any strong cycle). Hence $\mathrm{IsDFVS}(G', W)$ holds.
2. **`DiffScc`**: Neither operand maps to `SCC_ID_UNIVERSAL` (`0`), and $\neg(\mathrm{isCyclic}_T(\mathrm{scc}_u) \land \mathrm{isCyclic}_T(\mathrm{scc}_y) \land \mathrm{scc}_u = \mathrm{scc}_y)$. Because neither operand is universal/erased, their runtime types belong to the exact static SCCs $\mathrm{scc}_u$ and $\mathrm{scc}_y$, falsifying condition **(C1)** of Theorem 2.1a. Hence $\mathrm{IsDFVS}(G', W)$ holds.
3. **`FreshDisjoint(alloc_site, non_alias)`**: $u$ satisfies $\gamma_{\mathcal{O}}(u, \mathrm{Fresh}, \sigma)$, giving $\deg^-_{G_{\mathrm{heap}}}(u) = 0$; and `non_alias` gives $u \neq y$ by Lemma 2.4. Together $u \neq y \land \deg^-_{G_{\mathrm{heap}}}(u) = 0$ falsify condition **(C2)** of Theorem 2.1a. Hence $\mathrm{IsDFVS}(G', W)$ holds.
4. **`UniqueOwnedDisjoint(non_alias)`**: $u$ satisfies $\gamma_{\mathcal{O}}(u, \mathrm{UniqueOwned}, \sigma)$, giving $\deg^-_{G_{\mathrm{heap}}}(u) = 0$ (and $\mathrm{rc}(u) = 1$, $\neg\mathrm{hasWeak}(u)$); and `non_alias` gives $u \neq y$ by Lemma 2.4. Together they falsify condition **(C2)** of Theorem 2.1a. Hence $\mathrm{IsDFVS}(G', W)$ holds.

*Proof.* By Theorem 2.1a(2), adding $(u, s, y)$ to $G_{\mathrm{heap}}(\sigma)$ preserves $\mathrm{IsDFVS}(\cdot, W)$ whenever at least one of (C1), (C2), (C3) is falsified in pre-store state $\sigma$. Subsequent deletion of the overwritten edge $(u, s, z_{\mathrm{old}})$ and `CascadeRelease` in $\mu_4$ preserve $\mathrm{IsDFVS}$ by Lemma 2.2 and Lemma 1.1(4) instantiated with $W^* := W(\sigma)$. $\square$

### 4.3 Formal Counterexamples Proving Necessity of Guardrails A & B

- **Guardrail A Counterexample 1 (`Borrowed` with runtime `rc == 1`)**: Let $R = \{a\}$, $E = \{(a, \mathrm{next}, b)\}$, $W = \emptyset$ (established legally via `a = Node(); a.next = Node()` where `a.next` was elided by `FreshDisjoint`). Then $H(b).\mathrm{rc} = 1$, $\deg^-_{\mathrm{heap}}(b) = 1$, $\deg^-_{\mathrm{root}}(b) = 0$. Passing $b$ as `Borrowed` (+0) and executing `b.next = a` observes runtime `b.rc == 1` yet closes cycle $a \to b \to a$ with $W = \emptyset$. Dropping $a$ leaks $\{a, b\}$ permanently. Therefore dynamic `rc == 1` checks on `Borrowed` receivers are **unsound** (enforced by `LowVerifier` R6).
- **Guardrail A Counterexample 2 (Hidden `WeakUpgrade`)**: Let `x = Node()` (`Fresh`, `rc = 1`, `in_deg_heap = 0`), mint `w = weak x` (`hasWeak = true`, `rc` still `1`), then call `y = weak_load(w)` (`rc` becomes `2`) and store `y` into heap `p.f = y` ($\deg^-_{\mathrm{heap}}(x) = 1$!). If `x` had remained `Fresh`/`UniqueOwned`, a later store `x.next = p` would elide its barrier and leak $p \leftrightarrow x$. Therefore `WeakDowngrade` unconditionally demotes `x` to `Shared` (enforced by R4/R5).
- **Guardrail B Counterexample (Self-Cycle on `Fresh`)**: Let `x = Node()` (`Fresh`, $\deg^-_{\mathrm{heap}}(x) = 0, \mathrm{rc}(x) = 1$). Executing `x.next = x` (or `let b = x; x.next = b`) closes the 1-cycle $x \to x$ despite $\deg^-_{\mathrm{heap}}(x) = 0$. Therefore `MayNotAlias(u, y)` is mandatory for `FreshDisjoint` and `UniqueOwnedDisjoint` (enforced by R7).

### 4.4 Traceability Matrix: `acyclic_witness.rs` & `LowVerifier` R1–R10

| Rule | Checked In (`crates/talqor/src/mir/`) | Tier 1 (Lean `BarrierElimination.lean`) | Tier 2 (Compiler Contract Checked by `LowVerifier`) |
|---|---|---|---|
| **R1** | `low.rs:3240-3353` | Effect-freshness precondition on $\sigma$ | Proof ID bounds, recognized store site, exact receiver/value match, strong heap pointer receiver (not `StructSlot`/`Weak`), `effect_token == store.effect_flow.input`. |
| **R2** | `low.rs:3357-3408`, `type_scc.rs` | Theorem 2.3(2) (`DiffScc`) | Recomputes closed-world Tarjan SCCs; rejects `SCC_ID_UNIVERSAL` (`0`) on either side, open/erased-`i64` types, or same cyclic SCC. |
| **R3** | `low.rs:3410-3474`, `acyclic_witness.rs:424-460` | Theorem 2.3(1) (`LeafVal`) | Null, scalar, leaf pointer (`String`/`Vector`/`Tensor`/`Weak`/`Exception`), or verified leaf class/list with compile-time leaf tag on tagged setters; rejects erased `i64`. |
| **R4** | `low.rs:3476-3562` | Theorem 2.3(3) (`FreshDisjoint`) | Dominating `Allocate`/`returns_fresh` `alloc_site`, unescaped along all CFG paths (`value_unescaped_between(..., false)`), no retain / `weak_downgrade` / capture / phi-escape. |
| **R5** | `low.rs:3564-3649` | Theorem 2.3(4) (`UniqueOwnedDisjoint`) | `MoveUnique` parameter or dominating fresh alloc, unescaped (`allow_write_in_place = true`), no retain / `weak_downgrade` / capture. |
| **R6** | `low.rs:3575-3580, 3630-3635` | Guardrail A Counterexample 1 | Unconditionally rejects `Borrowed` parameters, `ZeroInit`, and `BlockParam` phis as `FreshDisjoint`/`UniqueOwnedDisjoint` receivers; zero dynamic `rc == 1` variant exists. |
| **R7** | `low.rs:3655-3810` | Lemma 2.4 (`MayNotAlias` 1–4) | Rejects self-stores and `Copy` aliases; structurally verifies exact `NullOrDisjointTypes`, `ReceiverFreshAfterValue`, `ValueFreshAfterReceiver`, or `UniqueReceiverDistinctOwner` (with `value_not_consumed_at`). |
| **R8** | `low.rs:5100-5193, 5575-5698` | `StoreMove` root precondition & borrow anchoring | Linearity dataflow (`LinState`): rejects double-consume, use-after-consume, moving unretained `Borrowed`, `MoveUnique` aliasing another call arg, and R8c dangling borrowed uses/returns. |
| **R9** | `low.rs:2615-2656, 5376-5572` | Completeness of barrier coverage | Rejects raw `LowOp::Store` of cycle-capable/`Any` into heap memory; enforces `inline_struct_barriers` on mutating heap `ptr_offset` calls. |
| **R10** | `low.rs:2328-2402, 3831-3960` | Orthogonal (memory safety / BCE) | Unique-predecessor true-edge dominance, `0 <= index < len`, no intervening length mutation. |

---

## 5. Collector Semantics, Soundness, Completeness, Termination & Liveness

### 5.1 Functional Collector Specification (`Collector.lean`)

Matching `crates/talqor/src/runtime.rs:6661-6926` (`run_sscc_collect`) and `crates/talqor/src/runtime_sscc.rs:351-516` (`classify_live_sccs`), define a single Base SSCC collection round $\mathrm{CollectRound}(\sigma, \mathrm{isMajor}) \mapsto (\sigma', \mathrm{reclaimed\_count})$ on a well-formed safe-point state $\sigma$:

- **Phase 0 (Drain Witnesses)**:
  - If $\mathrm{isMajor} = \mathrm{false}$ (`MinorGC`): $W_0 := S^{\mathrm{new}}(\sigma)$; $S^{\mathrm{new}}_1 := \emptyset$, $S^{\mathrm{old}}_1 := S^{\mathrm{old}}(\sigma)$.
  - If $\mathrm{isMajor} = \mathrm{true}$ (`MajorGC`): $W_0 := S^{\mathrm{new}}(\sigma) \cup S^{\mathrm{old}}(\sigma)$; $S^{\mathrm{new}}_1 := \emptyset$, $S^{\mathrm{old}}_1 := \emptyset$, $\mathrm{alloc\_ctr}_1 := 0$.
  - Clear $H(w).\mathrm{inWitness} \leftarrow \mathrm{false}$ for all $w \in W_0$.
  - If $W_0 = \emptyset$, return $(\sigma, 0)$ immediately.

- **Phase 1 (Mark Gray & Compute Trial Reference Counts)**:
  - Compute the forward closure of $W_0$ in the cycle-capable subgraph $G_{\mathrm{cyc}}(\sigma)$:
    $$M := \mathrm{Reach}_{G_{\mathrm{cyc}}(\sigma)}(W_0) \subseteq V_{\mathrm{cyc}}(\sigma).$$
    *(Note: By (I4), $W_0 \subseteq V_{\mathrm{cyc}}(\sigma)$, so $W_0 \subseteq M$, hence $W_0 \neq \emptyset \implies M \neq \emptyset$.)*
  - For every $v \in M$, compute its **trial reference count**:
    $$\mathrm{trial\_rc}(v) := H(v).\mathrm{rc} - \deg^-_{M}(v),$$
    where $\deg^-_M(v) := |\{(u, s, v) \in E_{\mathrm{heap}}(\sigma) \mid u \in M\}|$ (exact because $u \in M \subseteq V_{\mathrm{cyc}}$ and $v \in M \subseteq V_{\mathrm{cyc}}$, so every strong edge $(u, s, v)$ with $u \in M$ is an edge of $G_{\mathrm{cyc}}(\sigma)$).

- **Phase 2 (Scan & Rescue Black)**:
  - Define the externally anchored frontier and rescued (black / live) set:
    $$D_0 := \{v \in M \mid \mathrm{trial\_rc}(v) > 0\}, \qquad D := \mathrm{Reach}_{G_{\mathrm{cyc}}(\sigma)[M]}(D_0) \subseteq M.$$

- **Phase 2b (Base SSCC Survivor Classification — Guardrail C)**:
  - Compute the SCC decomposition of the induced subgraph $G_{\mathrm{cyc}}(\sigma)[D]$.
  - Partition surviving drained witnesses $W_0 \cap D$ into:
    - $W_{\mathrm{acyc}} := \{w \in W_0 \cap D \mid \text{the SCC of } w \text{ in } G_{\mathrm{cyc}}(\sigma)[D] \text{ is trivial}\}$ (**discarded permanently**, keeping `inWitness = false`);
    - $W_{\mathrm{cyc}} := \{w \in W_0 \cap D \mid \text{the SCC of } w \text{ in } G_{\mathrm{cyc}}(\sigma)[D] \text{ is non-trivial}\}$ (**promoted to $S^{\mathrm{old}}$**, setting $S^{\mathrm{old}}_2 := S^{\mathrm{old}}_1 \cup W_{\mathrm{cyc}}$ and $H(w).\mathrm{inWitness} \leftarrow \mathrm{true}$ for all $w \in W_{\mathrm{cyc}}$).
    *(Notice that in Base SSCC, **every** drained witness in a non-trivial live SCC is retained in $S^{\mathrm{old}}_2$; no live-cycle witness is ever dropped.)*

- **Phase 3 (Collect White)**:
  - Define the **white set** $\Gamma := M \setminus D$.
  - If $\Gamma = \emptyset$, return $(\sigma_2, 0)$ (where $\sigma_2$ has updated $S^{\mathrm{new}}_1 = \emptyset$, $S^{\mathrm{old}}_2$, `inWitness` bits, and $\mathrm{alloc\_ctr}_1$, while $H$'s domain/slots/rc, $R$, and $W_{\mathrm{CB}}$ are completely unchanged).
  - If $\Gamma \neq \emptyset$:
    1. *(Unlink white witnesses)* Remove all $w \in \Gamma$ from $S^{\mathrm{new}}_1 \cup S^{\mathrm{old}}_2$ (essential during `MinorGC` because $\Gamma$ may contain an unreachable object that was residing in $S^{\mathrm{old}}$!) and clear their `inWitness` bits; if $S^{\mathrm{old}}$ becomes empty, reset $\mathrm{alloc\_ctr} \leftarrow 0$.
    2. *(Invalidate weak targets)* For every $w \in \Gamma$ with $H(w).\mathrm{hasWeak}$, set $W_{\mathrm{CB}}(cb).\mathrm{target} \leftarrow \mathrm{None}$ for its control block $cb$.
    3. *(Collect external releases & unlink slots)* Build the multiset of external strong targets:
       $$Q_{\mathrm{ext}} := \biguplus \bigl\{\{c\} \;\big|\; (w, s, c) \in E_{\mathrm{heap}}(\sigma),\; w \in \Gamma,\; c \in V_{\mathrm{arc}}(\sigma) \setminus \Gamma\bigr\}.$$
       *(Crucially, `unlink_white_node_slots` inspects **all** strong ARC slots, NOT only `MayCycle` targets! This includes non-`MayCycle` acyclic wrappers $T$ bridging $C_1 \to T \to C_2$ as well as leaf ARC objects.)*
    4. *(Free white shells)* Delete all $w \in \Gamma$ from $\mathrm{dom}(H)$.
    5. *(External cascade release)* Execute $\mathrm{CascadeRelease}(Q_{\mathrm{ext}})$ (producing final state $\sigma'$). Return $(\sigma', |\Gamma|)$.

**Collection Modes:**
- **`MinorGC($\sigma$)`**: Executes **one** round $\mathrm{CollectRound}(\sigma, \mathrm{false})$. *(In Base SSCC, `CascadeRelease` never inserts into $S^{\mathrm{new}}$, so $S^{\mathrm{new}}$ is empty after round 1 and the `run_sscc_collect(false)` loop exits immediately at round 2 entry.)*
- **`MajorGC($\sigma$)`**: Iterates $\sigma^{(0)} := \sigma$, $(\sigma^{(r+1)}, k_{r+1}) := \mathrm{CollectRound}(\sigma^{(r)}, \mathrm{true})$ while $W(\sigma^{(r)}) \neq \emptyset$ and (for $r \ge 1$) $k_r > 0$; terminates returning $\sigma^*$ as soon as either **$W(\sigma^{(r)}) = \emptyset$** (loop-head exit) or **$k_{r+1} = 0$** (i.e., $\Gamma = \emptyset$, loop-tail exit).

### 5.2 Fundamental Closure and Trial-RC Lemmas

**Lemma 2.5 (Out-Closure and Exact Trial-RC Identity).** *For any well-formed state $\sigma$ and any Phase 1–2 sets $M, D$:*
1. *(Out-closure of $M$ in $G_{\mathrm{cyc}}$)* $\forall u \in M,\; \forall (u, s, v) \in E_{\mathrm{heap}}(\sigma),\; v \in V_{\mathrm{cyc}}(\sigma) \implies v \in M$.
2. *(Out-closure of $D$ in $G_{\mathrm{cyc}}$)* $\forall u \in D,\; \forall (u, s, v) \in E_{\mathrm{heap}}(\sigma),\; v \in V_{\mathrm{cyc}}(\sigma) \implies v \in D$.
3. *(Exact Trial-RC Identity)* For every $v \in M$:
   $$\mathrm{trial\_rc}(v) = \deg^-_{\mathrm{root}}(v) + \deg^-_{V(\sigma) \setminus M}(v) \ge 0.$$
   In particular, $\mathrm{trial\_rc}(v) > 0 \iff \deg^-_{\mathrm{root}}(v) \ge 1 \;\lor\; \deg^-_{V(\sigma) \setminus M}(v) \ge 1$.
4. *(Safety of Phase 2b Acyclic Witness Pruning)* Every discarded witness $w \in W_{\mathrm{acyc}}$ lies on **no** directed strong cycle anywhere in $G_{\mathrm{heap}}(\sigma)$. Hence $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma),\, (W(\sigma) \setminus W_0) \cup (W_0 \setminus D) \cup W_{\mathrm{cyc}})$ holds.

*Proof.*
1. Immediate from $M = \mathrm{Reach}_{G_{\mathrm{cyc}}(\sigma)}(W_0)$.
2. If $u \in D \subseteq M$ and $(u, s, v) \in E_{\mathrm{heap}}(\sigma)$ with $v \in V_{\mathrm{cyc}}(\sigma)$, then $v \in M$ by (1), so $(u, s, v)$ is an edge of $G_{\mathrm{cyc}}(\sigma)[M]$; since $u \in \mathrm{Reach}_{G_{\mathrm{cyc}}[M]}(D_0)$, $v \in \mathrm{Reach}_{G_{\mathrm{cyc}}[M]}(D_0) = D$.
3. By (I1) (since $v \in M \subseteq V_{\mathrm{cyc}} \subseteq V_{\mathrm{arc}}$), $H(v).\mathrm{rc} = \deg^-_{V(\sigma)}(v) + \deg^-_{\mathrm{root}}(v) = \deg^-_{M}(v) + \deg^-_{V(\sigma) \setminus M}(v) + \deg^-_{\mathrm{root}}(v)$. Subtracting $\deg^-_M(v)$ yields the exact identity.
4. Suppose for contradiction $w \in W_{\mathrm{acyc}} \subseteq D$ lies on a directed cycle $C$ in $G_{\mathrm{heap}}(\sigma)$. By Lemma 2.0, $V(C) \subseteq V_{\mathrm{cyc}}(\sigma)$. Since $w \in D$ and $D$ is closed under outgoing edges in $G_{\mathrm{cyc}}(\sigma)$ by (2), induction around the edges of $C$ gives $V(C) \subseteq D$. Thus $C$ is a directed cycle wholly inside $G_{\mathrm{cyc}}(\sigma)[D]$ containing $w$, so the SCC of $w$ in $G_{\mathrm{cyc}}(\sigma)[D]$ is non-trivial — contradicting $w \in W_{\mathrm{acyc}}$! Because no cycle of $G_{\mathrm{heap}}(\sigma)$ contains any vertex of $W_{\mathrm{acyc}}$, deleting $W_{\mathrm{acyc}}$ from the DFVS $W(\sigma)$ preserves $\mathrm{IsDFVS}$. $\square$

### 5.3 Theorem 2 — Collector Soundness & Invariant Preservation (`Soundness.lean`)

**Theorem 2 (Collector Soundness).** *Let $\sigma$ satisfy $\mathrm{WF}(\sigma)$, and let $\sigma \xrightarrow{\mathrm{CollectRound}} \sigma'$ (either minor or major). Then:*
1. *(Zero False Reclamation)* $\mathrm{Reach}(\sigma) \cap \Gamma = \emptyset$ and $\mathrm{Reach}(\sigma) \subseteq V(\sigma')$;
2. *(Reachable Subgraph Preservation)* $R(\sigma') = R(\sigma)$, and for every $o \in \mathrm{Reach}(\sigma)$, $H'(o).\mathrm{ty} = H(o).\mathrm{ty}$ and $H'(o).\mathrm{slots} = H(o).\mathrm{slots}$. For any reachable object $z \in \mathrm{Reach}(\sigma) \cap V_{\mathrm{arc}}(\sigma)$ targeted by outgoing strong edges from reclaimed unreachable objects in $\Gamma$ (or cascade-freed unreachable objects), $H'(z).\mathrm{rc}$ decreases by exactly the number of reclaimed incoming edges while staying $\ge 1$ and satisfying **(I1)**;
3. *(No Dangling Witnesses or Pointers & Full Invariant Preservation)* $\mathrm{WF}(\sigma')$ holds (all of I1–I6).

*In particular, by induction on cascade rounds, both `MinorGC` and `MajorGC` satisfy (1)–(3).*

*Proof.*
- **Proof of $\mathrm{Reach}(\sigma) \cap \Gamma = \emptyset$**: Let $x \in \mathrm{Reach}(\sigma) \cap M$; we show $x \in D$. Choose a directed path $r_0 \to r_1 \to \dots \to r_k = x$ in $G_{\mathrm{heap}}(\sigma)$ with $r_0 \in \mathrm{supp}(R)$. Consider the set of indices $I := \{j \in \{0, \dots, k\} \mid r_j \in M \land (j = 0 \lor r_{j-1} \notin M)\}$. Since $r_k = x \in M$, scanning backwards from $k$ until leaving $M$ (or hitting $0$) proves $I \neq \emptyset$. Let $i := \max I$, so that $r_i, r_{i+1}, \dots, r_k \in M$.
  - If $i = 0$, then $r_0 \in \mathrm{supp}(R)$ gives $\deg^-_{\mathrm{root}}(r_0) \ge 1$, so by Lemma 2.5(3), $\mathrm{trial\_rc}(r_0) \ge 1 > 0$, hence $r_0 \in D_0$.
  - If $i > 0$, then $(r_{i-1}, s, r_i) \in E_{\mathrm{heap}}(\sigma)$ with $r_{i-1} \in V(\sigma) \setminus M$ gives $\deg^-_{V(\sigma) \setminus M}(r_i) \ge 1$, so by Lemma 2.5(3), $\mathrm{trial\_rc}(r_i) \ge 1 > 0$, hence $r_i \in D_0$.
  - Since every $r_j$ ($i \le j \le k$) lies in $M \subseteq V_{\mathrm{cyc}}(\sigma)$, every step $r_j \to r_{j+1}$ ($i \le j < k$) is an edge of $G_{\mathrm{cyc}}(\sigma)[M]$. Therefore $x = r_k \in \mathrm{Reach}_{G_{\mathrm{cyc}}[M]}(D_0) = D$, so $x \notin \Gamma = M \setminus D$.
- **Proof of Phase 3 Invariant Preservation & Survival of $\mathrm{Reach}(\sigma)$**:
  - First check that **no edge enters $\Gamma$ from $V(\sigma) \setminus \Gamma$ and no root points into $\Gamma$**:
    - For any $w \in \Gamma \subseteq M$: since $w \notin D$, we have $w \notin D_0$, so $\mathrm{trial\_rc}(w) = 0$. By Lemma 2.5(3), $\deg^-_{\mathrm{root}}(w) = 0$ and $\deg^-_{V(\sigma) \setminus M}(w) = 0$.
    - Can any $u \in D$ have an edge $(u, s, w)$ into $w \in \Gamma$? Since $w \in M \subseteq V_{\mathrm{cyc}}(\sigma)$ and $D$ is closed under outgoing $G_{\mathrm{cyc}}$-edges (Lemma 2.5(2)), $(u, s, w)$ would force $w \in D$, contradicting $w \in \Gamma = M \setminus D$!
    - Therefore, **every incoming edge to $\Gamma$ originates strictly inside $\Gamma$**, and $\mathrm{supp}(R) \cap \Gamma = \emptyset$!
  - Consequently, deleting $\Gamma$ from $\mathrm{dom}(H)$ leaves zero dangling pointers in $R$ or in surviving objects $V(\sigma) \setminus \Gamma$ (I3).
  - For every surviving $z \in V_{\mathrm{arc}}(\sigma) \setminus \Gamma$, deleting $\Gamma$ removes exactly $Q_{\mathrm{ext}}(z)$ incoming edges to $z$, so $H(z).\mathrm{rc} = \deg^-_{V \setminus \Gamma}(z) + \deg^-_{\mathrm{root}}(z) + Q_{\mathrm{ext}}(z)$.
  - Prior to $\mathrm{CascadeRelease}(Q_{\mathrm{ext}})$, Phase 2b preserved $\mathrm{IsDFVS}$ on $G_{\mathrm{heap}}(\sigma)$ (Lemma 2.5(4)), and removing $\Gamma$ from both $V$ and $S^{\mathrm{new}}_1 \cup S^{\mathrm{old}}_2$ preserves $\mathrm{IsDFVS}$ (Lemma 2.2) and (I4) (zero dangling witnesses, even for `MinorGC` freeing white nodes from $S^{\mathrm{old}}$!).
  - Applying Lemma 1.1(1)–(3) and Lemma 1.1(4) (with $W^* := (S^{\mathrm{new}}_1 \cup S^{\mathrm{old}}_2) \setminus \Gamma$) to $\mathrm{CascadeRelease}(Q_{\mathrm{ext}})$ establishes $\mathrm{WF}(\sigma')$ (all of I1–I6) and guarantees no object in $\mathrm{Reach}_{G_{\mathrm{heap}}[V \setminus \Gamma]}(\mathrm{supp}(R)) = \mathrm{Reach}(\sigma)$ is freed! $\square$

### 5.4 Theorem 5 — Strict Termination (`Termination.lean`)

**Theorem 5 (Termination on Finite Heaps).** *For every well-formed state $\sigma$ with finite heap $|V(\sigma)| < \infty$:*
1. *Every `CascadeRelease` terminates in at most $|Q| + |E_{\mathrm{heap}}(\sigma)|$ iterations (Lemma 1.1).*
2. *Every single `CollectRound` terminates in $O(|M| + |E(M)|)$ graph operations (BFS for $M$, BFS for $D$, iterative Tarjan SCC on $G_{\mathrm{cyc}}[D]$, linear white cleanup).*
3. *`MajorGC`($\sigma$) terminates in at most $|V(\sigma)| + 1$ rounds — and more tightly, in at most $1 + h$ rounds, where $h \in \mathbb{N}$ is the **maximum number of SCC vertices** on any directed path in the condensation DAG $\mathrm{CondDAG}(G_{\mathrm{heap}}[U(\sigma)])$ (with $h = 0$ when $U(\sigma) = \emptyset$; e.g., $1$ unreachable SCC plus $1$ live SCC has $h = 1$ and takes at most $1 + 1 = 2$ rounds).*

*Proof of (3).* Each non-terminating round $r$ satisfies $k_r = |\Gamma_r| \ge 1$, so $|V(\sigma^{(r)})| \le |V(\sigma^{(r-1)})| - |\Gamma_r| \le |V(\sigma^{(r-1)})| - 1$. Since $|V| \in \mathbb{N}$ is non-negative, at most $|V(\sigma)|$ non-empty rounds can occur, plus at most $1$ final terminating round ($W = \emptyset$ or $\Gamma = \emptyset$). By Lemma 3.2 below, every round removes every source SCC of $G_{\mathrm{heap}}[U]$ (and `CascadeRelease` simultaneously reclaims any directly bridged acyclic descendants), strictly reducing the maximum number of SCC vertices $h$ on any directed path in $\mathrm{CondDAG}(G_{\mathrm{heap}}[U])$ by at least $1$ per round (reaching $h = 0$ in at most $h$ non-empty rounds, followed by at most $1$ final terminating round), yielding the tighter bound $1 + h$. $\square$

### 5.5 Theorem 3A — Major GC Completeness (`Completeness.lean`, Revision ①)

We prove **Major GC Completeness** unconditionally (independent of scheduling), explicitly proving **both** termination branches ($D = \emptyset$ / $W(\sigma^*) = \emptyset$ direct termination AND the final non-empty round using exact inclusion **$W(\sigma^*) \subseteq D$**).

**Lemma 3.1 (Source-SCC Lemma for Non-Empty Unreachable Subgraphs).**
*Let $\sigma$ satisfy $\mathrm{WF}(\sigma)$ and suppose $U(\sigma) := V_{\mathrm{arc}}(\sigma) \setminus \mathrm{Reach}(\sigma) \neq \emptyset$. Then the induced subgraph $G_{\mathrm{heap}}(\sigma)[U(\sigma)]$ contains at least one **source SCC** $K \subseteq U(\sigma)$ (an SCC with zero incoming edges from $U(\sigma) \setminus K$), and EVERY source SCC $K$ of $G_{\mathrm{heap}}(\sigma)[U(\sigma)]$ satisfies:*
1. *Zero external incoming edges or roots: $\forall x \in K,\, \deg^-_{\mathrm{root}}(x) = 0$ and $\deg^-_{V(\sigma) \setminus K}(x) = 0$;*
2. *$K$ is a **non-trivial** SCC (contains a directed cycle $C \subseteq K$);*
3. *$K \subseteq V_{\mathrm{cyc}}(\sigma)$ and $K \cap W(\sigma) \neq \emptyset$.*

*Proof.* Because $U(\sigma)$ is finite and non-empty, its condensation DAG $\mathrm{CondDAG}(G_{\mathrm{heap}}[U(\sigma)])$ is a finite non-empty DAG and therefore possesses at least one source node (an SCC $K \subseteq U(\sigma)$ with zero incoming edges from $U(\sigma) \setminus K$).
1. Fix $x \in K \subseteq U(\sigma)$. Since $x \notin \mathrm{Reach}(\sigma)$, $x$ cannot appear in $R$ ($\deg^-_{\mathrm{root}}(x) = 0$) and cannot receive any edge from $\mathrm{Reach}(\sigma)$ (otherwise $x$ would be root-reachable). Because immortal objects $V_{\mathrm{imm}}(\sigma)$ have $\mathrm{StrongSlots} = \emptyset$ by (I1), no edge can originate from $V_{\mathrm{imm}}(\sigma)$ either. Since $K$ is a source SCC of $U(\sigma)$, $x$ receives no edge from $U(\sigma) \setminus K$. As $V(\sigma) = \mathrm{Reach}(\sigma) \cup U(\sigma) \cup V_{\mathrm{imm}}(\sigma)$, $\deg^-_{V(\sigma) \setminus K}(x) = 0$.
2. Suppose for contradiction $K = \{u\}$ were trivial (no self-loop). Then $\deg^-_K(u) = 0$, so by (1), $\deg^-_{G_{\mathrm{heap}}}(u) + \deg^-_{\mathrm{root}}(u) = 0$. Since $u \in U(\sigma) \subseteq V_{\mathrm{arc}}(\sigma)$, (I1) yields $H(u).\mathrm{rc} = 0$, contradicting Live Positivity (I2). Therefore $K$ is non-trivial and contains a directed cycle $C \subseteq K$.
3. Because $K$ is strongly connected and non-trivial, every vertex $x \in K$ lies on a simple directed cycle inside $K$; by Lemma 2.0, every $x \in K$ satisfies $x \in V_{\mathrm{cyc}}(\sigma)$. Since $K$ contains a cycle $C$ and $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma), W(\sigma))$ holds by (I5), $V(C) \cap W(\sigma) \neq \emptyset$, so $K \cap W(\sigma) \neq \emptyset$. $\square$

**Lemma 3.2 (Single-Round Major Progress).**
*In any Major GC round from well-formed $\sigma$, every source SCC $K$ of $G_{\mathrm{heap}}(\sigma)[U(\sigma)]$ satisfies $K \subseteq M$, $\forall x \in K,\, \mathrm{trial\_rc}(x) = 0$, $K \cap D = \emptyset$, and therefore $K \subseteq \Gamma = M \setminus D$.*

*Proof.* By Lemma 3.1(3), $K \subseteq V_{\mathrm{cyc}}(\sigma)$ and there exists $w \in K \cap W(\sigma)$. Since `MajorGC` drains $W_0 = W(\sigma)$, $w \in W_0$. Because $K$ is strongly connected and $K \subseteq V_{\mathrm{cyc}}(\sigma)$, every $x \in K$ is reachable from $w$ in $G_{\mathrm{cyc}}(\sigma)$, so $K \subseteq \mathrm{Reach}_{G_{\mathrm{cyc}}(\sigma)}(W_0) = M$.
For every $x \in K$, Lemma 3.1(1) gives $\deg^-_{\mathrm{root}}(x) = 0$ and $\deg^-_{V(\sigma) \setminus K}(x) = 0$; since $K \subseteq M$ implies $V(\sigma) \setminus M \subseteq V(\sigma) \setminus K$, we have $\deg^-_{V(\sigma) \setminus M}(x) = 0$. By Lemma 2.5(3), $\mathrm{trial\_rc}(x) = 0$, so $K \cap D_0 = \emptyset$.
Finally, suppose for contradiction some $x \in K$ belonged to $D = \mathrm{Reach}_{G_{\mathrm{cyc}}[M]}(D_0)$. Take a path $y = p_0 \to \dots \to p_\ell = x$ in $G_{\mathrm{cyc}}[M]$ with $y \in D_0$. Because $K$ has zero incoming edges from $V(\sigma) \setminus K$ (Lemma 3.1(1)), backward induction from $p_\ell = x \in K$ forces $p_{\ell-1}, \dots, p_0 \in K$, hence $y \in K \cap D_0$ — contradiction! Thus $K \cap D = \emptyset$, and since $K \subseteq M$, $K \subseteq M \setminus D = \Gamma$. $\square$

**Theorem 3A (Major GC Completeness — Scheduling-Independent).**
*For every well-formed safe-point state $\sigma$ satisfying $\mathrm{WF}(\sigma)$, executing $\mathrm{MajorGC}(\sigma)$ terminates in a well-formed state $\sigma^*$ satisfying:*
$$U(\sigma^*) = \emptyset, \qquad \text{and hence} \qquad V_{\mathrm{arc}}(\sigma^*) = \mathrm{Reach}(\sigma^*) \cap V_{\mathrm{arc}}(\sigma^*).$$

*Proof.* By Theorem 5(3) and Theorem 2, $\mathrm{MajorGC}(\sigma)$ terminates in a well-formed state $\sigma^*$ satisfying $\mathrm{WF}(\sigma^*)$. We analyze **both** possible termination branches of the Major GC cascade loop explicitly:

- **Branch 1 — Direct Termination with $W(\sigma^*) = \emptyset$ (covers both initial $W(\sigma) = \emptyset$ AND the $D = \emptyset$ direct-termination branch):**
  - *Subcase 1a (Initial empty witnesses)*: $W(\sigma) = \emptyset$; loop exits immediately at round 1 entry with $\sigma^* = \sigma$ and $W(\sigma^*) = \emptyset$.
  - *Subcase 1b ($D = \emptyset$ direct-termination branch)*: The last non-empty round $r$ executes from $\sigma^{(r-1)}$ with $W_0 \neq \emptyset$, marks $M \neq \emptyset$, and computes **$D = \emptyset$** (every marked vertex is white, $\Gamma = M \neq \emptyset$). Then Phase 2b is vacuous ($W_{\mathrm{cyc}} \subseteq W_0 \cap D = \emptyset$), leaving $S^{\mathrm{new}}_2 = S^{\mathrm{old}}_2 = \emptyset$. Phase 3 frees $\Gamma = M$ and runs `CascadeRelease(Q_ext)`, which in Base SSCC inserts zero witnesses (Lemma 1.1(2)). Thus $\sigma^{(r)}$ satisfies **$W(\sigma^{(r)}) = \emptyset \subseteq D = \emptyset$**. On iteration $r + 1$, Phase 0 drains $W_0 = W(\sigma^{(r)}) = \emptyset$ and terminates directly with $\sigma^* = \sigma^{(r)}$.
  - *Completeness for Branch 1*: Suppose for contradiction $U(\sigma^*) \neq \emptyset$. By Lemma 3.1(3) applied to $\mathrm{WF}(\sigma^*)$, there exists a source SCC $K \subseteq U(\sigma^*)$ with $K \cap W(\sigma^*) \neq \emptyset$ — contradicting $W(\sigma^*) = \emptyset$! (Equivalently, since $W(\sigma^*) = \emptyset$, (I5) states that $G_{\mathrm{heap}}(\sigma^*)$ itself is a DAG, contradicting the existence of the non-trivial source SCC $K$.) Hence $U(\sigma^*) = \emptyset$.

- **Branch 2 — Non-Empty Final Round Terminating with $\Gamma = M \setminus D = \emptyset$ ($W_0 \neq \emptyset$, $D = M \neq \emptyset$):**
  Let $\sigma_{\mathrm{pre}}$ be the well-formed state entering this final round, draining $W_0 = W(\sigma_{\mathrm{pre}}) \neq \emptyset$, marking $M \neq \emptyset$, rescuing $D = M \neq \emptyset$, and obtaining $\Gamma = M \setminus D = \emptyset$.
  - Because $\Gamma = \emptyset$, Phase 3 performs no deallocations and no slot mutations: $G_{\mathrm{heap}}(\sigma^*) = G_{\mathrm{heap}}(\sigma_{\mathrm{pre}})$, $R(\sigma^*) = R(\sigma_{\mathrm{pre}})$, and $U(\sigma^*) = U(\sigma_{\mathrm{pre}})$.
  - Phase 2b sets $S^{\mathrm{new}}(\sigma^*) = \emptyset$ and $S^{\mathrm{old}}(\sigma^*) = W_{\mathrm{cyc}} \subseteq W_0 \cap D$, establishing the **exact witness-set inclusion**:
    $$W(\sigma^*) = W_{\mathrm{cyc}} \subseteq W_0 \cap D \subseteq D.$$
    *(Remark: Equality $W(\sigma^*) = D$ does NOT hold in general, because $D$ may contain non-witness objects reached during BFS as well as trivial-SCC witnesses $W_{\mathrm{acyc}}$ discarded in Phase 2b; only the exact inclusion $W(\sigma^*) \subseteq D$ holds.)*
  - *Completeness for Branch 2*: Suppose for contradiction $U(\sigma^*) \neq \emptyset$. By Lemma 3.1 applied to $\sigma^*$, there exists a source SCC $K \subseteq U(\sigma^*) = U(\sigma_{\mathrm{pre}})$ with $K \cap W(\sigma^*) \neq \emptyset$. Pick $w \in K \cap W(\sigma^*)$. Because $W(\sigma^*) \subseteq D$, we have $w \in K \cap D$, so $K \cap D \neq \emptyset$. Yet by Lemma 3.2 applied to this very Major GC round on $\sigma_{\mathrm{pre}}$, every source SCC $K$ of $U(\sigma_{\mathrm{pre}})$ satisfies $K \cap D = \emptyset$ (and $K \subseteq \Gamma = \emptyset$) — contradiction! Hence $U(\sigma^*) = \emptyset$.

In both branches, $U(\sigma^*) = \emptyset$. Combining with Theorem 2(1) yields exact reclamation $V_{\mathrm{arc}}(\sigma^*) = \mathrm{Reach}(\sigma^*) \cap V_{\mathrm{arc}}(\sigma^*)$. $\square$

### 5.6 Theorem 3B — Automatic Scheduling Liveness & Boundary Analysis (Revision ④)

**Strict Separation Principle.** Theorem 3A (**Major GC Completeness**) is a deterministic safety/functional property of `MajorGC` holding unconditionally on every well-formed state. By contrast, **Automatic Scheduling Liveness** — whether an unreachable object $o \in U(\sigma_{t_0})$ is eventually reclaimed automatically without an explicit `gc_collect()` call — is a **temporal property** depending on the runtime's amortized scheduling policy and mutator fairness.

**Talqor's Generational Trigger Policy (`runtime_sscc.rs:57-96, 263-282`):**
Let $T_{\min} := 4096$ and $L(\sigma) := |V_{\mathrm{cyc}}(\sigma)|$:
$$T_{\mathrm{minor}}(L) := \max\bigl(T_{\min},\; \lfloor L / 2 \rfloor\bigr), \qquad T_{\mathrm{major}}(|S^{\mathrm{old}}|, L) := \max\bigl(T_{\min},\; 2 \cdot |S^{\mathrm{old}}|,\; \lfloor L / 2 \rfloor\bigr).$$
- **Minor trigger**: Checked at the safe point after $\mu_5$ in `record_witness_inner`; fires `MinorGC` when $|S^{\mathrm{new}}| \ge T_{\mathrm{minor}}(L)$.
- **Major trigger**: Checked at the safe point after `Alloc(t)` when $\mathrm{MayCycle}(t)$ and $|S^{\mathrm{old}}| > 0$ (increments $\mathrm{alloc\_ctr} \mathrel{+}= 1$); fires `MajorGC` when $\mathrm{alloc\_ctr} \ge T_{\mathrm{major}}(|S^{\mathrm{old}}|, L)$.

**Four Explicit Non-Liveness Boundary Counterexamples (When Fairness Fails):**
Under automatic scheduling alone (no explicit `gc_collect()`), $\mathrm{Unreachable}(o) \implies \Diamond \mathrm{Reclaimed}(o)$ does **NOT** hold unconditionally; all four boundary regimes below are genuine non-liveness counterexamples:

1. **Boundary 1 — Small $S^{\mathrm{new}}$ Quiescence ($1 \le |S^{\mathrm{new}}| < T_{\mathrm{minor}}(L)$ and $S^{\mathrm{old}} = \emptyset$)**:
   Suppose an unreachable cycle $C$ has its witness(es) solely in $S^{\mathrm{new}}$ with $|S^{\mathrm{new}}| < 4096$, while $S^{\mathrm{old}} = \emptyset$. Because `note_cycle_alloc_needs_major` returns `false` immediately whenever $S^{\mathrm{old}} = \emptyset$, if the mutator subsequently performs **only** `Alloc` (even infinitely many cycle-capable allocations!), pure reads, scalar work, or statically barrier-elided stores (`FreshDisjoint`/`DiffScc`/`LeafVal`), neither `MinorGC` nor `MajorGC` ever triggers automatically, and $C$ persists until either $|S^{\mathrm{new}}|$ reaches $T_{\mathrm{minor}}(L)$ or `gc_collect()` is called.
2. **Boundary 2 — Leaf-Only Allocations While $|S^{\mathrm{old}}| > 0$**:
   Suppose an unreachable cycle $C$ has a witness in $S^{\mathrm{old}}$ ($|S^{\mathrm{old}}| > 0$), and the mutator thereafter allocates **only non-cycle-capable objects** (strings, vectors, tensors, `list[int]`, trivial-SCC classes with `META_MAY_CYCLE == 0`) or performs pure computation. Because `inc_live_cycle_capable()` is invoked only on cycle-capable allocations, $\mathrm{alloc\_ctr}$ never increments and `MajorGC` never fires automatically.
3. **Boundary 3 — Unbounded $|S^{\mathrm{old}}|$ Growth at Rate $\ge \frac{1}{2}$ per Cycle-Capable Allocation**:
   Suppose at step $k = 1, 2, \dots$ the mutator allocates a cycle-capable node $a_k$, creates a live self-loop $a_k.\mathrm{next} = a_k$, and keeps all $a_k$ rooted, while one earlier unreachable cycle sits in $S^{\mathrm{old}}$. Each time `MinorGC` fires at $|S^{\mathrm{new}}| = \max(4096, \lfloor L/2 \rfloor)$, all new live self-loops promote to $S^{\mathrm{old}}$, keeping $|S^{\mathrm{old}}| \ge L / 2$ so that $2 \cdot |S^{\mathrm{old}}| \ge L$. Because $\mathrm{alloc\_ctr}$ grows at slope $1$ per cycle-capable allocation ($\mathrm{alloc\_ctr} \le L - 4096 < L$) while $T_{\mathrm{major}} \ge 2|S^{\mathrm{old}}|$ grows at slope $\ge 1$ (specifically $2r \ge 1$ whenever witness promotion rate $r \ge \frac{1}{2}$), $\mathrm{alloc\_ctr}$ **never catches up** to $T_{\mathrm{major}}$ and automatic `MajorGC` never fires!
4. **Boundary 4 — Weak-Reference Resurrection (`WeakUpgrade`) of Strongly-Unreachable Cycles**:
   If a live `WeakControlBlock` reachable from $R$ targets a node $x \in U(\sigma_{t_0})$ lying on an unreachable strong cycle (whose $H(x).\mathrm{rc} \ge 1$ has not yet been reclaimed by `MajorGC`), executing `WeakUpgrade` (`talqor_weak_load`) before `MajorGC` increments $H(x).\mathrm{rc}$ and inserts $x$ into $R$, **resurrecting** $x$ (and every node reachable from $x$, including $o$) back into $\mathrm{Reach}(\sigma)$!
   *(Also note that `MinorGC` alone does not guarantee reclaiming cycles anchored by an $S^{\mathrm{old}}$ witness or downstream of a non-`MayCycle` acyclic bridge $C_1 \to T \to C_2$: Round 1 of `MinorGC` reclaims $C_1$, promotes $C_2$'s witness to $S^{\mathrm{old}}$, then frees $T$, deferring $C_2$ to the next `MajorGC`.)*

**Theorem 3B (Automatic Scheduling Liveness Under Explicit Fairness).**
*Let $\sigma_0 \to \sigma_1 \to \dots$ be an infinite execution trace under Talqor's generational policy, and let $o \in U(\sigma_{t_0})$. Suppose the trace satisfies the following three fairness assumptions for all $t \ge t_0$:*
- **(F1 — Sub-Critical Live-Witness Growth)**: There exist constants $M_{\mathrm{old}} \ge 0$ and $\rho < \frac{1}{2}$ such that for any suffix of $k$ cycle-capable allocations without a `MajorGC`, $|S^{\mathrm{old}}(\sigma_t)| \le M_{\mathrm{old}} + \rho \cdot k$ (in particular, this holds automatically whenever the live heap $|V_{\mathrm{cyc}}|$ or live witness count $|S^{\mathrm{old}}|$ is bounded).
- **(F2 — Cycle-Capable Allocation Fairness)**: Whenever $|S^{\mathrm{old}}(\sigma_t)| > 0$ persists without an explicit `MajorGC`, infinitely many cycle-capable allocations occur.
- **(F3 — Small-$S^{\mathrm{new}}$ Promotion Fairness)**: Whenever $S^{\mathrm{old}}(\sigma_t) = \emptyset$ and $S^{\mathrm{new}}(\sigma_t) \neq \emptyset$, eventually either $|S^{\mathrm{new}}|$ reaches $T_{\mathrm{minor}}(L)$ (via unproved stores) or an explicit `MajorGC` executes.

*Then:*
$$\mathrm{Unreachable}(o) \;\implies\; \Diamond\bigl(\mathrm{Reclaimed}(o) \;\lor\; \mathrm{WeakResurrected}(o)\bigr),$$
*where $\mathrm{WeakResurrected}(o)$ holds at step $t \ge t_0$ iff $o \in \mathrm{Reach}(\sigma_t)$ (which can occur ONLY via a `WeakUpgrade` targeting an ancestor of $o$ in $U$). Equivalently, if $o$ remains strongly unreachable (no `WeakUpgrade` resurrects any ancestor of $o$), then $\Diamond \mathrm{Reclaimed}(o)$ holds.*

*Proof.* Assume $o \in U(\sigma_{t_0})$ is never reclaimed by `CascadeRelease` or `MinorGC`, and never weak-resurrected (so $o \in U(\sigma_t)$ for all $t \ge t_0$). Define the finite ancestor set $U_o(\sigma_t) := \{x \in U(\sigma_t) \mid x \to^*_{G_{\mathrm{heap}}(\sigma_t)} o\}$. Because no `WeakUpgrade` ever resurrects any node in $U_o$ (otherwise $o$ itself would become reachable), no mutator step can obtain a reference to, mutate, add edges to, or ARC-drop any vertex in $U_o$. Thus $U_o(\sigma_t)$ is monotonically non-increasing (shrinking only when a `MinorGC` reclaims a subset of $U_o$); since $|U_o(\sigma_{t_0})| < \infty$, there exists $t^* \ge t_0$ after which $U_o(\sigma_t) = U_o(\sigma_{t^*})$ is constant (no further `MinorGC` reclaims any vertex of $U_o$). Because $o \in U_o(\sigma_{t^*})$ and $U_o$ is closed under predecessors in $U$, any source SCC $K$ of $G_{\mathrm{heap}}[U_o(\sigma_{t^*})]$ is also a source SCC of $G_{\mathrm{heap}}[U(\sigma_{t^*})]$, so by Lemma 3.1(3), $K \cap W(\sigma_t) \neq \emptyset$ for all $t \ge t^*$.
- **Step 1 (Establishing a persistent $|S^{\mathrm{old}}| \ge 1$ suffix, or early `MajorGC`)**: Suppose no `MajorGC` has yet fired; we split exhaustively over whether $S^{\mathrm{old}}$ ever empties after $t^*$:
  - *Case 1a*: $|S^{\mathrm{old}}(\sigma_t)| > 0$ holds for **every** $t \ge t^*$ prior to `MajorGC`. Set $t_1 := t^*$.
  - *Case 1b*: There exists a **first** step $t' \ge t^*$ prior to `MajorGC` at which $S^{\mathrm{old}}(\sigma_{t'}) = \emptyset$ (covering both $S^{\mathrm{old}}(\sigma_{t^*}) = \emptyset$ directly and the case where an unrelated live cycle keeping $S^{\mathrm{old}}$ non-empty at $t^*$ is ARC-dropped at $t' > t^*$). At step $t'$, since $K \cap W(\sigma_{t'}) \neq \emptyset$ and $S^{\mathrm{old}}(\sigma_{t'}) = \emptyset$, we have $K \cap S^{\mathrm{new}}(\sigma_{t'}) \neq \emptyset$, so $S^{\mathrm{new}}(\sigma_{t'}) \neq \emptyset$. By **(F3)**, eventually either an explicit `MajorGC` executes (reclaiming $o$ immediately by Theorem 3A) or `MinorGC` fires at some $t_1 > t'$. Immediately after that `MinorGC` at $t_1$, $S^{\mathrm{new}}(\sigma_{t_1}) = \emptyset$ while $K$ survived unchanged ($t_1 > t' \ge t^*$), so $K \cap S^{\mathrm{old}}(\sigma_{t_1}) = K \cap W(\sigma_{t_1}) \neq \emptyset$. Because no node of $K$ can be mutated, ARC-freed, or reclaimed by any subsequent `MinorGC` ($t \ge t_1 > t^*$), every witness in $K \cap S^{\mathrm{old}}(\sigma_{t_1})$ remains in $S^{\mathrm{old}}$ continuously until `MajorGC` fires! Thus $|S^{\mathrm{old}}(\sigma_t)| \ge 1$ holds for **all** $t \ge t_1$ prior to `MajorGC`.
- **Step 2 (Guaranteed `MajorGC` Firing)**: In both Case 1a and Case 1b, $|S^{\mathrm{old}}(\sigma_t)| > 0$ holds continuously for every $t \ge t_1$ prior to `MajorGC` (so $\mathrm{alloc\_ctr}$ is never reset to $0$ before `MajorGC`). By **(F2)**, cycle-capable allocations occur infinitely often. After $k$ cycle-capable allocations since $t_1$ (with initial $L_1 = L(\sigma_{t_1})$ and $\mathrm{alloc\_ctr}_1 \ge 0$), we have:
  - $\mathrm{alloc\_ctr} = \mathrm{alloc\_ctr}_1 + k \ge k$;
  - $L \le L_1 + k$, so $\lfloor L / 2 \rfloor \le \frac{L_1}{2} + \frac{1}{2} k$;
  - By **(F1)**, $2 \cdot |S^{\mathrm{old}}| \le 2 M_{\mathrm{old}} + 2\rho \cdot k$ where $2\rho < 1$.
  Since $1 > \max(\frac{1}{2}, 2\rho)$, choosing
  $$k > \max\!\left(T_{\min},\; L_1,\; \frac{2 M_{\mathrm{old}}}{1 - 2\rho}\right)$$
  guarantees $\mathrm{alloc\_ctr} \ge k \ge \max(T_{\min}, 2|S^{\mathrm{old}}|, \lfloor L/2 \rfloor) = T_{\mathrm{major}}(|S^{\mathrm{old}}|, L)$!
  Thus automatic `MajorGC` MUST fire at some finite step $t_2 \ge t_1$. By Theorem 3A, $U(\sigma_{t_2}) = \emptyset$, contradicting $o \in U(\sigma_{t_2})$. $\square$

---

## 6. Witness Compression: Major-GC DFS-FVS vs. Experimental Single-Rep Failure (`Compression.lean`)

### 6.1 Optional Major-GC Safe DFS-FVS Compression (`--sscc-compress-fvs`)

Theorem 4 proves that without overwrite guards, any deletion-robust witness set MUST be a DFVS of $G_{\mathrm{heap}}$. Optional **`--sscc-compress-fvs`** (evaluated independently in Milestone 4.0e Configuration E) shrinks $S^{\mathrm{old}}$ strictly **within the space of valid DFVSs** during **Major GC only**, requiring **zero overwrite guards** and **zero extra header bits**.

**Algorithm (Major GC Phase 2b Replacement when `--sscc-compress-fvs` is enabled):**
During a **Major GC** round (`isMajor == true`, so $S^{\mathrm{new}} \cup S^{\mathrm{old}}$ was completely drained upfront into $W_0$ and all `inWitness` bits of $W_0$ were cleared):
1. Run iterative Tarjan SCC over $G_{\mathrm{cyc}}(\sigma)[D]$ while maintaining an **explicit 3-color DFS active-path vector** `on_call_stack: Vec<bool>` (`true` iff vertex $v$ is currently on the DFS recursion `call_stack`, i.e., **Gray**; `false` when unvisited [**White**] or popped from `call_stack` [**Black**]).
   > **Critical Implementation Precision (`runtime_sscc.rs`)**: 3-color DFS **Gray** MUST be tracked via `on_call_stack[v]` (active recursion path), **NOT** Tarjan's `on_stack[v]` (which remains `true` for already-finished vertices still waiting on `tarjan_stack` and thus includes intra-SCC cross-edges!). While using `on_stack[v]` would still be a superset of back-edges (sound), only `on_call_stack[v]` yields exact 3-color DFS back-edge targets.
2. Whenever the DFS explores an edge $(u, v) \in E(G_{\mathrm{cyc}}[D])$ where `on_call_stack[v] == true` (including self-loops $u = v$), mark $v$ as a **DFS back-edge target** (`is_back_target[v] = true`). Let $F_{\mathrm{global}} := \{v \in D \mid \text{is\_back\_target}[v]\}$.
3. For each SCC $K$ emitted by Tarjan on $G_{\mathrm{cyc}}(\sigma)[D]$:
   - If $K$ is **trivial**: discard all $w \in W_0 \cap K$ (identical to Base SSCC).
   - If $K$ is **non-trivial**: let $W_K := W_0 \cap K$ and $F_K := F_{\mathrm{global}} \cap K$. Choose monotonically:
     $$W'_K := \begin{cases} F_K & \text{if } |F_K| < |W_K|, \\ W_K & \text{otherwise.} \end{cases}$$
   - Promote all $w \in W'_K$ into $S^{\mathrm{old}}$, setting $H(w).\mathrm{inWitness} \leftarrow \mathrm{true}$ (and `IN_OLD = true` on containers) for every $w \in W'_K$ — **including newly elected nodes $w \in F_K \setminus W_0$** that were not previously in $W_0$! (All displaced $w \in W_K \setminus F_K$ keep `inWitness = false` as cleared in Phase 0 and are pruned from `WitnessDiagRegistry` when `--sscc-diag-cycles` is active.)
4. On **Minor GC** (`isMajor == false`), `--sscc-compress-fvs` is inactive and falls back to exact Base SSCC Phase 2b (zero cross-generation mutation of undrained `S_OLD`).

**Lemma 6.1 (3-Color DFS Finish-Time / Back-Edge DFVS Lemma).**
*Let $\mathcal{F}$ be any complete 3-color DFS forest of a finite directed graph $H = (V_H, E_H)$ with finish-time bijection $f : V_H \to \{1, \dots, |V_H|\}$, and let $B_{\mathcal{F}} := \{(u, v) \in E_H \mid v \text{ is Gray when } (u, v) \text{ is explored}\}$ be the set of back-edges. Define the back-edge target set $F_{\mathrm{tgt}} := \{v \in V_H \mid \exists u,\, (u, v) \in B_{\mathcal{F}}\}$ (and symmetrically $F_{\mathrm{src}} := \{u \in V_H \mid \exists v,\, (u, v) \in B_{\mathcal{F}}\}$). Then:*
1. *Every non-back-edge $(x, y) \in E_H \setminus B_{\mathcal{F}}$ satisfies $f(x) > f(y)$.*
2. *Both $\mathrm{IsDFVS}(H, F_{\mathrm{tgt}})$ and $\mathrm{IsDFVS}(H, F_{\mathrm{src}})$ hold.*
3. *For every back-edge $(u, v) \in B_{\mathcal{F}}$, $u$ and $v$ lie in the same non-trivial SCC of $H$. Hence for every non-trivial SCC $K$ of $H$, $F_K := F_{\mathrm{tgt}} \cap K$ satisfies $\mathrm{IsDFVS}(H[K], F_K)$.*

*Proof.*
1. When edge $(x, y)$ is explored while $x$ is Gray (`on_call_stack[x] == true`), consider $y$'s color:
   - *White (tree edge)*: $y$ is pushed onto `call_stack` above $x$, so $y$ finishes before $x$: $f(y) < f(x)$.
   - *Black (forward or cross edge)*: $y$ was already popped from `call_stack` before $x$ finishes, so $f(y) < f(x)$.
   - *Gray (back edge)*: $(x, y) \in B_{\mathcal{F}}$ (excluded from $E_H \setminus B_{\mathcal{F}}$).
2. Let $C = (v_0, \dots, v_{m-1})$ ($m \ge 1$) be any directed cycle in $H$. If $E(C) \cap B_{\mathcal{F}} = \emptyset$, then by (1) we obtain $f(v_0) > f(v_1) > \dots > f(v_{m-1}) > f(v_0)$, a contradiction! Hence $C$ contains at least one back-edge $(u, v) \in E(C) \cap B_{\mathcal{F}}$, so $v \in V(C) \cap F_{\mathrm{tgt}}$ and $u \in V(C) \cap F_{\mathrm{src}}$.
3. If $(u, v) \in B_{\mathcal{F}}$, then $v$ is an ancestor of $u$ on `call_stack` (or $v = u$), so $v \to^*_H u$ and $(u, v) \in E_H$; thus $u$ and $v$ are mutually reachable via a non-empty closed walk and lie in the same non-trivial SCC $K$. For any cycle $C \subseteq K$, its back-edge $(u, v)$ from (2) satisfies $v \in V(C) \cap F_{\mathrm{tgt}} \subseteq K \cap F_{\mathrm{tgt}} = F_K$. $\square$

**Theorem 6.2 (Soundness, FVS Preservation, Monotonicity & Completeness of Major-GC DFS-FVS).**
*Replacing Base SSCC Phase 2b with Major-GC DFS-FVS compression (`--sscc-compress-fvs`):*
1. *Strictly preserves $\mathrm{WF}(\sigma')$ — in particular **(I4)** (`inWitness` bijection, $W' \subseteq V_{\mathrm{cyc}}$) and **(I5)** ($\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma'), W(\sigma'))$) — with **zero overwrite guards**;*
2. *Satisfies monotonic witness-set non-increase $|W(\sigma')| \le |W_{\mathrm{base}}(\sigma')|$ on every Major GC round;*
3. *Preserves **Theorem 2 (Soundness)**, **Theorem 3A (Major GC Completeness)**, **Theorem 3B (Automatic Liveness)**, and **Theorem 5 (Termination)** verbatim!*

*Proof.*
1. During Major GC, $W_0 = W(\sigma)$ is a DFVS of $G_{\mathrm{heap}}(\sigma)$, so every cycle $C$ in $G_{\mathrm{heap}}(\sigma)$ intersects $W_0$ and (by Lemma 2.0) satisfies $V(C) \subseteq \mathrm{Reach}_{G_{\mathrm{cyc}}}(W_0) = M$. Because $D$ is closed under outgoing $G_{\mathrm{cyc}}$-edges (Lemma 2.5(2)), every cycle $C$ in $G_{\mathrm{heap}}(\sigma)$ lies either wholly in $D$ or wholly in $\Gamma = M \setminus D$. Every cycle wholly in $D$ lies inside a single non-trivial SCC $K$ of $G_{\mathrm{cyc}}(\sigma)[D]$.
   - If $W'_K = W_K$, then $V(C) \cap W'_K = V(C) \cap W_0 \neq \emptyset$ (since $W_0$ was a DFVS of $G_{\mathrm{heap}}(\sigma)$).
   - If $W'_K = F_K$, then $V(C) \cap W'_K = V(C) \cap F_K \neq \emptyset$ by Lemma 6.1(3).
   Hence $W'_{\mathrm{surv}} := \bigcup_{K\text{ non-trivial}} W'_K \subseteq D$ hits every cycle in $G_{\mathrm{heap}}(\sigma)[D]$; after Phase 3 frees $\Gamma$ and runs `CascadeRelease`, Lemma 2.2 and Lemma 1.1 yield $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma'), W(\sigma'))$. Because Phase 0 cleared `inWitness` on all of $W_0$ and Step 3 sets `inWitness = true` on exactly $W'_{\mathrm{surv}} \subseteq D \subseteq V_{\mathrm{cyc}}$, (I4) holds identically.
2. Immediate from $|W'_K| = \min(|F_K|, |W_K|) \le |W_K|$ summed over disjoint non-trivial SCCs $K$.
3. Notice that $W'_{\mathrm{surv}} \subseteq D$ STILL satisfies the exact inclusion **$W(\sigma^*) \subseteq D$** on the final $\Gamma = \emptyset$ round (and $W(\sigma^*) = \emptyset$ on the $D = \emptyset$ branch)! Therefore the proofs of Theorems 2, 3A, 3B, and 5 carry over without changing a single line! $\square$

### 6.2 Non-Normative Failure Analysis: Why Experimental Single-Rep `--sscc-compress-scc` Fails

The experimental flag `--sscc-compress-scc` (default `off`) attempted to retain only **one** representative $r \in K$ per non-trivial SCC $K$ (breaking the DFVS invariant!) and compensate via `IN_COMPRESSED_SCC` header flags + an overwrite guard (on mutating $u.f \leftarrow y$ where $u$ is compressed, re-insert surviving `old_val` into $S^{\mathrm{new}}$). Two deterministic minimal counterexamples prove why this scheme fails completeness (`runtime_sscc.rs:480-509`):

**Counterexample 1 — Minimal 2-Node Self-Loop (`A -> B`, `B -> A`, `B -> B`):**
1. *Setup*: External roots hold $\{A, B\}$. Strong edges: $(A, f, B)$, $(B, f, A)$, $(B, g, B)$. Both $A, B \in S^{\mathrm{new}}$.
2. *Major GC #1 (`--sscc-compress-scc`)*: Single non-trivial SCC $K = \{A, B\}$. Tarjan/HashSet elects **$A$** as sole representative ($S^{\mathrm{old}} = \{A\}$), drops $B$ from $W$, and marks `IN_COMPRESSED_SCC = 1` on $\{A, B\}$. *(Note: $G[V \setminus \{A\}]$ contains self-loop $B \to B$, violating DFVS!)*
3. *Edge Deletion*: Mutator executes `B.f = none` (deleting $B \to A$). The overwrite guard reads `old_val = A`; $A$ survives (`rc(A) >= 1`), so it invokes `record_witness(A)`. Because **$A$ is already in $S^{\mathrm{old}}$ (`IN_WITNESS == 1`)**, `record_witness(A)` is a **no-op**! State now has edges $\{A \to B, B \to B\}$ and $W = S^{\mathrm{old}} = \{A\}$.
4. *Major GC #2 (`--sscc-compress-scc`)*: Drains $W_0 = \{A\}$. BFS visits $M = \{A, B\}$, rescues $D = \{A, B\}$. Tarjan SCC splits $G[D]$ into two SCCs:
   - $K_1 = \{A\}$ (**trivial**): $A$ is discarded (`acyclic_discard`) and `clear_compressed(A)` clears `IN_COMPRESSED_SCC` on $A$!
   - $K_2 = \{B\}$ (**non-trivial**, `has_self_loop[B] == true`): In `classify_live_sccs` (`runtime_sscc.rs:480-509`), `is_major == true` makes `existing_old` empty, AND $B \notin W_0$ makes `drained_in_scc` empty! Neither election branch runs, so **$K_2 = \{B\}$ receives zero witnesses!**
   - Post-Major-GC #2 state: $S^{\mathrm{new}} = S^{\mathrm{old}} = \emptyset$, $A$ is uncompressed, $B \to B$ is still live with zero witnesses.
5. *Detach Roots*: Drop external roots to $A$ and $B$. $A$ drops `rc: 1 -> 0` (its `IN_COMPRESSED_SCC` bit was cleared in step 4, so the cold-free guard does NOT fire on $A$!), freeing $A$ and decrementing $B.\mathrm{rc}: 2 \to 1$. Now $B \to B$ is an unreachable live cycle with $W = \emptyset$ — **$B$ leaks permanently!**

**Counterexample 2 — 4-Node Asymmetric SCC Split (`A -> B -> C <-> D`, `D -> A`):**
1. *Setup*: Roots hold $\{A, B, C, D\}$. Strong edges form one 4-node SCC $K = \{A, B, C, D\}$ with inner sub-cycle $C \leftrightarrow D$ (zero self-loops).
2. *Major GC #1 (`--sscc-compress-scc`)*: Elects $A$ (or $B$) as sole representative in $S^{\mathrm{old}}$; drops $\{C, D\}$; marks all 4 compressed.
3. *Edge Deletion*: Delete back-bridge `D -> A`. Overwrite guard checks `old_val = A` (already in $S^{\mathrm{old}}$, no-op!).
4. *Major GC #2 (`--sscc-compress-scc`)*: Drains $\{A\}$; visits & rescues $\{A, B, C, D\}$; Tarjan splits into trivial $\{A\}, \{B\}$ (discarded + `clear_compressed`) and non-trivial $\{C, D\}$ with `drained_in_scc == ∅` (unwitnessed!).
5. *Detach Roots*: $A, B$ free by ARC; $C \leftrightarrow D$ becomes an unreachable live cycle with $W = \emptyset$ and **leaks permanently!**

**Contrast with Base SSCC and DFS-FVS**: Under Base SSCC (and Major-GC DFS-FVS), Major GC #1 MUST retain $B$ in Counterexample 1 and at least one of $\{C, D\}$ in Counterexample 2 (by Theorem 4 / Lemma 6.1), preserving $\mathrm{IsDFVS}(G, W)$ unconditionally with $0$ leaks across all deletion orders. Even if a fallback line in `classify_live_sccs` re-elects a representative for unwitnessed cyclic SCCs in experimental `--sscc-compress-scc` (as tested in Milestone 4.0c), `--sscc-compress-scc` remains **experimental, default `off`, and outside the verified Base SSCC proof boundary**.

---

## 7. Phase 5 Lean 4 9-Module Mechanization Map

This specification maps **1-to-1** to the nine Lean 4 modules in `formal/sscc/` (DAG import order; zero `sorry` acceptance criterion; no artificial LOC target):

```mermaid
flowchart TD
    H["1. Heap.lean"] --> RC["2. ReferenceCounting.lean"]
    H --> CC["3. CycleCoverage.lean"]
    RC --> BE["4. BarrierElimination.lean"]
    CC --> BE
    RC --> COL["5. Collector.lean"]
    CC --> COL
    COL --> SND["6. Soundness.lean"]
    SND --> CMP["7. Completeness.lean"]
    COL --> TRM["8. Termination.lean"]
    SND --> TRM
    CMP --> CPR["9. Compression.lean"]
    CC --> CPR
```

| # | Lean 4 Module (`formal/sscc/`) | Imports | Core Definitions & Machine-Checked Theorems | `SPEC.md` Section | Rust Code Correspondence |
|---|---|---|---|---|---|
| 1 | `Heap.lean` | (Std/Mathlib) | `TypeGraph`, `MayCycle`, `SafeState` $\sigma$, `G_heap`, `G_cyc`, `Reach`, `U`, `WF` (I1–I6), `init_wf`. | §1 | `runtime.rs`, `type_scc.rs` |
| 2 | `ReferenceCounting.lean` | `Heap` | `CascadeRelease` worklist (Lemma 1.1(1)–(3), without I5 precondition), micro-step decomposition $\mu_1..\mu_5$, `MutatorStep` splitting `StoreCopy` & `StoreMove`, **Theorem 1** (ARC accounting & I1–I4/I6 preservation across all aliasing cases). | §2 | `runtime.rs:2247-2337, 2962-3013, 3616-3690, 7303-7823`, `low_llvm.rs:2967-3005` |
| 3 | `CycleCoverage.lean` | `Heap` | `IsCycle`, `IsDAG`, `IsDFVS`, $\tau_{\mathrm{DFVS}}$, **Lemma 2.0**, **Theorem 2.1a/b** (Last-Written-Edge & Single-Step FVS Edge-Addition), **Lemma 2.2** (Deletion Monotonicity + parametric DFVS preservation Lemma 1.1(4)), **Theorem 4** (Deletion-Robust Witness Coverage) + Corollaries 4.1–4.2 (DFVS lower bound & exact mixed mutable/immutable $G_C$ boundary). | §3 | `type_scc.rs`, `runtime_sscc.rs` |
| 4 | `BarrierElimination.lean` | `ReferenceCounting`, `CycleCoverage` | $\gamma_{\mathcal{O}} \times \gamma_{\mathcal{R}}$, `AcyclicWitnessReason`, `MayNotAliasReason`, **Lemma 2.4** (all 4 `MayNotAlias` rules incl. Pigeonhole), **Theorem 2.3** (all 4 barrier-elimination rules preserve FVS), formal counterexamples for Guardrails A & B. | §4 | `acyclic_witness.rs`, `low.rs` (`LowVerifier` R1–R10) |
| 5 | `Collector.lean` | `ReferenceCounting`, `CycleCoverage` | `CollectRound`, `MarkGray`, `RescueBlack`, `BaseSccClassify`, `CollectWhite`, `MinorGC`, `MajorGC`, **Lemma 2.5** (out-closure of $M, D$, exact `trial_rc` identity, Phase 2b pruning FVS preservation). | §5.1–§5.2 | `runtime.rs:6661-6926`, `runtime_sscc.rs:351-516` |
| 6 | `Soundness.lean` | `Collector` | **Theorem 2** ($\mathrm{Reach}(\sigma) \cap \Gamma = \emptyset$, surviving reachable subgraph preservation, zero dangling pointers/witnesses across `MinorGC` and `MajorGC`, full $\mathrm{WF}(\sigma')$ preservation). | §5.3 | `runtime.rs:6760-6914` |
| 7 | `Completeness.lean` | `Soundness` | **Lemma 3.1** (Source-SCC Lemma for $U(\sigma)$), **Lemma 3.2** (Single-Round Major Progress), **Theorem 3A** (Major GC Completeness proving BOTH $W(\sigma^*) = \emptyset$ / $D = \emptyset$ direct-termination branch AND non-empty final round $W(\sigma^*) \subseteq D$), **Theorem 3B** (Automatic Scheduling Liveness + 4 boundary counterexamples). | §5.5–§5.6 | `runtime.rs:6704-6914`, `runtime_sscc.rs:57-96, 263-282` |
| 8 | `Termination.lean` | `Collector`, `Soundness` | **Theorem 5** (`CascadeRelease` lexicographic measure $(|V|, |Q|)$, single-round finite BFS/Tarjan termination, `MajorGC` strict termination in $\le |V(\sigma)| + 1$ / $1 + h$ rounds). | §5.4 | `runtime.rs:6704-6914`, `runtime_sscc.rs:403-513` |
| 9 | `Compression.lean` | `Completeness`, `CycleCoverage` | 3-color DFS specification (`on_call_stack`), **Lemma 6.1** (finish-time / back-edge DFVS lemma), **Theorem 6.2** (Major-GC `--sscc-compress-fvs` FVS preservation, monotonicity, soundness & completeness with zero overwrite guards), formal counterexample traces for `--sscc-compress-scc` (2-node self-loop & 4-node asymmetric split). | §6 | `runtime_sscc.rs:460-509` (and 4.0e `--sscc-compress-fvs`) |
