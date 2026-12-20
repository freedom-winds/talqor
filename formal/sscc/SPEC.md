# Base SSCC Formal Operational Semantics and Proof Specification (`SPEC.md`)

- **Status**: Normative Specification v1.2 (Phase 6A Audit Calibration — E1/E4/E6 Refinement for Lean 4 Mechanization & Runtime Conformance)
- **Date**: 2026-12-20 (v1.0 frozen 2026-12-19, Milestone 4.0b; v1.1 refined 2026-12-20, Phase 5A; v1.2 calibrated 2026-12-20, Phase 6A)
- **Baseline**: Talqor `v1.8.0` (Phase 5C closure `9b69649` + Phase 6A audit dispositions E1/E4/E6)
- **Scope**: Single-threaded deterministic execution model; **Base SSCC** (`--cycle-collector=sscc`, default) and optional Major-GC **DFS-FVS** compression (`--sscc-compress-fvs`), plus explicit non-normative exclusion and failure analysis of experimental single-representative compression (`--sscc-compress-scc`, default `off`).
- **Companion Documents**:
  - `docs/adr/0014-unified-ownership-and-sscc.md` (architecture, MidMIR/LowMIR contract, Guardrails A/B/C)
  - `docs/adr/0015-single-inheritance-and-vtable-dispatch.md` (single inheritance, static vtable dispatch, §5 subtype-aware `G_T` & `DiffScc`)
  - `docs/research/2026-12-19-sscc-review/independent_review_and_disposition.md` (first external review findings & v1.0 resolutions)
  - `docs/research/2026-12-20-phase4-review/independent_review_and_disposition.md` & `talqor_phase4_check.py` (second external review R1–R13 & `1,206,040`-case finite graph check)
  - `docs/v18/AI_BETTER_PLAN.md` (Phase 5A–5C roadmap & 9-module Lean 4 verification plan)

---

## Verification Scope & Three-Tier Assurance Boundary

To maintain strict scientific honesty for both formal mechanization (Lean 4, zero `sorry`, zero custom axioms) and publication, **this specification never claims end-to-end machine verification of compiled native binaries or unsafe Rust runtime code**. Every correctness claim is strictly assigned to one of three explicit assurance tiers:

| Tier | Boundary | What Is Established | Explicit Non-Claims / Remaining TCB |
|---|---|---|---|
| **Tier 1 (Machine-Verified Abstract Model)** | Formal model in `formal/sscc/SSCC/*.lean` (9 modules; standard Lean 4 kernel axioms only) | ARC accounting conservation (`StoreCopy` & `StoreMove`, with explicit external-root receiver anchoring), FVS preservation across all mutator/collector transitions, subtype-closed **(I6)** and $v_\top$ simulation, soundness of all 4 static barrier-elimination rules (`LeafVal`, subtype-quantified `DiffScc`, `FreshDisjoint`, `UniqueOwnedDisjoint`) and all 4 `MayNotAlias` rules (incl. subtype-aware `NullOrDisjointTypes`), parametric Collector Soundness (Theorem 2), **Unified Parametric Major GC Completeness** (Theorem 3A over any admissible `UpdateSurvivors`, instantiated for Base SSCC & Major-GC DFS-FVS), **Dirty-Seed Major GC Refinement Theorem** (Theorem 3C), strict Termination (Theorem 5), pure automatic Scheduling Liveness boundary (Theorem 3B + quiescence fallback remark), **Deletion-Robust Witness Coverage Theorem** (Theorem 4) + Corollary 4.1 + Corollary 4.2 (**immutable-DAG sandwich simplification**, **2-vertex impossibility**, and **minimal 3-vertex counterexamples** [self-loop & loop-free $K_3$], plus 4-/5-vertex structural remarks), and Major-GC 3-color DFS-FVS preservation (Theorem 6.2) + `--sscc-compress-scc` split counterexamples. | Proves the abstract transition system only — **does NOT verify** Rust source, Cranelift/LLVM codegen, or x86-64/ARM64 machine code. |
| **Tier 2 (IR Witness Checking & Compiler Interface TCB)** | `LowVerifier` R1–R10 (`crates/talqor/src/mir/low.rs`) checking LowMIR produced by `type_scc.rs`, `call_summary.rs`, `mid_arc_opt.rs`, `ownership_ssa.rs`, `acyclic_witness.rs`, `low_prepare.rs` | Independently re-checks `MirTypeLayout` + single-inheritance prefix/vtable invariants, recomputed closed-world Tarjan SCCs + subtype-quantified `DiffScc`, `AcyclicStoreWitness` R1–R7, ownership linearity & call-site exclusivity (R8), no unguarded raw strong heap stores (R9), BCE bounds proofs (R10), and signature/callee freshness consistency (full Producer–Checker–TCB breakdown in §4.4). | Trusts closed-world `MirTypeLayout` faithfulness to concrete heap layouts, non-`Capture` transitive `ArgumentAccess` summaries where not re-checked interprocedurally, whitelisted runtime allocator/borrowed-getter signatures, and faithful lowering from verified LowMIR into backend IR. |
| **Tier 3 (Unverified Codegen & Native Runtime — Empirical & Oracle Assurance)** | Unverified Cranelift/LLVM 18 codegen (`low_clif.rs`, `low_llvm.rs`) and unsafe Rust runtime (`runtime.rs`, `runtime_sscc.rs`) assured via tests, finite exhaustions, Shadow Oracle, and runtime cross-check assertions | Rust unit/integration suites + adversarial `LowVerifier` negative rejection tests + forced critical-threshold Axiom A1 tests (Base SSCC & DFS-FVS); exhaustive finite checks of $65{,}536$ 4-node graphs ($5{,}274{,}065$ abstract states, $0$ violations) and $1{,}206{,}040$ mixed mutable/immutable graph cases (`talqor_phase4_check.py`, $0$ disagreements); independent Python Shadow Graph Oracle (`bench/scale/shadow_oracle.py`, **`92` unique deduplicated checks** = `80` fuzz [`10` 1-to-1 `(seed, profile)` pairs × `2` backends × `4` configs] + `12` unique / `16` raw regressions: $V_{\mathrm{runtime}} = \mathrm{Reachable}(G, R)$ after Major GC, $\mathrm{Reachable}(G, R) \subseteq V_{\mathrm{runtime}}$ at every step, $\mathrm{IsDAG}(G[V \setminus W])$); and runtime Major-GC dirty-seed cross-check **`TALQOR_SSCC_VERIFY_FULL_RESCAN`** asserting `reclaimed_extra == 0`. | Empirical assurance (testing & oracle checking), not deductive proof of generated machine code. Experimental `--sscc-compress-scc` (default `off`) is explicitly excluded from Base SSCC A1/DFVS guarantees (§2.1, §6.2). |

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

### 1.2 Closed-World Strong-Reference Type Graph $G_T$, Single Inheritance, and $v_\top$ Simulation

Matching `crates/talqor/src/mir/opt/type_scc.rs`, ADR 0014 §1.3, and ADR 0015 §5.1, we stratify leaf types **non-circularly** into base primitive leaves $\mathcal{T}_{\mathrm{prim\_leaf}}$ (defined before $G_T$) and derived acyclic leaves $\mathcal{T}_{\mathrm{leaf}}$ (computed after Tarjan SCC on $G_T$). Fix a linked program's nominal single-inheritance subtype relation $\le:$ on closed reference `class` declarations (`super_class` forms a finite forest — acyclic, reflexive, transitive, antisymmetric; value `struct`s have no superclasses or subclasses, and `list[T]` is strictly **invariant**):

1. **Base / Primitive Leaf Types $\mathcal{T}_{\mathrm{prim\_leaf}}$ (non-circular, independent of $G_T$; `type_scc.rs:509-555`)**:
   Inductively define $\mathcal{T}_{\mathrm{prim\_leaf}}$ together with a finite list-nesting depth $d : \mathcal{T}_{\mathrm{prim\_leaf}} \to \mathbb{N}$:
   - *Base ($d = 0$)*: Scalars (`Int64`, `Float64`, `Bool`, `None`, `Void`), primitive leaf ARC types (`String`, `Vector`, `Tensor`, `Exception`), and scalar nullables — all have $\mathrm{StrongSlots}(t) = \emptyset$;
   - *Inductive step ($d(\mathrm{list}[T]) := 1 + d(T)$)*: Whenever $T \in \mathcal{T}_{\mathrm{prim\_leaf}}$, $\mathrm{list}[T] \in \mathcal{T}_{\mathrm{prim\_leaf}}$ (unwrapping `Nullable` on $T$; every strong slot of $\mathrm{list}[T]$ targets $T \in \mathcal{T}_{\mathrm{prim\_leaf}}$ of strictly smaller depth $d(T) < d(\mathrm{list}[T])$).
   *(Every nominal `class`, boxed `struct`, and `enum` in `type_layouts` — including pure-scalar classes — lies **outside** $\mathcal{T}_{\mathrm{prim\_leaf}}$ so it receives a vertex in $V_T$ before Tarjan SCC runs.)*
2. **Type vertices $V_T$ (constructed strictly over $\mathrm{TypeId} \setminus \mathcal{T}_{\mathrm{prim\_leaf}}$)**:
   - $v_C$ for each nominal `class` $C$ (and heap-boxed `struct` $S$) in `type_layouts`;
   - $v_E$ for each nominal `enum` $E$ in `type_layouts`;
   - $v_{\mathrm{list}[T]}$ for each statically parameterized `list[T]` with $T \notin \mathcal{T}_{\mathrm{prim\_leaf}}$ occurring in the program (unwrapping `Nullable` on $T$; in `type_scc.rs:357-372`, local-only closed `list[T]`s absent from `type_layouts` receive fresh synthetic trivial SCCs, isomorphic to having no non-$v_\top$ incoming edges in $V_T$);
   - A distinguished **universal cycle-capable vertex** $v_\top \in V_T$ abstracting all open/dynamic/erased types: `Any`, `Object`, `list[any]`, `Dict`, `Tuple`, `Closure`, `Func { .. }`, `Iterator`, `Task`, `PyObject`, classes/enums with `META_HAS_DYNAMIC_TAGS`, and unknown/external nominal types absent from `type_layouts`.
3. **Strong type edges $E_T$ (non-circular, built over $V_T$)**:
   - **Class/struct fields**: For each non-weak strong slot (`SLOT_TAG_WEAK` excluded) of $C$ (recursively flattening `InlineStruct` fields) with static target type $U \notin \mathcal{T}_{\mathrm{prim\_leaf}}$: add $(v_C, \alpha(U)) \in E_T$ (mapping `DynamicAny` or open types to $v_\top$). Because `Sub`'s `MirTypeLayout.fields` inherits `Base`'s exact prefix slots `0..K`, $v_{\mathrm{Sub}}$ directly emits every inherited strong field edge declared on `Base` as well as `Sub`'s own fields.
   - **Payload `enum` variants**: For each payload type $P_i$ of enum $E$ with $P_i \notin \mathcal{T}_{\mathrm{prim\_leaf}}$: add $(v_E, \alpha(P_i)) \in E_T$.
   - **Typed lists**: For each parameterized `list[T]` with $T \notin \mathcal{T}_{\mathrm{prim\_leaf}}$: add $(v_{\mathrm{list}[T]}, \alpha(T)) \in E_T$.
   - **One-way single-inheritance subtype edges (`type_scc.rs:168-189`, ADR 0015 §5.1)**: For every nominal inheritance declaration `class Sub : Base` (immediate `Sub <: Base`), add the **one-way directed edge** $(v_{\mathrm{Base}}, v_{\mathrm{Sub}}) \in E_T$. If `Base` is absent from `type_layouts`, is a malformed `struct`, or carries `META_HAS_DYNAMIC_TAGS`, fail closed by additionally adding $(v_{\mathrm{Sub}}, v_\top) \in E_T$.
   - **Universal fan-out**: Add $(v_\top, v_\top) \in E_T$ and $(v_\top, u) \in E_T$ for every $u \in V_T$.
4. **Runtime-Type Abstraction $\alpha_{\mathrm{dyn}}$ and Type-Graph Simulation Relation $\preceq_T$**:
   Let $\alpha_{\mathrm{dyn}} : \mathrm{TypeId} \to V_T \cup \{\bot_{\mathrm{prim}}\}$ map every $t \in \mathcal{T}_{\mathrm{prim\_leaf}}$ to $\bot_{\mathrm{prim}}$ and every $t \notin \mathcal{T}_{\mathrm{prim\_leaf}}$ to its concrete vertex in $V_T$ (open/dynamic heap containers and `META_HAS_DYNAMIC_TAGS`/external classes map to $v_\top$). Define the **simulation relation** $\preceq_T \subseteq V_T \times V_T$ (read "$a$ dynamically inhabits / is simulated by static type vertex $b$") by:
   $$a \preceq_T b \quad :\iff \quad (b = v_\top) \;\lor\; (a = b) \;\lor\; \bigl(a = v_S \land b = v_B \land S \le: B\bigr).$$
   By construction of $E_T$, $\preceq_T$ satisfies two fundamental **simulation lemmas**:
   - **(Sim-1 — Subtype & Universal Path Simulation)**: For all $a, b \in V_T$, $a \preceq_T b \implies b \to^*_{G_T} a$.
     *(Proof: if $b = v_\top$, universal fan-out gives $(v_\top, a) \in E_T$; if $a = b$, $b \to^0_{G_T} a$; if $S \le: B$, chaining the one-way subtype edges along the inheritance path $B = C_0 \ge: C_1 \ge: \dots \ge: C_k = S$ gives $v_B \to^*_{G_T} v_S$.)*
   - **(Sim-2 — Universal Collapsing & Closed-SCC Isolation)**: Every vertex $x \in V_T$ with $x \to^*_{G_T} v_\top$ (including any `Base` with a dynamic-tagged subclass `Sub` via $v_{\mathrm{Base}} \to v_{\mathrm{Sub}} \to^* v_\top$) satisfies $v_\top \to_{G_T} x$ by universal fan-out, forcing $\mathrm{scc}_T(x) = \mathrm{scc}_T(v_\top) = 0 = \mathrm{SCC\_ID\_UNIVERSAL}$ (`isCyclic_T(0) = true`). Conversely, closed vertices with no path to $v_\top$ remain isolated from `SCC_ID_UNIVERSAL` despite the incoming edge $(v_\top, x) \in E_T$.
5. **Tarjan SCC Abstraction, Derived Acyclic Leaf Set $\mathcal{T}_{\mathrm{leaf}}$, and $\mathrm{MayCycle}$**:
   Run Tarjan's SCC algorithm on $G_T = (V_T, E_T)$, producing $\mathrm{scc}_T : (\mathrm{TypeId} \setminus \mathcal{T}_{\mathrm{prim\_leaf}}) \to \mathrm{SccId}$ and $\mathrm{isCyclic}_T : \mathrm{SccId} \to \mathbb{B}$ with $\mathrm{scc}_T(v_\top) = 0 = \mathrm{SCC\_ID\_UNIVERSAL}$ and $\mathrm{isCyclic}_T(0) = \mathrm{true}$.
   - Define the **derived leaf SCC predicate** $\mathrm{isLeafScc}_T(k)$ (`scc_leaf` in `type_scc.rs:234-245`): $\mathrm{isLeafScc}_T(k) = \mathrm{true}$ iff SCC $k$ is trivial ($\neg\mathrm{isCyclic}_T(k)$), $k \neq 0$, and every outgoing edge from $k$ in $G_T$ targets an SCC $k'$ with $\mathrm{isLeafScc}_T(k') = \mathrm{true}$ (equivalently, $k$ has zero directed paths in $G_T$ to any non-trivial SCC or to $v_\top$).
   - Define the **derived acyclic leaf type set** $\mathcal{T}_{\mathrm{leaf}}$ (`TypeSccGraph::is_leaf_ty`, `type_scc.rs:385-418`):
     $$\mathcal{T}_{\mathrm{leaf}} := \mathcal{T}_{\mathrm{prim\_leaf}} \;\cup\; \bigl\{t \notin \mathcal{T}_{\mathrm{prim\_leaf}} \;\big|\; \mathrm{isLeafScc}_T(\mathrm{scc}_T(t)) = \mathrm{true}\bigr\}.$$
     *(Via one-way subtype edges, a fieldless `Base` class with a non-leaf subclass `Sub : Base` reaches `Sub`'s non-leaf SCC and is **not** in $\mathcal{T}_{\mathrm{leaf}}$, whereas a pure-scalar subclass `PlainSub : Base` with no outgoing strong edges has $\mathrm{isLeafScc}_T = \mathrm{true}$ and belongs to $\mathcal{T}_{\mathrm{leaf}}$ even when a sibling `CycSub : Base` is cyclic.)*
   - Define the **cycle-capable predicate** on types:
     $$\mathrm{MayCycle}(t) \iff t \notin \mathcal{T}_{\mathrm{prim\_leaf}} \;\land\; \mathrm{isCyclic}_T(\mathrm{scc}_T(t)) \iff t \notin \mathcal{T}_{\mathrm{leaf}} \;\land\; \mathrm{isCyclic}_T(\mathrm{scc}_T(t)).$$
   *(Remark on trivial-SCC non-leaf wrappers: A wrapper class such as `class Tree { root: Node? }` or `class Planner` in `DeltaBlue`, where `Node`/`Variable` does not reach `Tree`/`Planner`, is NOT in $\mathcal{T}_{\mathrm{leaf}}$ because it reaches a cyclic SCC, yet its own SCC in $G_T$ is trivial (`isCyclic_T = false`), so `sharpen_meta_may_cycle` clears `META_MAY_CYCLE` and `MayCycle(Tree) = false`. Section 5 proves that both full-drain and Dirty-Seed CSR Major GC achieve full completeness across such non-`MayCycle` acyclic bridges via Phase 3 `external_releases` cascades.)*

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
- **(I6) Closed-World Type-Graph, Subtype-Closure & Universal-Simulation Soundness (Non-Circular over $\mathcal{T}_{\mathrm{prim\_leaf}}$)**: For every strong edge $(u, s, v) \in E_{\mathrm{heap}}(\sigma)$:
  1. *(Primitive-Leaf Closure)* If $H(u).\mathrm{ty} \in \mathcal{T}_{\mathrm{prim\_leaf}}$, then $H(v).\mathrm{ty} \in \mathcal{T}_{\mathrm{prim\_leaf}}$ with strictly smaller nesting depth $d(H(v).\mathrm{ty}) < d(H(u).\mathrm{ty})$ (vacuously satisfied when $d(H(u).\mathrm{ty}) = 0$, since base primitive leaves have $\mathrm{StrongSlots} = \emptyset$).
  2. *(Type-Graph & Subtype Simulation)* Whenever $H(v).\mathrm{ty} \notin \mathcal{T}_{\mathrm{prim\_leaf}}$:
     - $H(u).\mathrm{ty} \notin \mathcal{T}_{\mathrm{prim\_leaf}}$ (contrapositive of (1), so both $\alpha_{\mathrm{dyn}}(H(u).\mathrm{ty}) \in V_T$ and $\alpha_{\mathrm{dyn}}(H(v).\mathrm{ty}) \in V_T$);
     - Letting $b_s \in V_T$ denote the declared static slot-target vertex of slot $s$ on $H(u).\mathrm{ty}$ (with $b_s = v_\top$ for `DynamicAny` / open container slots),
       $$\bigl(\alpha_{\mathrm{dyn}}(H(u).\mathrm{ty}),\; b_s\bigr) \in E_T \qquad \land \qquad \alpha_{\mathrm{dyn}}(H(v).\mathrm{ty}) \preceq_T b_s.$$
  *(By **(Sim-1)** in §1.2, $b_s \to^*_{G_T} \alpha_{\mathrm{dyn}}(H(v).\mathrm{ty})$, so every strong edge $(u, s, v)$ with $H(v).\mathrm{ty} \notin \mathcal{T}_{\mathrm{prim\_leaf}}$ — crucially including all nominal leaf classes/enums in $\mathcal{T}_{\mathrm{leaf}} \setminus \mathcal{T}_{\mathrm{prim\_leaf}}$ — induces a **non-empty directed path** $\alpha_{\mathrm{dyn}}(H(u).\mathrm{ty}) \to_{G_T} b_s \to^*_{G_T} \alpha_{\mathrm{dyn}}(H(v).\mathrm{ty})$, i.e., $\alpha_{\mathrm{dyn}}(H(u).\mathrm{ty}) \to^+_{G_T} \alpha_{\mathrm{dyn}}(H(v).\mathrm{ty})$ in $G_T$.)*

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

> **Runtime Conformance Contract — Explicit Macro-Step Deferred GC Gate (`GC_DEFER_DEPTH + PENDING_GC_KIND`, Phase 5A):**
> Full call-graph auditing of `crates/talqor/src/runtime.rs`, `runtime_sscc.rs`, `low_llvm.rs`, and `low_clif.rs` against Axiom A1 identified two classes of intra-macro-step GC re-entrancy hazards in Phase 3D/4:
> 1. **$\mu_4$-before-$\mu_5$ store window**: Inside `talqor_intrinsic_obj_store_ptr` (`runtime.rs`) and analogous container setters, $\mu_4$ (`CascadeRelease` / `run_under_release_depth_guard`) could exit `ARC_RELEASE_DEPTH == 0` and trigger `run_sscc_collect` **immediately before** codegen executed $\mu_5$ (`talqor_sscc_record_witness`), exposing a newly written cycle-closing edge $(u, s, y)$ without its witness $u \in S^{\mathrm{new}}$ (transiently violating **(I5)**).
> 2. **Nested allocation triggers**: Over 10 `inc_live_cycle_capable()` sites (`runtime.rs`) directly invoked `run_sscc_collect(true)` when `note_cycle_alloc_needs_major()` returned `true`, even when called inside a composite mutation, clone, container growth, or cascade release macro-step.
>
> **Normative Deferred Gate Protocol (Base SSCC & Major-GC DFS-FVS)**:
> Conforming implementations enforce Axiom A1 across the entire call graph via two thread-local gate variables:
> - `GC_DEFER_DEPTH : u32` (re-entrant nesting counter, `0` exclusively at safe points);
> - `PENDING_GC_KIND : PendingGcKind ::= None | Minor | Major`, totally ordered by `None < Minor < Major` (so a deferred `Major` trigger always dominates a deferred `Minor` trigger).
>
> The gate obeys three strict rules:
> 1. **Macro-step bracketing**: Every composite mutator operation — including the entire $\mu_1 \dots \mu_5$ store-plus-barrier span, container mutations (`List`, `TypedList`, `Dict`, `Tuple`, `Closure`, `Iterator`, `Task`), allocation-within-mutation helpers, and cascade releases (`ARC_RELEASE_DEPTH > 0`) — executes inside a `GC_DEFER_DEPTH > 0` scope.
> 2. **Strict deferral while nested**: Whenever `GC_DEFER_DEPTH > 0 || ARC_RELEASE_DEPTH > 0 || IN_GC`, automatic `MinorGC` / `MajorGC` threshold checks **MUST NOT** enter `run_sscc_collect`; instead they record `PENDING_GC_KIND := max(PENDING_GC_KIND, kind)` and return immediately.
> 3. **Outermost safe-point flush**: Only when the **outermost** macro-step exits (`GC_DEFER_DEPTH` transitions `1 -> 0` with `ARC_RELEASE_DEPTH == 0 && !IN_GC`) — strictly **after** $\mu_5$ has completed and full $\mathrm{WF}(\sigma')$ (I1–I6) has been restored — does the runtime atomically take `PENDING_GC_KIND` (resetting it to `None`) and flush `MinorGC` or `MajorGC`.
>
> **Non-Normative Disclaimer — Experimental `--sscc-compress-scc` (Default `off`)**:
> Experimental single-representative SCC compression (`--sscc-compress-scc`) intentionally breaks the DFVS invariant **(I5)** and relies on overwrite and cold-free witness re-insertion guards executing inside $\mu_4$ (`destroy_released_*` / `drain_released_worklist`). Consequently, **`--sscc-compress-scc` falls strictly outside the Base SSCC Axiom A1, DFVS, and Theorems 2–3A–3C–4 verification boundary**; it is retained solely as a default-`off` ablation/counterexample artifact (see §6.2).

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
   - *Preconditions*: $u \in V_{\mathrm{arc}}(\sigma)$, $s \in \mathrm{StrongSlots}(H(u).\mathrm{ty})$, $y \in \{\mathrm{null}\} \cup \{\mathrm{ptr}(v) \mid v \in V(\sigma)\}$, type-compatibility preserving **(I6)** ($\forall v,\, y = \mathrm{ptr}(v) \implies (H(u).\mathrm{ty} \in \mathcal{T}_{\mathrm{prim\_leaf}} \implies H(v).\mathrm{ty} \in \mathcal{T}_{\mathrm{prim\_leaf}} \land d(H(v).\mathrm{ty}) < d(H(u).\mathrm{ty})) \land (H(v).\mathrm{ty} \notin \mathcal{T}_{\mathrm{prim\_leaf}} \implies (\alpha_{\mathrm{dyn}}(H(u).\mathrm{ty}), b_s) \in E_T \land \alpha_{\mathrm{dyn}}(H(v).\mathrm{ty}) \preceq_T b_s)$), **External-Root Receiver Anchoring (E4)** ($u$ is anchored by an external root path $u \in \mathrm{Reach}_{G_3}(\mathrm{supp}(R))$ independent of the overwritten slot $(u, s, z_{\mathrm{old}})$ — or $y = \mathrm{ptr}(u)$ via the new self-edge $(u, s, u) \in E(G_3)$ — preventing $\mu_4$ `CascadeRelease(z_old)` from transitively deallocating $u$ before $\mu_5$; corresponding at runtime to caller root retention, R8c borrow anchoring, and `INLINE_MUT_PINNED_ROOTS`), and $\pi \in \{\mathrm{Barrier}\} \cup \{\mathrm{Elide}(\text{valid witness})\}$.
   - *Micro-step effect*:
     - $R' = R$;
     - $\mu_1$: If $y = \mathrm{ptr}(v)$ with $v \in V_{\mathrm{arc}}$, increment $H(v).\mathrm{rc} \mathrel{+}= 1$;
     - $\mu_2$: $z_{\mathrm{old}} := H(u).\mathrm{slots}(s)$;
     - $\mu_3$: $H(u).\mathrm{slots}(s) \leftarrow y$;
     - $\mu_4$: If $z_{\mathrm{old}} = \mathrm{ptr}(z)$ with $z \in V_{\mathrm{arc}}$, execute $\mathrm{CascadeRelease}(\{z\})$;
     - $\mu_5$: If $\pi = \mathrm{Barrier}$, $y = \mathrm{ptr}(v)$ with $v \in V_{\mathrm{cyc}}$ (or conservatively $y = \mathrm{ptr}(v)$), $u \in V_{\mathrm{cyc}}$, and $\neg H(u).\mathrm{inWitness}$: set $H(u).\mathrm{inWitness} \leftarrow \mathrm{true}$ and $S^{\mathrm{new}'} = S^{\mathrm{new}} \cup \{u\}$.
5. **`StoreMove(u, s, y, \pi)`** *(`retain_new == 0`)*:
   - *Preconditions*: Identical to `StoreCopy` except **$y = \mathrm{null}$ OR ($y = \mathrm{ptr}(v)$ with $R(v) \ge 1$ — strictly an owning root occurrence linearly consumed by the move, enforced by `LowVerifier` R8; never a `Borrowed` view!)**, and **External-Root Receiver Anchoring (E4)** reads with $R' := R \setminus \{v\}$ (when $y = \mathrm{ptr}(v)$) or $R' := R$ (when $y = \mathrm{null}$): if $y \neq \mathrm{ptr}(u)$, receiver $u$ is anchored by an external root path $u \in \mathrm{Reach}_{G_3}(\mathrm{supp}(R'))$ independent of the overwritten slot $(u, s, z_{\mathrm{old}})$ and of the consumed root occurrence $R(v)$ (preventing $\mu_4$ `CascadeRelease(z_old)` from transitively deallocating $u$ before $\mu_5$; runtime: caller root retention, R8c borrow anchoring, `INLINE_MUT_PINNED_ROOTS`); if $y = \mathrm{ptr}(u)$, the newly written self-edge $(u, s, u) \in E(G_3)$ keeps $u$ live across $\mu_4$ by Lemma 1.1(3).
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

**Theorem 1 (ARC Accounting & Structural Preservation).** *For every well-formed state $\sigma$ satisfying $\mathrm{WF}(\sigma)$ and every mutator transition $\sigma \xrightarrow{\ell} \sigma'$ in §2.3 (excluding witness-invariant I5, which is proved separately in §3–§4) — where, for `StoreCopy(u, s, y, π)` and `StoreMove(u, s, y, π)` with post-$\mu_3$ graph $G_3$ and root multiset $R'$, receiver $u$ satisfies the **external-root receiver anchoring precondition**: either $u \in \mathrm{Reach}_{G_3}(\mathrm{supp}(R'))$ via a root path independent of the overwritten slot $(u, s, z_{\mathrm{old}})$ (and, for `StoreMove`, independent of the consumed root occurrence $R(v)$), or $y = \mathrm{ptr}(u)$ so the new self-edge $(u, s, u) \in E(G_3)$ anchors $u$ (corresponding at runtime to caller root retention, R8c borrow anchoring, and `INLINE_MUT_PINNED_ROOTS`) — the resulting state $\sigma'$ satisfies invariants **(I1), (I2), (I3), (I4), and (I6)**, and for stores $u \in V(\sigma')$ survives $\mu_4$ so $\mu_5$ never writes a dangling witness.*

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

**Receiver survival across $\mu_4$ (for $\mu_5$)**: By the explicit external-root receiver anchoring precondition, in both Parts A and B either $u \in \mathrm{Reach}_{G_3}(\mathrm{supp}(R'))$ (independent of the overwritten slot $(u, s, z_{\mathrm{old}})$ and, in `StoreMove`, of the consumed root $R(v)$) or $y = \mathrm{ptr}(u)$ with self-edge $(u, s, u) \in E(G_3)$. By Lemma 1.1(3), `CascadeRelease(z_old)` cannot transitively deallocate $u$ in either case, so $u \in V(\sigma')$. Hence $\mu_5$ always operates on live $u \in V(\sigma')$, preserving (I4). Type-compatibility ensures (I6). *(Discharging **(I5)** after $\mu_4$–$\mu_5$: for a `Barrier` store with $u \in V_{\mathrm{cyc}}$, Theorem 2.1a(1) and Lemma 2.2 establish $\mathrm{IsDFVS}(G_3, W(\sigma) \cup \{u\})$; instantiating Lemma 1.1(4) with $W^* := W(\sigma) \cup \{u\}$ and noting $u \in V(\sigma')$ yields $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma'), (W(\sigma) \cap V(\sigma')) \cup \{u\}) = \mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma'), W(\sigma'))$! For an elided store, Theorem 2.3 instantiates Lemma 1.1(4) with $W^* := W(\sigma)$.)* $\square$

---

## 3. Cycle Coverage, Last-Written-Edge Lemma, and Deletion-Robust Witness Coverage (`CycleCoverage.lean`)

### 3.1 Type-Graph Soundness for Cycles

**Lemma 2.0 (Cycle Homogeneity in $G_T$ Under Subtype Closure and $v_\top$ Simulation).** *Let $\sigma$ satisfy **(I6)** and let $C = (v_0, \dots, v_{m-1})$ ($m \ge 1$) be any directed strong cycle in $G_{\mathrm{heap}}(\sigma)$. Then every vertex $v_i \in V(C)$ satisfies $H(v_i).\mathrm{ty} \notin \mathcal{T}_{\mathrm{prim\_leaf}}$, $H(v_i).\mathrm{ty} \notin \mathcal{T}_{\mathrm{leaf}}$, $\mathrm{MayCycle}(H(v_i).\mathrm{ty}) = \mathrm{true}$ (hence $V(C) \subseteq V_{\mathrm{cyc}}(\sigma)$), and all $\alpha_{\mathrm{dyn}}(H(v_i).\mathrm{ty})$ belong to a single non-trivial SCC of $G_T$.*

*Proof.* Every vertex $v_i$ on $C$ has an outgoing strong edge $(v_i, s_i, v_{(i+1)\bmod m}) \in E_{\mathrm{heap}}(\sigma)$.
1. *No primitive-leaf vertex lies on $C$*: Suppose for contradiction some $v_i \in V(C)$ had $H(v_i).\mathrm{ty} \in \mathcal{T}_{\mathrm{prim\_leaf}}$. Applying **(I6)**(1) inductively around the $m \ge 1$ edges of $C$ forces every vertex of $C$ into $\mathcal{T}_{\mathrm{prim\_leaf}}$ with strictly decreasing natural-number list-nesting depths $d(H(v_i).\mathrm{ty}) > d(H(v_{(i+1)\bmod m}).\mathrm{ty}) > \dots > d(H(v_i).\mathrm{ty})$, a contradiction! Hence $H(v_i).\mathrm{ty} \notin \mathcal{T}_{\mathrm{prim\_leaf}}$ for all $0 \le i < m$.
2. *Closed walk in $G_T$*: Because $H(v_{(i+1)\bmod m}).\mathrm{ty} \notin \mathcal{T}_{\mathrm{prim\_leaf}}$ for every edge $(v_i, s_i, v_{(i+1)\bmod m})$ of $C$ (including edges between nominal classes/enums), **(I6)**(2) and **(Sim-1)** (§1.2) apply unconditionally to every edge of $C$, yielding a **non-empty** directed path $\alpha_{\mathrm{dyn}}(H(v_i).\mathrm{ty}) \to_{G_T} b_{s_i} \to^*_{G_T} \alpha_{\mathrm{dyn}}(H(v_{(i+1)\bmod m}).\mathrm{ty})$ in $G_T$. Concatenating these $m \ge 1$ non-empty paths produces a closed directed walk of length $\ge m \ge 1$ visiting every $\alpha_{\mathrm{dyn}}(H(v_i).\mathrm{ty})$.
3. *Single non-trivial SCC & exclusion from $\mathcal{T}_{\mathrm{leaf}}$*: Thus all $\alpha_{\mathrm{dyn}}(H(v_i).\mathrm{ty})$ are mutually reachable via non-empty paths in $G_T$, sharing one non-trivial SCC $K_T$ with $\mathrm{isCyclic}_T(K_T) = \mathrm{true}$. Consequently $\mathrm{isLeafScc}_T(K_T) = \mathrm{false}$, so $H(v_i).\mathrm{ty} \notin \mathcal{T}_{\mathrm{leaf}}$ and $\mathrm{MayCycle}(H(v_i).\mathrm{ty}) = \mathrm{true}$ (hence $V(C) \subseteq V_{\mathrm{cyc}}(\sigma)$). $\square$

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

Why does Base SSCC maintain a **Directed Feedback Vertex Set** ($G[V \setminus W]$ is a DAG) rather than keeping only one witness per strongly connected component? We now prove that under the general mutable heap-graph adversary without overwrite guards, **the DFVS condition is a tight design characterization of deletion-robust witness sets**.

**Correspondence Between Language-Level Legal Deletions and Subgraphs of $G_{\mathrm{cyc}}$ / $G_{\mathrm{heap}}$.**
In Talqor's small-step operational semantics (§2.3), three legal transitions remove strong heap edges without inserting a new witness into $W$:
1. `ClearSlot(u, s)` (`u.s = none`), or overwriting `(u, s)` via a statically barrier-elided store (`LeafVal`, `DiffScc`, `FreshDisjoint`, `UniqueOwnedDisjoint`), which removes the overwritten edge $(u, s, z_{\mathrm{old}})$ from $E_{\mathrm{heap}}$ while inserting no witness;
2. `DropRoot(o)` followed by `CascadeRelease`, which deletes unreachable acyclic prefix vertices and all their outgoing strong edges without inserting witnesses;
3. `MinorGC` Phase 3 white reclamation followed by `CascadeRelease`, which deletes unreachable white cycles and their outgoing edges.

Given any heap graph $G_{\mathrm{heap}}(\sigma) = (V, E_{\mathrm{mut}} \cup E_{\mathrm{imm}})$ partitioned into mutable strong edges $E_{\mathrm{mut}}$ and statically immutable non-null strong edges $E_{\mathrm{imm}}$, **any arbitrary mutable deletion subset $E_{\mathrm{del}} \subseteq E_{\mathrm{mut}}$** is realizable in the language whenever mutable fields are nullable (e.g., `Node?`, `list[Node?]`, `Dict`, `Any`): a mutator holding temporary roots to the sources of $E_{\mathrm{del}}$ executes `ClearSlot` on each edge in $E_{\mathrm{del}}$ in any order and then drops all roots via `DropRoot`. *(For statically non-nullable mutable fields `next: Node`, overwriting to a fresh/distinct object still breaks the old edge while preserving the same deletion-robust adversary over $E_{\mathrm{mut}}$ as an upper bound.)* Moreover, by Lemma 2.0, **every directed cycle of $G_{\mathrm{heap}}(\sigma)$ lies wholly inside the cycle-capable induced subgraph $G_{\mathrm{cyc}}(\sigma)$**, and $W(\sigma) \subseteq V_{\mathrm{cyc}}(\sigma)$ by (I4); consequently, $G_{\mathrm{heap}}(\sigma)$ and $G_{\mathrm{cyc}}(\sigma)$ share the exact same set of directed cycles, the exact same deletion-robust witness sets $W \subseteq V_{\mathrm{cyc}}$, and the exact same DFVS number $\tau_{\mathrm{DFVS}}(G_{\mathrm{heap}}) = \tau_{\mathrm{DFVS}}(G_{\mathrm{cyc}})$.

**Adversary Model (General Mutable Heap-Graph Adversary Without Overwrite Guards).**
Consider any cycle collector whose store-side witness set $W \subseteq V$ is updated ONLY on cycle-capable strong pointer stores, and **never** inserts a new witness upon deleting a strong edge (`ClearSlot` / `null` overwrite / `Leaf` overwrite) or detaching an external root (`DropRoot`), and employs no overwrite guards on deletions.
Starting from a finite directed heap multigraph $G = (V, E)$ and witness set $W \subseteq V$, the adversary may choose:
1. Any edge-deletion subset $E_{\mathrm{del}} \subseteq E$, forming the surviving subgraph $G' = (V, E')$ with $E' := E \setminus E_{\mathrm{del}}$ (without adding any vertex to $W$);
2. Any root-detachment scenario leaving a directed cycle $C$ of $G'$ live ($\forall v \in V(C),\, \deg^-_{G'}(v) \ge 1$) and unreachable from external roots ($R \cap V(C) = \emptyset$, and no external root reaches $C$ in $G'$).

**Definition 3.1 (Deletion-Robust Witness Coverage).**
Given a finite directed multigraph $G = (V, E)$ and $W \subseteq V$, write:
- **Pure-graph deletion-robust coverage**: $\mathrm{DeletionRobustCoverage}(G, W)$ iff for **every** spanning subgraph $G' = (V, E')$ with $E' \subseteq E$ and **every** directed cycle $C$ in $G'$, there exists a witness $w \in W$ that reaches $C$ in $G'$:
  $$\mathrm{DeletionRobustCoverage}(G, W) \;:=\; \forall E' \subseteq E,\; \forall C \text{ cycle in } (V, E'),\; \exists w \in W,\; \exists v \in V(C),\; w \to^*_{(V, E')} v.$$
- **Cycle-surviving deletion-robust coverage** (modeling ARC `CascadeRelease` + Tarjan trivial-SCC pruning as checked in `talqor_phase4_check.py`): letting $\mathrm{Cyclic}(G') := \{u \in V \mid u \to^+_{G'} u\}$,
  $$\mathrm{DeletionRobustCoverage}_{\mathrm{cyc}}(G, W) \;:=\; \forall E' \subseteq E,\; \forall C \text{ cycle in } (V, E'),\; \exists w \in W \cap \mathrm{Cyclic}(G'),\; \exists v \in V(C),\; w \to^*_{(V, E')} v.$$

**Theorem 4 (Deletion-Robust Witness Coverage Theorem).**
*For every finite directed multigraph $G = (V, E)$ and every witness subset $W \subseteq V$:*
$$\mathrm{DeletionRobustCoverage}_{\mathrm{cyc}}(G, W) \;\iff\; \mathrm{DeletionRobustCoverage}(G, W) \;\iff\; \mathrm{IsDFVS}(G, W) \;\iff\; G[V \setminus W]\text{ is a DAG.}$$

*Proof.*
- **($\mathrm{IsDFVS} \Rightarrow \mathrm{DeletionRobustCoverage}_{\mathrm{cyc}} \Rightarrow \mathrm{DeletionRobustCoverage}$)**: Assume $G[V \setminus W]$ is a DAG. Let $E' \subseteq E$ and let $C$ be any directed cycle in $G' = (V, E')$. Since $E' \subseteq E$, $C$ is also a directed cycle in $G$. Because $G[V \setminus W]$ is acyclic, $V(C)$ cannot be contained in $V \setminus W$; hence there exists $w \in W \cap V(C)$. Because $w$ lies on cycle $C$ in $G'$, $w \in W \cap \mathrm{Cyclic}(G')$ and $w \to^0_{G'} w \in V(C)$, establishing $\mathrm{DeletionRobustCoverage}_{\mathrm{cyc}}(G, W)$, which immediately implies $\mathrm{DeletionRobustCoverage}(G, W)$.
- **($\mathrm{DeletionRobustCoverage} \Rightarrow \mathrm{IsDFVS}$)**: Assume for contradiction that $G[V \setminus W]$ is **not** a DAG. Then there exists a simple directed cycle $C = (v_0, \dots, v_{m-1})$ ($m \ge 1$) in $G$ such that $V(C) \subseteq V \setminus W$, i.e., $V(C) \cap W = \emptyset$.
  Consider the valid adversary edge-deletion choice $E_{\mathrm{del}} := E \setminus E(C)$, yielding $G' = (V, E')$ with $E' = E(C)$:
  1. $C$ is a directed cycle in $G'$, and every vertex $v \in V(C)$ has $\deg^-_{G'}(v) = 1 \ge 1$ (so $C$ remains live even after all roots to $V(C)$ are dropped!).
  2. Every edge in $E'$ has **both** endpoints in $V(C)$; hence every vertex $u \in V \setminus V(C)$ has $\deg^+_{G'}(u) = 0$.
  3. Since $W \cap V(C) = \emptyset$, we have $W \subseteq V \setminus V(C)$. Therefore, no witness $w \in W$ has any outgoing edge in $G'$, so $\mathrm{Reach}_{G'}(W) = W$ is disjoint from $V(C)$!
  *(Moreover, in the concrete ARC semantics, dropping all roots and clearing all edges in $E \setminus E(C)$ triggers `CascadeRelease` on $V \setminus V(C)$, freeing every vertex in $W \subseteq V \setminus V(C)$ and removing it from $W$ altogether, leaving $C$ live and unreachable with empty witness set $W' = \emptyset$ — causing a permanent memory leak even after an unbounded `MajorGC`!)*
  This contradicts $\mathrm{DeletionRobustCoverage}(G, W)$. Hence $G[V \setminus W]$ MUST be a DAG. $\square$

**Corollary 4.1 (Tight DFVS Lower Bound & Algorithmic Complexity).**
*Under the general mutable heap-graph adversary without overwrite guards:*
1. *(Lower bound)* Every deletion-robust witness set $W$ satisfies $|W| \ge \tau_{\mathrm{DFVS}}(G)$.
2. *(Tightness)* There exists a witness set $W^*$ with $|W^*| = \tau_{\mathrm{DFVS}}(G)$ satisfying $\mathrm{DeletionRobustCoverage}_{\mathrm{cyc}}(G, W^*)$.
3. *(Intractability of exact minimization)* Computing a minimum-cardinality deletion-robust witness set on arbitrary live heap graphs is **NP-hard** (Karp's Directed Feedback Vertex Set problem). This motivates Base SSCC's design choice: maintaining a **conservative** DFVS in $O(1)$ per unproved store plus linear-time Tarjan pruning of trivial-SCC witnesses, and optionally shrinking witnesses conservatively via linear-time 3-color **DFS-FVS** (§6.1) rather than attempting optimal DFVS minimization or fragile single-rep SCC compression.

> **Methodological Positioning & Anti-Leap Warning (Theorem 4 Is a Design Characterization, NOT a Runtime Cost Bound):**
> Theorem 4 and Corollary 4.1 characterize the **structural witness invariant space** of store-side cycle collectors without overwrite guards. One **MUST NOT** leap from the combinatorial lower bound $\tau_{\mathrm{DFVS}}(G)$ to multi-round runtime scan time or empirical throughput comparisons. Four distinct quantities must be kept strictly separate:
> 1. $\tau_{\mathrm{DFVS}}(G)$ — the minimum graph-theoretic DFVS cardinality of a snapshot $G$;
> 2. $|W(\sigma)|$ — the runtime conservative witness set size maintained in $S^{\mathrm{new}} \cup S^{\mathrm{old}}$ (which may be strictly larger than $\tau_{\mathrm{DFVS}}(G)$);
> 3. $|V_i| + |E_i|$ — the per-round forward subgraph traversal work in round $i$ (determined by reachability from drained/dirty seeds in $G_{\mathrm{cyc}}$, not solely by $|W|$);
> 4. $k_{\mathrm{major}}$ — the number of Major GC invocations triggered over a run (governed by the scheduling policy $T_{\mathrm{minor}}, T_{\mathrm{major}}$ and promotion rate).
>
> For example, empirical slowdowns of SSCC relative to `br-adaptive` under high-survival incremental graph mutation (such as `ir_opt_engine`) reflect the current full-drain generational Major scheduling policy ($k_{\mathrm{major}}$ and repeated live-set rescans), **not** an unavoidable runtime lower bound forced by Theorem 4.

**Corollary 4.2 (Static-Immutability Relaxation Boundary & Immutable-DAG Sandwich Simplification).**
*Suppose the host language partitions strong edges into mutable edges $E_{\mathrm{mut}}$ and **statically immutable, non-null strong edges** $E_{\mathrm{imm}}$ (edges that can never be deleted or overwritten while their source object remains live, such as `final`/non-null immutable fields or frozen regions), so the adversary may delete only $E_{\mathrm{del}} \subseteq E_{\mathrm{mut}}$. Let $I := (V, E_{\mathrm{imm}})$ be the immutable-edge subgraph, and for any directed cycle $C$ of $G$, define the minimal cycle-preserving subgraph $G_C := (V, E_{\mathrm{imm}} \cup E(C))$, together with the immutable forward and backward closures of $V(C)$:*
$$\mathrm{Reach}_I(V(C)) := \{w \in V \mid \exists u \in V(C),\; u \to^*_I w\}, \qquad \mathrm{Pred}_I(V(C)) := \{w \in V \mid \exists v \in V(C),\; w \to^*_I v\}.$$
*Then:*
1. *(Acyclic immutable bridges do not suffice alone)* An immutable incoming edge $(w, s, v) \in E_{\mathrm{imm}}$ from an external witness $w$ that is not kept alive by any cycle in $G_C$ fails under ARC drops: detaching roots to $w$ frees $w$ ($\mathrm{rc}(w): 1 \to 0$), destroying $(w, s, v)$ and removing $w$ from $W$, stranding $C$.
2. *(General mixed mutable/immutable characterization)*
   - **ARC-resistant deletion-robust coverage** (against arbitrary $E_{\mathrm{del}} \subseteq E_{\mathrm{mut}}$ and root detachment $R = \emptyset$ with ARC `CascadeRelease`) holds **iff** for every simple directed cycle $C$ of $G$, there exists $w \in W$ such that in $G_C = (V, E_{\mathrm{imm}} \cup E(C))$: (a) $w$ is reachable from some directed cycle $C'$ of $G_C$ (so $w$ resists ARC `CascadeRelease` when $R = \emptyset$), and (b) $w \to^*_{G_C} V(C)$.
   - **ARC + Tarjan-pruning-resistant deletion-robust coverage** (against an adversary that may also trigger a live Major GC pruning trivial-SCC witnesses before dropping roots) holds **iff** for every simple directed cycle $C$ of $G$, there exists $w \in W$ that **lies on a directed cycle of $G_C$** ($w \in \mathrm{Cyclic}(G_C)$) and satisfies $w \to^*_{G_C} V(C)$.
   *(Proof: ($\Leftarrow$) Every legal $G' = (V, E_{\mathrm{imm}} \cup E'_{\mathrm{mut}})$ containing $C$ satisfies $G_C \subseteq G'$, preserving cycle-reachability/cycle-membership of $w$ and $w \to^* V(C)$. ($\Rightarrow$) Choosing the legal adversary deletion $E_{\mathrm{del}} = E_{\mathrm{mut}} \setminus E(C)$ produces $G' = G_C$ exactly.)*
3. *(Immutable-DAG Sandwich Simplification — when $\mathrm{IsDAG}(I)$)*
   **Whenever the immutable-edge subgraph $I = (V, E_{\mathrm{imm}})$ is a DAG ($\mathrm{IsDAG}(I)$)**, ARC-resistant deletion-robust coverage and ARC+Tarjan-pruning-resistant deletion-robust coverage **coincide identically**, and both simplify to the exact sandwich criterion:
   $$\forall \text{ simple directed cycle } C \text{ of } G,\qquad W \cap \mathrm{Reach}_I(V(C)) \cap \mathrm{Pred}_I(V(C)) \neq \emptyset.$$
   *Proof (3-way equivalence for any fixed simple cycle $C$ of $G$ and any $w \in V$ under $\mathrm{IsDAG}(I)$).*
   - *(Sandwich $\Rightarrow$ ARC+Tarjan)*: Suppose $w \in \mathrm{Reach}_I(V(C)) \cap \mathrm{Pred}_I(V(C))$, so $\exists u, v \in V(C)$ with $u \to^*_I w$ and $w \to^*_I v$. Since $I \subseteq G_C$, $w \to^*_{G_C} v \in V(C)$. If $w \in V(C)$, then $w$ already lies on cycle $C \subseteq G_C$. Otherwise $w \notin V(C)$, so both $u \to^+_I w$ and $w \to^+_I v$ are non-empty walks; concatenating $w \to^+_I v \to^*_C u \to^+_I w$ yields a non-empty closed walk in $G_C$ through $w$, hence $w \in \mathrm{Cyclic}(G_C)$.
   - *(ARC+Tarjan $\Rightarrow$ ARC)*: Immediate, since any vertex on a cycle $C'$ of $G_C$ is reachable in $0$ steps from $C'$.
   - *(ARC $\Rightarrow$ Sandwich)*: Suppose $C'$ is a directed cycle of $G_C$ with $C' \to^*_{G_C} w$ and $w \to^*_{G_C} V(C)$.
     - First, $V(C') \cap V(C) \neq \emptyset$: otherwise $C'$ uses no edge of $E(C)$ (all edges of $E(C)$ have both endpoints in $V(C)$), forcing $C' \subseteq I$ and contradicting $\mathrm{IsDAG}(I)$.
     - Pick $x \in V(C') \cap V(C)$ and a directed walk $x = p_0 \to p_1 \to \dots \to p_k = w$ in $G_C$. Let $i := \max\{t \in \{0, \dots, k\} \mid p_t \in V(C)\}$. If $i = k$, then $w \in V(C) \subseteq \mathrm{Reach}_I(V(C))$. If $i < k$, then for every $t \in \{i, \dots, k-1\}$, $p_{t+1} \notin V(C)$ by maximality of $i$, so $(p_t, p_{t+1}) \notin E(C)$ (all edges of $E(C)$ end in $V(C)$); hence every edge $(p_t, p_{t+1}) \in E_{\mathrm{imm}}$, giving $p_i \to^*_I w$ with $p_i \in V(C)$, i.e., $w \in \mathrm{Reach}_I(V(C))$.
     - Symmetrically, take a directed walk $w = q_0 \to q_1 \to \dots \to q_\ell \in V(C)$ in $G_C$ and let $j := \min\{t \in \{0, \dots, \ell\} \mid q_t \in V(C)\}$. If $j = 0$, then $w \in V(C) \subseteq \mathrm{Pred}_I(V(C))$. If $j > 0$, then for every $t \in \{0, \dots, j-1\}$, $q_t \notin V(C)$ by minimality of $j$, so $(q_t, q_{t+1}) \notin E(C)$ (all edges of $E(C)$ start in $V(C)$); hence every edge $(q_t, q_{t+1}) \in E_{\mathrm{imm}}$, giving $w \to^*_I q_j$ with $q_j \in V(C)$, i.e., $w \in \mathrm{Pred}_I(V(C))$.
     - Thus $w \in \mathrm{Reach}_I(V(C)) \cap \mathrm{Pred}_I(V(C))$.
   *(Note: $\mathrm{IsDAG}(I)$ is essential for the simplification; if $I$ contains an immutable cycle $C_{\mathrm{imm}}$ disjoint from $C$ with an immutable bridge $C_{\mathrm{imm}} \to_I C$, a witness $w \in V(C_{\mathrm{imm}})$ covers $C$ in $G_C$ without lying in $\mathrm{Reach}_I(V(C))$. Independent finite exhaustion in `docs/research/2026-12-20-phase4-review/talqor_phase4_check.py` verified zero disagreements across all **`1,206,040`** cases: $1{,}048{,}576$ pure-mutable 4-vertex cases + $157{,}464$ mixed 3-vertex cases, including $31{,}744$ with acyclic $I$.)*
4. *(Endpoints & Concrete Separation Examples Showing Non-Trivial Immutable SCCs Are Sufficient, NOT Necessary, for $|W| < \tau_{\mathrm{DFVS}}(G)$)*
   - **Purely mutable OO heap ($E_{\mathrm{imm}} = \emptyset$)**: $\mathrm{IsDAG}(I)$ holds vacuously with $\mathrm{Reach}_I(V(C)) = \mathrm{Pred}_I(V(C)) = V(C)$; both characterizations collapse **verbatim** to Theorem 4 ($\forall C,\, W \cap V(C) \neq \emptyset \iff \mathrm{IsDFVS}(G, W)$, $|W| \ge \tau_{\mathrm{DFVS}}(G)$).
   - **Sufficient condition — non-trivial immutable SCCs (Verona endpoint, $E_{\mathrm{mut}} = \emptyset$)**: Whenever $w \in W$ lies in the same non-trivial SCC of $I$ as some $v \in V(C)$, $w \in \mathrm{Cyclic}(G_C)$ and $w \to^*_{G_C} v$. When $E_{\mathrm{mut}} = \emptyset$ (deeply frozen/immutable subgraphs, cf. Verona SCC-RC), this relaxes the lower bound to one witness per non-trivial SCC ($\tau_{\mathrm{SCC}}(G) \le \tau_{\mathrm{DFVS}}(G)$).
   - **2-Vertex Impossibility Proposition ($|V| \le 2$ with $\mathrm{IsDAG}(I)$ — Sharp Minimum Is 3 Vertices)**: *For every finite mixed directed multigraph $G = (V, E_{\mathrm{mut}} \cup E_{\mathrm{imm}})$ with $|V| \le 2$ and $\mathrm{IsDAG}(I)$, every deletion-robust witness set $W \subseteq V$ (under ARC-resistant, ARC+Tarjan-resistant, or equivalently the sandwich criterion) satisfies $\mathrm{IsDFVS}(G, W)$, and hence $|W| \ge \tau_{\mathrm{DFVS}}(G)$.*
     *Proof.* Let $C$ be any simple directed cycle of $G$, and let $w \in W \cap \mathrm{Reach}_I(V(C)) \cap \mathrm{Pred}_I(V(C))$ with $u \to^*_I w$ and $w \to^*_I v$ for some $u, v \in V(C)$. If $w \notin V(C)$, then $|V| \le 2$ and $V(C) \neq \emptyset$ force $|V| = 2$, $V(C) = \{u\}$ (so $v = u$), and $V = \{u, w\}$ with $u \neq w$; hence both walks $u \to^+_I w$ and $w \to^+_I u$ are non-empty, forming a closed walk $u \to^+_I w \to^+_I u$ in $I$ and contradicting $\mathrm{IsDAG}(I)$ (equivalently, an acyclic $I$ on at most 2 vertices admits immutable edges in at most one direction, so no immutable sandwich can form). Thus $w \in V(C)$ for every simple cycle $C$ of $G$, giving $\mathrm{IsDFVS}(G, W)$ and $|W| \ge \tau_{\mathrm{DFVS}}(G)$. Consequently, **$|V| = 3$ is the exact minimum vertex count** separating the immutable-DAG sandwich criterion from $\mathrm{IsDFVS}(G, W)$.
   - **Minimal 3-Vertex Counterexample (i) — Sparsest With Self-Loop ($|V| = 3$, 2 immutable + 3 mutable edges)**: Let $V = \{w, b, c\}$ with acyclic immutable chain $E_{\mathrm{imm}} = \{(b, w), (w, c)\}$ ($\mathrm{IsDAG}(I)$) and mutable edges $E_{\mathrm{mut}} = \{(w, w), (b, c), (c, b)\}$. Deleting any single vertex leaves a cycle ($G[V \setminus \{w\}]$ contains $b \leftrightarrow c$; $G[V \setminus \{b\}]$ and $G[V \setminus \{c\}]$ contain self-loop $w \to w$), while deleting $\{w, b\}$ leaves $\{c\}$ acyclic, so **$\tau_{\mathrm{DFVS}}(G) = 2$**. Yet singleton **$W = \{w\}$** ($|W| = 1 < 2$) covers **all $2^3 = 8$** mutable deletion subsets $E'_{\mathrm{mut}} \subseteq E_{\mathrm{mut}}$ under both ARC-resistant and ARC+Tarjan-resistant semantics: every cycle through $w$ hits $w$ directly, and the unique $w$-avoiding cycle $C = (b \leftrightarrow c)$ satisfies $b \to_I w \to_I c$, placing $w \in \mathrm{Reach}_I(\{b, c\}) \cap \mathrm{Pred}_I(\{b, c\})$ (mixed cycle $b \xrightarrow{\mathrm{imm}} w \xrightarrow{\mathrm{imm}} c \xrightarrow{\mathrm{mut}} b$ in $G_C$).
   - **Minimal 3-Vertex Counterexample (ii) — Loop-Free $K_3$ ($|V| = 3$, 2 immutable + 4 mutable edges, zero self-loops)**: Let $V = \{w, b, c\}$ with acyclic immutable chain $E_{\mathrm{imm}} = \{(b, w), (w, c)\}$ ($\mathrm{IsDAG}(I)$) and mutable edges $E_{\mathrm{mut}} = \{(b, c), (c, b), (w, b), (c, w)\}$ (no self-loops; all 6 ordered pairs present). Deleting any single vertex leaves a 2-cycle in $G$ ($b \leftrightarrow c$ without $w$; $w \xrightarrow{\mathrm{imm}} c \xrightarrow{\mathrm{mut}} w$ without $b$; $b \xrightarrow{\mathrm{imm}} w \xrightarrow{\mathrm{mut}} b$ without $c$), while deleting any two vertices leaves a single loopless vertex, so **$\tau_{\mathrm{DFVS}}(G) = 2$**. Yet singleton **$W = \{w\}$** ($|W| = 1 < 2$) satisfies the sandwich criterion for every cycle of $G$ ($b \to_I w \to_I c$ sandwiches $b \leftrightarrow c$), covering **all $2^4 = 16$** mutable deletion subsets under both ARC-resistant and ARC+Tarjan-resistant semantics. *(Note: the earlier 4-vertex draft example — $V = \{w, a, b, c\}$, $I = \{b \to w, w \to c\}$, $E_{\mathrm{mut}} = \{w \leftrightarrow a, b \leftrightarrow c\}$ — is **not** minimal in $|V|$; it is retained solely as a structural remark illustrating two vertex-disjoint **purely mutable** 2-cycles.)*
   - **Remark (5-Vertex Example — Valid Singleton Witness Outside All Pure-Mutable Cycles)**: In both minimal 3-vertex counterexamples (and the 4-vertex disjoint-2-cycles remark), $w$ still participates in at least one cycle involving mutable edges. Consider instead $V = \{a_1, b_1, a_2, b_2, w\}$ with two disjoint mutable 2-cycles $E_{\mathrm{mut}} = \{(a_1, b_1), (b_1, a_1), (a_2, b_2), (b_2, a_2)\}$ ($\tau_{\mathrm{DFVS}}(G) = 2$) and acyclic immutable edges $E_{\mathrm{imm}} = \{(a_1, w), (w, b_1), (a_2, w), (w, b_2)\}$ ($\mathrm{IsDAG}(I)$). Here $W = \{w\}$ ($|W| = 1 < 2$) likewise satisfies the sandwich criterion for every cycle of $G$ ($a_i \to_I w \to_I b_i$), demonstrating that under an acyclic immutable sandwich a valid deletion-robust witness can lie **strictly outside all pure-mutable cycles** (with zero incident mutable edges). $\square$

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
1. **`NullOrDisjointTypes` (Subtype-Aware — ADR 0015 §5.2, `low.rs:7185, 7225-7247`)**: Either $y = \mathrm{null}$ (scalar/none), or $u$ and $y$ have closed concrete static types whose dynamic instance sets are provably disjoint and neither maps to an open/universal type (`Any`, `Object`, `list[any]`, erased `i64`, `Dict`, `Tuple`, `Closure`, `Func { .. }`, `Iterator`, `Task`, `PyObject`, `META_HAS_DYNAMIC_TAGS`, or missing layout). Specifically, for nominal classes `Class(A)` and `Class(B)`, single inheritance guarantees disjoint runtime concrete instance sets **iff** $\neg(A \le: B) \land \neg(B \le: A)$ (`!classes_may_overlap(A, B, layouts)`, rejecting `Base` vs. `Sub` while accepting sibling subclasses `Sub1` vs. `Sub2`; `list[Base]` vs. `list[Sub]` fails closed as non-disjoint). Disjoint concrete runtime types imply distinct heap allocations: $\mathrm{addr}(u) \neq \mathrm{addr}(y)$.
2. **`ReceiverFreshAfterValue`**: $u$ is defined by a fresh allocation instruction $d_u$ strictly dominating the store (unescaped on all paths $d_u \to \varepsilon$), and $y$ is defined strictly prior to $d_u$ (parameter, `ZeroInit`, dominating `BlockParam`, or instruction strictly dominating $d_u$). Because $d_u$ allocates an ID $o_u \notin V(\sigma_{\text{before } d_u})$ while any non-null address in $y$ already belonged to $V(\sigma_{\text{before } d_u})$, $o_u \neq \mathrm{addr}(y)$.
3. **`ValueFreshAfterReceiver`**: Symmetric to Rule 2 with $y$ freshly allocated strictly after $u$'s definition.
4. **`UniqueReceiverDistinctOwner`**: $u$ satisfies $\gamma_{\mathcal{O}}(u, \mathrm{UniqueOwned}, \sigma)$ (or `Fresh`: $\mathrm{rc}(u) = 1, \deg^-_{\mathrm{heap}}(u) = 0, \deg^-_{\mathrm{root}}(u) = 1, \neg\mathrm{hasWeak}(u)$), and $y$ is a syntactically distinct, unconsumed, non-`Copy`-aliased **owning** SSA handle ($\mathrm{own}(y, \varepsilon) \in \{\mathrm{Fresh}, \mathrm{UniqueOwned}, \mathrm{Owned}, \mathrm{Shared}\}$, strictly excluding `Borrowed`, `Immortal`, `Consumed`, `ZeroInit`).
   *Proof (Pigeonhole Principle)*: Because $u$ and $y$ are two distinct live owning root bindings simultaneously occupying distinct slots of the root multiset $R(\sigma)$, if $\mathrm{addr}(u) = \mathrm{addr}(y) = o$, then $\deg^-_{\mathrm{root}}(o) = R(o) \ge 2$. By **(I1)**, $H(o).\mathrm{rc} = \deg^-_{\mathrm{heap}}(o) + \deg^-_{\mathrm{root}}(o) \ge 2$, contradicting $H(o).\mathrm{rc} = 1$. Hence $\mathrm{addr}(u) \neq \mathrm{addr}(y)$. $\square$

**Theorem 2.3 (Soundness of Static Barrier Elimination — All 4 Rules).**
*Let $\sigma$ satisfy $\mathrm{WF}(\sigma)$ (in particular $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma), W(\sigma))$). Executing `StoreCopy(u, s, y, Elide(r))` or `StoreMove(u, s, y, Elide(r))` **without** inserting $u$ into $S^{\mathrm{new}}$ preserves $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma'), W(\sigma'))$ for each of the four `AcyclicWitnessReason` rules:*
1. **`LeafVal`**: $y = \mathrm{null}$ or $H(y).\mathrm{ty} \in \mathcal{T}_{\mathrm{leaf}}$. If $y = \mathrm{null}$, no edge is added (preservation by Lemma 2.2). If $y = \mathrm{ptr}(v)$ with $H(v).\mathrm{ty} \in \mathcal{T}_{\mathrm{leaf}}$, then condition **(C3)** of Theorem 2.1a is falsified (and Lemma 2.0 prohibits $v$ from lying on any strong cycle). Hence $\mathrm{IsDFVS}(G', W)$ holds.
2. **`DiffScc` (Subtype-Quantified — ADR 0015 §5.1, `low.rs:3659-3670, 7192-7223`)**: Let $T_{\mathrm{rx}}$ and $T_{\mathrm{val}}$ be the static source types of receiver $u$ and value $y$ (neither missing, erased-`i64`, nor in `SCC_ID_UNIVERSAL`). `DiffScc` holds iff $\mathrm{scc}_T(T_{\mathrm{val}}) \neq 0$ (`SCC_ID_UNIVERSAL`) **and for every closed concrete subtype $R' \le: T_{\mathrm{rx}}$** (including $T_{\mathrm{rx}}$ itself):
   $$\mathrm{scc}_T(R') \neq 0 \;\land\; \neg\Bigl(\mathrm{isCyclic}_T(\mathrm{scc}_T(R')) \land \mathrm{isCyclic}_T(\mathrm{scc}_T(T_{\mathrm{val}})) \land \mathrm{scc}_T(R') = \mathrm{scc}_T(T_{\mathrm{val}})\Bigr).$$
   - *Why receiver subtype quantification is mandatory under one-way $(v_{\mathrm{Base}}, v_{\mathrm{Sub}})$ edges*: In `class Base { next: Sub? }; class Sub : Base {}; fn make_cycle(a: Base, b: Sub) { a.next = b }`, $E_T = \{(v_{\mathrm{Base}}, v_{\mathrm{Sub}}), (v_{\mathrm{Sub}}, v_{\mathrm{Sub}})\}$ has no edge $v_{\mathrm{Sub}} \to v_{\mathrm{Base}}$, so $\mathrm{scc}_T(\mathrm{Base})$ is trivial (`isCyclic = false`) while $\mathrm{scc}_T(\mathrm{Sub})$ is cyclic (`isCyclic = true`) with a different `SccId`. Checking only $T_{\mathrm{rx}} = \mathrm{Base}$ would falsely accept `DiffScc` and leak `make_cycle(s, s)`; quantifying over $R' \le: \mathrm{Base}$ inspects $R' = \mathrm{Sub}$ and rejects `DiffScc` while keeping pure-scalar sibling subclasses `PlainSub : Base` at `META_MAY_CYCLE = 0`.
   - *Proof of soundness under dynamic subtypes $R' \le: T_{\mathrm{rx}}$ and $V' \le: T_{\mathrm{val}}$*: Suppose for contradiction $(u, s, y)$ closes a directed cycle $C$ in $G'$, where $H(u).\mathrm{ty} = R' \le: T_{\mathrm{rx}}$ and $H(y).\mathrm{ty} = V' \le: T_{\mathrm{val}}$. Let $b_s \in V_T$ be the static target vertex of slot $s$ on $R'$. By typing of the store, $\alpha(T_{\mathrm{val}}) \preceq_T b_s$ and $\alpha_{\mathrm{dyn}}(V') \preceq_T \alpha(T_{\mathrm{val}})$, so by **(I6)** and **(Sim-1)** we have $(\alpha_{\mathrm{dyn}}(R'), b_s) \in E_T$ and $b_s \to^*_{G_T} \alpha(T_{\mathrm{val}}) \to^*_{G_T} \alpha_{\mathrm{dyn}}(V')$, giving $\alpha_{\mathrm{dyn}}(R') \to^+_{G_T} \alpha(T_{\mathrm{val}}) \to^*_{G_T} \alpha_{\mathrm{dyn}}(V')$. (If $b_s = v_\top$, then $\alpha_{\mathrm{dyn}}(R') \to v_\top \to \alpha_{\mathrm{dyn}}(R')$ forces $\mathrm{scc}_T(R') = 0$ by **(Sim-2)**, already excluded.) Meanwhile, if $u = y$ then $\alpha_{\mathrm{dyn}}(V') = \alpha_{\mathrm{dyn}}(R')$, and if $u \neq y$ then $C \setminus \{(u, s, y)\}$ is a non-empty path $y \to^+_G u$ in pre-store $G$, yielding $\alpha_{\mathrm{dyn}}(V') \to^+_{G_T} \alpha_{\mathrm{dyn}}(R')$ by **(I6)** and **(Sim-1)**. Chaining gives a non-empty closed walk in $G_T$:
     $$\alpha_{\mathrm{dyn}}(R') \;\longrightarrow^+_{G_T}\; \alpha(T_{\mathrm{val}}) \;\longrightarrow^*_{G_T}\; \alpha_{\mathrm{dyn}}(V') \;\longrightarrow^*_{G_T}\; \alpha_{\mathrm{dyn}}(R'),$$
     proving $\mathrm{scc}_T(R') = \mathrm{scc}_T(T_{\mathrm{val}})$ and both are cyclic — contradicting the subtype-quantified `DiffScc` condition! *(Note that quantifying over $R' \le: T_{\mathrm{rx}}$ suffices automatically even when $y$ has a proper dynamic subtype $V' <: T_{\mathrm{val}}$, because the closed walk passes through $\alpha(T_{\mathrm{val}})$ directly!)* Hence $\mathrm{IsDFVS}(G', W)$ holds.
3. **`FreshDisjoint(alloc_site, non_alias)`**: $u$ satisfies $\gamma_{\mathcal{O}}(u, \mathrm{Fresh}, \sigma)$, giving $\deg^-_{G_{\mathrm{heap}}}(u) = 0$; and `non_alias` gives $u \neq y$ by Lemma 2.4. Together $u \neq y \land \deg^-_{G_{\mathrm{heap}}}(u) = 0$ falsify condition **(C2)** of Theorem 2.1a. Hence $\mathrm{IsDFVS}(G', W)$ holds.
4. **`UniqueOwnedDisjoint(non_alias)`**: $u$ satisfies $\gamma_{\mathcal{O}}(u, \mathrm{UniqueOwned}, \sigma)$, giving $\deg^-_{G_{\mathrm{heap}}}(u) = 0$ (and $\mathrm{rc}(u) = 1$, $\neg\mathrm{hasWeak}(u)$); and `non_alias` gives $u \neq y$ by Lemma 2.4. Together they falsify condition **(C2)** of Theorem 2.1a. Hence $\mathrm{IsDFVS}(G', W)$ holds.

*Proof.* By Theorem 2.1a(2), adding $(u, s, y)$ to $G_{\mathrm{heap}}(\sigma)$ preserves $\mathrm{IsDFVS}(\cdot, W)$ whenever at least one of (C1), (C2), (C3) is falsified in pre-store state $\sigma$. Subsequent deletion of the overwritten edge $(u, s, z_{\mathrm{old}})$ and `CascadeRelease` in $\mu_4$ preserve $\mathrm{IsDFVS}$ by Lemma 2.2 and Lemma 1.1(4) instantiated with $W^* := W(\sigma)$. $\square$

### 4.3 Formal Counterexamples Proving Necessity of Guardrails A & B

- **Guardrail A Counterexample 1 (`Borrowed` with runtime `rc == 1`)**: Let $R = \{a\}$, $E = \{(a, \mathrm{next}, b)\}$, $W = \emptyset$ (established legally via `a = Node(); a.next = Node()` where `a.next` was elided by `FreshDisjoint`). Then $H(b).\mathrm{rc} = 1$, $\deg^-_{\mathrm{heap}}(b) = 1$, $\deg^-_{\mathrm{root}}(b) = 0$. Passing $b$ as `Borrowed` (+0) and executing `b.next = a` observes runtime `b.rc == 1` yet closes cycle $a \to b \to a$ with $W = \emptyset$. Dropping $a$ leaks $\{a, b\}$ permanently. Therefore dynamic `rc == 1` checks on `Borrowed` receivers are **unsound** (enforced by `LowVerifier` R6).
- **Guardrail A Counterexample 2 (Hidden `WeakUpgrade`)**: Let `x = Node()` (`Fresh`, `rc = 1`, `in_deg_heap = 0`), mint `w = weak x` (`hasWeak = true`, `rc` still `1`), then call `y = weak_load(w)` (`rc` becomes `2`) and store `y` into heap `p.f = y` ($\deg^-_{\mathrm{heap}}(x) = 1$!). If `x` had remained `Fresh`/`UniqueOwned`, a later store `x.next = p` would elide its barrier and leak $p \leftrightarrow x$. Therefore `WeakDowngrade` unconditionally demotes `x` to `Shared` (enforced by R4/R5).
- **Guardrail B Counterexample (Self-Cycle on `Fresh`)**: Let `x = Node()` (`Fresh`, $\deg^-_{\mathrm{heap}}(x) = 0, \mathrm{rc}(x) = 1$). Executing `x.next = x` (or `let b = x; x.next = b`) closes the 1-cycle $x \to x$ despite $\deg^-_{\mathrm{heap}}(x) = 0$. Therefore `MayNotAlias(u, y)` is mandatory for `FreshDisjoint` and `UniqueOwnedDisjoint` (enforced by R7).

### 4.4 Traceability Matrix & Producer–Checker–TCB Table (`LowVerifier` R1–R10 & R4/R5 Summaries)

#### 4.4.1 Rules R1–R10 Code-to-Theory Traceability Matrix

| Rule | Checked In (`crates/talqor/src/mir/`) | Tier 1 (Lean `BarrierElimination.lean`) | Tier 2 (Compiler Contract Checked by `LowVerifier`) |
|---|---|---|---|
| **R1** | `low.rs:3486-3599` | Effect-freshness precondition on $\sigma$ | Proof ID bounds, recognized store site, exact receiver/value match, strong heap pointer receiver (not `StructSlot`/`Weak`), `effect_token == store.effect_flow.input`. |
| **R2** | `low.rs:3602-3671, 7192-7223`, `type_scc.rs` | Theorem 2.3(2) (subtype-quantified `DiffScc`) | Recomputes closed-world Tarjan SCCs with one-way `(v_Base, v_Sub)` edges; rejects `SCC_ID_UNIVERSAL` (`0`) on either side, open/erased-`i64` types, or any subtype $R' \le: T_{\mathrm{rx}}$ sharing a cyclic/universal SCC with $T_{\mathrm{val}}$. |
| **R3** | `low.rs:3672-3737`, `acyclic_witness.rs` | Theorem 2.3(1) (`LeafVal`) | Null, scalar, leaf pointer (`String`/`Vector`/`Tensor`/`Weak`/`Exception`), or verified leaf class/enum/list via `TypeSccGraph::is_leaf_ty` with compile-time leaf tag on tagged setters; rejects erased `i64`. |
| **R4** | `low.rs:3738-3825, 6273-6371, 6616-6634` | Theorem 2.3(3) (`FreshDisjoint`) | Dominating `Allocate`/known-allocator/`returns_fresh` `alloc_site`, unescaped along all CFG paths (`value_unescaped_between(..., false)`), no retain / `weak_downgrade` / capture / phi-escape. |
| **R5** | `low.rs:3826-3912` | Theorem 2.3(4) (`UniqueOwnedDisjoint`) | `MoveUnique` parameter or dominating fresh alloc, unescaped (`allow_write_in_place = true`), no retain / `weak_downgrade` / capture. |
| **R6** | `low.rs:3838-3842, 3893-3898` | Guardrail A Counterexample 1 | Unconditionally rejects `Borrowed` parameters, `ZeroInit`, and `BlockParam` phis as `FreshDisjoint`/`UniqueOwnedDisjoint` receivers; zero dynamic `rc == 1` variant exists. |
| **R7** | `low.rs:3918-4073, 7180-7247` | Lemma 2.4 (`MayNotAlias` 1–4) | Rejects self-stores and `Copy` aliases; structurally verifies subtype-aware `NullOrDisjointTypes` (`!classes_may_overlap`), `ReceiverFreshAfterValue`, `ValueFreshAfterReceiver`, or `UniqueReceiverDistinctOwner` (with `value_not_consumed_at`). |
| **R8** | `low.rs:5173-5456` | `StoreMove` root precondition & borrow anchoring | Linearity dataflow (`LinState`): rejects double-consume, use-after-consume, moving unretained `Borrowed`, `MoveUnique` aliasing another call arg, `ReturnOwnership::Borrowed` dangling on `Move`/`MoveUnique`, and R8c dangling borrowed uses/returns. |
| **R9** | `low.rs:2787-2830, 5458-5650` | Completeness of barrier coverage | Rejects raw `LowOp::Store` of cycle-capable/`Any` into heap memory; enforces `inline_struct_barriers` on mutating heap `ptr_offset` calls. |
| **R10** | `low.rs:4094-4250` | Orthogonal (memory safety / BCE) | Unique-predecessor true-edge dominance, `0 <= index < len`, no intervening length mutation. |

#### 4.4.2 Explicit Producer–Checker–TCB Table (R1–R10 and R4/R5 Interprocedural Summaries)

Because R4 (`FreshDisjoint`), R5 (`UniqueOwnedDisjoint`), R7 (`MayNotAlias`), and R8 (linearity) rely on both intraprocedural proofs and interprocedural `CallAbi` / `LowSignature` summaries, the table below discloses **exactly** who produces each fact, what `LowVerifier` independently re-checks, and what remains inside the **Tier-2 TCB**:

| Artifact / Summary | Producer (`crates/talqor/src/mir/`) | Independently Re-Checked by `LowVerifier` | Remaining Tier-2 TCB Assumption |
|---|---|---|---|
| **Closed-world `MirTypeLayout` & `TypeSccGraph` (`R2`, `R3`)** | `mir/mod.rs` (`build_type_layouts`), `type_scc.rs` (`compute_type_sccs`, `sharpen_meta_may_cycle`) | `verify_type_layouts` re-checks slot offsets, `slot_tags`, `META_NO_ARC_SLOTS`, acyclic `super_class`, prefix field/vtable invariants, acyclic `InlineStruct`, and recomputes `compute_type_sccs` from scratch to check `META_MAY_CYCLE`, `DiffScc` (subtype-quantified), and `LeafVal`. | Closed-world completeness: no hidden runtime/FFI strong pointers absent from `MirTypeLayout`, and `is_known_leaf_runtime_tag` matches runtime tag constants. |
| **`AcyclicStoreWitness` binding & effect token (`R1`)** | `acyclic_witness.rs` (`analyze_and_attach_witnesses`), `low_prepare.rs` (`rebuild_low_effect_chain`) | Re-checks store-site recognition, exact `receiver`/`value` operand match, non-`StructSlot`/non-`Weak` heap pointer receiver, dominance, and `effect_token == store.effect_flow.input`. | Faithful `MidEffectFlow` lowering and backend preservation of verified store/barrier ordering (Tier 3). |
| **Intraprocedural freshness & non-escape (`R4`, `R5`, `R6`)** | `ownership_ssa.rs` ($\mathcal{O} \times \mathcal{R}$ fixed point), `acyclic_witness.rs` | Re-checks defining `alloc_site` / `MoveUnique` parameter, strict dominance, and CFG-wide `value_unescaped_between` across all blocks, phis, retains, `weak_downgrade`s, and calls; unconditionally rejects `Borrowed`/`ZeroInit`/`BlockParam` (R6). | Runtime allocator whitelist (`is_known_allocator_runtime`) returns unaliased `rc = 1, deg_heap = 0, has_weak = 0` shells; intervening call `ArgumentAccess` soundness (see row below). |
| **`returns_fresh` / `ReturnOwnership::Fresh` (`R4`, `R5`, `R7`)** | `call_summary.rs` (`analyze_module_summaries`, `rvalue_returns_fresh`, `compute_module_call_abis`), propagated to call sites by `LowBuilder::lower_rvalue` (`low.rs:1149-1214`) and cleared on `extern` calls by `low_prepare.rs` (`rewrite_extern_call_conventions`) | Re-checks `abi.returns_fresh == matches!(abi.return_ownership, ReturnOwnership::Fresh)`, rejects borrowed runtime getters claiming `Fresh`, and (under Phase 5A callee/module verification) checks caller `CallAbi.return_ownership` against callee `LowSignature` and verifies that every `Return` operand in a `ReturnOwnership::Fresh` callee is genuinely an unescaped fresh allocation / `Fresh` call. | Runtime allocator whitelist (`is_known_allocator_runtime`) and C/FFI extern boundaries (which fail closed to `returns_fresh = false`). |
| **`ParamOwnership::Move` / `MoveUnique` (`R5`, `R6`, `R8`)** | `call_summary.rs` initializes `Borrowed`/`None`; `mid_arc_opt.rs` (`run_t1_move_abi`) promotes internal direct-only params to `Move` (conservatively not emitting `MoveUnique` in current production); `ownership_ssa.rs` & `acyclic_witness.rs` consume `MoveUnique` if present in `LowSignature` | R5 re-checks `MoveUnique` parameter + `value_unescaped_between(..., true)`; R8 `run_r8_dataflow` independently verifies caller linearity (no double-consume, no moving unretained `Borrowed`, `MoveUnique` non-aliasing against all sibling call arguments, non-dangling `ReturnOwnership::Borrowed`) and caller-vs-callee `LowSignature` agreement (Phase 5A module check). | Backend calling-convention codegen honoring `ParamOwnership` retain/release obligations (Tier 3). |
| **`ArgumentAccess` (`None \| Read \| Write \| ReadWrite \| Capture`) (`R4`, `R5`, `R9`)** | `call_summary.rs` (`compute_module_call_abis`: `escapes_args`, `param_may_leak_pointer_bits`, `local_is_assigned`, `summary.effects`), consumed by `ownership_ssa.rs`, `low_prepare.rs` (`populate_inline_struct_barriers`), `acyclic_witness.rs` | Re-checks `argument_access.len() == args.len()`, conservatively treats `ParamOwnership::None`/`Move`/`MoveUnique`/`Capture` and aliased `ReturnOwnership::Borrowed` as escaping inside `inst_may_escape_or_alias_or_retain`, and rejects `Write`/`ReadWrite` for `FreshDisjoint` (`allow_write_in_place = false`). | **Explicit Tier-2 TCB**: interprocedural soundness of non-`Capture` `ArgumentAccess` (`None`/`Read`/`Write`/`ReadWrite`) across transitive call graphs is trusted from `call_summary.rs` unless re-verified interprocedurally at module scope. |
| **Canonical vtable-slot `CallAbi` pinning (`ADR 0015 §3.4`, `R4`, `R5`, `R8`)** | `call_summary.rs:2864-2960` (`vtable_slot_groups` lattice join across all closed-world overrides of `(declaring_class, slot_idx)`: clamps `Move`/`MoveUnique` $\to$ `Borrowed`, joins `ArgumentAccess` $\to$ `Capture` if any override captures/is missing, joins `ReturnOwnership` so `Fresh` holds iff *every* override returns `Fresh`) | Re-checks `LowCallee::Virtual` receiver type & subtype relation (`is_class_subtype_or_eq`), `vtable_slot` bounds, `vtable_slots` prefix invariance in `verify_type_layouts`, prohibition of `Move`/`MoveUnique` on virtual calls (`low.rs:3053-3060`), and override `LowSignature` conformance with the canonical slot ABI (Phase 5A). | Closed-world override completeness (no dynamic subclass loading) and relocatable vtable emission in `codegen/mod.rs` & `low_llvm.rs` (Tier 3). |
| **`MayNotAliasReason` (`R7`), Raw Stores (`R9`), & Bounds (`R10`)** | `acyclic_witness.rs`, `low_prepare.rs`, `mid_bce.rs` | 100% independently re-checked intraprocedurally by `LowVerifier` (subtype-aware `classes_may_overlap`, strict dominance, Pigeonhole check with `value_not_consumed_at`, raw `LowOp::Store` rejection, `inline_struct_barriers`, BCE unique-predecessor true-edge dominance & non-mutation). | Faithful instruction emission from verified LowMIR in Cranelift/LLVM backends (Tier 3). |

---

## 5. Collector Semantics, Soundness, Completeness, Dirty-Seed Refinement, Termination & Liveness

### 5.1 Functional Collector Specification (`Collector.lean`)

Matching `crates/talqor/src/runtime.rs:7310-7815` (`build_gc_subgraph_csr`, `rescue_black_csr`, `run_sscc_collect_csr_rounds`, and `run_sscc_collect_legacy_rounds`) and `crates/talqor/src/runtime_sscc.rs:458-1026` (`classify_live_sccs` / `classify_live_sccs_csr`), we specify a **parametric** collection round $\mathrm{CollectRound}_{\mathcal{U}}(\sigma, \mathrm{fullDrain}, P_{\mathrm{extra}}) \mapsto (\sigma', |\Gamma|, P_{\mathrm{next}})$ parameterized over a survivor-witness operator $\mathcal{U} = \mathrm{UpdateSurvivors}$ and an optional dirty-seed set $P_{\mathrm{extra}} \subseteq V_{\mathrm{cyc}}(\sigma)$:

**Definition 5.1 (Admissible Survivor-Witness Operator $\mathrm{UpdateSurvivors}$).**
Given a well-formed safe-point state $\sigma$, drained witnesses $W_0 \subseteq W(\sigma)$, remaining undrained old witnesses $S^{\mathrm{old}}_1 := S^{\mathrm{old}}(\sigma) \setminus W_0$ (with $S^{\mathrm{old}}_1 = \emptyset$ whenever $\mathrm{fullDrain} = \mathrm{true}$), and the rescued black set $D \subseteq M \subseteq V_{\mathrm{cyc}}(\sigma)$ computed in Phases 1–2, a survivor-witness operator
$$\mathrm{UpdateSurvivors}(\sigma, W_0, D, S^{\mathrm{old}}_1) \;\longmapsto\; W'_{\mathrm{surv}}$$
is **admissible** iff it satisfies both:
1. **(Domain Inclusion)** $W'_{\mathrm{surv}} \subseteq D \subseteq V_{\mathrm{cyc}}(\sigma)$;
2. **(Local DFVS Coverage on $D$)** $\mathrm{IsDFVS}\bigl(G_{\mathrm{heap}}(\sigma)[D],\; W'_{\mathrm{surv}}\bigr)$.

On full-drain Major rounds ($S^{\mathrm{old}}_1 = \emptyset$), this simplifies to $\mathrm{UpdateSurvivors}(\sigma, W_0, D) \mapsto W'$ satisfying $W' \subseteq D \subseteq V_{\mathrm{cyc}}(\sigma)$ and $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma)[D], W')$. Two canonical admissible instantiations are implemented in Talqor:
- **Base SSCC (`--cycle-collector=sscc`, default)**:
  $$W'_{\mathrm{surv,base}} := (S^{\mathrm{old}}_1 \cap D) \;\cup\; \bigl\{w \in W_0 \cap D \;\big|\; \text{the SCC of } w \text{ in } G_{\mathrm{cyc}}(\sigma)[D] \text{ is non-trivial}\bigr\}.$$
  On full-drain Major rounds ($S^{\mathrm{old}}_1 = \emptyset$), this collapses to $W_{\mathrm{cyc}} := \{w \in W_0 \cap D \mid w \text{ lies in a non-trivial SCC of } G_{\mathrm{cyc}}(\sigma)[D]\}$, discarding trivial-SCC witnesses $W_{\mathrm{acyc}} := (W_0 \cap D) \setminus W_{\mathrm{cyc}}$ permanently.
- **Major-GC DFS-FVS (`--sscc-compress-fvs`, §6.1)**: For each non-trivial SCC $K$ of $G_{\mathrm{cyc}}(\sigma)[D]$, let $W_K := (W_0 \cup S^{\mathrm{old}}_1) \cap K$ and let $F_K := F_{\mathrm{tgt}} \cap K$ be the 3-color DFS active-stack back-edge targets inside $K$; select $W'_K := F_K$ if $0 < |F_K| < |W_K|$ else $W_K$ (so $|W'_K| = \min(|F_K|, |W_K|)$ when $|W_K| > 0$), and keep trivial-SCC `S_old_1` entries untouched (on full-drain Round 0, $S^{\mathrm{old}}_1 = \emptyset$, so $W'_{\mathrm{surv,fvs}} = \bigcup_{K\text{ non-trivial}} W'_K$). Admissibility is proved in Lemma 6.1 and Theorem 6.2.

**Parametric Round $\mathrm{CollectRound}_{\mathcal{U}}(\sigma, \mathrm{fullDrain}, P_{\mathrm{extra}})$:**

- **Phase 0 (Drain Witnesses & Form Seeds)**:
  - If $\mathrm{fullDrain} = \mathrm{false}$ (`MinorGC` or Dirty-Seed Major round $r \ge 1$): $W_0 := S^{\mathrm{new}}(\sigma)$; $S^{\mathrm{new}}_1 := \emptyset$, $S^{\mathrm{old}}_1 := S^{\mathrm{old}}(\sigma)$, $\mathrm{alloc\_ctr}_1 := \mathrm{alloc\_ctr}(\sigma)$.
  - If $\mathrm{fullDrain} = \mathrm{true}$ (Full-Drain `MajorGC` or Dirty-Seed Major Round 0): $W_0 := S^{\mathrm{new}}(\sigma) \cup S^{\mathrm{old}}(\sigma)$; $S^{\mathrm{new}}_1 := \emptyset$, $S^{\mathrm{old}}_1 := \emptyset$, $\mathrm{alloc\_ctr}_1 := 0$.
  - Clear $H(w).\mathrm{inWitness} \leftarrow \mathrm{false}$ (and `inOld` on full drain) for all $w \in W_0$.
  - Form the round's seed set:
    $$\mathrm{Seeds} := W_0 \cup \bigl(P_{\mathrm{extra}} \cap V_{\mathrm{cyc}}(\sigma)\bigr) \subseteq V_{\mathrm{cyc}}(\sigma).$$
  - If $\mathrm{Seeds} = \emptyset$, return $(\sigma, 0, \emptyset)$ immediately.

- **Phase 1 (Mark Gray & Compute Trial Reference Counts)**:
  - Compute the forward closure of $\mathrm{Seeds}$ in the cycle-capable subgraph $G_{\mathrm{cyc}}(\sigma)$:
    $$M := \mathrm{Reach}_{G_{\mathrm{cyc}}(\sigma)}(\mathrm{Seeds}) \subseteq V_{\mathrm{cyc}}(\sigma).$$
    *(By (I4) and $P_{\mathrm{extra}} \cap V_{\mathrm{cyc}}(\sigma) \subseteq V_{\mathrm{cyc}}(\sigma)$, $\mathrm{Seeds} \subseteq M$, so $\mathrm{Seeds} \neq \emptyset \implies M \neq \emptyset$. In `build_gc_subgraph_csr`, each $v \in M$ is tagged `CSR_FLAG_DRAINED` iff $v \in W_0$, and when `check_old = !fullDrain` is true, tagged `CSR_FLAG_IN_OLD` iff $v \in S^{\mathrm{old}}_1$.)*
  - For every $v \in M$, compute its **trial reference count**:
    $$\mathrm{trial\_rc}(v) := H(v).\mathrm{rc} - \deg^-_{M}(v),$$
    where $\deg^-_M(v) := |\{(u, s, v) \in E_{\mathrm{heap}}(\sigma) \mid u \in M\}|$ (exact because $u, v \in M \subseteq V_{\mathrm{cyc}}(\sigma)$).

- **Phase 2 (Scan & Rescue Black)**:
  - Define the externally anchored frontier and rescued (black / live) set:
    $$D_0 := \{v \in M \mid \mathrm{trial\_rc}(v) > 0\}, \qquad D := \mathrm{Reach}_{G_{\mathrm{cyc}}(\sigma)[M]}(D_0) \subseteq M.$$

- **Phase 2b (Parametric Survivor Witness Update — Guardrail C)**:
  - Compute $W'_{\mathrm{surv}} := \mathrm{UpdateSurvivors}(\sigma, W_0, D, S^{\mathrm{old}}_1)$ (where $\mathcal{U}$ is admissible: $W'_{\mathrm{surv}} \subseteq D \subseteq V_{\mathrm{cyc}}(\sigma)$ and $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma)[D], W'_{\mathrm{surv}})$).
  - Set $S^{\mathrm{new}}_2 := \emptyset$ and update old witnesses inside $D$ while leaving all undrained witnesses in $S^{\mathrm{old}}_1 \setminus D$ untouched:
    $$S^{\mathrm{old}}_2 := \bigl(S^{\mathrm{old}}_1 \setminus D\bigr) \cup W'_{\mathrm{surv}}.$$
    Update `inWitness` (and `inOld`) bits strictly to match membership in $S^{\mathrm{old}}_2$: set `true` on $W'_{\mathrm{surv}} \setminus S^{\mathrm{old}}_1$ (`promote_to_old`) and `false` on $(S^{\mathrm{old}}_1 \cap D) \setminus W'_{\mathrm{surv}}$ (`remove_from_old`). *(On full drain, $S^{\mathrm{old}}_1 = \emptyset$, so $S^{\mathrm{old}}_2 = W'_{\mathrm{surv}} \subseteq D$ directly!)*

- **Phase 3 (Collect White & Optional Dirty-Seed Tracking)**:
  - Define the **white set** $\Gamma := M \setminus D$.
  - If $\Gamma = \emptyset$, return $(\sigma_2, 0, \emptyset)$ (where $\sigma_2$ has updated $S^{\mathrm{new}}_2 = \emptyset$, $S^{\mathrm{old}}_2$, `inWitness` bits, and $\mathrm{alloc\_ctr}_1$, while $H$'s domain/slots/rc, $R$, and $W_{\mathrm{CB}}$ are completely unchanged).
  - If $\Gamma \neq \emptyset$:
    1. *(Unlink white witnesses)* Remove all $w \in \Gamma$ from $S^{\mathrm{old}}_2$ (essential during `MinorGC` and Dirty-Seed round $r \ge 1$ because $\Gamma$ may contain unreachable objects residing in $S^{\mathrm{old}}_1 \setminus D$) and clear their `inWitness`/`inOld` bits; if $S^{\mathrm{old}}$ becomes empty, reset $\mathrm{alloc\_ctr} \leftarrow 0$.
    2. *(Invalidate weak targets)* For every $w \in \Gamma$ with $H(w).\mathrm{hasWeak}$, set $W_{\mathrm{CB}}(cb).\mathrm{target} \leftarrow \mathrm{None}$ for its control block $cb$.
    3. *(Collect external releases & unlink slots)* Build the multiset of external strong targets:
       $$Q_{\mathrm{ext}} := \biguplus \bigl\{\{c\} \;\big|\; (w, s, c) \in E_{\mathrm{heap}}(\sigma),\; w \in \Gamma,\; c \in V_{\mathrm{arc}}(\sigma) \setminus \Gamma\bigr\}.$$
       *(Crucially, `unlink_white_node_slots` inspects **all** strong ARC slots, NOT only `MayCycle` targets! This includes non-`MayCycle` acyclic wrappers $T$ bridging $C_1 \to T \to C_2$ as well as leaf ARC objects.)*
    4. *(Free white shells)* Delete all $w \in \Gamma$ from $\mathrm{dom}(H)$.
    5. *(External cascade release with dirty-seed tracking)* Execute $\mathrm{CascadeRelease}(Q_{\mathrm{ext}})$ producing $\sigma'$ (with freed cascade set $\Delta_{\mathrm{casc}} := (V(\sigma) \setminus \Gamma) \setminus V(\sigma')$). When dirty-seed tracking is active (`TRACKING_CASCADE_RELEASES = true`), record every cycle-capable node $u \in V_{\mathrm{cyc}}$ whose `rc` is decremented to $\mathrm{rc}_{\mathrm{after}} \ge 1$ into `DIRTY_CASCADE_SEEDS` (`note_cascade_surviving_dec`, covering all 7 ARC tags across both `talqor_arc_release` and `drain_released_worklist`) and remove any node later freed during the same cascade (`note_cascade_node_freed`), yielding:
       $$P_{\mathrm{next}} := \bigl\{u \in V_{\mathrm{cyc}}(\sigma') \;\big|\; u \text{ was popped and decremented at least once during } \mathrm{CascadeRelease}(Q_{\mathrm{ext}})\bigr\}.$$
       Return $(\sigma', |\Gamma|, P_{\mathrm{next}})$.

**Collection Modes (Naive Full-Drain vs. 2-Tier Dirty-Seed CSR Major GC):**
- **`MinorGC`($\sigma$)**: Executes **one** round $\mathrm{CollectRound}_{\mathcal{U}}(\sigma, \mathrm{false}, \emptyset)$ (under `--sscc-compress-fvs`, Minor GC uses Base SSCC's $\mathcal{U}_{\mathrm{base}}$). Because `CascadeRelease` inserts zero witnesses in Base SSCC / DFS-FVS, $S^{\mathrm{new}}$ is empty after round 1.
- **Naive Full-Drain `MajorGC`($\sigma$)** (`run_sscc_collect_legacy_rounds`): Iterates $\sigma^{(0)} := \sigma$, $(\sigma^{(r+1)}, k_{r+1}, \_) := \mathrm{CollectRound}_{\mathcal{U}}(\sigma^{(r)}, \mathrm{true}, \emptyset)$ while $W(\sigma^{(r)}) \neq \emptyset$ and (for $r \ge 1$) $k_r > 0$; terminates returning $\sigma^*$ when $W(\sigma^{(r)}) = \emptyset$ or $k_{r+1} = 0$ ($\Gamma = \emptyset$).
- **2-Tier Dirty-Seed CSR `MajorGC_CSR`($\sigma$)** (`run_sscc_collect_csr_rounds`, `runtime.rs:7521-7815`, default under Base SSCC & `--sscc-compress-fvs`):
  - **Round 0 (`full_major_drain = true`, `check_old = false`)**: Runs $(\sigma^{(1)}, k_1, P_1) := \mathrm{CollectRound}_{\mathcal{U}}(\sigma^{(0)}, \mathrm{true}, \emptyset)$ draining $W_0^{(0)} = S^{\mathrm{new}}(\sigma^{(0)}) \cup S^{\mathrm{old}}(\sigma^{(0)})$. Terminates if $W_0^{(0)} = \emptyset$, $k_1 = 0$, or the **Tier-1 short-circuit** holds: $P_1 = \emptyset \land S^{\mathrm{new}}(\sigma^{(1)}) = \emptyset$.
  - **Round $r \ge 1$ (`full_major_drain = false`, `check_old = true`)**: Keeps unvisited $S^{\mathrm{old}}(\sigma^{(r)})$ witnesses intact (`CSR_FLAG_IN_OLD`) and runs $(\sigma^{(r+1)}, k_{r+1}, P_{r+1}) := \mathrm{CollectRound}_{\mathcal{U}}(\sigma^{(r)}, \mathrm{false}, P_r)$, seeding Phase 1 strictly from $(P_r \cap V_{\mathrm{cyc}}(\sigma^{(r)})) \cup S^{\mathrm{new}}(\sigma^{(r)})$ (`pending_dirty_seeds ∪ S_new`). Terminates when $\mathrm{Seeds}^{(r)} = \emptyset$, $k_{r+1} = 0$ ($\Gamma^{(r)} = \emptyset$), or $P_{r+1} = \emptyset \land S^{\mathrm{new}}(\sigma^{(r+1)}) = \emptyset$.

### 5.2 Fundamental Closure, Trial-RC, and Cycle Trichotomy Lemmas

**Lemma 2.5 (Out-Closure, Exact Trial-RC Identity, Cycle Trichotomy, and Admissible Phase 2b Safety).**
*For any well-formed state $\sigma$, any seed set $\mathrm{Seeds} \subseteq V_{\mathrm{cyc}}(\sigma)$ with $W_0 \subseteq \mathrm{Seeds}$, Phase 1–2 sets $M, D$, and any admissible survivor operator $\mathrm{UpdateSurvivors}(\sigma, W_0, D, S^{\mathrm{old}}_1) = W'_{\mathrm{surv}}$:*
1. *(Out-closure of $M$ in $G_{\mathrm{cyc}}$)* $\forall u \in M,\; \forall (u, s, v) \in E_{\mathrm{heap}}(\sigma),\; v \in V_{\mathrm{cyc}}(\sigma) \implies v \in M$.
2. *(Out-closure of $D$ in $G_{\mathrm{cyc}}$)* $\forall u \in D,\; \forall (u, s, v) \in E_{\mathrm{heap}}(\sigma),\; v \in V_{\mathrm{cyc}}(\sigma) \implies v \in D$.
3. *(Exact Trial-RC Identity)* For every $v \in M$:
   $$\mathrm{trial\_rc}(v) = \deg^-_{\mathrm{root}}(v) + \deg^-_{V(\sigma) \setminus M}(v) \ge 0.$$
   In particular, $\mathrm{trial\_rc}(v) > 0 \iff \deg^-_{\mathrm{root}}(v) \ge 1 \;\lor\; \deg^-_{V(\sigma) \setminus M}(v) \ge 1$.
4. *(Cycle Trichotomy)* Every directed strong cycle $C$ of $G_{\mathrm{heap}}(\sigma)$ lies wholly inside exactly one of the three pairwise-disjoint regions: **$V(C) \subseteq D$**, **$V(C) \subseteq \Gamma = M \setminus D$**, or **$V(C) \subseteq V(\sigma) \setminus M$**.
5. *(Parametric Phase 2b DFVS Preservation & Admissibility of Base SSCC)*
   - Setting $S^{\mathrm{old}}_2 := (S^{\mathrm{old}}_1 \setminus D) \cup W'_{\mathrm{surv}}$ yields $\mathrm{IsDFVS}\bigl(G_{\mathrm{heap}}(\sigma)[V(\sigma) \setminus \Gamma],\; S^{\mathrm{old}}_2 \setminus \Gamma\bigr)$ for **every** admissible $\mathrm{UpdateSurvivors}$ operator.
   - In particular, Base SSCC's operator $W'_{\mathrm{surv,base}} := (S^{\mathrm{old}}_1 \cap D) \cup \{w \in W_0 \cap D \mid w \text{ in non-trivial SCC of } G_{\mathrm{cyc}}(\sigma)[D]\}$ is **admissible**: every discarded witness $w \in W_{\mathrm{acyc}}$ lies on **no** directed strong cycle anywhere in $G_{\mathrm{heap}}(\sigma)$.

*Proof.*
1. Immediate from $M = \mathrm{Reach}_{G_{\mathrm{cyc}}(\sigma)}(\mathrm{Seeds})$.
2. If $u \in D \subseteq M$ and $(u, s, v) \in E_{\mathrm{heap}}(\sigma)$ with $v \in V_{\mathrm{cyc}}(\sigma)$, then $v \in M$ by (1), so $(u, s, v)$ is an edge of $G_{\mathrm{cyc}}(\sigma)[M]$; since $u \in \mathrm{Reach}_{G_{\mathrm{cyc}}[M]}(D_0)$, $v \in \mathrm{Reach}_{G_{\mathrm{cyc}}[M]}(D_0) = D$.
3. By (I1) (since $v \in M \subseteq V_{\mathrm{cyc}} \subseteq V_{\mathrm{arc}}$), $H(v).\mathrm{rc} = \deg^-_{V(\sigma)}(v) + \deg^-_{\mathrm{root}}(v) = \deg^-_{M}(v) + \deg^-_{V(\sigma) \setminus M}(v) + \deg^-_{\mathrm{root}}(v)$. Subtracting $\deg^-_M(v)$ yields the exact identity.
4. Let $C$ be any directed cycle in $G_{\mathrm{heap}}(\sigma)$; by Lemma 2.0, $V(C) \subseteq V_{\mathrm{cyc}}(\sigma)$. If $V(C) \cap M \neq \emptyset$, walking around $C$ using (1) forces $V(C) \subseteq M$; otherwise $V(C) \subseteq V(\sigma) \setminus M$. Similarly, if $V(C) \subseteq M$ and $V(C) \cap D \neq \emptyset$, walking around $C$ using (2) forces $V(C) \subseteq D$; otherwise $V(C) \subseteq M \setminus D = \Gamma$.
5. For any cycle $C$ in $G_{\mathrm{heap}}(\sigma)[V(\sigma) \setminus \Gamma]$, $V(C) \cap \Gamma = \emptyset$, so by (4) either:
   - $V(C) \subseteq D$: by admissibility condition (2) ($\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma)[D], W'_{\mathrm{surv}})$), $V(C) \cap W'_{\mathrm{surv}} \neq \emptyset$, and $W'_{\mathrm{surv}} \subseteq D \implies W'_{\mathrm{surv}} \subseteq S^{\mathrm{old}}_2 \setminus \Gamma$; or
   - $V(C) \subseteq V(\sigma) \setminus M$: since $W_0 \subseteq \mathrm{Seeds} \subseteq M$, $V(C) \cap W_0 = \emptyset$; by (I5) at $\sigma$, $V(C) \cap W(\sigma) \neq \emptyset$, so $V(C) \cap (W(\sigma) \setminus W_0) = V(C) \cap S^{\mathrm{old}}_1 \neq \emptyset$. Since $V(C)$ is disjoint from $M = D \cup \Gamma$, $V(C) \cap (S^{\mathrm{old}}_1 \setminus M) \neq \emptyset$, and $S^{\mathrm{old}}_1 \setminus M = (S^{\mathrm{old}}_1 \setminus D) \setminus \Gamma \subseteq S^{\mathrm{old}}_2 \setminus \Gamma$.
   Hence $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma)[V(\sigma) \setminus \Gamma], S^{\mathrm{old}}_2 \setminus \Gamma)$ holds! For Base SSCC, clearly $W'_{\mathrm{surv,base}} \subseteq D \subseteq V_{\mathrm{cyc}}(\sigma)$. If $C$ is any cycle in $G_{\mathrm{heap}}(\sigma)[D]$, then by (I5) at $\sigma$, $V(C) \cap (W_0 \cup S^{\mathrm{old}}_1) \neq \emptyset$; any $w \in V(C) \cap (W_0 \cup S^{\mathrm{old}}_1)$ lies on cycle $C \subseteq G_{\mathrm{cyc}}(\sigma)[D]$ (hence in a non-trivial SCC of $G_{\mathrm{cyc}}(\sigma)[D]$), so $w \in W'_{\mathrm{surv,base}}$, proving $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma)[D], W'_{\mathrm{surv,base}})$. Moreover, any $w \in W_{\mathrm{acyc}} \subseteq D$ cannot lie on any cycle $C$ of $G_{\mathrm{heap}}(\sigma)$, since (4) would force $V(C) \subseteq D$, making $w$'s SCC in $G_{\mathrm{cyc}}(\sigma)[D]$ non-trivial. $\square$

### 5.3 Theorem 2 — Parametric Collector Soundness & Invariant Preservation (`Soundness.lean`)

**Theorem 2 (Parametric Collector Soundness).** *Let $\sigma$ satisfy $\mathrm{WF}(\sigma)$, let $\mathrm{UpdateSurvivors}$ be **any** admissible survivor operator (Definition 5.1), and let $(\sigma', |\Gamma|, P_{\mathrm{next}}) := \mathrm{CollectRound}_{\mathcal{U}}(\sigma, \mathrm{fullDrain}, P_{\mathrm{extra}})$ for any $\mathrm{fullDrain} \in \mathbb{B}$ and $P_{\mathrm{extra}} \subseteq V_{\mathrm{cyc}}(\sigma)$. Then:*
1. *(Zero False Reclamation)* $\mathrm{Reach}(\sigma) \cap \Gamma = \emptyset$ and $\mathrm{Reach}(\sigma) \subseteq V(\sigma')$;
2. *(Reachable Subgraph Preservation)* $R(\sigma') = R(\sigma)$, $\mathrm{Reach}(\sigma') = \mathrm{Reach}(\sigma)$, and for every $o \in \mathrm{Reach}(\sigma)$, $H'(o).\mathrm{ty} = H(o).\mathrm{ty}$ and $H'(o).\mathrm{slots} = H(o).\mathrm{slots}$. For any reachable object $z \in \mathrm{Reach}(\sigma) \cap V_{\mathrm{arc}}(\sigma)$ targeted by outgoing strong edges from reclaimed unreachable objects in $\Gamma$ (or cascade-freed unreachable objects), $H'(z).\mathrm{rc}$ decreases by exactly the number of reclaimed incoming edges while staying $\ge 1$ and satisfying **(I1)**;
3. *(No Dangling Witnesses or Pointers & Full Invariant Preservation)* $\mathrm{WF}(\sigma')$ holds (all of I1–I6).

*In particular, by induction on cascade rounds, `MinorGC`, naive full-drain `MajorGC`, and 2-tier Dirty-Seed `MajorGC_CSR` — under both Base SSCC and Major-GC DFS-FVS — all satisfy (1)–(3).*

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
  - By Admissibility Condition (1) ($W'_{\mathrm{surv}} \subseteq D \subseteq V_{\mathrm{cyc}}(\sigma)$) and Phase 2b/3 witness updates ($S^{\mathrm{new}}_2 = \emptyset$, $S^{\mathrm{old}}_3 := S^{\mathrm{old}}_2 \setminus \Gamma \subseteq V_{\mathrm{cyc}}(\sigma) \setminus \Gamma$, header bits updated in lockstep), **(I4)** holds prior to `CascadeRelease` (zero dangling witnesses, even for `MinorGC` or Dirty-Seed rounds freeing white nodes from $S^{\mathrm{old}}$!). By Lemma 2.5(5), $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma)[V(\sigma) \setminus \Gamma], S^{\mathrm{old}}_3)$ holds.
  - Applying Lemma 1.1(1)–(3) and Lemma 1.1(4) (with $W^* := S^{\mathrm{old}}_3$) to $\mathrm{CascadeRelease}(Q_{\mathrm{ext}})$ establishes $\mathrm{WF}(\sigma')$ (all of I1–I6) and guarantees no object in $\mathrm{Reach}_{G_{\mathrm{heap}}[V \setminus \Gamma]}(\mathrm{supp}(R)) = \mathrm{Reach}(\sigma)$ is freed! $\square$

### 5.4 Theorem 5 — Parametric Strict Termination (`Termination.lean`)

**Theorem 5 (Parametric Termination on Finite Heaps).** *For every well-formed state $\sigma$ with finite heap $|V(\sigma)| < \infty$ and **any** admissible survivor operator $\mathrm{UpdateSurvivors}$:*
1. *Every `CascadeRelease` terminates in at most $|Q| + |E_{\mathrm{heap}}(\sigma)|$ iterations (Lemma 1.1).*
2. *Every single `CollectRound` terminates in $O(|M| + |E(M)|)$ graph operations (single-pass CSR BFS for $M$, BFS for $D$, iterative Tarjan SCC / 3-color DFS on $G_{\mathrm{cyc}}[D]$, linear white cleanup).*
3. *Both naive full-drain `MajorGC`($\sigma$) and 2-tier Dirty-Seed `MajorGC_CSR`($\sigma$) terminate in at most $|V(\sigma)| + 1$ rounds — and more tightly, in at most $1 + h$ rounds, where $h \in \mathbb{N}$ is the **maximum number of SCC vertices** on any directed path in the condensation DAG $\mathrm{CondDAG}(G_{\mathrm{heap}}[U(\sigma)])$ (with $h = 0$ when $U(\sigma) = \emptyset$; e.g., $1$ unreachable SCC plus $1$ live SCC has $h = 1$ and takes at most $1 + 1 = 2$ rounds).*

*Proof of (3).* Each non-terminating round $r$ satisfies $k_r = |\Gamma_r| \ge 1$, so $|V(\sigma^{(r)})| \le |V(\sigma^{(r-1)})| - |\Gamma_r| \le |V(\sigma^{(r-1)})| - 1$. Since $|V| \in \mathbb{N}$ is non-negative, at most $|V(\sigma)|$ non-empty rounds can occur, plus at most $1$ final terminating round. By Lemma 3.2 (for full-drain) and Theorem 3C's inductive invariant $\mathrm{IH}(r)$ (for Dirty-Seed CSR), every round removes **every** source SCC of $G_{\mathrm{heap}}[U]$ (and `CascadeRelease` simultaneously reclaims any directly bridged acyclic descendants), strictly reducing the maximum number of SCC vertices $h$ on any directed path in $\mathrm{CondDAG}(G_{\mathrm{heap}}[U])$ by at least $1$ per round (reaching $h = 0$ in at most $h$ non-empty rounds, followed by at most $1$ final terminating round), yielding the tighter bound $1 + h$. $\square$

### 5.5 Unified Theorem 3A (Parametric Major GC Completeness) & Theorem 3C (Dirty-Seed CSR Refinement) (`Completeness.lean`)

We prove **Major GC Completeness** unconditionally (independent of scheduling) **once** for any admissible `UpdateSurvivors` operator (instantiating uniformly for Base SSCC and Major-GC DFS-FVS), and then prove that the 2-tier Dirty-Seed CSR optimization (`run_sscc_collect_csr_rounds` / `DIRTY_CASCADE_SEEDS` / `CSR_FLAG_IN_OLD`) refines full-$W$ Major GC with exact equivalence.

**Lemma 3.1 (Source-SCC Lemma for Non-Empty Unreachable Subgraphs).**
*Let $\sigma$ satisfy $\mathrm{WF}(\sigma)$ and suppose $U(\sigma) := V_{\mathrm{arc}}(\sigma) \setminus \mathrm{Reach}(\sigma) \neq \emptyset$. Then the induced subgraph $G_{\mathrm{heap}}(\sigma)[U(\sigma)]$ contains at least one **source SCC** $K \subseteq U(\sigma)$ (an SCC with zero incoming edges from $U(\sigma) \setminus K$), and EVERY source SCC $K$ of $G_{\mathrm{heap}}(\sigma)[U(\sigma)]$ satisfies:*
1. *Zero external incoming edges or roots: $\forall x \in K,\, \deg^-_{\mathrm{root}}(x) = 0$ and $\deg^-_{V(\sigma) \setminus K}(x) = 0$;*
2. *$K$ is a **non-trivial** SCC (contains a directed cycle $C \subseteq K$);*
3. *$K \subseteq V_{\mathrm{cyc}}(\sigma)$ and $K \cap W(\sigma) \neq \emptyset$.*

*Proof.* Because $U(\sigma)$ is finite and non-empty, its condensation DAG $\mathrm{CondDAG}(G_{\mathrm{heap}}[U(\sigma)])$ is a finite non-empty DAG and therefore possesses at least one source node (an SCC $K \subseteq U(\sigma)$ with zero incoming edges from $U(\sigma) \setminus K$).
1. Fix $x \in K \subseteq U(\sigma)$. Since $x \notin \mathrm{Reach}(\sigma)$, $x$ cannot appear in $R$ ($\deg^-_{\mathrm{root}}(x) = 0$) and cannot receive any edge from $\mathrm{Reach}(\sigma)$ (otherwise $x$ would be root-reachable). Because immortal objects $V_{\mathrm{imm}}(\sigma)$ have $\mathrm{StrongSlots} = \emptyset$ by (I1), no edge can originate from $V_{\mathrm{imm}}(\sigma)$ either. Since $K$ is a source SCC of $U(\sigma)$, $x$ receives no edge from $U(\sigma) \setminus K$. As $V(\sigma) = \mathrm{Reach}(\sigma) \cup U(\sigma) \cup V_{\mathrm{imm}}(\sigma)$, $\deg^-_{V(\sigma) \setminus K}(x) = 0$.
2. Suppose for contradiction $K = \{u\}$ were trivial (no self-loop). Then $\deg^-_K(u) = 0$, so by (1), $\deg^-_{G_{\mathrm{heap}}}(u) + \deg^-_{\mathrm{root}}(u) = 0$. Since $u \in U(\sigma) \subseteq V_{\mathrm{arc}}(\sigma)$, (I1) yields $H(u).\mathrm{rc} = 0$, contradicting Live Positivity (I2). Therefore $K$ is non-trivial and contains a directed cycle $C \subseteq K$.
3. Because $K$ is strongly connected and non-trivial, every vertex $x \in K$ lies on a simple directed cycle inside $K$; by Lemma 2.0, every $x \in K$ satisfies $x \in V_{\mathrm{cyc}}(\sigma)$. Since $K$ contains a cycle $C$ and $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma), W(\sigma))$ holds by (I5), $V(C) \cap W(\sigma) \neq \emptyset$, so $K \cap W(\sigma) \neq \emptyset$. $\square$

**Lemma 3.2 (Generalized Seeded Source-SCC Progress).**
*In any collection round $\mathrm{CollectRound}_{\mathcal{U}}(\sigma, \mathrm{fullDrain}, P_{\mathrm{extra}})$ from well-formed $\sigma$ with seed set $\mathrm{Seeds} \subseteq V_{\mathrm{cyc}}(\sigma)$, **every** source SCC $K$ of $G_{\mathrm{heap}}(\sigma)[U(\sigma)]$ satisfying $K \cap \mathrm{Seeds} \neq \emptyset$ satisfies $K \subseteq M$, $\forall x \in K,\, \mathrm{trial\_rc}(x) = 0$, $K \cap D = \emptyset$, and therefore $K \subseteq \Gamma = M \setminus D$. (In particular, on any full-drain round where $\mathrm{Seeds} \supseteq W(\sigma)$, Lemma 3.1(3) ensures $K \cap \mathrm{Seeds} \neq \emptyset$ holds for **every** source SCC $K$ of $U(\sigma)$.)*

*Proof.* Pick any $u \in K \cap \mathrm{Seeds}$. By Lemma 3.1(3), $K \subseteq V_{\mathrm{cyc}}(\sigma)$. Because $K$ is strongly connected inside $G_{\mathrm{cyc}}(\sigma)$, every $x \in K$ is reachable from $u$ in $G_{\mathrm{cyc}}(\sigma)$, so $K \subseteq \mathrm{Reach}_{G_{\mathrm{cyc}}(\sigma)}(\mathrm{Seeds}) = M$.
For every $x \in K$, Lemma 3.1(1) gives $\deg^-_{\mathrm{root}}(x) = 0$ and $\deg^-_{V(\sigma) \setminus K}(x) = 0$; since $K \subseteq M$ implies $V(\sigma) \setminus M \subseteq V(\sigma) \setminus K$, we have $\deg^-_{V(\sigma) \setminus M}(x) = 0$. By Lemma 2.5(3), $\mathrm{trial\_rc}(x) = 0$, so $K \cap D_0 = \emptyset$.
Finally, suppose for contradiction some $x \in K$ belonged to $D = \mathrm{Reach}_{G_{\mathrm{cyc}}[M]}(D_0)$. Take a path $y = p_0 \to \dots \to p_\ell = x$ in $G_{\mathrm{cyc}}[M]$ with $y \in D_0$. Because $K$ has zero incoming edges from $V(\sigma) \setminus K$ (Lemma 3.1(1)), backward induction from $p_\ell = x \in K$ forces $p_{\ell-1}, \dots, p_0 \in K$, hence $y \in K \cap D_0$ — contradiction! Thus $K \cap D = \emptyset$, and since $K \subseteq M$, $K \subseteq M \setminus D = \Gamma$. $\square$

**Theorem 3A (Unified Parametric Major GC Completeness — Scheduling-Independent).**
*Let $\mathrm{UpdateSurvivors}$ be **any** admissible survivor-witness operator (Definition 5.1: $W' \subseteq D \subseteq V_{\mathrm{cyc}}(\sigma)$ and $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma)[D], W')$). For every well-formed safe-point state $\sigma$ satisfying $\mathrm{WF}(\sigma)$, executing full-drain $\mathrm{MajorGC}_{\mathcal{U}}(\sigma)$ terminates in a well-formed state $\sigma^*$ satisfying:*
$$U(\sigma^*) = \emptyset, \qquad \text{and hence} \qquad V_{\mathrm{arc}}(\sigma^*) = \mathrm{Reach}(\sigma^*) \cap V_{\mathrm{arc}}(\sigma^*).$$

*Proof.* By Theorem 5(3) and Theorem 2, $\mathrm{MajorGC}_{\mathcal{U}}(\sigma)$ terminates in a well-formed state $\sigma^*$ satisfying $\mathrm{WF}(\sigma^*)$. We analyze **both** possible termination branches of the Major GC cascade loop explicitly:

- **Branch 1 — Direct Termination with $W(\sigma^*) = \emptyset$ (covers both initial $W(\sigma) = \emptyset$ AND the $D = \emptyset$ direct-termination branch):**
  - *Subcase 1a (Initial empty witnesses)*: $W(\sigma) = \emptyset$; loop exits immediately at round 1 entry with $\sigma^* = \sigma$ and $W(\sigma^*) = \emptyset$.
  - *Subcase 1b ($D = \emptyset$ direct-termination branch)*: The last non-empty round $r$ executes from $\sigma^{(r-1)}$ with $W_0 \neq \emptyset$, marks $M \neq \emptyset$, and computes **$D = \emptyset$** (every marked vertex is white, $\Gamma = M \neq \emptyset$). By Admissibility Condition (1) ($W' \subseteq D = \emptyset$), Phase 2b necessarily returns $W' = \emptyset$, leaving $S^{\mathrm{new}}_2 = S^{\mathrm{old}}_2 = \emptyset$. Phase 3 frees $\Gamma = M$ and runs `CascadeRelease(Q_ext)`, which inserts zero witnesses (Lemma 1.1(2)). Thus $\sigma^{(r)}$ satisfies **$W(\sigma^{(r)}) = \emptyset \subseteq D = \emptyset$**. On iteration $r + 1$, Phase 0 drains $W_0 = W(\sigma^{(r)}) = \emptyset$ and terminates directly with $\sigma^* = \sigma^{(r)}$.
  - *Completeness for Branch 1*: Suppose for contradiction $U(\sigma^*) \neq \emptyset$. By Lemma 3.1(3) applied to $\mathrm{WF}(\sigma^*)$, there exists a source SCC $K \subseteq U(\sigma^*)$ with $K \cap W(\sigma^*) \neq \emptyset$ — contradicting $W(\sigma^*) = \emptyset$! (Equivalently, since $W(\sigma^*) = \emptyset$, (I5) states that $G_{\mathrm{heap}}(\sigma^*)$ itself is a DAG, contradicting the existence of the non-trivial source SCC $K$.) Hence $U(\sigma^*) = \emptyset$.

- **Branch 2 — Non-Empty Final Round Terminating with $\Gamma = M \setminus D = \emptyset$ ($W_0 \neq \emptyset$, $D = M \neq \emptyset$):**
  Let $\sigma_{\mathrm{pre}}$ be the well-formed state entering this final round, draining $W_0 = W(\sigma_{\mathrm{pre}}) \neq \emptyset$, marking $M \neq \emptyset$, rescuing $D = M \neq \emptyset$, and obtaining $\Gamma = M \setminus D = \emptyset$.
  - Because $\Gamma = \emptyset$, Phase 3 performs no deallocations and no slot mutations: $G_{\mathrm{heap}}(\sigma^*) = G_{\mathrm{heap}}(\sigma_{\mathrm{pre}})$, $R(\sigma^*) = R(\sigma_{\mathrm{pre}})$, and $U(\sigma^*) = U(\sigma_{\mathrm{pre}})$.
  - Phase 2b sets $S^{\mathrm{new}}(\sigma^*) = \emptyset$ and $S^{\mathrm{old}}(\sigma^*) = W' := \mathrm{UpdateSurvivors}(\sigma_{\mathrm{pre}}, W_0, D)$, establishing by Admissibility Condition (1) the **exact witness-set inclusion**:
    $$W(\sigma^*) = W' \subseteq D.$$
    *(Remark: Equality $W(\sigma^*) = D$ does NOT hold in general — for Base SSCC, $D$ may contain non-witness vertices reached during BFS as well as trivial-SCC witnesses $W_{\mathrm{acyc}}$ discarded in Phase 2b; for DFS-FVS, $W'$ may further shrink inside $D$ and even elect non-$W_0$ back-edge targets inside $D$. Only the exact inclusion $W(\sigma^*) \subseteq D$ is required!)*
  - *Completeness for Branch 2*: Suppose for contradiction $U(\sigma^*) \neq \emptyset$. By Lemma 3.1 applied to $\sigma^*$, there exists a source SCC $K \subseteq U(\sigma^*) = U(\sigma_{\mathrm{pre}})$ with $K \cap W(\sigma^*) \neq \emptyset$. Pick $w \in K \cap W(\sigma^*)$. Because $W(\sigma^*) \subseteq D$, we have $w \in K \cap D$, so $K \cap D \neq \emptyset$. Yet by Lemma 3.2 applied to this full-drain Major GC round on $\sigma_{\mathrm{pre}}$, every source SCC $K$ of $U(\sigma_{\mathrm{pre}})$ satisfies $K \cap D = \emptyset$ (and $K \subseteq \Gamma = \emptyset$) — contradiction! Hence $U(\sigma^*) = \emptyset$.

In both branches, $U(\sigma^*) = \emptyset$. Combining with Theorem 2(1) yields exact reclamation $V_{\mathrm{arc}}(\sigma^*) = \mathrm{Reach}(\sigma^*) \cap V_{\mathrm{arc}}(\sigma^*)$. $\square$

**Uniform Instantiation Corollary.** *By Lemma 2.5(5) and Theorem 6.2, **both** Base SSCC ($W' = W_{\mathrm{cyc}} = \{w \in W_0 \cap D \mid \text{non-trivial SCC}\}$) and Major-GC DFS-FVS (`--sscc-compress-fvs`, $W'_K \in \{F_K, W_K\}$ with $|W'_K| = \min(|F_K|, |W_K|)$) are admissible survivor operators; hence Theorems 2, 3A, 3C, and 5 hold uniformly for both without separate proofs.*

---

**Theorem 3C (Dirty-Seed Major GC Refinement Theorem — `DIRTY_CASCADE_SEEDS` + `CSR_FLAG_IN_OLD`).**
*Let $\sigma$ satisfy $\mathrm{WF}(\sigma)$, and let $\mathcal{U}$ be any admissible survivor operator (in particular, Base SSCC or Major-GC DFS-FVS in `classify_live_sccs_csr`). Then the 2-tier Dirty-Seed CSR Major GC algorithm $\mathrm{MajorGC}_{\mathrm{CSR},\mathcal{U}}(\sigma)$ (§5.1; `runtime.rs:7521-7815`, `runtime_sscc.rs:789-1026`) — which drains $W_0^{(0)} = S^{\mathrm{new}} \cup S^{\mathrm{old}}$ in Round 0 and seeds every subsequent Round $r \ge 1$ strictly from $(P_r \cap V_{\mathrm{cyc}}(\sigma^{(r)})) \cup S^{\mathrm{new}}(\sigma^{(r)})$ (`DIRTY_CASCADE_SEEDS` + `S_new`) while keeping unvisited $S^{\mathrm{old}}$ witnesses intact (`CSR_FLAG_IN_OLD`) — terminates in at most $\min(|V(\sigma)|, h) + 1$ rounds in a state $\sigma^*_{\mathrm{CSR}}$ satisfying:*
1. *(Well-Formedness & DFVS)* $\mathrm{WF}(\sigma^*_{\mathrm{CSR}})$ holds (all of I1–I6, including $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma^*_{\mathrm{CSR}}), W(\sigma^*_{\mathrm{CSR}}))$);
2. *(Exact Completeness & Reclamation Equivalence with Full-$W$ Rescanning)* $U(\sigma^*_{\mathrm{CSR}}) = \emptyset$; hence $\mathrm{MajorGC}_{\mathrm{CSR},\mathcal{U}}(\sigma)$ reclaims the **exact same object set** $U(\sigma) = V_{\mathrm{arc}}(\sigma) \setminus \mathrm{Reach}(\sigma)$ and produces the **exact same surviving heap graph, roots, reference counts, and weak control blocks** $(H^*, R^*, W_{\mathrm{CB}}^*)$ as naive full-$W$ Major GC $\mathrm{MajorGC}_{\mathcal{U}}(\sigma)$.

*Proof.* By Theorem 2, every round $r \ge 0$ preserves $\mathrm{WF}(\sigma^{(r)})$, $R(\sigma^{(r)}) = R(\sigma)$, $\mathrm{Reach}(\sigma^{(r)}) = \mathrm{Reach}(\sigma)$, and deletes only unreachable objects ($\Delta^{(r)} := V(\sigma^{(r)}) \setminus V(\sigma^{(r+1)}) = \Gamma^{(r)} \cup \Delta_{\mathrm{casc}}^{(r)} \subseteq U(\sigma^{(r)})$) without mutating slots of any surviving vertex in $V(\sigma^{(r+1)})$.

We prove by induction on round index $r \ge 1$ the **Dirty-Seed Coverage Invariant $\mathrm{IH}(r)$**:
$$\mathrm{IH}(r):\quad \text{Whenever Round } r - 1 \text{ executed Phase 3 with } \Gamma^{(r-1)} \neq \emptyset,\; \text{EVERY source SCC } K \text{ of } G_{\mathrm{heap}}(\sigma^{(r)})[U(\sigma^{(r)})] \text{ satisfies } K \cap P_r \neq \emptyset.$$

- **Step 1 (All source SCCs of $U(\sigma^{(r-1)})$ were reclaimed in Round $r - 1$)**:
  - *Base case ($r = 1$, so $r - 1 = 0$)*: Round 0 executes with `full_major_drain = true`, so $\mathrm{Seeds}^{(0)} = W(\sigma^{(0)})$. By Lemma 3.1(3) and Generalized Lemma 3.2, every source SCC $K'$ of $U(\sigma^{(0)})$ satisfies $K' \cap W(\sigma^{(0)}) \neq \emptyset$ and therefore $K' \subseteq \Gamma^{(0)} \subseteq \Delta^{(0)}$.
  - *Inductive step ($r \ge 2$, assuming $\mathrm{IH}(r - 1)$)*: By $\mathrm{IH}(r - 1)$, every source SCC $K'$ of $U(\sigma^{(r-1)})$ satisfies $K' \cap P_{r-1} \neq \emptyset$; since $P_{r-1} \subseteq V_{\mathrm{cyc}}(\sigma^{(r-1)})$ gives $P_{r-1} \subseteq \mathrm{Seeds}^{(r-1)}$, Generalized Lemma 3.2 forces $K' \subseteq \Gamma^{(r-1)} \subseteq \Delta^{(r-1)}$.

- **Step 2 (Every source SCC $K$ of $U(\sigma^{(r)})$ received an edge from a vertex freed in Round $r - 1$)**:
  Let $K \subseteq U(\sigma^{(r)})$ be any source SCC of $G_{\mathrm{heap}}(\sigma^{(r)})[U(\sigma^{(r)})]$. Because $V(\sigma^{(r)}) = V(\sigma^{(r-1)}) \setminus \Delta^{(r-1)}$ and $U(\sigma^{(r)}) = U(\sigma^{(r-1)}) \setminus \Delta^{(r-1)}$, all vertices and edges of $K$ already existed in $G_{\mathrm{heap}}(\sigma^{(r-1)})[U(\sigma^{(r-1)})]$, and $K \cap \Delta^{(r-1)} = \emptyset$.
  Suppose for contradiction that in state $\sigma^{(r-1)}$, every vertex $x \in K$ had $\deg^-_{V(\sigma^{(r-1)}) \setminus K}(x) = 0$. Since $K$ is strongly connected in $G_{\mathrm{heap}}(\sigma^{(r-1)})$ and receives zero incoming edges from outside $K$, no larger SCC of $U(\sigma^{(r-1)})$ can properly contain $K$ (any walk leaving $K$ can never re-enter $K$). Thus $K$ itself was already a source SCC of $U(\sigma^{(r-1)})$ — so by Step 1, $K \subseteq \Gamma^{(r-1)} \subseteq \Delta^{(r-1)}$, contradicting $K \cap \Delta^{(r-1)} = \emptyset$!
  Hence there exists at least one strong edge $(p, s, u) \in E_{\mathrm{heap}}(\sigma^{(r-1)})$ with $p \in V(\sigma^{(r-1)}) \setminus K$ and $u \in K$. Because $K$ is a source SCC of $U(\sigma^{(r)})$, Lemma 3.1(1) yields $\deg^-_{V(\sigma^{(r)}) \setminus K}(u) = 0$, so $(p, s, u) \notin E_{\mathrm{heap}}(\sigma^{(r)})$. Since Phase 3 never alters slots of surviving vertices in $V(\sigma^{(r)})$, we MUST have **$p \in \Delta^{(r-1)} = \Gamma^{(r-1)} \cup \Delta_{\mathrm{casc}}^{(r-1)}$**.

- **Step 3 (Instrumented Phase 3 / `CascadeRelease` records $u \in P_r$)**:
  - If $p \in \Gamma^{(r-1)}$: since $u \in K \subseteq V_{\mathrm{arc}}(\sigma^{(r-1)}) \setminus \Gamma^{(r-1)}$, Phase 3 Step 3 (`unlink_white_node_slots`) pushes $u$ into $Q_{\mathrm{ext}}^{(r-1)}$.
  - If $p \in \Delta_{\mathrm{casc}}^{(r-1)}$: when `CascadeRelease`($Q_{\mathrm{ext}}^{(r-1)}$) decrements $p$ to $\mathrm{rc} = 0$, Step 3(c) pushes every strong ARC child of $p$ — including $u$ — onto worklist $Q$.
  In both cases, $u \in K$ is popped and decremented during Round $r - 1$'s Instrumented `CascadeRelease`($Q_{\mathrm{ext}}^{(r-1)}$). Because $u \in K \subseteq V(\sigma^{(r)})$ survives Round $r - 1$, every decrement of $u$ leaves $\mathrm{rc}_{\mathrm{after}} \ge 1$; and by Lemma 3.1(3) applied to $\sigma^{(r)}$, $u \in K \subseteq V_{\mathrm{cyc}}(\sigma^{(r)})$ (`is_cycle_capable_node(u) == true`). Thus `note_cascade_surviving_dec` inserts $u$ into `DIRTY_CASCADE_SEEDS`, and since $u$ is never freed in Round $r - 1$, `note_cascade_node_freed` never deletes $u$. Therefore **$u \in K \cap P_r$**, proving $\mathrm{IH}(r)$!

- **Step 4 (Exact Completeness across all termination exits of `MajorGC_CSR`)**:
  - *Exit at Round 0 ($W(\sigma^{(0)}) = \emptyset$ or $\Gamma^{(0)} = \emptyset$)*: Identical to Branches 1 and 2 of Theorem 3A, yielding $U(\sigma^*_{\mathrm{CSR}}) = \emptyset$.
  - *Exit via Tier-1 short-circuit after Round $r - 1$ ($r \ge 1$, $P_r = \emptyset \land S^{\mathrm{new}}(\sigma^{(r)}) = \emptyset$)*: If $U(\sigma^{(r)}) \neq \emptyset$, Lemma 3.1 yields a source SCC $K \subseteq U(\sigma^{(r)})$, and $\mathrm{IH}(r)$ yields $K \cap P_r \neq \emptyset$, contradicting $P_r = \emptyset$! Hence $U(\sigma^*_{\mathrm{CSR}}) = \emptyset$.
  - *Exit at Round $r \ge 1$ with $\mathrm{Seeds}^{(r)} = \emptyset$ or $\Gamma^{(r)} = \emptyset$*: If $U(\sigma^{(r)}) \neq \emptyset$, Lemma 3.1 and $\mathrm{IH}(r)$ yield a source SCC $K \subseteq U(\sigma^{(r)})$ with $K \cap P_r \neq \emptyset$, so $K \cap \mathrm{Seeds}^{(r)} \neq \emptyset$ (ruling out $\mathrm{Seeds}^{(r)} = \emptyset$) and Generalized Lemma 3.2 forces $K \subseteq \Gamma^{(r)} \neq \emptyset$ (ruling out $\Gamma^{(r)} = \emptyset$)! Hence $U(\sigma^*_{\mathrm{CSR}}) = \emptyset$.

Finally, by Step 1 and $\mathrm{IH}(r)$, every non-terminating round strictly shrinks the condensation DAG path height $h$ by $\ge 1$, giving termination in $\le \min(|V(\sigma)|, h) + 1$ rounds. Because both $\mathrm{MajorGC}_{\mathrm{CSR},\mathcal{U}}(\sigma)$ and $\mathrm{MajorGC}_{\mathcal{U}}(\sigma)$ preserve $\mathrm{Reach}(\sigma)$ (Theorem 2) and finish with $U(\sigma^*) = \emptyset$, both reclaim the exact same unreachable set $U(\sigma)$ and leave the exact same live heap $(H^*, R^*, W_{\mathrm{CB}}^*)$. $\square$

> **Tier-3 Runtime Cross-Check Assertion (`TALQOR_SSCC_VERIFY_FULL_RESCAN`):**
> To empirically validate the Rust CSR implementation of Theorem 3C against subtle implementation bugs (e.g., a missed `note_cascade_surviving_dec` tag branch or stale `CSR_FLAG_IN_OLD` bit), the runtime provides the debug/Oracle verification toggle `TALQOR_SSCC_VERIFY_FULL_RESCAN=1`. Immediately after `run_sscc_collect_csr_rounds` finishes any Major GC (`is_major == true`), when enabled, the runtime performs an independent, **non-mutating** Phase 1 + Phase 2 trial-RC and rescue pass seeded from **all** surviving witnesses $S^{\mathrm{new}}(\sigma^*) \cup S^{\mathrm{old}}(\sigma^*)$ (without modifying witness sets, `inWitness`/`inOld` header bits, or `alloc_ctr`) and asserts:
> $$\mathrm{reclaimed\_extra} \;=\; |\Gamma_{\mathrm{verify}}| \;=\; 0.$$
> Any nonzero $\mathrm{reclaimed\_extra}$ aborts immediately as a Theorem 3C refinement violation.

### 5.6 Theorem 3B — Automatic Scheduling Liveness & Exact Boundary Analysis (Phase 5A Tightening)

**Strict Separation Principle.** Theorem 3A (**Major GC Completeness**) and Theorem 3C (**Dirty-Seed Refinement**) are deterministic safety/functional properties of `MajorGC` holding unconditionally on every well-formed state. By contrast, **Automatic Scheduling Liveness** — whether an unreachable object $o \in U(\sigma_{t_0})$ is eventually reclaimed automatically without an explicit `gc_collect()` call — is a **temporal property** depending on the runtime's amortized scheduling policy and mutator fairness.

**Exact Allocation-Counter & Trigger Mechanics (`runtime_sscc.rs:57-103, 299-355`):**
Let $T_{\min} := 4096$ and $L(\sigma) := |V_{\mathrm{cyc}}(\sigma)|$ (count of live cycle-capable objects, `LIVE_CYCLE_CAPABLE_OBJECTS`):
$$T_{\mathrm{minor}}(L) := \max\bigl(T_{\min},\; \lfloor L / 2 \rfloor\bigr), \qquad T_{\mathrm{major}}(|S^{\mathrm{old}}|, L) := \max\bigl(T_{\min},\; 2 \cdot |S^{\mathrm{old}}|,\; \lfloor L / 2 \rfloor\bigr).$$
1. **Strict definition of $k$ (cycle-capable object allocation events)**: Throughout this section, $k \in \mathbb{N}$ counts **strictly cycle-capable object allocation events** — transitions $\mathrm{Alloc}(t)$ with $\mathrm{MayCycle}(t) = \mathrm{true}$ (calling `inc_live_cycle_capable()` / `note_cycle_alloc_needs_major()`). Leaf and non-cycle-capable allocations (`MayCycle(t) = false`: strings, vectors, tensors, scalar `list[int]`/`list[float]`/`list[bool]`, trivial-SCC wrapper classes with `META_MAY_CYCLE == 0`) do **not** increment $L(\sigma)$ and do **not** increment $\mathrm{alloc\_ctr}$, and are strictly **excluded** from $k$.
2. **Initial empty-$S^{\mathrm{old}}$ suppression & first promotion**: While $S^{\mathrm{old}}(\sigma) = \emptyset$, `note_cycle_alloc_needs_major` returns `false` immediately **without incrementing $\mathrm{alloc\_ctr}$** (so $\mathrm{alloc\_ctr} = 0$ regardless of how many cycle-capable allocations occur prior to the first promotion). Promotion from $S^{\mathrm{new}}$ into $S^{\mathrm{old}}$ first occurs when `MinorGC` fires at the safe point after $\mu_5$ (`|S_new| >= T_minor(L)`) and retains at least one non-trivial-SCC live witness in $S^{\mathrm{old}}$ (or when a `MajorGC` leaves a live cyclic witness in $S^{\mathrm{old}}$ with $\mathrm{alloc\_ctr} = 0$).
3. **Exact reset-to-0 conditions for $\mathrm{alloc\_ctr}$**: $\mathrm{alloc\_ctr}$ is reset to $0$ in **exactly two** places:
   - At the entry of every `MajorGC` (`drain_major()` sets $\mathrm{alloc\_ctr} \leftarrow 0$);
   - Whenever `remove_any()` removes the **last** element of $S^{\mathrm{old}}$ (`old_len == 0` during ARC `CascadeRelease` or `MinorGC` Phase 3 white unlinking; `runtime_sscc.rs:308-310`), resetting $\mathrm{alloc\_ctr} \leftarrow 0$.
4. **Exact `>=` trigger threshold (inclusive equality branch)**: At the safe point following each cycle-capable allocation event (`Alloc(t)` with $\mathrm{MayCycle}(t) = \mathrm{true}$) while $|S^{\mathrm{old}}| > 0$:
   $$\mathrm{alloc\_ctr} \leftarrow \mathrm{alloc\_ctr} + 1; \qquad \text{fire } \mathrm{MajorGC} \iff \mathrm{alloc\_ctr} \ge \max\bigl(4096,\; 2 \cdot |S^{\mathrm{old}}|,\; \lfloor L / 2 \rfloor\bigr).$$
   *(The comparison is inclusive `>=`, so exact equality $\mathrm{alloc\_ctr} = T_{\mathrm{major}}(|S^{\mathrm{old}}|, L)$ triggers `MajorGC` immediately at that safe point; `MinorGC` likewise triggers on inclusive $|S^{\mathrm{new}}| \ge \max(4096, \lfloor L/2 \rfloor)$.)*

**Four Explicit Non-Liveness Boundary Counterexamples (When Fairness Fails):**
Under automatic scheduling alone (no explicit `gc_collect()`), $\mathrm{Unreachable}(o) \implies \Diamond \mathrm{Reclaimed}(o)$ does **NOT** hold unconditionally; all four boundary regimes below are genuine non-liveness counterexamples:

1. **Boundary 1 — Small $S^{\mathrm{new}}$ Quiescence ($1 \le |S^{\mathrm{new}}| < T_{\mathrm{minor}}(L)$ and $S^{\mathrm{old}} = \emptyset$)**:
   Suppose an unreachable cycle $C$ has its witness(es) solely in $S^{\mathrm{new}}$ with $|S^{\mathrm{new}}| < 4096$, while $S^{\mathrm{old}} = \emptyset$. Because `note_cycle_alloc_needs_major` returns `false` immediately whenever $S^{\mathrm{old}} = \emptyset$, if the mutator subsequently performs **only** `Alloc` (even infinitely many cycle-capable allocations!), pure reads, scalar work, or statically barrier-elided stores (`FreshDisjoint`/`DiffScc`/`LeafVal`), neither `MinorGC` nor `MajorGC` ever triggers automatically, and $C$ persists until either $|S^{\mathrm{new}}|$ reaches $T_{\mathrm{minor}}(L)$ or `gc_collect()` is called.
2. **Boundary 2 — Leaf-Only / Non-Cycle Allocations While $|S^{\mathrm{old}}| > 0$**:
   Suppose an unreachable cycle $C$ has a witness in $S^{\mathrm{old}}$ ($|S^{\mathrm{old}}| > 0$), and the mutator thereafter performs **only leaf / non-cycle-capable allocations** ($\mathrm{MayCycle}(t) = \mathrm{false}$) or pure computation. Because $k$ counts only cycle-capable allocations, $\mathrm{alloc\_ctr}$ never increments ($k = 0$) and `MajorGC` never fires automatically.
3. **Boundary 3 — Unbounded $|S^{\mathrm{old}}|$ Growth at Rate $\ge \frac{1}{2}$ per Cycle-Capable Allocation**:
   Suppose at cycle-capable allocation $k = 1, 2, \dots$ the mutator allocates a cycle-capable node $a_k$, creates a live self-loop $a_k.\mathrm{next} = a_k$, and keeps all $a_k$ rooted, while one earlier unreachable cycle sits in $S^{\mathrm{old}}$. Each time `MinorGC` fires at $|S^{\mathrm{new}}| = \max(4096, \lfloor L/2 \rfloor)$, all new live self-loops promote to $S^{\mathrm{old}}$, keeping $|S^{\mathrm{old}}| \ge L / 2$ so that $2 \cdot |S^{\mathrm{old}}| \ge L$. Because $\mathrm{alloc\_ctr}$ grows at slope $1$ per cycle-capable allocation ($\mathrm{alloc\_ctr} \le L - 4096 < L$) while $T_{\mathrm{major}} \ge 2|S^{\mathrm{old}}|$ grows at slope $2r \ge 1$ whenever witness promotion rate $r \ge \frac{1}{2}$, $\mathrm{alloc\_ctr}$ **never catches up** to $T_{\mathrm{major}}$ and automatic `MajorGC` never fires!
4. **Boundary 4 — Weak-Reference Resurrection (`WeakUpgrade`) of Strongly-Unreachable Cycles**:
   If a live `WeakControlBlock` reachable from $R$ targets a node $x \in U(\sigma_{t_0})$ lying on an unreachable strong cycle (whose $H(x).\mathrm{rc} \ge 1$ has not yet been reclaimed by `MajorGC`), executing `WeakUpgrade` (`talqor_weak_load`) before `MajorGC` increments $H(x).\mathrm{rc}$ and inserts $x$ into $R$, **resurrecting** $x$ (and every node reachable from $x$, including $o$) back into $\mathrm{Reach}(\sigma)$!
   *(Also note that `MinorGC` alone does not guarantee reclaiming cycles anchored by an $S^{\mathrm{old}}$ witness or downstream of a non-`MayCycle` acyclic bridge $C_1 \to T \to C_2$: Round 1 of `MinorGC` reclaims $C_1$, promotes $C_2$'s witness to $S^{\mathrm{old}}$, then frees $T$, deferring $C_2$ to the next `MajorGC`.)*

**Definition 5.2 (Persistently Strongly Unreachable Object).**
In an execution trace $\sigma_0 \to \sigma_1 \to \dots$, an object $o \in U(\sigma_{t_0})$ is **persistently strongly unreachable** from $t_0$ iff for every step $t \ge t_0$ at which $o$ remains allocated ($o \in V(\sigma_t)$), we have $o \in U(\sigma_t)$ — equivalently, no `WeakUpgrade` ever resurrects any ancestor $x \in U_o(\sigma_t) := \{x \in U(\sigma_t) \mid x \to^*_{G_{\mathrm{heap}}(\sigma_t)} o\}$ back into $\mathrm{Reach}(\sigma_t)$.

**Theorem 3B (Automatic Scheduling Liveness for Persistently Strongly Unreachable Objects).**
*Let $\sigma_0 \to \sigma_1 \to \dots$ be an infinite execution trace under Talqor's generational policy (under either Base SSCC or Major-GC DFS-FVS, naive full-drain or 2-tier Dirty-Seed CSR), and let $o \in U(\sigma_{t_0})$. Suppose the trace satisfies the following three fairness assumptions for all $t \ge t_0$:*
- **(F1 — Sub-Critical Live-Witness Growth in Cycle-Capable Allocations)**: There exist constants $M_{\mathrm{old}} \ge 0$ and $\rho \in [0, \frac{1}{2})$ such that across any Major-GC-free suffix starting at a step $t_1 \ge t_0$ with $|S^{\mathrm{old}}(\sigma_{t_1})| \ge 1$, after $k \in \mathbb{N}$ **cycle-capable object allocation events** ($\mathrm{Alloc}(t)$ with $\mathrm{MayCycle}(t) = \mathrm{true}$) since $t_1$, $|S^{\mathrm{old}}(\sigma_t)| \le M_{\mathrm{old}} + \rho \cdot k$ (automatically satisfied whenever $|V_{\mathrm{cyc}}|$ or $|S^{\mathrm{old}}|$ is bounded).
- **(F2 — Cycle-Capable Allocation Fairness)**: Whenever $|S^{\mathrm{old}}(\sigma_t)| > 0$ persists without a `MajorGC`, infinitely many **cycle-capable** object allocation events (`MayCycle(t) = true`) occur.
- **(F3 — Small-$S^{\mathrm{new}}$ Automatic Promotion Fairness)**: Whenever $S^{\mathrm{old}}(\sigma_t) = \emptyset$ and $S^{\mathrm{new}}(\sigma_t) \neq \emptyset$, eventually $|S^{\mathrm{new}}|$ reaches $T_{\mathrm{minor}}(L)$ (via unproved stores, triggering automatic `MinorGC` and first promotion into $S^{\mathrm{old}}$).

*Then every **persistently strongly unreachable** object $o \in U(\sigma_{t_0})$ is eventually reclaimed automatically:*
$$\bigl(\forall t \ge t_0,\; o \in V(\sigma_t) \implies o \in U(\sigma_t)\bigr) \;\implies\; \Diamond\,\mathrm{Reclaimed}(o).$$
*Equivalently (dropping the persistence premise), for every $o \in U(\sigma_{t_0})$ under (F1)–(F3),*
$$\mathrm{Unreachable}(o) \;\implies\; \Diamond\bigl(\mathrm{Reclaimed}(o) \;\lor\; \mathrm{WeakResurrected}(o)\bigr),$$
*where $\mathrm{WeakResurrected}(o)$ holds at step $t \ge t_0$ iff $o \in \mathrm{Reach}(\sigma_t)$ (which can occur ONLY via a `WeakUpgrade` targeting an ancestor of $o$ in $U_o$).*

*Proof.* Assume $o \in U(\sigma_{t_0})$ is persistently strongly unreachable and never reclaimed by `CascadeRelease` or `MinorGC` (so $o \in U(\sigma_t)$ for all $t \ge t_0$). Define the finite ancestor set $U_o(\sigma_t) := \{x \in U(\sigma_t) \mid x \to^*_{G_{\mathrm{heap}}(\sigma_t)} o\}$. Because $o$ is persistently strongly unreachable, no `WeakUpgrade` ever resurrects any node in $U_o$ (otherwise $o$ itself would enter $\mathrm{Reach}(\sigma_t)$), so no mutator step can obtain a reference to, mutate, add edges to, or ARC-drop any vertex in $U_o$. Thus $U_o(\sigma_t)$ is monotonically non-increasing (shrinking only when a `MinorGC` reclaims a subset of $U_o$); since $|U_o(\sigma_{t_0})| < \infty$, there exists $t^* \ge t_0$ after which $U_o(\sigma_t) = U_o(\sigma_{t^*})$ is constant (no further `MinorGC` reclaims any vertex of $U_o$). Because $o \in U_o(\sigma_{t^*})$ and $U_o$ is closed under predecessors in $U$, any source SCC $K$ of $G_{\mathrm{heap}}[U_o(\sigma_{t^*})]$ is also a source SCC of $G_{\mathrm{heap}}[U(\sigma_{t^*})]$, so by Lemma 3.1(3), $K \cap W(\sigma_t) \neq \emptyset$ for all $t \ge t^*$.

- **Step 1 (Establishing a persistent $|S^{\mathrm{old}}| \ge 1$ suffix with exact initial offset $\mathrm{alloc\_ctr}_1$)**: Suppose no `MajorGC` has yet fired; we split exhaustively over whether $S^{\mathrm{old}}$ ever empties at or after $t^*$:
  - *Case 1a (Never empties)*: $|S^{\mathrm{old}}(\sigma_t)| \ge 1$ holds for **every** $t \ge t^*$ prior to `MajorGC`. Set $t_1 := t^*$ and record the pre-existing counter offset $\mathrm{alloc\_ctr}_1 := \mathrm{alloc\_ctr}(\sigma_{t_1}) \ge 0$.
  - *Case 1b (First empty step & automatic first promotion)*: There exists a **first** step $t' \ge t^*$ prior to `MajorGC` at which $S^{\mathrm{old}}(\sigma_{t'}) = \emptyset$ (covering both $S^{\mathrm{old}}(\sigma_{t^*}) = \emptyset$ directly and the case where an unrelated cycle keeping $S^{\mathrm{old}}$ non-empty at $t^*$ is removed via `remove_any()`, which resets $\mathrm{alloc\_ctr}$ to $0$). At step $t'$, since $K \cap W(\sigma_{t'}) \neq \emptyset$ and $S^{\mathrm{old}}(\sigma_{t'}) = \emptyset$, we have $K \cap S^{\mathrm{new}}(\sigma_{t'}) \neq \emptyset$, so $S^{\mathrm{new}}(\sigma_{t'}) \neq \emptyset$. By **(F3)**, eventually $|S^{\mathrm{new}}|$ reaches $T_{\mathrm{minor}}(L)$ and an automatic `MinorGC` fires at some $t_1 > t'$. Immediately after that `MinorGC` at $t_1$, $S^{\mathrm{new}}(\sigma_{t_1}) = \emptyset$ while $K$ survived unchanged ($t_1 > t' \ge t^*$), so $K$ is promoted into $S^{\mathrm{old}}$ with $K \cap S^{\mathrm{old}}(\sigma_{t_1}) = K \cap W(\sigma_{t_1}) \neq \emptyset$ and initial counter offset $\mathrm{alloc\_ctr}_1 := \mathrm{alloc\_ctr}(\sigma_{t_1}) = 0$. Because no node of $K$ can be mutated, ARC-freed, or reclaimed by any subsequent `MinorGC` ($t \ge t_1 > t^*$), every witness in $K \cap S^{\mathrm{old}}(\sigma_{t_1})$ remains in $S^{\mathrm{old}}$ continuously until `MajorGC` fires! Thus $|S^{\mathrm{old}}(\sigma_t)| \ge 1$ holds for **all** $t \ge t_1$ prior to `MajorGC`.

- **Step 2 (Exact `>=` Threshold Firing After Finite Cycle-Capable Allocations $k^*$)**:
  In both Case 1a and Case 1b, $|S^{\mathrm{old}}(\sigma_t)| \ge 1$ holds continuously for every $t \ge t_1$ prior to `MajorGC`, so **neither reset-to-0 condition** (`drain_major()` nor `remove_any()` reaching `old_len == 0`) ever fires before `MajorGC`. Let $L_1 := L(\sigma_{t_1})$ and $\mathrm{alloc\_ctr}_1 := \mathrm{alloc\_ctr}(\sigma_{t_1}) \ge 0$. By **(F2)**, infinitely many cycle-capable object allocation events (`Alloc(t)` with $\mathrm{MayCycle}(t) = \mathrm{true}$) occur if `MajorGC` never fires. Let $t(k) > t_1$ denote the safe point of the $k$-th cycle-capable allocation event after $t_1$ ($k \ge 1$). Assuming no `MajorGC` fired prior to $t(k)$:
  - **Exact counter value**: Every cycle-capable allocation after $t_1$ increments $\mathrm{alloc\_ctr}$ by $+1$ (and leaf allocations leave it unchanged), so
    $$\mathrm{alloc\_ctr}(\sigma_{t(k)}) = \mathrm{alloc\_ctr}_1 + k.$$
  - **Live cycle-capable count bound**: Only cycle-capable allocations increase $L(\sigma)$ (by $+1$ each; deallocations only decrease $L$), so $L(\sigma_{t(k)}) \le L_1 + k$, yielding
    $$\left\lfloor \frac{L(\sigma_{t(k)})}{2} \right\rfloor \le \frac{L_1 + k}{2}.$$
  - **Old-witness threshold bound**: By **(F1)**, $2 \cdot |S^{\mathrm{old}}(\sigma_{t(k)})| \le 2 M_{\mathrm{old}} + 2\rho \cdot k$ with $1 - 2\rho > 0$.

  Define the explicit positive integer allocation budget (requiring $k^* \ge 1$ so $t(k^*)$ is a genuine cycle-capable allocation trigger point, even if $\mathrm{alloc\_ctr}_1$ was already large in Case 1a):
  $$k^* := \max\!\left(1,\; T_{\min} - \mathrm{alloc\_ctr}_1,\; L_1 - 2\mathrm{alloc\_ctr}_1,\; \left\lceil \frac{2 M_{\mathrm{old}} - \mathrm{alloc\_ctr}_1}{1 - 2\rho} \right\rceil\right) \;\le\; \max\!\left(T_{\min},\; L_1,\; \left\lceil \frac{2 M_{\mathrm{old}}}{1 - 2\rho} \right\rceil\right).$$
  At $k = k^*$ (step $t(k^*)$, which exists in finite time by **(F2)**), each of the three inequalities holds **with inclusive `>=`** (including exact equality):
  1. $\mathrm{alloc\_ctr}_1 + k^* \ge T_{\min} = 4096$;
  2. $\mathrm{alloc\_ctr}_1 + k^* \ge \frac{L_1 + k^*}{2} \ge \lfloor L(\sigma_{t(k^*)}) / 2 \rfloor$ (since $k^* \ge L_1 - 2\mathrm{alloc\_ctr}_1 \iff 2\mathrm{alloc\_ctr}_1 + 2k^* \ge L_1 + k^*$);
  3. $\mathrm{alloc\_ctr}_1 + k^* \ge 2 M_{\mathrm{old}} + 2\rho k^* \ge 2 |S^{\mathrm{old}}(\sigma_{t(k^*)})|$ (since $(1 - 2\rho) k^* \ge 2 M_{\mathrm{old}} - \mathrm{alloc\_ctr}_1$).

  Therefore, at or before step $t(k^*)$, the inclusive trigger condition $\mathrm{alloc\_ctr} \ge \max(4096, 2|S^{\mathrm{old}}|, \lfloor L/2 \rfloor) = T_{\mathrm{major}}(|S^{\mathrm{old}}|, L)$ holds, forcing automatic `MajorGC` to execute at some finite step $t_2 \le t(k^*)$. By Theorem 3A (or Theorem 3C for 2-tier Dirty-Seed CSR), $U(\sigma_{t_2}) = \emptyset$, contradicting $o \in U(\sigma_{t_2})$. $\square$

**Remark 5.1 (Quiescence Fallback via Explicit `gc_collect()` / `MajorGC`).**
Theorem 3B states a **purely automatic** scheduling-liveness guarantee requiring neither explicit collection calls nor manual hints. If a program enters quiescence — violating automatic fairness **(F2)** (no further cycle-capable allocations while $|S^{\mathrm{old}}| > 0$) or **(F3)** ($1 \le |S^{\mathrm{new}}| < T_{\mathrm{minor}}(L)$ with $S^{\mathrm{old}} = \emptyset$, as in Boundaries 1–2 above) — automatic reclamation is not guaranteed; however, invoking an explicit `gc_collect()` (`MajorGC`) deterministically reclaims all unreachable cycles ($U(\sigma^*) = \emptyset$) by **Theorem 3A** (full-drain) or **Theorem 3C** (2-tier Dirty-Seed CSR).

---

## 6. Witness Compression: Major-GC DFS-FVS vs. Experimental Single-Rep Failure (`Compression.lean`)

### 6.1 Optional Major-GC Safe DFS-FVS Compression (`--sscc-compress-fvs`)

Theorem 4 proves that without overwrite guards, any deletion-robust witness set MUST be a DFVS of $G_{\mathrm{heap}}$. Optional **`--sscc-compress-fvs`** (evaluated independently in Milestone 4.0e Configuration E) shrinks $S^{\mathrm{old}}$ strictly **within the space of valid DFVSs** during **Major GC only**, requiring **zero overwrite guards** and **zero extra header bits**.

**Algorithm (Major GC Phase 2b Instantiation when `--sscc-compress-fvs` is enabled — `runtime_sscc.rs:789-950`):**
During a **Major GC** round (`isMajor == true`, covering both Round 0 full drain where $S^{\mathrm{old}}_1 = \emptyset$ and Dirty-Seed CSR Round $r \ge 1$ where visited $S^{\mathrm{old}}_1$ nodes carry `CSR_FLAG_IN_OLD`):
1. Run iterative Tarjan SCC over $G_{\mathrm{cyc}}(\sigma)[D]$ while maintaining an **explicit 3-color DFS active-path vector** `in_active_stack: Vec<u8>` (`1` iff vertex $v$ is currently on the DFS recursion `call_stack`, i.e., **Gray**; `0` when unvisited [**White**] or popped from `call_stack` [**Black**]).
   > **Critical Implementation Precision (`runtime_sscc.rs:808-878`)**: 3-color DFS **Gray** MUST be tracked via `in_active_stack[v]` (active recursion path), **NOT** Tarjan's `on_stack[v]` (which remains `1` for already-finished vertices still waiting on `tarjan_stack` and thus includes intra-SCC cross-edges!). While using `on_stack[v]` would still be a superset of back-edges (sound), only `in_active_stack[v]` yields exact 3-color DFS back-edge targets.
2. Whenever the DFS explores an edge $(u, v) \in E(G_{\mathrm{cyc}}[D])$ where `in_active_stack[v] != 0` (including self-loops $u = v$), mark $v$ as a **DFS back-edge target** (`is_fvs_target[v] = 1`). Let $F_{\mathrm{global}} := \{v \in D \mid \text{is\_fvs\_target}[v] \neq 0\}$.
3. For each SCC $K$ emitted by Tarjan on $G_{\mathrm{cyc}}(\sigma)[D]$:
   - If $K$ is **trivial**: discard any drained $w \in W_0 \cap K$ (keeping any undrained $S^{\mathrm{old}}_1 \cap K$ untouched on CSR Round $r \ge 1$).
   - If $K$ is **non-trivial**: let $W_K := (W_0 \cup S^{\mathrm{old}}_1) \cap K$ (`CSR_FLAG_DRAINED | CSR_FLAG_IN_OLD`) and $F_K := F_{\mathrm{global}} \cap K$. Choose monotonically:
     $$W'_K := \begin{cases} F_K & \text{if } 0 < |F_K| < |W_K|, \\ W_K & \text{otherwise.} \end{cases}$$
   - Update $S^{\mathrm{old}}$ on $K$ to match $W'_K$: promote $W'_K \setminus S^{\mathrm{old}}_1$ (`promote_to_old`, setting `inWitness = inOld = true`, including newly elected back-edge targets $w \in F_K \setminus W_K$), remove $(S^{\mathrm{old}}_1 \cap K) \setminus W'_K$ (`remove_from_old`, clearing `inWitness = inOld = false`), and leave displaced drained witnesses $(W_0 \cap K) \setminus W'_K$ unbuffered (pruned from `WitnessDiagRegistry` when `--sscc-diag-cycles` is active).
4. On **Minor GC** (`isMajor == false`), `--sscc-compress-fvs` is inactive and falls back to exact Base SSCC Phase 2b (zero cross-generation mutation of undrained `S_OLD`).

**Lemma 6.1 (3-Color DFS Finish-Time / Back-Edge DFVS Lemma).**
*Let $\mathcal{F}$ be any complete 3-color DFS forest of a finite directed graph $H = (V_H, E_H)$ with finish-time bijection $f : V_H \to \{1, \dots, |V_H|\}$, and let $B_{\mathcal{F}} := \{(u, v) \in E_H \mid v \text{ is Gray when } (u, v) \text{ is explored}\}$ be the set of back-edges. Define the back-edge target set $F_{\mathrm{tgt}} := \{v \in V_H \mid \exists u,\, (u, v) \in B_{\mathcal{F}}\}$ (and symmetrically $F_{\mathrm{src}} := \{u \in V_H \mid \exists v,\, (u, v) \in B_{\mathcal{F}}\}$). Then:*
1. *Every non-back-edge $(x, y) \in E_H \setminus B_{\mathcal{F}}$ satisfies $f(x) > f(y)$.*
2. *Both $\mathrm{IsDFVS}(H, F_{\mathrm{tgt}})$ and $\mathrm{IsDFVS}(H, F_{\mathrm{src}})$ hold.*
3. *For every back-edge $(u, v) \in B_{\mathcal{F}}$, $u$ and $v$ lie in the same non-trivial SCC of $H$. Hence for every non-trivial SCC $K$ of $H$, $F_K := F_{\mathrm{tgt}} \cap K$ satisfies $\mathrm{IsDFVS}(H[K], F_K)$.*

*Proof.*
1. When edge $(x, y)$ is explored while $x$ is Gray (`in_active_stack[x] != 0`), consider $y$'s color:
   - *White (tree edge)*: $y$ is pushed onto `call_stack` above $x$, so $y$ finishes before $x$: $f(y) < f(x)$.
   - *Black (forward or cross edge)*: $y$ was already popped from `call_stack` before $x$ finishes, so $f(y) < f(x)$.
   - *Gray (back edge)*: $(x, y) \in B_{\mathcal{F}}$ (excluded from $E_H \setminus B_{\mathcal{F}}$).
2. Let $C = (v_0, \dots, v_{m-1})$ ($m \ge 1$) be any directed cycle in $H$. If $E(C) \cap B_{\mathcal{F}} = \emptyset$, then by (1) we obtain $f(v_0) > f(v_1) > \dots > f(v_{m-1}) > f(v_0)$, a contradiction! Hence $C$ contains at least one back-edge $(u, v) \in E(C) \cap B_{\mathcal{F}}$, so $v \in V(C) \cap F_{\mathrm{tgt}}$ and $u \in V(C) \cap F_{\mathrm{src}}$.
3. If $(u, v) \in B_{\mathcal{F}}$, then $v$ is an ancestor of $u$ on `call_stack` (or $v = u$), so $v \to^*_H u$ and $(u, v) \in E_H$; thus $u$ and $v$ are mutually reachable via a non-empty closed walk and lie in the same non-trivial SCC $K$. For any cycle $C \subseteq K$, its back-edge $(u, v)$ from (2) satisfies $v \in V(C) \cap F_{\mathrm{tgt}} \subseteq K \cap F_{\mathrm{tgt}} = F_K$. $\square$

**Theorem 6.2 (Admissibility, Monotonicity & Uniform Soundness/Completeness of Major-GC DFS-FVS).**
*Major-GC DFS-FVS compression (`--sscc-compress-fvs`):*
1. *Defines an **admissible survivor-witness operator** (Definition 5.1): $W'_{\mathrm{surv,fvs}} \subseteq D \subseteq V_{\mathrm{cyc}}(\sigma)$ and $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma)[D], W'_{\mathrm{surv,fvs}})$, with **zero overwrite guards**;*
2. *Satisfies monotonic witness-set non-increase $|W'_{\mathrm{surv,fvs}}| \le |W'_{\mathrm{surv,base}}|$ on every Major GC round;*
3. *Therefore inherits **Theorem 2 (Soundness & $\mathrm{WF}(\sigma')$)**, **Theorem 3A (Major GC Completeness)**, **Theorem 3C (Dirty-Seed CSR Refinement)**, **Theorem 3B (Automatic Liveness)**, and **Theorem 5 (Termination)** directly by uniform instantiation!*

*Proof.*
1. By construction, every $W'_K \subseteq K \subseteq D$ (and any trivial-SCC $S^{\mathrm{old}}_1 \cap D$ kept on CSR Round $r \ge 1$ lies in $D$), so $W'_{\mathrm{surv,fvs}} \subseteq D \subseteq V_{\mathrm{cyc}}(\sigma)$, establishing Admissibility Condition (1). For Admissibility Condition (2), let $C$ be any directed cycle in $G_{\mathrm{heap}}(\sigma)[D]$. By Lemma 2.0, $V(C) \subseteq V_{\mathrm{cyc}}(\sigma)$, so $C$ lies inside a single non-trivial SCC $K$ of $G_{\mathrm{cyc}}(\sigma)[D]$.
   - If $W'_K = W_K$, then since $W(\sigma) = W_0 \cup S^{\mathrm{old}}_1$ is a DFVS of $G_{\mathrm{heap}}(\sigma)$ by (I5), $V(C) \cap W'_K = V(C) \cap (W_0 \cup S^{\mathrm{old}}_1) \neq \emptyset$.
   - If $W'_K = F_K$, then $V(C) \cap W'_K = V(C) \cap F_K \neq \emptyset$ by Lemma 6.1(3) (which also guarantees $|F_K| \ge 1$, matching the runtime `assert!(f_count > 0)`).
   Thus $\mathrm{IsDFVS}(G_{\mathrm{heap}}(\sigma)[D], W'_{\mathrm{surv,fvs}})$ holds.
2. Immediate from $|W'_K| = \min(|F_K|, |W_K|) \le |W_K|$ summed over disjoint non-trivial SCCs $K$ of $G_{\mathrm{cyc}}(\sigma)[D]$ (and identical handling of trivial SCCs).
3. Follows immediately from (1) by instantiating Parametric Theorems 2, 3A, 3C, 3B, and 5! $\square$

### 6.2 Non-Normative Failure Analysis & Exclusion Disclaimer: Experimental Single-Rep `--sscc-compress-scc`

> **Explicit Exclusion Boundary**: As stated in §2.1, `--sscc-compress-scc` (default `off`) intentionally violates **(I5)** (DFVS) and performs witness re-insertions during $\mu_4$. It is **strictly non-normative and excluded from all Tier-1 Lean proofs, Base SSCC Axiom A1 guarantees, and Theorems 2–3A–3C–4**.

The experimental flag `--sscc-compress-scc` (default `off`) attempted to retain only **one** representative $r \in K$ per non-trivial SCC $K$ (breaking the DFVS invariant!) and compensate via `IN_COMPRESSED_SCC` header flags + an overwrite guard (on mutating $u.f \leftarrow y$ where $u$ is compressed, re-insert surviving `old_val` into $S^{\mathrm{new}}$). Two deterministic minimal counterexamples prove why this scheme fails completeness (`runtime_sscc.rs:635-672`):

**Counterexample 1 — Minimal 2-Node Self-Loop (`A -> B`, `B -> A`, `B -> B`):**
1. *Setup*: External roots hold $\{A, B\}$. Strong edges: $(A, f, B)$, $(B, f, A)$, $(B, g, B)$. Both $A, B \in S^{\mathrm{new}}$.
2. *Major GC #1 (`--sscc-compress-scc`)*: Single non-trivial SCC $K = \{A, B\}$. Tarjan/HashSet elects **$A$** as sole representative ($S^{\mathrm{old}} = \{A\}$), drops $B$ from $W$, and marks `IN_COMPRESSED_SCC = 1` on $\{A, B\}$. *(Note: $G[V \setminus \{A\}]$ contains self-loop $B \to B$, violating DFVS!)*
3. *Edge Deletion*: Mutator executes `B.f = none` (deleting $B \to A$). The overwrite guard reads `old_val = A`; $A$ survives (`rc(A) >= 1`), so it invokes `record_witness(A)`. Because **$A$ is already in $S^{\mathrm{old}}$ (`IN_WITNESS == 1`)**, `record_witness(A)` is a **no-op**! State now has edges $\{A \to B, B \to B\}$ and $W = S^{\mathrm{old}} = \{A\}$.
4. *Major GC #2 (`--sscc-compress-scc`)*: Drains $W_0 = \{A\}$. BFS visits $M = \{A, B\}$, rescues $D = \{A, B\}$. Tarjan SCC splits $G[D]$ into two SCCs:
   - $K_1 = \{A\}$ (**trivial**): $A$ is discarded (`acyclic_discard`) and `clear_compressed(A)` clears `IN_COMPRESSED_SCC` on $A$!
   - $K_2 = \{B\}$ (**non-trivial**, `has_self_loop[B] == true`): In pre-fallback `classify_live_sccs` (`runtime_sscc.rs:635-663`), `is_major == true` makes `existing_old` empty, AND $B \notin W_0$ makes `drained_in_scc` empty! Neither election branch runs, so **$K_2 = \{B\}$ receives zero witnesses!**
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

This specification maps **1-to-1** to the nine Lean 4 modules in `formal/sscc/SSCC/` (root barrel `formal/sscc/SSCC.lean`; DAG import order; zero `sorry`, zero `admit`, zero custom axioms beyond Lean 4 kernel axioms):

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

| # | Lean 4 Module (`formal/sscc/SSCC/`) | Imports | Core Definitions & Machine-Checked Theorems | `SPEC.md` Section | Rust Code Correspondence |
|---|---|---|---|---|---|
| 1 | `Heap.lean` | (Lean core / `Std`) | Non-circular $\mathcal{T}_{\mathrm{prim\_leaf}}$ (with list-nesting depth $d$) vs. derived $\mathcal{T}_{\mathrm{leaf}}$ stratification, `TypeGraph` (incl. nominal single inheritance $\le:$, one-way $(v_{\mathrm{Base}}, v_{\mathrm{Sub}})$ edges, payload enums, universal vertex $v_\top$ & simulation $\preceq_T$ with **(Sim-1)/(Sim-2)**), `MayCycle`, `SafeState` $\sigma$, `G_heap`, `G_cyc`, `Reach`, `U`, `WF` (I1–I6 with non-circular subtype-closed **(I6)**), `init_wf`. | §1 | `runtime.rs`, `type_scc.rs` |
| 2 | `ReferenceCounting.lean` | `Heap` | `CascadeRelease` worklist (Lemma 1.1(1)–(3), without I5 precondition), micro-step decomposition $\mu_1..\mu_5$, Axiom A1 macro-step safe-point boundary (`GC_DEFER_DEPTH + PENDING_GC_KIND`), `MutatorStep` splitting `StoreCopy` & `StoreMove`, **Theorem 1** (ARC accounting & I1–I4/I6 preservation across all aliasing cases with explicit external-root receiver anchoring precondition). | §2 | `runtime.rs` (`talqor_intrinsic_obj_store_ptr`, `drain_released_worklist`, deferred GC gate), `low_llvm.rs`, `low_clif.rs` |
| 3 | `CycleCoverage.lean` | `Heap` | `IsCycle`, `IsDAG`, `IsDFVS`, $\tau_{\mathrm{DFVS}}$, **Lemma 2.0** (subtype-closed cycle homogeneity), **Theorem 2.1a/b** (Last-Written-Edge & Single-Step FVS Edge-Addition), **Lemma 2.2** (Deletion Monotonicity + parametric DFVS preservation Lemma 1.1(4)), **Theorem 4** (both pure-reachability and cycle-surviving Deletion-Robust Witness Coverage) + Corollary 4.1 + **Corollary 4.2** (mixed $G_C$ characterization, **Immutable-DAG Sandwich Simplification** $W \cap \mathrm{Reach}_I(V(C)) \cap \mathrm{Pred}_I(V(C)) \neq \emptyset$, machine-checked **2-vertex impossibility theorem**, **both minimal 3-vertex counterexamples** [self-loop & loop-free $K_3$], plus 4-/5-vertex structural remarks). | §3 | `type_scc.rs`, `runtime_sscc.rs`, `talqor_phase4_check.py` |
| 4 | `BarrierElimination.lean` | `ReferenceCounting`, `CycleCoverage` | $\gamma_{\mathcal{O}} \times \gamma_{\mathcal{R}}$, `AcyclicWitnessReason`, `MayNotAliasReason`, **Lemma 2.4** (all 4 `MayNotAlias` rules incl. subtype-aware `NullOrDisjointTypes` & Pigeonhole), **Theorem 2.3** (all 4 barrier-elimination rules incl. subtype-quantified `DiffScc` $\forall R' \le: T_{\mathrm{rx}}$ & $v_\top$ simulation), Guardrails A & B counterexamples. | §4 | `acyclic_witness.rs`, `call_summary.rs`, `mid_arc_opt.rs`, `low_prepare.rs`, `low.rs` (`LowVerifier` R1–R10) |
| 5 | `Collector.lean` | `ReferenceCounting`, `CycleCoverage` | Admissible **`UpdateSurvivors`** operator (Def. 5.1), parametric `CollectRound`, `MarkGray`, `RescueBlack`, `CollectWhite` with instrumented `DIRTY_CASCADE_SEEDS` tracking, `MinorGC`, naive full-drain `MajorGC`, **2-Tier Dirty-Seed `MajorGC_CSR`** (`CSR_FLAG_IN_OLD`), **Lemma 2.5** (out-closure, exact `trial_rc`, Cycle Trichotomy, parametric Phase 2b DFVS & Base SSCC admissibility). | §5.1–§5.2 | `runtime.rs:7310-7815`, `runtime_sscc.rs:458-1026` |
| 6 | `Soundness.lean` | `Collector` | **Theorem 2 (Parametric Collector Soundness)**: $\mathrm{Reach}(\sigma) \cap \Gamma = \emptyset$, surviving reachable subgraph preservation, zero dangling pointers/witnesses, full $\mathrm{WF}(\sigma')$ preservation across `MinorGC`, full-drain `MajorGC`, and Dirty-Seed `MajorGC_CSR` for any admissible `UpdateSurvivors`. | §5.3 | `runtime.rs:7398-7815` |
| 7 | `Completeness.lean` | `Soundness` | **Lemma 3.1** (Source-SCC Lemma), **Generalized Lemma 3.2** (Seeded Source-SCC Progress), **Unified Theorem 3A** (Parametric Major GC Completeness over any admissible `UpdateSurvivors`, proving BOTH $W(\sigma^*) = \emptyset$/$D = \emptyset$ and $\Gamma = \emptyset$ with $W(\sigma^*) \subseteq D$), **Theorem 3C (Dirty-Seed Major GC Refinement Theorem)** proving exact reclamation & $\mathrm{WF}(\sigma^*)$ equivalence with full-$W$ rescanning (+ `TALQOR_SSCC_VERIFY_FULL_RESCAN` contract), and **Theorem 3B** (pure automatic scheduling liveness over cycle-capable allocations $k$, first automatic promotion/offset/reset/`>=` equality branch, "persistently strongly unreachable" + 4 boundary counterexamples + explicit `MajorGC` quiescence fallback remark). | §5.5–§5.6 | `runtime.rs:7521-7815`, `runtime_sscc.rs:57-103, 299-355` |
| 8 | `Termination.lean` | `Collector`, `Soundness` | **Theorem 5 (Parametric Termination)** (`CascadeRelease` lexicographic measure $(|V|, |Q|)$, single-round finite CSR/Tarjan termination, strict termination of both full-drain `MajorGC` and Dirty-Seed `MajorGC_CSR` in $\le \min(|V(\sigma)|, h) + 1$ rounds). | §5.4 | `runtime.rs:7521-7815`, `runtime_sscc.rs:789-1026` |
| 9 | `Compression.lean` | `Completeness`, `CycleCoverage` | 3-color DFS specification (`in_active_stack`), **Lemma 6.1** (finish-time / back-edge DFVS lemma), **Theorem 6.2** (Major-GC `--sscc-compress-fvs` admissibility as `UpdateSurvivors`, monotonicity, and uniform instantiation of Theorems 2, 3A, 3C, 3B, 5 with zero overwrite guards), mechanized counterexample traces for non-normative `--sscc-compress-scc` (2-node self-loop & 4-node asymmetric split). | §6 | `runtime_sscc.rs:789-999` (`classify_live_sccs_csr`) |
