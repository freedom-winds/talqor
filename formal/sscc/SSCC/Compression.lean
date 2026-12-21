import SSCC.CycleCoverage

/-!
# SSCC.Compression — 3-Color DFS-FVS Compression & Experimental Single-Rep Failure Analysis

Mechanizes `formal/sscc/SPEC.md` §6:
- 3-color DFS forest (`in_active_stack` / Gray back-edges `B_F`, finish times `f`, back-edge
  targets `F_tgt` and sources `F_src`),
- **Lemma 6.1** (non-back-edge finish-time monotonicity `f(x) > f(y)`, `IsDFVS(H, F_tgt)`,
  `IsDFVS(H, F_src)`, and per-SCC `IsDFVS(H[K], F_tgt ∩ K)` with `|F_K| ≥ 1`),
- **Theorem 6.2** (Major-GC DFS-FVS survivor selection `W'_K = if 0 < |F_K| < |W_K| then F_K else W_K`
  satisfies Admissible Survivor Operator `W'_surv ⊆ D` & `IsDFVS(G[D], W'_surv)`, monotonic
  non-increase `|W'_surv| ≤ |W_base|`, and post-Phase-3 DFVS preservation),
- Machine-checked **2-node self-loop (`A -> B, B -> A, B -> B`)** and **4-node asymmetric split
  (`A -> B -> C <-> D, D -> A`)** counterexamples demonstrating how non-FVS single-representative
  selection (`--sscc-compress-scc`) violates DFVS & deletion-robust coverage and leaks cycles
  under edge deletion, contrasted directly with concrete valid `DFSForest` instances.

Kernel-verified using only standard Lean 4 core logic (no holes or extra assumptions).
-/

namespace SSCC

/-! ## 6.1 3-Color DFS Forest & Lemma 6.1 (`SPEC.md` §6.1) -/

section DFSForestTheory

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- Complete 3-color DFS forest `ℱ` on a finite directed multigraph `H = (V_H, E_H)`
    matching `runtime_sscc.rs` (`in_active_stack` Gray tracking).
    An edge `e = (u, s, v)` is a back-edge (`isBackEdge e`) iff `v` is Gray on the active
    call stack when `e` is explored from Gray `u`. -/
structure DFSForest (H : MultiGraph α ι) where
  disc : α → Nat
  finish : α → Nat
  isBackEdge : Edge α ι → Prop
  decBackEdge : DecidablePred isBackEdge
  valid_interval : ∀ v ∈ H.verts, disc v < finish v
  finish_inj : ∀ u ∈ H.verts, ∀ v ∈ H.verts, finish u = finish v → u = v
  /-- Every back-edge `(u, s, v)` targets an active call-stack ancestor `v` of `u`,
      yielding a directed tree path `v ->*_H u`. -/
  backEdge_ancestor : ∀ e ∈ H.edges, isBackEdge e → Reach H e.dst e.src
  /-- 3-color DFS classification at exploration time of `e = (x, s, y)`:
      - White (tree edge): `disc x < disc y ∧ finish y < finish x ∧ ¬ isBackEdge e`
      - Black (forward/cross edge): `finish y < finish x ∧ ¬ isBackEdge e`
      - Gray (back edge): `disc y ≤ disc x ∧ finish x ≤ finish y ∧ isBackEdge e` -/
  edge_color_trichotomy : ∀ e ∈ H.edges,
    (disc e.src < disc e.dst ∧ finish e.dst < finish e.src ∧ ¬ isBackEdge e) ∨
    (finish e.dst < finish e.src ∧ ¬ isBackEdge e) ∨
    (disc e.dst ≤ disc e.src ∧ finish e.src ≤ finish e.dst ∧ isBackEdge e)

attribute [instance] DFSForest.decBackEdge

namespace DFSForest

/-- Back-edge target set `F_tgt := {v ∈ V_H | ∃ (u, s, v) ∈ B_ℱ}` (`SPEC.md` Lemma 6.1). -/
def backEdgeTargets {H : MultiGraph α ι} (F : DFSForest H) (v : α) : Prop :=
  ∃ e ∈ H.edges, F.isBackEdge e ∧ e.dst = v

/-- Back-edge source set `F_src := {u ∈ V_H | ∃ (u, s, v) ∈ B_ℱ}` (`SPEC.md` Lemma 6.1). -/
def backEdgeSources {H : MultiGraph α ι} (F : DFSForest H) (u : α) : Prop :=
  ∃ e ∈ H.edges, F.isBackEdge e ∧ e.src = u

instance instDecidableBackEdgeTargets {H : MultiGraph α ι} (F : DFSForest H) :
    DecidablePred F.backEdgeTargets := fun v =>
  letI := F.decBackEdge
  inferInstanceAs (Decidable (∃ e ∈ H.edges, F.isBackEdge e ∧ e.dst = v))

instance instDecidableBackEdgeSources {H : MultiGraph α ι} (F : DFSForest H) :
    DecidablePred F.backEdgeSources := fun u =>
  letI := F.decBackEdge
  inferInstanceAs (Decidable (∃ e ∈ H.edges, F.isBackEdge e ∧ e.src = u))

theorem backEdgeTargets_mem_verts {H : MultiGraph α ι} (F : DFSForest H)
    {v : α} (hv : F.backEdgeTargets v) : v ∈ H.verts := by
  obtain ⟨e, he, _, rfl⟩ := hv
  exact (H.edges_valid e he).2

theorem backEdgeSources_mem_verts {H : MultiGraph α ι} (F : DFSForest H)
    {u : α} (hu : F.backEdgeSources u) : u ∈ H.verts := by
  obtain ⟨e, he, _, rfl⟩ := hu
  exact (H.edges_valid e he).1

/-- **Lemma 6.1(1)**: Every non-back-edge `(x, s, y) ∈ E_H \ B_ℱ` satisfies `f(x) > f(y)`. -/
theorem lemma_6_1_non_back_edge_finish {H : MultiGraph α ι} (F : DFSForest H)
    {e : Edge α ι} (he : e ∈ H.edges) (hnb : ¬ F.isBackEdge e) :
    F.finish e.dst < F.finish e.src := by
  rcases F.edge_color_trichotomy e he with ⟨_, hlt, _⟩ | ⟨hlt, _⟩ | ⟨_, _, hback⟩
  · exact hlt
  · exact hlt
  · exact absurd hback hnb

/-- Every simple cycle `C` in `H` contains at least one DFS back-edge `e ∈ B_ℱ`. -/
theorem cycle_has_back_edge {H : MultiGraph α ι} (F : DFSForest H) (C : SimpleCycle H) :
    ∃ e ∈ C.edges, F.isBackEdge e :=
  Classical.byContradiction fun hno => by
    have hall_nb : ∀ e ∈ C.edges, ¬ F.isBackEdge e := fun e he hb => hno ⟨e, he, hb⟩
    have hstep : ∀ k (i : Nat), 1 ≤ k →
        F.finish (C.verts[(i + k) % C.verts.length]'(Nat.mod_lt _ C.length_pos)) <
        F.finish (C.verts[i % C.verts.length]'(Nat.mod_lt _ C.length_pos)) := by
      intro k
      induction k with
      | zero => intro _ hk; omega
      | succ k ih =>
        intro i _
        have hpos := C.length_pos
        have hmod_lt : i % C.verts.length < C.edges.length := by
          rw [C.len_eq]; exact Nat.mod_lt _ hpos
        have heC : C.edges[i % C.verts.length] ∈ C.edges := List.getElem_mem hmod_lt
        have heH : C.edges[i % C.verts.length] ∈ H.edges := C.edges_in _ heC
        have hlt1 := F.lemma_6_1_non_back_edge_finish heH (hall_nb _ heC)
        have ⟨hsrc, hdst⟩ := C.edges_chain _ hmod_lt
        have hmod_eq : (i % C.verts.length + 1) % C.verts.length = (i + 1) % C.verts.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hlt_step :
            F.finish (C.verts[(i + 1) % C.verts.length]'(Nat.mod_lt _ hpos)) <
            F.finish (C.verts[i % C.verts.length]'(Nat.mod_lt _ hpos)) := by
          simpa [hsrc, hdst, hmod_eq] using hlt1
        cases k with
        | zero => exact hlt_step
        | succ k' =>
          have hrest := ih (i + 1) (Nat.succ_pos _)
          have hassoc : i + 1 + (k' + 1) = i + (k' + 1 + 1) := by omega
          rw [hassoc] at hrest
          exact Nat.lt_trans hrest hlt_step
    have hloop := hstep C.verts.length 0 C.length_pos
    simp only [Nat.zero_add, Nat.mod_self, Nat.zero_mod] at hloop
    exact Nat.lt_irrefl _ hloop

/-- **Lemma 6.1(2a)**: `F_tgt` is a Directed Feedback Vertex Set of `H`. -/
theorem lemma_6_1_dfvs_targets {H : MultiGraph α ι} (F : DFSForest H) :
    IsDFVS H F.backEdgeTargets := by
  rw [isDFVS_iff_hits_all_simpleCycles]
  intro C
  obtain ⟨e, heC, hback⟩ := F.cycle_has_back_edge C
  exact ⟨e.dst, (C.edges_endpoints_mem heC).2, e, C.edges_in e heC, hback, rfl⟩

/-- **Lemma 6.1(2b)**: `F_src` is also a Directed Feedback Vertex Set of `H`. -/
theorem lemma_6_1_dfvs_sources {H : MultiGraph α ι} (F : DFSForest H) :
    IsDFVS H F.backEdgeSources := by
  rw [isDFVS_iff_hits_all_simpleCycles]
  intro C
  obtain ⟨e, heC, hback⟩ := F.cycle_has_back_edge C
  exact ⟨e.src, (C.edges_endpoints_mem heC).1, e, C.edges_in e heC, hback, rfl⟩

/-- **Lemma 6.1(3a)**: Every back-edge `(u, s, v) ∈ B_ℱ` connects two vertices in the exact same
    non-trivial SCC of `H`. -/
theorem lemma_6_1_back_edge_same_scc {H : MultiGraph α ι} (F : DFSForest H)
    {e : Edge α ι} (he : e ∈ H.edges) (hback : F.isBackEdge e) :
    SameSCC H e.src e.dst ∧ Cyclic H e.src ∧ Cyclic H e.dst := by
  have hadj : Adj H e.src e.dst := ⟨e, he, rfl, rfl⟩
  have hanc : Reach H e.dst e.src := F.backEdge_ancestor e he hback
  exact ⟨⟨Reach.single hadj, hanc⟩,
         ReachPlus.of_adj_reach hadj hanc,
         hanc.trans_reachPlus (ReachPlus.single hadj)⟩

/-- **Lemma 6.1(3b)**: For every non-trivial SCC `K` of `H`, `F_K := F_tgt ∩ K` is a non-empty
    DFVS of the induced subgraph `H[K]`. -/
theorem lemma_6_1_per_scc_dfvs {H : MultiGraph α ι} (F : DFSForest H)
    {K : α → Prop} [DecidablePred K] (hK : IsNonTrivialSCC H K) :
    IsDFVS (inducedSubgraph H K) (fun v => F.backEdgeTargets v ∧ K v) ∧
    1 ≤ card H (fun v => F.backEdgeTargets v ∧ K v) := by
  have hdfvs_K : IsDFVS (inducedSubgraph H K) (fun v => F.backEdgeTargets v ∧ K v) := by
    rw [isDFVS_iff_hits_all_simpleCycles]
    intro CK
    let C := CK.mapSubgraph (inducedSubgraph_isSubgraph H K).2
    obtain ⟨e, heC, hback⟩ := F.cycle_has_back_edge C
    have hdst_in : e.dst ∈ CK.verts := (CK.edges_endpoints_mem heC).2
    have hdst_K : K e.dst := (mem_inducedSubgraph_verts.mp (CK.verts_mem_graph hdst_in)).2
    exact ⟨e.dst, hdst_in, ⟨e, C.edges_in e heC, hback, rfl⟩, hdst_K⟩
  have hnonempty : 1 ≤ card H (fun v => F.backEdgeTargets v ∧ K v) := by
    obtain ⟨_, _, _, hclosed, u, huK, hcyc⟩ := hK
    obtain ⟨C, huC⟩ := exists_simpleCycle_through_of_cyclic hcyc
    obtain ⟨e, heC, hback⟩ := F.cycle_has_back_edge C
    have hdst_C : e.dst ∈ C.verts := (C.edges_endpoints_mem heC).2
    have hdst_K : K e.dst := hclosed u e.dst huK (C.all_sameSCC huC hdst_C)
    have hdst_V : e.dst ∈ H.verts := C.verts_mem_graph hdst_C
    exact (cardIn_pos_iff (V := H.verts)).mpr ⟨e.dst, hdst_V, ⟨e, C.edges_in e heC, hback, rfl⟩, hdst_K⟩
  exact ⟨hdfvs_K, hnonempty⟩

end DFSForest

end DFSForestTheory

/-! ## 6.2 Theorem 6.2 — Major-GC DFS-FVS Admissibility, Monotonicity & Preservation -/

section MajorGcDfsFvs

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq α] in
/-- Partition-sum monotonicity helper: if `V` is partitioned by `keyOf : α → κ` into duplicate-free
    `keys`, and `|P ∩ bucket(k)| ≤ |Q ∩ bucket(k)|` for every `k ∈ keys`, then `|P| ≤ |Q|`. -/
theorem cardIn_le_of_partition {κ : Type} [DecidableEq κ]
    {V : List α} {keys : List κ} (hkeys_nd : keys.Nodup)
    (keyOf : α → κ) (hcover : ∀ x ∈ V, keyOf x ∈ keys)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hbucket : ∀ k ∈ keys, cardIn V (fun x => keyOf x = k ∧ P x) ≤
                           cardIn V (fun x => keyOf x = k ∧ Q x)) :
    cardIn V P ≤ cardIn V Q := by
  have hgen : ∀ ks : List κ, ks.Nodup →
      (∀ k ∈ ks, cardIn V (fun x => keyOf x = k ∧ P x) ≤
                 cardIn V (fun x => keyOf x = k ∧ Q x)) →
      cardIn V (fun x => keyOf x ∈ ks ∧ P x) ≤
      cardIn V (fun x => keyOf x ∈ ks ∧ Q x) := by
    intro ks
    induction ks with
    | nil =>
      intro _ _
      have h0 : cardIn V (fun x => keyOf x ∈ ([] : List κ) ∧ P x) = 0 :=
        cardIn_eq_zero_iff.mpr (fun _ _ h => by cases h.1)
      omega
    | cons k rest ih =>
      intro hnd hb
      rw [List.nodup_cons] at hnd
      have hP_split :
          cardIn V (fun x => keyOf x ∈ k :: rest ∧ P x) =
            cardIn V (fun x => keyOf x = k ∧ P x) +
            cardIn V (fun x => keyOf x ∈ rest ∧ P x) := by
        have hcong :
            cardIn V (fun x => keyOf x ∈ k :: rest ∧ P x) =
            cardIn V (fun x => (keyOf x = k ∧ P x) ∨ (keyOf x ∈ rest ∧ P x)) :=
          cardIn_congr fun x _ => by
            simp only [List.mem_cons]
            constructor
            · rintro ⟨h1 | h2, hp⟩
              · exact Or.inl ⟨h1, hp⟩
              · exact Or.inr ⟨h2, hp⟩
            · rintro (⟨h1, hp⟩ | ⟨h2, hp⟩)
              · exact ⟨Or.inl h1, hp⟩
              · exact ⟨Or.inr h2, hp⟩
        rw [hcong]
        exact cardIn_union_disjoint fun x _ ⟨⟨heq, _⟩, ⟨hmem, _⟩⟩ => hnd.1 (heq ▸ hmem)
      have hQ_split :
          cardIn V (fun x => keyOf x ∈ k :: rest ∧ Q x) =
            cardIn V (fun x => keyOf x = k ∧ Q x) +
            cardIn V (fun x => keyOf x ∈ rest ∧ Q x) := by
        have hcong :
            cardIn V (fun x => keyOf x ∈ k :: rest ∧ Q x) =
            cardIn V (fun x => (keyOf x = k ∧ Q x) ∨ (keyOf x ∈ rest ∧ Q x)) :=
          cardIn_congr fun x _ => by
            simp only [List.mem_cons]
            constructor
            · rintro ⟨h1 | h2, hq⟩
              · exact Or.inl ⟨h1, hq⟩
              · exact Or.inr ⟨h2, hq⟩
            · rintro (⟨h1, hq⟩ | ⟨h2, hq⟩)
              · exact ⟨Or.inl h1, hq⟩
              · exact ⟨Or.inr h2, hq⟩
        rw [hcong]
        exact cardIn_union_disjoint fun x _ ⟨⟨heq, _⟩, ⟨hmem, _⟩⟩ => hnd.1 (heq ▸ hmem)
      have hk := hb k (List.mem_cons_self ..)
      have hrest := ih hnd.2 (fun k' hk' => hb k' (List.mem_cons_of_mem k hk'))
      omega
  have hP_eq : cardIn V P = cardIn V (fun x => keyOf x ∈ keys ∧ P x) :=
    cardIn_congr fun x hx => ⟨fun hp => ⟨hcover x hx, hp⟩, fun h => h.2⟩
  have hQ_eq : cardIn V Q = cardIn V (fun x => keyOf x ∈ keys ∧ Q x) :=
    cardIn_congr fun x hx => ⟨fun hq => ⟨hcover x hx, hq⟩, fun h => h.2⟩
  rw [hP_eq, hQ_eq]
  exact hgen keys hkeys_nd hbucket

/-- Canonical SCC decomposition of a finite graph `H` (e.g. `G_cyc(σ)[D]` in Phase 2b). -/
structure SCCDecomp (H : MultiGraph α ι) where
  sccId : α → Nat
  isNonTrivial : Nat → Bool
  sccIds : List Nat
  sccIds_nodup : sccIds.Nodup
  scc_mem_ids : ∀ v ∈ H.verts, sccId v ∈ sccIds
  scc_spec : ∀ u ∈ H.verts, ∀ v ∈ H.verts, sccId u = sccId v ↔ SameSCC H u v
  nonTrivial_spec : ∀ v ∈ H.verts, isNonTrivial (sccId v) = true ↔ Cyclic H v

/-- **Admissible Survivor-Witness Operator Contract** (`SPEC.md` Def. 5.1 & Theorem 6.2):
    A survivor witness set `W'_surv` computed on rescued set `D` is admissible iff
    (1) `W'_surv ⊆ D` and (2) `IsDFVS(G[D], W'_surv)`.
    Phase 5C `Collector.lean` / `Completeness.lean` instantiates Parametric Theorems 2, 3A, 3C,
    3B, and 5 uniformly over any witness set satisfying this predicate! -/
def AdmissibleSurvivors (G : MultiGraph α ι) (D W' : α → Prop)
    [DecidablePred D] [DecidablePred W'] : Prop :=
  (∀ v, W' v → v ∈ G.verts ∧ D v) ∧
  IsDFVS (inducedSubgraph G D) W'

/-- Base SSCC Phase 2b survivor witness set on `H = G[D]` (`W_cyc = {w ∈ W_live ∩ D | non-trivial SCC}`). -/
def baseSurvivors {H : MultiGraph α ι} (S : SCCDecomp H) (W_live : α → Prop) (v : α) : Prop :=
  v ∈ H.verts ∧ S.isNonTrivial (S.sccId v) = true ∧ W_live v

instance instDecidableBaseSurvivors {H : MultiGraph α ι} (S : SCCDecomp H)
    (W_live : α → Prop) [DecidablePred W_live] : DecidablePred (baseSurvivors S W_live) :=
  fun v => inferInstanceAs (Decidable (v ∈ H.verts ∧ S.isNonTrivial (S.sccId v) = true ∧ W_live v))

/-- Per-SCC selector deciding whether DFS-FVS (`F_K`) strictly shrinks `W_K` on SCC `k`
    (`0 < |F_K| < |W_K|`, matching `SPEC.md` §6.1 & `runtime_sscc.rs`). -/
def useDfsOnScc {H : MultiGraph α ι} (S : SCCDecomp H) (F : DFSForest H)
    (W_live : α → Prop) [DecidablePred W_live] (k : Nat) : Bool :=
  let fCount := card H (fun v => S.sccId v = k ∧ F.backEdgeTargets v)
  let wCount := card H (fun v => S.sccId v = k ∧ W_live v)
  decide (0 < fCount ∧ fCount < wCount)

/-- Major-GC DFS-FVS survivor witness set on `H = G[D]` (`SPEC.md` §6.1):
    for each non-trivial SCC `K`, elects `F_K` if `0 < |F_K| < |W_K|` else `W_K`. -/
def dfsFvsSurvivors {H : MultiGraph α ι} (S : SCCDecomp H) (F : DFSForest H)
    (W_live : α → Prop) [DecidablePred W_live] (v : α) : Prop :=
  v ∈ H.verts ∧ S.isNonTrivial (S.sccId v) = true ∧
    (if useDfsOnScc S F W_live (S.sccId v) then F.backEdgeTargets v else W_live v)

instance instDecidableDfsFvsSurvivors {H : MultiGraph α ι} (S : SCCDecomp H) (F : DFSForest H)
    (W_live : α → Prop) [DecidablePred W_live] : DecidablePred (dfsFvsSurvivors S F W_live) :=
  fun v =>
    letI := F.instDecidableBackEdgeTargets
    inferInstanceAs (Decidable (v ∈ H.verts ∧ S.isNonTrivial (S.sccId v) = true ∧
      (if useDfsOnScc S F W_live (S.sccId v) then F.backEdgeTargets v else W_live v)))

/-- Base SSCC Phase 2b survivor selection is admissible (`SPEC.md` Lemma 2.5(4)). -/
theorem baseSurvivors_admissible {G : MultiGraph α ι} {D W_live : α → Prop}
    [DecidablePred D] [DecidablePred W_live]
    (S : SCCDecomp (inducedSubgraph G D))
    (hW_dfvs : IsDFVS (inducedSubgraph G D) W_live) :
    AdmissibleSurvivors G D (baseSurvivors S W_live) := by
  constructor
  · intro v hv
    exact mem_inducedSubgraph_verts.mp hv.1
  · rw [isDFVS_iff_hits_all_simpleCycles] at hW_dfvs ⊢
    intro C
    obtain ⟨w, hwC, hw⟩ := hW_dfvs C
    have hw_V : w ∈ (inducedSubgraph G D).verts := C.verts_mem_graph hwC
    have hw_nt : S.isNonTrivial (S.sccId w) = true :=
      (S.nonTrivial_spec w hw_V).mpr (C.all_cyclic hwC)
    exact ⟨w, hwC, hw_V, hw_nt, hw⟩

/-- **Theorem 6.2(1) (Admissibility & DFVS Preservation of Major-GC DFS-FVS)** (`SPEC.md` §6.1):
    `W'_surv,fvs ⊆ D` and `IsDFVS(G[D], W'_surv,fvs)` with zero overwrite guards. -/
theorem theorem_6_2_dfsFvs_admissible {G : MultiGraph α ι} {D W_live : α → Prop}
    [DecidablePred D] [DecidablePred W_live]
    (S : SCCDecomp (inducedSubgraph G D))
    (F : DFSForest (inducedSubgraph G D))
    (hW_dfvs : IsDFVS (inducedSubgraph G D) W_live) :
    AdmissibleSurvivors G D (dfsFvsSurvivors S F W_live) := by
  constructor
  · intro v hv
    exact mem_inducedSubgraph_verts.mp hv.1
  · rw [isDFVS_iff_hits_all_simpleCycles] at hW_dfvs ⊢
    intro C
    have hv0_mem : C.verts[0]'C.length_pos ∈ C.verts := List.getElem_mem C.length_pos
    let v0 := C.verts[0]'C.length_pos
    have hv0_V : v0 ∈ (inducedSubgraph G D).verts := C.verts_mem_graph hv0_mem
    let k := S.sccId v0
    have hsame_k : ∀ u ∈ C.verts, S.sccId u = k := by
      intro u hu
      exact (S.scc_spec u (C.verts_mem_graph hu) v0 hv0_V).mpr (C.all_sameSCC hu hv0_mem)
    cases huse : useDfsOnScc S F W_live k with
    | true =>
      obtain ⟨w, hwC, hwF⟩ :=
        (isDFVS_iff_hits_all_simpleCycles _ _).mp F.lemma_6_1_dfvs_targets C
      have hw_V : w ∈ (inducedSubgraph G D).verts := C.verts_mem_graph hwC
      have hw_nt : S.isNonTrivial (S.sccId w) = true :=
        (S.nonTrivial_spec w hw_V).mpr (C.all_cyclic hwC)
      refine ⟨w, hwC, hw_V, hw_nt, ?_⟩
      rw [hsame_k w hwC, huse]
      exact hwF
    | false =>
      obtain ⟨w, hwC, hwW⟩ := hW_dfvs C
      have hw_V : w ∈ (inducedSubgraph G D).verts := C.verts_mem_graph hwC
      have hw_nt : S.isNonTrivial (S.sccId w) = true :=
        (S.nonTrivial_spec w hw_V).mpr (C.all_cyclic hwC)
      refine ⟨w, hwC, hw_V, hw_nt, ?_⟩
      rw [hsame_k w hwC, huse]
      exact hwW

/-- **Theorem 6.2(2) (Monotonic Witness-Set Non-Increase)** (`SPEC.md` §6.1):
    `|W'_surv,fvs| ≤ |W'_surv,base|` on every Major GC round. -/
theorem theorem_6_2_dfsFvs_monotone {H : MultiGraph α ι}
    (S : SCCDecomp H) (F : DFSForest H)
    (W_live : α → Prop) [DecidablePred W_live] :
    card H (dfsFvsSurvivors S F W_live) ≤ card H (baseSurvivors S W_live) := by
  unfold card
  apply cardIn_le_of_partition S.sccIds_nodup S.sccId S.scc_mem_ids
  intro k _
  cases hnt : S.isNonTrivial k with
  | false =>
    have h0 : cardIn H.verts (fun x => S.sccId x = k ∧ dfsFvsSurvivors S F W_live x) = 0 :=
      cardIn_eq_zero_iff.mpr fun x _ ⟨hscc, _, hntx, _⟩ => by
        rw [hscc, hnt] at hntx; cases hntx
    omega
  | true =>
    cases huse : useDfsOnScc S F W_live k with
    | true =>
      have hlt :
          card H (fun v => S.sccId v = k ∧ F.backEdgeTargets v) <
          card H (fun v => S.sccId v = k ∧ W_live v) := by
        unfold useDfsOnScc at huse
        exact (of_decide_eq_true huse).2
      have hL :
          cardIn H.verts (fun x => S.sccId x = k ∧ dfsFvsSurvivors S F W_live x) =
          card H (fun v => S.sccId v = k ∧ F.backEdgeTargets v) :=
        cardIn_congr fun x hx => by
          constructor
          · rintro ⟨hscc, _, _, hsel⟩
            rw [hscc, huse] at hsel
            exact ⟨hscc, hsel⟩
          · rintro ⟨hscc, hf⟩
            refine ⟨hscc, hx, hscc ▸ hnt, ?_⟩
            rw [hscc, huse]
            exact hf
      have hR :
          cardIn H.verts (fun x => S.sccId x = k ∧ baseSurvivors S W_live x) =
          card H (fun v => S.sccId v = k ∧ W_live v) :=
        cardIn_congr fun x hx => by
          constructor
          · rintro ⟨hscc, _, _, hw⟩; exact ⟨hscc, hw⟩
          · rintro ⟨hscc, hw⟩; exact ⟨hscc, hx, hscc ▸ hnt, hw⟩
      rw [hL, hR]
      omega
    | false =>
      have heq :
          cardIn H.verts (fun x => S.sccId x = k ∧ dfsFvsSurvivors S F W_live x) =
          cardIn H.verts (fun x => S.sccId x = k ∧ baseSurvivors S W_live x) :=
        cardIn_congr fun x hx => by
          constructor
          · rintro ⟨hscc, hxV, hntx, hsel⟩
            rw [hscc, huse] at hsel
            exact ⟨hscc, hxV, hntx, hsel⟩
          · rintro ⟨hscc, hxV, hntx, hw⟩
            refine ⟨hscc, hxV, hntx, ?_⟩
            rw [hscc, huse]
            exact hw
      omega

/-- **Theorem 6.2(3) (Post-Phase-3 DFVS Preservation)**:
    After Phase 3 frees `Γ = M \ D` and `CascadeRelease` deletes unreachable descendants,
    any surviving subgraph `G'` contained in `G[D]` preserves `IsDFVS(G', W'_surv,fvs ∩ V')`. -/
theorem theorem_6_2_post_phase3_dfvs {G G' : MultiGraph α ι} {D W_live : α → Prop}
    [DecidablePred D] [DecidablePred W_live]
    (S : SCCDecomp (inducedSubgraph G D))
    (F : DFSForest (inducedSubgraph G D))
    (hW_dfvs : IsDFVS (inducedSubgraph G D) W_live)
    (hsub : IsSubgraph G' (inducedSubgraph G D)) :
    IsDFVS G' (fun v => dfsFvsSurvivors S F W_live v ∧ v ∈ G'.verts) :=
  lemma_2_2_deletion_monotonicity_inter (theorem_6_2_dfsFvs_admissible S F hW_dfvs).2 hsub

/-- **Theorem 6.2(4) (Non-Empty Witness Preservation on Any Cyclic Survivor)**:
    Whenever `G[D]` contains any cyclic vertex `u` (e.g., a surviving live or unreachable cycle)
    and `W_live` is a DFVS of `G[D]`, DFS-FVS compression retains at least one witness in
    `u`'s non-trivial SCC (`1 ≤ |W'_surv,fvs|`), so compression never falsely empties `S_old`
    when cyclic survivors remain (supporting Theorem 5.13 instantiation of 5.12 / `FairF2_W`). -/
theorem theorem_6_2_dfsFvs_nonempty_of_cyclic {G : MultiGraph α ι} {D W_live : α → Prop}
    [DecidablePred D] [DecidablePred W_live]
    (S : SCCDecomp (inducedSubgraph G D))
    (F : DFSForest (inducedSubgraph G D))
    (hW_dfvs : IsDFVS (inducedSubgraph G D) W_live)
    {u : α} (hcyc : Cyclic (inducedSubgraph G D) u) :
    (∃ w ∈ (inducedSubgraph G D).verts, SameSCC (inducedSubgraph G D) u w ∧
      dfsFvsSurvivors S F W_live w) ∧
    1 ≤ card (inducedSubgraph G D) (dfsFvsSurvivors S F W_live) := by
  have hadm := theorem_6_2_dfsFvs_admissible S F hW_dfvs
  obtain ⟨C, huC⟩ := exists_simpleCycle_through_of_cyclic hcyc
  obtain ⟨w, hwC, hwSel⟩ := (isDFVS_iff_hits_all_simpleCycles _ _).mp hadm.2 C
  have hwV : w ∈ (inducedSubgraph G D).verts := C.verts_mem_graph hwC
  refine ⟨⟨w, hwV, C.all_sameSCC huC hwC, hwSel⟩, ?_⟩
  exact (cardIn_pos_iff (V := (inducedSubgraph G D).verts)).mpr ⟨w, hwV, hwSel⟩

end MajorGcDfsFvs

/-! ## 6.3 Mechanized Counterexamples for Experimental Single-Rep `--sscc-compress-scc` (`SPEC.md` §6.2) -/

section SingleRepCounterexamples

/-! ### 6.3.1 Counterexample 1: 2-Node Self-Loop (`A -> B`, `B -> A`, `B -> B`) -/

private def mkEdge2 (u v : Fin 2) : Edge (Fin 2) Unit := ⟨u, (), v⟩

/-- Full 2-node graph `G_2 = ({A=0, B=1}, {A -> B, B -> A, B -> B})`. -/
def ce2_G : MultiGraph (Fin 2) Unit where
  verts := [0, 1]
  edges := [mkEdge2 0 1, mkEdge2 1 0, mkEdge2 1 1]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

/-- Post-deletion graph after `B.f = none` (`B -> A` removed): `{A -> B, B -> B}`. -/
def ce2_G_del : MultiGraph (Fin 2) Unit where
  verts := [0, 1]
  edges := [mkEdge2 0 1, mkEdge2 1 1]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

theorem ce2_G_del_spanning : IsSpanningSubgraph ce2_G_del ce2_G := by
  constructor
  · intro _; exact Iff.rfl
  · intro e he
    simp only [ce2_G_del, ce2_G, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl <;> simp

/-- Before deletion, `{A, B}` forms a single non-trivial SCC. -/
theorem ce2_single_scc : SameSCC ce2_G 0 1 ∧ Cyclic ce2_G 0 ∧ Cyclic ce2_G 1 := by
  have h01 : Adj ce2_G 0 1 := ⟨mkEdge2 0 1, by decide, rfl, rfl⟩
  have h10 : Adj ce2_G 1 0 := ⟨mkEdge2 1 0, by decide, rfl, rfl⟩
  have h11 : Adj ce2_G 1 1 := ⟨mkEdge2 1 1, by decide, rfl, rfl⟩
  exact ⟨⟨Reach.single h01, Reach.single h10⟩,
         ReachPlus.step h01 (ReachPlus.single h10),
         ReachPlus.single h11⟩

/-- Single-representative witness choice `W_rep = {A}` (`0`) elected by `--sscc-compress-scc`. -/
def ce2_W_rep (v : Fin 2) : Prop := v = 0

instance : DecidablePred ce2_W_rep := fun v => inferInstanceAs (Decidable (v = 0))

/-- Self-loop cycle `B -> B` (`1 -> 1`) in `ce2_G` (and in `ce2_G_del`). -/
def ce2_self_loop : SimpleCycle ce2_G where
  verts := [1]
  edges := [mkEdge2 1 1]
  nonempty := by decide
  verts_nodup := by decide
  len_eq := rfl
  edges_in := by decide
  edges_chain := by
    intro i hi
    match i with
    | 0 => exact ⟨rfl, rfl⟩

/-- `W_rep = {A}` violates `IsDFVS` (misses `B -> B`) and fails Deletion-Robust Coverage! -/
theorem ce2_W_rep_not_dfvs : ¬ IsDFVS ce2_G ce2_W_rep := by
  rw [isDFVS_iff_hits_all_simpleCycles]
  intro h
  obtain ⟨v, hv, hvw⟩ := h ce2_self_loop
  simp [ce2_self_loop, ce2_W_rep] at hv hvw
  subst hv
  cases hvw

theorem ce2_W_rep_fails_coverage :
    ¬ DeletionRobustCoverage ce2_G ce2_W_rep ∧
    ¬ CyclicDeletionRobustCoverage ce2_G ce2_W_rep := by
  refine ⟨?_, ?_⟩
  · intro h; exact ce2_W_rep_not_dfvs ((theorem_4_deletion_robust_coverage ce2_G ce2_W_rep).mp h)
  · intro h; exact ce2_W_rep_not_dfvs ((theorem_4_cyclic_deletion_robust_coverage ce2_G ce2_W_rep).mp h)

/-- After deleting `B -> A`, `A` becomes a **trivial** SCC (`¬ Cyclic ce2_G_del 0`, discarded by
    Major GC #2) while `B -> B` remains a live **non-trivial** SCC with zero surviving witnesses! -/
theorem ce2_split_leak_mechanism :
    ¬ Cyclic ce2_G_del 0 ∧
    Cyclic ce2_G_del 1 ∧
    (∀ w, ce2_W_rep w → ¬ Cyclic ce2_G_del w) := by
  have hnotA : ¬ Cyclic ce2_G_del 0 := by
    intro hcyc
    have hno_in_0 : ∀ u, ¬ Adj ce2_G_del u 0 := by
      intro u ⟨e, he, _, hdst⟩
      simp only [ce2_G_del, mkEdge2, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> cases hdst
    have hreach_in : ∀ u w, ReachPlus ce2_G_del u w → w = 0 → False := by
      intro u w hr hw
      induction hr with
      | single hadj => exact hno_in_0 _ (hw ▸ hadj)
      | step _ _ ih => exact ih hw
    exact hreach_in 0 0 hcyc rfl
  have hcycB : Cyclic ce2_G_del 1 := ReachPlus.single ⟨mkEdge2 1 1, by decide, rfl, rfl⟩
  refine ⟨hnotA, hcycB, fun w hw => ?_⟩
  rw [show w = 0 from hw]
  exact hnotA

/-- Contrast: Concrete 3-color DFS on `ce2_G` (starting at `B=1`, visiting `A=0`, back-edges
    `A -> B` and `B -> B`) produces `F_tgt = {B}` which IS a valid DFVS and deletion-robust! -/
def ce2_dfs : DFSForest ce2_G where
  disc | ⟨1, _⟩ => 1 | ⟨0, _⟩ => 2
  finish | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4
  isBackEdge e := e = mkEdge2 0 1 ∨ e = mkEdge2 1 1
  decBackEdge e := inferInstanceAs (Decidable (e = mkEdge2 0 1 ∨ e = mkEdge2 1 1))
  valid_interval := by
    intro v _
    rcases v with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ => dsimp; decide
    | 1, _ => dsimp; decide
  finish_inj := by
    intro u _ v _ heq
    rcases u with ⟨uval, hult⟩
    rcases v with ⟨vval, hvlt⟩
    match uval, hult, vval, hvlt with
    | 0, _, 0, _ => rfl
    | 0, _, 1, _ => cases heq
    | 1, _, 0, _ => cases heq
    | 1, _, 1, _ => rfl
  backEdge_ancestor := by
    intro e he hback
    have h10 : Adj ce2_G 1 0 := ⟨mkEdge2 1 0, by decide, rfl, rfl⟩
    rcases hback with rfl | rfl
    · exact Reach.single h10
    · exact Reach.refl 1
  edge_color_trichotomy := by
    intro e he
    simp only [ce2_G, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨by decide, by decide, Or.inl rfl⟩)
    · exact Or.inl ⟨by decide, by decide, by decide⟩
    · exact Or.inr (Or.inr ⟨by decide, by decide, Or.inr rfl⟩)

theorem ce2_dfs_is_deletion_robust :
    IsDFVS ce2_G ce2_dfs.backEdgeTargets ∧
    DeletionRobustCoverage ce2_G ce2_dfs.backEdgeTargets ∧
    card ce2_G ce2_dfs.backEdgeTargets = 1 := by
  have hdfvs := ce2_dfs.lemma_6_1_dfvs_targets
  refine ⟨hdfvs, (theorem_4_deletion_robust_coverage _ _).mpr hdfvs, ?_⟩
  have hcong : card ce2_G ce2_dfs.backEdgeTargets = card ce2_G (fun v => v = 1) :=
    cardIn_congr fun v _ => by
      constructor
      · rintro ⟨e, he, hback, rfl⟩
        rcases hback with rfl | rfl <;> rfl
      · rintro rfl
        exact ⟨mkEdge2 1 1, by decide, Or.inr rfl, rfl⟩
  rw [hcong]
  decide

/-! ### 6.3.2 Counterexample 2: 4-Node Asymmetric SCC Split (`A -> B -> C <-> D`, `D -> A`) -/

private def mkEdge4c (u v : Fin 4) : Edge (Fin 4) Unit := ⟨u, (), v⟩

/-- Full 4-node graph `G_split = ({A=0, B=1, C=2, D=3}, {0->1, 1->2, 2->3, 3->2, 3->0})`,
    containing ZERO self-loops. -/
def ce4_G : MultiGraph (Fin 4) Unit where
  verts := [0, 1, 2, 3]
  edges := [mkEdge4c 0 1, mkEdge4c 1 2, mkEdge4c 2 3, mkEdge4c 3 2, mkEdge4c 3 0]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

/-- Post-deletion graph after deleting back-bridge `D -> A` (`3 -> 0`):
    `{A -> B, B -> C, C -> D, D -> C}`. -/
def ce4_G_del : MultiGraph (Fin 4) Unit where
  verts := [0, 1, 2, 3]
  edges := [mkEdge4c 0 1, mkEdge4c 1 2, mkEdge4c 2 3, mkEdge4c 3 2]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

theorem ce4_G_del_spanning : IsSpanningSubgraph ce4_G_del ce4_G := by
  constructor
  · intro _; exact Iff.rfl
  · intro e he
    simp only [ce4_G_del, ce4_G, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl | rfl | rfl <;> simp

theorem ce4_no_self_loops : ∀ e ∈ ce4_G.edges, e.src ≠ e.dst := by
  intro e he
  simp only [ce4_G, mkEdge4c, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Before deletion, all 4 vertices `{A, B, C, D}` form one single non-trivial SCC. -/
theorem ce4_single_scc : ∀ u v : Fin 4, SameSCC ce4_G u v ∧ Cyclic ce4_G u := by
  have h01 : Adj ce4_G 0 1 := ⟨mkEdge4c 0 1, by decide, rfl, rfl⟩
  have h12 : Adj ce4_G 1 2 := ⟨mkEdge4c 1 2, by decide, rfl, rfl⟩
  have h23 : Adj ce4_G 2 3 := ⟨mkEdge4c 2 3, by decide, rfl, rfl⟩
  have h30 : Adj ce4_G 3 0 := ⟨mkEdge4c 3 0, by decide, rfl, rfl⟩
  have h03 : Reach ce4_G 0 3 := Reach.step h01 (Reach.step h12 (Reach.single h23))
  have hreach_all : ∀ x : Fin 4, Reach ce4_G 0 x ∧ Reach ce4_G x 0 := by
    intro x
    rcases x with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ => exact ⟨Reach.refl 0, Reach.refl 0⟩
    | 1, _ => exact ⟨Reach.single h01, Reach.step h12 (Reach.step h23 (Reach.single h30))⟩
    | 2, _ => exact ⟨Reach.step h01 (Reach.single h12), Reach.step h23 (Reach.single h30)⟩
    | 3, _ => exact ⟨h03, Reach.single h30⟩
  have hcyc0 : Cyclic ce4_G 0 := ReachPlus.step h01 (ReachPlus.step h12 (ReachPlus.step h23 (ReachPlus.single h30)))
  intro u v
  have ⟨h0u, hu0⟩ := hreach_all u
  have ⟨h0v, hv0⟩ := hreach_all v
  exact ⟨⟨hu0.trans h0v, hv0.trans h0u⟩, hcyc0.of_sameSCC ⟨h0u, hu0⟩⟩

/-- Single-representative witness choice `W_rep = {A}` (`0`) elected by `--sscc-compress-scc`. -/
def ce4_W_rep (v : Fin 4) : Prop := v = 0

instance : DecidablePred ce4_W_rep := fun v => inferInstanceAs (Decidable (v = 0))

/-- Inner sub-cycle `C <-> D` (`2 <-> 3`) avoiding `A` and `B`. -/
def ce4_inner_cycle : SimpleCycle ce4_G where
  verts := [2, 3]
  edges := [mkEdge4c 2 3, mkEdge4c 3 2]
  nonempty := by decide
  verts_nodup := by decide
  len_eq := rfl
  edges_in := by decide
  edges_chain := by
    intro i hi
    match i with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl⟩

theorem ce4_W_rep_not_dfvs : ¬ IsDFVS ce4_G ce4_W_rep := by
  rw [isDFVS_iff_hits_all_simpleCycles]
  intro h
  obtain ⟨v, hv, hvw⟩ := h ce4_inner_cycle
  simp [ce4_inner_cycle, ce4_W_rep] at hv hvw
  rcases hv with rfl | rfl <;> cases hvw

theorem ce4_W_rep_fails_coverage :
    ¬ DeletionRobustCoverage ce4_G ce4_W_rep ∧
    ¬ CyclicDeletionRobustCoverage ce4_G ce4_W_rep := by
  refine ⟨?_, ?_⟩
  · intro h; exact ce4_W_rep_not_dfvs ((theorem_4_deletion_robust_coverage ce4_G ce4_W_rep).mp h)
  · intro h; exact ce4_W_rep_not_dfvs ((theorem_4_cyclic_deletion_robust_coverage ce4_G ce4_W_rep).mp h)

/-- After deleting `D -> A`, `{A}` and `{B}` split off as **trivial** SCCs (discarded by
    Major GC #2) while `{C, D}` survives as an unwitnessed live cyclic SCC! -/
theorem ce4_split_leak_mechanism :
    ¬ Cyclic ce4_G_del 0 ∧
    ¬ Cyclic ce4_G_del 1 ∧
    Cyclic ce4_G_del 2 ∧
    Cyclic ce4_G_del 3 ∧
    SameSCC ce4_G_del 2 3 ∧
    (∀ w, ce4_W_rep w → ¬ Cyclic ce4_G_del w) := by
  have hno_in_0 : ∀ u, ¬ Adj ce4_G_del u 0 := by
    intro u ⟨e, he, _, hdst⟩
    simp only [ce4_G_del, mkEdge4c, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> cases hdst
  have hreach_to_0 : ∀ u w, ReachPlus ce4_G_del u w → w = 0 → False := by
    intro u w hr hw
    induction hr with
    | single hadj => exact hno_in_0 _ (hw ▸ hadj)
    | step _ _ ih => exact ih hw
  have hnot0 : ¬ Cyclic ce4_G_del 0 := fun h => hreach_to_0 0 0 h rfl
  have hnot1 : ¬ Cyclic ce4_G_del 1 := by
    intro hcyc
    have hno_1_from_23 : ∀ u, u ≠ 0 → ¬ Adj ce4_G_del u 1 := by
      intro u hne ⟨e, he, hsrc, hdst⟩
      simp only [ce4_G_del, mkEdge4c, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact hne hsrc.symm
      · cases hdst
      · cases hdst
      · cases hdst
    have hreach_to_1 : ∀ u w, ReachPlus ce4_G_del u w → w = 1 → Reach ce4_G_del u 0 := by
      intro u w hr hw
      induction hr with
      | single hadj =>
        rename_i a b
        subst hw
        by_cases ha0 : a = (0 : Fin 4)
        · subst ha0; exact Reach.refl 0
        · exact absurd hadj (hno_1_from_23 a ha0)
      | step hadj _ ih => exact Reach.step hadj (ih hw)
    -- Every edge into `1` comes from `0`, so any cycle through `1` reaches `0` in `≥ 1` step!
    cases hcyc with
    | single hadj => exact hno_1_from_23 1 (by decide) hadj
    | step hadj hr =>
      have hto0 := hreach_to_1 _ 1 hr rfl
      exact hreach_to_0 1 0 (ReachPlus.of_adj_reach hadj hto0) rfl
  have h23 : Adj ce4_G_del 2 3 := ⟨mkEdge4c 2 3, by decide, rfl, rfl⟩
  have h32 : Adj ce4_G_del 3 2 := ⟨mkEdge4c 3 2, by decide, rfl, rfl⟩
  refine ⟨hnot0, hnot1,
          ReachPlus.step h23 (ReachPlus.single h32),
          ReachPlus.step h32 (ReachPlus.single h23),
          ⟨Reach.single h23, Reach.single h32⟩,
          fun w hw => ?_⟩
  rw [show w = 0 from hw]
  exact hnot0

/-- Contrast: Concrete 3-color DFS on `ce4_G` (starting at `C=2`: `C -> D -> A -> B`, with
    back-edges `D -> C` and `B -> C` both targeting `C`) yields `F_tgt = {C}` of size `1`,
    which IS a valid DFVS and satisfies full deletion-robust coverage! -/
def ce4_dfs : DFSForest ce4_G where
  disc
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 2
    | ⟨0, _⟩ => 3
    | ⟨1, _⟩ => 4
  finish
    | ⟨1, _⟩ => 5
    | ⟨0, _⟩ => 6
    | ⟨3, _⟩ => 7
    | ⟨2, _⟩ => 8
  isBackEdge e := e = mkEdge4c 3 2 ∨ e = mkEdge4c 1 2
  decBackEdge e := inferInstanceAs (Decidable (e = mkEdge4c 3 2 ∨ e = mkEdge4c 1 2))
  valid_interval := by
    intro v _
    rcases v with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ => dsimp; decide
    | 1, _ => dsimp; decide
    | 2, _ => dsimp; decide
    | 3, _ => dsimp; decide
  finish_inj := by
    intro u _ v _ heq
    rcases u with ⟨uval, hult⟩
    rcases v with ⟨vval, hvlt⟩
    match uval, hult, vval, hvlt with
    | 0, _, 0, _ => rfl | 0, _, 1, _ => cases heq | 0, _, 2, _ => cases heq | 0, _, 3, _ => cases heq
    | 1, _, 0, _ => cases heq | 1, _, 1, _ => rfl | 1, _, 2, _ => cases heq | 1, _, 3, _ => cases heq
    | 2, _, 0, _ => cases heq | 2, _, 1, _ => cases heq | 2, _, 2, _ => rfl | 2, _, 3, _ => cases heq
    | 3, _, 0, _ => cases heq | 3, _, 1, _ => cases heq | 3, _, 2, _ => cases heq | 3, _, 3, _ => rfl
  backEdge_ancestor := by
    intro e _ hback
    have h23 : Adj ce4_G 2 3 := ⟨mkEdge4c 2 3, by decide, rfl, rfl⟩
    have h30 : Adj ce4_G 3 0 := ⟨mkEdge4c 3 0, by decide, rfl, rfl⟩
    have h01 : Adj ce4_G 0 1 := ⟨mkEdge4c 0 1, by decide, rfl, rfl⟩
    rcases hback with rfl | rfl
    · exact Reach.single h23
    · exact Reach.step h23 (Reach.step h30 (Reach.single h01))
  edge_color_trichotomy := by
    intro e he
    simp only [ce4_G, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨by decide, by decide, by decide⟩
    · exact Or.inr (Or.inr ⟨by decide, by decide, Or.inr rfl⟩)
    · exact Or.inl ⟨by decide, by decide, by decide⟩
    · exact Or.inr (Or.inr ⟨by decide, by decide, Or.inl rfl⟩)
    · exact Or.inl ⟨by decide, by decide, by decide⟩

theorem ce4_dfs_is_deletion_robust :
    IsDFVS ce4_G ce4_dfs.backEdgeTargets ∧
    DeletionRobustCoverage ce4_G ce4_dfs.backEdgeTargets ∧
    card ce4_G ce4_dfs.backEdgeTargets = 1 := by
  have hdfvs := ce4_dfs.lemma_6_1_dfvs_targets
  refine ⟨hdfvs, (theorem_4_deletion_robust_coverage _ _).mpr hdfvs, ?_⟩
  have hcong : card ce4_G ce4_dfs.backEdgeTargets = card ce4_G (fun v => v = 2) :=
    cardIn_congr fun v _ => by
      constructor
      · rintro ⟨e, _, hback, rfl⟩
        rcases hback with rfl | rfl <;> rfl
      · rintro rfl
        exact ⟨mkEdge4c 3 2, by decide, Or.inl rfl, rfl⟩
  rw [hcong]
  decide

end SingleRepCounterexamples

end SSCC
