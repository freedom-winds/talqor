import SSCC.Soundness
import SSCC.Termination
import SSCC.Compression

/-!
# SSCC.Completeness — Unified Parametric Major GC Completeness (3A), Dirty-Seed Refinement (3C),
  Uniform Instantiation (Base SSCC & DFS-FVS), and Automatic Scheduling Liveness (3B)

Mechanizes `formal/sscc/SPEC.md` §5.5, §5.6, and §6.1 uniform instantiation:
- **Lemma 3.1** (`lemma_3_1_exists_sourceSCC`, `lemma_3_1_sourceSCC_props`):
  Every non-empty unreachable subgraph `U(σ)` contains at least one source SCC `K`, and every
  source SCC satisfies: (1) zero roots and zero incoming edges from `V \ K`, (2) non-triviality
  (every vertex lies on a cycle inside `K`), (3) `K ⊆ V_cyc(σ)` and `K ∩ W(σ) ≠ ∅`.
- **Generalized Lemma 3.2** (`lemma_3_2_seeded_sourceSCC_progress`):
  Any source SCC `K` intersecting `Seeds` satisfies `K ⊆ M`, `trialRc = 0`, `K ∩ D = ∅`, and
  therefore `K ⊆ Γ` (and is deleted by Phase 3).
- **Unified Theorem 3A** (`theorem_3A_majorGC_complete`, `theorem_3A_majorGC_height_bound`):
  Parametric over ANY admissible `SurvivorOperator U`, proving `WF(σ*)`, `U(σ*) = ∅`, exact
  reclamation `V_arc(σ*) = Reach(σ*) ∩ V_arc(σ*)` across BOTH termination branches (Branch 1:
  `W(σ*) = ∅` / `D = ∅`; Branch 2: `Γ = ∅` with `W(σ*) ⊆ D`), plus the tight `≤ min(|V|, h) + 1`
  condensation-DAG height bound.
- **Theorem 3C** (`theorem_3C_dirtySeedMajorGC_refinement`, `theorem_3C_verify_full_rescan_zero`):
  Proves the inductive `DirtySeedInvariant IH(r)` for 2-Tier Dirty-Seed CSR `MajorGC_CSR`
  (`DIRTY_CASCADE_SEEDS` + `CSR_FLAG_IN_OLD`), establishing `WF(σ*_CSR)`, `U(σ*_CSR) = ∅`, exact
  surviving-set / heap-graph / roots / slots / ARC-rc equivalence with naive full-drain `MajorGC`,
  the tight `≤ min(|V|, h) + 1` height bound, and `verifyFullRescanGammaCount TG σ*_CSR = 0`
  (`TALQOR_SSCC_VERIFY_FULL_RESCAN`).
- **Uniform Instantiation Corollaries** (`dfsFvsSurvivorOp`, `uniform_instantiation_base_sscc`,
  `uniform_instantiation_dfs_fvs`): Instantiates Theorems 2, 3A, 3C, and 5 uniformly for BOTH
  Base SSCC and Major-GC DFS-FVS (`Compression.dfsFvsSurvivors`).
- **Theorem 3B** (`theorem_3B_automatic_liveness`, `theorem_3B_reclaimed_or_weak_resurrected`,
  `theorem_3B_quiescence_explicit_majorGC_fallback`, `theorem_3B_trace_explicit_majorGC_fallback`):
  Exact `T_minor = max(4096, L/2)` and `T_major = max(4096, 2*|S_old|, L/2)` inclusive `>=`
  trigger arithmetic over strictly cycle-capable allocations `k`, initial empty-`S_old` suppression,
  first promotion, reset-to-0 rules, `PersistentlyStronglyUnreachable`, purely automatic fairness
  `(F1, F2, F3)` (ZERO explicit-`MajorGC` disjunct in `(F3)`), explicit `k*` threshold crossing
  proof, separate quiescence explicit-`MajorGC` fallback corollaries via Theorems 3A / 3C, plus all
  **4 non-liveness boundary counterexamples** (`boundary_1`..`boundary_4`).

Kernel-verified using only standard Lean 4 core logic (no holes or extra assumptions).
-/

namespace SSCC

/-! ## 5.5.1 Lemma 3.1 — Source-SCC Lemma for Non-Empty Unreachable Subgraphs -/

section Lemma31

/-- Helper: under `WF TG σ`, immortal objects have zero outgoing edges in `G_heap(σ)`. -/
theorem WF.immortal_no_outgoing_edge {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {e : Edge ObjId SlotId} (he : e ∈ (σ.G_heap TG).edges) :
    σ.isArc e.src = true := by
  obtain ⟨r, hr, hslot, _, _⟩ := SafeState.mem_heapEdges_iff.mp he
  unfold SafeState.isArc
  rw [hr]
  cases himm : r.immortal with
  | false => simp [himm]
  | true =>
    have hnil := (hwf.i1_immortal e.src r hr himm).2.1
    rw [hnil] at hslot
    cases hslot

/-- **Lemma 3.1a (Existence of a Source SCC in Non-Empty `U(σ)`)** (`SPEC.md` §5.5):
    Whenever `U(σ)` is non-empty (`∃ u, Unreachable TG σ u`), `G_heap(σ)[U(σ)]` has at least one
    source-SCC vertex `s` (`InSourceSCC (G_heap σ) (Unreachable TG σ) s`). -/
theorem lemma_3_1_exists_sourceSCC {TG : TypeGraph} {σ : SafeState}
    {u : ObjId} (hu : SafeState.Unreachable TG σ u) :
    letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
    ∃ s, InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s := by
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  have hu_mem : u ∈ (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)).verts :=
    mem_inducedSubgraph_verts.mpr ⟨SafeState.isArc_mem_liveIds hu.1, hu⟩
  obtain ⟨s, hs, _, _⟩ := exists_sourceSCC_reaching hu_mem
  exact ⟨s, hs⟩

/-- **Lemma 3.1b (Structural Properties of Every Source SCC of `U(σ)`)** (`SPEC.md` §5.5):
    For any well-formed state `σ` and ANY source-SCC vertex `s` of `G_heap(σ)[U(σ)]`, let
    `K x := SameSCC (inducedSubgraph (G_heap σ) U) s x`. Then:
    1. Every `x ∈ K` satisfies `x ∈ σ.liveIds`, `U x`, `σ.roots x = 0`, and every incoming edge
       `e ∈ E_heap(σ)` into `x` satisfies `K e.src` (hence `inDegIn (V \ K) x = 0`);
    2. `K` is non-trivial: every `x ∈ K` lies on a simple directed cycle `C` wholly inside `K`;
    3. Every `x ∈ K` satisfies `σ.isCycObj TG x = true` (`K ⊆ V_cyc(σ)`), and `∃ w, K w ∧ σ.witnesses w`. -/
theorem lemma_3_1_sourceSCC_props {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {s : ObjId}
    (hs : letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
          InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s) :
    letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
    let GU := inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)
    let K : ObjId → Prop := fun x => SameSCC GU s x
    -- (1) Membership, zero roots, zero external incoming edges
    (∀ x, K x →
      x ∈ σ.liveIds ∧ SafeState.Unreachable TG σ x ∧ σ.roots x = 0 ∧
      (∀ e ∈ (σ.G_heap TG).edges, e.dst = x → K e.src)) ∧
    -- (2) Non-triviality: every `x ∈ K` lies on a simple cycle wholly contained in `K`
    (∀ x, K x → ∃ C : SimpleCycle (σ.G_heap TG), x ∈ C.verts ∧ ∀ v ∈ C.verts, K v) ∧
    -- (3) Cycle-capability `K ⊆ V_cyc` and non-empty witness intersection `K ∩ W ≠ ∅`
    (∀ x, K x → σ.isCycObj TG x = true) ∧
    (∃ w, K w ∧ σ.witnesses w) := by
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  let GU := inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)
  let K : ObjId → Prop := fun x => SameSCC GU s x
  have hK_mem_GU : ∀ x, K x → x ∈ GU.verts := by
    intro x ⟨hsx, _⟩
    cases hsx with
    | refl => exact hs.1
    | step hadj hr =>
      have hlast : ∀ a b, Reach GU a b → a ∈ GU.verts → b ∈ GU.verts := by
        intro a b h ha
        induction h with
        | refl => exact ha
        | step hd _ ih => exact ih hd.dst_mem
      exact hlast _ _ hr hadj.dst_mem
  have h1 : ∀ x, K x →
      x ∈ σ.liveIds ∧ SafeState.Unreachable TG σ x ∧ σ.roots x = 0 ∧
      (∀ e ∈ (σ.G_heap TG).edges, e.dst = x → K e.src) := by
    intro x hKx
    have ⟨hx_live, hx_U⟩ := mem_inducedSubgraph_verts.mp (hK_mem_GU x hKx)
    have hroot0 : σ.roots x = 0 :=
      Classical.byContradiction fun hne =>
        hx_U.2 ⟨hx_live, x, Nat.pos_of_ne_zero hne, Reach.refl x⟩
    refine ⟨hx_live, hx_U, hroot0, fun e he hdst => ?_⟩
    -- Prove `e.src ∈ U`: `isArc` by `immortal_no_outgoing_edge`, not `Reach_heap` since `x ∉ Reach_heap`!
    have hsrc_arc : σ.isArc e.src = true := hwf.immortal_no_outgoing_edge he
    have hsrc_not_reach : ¬ SafeState.Reach_heap TG σ e.src := by
      intro ⟨_, r0, hr0, hr⟩
      exact hx_U.2 ⟨hx_live, r0, hr0, hr.trans (Reach.single ⟨e, he, rfl, hdst⟩)⟩
    have hsrc_U : SafeState.Unreachable TG σ e.src := ⟨hsrc_arc, hsrc_not_reach⟩
    have he_GU : e ∈ GU.edges := mem_inducedSubgraph_edges.mpr ⟨he, hsrc_U, hdst ▸ hx_U⟩
    exact inSourceSCC_no_external_edge hs hKx ⟨e, he_GU, rfl, hdst⟩
  -- Prove `K` is non-trivial: `s` must have an incoming edge (else `rc(s) = 0`, contradicting I2)!
  have hs_K : K s := ⟨Reach.refl s, Reach.refl s⟩
  have ⟨hs_live, hs_U, hs_root0, hs_in_K⟩ := h1 s hs_K
  have hs_inDeg_pos : 0 < inDeg (σ.G_heap TG) s := by
    have hsome : (σ.heap s).isSome := (σ.heap_dom s).mpr hs_live
    cases hr : σ.heap s with
    | none => simp [hr] at hsome
    | some rs =>
      have himm : rs.immortal = false := by
        have harc := hs_U.1
        unfold SafeState.isArc at harc; rw [hr] at harc
        cases h : rs.immortal <;> simp [h] at harc ⊢
      have hacc := hwf.i1_arc_accounting s rs hr himm
      have hpos := hwf.i2_live_pos s rs hr
      omega
  obtain ⟨e0, he0, he0_dst⟩ := (inDeg_pos_iff (σ.G_heap TG) s).mp hs_inDeg_pos
  have he0_src_K : K e0.src := hs_in_K e0 he0 he0_dst
  -- Every `x ∈ K` lies in a closed walk wholly inside `GU[K]` (hence a simple cycle wholly in `K`)!
  letI : DecidablePred K := decPred K
  have hreach_in_K : ∀ a b, K a → Reach GU a b → K b → Reach (inducedSubgraph (σ.G_heap TG) K) a b := by
    intro a b hKa hr hKb
    induction hr with
    | refl => exact Reach.refl _
    | @step u v w hadj hr' ih =>
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      have ⟨he0', _, _⟩ := mem_inducedSubgraph_edges.mp he
      have hKv : K v := ⟨hKa.1.trans (Reach.single ⟨e, he, hsrc, hdst⟩), hr'.trans hKb.2⟩
      have he_K : e ∈ (inducedSubgraph (σ.G_heap TG) K).edges :=
        mem_inducedSubgraph_edges.mpr ⟨he0', hsrc ▸ hKa, hdst ▸ hKv⟩
      exact Reach.step ⟨e, he_K, hsrc, hdst⟩ (ih hKv hKb)
  have hs_cyc_K : Cyclic (inducedSubgraph (σ.G_heap TG) K) s := by
    have hr_s_src : Reach (inducedSubgraph (σ.G_heap TG) K) s e0.src :=
      hreach_in_K s e0.src hs_K he0_src_K.1 he0_src_K
    have he0_K : e0 ∈ (inducedSubgraph (σ.G_heap TG) K).edges :=
      mem_inducedSubgraph_edges.mpr ⟨he0, he0_src_K, he0_dst ▸ hs_K⟩
    exact hr_s_src.trans_reachPlus (ReachPlus.single ⟨e0, he0_K, rfl, he0_dst⟩)
  have h2 : ∀ x, K x → ∃ C : SimpleCycle (σ.G_heap TG), x ∈ C.verts ∧ ∀ v ∈ C.verts, K v := by
    intro x hKx
    have hxs : Reach (inducedSubgraph (σ.G_heap TG) K) x s := hreach_in_K x s hKx hKx.2 hs_K
    have hsx : Reach (inducedSubgraph (σ.G_heap TG) K) s x := hreach_in_K s x hs_K hKx.1 hKx
    have hx_cyc : Cyclic (inducedSubgraph (σ.G_heap TG) K) x :=
      hxs.trans_reachPlus (hs_cyc_K.trans_reach hsx)
    obtain ⟨C_K, hxC⟩ := exists_simpleCycle_through_of_cyclic hx_cyc
    have hsub : ∀ e ∈ (inducedSubgraph (σ.G_heap TG) K).edges, e ∈ (σ.G_heap TG).edges :=
      fun e he => (mem_inducedSubgraph_edges.mp he).1
    refine ⟨C_K.mapSubgraph hsub, hxC, fun v hv => (mem_inducedSubgraph_verts.mp (C_K.verts_mem_graph hv)).2⟩
  have h3_cyc : ∀ x, K x → σ.isCycObj TG x = true := by
    intro x hKx
    obtain ⟨C, hxC, _⟩ := h2 x hKx
    exact ((lemma_2_0_cycle_homogeneity hwf C).1 x hxC).1
  have h3_wit : ∃ w, K w ∧ σ.witnesses w := by
    obtain ⟨C, _, hCK⟩ := h2 s hs_K
    obtain ⟨w, hwC, hwW⟩ := (isDFVS_iff_hits_all_simpleCycles _ _).mp hwf.i5_dfvs C
    exact ⟨w, hCK w hwC, hwW⟩
  exact ⟨h1, h2, h3_cyc, h3_wit⟩

end Lemma31

/-! ## 5.5.2 Generalized Lemma 3.2 — Seeded Source-SCC Progress -/

section Lemma32

/-- **Generalized Lemma 3.2 (Seeded Source-SCC Progress)** (`SPEC.md` §5.5):
    In any round from well-formed `σ` with seed set `Seeds`, every source SCC `K` of `U(σ)`
    satisfying `K ∩ Seeds ≠ ∅` satisfies:
    1. `K ⊆ M`,
    2. `∀ x ∈ K, trialRc(x) = 0`,
    3. `K ∩ D = ∅`, and therefore
    4. `K ⊆ Γ = M \ D`. -/
theorem lemma_3_2_seeded_sourceSCC_progress {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {Seeds : ObjId → Prop} [DecidablePred (markGrayM TG σ Seeds)]
    {s : ObjId}
    (hs : letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
          InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s)
    (hseeded : letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
               ∃ u, SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s u ∧ Seeds u) :
    letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
    let K := fun x => SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s x
    ∀ x, K x →
      markGrayM TG σ Seeds x ∧
      trialRc TG σ (markGrayM TG σ Seeds) x = 0 ∧
      ¬ rescueD TG σ (markGrayM TG σ Seeds) x ∧
      whiteGamma TG σ (markGrayM TG σ Seeds) x := by
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  let GU := inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)
  let K := fun x => SameSCC GU s x
  let M := markGrayM TG σ Seeds
  obtain ⟨h1, _, h3_cyc, _⟩ := lemma_3_1_sourceSCC_props hwf hs
  obtain ⟨u0, hKu0, hu0_seed⟩ := hseeded
  have hK_sub_M : ∀ x, K x → M x := by
    intro x hKx
    have hreach_ux : Reach GU u0 x := hKu0.2.trans hKx.1
    have hwalk : ∀ a b, Reach GU a b → K a → K b → M a → M b := by
      intro a b hr
      induction hr with
      | refl => intro _ _ hMa; exact hMa
      | @step p q w hadj hr' ih =>
        intro hKp hKw hMp
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        have ⟨he0, _, _⟩ := mem_inducedSubgraph_edges.mp he
        have hKq : K q := ⟨hKp.1.trans (Reach.single ⟨e, he, hsrc, hdst⟩), hr'.trans hKw.2⟩
        have hMq : M q := lemma_2_5_M_out_closed hMp ⟨e, he0, hsrc, hdst⟩ (h3_cyc q hKq)
        exact ih hKq hKw hMq
    exact hwalk u0 x hreach_ux hKu0 hKx (seed_mem_markGrayM hu0_seed (h3_cyc u0 hKu0))
  have htr0 : ∀ x, K x → trialRc TG σ M x = 0 := by
    intro x hKx
    have ⟨_, _, hroot0, hinK⟩ := h1 x hKx
    have hnotM_in0 : inDegIn (σ.G_heap TG) (fun v => ¬ M v) x = 0 :=
      cardIn_eq_zero_iff.mpr fun e he ⟨hnotM, hdst⟩ =>
        hnotM (hK_sub_M e.src (hinK e he hdst))
    rw [lemma_2_5_trialRc_exact hwf (hK_sub_M x hKx), hroot0, hnotM_in0]
  have hnotD : ∀ x, K x → ¬ rescueD TG σ M x := by
    intro x hKx ⟨d, hd0, hreach⟩
    have hd_K : K d := by
      -- Backward induction along `d ->* x` in `G_cyc[M]`: no edge enters `K` from outside `K`!
      have hback : ∀ a b, Reach (inducedSubgraph (σ.G_cyc TG) M) a b → K b → K a := by
        intro a b hr
        induction hr with
        | refl => exact id
        | step hadj _ ih =>
          intro hKb
          obtain ⟨e, he, hsrc, hdst⟩ := hadj
          have he0 := (mem_G_cyc_edges_iff.mp (mem_inducedSubgraph_edges.mp he).1).1
          exact hsrc ▸ (h1 _ (ih hKb)).2.2.2 e he0 hdst
      exact hback d x hreach hKx
    have h0 := htr0 d hd_K
    have hpos := hd0.2
    omega
  dsimp only
  intro x hKx
  exact ⟨hK_sub_M x hKx, htr0 x hKx, hnotD x hKx, ⟨hK_sub_M x hKx, hnotD x hKx⟩⟩

/-- Full-drain specialization of Lemma 3.2: on any full-drain round (`fullDrain = true`), EVERY
    source SCC `K` of `U(σ)` satisfies `K ⊆ Γ`, so every source-SCC vertex is deleted (`∉ σ'.liveIds`),
    and if `U(σ) ≠ ∅` then `k = |Γ| > 0`! -/
theorem lemma_3_2_fullDrain_deletes_all_sources {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) (P_extra : ObjId → Prop) :
    let res := collectRound TG U σ true P_extra
    letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
    (∀ s, InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s →
      ∀ x, SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s x →
        x ∉ res.1.liveIds) ∧
    ((∃ u, SafeState.Unreachable TG σ u) → res.2.1 > 0) := by
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  let Seeds := roundSeeds TG σ true P_extra
  letI dM : DecidablePred (markGrayM TG σ Seeds) := decPred _
  have hr := theorem_2_collectRound_sound U hwf true P_extra
  have hsrc_gamma : ∀ s, InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s →
      ∀ x, SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s x →
        whiteGamma TG σ (markGrayM TG σ Seeds) x := by
    intro s hs x hKx
    obtain ⟨_, _, _, w, hKw, hwW⟩ := lemma_3_1_sourceSCC_props hwf hs
    have hseeded : ∃ u, SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s u ∧ Seeds u :=
      ⟨w, hKw, Or.inl hwW⟩
    exact (lemma_3_2_seeded_sourceSCC_progress hwf hs hseeded x hKx).2.2.2
  refine ⟨fun s hs x hKx => hr.gamma_freed x (hsrc_gamma s hs x hKx), fun ⟨u, hu⟩ => ?_⟩
  obtain ⟨s, hs⟩ := lemma_3_1_exists_sourceSCC hu
  have hgs := hsrc_gamma s hs s ⟨Reach.refl s, Reach.refl s⟩
  exact hr.k_pos_iff.mpr ⟨dM, s, (mem_inducedSubgraph_verts.mp hs.1).1, hgs⟩

end Lemma32

/-! ## 5.5.3 Unified Theorem 3A — Parametric Major GC Completeness & Tight Height Bound -/

section Theorem3A

/-- **Unified Theorem 3A (Parametric Major GC Completeness — Both Termination Branches)** (`SPEC.md` §5.5):
    For ANY admissible `SurvivorOperator U` and ANY well-formed state `σ`, letting
    `σ* := (majorGC TG U σ).1`:
    - `WF TG σ*`,
    - `∀ o, ¬ Unreachable TG σ* o` (`U(σ*) = ∅`),
    - `∀ o, σ*.isArc o = true ↔ Reach_heap TG σ* o ∧ σ*.isArc o = true` (`V_arc(σ*) = Reach(σ*) ∩ V_arc(σ*)`),
    proved explicitly via BOTH termination branches:
    - **Branch 1 (`W(σ*) = ∅`, covering initial `W = ∅` AND `D = ∅` direct termination)**;
    - **Branch 2 (`Γ = ∅` with `W(σ*) ⊆ D`)**. -/
theorem theorem_3A_majorGC_complete {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) :
    let σ_star := (majorGC TG U σ).1
    WF TG σ_star ∧
    (∀ o, ¬ SafeState.Unreachable TG σ_star o) ∧
    (∀ o, σ_star.isArc o = true ↔ SafeState.Reach_heap TG σ_star o ∧ σ_star.isArc o = true) := by
  intro σ_star
  have hsound := theorem_2_majorGC_sound U hwf
  have ⟨_, hterm⟩ := theorem_5_3_majorGC_termination U hwf
  have hU_empty : ∀ o, ¬ SafeState.Unreachable TG σ_star o := by
    intro o ho
    rcases hterm with ⟨hsNew0, hsOld0⟩ | ⟨σ_pre, hwf_pre, hne_w, hres1, hresk0⟩
    · -- Branch 1: `W(σ*) = ∅` (covers both initial `W = ∅` AND `D = ∅` direct termination)
      obtain ⟨s, hs⟩ := lemma_3_1_exists_sourceSCC ho
      obtain ⟨_, _, _, w, _, hwW⟩ := lemma_3_1_sourceSCC_props hsound.wf' hs
      rcases hwW with hsn | hso
      · rw [hsNew0] at hsn; cases hsn
      · rw [hsOld0] at hso; cases hso
    · -- Branch 2: final round on `σ_pre` with `W(σ_pre) ≠ ∅` returned `k = 0` (`Γ = ∅`), so `W(σ*) ⊆ D`!
      have hr := theorem_2_collectRound_sound U hwf_pre true (fun _ => False)
      have hsame := hr.k_zero_same hresk0
      have ho_pre : SafeState.Unreachable TG σ_pre o := (hsame.2.2 o).mp (hres1 ▸ ho)
      obtain ⟨s, hs⟩ := lemma_3_1_exists_sourceSCC ho_pre
      -- By `W(σ_pre) ≠ ∅`, `Seeds` is non-empty on `σ_pre.liveIds`!
      have hseed_ne : ∃ v ∈ σ_pre.liveIds, roundSeeds TG σ_pre true (fun _ => False) v := by
        cases hsn : σ_pre.sNew with
        | cons x _ =>
          have hw : σ_pre.witnesses x := Or.inl (by rw [hsn]; exact List.mem_cons_self ..)
          exact ⟨x, SafeState.isCycObj_mem_liveIds (hwf_pre.i4_subset_cyc x hw), Or.inl hw⟩
        | nil =>
          cases hso : σ_pre.sOld with
          | nil => exact absurd ⟨hsn, hso⟩ hne_w
          | cons x _ =>
            have hw : σ_pre.witnesses x := Or.inr (by rw [hso]; exact List.mem_cons_self ..)
            exact ⟨x, SafeState.isCycObj_mem_liveIds (hwf_pre.i4_subset_cyc x hw), Or.inl hw⟩
      -- By Lemma 3.1 on `σ_star` (with identical heap/U), `K` intersects `W(σ_star) ⊆ D`, contradicting Lemma 3.2 (`K ∩ D = ∅`)!
      letI : DecidablePred (SafeState.Unreachable TG σ_pre) := decPred _
      letI dM : DecidablePred (markGrayM TG σ_pre (roundSeeds TG σ_pre true (fun _ => False))) := decPred _
      obtain ⟨_, _, _, w, hKw_pre, hwW_pre⟩ := lemma_3_1_sourceSCC_props hwf_pre hs
      have hnotD_all :=
        lemma_3_2_seeded_sourceSCC_progress (Seeds := roundSeeds TG σ_pre true (fun _ => False))
          hwf_pre hs ⟨w, hKw_pre, Or.inl hwW_pre⟩
      -- Moreover `σ_star` has the exact same `Unreachable` and `G_heap` edges, so `K` is also a source SCC of `σ_star`,
      -- or even more directly: `k > 0` by `lemma_3_2_fullDrain_deletes_all_sources`!
      -- Let's also record the explicit `W(σ*) ⊆ D` contradiction matching SPEC.md Branch 2!
      have hW_sub_D : ∀ x, σ_star.witnesses x →
          rescueD TG σ_pre (markGrayM TG σ_pre (roundSeeds TG σ_pre true (fun _ => False))) x :=
        fun x hx => hr.k_zero_fullDrain_w_sub_D rfl hresk0 hseed_ne x (hres1 ▸ hx)
      -- Extract a simple cycle `C` in `K ⊆ G_heap(σ_pre)` and hit it with `W(σ*)` via `IsDFVS(σ*)`!
      obtain ⟨_, h2, _, _⟩ := lemma_3_1_sourceSCC_props hwf_pre hs
      obtain ⟨C, _, hCK⟩ := h2 s ⟨Reach.refl s, Reach.refl s⟩
      let C_star : SimpleCycle (σ_star.G_heap TG) :=
        C.mapSubgraph (fun e he => by
          have h := (hsame.2.1 e).mpr he
          dsimp only [σ_star]
          rw [← hres1]
          exact h)
      obtain ⟨w_star, hwC, hwW_star⟩ :=
        (isDFVS_iff_hits_all_simpleCycles _ _).mp hsound.wf'.i5_dfvs C_star
      have hKw_star : SameSCC (inducedSubgraph (σ_pre.G_heap TG) (SafeState.Unreachable TG σ_pre)) s w_star :=
        hCK w_star hwC
      exact (hnotD_all w_star hKw_star).2.2.1 (hW_sub_D w_star hwW_star)
  refine ⟨hsound.wf', hU_empty, fun o => ⟨fun harc => ⟨?_, harc⟩, fun h => h.2⟩⟩
  exact Classical.byContradiction fun hnr => hU_empty o ⟨harc, hnr⟩

/-- **Tight Condensation-DAG Height Bound for Naive Full-Drain `MajorGC`** (`SPEC.md` §5.4 Theorem 5(3)):
    If `CondHeightBounded (G_heap σ) (Unreachable σ) h`, then `(majorGC TG U σ).2 ≤ h + 1`
    (hence `≤ min(|V(σ)|, h) + 1`). -/
theorem theorem_3A_majorGC_height_bound {TG : TypeGraph} (U : SurvivorOperator TG) :
    ∀ h {σ : SafeState} {fuel : Nat}, WF TG σ →
      (letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
       CondHeightBounded (σ.G_heap TG) (SafeState.Unreachable TG σ) h) →
      σ.liveIds.length + 1 ≤ fuel →
      (majorGCFuel TG U fuel σ).2 ≤ h + 1 := by
  intro h
  induction h with
  | zero =>
    intro σ fuel hwf h0 hfuel
    letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
    have hU0 : ∀ o, ¬ SafeState.Unreachable TG σ o := fun o ho =>
      (condHeightBounded_zero_iff _ _).mp h0 o (SafeState.isArc_mem_liveIds ho.1) ho
    cases fuel with
    | zero => omega
    | succ fuel0 =>
      unfold majorGCFuel
      by_cases hw : σ.sNew = [] ∧ σ.sOld = []
      · simp only [hw, and_self, ite_true]; omega
      · simp only [hw, ite_false]
        have hr := theorem_2_collectRound_sound U hwf true (fun _ => False)
        have hk0 : (collectRound TG U σ true (fun _ => False)).2.1 = 0 :=
          Classical.byContradiction fun hne => by
            obtain ⟨dM, w, hw_l, hg⟩ := hr.k_pos_iff.mp (Nat.pos_of_ne_zero hne)
            have hw_arc : σ.isArc w = true := hwf.isCycObj_isArc (markGrayM_subset_cyc hg.1)
            have hw_not_reach : ¬ SafeState.Reach_heap TG σ w :=
              fun hreach => hr.gamma_disjoint_reach w hreach hg
            exact hU0 w ⟨hw_arc, hw_not_reach⟩
        simp only [hk0, ite_true]; omega
  | succ h ih =>
    intro σ fuel hwf hb hfuel
    cases fuel with
    | zero => omega
    | succ fuel0 =>
      unfold majorGCFuel
      by_cases hw : σ.sNew = [] ∧ σ.sOld = []
      · simp only [hw, and_self, ite_true]; omega
      · simp only [hw, ite_false]
        have hr := theorem_2_collectRound_sound U hwf true (fun _ => False)
        by_cases hk0 : (collectRound TG U σ true (fun _ => False)).2.1 = 0
        · simp only [hk0, ite_true]; omega
        · simp only [hk0, ite_false]
          let σ1 := (collectRound TG U σ true (fun _ => False)).1
          have hpos : (collectRound TG U σ true (fun _ => False)).2.1 ≥ 1 := Nat.pos_of_ne_zero hk0
          have hlt : σ1.liveIds.length < σ.liveIds.length := by dsimp only [σ1]; have := hr.live_len_le; omega
          letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
          letI : DecidablePred (SafeState.Unreachable TG σ1) := decPred _
          have hdel := (lemma_3_2_fullDrain_deletes_all_sources U hwf (fun _ => False)).1
          have hb1 : CondHeightBounded (σ1.G_heap TG) (SafeState.Unreachable TG σ1) h :=
            condHeight_decreases_when_sources_removed hb
              (fun v hv => by
                have ⟨hl1, hu1⟩ := mem_inducedSubgraph_verts.mp hv
                exact mem_inducedSubgraph_verts.mpr ⟨hr.sub.1 v hl1, ((hr.unreach_iff v).mp hu1).1⟩)
              (round_reach_unreach_iff hwf hr.toMulti)
              (fun s hs hs1 =>
                hdel s hs s ⟨Reach.refl s, Reach.refl s⟩ (mem_inducedSubgraph_verts.mp hs1).1)
          have hrec := ih (fuel := fuel0) hr.wf' hb1 (by dsimp only [σ1] at hlt; omega)
          omega

end Theorem3A

/-! ## 5.5.4 Theorem 3C — Dirty-Seed Major GC Refinement Theorem (`DIRTY_CASCADE_SEEDS` + `CSR_FLAG_IN_OLD`) -/

section Theorem3C

/-- **Dirty-Seed Coverage Invariant `IH(r)` (`SPEC.md` §5.5 Theorem 3C)**:
    Every source SCC `K` of `G_heap(σ)[U(σ)]` contains at least one vertex `u ∈ P`. -/
def DirtySeedInvariant (TG : TypeGraph) (σ : SafeState) (P : List ObjId) : Prop :=
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  ∀ s, InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s →
    ∃ u ∈ P, SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s u

/-- **Theorem 3C Steps 2 & 3 Core Lemma (`dirtySeed_step_preserves_IH`)**:
    Suppose a `CollectRound` from well-formed `σ` deletes EVERY source SCC of `U(σ)` and terminates
    with `k > 0` (`Γ ≠ ∅`), producing `(σ', k, dirty)`. Then `DirtySeedInvariant TG σ' dirty` holds! -/
theorem dirtySeed_step_preserves_IH {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) (fullDrain : Bool) (P_extra : ObjId → Prop)
    (hsrc_del :
      letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
      ∀ s, InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s →
        s ∉ (collectRound TG U σ fullDrain P_extra).1.liveIds)
    (hk_pos : (collectRound TG U σ fullDrain P_extra).2.1 > 0) :
    DirtySeedInvariant TG (collectRound TG U σ fullDrain P_extra).1
      (collectRound TG U σ fullDrain P_extra).2.2 := by
  have hr := theorem_2_collectRound_sound U hwf fullDrain P_extra
  let σ' := (collectRound TG U σ fullDrain P_extra).1
  let dirty := (collectRound TG U σ fullDrain P_extra).2.2
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  letI : DecidablePred (SafeState.Unreachable TG σ') := decPred _
  let GU := inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)
  let GU' := inducedSubgraph (σ'.G_heap TG) (SafeState.Unreachable TG σ')
  intro s hs'
  let K' : ObjId → Prop := fun x => SameSCC GU' s x
  obtain ⟨h1', _, h3_cyc', _⟩ := lemma_3_1_sourceSCC_props hr.wf' hs'
  have hs_live' : s ∈ σ'.liveIds := (mem_inducedSubgraph_verts.mp hs'.1).1
  have hs_U0 : SafeState.Unreachable TG σ s := ((hr.unreach_iff s).mp (mem_inducedSubgraph_verts.mp hs'.1).2).1
  have hs_GU : s ∈ GU.verts := mem_inducedSubgraph_verts.mpr ⟨hr.sub.1 s hs_live', hs_U0⟩
  -- Step 2: `K'` MUST have received at least one edge `(p, slot, u)` in `G_heap(σ)` from `p ∉ K'`!
  -- Otherwise `s` would already have been a source SCC in `GU`, contradicting `hsrc_del`!
  have hex_edge : ∃ e ∈ (σ.G_heap TG).edges, ¬ K' e.src ∧ K' e.dst := by
    exact Classical.byContradiction fun hno => by
      have hclosed : ∀ e ∈ (σ.G_heap TG).edges, K' e.dst → K' e.src := fun e he hd =>
        Classical.byContradiction fun hns => hno ⟨e, he, hns, hd⟩
      have hs_src0 : InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s := by
        refine ⟨hs_GU, fun x hxs => ?_⟩
        -- Backward induction along `x ->*_GU s` forces `K' x`!
        have hback : ∀ a b, Reach GU a b → K' b → K' a := by
          intro a b hwalk
          induction hwalk with
          | refl => exact id
          | step hadj _ ih =>
            intro hKb
            obtain ⟨e, he, hsrc, hdst⟩ := hadj
            exact hsrc ▸ hclosed e (mem_inducedSubgraph_edges.mp he).1 (hdst ▸ ih hKb)
        have hKx : K' x := hback x s hxs ⟨Reach.refl s, Reach.refl s⟩
        exact (round_reach_unreach_iff hwf hr.toMulti s x hs'.1
          (mem_inducedSubgraph_verts.mpr ⟨(h1' x hKx).1, (h1' x hKx).2.1⟩)).mp hKx.1
      exact hsrc_del s hs_src0 hs_live'
  obtain ⟨e, he0, hp_notK', hu_K'⟩ := hex_edge
  -- Prove `e.src ∉ σ'.liveIds`: if `e.src ∈ σ'.liveIds`, then since slots are preserved, `e ∈ E(σ')`,
  -- contradicting Lemma 3.1(1) at `σ'` (`K' e.src`)!
  have hp_freed : e.src ∉ σ'.liveIds := by
    intro hp_live'
    obtain ⟨r0, hr0, hslot, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he0
    have hsome' : (σ'.heap e.src).isSome := (σ'.heap_dom e.src).mpr hp_live'
    cases hr' : σ'.heap e.src with
    | none => simp [hr'] at hsome'
    | some r' =>
      obtain ⟨r0a, hr0a, hty, _, hsl, _⟩ := hr.surv_pres e.src hp_live' r' hr'
      rw [hr0] at hr0a; cases hr0a
      have he' : e ∈ (σ'.G_heap TG).edges :=
        SafeState.mem_heapEdges_iff.mpr ⟨r', hr', hty ▸ hslot, hsl ▸ hval, (h1' e.dst hu_K').1⟩
      exact hp_notK' ((h1' e.dst hu_K').2.2.2 e he' rfl)
  -- Step 3: `e.dst ∈ K' ⊆ V_cyc(σ')` has freed parent `e.src ∉ σ'.liveIds`, so `e.dst ∈ dirty`!
  have hu_dirty : e.dst ∈ dirty :=
    hr.dirty_tracks_freed_parent hk_pos e.dst (h1' e.dst hu_K').1 (h3_cyc' e.dst hu_K')
      ⟨e, he0, hp_freed, rfl⟩
  exact ⟨e.dst, hu_dirty, hu_K'⟩

/-- Inductive completeness & tight height bound for `dirtySeedRoundsFuel` under `DirtySeedInvariant`. -/
private theorem dirtySeedRoundsFuel_complete_and_height {TG : TypeGraph} (U : SurvivorOperator TG) :
    ∀ h {σ : SafeState} {P : List ObjId} {fuel : Nat},
      WF TG σ →
      DirtySeedInvariant TG σ P →
      (letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
       CondHeightBounded (σ.G_heap TG) (SafeState.Unreachable TG σ) h) →
      σ.liveIds.length + 1 ≤ fuel →
      let res := dirtySeedRoundsFuel TG U fuel σ P
      (∀ o, ¬ SafeState.Unreachable TG res.1 o) ∧ res.2 ≤ h + 1 := by
  intro h
  induction h with
  | zero =>
    intro σ P fuel hwf _ h0 hfuel
    letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
    have hU0 : ∀ o, ¬ SafeState.Unreachable TG σ o := fun o ho =>
      (condHeightBounded_zero_iff _ _).mp h0 o (SafeState.isArc_mem_liveIds ho.1) ho
    cases fuel with
    | zero => omega
    | succ fuel0 =>
      unfold dirtySeedRoundsFuel
      by_cases hstop : P = [] ∧ σ.sNew = []
      · simp only [hstop, and_self, ite_true]; exact ⟨hU0, by omega⟩
      · simp only [hstop, ite_false]
        have hr := theorem_2_collectRound_sound U hwf false (fun v => v ∈ P)
        have hk0 : (collectRound TG U σ false (fun v => v ∈ P)).2.1 = 0 :=
          Classical.byContradiction fun hne => by
            obtain ⟨dM, w, _, hg⟩ := hr.k_pos_iff.mp (Nat.pos_of_ne_zero hne)
            have hw_arc : σ.isArc w = true := hwf.isCycObj_isArc (markGrayM_subset_cyc hg.1)
            exact hU0 w ⟨hw_arc, fun hreach => hr.gamma_disjoint_reach w hreach hg⟩
        simp only [hk0, ite_true]
        exact ⟨fun o ho => hU0 o ((hr.k_zero_same hk0).2.2 o |>.mp ho), by omega⟩
  | succ h ih =>
    intro σ P fuel hwf hIH hb hfuel
    cases fuel with
    | zero => omega
    | succ fuel0 =>
      unfold dirtySeedRoundsFuel
      letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
      by_cases hstop : P = [] ∧ σ.sNew = []
      · simp only [hstop, and_self, ite_true]
        -- Tier-1 short-circuit: `P = []` -> `U(σ) = ∅` by `IH`!
        refine ⟨fun o ho => ?_, by omega⟩
        obtain ⟨s, hs⟩ := lemma_3_1_exists_sourceSCC ho
        obtain ⟨u, huP, _⟩ := hIH s hs
        rw [hstop.1] at huP; cases huP
      · simp only [hstop, ite_false]
        have hr := theorem_2_collectRound_sound U hwf false (fun v => v ∈ P)
        let Seeds := roundSeeds TG σ false (fun v => v ∈ P)
        letI dM : DecidablePred (markGrayM TG σ Seeds) := decPred _
        -- By `hIH`, EVERY source SCC `K` of `U(σ)` intersects `P ⊆ Seeds` (since `K ⊆ V_cyc`), hence `K ⊆ Γ`!
        have hsrc_gamma : ∀ s, InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s →
            ∀ x, SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s x →
              whiteGamma TG σ (markGrayM TG σ Seeds) x := by
          intro s hs x hKx
          obtain ⟨u, huP, hKu⟩ := hIH s hs
          obtain ⟨_, _, h3_cyc, _⟩ := lemma_3_1_sourceSCC_props hwf hs
          have hseeded : ∃ v, SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s v ∧ Seeds v :=
            ⟨u, hKu, Or.inr ⟨huP, h3_cyc u hKu⟩⟩
          exact (lemma_3_2_seeded_sourceSCC_progress hwf hs hseeded x hKx).2.2.2
        by_cases hk0 : (collectRound TG U σ false (fun v => v ∈ P)).2.1 = 0
        · simp only [hk0, ite_true]
          -- If `k = 0`, then `U(σ) = ∅` (else some source SCC lies in `Γ`, forcing `k > 0`)!
          refine ⟨fun o ho => ?_, by omega⟩
          have ho0 : SafeState.Unreachable TG σ o := ((hr.k_zero_same hk0).2.2 o).mp ho
          obtain ⟨s, hs⟩ := lemma_3_1_exists_sourceSCC ho0
          have hpos : (collectRound TG U σ false (fun v => v ∈ P)).2.1 > 0 :=
            hr.k_pos_iff.mpr ⟨dM, s, (mem_inducedSubgraph_verts.mp hs.1).1,
              hsrc_gamma s hs s ⟨Reach.refl s, Reach.refl s⟩⟩
          omega
        · simp only [hk0, ite_false]
          let res := collectRound TG U σ false (fun v => v ∈ P)
          have hk_pos : res.2.1 > 0 := Nat.pos_of_ne_zero hk0
          have hsrc_del : ∀ s, InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s →
              s ∉ res.1.liveIds := fun s hs =>
            hr.gamma_freed s (hsrc_gamma s hs s ⟨Reach.refl s, Reach.refl s⟩)
          have hIH' : DirtySeedInvariant TG res.1 res.2.2 :=
            dirtySeed_step_preserves_IH U hwf false (fun v => v ∈ P) hsrc_del hk_pos
          letI : DecidablePred (SafeState.Unreachable TG res.1) := decPred _
          have hb' : CondHeightBounded (res.1.G_heap TG) (SafeState.Unreachable TG res.1) h :=
            condHeight_decreases_when_sources_removed hb
              (fun v hv => by
                have ⟨hl1, hu1⟩ := mem_inducedSubgraph_verts.mp hv
                exact mem_inducedSubgraph_verts.mpr ⟨hr.sub.1 v hl1, ((hr.unreach_iff v).mp hu1).1⟩)
              (round_reach_unreach_iff hwf hr.toMulti)
              (fun s hs hs1 => hsrc_del s hs (mem_inducedSubgraph_verts.mp hs1).1)
          have hlt : res.1.liveIds.length < σ.liveIds.length := by dsimp only [res]; have := hr.live_len_le; omega
          have hrec := ih (P := (collectRound TG U σ false (fun v => v ∈ P)).2.2) (fuel := fuel0)
            hr.wf' hIH' hb' (by dsimp only [res] at hlt; omega)
          exact ⟨hrec.1, by omega⟩

/-- **Theorem 3C (Dirty-Seed Major GC Refinement Theorem)** (`SPEC.md` §5.5):
    For ANY admissible `SurvivorOperator U` and ANY well-formed state `σ`, letting
    `σ*_csr := (dirtySeedMajorGC TG U σ).1` and `σ*_full := (majorGC TG U σ).1`:
    1. `WF TG σ*_csr` holds (all of I1–I6);
    2. `U(σ*_csr) = ∅` (exact completeness);
    3. **Exact Equivalence with Naive Full-Drain `MajorGC`**:
       - Identical surviving object sets (`v ∈ σ*_csr.liveIds ↔ v ∈ σ*_full.liveIds`),
       - Identical root multisets (`σ*_csr.roots = σ*_full.roots`),
       - Identical surviving heap graph edges (`e ∈ E(σ*_csr) ↔ e ∈ E(σ*_full)`),
       - Identical surviving object types, immortality flags, slots, AND ARC reference counts!
    4. **Tight Condensation-DAG Height Bound**: `(dirtySeedMajorGC TG U σ).2 ≤ h + 1` whenever
       `CondHeightBounded (G_heap σ) (Unreachable σ) h` (hence `≤ min(|V(σ)|, h) + 1`). -/
theorem theorem_3C_dirtySeedMajorGC_refinement {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) :
    let σ_csr := (dirtySeedMajorGC TG U σ).1
    let σ_full := (majorGC TG U σ).1
    WF TG σ_csr ∧
    (∀ o, ¬ SafeState.Unreachable TG σ_csr o) ∧
    (∀ o, o ∈ σ_csr.liveIds ↔ o ∈ σ_full.liveIds) ∧
    σ_csr.roots = σ_full.roots ∧
    (∀ e, e ∈ (σ_csr.G_heap TG).edges ↔ e ∈ (σ_full.G_heap TG).edges) ∧
    (∀ o r_csr r_full, σ_csr.heap o = some r_csr → σ_full.heap o = some r_full →
      r_csr.ty = r_full.ty ∧ r_csr.immortal = r_full.immortal ∧ r_csr.slots = r_full.slots ∧
      r_csr.hasWeak = r_full.hasWeak ∧ (r_csr.immortal = false → r_csr.rc = r_full.rc)) ∧
    σ_csr.weakIds = σ_full.weakIds ∧
    (∀ cb, σ_csr.weakCB cb = σ_full.weakCB cb) ∧
    (∀ h, (letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
           CondHeightBounded (σ.G_heap TG) (SafeState.Unreachable TG σ) h) →
      (dirtySeedMajorGC TG U σ).2 ≤ h + 1) := by
  intro σ_csr σ_full
  have hs_csr := theorem_2_dirtySeedMajorGC_sound U hwf
  have hs_full := theorem_2_majorGC_sound U hwf
  have ⟨_, hU_full, _⟩ := theorem_3A_majorGC_complete U hwf
  -- Prove completeness + height bound simultaneously for any `h`!
  have hcomplete_and_height : ∀ h,
      (letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
       CondHeightBounded (σ.G_heap TG) (SafeState.Unreachable TG σ) h) →
      (∀ o, ¬ SafeState.Unreachable TG σ_csr o) ∧ (dirtySeedMajorGC TG U σ).2 ≤ h + 1 := by
    intro h hb
    letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
    dsimp only [σ_csr]
    unfold dirtySeedMajorGC dirtySeedMajorGCFuel
    by_cases hw : σ.sNew = [] ∧ σ.sOld = []
    · simp only [hw, and_self, ite_true]
      refine ⟨fun o ho => ?_, by omega⟩
      obtain ⟨s, hs⟩ := lemma_3_1_exists_sourceSCC ho
      obtain ⟨_, _, _, w, _, hwW⟩ := lemma_3_1_sourceSCC_props hwf hs
      rcases hwW with hsn | hso
      · rw [hw.1] at hsn; cases hsn
      · rw [hw.2] at hso; cases hso
    · simp only [hw, ite_false]
      have hr0 := theorem_2_collectRound_sound U hwf true (fun _ => False)
      have hdel0 := lemma_3_2_fullDrain_deletes_all_sources U hwf (fun _ => False)
      by_cases hk0 : (collectRound TG U σ true (fun _ => False)).2.1 = 0
      · simp only [hk0, ite_true]
        refine ⟨fun o ho => ?_, by omega⟩
        have ho0 : SafeState.Unreachable TG σ o := ((hr0.k_zero_same hk0).2.2 o).mp ho
        have hpos := hdel0.2 ⟨o, ho0⟩
        omega
      · simp only [hk0, ite_false]
        let r0 := collectRound TG U σ true (fun _ => False)
        have hk0_pos : r0.2.1 > 0 := Nat.pos_of_ne_zero hk0
        have hlt : r0.1.liveIds.length < σ.liveIds.length := by dsimp only [r0]; have := hr0.live_len_le; omega
        have hIH1 : DirtySeedInvariant TG r0.1 r0.2.2 :=
          dirtySeed_step_preserves_IH U hwf true (fun _ => False)
            (fun s hs => hdel0.1 s hs s ⟨Reach.refl s, Reach.refl s⟩) hk0_pos
        cases h with
        | zero =>
          exfalso
          have hU0 : ∀ o, ¬ SafeState.Unreachable TG σ o := fun o ho =>
            (condHeightBounded_zero_iff _ _).mp hb o (SafeState.isArc_mem_liveIds ho.1) ho
          obtain ⟨dM, w, _, hg⟩ := hr0.k_pos_iff.mp hk0_pos
          exact hU0 w ⟨hwf.isCycObj_isArc (markGrayM_subset_cyc hg.1),
            fun hr => hr0.gamma_disjoint_reach w hr hg⟩
        | succ h' =>
          letI : DecidablePred (SafeState.Unreachable TG r0.1) := decPred _
          have hb1 : CondHeightBounded (r0.1.G_heap TG) (SafeState.Unreachable TG r0.1) h' :=
            condHeight_decreases_when_sources_removed hb
              (fun v hv => by
                have ⟨hl1, hu1⟩ := mem_inducedSubgraph_verts.mp hv
                exact mem_inducedSubgraph_verts.mpr ⟨hr0.sub.1 v hl1, ((hr0.unreach_iff v).mp hu1).1⟩)
              (round_reach_unreach_iff hwf hr0.toMulti)
              (fun s hs hs1 => hdel0.1 s hs s ⟨Reach.refl s, Reach.refl s⟩ (mem_inducedSubgraph_verts.mp hs1).1)
          have hrec := dirtySeedRoundsFuel_complete_and_height U h'
            (P := (collectRound TG U σ true (fun _ => False)).2.2) (fuel := σ.liveIds.length)
            hr0.wf' hIH1 hb1 (by dsimp only [r0] at hlt; omega)
          exact ⟨hrec.1, by omega⟩
  have htriv_h : letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
      CondHeightBounded (σ.G_heap TG) (SafeState.Unreachable TG σ) σ.liveIds.length := by
    letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
    exact fun xs hc => hc.length_le_verts
  have hU_csr : ∀ o, ¬ SafeState.Unreachable TG σ_csr o := (hcomplete_and_height σ.liveIds.length htriv_h).1
  have hlive_char : ∀ (σ' : SafeState), MultiRoundSoundSpec TG σ σ' →
      (∀ o, ¬ SafeState.Unreachable TG σ' o) →
      ∀ o, o ∈ σ'.liveIds ↔ o ∈ σ.liveIds ∧ (SafeState.Reach_heap TG σ o ∨ σ.isArc o = false) := by
    intro σ' hs' hU' o
    constructor
    · intro ho'
      refine ⟨hs'.sub.1 o ho', ?_⟩
      by_cases harc : σ.isArc o = true
      · apply Or.inl
        exact Classical.byContradiction fun hnr =>
          hU' o ((hs'.unreach_iff o).mpr ⟨⟨harc, hnr⟩, ho'⟩)
      · exact Or.inr (Bool.eq_false_iff.mpr harc)
    · rintro ⟨ho0, hreach | himm⟩
      · exact hs'.reach_sub_live o hreach
      · exact hs'.immortal_survives o ho0 himm
  have hlive_iff : ∀ o, o ∈ σ_csr.liveIds ↔ o ∈ σ_full.liveIds := fun o =>
    (hlive_char σ_csr hs_csr hU_csr o).trans (hlive_char σ_full hs_full hU_full o).symm
  have hroots_eq : σ_csr.roots = σ_full.roots := hs_csr.roots_eq.trans hs_full.roots_eq.symm
  have hedges_iff : ∀ e, e ∈ (σ_csr.G_heap TG).edges ↔ e ∈ (σ_full.G_heap TG).edges := by
    have hdir : ∀ (σ₁ σ₂ : SafeState),
        MultiRoundSoundSpec TG σ σ₁ → MultiRoundSoundSpec TG σ σ₂ →
        (∀ o, o ∈ σ₁.liveIds ↔ o ∈ σ₂.liveIds) →
        ∀ e, e ∈ (σ₁.G_heap TG).edges → e ∈ (σ₂.G_heap TG).edges := by
      intro σ₁ σ₂ hs1 hs2 hl e he1
      obtain ⟨r1, hr1, hslot1, hval1, hdst1⟩ := SafeState.mem_heapEdges_iff.mp he1
      have hsrc1 : e.src ∈ σ₁.liveIds := (σ₁.heap_dom e.src).mp (by simp [hr1])
      have hsrc2 : e.src ∈ σ₂.liveIds := (hl e.src).mp hsrc1
      have hdst2 : e.dst ∈ σ₂.liveIds := (hl e.dst).mp hdst1
      obtain ⟨r0, hr0, hty1, _, hsl1, _⟩ := hs1.surv_pres e.src hsrc1 r1 hr1
      have hsome2 : (σ₂.heap e.src).isSome := (σ₂.heap_dom e.src).mpr hsrc2
      cases hr2 : σ₂.heap e.src with
      | none => simp [hr2] at hsome2
      | some r2 =>
        obtain ⟨r0', hr0', hty2, _, hsl2, _⟩ := hs2.surv_pres e.src hsrc2 r2 hr2
        rw [hr0] at hr0'; cases hr0'
        exact SafeState.mem_heapEdges_iff.mpr
          ⟨r2, hr2, (hty2.trans hty1.symm) ▸ hslot1, (hsl2.trans hsl1.symm) ▸ hval1, hdst2⟩
    intro e
    exact ⟨hdir σ_csr σ_full hs_csr hs_full hlive_iff e,
           hdir σ_full σ_csr hs_full hs_csr (fun o => (hlive_iff o).symm) e⟩
  have hrec_eq : ∀ o r_csr r_full, σ_csr.heap o = some r_csr → σ_full.heap o = some r_full →
      r_csr.ty = r_full.ty ∧ r_csr.immortal = r_full.immortal ∧ r_csr.slots = r_full.slots ∧
      r_csr.hasWeak = r_full.hasWeak ∧ (r_csr.immortal = false → r_csr.rc = r_full.rc) := by
    intro o r_csr r_full hr_csr hr_full
    have ho_csr : o ∈ σ_csr.liveIds := (σ_csr.heap_dom o).mp (by simp [hr_csr])
    have ho_full : o ∈ σ_full.liveIds := (σ_full.heap_dom o).mp (by simp [hr_full])
    obtain ⟨r0, hr0, hty1, himm1, hsl1, hhw1⟩ := hs_csr.surv_pres o ho_csr r_csr hr_csr
    obtain ⟨r0', hr0', hty2, himm2, hsl2, hhw2⟩ := hs_full.surv_pres o ho_full r_full hr_full
    rw [hr0] at hr0'; cases hr0'
    refine ⟨hty1.trans hty2.symm, himm1.trans himm2.symm, hsl1.trans hsl2.symm, hhw1.trans hhw2.symm, ?_⟩
    intro himm_f
    have himm_f2 : r_full.immortal = false := (himm1.trans himm2.symm).symm.trans himm_f
    have hacc1 := hs_csr.wf'.i1_arc_accounting o r_csr hr_csr himm_f
    have hacc2 := hs_full.wf'.i1_arc_accounting o r_full hr_full himm_f2
    rw [hacc1, hacc2, inDeg_eq_of_same_edges hedges_iff o, hroots_eq]
  have hwk_eq : ∀ cb, σ_csr.weakCB cb = σ_full.weakCB cb := by
    intro cb
    rw [hs_csr.weakCB_spec cb, hs_full.weakCB_spec cb]
    cases σ.weakCB cb with
    | none => rfl
    | some wr =>
      simp only [Option.map_some, Option.some.injEq]
      cases wr.target with
      | none => rfl
      | some o =>
        by_cases ho : o ∈ σ_csr.liveIds
        · have ho1 : o ∈ (dirtySeedMajorGC TG U σ).1.liveIds := ho
          have ho2 : o ∈ (majorGC TG U σ).1.liveIds := (hlive_iff o).mp ho
          simp only [ho1, ho2, ite_true]
        · have ho1 : o ∉ (dirtySeedMajorGC TG U σ).1.liveIds := ho
          have ho2 : o ∉ (majorGC TG U σ).1.liveIds := fun h => ho ((hlive_iff o).mpr h)
          simp only [ho1, ho2, ite_false]
  exact ⟨hs_csr.wf', hU_csr, hlive_iff, hroots_eq, hedges_iff, hrec_eq,
    hs_csr.weakIds_eq.trans hs_full.weakIds_eq.symm, hwk_eq,
    fun h hb => (hcomplete_and_height h hb).2⟩

/-- **Tier-3 Debug Cross-Check Contract (`TALQOR_SSCC_VERIFY_FULL_RESCAN=1`, `SPEC.md` §5.5)**:
    Immediately after `dirtySeedMajorGC` finishes, a non-mutating full-`W` Phase 1 + Phase 2
    verification pass MUST observe `verifyFullRescanGammaCount TG σ*_csr = 0` (`reclaimed_extra == 0`). -/
theorem theorem_3C_verify_full_rescan_zero {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) :
    verifyFullRescanGammaCount TG (dirtySeedMajorGC TG U σ).1 = 0 := by
  have ⟨hwf', hU', _⟩ := theorem_3C_dirtySeedMajorGC_refinement U hwf
  unfold verifyFullRescanGammaCount
  dsimp only
  let σ' := (dirtySeedMajorGC TG U σ).1
  let M := markGrayM TG σ' σ'.witnesses
  letI dM : DecidablePred M := decPred M
  let Gamma := whiteGamma TG σ' M
  letI dG : DecidablePred Gamma := decPred Gamma
  exact cardIn_eq_zero_iff.mpr fun w _ hgw => by
    have harc : σ'.isArc w = true := hwf'.isCycObj_isArc (markGrayM_subset_cyc hgw.1)
    have hnr : ¬ SafeState.Reach_heap TG σ' w := fun hreach =>
      reach_disjoint_gamma hwf' hreach hgw
    exact hU' w ⟨harc, hnr⟩

end Theorem3C

/-! ## 5.5.5 Uniform Instantiation Corollaries (Base SSCC & Major-GC DFS-FVS, `SPEC.md` §5.5 & §6.1) -/

section UniformInstantiation

/-- Oracle supplying an `SCCDecomp` and 3-color `DFSForest` for any induced subgraph `G[D]`. -/
structure DfsFvsOracle where
  sccOf : ∀ (G : MultiGraph ObjId SlotId), SCCDecomp G
  dfsOf : ∀ (G : MultiGraph ObjId SlotId), DFSForest G

/-- **Major-GC DFS-FVS Admissible Survivor Operator (`--sscc-compress-fvs`, `SPEC.md` §5.1 & §6.1)**:
    On non-trivial SCCs of `G_heap(σ)[D]` (which equals `G_cyc(σ)[D]` since `D ⊆ V_cyc`), runs
    `Compression.dfsFvsSurvivors` selecting `min(|F_K|, |W_K|)` monotonically; on trivial SCCs of
    `D`, discards drained `W_0` while keeping undrained `S_old_1 ∩ D` untouched on CSR Round `r ≥ 1`. -/
noncomputable def dfsFvsSurvivorOp (TG : TypeGraph) (oracle : DfsFvsOracle) :
    SurvivorOperator TG where
  select σ W0 D S_old1 :=
    letI : DecidablePred D := decPred D
    letI : DecidablePred (fun v => W0 v ∨ S_old1 v) := decPred _
    let H := inducedSubgraph (σ.G_heap TG) D
    let S := oracle.sccOf H
    let F := oracle.dfsOf H
    fun v => dfsFvsSurvivors S F (fun x => W0 x ∨ S_old1 x) v ∨
      (S_old1 v ∧ D v ∧ S.isNonTrivial (S.sccId v) = false)
  subset_D := by
    intro σ W0 D S_old1 _ _ v hv
    letI : DecidablePred D := decPred D
    rcases hv with hsel | ⟨_, hD, _⟩
    · exact (mem_inducedSubgraph_verts.mp hsel.1).2
    · exact hD
  dfvs_D := by
    intro σ W0 D S_old1 hdecD hdecSel hwf hpart hD_cyc
    have heqD : hdecD = decPred D := Subsingleton.elim _ _
    subst heqD
    letI : DecidablePred D := decPred D
    letI : DecidablePred (fun v => W0 v ∨ S_old1 v) := decPred _
    let H_cl := inducedSubgraph (σ.G_heap TG) D
    have hW_dfvs : IsDFVS H_cl (fun x => W0 x ∨ S_old1 x) := by
      intro v hcyc
      refine hwf.i5_dfvs v (hcyc.mono fun e he => ?_)
      have ⟨heH, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
      have he0 := (mem_inducedSubgraph_edges.mp heH).1
      exact mem_inducedSubgraph_edges.mpr
        ⟨he0, fun hw => hns ((hpart e.src).mp hw), fun hw => hnd ((hpart e.dst).mp hw)⟩
    have hadm := theorem_6_2_dfsFvs_admissible (oracle.sccOf H_cl) (oracle.dfsOf H_cl) hW_dfvs
    intro v hcyc
    refine hadm.2 v (hcyc.mono fun e he => ?_)
    have ⟨he1, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
    have ⟨he0, hDs, hDd⟩ := mem_inducedSubgraph_edges.mp he1
    exact mem_inducedSubgraph_edges.mpr
      ⟨mem_inducedSubgraph_edges.mpr ⟨he0, hDs, hDd⟩,
       fun h => hns (Or.inl h), fun h => hnd (Or.inl h)⟩

/-- **Uniform Instantiation Corollary 1 — Base SSCC (`--cycle-collector=sscc`)**:
    Instantiates Theorems 2 (Soundness), 3A (Major GC Completeness), 3C (Dirty-Seed Refinement +
    `TALQOR_SSCC_VERIFY_FULL_RESCAN`), and 5 (Termination `≤ |V| + 1` & `≤ h + 1`) for Base SSCC! -/
theorem uniform_instantiation_base_sscc {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ) :
    let U := baseSurvivorOp TG
    MultiRoundSoundSpec TG σ (majorGC TG U σ).1 ∧
    (∀ o, ¬ SafeState.Unreachable TG (majorGC TG U σ).1 o) ∧
    (majorGC TG U σ).2 ≤ σ.liveIds.length + 1 ∧
    WF TG (dirtySeedMajorGC TG U σ).1 ∧
    (∀ o, ¬ SafeState.Unreachable TG (dirtySeedMajorGC TG U σ).1 o) ∧
    (∀ o, o ∈ (dirtySeedMajorGC TG U σ).1.liveIds ↔ o ∈ (majorGC TG U σ).1.liveIds) ∧
    (dirtySeedMajorGC TG U σ).2 ≤ σ.liveIds.length + 1 ∧
    verifyFullRescanGammaCount TG (dirtySeedMajorGC TG U σ).1 = 0 := by
  let U := baseSurvivorOp TG
  have h2 := theorem_2_majorGC_sound U hwf
  have h3a := theorem_3A_majorGC_complete U hwf
  have h5a := theorem_5_3_majorGC_termination U hwf
  have h3c := theorem_3C_dirtySeedMajorGC_refinement U hwf
  have h5c := theorem_5_3_dirtySeedMajorGC_termination U hwf
  have hver := theorem_3C_verify_full_rescan_zero U hwf
  exact ⟨h2, h3a.2.1, h5a.1, h3c.1, h3c.2.1, h3c.2.2.1, h5c.1, hver⟩

/-- **Uniform Instantiation Corollary 2 — Major-GC DFS-FVS (`--sscc-compress-fvs`, Theorem 6.2(3))**:
    Instantiates Theorems 2 (Soundness), 3A (Major GC Completeness), 3C (Dirty-Seed Refinement +
    `TALQOR_SSCC_VERIFY_FULL_RESCAN`), and 5 (Termination) uniformly for Major-GC DFS-FVS! -/
theorem uniform_instantiation_dfs_fvs {TG : TypeGraph} (oracle : DfsFvsOracle)
    {σ : SafeState} (hwf : WF TG σ) :
    let U := dfsFvsSurvivorOp TG oracle
    MultiRoundSoundSpec TG σ (majorGC TG U σ).1 ∧
    (∀ o, ¬ SafeState.Unreachable TG (majorGC TG U σ).1 o) ∧
    (majorGC TG U σ).2 ≤ σ.liveIds.length + 1 ∧
    WF TG (dirtySeedMajorGC TG U σ).1 ∧
    (∀ o, ¬ SafeState.Unreachable TG (dirtySeedMajorGC TG U σ).1 o) ∧
    (∀ o, o ∈ (dirtySeedMajorGC TG U σ).1.liveIds ↔ o ∈ (majorGC TG U σ).1.liveIds) ∧
    (dirtySeedMajorGC TG U σ).2 ≤ σ.liveIds.length + 1 ∧
    verifyFullRescanGammaCount TG (dirtySeedMajorGC TG U σ).1 = 0 := by
  let U := dfsFvsSurvivorOp TG oracle
  have h2 := theorem_2_majorGC_sound U hwf
  have h3a := theorem_3A_majorGC_complete U hwf
  have h5a := theorem_5_3_majorGC_termination U hwf
  have h3c := theorem_3C_dirtySeedMajorGC_refinement U hwf
  have h5c := theorem_5_3_dirtySeedMajorGC_termination U hwf
  have hver := theorem_3C_verify_full_rescan_zero U hwf
  exact ⟨h2, h3a.2.1, h5a.1, h3c.1, h3c.2.1, h3c.2.2.1, h5c.1, hver⟩

end UniformInstantiation

/-! ## 5.6 Theorem 3B — Automatic Scheduling Liveness & All 4 Non-Liveness Boundary Counterexamples -/

section Theorem3B

/-- Minimum threshold floor `T_min = 4096` (`runtime_sscc.rs:57`). -/
def T_min : Nat := 4096

/-- Minor GC witness-count threshold `T_minor(L) := max(4096, ⌊L / 2⌋)`. -/
def T_minor (L : Nat) : Nat := max T_min (L / 2)

/-- Major GC allocation-counter threshold `T_major(|S_old|, L) := max(4096, 2 * |S_old|, ⌊L / 2⌋)`. -/
def T_major (sOldLen L : Nat) : Nat := max T_min (max (2 * sOldLen) (L / 2))

/-- **Exact Inclusive `>=` Threshold Budget Lemma (`SPEC.md` §5.6 Step 2)**:
    Given initial live cycle-capable count `L1`, initial counter offset `ctr1`, and sub-critical
    old-witness growth bound `q * sOld ≤ q * M_old + p * k` with `q > 0` and `2 * p < q`
    (rational slope `ρ = p / q < 1/2`), there exists an explicit positive integer budget `k* ≥ 1`
    at which `ctr1 + k* ≥ T_major sOld L` holds **with inclusive `>=`** (including exact equality)! -/
theorem explicit_k_star_crosses_T_major (L1 ctr1 M_old p q : Nat) (hq : 0 < q) (hrho : 2 * p < q) :
    let d := q - 2 * p
    let k_star := max 1 (max (T_min - ctr1) (max (L1 - 2 * ctr1) ((2 * q * M_old) / d + 1)))
    k_star ≥ 1 ∧
    ∀ sOld L,
      L ≤ L1 + k_star →
      q * sOld ≤ q * M_old + p * k_star →
      ctr1 + k_star ≥ T_major sOld L := by
  intro d k_star
  have hd_pos : 0 < d := by omega
  refine ⟨Nat.le_max_left .., fun sOld L hL hsOld => ?_⟩
  have hk1 : T_min - ctr1 ≤ k_star :=
    Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have hk2 : L1 - 2 * ctr1 ≤ k_star :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) (Nat.le_max_right ..)
  have hk3 : (2 * q * M_old) / d + 1 ≤ k_star :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) (Nat.le_max_right ..)
  -- Inequality 1: `ctr1 + k_star ≥ T_min = 4096`
  have hineq1 : T_min ≤ ctr1 + k_star := by omega
  -- Inequality 2: `ctr1 + k_star ≥ L / 2` (since `2 * (ctr1 + k_star) ≥ L1 + k_star ≥ L`)
  have hineq2 : L / 2 ≤ ctr1 + k_star := by omega
  -- Inequality 3: `ctr1 + k_star ≥ 2 * sOld` (since `d * k_star ≥ 2 * q * M_old`, so `q * (2 * sOld) ≤ q * (ctr1 + k_star)`)
  have hmul_k : 2 * q * M_old ≤ d * k_star := by
    have hdiv := Nat.div_add_mod (2 * q * M_old) d
    have hmod : (2 * q * M_old) % d < d := Nat.mod_lt _ hd_pos
    have h1 : 2 * q * M_old < d * ((2 * q * M_old) / d + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have h2 : d * ((2 * q * M_old) / d + 1) ≤ d * k_star := Nat.mul_le_mul_left d hk3
    omega
  have hq_2s : q * (2 * sOld) ≤ q * (ctr1 + k_star) := by
    have h1 : q * (2 * sOld) = 2 * (q * sOld) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
    have h2 : 2 * (q * sOld) ≤ 2 * (q * M_old + p * k_star) := Nat.mul_le_mul_left 2 hsOld
    have h3 : 2 * (q * M_old + p * k_star) = 2 * q * M_old + (2 * p) * k_star := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have h4 : d * k_star + (2 * p) * k_star = q * k_star := by
      rw [← Nat.add_mul]
      have : d + 2 * p = q := by omega
      rw [this]
    have h5 : q * k_star ≤ q * (ctr1 + k_star) := Nat.mul_le_mul_left q (Nat.le_add_left k_star ctr1)
    omega
  have hineq3 : 2 * sOld ≤ ctr1 + k_star := Nat.le_of_mul_le_mul_left hq_2s hq
  unfold T_major
  omega

/-- Number of live cycle-capable objects `L(σ) := |V_cyc(σ)|` (`runtime_sscc.rs`). -/
def liveCycCount (TG : TypeGraph) (σ : SafeState) : Nat :=
  (σ.liveIds.filter (fun o => σ.isCycObj TG o)).length

/-- Abstract generational execution trace satisfying Talqor's exact automatic scheduling mechanics
    (`SPEC.md` §5.6, `runtime_sscc.rs:57-103, 299-355`). -/
structure GenTrace (TG : TypeGraph) where
  state : Nat → SafeState
  wf : ∀ t, WF TG (state t)
  /-- `true` iff step `t → t + 1` is a strictly cycle-capable allocation event (`MayCycle(ty) = true`). -/
  isCycAlloc : Nat → Bool
  /-- `true` iff step `t → t + 1` executes a `MajorGC` (full-drain or Dirty-Seed CSR). -/
  isMajor : Nat → Bool
  /-- `true` iff step `t → t + 1` executes a `MinorGC`. -/
  isMinor : Nat → Bool
  /-- By Theorem 3A / 3C, every `MajorGC` leaves `U = ∅`. -/
  major_reclaims_all : ∀ t, isMajor t = true → ∀ o, ¬ SafeState.Unreachable TG (state (t + 1)) o
  /-- Only cycle-capable allocations increase `liveCycCount` (by at most `+1`). -/
  liveCyc_step : ∀ t, isMajor t = false →
    liveCycCount TG (state (t + 1)) ≤ liveCycCount TG (state t) + if isCycAlloc t then 1 else 0
  /-- While `S_old` remains non-empty across a non-Major step, `allocCtr` increments by `+1` iff `isCycAlloc t`. -/
  allocCtr_step_nonempty : ∀ t, isMajor t = false →
    (state t).sOld ≠ [] → (state (t + 1)).sOld ≠ [] →
    (state (t + 1)).allocCtr = (state t).allocCtr + if isCycAlloc t then 1 else 0
  /-- Inclusive `>=` automatic Major GC trigger after a cycle-capable allocation while `S_old ≠ []`. -/
  major_trigger : ∀ t, isMajor t = false → isCycAlloc t = true →
    (state t).sOld ≠ [] → (state (t + 1)).sOld ≠ [] →
    (state (t + 1)).allocCtr ≥ T_major (state (t + 1)).sOld.length (liveCycCount TG (state (t + 1))) →
    isMajor (t + 1) = true
  /-- Inclusive `>=` automatic Minor GC trigger (`SPEC.md` §5.6, `runtime_sscc.rs`):
      whenever `|S_new| ≥ T_minor(L)` at a non-Major safe point `t`, automatic `MinorGC` fires. -/
  minor_trigger : ∀ t, isMajor t = false →
    (state t).sNew.length ≥ T_minor (liveCycCount TG (state t)) →
    isMinor t = true
  /-- A `MinorGC` drains `S_new` (`(state (t + 1)).sNew = []`), promoting surviving cyclic witnesses into `S_old`. -/
  minor_drains_sNew : ∀ t, isMinor t = true → (state (t + 1)).sNew = []
  /-- Any persistently strongly unreachable object `o` that is never reclaimed eventually reaches a
      stabilization point `t* ≥ t0` after which if `S_old` is non-empty after a `MinorGC` (or never
      empties), it stays non-empty continuously until `MajorGC` fires (the surviving source SCC `K`
      of `U_o` cannot be mutated, ARC-freed, or reclaimed once `U_o` stabilizes; `SPEC.md` §5.6 Step 1). -/
  persistent_sOld_sticky : ∀ t0 o,
    (∀ t ≥ t0, o ∈ (state t).liveIds → SafeState.Unreachable TG (state t) o) →
    (∀ t ≥ t0, o ∈ (state t).liveIds) →
    ∃ t_star ≥ t0,
      (∀ t ≥ t_star, (state t).sNew ≠ [] ∨ (state t).sOld ≠ []) ∧
      (∀ t ≥ t_star, isMinor t = true →
        ∀ t' ≥ t + 1, (∀ j, t + 1 ≤ j → j < t' → isMajor j = false) → (state t').sOld ≠ [])

/-- Exact count of strictly cycle-capable allocation events (`isCycAlloc = true`) in `[t1, t1 + m)`. -/
def cycAllocCount {TG : TypeGraph} (tr : GenTrace TG) (t1 : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => cycAllocCount tr t1 m + if tr.isCycAlloc (t1 + m) then 1 else 0

/-- **Definition 5.2 (Persistently Strongly Unreachable Object)** (`SPEC.md` §5.6). -/
def PersistentlyStronglyUnreachable {TG : TypeGraph} (tr : GenTrace TG) (t0 : Nat) (o : ObjId) : Prop :=
  ∀ t ≥ t0, o ∈ (tr.state t).liveIds → SafeState.Unreachable TG (tr.state t) o

/-- **(F1 — Sub-Critical Live-Witness Growth in Cycle-Capable Allocations)** (`SPEC.md` §5.6):
    Rational slope `ρ = p / q < 1 / 2` (`0 < q ∧ 2 * p < q`). -/
def FairF1 {TG : TypeGraph} (tr : GenTrace TG) (t0 : Nat) : Prop :=
  ∃ M_old p q : Nat, 0 < q ∧ 2 * p < q ∧
    ∀ t1 ≥ t0, (tr.state t1).sOld ≠ [] →
      ∀ m, (∀ j, t1 ≤ j → j < t1 + m → tr.isMajor j = false) →
        q * (tr.state (t1 + m)).sOld.length ≤ q * M_old + p * cycAllocCount tr t1 m

/-- **(F2 — Cycle-Capable Allocation Fairness)** (`SPEC.md` §5.6):
    Whenever `S_old ≠ []` persists without a `MajorGC`, arbitrarily many cycle-capable allocation
    events occur (specifically, for every `k ≥ 1`, there exists a step `t1 + m` with `isCycAlloc (t1 + m) = true`
    achieving cumulative count `cycAllocCount tr t1 (m + 1) = k`). -/
def FairF2 {TG : TypeGraph} (tr : GenTrace TG) (t0 : Nat) : Prop :=
  ∀ t1 ≥ t0, (∀ m, tr.isMajor (t1 + m) = false ∧ (tr.state (t1 + m)).sOld ≠ []) →
    ∀ k ≥ 1, ∃ m, tr.isCycAlloc (t1 + m) = true ∧ cycAllocCount tr t1 (m + 1) = k

/-- **(F3 — Pure Automatic Small-`S_new` Promotion Fairness)** (`SPEC.md` §5.6, Phase 6A E6):
    Whenever `S_old = []` and `S_new ≠ []`, eventually `|S_new|` reaches the automatic Minor-GC
    threshold `T_minor(L)` (triggering automatic `MinorGC` via `GenTrace.minor_trigger` and
    promoting surviving cyclic witnesses into `S_old`). Strictly no explicit `MajorGC` disjunct
    is permitted in `(F3)`. -/
def FairF3 {TG : TypeGraph} (tr : GenTrace TG) (t0 : Nat) : Prop :=
  ∀ t ≥ t0, (tr.state t).sOld = [] → (tr.state t).sNew ≠ [] →
    ∃ t' ≥ t, (tr.state t').sNew.length ≥ T_minor (liveCycCount TG (tr.state t'))

/-- Helper: across a Major-GC-free, non-empty-`S_old` suffix `[t1, t1 + m]`, exact counter value
    `allocCtr(t1 + m) = allocCtr(t1) + cycAllocCount(t1, m)` and `liveCyc(t1 + m) ≤ liveCyc(t1) + cycAllocCount(t1, m)`. -/
private theorem genTrace_suffix_bounds {TG : TypeGraph} (tr : GenTrace TG) (t1 : Nat) :
    ∀ m,
      (∀ j ≤ m, tr.isMajor (t1 + j) = false ∧ (tr.state (t1 + j)).sOld ≠ []) →
      (tr.state (t1 + m)).allocCtr = (tr.state t1).allocCtr + cycAllocCount tr t1 m ∧
      liveCycCount TG (tr.state (t1 + m)) ≤ liveCycCount TG (tr.state t1) + cycAllocCount tr t1 m := by
  intro m
  induction m with
  | zero => intro _; simp [cycAllocCount]
  | succ m ih =>
    intro hall
    have ⟨hctr_m, hL_m⟩ := ih fun j hj => hall j (Nat.le_succ_of_le hj)
    have hnm : tr.isMajor (t1 + m) = false := (hall m (Nat.le_succ m)).1
    have hne_m : (tr.state (t1 + m)).sOld ≠ [] := (hall m (Nat.le_succ m)).2
    have hne_s : (tr.state (t1 + m + 1)).sOld ≠ [] := (hall (m + 1) (Nat.le_refl _)).2
    have hctr_step := tr.allocCtr_step_nonempty (t1 + m) hnm hne_m hne_s
    have hL_step := tr.liveCyc_step (t1 + m) hnm
    have heq_idx : t1 + (m + 1) = t1 + m + 1 := by omega
    rw [heq_idx]
    unfold cycAllocCount
    omega

/-- **Theorem 3B (Automatic Scheduling Liveness for Persistently Strongly Unreachable Objects)** (`SPEC.md` §5.6):
    Under fairness `(F1, F2, F3)`, every persistently strongly unreachable object `o ∈ U(σ_{t_0})`
    is eventually reclaimed automatically (`∃ t2 ≥ t0, o ∉ (tr.state t2).liveIds`). -/
theorem theorem_3B_automatic_liveness {TG : TypeGraph} (tr : GenTrace TG)
    {t0 : Nat} {o : ObjId}
    (hpers : PersistentlyStronglyUnreachable tr t0 o)
    (hF1 : FairF1 tr t0) (hF2 : FairF2 tr t0) (hF3 : FairF3 tr t0) :
    ∃ t2 ≥ t0, o ∉ (tr.state t2).liveIds := by
  exact Classical.byContradiction fun hnever => by
    have halways_live : ∀ t ≥ t0, o ∈ (tr.state t).liveIds := fun t ht =>
      Classical.byContradiction fun hnot => hnever ⟨t, ht, hnot⟩
    have hno_major : ∀ t ≥ t0, tr.isMajor t = false := by
      intro t ht
      cases hm : tr.isMajor t with
      | false => rfl
      | true =>
        exfalso
        have hnotU := tr.major_reclaims_all t hm o
        have hU := hpers (t + 1) (by omega) (halways_live (t + 1) (by omega))
        exact hnotU hU
    -- Obtain stabilization step `t_star ≥ t0`
    obtain ⟨t_star, ht_star, hW_ne, hsticky⟩ := tr.persistent_sOld_sticky t0 o hpers halways_live
    -- Step 1: Establish a persistent `S_old ≠ []` suffix starting at some `t1 ≥ t_star`!
    have hex_t1 : ∃ t1 ≥ t0, ∀ m, tr.isMajor (t1 + m) = false ∧ (tr.state (t1 + m)).sOld ≠ [] := by
      by_cases hnever_empty : ∀ t ≥ t_star, (tr.state t).sOld ≠ []
      · exact ⟨t_star, ht_star, fun m => ⟨hno_major _ (by omega), hnever_empty _ (by omega)⟩⟩
      · have hex_empty : ∃ t' ≥ t_star, (tr.state t').sOld = [] :=
          Classical.byContradiction fun hno =>
            hnever_empty fun t ht hnil => hno ⟨t, ht, hnil⟩
        obtain ⟨t', ht', hsOld_nil⟩ := hex_empty
        have hsNew_ne : (tr.state t').sNew ≠ [] := by
          rcases hW_ne t' ht' with hn | ho'
          · exact hn
          · exact absurd hsOld_nil ho'
        obtain ⟨t_min, ht_min, hge_minor⟩ := hF3 t' (by omega) hsOld_nil hsNew_ne
        have hmin : tr.isMinor t_min = true :=
          tr.minor_trigger t_min (hno_major t_min (by omega)) hge_minor
        refine ⟨t_min + 1, by omega, fun m => ⟨hno_major _ (by omega), ?_⟩⟩
        exact hsticky t_min (by omega) hmin (t_min + 1 + m) (by omega)
          (fun j hj _ => hno_major j (by omega))
    obtain ⟨t1, ht1, hpers_old⟩ := hex_t1
    -- Step 2: Apply explicit `k*` threshold lemma + (F1) + (F2) to force `isMajor` -> contradiction!
    obtain ⟨M_old, p, q, hq, hrho, hF1_bound⟩ := hF1
    let L1 := liveCycCount TG (tr.state t1)
    let ctr1 := (tr.state t1).allocCtr
    obtain ⟨hk_pos, hk_cross⟩ := explicit_k_star_crosses_T_major L1 ctr1 M_old p q hq hrho
    let d := q - 2 * p
    let k_star := max 1 (max (T_min - ctr1) (max (L1 - 2 * ctr1) ((2 * q * M_old) / d + 1)))
    obtain ⟨m, hcyc_m, hcnt_m⟩ := hF2 t1 ht1 hpers_old k_star hk_pos
    have ⟨hctr_eq, hL_le⟩ := genTrace_suffix_bounds tr t1 (m + 1) (fun j _ => hpers_old j)
    have hsOld_le : q * (tr.state (t1 + (m + 1))).sOld.length ≤ q * M_old + p * k_star := by
      rw [← hcnt_m]
      exact hF1_bound t1 ht1 (hpers_old 0).2 (m + 1) (fun j hj1 _ => hno_major j (by omega))
    have hL_le' : liveCycCount TG (tr.state (t1 + (m + 1))) ≤ L1 + k_star := by
      rw [← hcnt_m]; exact hL_le
    have hctr_ge : (tr.state (t1 + (m + 1))).allocCtr ≥
        T_major (tr.state (t1 + (m + 1))).sOld.length (liveCycCount TG (tr.state (t1 + (m + 1)))) := by
      rw [hctr_eq, hcnt_m]
      exact hk_cross _ _ hL_le' hsOld_le
    have heq_step : t1 + (m + 1) = t1 + m + 1 := by omega
    rw [heq_step] at hctr_ge
    have hmaj_fires : tr.isMajor (t1 + m + 1) = true :=
      tr.major_trigger (t1 + m) (hpers_old m).1 hcyc_m (hpers_old m).2 (heq_step ▸ (hpers_old (m + 1)).2) hctr_ge
    have hmaj_false : tr.isMajor (t1 + m + 1) = false := hno_major _ (by omega)
    rw [hmaj_false] at hmaj_fires; cases hmaj_fires

/-- **Theorem 3B Equivalent Form (`Unreachable → ◇(Reclaimed ∨ WeakResurrected)`)** (`SPEC.md` §5.6):
    Dropping the persistence premise yields the exact disjunction: under `(F1, F2, F3)`, any object
    `o` is eventually either reclaimed (`o ∉ liveIds`) or resurrected into `Reach_heap` (possible
    only via `WeakUpgrade`!). -/
theorem theorem_3B_reclaimed_or_weak_resurrected {TG : TypeGraph} (tr : GenTrace TG)
    {t0 : Nat} {o : ObjId} (ho_arc : ∀ t ≥ t0, o ∈ (tr.state t).liveIds → (tr.state t).isArc o = true)
    (hF1 : FairF1 tr t0) (hF2 : FairF2 tr t0) (hF3 : FairF3 tr t0) :
    ∃ t2 ≥ t0, o ∉ (tr.state t2).liveIds ∨ SafeState.Reach_heap TG (tr.state t2) o := by
  by_cases hres : ∃ t ≥ t0, o ∈ (tr.state t).liveIds ∧ SafeState.Reach_heap TG (tr.state t) o
  · obtain ⟨t, ht, _, hr⟩ := hres
    exact ⟨t, ht, Or.inr hr⟩
  · have hpers : PersistentlyStronglyUnreachable tr t0 o := fun t ht hlive =>
      ⟨ho_arc t ht hlive, fun hr => hres ⟨t, ht, hlive, hr⟩⟩
    obtain ⟨t2, ht2, hrecl⟩ := theorem_3B_automatic_liveness tr hpers hF1 hF2 hF3
    exact ⟨t2, ht2, Or.inl hrecl⟩

/-- **Quiescence Fallback Corollary (Explicit `MajorGC` Without Automatic Fairness)**
    (`SPEC.md` §5.6 Remark, Phase 6A E6):
    If a program enters quiescence (so automatic fairness `(F1)`/`(F2)`/`(F3)` ceases, as in
    Boundaries 1–3), invoking an explicit `MajorGC` — either full-drain `majorGC` (Theorem 3A) or
    2-tier Dirty-Seed CSR `dirtySeedMajorGC` (Theorem 3C) — on any well-formed state `σ`
    deterministically and immediately reclaims every unreachable object `o ∈ U(σ)`, restoring
    `WF TG σ*` with `U(σ*) = ∅`. -/
theorem theorem_3B_quiescence_explicit_majorGC_fallback {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) :
    let σ_full := (majorGC TG U σ).1
    let σ_csr := (dirtySeedMajorGC TG U σ).1
    WF TG σ_full ∧
    (∀ o, SafeState.Unreachable TG σ o → o ∉ σ_full.liveIds) ∧
    (∀ o, ¬ SafeState.Unreachable TG σ_full o) ∧
    WF TG σ_csr ∧
    (∀ o, SafeState.Unreachable TG σ o → o ∉ σ_csr.liveIds) ∧
    (∀ o, ¬ SafeState.Unreachable TG σ_csr o) := by
  intro σ_full σ_csr
  have hs_full := theorem_2_majorGC_sound U hwf
  have ⟨hwf_full, hU_full, _⟩ := theorem_3A_majorGC_complete U hwf
  have hs_csr := theorem_2_dirtySeedMajorGC_sound U hwf
  have ⟨hwf_csr, hU_csr, _⟩ := theorem_3C_dirtySeedMajorGC_refinement U hwf
  refine ⟨hwf_full, ?_, hU_full, hwf_csr, ?_, hU_csr⟩
  · intro o ho hmem
    exact hU_full o ((hs_full.unreach_iff o).mpr ⟨ho, hmem⟩)
  · intro o ho hmem
    exact hU_csr o ((hs_csr.unreach_iff o).mpr ⟨ho, hmem⟩)

/-- **Trace-Level Quiescence Fallback Lemma (`SPEC.md` §5.6 Remark, Phase 6A E6)**:
    Without any automatic fairness `(F1)`/`(F2)`/`(F3)`, if an explicit `MajorGC` executes at any
    step `t ≥ t0` of `tr` (`tr.isMajor t = true`), then every persistently strongly unreachable
    object `o` is reclaimed at `t + 1` (`o ∉ (tr.state (t + 1)).liveIds`). -/
theorem theorem_3B_trace_explicit_majorGC_fallback {TG : TypeGraph} (tr : GenTrace TG)
    {t0 t : Nat} {o : ObjId} (ht : t ≥ t0) (hmaj : tr.isMajor t = true)
    (hpers : PersistentlyStronglyUnreachable tr t0 o) :
    o ∉ (tr.state (t + 1)).liveIds := by
  intro hlive
  exact tr.major_reclaims_all t hmaj o (hpers (t + 1) (by omega) hlive)

/-! ### 5.6.1 Formal Mechanization of All Four Non-Liveness Boundary Counterexamples (`SPEC.md` §5.6) -/

/-- **Boundary 1 (Small-`S_new` Quiescence)**: When `1 ≤ |S_new| < 4096` and `S_old = 0`, empty-`S_old`
    suppression keeps `allocCtr = 0 < T_major` and `|S_new| < T_minor(L)` across arbitrarily many
    cycle-capable allocations `k`, so neither `MinorGC` nor `MajorGC` ever triggers automatically! -/
theorem boundary_1_small_sNew_quiescence (sNewLen : Nat) (hsmall : sNewLen < T_min) :
    ∀ k : Nat,
      let L := sNewLen + k
      let allocCtr := 0
      sNewLen < T_minor L ∧ allocCtr < T_major 0 L := by
  intro k
  unfold T_minor T_major T_min at *
  omega

/-- **Boundary 2 (Leaf-Only Allocations While `|S_old| > 0`)**: When `|S_old| ≥ 1` and the mutator
    performs only leaf / non-cycle-capable allocations (`isCycAlloc = false`), `allocCtr` stays
    frozen at `ctr0 < 4096 ≤ T_major`, so `MajorGC` never triggers automatically! -/
theorem boundary_2_leaf_only_allocs (sOldLen L ctr0 : Nat) (hctr : ctr0 < T_min) :
    ∀ leafAllocs : Nat,
      let ctrAfter := ctr0 + 0 * leafAllocs
      ctrAfter < T_major sOldLen L := by
  intro _
  unfold T_major T_min at *
  omega

/-- **Boundary 3 (Critical `|S_old|` Growth Rate `r ≥ 1/2`)**: When live cyclic witnesses promote
    into `S_old` at rate `r = 1/2` (`|S_old(k)| = 2048 + k / 2`) alongside `allocCtr(k) = k` and
    `L(k) = 4096 + k`, `allocCtr(k) < T_major(|S_old(k)|, L(k))` holds for EVERY `k : Nat`, so
    `allocCtr` NEVER catches up to `T_major`! -/
theorem boundary_3_critical_growth_rate_half :
    ∀ k : Nat,
      let sOldLen := 2048 + k / 2
      let L := 4096 + k
      let allocCtr := k
      allocCtr < T_major sOldLen L := by
  intro k
  unfold T_major T_min
  omega

/-- Concrete unreachable 1-cycle state with a live weak control block targeting node `0`
    (`Boundary 4 — Weak-Reference Resurrection`). -/
def ceB4_weakCycleState : SafeState where
  liveIds := [0]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 1, false, fun s => if s = 0 then some (Val.ptr 0) else none, true, true⟩
    else none
  heap_dom := fun o => by by_cases h : o = 0 <;> simp [h]
  roots := fun _ => 0
  weakIds := [0]
  weakIds_nodup := by decide
  weakCB := fun cb => if cb = 0 then some ⟨some 0, 1⟩ else none
  weakCB_dom := fun cb => by by_cases h : cb = 0 <;> simp [h]
  sNew := [0]
  sNew_nodup := by decide
  sOld := []
  sOld_nodup := by decide
  allocCtr := 0

/-- **Boundary 4 (Weak-Reference Resurrection)**: Object `0` in `ceB4_weakCycleState` is strongly
    unreachable (`SafeState.Unreachable TG σ 0`, living on an unreachable self-loop `0 -> 0` with
    `roots = 0`, `rc = 1`), yet executing `WeakUpgrade` (`execWeakUpgrade σ 0`) before `MajorGC`
    resurrects `0` back into `Reach_heap` (`¬ SafeState.Unreachable TG σ' 0`)! -/
theorem boundary_4_weak_resurrection (TG : TypeGraph) :
    let σ' := execWeakUpgrade ceB4_weakCycleState 0
    SafeState.Unreachable TG ceB4_weakCycleState 0 ∧
    SafeState.Reach_heap TG σ' 0 ∧
    ¬ SafeState.Unreachable TG σ' 0 := by
  intro σ'
  have hunreach0 : SafeState.Unreachable TG ceB4_weakCycleState 0 := by
    refine ⟨by decide, fun ⟨_, r0, hr0, _⟩ => ?_⟩
    simp [SafeState.rootSupp, ceB4_weakCycleState] at hr0
  have hreach1 : SafeState.Reach_heap TG σ' 0 := by
    refine ⟨?_, 0, ?_, Reach.refl 0⟩
    · simp [SafeState.G_heap, σ', execWeakUpgrade, execAddRoot, SafeState.setRc, SafeState.updateObj,
        SafeState.incRoot, ceB4_weakCycleState]
    · simp [SafeState.rootSupp, σ', execWeakUpgrade, execAddRoot, SafeState.setRc,
        SafeState.updateObj, SafeState.incRoot, ceB4_weakCycleState]
  exact ⟨hunreach0, hreach1, fun h => h.2 hreach1⟩

end Theorem3B

end SSCC
