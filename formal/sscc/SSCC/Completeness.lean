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
- **Direction 4B — Cascade-Only Narrow Dirty-Seed Refinement (`P_r^{casc}` & `P_r^{casc+}`)**:
  `cascadeReleaseNarrow`, `collectRoundNarrow`, `dirtySeedMajorGCNarrow`,
  `lemma_4B_1_cascadeReleaseNarrow`, `narrowDirtySeed_step_preserves_IH`,
  `theorem_4B_narrowDirtySeedMajorGC_refinement`, `theorem_4B_verify_full_rescan_zero`,
  `uniform_instantiation_narrow_base_sscc`, `uniform_instantiation_narrow_dfs_fvs`, strict
  live-target separation (`narrow_eliminates_live_target_rescan`), and two machine-checked
  sharpness boundary counterexamples (`sharpness_ce1_witness_only_filter_incomplete`,
  `sharpness_ce2_noncyc_cascade_parent_only_incomplete`).
- **Direction 2 — Strengthened Theorem 3B-AI (`T_major_AI`, `DecoupledGenTrace`, `FairF2_W`)**:
  `explicit_k_star_crosses_T_major_general`, `explicit_k_star_crosses_T_major_AI`,
  `boundary_3_eliminated_under_AI`, `theorem_3B_AI_automatic_liveness`, and
  `theorem_3B_AI_reclaimed_or_weak_resurrected` — proving pure automatic liveness under
  `FairF2_W` alone (eliminating both `(F1)` / Boundary 3 and `(F3)` / Boundary 1).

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

/-- **Theorem 5.9 / 5.3 Refinement (`minorGC_reclaims_sNew_seeded_sourceSCC`)**:
    In any well-formed state `σ`, if a source SCC `K` of `U(σ)` intersects `σ.sNew`, then
    `minorGC TG U σ` (`fullDrain = false`, `P_extra = ∅`) directly reclaims every vertex of `K`
    (`K ⊆ Γ`, so `∀ x ∈ K, x ∉ (minorGC TG U σ).1.liveIds` and `k = |Γ| > 0`), rather than
    promoting `K` into `S_old`. -/
theorem minorGC_reclaims_sNew_seeded_sourceSCC {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) {s : ObjId}
    (hs : letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
          InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s)
    (hseeded : letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
               ∃ u, SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s u ∧
                 u ∈ σ.sNew) :
    let res := minorGC TG U σ
    letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
    (∀ x, SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s x →
      x ∉ res.1.liveIds) ∧
    res.2.1 > 0 := by
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  let Seeds := roundSeeds TG σ false (fun _ => False)
  letI dM : DecidablePred (markGrayM TG σ Seeds) := decPred _
  have hr := theorem_2_collectRound_sound U hwf false (fun _ => False)
  obtain ⟨u, hKu, hu_new⟩ := hseeded
  have hprog := lemma_3_2_seeded_sourceSCC_progress (Seeds := Seeds) hwf hs ⟨u, hKu, Or.inl hu_new⟩
  refine ⟨fun x hKx => hr.gamma_freed x (hprog x hKx).2.2.2, ?_⟩
  exact hr.k_pos_iff.mpr ⟨dM, s, (mem_inducedSubgraph_verts.mp hs.1).1,
    (hprog s ⟨Reach.refl s, Reach.refl s⟩).2.2.2⟩

/-- **Corollary (`minorGC_sOld_empty_reclaims_all_sources`)**:
    When `WF TG σ` and `σ.sOld = []`, every source SCC `K` of `U(σ)` necessarily intersects
    `σ.sNew` (by Lemma 3.1(3)), so `minorGC TG U σ` directly deletes every source SCC of `U(σ)`
    instead of promoting it into `S_old`. -/
theorem minorGC_sOld_empty_reclaims_all_sources {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) (hsOld : σ.sOld = []) :
    let res := minorGC TG U σ
    letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
    (∀ s, InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s →
      ∀ x, SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s x →
        x ∉ res.1.liveIds) ∧
    ((∃ u, SafeState.Unreachable TG σ u) → res.2.1 > 0) := by
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  have hsrc : ∀ s, InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s →
      ∃ u, SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s u ∧ u ∈ σ.sNew := by
    intro s hs
    obtain ⟨_, _, _, w, hKw, hwW⟩ := lemma_3_1_sourceSCC_props hwf hs
    rcases hwW with hsn | hso
    · exact ⟨w, hKw, hsn⟩
    · rw [hsOld] at hso; cases hso
  refine ⟨fun s hs x hKx => (minorGC_reclaims_sNew_seeded_sourceSCC U hwf hs (hsrc s hs)).1 x hKx,
    fun ⟨u, hu⟩ => ?_⟩
  obtain ⟨s, hs⟩ := lemma_3_1_exists_sourceSCC hu
  exact (minorGC_reclaims_sNew_seeded_sourceSCC U hwf hs (hsrc s hs)).2

/-- Helper: `execAddRoot` preserves `liveIds`, `G_heap` edges, and increments `roots` only on `x`. -/
private theorem execAddRoot_basic (TG : TypeGraph) (σ : SafeState) (x : ObjId) :
    (execAddRoot σ x).liveIds = σ.liveIds ∧
    (∀ r, (execAddRoot σ x).roots r = if r = x then σ.roots x + 1 else σ.roots r) ∧
    (∀ e, e ∈ ((execAddRoot σ x).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges) := by
  unfold execAddRoot
  cases hx : σ.heap x with
  | none =>
    refine ⟨rfl, fun _ => rfl, fun e => ?_⟩
    simp [SafeState.G_heap, SafeState.mem_heapEdges_iff, SafeState.incRoot]
  | some rx =>
    cases himm : rx.immortal with
    | true =>
      refine ⟨by simp [himm, SafeState.incRoot], fun r => by simp [himm, SafeState.incRoot], fun e => ?_⟩
      simp [himm, SafeState.G_heap, SafeState.mem_heapEdges_iff, SafeState.incRoot]
    | false =>
      refine ⟨by simp [himm, SafeState.setRc, SafeState.updateObj, SafeState.incRoot],
        fun r => by simp [himm, SafeState.setRc, SafeState.updateObj, SafeState.incRoot],
        fun e => ?_⟩
      simp only [himm, Bool.false_eq_true, ite_false]
      have h1 := SafeState.setRc_G_heap_edges TG (σ.incRoot x) x (rx.rc + 1) e
      simpa [SafeState.G_heap, SafeState.mem_heapEdges_iff, SafeState.incRoot] using h1

/-- Single-step weak-reference resurrection of an initially unreachable object `o ∈ U(σ)` via
    `WeakUpgrade` on a live weak control block targeting an unreachable ancestor `x ∈ U_o(σ)`
    (covering both direct upgrade `x = o` and ancestor upgrade `x →* o` where `o` itself carries
    no weak handle). -/
def WeakUpgradeAncestorStep (TG : TypeGraph) (σ σ' : SafeState) (o : ObjId) : Prop :=
  SafeState.Unreachable TG σ o ∧
  ∃ cb ∈ σ.weakIds, ∃ x cnt,
    σ.weakCB cb = some ⟨some x, cnt⟩ ∧
    SafeState.Unreachable TG σ x ∧
    Reach (σ.G_heap TG) x o ∧
    σ' = execWeakUpgrade σ cb

/-- Any `WeakUpgradeAncestorStep` places `o` (as well as its upgraded ancestor `x`) into `Reach_heap`. -/
theorem weakUpgradeAncestorStep_implies_reach {TG : TypeGraph} {σ σ' : SafeState} {o : ObjId}
    (hstep : WeakUpgradeAncestorStep TG σ σ' o) :
    SafeState.Reach_heap TG σ' o := by
  obtain ⟨hUo, cb, _, x, cnt, hwr, _, hreach_xo, rfl⟩ := hstep
  have hup : execWeakUpgrade σ cb = execAddRoot σ x := by
    unfold execWeakUpgrade; simp [hwr]
  rw [hup]
  obtain ⟨hlive, hroots, hedges⟩ := execAddRoot_basic TG σ x
  refine ⟨?_, x, ?_, hreach_xo.mono fun e he => (hedges e).mpr he⟩
  · change o ∈ (execAddRoot σ x).liveIds
    rw [hlive]
    exact SafeState.isArc_mem_liveIds hUo.1
  · unfold SafeState.rootSupp
    rw [hroots x]
    simp

/-- Exact characterization of `WeakUpgrade` re-entry: under `WF TG σ`, an unreachable object
    `o ∈ U(σ)` enters `Reach_heap TG (execWeakUpgrade σ cb)` iff `cb` targets an unreachable
    ancestor `x ∈ U_o(σ)` (`WeakUpgradeAncestorStep TG σ (execWeakUpgrade σ cb) o`). -/
theorem execWeakUpgrade_reentry_iff_ancestor {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {cb : WeakId} (hcb : cb ∈ σ.weakIds) {o : ObjId} (hU : SafeState.Unreachable TG σ o) :
    SafeState.Reach_heap TG (execWeakUpgrade σ cb) o ↔
      WeakUpgradeAncestorStep TG σ (execWeakUpgrade σ cb) o := by
  constructor
  · intro hreach'
    cases hwr : σ.weakCB cb with
    | none =>
      have hup : execWeakUpgrade σ cb = σ := by unfold execWeakUpgrade; simp [hwr]
      rw [hup] at hreach'
      exact absurd hreach' hU.2
    | some wr =>
      cases wr with
      | mk tar cnt =>
        cases tar with
        | none =>
          have hup : execWeakUpgrade σ cb = σ := by unfold execWeakUpgrade; simp [hwr]
          rw [hup] at hreach'
          exact absurd hreach' hU.2
        | some x =>
          have hup : execWeakUpgrade σ cb = execAddRoot σ x := by unfold execWeakUpgrade; simp [hwr]
          rw [hup] at hreach'
          obtain ⟨_, hroots, hedges⟩ := execAddRoot_basic TG σ x
          obtain ⟨_, r0, hr0', hwalk'⟩ := hreach'
          have hwalk0 : Reach (σ.G_heap TG) r0 o := hwalk'.mono fun e he => (hedges e).mp he
          have hr0_eq_x : r0 = x := Classical.byContradiction fun hne => by
            have hr0 : σ.rootSupp r0 := by
              unfold SafeState.rootSupp at hr0' ⊢
              rw [hroots r0] at hr0'
              simp only [hne, ite_false] at hr0'
              exact hr0'
            exact hU.2 ⟨SafeState.isArc_mem_liveIds hU.1, r0, hr0, hwalk0⟩
          subst hr0_eq_x
          have hx_arc : σ.isArc r0 = true := (hwf.i3_weak_closure cb ⟨some r0, cnt⟩ hwr).2 r0 rfl
          have hx_not_reach : ¬ SafeState.Reach_heap TG σ r0 := fun ⟨_, r1, hr1, h1⟩ =>
            hU.2 ⟨SafeState.isArc_mem_liveIds hU.1, r1, hr1, h1.trans hwalk0⟩
          exact ⟨hU, cb, hcb, r0, cnt, hwr, ⟨hx_arc, hx_not_reach⟩, hwalk0, rfl⟩
  · exact weakUpgradeAncestorStep_implies_reach

/-- No collection round (any admissible `U`, `fullDrain`, `P_extra`) can ever resurrect an
    unreachable object into `Reach_heap`. -/
theorem collectRound_preserves_unreachable {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) (fullDrain : Bool) (P_extra : ObjId → Prop) {o : ObjId}
    (hU : SafeState.Unreachable TG σ o) :
    ¬ SafeState.Reach_heap TG (collectRound TG U σ fullDrain P_extra).1 o := by
  have hr := theorem_2_collectRound_sound U hwf fullDrain P_extra
  intro hreach'
  exact hU.2 ((hr.reach_iff o).mp hreach')

/-- **Explicit Weak-Resurrection Predicate (`WeakResurrected`, Theorem 5.12 / Audit A2)**:
    Starting from an initially strongly unreachable object `o ∈ U(state t0)`, `o` is weakly
    resurrected by step `t2 ≥ t0` iff there exists an ancestor-upgrade transition `t1 → t1 + 1`
    (`t0 ≤ t1`, `t1 + 1 ≤ t2`) satisfying `WeakUpgradeAncestorStep TG (state t1) (state (t1 + 1)) o`
    (covering both direct `WeakUpgrade` of `o` and upgrading an unreachable ancestor `x ∈ U_o`)
    with `SafeState.Reach_heap TG (state t2) o`. -/
def WeakResurrected (TG : TypeGraph) (state : Nat → SafeState) (t0 t2 : Nat) (o : ObjId) : Prop :=
  SafeState.Unreachable TG (state t0) o ∧
  ∃ t1, t0 ≤ t1 ∧ t1 + 1 ≤ t2 ∧
    WeakUpgradeAncestorStep TG (state t1) (state (t1 + 1)) o ∧
    SafeState.Reach_heap TG (state t2) o

/-- Helper: if `o ∈ U(state t0)` becomes strongly reachable at some `t ≥ t0`, then either `o` was
    already reclaimed at an intermediate step `t2 ∈ [t0, t)` OR there is a first crossing `t1 → t1 + 1`
    yielding `WeakResurrected TG state t0 (t1 + 1) o`. -/
private theorem exists_reclaimed_or_first_weak_resurrection {TG : TypeGraph}
    (state : Nat → SafeState) {t0 t : Nat} {o : ObjId}
    (hU0 : SafeState.Unreachable TG (state t0) o)
    (ho_arc : ∀ j ≥ t0, o ∈ (state j).liveIds → (state j).isArc o = true)
    (hreentry : ∀ j o', SafeState.Unreachable TG (state j) o' →
      SafeState.Reach_heap TG (state (j + 1)) o' →
      WeakUpgradeAncestorStep TG (state j) (state (j + 1)) o')
    (ht : t ≥ t0) (hreach : SafeState.Reach_heap TG (state t) o) :
    ∃ t2 ≥ t0, o ∉ (state t2).liveIds ∨ WeakResurrected TG state t0 t2 o := by
  have haux : ∀ d, SafeState.Reach_heap TG (state (t0 + d)) o →
      ∃ t2 ≥ t0, o ∉ (state t2).liveIds ∨ WeakResurrected TG state t0 t2 o := by
    intro d
    induction d with
    | zero =>
      intro hr0
      exact absurd (by simpa using hr0) hU0.2
    | succ d ih =>
      intro hr_succ
      by_cases hlive : o ∈ (state (t0 + d)).liveIds
      · by_cases hr_d : SafeState.Reach_heap TG (state (t0 + d)) o
        · exact ih hr_d
        · have hUd : SafeState.Unreachable TG (state (t0 + d)) o :=
            ⟨ho_arc (t0 + d) (by omega) hlive, hr_d⟩
          have hr_next : SafeState.Reach_heap TG (state (t0 + d + 1)) o := by
            simpa [Nat.add_assoc] using hr_succ
          have hstep := hreentry (t0 + d) o hUd hr_next
          exact ⟨t0 + d + 1, by omega, Or.inr ⟨hU0, t0 + d, by omega, Nat.le_refl _, hstep, hr_next⟩⟩
      · exact ⟨t0 + d, by omega, Or.inl hlive⟩
  have heq : t0 + (t - t0) = t := by omega
  exact haux (t - t0) (by rwa [heq])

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
      stabilization point `t* ≥ t0` of its finite ancestor set `U_o`: before stabilization, any
      `MinorGC` encountering a source SCC `K` with `K ∩ S_new ≠ ∅` directly reclaims `K` (by
      `minorGC_reclaims_sNew_seeded_sourceSCC`, shrinking `U_o` or reclaiming `o` itself); once `U_o`
      stabilizes at `t*`, no further `MinorGC` reclaims any vertex of `U_o`, so any `MinorGC` at
      `t ≥ t*` leaves `S_old ≠ []` continuously until `MajorGC` fires (`SPEC.md` §5.6 Step 1). -/
  persistent_sOld_sticky : ∀ t0 o,
    (∀ t ≥ t0, o ∈ (state t).liveIds → SafeState.Unreachable TG (state t) o) →
    (∀ t ≥ t0, o ∈ (state t).liveIds) →
    ∃ t_star ≥ t0,
      (∀ t ≥ t_star, (state t).sNew ≠ [] ∨ (state t).sOld ≠ []) ∧
      (∀ t ≥ t_star, isMinor t = true →
        ∀ t' ≥ t + 1, (∀ j, t + 1 ≤ j → j < t' → isMajor j = false) → (state t').sOld ≠ [])
  /-- Strong-reachability closure without `WeakUpgrade`: an unreachable object `o ∈ U(state t)`
      can enter `Reach_heap (state (t + 1))` ONLY via `WeakUpgrade` targeting an unreachable
      ancestor `x ∈ U_o(state t)` (including `x = o`). -/
  reentry_only_via_weakUpgrade : ∀ t o,
    SafeState.Unreachable TG (state t) o →
    SafeState.Reach_heap TG (state (t + 1)) o →
    WeakUpgradeAncestorStep TG (state t) (state (t + 1)) o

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
    Dropping the persistence premise — while keeping the initial strong-unreachability premise
    `SafeState.Unreachable TG (tr.state t0) o` (`o ∈ U(σ_{t_0})`) — yields the exact disjunction:
    under `(F1, F2, F3)`, any initially unreachable ARC object `o ∈ U(σ_{t_0})` is eventually either
    reclaimed (`o ∉ liveIds`) or weakly resurrected (`WeakResurrected`, re-entering `Reach_heap`
    via `WeakUpgrade` of an unreachable ancestor in `U_o`). -/
theorem theorem_3B_reclaimed_or_weak_resurrected {TG : TypeGraph} (tr : GenTrace TG)
    {t0 : Nat} {o : ObjId}
    (hU0 : SafeState.Unreachable TG (tr.state t0) o)
    (ho_arc : ∀ t ≥ t0, o ∈ (tr.state t).liveIds → (tr.state t).isArc o = true)
    (hF1 : FairF1 tr t0) (hF2 : FairF2 tr t0) (hF3 : FairF3 tr t0) :
    ∃ t2 ≥ t0, o ∉ (tr.state t2).liveIds ∨ WeakResurrected TG tr.state t0 t2 o := by
  by_cases hres : ∃ t ≥ t0, o ∈ (tr.state t).liveIds ∧ SafeState.Reach_heap TG (tr.state t) o
  · obtain ⟨t, ht, _, hr⟩ := hres
    exact exists_reclaimed_or_first_weak_resurrection tr.state hU0 ho_arc
      tr.reentry_only_via_weakUpgrade ht hr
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

/-! ## 5.7 Phase 6B Direction 4B — Cascade-Only Narrow Dirty-Seed Refinement (`P_r^{casc}` & `P_r^{casc+}`) -/

/-! ## 4B.1 Cascade-Only Instrumented `CascadeRelease` (`P_r^{casc}` & `P_r^{casc+}`) -/

section CascadeReleaseNarrow

/-- Fuel-bounded `CascadeRelease` recording ONLY children pushed when a node actually drops
    `rc : 1 → 0` inside `CascadeRelease` (`freed = true`, i.e. `p ∈ Δ_casc`), completely
    excluding direct surviving top-level `Q_ext` decrements (`Γ → V_cyc`). -/
def cascadeReleaseNarrowFuel (TG : TypeGraph) :
    Nat → SafeState → List ObjId → List ObjId → (SafeState × List ObjId)
  | 0, σ, _, cascaded => (σ, cascaded)
  | _ + 1, σ, [], cascaded => (σ, cascaded)
  | fuel + 1, σ, z :: rest, cascaded =>
    let (σ', Q', freed) := cascadeStep TG σ z rest
    let cascaded' := if freed then SafeState.arcChildren TG σ z ++ cascaded else cascaded
    cascadeReleaseNarrowFuel TG fuel σ' Q' cascaded'

/-- Exact state identity: `cascadeReleaseNarrowFuel` produces the EXACT same post-state `σ'`
    as `cascadeReleaseFuel` (same `cascadeStep` transition on every pop). -/
theorem cascadeReleaseNarrowFuel_state_eq (TG : TypeGraph) :
    ∀ fuel σ Q cascaded popped pops frees,
      (cascadeReleaseNarrowFuel TG fuel σ Q cascaded).1 =
        (cascadeReleaseFuel TG fuel σ Q popped pops frees).1 := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro σ Q cascaded popped pops frees
    cases Q with
    | nil => rfl
    | cons z rest =>
      dsimp only [cascadeReleaseNarrowFuel, cascadeReleaseFuel]
      exact ih _ _ _ _ _ _

/-- Cascade-only dirty-seed extraction (`filterCycOut = false`: `P_r^{casc}`;
    `filterCycOut = true`: `P_r^{casc+}` additionally requiring `outDeg_{G_cyc(σ')}(u) ≥ 1`). -/
def cascadeReleaseNarrow (TG : TypeGraph) (σ : SafeState) (Q : List ObjId)
    (filterCycOut : Bool) : SafeState × List ObjId :=
  let fuel := Q.length + (σ.G_heap TG).edges.length
  let (σ', cascaded) := cascadeReleaseNarrowFuel TG fuel σ Q []
  let dirty :=
    if filterCycOut then
      cascaded.filter (fun u => σ'.isCycObj TG u && decide (outDeg (σ'.G_cyc TG) u ≥ 1))
    else
      cascaded.filter (fun u => σ'.isCycObj TG u)
  (σ', dirty)

/-- Exact state equality between `cascadeReleaseNarrow` and `cascadeRelease`. -/
theorem cascadeReleaseNarrow_state_eq (TG : TypeGraph) (σ : SafeState) (Q : List ObjId)
    (filterCycOut : Bool) :
    (cascadeReleaseNarrow TG σ Q filterCycOut).1 = (cascadeRelease TG σ Q).1 :=
  cascadeReleaseNarrowFuel_state_eq TG _ σ Q [] [] 0 0

/-- Core inductive properties of `cascadeReleaseNarrowFuel`:
    1. Monotonicity of accumulator `cascaded`;
    2. Exact tracking of every surviving ARC child of a node freed inside `CascadeRelease` (`Δ_casc`);
    3. Subset inclusion in original `popped'` (`cascaded ⊆ popped'` whenever `Q_rem = []`);
    4. Exact emptiness when zero nodes are freed inside `CascadeRelease` (`Δ_casc = ∅`). -/
private theorem cascadeReleaseNarrowFuel_spec {TG : TypeGraph} :
    ∀ fuel (σ : SafeState) (Q cascaded popped : List ObjId) (pops frees : Nat),
      PreReleaseWF TG σ Q →
      Q.length + (σ.G_heap TG).edges.length ≤ fuel →
      (∀ u ∈ cascaded, u ∈ popped) →
      let resN := cascadeReleaseNarrowFuel TG fuel σ Q cascaded
      let resO := cascadeReleaseFuel TG fuel σ Q popped pops frees
      let σ' := resN.1
      let casc' := resN.2
      (∀ u, u ∈ cascaded → u ∈ casc') ∧
      (∀ u, u ∈ σ'.liveIds → σ.isArc u = true →
        (∃ e ∈ (σ.G_heap TG).edges, e.src ∉ σ'.liveIds ∧ e.dst = u) → u ∈ casc') ∧
      (∀ u, u ∈ casc' → u ∈ resO.2.2.1) ∧
      (σ'.liveIds.length = σ.liveIds.length → casc' = cascaded) := by
  intro fuel
  induction fuel with
  | zero =>
    intro σ Q cascaded popped pops frees hpre hle hsub
    have hQ : Q = [] := by
      cases Q with
      | nil => rfl
      | cons _ _ => simp at hle
    subst hQ
    dsimp only [cascadeReleaseNarrowFuel, cascadeReleaseFuel]
    refine ⟨fun _ h => h, ?_, hsub, fun _ => rfl⟩
    intro _ _ _ ⟨e, he, hnot, _⟩
    exact absurd ((σ.G_heap TG).edges_valid e he).1 hnot
  | succ fuel ih =>
    intro σ Q cascaded popped pops frees hpre hle hsub
    cases Q with
    | nil =>
      dsimp only [cascadeReleaseNarrowFuel, cascadeReleaseFuel]
      refine ⟨fun _ h => h, ?_, hsub, fun _ => rfl⟩
      intro _ _ _ ⟨e, he, hnot, _⟩
      exact absurd ((σ.G_heap TG).edges_valid e he).1 hnot
    | cons z rest =>
      dsimp only [cascadeReleaseNarrowFuel, cascadeReleaseFuel]
      have hstep := cascadeStep_preserves hpre
      rcases hstep with ⟨hpre1, hpot1, hlen1, hsub1, _, hslots1, _, _, _, _, _, _⟩
      let σ1 := (cascadeStep TG σ z rest).1
      let Q1 := (cascadeStep TG σ z rest).2.1
      let freed1 := (cascadeStep TG σ z rest).2.2
      let cascaded1 := if freed1 then SafeState.arcChildren TG σ z ++ cascaded else cascaded
      have hpot1' : Q1.length + (σ1.G_heap TG).edges.length < (z :: rest).length + (σ.G_heap TG).edges.length := hpot1
      have hle1 : Q1.length + (σ1.G_heap TG).edges.length ≤ fuel := by omega
      have hstep_sub_Q1 : ∀ u, u ∈ (if freed1 then SafeState.arcChildren TG σ z else []) → u ∈ Q1 := by
        intro u hu
        have hz_arc := hpre.worklist_arc z (List.mem_cons_self ..)
        have hz_live := SafeState.isArc_mem_liveIds hz_arc
        have hsome : (σ.heap z).isSome := (σ.heap_dom z).mpr hz_live
        cases hz : σ.heap z with
        | none => simp [hz] at hsome
        | some rz =>
          by_cases hgt : rz.rc > 1
          · simp [freed1, cascadeStep, hz, hgt] at hu
          · simp only [freed1, cascadeStep, hz, hgt, ite_false, ite_true] at hu
            simp only [Q1, cascadeStep, hz, hgt, ite_false]
            exact List.mem_append_left _ hu
      -- Track `cascaded1 ⊆ popped1 ∪ Q1` by checking `resO` directly via `cascadeReleaseFuel`!
      -- Even simpler: prove `casc' ⊆ resO.2.2.1` using `hsub` and `cascadeReleaseFuel`'s Q-popping!
      have hrec_raw := ih σ1 Q1 cascaded1 (z :: popped) (pops + 1) (if freed1 then frees + 1 else frees)
        hpre1 hle1
      -- Wait: `hsub` needs `cascaded1 ⊆ z :: popped`, which is false for newly pushed `arcChildren`
      -- (they are in `Q1`, not yet in `z :: popped`!). Instead prove `hsub_pop` separately cleanly!
      have hrec_core := ih σ1 Q1 [] (z :: popped) (pops + 1) (if freed1 then frees + 1 else frees)
        hpre1 hle1 (fun _ h => by cases h)
      -- Wait: let's track `cascaded` via a simple append-homomorphism of `cascadeReleaseNarrowFuel`!
      have hacc_append : ∀ f s q acc1 acc2,
          (cascadeReleaseNarrowFuel TG f s q (acc1 ++ acc2)).2 =
            (cascadeReleaseNarrowFuel TG f s q acc1).2 ++ acc2 := by
        intro f
        induction f with
        | zero => intros; rfl
        | succ f' ihf =>
          intro s q acc1 acc2
          cases q with
          | nil => rfl
          | cons x xs =>
            dsimp only [cascadeReleaseNarrowFuel]
            cases (cascadeStep TG s x xs).2.2 with
            | false => exact ihf _ _ _ _
            | true =>
              simp only [ite_true]
              rw [← List.append_assoc]
              exact ihf _ _ _ _
      have hacc_split :
          (cascadeReleaseNarrowFuel TG fuel σ1 Q1 cascaded1).2 =
            (cascadeReleaseNarrowFuel TG fuel σ1 Q1 []).2 ++ cascaded1 := by
        simpa using hacc_append fuel σ1 Q1 [] cascaded1
      have hstate_eq :
          (cascadeReleaseNarrowFuel TG fuel σ1 Q1 cascaded1).1 =
            (cascadeReleaseNarrowFuel TG fuel σ1 Q1 []).1 := by
        have h1 := cascadeReleaseNarrowFuel_state_eq TG fuel σ1 Q1 cascaded1 (z :: popped) (pops + 1) (if freed1 then frees + 1 else frees)
        have h2 := cascadeReleaseNarrowFuel_state_eq TG fuel σ1 Q1 [] (z :: popped) (pops + 1) (if freed1 then frees + 1 else frees)
        exact h1.trans h2.symm
      have hlem1 := lemma_1_1_cascadeRelease hpre1
      -- Prove `u ∈ Q1 → u ∈ resO.2.2.1` via an explicit helper on `cascadeReleaseFuel`:
      have hfuel_q_in_pop : ∀ f s q p pp fr,
          PreReleaseWF TG s q → q.length + (s.G_heap TG).edges.length ≤ f →
          ∀ u, u ∈ q → u ∈ (cascadeReleaseFuel TG f s q p pp fr).2.2.1 := by
        intro f
        induction f with
        | zero =>
          intro s q p pp fr _ hl u hu
          cases q with
          | nil => cases hu
          | cons _ _ => simp at hl
        | succ f' ihf =>
          intro s q p pp fr hp hl u hu
          cases q with
          | nil => cases hu
          | cons x xs =>
            dsimp only [cascadeReleaseFuel]
            have hs := cascadeStep_preserves hp
            have hmono_pop : ∀ f0 s0 q0 p0 pp0 fr0 w, w ∈ p0 → w ∈ (cascadeReleaseFuel TG f0 s0 q0 p0 pp0 fr0).2.2.1 := by
              intro f0
              induction f0 with
              | zero => intros _ _ _ _ _ _ hw; exact hw
              | succ f0' ih0 =>
                intro s0 q0 p0 pp0 fr0 w hw
                cases q0 with
                | nil => exact hw
                | cons y ys => exact ih0 _ _ _ _ _ w (List.mem_cons_of_mem y hw)
            cases List.mem_cons.mp hu with
            | inl hux =>
              subst hux
              exact hmono_pop f' _ _ _ _ _ u (List.mem_cons_self ..)
            | inr huxs =>
              exact ihf _ _ _ _ _ hs.1 (by omega) u (hs.2.2.2.2.2.2.2.2.2.2.1 u huxs)
      have hlen_mono : ∀ f s q p pp fr, PreReleaseWF TG s q →
          (cascadeReleaseFuel TG f s q p pp fr).1.liveIds.length ≤ s.liveIds.length := by
        intro f
        induction f with
        | zero => intros; exact Nat.le_refl _
        | succ f' ihf =>
          intro s q p pp fr hp
          cases q with
          | nil => exact Nat.le_refl _
          | cons x xs =>
            dsimp only [cascadeReleaseFuel]
            have hs := cascadeStep_preserves hp
            have hr := ihf (cascadeStep TG s x xs).1 (cascadeStep TG s x xs).2.1
              (x :: p) (pp + 1) (if (cascadeStep TG s x xs).2.2 then fr + 1 else fr) hs.1
            have hlen_s := hs.2.2.1
            have hle_step : (cascadeStep TG s x xs).1.liveIds.length ≤ s.liveIds.length := by
              cases hfr : (cascadeStep TG s x xs).2.2 <;>
                simp only [hfr, Bool.false_eq_true, ite_false, ite_true] at hlen_s <;> omega
            exact Nat.le_trans hr hle_step
      have hsub_all : ∀ f s q p pp fr, PreReleaseWF TG s q →
          ∀ v, v ∈ (cascadeReleaseFuel TG f s q p pp fr).1.liveIds → v ∈ s.liveIds := by
        intro f
        induction f with
        | zero => intros _ _ _ _ _ _ _ hv; exact hv
        | succ f' ihf =>
          intro s q p pp fr hp v hv
          cases q with
          | nil => exact hv
          | cons x xs =>
            dsimp only [cascadeReleaseFuel] at hv
            have hs := cascadeStep_preserves hp
            exact hs.2.2.2.1.1 v (ihf _ _ _ _ _ hs.1 v hv)
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- (1) `cascaded ⊆ casc'`
        intro u hu
        rw [hacc_split]
        apply List.mem_append_right
        dsimp only [cascaded1]
        cases freed1 <;> simp [hu]
      · -- (2) Freed parent inside `CascadeRelease` -> child in `casc'`
        intro u hu2 hu_arc ⟨e, he, hsrc_not2, hdst⟩
        have hu2' : u ∈ (cascadeReleaseNarrowFuel TG fuel σ1 Q1 []).1.liveIds := hstate_eq ▸ hu2
        have hu2_o : u ∈ (cascadeReleaseFuel TG fuel σ1 Q1 (z :: popped) (pops + 1) (if freed1 then frees + 1 else frees)).1.liveIds := by
          rw [← cascadeReleaseNarrowFuel_state_eq TG fuel σ1 Q1 [] (z :: popped) (pops + 1) (if freed1 then frees + 1 else frees)]
          exact hu2'
        have hu1 : u ∈ σ1.liveIds := hsub_all fuel σ1 Q1 _ _ _ hpre1 u hu2_o
        rw [hacc_split]
        by_cases hsrc1 : e.src ∈ σ1.liveIds
        · -- `e.src` survived step 1, so `e ∈ E(σ1)` and `e.src` was freed in recursive steps!
          obtain ⟨r, hr, hs_sl, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he
          have hsome1 : (σ1.heap e.src).isSome := (σ1.heap_dom e.src).mpr hsrc1
          cases hr1 : σ1.heap e.src with
          | none => simp [hr1] at hsome1
          | some r1 =>
            obtain ⟨r0, hr0, hty, _, hsl⟩ := hslots1 e.src hsrc1 r1 hr1
            rw [hr] at hr0; cases hr0
            have he1 : e ∈ (σ1.G_heap TG).edges :=
              SafeState.mem_heapEdges_iff.mpr ⟨r1, hr1, hty ▸ hs_sl, hsl ▸ hval, hdst ▸ hu1⟩
            have hu_arc1 : σ1.isArc u = true := by
              have hsomeu1 : (σ1.heap u).isSome := (σ1.heap_dom u).mpr hu1
              cases hru1 : σ1.heap u with
              | none => simp [hru1] at hsomeu1
              | some ru1 =>
                obtain ⟨ru0, hru0, _, himm, _⟩ := hslots1 u hu1 ru1 hru1
                unfold SafeState.isArc at hu_arc ⊢
                rw [hru0] at hu_arc; simp only [hru1, himm]; exact hu_arc
            apply List.mem_append_left
            exact hrec_core.2.1 u hu2' hu_arc1 ⟨e, he1, hstate_eq ▸ hsrc_not2, hdst⟩
        · -- `e.src` was freed RIGHT AT THIS STEP (`e.src = z` and `freed1 = true`)!
          have hz_arc := hpre.worklist_arc z (List.mem_cons_self ..)
          have hz_live := SafeState.isArc_mem_liveIds hz_arc
          have hsomez : (σ.heap z).isSome := (σ.heap_dom z).mpr hz_live
          cases hrz : σ.heap z with
          | none => simp [hrz] at hsomez
          | some rz =>
            by_cases hgt : rz.rc > 1
            · exfalso
              have hsrc_live : e.src ∈ σ.liveIds := ((σ.G_heap TG).edges_valid e he).1
              have : e.src ∈ σ1.liveIds := by
                simpa [σ1, cascadeStep, hrz, hgt, SafeState.setRc, SafeState.updateObj] using hsrc_live
              exact hsrc1 this
            · have hfreed_true : freed1 = true := by simp [freed1, cascadeStep, hrz, hgt]
              have hsrc_live : e.src ∈ σ.liveIds := ((σ.G_heap TG).edges_valid e he).1
              have hsrc_eq_z : e.src = z := Classical.byContradiction fun hne => by
                have : e.src ∈ σ1.liveIds := by
                  simp only [σ1, cascadeStep, hrz, hgt, ite_false, SafeState.deleteObj,
                    List.mem_filter, decide_eq_true_eq]
                  exact ⟨hsrc_live, hne⟩
                exact hsrc1 this
              apply List.mem_append_right
              simp only [cascaded1, hfreed_true, ite_true]
              apply List.mem_append_left
              unfold SafeState.arcChildren
              rw [List.mem_map]
              refine ⟨e, List.mem_filter.mpr ⟨?_, hdst ▸ hu_arc⟩, hdst⟩
              obtain ⟨r, hr, hs_sl, hval, hdst_live⟩ := SafeState.mem_heapEdges_iff.mp he
              exact SafeState.mem_objStrongEdges_iff.mpr ⟨hsrc_eq_z, r, hsrc_eq_z ▸ hr, hs_sl, hval, hdst_live⟩
      · -- (3) `casc' ⊆ resO.2.2.1`
        intro u hu
        rw [hacc_split] at hu
        cases List.mem_append.mp hu with
        | inl hrec_u => exact hrec_core.2.2.1 u hrec_u
        | inr hc1 =>
          dsimp only [cascaded1] at hc1
          cases hfr : freed1 with
          | false =>
            simp only [hfr, Bool.false_eq_true, ite_false] at hc1
            have hmono_pop : ∀ f0 s0 q0 p0 pp0 fr0 w, w ∈ p0 → w ∈ (cascadeReleaseFuel TG f0 s0 q0 p0 pp0 fr0).2.2.1 := by
              intro f0
              induction f0 with
              | zero => intros _ _ _ _ _ _ hw; exact hw
              | succ f0' ih0 =>
                intro s0 q0 p0 pp0 fr0 w hw
                cases q0 with
                | nil => exact hw
                | cons y ys => exact ih0 _ _ _ _ _ w (List.mem_cons_of_mem y hw)
            exact hmono_pop fuel σ1 Q1 _ _ _ u (List.mem_cons_of_mem z (hsub u hc1))
          | true =>
            simp only [hfr, ite_true] at hc1
            cases List.mem_append.mp hc1 with
            | inl hch =>
              have huQ1 : u ∈ Q1 := hstep_sub_Q1 u (by simp [hfr, hch])
              exact hfuel_q_in_pop fuel σ1 Q1 _ _ _ hpre1 hle1 u huQ1
            | inr hca =>
              have hmono_pop : ∀ f0 s0 q0 p0 pp0 fr0 w, w ∈ p0 → w ∈ (cascadeReleaseFuel TG f0 s0 q0 p0 pp0 fr0).2.2.1 := by
                intro f0
                induction f0 with
                | zero => intros _ _ _ _ _ _ hw; exact hw
                | succ f0' ih0 =>
                  intro s0 q0 p0 pp0 fr0 w hw
                  cases q0 with
                  | nil => exact hw
                  | cons y ys => exact ih0 _ _ _ _ _ w (List.mem_cons_of_mem y hw)
              exact hmono_pop fuel σ1 Q1 _ _ _ u (List.mem_cons_of_mem z (hsub u hca))
      · -- (4) If zero nodes are freed (`|V'| = |V|`), `casc' = cascaded`!
        intro hsame_len
        have hsame_len' : (cascadeReleaseNarrowFuel TG fuel σ1 Q1 cascaded1).1.liveIds.length = σ.liveIds.length := hsame_len
        have hlen_rec : (cascadeReleaseNarrowFuel TG fuel σ1 Q1 cascaded1).1.liveIds.length ≤ σ1.liveIds.length := by
          rw [cascadeReleaseNarrowFuel_state_eq TG fuel σ1 Q1 cascaded1 (z :: popped) (pops + 1) (if freed1 then frees + 1 else frees)]
          exact hlen_mono fuel σ1 Q1 _ _ _ hpre1
        have hlen1' : if freed1 then σ1.liveIds.length + 1 = σ.liveIds.length else σ1.liveIds.length = σ.liveIds.length := hlen1
        have hfr_false : freed1 = false := by
          cases hfr : freed1 with
          | false => rfl
          | true =>
            simp only [hfr, ite_true] at hlen1'
            omega
        have hlen1_eq : σ1.liveIds.length = σ.liveIds.length := by
          simp only [hfr_false, Bool.false_eq_true, ite_false] at hlen1'
          exact hlen1'
        have hrec_eq : (cascadeReleaseNarrowFuel TG fuel σ1 Q1 []).2 = [] :=
          hrec_core.2.2.2 (by rw [← hstate_eq]; omega)
        rw [hacc_split, hrec_eq]
        simp [cascaded1, hfr_false]

/-- **Lemma 4B.1 (Cascade-Only `cascadeReleaseNarrow` Specification)**:
    1. Exact state identity `(cascadeReleaseNarrow TG σ Q f).1 = (cascadeRelease TG σ Q).1`;
    2. Strict inclusion chain: `P_r^{casc+} ⊆ P_r^{casc} ⊆ P_r`;
    3. Every surviving `u ∈ V_cyc(σ')` (with `outDeg_{G_cyc(σ')}(u) ≥ 1` when `filterCycOut = true`)
       having a freed parent `e.src ∈ V(σ) \ V(σ')` (`e.src ∈ Δ_casc`) lies in `dirtyNarrow`;
    4. If `CascadeRelease` frees ZERO nodes (`|V(σ')| = |V(σ)|`), then `dirtyNarrow = []`! -/
theorem lemma_4B_1_cascadeReleaseNarrow {TG : TypeGraph} {σ : SafeState} {Q : List ObjId}
    (hpre : PreReleaseWF TG σ Q) (filterCycOut : Bool) :
    let resN := cascadeReleaseNarrow TG σ Q filterCycOut
    let resO := cascadeRelease TG σ Q
    let σ' := resN.1
    let dirtyN := resN.2
    σ' = resO.1 ∧
    (∀ u ∈ dirtyN, σ'.isCycObj TG u = true) ∧
    (∀ u ∈ dirtyN, u ∈ (cascadeReleaseNarrow TG σ Q false).2) ∧
    (∀ u ∈ dirtyN, u ∈ resO.2.1) ∧
    (∀ u, σ'.isCycObj TG u = true → σ.isArc u = true →
      (filterCycOut = true → outDeg (σ'.G_cyc TG) u ≥ 1) →
      (∃ e ∈ (σ.G_heap TG).edges, e.src ∉ σ'.liveIds ∧ e.dst = u) → u ∈ dirtyN) ∧
    (σ'.liveIds.length = σ.liveIds.length → dirtyN = []) := by
  intro resN resO σ' dirtyN
  have hst : σ' = resO.1 := cascadeReleaseNarrow_state_eq TG σ Q filterCycOut
  have hspec := cascadeReleaseNarrowFuel_spec
    (Q.length + (σ.G_heap TG).edges.length) σ Q [] [] 0 0 hpre (Nat.le_refl _) (fun _ h => by cases h)
  rcases hspec with ⟨_, htracks, hsub_pop, hzero_empty⟩
  have hcyc_in : ∀ u ∈ dirtyN, σ'.isCycObj TG u = true := by
    intro u hu
    unfold dirtyN resN cascadeReleaseNarrow at hu
    cases filterCycOut with
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.mem_filter] at hu
      exact hu.2
    | true =>
      simp only [ite_true, List.mem_filter, Bool.and_eq_true] at hu
      exact hu.2.1
  have hsub_false : ∀ u ∈ dirtyN, u ∈ (cascadeReleaseNarrow TG σ Q false).2 := by
    intro u hu
    unfold dirtyN resN at hu
    unfold cascadeReleaseNarrow at hu ⊢
    cases filterCycOut with
    | false => exact hu
    | true =>
      simp only [ite_true, Bool.false_eq_true, ite_false, List.mem_filter, Bool.and_eq_true] at hu ⊢
      exact ⟨hu.1, hu.2.1⟩
  have hsub_orig : ∀ u ∈ dirtyN, u ∈ resO.2.1 := by
    intro u hu
    have hf := hsub_false u hu
    unfold cascadeReleaseNarrow at hf
    simp only [Bool.false_eq_true, ite_false, List.mem_filter] at hf
    unfold resO cascadeRelease
    simp only [List.mem_filter]
    exact ⟨hsub_pop u hf.1, hst ▸ hf.2⟩
  refine ⟨hst, hcyc_in, hsub_false, hsub_orig, ?_, ?_⟩
  · intro u hcyc hu_arc hout hex
    have hu_live : u ∈ σ'.liveIds := SafeState.isCycObj_mem_liveIds hcyc
    have hmem_casc := htracks u hu_live hu_arc hex
    unfold dirtyN resN cascadeReleaseNarrow
    cases hfc : filterCycOut with
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.mem_filter]
      exact ⟨hmem_casc, hcyc⟩
    | true =>
      simp only [ite_true, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hmem_casc, hcyc, hout hfc⟩
  · intro hsame
    have hemp : (cascadeReleaseNarrowFuel TG (Q.length + (σ.G_heap TG).edges.length) σ Q []).2 = [] :=
      hzero_empty hsame
    unfold dirtyN resN cascadeReleaseNarrow
    cases filterCycOut <;> simp [hemp]

end CascadeReleaseNarrow

/-! ## 4B.2 Parametric Narrow `CollectRound` & `MajorGC_CSR_Narrow` -/

section NarrowCollector

/-- **Cascade-Only Narrow `CollectRound`** (`filterCycOut = false`: `P_r^{casc}`;
    `filterCycOut = true`: `P_r^{casc+}`).
    Identical heap transition and white count `|Γ|` to `collectRound`, differing strictly in
    returning the narrowed cascade-only dirty seed list `dirtyNarrow ⊆ dirty`. -/
noncomputable def collectRoundNarrow (TG : TypeGraph) (U : SurvivorOperator TG)
    (σ : SafeState) (fullDrain : Bool) (P_extra : ObjId → Prop) (filterCycOut : Bool) :
    SafeState × Nat × List ObjId :=
  let Seeds := roundSeeds TG σ fullDrain P_extra
  letI : DecidablePred Seeds := decPred Seeds
  if ∀ v ∈ σ.liveIds, ¬ Seeds v then
    ({ σ with allocCtr := if fullDrain then 0 else σ.allocCtr }, 0, [])
  else
    let W0 := roundW0 σ fullDrain
    let S_old1 := roundSOld1 σ fullDrain
    let M := markGrayM TG σ Seeds
    letI : DecidablePred M := decPred M
    let D := rescueD TG σ M
    letI : DecidablePred D := decPred D
    let Gamma := whiteGamma TG σ M
    letI : DecidablePred Gamma := decPred Gamma
    let W'_surv := U.select σ W0 D S_old1
    let S_old2 := fun v => (S_old1 v ∧ ¬ D v) ∨ W'_surv v
    letI : DecidablePred S_old2 := decPred S_old2
    let gammaCount := card (σ.G_heap TG) Gamma
    if gammaCount = 0 then
      (phase2bState σ fullDrain S_old2, 0, [])
    else
      let S_old3 := fun v => S_old2 v ∧ ¬ Gamma v
      letI : DecidablePred S_old3 := decPred S_old3
      let σ_w := phase3WhiteState σ fullDrain S_old3 Gamma
      let Q_ext := phase3QExt TG σ Gamma
      let res := cascadeReleaseNarrow TG σ_w Q_ext filterCycOut
      (res.1, gammaCount, res.2)

/-- Exact post-state and reclaimed-white-count identity between `collectRoundNarrow` and `collectRound`. -/
theorem collectRoundNarrow_eq_collectRound_state (TG : TypeGraph) (U : SurvivorOperator TG)
    (σ : SafeState) (fullDrain : Bool) (P_extra : ObjId → Prop) (filterCycOut : Bool) :
    (collectRoundNarrow TG U σ fullDrain P_extra filterCycOut).1 =
      (collectRound TG U σ fullDrain P_extra).1 ∧
    (collectRoundNarrow TG U σ fullDrain P_extra filterCycOut).2.1 =
      (collectRound TG U σ fullDrain P_extra).2.1 := by
  unfold collectRoundNarrow collectRound
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · exact ⟨cascadeReleaseNarrow_state_eq TG _ _ filterCycOut, rfl⟩

/-- Fuel-bounded Cascade-Only Dirty-Seed CSR Rounds `r ≥ 1`. -/
noncomputable def dirtySeedNarrowRoundsFuel (TG : TypeGraph) (U : SurvivorOperator TG)
    (filterCycOut : Bool) : Nat → SafeState → List ObjId → SafeState × Nat
  | 0, σ, _ => (σ, 0)
  | fuel + 1, σ, P =>
    if P = [] ∧ σ.sNew = [] then
      (σ, 0)
    else
      let res := collectRoundNarrow TG U σ false (fun v => v ∈ P) filterCycOut
      if res.2.1 = 0 then
        (res.1, 1)
      else
        let next := dirtySeedNarrowRoundsFuel TG U filterCycOut fuel res.1 res.2.2
        (next.1, next.2 + 1)

/-- Fuel-bounded 2-Tier **Cascade-Only Narrow Dirty-Seed CSR `MajorGC`** (`MajorGC_CSR_Narrow`). -/
noncomputable def dirtySeedMajorGCNarrowFuel (TG : TypeGraph) (U : SurvivorOperator TG)
    (filterCycOut : Bool) : Nat → SafeState → SafeState × Nat
  | 0, σ => (σ, 0)
  | fuel + 1, σ =>
    if σ.sNew = [] ∧ σ.sOld = [] then
      ({ σ with allocCtr := 0 }, 0)
    else
      let r0 := collectRoundNarrow TG U σ true (fun _ => False) filterCycOut
      if r0.2.1 = 0 then
        (r0.1, 1)
      else
        let next := dirtySeedNarrowRoundsFuel TG U filterCycOut fuel r0.1 r0.2.2
        (next.1, next.2 + 1)

/-- Canonical **Cascade-Only Narrow Dirty-Seed CSR `MajorGC`** with fuel `|V(σ)| + 1`. -/
noncomputable def dirtySeedMajorGCNarrow (TG : TypeGraph) (U : SurvivorOperator TG)
    (filterCycOut : Bool) (σ : SafeState) : SafeState × Nat :=
  dirtySeedMajorGCNarrowFuel TG U filterCycOut (σ.liveIds.length + 1) σ

/-- Narrow round dirty-seed contract:
    1. Subset chain `P_r^{casc+} ⊆ P_r^{casc} ⊆ P_r`;
    2. Tracks EVERY surviving `u ∈ V_cyc(σ')` (with `outDeg_{G_cyc(σ')}(u) ≥ 1` if `filterCycOut`)
       that has an incoming edge `(p, s, u)` in `σ` from a **cascade-freed** parent
       `p ∈ Δ_casc` (`¬ Gamma p ∧ p ∉ σ'.liveIds`);
    3. Emits `[]` whenever `CascadeRelease` frees zero nodes (`|V'| + |Γ| = |V|`). -/
theorem collectRoundNarrow_dirty_spec {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) (fullDrain : Bool) (P_extra : ObjId → Prop)
    (filterCycOut : Bool) :
    let res := collectRoundNarrow TG U σ fullDrain P_extra filterCycOut
    let σ' := res.1
    let k := res.2.1
    let dirtyN := res.2.2
    let Seeds := roundSeeds TG σ fullDrain P_extra
    letI : DecidablePred (markGrayM TG σ Seeds) := decPred _
    (∀ u ∈ dirtyN, σ'.isCycObj TG u = true) ∧
    (∀ u ∈ dirtyN, u ∈ (collectRound TG U σ fullDrain P_extra).2.2) ∧
    (k > 0 → ∀ u, u ∈ σ'.liveIds → σ'.isCycObj TG u = true →
      (filterCycOut = true → outDeg (σ'.G_cyc TG) u ≥ 1) →
      (∃ e ∈ (σ.G_heap TG).edges,
        ¬ whiteGamma TG σ (markGrayM TG σ Seeds) e.src ∧ e.src ∉ σ'.liveIds ∧ e.dst = u) →
      u ∈ dirtyN) ∧
    (σ'.liveIds.length + k = σ.liveIds.length → dirtyN = []) := by
  intro res σ' k dirtyN Seeds
  letI dM : DecidablePred (markGrayM TG σ Seeds) := decPred _
  dsimp only [dirtyN, k, σ', res]
  unfold collectRoundNarrow collectRound
  dsimp only
  split
  · refine ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by dsimp only at h; omega), fun _ => rfl⟩
  · next hempty =>
    let W0 := roundW0 σ fullDrain
    let S_old1 := roundSOld1 σ fullDrain
    let M := markGrayM TG σ Seeds
    let D := rescueD TG σ M
    letI dD : DecidablePred D := decPred D
    let Gamma := whiteGamma TG σ M
    letI dGamma : DecidablePred Gamma := decPred Gamma
    let W'_surv := U.select σ W0 D S_old1
    let S_old2 := fun v => (S_old1 v ∧ ¬ D v) ∨ W'_surv v
    letI dS2 : DecidablePred S_old2 := decPred S_old2
    let gammaCount := card (σ.G_heap TG) Gamma
    split
    · refine ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by dsimp only at h; omega), fun _ => rfl⟩
    · next hgc0 =>
      dsimp only
      let S_old3 := fun v => S_old2 v ∧ ¬ Gamma v
      letI dS3 : DecidablePred S_old3 := decPred S_old3
      let σw := phase3WhiteState σ fullDrain S_old3 Gamma
      let Q := phase3QExt TG σ Gamma
      have hD_cyc : ∀ v, D v → σ.isCycObj TG v = true := fun v h => markGrayM_subset_cyc (rescueD_subset_M h)
      have hW'_sub_D : ∀ v, W'_surv v → D v := U.subset_D σ W0 D S_old1 hwf hD_cyc
      have hS2_cyc : ∀ v, S_old2 v → σ.isCycObj TG v = true := by
        intro v hv
        rcases hv with ⟨hs1, _⟩ | hw'
        · exact hwf.i4_subset_cyc v ((roundW0_union_roundSOld1 σ fullDrain v).mpr (Or.inr hs1))
        · exact hD_cyc v (hW'_sub_D v hw')
      have hS3_cyc : ∀ v, S_old3 v → σ.isCycObj TG v = true ∧ ¬ Gamma v := fun v ⟨hs2, hng⟩ => ⟨hS2_cyc v hs2, hng⟩
      have hphase2b_dfvs := lemma_2_5_phase2b_dfvs hwf U fullDrain P_extra
      have hiso : ∀ w, Gamma w → σ.roots w = 0 ∧ ∀ e ∈ (σ.G_heap TG).edges, e.dst = w → Gamma e.src :=
        fun w hw => whiteGamma_isolated hwf hw
      obtain ⟨hpre_w, _, _, _⟩ :=
        phase3WhiteState_preRelease hwf fullDrain S_old3 Gamma hiso hS3_cyc hphase2b_dfvs
      have hnarrow := lemma_4B_1_cascadeReleaseNarrow hpre_w filterCycOut
      have hlem := lemma_1_1_cascadeRelease hpre_w
      have hEw := phase3WhiteState_G_heap_edges (TG := TG) σ fullDrain S_old3 Gamma
      have hlen_w : σw.liveIds.length + gammaCount = σ.liveIds.length := by
        have hsplit := cardIn_union_disjoint (V := σ.liveIds) (P := fun v => ¬ Gamma v) (Q := Gamma)
          (fun _ _ ⟨h1, h2⟩ => h1 h2)
        have hall : cardIn σ.liveIds (fun v => ¬ Gamma v ∨ Gamma v) = σ.liveIds.length := by
          unfold cardIn
          have hflt : σ.liveIds.filter (fun v => decide (¬ Gamma v ∨ Gamma v)) = σ.liveIds := by
            induction σ.liveIds with
            | nil => rfl
            | cons a t ih =>
              have hdec : decide (¬ Gamma a ∨ Gamma a) = true :=
                decide_eq_true_eq.mpr (by by_cases h : Gamma a; exact Or.inr h; exact Or.inl h)
              simp only [List.filter_cons, hdec, ite_true, ih]
          rw [hflt]
        have h1 : cardIn σ.liveIds (fun v => ¬ Gamma v) = σw.liveIds.length := rfl
        have h2 : cardIn σ.liveIds Gamma = gammaCount := rfl
        omega
      refine ⟨hnarrow.2.1, hnarrow.2.2.2.1, ?_, ?_⟩
      · intro _ u hu' hu_cyc' hout ⟨e, he, hsrc_ng, hsrc_not', hdst⟩
        have hsub_c : IsSubgraph ((cascadeReleaseNarrow TG σw Q filterCycOut).1.G_heap TG) (σw.G_heap TG) := by
          rw [hnarrow.1]; exact hlem.2.2.2.2.1
        have hu_w : u ∈ σw.liveIds := hsub_c.1 u hu'
        have hu_ng : ¬ Gamma u := of_decide_eq_true (List.mem_filter.mp hu_w).2
        have hhe : e ∈ (σw.G_heap TG).edges := (hEw e).mpr ⟨he, hsrc_ng, hdst ▸ hu_ng⟩
        have hu_arc_w : σw.isArc u = true := by
          have hr_snd := theorem_2_collectRound_sound U hwf fullDrain P_extra
          have hst_all := (collectRoundNarrow_eq_collectRound_state TG U σ fullDrain P_extra filterCycOut).1
          -- `u` is `isCycObj` in `σ'`, hence `isArc` in `σ'` by `WF`, hence `isArc` in `σw`!
          have hu_cyc_w : σw.isCycObj TG u = true := by
            have hsome' : ((cascadeReleaseNarrow TG σw Q filterCycOut).1.heap u).isSome :=
              ((cascadeReleaseNarrow TG σw Q filterCycOut).1.heap_dom u).mpr hu'
            cases hr' : (cascadeReleaseNarrow TG σw Q filterCycOut).1.heap u with
            | none => simp [hr'] at hsome'
            | some r' =>
              have hr'o : (cascadeRelease TG σw Q).1.heap u = some r' := hnarrow.1 ▸ hr'
              obtain ⟨rw_, hrw, hty, _, _⟩ := hlem.2.2.2.2.2.2.1 u (hnarrow.1 ▸ hu') r' hr'o
              have hrw' : σw.heap u = some rw_ := hrw
              have hu_cyc'' : (cascadeReleaseNarrow TG σw Q filterCycOut).1.isCycObj TG u = true := hu_cyc'
              unfold SafeState.isCycObj at hu_cyc'' ⊢
              simp only [hr', hrw', hty] at hu_cyc'' ⊢
              exact hu_cyc''
          have hsomew : (σw.heap u).isSome := (σw.heap_dom u).mpr hu_w
          cases hrw : σw.heap u with
          | none => simp [hrw] at hsomew
          | some rw_ =>
            simp only [σw, phase3WhiteState, hu_ng, ite_false, Option.map_eq_some_iff] at hrw
            obtain ⟨r0, hr0, rfl⟩ := hrw
            have hu_cyc0 : σ.isCycObj TG u = true := by
              unfold SafeState.isCycObj at hu_cyc_w ⊢
              simp only [σw, phase3WhiteState, hu_ng, ite_false, hr0, Option.map_some] at hu_cyc_w
              rw [hr0]; exact hu_cyc_w
            have himm0 : r0.immortal = false := hwf.isCycObj_nonimmortal hu_cyc0 hr0
            simp [SafeState.isArc, σw, phase3WhiteState, hu_ng, hr0, himm0]
        exact hnarrow.2.2.2.2.1 u hu_cyc' hu_arc_w hout ⟨e, hhe, hsrc_not', hdst⟩
      · intro hlen_eq
        have hlen_eq' : (cascadeReleaseNarrow TG (phase3WhiteState σ fullDrain S_old3 Gamma) (phase3QExt TG σ Gamma) filterCycOut).1.liveIds.length + gammaCount = σ.liveIds.length := hlen_eq
        have hlen_w' : (phase3WhiteState σ fullDrain S_old3 Gamma).liveIds.length + gammaCount = σ.liveIds.length := hlen_w
        exact hnarrow.2.2.2.2.2 (by omega)

/-- Multi-round soundness of `dirtySeedNarrowRoundsFuel` (inherited immediately from `theorem_2_collectRound_sound`). -/
theorem theorem_4B_dirtySeedNarrowRoundsFuel_sound {TG : TypeGraph} (U : SurvivorOperator TG)
    (filterCycOut : Bool) :
    ∀ fuel {σ : SafeState} (P : List ObjId), WF TG σ →
      MultiRoundSoundSpec TG σ (dirtySeedNarrowRoundsFuel TG U filterCycOut fuel σ P).1 := by
  intro fuel
  induction fuel with
  | zero => intro σ _ hwf; exact MultiRoundSoundSpec.refl hwf
  | succ fuel ih =>
    intro σ P hwf
    unfold dirtySeedNarrowRoundsFuel
    by_cases hstop : P = [] ∧ σ.sNew = []
    · simp only [hstop, and_self, ite_true]; exact MultiRoundSoundSpec.refl hwf
    · simp only [hstop, ite_false]
      have heq := collectRoundNarrow_eq_collectRound_state TG U σ false (fun v => v ∈ P) filterCycOut
      have hr := theorem_2_collectRound_sound U hwf false (fun v => v ∈ P)
      by_cases hk0 : (collectRoundNarrow TG U σ false (fun v => v ∈ P) filterCycOut).2.1 = 0
      · simp only [hk0, ite_true]; rw [heq.1]; exact hr.toMulti
      · simp only [hk0, ite_false]
        have hr_wf : WF TG (collectRoundNarrow TG U σ false (fun v => v ∈ P) filterCycOut).1 := heq.1 ▸ hr.wf'
        exact (heq.1 ▸ hr.toMulti).trans (ih _ hr_wf)

/-- Multi-round soundness of `dirtySeedMajorGCNarrow`. -/
theorem theorem_4B_dirtySeedMajorGCNarrow_sound {TG : TypeGraph} (U : SurvivorOperator TG)
    (filterCycOut : Bool) {σ : SafeState} (hwf : WF TG σ) :
    MultiRoundSoundSpec TG σ (dirtySeedMajorGCNarrow TG U filterCycOut σ).1 := by
  unfold dirtySeedMajorGCNarrow dirtySeedMajorGCNarrowFuel
  dsimp only
  split
  · -- `sNew = [] ∧ sOld = []`: `allocCtr := 0` preserves `MultiRoundSoundSpec`
    exact {
      wf' := {
        slots_dom := hwf.slots_dom, i1_arc_accounting := hwf.i1_arc_accounting,
        i1_immortal := hwf.i1_immortal, i2_live_pos := hwf.i2_live_pos,
        i3_root_closure := hwf.i3_root_closure, i3_heap_closure := hwf.i3_heap_closure,
        i3_weak_closure := hwf.i3_weak_closure, i3_weak_unique := hwf.i3_weak_unique,
        i4_disjoint := hwf.i4_disjoint, i4_subset_cyc := hwf.i4_subset_cyc,
        i4_header_bit := hwf.i4_header_bit, i5_dfvs := hwf.i5_dfvs,
        i6_prim_leaf_closure := hwf.i6_prim_leaf_closure, i6_type_graph := hwf.i6_type_graph }
      sub := ⟨fun _ h => h, fun _ h => h⟩
      roots_eq := rfl
      reach_sub_live := fun _ h => h.1
      immortal_survives := fun _ h _ => h
      reach_iff := fun _ => Iff.rfl
      unreach_iff := fun _ => ⟨fun h => ⟨h, SafeState.isArc_mem_liveIds h.1⟩, fun h => h.1⟩
      surv_pres := fun _ _ r hr => ⟨r, hr, rfl, rfl, rfl, rfl⟩
      weakIds_eq := rfl
      weakCB_spec := fun cb => by
        cases hcb : σ.weakCB cb with
        | none => rfl
        | some wr =>
          simp only [Option.map_some, Option.some.injEq]
          cases htar : wr.target with
          | none => rfl
          | some o =>
            have ho := SafeState.isArc_mem_liveIds ((hwf.i3_weak_closure cb wr hcb).2 o htar)
            simp [ho] }
  · have heq := collectRoundNarrow_eq_collectRound_state TG U σ true (fun _ => False) filterCycOut
    have hr0 := theorem_2_collectRound_sound U hwf true (fun _ => False)
    by_cases hk0 : (collectRoundNarrow TG U σ true (fun _ => False) filterCycOut).2.1 = 0
    · simp only [hk0, ite_true]; rw [heq.1]; exact hr0.toMulti
    · simp only [hk0, ite_false]
      have hr0_wf : WF TG (collectRoundNarrow TG U σ true (fun _ => False) filterCycOut).1 := heq.1 ▸ hr0.wf'
      exact (heq.1 ▸ hr0.toMulti).trans (theorem_4B_dirtySeedNarrowRoundsFuel_sound U filterCycOut _ _ hr0_wf)

end NarrowCollector

/-! ## 4B.3 Core Theorem: Cascade-Only `DirtySeedInvariant` Preservation & Refinement -/

section NarrowRefinement

/-- **Core Direction 4B Theorem (`narrowDirtySeed_step_preserves_IH`)**:
    Suppose a round from well-formed `σ` deletes EVERY source SCC of `U(σ)` and returns `k > 0`.
    Then EVERY source SCC `K'` of `U(σ')` contains a vertex `v ∈ K'` with:
    1. `outDeg (σ'.G_cyc TG) v ≥ 1` (since `K'` is a non-trivial SCC inside `V_cyc(σ')`);
    2. An incoming edge `(p, s, v) ∈ E_heap(σ)` from a **cascade-freed** parent `p ∈ Δ_casc`
       (`¬ Gamma p ∧ p ∉ σ'.liveIds`), strictly excluding direct `Γ → V_cyc` edges!
    Consequently `DirtySeedInvariant TG σ' (collectRoundNarrow ... filterCycOut).2.2` holds for
    BOTH `P_r^{casc}` (`filterCycOut = false`) AND `P_r^{casc+}` (`filterCycOut = true`)! -/
theorem narrowDirtySeed_step_preserves_IH {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) (fullDrain : Bool) (P_extra : ObjId → Prop)
    (filterCycOut : Bool)
    (hsrc_del :
      letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
      ∀ s, InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s →
        s ∉ (collectRoundNarrow TG U σ fullDrain P_extra filterCycOut).1.liveIds)
    (hk_pos : (collectRoundNarrow TG U σ fullDrain P_extra filterCycOut).2.1 > 0) :
    DirtySeedInvariant TG (collectRoundNarrow TG U σ fullDrain P_extra filterCycOut).1
      (collectRoundNarrow TG U σ fullDrain P_extra filterCycOut).2.2 := by
  have heq := collectRoundNarrow_eq_collectRound_state TG U σ fullDrain P_extra filterCycOut
  have hr_orig := theorem_2_collectRound_sound U hwf fullDrain P_extra
  have hdspec := collectRoundNarrow_dirty_spec U hwf fullDrain P_extra filterCycOut
  let res := collectRoundNarrow TG U σ fullDrain P_extra filterCycOut
  let σ' := res.1
  let dirtyN := res.2.2
  have hst : σ' = (collectRound TG U σ fullDrain P_extra).1 := heq.1
  have hr : RoundSpec TG σ fullDrain P_extra σ' (collectRound TG U σ fullDrain P_extra).2.1
      (collectRound TG U σ fullDrain P_extra).2.2 := hst ▸ hr_orig
  let Seeds := roundSeeds TG σ fullDrain P_extra
  let M := markGrayM TG σ Seeds
  letI dM : DecidablePred M := decPred M
  let D := rescueD TG σ M
  let Gamma := whiteGamma TG σ M
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  letI : DecidablePred (SafeState.Unreachable TG σ') := decPred _
  let GU := inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)
  let GU' := inducedSubgraph (σ'.G_heap TG) (SafeState.Unreachable TG σ')
  intro s hs'
  let K' : ObjId → Prop := fun x => SameSCC GU' s x
  obtain ⟨h1', h2', h3_cyc', _⟩ := lemma_3_1_sourceSCC_props hr.wf' hs'
  have hK'_cyc0 : ∀ x, K' x → σ.isCycObj TG x = true := by
    intro x hKx
    have hx_live' := (h1' x hKx).1
    have hx_cyc' := h3_cyc' x hKx
    have hsome' : (σ'.heap x).isSome := (σ'.heap_dom x).mpr hx_live'
    cases hrx' : σ'.heap x with
    | none => simp [hrx'] at hsome'
    | some rx' =>
      obtain ⟨rx0, hrx0, hty, _, _, _⟩ := hr.surv_pres x hx_live' rx' hrx'
      unfold SafeState.isCycObj at hx_cyc' ⊢
      simp only [hrx', hrx0, hty] at hx_cyc' ⊢
      exact hx_cyc'
  -- Helper: any surviving vertex `a ∈ σ'.liveIds` with edge `(a, _, b) ∈ E(σ)` into `b ∈ K'` has `K' a`!
  have hsurv_pred_in_K' : ∀ e ∈ (σ.G_heap TG).edges, e.src ∈ σ'.liveIds → K' e.dst → K' e.src := by
    intro e he hsrc' hdstK'
    obtain ⟨r0, hr0, hslot, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he
    have hsome' : (σ'.heap e.src).isSome := (σ'.heap_dom e.src).mpr hsrc'
    cases hr' : σ'.heap e.src with
    | none => simp [hr'] at hsome'
    | some r' =>
      obtain ⟨r0a, hr0a, hty, _, hsl, _⟩ := hr.surv_pres e.src hsrc' r' hr'
      rw [hr0] at hr0a; cases hr0a
      have he' : e ∈ (σ'.G_heap TG).edges :=
        SafeState.mem_heapEdges_iff.mpr ⟨r', hr', hty ▸ hslot, hsl ▸ hval, (h1' e.dst hdstK').1⟩
      exact (h1' e.dst hdstK').2.2.2 e he' rfl
  -- Helper: every `v ∈ K'` has `outDeg (σ'.G_cyc TG) v ≥ 1` (by Lemma 3.1(2)–(3) on `σ'`)!
  have hK'_outDeg : ∀ v, K' v → outDeg (σ'.G_cyc TG) v ≥ 1 := by
    intro v hKv
    obtain ⟨C, hvC, hCK'⟩ := h2' v hKv
    obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.mp hvC
    have hi_e : i < C.edges.length := by rw [C.len_eq]; exact hi
    let e := C.edges[i]'hi_e
    have heC : e ∈ C.edges := List.getElem_mem hi_e
    have he_heap : e ∈ (σ'.G_heap TG).edges := C.edges_in e heC
    have hsrc_v : e.src = v := (C.edges_chain i hi_e).1.trans hvi
    have hdst_C : e.dst ∈ C.verts := (C.edges_endpoints_mem heC).2
    have he_cyc : e ∈ (σ'.G_cyc TG).edges :=
      mem_G_cyc_edges_iff.mpr ⟨he_heap, hsrc_v ▸ h3_cyc' v hKv, h3_cyc' e.dst (hCK' e.dst hdst_C)⟩
    exact (outDeg_pos_iff (σ'.G_cyc TG) v).mpr ⟨e, he_cyc, hsrc_v⟩
  -- Main structural claim: `∃ e ∈ E(σ), ¬ Gamma e.src ∧ e.src ∉ σ'.liveIds ∧ K' e.dst`!
  have hex_casc_edge : ∃ e ∈ (σ.G_heap TG).edges, ¬ Gamma e.src ∧ e.src ∉ σ'.liveIds ∧ K' e.dst := by
    by_cases hhitM : ∃ x, K' x ∧ M x
    · -- **Case B (`K' ∩ M ≠ ∅`)**: `x ∈ D = Reach_{G_cyc[M]}(D_0)`, trace `q -> d ->* x` avoiding `Γ`!
      obtain ⟨x, hKx, hMx⟩ := hhitM
      have hnotGx : ¬ Gamma x := fun hgx => hr.gamma_freed x hgx (h1' x hKx).1
      have hDx : D x := Classical.byContradiction fun hnotD => hnotGx ⟨hMx, hnotD⟩
      obtain ⟨d, hd0, hreach_dx⟩ := hDx
      -- Back-walk induction along `d ->* x` inside `G_cyc[M]`:
      -- every vertex along the path stays in `D` (hence `¬ Gamma`); either we hit a freed edge
      -- `(p, _, v)` with `¬ Gamma p ∧ p ∉ σ'.liveIds ∧ K' v`, OR `d` itself survives in `K'`!
      have hwalk_D : ∀ a b, D a → Reach (inducedSubgraph (σ.G_cyc TG) M) a b → K' b →
          (a ∈ σ'.liveIds ∧ K' a) ∨
          (∃ e ∈ (σ.G_heap TG).edges, ¬ Gamma e.src ∧ e.src ∉ σ'.liveIds ∧ K' e.dst) := by
        intro a b hDa hwalk
        induction hwalk with
        | refl => intro hKb; exact Or.inl ⟨(h1' _ hKb).1, hKb⟩
        | @step u y w hadj _ ih =>
          intro hKw
          obtain ⟨e, he, hsrc, hdst⟩ := hadj
          have he_cyc := (mem_inducedSubgraph_edges.mp he).1
          have ⟨he0, _, hy_cyc⟩ := mem_G_cyc_edges_iff.mp he_cyc
          have hDy : D y := lemma_2_5_D_out_closed hDa ⟨e, he0, hsrc, hdst⟩ (hdst ▸ hy_cyc)
          rcases ih hDy hKw with ⟨hy_live', hKy⟩ | hex
          · by_cases hu_live' : u ∈ σ'.liveIds
            · exact Or.inl ⟨hu_live', hsrc ▸ hsurv_pred_in_K' e he0 (hsrc ▸ hu_live') (hdst ▸ hKy)⟩
            · exact Or.inr ⟨e, he0, fun hg => hg.2 (hsrc.symm ▸ hDa), hsrc ▸ hu_live', hdst ▸ hKy⟩
          · exact Or.inr hex
      rcases hwalk_D d x (rescueD0_subset_rescueD hd0) hreach_dx hKx with ⟨hd_live', hKd⟩ | hex
      · -- `d` survived in `K'`, yet `d ∈ D_0` has `trialRc d > 0`!
        have htr_pos := (lemma_2_5_trialRc_pos_iff hwf hd0.1).mp hd0.2
        rcases htr_pos with hroot_d | hin_notM
        · exfalso
          have hd_U0 : SafeState.Unreachable TG σ d := ((hr.unreach_iff d).mp (h1' d hKd).2.1).1
          exact hd_U0.2 ⟨hwf.i3_root_closure d hroot_d, d, hroot_d, Reach.refl d⟩
        · obtain ⟨e0, he0, hq_notM, he0_dst⟩ := (inDegIn_pos_iff (σ.G_heap TG) (fun u => ¬ M u) d).mp hin_notM
          have hq_notG : ¬ Gamma e0.src := fun hg => hq_notM hg.1
          have hq_freed : e0.src ∉ σ'.liveIds := by
            intro hq_live'
            have hKq : K' e0.src := hsurv_pred_in_K' e0 he0 hq_live' (he0_dst ▸ hKd)
            -- `d ∈ K'` reaches `e0.src ∈ K'` inside `GU'`, hence inside `G_cyc(σ)`, forcing `M e0.src`!
            have hd_to_q : Reach GU' d e0.src := hKd.2.trans hKq.1
            have hM_prop : ∀ a b, Reach GU' a b → K' a → K' b → M a → M b := by
              intro a b hr_ab
              induction hr_ab with
              | refl => intro _ _ hMa; exact hMa
              | @step u y w hadj hr_yw ih =>
                intro hKu hKw hMu
                obtain ⟨e1, he1, hs1, hd1⟩ := hadj
                have he1_0 : e1 ∈ (σ.G_heap TG).edges := hr.sub.2 e1 (mem_inducedSubgraph_edges.mp he1).1
                have hKy : K' y := ⟨hKu.1.trans (Reach.single ⟨e1, he1, hs1, hd1⟩), hr_yw.trans hKw.2⟩
                have hMy : M y := lemma_2_5_M_out_closed hMu ⟨e1, he1_0, hs1, hd1⟩ (hK'_cyc0 y hKy)
                exact ih hKy hKw hMy
            exact hq_notM (hM_prop d e0.src hd_to_q hKd hKq hd0.1)
          exact ⟨e0, he0, hq_notG, hq_freed, he0_dst ▸ hKd⟩
      · exact hex
    · -- **Case A (`K' ∩ M = ∅`)**: `K'` received an edge `(p, s, u)` from `p ∉ K'` freed in this round,
      -- and `p ∉ Γ` (else `p ∈ M` and `M`-out-closure forces `u ∈ M`, contradicting `K' ∩ M = ∅`)!
      have hs_live' : s ∈ σ'.liveIds := (mem_inducedSubgraph_verts.mp hs'.1).1
      have hs_U0 : SafeState.Unreachable TG σ s := ((hr.unreach_iff s).mp (mem_inducedSubgraph_verts.mp hs'.1).2).1
      have hs_GU : s ∈ GU.verts := mem_inducedSubgraph_verts.mpr ⟨hr.sub.1 s hs_live', hs_U0⟩
      have hex_edge : ∃ e ∈ (σ.G_heap TG).edges, ¬ K' e.src ∧ K' e.dst :=
        Classical.byContradiction fun hno => by
          have hclosed : ∀ e ∈ (σ.G_heap TG).edges, K' e.dst → K' e.src := fun e he hd =>
            Classical.byContradiction fun hns => hno ⟨e, he, hns, hd⟩
          have hs_src0 : InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s := by
            refine ⟨hs_GU, fun x hxs => ?_⟩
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
      have hp_freed : e.src ∉ σ'.liveIds := fun hp_live' =>
        hp_notK' (hsurv_pred_in_K' e he0 hp_live' hu_K')
      have hp_notG : ¬ Gamma e.src := fun hpG => by
        have huM : M e.dst := lemma_2_5_M_out_closed hpG.1 ⟨e, he0, rfl, rfl⟩ (hK'_cyc0 e.dst hu_K')
        exact hhitM ⟨e.dst, hu_K', huM⟩
      exact ⟨e, he0, hp_notG, hp_freed, hu_K'⟩
  obtain ⟨e, he0, hsrc_ng, hsrc_freed, hdst_K'⟩ := hex_casc_edge
  have hv_dirty : e.dst ∈ dirtyN :=
    hdspec.2.2.1 hk_pos e.dst (h1' e.dst hdst_K').1 (h3_cyc' e.dst hdst_K')
      (fun _ => hK'_outDeg e.dst hdst_K') ⟨e, he0, hsrc_ng, hsrc_freed, rfl⟩
  exact ⟨e.dst, hv_dirty, hdst_K'⟩

/-- Inductive completeness & tight height bound for `dirtySeedNarrowRoundsFuel`. -/
private theorem dirtySeedNarrowRoundsFuel_complete_and_height {TG : TypeGraph} (U : SurvivorOperator TG)
    (filterCycOut : Bool) :
    ∀ h {σ : SafeState} {P : List ObjId} {fuel : Nat},
      WF TG σ →
      DirtySeedInvariant TG σ P →
      (letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
       CondHeightBounded (σ.G_heap TG) (SafeState.Unreachable TG σ) h) →
      σ.liveIds.length + 1 ≤ fuel →
      let res := dirtySeedNarrowRoundsFuel TG U filterCycOut fuel σ P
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
      unfold dirtySeedNarrowRoundsFuel
      by_cases hstop : P = [] ∧ σ.sNew = []
      · simp only [hstop, and_self, ite_true]; exact ⟨hU0, by omega⟩
      · simp only [hstop, ite_false]
        have heq := collectRoundNarrow_eq_collectRound_state TG U σ false (fun v => v ∈ P) filterCycOut
        have hr := theorem_2_collectRound_sound U hwf false (fun v => v ∈ P)
        have hk0_orig : (collectRound TG U σ false (fun v => v ∈ P)).2.1 = 0 :=
          Classical.byContradiction fun hne => by
            obtain ⟨dM, w, _, hg⟩ := hr.k_pos_iff.mp (Nat.pos_of_ne_zero hne)
            have hw_arc : σ.isArc w = true := hwf.isCycObj_isArc (markGrayM_subset_cyc hg.1)
            exact hU0 w ⟨hw_arc, fun hreach => hr.gamma_disjoint_reach w hreach hg⟩
        have hk0 : (collectRoundNarrow TG U σ false (fun v => v ∈ P) filterCycOut).2.1 = 0 :=
          heq.2.trans hk0_orig
        simp only [hk0, ite_true]
        rw [heq.1]
        exact ⟨fun o ho => hU0 o ((hr.k_zero_same hk0_orig).2.2 o |>.mp ho), by omega⟩
  | succ h ih =>
    intro σ P fuel hwf hIH hb hfuel
    cases fuel with
    | zero => omega
    | succ fuel0 =>
      unfold dirtySeedNarrowRoundsFuel
      letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
      by_cases hstop : P = [] ∧ σ.sNew = []
      · simp only [hstop, and_self, ite_true]
        refine ⟨fun o ho => ?_, by omega⟩
        obtain ⟨s, hs⟩ := lemma_3_1_exists_sourceSCC ho
        obtain ⟨u, huP, _⟩ := hIH s hs
        rw [hstop.1] at huP; cases huP
      · simp only [hstop, ite_false]
        have heq := collectRoundNarrow_eq_collectRound_state TG U σ false (fun v => v ∈ P) filterCycOut
        have hr := theorem_2_collectRound_sound U hwf false (fun v => v ∈ P)
        let Seeds := roundSeeds TG σ false (fun v => v ∈ P)
        letI dM : DecidablePred (markGrayM TG σ Seeds) := decPred _
        have hsrc_gamma : ∀ s, InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s →
            ∀ x, SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s x →
              whiteGamma TG σ (markGrayM TG σ Seeds) x := by
          intro s hs x hKx
          obtain ⟨u, huP, hKu⟩ := hIH s hs
          obtain ⟨_, _, h3_cyc, _⟩ := lemma_3_1_sourceSCC_props hwf hs
          exact (lemma_3_2_seeded_sourceSCC_progress hwf hs ⟨u, hKu, Or.inr ⟨huP, h3_cyc u hKu⟩⟩ x hKx).2.2.2
        by_cases hk0 : (collectRoundNarrow TG U σ false (fun v => v ∈ P) filterCycOut).2.1 = 0
        · simp only [hk0, ite_true]
          have hk0_orig : (collectRound TG U σ false (fun v => v ∈ P)).2.1 = 0 := heq.2.symm.trans hk0
          rw [heq.1]
          refine ⟨fun o ho => ?_, by omega⟩
          have ho0 : SafeState.Unreachable TG σ o := ((hr.k_zero_same hk0_orig).2.2 o).mp ho
          obtain ⟨s, hs⟩ := lemma_3_1_exists_sourceSCC ho0
          have hpos : (collectRound TG U σ false (fun v => v ∈ P)).2.1 > 0 :=
            hr.k_pos_iff.mpr ⟨dM, s, (mem_inducedSubgraph_verts.mp hs.1).1,
              hsrc_gamma s hs s ⟨Reach.refl s, Reach.refl s⟩⟩
          omega
        · simp only [hk0, ite_false]
          let res := collectRoundNarrow TG U σ false (fun v => v ∈ P) filterCycOut
          have hk_pos : res.2.1 > 0 := Nat.pos_of_ne_zero hk0
          have hsrc_del : ∀ s, InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s →
              s ∉ res.1.liveIds := fun s hs => by
            dsimp only [res]; rw [heq.1]
            exact hr.gamma_freed s (hsrc_gamma s hs s ⟨Reach.refl s, Reach.refl s⟩)
          have hIH' : DirtySeedInvariant TG res.1 res.2.2 :=
            narrowDirtySeed_step_preserves_IH U hwf false (fun v => v ∈ P) filterCycOut hsrc_del hk_pos
          letI : DecidablePred (SafeState.Unreachable TG res.1) := decPred _
          have hr_wf' : WF TG res.1 := heq.1 ▸ hr.wf'
          have hr_sub : IsSubgraph (res.1.G_heap TG) (σ.G_heap TG) := heq.1 ▸ hr.sub
          have hr_unr : ∀ o, SafeState.Unreachable TG res.1 o ↔ SafeState.Unreachable TG σ o ∧ o ∈ res.1.liveIds :=
            heq.1 ▸ hr.unreach_iff
          have hr_multi : MultiRoundSoundSpec TG σ res.1 := heq.1 ▸ hr.toMulti
          have hb' : CondHeightBounded (res.1.G_heap TG) (SafeState.Unreachable TG res.1) h :=
            condHeight_decreases_when_sources_removed hb
              (fun v hv => by
                have ⟨hl1, hu1⟩ := mem_inducedSubgraph_verts.mp hv
                exact mem_inducedSubgraph_verts.mpr ⟨hr_sub.1 v hl1, ((hr_unr v).mp hu1).1⟩)
              (round_reach_unreach_iff hwf hr_multi)
              (fun s hs hs1 => hsrc_del s hs (mem_inducedSubgraph_verts.mp hs1).1)
          have hlt : res.1.liveIds.length < σ.liveIds.length := by
            have hl := hr.live_len_le
            have hkp : (collectRound TG U σ false (fun v => v ∈ P)).2.1 > 0 := heq.2 ▸ hk_pos
            dsimp only [res]; rw [heq.1]; omega
          have hrec := ih (P := res.2.2) (fuel := fuel0) hr_wf' hIH' hb' (by omega)
          dsimp only [res] at hrec
          exact ⟨hrec.1, by omega⟩

/-- **Theorem 4B (Cascade-Only Narrow Dirty-Seed Major GC Refinement Theorem — `P_r^{casc}` & `P_r^{casc+}`)**:
    For ANY admissible `SurvivorOperator U`, ANY `filterCycOut : Bool`, and ANY well-formed `σ`,
    letting `σ_nar := (dirtySeedMajorGCNarrow TG U filterCycOut σ).1`,
    `σ_full := (majorGC TG U σ).1`, and `σ_csr := (dirtySeedMajorGC TG U σ).1`:
    1. `WF TG σ_nar` holds (all of I1–I6);
    2. `U(σ_nar) = ∅` (exact completeness);
    3. Exact surviving-set / roots / edges / types / slots / `hasWeak` / ARC `rc` / `weakCB`
       equivalence with BOTH full-drain `majorGC` AND original `dirtySeedMajorGC`;
    4. Tight condensation-DAG height bound `(dirtySeedMajorGCNarrow TG U filterCycOut σ).2 ≤ h + 1`
       (hence `≤ min(|V(σ)|, h) + 1`). -/
theorem theorem_4B_narrowDirtySeedMajorGC_refinement {TG : TypeGraph} (U : SurvivorOperator TG)
    (filterCycOut : Bool) {σ : SafeState} (hwf : WF TG σ) :
    let σ_nar := (dirtySeedMajorGCNarrow TG U filterCycOut σ).1
    let σ_full := (majorGC TG U σ).1
    let σ_csr := (dirtySeedMajorGC TG U σ).1
    WF TG σ_nar ∧
    (∀ o, ¬ SafeState.Unreachable TG σ_nar o) ∧
    (∀ o, o ∈ σ_nar.liveIds ↔ o ∈ σ_full.liveIds) ∧
    (∀ o, o ∈ σ_nar.liveIds ↔ o ∈ σ_csr.liveIds) ∧
    σ_nar.roots = σ_full.roots ∧
    (∀ e, e ∈ (σ_nar.G_heap TG).edges ↔ e ∈ (σ_full.G_heap TG).edges) ∧
    (∀ o r_nar r_full, σ_nar.heap o = some r_nar → σ_full.heap o = some r_full →
      r_nar.ty = r_full.ty ∧ r_nar.immortal = r_full.immortal ∧ r_nar.slots = r_full.slots ∧
      r_nar.hasWeak = r_full.hasWeak ∧ (r_nar.immortal = false → r_nar.rc = r_full.rc)) ∧
    σ_nar.weakIds = σ_full.weakIds ∧
    (∀ cb, σ_nar.weakCB cb = σ_full.weakCB cb) ∧
    (∀ h, (letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
           CondHeightBounded (σ.G_heap TG) (SafeState.Unreachable TG σ) h) →
      (dirtySeedMajorGCNarrow TG U filterCycOut σ).2 ≤ h + 1) := by
  intro σ_nar σ_full σ_csr
  have hs_nar := theorem_4B_dirtySeedMajorGCNarrow_sound U filterCycOut hwf
  have hs_full := theorem_2_majorGC_sound U hwf
  have ⟨_, hU_full, _⟩ := theorem_3A_majorGC_complete U hwf
  have h3c := theorem_3C_dirtySeedMajorGC_refinement U hwf
  have hcomplete_and_height : ∀ h,
      (letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
       CondHeightBounded (σ.G_heap TG) (SafeState.Unreachable TG σ) h) →
      (∀ o, ¬ SafeState.Unreachable TG σ_nar o) ∧
      (dirtySeedMajorGCNarrow TG U filterCycOut σ).2 ≤ h + 1 := by
    intro h hb
    letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
    dsimp only [σ_nar]
    unfold dirtySeedMajorGCNarrow dirtySeedMajorGCNarrowFuel
    by_cases hw : σ.sNew = [] ∧ σ.sOld = []
    · simp only [hw, and_self, ite_true]
      refine ⟨fun o ho => ?_, by omega⟩
      obtain ⟨s, hs⟩ := lemma_3_1_exists_sourceSCC ho
      obtain ⟨_, _, _, w, _, hwW⟩ := lemma_3_1_sourceSCC_props hwf hs
      rcases hwW with hsn | hso
      · rw [hw.1] at hsn; cases hsn
      · rw [hw.2] at hso; cases hso
    · simp only [hw, ite_false]
      have heq0 := collectRoundNarrow_eq_collectRound_state TG U σ true (fun _ => False) filterCycOut
      have hr0 := theorem_2_collectRound_sound U hwf true (fun _ => False)
      have hdel0 := lemma_3_2_fullDrain_deletes_all_sources U hwf (fun _ => False)
      by_cases hk0 : (collectRoundNarrow TG U σ true (fun _ => False) filterCycOut).2.1 = 0
      · simp only [hk0, ite_true]
        have hk0_orig : (collectRound TG U σ true (fun _ => False)).2.1 = 0 := heq0.2.symm.trans hk0
        rw [heq0.1]
        refine ⟨fun o ho => ?_, by omega⟩
        have ho0 : SafeState.Unreachable TG σ o := ((hr0.k_zero_same hk0_orig).2.2 o).mp ho
        have hpos := hdel0.2 ⟨o, ho0⟩
        omega
      · simp only [hk0, ite_false]
        let r0 := collectRoundNarrow TG U σ true (fun _ => False) filterCycOut
        have hk0_pos : r0.2.1 > 0 := Nat.pos_of_ne_zero hk0
        have hk0_orig_pos : (collectRound TG U σ true (fun _ => False)).2.1 > 0 := heq0.2 ▸ hk0_pos
        have hlt : r0.1.liveIds.length < σ.liveIds.length := by
          dsimp only [r0]; rw [heq0.1]; have := hr0.live_len_le; omega
        have hIH1 : DirtySeedInvariant TG r0.1 r0.2.2 :=
          narrowDirtySeed_step_preserves_IH U hwf true (fun _ => False) filterCycOut
            (fun s hs => by rw [heq0.1]; exact hdel0.1 s hs s ⟨Reach.refl s, Reach.refl s⟩)
            hk0_pos
        cases h with
        | zero =>
          exfalso
          have hU0 : ∀ o, ¬ SafeState.Unreachable TG σ o := fun o ho =>
            (condHeightBounded_zero_iff _ _).mp hb o (SafeState.isArc_mem_liveIds ho.1) ho
          obtain ⟨dM, w, _, hg⟩ := hr0.k_pos_iff.mp hk0_orig_pos
          exact hU0 w ⟨hwf.isCycObj_isArc (markGrayM_subset_cyc hg.1),
            fun hr => hr0.gamma_disjoint_reach w hr hg⟩
        | succ h' =>
          letI : DecidablePred (SafeState.Unreachable TG r0.1) := decPred _
          have hr0_wf' : WF TG r0.1 := heq0.1 ▸ hr0.wf'
          have hr0_sub : IsSubgraph (r0.1.G_heap TG) (σ.G_heap TG) := heq0.1 ▸ hr0.sub
          have hr0_unr : ∀ o, SafeState.Unreachable TG r0.1 o ↔ SafeState.Unreachable TG σ o ∧ o ∈ r0.1.liveIds :=
            heq0.1 ▸ hr0.unreach_iff
          have hr0_multi : MultiRoundSoundSpec TG σ r0.1 := heq0.1 ▸ hr0.toMulti
          have hb1 : CondHeightBounded (r0.1.G_heap TG) (SafeState.Unreachable TG r0.1) h' :=
            condHeight_decreases_when_sources_removed hb
              (fun v hv => by
                have ⟨hl1, hu1⟩ := mem_inducedSubgraph_verts.mp hv
                exact mem_inducedSubgraph_verts.mpr ⟨hr0_sub.1 v hl1, ((hr0_unr v).mp hu1).1⟩)
              (round_reach_unreach_iff hwf hr0_multi)
              (fun s hs hs1 => by
                have hs1' := (mem_inducedSubgraph_verts.mp hs1).1
                dsimp only [r0] at hs1'; rw [heq0.1] at hs1'
                exact hdel0.1 s hs s ⟨Reach.refl s, Reach.refl s⟩ hs1')
          have hrec := dirtySeedNarrowRoundsFuel_complete_and_height U filterCycOut h'
            (P := r0.2.2) (fuel := σ.liveIds.length) hr0_wf' hIH1 hb1 (by omega)
          dsimp only [r0] at hrec
          exact ⟨hrec.1, by omega⟩
  have htriv_h : letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
      CondHeightBounded (σ.G_heap TG) (SafeState.Unreachable TG σ) σ.liveIds.length := by
    letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
    exact fun xs hc => hc.length_le_verts
  have hU_nar : ∀ o, ¬ SafeState.Unreachable TG σ_nar o :=
    (hcomplete_and_height σ.liveIds.length htriv_h).1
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
  have hlive_iff : ∀ o, o ∈ σ_nar.liveIds ↔ o ∈ σ_full.liveIds := fun o =>
    (hlive_char σ_nar hs_nar hU_nar o).trans (hlive_char σ_full hs_full hU_full o).symm
  have hlive_csr_iff : ∀ o, o ∈ σ_nar.liveIds ↔ o ∈ σ_csr.liveIds := fun o =>
    (hlive_iff o).trans (h3c.2.2.1 o).symm
  have hroots_eq : σ_nar.roots = σ_full.roots := hs_nar.roots_eq.trans hs_full.roots_eq.symm
  have hedges_iff : ∀ e, e ∈ (σ_nar.G_heap TG).edges ↔ e ∈ (σ_full.G_heap TG).edges := by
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
    exact ⟨hdir σ_nar σ_full hs_nar hs_full hlive_iff e,
           hdir σ_full σ_nar hs_full hs_nar (fun o => (hlive_iff o).symm) e⟩
  have hrec_eq : ∀ o r_nar r_full, σ_nar.heap o = some r_nar → σ_full.heap o = some r_full →
      r_nar.ty = r_full.ty ∧ r_nar.immortal = r_full.immortal ∧ r_nar.slots = r_full.slots ∧
      r_nar.hasWeak = r_full.hasWeak ∧ (r_nar.immortal = false → r_nar.rc = r_full.rc) := by
    intro o r_nar r_full hr_nar hr_full
    have ho_nar : o ∈ σ_nar.liveIds := (σ_nar.heap_dom o).mp (by simp [hr_nar])
    have ho_full : o ∈ σ_full.liveIds := (σ_full.heap_dom o).mp (by simp [hr_full])
    obtain ⟨r0, hr0, hty1, himm1, hsl1, hhw1⟩ := hs_nar.surv_pres o ho_nar r_nar hr_nar
    obtain ⟨r0', hr0', hty2, himm2, hsl2, hhw2⟩ := hs_full.surv_pres o ho_full r_full hr_full
    rw [hr0] at hr0'; cases hr0'
    refine ⟨hty1.trans hty2.symm, himm1.trans himm2.symm, hsl1.trans hsl2.symm, hhw1.trans hhw2.symm, ?_⟩
    intro himm_f
    have himm_f2 : r_full.immortal = false := (himm1.trans himm2.symm).symm.trans himm_f
    have hacc1 := hs_nar.wf'.i1_arc_accounting o r_nar hr_nar himm_f
    have hacc2 := hs_full.wf'.i1_arc_accounting o r_full hr_full himm_f2
    rw [hacc1, hacc2, inDeg_eq_of_same_edges hedges_iff o, hroots_eq]
  have hwk_eq : ∀ cb, σ_nar.weakCB cb = σ_full.weakCB cb := by
    intro cb
    rw [hs_nar.weakCB_spec cb, hs_full.weakCB_spec cb]
    cases σ.weakCB cb with
    | none => rfl
    | some wr =>
      simp only [Option.map_some, Option.some.injEq]
      cases wr.target with
      | none => rfl
      | some o =>
        by_cases ho : o ∈ σ_nar.liveIds
        · have ho1 : o ∈ (dirtySeedMajorGCNarrow TG U filterCycOut σ).1.liveIds := ho
          have ho2 : o ∈ (majorGC TG U σ).1.liveIds := (hlive_iff o).mp ho
          simp only [ho1, ho2, ite_true]
        · have ho1 : o ∉ (dirtySeedMajorGCNarrow TG U filterCycOut σ).1.liveIds := ho
          have ho2 : o ∉ (majorGC TG U σ).1.liveIds := fun h => ho ((hlive_iff o).mpr h)
          simp only [ho1, ho2, ite_false]
  exact ⟨hs_nar.wf', hU_nar, hlive_iff, hlive_csr_iff, hroots_eq, hedges_iff, hrec_eq,
    hs_nar.weakIds_eq.trans hs_full.weakIds_eq.symm, hwk_eq,
    fun h hb => (hcomplete_and_height h hb).2⟩

/-- `TALQOR_SSCC_VERIFY_FULL_RESCAN` zero-extra-reclamation theorem for `dirtySeedMajorGCNarrow`. -/
theorem theorem_4B_verify_full_rescan_zero {TG : TypeGraph} (U : SurvivorOperator TG)
    (filterCycOut : Bool) {σ : SafeState} (hwf : WF TG σ) :
    verifyFullRescanGammaCount TG (dirtySeedMajorGCNarrow TG U filterCycOut σ).1 = 0 := by
  have ⟨hwf', hU', _⟩ := theorem_4B_narrowDirtySeedMajorGC_refinement U filterCycOut hwf
  unfold verifyFullRescanGammaCount
  dsimp only
  let σ' := (dirtySeedMajorGCNarrow TG U filterCycOut σ).1
  let M := markGrayM TG σ' σ'.witnesses
  letI dM : DecidablePred M := decPred M
  let Gamma := whiteGamma TG σ' M
  letI dG : DecidablePred Gamma := decPred Gamma
  exact cardIn_eq_zero_iff.mpr fun w _ hgw => by
    have harc : σ'.isArc w = true := hwf'.isCycObj_isArc (markGrayM_subset_cyc hgw.1)
    have hnr : ¬ SafeState.Reach_heap TG σ' w := fun hreach =>
      reach_disjoint_gamma hwf' hreach hgw
    exact hU' w ⟨harc, hnr⟩

/-- Uniform Instantiation for Base SSCC (`baseSurvivorOp`) under `P_r^{casc}` & `P_r^{casc+}`. -/
theorem uniform_instantiation_narrow_base_sscc {TG : TypeGraph} (filterCycOut : Bool)
    {σ : SafeState} (hwf : WF TG σ) :
    let U := baseSurvivorOp TG
    WF TG (dirtySeedMajorGCNarrow TG U filterCycOut σ).1 ∧
    (∀ o, ¬ SafeState.Unreachable TG (dirtySeedMajorGCNarrow TG U filterCycOut σ).1 o) ∧
    (∀ o, o ∈ (dirtySeedMajorGCNarrow TG U filterCycOut σ).1.liveIds ↔
          o ∈ (majorGC TG U σ).1.liveIds) ∧
    verifyFullRescanGammaCount TG (dirtySeedMajorGCNarrow TG U filterCycOut σ).1 = 0 := by
  have h := theorem_4B_narrowDirtySeedMajorGC_refinement (baseSurvivorOp TG) filterCycOut hwf
  exact ⟨h.1, h.2.1, h.2.2.1, theorem_4B_verify_full_rescan_zero (baseSurvivorOp TG) filterCycOut hwf⟩

/-- Uniform Instantiation for Major-GC DFS-FVS (`dfsFvsSurvivorOp`) under `P_r^{casc}` & `P_r^{casc+}`. -/
theorem uniform_instantiation_narrow_dfs_fvs {TG : TypeGraph} (oracle : DfsFvsOracle)
    (filterCycOut : Bool) {σ : SafeState} (hwf : WF TG σ) :
    let U := dfsFvsSurvivorOp TG oracle
    WF TG (dirtySeedMajorGCNarrow TG U filterCycOut σ).1 ∧
    (∀ o, ¬ SafeState.Unreachable TG (dirtySeedMajorGCNarrow TG U filterCycOut σ).1 o) ∧
    (∀ o, o ∈ (dirtySeedMajorGCNarrow TG U filterCycOut σ).1.liveIds ↔
          o ∈ (majorGC TG U σ).1.liveIds) ∧
    verifyFullRescanGammaCount TG (dirtySeedMajorGCNarrow TG U filterCycOut σ).1 = 0 := by
  have h := theorem_4B_narrowDirtySeedMajorGC_refinement (dfsFvsSurvivorOp TG oracle) filterCycOut hwf
  exact ⟨h.1, h.2.1, h.2.2.1, theorem_4B_verify_full_rescan_zero (dfsFvsSurvivorOp TG oracle) filterCycOut hwf⟩

/-! ### 4B.3.1 Exact Per-Round White-Set Formula `Γ = V_cyc \ Reach_{G_cyc}(A_0)` & `HeapCoreEquiv` (Audit A4 / Theorem 5.7) -/

/-- Externally anchored cycle-capable frontier `A_0 := {v ∈ V_cyc(σ) | roots(v) ≥ 1 ∨ inDegIn (V \ V_cyc) v ≥ 1}`
    (Audit p. 7: cycle-capable vertices anchored directly by a root or an incoming edge from outside `V_cyc`). -/
def cycExternalAnchors (TG : TypeGraph) (σ : SafeState) (v : ObjId) : Prop :=
  σ.isCycObj TG v = true ∧
  (σ.roots v ≥ 1 ∨ ∃ e ∈ (σ.G_heap TG).edges, σ.isCycObj TG e.src = false ∧ e.dst = v)

/-- Protected cycle-capable region `Reach_{G_cyc(σ)}(A_0)`. -/
def cycProtected (TG : TypeGraph) (σ : SafeState) (v : ObjId) : Prop :=
  ∃ a, cycExternalAnchors TG σ a ∧ Reach (σ.G_cyc TG) a v

/-- Seed-independent exact per-round white set `V_cyc(σ) \ Reach_{G_cyc(σ)}(A_0)` (Audit p. 7). -/
def exactSourceGamma (TG : TypeGraph) (σ : SafeState) (v : ObjId) : Prop :=
  σ.isCycObj TG v = true ∧ ¬ cycProtected TG σ v

private theorem reach_into_M_enters_D_local {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {Seeds : ObjId → Prop} [DecidablePred (markGrayM TG σ Seeds)]
    {a b : ObjId} (hr : Reach (σ.G_heap TG) a b) :
    (rescueD TG σ (markGrayM TG σ Seeds) a ∨ ¬ markGrayM TG σ Seeds a) →
    markGrayM TG σ Seeds b →
    rescueD TG σ (markGrayM TG σ Seeds) b := by
  induction hr with
  | refl =>
    intro hstart hM
    exact hstart.elim id (fun hnot => absurd hM hnot)
  | @step x y z hadj _ ih =>
    intro hstart hMz
    apply ih _ hMz
    by_cases hMy : markGrayM TG σ Seeds y
    · apply Or.inl
      rcases hstart with hDx | hNotMx
      · exact lemma_2_5_D_out_closed hDx hadj (markGrayM_subset_cyc hMy)
      · have hin_pos : inDegIn (σ.G_heap TG) (fun u => ¬ markGrayM TG σ Seeds u) y ≥ 1 := by
          obtain ⟨e, he, hsrc, hdst⟩ := hadj
          exact (inDegIn_pos_iff (σ.G_heap TG) (fun u => ¬ markGrayM TG σ Seeds u) y).mpr
            ⟨e, he, hsrc ▸ hNotMx, hdst⟩
        have htpos : trialRc TG σ (markGrayM TG σ Seeds) y > 0 :=
          (lemma_2_5_trialRc_pos_iff hwf hMy).mpr (Or.inr hin_pos)
        exact rescueD0_subset_rescueD ⟨hMy, htpos⟩
    · exact Or.inr hMy

/-- For ANY seed set `Seeds` (even without source-SCC coverage), `Γ ⊆ V_cyc(σ) \ Reach_{G_cyc(σ)}(A_0)`. -/
theorem whiteGamma_subset_exactSourceGamma {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {Seeds : ObjId → Prop} [DecidablePred (markGrayM TG σ Seeds)]
    {v : ObjId} (hg : whiteGamma TG σ (markGrayM TG σ Seeds) v) :
    exactSourceGamma TG σ v := by
  refine ⟨markGrayM_subset_cyc hg.1, fun ⟨a, ⟨_, hanch⟩, hreach_cyc⟩ => ?_⟩
  have hstart : rescueD TG σ (markGrayM TG σ Seeds) a ∨ ¬ markGrayM TG σ Seeds a := by
    by_cases hMa : markGrayM TG σ Seeds a
    · apply Or.inl
      rcases hanch with hroot | ⟨e, he, hsrc_f, hdst⟩
      · exact rescueD0_subset_rescueD ⟨hMa, (lemma_2_5_trialRc_pos_iff hwf hMa).mpr (Or.inl hroot)⟩
      · have hnotM : ¬ markGrayM TG σ Seeds e.src := fun hM => by
          have ht := markGrayM_subset_cyc hM
          rw [hsrc_f] at ht; cases ht
        have hin : inDegIn (σ.G_heap TG) (fun u => ¬ markGrayM TG σ Seeds u) a ≥ 1 :=
          (inDegIn_pos_iff (σ.G_heap TG) (fun u => ¬ markGrayM TG σ Seeds u) a).mpr ⟨e, he, hnotM, hdst⟩
        exact rescueD0_subset_rescueD ⟨hMa, (lemma_2_5_trialRc_pos_iff hwf hMa).mpr (Or.inr hin)⟩
    · exact Or.inr hMa
  have hreach_heap : Reach (σ.G_heap TG) a v :=
    hreach_cyc.mono fun e he => (mem_G_cyc_edges_iff.mp he).1
  exact hg.2 (reach_into_M_enters_D_local hwf hreach_heap hstart hg.1)

/-- Closure properties of `exactSourceGamma TG σ`: zero roots, closed under all incoming edges
    in `G_heap(σ)`, and contained in `Unreachable TG σ`. -/
private theorem exactSourceGamma_closed_in {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {x : ObjId} (hx : exactSourceGamma TG σ x) :
    σ.roots x = 0 ∧
    (∀ e ∈ (σ.G_heap TG).edges, e.dst = x → exactSourceGamma TG σ e.src) ∧
    SafeState.Unreachable TG σ x := by
  have hroot0 : ∀ y, exactSourceGamma TG σ y → σ.roots y = 0 := fun y hy =>
    Classical.byContradiction fun hne =>
      hy.2 ⟨y, ⟨hy.1, Or.inl (Nat.pos_of_ne_zero hne)⟩, Reach.refl y⟩
  have hin : ∀ y, exactSourceGamma TG σ y →
      ∀ e ∈ (σ.G_heap TG).edges, e.dst = y → exactSourceGamma TG σ e.src := by
    intro y hy e he hdst
    have hsrc_cyc : σ.isCycObj TG e.src = true := by
      cases hc : σ.isCycObj TG e.src with
      | true => rfl
      | false =>
        exfalso
        exact hy.2 ⟨y, ⟨hy.1, Or.inr ⟨e, he, hc, hdst⟩⟩, Reach.refl y⟩
    refine ⟨hsrc_cyc, fun ⟨a, ha, hr⟩ => ?_⟩
    have he_cyc : e ∈ (σ.G_cyc TG).edges :=
      mem_G_cyc_edges_iff.mpr ⟨he, hsrc_cyc, hdst ▸ hy.1⟩
    exact hy.2 ⟨a, ha, hr.trans (Reach.single ⟨e, he_cyc, rfl, hdst⟩)⟩
  have hback : ∀ a b, Reach (σ.G_heap TG) a b → exactSourceGamma TG σ b → exactSourceGamma TG σ a := by
    intro a b hr
    induction hr with
    | refl => exact id
    | step hadj _ ih =>
      intro hb
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      exact hsrc ▸ hin _ (ih hb) e he hdst
  refine ⟨hroot0 x hx, hin x hx, hwf.isCycObj_isArc hx.1, fun ⟨_, r0, hr0, hwalk⟩ => ?_⟩
  have h0 := hroot0 r0 (hback r0 x hwalk hx)
  unfold SafeState.rootSupp at hr0
  omega

/-- **Theorem 5.7 Exact Per-Round White-Set Formula (`theorem_5_7_exact_whiteGamma_formula`)**
    (Audit A4 / p. 7): Whenever `Seeds` hits every source SCC of `G_heap(σ)[U(σ)]`, the round's
    white set `Γ = M \ D` equals **EXACTLY** the seed-independent set
    `V_cyc(σ) \ Reach_{G_cyc(σ)}(A_0)` (`exactSourceGamma TG σ`), where `A_0` consists of all
    cycle-capable vertices with a root or an incoming edge from outside `V_cyc(σ)`. -/
theorem theorem_5_7_exact_whiteGamma_formula {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {Seeds : ObjId → Prop} [DecidablePred (markGrayM TG σ Seeds)]
    (hcover : letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
      ∀ s, InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s →
        ∃ u, SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s u ∧ Seeds u) :
    ∀ v, whiteGamma TG σ (markGrayM TG σ Seeds) v ↔ exactSourceGamma TG σ v := by
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  let M := markGrayM TG σ Seeds
  have hsub_M : ∀ y, exactSourceGamma TG σ y → M y := by
    intro y hy
    have hyU : SafeState.Unreachable TG σ y := (exactSourceGamma_closed_in hwf hy).2.2
    have hy_mem : y ∈ (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)).verts :=
      mem_inducedSubgraph_verts.mpr ⟨SafeState.isArc_mem_liveIds hyU.1, hyU⟩
    obtain ⟨s, hs, hreach_sv, _⟩ := exists_sourceSCC_reaching hy_mem
    have hlift : ∀ a b, Reach (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) a b →
        exactSourceGamma TG σ b → exactSourceGamma TG σ a ∧ Reach (σ.G_cyc TG) a b := by
      intro a b hr
      induction hr with
      | refl => intro hb; exact ⟨hb, Reach.refl _⟩
      | @step p q w hadj _ ih =>
        intro hw
        have ⟨hqX, hqw⟩ := ih hw
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        have he0 := (mem_inducedSubgraph_edges.mp he).1
        have hpX : exactSourceGamma TG σ p := hsrc ▸ (exactSourceGamma_closed_in hwf hqX).2.1 e he0 hdst
        have he_cyc : e ∈ (σ.G_cyc TG).edges :=
          mem_G_cyc_edges_iff.mpr ⟨he0, hsrc ▸ hpX.1, hdst ▸ hqX.1⟩
        exact ⟨hpX, Reach.step ⟨e, he_cyc, hsrc, hdst⟩ hqw⟩
    have ⟨_, hreach_cyc⟩ := hlift s y hreach_sv hy
    obtain ⟨u, hKu, hu_seed⟩ := hcover s hs
    have hMs : M s :=
      (lemma_3_2_seeded_sourceSCC_progress hwf hs ⟨u, hKu, hu_seed⟩ s ⟨Reach.refl s, Reach.refl s⟩).1
    have hM_walk : ∀ a b, Reach (σ.G_cyc TG) a b → M a → M b := by
      intro a b hr
      induction hr with
      | refl => exact id
      | step hadj _ ih =>
        intro hMa
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        have ⟨he0, _, hdst_cyc⟩ := mem_G_cyc_edges_iff.mp he
        exact ih (lemma_2_5_M_out_closed hMa ⟨e, he0, hsrc, hdst⟩ (hdst ▸ hdst_cyc))
    exact hM_walk s y hreach_cyc hMs
  intro v
  constructor
  · exact whiteGamma_subset_exactSourceGamma hwf
  · intro hvX
    refine ⟨hsub_M v hvX, fun ⟨d, hd0, hreach_dv⟩ => ?_⟩
    have hback_X : ∀ a b, Reach (inducedSubgraph (σ.G_cyc TG) M) a b →
        exactSourceGamma TG σ b → exactSourceGamma TG σ a := by
      intro a b hr
      induction hr with
      | refl => exact id
      | step hadj _ ih =>
        intro hb
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        have he0 := (mem_G_cyc_edges_iff.mp (mem_inducedSubgraph_edges.mp he).1).1
        exact hsrc ▸ (exactSourceGamma_closed_in hwf (ih hb)).2.1 e he0 hdst
    have hdX : exactSourceGamma TG σ d := hback_X d v hreach_dv hvX
    have ⟨hd_root0, hd_in, _⟩ := exactSourceGamma_closed_in hwf hdX
    have hnotM_in0 : inDegIn (σ.G_heap TG) (fun u => ¬ M u) d = 0 :=
      cardIn_eq_zero_iff.mpr fun e he ⟨hnotM, hdst⟩ =>
        hnotM (hsub_M e.src (hd_in e he hdst))
    have htr0 : trialRc TG σ M d = 0 := by
      rw [lemma_2_5_trialRc_exact hwf hd0.1, hd_root0, hnotM_in0]
    exact absurd htr0 (Nat.ne_of_gt hd0.2)

/-- Specialization of `theorem_5_7_exact_whiteGamma_formula` to Round 0 (`fullDrain = true`). -/
theorem theorem_5_7_round0_exact_whiteGamma {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    (P_extra : ObjId → Prop)
    [DecidablePred (markGrayM TG σ (roundSeeds TG σ true P_extra))] :
    ∀ v, whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ true P_extra)) v ↔
      exactSourceGamma TG σ v := by
  apply theorem_5_7_exact_whiteGamma_formula hwf
  intro s hs
  obtain ⟨_, _, _, w, hKw, hwW⟩ := lemma_3_1_sourceSCC_props hwf hs
  exact ⟨w, hKw, Or.inl hwW⟩

/-- Specialization of `theorem_5_7_exact_whiteGamma_formula` to any Dirty-Seed round `r ≥ 1`
    satisfying `DirtySeedInvariant TG σ P` (covering wide `P_r`, `P_r^{casc}`, and `P_r^{casc+}`). -/
theorem theorem_5_7_dirtySeed_round_exact_whiteGamma {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {P : List ObjId} (hIH : DirtySeedInvariant TG σ P)
    [DecidablePred (markGrayM TG σ (roundSeeds TG σ false (fun v => v ∈ P)))] :
    ∀ v, whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ false (fun v => v ∈ P))) v ↔
      exactSourceGamma TG σ v := by
  apply theorem_5_7_exact_whiteGamma_formula hwf
  intro s hs
  obtain ⟨u, huP, hKu⟩ := hIH s hs
  obtain ⟨_, _, h3_cyc, _⟩ := lemma_3_1_sourceSCC_props hwf hs
  exact ⟨u, hKu, Or.inr ⟨huP, h3_cyc u hKu⟩⟩

/-- Surviving-heap equivalence modulo witness metadata (`sNew`, `sOld`, `inWitness`, `allocCtr`),
    matching Audit p. 7 (identical heap domain, graph, roots, reference counts, slots, and weak CBs,
    while allowing `W` metadata and trailing empty-scan counts to differ). -/
structure HeapCoreEquiv (σ₁ σ₂ : SafeState) : Prop where
  liveIds_eq : σ₁.liveIds = σ₂.liveIds
  roots_eq : σ₁.roots = σ₂.roots
  weakIds_eq : σ₁.weakIds = σ₂.weakIds
  weakCB_eq : σ₁.weakCB = σ₂.weakCB
  heap_core_eq : ∀ o,
    (σ₁.heap o).map (fun r => (r.ty, r.rc, r.immortal, r.slots, r.hasWeak)) =
    (σ₂.heap o).map (fun r => (r.ty, r.rc, r.immortal, r.slots, r.hasWeak))

theorem HeapCoreEquiv.refl (σ : SafeState) : HeapCoreEquiv σ σ :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem HeapCoreEquiv.symm {σ₁ σ₂ : SafeState} (h : HeapCoreEquiv σ₁ σ₂) : HeapCoreEquiv σ₂ σ₁ :=
  ⟨h.liveIds_eq.symm, h.roots_eq.symm, h.weakIds_eq.symm, h.weakCB_eq.symm, fun o => (h.heap_core_eq o).symm⟩

theorem HeapCoreEquiv.trans {σ₁ σ₂ σ₃ : SafeState}
    (h1 : HeapCoreEquiv σ₁ σ₂) (h2 : HeapCoreEquiv σ₂ σ₃) : HeapCoreEquiv σ₁ σ₃ :=
  ⟨h1.liveIds_eq.trans h2.liveIds_eq, h1.roots_eq.trans h2.roots_eq,
   h1.weakIds_eq.trans h2.weakIds_eq, h1.weakCB_eq.trans h2.weakCB_eq,
   fun o => (h1.heap_core_eq o).trans (h2.heap_core_eq o)⟩

private theorem HeapCoreEquiv.heap_some_iff {σ₁ σ₂ : SafeState} (h : HeapCoreEquiv σ₁ σ₂)
    {o : ObjId} {r₁ : ObjRecord} (hr₁ : σ₁.heap o = some r₁) :
    ∃ r₂, σ₂.heap o = some r₂ ∧
      r₁.ty = r₂.ty ∧ r₁.rc = r₂.rc ∧ r₁.immortal = r₂.immortal ∧
      r₁.slots = r₂.slots ∧ r₁.hasWeak = r₂.hasWeak := by
  have heq := h.heap_core_eq o
  rw [hr₁] at heq
  cases hr₂ : σ₂.heap o with
  | none => simp [hr₂] at heq
  | some r₂ =>
    simp only [hr₂, Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
    exact ⟨r₂, rfl, heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2⟩

private theorem HeapCoreEquiv.isArc_eq {σ₁ σ₂ : SafeState} (h : HeapCoreEquiv σ₁ σ₂) (o : ObjId) :
    σ₁.isArc o = σ₂.isArc o := by
  unfold SafeState.isArc
  cases hr₁ : σ₁.heap o with
  | none =>
    have heq := h.heap_core_eq o
    rw [hr₁] at heq
    cases hr₂ : σ₂.heap o with
    | none => rfl
    | some _ => simp [hr₂] at heq
  | some r₁ =>
    obtain ⟨r₂, hr₂, _, _, himm, _, _⟩ := h.heap_some_iff hr₁
    simp [hr₂, himm]

private theorem HeapCoreEquiv.isCycObj_eq {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapCoreEquiv σ₁ σ₂) (o : ObjId) :
    σ₁.isCycObj TG o = σ₂.isCycObj TG o := by
  unfold SafeState.isCycObj
  cases hr₁ : σ₁.heap o with
  | none =>
    have heq := h.heap_core_eq o
    rw [hr₁] at heq
    cases hr₂ : σ₂.heap o with
    | none => rfl
    | some _ => simp [hr₂] at heq
  | some r₁ =>
    obtain ⟨r₂, hr₂, hty, _, _, _, _⟩ := h.heap_some_iff hr₁
    simp [hr₂, hty]

private theorem HeapCoreEquiv.objStrongEdges_eq {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapCoreEquiv σ₁ σ₂) (u : ObjId) :
    σ₁.objStrongEdges TG u = σ₂.objStrongEdges TG u := by
  unfold SafeState.objStrongEdges
  cases hr₁ : σ₁.heap u with
  | none =>
    have heq := h.heap_core_eq u
    rw [hr₁] at heq
    cases hr₂ : σ₂.heap u with
    | none => rfl
    | some _ => simp [hr₂] at heq
  | some r₁ =>
    obtain ⟨r₂, hr₂, hty, _, _, hsl, _⟩ := h.heap_some_iff hr₁
    simp [hr₂, hty, hsl, h.liveIds_eq]

private theorem HeapCoreEquiv.G_heap_edges_eq {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapCoreEquiv σ₁ σ₂) :
    (σ₁.G_heap TG).edges = (σ₂.G_heap TG).edges := by
  change σ₁.heapEdges TG = σ₂.heapEdges TG
  unfold SafeState.heapEdges
  rw [h.liveIds_eq]
  congr 1
  funext u
  exact h.objStrongEdges_eq u

private theorem HeapCoreEquiv.arcChildren_eq {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapCoreEquiv σ₁ σ₂) (z : ObjId) :
    σ₁.arcChildren TG z = σ₂.arcChildren TG z := by
  unfold SafeState.arcChildren
  rw [h.objStrongEdges_eq z]
  congr 1
  apply List.filter_congr
  intro e _
  exact h.isArc_eq e.dst

private theorem HeapCoreEquiv.exactSourceGamma_iff {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapCoreEquiv σ₁ σ₂) (v : ObjId) :
    exactSourceGamma TG σ₁ v ↔ exactSourceGamma TG σ₂ v := by
  have hGcyc_edges : ∀ e, e ∈ (σ₁.G_cyc TG).edges ↔ e ∈ (σ₂.G_cyc TG).edges := by
    intro e
    simp only [mem_G_cyc_edges_iff, h.G_heap_edges_eq, h.isCycObj_eq]
  have hA0 : ∀ a, cycExternalAnchors TG σ₁ a ↔ cycExternalAnchors TG σ₂ a := by
    intro a
    unfold cycExternalAnchors
    rw [h.isCycObj_eq, h.roots_eq, h.G_heap_edges_eq]
    constructor
    · rintro ⟨hc, hr | ⟨e, he, hf, hd⟩⟩
      · exact ⟨hc, Or.inl hr⟩
      · exact ⟨hc, Or.inr ⟨e, he, (h.isCycObj_eq e.src).symm.trans hf, hd⟩⟩
    · rintro ⟨hc, hr | ⟨e, he, hf, hd⟩⟩
      · exact ⟨hc, Or.inl hr⟩
      · exact ⟨hc, Or.inr ⟨e, he, (h.isCycObj_eq e.src).trans hf, hd⟩⟩
  unfold exactSourceGamma cycProtected
  rw [h.isCycObj_eq]
  constructor
  · rintro ⟨hc, hnp⟩
    refine ⟨hc, fun ⟨a, ha, hr⟩ => hnp ⟨a, (hA0 a).mpr ha, hr.mono fun e he => (hGcyc_edges e).mpr he⟩⟩
  · rintro ⟨hc, hnp⟩
    refine ⟨hc, fun ⟨a, ha, hr⟩ => hnp ⟨a, (hA0 a).mp ha, hr.mono fun e he => (hGcyc_edges e).mp he⟩⟩

private theorem HeapCoreEquiv.cascadeStep_preserves (TG : TypeGraph) {σ₁ σ₂ : SafeState}
    (z : ObjId) (rest : List ObjId) (h : HeapCoreEquiv σ₁ σ₂) :
    HeapCoreEquiv (cascadeStep TG σ₁ z rest).1 (cascadeStep TG σ₂ z rest).1 ∧
    (cascadeStep TG σ₁ z rest).2.1 = (cascadeStep TG σ₂ z rest).2.1 := by
  unfold cascadeStep
  have hsplit : σ₁.heap z = none ∨ ∃ r₁, σ₁.heap z = some r₁ := by
    cases σ₁.heap z with
    | none => exact Or.inl rfl
    | some r₁ => exact Or.inr ⟨r₁, rfl⟩
  rcases hsplit with hnone | ⟨r₁, hz₁⟩
  · have hz₂ : σ₂.heap z = none := by
      have heq := h.heap_core_eq z
      rw [hnone] at heq
      cases h2 : σ₂.heap z with
      | none => rfl
      | some _ => simp [h2] at heq
    simp only [hnone, hz₂]
    exact ⟨h, trivial⟩
  · obtain ⟨r₂, hz₂, hty, hrc, himm, hsl, hhw⟩ := h.heap_some_iff hz₁
    simp only [hz₁, hz₂, hrc]
    by_cases hgt : r₂.rc > 1
    · simp only [hgt, ite_true]
      refine ⟨⟨h.liveIds_eq, h.roots_eq, h.weakIds_eq, h.weakCB_eq, fun o => ?_⟩, trivial⟩
      unfold SafeState.setRc SafeState.updateObj
      by_cases hoz : o = z
      · subst hoz
        simp [hz₁, hz₂, hty, himm, hsl, hhw]
      · simp only [hoz, ite_false]; exact h.heap_core_eq o
    · simp only [hgt, ite_false]
      refine ⟨⟨by simp [SafeState.deleteObj, h.liveIds_eq], h.roots_eq, h.weakIds_eq, ?_, fun o => ?_⟩,
        by rw [h.arcChildren_eq z]⟩
      · funext cb; simp [SafeState.deleteObj, h.weakCB_eq]
      · unfold SafeState.deleteObj
        by_cases hoz : o = z
        · subst hoz; simp
        · simp only [hoz, ite_false]; exact h.heap_core_eq o

private theorem HeapCoreEquiv.cascadeReleaseFuel_preserves (TG : TypeGraph) :
    ∀ fuel {σ₁ σ₂ : SafeState} (Q : List ObjId) p1 p2 pp1 pp2 fr1 fr2,
      HeapCoreEquiv σ₁ σ₂ →
      HeapCoreEquiv
        (cascadeReleaseFuel TG fuel σ₁ Q p1 pp1 fr1).1
        (cascadeReleaseFuel TG fuel σ₂ Q p2 pp2 fr2).1 := by
  intro fuel
  induction fuel with
  | zero => intros _ _ _ _ _ _ _ _ _ h; exact h
  | succ fuel ih =>
    intro σ₁ σ₂ Q p1 p2 pp1 pp2 fr1 fr2 h
    cases Q with
    | nil => exact h
    | cons z rest =>
      dsimp only [cascadeReleaseFuel]
      have ⟨hstep, hQ⟩ := HeapCoreEquiv.cascadeStep_preserves TG z rest h
      rw [hQ]
      exact ih _ _ _ _ _ _ _ hstep

private theorem HeapCoreEquiv.cascadeRelease_preserves (TG : TypeGraph) {σ₁ σ₂ : SafeState}
    (Q : List ObjId) (h : HeapCoreEquiv σ₁ σ₂) :
    HeapCoreEquiv (cascadeRelease TG σ₁ Q).1 (cascadeRelease TG σ₂ Q).1 := by
  unfold cascadeRelease
  rw [h.G_heap_edges_eq]
  exact HeapCoreEquiv.cascadeReleaseFuel_preserves TG _ Q [] [] 0 0 0 0 h

/-- **Theorem 5.7 Per-Round Equivalence (`theorem_5_7_per_round_same_white_and_survivors`)**
    (Audit A4 / p. 7): Starting from any two well-formed states with identical surviving heap
    (`HeapCoreEquiv σ₁ σ₂`, possibly differing in `W` metadata), ANY two admissible operators
    `U₁, U₂` and ANY two seed configurations covering all source SCCs of `U` (e.g., full-`W`,
    wide `P_r`, narrow `P_r^{casc}`, and narrow `P_r^{casc+}`) compute:
    1. the **EXACT same white set** `Γ = V_cyc \ Reach_{G_cyc}(A_0)`,
    2. the **EXACT same reclaimed white count** `k₁ = k₂`, and
    3. **identical post-round surviving heap** (`HeapCoreEquiv σ₁' σ₂'`), while allowing witness
       metadata (`sOld`, `inWitness`) and trailing empty-scan counts to differ! -/
theorem theorem_5_7_per_round_same_white_and_survivors {TG : TypeGraph}
    (U₁ U₂ : SurvivorOperator TG) {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂) (heq : HeapCoreEquiv σ₁ σ₂)
    (full₁ full₂ : Bool) (P₁ P₂ : ObjId → Prop)
    (hcov₁ : letI : DecidablePred (SafeState.Unreachable TG σ₁) := decPred _
      ∀ s, InSourceSCC (σ₁.G_heap TG) (SafeState.Unreachable TG σ₁) s →
        ∃ u, SameSCC (inducedSubgraph (σ₁.G_heap TG) (SafeState.Unreachable TG σ₁)) s u ∧
          roundSeeds TG σ₁ full₁ P₁ u)
    (hcov₂ : letI : DecidablePred (SafeState.Unreachable TG σ₂) := decPred _
      ∀ s, InSourceSCC (σ₂.G_heap TG) (SafeState.Unreachable TG σ₂) s →
        ∃ u, SameSCC (inducedSubgraph (σ₂.G_heap TG) (SafeState.Unreachable TG σ₂)) s u ∧
          roundSeeds TG σ₂ full₂ P₂ u) :
    let res₁ := collectRound TG U₁ σ₁ full₁ P₁
    let res₂ := collectRound TG U₂ σ₂ full₂ P₂
    letI : DecidablePred (markGrayM TG σ₁ (roundSeeds TG σ₁ full₁ P₁)) := decPred _
    letI : DecidablePred (markGrayM TG σ₂ (roundSeeds TG σ₂ full₂ P₂)) := decPred _
    (∀ v, whiteGamma TG σ₁ (markGrayM TG σ₁ (roundSeeds TG σ₁ full₁ P₁)) v ↔
      exactSourceGamma TG σ₁ v) ∧
    (∀ v, whiteGamma TG σ₁ (markGrayM TG σ₁ (roundSeeds TG σ₁ full₁ P₁)) v ↔
      whiteGamma TG σ₂ (markGrayM TG σ₂ (roundSeeds TG σ₂ full₂ P₂)) v) ∧
    res₁.2.1 = res₂.2.1 ∧
    HeapCoreEquiv res₁.1 res₂.1 := by
  let Seeds₁ := roundSeeds TG σ₁ full₁ P₁
  let Seeds₂ := roundSeeds TG σ₂ full₂ P₂
  let M₁ := markGrayM TG σ₁ Seeds₁
  let M₂ := markGrayM TG σ₂ Seeds₂
  letI dM₁ : DecidablePred M₁ := decPred M₁
  letI dM₂ : DecidablePred M₂ := decPred M₂
  let G₁ := whiteGamma TG σ₁ M₁
  let G₂ := whiteGamma TG σ₂ M₂
  letI dG₁ : DecidablePred G₁ := decPred G₁
  letI dG₂ : DecidablePred G₂ := decPred G₂
  have hG₁_ex : ∀ v, G₁ v ↔ exactSourceGamma TG σ₁ v :=
    theorem_5_7_exact_whiteGamma_formula hwf₁ hcov₁
  have hG₂_ex : ∀ v, G₂ v ↔ exactSourceGamma TG σ₂ v :=
    theorem_5_7_exact_whiteGamma_formula hwf₂ hcov₂
  have hG_iff : ∀ v, G₁ v ↔ G₂ v := fun v =>
    (hG₁_ex v).trans ((heq.exactSourceGamma_iff v).trans (hG₂_ex v).symm)
  have hcard_eq : card (σ₁.G_heap TG) G₁ = card (σ₂.G_heap TG) G₂ := by
    unfold card SafeState.G_heap
    dsimp only
    rw [heq.liveIds_eq]
    exact cardIn_congr fun v _ => hG_iff v
  have hphase2b_core : ∀ (σ : SafeState) (f : Bool) (S : ObjId → Prop) [DecidablePred S],
      HeapCoreEquiv σ (phase2bState σ f S) := fun σ f S _ =>
    ⟨rfl, rfl, rfl, rfl, fun o => by
      simp only [phase2bState]
      cases σ.heap o <;> simp⟩
  have hphase3_core : ∀ (S₁ S₂ : ObjId → Prop) [DecidablePred S₁] [DecidablePred S₂],
      HeapCoreEquiv (phase3WhiteState σ₁ full₁ S₁ G₁) (phase3WhiteState σ₂ full₂ S₂ G₂) := by
    intro S₁ S₂ _ _
    have hflt : σ₁.liveIds.filter (fun o => decide (¬ G₁ o)) =
        σ₂.liveIds.filter (fun o => decide (¬ G₂ o)) := by
      rw [heq.liveIds_eq]
      apply List.filter_congr
      intro o _
      simp only [decide_eq_decide]
      exact not_congr (hG_iff o)
    refine ⟨hflt, heq.roots_eq, heq.weakIds_eq, ?_, fun o => ?_⟩
    · funext cb
      simp only [phase3WhiteState, heq.weakCB_eq]
      cases σ₂.weakCB cb with
      | none => rfl
      | some wr =>
        simp only [Option.map_some, Option.some.injEq]
        cases wr.target with
        | none => rfl
        | some x =>
          by_cases hx : G₁ x
          · have hx2 : G₂ x := (hG_iff x).mp hx
            simp [hx, hx2]
          · have hx2 : ¬ G₂ x := fun h => hx ((hG_iff x).mpr h)
            simp [hx, hx2]
    · simp only [phase3WhiteState]
      by_cases ho : G₁ o
      · have ho2 : G₂ o := (hG_iff o).mp ho
        simp [ho, ho2]
      · have ho2 : ¬ G₂ o := fun h => ho ((hG_iff o).mpr h)
        simp only [ho, ho2, ite_false]
        cases hr₁ : σ₁.heap o with
        | none =>
          have h0 := heq.heap_core_eq o
          rw [hr₁] at h0
          cases hr₂ : σ₂.heap o with
          | none => simp
          | some _ => simp [hr₂] at h0
        | some r₁ =>
          obtain ⟨r₂, hr₂, hty, hrc, himm, hsl, hhw⟩ := heq.heap_some_iff hr₁
          simp [hr₂, hty, hrc, himm, hsl, hhw]
  have hQ_eq : phase3QExt TG σ₁ G₁ = phase3QExt TG σ₂ G₂ := by
    unfold phase3QExt
    rw [heq.G_heap_edges_eq]
    congr 1
    apply List.filter_congr
    intro e _
    simp only [decide_eq_decide, heq.isArc_eq]
    exact and_congr (hG_iff e.src) (and_congr (not_congr (hG_iff e.dst)) Iff.rfl)
  refine ⟨hG₁_ex, hG_iff, ?_⟩
  -- Unfold both `collectRound` calls and check all empty/zero/nonzero branches cleanly!
  have h_round_case : ∀ (U : SurvivorOperator TG) (σ : SafeState) (hwf : WF TG σ)
      (f : Bool) (P : ObjId → Prop)
      [DecidablePred (markGrayM TG σ (roundSeeds TG σ f P))]
      [DecidablePred (whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ f P)))],
      let res := collectRound TG U σ f P
      let G := whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ f P))
      res.2.1 = card (σ.G_heap TG) G ∧
      (card (σ.G_heap TG) G = 0 → HeapCoreEquiv σ res.1) ∧
      (card (σ.G_heap TG) G ≠ 0 →
        ∃ (S3 : ObjId → Prop) (_ : DecidablePred S3),
          res.1 = (cascadeRelease TG (phase3WhiteState σ f S3 G) (phase3QExt TG σ G)).1) := by
    intro U σ hwf f P dM dG
    have hdM_eq : dM = decPred _ := Subsingleton.elim _ _
    have hdG_eq : dG = decPred _ := Subsingleton.elim _ _
    subst hdM_eq; subst hdG_eq
    letI : DecidablePred (markGrayM TG σ (roundSeeds TG σ f P)) := decPred _
    letI : DecidablePred (whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ f P))) := decPred _
    unfold collectRound
    dsimp only
    split
    · next hempty =>
      have hG0 : card (σ.G_heap TG) (whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ f P))) = 0 :=
        cardIn_eq_zero_iff.mpr fun v _ hg => by
          obtain ⟨s, hs, hscyc, _⟩ := hg.1
          exact hempty s (SafeState.isCycObj_mem_liveIds hscyc) hs
      refine ⟨hG0.symm, fun _ => ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, fun hne => absurd hG0 hne⟩
    · next hne_seeds =>
      split
      · next hgc0 =>
        letI : DecidablePred (fun v =>
          (roundSOld1 σ f v ∧ ¬ rescueD TG σ (markGrayM TG σ (roundSeeds TG σ f P)) v) ∨
          U.select σ (roundW0 σ f) (rescueD TG σ (markGrayM TG σ (roundSeeds TG σ f P))) (roundSOld1 σ f) v) := decPred _
        refine ⟨hgc0.symm, fun _ => hphase2b_core σ f _, fun hne => absurd hgc0 hne⟩
      · next hgc_pos =>
        exact ⟨rfl, fun h0 => absurd h0 hgc_pos, fun _ => ⟨_, _, rfl⟩⟩
  obtain ⟨hk₁, hz₁, hnz₁⟩ := h_round_case U₁ σ₁ hwf₁ full₁ P₁
  obtain ⟨hk₂, hz₂, hnz₂⟩ := h_round_case U₂ σ₂ hwf₂ full₂ P₂
  refine ⟨hk₁.trans (hcard_eq.trans hk₂.symm), ?_⟩
  by_cases h0 : card (σ₁.G_heap TG) G₁ = 0
  · have h0₂ : card (σ₂.G_heap TG) G₂ = 0 := hcard_eq.symm.trans h0
    exact (hz₁ h0).symm.trans (heq.trans (hz₂ h0₂))
  · have h0₂ : card (σ₂.G_heap TG) G₂ ≠ 0 := fun h => h0 (hcard_eq.trans h)
    obtain ⟨S₁, _, heq₁⟩ := hnz₁ h0
    obtain ⟨S₂, _, heq₂⟩ := hnz₂ h0₂
    rw [heq₁, heq₂, hQ_eq]
    exact HeapCoreEquiv.cascadeRelease_preserves TG _ (hphase3_core S₁ S₂)

end NarrowRefinement

/-! ## 4B.4 Strict Separation & Two Machine-Checked Sharpness Boundary Counterexamples -/

section SharpnessAndSeparation

/-- Exact acyclic-bridge 2-SCC type graph (`NodeA = 0`, `Box = 1`, `NodeB = 2`, `vTop = 3`):
    - `NodeA = 0`: cyclic (`0 -> 0`), also points to `Box` (`0 -> 1`), `strongSlots = [0, 1]`, `MayCycle = true`;
    - `Box = 1`: trivial non-leaf bridge (`1 -> 2`, NO path back to `0` or `1`!), `strongSlots = [0]`, `MayCycle = false`;
    - `NodeB = 2`: cyclic (`2 -> 2`), `strongSlots = [0, 1]`, `MayCycle = true`;
    - `vTop = 3`: universal (`3 -> {0,1,2,3}`). -/
def dir4bBridgeGraph : MultiGraph TypeId Unit where
  verts := [0, 1, 2, 3]
  edges := [⟨0, (), 0⟩, ⟨0, (), 1⟩, ⟨1, (), 2⟩, ⟨2, (), 2⟩,
            ⟨3, (), 0⟩, ⟨3, (), 1⟩, ⟨3, (), 2⟩, ⟨3, (), 3⟩]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

private theorem dir4bBridge_reach2 : ∀ w, Reach dir4bBridgeGraph 2 w → w = 2 := by
  have haux : ∀ a w, Reach dir4bBridgeGraph a w → a = 2 → w = 2 := by
    intro a w hr
    induction hr with
    | refl => exact id
    | step hadj _ ih =>
      intro ha; subst ha
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      simp only [dir4bBridgeGraph, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp at hsrc)
      exact ih hdst.symm
  intro w hr; exact haux 2 w hr rfl

private theorem dir4bBridge_reach1 : ∀ w, Reach dir4bBridgeGraph 1 w → w = 1 ∨ w = 2 := by
  have haux : ∀ a w, Reach dir4bBridgeGraph a w → a = 1 → w = 1 ∨ w = 2 := by
    intro a w hr
    induction hr with
    | refl => intro ha; exact Or.inl ha
    | step hadj hr' _ =>
      intro ha; subst ha
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      simp only [dir4bBridgeGraph, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp at hsrc)
      cases hdst; exact Or.inr (dir4bBridge_reach2 _ hr')
  intro w hr; exact haux 1 w hr rfl

private theorem dir4bBridge_reach0 : ∀ w, Reach dir4bBridgeGraph 0 w → w = 0 ∨ w = 1 ∨ w = 2 := by
  have haux : ∀ a w, Reach dir4bBridgeGraph a w → a = 0 → w = 0 ∨ w = 1 ∨ w = 2 := by
    intro a w hr
    induction hr with
    | refl => intro ha; exact Or.inl ha
    | step hadj hr' ih =>
      intro ha; subst ha
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      simp only [dir4bBridgeGraph, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp at hsrc)
      · exact ih hdst.symm
      · cases hdst
        rcases dir4bBridge_reach1 _ hr' with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
  intro w hr; exact haux 0 w hr rfl

def dir4bTG : TypeGraph where
  graph := dir4bBridgeGraph
  vTop := 3
  vTop_mem := by decide
  universal_fanout := by
    intro v hv
    simp only [dir4bBridgeGraph, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨⟨3, (), 0⟩, by decide, rfl, rfl⟩
    · exact ⟨⟨3, (), 1⟩, by decide, rfl, rfl⟩
    · exact ⟨⟨3, (), 2⟩, by decide, rfl, rfl⟩
    · exact ⟨⟨3, (), 3⟩, by decide, rfl, rfl⟩
  isPrimLeaf := fun t => decide (t ≥ 4)
  primDepth := fun _ => 0
  isLeaf := fun t => decide (t ≥ 4)
  strongSlots := fun t => if t = 0 ∨ t = 2 then [0, 1] else if t = 1 then [0] else []
  strongSlots_nodup := fun t => by
    by_cases h1 : t = 0 ∨ t = 2
    · simp [h1]
    · by_cases h2 : t = 1 <;> simp [h1, h2]
  prim_zero_no_slots := fun t hprim _ => by
    have h02 : ¬ (t = 0 ∨ t = 2) := by rintro (rfl | rfl) <;> simp at hprim
    have h1 : t ≠ 1 := by rintro rfl; simp at hprim
    simp [h02, h1]
  alpha := fun t => if t = 0 then 0 else if t = 1 then 1 else if t = 2 then 2 else 3
  alpha_mem := fun t _ => by
    by_cases h0 : t = 0
    · simp [dir4bBridgeGraph, h0]
    · by_cases h1 : t = 1
      · simp [dir4bBridgeGraph, h1]
      · by_cases h2 : t = 2 <;> simp [dir4bBridgeGraph, h0, h1, h2]
  alpha_vTop := by decide
  superClass := fun _ => none
  superClass_non_prim := fun _ _ h => by cases h
  subtype_edge := fun _ _ h => by cases h
  sccId := fun v => if v = 0 then 1 else if v = 1 then 2 else if v = 2 then 3 else 0
  isCyclicScc := fun id => decide (id ≠ 2)
  scc_universal := by decide
  isCyclic_universal := by decide
  scc_spec := by
    intro u hu v hv
    simp only [dir4bBridgeGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
    · simp; rintro ⟨_, h10⟩; rcases dir4bBridge_reach1 0 h10 with h | h <;> cases h
    · simp; rintro ⟨_, h20⟩; cases dir4bBridge_reach2 0 h20
    · simp; rintro ⟨h03, _⟩; rcases dir4bBridge_reach0 3 h03 with h | h | h <;> cases h
    · simp; rintro ⟨h10, _⟩; rcases dir4bBridge_reach1 0 h10 with h | h <;> cases h
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
    · simp; rintro ⟨_, h21⟩; cases dir4bBridge_reach2 1 h21
    · simp; rintro ⟨h13, _⟩; rcases dir4bBridge_reach1 3 h13 with h | h <;> cases h
    · simp; rintro ⟨h20, _⟩; cases dir4bBridge_reach2 0 h20
    · simp; rintro ⟨h21, _⟩; cases dir4bBridge_reach2 1 h21
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
    · simp; rintro ⟨h23, _⟩; cases dir4bBridge_reach2 3 h23
    · simp; rintro ⟨_, h03⟩; rcases dir4bBridge_reach0 3 h03 with h | h | h <;> cases h
    · simp; rintro ⟨_, h13⟩; rcases dir4bBridge_reach1 3 h13 with h | h <;> cases h
    · simp; rintro ⟨_, h23⟩; cases dir4bBridge_reach2 3 h23
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
  isCyclic_spec := by
    intro u hu
    simp only [dir4bBridgeGraph, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => ReachPlus.single ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, fun _ => by decide⟩
    · simp only [show (1 : TypeId) ≠ 0 by decide, ite_false, ite_true,
        show ¬((2 : SccId) ≠ 2) by decide, decide_false, Bool.false_eq_true, false_iff]
      intro hcyc
      cases hcyc with
      | single hadj =>
        obtain ⟨e, he, hs, hd⟩ := hadj
        simp only [dir4bBridgeGraph, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hs hd
      | step hadj hr =>
        obtain ⟨e, he, hs, hd⟩ := hadj
        simp only [dir4bBridgeGraph, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals try (simp at hs)
        cases hd; cases dir4bBridge_reach2 1 hr.toReach
    · exact ⟨fun _ => ReachPlus.single ⟨⟨2, (), 2⟩, by decide, rfl, rfl⟩, fun _ => by decide⟩
    · exact ⟨fun _ => ReachPlus.single ⟨⟨3, (), 3⟩, by decide, rfl, rfl⟩, fun _ => by decide⟩
  prim_implies_leaf := fun _ h => h
  leaf_no_cyclic_reach := fun t hl hnp => by rw [hl] at hnp; cases hnp
  leaf_reach_closed := fun t₁ _ hl hnp => by rw [hl] at hnp; cases hnp

/-! ### 4B.4.1 Strict Separation: `P_r^{casc}` Eliminates Spurious Live-Target Round 1 Rescan -/

/-- State where white cycle `0 -> 0` points directly to a live rooted cycle `1 -> 1` (`0 -> 1`,
    `roots 1 = 1`, both `NodeA = 0`):
    - Original `cascadeRelease` emits `dirty = [1]` (triggering a wasted Round-1 rescan of live `1`);
    - Narrow `cascadeReleaseNarrow` emits `dirtyNarrow = []` (zero freed cascade nodes `Δ_casc = ∅`,
      triggering immediate Tier-1 short-circuit in 1 round)! -/
def sepLiveTargetState : SafeState where
  liveIds := [0, 1]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 1, false, fun s => if s = 0 then some (Val.ptr 0) else if s = 1 then some (Val.ptr 1) else none, false, true⟩
    else if o = 1 then some ⟨0, 3, false, fun s => if s = 0 then some (Val.ptr 1) else if s = 1 then some Val.null else none, false, true⟩
    else none
  heap_dom := fun o => by
    by_cases h0 : o = 0
    · subst h0; simp
    · by_cases h1 : o = 1
      · subst h1; simp
      · simp [h0, h1]
  roots := fun o => if o = 1 then 1 else 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := [0]
  sNew_nodup := by decide
  sOld := [1]
  sOld_nodup := by decide
  allocCtr := 0

/-- **Strict Separation Theorem (`narrow_eliminates_live_target_rescan`)**:
    When white node `0` is freed with `Q_ext = [1]` targeting live node `1` (`rc : 3 → 2`, `Δ_casc = ∅`):
    - Original `cascadeRelease` pollutes `dirty` with `[1]` (forcing an unnecessary Round-1 live scan);
    - Cascade-only `cascadeReleaseNarrow` produces `dirtyNarrow = []` (immediate 1-round exit)! -/
theorem narrow_eliminates_live_target_rescan :
    let σw := phase3WhiteState sepLiveTargetState true (fun v => v = 1) (fun v => v = 0)
    let Q := phase3QExt dir4bTG sepLiveTargetState (fun v => v = 0)
    1 ∈ (cascadeRelease dir4bTG σw Q).2.1 ∧
    (cascadeReleaseNarrow dir4bTG σw Q false).2 = [] ∧
    (cascadeReleaseNarrow dir4bTG σw Q true).2 = [] := by
  decide

/-! ### 4B.4.2 Sharpness Counterexample 1: Cannot Restrict `P_r` to `P_r ∩ W(σ^(r))` -/

/-- State `ce4b_1`:
    - `0` (`NodeA`): self-loop `0 -(0)-> 0`, edge `0 -(1)-> 1`, `rc = 1`, `sNew = [0]`;
    - `1` (`Box`, `MayCycle = false`): bridge `1 -(0)-> 2`, `rc = 1`;
    - `2` (`NodeB`): `2 -(0)-> 3`, `rc = 2` (from `1` and `3`), **`inWitness = false` (NOT in `W`)**;
    - `3` (`NodeB`): `3 -(0)-> 2`, `rc = 1` (from `2`), `sOld = [3]`;
    - `roots = 0` everywhere. -/
def ce4b1_state : SafeState where
  liveIds := [0, 1, 2, 3]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 1, false, fun s => if s = 0 then some (Val.ptr 0) else if s = 1 then some (Val.ptr 1) else none, false, true⟩
    else if o = 1 then some ⟨1, 1, false, fun s => if s = 0 then some (Val.ptr 2) else none, false, false⟩
    else if o = 2 then some ⟨2, 2, false, fun s => if s = 0 then some (Val.ptr 3) else if s = 1 then some Val.null else none, false, false⟩
    else if o = 3 then some ⟨2, 1, false, fun s => if s = 0 then some (Val.ptr 2) else if s = 1 then some Val.null else none, false, true⟩
    else none
  heap_dom := fun o => by
    by_cases h0 : o = 0
    · subst h0; simp
    · by_cases h1 : o = 1
      · subst h1; simp
      · by_cases h2 : o = 2
        · subst h2; simp
        · by_cases h3 : o = 3
          · subst h3; simp
          · simp [h0, h1, h2, h3]
  roots := fun _ => 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := [0]
  sNew_nodup := by decide
  sOld := [3]
  sOld_nodup := by decide
  allocCtr := 0

private theorem ce4b1_edges :
    (ce4b1_state.G_heap dir4bTG).edges = [⟨0, 0, 0⟩, ⟨0, 1, 1⟩, ⟨1, 0, 2⟩, ⟨2, 0, 3⟩, ⟨3, 0, 2⟩] := by
  decide

theorem ce4b1_wf : WF dir4bTG ce4b1_state := by
  have hin0 : inDeg (ce4b1_state.G_heap dir4bTG) 0 = 1 := by unfold inDeg; rw [ce4b1_edges]; decide
  have hin1 : inDeg (ce4b1_state.G_heap dir4bTG) 1 = 1 := by unfold inDeg; rw [ce4b1_edges]; decide
  have hin2 : inDeg (ce4b1_state.G_heap dir4bTG) 2 = 2 := by unfold inDeg; rw [ce4b1_edges]; decide
  have hin3 : inDeg (ce4b1_state.G_heap dir4bTG) 3 = 1 := by unfold inDeg; rw [ce4b1_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce4b1_state, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp [dir4bTG]
        · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
      · by_cases h1 : o = 1
        · subst h1; simp only [ce4b1_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0 <;> simp [dir4bTG, hs0]
        · by_cases h2 : o = 2
          · subst h2; simp only [ce4b1_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
            by_cases hs0 : s = 0
            · subst hs0; simp [dir4bTG]
            · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
          · by_cases h3 : o = 3
            · subst h3; simp only [ce4b1_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
              by_cases hs0 : s = 0
              · subst hs0; simp [dir4bTG]
              · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
            · simp [ce4b1_state, h0, h1, h2, h3] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce4b1_state, ite_true, Option.some.injEq] at hr; subst hr; change 1 = inDeg _ 0 + 0; omega
      · by_cases h1 : o = 1
        · subst h1; simp only [ce4b1_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; change 1 = inDeg _ 1 + 0; omega
        · by_cases h2 : o = 2
          · subst h2; simp only [ce4b1_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; change 2 = inDeg _ 2 + 0; omega
          · by_cases h3 : o = 3
            · subst h3; simp only [ce4b1_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; change 1 = inDeg _ 3 + 0; omega
            · simp [ce4b1_state, h0, h1, h2, h3] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce4b1_state, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · by_cases h1 : o = 1
        · subst h1; simp only [ce4b1_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
        · by_cases h2 : o = 2
          · subst h2; simp only [ce4b1_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
          · by_cases h3 : o = 3
            · subst h3; simp only [ce4b1_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
            · simp [ce4b1_state, h0, h1, h2, h3] at hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce4b1_state, ite_true, Option.some.injEq] at hr; subst hr; decide
      · by_cases h1 : o = 1
        · subst h1; simp only [ce4b1_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; decide
        · by_cases h2 : o = 2
          · subst h2; simp only [ce4b1_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; decide
          · by_cases h3 : o = 3
            · subst h3; simp only [ce4b1_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; decide
            · simp [ce4b1_state, h0, h1, h2, h3] at hr
    i3_root_closure := fun _ ho => by simp [ce4b1_state] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce4b1_state, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
        · by_cases hs1 : s = 1
          · subst hs1; simp only [show (1 : SlotId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · simp [hs0, hs1] at hval
      · by_cases h1 : o = 1
        · subst h1; simp only [ce4b1_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · simp [hs0] at hval
        · by_cases h2 : o = 2
          · subst h2; simp only [ce4b1_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
            by_cases hs0 : s = 0
            · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
            · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
          · by_cases h3 : o = 3
            · subst h3; simp only [ce4b1_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
              by_cases hs0 : s = 0
              · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
              · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
            · simp [ce4b1_state, h0, h1, h2, h3] at hr
    i3_weak_closure := fun _ _ h => by simp [ce4b1_state] at h
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce4b1_state, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · by_cases h1 : o = 1
        · subst h1; simp only [ce4b1_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
        · by_cases h2 : o = 2
          · subst h2; simp only [ce4b1_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
          · by_cases h3 : o = 3
            · subst h3; simp only [ce4b1_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
            · simp [ce4b1_state, h0, h1, h2, h3] at hr
    i4_disjoint := by intro o ⟨h1, h2⟩; simp only [ce4b1_state, List.mem_cons, List.not_mem_nil, or_false] at h1 h2; subst h1; cases h2
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h <;> simp only [ce4b1_state, List.mem_cons, List.not_mem_nil, or_false] at h <;> subst h <;> decide
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce4b1_state, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, ce4b1_state]
      · by_cases h1 : o = 1
        · subst h1; simp only [ce4b1_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, ce4b1_state]
        · by_cases h2 : o = 2
          · subst h2; simp only [ce4b1_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, ce4b1_state]
          · by_cases h3 : o = 3
            · subst h3; simp only [ce4b1_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, ce4b1_state]
            · simp [ce4b1_state, h0, h1, h2, h3] at hr
    i5_dfvs := fun v hcyc => by
      have hE : (inducedSubgraph (ce4b1_state.G_heap dir4bTG) (fun x => ¬ ce4b1_state.witnesses x)).edges = [⟨1, 0, 2⟩] := by decide
      have hno2 : ∀ w, Reach (inducedSubgraph (ce4b1_state.G_heap dir4bTG) (fun x => ¬ ce4b1_state.witnesses x)) 2 w → w = 2 := by
        have haux : ∀ a w, Reach (inducedSubgraph (ce4b1_state.G_heap dir4bTG) (fun x => ¬ ce4b1_state.witnesses x)) a w → a = 2 → w = 2 := by
          intro a w hr
          induction hr with
          | refl => exact id
          | step hadj _ _ =>
            intro ha; subst ha
            obtain ⟨e, he, hs, _⟩ := hadj
            rw [hE] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; simp at hs
        intro w hr; exact haux 2 w hr rfl
      cases hcyc with
      | single hadj =>
        obtain ⟨e, he, hs, hd⟩ := hadj
        rw [hE] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; rw [← hs] at hd; cases hd
      | step hadj hr =>
        obtain ⟨e, he, hs, hd⟩ := hadj
        rw [hE] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
        simp only at hs hd; subst hs; subst hd
        cases hno2 1 hr.toReach
    i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
      rw [ce4b1_edges] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · simp only [ce4b1_state, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
      · simp only [ce4b1_state, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
      · simp only [ce4b1_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
      · simp only [ce4b1_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
      · simp only [ce4b1_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      rw [ce4b1_edges] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · simp only [ce4b1_state, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce4b1_state, ite_true, show (1 : ObjId) ≠ 0 by decide, ite_false, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 1, by decide, ⟨⟨0, (), 1⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce4b1_state, show (1 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 2, by decide, ⟨⟨1, (), 2⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce4b1_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 2, by decide, ⟨⟨2, (), 2⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce4b1_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 2, by decide, ⟨⟨2, (), 2⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }

/-- **Sharpness Counterexample 1 (`sharpness_ce1_witness_only_filter_incomplete`)**:
    In `ce4b1_state` (full `WF`), after Round 0 deletes `Γ^(0) = {0}` and cascades through `Box`
    `1` (`1 ∈ Δ_casc`), producing `σ_1` with live unreachable cycle `2 <-> 3` and `W(σ_1) = {3}`:
    - Our narrow `P_1^{casc} = P_1^{casc+} = [2]` covers the source SCC `{2, 3}`, so
      `dirtySeedMajorGCNarrow` reclaims everything (`U = ∅`);
    - Filtering `P_1` further to witnesses `P_1 ∩ W(σ_1)` yields `[]` (`sNew = []` too!), causing
      Tier-1 short-circuit to terminate with `2, 3 ∈ U(σ_1)` (permanent leak, `¬ DirtySeedInvariant`)! -/
theorem sharpness_ce1_witness_only_filter_incomplete :
    let σw := phase3WhiteState ce4b1_state true (fun v => v = 3) (fun v => v = 0)
    let Q := phase3QExt dir4bTG ce4b1_state (fun v => v = 0)
    let res := cascadeReleaseNarrow dir4bTG σw Q true
    let σ1 := res.1
    let P_casc := res.2
    let P_witOnly := P_casc.filter (fun u => decide (σ1.witnesses u))
    WF dir4bTG ce4b1_state ∧
    P_casc = [2] ∧
    P_witOnly = [] ∧
    σ1.sNew = [] ∧
    SafeState.Unreachable dir4bTG σ1 2 ∧
    SafeState.Unreachable dir4bTG σ1 3 ∧
    ¬ DirtySeedInvariant dir4bTG σ1 P_witOnly := by
  intro σw Q res σ1 P_casc P_witOnly
  have hP : P_casc = [2] := by decide
  have hPw : P_witOnly = [] := by decide
  have hsNew : σ1.sNew = [] := by decide
  have hroots : ∀ o, σ1.roots o = 0 := by
    intro o
    have hst := cascadeReleaseNarrow_state_eq dir4bTG σw Q true
    have hr := congrFun (by
      have haux : ∀ f s q p pp fr, (cascadeReleaseFuel dir4bTG f s q p pp fr).1.roots = s.roots := by
        intro f; induction f with
        | zero => intros; rfl
        | succ f ih =>
          intro s q p pp fr; cases q with
          | nil => rfl
          | cons z rest =>
            dsimp only [cascadeReleaseFuel]; rw [ih]; unfold cascadeStep
            cases s.heap z with
            | none => rfl
            | some rz => by_cases h : rz.rc > 1 <;> simp [h, SafeState.setRc, SafeState.updateObj, SafeState.deleteObj]
      exact haux (Q.length + (σw.G_heap dir4bTG).edges.length) σw Q [] 0 0) o
    simpa [σ1, res, hst, cascadeRelease, σw, phase3WhiteState, ce4b1_state] using hr
  have hU2 : SafeState.Unreachable dir4bTG σ1 2 := by
    refine ⟨by decide, fun ⟨_, r0, hr0, _⟩ => ?_⟩
    unfold SafeState.rootSupp at hr0; have := hroots r0; omega
  have hU3 : SafeState.Unreachable dir4bTG σ1 3 := by
    refine ⟨by decide, fun ⟨_, r0, hr0, _⟩ => ?_⟩
    unfold SafeState.rootSupp at hr0; have := hroots r0; omega
  have hnotIH : ¬ DirtySeedInvariant dir4bTG σ1 P_witOnly := by
    intro hIH
    obtain ⟨s, hs⟩ := lemma_3_1_exists_sourceSCC hU2
    obtain ⟨u, huP, _⟩ := hIH s hs
    rw [hPw] at huP; cases huP
  exact ⟨ce4b1_wf, hP, hPw, hsNew, hU2, hU3, hnotIH⟩

/-- **Prop 5.8 CE1 Complete Audit Verification (`ce4b1_audit_props`)** (Audit A4 / p. 7):
    Explicitly confirms all 5 structural requirements on `ce4b1_state`:
    (1) full `WF` (`I1`–`I6`), (2) `0 -> 0` self-loop in `G_heap`, (3) zero external roots,
    (4) non-`MayCycle` `Box` bridge `1`, and (5) initial witnesses `sNew = [0], sOld = [3]`. -/
theorem ce4b1_audit_props :
    WF dir4bTG ce4b1_state ∧
    ⟨0, 0, 0⟩ ∈ (ce4b1_state.G_heap dir4bTG).edges ∧
    (∀ o, ce4b1_state.roots o = 0) ∧
    ce4b1_state.isCycObj dir4bTG 1 = false ∧
    ce4b1_state.sNew = [0] ∧
    ce4b1_state.sOld = [3] :=
  ⟨ce4b1_wf, by rw [ce4b1_edges]; decide, fun _ => rfl, by decide, rfl, rfl⟩

/-! ### 4B.4.3 Sharpness Counterexample 2: Cannot Restrict Freed Cascade Parents to `Δ_casc \ V_cyc` -/

/-- Instrumented cascade tracker that records ONLY children of freed **non-`V_cyc`** cascade nodes
    (`p ∈ Δ_casc \ V_cyc`), skipping children of freed acyclic `V_cyc` cascade nodes (`p ∈ Δ_casc ∩ V_cyc`). -/
def cascadeReleaseNonCycParentOnlyFuel (TG : TypeGraph) :
    Nat → SafeState → List ObjId → List ObjId → (SafeState × List ObjId)
  | 0, σ, _, cascaded => (σ, cascaded)
  | _ + 1, σ, [], cascaded => (σ, cascaded)
  | fuel + 1, σ, z :: rest, cascaded =>
    let (σ', Q', freed) := cascadeStep TG σ z rest
    let cascaded' :=
      if freed && !σ.isCycObj TG z then SafeState.arcChildren TG σ z ++ cascaded else cascaded
    cascadeReleaseNonCycParentOnlyFuel TG fuel σ' Q' cascaded'

def cascadeReleaseNonCycParentOnly (TG : TypeGraph) (σ : SafeState) (Q : List ObjId) :
    SafeState × List ObjId :=
  let fuel := Q.length + (σ.G_heap TG).edges.length
  let (σ', cascaded) := cascadeReleaseNonCycParentOnlyFuel TG fuel σ Q []
  (σ', cascaded.filter (fun u => σ'.isCycObj TG u))

/-- State `ce4b_2`:
    - `0` (`NodeA`, `V_cyc`): `0 -(0)-> 0`, `0 -(1)-> 1`, `rc = 1`, `sNew = [0]`;
    - `1` (`Box`, `¬ V_cyc`): `1 -(0)-> 2`, `rc = 1`;
    - `2` (`NodeB`, **acyclic `V_cyc`!**): `2 -(0)-> 3`, `rc = 1`;
    - `3` (`NodeB`, `V_cyc`): `3 -(0)-> 4`, `rc = 2` (from `2` and `4`);
    - `4` (`NodeB`, `V_cyc`): `4 -(0)-> 3`, `rc = 1`, `sOld = [4]`;
    - `roots = 0` everywhere.
    In Round 0, `Γ^(0) = {0}` frees `1` (`¬ V_cyc`), which frees `2` (`V_cyc`!), which decrements
    surviving `3 ∈ {3, 4}`! Thus `3`'s ONLY freed parent is `2 ∈ Δ_casc ∩ V_cyc`! -/
def ce4b2_state : SafeState where
  liveIds := [0, 1, 2, 3, 4]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 1, false, fun s => if s = 0 then some (Val.ptr 0) else if s = 1 then some (Val.ptr 1) else none, false, true⟩
    else if o = 1 then some ⟨1, 1, false, fun s => if s = 0 then some (Val.ptr 2) else none, false, false⟩
    else if o = 2 then some ⟨2, 1, false, fun s => if s = 0 then some (Val.ptr 3) else if s = 1 then some Val.null else none, false, false⟩
    else if o = 3 then some ⟨2, 2, false, fun s => if s = 0 then some (Val.ptr 4) else if s = 1 then some Val.null else none, false, false⟩
    else if o = 4 then some ⟨2, 1, false, fun s => if s = 0 then some (Val.ptr 3) else if s = 1 then some Val.null else none, false, true⟩
    else none
  heap_dom := fun o => by
    by_cases h0 : o = 0
    · subst h0; simp
    · by_cases h1 : o = 1
      · subst h1; simp
      · by_cases h2 : o = 2
        · subst h2; simp
        · by_cases h3 : o = 3
          · subst h3; simp
          · by_cases h4 : o = 4
            · subst h4; simp
            · simp [h0, h1, h2, h3, h4]
  roots := fun _ => 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := [0]
  sNew_nodup := by decide
  sOld := [4]
  sOld_nodup := by decide
  allocCtr := 0

private theorem ce4b2_edges :
    (ce4b2_state.G_heap dir4bTG).edges =
      [⟨0, 0, 0⟩, ⟨0, 1, 1⟩, ⟨1, 0, 2⟩, ⟨2, 0, 3⟩, ⟨3, 0, 4⟩, ⟨4, 0, 3⟩] := by
  decide

theorem ce4b2_wf : WF dir4bTG ce4b2_state := by
  have hin0 : inDeg (ce4b2_state.G_heap dir4bTG) 0 = 1 := by unfold inDeg; rw [ce4b2_edges]; decide
  have hin1 : inDeg (ce4b2_state.G_heap dir4bTG) 1 = 1 := by unfold inDeg; rw [ce4b2_edges]; decide
  have hin2 : inDeg (ce4b2_state.G_heap dir4bTG) 2 = 1 := by unfold inDeg; rw [ce4b2_edges]; decide
  have hin3 : inDeg (ce4b2_state.G_heap dir4bTG) 3 = 2 := by unfold inDeg; rw [ce4b2_edges]; decide
  have hin4 : inDeg (ce4b2_state.G_heap dir4bTG) 4 = 1 := by unfold inDeg; rw [ce4b2_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce4b2_state, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp [dir4bTG]
        · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
      · by_cases h1 : o = 1
        · subst h1; simp only [ce4b2_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0 <;> simp [dir4bTG, hs0]
        · by_cases h2 : o = 2
          · subst h2; simp only [ce4b2_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
            by_cases hs0 : s = 0
            · subst hs0; simp [dir4bTG]
            · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
          · by_cases h3 : o = 3
            · subst h3; simp only [ce4b2_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
              by_cases hs0 : s = 0
              · subst hs0; simp [dir4bTG]
              · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
            · by_cases h4 : o = 4
              · subst h4; simp only [ce4b2_state, show (4 : ObjId) ≠ 0 by decide, show (4 : ObjId) ≠ 1 by decide, show (4 : ObjId) ≠ 2 by decide, show (4 : ObjId) ≠ 3 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
                by_cases hs0 : s = 0
                · subst hs0; simp [dir4bTG]
                · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
              · simp [ce4b2_state, h0, h1, h2, h3, h4] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce4b2_state, ite_true, Option.some.injEq] at hr; subst hr; change 1 = inDeg _ 0 + 0; omega
      · by_cases h1 : o = 1
        · subst h1; simp only [ce4b2_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; change 1 = inDeg _ 1 + 0; omega
        · by_cases h2 : o = 2
          · subst h2; simp only [ce4b2_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; change 1 = inDeg _ 2 + 0; omega
          · by_cases h3 : o = 3
            · subst h3; simp only [ce4b2_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; change 2 = inDeg _ 3 + 0; omega
            · by_cases h4 : o = 4
              · subst h4; simp only [ce4b2_state, show (4 : ObjId) ≠ 0 by decide, show (4 : ObjId) ≠ 1 by decide, show (4 : ObjId) ≠ 2 by decide, show (4 : ObjId) ≠ 3 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; change 1 = inDeg _ 4 + 0; omega
              · simp [ce4b2_state, h0, h1, h2, h3, h4] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce4b2_state, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · by_cases h1 : o = 1
        · subst h1; simp only [ce4b2_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
        · by_cases h2 : o = 2
          · subst h2; simp only [ce4b2_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
          · by_cases h3 : o = 3
            · subst h3; simp only [ce4b2_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
            · by_cases h4 : o = 4
              · subst h4; simp only [ce4b2_state, show (4 : ObjId) ≠ 0 by decide, show (4 : ObjId) ≠ 1 by decide, show (4 : ObjId) ≠ 2 by decide, show (4 : ObjId) ≠ 3 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
              · simp [ce4b2_state, h0, h1, h2, h3, h4] at hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce4b2_state, ite_true, Option.some.injEq] at hr; subst hr; decide
      · by_cases h1 : o = 1
        · subst h1; simp only [ce4b2_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; decide
        · by_cases h2 : o = 2
          · subst h2; simp only [ce4b2_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; decide
          · by_cases h3 : o = 3
            · subst h3; simp only [ce4b2_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; decide
            · by_cases h4 : o = 4
              · subst h4; simp only [ce4b2_state, show (4 : ObjId) ≠ 0 by decide, show (4 : ObjId) ≠ 1 by decide, show (4 : ObjId) ≠ 2 by decide, show (4 : ObjId) ≠ 3 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; decide
              · simp [ce4b2_state, h0, h1, h2, h3, h4] at hr
    i3_root_closure := fun _ ho => by simp [ce4b2_state] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce4b2_state, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
        · by_cases hs1 : s = 1
          · subst hs1; simp only [show (1 : SlotId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · simp [hs0, hs1] at hval
      · by_cases h1 : o = 1
        · subst h1; simp only [ce4b2_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · simp [hs0] at hval
        · by_cases h2 : o = 2
          · subst h2; simp only [ce4b2_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
            by_cases hs0 : s = 0
            · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
            · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
          · by_cases h3 : o = 3
            · subst h3; simp only [ce4b2_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
              by_cases hs0 : s = 0
              · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
              · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
            · by_cases h4 : o = 4
              · subst h4; simp only [ce4b2_state, show (4 : ObjId) ≠ 0 by decide, show (4 : ObjId) ≠ 1 by decide, show (4 : ObjId) ≠ 2 by decide, show (4 : ObjId) ≠ 3 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
                by_cases hs0 : s = 0
                · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
                · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
              · simp [ce4b2_state, h0, h1, h2, h3, h4] at hr
    i3_weak_closure := fun _ _ h => by simp [ce4b2_state] at h
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce4b2_state, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · by_cases h1 : o = 1
        · subst h1; simp only [ce4b2_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
        · by_cases h2 : o = 2
          · subst h2; simp only [ce4b2_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
          · by_cases h3 : o = 3
            · subst h3; simp only [ce4b2_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
            · by_cases h4 : o = 4
              · subst h4; simp only [ce4b2_state, show (4 : ObjId) ≠ 0 by decide, show (4 : ObjId) ≠ 1 by decide, show (4 : ObjId) ≠ 2 by decide, show (4 : ObjId) ≠ 3 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
              · simp [ce4b2_state, h0, h1, h2, h3, h4] at hr
    i4_disjoint := by intro o ⟨h1, h2⟩; simp only [ce4b2_state, List.mem_cons, List.not_mem_nil, or_false] at h1 h2; subst h1; cases h2
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h <;> simp only [ce4b2_state, List.mem_cons, List.not_mem_nil, or_false] at h <;> subst h <;> decide
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce4b2_state, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, ce4b2_state]
      · by_cases h1 : o = 1
        · subst h1; simp only [ce4b2_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, ce4b2_state]
        · by_cases h2 : o = 2
          · subst h2; simp only [ce4b2_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, ce4b2_state]
          · by_cases h3 : o = 3
            · subst h3; simp only [ce4b2_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, ce4b2_state]
            · by_cases h4 : o = 4
              · subst h4; simp only [ce4b2_state, show (4 : ObjId) ≠ 0 by decide, show (4 : ObjId) ≠ 1 by decide, show (4 : ObjId) ≠ 2 by decide, show (4 : ObjId) ≠ 3 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, ce4b2_state]
              · simp [ce4b2_state, h0, h1, h2, h3, h4] at hr
    i5_dfvs := fun v hcyc => by
      have hE : (inducedSubgraph (ce4b2_state.G_heap dir4bTG) (fun x => ¬ ce4b2_state.witnesses x)).edges = [⟨1, 0, 2⟩, ⟨2, 0, 3⟩] := by decide
      have hno3 : ∀ w, Reach (inducedSubgraph (ce4b2_state.G_heap dir4bTG) (fun x => ¬ ce4b2_state.witnesses x)) 3 w → w = 3 := by
        have haux : ∀ a w, Reach (inducedSubgraph (ce4b2_state.G_heap dir4bTG) (fun x => ¬ ce4b2_state.witnesses x)) a w → a = 3 → w = 3 := by
          intro a w hr
          induction hr with
          | refl => exact id
          | step hadj _ _ =>
            intro ha; subst ha; obtain ⟨e, he, hs, _⟩ := hadj
            rw [hE] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> simp at hs
        intro w hr; exact haux 3 w hr rfl
      have hno2 : ∀ w, Reach (inducedSubgraph (ce4b2_state.G_heap dir4bTG) (fun x => ¬ ce4b2_state.witnesses x)) 2 w → w = 2 ∨ w = 3 := by
        have haux : ∀ a w, Reach (inducedSubgraph (ce4b2_state.G_heap dir4bTG) (fun x => ¬ ce4b2_state.witnesses x)) a w → a = 2 → w = 2 ∨ w = 3 := by
          intro a w hr
          induction hr with
          | refl => intro ha; exact Or.inl ha
          | step hadj hr' _ =>
            intro ha; subst ha; obtain ⟨e, he, hs, hd⟩ := hadj
            rw [hE] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · simp at hs
            · simp only at hd; subst hd; exact Or.inr (hno3 _ hr')
        intro w hr; exact haux 2 w hr rfl
      cases hcyc with
      | single hadj =>
        obtain ⟨e, he, hs, hd⟩ := hadj
        rw [hE] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> (rw [← hs] at hd; cases hd)
      | step hadj hr =>
        obtain ⟨e, he, hs, hd⟩ := hadj
        rw [hE] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · simp only at hs hd; subst hs; subst hd
          rcases hno2 1 hr.toReach with h | h <;> cases h
        · simp only at hs hd; subst hs; subst hd
          cases hno3 2 hr.toReach
    i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
      rw [ce4b2_edges] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [ce4b2_state, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
      · simp only [ce4b2_state, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
      · simp only [ce4b2_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
      · simp only [ce4b2_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
      · simp only [ce4b2_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
      · simp only [ce4b2_state, show (4 : ObjId) ≠ 0 by decide, show (4 : ObjId) ≠ 1 by decide, show (4 : ObjId) ≠ 2 by decide, show (4 : ObjId) ≠ 3 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      rw [ce4b2_edges] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [ce4b2_state, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce4b2_state, ite_true, show (1 : ObjId) ≠ 0 by decide, ite_false, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 1, by decide, ⟨⟨0, (), 1⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce4b2_state, show (1 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 2, by decide, ⟨⟨1, (), 2⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce4b2_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 2, by decide, ⟨⟨2, (), 2⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce4b2_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, show (4 : ObjId) ≠ 0 by decide, show (4 : ObjId) ≠ 1 by decide, show (4 : ObjId) ≠ 2 by decide, show (4 : ObjId) ≠ 3 by decide, ite_false, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 2, by decide, ⟨⟨2, (), 2⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce4b2_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, show (4 : ObjId) ≠ 0 by decide, show (4 : ObjId) ≠ 1 by decide, show (4 : ObjId) ≠ 2 by decide, show (4 : ObjId) ≠ 3 by decide, ite_false, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 2, by decide, ⟨⟨2, (), 2⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }

/-- **Sharpness Counterexample 2 (`sharpness_ce2_noncyc_cascade_parent_only_incomplete`)**:
    In `ce4b2_state` (full `WF`), Round 0 deletes `Γ^(0) = {0}` and cascades `1 (Box, ¬V_cyc) ->
    2 (NodeB, acyclic V_cyc) -> 3 (in cycle 3 <-> 4)`:
    - Our narrow `P_1^{casc} = P_1^{casc+} = [3]` covers `{3, 4}`, so `dirtySeedMajorGCNarrow`
      reclaims everything (`U = ∅`);
    - Restricting freed cascade parents to `Δ_casc \ V_cyc` (`cascadeReleaseNonCycParentOnly`)
      yields `P_noncyc = []` (`sNew = []` too!), breaking `DirtySeedInvariant` and leaking
      `3, 4 ∈ U(σ_1)` permanently! -/
theorem sharpness_ce2_noncyc_cascade_parent_only_incomplete :
    let σw := phase3WhiteState ce4b2_state true (fun v => v = 4) (fun v => v = 0)
    let Q := phase3QExt dir4bTG ce4b2_state (fun v => v = 0)
    let resN := cascadeReleaseNarrow dir4bTG σw Q true
    let resBad := cascadeReleaseNonCycParentOnly dir4bTG σw Q
    let σ1 := resN.1
    WF dir4bTG ce4b2_state ∧
    resN.2 = [3] ∧
    resBad.2 = [] ∧
    σ1.sNew = [] ∧
    SafeState.Unreachable dir4bTG σ1 3 ∧
    SafeState.Unreachable dir4bTG σ1 4 ∧
    ¬ DirtySeedInvariant dir4bTG σ1 resBad.2 := by
  intro σw Q resN resBad σ1
  have hP : resN.2 = [3] := by decide
  have hPbad : resBad.2 = [] := by decide
  have hsNew : σ1.sNew = [] := by decide
  have hroots : ∀ o, σ1.roots o = 0 := by
    intro o
    have hst := cascadeReleaseNarrow_state_eq dir4bTG σw Q true
    have hr := congrFun (by
      have haux : ∀ f s q p pp fr, (cascadeReleaseFuel dir4bTG f s q p pp fr).1.roots = s.roots := by
        intro f; induction f with
        | zero => intros; rfl
        | succ f ih =>
          intro s q p pp fr; cases q with
          | nil => rfl
          | cons z rest =>
            dsimp only [cascadeReleaseFuel]; rw [ih]; unfold cascadeStep
            cases s.heap z with
            | none => rfl
            | some rz => by_cases h : rz.rc > 1 <;> simp [h, SafeState.setRc, SafeState.updateObj, SafeState.deleteObj]
      exact haux (Q.length + (σw.G_heap dir4bTG).edges.length) σw Q [] 0 0) o
    simpa [σ1, resN, hst, cascadeRelease, σw, phase3WhiteState, ce4b2_state] using hr
  have hU3 : SafeState.Unreachable dir4bTG σ1 3 := by
    refine ⟨by decide, fun ⟨_, r0, hr0, _⟩ => ?_⟩
    unfold SafeState.rootSupp at hr0; have := hroots r0; omega
  have hU4 : SafeState.Unreachable dir4bTG σ1 4 := by
    refine ⟨by decide, fun ⟨_, r0, hr0, _⟩ => ?_⟩
    unfold SafeState.rootSupp at hr0; have := hroots r0; omega
  have hnotIH : ¬ DirtySeedInvariant dir4bTG σ1 resBad.2 := by
    intro hIH
    obtain ⟨s, hs⟩ := lemma_3_1_exists_sourceSCC hU3
    obtain ⟨u, huP, _⟩ := hIH s hs
    rw [hPbad] at huP; cases huP
  exact ⟨ce4b2_wf, hP, hPbad, hsNew, hU3, hU4, hnotIH⟩

/-! ### 4B.4.4 Theorem 5.7 Counterexamples: 4-Node `{A, B, X, Q}` Metadata Divergence & Trailing Empty Scans -/

private theorem collectRound_eval_nonzero {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (fullDrain : Bool) (P_extra : ObjId → Prop)
    (P_G P_S3 : ObjId → Prop) [dPG : DecidablePred P_G] [dPS3 : DecidablePred P_S3]
    (hseed_ne : ∃ v ∈ σ.liveIds, roundSeeds TG σ fullDrain P_extra v)
    (hG : letI : DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) := decPred _
          ∀ v, whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v ↔ P_G v)
    (hS3 : letI : DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) := decPred _
           let M := markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)
           let D := rescueD TG σ M
           let W' := U.select σ (roundW0 σ fullDrain) D (roundSOld1 σ fullDrain)
           ∀ v, (((roundSOld1 σ fullDrain v ∧ ¬ D v) ∨ W' v) ∧ ¬ P_G v) ↔ P_S3 v)
    (hcard_nz : card (σ.G_heap TG) P_G ≠ 0) :
    collectRound TG U σ fullDrain P_extra =
      let σw := phase3WhiteState σ fullDrain P_S3 P_G
      let Q := phase3QExt TG σ P_G
      let res := cascadeRelease TG σw Q
      (res.1, card (σ.G_heap TG) P_G, res.2.1) := by
  unfold collectRound
  dsimp only
  split
  · next hempty =>
    obtain ⟨v, hv, hs⟩ := hseed_ne
    exact absurd hs (hempty v hv)
  · next _ =>
    letI dM : DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) := decPred _
    letI dG : DecidablePred (whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra))) := decPred _
    have hG_eq : whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) = P_G :=
      funext fun v => propext (hG v)
    have hS3_eq :
        (fun v => ((roundSOld1 σ fullDrain v ∧ ¬ rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v) ∨
          U.select σ (roundW0 σ fullDrain) (rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)))
            (roundSOld1 σ fullDrain) v) ∧
          ¬ whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v) = P_S3 := by
      funext v
      rw [hG_eq]
      exact propext (hS3 v)
    have hcard_eq :
        @card ObjId SlotId _ _ (σ.G_heap TG)
          (whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra))) (decPred _) =
        @card ObjId SlotId _ _ (σ.G_heap TG) P_G dPG := by
      unfold card
      exact cardIn_congr fun v _ => hG v
    split
    · next h0 => exact absurd (hcard_eq.symm.trans h0) hcard_nz
    · next _ =>
      have hpw :
          @phase3WhiteState σ fullDrain
            (fun v => ((roundSOld1 σ fullDrain v ∧ ¬ rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v) ∨
              U.select σ (roundW0 σ fullDrain) (rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)))
                (roundSOld1 σ fullDrain) v) ∧
              ¬ whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v)
            (whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)))
            (decPred _) (decPred _) =
          @phase3WhiteState σ fullDrain P_S3 P_G dPS3 dPG := by
        cases hG_eq
        cases hS3_eq
        congr 1
      have hq :
          @phase3QExt TG σ
            (whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra))) (decPred _) =
          @phase3QExt TG σ P_G dPG := by
        cases hG_eq
        congr 1
      rw [hpw, hq, hcard_eq]

private theorem collectRoundNarrow_eval_nonzero {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (fullDrain : Bool) (P_extra : ObjId → Prop) (filterCycOut : Bool)
    (P_G P_S3 : ObjId → Prop) [dPG : DecidablePred P_G] [dPS3 : DecidablePred P_S3]
    (hseed_ne : ∃ v ∈ σ.liveIds, roundSeeds TG σ fullDrain P_extra v)
    (hG : letI : DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) := decPred _
          ∀ v, whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v ↔ P_G v)
    (hS3 : letI : DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) := decPred _
           let M := markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)
           let D := rescueD TG σ M
           let W' := U.select σ (roundW0 σ fullDrain) D (roundSOld1 σ fullDrain)
           ∀ v, (((roundSOld1 σ fullDrain v ∧ ¬ D v) ∨ W' v) ∧ ¬ P_G v) ↔ P_S3 v)
    (hcard_nz : card (σ.G_heap TG) P_G ≠ 0) :
    collectRoundNarrow TG U σ fullDrain P_extra filterCycOut =
      let σw := phase3WhiteState σ fullDrain P_S3 P_G
      let Q := phase3QExt TG σ P_G
      let res := cascadeReleaseNarrow TG σw Q filterCycOut
      (res.1, card (σ.G_heap TG) P_G, res.2) := by
  unfold collectRoundNarrow
  dsimp only
  split
  · next hempty =>
    obtain ⟨v, hv, hs⟩ := hseed_ne
    exact absurd hs (hempty v hv)
  · next _ =>
    letI dM : DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) := decPred _
    letI dG : DecidablePred (whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra))) := decPred _
    have hG_eq : whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) = P_G :=
      funext fun v => propext (hG v)
    have hS3_eq :
        (fun v => ((roundSOld1 σ fullDrain v ∧ ¬ rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v) ∨
          U.select σ (roundW0 σ fullDrain) (rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)))
            (roundSOld1 σ fullDrain) v) ∧
          ¬ whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v) = P_S3 := by
      funext v
      rw [hG_eq]
      exact propext (hS3 v)
    have hcard_eq :
        @card ObjId SlotId _ _ (σ.G_heap TG)
          (whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra))) (decPred _) =
        @card ObjId SlotId _ _ (σ.G_heap TG) P_G dPG := by
      unfold card
      exact cardIn_congr fun v _ => hG v
    split
    · next h0 => exact absurd (hcard_eq.symm.trans h0) hcard_nz
    · next _ =>
      have hpw :
          @phase3WhiteState σ fullDrain
            (fun v => ((roundSOld1 σ fullDrain v ∧ ¬ rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v) ∨
              U.select σ (roundW0 σ fullDrain) (rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)))
                (roundSOld1 σ fullDrain) v) ∧
              ¬ whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v)
            (whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)))
            (decPred _) (decPred _) =
          @phase3WhiteState σ fullDrain P_S3 P_G dPS3 dPG := by
        cases hG_eq
        cases hS3_eq
        congr 1
      have hq :
          @phase3QExt TG σ
            (whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra))) (decPred _) =
          @phase3QExt TG σ P_G dPG := by
        cases hG_eq
        congr 1
      rw [hpw, hq, hcard_eq]

private theorem collectRound_eval_zero {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (fullDrain : Bool) (P_extra : ObjId → Prop)
    (P_S2 : ObjId → Prop) [dPS2 : DecidablePred P_S2]
    (hseed_ne : ∃ v ∈ σ.liveIds, roundSeeds TG σ fullDrain P_extra v)
    (hG_empty : letI : DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) := decPred _
          ∀ v ∈ σ.liveIds, ¬ whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v)
    (hS2 : letI : DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) := decPred _
           let M := markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)
           let D := rescueD TG σ M
           let W' := U.select σ (roundW0 σ fullDrain) D (roundSOld1 σ fullDrain)
           ∀ v, ((roundSOld1 σ fullDrain v ∧ ¬ D v) ∨ W' v) ↔ P_S2 v) :
    collectRound TG U σ fullDrain P_extra = (phase2bState σ fullDrain P_S2, 0, []) := by
  unfold collectRound
  dsimp only
  split
  · next hempty =>
    obtain ⟨v, hv, hs⟩ := hseed_ne
    exact absurd hs (hempty v hv)
  · next _ =>
    letI dM : DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) := decPred _
    letI dG : DecidablePred (whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra))) := decPred _
    have hcard0 :
        @card ObjId SlotId _ _ (σ.G_heap TG)
          (whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra))) (decPred _) = 0 :=
      cardIn_eq_zero_iff.mpr hG_empty
    have hS2_eq :
        (fun v => (roundSOld1 σ fullDrain v ∧ ¬ rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v) ∨
          U.select σ (roundW0 σ fullDrain) (rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)))
            (roundSOld1 σ fullDrain) v) = P_S2 :=
      funext fun v => propext (hS2 v)
    split
    · next _ =>
      have hp2 :
          @phase2bState σ fullDrain
            (fun v => (roundSOld1 σ fullDrain v ∧ ¬ rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v) ∨
              U.select σ (roundW0 σ fullDrain) (rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)))
                (roundSOld1 σ fullDrain) v) (decPred _) =
          @phase2bState σ fullDrain P_S2 dPS2 := by
        cases hS2_eq
        congr 1
      rw [hp2]
    · next hne => exact absurd hcard0 hne

/-- Type graph for the 4-node `{A, Q, B, X}` counterexample (`kit/traces.py:33-41`):
    same 4-type graph as `dir4bBridgeGraph`, giving `NodeA = 0` three strong slots `[0, 1, 2]`
    (for `A -> A`, `A -> X`, `A -> Q`), `Box = 1` non-`MayCycle` slot `[0]` (`Q -> B`),
    and `NodeB = 2` cyclic slot `[0, 1]` (`B -> B`). -/
def ce57TG : TypeGraph where
  graph := dir4bBridgeGraph
  vTop := 3
  vTop_mem := dir4bTG.vTop_mem
  universal_fanout := dir4bTG.universal_fanout
  isPrimLeaf := dir4bTG.isPrimLeaf
  primDepth := dir4bTG.primDepth
  isLeaf := dir4bTG.isLeaf
  strongSlots := fun t => if t = 0 then [0, 1, 2] else if t = 1 then [0] else if t = 2 then [0, 1] else []
  strongSlots_nodup := fun t => by
    by_cases h0 : t = 0
    · simp [h0]
    · by_cases h1 : t = 1
      · simp [h1]
      · by_cases h2 : t = 2 <;> simp [h0, h1, h2]
  prim_zero_no_slots := fun t hprim _ => by
    have h0 : t ≠ 0 := by rintro rfl; simp [dir4bTG] at hprim
    have h1 : t ≠ 1 := by rintro rfl; simp [dir4bTG] at hprim
    have h2 : t ≠ 2 := by rintro rfl; simp [dir4bTG] at hprim
    simp [h0, h1, h2]
  alpha := dir4bTG.alpha
  alpha_mem := dir4bTG.alpha_mem
  alpha_vTop := dir4bTG.alpha_vTop
  superClass := dir4bTG.superClass
  superClass_non_prim := dir4bTG.superClass_non_prim
  subtype_edge := dir4bTG.subtype_edge
  sccId := dir4bTG.sccId
  isCyclicScc := dir4bTG.isCyclicScc
  scc_universal := dir4bTG.scc_universal
  isCyclic_universal := dir4bTG.isCyclic_universal
  scc_spec := dir4bTG.scc_spec
  isCyclic_spec := dir4bTG.isCyclic_spec
  prim_implies_leaf := dir4bTG.prim_implies_leaf
  leaf_no_cyclic_reach := dir4bTG.leaf_no_cyclic_reach
  leaf_reach_closed := dir4bTG.leaf_reach_closed

/-- Deterministic admissible survivor operator from Audit p. 7 & `kit/traces.py:33`:
    retains all of `D` when the drained witness set `W_0` is non-empty on `liveIds`, and retains
    only cyclic vertices of `G_cyc(σ)[D]` when `W_0` is empty. Both branches satisfy `W' ⊆ D`
    and `IsDFVS (G_heap(σ)[D]) W'`. -/
noncomputable def ce57CustomSurvivorOp (TG : TypeGraph) : SurvivorOperator TG where
  select σ W0 D _ :=
    letI : DecidablePred D := decPred D
    letI : Decidable (∃ w ∈ σ.liveIds, W0 w) := Classical.propDecidable _
    if ∃ w ∈ σ.liveIds, W0 w then D
    else fun v => D v ∧ Cyclic (inducedSubgraph (σ.G_cyc TG) D) v
  subset_D := by
    intro σ W0 D _ _ _ v hv
    split at hv
    · exact hv
    · exact hv.1
  dfvs_D := by
    intro σ W0 D _ hdecD _ _ _ hD_cyc
    have heqD : hdecD = decPred D := Subsingleton.elim _ _
    subst heqD
    letI : DecidablePred D := decPred D
    rw [isDFVS_iff_hits_all_simpleCycles]
    intro C
    let v0 := C.verts[0]'C.length_pos
    have hv0C : v0 ∈ C.verts := List.getElem_mem C.length_pos
    have hv0D : D v0 := (mem_inducedSubgraph_verts.mp (C.verts_mem_graph hv0C)).2
    have hcyc_h : Cyclic (inducedSubgraph (σ.G_heap TG) D) v0 := C.all_cyclic hv0C
    refine ⟨v0, hv0C, ?_⟩
    by_cases hW : ∃ w ∈ σ.liveIds, W0 w
    · simp only [hW, ite_true]; exact hv0D
    · simp only [hW, ite_false]; exact ⟨hv0D, (cyclic_inducedSubgraph_G_cyc_iff_G_heap hD_cyc v0).mpr hcyc_h⟩

/-- Concrete 4-node `{A=0, Q=1, B=2, X=3}` state (`kit/traces.py:34-35`, Audit p. 7):
    edges `A->A, A->X, A->Q, Q->B, B->B`, root `R = {X}`, `V_cyc = {A, B, X}`, `Q` non-`MayCycle`,
    initial `sNew = [0, 2]`, `sOld = []`. -/
def ce57_state : SafeState where
  liveIds := [0, 1, 2, 3]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 1, false,
      fun s => if s = 0 then some (Val.ptr 0) else if s = 1 then some (Val.ptr 3) else if s = 2 then some (Val.ptr 1) else none,
      false, true⟩
    else if o = 1 then some ⟨1, 1, false, fun s => if s = 0 then some (Val.ptr 2) else none, false, false⟩
    else if o = 2 then some ⟨2, 2, false, fun s => if s = 0 then some (Val.ptr 2) else if s = 1 then some Val.null else none, false, true⟩
    else if o = 3 then some ⟨0, 2, false,
      fun s => if s = 0 ∨ s = 1 ∨ s = 2 then some Val.null else none,
      false, false⟩
    else none
  heap_dom := fun o => by
    by_cases h0 : o = 0
    · subst h0; simp
    · by_cases h1 : o = 1
      · subst h1; simp
      · by_cases h2 : o = 2
        · subst h2; simp
        · by_cases h3 : o = 3
          · subst h3; simp
          · simp [h0, h1, h2, h3]
  roots := fun o => if o = 3 then 1 else 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := [0, 2]
  sNew_nodup := by decide
  sOld := []
  sOld_nodup := by decide
  allocCtr := 0

private theorem ce57_edges :
    (ce57_state.G_heap ce57TG).edges = [⟨0, 0, 0⟩, ⟨0, 1, 3⟩, ⟨0, 2, 1⟩, ⟨1, 0, 2⟩, ⟨2, 0, 2⟩] := by
  decide

theorem ce57_wf : WF ce57TG ce57_state := by
  have hin0 : inDeg (ce57_state.G_heap ce57TG) 0 = 1 := by unfold inDeg; rw [ce57_edges]; decide
  have hin1 : inDeg (ce57_state.G_heap ce57TG) 1 = 1 := by unfold inDeg; rw [ce57_edges]; decide
  have hin2 : inDeg (ce57_state.G_heap ce57TG) 2 = 2 := by unfold inDeg; rw [ce57_edges]; decide
  have hin3 : inDeg (ce57_state.G_heap ce57TG) 3 = 1 := by unfold inDeg; rw [ce57_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce57_state, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp [ce57TG]
        · by_cases hs1 : s = 1
          · subst hs1; simp [ce57TG]
          · by_cases hs2 : s = 2 <;> simp [ce57TG, hs0, hs1, hs2]
      · by_cases h1 : o = 1
        · subst h1; simp only [ce57_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0 <;> simp [ce57TG, hs0]
        · by_cases h2 : o = 2
          · subst h2; simp only [ce57_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
            by_cases hs0 : s = 0
            · subst hs0; simp [ce57TG]
            · by_cases hs1 : s = 1 <;> simp [ce57TG, hs0, hs1]
          · by_cases h3 : o = 3
            · subst h3; simp only [ce57_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
              by_cases hs : s = 0 ∨ s = 1 ∨ s = 2 <;> simp [ce57TG, hs]
            · simp [ce57_state, h0, h1, h2, h3] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce57_state, ite_true, Option.some.injEq] at hr; subst hr; change 1 = inDeg _ 0 + 0; omega
      · by_cases h1 : o = 1
        · subst h1; simp only [ce57_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; change 1 = inDeg _ 1 + 0; omega
        · by_cases h2 : o = 2
          · subst h2; simp only [ce57_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; change 2 = inDeg _ 2 + 0; omega
          · by_cases h3 : o = 3
            · subst h3; simp only [ce57_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; change 2 = inDeg _ 3 + 1; omega
            · simp [ce57_state, h0, h1, h2, h3] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce57_state, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · by_cases h1 : o = 1
        · subst h1; simp only [ce57_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
        · by_cases h2 : o = 2
          · subst h2; simp only [ce57_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
          · by_cases h3 : o = 3
            · subst h3; simp only [ce57_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
            · simp [ce57_state, h0, h1, h2, h3] at hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce57_state, ite_true, Option.some.injEq] at hr; subst hr; decide
      · by_cases h1 : o = 1
        · subst h1; simp only [ce57_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; decide
        · by_cases h2 : o = 2
          · subst h2; simp only [ce57_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; decide
          · by_cases h3 : o = 3
            · subst h3; simp only [ce57_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; decide
            · simp [ce57_state, h0, h1, h2, h3] at hr
    i3_root_closure := fun o ho => by
      by_cases h3 : o = 3
      · subst h3; decide
      · simp [ce57_state, h3] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce57_state, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
        · by_cases hs1 : s = 1
          · subst hs1; simp only [show (1 : SlotId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · by_cases hs2 : s = 2
            · subst hs2; simp only [show (2 : SlotId) ≠ 0 by decide, show (2 : SlotId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
            · simp [hs0, hs1, hs2] at hval
      · by_cases h1 : o = 1
        · subst h1; simp only [ce57_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · simp [hs0] at hval
        · by_cases h2 : o = 2
          · subst h2; simp only [ce57_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
            by_cases hs0 : s = 0
            · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
            · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
          · by_cases h3 : o = 3
            · subst h3; simp only [ce57_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
              by_cases hs : s = 0 ∨ s = 1 ∨ s = 2 <;> simp [hs] at hval
            · simp [ce57_state, h0, h1, h2, h3] at hr
    i3_weak_closure := fun _ _ h => by simp [ce57_state] at h
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce57_state, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · by_cases h1 : o = 1
        · subst h1; simp only [ce57_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
        · by_cases h2 : o = 2
          · subst h2; simp only [ce57_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
          · by_cases h3 : o = 3
            · subst h3; simp only [ce57_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
            · simp [ce57_state, h0, h1, h2, h3] at hr
    i4_disjoint := fun _ ⟨_, h⟩ => by cases h
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h
      · simp only [ce57_state, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> decide
      · cases h
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce57_state, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, ce57_state]
      · by_cases h1 : o = 1
        · subst h1; simp only [ce57_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, ce57_state]
        · by_cases h2 : o = 2
          · subst h2; simp only [ce57_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, ce57_state]
          · by_cases h3 : o = 3
            · subst h3; simp only [ce57_state, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, ce57_state]
            · simp [ce57_state, h0, h1, h2, h3] at hr
    i5_dfvs := fun v hcyc => by
      have hE : (inducedSubgraph (ce57_state.G_heap ce57TG) (fun x => ¬ ce57_state.witnesses x)).edges = [] := by decide
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
    i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
      rw [ce57_edges] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · simp only [ce57_state, ite_true, Option.some.injEq] at hru; subst hru; simp [ce57TG, dir4bTG] at hprim
      · simp only [ce57_state, ite_true, Option.some.injEq] at hru; subst hru; simp [ce57TG, dir4bTG] at hprim
      · simp only [ce57_state, ite_true, Option.some.injEq] at hru; subst hru; simp [ce57TG, dir4bTG] at hprim
      · simp only [ce57_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru; simp [ce57TG, dir4bTG] at hprim
      · simp only [ce57_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru; simp [ce57TG, dir4bTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      rw [ce57_edges] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · simp only [ce57_state, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce57_state, ite_true, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce57_state, ite_true, show (1 : ObjId) ≠ 0 by decide, ite_false, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 1, by decide, ⟨⟨0, (), 1⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce57_state, show (1 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 2, by decide, ⟨⟨1, (), 2⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce57_state, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 2, by decide, ⟨⟨2, (), 2⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }

private theorem cascadeReleaseFuel_nil (TG : TypeGraph) (fuel : Nat) (σ : SafeState) :
    cascadeReleaseFuel TG fuel σ [] [] 0 0 = (σ, [], [], 0, 0) := by
  cases fuel <;> rfl

private theorem cascadeReleaseNarrowFuel_nil (TG : TypeGraph) (fuel : Nat) (σ : SafeState) :
    cascadeReleaseNarrowFuel TG fuel σ [] [] = (σ, []) := by
  cases fuel <;> rfl

private theorem cascadeRelease_nil (TG : TypeGraph) (σ : SafeState) :
    (cascadeRelease TG σ []).1 = σ ∧ (cascadeRelease TG σ []).2.1 = [] := by
  unfold cascadeRelease; dsimp only
  rw [cascadeReleaseFuel_nil]
  exact ⟨rfl, rfl⟩

private theorem cascadeReleaseNarrow_nil (TG : TypeGraph) (σ : SafeState) (f : Bool) :
    (cascadeReleaseNarrow TG σ [] f).1 = σ ∧ (cascadeReleaseNarrow TG σ [] f).2 = [] := by
  unfold cascadeReleaseNarrow; dsimp only
  rw [cascadeReleaseNarrowFuel_nil]
  cases f <;> exact ⟨rfl, rfl⟩

/-- **Theorem 5.7 4-Node `{A, B, X, Q}` Counterexample (`ce57_wide_vs_narrow_metadata_divergence`)**
    (Audit A4 / p. 7 / `kit/traces.py:33-41`):
    On `ce57_state` (`WF`) with deterministic admissible operator `ce57CustomSurvivorOp`:
    1. Wide Dirty-Seed (`dirtySeedMajorGC`), Narrow Dirty-Seed (`dirtySeedMajorGCNarrow` for both
       `P_r^{casc}` and `P_r^{casc+}`), and Full-Drain (`majorGC`) ALL produce the **exact same
       final surviving heap `{X}`** (`liveIds = [3]`, `HeapCoreEquiv` holds across all pairs);
    2. **Witness metadata diverges**: Wide ends with `sOld = []` (`∅`) whereas Narrow (both `false`
       and `true`) and Full-Drain end with `sOld = [3]` (`{X}`);
    3. **Round count / trailing empty scan diverges**: Full-Drain executes `3` rounds (a trailing
       empty scan Round 2 on `{X}`) whereas Wide and Narrow CSR finish in `2` rounds! -/
theorem ce57_wide_vs_narrow_metadata_divergence (filterCycOut : Bool) :
    let U := ce57CustomSurvivorOp ce57TG
    let rWide := dirtySeedMajorGC ce57TG U ce57_state
    let rNar := dirtySeedMajorGCNarrow ce57TG U filterCycOut ce57_state
    let rFull := majorGC ce57TG U ce57_state
    WF ce57TG ce57_state ∧
    rWide.1.liveIds = [3] ∧
    rNar.1.liveIds = [3] ∧
    rFull.1.liveIds = [3] ∧
    HeapCoreEquiv rWide.1 rNar.1 ∧
    HeapCoreEquiv rWide.1 rFull.1 ∧
    rWide.1.sOld = [] ∧
    rNar.1.sOld = [3] ∧
    rFull.1.sOld = [3] ∧
    rWide.2 = 2 ∧
    rNar.2 = 2 ∧
    rFull.2 = 3 := by
  intro U rWide rNar rFull
  -- Helper: evaluate Round 0 on `ce57_state`
  have hGcyc0_edges : (ce57_state.G_cyc ce57TG).edges = [⟨0, 0, 0⟩, ⟨0, 1, 3⟩, ⟨2, 0, 2⟩] := by decide
  have hM0_iff : ∀ v, markGrayM ce57TG ce57_state (roundSeeds ce57TG ce57_state true (fun _ => False)) v ↔
      (v = 0 ∨ v = 2 ∨ v = 3) := by
    intro v
    constructor
    · rintro ⟨s, hs, hscyc, hreach⟩
      have hs02 : s = 0 ∨ s = 2 := by
        rcases hs with (hsn | hso) | ⟨hF, _⟩
        · simp only [ce57_state, List.mem_cons, List.not_mem_nil, or_false] at hsn; exact hsn
        · cases hso
        · cases hF
      have hwalk : ∀ a b, Reach (ce57_state.G_cyc ce57TG) a b → (a = 0 ∨ a = 2 ∨ a = 3) → (b = 0 ∨ b = 2 ∨ b = 3) := by
        intro a b hr
        induction hr with
        | refl => exact id
        | step hadj _ ih =>
          intro _
          obtain ⟨e, he, _, hdst⟩ := hadj
          rw [hGcyc0_edges] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> apply ih <;> simp [hdst.symm]
      exact hwalk s v hreach (hs02.elim Or.inl (fun h => Or.inr (Or.inl h)))
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl (Or.inl (by decide)), by decide, Reach.refl 0⟩
      · exact ⟨2, Or.inl (Or.inl (by decide)), by decide, Reach.refl 2⟩
      · exact ⟨0, Or.inl (Or.inl (by decide)), by decide,
          Reach.single ⟨⟨0, 1, 3⟩, by rw [hGcyc0_edges]; decide, rfl, rfl⟩⟩
  letI dM0 : DecidablePred (markGrayM ce57TG ce57_state (roundSeeds ce57TG ce57_state true (fun _ => False))) := decPred _
  have hM0_eq : markGrayM ce57TG ce57_state (roundSeeds ce57TG ce57_state true (fun _ => False)) = (fun v => v = 0 ∨ v = 2 ∨ v = 3) :=
    funext fun v => propext (hM0_iff v)
  have htr0 : trialRc ce57TG ce57_state (markGrayM ce57TG ce57_state (roundSeeds ce57TG ce57_state true (fun _ => False))) 0 = 0 := by
    rw [lemma_2_5_trialRc_exact ce57_wf ((hM0_iff 0).mpr (Or.inl rfl))]
    have h1 : inDegIn (ce57_state.G_heap ce57TG) (fun u => ¬ markGrayM ce57TG ce57_state (roundSeeds ce57TG ce57_state true (fun _ => False)) u) 0 =
        inDegIn (ce57_state.G_heap ce57TG) (fun u => ¬ (u = 0 ∨ u = 2 ∨ u = 3)) 0 := by
      unfold inDegIn; apply cardIn_congr; intro e _; rw [hM0_eq]
    rw [h1]; decide
  have htr2 : trialRc ce57TG ce57_state (markGrayM ce57TG ce57_state (roundSeeds ce57TG ce57_state true (fun _ => False))) 2 = 1 := by
    rw [lemma_2_5_trialRc_exact ce57_wf ((hM0_iff 2).mpr (Or.inr (Or.inl rfl)))]
    have h1 : inDegIn (ce57_state.G_heap ce57TG) (fun u => ¬ markGrayM ce57TG ce57_state (roundSeeds ce57TG ce57_state true (fun _ => False)) u) 2 =
        inDegIn (ce57_state.G_heap ce57TG) (fun u => ¬ (u = 0 ∨ u = 2 ∨ u = 3)) 2 := by
      unfold inDegIn; apply cardIn_congr; intro e _; rw [hM0_eq]
    rw [h1]; decide
  have htr3 : trialRc ce57TG ce57_state (markGrayM ce57TG ce57_state (roundSeeds ce57TG ce57_state true (fun _ => False))) 3 = 1 := by
    rw [lemma_2_5_trialRc_exact ce57_wf ((hM0_iff 3).mpr (Or.inr (Or.inr rfl)))]
    have h1 : inDegIn (ce57_state.G_heap ce57TG) (fun u => ¬ markGrayM ce57TG ce57_state (roundSeeds ce57TG ce57_state true (fun _ => False)) u) 3 =
        inDegIn (ce57_state.G_heap ce57TG) (fun u => ¬ (u = 0 ∨ u = 2 ∨ u = 3)) 3 := by
      unfold inDegIn; apply cardIn_congr; intro e _; rw [hM0_eq]
    rw [h1]; decide
  have hD0_iff : ∀ v, rescueD ce57TG ce57_state (markGrayM ce57TG ce57_state (roundSeeds ce57TG ce57_state true (fun _ => False))) v ↔
      (v = 2 ∨ v = 3) := by
    intro v
    constructor
    · rintro ⟨d, hd0, hreach⟩
      have hd23 : d = 2 ∨ d = 3 := by
        rcases (hM0_iff d).mp hd0.1 with rfl | rfl | rfl
        · have := hd0.2; omega
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hwalk : ∀ a b, Reach (inducedSubgraph (ce57_state.G_cyc ce57TG)
          (markGrayM ce57TG ce57_state (roundSeeds ce57TG ce57_state true (fun _ => False)))) a b →
          (a = 2 ∨ a = 3) → (b = 2 ∨ b = 3) := by
        intro a b hr
        induction hr with
        | refl => exact id
        | step hadj _ ih =>
          intro ha
          obtain ⟨e, he, hsrc, hdst⟩ := hadj
          have hec := (mem_inducedSubgraph_edges.mp he).1
          rw [hGcyc0_edges] at hec
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hec
          rcases hec with rfl | rfl | rfl
          · rcases ha with h | h <;> simp [h] at hsrc
          · rcases ha with h | h <;> simp [h] at hsrc
          · exact ih (Or.inl hdst.symm)
      exact hwalk d v hreach hd23
    · rintro (rfl | rfl)
      · exact rescueD0_subset_rescueD ⟨(hM0_iff 2).mpr (Or.inr (Or.inl rfl)), by omega⟩
      · exact rescueD0_subset_rescueD ⟨(hM0_iff 3).mpr (Or.inr (Or.inr rfl)), by omega⟩
  have hG0_iff : ∀ v, whiteGamma ce57TG ce57_state (markGrayM ce57TG ce57_state (roundSeeds ce57TG ce57_state true (fun _ => False))) v ↔ v = 0 := by
    intro v; unfold whiteGamma; rw [hM0_iff v, hD0_iff v]
    constructor
    · rintro ⟨h | h | h, hnd⟩
      · exact h
      · exact absurd (Or.inl h) hnd
      · exact absurd (Or.inr h) hnd
    · rintro rfl; exact ⟨Or.inl rfl, by rintro (h | h) <;> cases h⟩
  have hS3_0_iff : ∀ v,
      (((roundSOld1 ce57_state true v ∧ ¬ rescueD ce57TG ce57_state (markGrayM ce57TG ce57_state (roundSeeds ce57TG ce57_state true (fun _ => False))) v) ∨
        U.select ce57_state (roundW0 ce57_state true)
          (rescueD ce57TG ce57_state (markGrayM ce57TG ce57_state (roundSeeds ce57TG ce57_state true (fun _ => False))))
          (roundSOld1 ce57_state true) v) ∧ ¬ (v = 0)) ↔ (v = 2 ∨ v = 3) := by
    intro v
    have hw0_ne : ∃ w ∈ ce57_state.liveIds, roundW0 ce57_state true w :=
      ⟨0, by decide, Or.inl (by decide)⟩
    have hsel : U.select ce57_state (roundW0 ce57_state true)
        (rescueD ce57TG ce57_state (markGrayM ce57TG ce57_state (roundSeeds ce57TG ce57_state true (fun _ => False))))
        (roundSOld1 ce57_state true) v ↔ (v = 2 ∨ v = 3) := by
      dsimp only [U, ce57CustomSurvivorOp]
      simp only [hw0_ne, ite_true]
      exact hD0_iff v
    simp only [roundSOld1, ite_true, false_and, false_or, hsel]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl) <;> exact ⟨by simp, by decide⟩
  let σw0 := phase3WhiteState ce57_state true (fun v => v = 2 ∨ v = 3) (fun v => v = 0)
  let Q0 := phase3QExt ce57TG ce57_state (fun v => v = 0)
  let σ1 := (cascadeRelease ce57TG σw0 Q0).1
  have hr0_wide : collectRound ce57TG U ce57_state true (fun _ => False) =
      (σ1, 1, (cascadeRelease ce57TG σw0 Q0).2.1) := by
    have he := collectRound_eval_nonzero U true (fun _ => False) (fun v => v = 0) (fun v => v = 2 ∨ v = 3)
      ⟨0, by decide, Or.inl (Or.inl (by decide))⟩ hG0_iff hS3_0_iff (by decide)
    simpa [σw0, Q0, σ1, show card (ce57_state.G_heap ce57TG) (fun v => v = 0) = 1 by decide] using he
  have hr0_nar : collectRoundNarrow ce57TG U ce57_state true (fun _ => False) filterCycOut =
      (σ1, 1, (cascadeReleaseNarrow ce57TG σw0 Q0 filterCycOut).2) := by
    have he := collectRoundNarrow_eval_nonzero U true (fun _ => False) filterCycOut
      (fun v => v = 0) (fun v => v = 2 ∨ v = 3)
      ⟨0, by decide, Or.inl (Or.inl (by decide))⟩ hG0_iff hS3_0_iff (by decide)
    have hst : (cascadeReleaseNarrow ce57TG σw0 Q0 filterCycOut).1 = σ1 :=
      cascadeReleaseNarrow_state_eq ce57TG σw0 Q0 filterCycOut
    simpa [σw0, Q0, σ1, hst, show card (ce57_state.G_heap ce57TG) (fun v => v = 0) = 1 by decide] using he
  have hP1_wide : (cascadeRelease ce57TG σw0 Q0).2.1 = [2, 3] := by decide
  have hP1_nar : (cascadeReleaseNarrow ce57TG σw0 Q0 filterCycOut).2 = [2] := by
    cases filterCycOut <;> decide
  have hσ1_live : σ1.liveIds = [2, 3] := by decide
  have hσ1_sNew : σ1.sNew = [] := by decide
  have hσ1_sOld : σ1.sOld = [2, 3] := by decide
  have hσ1_wf : WF ce57TG σ1 := by
    have h := (theorem_2_collectRound_sound U ce57_wf true (fun _ => False)).wf'
    rwa [hr0_wide] at h
  have hσ1_Gcyc_edges : (σ1.G_cyc ce57TG).edges = [⟨2, 0, 2⟩] := by decide
  have hσ1_Gheap_edges : (σ1.G_heap ce57TG).edges = [⟨2, 0, 2⟩] := by decide
  -- Helper: `σ1.roots = ce57_state.roots`
  have hσ1_roots : σ1.roots = ce57_state.roots := by
    have h := (theorem_2_collectRound_sound U ce57_wf true (fun _ => False)).roots_eq
    rwa [hr0_wide] at h
  -- Round 1 WIDE (`fullDrain = false`, `P_extra = fun v => v ∈ [2, 3]`)
  have hM1w_iff : ∀ v, markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2, 3] : List ObjId))) v ↔
      (v = 2 ∨ v = 3) := by
    intro v
    constructor
    · rintro ⟨s, hs, _, hr⟩
      have hs23 : s = 2 ∨ s = 3 := by
        rcases hs with hsn | ⟨hmem, _⟩
        · simp only [roundW0, Bool.false_eq_true, ite_false, hσ1_sNew] at hsn; cases hsn
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; exact hmem
      have hwalk : ∀ a b, Reach (σ1.G_cyc ce57TG) a b → (a = 2 ∨ a = 3) → (b = 2 ∨ b = 3) := by
        intro a b h
        induction h with
        | refl => exact id
        | step hadj _ ih =>
          intro _; obtain ⟨e, he, _, hd⟩ := hadj; rw [hσ1_Gcyc_edges] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact ih (Or.inl hd.symm)
      exact hwalk s v hr hs23
    · rintro (rfl | rfl)
      · exact ⟨2, Or.inr ⟨by decide, by decide⟩, by decide, Reach.refl 2⟩
      · exact ⟨3, Or.inr ⟨by decide, by decide⟩, by decide, Reach.refl 3⟩
  letI dM1w : DecidablePred (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2, 3] : List ObjId)))) := decPred _
  have hM1w_eq : markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2, 3] : List ObjId))) = (fun v => v = 2 ∨ v = 3) :=
    funext fun v => propext (hM1w_iff v)
  have htr1w_2 : trialRc ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2, 3] : List ObjId)))) 2 = 0 := by
    rw [lemma_2_5_trialRc_exact hσ1_wf ((hM1w_iff 2).mpr (Or.inl rfl)), hσ1_roots]
    have h1 : inDegIn (σ1.G_heap ce57TG) (fun u => ¬ markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2, 3] : List ObjId))) u) 2 =
        inDegIn (σ1.G_heap ce57TG) (fun u => ¬ (u = 2 ∨ u = 3)) 2 := by
      unfold inDegIn; apply cardIn_congr; intro e _; rw [hM1w_eq]
    rw [h1]; decide
  have htr1w_3 : trialRc ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2, 3] : List ObjId)))) 3 = 1 := by
    rw [lemma_2_5_trialRc_exact hσ1_wf ((hM1w_iff 3).mpr (Or.inr rfl)), hσ1_roots]
    have h1 : inDegIn (σ1.G_heap ce57TG) (fun u => ¬ markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2, 3] : List ObjId))) u) 3 =
        inDegIn (σ1.G_heap ce57TG) (fun u => ¬ (u = 2 ∨ u = 3)) 3 := by
      unfold inDegIn; apply cardIn_congr; intro e _; rw [hM1w_eq]
    rw [h1]; decide
  have hD1w_iff : ∀ v, rescueD ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2, 3] : List ObjId)))) v ↔ v = 3 := by
    intro v
    constructor
    · rintro ⟨d, hd0, hr⟩
      have hd3 : d = 3 := by
        rcases (hM1w_iff d).mp hd0.1 with rfl | rfl
        · have := hd0.2; omega
        · rfl
      subst hd3
      cases hr with
      | refl => rfl
      | step hadj _ =>
        obtain ⟨e, he, hs, _⟩ := hadj
        have hec := (mem_inducedSubgraph_edges.mp he).1
        rw [hσ1_Gcyc_edges] at hec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hec; subst hec; simp at hs
    · rintro rfl; exact rescueD0_subset_rescueD ⟨(hM1w_iff 3).mpr (Or.inr rfl), by omega⟩
  have hG1w_iff : ∀ v, whiteGamma ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2, 3] : List ObjId)))) v ↔ v = 2 := by
    intro v; unfold whiteGamma; rw [hM1w_iff v, hD1w_iff v]
    constructor
    · rintro ⟨h | h, hnd⟩
      · exact h
      · exact absurd h hnd
    · rintro rfl; exact ⟨Or.inl rfl, by decide⟩
  have hS3_1w_iff : ∀ v,
      (((roundSOld1 σ1 false v ∧ ¬ rescueD ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2, 3] : List ObjId)))) v) ∨
        U.select σ1 (roundW0 σ1 false)
          (rescueD ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2, 3] : List ObjId)))))
          (roundSOld1 σ1 false) v) ∧ ¬ (v = 2)) ↔ False := by
    intro v
    have hw0_emp : ¬ ∃ w ∈ σ1.liveIds, roundW0 σ1 false w := by
      rintro ⟨w, _, hw⟩; simp [roundW0, hσ1_sNew] at hw
    have hsel_false : ¬ U.select σ1 (roundW0 σ1 false)
        (rescueD ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2, 3] : List ObjId)))))
        (roundSOld1 σ1 false) v := by
      dsimp only [U, ce57CustomSurvivorOp]
      simp only [hw0_emp, ite_false]
      letI : DecidablePred (rescueD ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2, 3] : List ObjId))))) := decPred _
      rintro ⟨hvD, hcyc⟩
      have hv3 : v = 3 := (hD1w_iff v).mp hvD
      subst hv3
      cases hcyc with
      | single hadj =>
        obtain ⟨e, he, hs, _⟩ := hadj
        have hec := (mem_inducedSubgraph_edges.mp he).1
        rw [hσ1_Gcyc_edges] at hec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hec; subst hec; simp at hs
      | step hadj _ =>
        obtain ⟨e, he, hs, _⟩ := hadj
        have hec := (mem_inducedSubgraph_edges.mp he).1
        rw [hσ1_Gcyc_edges] at hec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hec; subst hec; simp at hs
    simp only [hD1w_iff, hsel_false, or_false, roundSOld1, Bool.false_eq_true, ite_false, hσ1_sOld,
      List.mem_cons, List.not_mem_nil, or_false, iff_false, not_and]
    rintro ⟨rfl | rfl, hne3⟩ hne2
    · exact hne2 rfl
    · exact hne3 rfl
  let σw1w := phase3WhiteState σ1 false (fun _ => False) (fun v => v = 2)
  let Q1 := phase3QExt ce57TG σ1 (fun v => v = 2)
  have hQ1_nil : Q1 = [] := by decide
  have hr1_wide : collectRound ce57TG U σ1 false (fun x => x ∈ ([2, 3] : List ObjId)) =
      (σw1w, 1, []) := by
    have he := collectRound_eval_nonzero U false (fun x => x ∈ ([2, 3] : List ObjId))
      (fun v => v = 2) (fun _ => False)
      ⟨2, by rw [hσ1_live]; decide, Or.inr ⟨by decide, by decide⟩⟩ hG1w_iff hS3_1w_iff (by decide)
    have ⟨hc1, hc2⟩ := cascadeRelease_nil ce57TG σw1w
    simpa [σw1w, Q1, hQ1_nil, hc1, hc2, show card (σ1.G_heap ce57TG) (fun v => v = 2) = 1 by decide] using he
  -- Round 1 NARROW (`fullDrain = false`, `P_extra = fun v => v ∈ [2]`)
  have hM1n_iff : ∀ v, markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2] : List ObjId))) v ↔ v = 2 := by
    intro v
    constructor
    · rintro ⟨s, hs, _, hr⟩
      have hs2 : s = 2 := by
        rcases hs with hsn | ⟨hmem, _⟩
        · simp only [roundW0, Bool.false_eq_true, ite_false, hσ1_sNew] at hsn; cases hsn
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; exact hmem
      have hwalk : ∀ a b, Reach (σ1.G_cyc ce57TG) a b → a = 2 → b = 2 := by
        intro a b h
        induction h with
        | refl => exact id
        | step hadj _ ih =>
          intro _; obtain ⟨e, he, _, hd⟩ := hadj; rw [hσ1_Gcyc_edges] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact ih hd.symm
      exact hwalk s v hr hs2
    · rintro rfl; exact ⟨2, Or.inr ⟨by decide, by decide⟩, by decide, Reach.refl 2⟩
  letI dM1n : DecidablePred (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2] : List ObjId)))) := decPred _
  have hM1n_eq : markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2] : List ObjId))) = (fun v => v = 2) :=
    funext fun v => propext (hM1n_iff v)
  have htr1n_2 : trialRc ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2] : List ObjId)))) 2 = 0 := by
    rw [lemma_2_5_trialRc_exact hσ1_wf ((hM1n_iff 2).mpr rfl), hσ1_roots]
    have h1 : inDegIn (σ1.G_heap ce57TG) (fun u => ¬ markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2] : List ObjId))) u) 2 =
        inDegIn (σ1.G_heap ce57TG) (fun u => ¬ (u = 2)) 2 := by
      unfold inDegIn; apply cardIn_congr; intro e _; rw [hM1n_eq]
    rw [h1]; decide
  have hD1n_iff : ∀ v, rescueD ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2] : List ObjId)))) v ↔ False := by
    intro v
    constructor
    · rintro ⟨d, hd0, _⟩
      have hd2 : d = 2 := (hM1n_iff d).mp hd0.1
      subst hd2; have := hd0.2; omega
    · intro h; cases h
  have hG1n_iff : ∀ v, whiteGamma ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2] : List ObjId)))) v ↔ v = 2 := by
    intro v; unfold whiteGamma; rw [hM1n_iff v, hD1n_iff v]; simp
  have hS3_1n_iff : ∀ v,
      (((roundSOld1 σ1 false v ∧ ¬ rescueD ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2] : List ObjId)))) v) ∨
        U.select σ1 (roundW0 σ1 false)
          (rescueD ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2] : List ObjId)))))
          (roundSOld1 σ1 false) v) ∧ ¬ (v = 2)) ↔ v = 3 := by
    intro v
    have hsel_false : ¬ U.select σ1 (roundW0 σ1 false)
        (rescueD ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2] : List ObjId)))))
        (roundSOld1 σ1 false) v := fun h =>
      (hD1n_iff v).mp (U.subset_D σ1 _ _ _ hσ1_wf (fun x hx => absurd ((hD1n_iff x).mp hx) False.elim) v h)
    simp only [hD1n_iff, not_false_eq_true, and_true, hsel_false, or_false, roundSOld1,
      Bool.false_eq_true, ite_false, hσ1_sOld, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨rfl | rfl, hne2⟩
      · exact absurd rfl hne2
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, by decide⟩
  let σw1n := phase3WhiteState σ1 false (fun v => v = 3) (fun v => v = 2)
  have hr1_nar : collectRoundNarrow ce57TG U σ1 false (fun x => x ∈ ([2] : List ObjId)) filterCycOut =
      (σw1n, 1, []) := by
    have he := collectRoundNarrow_eval_nonzero U false (fun x => x ∈ ([2] : List ObjId)) filterCycOut
      (fun v => v = 2) (fun v => v = 3)
      ⟨2, by rw [hσ1_live]; decide, Or.inr ⟨by decide, by decide⟩⟩ hG1n_iff hS3_1n_iff (by decide)
    have ⟨hc1, hc2⟩ := cascadeReleaseNarrow_nil ce57TG σw1n filterCycOut
    simpa [σw1n, Q1, hQ1_nil, hc1, hc2, show card (σ1.G_heap ce57TG) (fun v => v = 2) = 1 by decide] using he
  -- Round 1 FULL-DRAIN (`fullDrain = true`, `W_0 = {2, 3} ≠ ∅`, so `U` retains `D = {3}`!)
  have hSeeds1f_eq : roundSeeds ce57TG σ1 true (fun _ => False) =
      roundSeeds ce57TG σ1 false (fun x => x ∈ ([2, 3] : List ObjId)) := by
    funext v; apply propext
    simp only [roundSeeds, roundW0, ite_true, Bool.false_eq_true, ite_false,
      SafeState.witnesses, hσ1_sNew, hσ1_sOld, List.not_mem_nil, false_or, false_and, or_false]
    constructor
    · intro h
      have hc : σ1.isCycObj ce57TG v = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> decide
      exact ⟨h, hc⟩
    · exact fun h => h.1
  letI dM1f : DecidablePred (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 true (fun _ => False))) := decPred _
  have hD1f_iff : ∀ v, rescueD ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 true (fun _ => False))) v ↔ v = 3 := by
    intro v
    have hM1f_eq : markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 true (fun _ => False)) =
        markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2, 3] : List ObjId))) := by
      rw [hSeeds1f_eq]
    have haux : ∀ (p q : ObjId → Prop) (dp : DecidablePred p) (dq : DecidablePred q), p = q →
        (@rescueD ce57TG σ1 p dp v ↔ @rescueD ce57TG σ1 q dq v) := by
      intro p q dp dq heq; subst heq; have : dp = dq := Subsingleton.elim _ _; subst this; exact Iff.rfl
    exact (haux _ _ dM1f dM1w hM1f_eq).trans (hD1w_iff v)
  have hG1f_iff : ∀ v, whiteGamma ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 true (fun _ => False))) v ↔ v = 2 := by
    intro v
    have hM1f_eq : markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 true (fun _ => False)) =
        markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 false (fun x => x ∈ ([2, 3] : List ObjId))) := by
      rw [hSeeds1f_eq]
    unfold whiteGamma
    rw [hD1f_iff v, hM1f_eq, hM1w_iff v]
    constructor
    · rintro ⟨h | h, hne⟩
      · exact h
      · exact absurd h hne
    · rintro rfl; exact ⟨Or.inl rfl, by decide⟩
  have hS3_1f_iff : ∀ v,
      (((roundSOld1 σ1 true v ∧ ¬ rescueD ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 true (fun _ => False))) v) ∨
        U.select σ1 (roundW0 σ1 true)
          (rescueD ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 true (fun _ => False))))
          (roundSOld1 σ1 true) v) ∧ ¬ (v = 2)) ↔ v = 3 := by
    intro v
    have hw0_ne : ∃ w ∈ σ1.liveIds, roundW0 σ1 true w :=
      ⟨2, by rw [hσ1_live]; decide, Or.inr (by rw [hσ1_sOld]; decide)⟩
    have hsel : U.select σ1 (roundW0 σ1 true)
        (rescueD ce57TG σ1 (markGrayM ce57TG σ1 (roundSeeds ce57TG σ1 true (fun _ => False))))
        (roundSOld1 σ1 true) v ↔ v = 3 := by
      dsimp only [U, ce57CustomSurvivorOp]
      simp only [hw0_ne, ite_true]
      exact hD1f_iff v
    simp only [roundSOld1, ite_true, false_and, false_or, hsel]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, by decide⟩
  let σw1f := phase3WhiteState σ1 true (fun v => v = 3) (fun v => v = 2)
  have hr1_full : collectRound ce57TG U σ1 true (fun _ => False) = (σw1f, 1, []) := by
    have he := collectRound_eval_nonzero U true (fun _ => False) (fun v => v = 2) (fun v => v = 3)
      ⟨2, by rw [hσ1_live]; decide, Or.inl (Or.inr (by rw [hσ1_sOld]; decide))⟩ hG1f_iff hS3_1f_iff (by decide)
    have ⟨hc1, hc2⟩ := cascadeRelease_nil ce57TG σw1f
    simpa [σw1f, Q1, hQ1_nil, hc1, hc2, show card (σ1.G_heap ce57TG) (fun v => v = 2) = 1 by decide] using he
  -- Round 2 FULL-DRAIN (trailing empty scan on `{3}`!)
  have hσ2f_live : σw1f.liveIds = [3] := by
    dsimp only [σw1f, phase3WhiteState]; rw [hσ1_live]; decide
  have hσ2f_sNew : σw1f.sNew = [] := rfl
  have hσ2f_sOld : σw1f.sOld = [3] := by
    dsimp only [σw1f, phase3WhiteState]; rw [hσ1_live]; decide
  have hσ2f_wf : WF ce57TG σw1f := by
    have h := (theorem_2_collectRound_sound U hσ1_wf true (fun _ => False)).wf'
    rw [hr1_full] at h
    exact h
  have hσ2f_cyc3 : σw1f.isCycObj ce57TG 3 = true := by
    have hc3 : σ1.isCycObj ce57TG 3 = true := by decide
    unfold SafeState.isCycObj at hc3 ⊢
    dsimp only [σw1f, phase3WhiteState]
    simp only [show (3 : ObjId) ≠ 2 by decide, ite_false]
    cases h3 : σ1.heap 3 with
    | none => simp [h3] at hc3
    | some r3 => simp [h3] at hc3 ⊢; exact hc3
  have hσ2f_no_Gcyc_edges : ∀ e, e ∉ (σw1f.G_cyc ce57TG).edges := by
    intro e he
    have ⟨he_h, _, _⟩ := mem_G_cyc_edges_iff.mp he
    have ⟨r, hr, hs_slot, hval⟩ := SafeState.mem_heapEdges_iff.mp he_h
    have hsrc_mem : e.src ∈ σw1f.liveIds := (σw1f.heap_dom e.src).mp (by simp [hr])
    rw [hσ2f_live] at hsrc_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsrc_mem
    dsimp only [σw1f, phase3WhiteState] at hr
    rw [hsrc_mem] at hr
    simp only [show (3 : ObjId) ≠ 2 by decide, ite_false] at hr
    cases h13 : σ1.heap 3 with
    | none => simp [h13] at hr
    | some r13 =>
      simp only [h13, Option.map_some, Option.some.injEq] at hr
      subst hr
      have he1 : e ∈ (σ1.G_heap ce57TG).edges :=
        SafeState.mem_heapEdges_iff.mpr ⟨r13, hsrc_mem ▸ h13, hs_slot, hval.1,
          by have hm := hval.2; dsimp only [σw1f, phase3WhiteState] at hm; exact (List.mem_filter.mp hm).1⟩
      rw [hσ1_Gheap_edges] at he1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he1
      rw [he1] at hsrc_mem; cases hsrc_mem
  have hσ2f_roots : σw1f.roots = ce57_state.roots := hσ1_roots
  have hM2f_iff : ∀ v, markGrayM ce57TG σw1f (roundSeeds ce57TG σw1f true (fun _ => False)) v ↔ v = 3 := by
    intro v
    constructor
    · rintro ⟨s, hs, _, hr⟩
      have hs3 : s = 3 := by
        rcases hs with (hsn | hso) | ⟨hF, _⟩
        · rw [hσ2f_sNew] at hsn; cases hsn
        · rw [hσ2f_sOld] at hso; simp only [List.mem_cons, List.not_mem_nil, or_false] at hso; exact hso
        · cases hF
      subst hs3
      cases hr with
      | refl => rfl
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; exact absurd he (hσ2f_no_Gcyc_edges e)
    · rintro rfl; exact ⟨3, Or.inl (Or.inr (by rw [hσ2f_sOld]; decide)), hσ2f_cyc3, Reach.refl 3⟩
  letI dM2f : DecidablePred (markGrayM ce57TG σw1f (roundSeeds ce57TG σw1f true (fun _ => False))) := decPred _
  have hD2f_iff : ∀ v, rescueD ce57TG σw1f (markGrayM ce57TG σw1f (roundSeeds ce57TG σw1f true (fun _ => False))) v ↔ v = 3 := by
    intro v
    constructor
    · intro hD; exact (hM2f_iff v).mp (rescueD_subset_M hD)
    · rintro rfl
      have htr : trialRc ce57TG σw1f (markGrayM ce57TG σw1f (roundSeeds ce57TG σw1f true (fun _ => False))) 3 > 0 := by
        rw [lemma_2_5_trialRc_exact hσ2f_wf ((hM2f_iff 3).mpr rfl), hσ2f_roots]
        simp only [ce57_state, ite_true]
        omega
      exact rescueD0_subset_rescueD ⟨(hM2f_iff 3).mpr rfl, htr⟩
  have hG2f_emp : ∀ v ∈ σw1f.liveIds, ¬ whiteGamma ce57TG σw1f (markGrayM ce57TG σw1f (roundSeeds ce57TG σw1f true (fun _ => False))) v := by
    intro v _ ⟨hM, hnotD⟩
    exact hnotD ((hD2f_iff v).mpr ((hM2f_iff v).mp hM))
  have hS2_2f_iff : ∀ v,
      ((roundSOld1 σw1f true v ∧ ¬ rescueD ce57TG σw1f (markGrayM ce57TG σw1f (roundSeeds ce57TG σw1f true (fun _ => False))) v) ∨
        U.select σw1f (roundW0 σw1f true)
          (rescueD ce57TG σw1f (markGrayM ce57TG σw1f (roundSeeds ce57TG σw1f true (fun _ => False))))
          (roundSOld1 σw1f true) v) ↔ v = 3 := by
    intro v
    have hw0_ne : ∃ w ∈ σw1f.liveIds, roundW0 σw1f true w :=
      ⟨3, by rw [hσ2f_live]; decide, Or.inr (by rw [hσ2f_sOld]; decide)⟩
    have hsel : U.select σw1f (roundW0 σw1f true)
        (rescueD ce57TG σw1f (markGrayM ce57TG σw1f (roundSeeds ce57TG σw1f true (fun _ => False))))
        (roundSOld1 σw1f true) v ↔ v = 3 := by
      dsimp only [U, ce57CustomSurvivorOp]
      simp only [hw0_ne, ite_true]
      exact hD2f_iff v
    simp only [roundSOld1, ite_true, false_and, false_or, hsel]
  have hr2_full : collectRound ce57TG U σw1f true (fun _ => False) = (phase2bState σw1f true (fun v => v = 3), 0, []) :=
    collectRound_eval_zero U true (fun _ => False) (fun v => v = 3)
      ⟨3, by rw [hσ2f_live]; decide, Or.inl (Or.inr (by rw [hσ2f_sOld]; decide))⟩ hG2f_emp hS2_2f_iff
  -- Assemble final outputs of `rWide`, `rNar`, and `rFull`!
  have hWide_eq : rWide = (σw1w, 2) := by
    change dirtySeedMajorGCFuel ce57TG U 5 ce57_state = _
    unfold dirtySeedMajorGCFuel
    simp only [show ¬ (ce57_state.sNew = [] ∧ ce57_state.sOld = []) by decide, ite_false, hr0_wide,
      show (1 : Nat) ≠ 0 by decide, hP1_wide]
    unfold dirtySeedRoundsFuel
    simp only [show ¬ ([2, 3] = ([] : List ObjId) ∧ σ1.sNew = []) by simp, ite_false, hr1_wide,
      show (1 : Nat) ≠ 0 by decide]
    unfold dirtySeedRoundsFuel
    simp only [σw1w, phase3WhiteState, and_self, ite_true]
  have hNar_eq : rNar = (σw1n, 2) := by
    change dirtySeedMajorGCNarrowFuel ce57TG U filterCycOut 5 ce57_state = _
    unfold dirtySeedMajorGCNarrowFuel
    simp only [show ¬ (ce57_state.sNew = [] ∧ ce57_state.sOld = []) by decide, ite_false, hr0_nar,
      show (1 : Nat) ≠ 0 by decide, hP1_nar]
    unfold dirtySeedNarrowRoundsFuel
    simp only [show ¬ ([2] = ([] : List ObjId) ∧ σ1.sNew = []) by simp, ite_false, hr1_nar,
      show (1 : Nat) ≠ 0 by decide]
    unfold dirtySeedNarrowRoundsFuel
    simp only [σw1n, phase3WhiteState, and_self, ite_true]
  have hFull_eq : rFull = (phase2bState σw1f true (fun v => v = 3), 3) := by
    change majorGCFuel ce57TG U 5 ce57_state = _
    unfold majorGCFuel
    simp only [show ¬ (ce57_state.sNew = [] ∧ ce57_state.sOld = []) by decide, ite_false, hr0_wide,
      show (1 : Nat) ≠ 0 by decide]
    unfold majorGCFuel
    simp only [show ¬ (σ1.sNew = [] ∧ σ1.sOld = []) by simp [hσ1_sOld], ite_false, hr1_full,
      show (1 : Nat) ≠ 0 by decide]
    unfold majorGCFuel
    simp only [show ¬ (σw1f.sNew = [] ∧ σw1f.sOld = []) by simp [hσ2f_sOld], ite_false, hr2_full, ite_true]
  have hWide_core_Nar : HeapCoreEquiv rWide.1 rNar.1 := by
    rw [hWide_eq, hNar_eq]
    refine ⟨rfl, rfl, rfl, rfl, fun o => ?_⟩
    dsimp only [σw1w, σw1n, phase3WhiteState]
    by_cases h2 : o = 2
    · subst h2; simp
    · simp only [h2, ite_false]
      cases σ1.heap o <;> simp
  have hWide_core_Full : HeapCoreEquiv rWide.1 rFull.1 := by
    rw [hWide_eq, hFull_eq]
    refine ⟨rfl, rfl, rfl, rfl, fun o => ?_⟩
    dsimp only [phase2bState, σw1w, σw1f, phase3WhiteState]
    by_cases h2 : o = 2
    · subst h2; simp
    · simp only [h2, ite_false]
      cases σ1.heap o <;> simp
  refine ⟨ce57_wf, ?_, ?_, ?_, hWide_core_Nar, hWide_core_Full, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hWide_eq]; dsimp only [σw1w, phase3WhiteState]; rw [hσ1_live]; decide
  · rw [hNar_eq]; dsimp only [σw1n, phase3WhiteState]; rw [hσ1_live]; decide
  · rw [hFull_eq]; dsimp only [phase2bState]; exact hσ2f_live
  · rw [hWide_eq]; dsimp only [σw1w, phase3WhiteState]; rw [hσ1_live]; decide
  · rw [hNar_eq]; dsimp only [σw1n, phase3WhiteState]; rw [hσ1_live]; decide
  · rw [hFull_eq]; dsimp only [phase2bState]; rw [hσ2f_live]; decide
  · rw [hWide_eq]
  · rw [hNar_eq]
  · rw [hFull_eq]

private theorem sepLiveTargetState_edges :
    (sepLiveTargetState.G_heap dir4bTG).edges = [⟨0, 0, 0⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩] := by
  decide

theorem sepLiveTargetState_wf : WF dir4bTG sepLiveTargetState := by
  have hin0 : inDeg (sepLiveTargetState.G_heap dir4bTG) 0 = 1 := by unfold inDeg; rw [sepLiveTargetState_edges]; decide
  have hin1 : inDeg (sepLiveTargetState.G_heap dir4bTG) 1 = 2 := by unfold inDeg; rw [sepLiveTargetState_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; simp only [sepLiveTargetState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp [dir4bTG]
        · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
      · by_cases h1 : o = 1
        · subst h1; simp only [sepLiveTargetState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp [dir4bTG]
          · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
        · simp [sepLiveTargetState, h0, h1] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; simp only [sepLiveTargetState, ite_true, Option.some.injEq] at hr; subst hr; change 1 = inDeg _ 0 + 0; omega
      · by_cases h1 : o = 1
        · subst h1; simp only [sepLiveTargetState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; change 3 = inDeg _ 1 + 1; omega
        · simp [sepLiveTargetState, h0, h1] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; simp only [sepLiveTargetState, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · by_cases h1 : o = 1
        · subst h1; simp only [sepLiveTargetState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
        · simp [sepLiveTargetState, h0, h1] at hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [sepLiveTargetState, ite_true, Option.some.injEq] at hr; subst hr; decide
      · by_cases h1 : o = 1
        · subst h1; simp only [sepLiveTargetState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; decide
        · simp [sepLiveTargetState, h0, h1] at hr
    i3_root_closure := fun o ho => by
      by_cases h1 : o = 1
      · subst h1; decide
      · simp [sepLiveTargetState, h1] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; simp only [sepLiveTargetState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
        · by_cases hs1 : s = 1
          · subst hs1; simp only [show (1 : SlotId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · simp [hs0, hs1] at hval
      · by_cases h1 : o = 1
        · subst h1; simp only [sepLiveTargetState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
        · simp [sepLiveTargetState, h0, h1] at hr
    i3_weak_closure := fun _ _ h => by simp [sepLiveTargetState] at h
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [sepLiveTargetState, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · by_cases h1 : o = 1
        · subst h1; simp only [sepLiveTargetState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
        · simp [sepLiveTargetState, h0, h1] at hr
    i4_disjoint := fun o ⟨h1, h2⟩ => by
      simp only [sepLiveTargetState, List.mem_cons, List.not_mem_nil, or_false] at h1 h2; subst h1; cases h2
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h <;> simp only [sepLiveTargetState, List.mem_cons, List.not_mem_nil, or_false] at h <;> subst h <;> decide
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [sepLiveTargetState, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, sepLiveTargetState]
      · by_cases h1 : o = 1
        · subst h1; simp only [sepLiveTargetState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, sepLiveTargetState]
        · simp [sepLiveTargetState, h0, h1] at hr
    i5_dfvs := fun v hcyc => by
      have hE : (inducedSubgraph (sepLiveTargetState.G_heap dir4bTG) (fun x => ¬ sepLiveTargetState.witnesses x)).edges = [] := by decide
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
    i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
      rw [sepLiveTargetState_edges] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simp only [sepLiveTargetState, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
      · simp only [sepLiveTargetState, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
      · simp only [sepLiveTargetState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      rw [sepLiveTargetState_edges] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simp only [sepLiveTargetState, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [sepLiveTargetState, ite_true, show (1 : ObjId) ≠ 0 by decide, ite_false, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [sepLiveTargetState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }

/-- **Theorem 5.7 Trailing Empty-Scan Round-Count Divergence (`ce57_wide_vs_narrow_trailing_empty_scan_divergence`)**:
    On `sepLiveTargetState` (full `WF`) with Base SSCC (`baseSurvivorOp dir4bTG`):
    - Wide `dirtySeedMajorGC` and Narrow `dirtySeedMajorGCNarrow` yield the exact same final surviving
      heap `{1}` (`liveIds = [1]`),
    - YET Wide performs **2 rounds** (executing a trailing empty scan Round 1 on live `1`), while
      Narrow short-circuits in **1 round** (`rNar.2 = 1 < 2 = rWide.2`)! -/
theorem ce57_wide_vs_narrow_trailing_empty_scan_divergence (filterCycOut : Bool) :
    let U := baseSurvivorOp dir4bTG
    let rWide := dirtySeedMajorGC dir4bTG U sepLiveTargetState
    let rNar := dirtySeedMajorGCNarrow dir4bTG U filterCycOut sepLiveTargetState
    WF dir4bTG sepLiveTargetState ∧
    rWide.1.liveIds = [1] ∧
    rNar.1.liveIds = [1] ∧
    rWide.2 = 2 ∧
    rNar.2 = 1 := by
  intro U rWide rNar
  have hGcyc_edges : (sepLiveTargetState.G_cyc dir4bTG).edges = [⟨0, 0, 0⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩] := by decide
  have hM0_iff : ∀ v, markGrayM dir4bTG sepLiveTargetState (roundSeeds dir4bTG sepLiveTargetState true (fun _ => False)) v ↔
      (v = 0 ∨ v = 1) := by
    intro v
    constructor
    · rintro ⟨s, hs, _, hr⟩
      have hs01 : s = 0 ∨ s = 1 := by
        rcases hs with (hsn | hso) | ⟨hF, _⟩
        · simp only [sepLiveTargetState, List.mem_cons, List.not_mem_nil, or_false] at hsn; exact Or.inl hsn
        · simp only [sepLiveTargetState, List.mem_cons, List.not_mem_nil, or_false] at hso; exact Or.inr hso
        · cases hF
      have hwalk : ∀ a b, Reach (sepLiveTargetState.G_cyc dir4bTG) a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
        intro a b h
        induction h with
        | refl => exact id
        | step hadj _ ih =>
          intro _; obtain ⟨e, he, _, hd⟩ := hadj; rw [hGcyc_edges] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> apply ih <;> simp [hd.symm]
      exact hwalk s v hr hs01
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl (Or.inl (by decide)), by decide, Reach.refl 0⟩
      · exact ⟨1, Or.inl (Or.inr (by decide)), by decide, Reach.refl 1⟩
  letI dM0 : DecidablePred (markGrayM dir4bTG sepLiveTargetState (roundSeeds dir4bTG sepLiveTargetState true (fun _ => False))) := decPred _
  have hM0_eq : markGrayM dir4bTG sepLiveTargetState (roundSeeds dir4bTG sepLiveTargetState true (fun _ => False)) = (fun v => v = 0 ∨ v = 1) :=
    funext fun v => propext (hM0_iff v)
  have htr0 : trialRc dir4bTG sepLiveTargetState (markGrayM dir4bTG sepLiveTargetState (roundSeeds dir4bTG sepLiveTargetState true (fun _ => False))) 0 = 0 := by
    rw [lemma_2_5_trialRc_exact sepLiveTargetState_wf ((hM0_iff 0).mpr (Or.inl rfl))]
    have h1 : inDegIn (sepLiveTargetState.G_heap dir4bTG) (fun u => ¬ markGrayM dir4bTG sepLiveTargetState (roundSeeds dir4bTG sepLiveTargetState true (fun _ => False)) u) 0 =
        inDegIn (sepLiveTargetState.G_heap dir4bTG) (fun u => ¬ (u = 0 ∨ u = 1)) 0 := by
      unfold inDegIn; apply cardIn_congr; intro e _; rw [hM0_eq]
    rw [h1]; decide
  have htr1 : trialRc dir4bTG sepLiveTargetState (markGrayM dir4bTG sepLiveTargetState (roundSeeds dir4bTG sepLiveTargetState true (fun _ => False))) 1 = 1 := by
    rw [lemma_2_5_trialRc_exact sepLiveTargetState_wf ((hM0_iff 1).mpr (Or.inr rfl))]
    have h1 : inDegIn (sepLiveTargetState.G_heap dir4bTG) (fun u => ¬ markGrayM dir4bTG sepLiveTargetState (roundSeeds dir4bTG sepLiveTargetState true (fun _ => False)) u) 1 =
        inDegIn (sepLiveTargetState.G_heap dir4bTG) (fun u => ¬ (u = 0 ∨ u = 1)) 1 := by
      unfold inDegIn; apply cardIn_congr; intro e _; rw [hM0_eq]
    rw [h1]; decide
  have hD0_iff : ∀ v, rescueD dir4bTG sepLiveTargetState (markGrayM dir4bTG sepLiveTargetState (roundSeeds dir4bTG sepLiveTargetState true (fun _ => False))) v ↔ v = 1 := by
    intro v
    constructor
    · rintro ⟨d, hd0, hr⟩
      have hd1 : d = 1 := by
        rcases (hM0_iff d).mp hd0.1 with rfl | rfl
        · have := hd0.2; omega
        · rfl
      have hwalk : ∀ a b, Reach (inducedSubgraph (sepLiveTargetState.G_cyc dir4bTG)
          (markGrayM dir4bTG sepLiveTargetState (roundSeeds dir4bTG sepLiveTargetState true (fun _ => False)))) a b → a = 1 → b = 1 := by
        intro a b h
        induction h with
        | refl => exact id
        | step hadj _ ih =>
          intro ha; subst ha
          obtain ⟨e, he, hs, hd⟩ := hadj
          have hec := (mem_inducedSubgraph_edges.mp he).1
          rw [hGcyc_edges] at hec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hec
          rcases hec with rfl | rfl | rfl
          · simp at hs
          · simp at hs
          · exact ih hd.symm
      exact hwalk d v hr hd1
    · rintro rfl; exact rescueD0_subset_rescueD ⟨(hM0_iff 1).mpr (Or.inr rfl), by omega⟩
  have hG0_iff : ∀ v, whiteGamma dir4bTG sepLiveTargetState (markGrayM dir4bTG sepLiveTargetState (roundSeeds dir4bTG sepLiveTargetState true (fun _ => False))) v ↔ v = 0 := by
    intro v; unfold whiteGamma; rw [hM0_iff v, hD0_iff v]
    constructor
    · rintro ⟨h | h, hnd⟩
      · exact h
      · exact absurd h hnd
    · rintro rfl; exact ⟨Or.inl rfl, by decide⟩
  letI : DecidablePred (rescueD dir4bTG sepLiveTargetState (markGrayM dir4bTG sepLiveTargetState (roundSeeds dir4bTG sepLiveTargetState true (fun _ => False)))) := decPred _
  have hS3_0_iff : ∀ v,
      (((roundSOld1 sepLiveTargetState true v ∧ ¬ rescueD dir4bTG sepLiveTargetState (markGrayM dir4bTG sepLiveTargetState (roundSeeds dir4bTG sepLiveTargetState true (fun _ => False))) v) ∨
        U.select sepLiveTargetState (roundW0 sepLiveTargetState true)
          (rescueD dir4bTG sepLiveTargetState (markGrayM dir4bTG sepLiveTargetState (roundSeeds dir4bTG sepLiveTargetState true (fun _ => False))))
          (roundSOld1 sepLiveTargetState true) v) ∧ ¬ (v = 0)) ↔ v = 1 := by
    intro v
    simp only [roundSOld1, ite_true, false_and, false_or, U, baseSurvivorOp, baseSurvivorSelect, hD0_iff]
    constructor
    · rintro ⟨⟨_, rfl, _⟩, _⟩; rfl
    · rintro rfl
      refine ⟨⟨Or.inr (by decide), rfl, ?_⟩, by decide⟩
      refine ReachPlus.single ⟨⟨1, 0, 1⟩, ?_, rfl, rfl⟩
      exact mem_inducedSubgraph_edges.mpr ⟨by rw [hGcyc_edges]; decide, (hD0_iff 1).mpr rfl, (hD0_iff 1).mpr rfl⟩
  let σw0 := phase3WhiteState sepLiveTargetState true (fun v => v = 1) (fun v => v = 0)
  let Q0 := phase3QExt dir4bTG sepLiveTargetState (fun v => v = 0)
  let σ1 := (cascadeRelease dir4bTG σw0 Q0).1
  have hr0_wide : collectRound dir4bTG U sepLiveTargetState true (fun _ => False) =
      (σ1, 1, (cascadeRelease dir4bTG σw0 Q0).2.1) := by
    have he := collectRound_eval_nonzero U true (fun _ => False) (fun v => v = 0) (fun v => v = 1)
      ⟨0, by decide, Or.inl (Or.inl (by decide))⟩ hG0_iff hS3_0_iff (by decide)
    simpa [σw0, Q0, σ1, show card (sepLiveTargetState.G_heap dir4bTG) (fun v => v = 0) = 1 by decide] using he
  have hr0_nar : collectRoundNarrow dir4bTG U sepLiveTargetState true (fun _ => False) filterCycOut =
      (σ1, 1, (cascadeReleaseNarrow dir4bTG σw0 Q0 filterCycOut).2) := by
    have he := collectRoundNarrow_eval_nonzero U true (fun _ => False) filterCycOut (fun v => v = 0) (fun v => v = 1)
      ⟨0, by decide, Or.inl (Or.inl (by decide))⟩ hG0_iff hS3_0_iff (by decide)
    have hst : (cascadeReleaseNarrow dir4bTG σw0 Q0 filterCycOut).1 = σ1 :=
      cascadeReleaseNarrow_state_eq dir4bTG σw0 Q0 filterCycOut
    simpa [σw0, Q0, σ1, hst, show card (sepLiveTargetState.G_heap dir4bTG) (fun v => v = 0) = 1 by decide] using he
  have hP1_wide : (cascadeRelease dir4bTG σw0 Q0).2.1 = [1] := by decide
  have hP1_nar : (cascadeReleaseNarrow dir4bTG σw0 Q0 filterCycOut).2 = [] := by
    cases filterCycOut <;> decide
  have hσ1_live : σ1.liveIds = [1] := by decide
  have hσ1_sNew : σ1.sNew = [] := by decide
  have hσ1_sOld : σ1.sOld = [1] := by decide
  have hσ1_wf : WF dir4bTG σ1 := by
    have h := (theorem_2_collectRound_sound U sepLiveTargetState_wf true (fun _ => False)).wf'
    rwa [hr0_wide] at h
  have hσ1_roots : σ1.roots = sepLiveTargetState.roots := by
    have h := (theorem_2_collectRound_sound U sepLiveTargetState_wf true (fun _ => False)).roots_eq
    rwa [hr0_wide] at h
  have hσ1_Gcyc : (σ1.G_cyc dir4bTG).edges = [⟨1, 0, 1⟩] := by decide
  have hM1w_iff : ∀ v, markGrayM dir4bTG σ1 (roundSeeds dir4bTG σ1 false (fun x => x ∈ ([1] : List ObjId))) v ↔ v = 1 := by
    intro v
    constructor
    · rintro ⟨s, hs, _, hr⟩
      have hs1 : s = 1 := by
        rcases hs with hsn | ⟨hmem, _⟩
        · simp only [roundW0, Bool.false_eq_true, ite_false, hσ1_sNew] at hsn; cases hsn
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; exact hmem
      have hwalk : ∀ a b, Reach (σ1.G_cyc dir4bTG) a b → a = 1 → b = 1 := by
        intro a b h
        induction h with
        | refl => exact id
        | step hadj _ ih =>
          intro _; obtain ⟨e, he, _, hd⟩ := hadj; rw [hσ1_Gcyc] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact ih hd.symm
      exact hwalk s v hr hs1
    · rintro rfl; exact ⟨1, Or.inr ⟨by decide, by decide⟩, by decide, Reach.refl 1⟩
  letI dM1w : DecidablePred (markGrayM dir4bTG σ1 (roundSeeds dir4bTG σ1 false (fun x => x ∈ ([1] : List ObjId)))) := decPred _
  have hD1w_iff : ∀ v, rescueD dir4bTG σ1 (markGrayM dir4bTG σ1 (roundSeeds dir4bTG σ1 false (fun x => x ∈ ([1] : List ObjId)))) v ↔ v = 1 := by
    intro v
    constructor
    · intro hD; exact (hM1w_iff v).mp (rescueD_subset_M hD)
    · rintro rfl
      have htr : trialRc dir4bTG σ1 (markGrayM dir4bTG σ1 (roundSeeds dir4bTG σ1 false (fun x => x ∈ ([1] : List ObjId)))) 1 > 0 := by
        rw [lemma_2_5_trialRc_exact hσ1_wf ((hM1w_iff 1).mpr rfl), hσ1_roots]
        simp only [sepLiveTargetState, ite_true]
        omega
      exact rescueD0_subset_rescueD ⟨(hM1w_iff 1).mpr rfl, htr⟩
  have hG1w_emp : ∀ v ∈ σ1.liveIds, ¬ whiteGamma dir4bTG σ1 (markGrayM dir4bTG σ1 (roundSeeds dir4bTG σ1 false (fun x => x ∈ ([1] : List ObjId)))) v := by
    intro v _ ⟨hM, hnotD⟩; exact hnotD ((hD1w_iff v).mpr ((hM1w_iff v).mp hM))
  have hS2_1w_iff : ∀ v,
      ((roundSOld1 σ1 false v ∧ ¬ rescueD dir4bTG σ1 (markGrayM dir4bTG σ1 (roundSeeds dir4bTG σ1 false (fun x => x ∈ ([1] : List ObjId)))) v) ∨
        U.select σ1 (roundW0 σ1 false)
          (rescueD dir4bTG σ1 (markGrayM dir4bTG σ1 (roundSeeds dir4bTG σ1 false (fun x => x ∈ ([1] : List ObjId)))))
          (roundSOld1 σ1 false) v) ↔ v = 1 := by
    intro v
    simp only [roundSOld1, roundW0, Bool.false_eq_true, ite_false, hσ1_sNew, hσ1_sOld,
      List.not_mem_nil, List.mem_cons, or_false, U, baseSurvivorOp, baseSurvivorSelect, hD1w_iff]
    constructor
    · rintro (⟨rfl, hne⟩ | ⟨rfl, _⟩ | ⟨hF, _⟩)
      · exact absurd rfl hne
      · rfl
      · cases hF
    · rintro rfl; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hr1_wide : collectRound dir4bTG U σ1 false (fun x => x ∈ ([1] : List ObjId)) =
      (phase2bState σ1 false (fun v => v = 1), 0, []) :=
    collectRound_eval_zero U false (fun x => x ∈ ([1] : List ObjId)) (fun v => v = 1)
      ⟨1, by rw [hσ1_live]; decide, Or.inr ⟨by decide, by decide⟩⟩ hG1w_emp hS2_1w_iff
  have hWide_eq : rWide = (phase2bState σ1 false (fun v => v = 1), 2) := by
    change dirtySeedMajorGCFuel dir4bTG U 3 sepLiveTargetState = _
    unfold dirtySeedMajorGCFuel
    simp only [show ¬ (sepLiveTargetState.sNew = [] ∧ sepLiveTargetState.sOld = []) by decide,
      ite_false, hr0_wide, show (1 : Nat) ≠ 0 by decide, hP1_wide]
    unfold dirtySeedRoundsFuel
    simp only [show ¬ ([1] = ([] : List ObjId) ∧ σ1.sNew = []) by simp, ite_false, hr1_wide, ite_true]
  have hNar_eq : rNar = (σ1, 1) := by
    change dirtySeedMajorGCNarrowFuel dir4bTG U filterCycOut 3 sepLiveTargetState = _
    unfold dirtySeedMajorGCNarrowFuel
    simp only [show ¬ (sepLiveTargetState.sNew = [] ∧ sepLiveTargetState.sOld = []) by decide,
      ite_false, hr0_nar, show (1 : Nat) ≠ 0 by decide, hP1_nar]
    unfold dirtySeedNarrowRoundsFuel
    simp only [hσ1_sNew, and_self, ite_true]
  refine ⟨sepLiveTargetState_wf, ?_, ?_, ?_, ?_⟩
  · rw [hWide_eq]; simp [phase2bState, hσ1_live]
  · rw [hNar_eq]; exact hσ1_live
  · rw [hWide_eq]
  · rw [hNar_eq]

end SharpnessAndSeparation

/-! ## 5.8 Direction 2 — Strengthened Theorem 3B-AI (Anti-Inversion Decoupled Liveness) -/

section Theorem3B_AntiInversion

/-- Bounded adaptive Minor/Major backoff upper cap `B_max = 2^20 = 1,048,576` (`runtime_sscc.rs`). -/
def B_max : Nat := 1048576

/-- Bounded adaptive Minor GC threshold `T_minor_AI(L, b_min) := min(B_max, max(T_min, b_min, L / 2))`. -/
def T_minor_AI (L bMin : Nat) : Nat := min B_max (max T_min (max bMin (L / 2)))

/-- Anti-Inversion Decoupled Major GC threshold (`SSCC_MAJOR_BUDGET_ANTI_INVERSION`):
    `T_major_AI(L_base, L, b_maj) := max(T_min, min(b_maj, B_max), L_base, (2 * L) / 3)`.
    Strictly independent of `|S_old|`, eliminating DFS-FVS compression inversion and Boundary 3. -/
def T_major_AI (L_base L bMaj : Nat) : Nat :=
  max T_min (max (min bMaj B_max) (max L_base ((2 * L) / 3)))

/-- `W`-nonempty liveness backstop threshold when `S_old = []` and `S_new ≠ []`:
    `T_backstop(L_w0) := max(B_max, L_w0)`. -/
def T_backstop (L_w0 : Nat) : Nat := max B_max L_w0

/-- **General Rational Slope Decoupled Crossing Lemma (`0 ≤ a < b`)**:
    For ANY `L_base`, `bMaj`, `L1`, `ctr1`, and rational live-heap slope `a / b < 1`, there exists
    an explicit finite `k* ≥ 1` such that `ctr1 + k* ≥ max(T_min, min(bMaj, B_max), L_base, (a * L) / b)`
    for EVERY `L ≤ L1 + k*`, with **ZERO** assumption on `|S_old|` (eliminating `(F1)`!). -/
theorem explicit_k_star_crosses_T_major_general (L_base L1 ctr1 bMaj a b : Nat) (hlt : a < b) :
    let d := b - a
    let k_star := max 1 (max (T_min - ctr1) (max (B_max - ctr1) (max (L_base - ctr1) ((a * L1) / d + 1))))
    k_star ≥ 1 ∧
    ∀ L, L ≤ L1 + k_star →
      ctr1 + k_star ≥ max T_min (max (min bMaj B_max) (max L_base ((a * L) / b))) := by
  intro d k_star
  have hd_pos : 0 < d := by omega
  have hb_pos : 0 < b := by omega
  refine ⟨Nat.le_max_left .., fun L hL => ?_⟩
  have hk1 : T_min - ctr1 ≤ k_star :=
    Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have hk2 : B_max - ctr1 ≤ k_star :=
    Nat.le_trans (Nat.le_max_left ..)
      (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  have hk3 : L_base - ctr1 ≤ k_star :=
    Nat.le_trans (Nat.le_max_left ..)
      (Nat.le_trans (Nat.le_max_right ..)
        (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))
  have hk4 : (a * L1) / d + 1 ≤ k_star :=
    Nat.le_trans (Nat.le_max_right ..)
      (Nat.le_trans (Nat.le_max_right ..)
        (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))
  have hineq1 : T_min ≤ ctr1 + k_star := by omega
  have hineq2 : min bMaj B_max ≤ ctr1 + k_star := by omega
  have hineq3 : L_base ≤ ctr1 + k_star := by omega
  have hmul_k : a * L1 < d * k_star := by
    have hdiv := Nat.div_add_mod (a * L1) d
    have hmod : (a * L1) % d < d := Nat.mod_lt _ hd_pos
    have h1 : a * L1 < d * ((a * L1) / d + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have h2 : d * ((a * L1) / d + 1) ≤ d * k_star := Nat.mul_le_mul_left d hk4
    omega
  have haL_le : a * L ≤ b * (ctr1 + k_star) := by
    have h1 : a * L ≤ a * (L1 + k_star) := Nat.mul_le_mul_left a hL
    have h2 : a * (L1 + k_star) = a * L1 + a * k_star := Nat.mul_add a L1 k_star
    have h3 : d * k_star + a * k_star = b * k_star := by
      rw [← Nat.add_mul]
      have : d + a = b := by omega
      rw [this]
    have h4 : b * k_star ≤ b * (ctr1 + k_star) := Nat.mul_le_mul_left b (Nat.le_add_left k_star ctr1)
    omega
  have hineq4 : (a * L) / b ≤ ctr1 + k_star := by
    exact (Nat.div_le_iff_le_mul_add_pred hb_pos).mpr (by omega)
  omega

/-- **Exact Specialization to Talqor's `T_major_AI` (`a = 2, b = 3`)**:
    `k* := max(1, T_min - ctr1, B_max - ctr1, L_base - ctr1, 2 * L1 + 1)` unconditionally crosses
    `T_major_AI L_base L bMaj` for every `L ≤ L1 + k*` without `(F1)`. -/
theorem explicit_k_star_crosses_T_major_AI (L_base L1 ctr1 bMaj : Nat) :
    let k_star := max 1 (max (T_min - ctr1) (max (B_max - ctr1) (max (L_base - ctr1) (2 * L1 + 1))))
    k_star ≥ 1 ∧
    ∀ L, L ≤ L1 + k_star → ctr1 + k_star ≥ T_major_AI L_base L bMaj := by
  have h := explicit_k_star_crosses_T_major_general L_base L1 ctr1 bMaj 2 3 (by decide)
  simpa [T_major_AI] using h

/-- **Boundary 3 Elimination Theorem**:
    On the exact old Boundary 3 critical trajectory (`L(k) = 4096 + k`, `allocCtr(k) = k`,
    even with `|S_old(k)| = 2048 + k/2` or worst-case `|S_old(k)| = 4096 + k` at `ρ = 1`),
    `T_major_AI` is crossed cleanly at `k = 8192`! -/
theorem boundary_3_eliminated_under_AI :
    let k := 8192
    let L := 4096 + k
    let allocCtr := k
    allocCtr ≥ T_major_AI 4096 L 4096 := by
  unfold T_major_AI T_min B_max
  decide

/-- **Lemma 5.11 Exact Trajectory (`boundary_3_AI_exact_trajectory`, Audit A3 / p. 15)**:
    Starting from explicit initial `(L_0 = 4096, L_base = 4096, b_maj = 4096, alloc_ctr_0 = 0)`
    along the Boundary-3 trajectory `L(k) = 4096 + k`, `alloc_ctr(k) = k` (for ANY `|S_old(k)|`):
    1. Under integer-floor `⌊2L/3⌋`, `k = 8190` is the exact FIRST trigger crossing
       (`∀ k < 8190, k < T_major_AI`, and `T_major_AI 4096 (4096 + 8190) 4096 = 8190 ≤ 8190`);
    2. At `k = 8192`, `k = T_major_AI 4096 (4096 + 8192) 4096 = 8192` is the exact rational `2L/3`
       crossing (`3 * 8192 = 2 * (4096 + 8192)`, zero remainder), and `∀ k ≥ 8190, k ≥ T_major_AI`;
    3. By contrast, the universal `b_maj`-independent upper bound in `explicit_k_star_crosses_T_major_AI`
       evaluates to `B_max = 1,048,576` (`2^20`). -/
theorem boundary_3_AI_exact_trajectory :
    (∀ k < 8190, k < T_major_AI 4096 (4096 + k) 4096) ∧
    T_major_AI 4096 (4096 + 8190) 4096 = 8190 ∧
    (∀ k ≥ 8190, k ≥ T_major_AI 4096 (4096 + k) 4096) ∧
    T_major_AI 4096 (4096 + 8192) 4096 = 8192 ∧
    3 * 8192 = 2 * (4096 + 8192) ∧
    max 1 (max (T_min - 0) (max (B_max - 0) (max (4096 - 0) (2 * 4096 + 1)))) = B_max := by
  unfold T_major_AI T_min B_max
  refine ⟨fun k hk => by omega, by omega, fun k hk => by omega, by omega, by omega, by omega⟩

/-- Abstract generational trace for the Anti-Inversion Decoupled Scheduler
    (`SSCC_MAJOR_BUDGET_ANTI_INVERSION` + bounded adaptive Minor backoff + `W`-nonempty backstop). -/
structure DecoupledGenTrace (TG : TypeGraph) where
  state : Nat → SafeState
  wf : ∀ t, WF TG (state t)
  isCycAlloc : Nat → Bool
  isMajor : Nat → Bool
  isMinor : Nat → Bool
  /-- Frozen Major-epoch live snapshot `L_base` and bounded adaptive Major floor `b_maj`. -/
  majorLiveBase : Nat → Nat
  majorBackoff : Nat → Nat
  /-- `W`-only backstop allocation counter and live snapshot while `S_old = [] ∧ S_new ≠ []`. -/
  wAllocCtr : Nat → Nat
  wLiveBase : Nat → Nat
  /-- By Theorem 3A / 3C, every `MajorGC` leaves `U = ∅`. -/
  major_reclaims_all : ∀ t, isMajor t = true → ∀ o, ¬ SafeState.Unreachable TG (state (t + 1)) o
  /-- Only cycle-capable allocations increase `liveCycCount` (by at most `+1`). -/
  liveCyc_step : ∀ t, isMajor t = false →
    liveCycCount TG (state (t + 1)) ≤ liveCycCount TG (state t) + if isCycAlloc t then 1 else 0
  /-- Across a non-Major step while `S_old` stays non-empty, `allocCtr` increments by `+1` iff
      `isCycAlloc t`, while `majorLiveBase` and `majorBackoff` remain frozen! -/
  major_epoch_step_nonempty : ∀ t, isMajor t = false →
    (state t).sOld ≠ [] → (state (t + 1)).sOld ≠ [] →
    (state (t + 1)).allocCtr = (state t).allocCtr + (if isCycAlloc t then 1 else 0) ∧
    majorLiveBase (t + 1) = majorLiveBase t ∧
    majorBackoff (t + 1) = majorBackoff t
  /-- Inclusive `>=` automatic Major GC trigger using `T_major_AI` (strictly independent of `|S_old|`). -/
  major_trigger_AI : ∀ t, isMajor t = false → isCycAlloc t = true →
    (state t).sOld ≠ [] → (state (t + 1)).sOld ≠ [] →
    (state (t + 1)).allocCtr ≥
      T_major_AI (majorLiveBase (t + 1)) (liveCycCount TG (state (t + 1))) (majorBackoff (t + 1)) →
    isMajor (t + 1) = true
  /-- Across a non-GC step while `S_old = []` and `S_new ≠ []`, `wAllocCtr` increments by `+1`
      iff `isCycAlloc t`, and `wLiveBase` remains frozen. -/
  w_only_step : ∀ t, isMajor t = false → isMinor t = false →
    (state t).sOld = [] → (state t).sNew ≠ [] →
    (state (t + 1)).sOld = [] → (state (t + 1)).sNew ≠ [] →
    wAllocCtr (t + 1) = wAllocCtr t + (if isCycAlloc t then 1 else 0) ∧
    wLiveBase (t + 1) = wLiveBase t
  /-- Inclusive `>=` automatic `W`-nonempty liveness backstop trigger: when `wAllocCtr ≥ T_backstop`,
      fires automatic `MinorGC` (or `MajorGC`), eliminating Boundary 1 and `(F3)` even when
      `adaptive_minor_threshold > L`! -/
  w_backstop_trigger : ∀ t, isMajor t = false → isMinor t = false → isCycAlloc t = true →
    (state t).sOld = [] → (state t).sNew ≠ [] →
    (state (t + 1)).sOld = [] → (state (t + 1)).sNew ≠ [] →
    wAllocCtr (t + 1) ≥ T_backstop (wLiveBase (t + 1)) →
    isMinor (t + 1) = true ∨ isMajor (t + 1) = true
  /-- Mutator steps never promote into `S_old`: if `S_old = []` and neither `MinorGC` nor `MajorGC`
      runs at step `t`, then `S_old` stays `[]` at `t + 1`. -/
  sOld_empty_no_gc : ∀ t, isMajor t = false → isMinor t = false →
    (state t).sOld = [] → (state (t + 1)).sOld = []
  /-- Same persistence stickiness as `GenTrace.persistent_sOld_sticky` (after `U_o` stabilizes at
      `t*`, no `MinorGC` reclaims `U_o`; prior to stabilization, any `MinorGC` with `K ∩ S_new ≠ ∅`
      directly reclaims `K` via `minorGC_reclaims_sNew_seeded_sourceSCC`). -/
  persistent_sOld_sticky : ∀ t0 o,
    (∀ t ≥ t0, o ∈ (state t).liveIds → SafeState.Unreachable TG (state t) o) →
    (∀ t ≥ t0, o ∈ (state t).liveIds) →
    ∃ t_star ≥ t0,
      (∀ t ≥ t_star, (state t).sNew ≠ [] ∨ (state t).sOld ≠ []) ∧
      (∀ t ≥ t_star, isMinor t = true →
        ∀ t' ≥ t + 1, (∀ j, t + 1 ≤ j → j < t' → isMajor j = false) → (state t').sOld ≠ [])
  /-- Strong-reachability closure without `WeakUpgrade`: an unreachable object `o ∈ U(state t)`
      can enter `Reach_heap (state (t + 1))` ONLY via `WeakUpgrade` targeting an unreachable
      ancestor `x ∈ U_o(state t)` (including `x = o`). -/
  reentry_only_via_weakUpgrade : ∀ t o,
    SafeState.Unreachable TG (state t) o →
    SafeState.Reach_heap TG (state (t + 1)) o →
    WeakUpgradeAncestorStep TG (state t) (state (t + 1)) o

/-- Cycle-capable allocation count in `[t1, t1 + m)` for `DecoupledGenTrace`. -/
def decCycAllocCount {TG : TypeGraph} (tr : DecoupledGenTrace TG) (t1 : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => decCycAllocCount tr t1 m + if tr.isCycAlloc (t1 + m) then 1 else 0

/-- **Single Fairness Premise `FairF2_W`** (NO `(F1)`, NO `(F3)`!):
    Whenever `W = S_new ∪ S_old ≠ ∅` persists without `MajorGC`, arbitrarily many cycle-capable
    allocations occur. -/
def FairF2_W {TG : TypeGraph} (tr : DecoupledGenTrace TG) (t0 : Nat) : Prop :=
  ∀ t1 ≥ t0,
    (∀ m, tr.isMajor (t1 + m) = false ∧ ((tr.state (t1 + m)).sNew ≠ [] ∨ (tr.state (t1 + m)).sOld ≠ [])) →
    ∀ k ≥ 1, ∃ m, tr.isCycAlloc (t1 + m) = true ∧ decCycAllocCount tr t1 (m + 1) = k

private theorem decTrace_major_suffix_bounds {TG : TypeGraph} (tr : DecoupledGenTrace TG) (t1 : Nat) :
    ∀ m,
      (∀ j ≤ m, tr.isMajor (t1 + j) = false ∧ (tr.state (t1 + j)).sOld ≠ []) →
      (tr.state (t1 + m)).allocCtr = (tr.state t1).allocCtr + decCycAllocCount tr t1 m ∧
      tr.majorLiveBase (t1 + m) = tr.majorLiveBase t1 ∧
      tr.majorBackoff (t1 + m) = tr.majorBackoff t1 ∧
      liveCycCount TG (tr.state (t1 + m)) ≤ liveCycCount TG (tr.state t1) + decCycAllocCount tr t1 m := by
  intro m
  induction m with
  | zero => intro _; simp [decCycAllocCount]
  | succ m ih =>
    intro hall
    have ⟨hctr, hbase, hbm, hL⟩ := ih fun j hj => hall j (Nat.le_succ_of_le hj)
    have hnm : tr.isMajor (t1 + m) = false := (hall m (Nat.le_succ m)).1
    have hne_m : (tr.state (t1 + m)).sOld ≠ [] := (hall m (Nat.le_succ m)).2
    have hne_s : (tr.state (t1 + m + 1)).sOld ≠ [] := (hall (m + 1) (Nat.le_refl _)).2
    have ⟨hctr_s, hbase_s, hbm_s⟩ := tr.major_epoch_step_nonempty (t1 + m) hnm hne_m hne_s
    have hL_s := tr.liveCyc_step (t1 + m) hnm
    have heq : t1 + (m + 1) = t1 + m + 1 := by omega
    rw [heq]
    unfold decCycAllocCount
    exact ⟨by omega, by rw [hbase_s, hbase], by rw [hbm_s, hbm], by omega⟩

private theorem decTrace_w_only_suffix_bounds {TG : TypeGraph} (tr : DecoupledGenTrace TG) (t1 : Nat) :
    ∀ m,
      (∀ j ≤ m, tr.isMajor (t1 + j) = false ∧ tr.isMinor (t1 + j) = false ∧
        (tr.state (t1 + j)).sOld = [] ∧ (tr.state (t1 + j)).sNew ≠ []) →
      tr.wAllocCtr (t1 + m) = tr.wAllocCtr t1 + decCycAllocCount tr t1 m ∧
      tr.wLiveBase (t1 + m) = tr.wLiveBase t1 := by
  intro m
  induction m with
  | zero => intro _; simp [decCycAllocCount]
  | succ m ih =>
    intro hall
    have ⟨hctr, hbase⟩ := ih fun j hj => hall j (Nat.le_succ_of_le hj)
    have h0 := hall m (Nat.le_succ m)
    have h1 := hall (m + 1) (Nat.le_refl _)
    have heq : t1 + (m + 1) = t1 + m + 1 := by omega
    rw [heq] at h1 ⊢
    have ⟨hctr_s, hbase_s⟩ := tr.w_only_step (t1 + m) h0.1 h0.2.1 h0.2.2.1 h0.2.2.2 h1.2.2.1 h1.2.2.2
    unfold decCycAllocCount
    exact ⟨by omega, by rw [hbase_s, hbase]⟩

/-- **Theorem 3B-AI (Strengthened Pure Automatic Liveness for Anti-Inversion Decoupled SSCC)**:
    Under `FairF2_W` ALONE — **ZERO `(F1)` (`ρ < 1/2`), ZERO `(F3)`, ZERO explicit-`MajorGC` disjunct** —
    every persistently strongly unreachable object `o` is automatically reclaimed in finite steps! -/
theorem theorem_3B_AI_automatic_liveness {TG : TypeGraph} (tr : DecoupledGenTrace TG)
    {t0 : Nat} {o : ObjId}
    (hpers : ∀ t ≥ t0, o ∈ (tr.state t).liveIds → SafeState.Unreachable TG (tr.state t) o)
    (hF2W : FairF2_W tr t0) :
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
        exact tr.major_reclaims_all t hm o (hpers (t + 1) (by omega) (halways_live (t + 1) (by omega)))
    obtain ⟨t_star, ht_star, hW_ne, hsticky⟩ := tr.persistent_sOld_sticky t0 o hpers halways_live
    -- Step 1: Establish a persistent `S_old ≠ []` suffix starting at some `t1 ≥ t_star` WITHOUT `(F3)`!
    have hex_t1 : ∃ t1 ≥ t0, ∀ m, tr.isMajor (t1 + m) = false ∧ (tr.state (t1 + m)).sOld ≠ [] := by
      by_cases hex_minor : ∃ t_min ≥ t_star, tr.isMinor t_min = true
      · obtain ⟨t_min, ht_min, hmin⟩ := hex_minor
        refine ⟨t_min + 1, by omega, fun m => ⟨hno_major _ (by omega), ?_⟩⟩
        exact hsticky t_min ht_min hmin (t_min + 1 + m) (by omega) (fun j hj _ => hno_major j (by omega))
      · have hno_minor : ∀ t ≥ t_star, tr.isMinor t = false := fun t ht =>
          Bool.eq_false_iff.mpr fun htrue => hex_minor ⟨t, ht, htrue⟩
        by_cases hnever_empty : ∀ t ≥ t_star, (tr.state t).sOld ≠ []
        · exact ⟨t_star, ht_star, fun m => ⟨hno_major _ (by omega), hnever_empty _ (by omega)⟩⟩
        · -- `S_old` is empty at some `t' ≥ t_star`. Since no Minor/Major runs for `t ≥ t_star`,
          -- `sOld_empty_no_gc` keeps `S_old = []` for all `t' + m`, so `S_new ≠ []` by `hW_ne`!
          -- Then `FairF2_W` + `w_backstop_trigger` forces MinorGC or MajorGC -> contradiction!
          exfalso
          have hex_empty : ∃ t' ≥ t_star, (tr.state t').sOld = [] :=
            Classical.byContradiction fun hno =>
              hnever_empty fun t ht hnil => hno ⟨t, ht, hnil⟩
          obtain ⟨t', ht', hsOld_nil⟩ := hex_empty
          have hall_empty : ∀ m, (tr.state (t' + m)).sOld = [] := by
            intro m
            induction m with
            | zero => exact hsOld_nil
            | succ m ih =>
              have heq : t' + (m + 1) = t' + m + 1 := by omega
              rw [heq]
              exact tr.sOld_empty_no_gc (t' + m) (hno_major _ (by omega)) (hno_minor _ (by omega)) ih
          have hall_wonly : ∀ m, tr.isMajor (t' + m) = false ∧ tr.isMinor (t' + m) = false ∧
              (tr.state (t' + m)).sOld = [] ∧ (tr.state (t' + m)).sNew ≠ [] := by
            intro m
            refine ⟨hno_major _ (by omega), hno_minor _ (by omega), hall_empty m, ?_⟩
            rcases hW_ne (t' + m) (by omega) with hn | ho'
            · exact hn
            · exact absurd (hall_empty m) ho'
          let kw : Nat := max 1 (T_backstop (tr.wLiveBase t') - tr.wAllocCtr t')
          have hkw_pos : kw ≥ 1 := Nat.le_max_left ..
          obtain ⟨m, hcyc_m, hcnt_m⟩ :=
            hF2W t' (by omega) (fun j => ⟨(hall_wonly j).1, Or.inl (hall_wonly j).2.2.2⟩) kw hkw_pos
          have ⟨hwctr_eq, hwbase_eq⟩ :=
            decTrace_w_only_suffix_bounds tr t' (m + 1) (fun j _ => hall_wonly j)
          have hge : tr.wAllocCtr (t' + (m + 1)) ≥ T_backstop (tr.wLiveBase (t' + (m + 1))) := by
            rw [hwctr_eq, hwbase_eq, hcnt_m]
            dsimp only [kw]; omega
          have heq_step : t' + (m + 1) = t' + m + 1 := by omega
          rw [heq_step] at hge
          have h0 := hall_wonly m
          have h1 := hall_wonly (m + 1)
          rw [heq_step] at h1
          have hfire := tr.w_backstop_trigger (t' + m) h0.1 h0.2.1 hcyc_m h0.2.2.1 h0.2.2.2
            h1.2.2.1 h1.2.2.2 hge
          rcases hfire with hmin_t | hmaj_t
          · rw [h1.2.1] at hmin_t; cases hmin_t
          · rw [h1.1] at hmaj_t; cases hmaj_t
    -- Step 2: Apply `explicit_k_star_crosses_T_major_AI` + `FairF2_W` (ZERO `(F1)`!) -> contradiction!
    obtain ⟨t1, ht1, hpers_old⟩ := hex_t1
    let L0 := tr.majorLiveBase t1
    let b0 := tr.majorBackoff t1
    let L1 := liveCycCount TG (tr.state t1)
    let ctr1 := (tr.state t1).allocCtr
    obtain ⟨hk_pos, hk_cross⟩ := explicit_k_star_crosses_T_major_AI L0 L1 ctr1 b0
    let k_star := max 1 (max (T_min - ctr1) (max (B_max - ctr1) (max (L0 - ctr1) (2 * L1 + 1))))
    obtain ⟨m, hcyc_m, hcnt_m⟩ := hF2W t1 ht1 (fun j => ⟨(hpers_old j).1, Or.inr (hpers_old j).2⟩) k_star hk_pos
    have ⟨hctr_eq, hbase_eq, hbm_eq, hL_le⟩ :=
      decTrace_major_suffix_bounds tr t1 (m + 1) (fun j _ => hpers_old j)
    have hL_le' : liveCycCount TG (tr.state (t1 + (m + 1))) ≤ L1 + k_star := by
      rw [← hcnt_m]; exact hL_le
    have hctr_ge : (tr.state (t1 + (m + 1))).allocCtr ≥
        T_major_AI (tr.majorLiveBase (t1 + (m + 1)))
          (liveCycCount TG (tr.state (t1 + (m + 1))))
          (tr.majorBackoff (t1 + (m + 1))) := by
      rw [hctr_eq, hbase_eq, hbm_eq, hcnt_m]
      exact hk_cross _ hL_le'
    have heq_step : t1 + (m + 1) = t1 + m + 1 := by omega
    rw [heq_step] at hctr_ge
    have hmaj_fires : tr.isMajor (t1 + m + 1) = true :=
      tr.major_trigger_AI (t1 + m) (hpers_old m).1 hcyc_m (hpers_old m).2
        (heq_step ▸ (hpers_old (m + 1)).2) hctr_ge
    have hmaj_false : tr.isMajor (t1 + m + 1) = false := hno_major _ (by omega)
    rw [hmaj_false] at hmaj_fires; cases hmaj_fires

/-- **Theorem 3B-AI Disjunctive Form (`Unreachable → ◇(Reclaimed ∨ WeakResurrected)`, Audit A2 / 5.12)**:
    Under `FairF2_W` ALONE (zero `(F1)`, zero `(F3)`), every **initially strongly unreachable** ARC
    object `o ∈ U(σ_{t_0})` (`hU0 : SafeState.Unreachable TG (tr.state t0) o`) is eventually either
    automatically reclaimed (`o ∉ liveIds`) or weakly resurrected (`WeakResurrected`, re-entering
    `Reach_heap` via `WeakUpgrade` of an unreachable ancestor in `U_o`, including `x = o`). -/
theorem theorem_3B_AI_reclaimed_or_weak_resurrected {TG : TypeGraph} (tr : DecoupledGenTrace TG)
    {t0 : Nat} {o : ObjId}
    (hU0 : SafeState.Unreachable TG (tr.state t0) o)
    (ho_arc : ∀ t ≥ t0, o ∈ (tr.state t).liveIds → (tr.state t).isArc o = true)
    (hF2W : FairF2_W tr t0) :
    ∃ t2 ≥ t0, o ∉ (tr.state t2).liveIds ∨ WeakResurrected TG tr.state t0 t2 o := by
  by_cases hres : ∃ t ≥ t0, o ∈ (tr.state t).liveIds ∧ SafeState.Reach_heap TG (tr.state t) o
  · obtain ⟨t, ht, _, hr⟩ := hres
    exact exists_reclaimed_or_first_weak_resurrection tr.state hU0 ho_arc
      tr.reentry_only_via_weakUpgrade ht hr
  · have hpers : ∀ t ≥ t0, o ∈ (tr.state t).liveIds → SafeState.Unreachable TG (tr.state t) o :=
      fun t ht hlive => ⟨ho_arc t ht hlive, fun hr => hres ⟨t, ht, hlive, hr⟩⟩
    obtain ⟨t2, ht2, hrecl⟩ := theorem_3B_AI_automatic_liveness tr hpers hF2W
    exact ⟨t2, ht2, Or.inl hrecl⟩

/-! ### 5.8.1 Theorem 5.12 Counterexample Regressions (Permanent Root & Ancestor `WeakUpgrade`) -/

/-- Permanently rooted single-object state (`r = 0`, `roots 0 = 1`, `W = ∅`, zero weak handles)
    matching `kit/traces.py:61-63` and Audit p. 4. -/
def ce512_rootedState : SafeState where
  liveIds := [0]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 1, false, fun s => if s = 0 ∨ s = 1 then some Val.null else none, false, false⟩
    else none
  heap_dom := fun o => by by_cases h : o = 0 <;> simp [h]
  roots := fun o => if o = 0 then 1 else 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := []
  sNew_nodup := by decide
  sOld := []
  sOld_nodup := by decide
  allocCtr := 0

private theorem ce512_rootedState_edges : (ce512_rootedState.G_heap dir4bTG).edges = [] := by
  decide

theorem ce512_rootedState_wf : WF dir4bTG ce512_rootedState := by
  have hin0 : inDeg (ce512_rootedState.G_heap dir4bTG) 0 = 0 := by
    unfold inDeg; rw [ce512_rootedState_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce512_rootedState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs : s = 0 ∨ s = 1 <;> simp [dir4bTG, hs]
      · simp [ce512_rootedState, h0] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce512_rootedState, ite_true, Option.some.injEq] at hr; subst hr
        change 1 = inDeg _ 0 + 1; omega
      · simp [ce512_rootedState, h0] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce512_rootedState, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · simp [ce512_rootedState, h0] at hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce512_rootedState, ite_true, Option.some.injEq] at hr; subst hr; decide
      · simp [ce512_rootedState, h0] at hr
    i3_root_closure := fun o ho => by
      by_cases h0 : o = 0
      · subst h0; decide
      · simp [ce512_rootedState, h0] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce512_rootedState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs : s = 0 ∨ s = 1 <;> simp [hs] at hval
      · simp [ce512_rootedState, h0] at hr
    i3_weak_closure := fun _ _ h => by simp [ce512_rootedState] at h
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce512_rootedState, ite_true, Option.some.injEq] at hr; subst hr
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · simp [ce512_rootedState, h0] at hr
    i4_disjoint := fun _ ⟨h, _⟩ => by cases h
    i4_subset_cyc := fun _ hw => by rcases hw with h | h <;> cases h
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce512_rootedState, ite_true, Option.some.injEq] at hr; subst hr
        simp [SafeState.witnesses, ce512_rootedState]
      · simp [ce512_rootedState, h0] at hr
    i5_dfvs := fun v hcyc => by
      have hE : (inducedSubgraph (ce512_rootedState.G_heap dir4bTG)
          (fun x => ¬ ce512_rootedState.witnesses x)).edges = [] := by decide
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
    i6_prim_leaf_closure := fun e he => by rw [ce512_rootedState_edges] at he; cases he
    i6_type_graph := fun e he => by rw [ce512_rootedState_edges] at he; cases he
  }

/-- Infinite scalar-stutter trace retaining rooted `r = 0` with `W = ∅` forever (`FairF2_W` vacuous). -/
def ce512_rootedTrace : DecoupledGenTrace dir4bTG where
  state := fun _ => ce512_rootedState
  wf := fun _ => ce512_rootedState_wf
  isCycAlloc := fun _ => false
  isMajor := fun _ => false
  isMinor := fun _ => false
  majorLiveBase := fun _ => 1
  majorBackoff := fun _ => T_min
  wAllocCtr := fun _ => 0
  wLiveBase := fun _ => 1
  major_reclaims_all := fun _ hm => by cases hm
  liveCyc_step := fun _ _ => by simp
  major_epoch_step_nonempty := fun _ _ hne => absurd rfl hne
  major_trigger_AI := fun _ _ hc => by cases hc
  w_only_step := fun _ _ _ _ hne => absurd rfl hne
  w_backstop_trigger := fun _ _ _ hc => by cases hc
  sOld_empty_no_gc := fun _ _ _ _ => rfl
  persistent_sOld_sticky := fun t0 o hpers halways => by
    exfalso
    have hU := hpers t0 (Nat.le_refl _) (halways t0 (Nat.le_refl _))
    have ho0 : o = 0 := by
      have hm := halways t0 (Nat.le_refl _)
      simp only [ce512_rootedState, List.mem_cons, List.not_mem_nil, or_false] at hm
      exact hm
    subst ho0
    exact hU.2 ⟨by decide, 0, by simp [SafeState.rootSupp, ce512_rootedState], Reach.refl 0⟩
  reentry_only_via_weakUpgrade := fun _ o hU hreach => absurd hreach hU.2

/-- **Theorem 5.12 Last-Clause Regression (`ce512_permanent_root_neither_reclaimed_nor_weak_resurrected`)**:
    On `ce512_rootedTrace`, the permanently rooted ARC object `r = 0` satisfies `WF`, `ho_arc`,
    `W = ∅`, and `FairF2_W` (vacuously), yet is NEVER reclaimed and NEVER weakly resurrected —
    demonstrating sharpness of the added `SafeState.Unreachable TG (tr.state t0) o` premise! -/
theorem ce512_permanent_root_neither_reclaimed_nor_weak_resurrected :
    WF dir4bTG ce512_rootedState ∧
    (∀ t, 0 ∈ (ce512_rootedTrace.state t).liveIds ∧ (ce512_rootedTrace.state t).isArc 0 = true) ∧
    (∀ t, (ce512_rootedTrace.state t).sNew = [] ∧ (ce512_rootedTrace.state t).sOld = []) ∧
    FairF2_W ce512_rootedTrace 0 ∧
    ¬ SafeState.Unreachable dir4bTG (ce512_rootedTrace.state 0) 0 ∧
    (∀ t2, 0 ∈ (ce512_rootedTrace.state t2).liveIds ∧
      ¬ WeakResurrected dir4bTG ce512_rootedTrace.state 0 t2 0) := by
  have hreach0 : SafeState.Reach_heap dir4bTG ce512_rootedState 0 :=
    ⟨by decide, 0, by simp [SafeState.rootSupp, ce512_rootedState], Reach.refl 0⟩
  have hnotU0 : ¬ SafeState.Unreachable dir4bTG ce512_rootedState 0 := fun hU => hU.2 hreach0
  refine ⟨ce512_rootedState_wf,
    fun _ => ⟨by simp [ce512_rootedTrace, ce512_rootedState], by simp [ce512_rootedTrace, ce512_rootedState, SafeState.isArc]⟩,
    fun _ => ⟨rfl, rfl⟩,
    ?_, hnotU0, fun _ => ⟨by simp [ce512_rootedTrace, ce512_rootedState], fun hwr => hnotU0 hwr.1⟩⟩
  intro t1 _ hall
  rcases (hall 0).2 with hne | hne <;> exact absurd rfl hne

/-- Unreachable 2-node state `0 -> 0, 0 -> 1, 1 -> 1` where ONLY ancestor `0` has a weak handle
    (`cb = 0`), while descendant `1` has `hasWeak = false` and zero weak control blocks targeting it. -/
def ce512_ancestorWeakState : SafeState where
  liveIds := [0, 1]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 1, false, fun s => if s = 0 then some (Val.ptr 0) else if s = 1 then some (Val.ptr 1) else none, true, true⟩
    else if o = 1 then some ⟨0, 2, false, fun s => if s = 0 then some (Val.ptr 1) else if s = 1 then some Val.null else none, false, true⟩
    else none
  heap_dom := fun o => by
    by_cases h0 : o = 0
    · subst h0; simp
    · by_cases h1 : o = 1
      · subst h1; simp
      · simp [h0, h1]
  roots := fun _ => 0
  weakIds := [0]
  weakIds_nodup := by decide
  weakCB := fun cb => if cb = 0 then some ⟨some 0, 1⟩ else none
  weakCB_dom := fun cb => by by_cases h : cb = 0 <;> simp [h]
  sNew := [0, 1]
  sNew_nodup := by decide
  sOld := []
  sOld_nodup := by decide
  allocCtr := 0

private theorem ce512_ancestorWeakState_edges :
    (ce512_ancestorWeakState.G_heap dir4bTG).edges = [⟨0, 0, 0⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩] := by
  decide

theorem ce512_ancestorWeakState_wf : WF dir4bTG ce512_ancestorWeakState := by
  have hin0 : inDeg (ce512_ancestorWeakState.G_heap dir4bTG) 0 = 1 := by
    unfold inDeg; rw [ce512_ancestorWeakState_edges]; decide
  have hin1 : inDeg (ce512_ancestorWeakState.G_heap dir4bTG) 1 = 2 := by
    unfold inDeg; rw [ce512_ancestorWeakState_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce512_ancestorWeakState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp [dir4bTG]
        · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
      · by_cases h1 : o = 1
        · subst h1; simp only [ce512_ancestorWeakState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp [dir4bTG]
          · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
        · simp [ce512_ancestorWeakState, h0, h1] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce512_ancestorWeakState, ite_true, Option.some.injEq] at hr; subst hr
        change 1 = inDeg _ 0 + 0; omega
      · by_cases h1 : o = 1
        · subst h1; simp only [ce512_ancestorWeakState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          change 2 = inDeg _ 1 + 0; omega
        · simp [ce512_ancestorWeakState, h0, h1] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce512_ancestorWeakState, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · by_cases h1 : o = 1
        · subst h1; simp only [ce512_ancestorWeakState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
        · simp [ce512_ancestorWeakState, h0, h1] at hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce512_ancestorWeakState, ite_true, Option.some.injEq] at hr; subst hr; decide
      · by_cases h1 : o = 1
        · subst h1; simp only [ce512_ancestorWeakState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; decide
        · simp [ce512_ancestorWeakState, h0, h1] at hr
    i3_root_closure := fun _ ho => by simp [ce512_ancestorWeakState] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce512_ancestorWeakState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
        · by_cases hs1 : s = 1
          · subst hs1; simp only [show (1 : SlotId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · simp [hs0, hs1] at hval
      · by_cases h1 : o = 1
        · subst h1; simp only [ce512_ancestorWeakState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
        · simp [ce512_ancestorWeakState, h0, h1] at hr
    i3_weak_closure := fun cb wr hcb => by
      by_cases hc : cb = 0
      · subst hc; simp only [ce512_ancestorWeakState, ite_true, Option.some.injEq] at hcb; subst hcb
        refine ⟨by decide, fun o ho => ?_⟩
        cases ho; decide
      · simp [ce512_ancestorWeakState, hc] at hcb
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce512_ancestorWeakState, ite_true, Option.some.injEq] at hr; subst hr
        simp only [true_iff]
        refine ⟨0, ⟨some 0, 1⟩, rfl, rfl, fun c' wr' hc' _ => ?_⟩
        by_cases h : c' = 0
        · exact h
        · simp [ce512_ancestorWeakState, h] at hc'
      · by_cases h1 : o = 1
        · subst h1; simp only [ce512_ancestorWeakState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          simp only [Bool.false_eq_true, false_iff]
          rintro ⟨cb, wr, hcb, htar, _⟩
          by_cases hc : cb = 0
          · subst hc; simp only [ce512_ancestorWeakState, ite_true, Option.some.injEq] at hcb; subst hcb; cases htar
          · simp [ce512_ancestorWeakState, hc] at hcb
        · simp [ce512_ancestorWeakState, h0, h1] at hr
    i4_disjoint := fun _ ⟨_, h⟩ => by cases h
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h
      · simp only [ce512_ancestorWeakState, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> decide
      · cases h
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce512_ancestorWeakState, ite_true, Option.some.injEq] at hr; subst hr
        simp [SafeState.witnesses, ce512_ancestorWeakState]
      · by_cases h1 : o = 1
        · subst h1; simp only [ce512_ancestorWeakState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          simp [SafeState.witnesses, ce512_ancestorWeakState]
        · simp [ce512_ancestorWeakState, h0, h1] at hr
    i5_dfvs := fun v hcyc => by
      have hE : (inducedSubgraph (ce512_ancestorWeakState.G_heap dir4bTG)
          (fun x => ¬ ce512_ancestorWeakState.witnesses x)).edges = [] := by decide
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
    i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
      rw [ce512_ancestorWeakState_edges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simp only [ce512_ancestorWeakState, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
      · simp only [ce512_ancestorWeakState, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
      · simp only [ce512_ancestorWeakState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      rw [ce512_ancestorWeakState_edges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simp only [ce512_ancestorWeakState, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce512_ancestorWeakState, ite_true, show (1 : ObjId) ≠ 0 by decide, ite_false, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce512_ancestorWeakState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }

/-- **Ancestor `WeakUpgrade` Regression (`ce512_ancestor_weakUpgrade_resurrects_descendant`)**:
    Descendant `1` has NO weak handle (`∀ cb wr, weakCB cb = some wr → wr.target ≠ some 1`), yet
    upgrading its unreachable ancestor `0 ∈ U_1` resurrects `1` into `Reach_heap` (`WeakUpgradeAncestorStep`). -/
theorem ce512_ancestor_weakUpgrade_resurrects_descendant :
    let σ' := execWeakUpgrade ce512_ancestorWeakState 0
    WF dir4bTG ce512_ancestorWeakState ∧
    SafeState.Unreachable dir4bTG ce512_ancestorWeakState 1 ∧
    (∀ cb wr, ce512_ancestorWeakState.weakCB cb = some wr → wr.target ≠ some 1) ∧
    WeakUpgradeAncestorStep dir4bTG ce512_ancestorWeakState σ' 1 ∧
    SafeState.Reach_heap dir4bTG σ' 1 := by
  intro σ'
  have hU0 : SafeState.Unreachable dir4bTG ce512_ancestorWeakState 0 := by
    refine ⟨by decide, fun ⟨_, r0, hr0, _⟩ => ?_⟩
    simp [SafeState.rootSupp, ce512_ancestorWeakState] at hr0
  have hU1 : SafeState.Unreachable dir4bTG ce512_ancestorWeakState 1 := by
    refine ⟨by decide, fun ⟨_, r0, hr0, _⟩ => ?_⟩
    simp [SafeState.rootSupp, ce512_ancestorWeakState] at hr0
  have hno_wk1 : ∀ cb wr, ce512_ancestorWeakState.weakCB cb = some wr → wr.target ≠ some 1 := by
    intro cb wr hcb
    by_cases h : cb = 0
    · subst h; simp only [ce512_ancestorWeakState, ite_true, Option.some.injEq] at hcb; subst hcb; decide
    · simp [ce512_ancestorWeakState, h] at hcb
  have hstep : WeakUpgradeAncestorStep dir4bTG ce512_ancestorWeakState σ' 1 := by
    refine ⟨hU1, 0, by decide, 0, 1, rfl, hU0, ?_, rfl⟩
    exact Reach.single ⟨⟨0, 1, 1⟩, by rw [ce512_ancestorWeakState_edges]; decide, rfl, rfl⟩
  exact ⟨ce512_ancestorWeakState_wf, hU1, hno_wk1, hstep, weakUpgradeAncestorStep_implies_reach hstep⟩

/-! ### 5.8.2 Tightened Theorem 5.10 (Direct `|S_old|` Independence, Trigger Equality, & `N = 2^20` Indirect Minor-Feedback Counterexample) -/

/-- Boolean Major-GC trigger predicate under `T_major_AI`: depends ONLY on `sOld ≠ []`,
    `allocCtr`, `L_base`, `L`, and `bMaj` — ZERO direct dependence on `|S_old|`. -/
def aiMajorTriggerPred (sOldNonEmpty : Bool) (allocCtr L_base L bMaj : Nat) : Bool :=
  sOldNonEmpty && decide (allocCtr ≥ T_major_AI L_base L bMaj)

/-- **Theorem 5.10(1) (Zero Direct `|S_old|` Dependence of `T_major_AI`, Audit A3)**:
    For fixed `(L_base, L, b_maj)` and `allocCtr`, `T_major_AI` has zero direct dependence on
    `|S_old|`: any two states with equal `liveCycCount`, equal `allocCtr`, and matching non-emptiness
    `sOld ≠ []` yield bit-identical Major-trigger decisions regardless of how much `|S_old|` shrinks. -/
theorem theorem_5_10_T_major_AI_no_direct_sOld_dependence {TG : TypeGraph}
    (σ₁ σ₂ : SafeState) (L_base bMaj : Nat)
    (hL : liveCycCount TG σ₁ = liveCycCount TG σ₂)
    (hctr : σ₁.allocCtr = σ₂.allocCtr)
    (hne : σ₁.sOld ≠ [] ↔ σ₂.sOld ≠ []) :
    aiMajorTriggerPred (!σ₁.sOld.isEmpty) σ₁.allocCtr L_base (liveCycCount TG σ₁) bMaj =
    aiMajorTriggerPred (!σ₂.sOld.isEmpty) σ₂.allocCtr L_base (liveCycCount TG σ₂) bMaj := by
  unfold aiMajorTriggerPred
  have hemp : (!σ₁.sOld.isEmpty) = (!σ₂.sOld.isEmpty) := by
    cases h1 : σ₁.sOld <;> cases h2 : σ₂.sOld <;> simp [h1, h2] at hne ⊢
  rw [hemp, hL, hctr]

private theorem liveCycCount_eq_of_sound_complete {TG : TypeGraph} {σ σ₁ σ₂ : SafeState}
    (hs₁ : MultiRoundSoundSpec TG σ σ₁) (hs₂ : MultiRoundSoundSpec TG σ σ₂)
    (hU₁ : ∀ o, ¬ SafeState.Unreachable TG σ₁ o) (hU₂ : ∀ o, ¬ SafeState.Unreachable TG σ₂ o) :
    liveCycCount TG σ₁ = liveCycCount TG σ₂ := by
  have hchar : ∀ (σ' : SafeState), MultiRoundSoundSpec TG σ σ' →
      (∀ o, ¬ SafeState.Unreachable TG σ' o) →
      ∀ o, o ∈ σ'.liveIds ↔ o ∈ σ.liveIds ∧ (SafeState.Reach_heap TG σ o ∨ σ.isArc o = false) := by
    intro σ' hs' hU' o
    constructor
    · intro ho'
      refine ⟨hs'.sub.1 o ho', ?_⟩
      by_cases harc : σ.isArc o = true
      · exact Or.inl (Classical.byContradiction fun hnr => hU' o ((hs'.unreach_iff o).mpr ⟨⟨harc, hnr⟩, ho'⟩))
      · exact Or.inr (Bool.eq_false_iff.mpr harc)
    · rintro ⟨ho0, hr | himm⟩
      · exact hs'.reach_sub_live o hr
      · exact hs'.immortal_survives o ho0 himm
  have hlive : ∀ o, o ∈ σ₁.liveIds ↔ o ∈ σ₂.liveIds := fun o =>
    (hchar σ₁ hs₁ hU₁ o).trans (hchar σ₂ hs₂ hU₂ o).symm
  have hcyc : ∀ o, o ∈ σ₁.liveIds → σ₁.isCycObj TG o = σ₂.isCycObj TG o := by
    intro o ho1
    have ho2 : o ∈ σ₂.liveIds := (hlive o).mp ho1
    have hs1 : (σ₁.heap o).isSome := (σ₁.heap_dom o).mpr ho1
    have hs2 : (σ₂.heap o).isSome := (σ₂.heap_dom o).mpr ho2
    cases hr1 : σ₁.heap o with
    | none => simp [hr1] at hs1
    | some r1 =>
      cases hr2 : σ₂.heap o with
      | none => simp [hr2] at hs2
      | some r2 =>
        obtain ⟨r0, hr0, hty1, _, _, _⟩ := hs₁.surv_pres o ho1 r1 hr1
        obtain ⟨r0', hr0', hty2, _, _, _⟩ := hs₂.surv_pres o ho2 r2 hr2
        rw [hr0] at hr0'; cases hr0'
        simp [SafeState.isCycObj, hr1, hr2, hty1, hty2]
  unfold liveCycCount
  apply list_filter_length_eq_of_perm_mem
    (list_nodup_filter σ₁.liveIds_nodup _)
    (list_nodup_filter σ₂.liveIds_nodup _)
  intro o
  simp only [List.mem_filter]
  constructor
  · rintro ⟨h1, hc1⟩; exact ⟨(hlive o).mp h1, (hcyc o h1).symm.trans hc1⟩
  · rintro ⟨h2, hc2⟩
    have h1 : o ∈ σ₁.liveIds := (hlive o).mpr h2
    exact ⟨h1, (hcyc o h1).trans hc2⟩

/-- Across ANY two admissible survivor operators `U₁, U₂` (including Base SSCC vs Major-GC DFS-FVS),
    full-drain, wide CSR, and narrow CSR Major GCs all produce identical surviving `liveCycCount` (`L_base`). -/
theorem majorGC_same_liveCycCount_across_operators {TG : TypeGraph}
    (U₁ U₂ : SurvivorOperator TG) (f₁ f₂ : Bool) {σ : SafeState} (hwf : WF TG σ) :
    liveCycCount TG (majorGC TG U₁ σ).1 = liveCycCount TG (majorGC TG U₂ σ).1 ∧
    liveCycCount TG (dirtySeedMajorGC TG U₁ σ).1 = liveCycCount TG (dirtySeedMajorGC TG U₂ σ).1 ∧
    liveCycCount TG (dirtySeedMajorGCNarrow TG U₁ f₁ σ).1 =
      liveCycCount TG (dirtySeedMajorGCNarrow TG U₂ f₂ σ).1 :=
  ⟨liveCycCount_eq_of_sound_complete (theorem_2_majorGC_sound U₁ hwf) (theorem_2_majorGC_sound U₂ hwf)
      (theorem_3A_majorGC_complete U₁ hwf).2.1 (theorem_3A_majorGC_complete U₂ hwf).2.1,
   liveCycCount_eq_of_sound_complete (theorem_2_dirtySeedMajorGC_sound U₁ hwf) (theorem_2_dirtySeedMajorGC_sound U₂ hwf)
      (theorem_3C_dirtySeedMajorGC_refinement U₁ hwf).2.1 (theorem_3C_dirtySeedMajorGC_refinement U₂ hwf).2.1,
   liveCycCount_eq_of_sound_complete (theorem_4B_dirtySeedMajorGCNarrow_sound U₁ f₁ hwf)
      (theorem_4B_dirtySeedMajorGCNarrow_sound U₂ f₂ hwf)
      (theorem_4B_narrowDirtySeedMajorGC_refinement U₁ f₁ hwf).2.1
      (theorem_4B_narrowDirtySeedMajorGC_refinement U₂ f₂ hwf).2.1⟩

/-- Exact deterministic Major-trigger & allocation-counter transition contract for `DecoupledGenTrace`. -/
structure ExactAIMajorSchedule {TG : TypeGraph} (tr : DecoupledGenTrace TG) : Prop where
  allocCtr_zero_after_major : ∀ t, tr.isMajor t = true → (tr.state (t + 1)).allocCtr = 0
  allocCtr_zero_when_sOld_empty : ∀ t, (tr.state t).sOld = [] → (tr.state t).allocCtr = 0
  allocCtr_step_from_empty : ∀ t, tr.isMajor t = false →
    (tr.state t).sOld = [] → (tr.state (t + 1)).sOld ≠ [] →
    (tr.state (t + 1)).allocCtr = 0
  major_iff : ∀ t, tr.isMajor (t + 1) = true ↔
    tr.isMajor t = false ∧ tr.isCycAlloc t = true ∧
    (tr.state t).sOld ≠ [] ∧ (tr.state (t + 1)).sOld ≠ [] ∧
    (tr.state (t + 1)).allocCtr ≥
      T_major_AI (tr.majorLiveBase (t + 1)) (liveCycCount TG (tr.state (t + 1))) (tr.majorBackoff (t + 1))

private theorem decCycAllocCount_eq_of_same_allocs {TG : TypeGraph}
    (tr₁ tr₂ : DecoupledGenTrace TG) (halloc : ∀ t, tr₁.isCycAlloc t = tr₂.isCycAlloc t) :
    ∀ t1 m, decCycAllocCount tr₁ t1 m = decCycAllocCount tr₂ t1 m := by
  intro t1 m
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold decCycAllocCount
    rw [ih, halloc (t1 + m)]

/-- **Theorem 5.10(2) (Cross-Variant `alloc_idx` Equality Under Exogenous Unified Schedule OR
    Identical Trigger-Input Trajectory, Audit A3)**:
    Given two traces `tr₁, tr₂` (e.g., Base SSCC vs Major-GC DFS-FVS) sharing the same cycle-capable
    allocation stream `∀ t, tr₁.isCycAlloc t = tr₂.isCycAlloc t`:
    - **(Exogenous Unified Schedule)**: if `∀ t, tr₁.isMajor t = tr₂.isMajor t`, then every Major GC
      fires at the exact same cumulative allocation index `decCycAllocCount tr₁ 0 t = decCycAllocCount tr₂ 0 t`;
    - **(Identical Trigger-Input Trajectory)**: under `ExactAIMajorSchedule`, if `(L, L_base, b_maj)`
      and `sOld ≠ []` agree at every step (with NO equality requirement on `|S_old|`) and initial
      `(allocCtr 0, isMajor 0)` agree, then `allocCtr`, `isMajor`, and every Major GC's cumulative
      `alloc_idx` are bit-identical across all `t`! -/
theorem theorem_5_10_cross_variant_major_index_equality {TG : TypeGraph}
    (tr₁ tr₂ : DecoupledGenTrace TG) (halloc : ∀ t, tr₁.isCycAlloc t = tr₂.isCycAlloc t) :
    ((∀ t, tr₁.isMajor t = tr₂.isMajor t) →
      ∀ t, tr₁.isMajor t = tr₂.isMajor t ∧ decCycAllocCount tr₁ 0 t = decCycAllocCount tr₂ 0 t) ∧
    (ExactAIMajorSchedule tr₁ → ExactAIMajorSchedule tr₂ →
      (tr₁.state 0).allocCtr = (tr₂.state 0).allocCtr →
      tr₁.isMajor 0 = tr₂.isMajor 0 →
      (∀ t, liveCycCount TG (tr₁.state t) = liveCycCount TG (tr₂.state t) ∧
            tr₁.majorLiveBase t = tr₂.majorLiveBase t ∧
            tr₁.majorBackoff t = tr₂.majorBackoff t ∧
            ((tr₁.state t).sOld ≠ [] ↔ (tr₂.state t).sOld ≠ [])) →
      ∀ t, (tr₁.state t).allocCtr = (tr₂.state t).allocCtr ∧
           tr₁.isMajor t = tr₂.isMajor t ∧
           decCycAllocCount tr₁ 0 t = decCycAllocCount tr₂ 0 t) := by
  refine ⟨fun hmaj t => ⟨hmaj t, decCycAllocCount_eq_of_same_allocs tr₁ tr₂ halloc 0 t⟩, ?_⟩
  intro hex₁ hex₂ hctr0 hmaj0 htraj
  have hind : ∀ t, (tr₁.state t).allocCtr = (tr₂.state t).allocCtr ∧ tr₁.isMajor t = tr₂.isMajor t := by
    intro t
    induction t with
    | zero => exact ⟨hctr0, hmaj0⟩
    | succ t ih =>
      have ⟨hctr_t, hmaj_t⟩ := ih
      have hctr_next : (tr₁.state (t + 1)).allocCtr = (tr₂.state (t + 1)).allocCtr := by
        cases hm : tr₁.isMajor t with
        | true =>
          have hm2 : tr₂.isMajor t = true := hmaj_t.symm.trans hm
          rw [hex₁.allocCtr_zero_after_major t hm, hex₂.allocCtr_zero_after_major t hm2]
        | false =>
          have hm2 : tr₂.isMajor t = false := hmaj_t.symm.trans hm
          by_cases hne_next : (tr₁.state (t + 1)).sOld = []
          · have hne_next2 : (tr₂.state (t + 1)).sOld = [] :=
              Classical.byContradiction fun h => ((htraj (t + 1)).2.2.2.mpr h) hne_next
            rw [hex₁.allocCtr_zero_when_sOld_empty (t + 1) hne_next,
                hex₂.allocCtr_zero_when_sOld_empty (t + 1) hne_next2]
          · have hne_next2 : (tr₂.state (t + 1)).sOld ≠ [] := (htraj (t + 1)).2.2.2.mp hne_next
            by_cases hne_cur : (tr₁.state t).sOld = []
            · have hne_cur2 : (tr₂.state t).sOld = [] :=
                Classical.byContradiction fun h => ((htraj t).2.2.2.mpr h) hne_cur
              rw [hex₁.allocCtr_step_from_empty t hm hne_cur hne_next,
                  hex₂.allocCtr_step_from_empty t hm2 hne_cur2 hne_next2]
            · have hne_cur2 : (tr₂.state t).sOld ≠ [] := (htraj t).2.2.2.mp hne_cur
              have h1 := (tr₁.major_epoch_step_nonempty t hm hne_cur hne_next).1
              have h2 := (tr₂.major_epoch_step_nonempty t hm2 hne_cur2 hne_next2).1
              rw [h1, h2, hctr_t, halloc t]
      have hmaj_next : tr₁.isMajor (t + 1) = tr₂.isMajor (t + 1) := by
        apply Bool.eq_iff_iff.mpr
        rw [hex₁.major_iff t, hex₂.major_iff t, hmaj_t, halloc t, hctr_next,
          (htraj (t + 1)).1, (htraj (t + 1)).2.1, (htraj (t + 1)).2.2.1]
        exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr (htraj t).2.2.2
          (and_congr (htraj (t + 1)).2.2.2 Iff.rfl)))
      exact ⟨hctr_next, hmaj_next⟩
  intro t
  exact ⟨(hind t).1, (hind t).2, decCycAllocCount_eq_of_same_allocs tr₁ tr₂ halloc 0 t⟩

/-! #### Concrete 2-Cycle Pair Mechanism + `N = 2^20` Indirect Minor-Feedback Counterexample (`kit/traces.py:46-60`) -/

/-- Single 2-cycle graph `0 <-> 1` (`slot 0`). -/
def ce510_pairGraph : MultiGraph ObjId SlotId where
  verts := [0, 1]
  edges := [⟨0, 0, 1⟩, ⟨1, 0, 0⟩]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

/-- SCC decomposition of `ce510_pairGraph`: one non-trivial SCC `{0, 1}`. -/
def ce510_pairSCC : SCCDecomp ce510_pairGraph where
  sccId := fun _ => 0
  isNonTrivial := fun _ => true
  sccIds := [0]
  sccIds_nodup := by decide
  scc_mem_ids := fun _ _ => by decide
  scc_spec := by
    intro u hu v hv
    have h01 : Adj ce510_pairGraph 0 1 := ⟨⟨0, 0, 1⟩, by decide, rfl, rfl⟩
    have h10 : Adj ce510_pairGraph 1 0 := ⟨⟨1, 0, 0⟩, by decide, rfl, rfl⟩
    simp only [ce510_pairGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨fun _ => ⟨Reach.refl 0, Reach.refl 0⟩, fun _ => rfl⟩
    · exact ⟨fun _ => ⟨Reach.single h01, Reach.single h10⟩, fun _ => rfl⟩
    · exact ⟨fun _ => ⟨Reach.single h10, Reach.single h01⟩, fun _ => rfl⟩
    · exact ⟨fun _ => ⟨Reach.refl 1, Reach.refl 1⟩, fun _ => rfl⟩
  nonTrivial_spec := by
    intro v hv
    have h01 : Adj ce510_pairGraph 0 1 := ⟨⟨0, 0, 1⟩, by decide, rfl, rfl⟩
    have h10 : Adj ce510_pairGraph 1 0 := ⟨⟨1, 0, 0⟩, by decide, rfl, rfl⟩
    simp only [ce510_pairGraph, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨fun _ => ReachPlus.step h01 (ReachPlus.single h10), fun _ => rfl⟩
    · exact ⟨fun _ => ReachPlus.step h10 (ReachPlus.single h01), fun _ => rfl⟩

/-- 3-color DFS forest on `ce510_pairGraph` (start at `0`, tree edge `0 -> 1`, back-edge `1 -> 0`
    targeting `0`, yielding `F_tgt = {0}`). -/
def ce510_pairDFS : DFSForest ce510_pairGraph where
  disc v := if v = 0 then 1 else 2
  finish v := if v = 0 then 4 else 3
  isBackEdge e := e = ⟨1, 0, 0⟩
  decBackEdge e := inferInstanceAs (Decidable (e = ⟨1, 0, 0⟩))
  valid_interval := by
    intro v hv
    simp only [ce510_pairGraph, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> decide
  finish_inj := by
    intro u hu v hv heq
    simp only [ce510_pairGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp at heq ⊢
  backEdge_ancestor := by
    intro e _ hback
    subst hback
    exact Reach.single ⟨⟨0, 0, 1⟩, by decide, rfl, rfl⟩
  edge_color_trichotomy := by
    intro e he
    simp only [ce510_pairGraph, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Or.inl ⟨by decide, by decide, by decide⟩
    · exact Or.inr (Or.inr ⟨by decide, by decide, rfl⟩)

/-- Per-2-cycle post-Major witness count gap: Base retains `2` endpoints while DFS-FVS retains `1`. -/
theorem ce510_pair_compression_gap :
    let W_both : ObjId → Prop := fun v => v = 0 ∨ v = 1
    card ce510_pairGraph (baseSurvivors ce510_pairSCC W_both) = 2 ∧
    card ce510_pairGraph (dfsFvsSurvivors ce510_pairSCC ce510_pairDFS W_both) = 1 := by
  intro W_both
  have hbase : card ce510_pairGraph (baseSurvivors ce510_pairSCC W_both) =
      card ce510_pairGraph (fun v => v = 0 ∨ v = 1) :=
    cardIn_congr fun v hv => by
      simp only [ce510_pairGraph, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> simp [baseSurvivors, ce510_pairSCC, ce510_pairGraph, W_both]
  have hf_cnt : card ce510_pairGraph (fun v => ce510_pairSCC.sccId v = 0 ∧ ce510_pairDFS.backEdgeTargets v) = 1 := by
    have hc : card ce510_pairGraph (fun v => ce510_pairSCC.sccId v = 0 ∧ ce510_pairDFS.backEdgeTargets v) =
        card ce510_pairGraph (fun v => v = 0) :=
      cardIn_congr fun v _ => by
        constructor
        · rintro ⟨_, e, _, rfl, rfl⟩; rfl
        · rintro rfl; exact ⟨rfl, ⟨1, 0, 0⟩, by decide, rfl, rfl⟩
    rw [hc]; decide
  have hw_cnt : card ce510_pairGraph (fun v => ce510_pairSCC.sccId v = 0 ∧ W_both v) = 2 := by
    have hc : card ce510_pairGraph (fun v => ce510_pairSCC.sccId v = 0 ∧ W_both v) =
        card ce510_pairGraph (fun v => v = 0 ∨ v = 1) :=
      cardIn_congr fun v _ => by simp [ce510_pairSCC, W_both]
    rw [hc]; decide
  have huse0 : useDfsOnScc ce510_pairSCC ce510_pairDFS W_both 0 = true := by
    unfold useDfsOnScc; rw [hf_cnt, hw_cnt]; decide
  have hfvs : card ce510_pairGraph (dfsFvsSurvivors ce510_pairSCC ce510_pairDFS W_both) =
      card ce510_pairGraph (fun v => v = 0) :=
    cardIn_congr fun v hv => by
      unfold dfsFvsSurvivors
      have hscc : ce510_pairSCC.sccId v = 0 := rfl
      have hnt : ce510_pairSCC.isNonTrivial 0 = true := rfl
      rw [hscc, hnt, huse0]
      simp only [hv, true_and, ite_true]
      constructor
      · rintro ⟨e, _, rfl, rfl⟩; rfl
      · rintro rfl; exact ⟨⟨1, 0, 0⟩, by decide, rfl, rfl⟩
  rw [hbase, hfvs]
  exact ⟨by decide, by decide⟩

/-- Post-Major rooted 2-cycle pair under Base (`sOld = [0, 1]`) vs DFS-FVS (`sOld = [0]`). -/
def ce510_postMajor_pair (fvsCompressed : Bool) : SafeState where
  liveIds := [0, 1]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 2, false, fun s => if s = 0 then some (Val.ptr 1) else if s = 1 then some Val.null else none, false, true⟩
    else if o = 1 then some ⟨0, 2, false, fun s => if s = 0 then some (Val.ptr 0) else if s = 1 then some Val.null else none, false, !fvsCompressed⟩
    else none
  heap_dom := fun o => by
    by_cases h0 : o = 0
    · subst h0; simp
    · by_cases h1 : o = 1
      · subst h1; simp
      · simp [h0, h1]
  roots := fun o => if o = 0 ∨ o = 1 then 1 else 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := []
  sNew_nodup := by decide
  sOld := if fvsCompressed then [0] else [0, 1]
  sOld_nodup := by cases fvsCompressed <;> decide
  allocCtr := 0

/-- Same parallel-slot barrier writes (`0.(1) ← 1`, `1.(1) ← 0`) + root drops (`drop 0`, `drop 1`)
    applied identically to Base vs FVS post-Major pairs: Base accumulates `sNew = []` (`0` per pair)
    while FVS accumulates `sNew = [1]` (`1` per pair), and `MinorGC` directly reclaims the unrooted
    FVS pair (`0, 1 ∉ liveIds'`)! -/
theorem ce510_pair_parallel_write_and_minor_divergence :
    let stepPair := fun σ =>
      let σ1 := execStoreCopy dir4bTG σ 0 1 (Val.ptr 1) .barrier
      let σ2 := execStoreCopy dir4bTG σ1 1 1 (Val.ptr 0) .barrier
      let σ3 := execDropRoot dir4bTG σ2 0
      execDropRoot dir4bTG σ3 1
    let σBase := stepPair (ce510_postMajor_pair false)
    let σFvs := stepPair (ce510_postMajor_pair true)
    σBase.sNew = [] ∧
    σBase.sOld = [0, 1] ∧
    σBase.liveIds = [0, 1] ∧
    σFvs.sNew = [1] ∧
    σFvs.sOld = [0] ∧
    σFvs.liveIds = [0, 1] ∧
    (∀ o, σFvs.roots o = 0) ∧
    (0 ∉ (minorGC dir4bTG (baseSurvivorOp dir4bTG) σFvs).1.liveIds ∧
     1 ∉ (minorGC dir4bTG (baseSurvivorOp dir4bTG) σFvs).1.liveIds) := by
  intro stepPair σBase σFvs
  have hB_sNew : σBase.sNew = [] := by decide
  have hB_sOld : σBase.sOld = [0, 1] := by decide
  have hB_live : σBase.liveIds = [0, 1] := by decide
  have hF_sNew : σFvs.sNew = [1] := by decide
  have hF_sOld : σFvs.sOld = [0] := by decide
  have hF_live : σFvs.liveIds = [0, 1] := by decide
  -- Verify `WF dir4bTG σFvs` by checking `ce510_postMajor_pair true` is `WF` and stepping through!
  have hF_edges : (σFvs.G_heap dir4bTG).edges = [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 0⟩, ⟨1, 1, 0⟩] := by decide
  have hF_roots : ∀ o, σFvs.roots o = 0 := by
    intro o
    have hcr_roots : ∀ f s q p pp fr, (cascadeReleaseFuel dir4bTG f s q p pp fr).1.roots = s.roots := by
      intro f; induction f with
      | zero => intros; rfl
      | succ f ih =>
        intro s q p pp fr; cases q with
        | nil => rfl
        | cons z rest =>
          dsimp only [cascadeReleaseFuel]; rw [ih]; unfold cascadeStep
          cases s.heap z with
          | none => rfl
          | some rz => by_cases h : rz.rc > 1 <;> simp [h, SafeState.setRc, SafeState.updateObj, SafeState.deleteObj]
    have hdrop : ∀ s z, (execDropRoot dir4bTG s z).roots = (s.decRoot z).roots := by
      intro s z; unfold execDropRoot
      by_cases ha : (s.decRoot z).isArc z = true
      · simp only [ha, ite_true]; exact hcr_roots _ _ _ _ _ _
      · simp only [ha, Bool.false_eq_true, ite_false]
    have hcopy : ∀ s u sl y, (execStoreCopy dir4bTG s u sl y .barrier).roots = s.roots := by
      intro s u sl y
      have h5 : ∀ (s' : SafeState) u' y', (micro5_witnessBarrier dir4bTG s' u' y' .barrier).roots = s'.roots := by
        intro s' u' y'; unfold micro5_witnessBarrier; cases y' with
        | null => rfl | scalar => rfl
        | ptr _ =>
          dsimp only
          by_cases hc : s'.isCycObj dir4bTG u' = true
          · simp only [hc, ite_true]; unfold SafeState.recordWitness; split <;> rfl
          · simp only [hc, Bool.false_eq_true, ite_false]
      have h4 : ∀ (s' : SafeState) zo, (micro4_releaseOld dir4bTG s' zo).roots = s'.roots := by
        intro s' zo; unfold micro4_releaseOld; cases zo with
        | none => rfl
        | some v =>
          cases v with
          | null => rfl | scalar => rfl
          | ptr z =>
            dsimp only
            by_cases ha : s'.isArc z = true
            · simp only [ha, ite_true]; exact hcr_roots _ _ _ _ _ _
            · simp only [ha, Bool.false_eq_true, ite_false]
      have h3 : ∀ (s' : SafeState) u' sl' y', (micro3_overwrite s' u' sl' y').roots = s'.roots := fun _ _ _ _ => rfl
      have h1 : ∀ (s' : SafeState) y', (micro1_copy s' y').roots = s'.roots := by
        intro s' y'; unfold micro1_copy; cases y' with
        | null => rfl | scalar => rfl
        | ptr v =>
          dsimp only
          cases s'.heap v with
          | none => rfl
          | some rv => dsimp only; cases rv.immortal <;> rfl
      unfold execStoreCopy; dsimp only; rw [h5, h4, h3, h1]
    dsimp only [σFvs, stepPair]
    rw [hdrop, SafeState.decRoot, hdrop, SafeState.decRoot, hcopy, hcopy]
    by_cases h1 : o = 1
    · subst h1; simp [ce510_postMajor_pair]
    · by_cases h0 : o = 0
      · subst h0; simp [ce510_postMajor_pair]
      · simp [ce510_postMajor_pair, h0, h1]
  have hpm_edges : ((ce510_postMajor_pair true).G_heap dir4bTG).edges = [⟨0, 0, 1⟩, ⟨1, 0, 0⟩] := by decide
  have hpm_wf : WF dir4bTG (ce510_postMajor_pair true) := by
    have hin0 : inDeg ((ce510_postMajor_pair true).G_heap dir4bTG) 0 = 1 := by unfold inDeg; rw [hpm_edges]; decide
    have hin1 : inDeg ((ce510_postMajor_pair true).G_heap dir4bTG) 1 = 1 := by unfold inDeg; rw [hpm_edges]; decide
    exact {
      slots_dom := fun o r hr s => by
        by_cases h0 : o = 0
        · subst h0; simp only [ce510_postMajor_pair, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp [dir4bTG]
          · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
        · by_cases h1 : o = 1
          · subst h1; simp only [ce510_postMajor_pair, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
            by_cases hs0 : s = 0
            · subst hs0; simp [dir4bTG]
            · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
          · simp [ce510_postMajor_pair, h0, h1] at hr
      i1_arc_accounting := fun o r hr _ => by
        by_cases h0 : o = 0
        · subst h0; simp only [ce510_postMajor_pair, ite_true, Option.some.injEq] at hr; subst hr; change 2 = inDeg _ 0 + 1; omega
        · by_cases h1 : o = 1
          · subst h1; simp only [ce510_postMajor_pair, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; change 2 = inDeg _ 1 + 1; omega
          · simp [ce510_postMajor_pair, h0, h1] at hr
      i1_immortal := fun o r hr himm => by
        by_cases h0 : o = 0
        · subst h0; simp only [ce510_postMajor_pair, ite_true, Option.some.injEq] at hr; subst hr; cases himm
        · by_cases h1 : o = 1
          · subst h1; simp only [ce510_postMajor_pair, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
          · simp [ce510_postMajor_pair, h0, h1] at hr
      i2_live_pos := fun o r hr => by
        by_cases h0 : o = 0
        · subst h0; simp only [ce510_postMajor_pair, ite_true, Option.some.injEq] at hr; subst hr; decide
        · by_cases h1 : o = 1
          · subst h1; simp only [ce510_postMajor_pair, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; decide
          · simp [ce510_postMajor_pair, h0, h1] at hr
      i3_root_closure := fun o ho => by
        by_cases h01 : o = 0 ∨ o = 1
        · rcases h01 with rfl | rfl <;> decide
        · simp [ce510_postMajor_pair, h01] at ho
      i3_heap_closure := fun o r s v hr _ hval => by
        by_cases h0 : o = 0
        · subst h0; simp only [ce510_postMajor_pair, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
        · by_cases h1 : o = 1
          · subst h1; simp only [ce510_postMajor_pair, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
            by_cases hs0 : s = 0
            · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
            · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
          · simp [ce510_postMajor_pair, h0, h1] at hr
      i3_weak_closure := fun _ _ h => by simp [ce510_postMajor_pair] at h
      i3_weak_unique := fun o r hr => by
        by_cases h0 : o = 0
        · subst h0; simp only [ce510_postMajor_pair, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
        · by_cases h1 : o = 1
          · subst h1; simp only [ce510_postMajor_pair, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
          · simp [ce510_postMajor_pair, h0, h1] at hr
      i4_disjoint := fun _ ⟨h, _⟩ => by cases h
      i4_subset_cyc := fun o hw => by
        rcases hw with h | h
        · cases h
        · simp only [ce510_postMajor_pair, ite_true, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; decide
      i4_header_bit := fun o r hr => by
        by_cases h0 : o = 0
        · subst h0; simp only [ce510_postMajor_pair, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, ce510_postMajor_pair]
        · by_cases h1 : o = 1
          · subst h1; simp only [ce510_postMajor_pair, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp [SafeState.witnesses, ce510_postMajor_pair]
          · simp [ce510_postMajor_pair, h0, h1] at hr
      i5_dfvs := fun v hcyc => by
        have hE : (inducedSubgraph ((ce510_postMajor_pair true).G_heap dir4bTG)
            (fun x => ¬ (ce510_postMajor_pair true).witnesses x)).edges = [] := by decide
        cases hcyc with
        | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
        | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
      i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
        rw [hpm_edges] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · simp only [ce510_postMajor_pair, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
        · simp only [ce510_postMajor_pair, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
      i6_type_graph := fun e he ru rv hru hrv _ => by
        rw [hpm_edges] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · simp only [ce510_postMajor_pair, ite_true, show (1 : ObjId) ≠ 0 by decide, ite_false, Option.some.injEq] at hru hrv; subst hru; subst hrv
          exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
        · simp only [ce510_postMajor_pair, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
          exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
    }
  have ⟨r0_0, hr0_0⟩ : ∃ r, (ce510_postMajor_pair true).heap 0 = some r := by
    cases h : (ce510_postMajor_pair true).heap 0 with
    | none => simp [ce510_postMajor_pair] at h
    | some r => exact ⟨r, rfl⟩
  have hr0_ty : r0_0.ty = 0 := by
    have h : ((ce510_postMajor_pair true).heap 0).map ObjRecord.ty = some 0 := by decide
    rw [hr0_0] at h; simpa using h
  let σ_s1 := execStoreCopy dir4bTG (ce510_postMajor_pair true) 0 1 (Val.ptr 1) .barrier
  have hwf1 : WF dir4bTG σ_s1 :=
    (storeCopy_barrier_preserves_wf hpm_wf (u := 0) (ru := r0_0) (s := 1) (y := Val.ptr 1)
      hr0_0 (by rw [hr0_ty]; decide) (fun v hv => by cases hv; decide)
      (fun ru v rv hru hv hrv => by
        cases hv
        simp only [ce510_postMajor_pair, ite_true, show (1 : ObjId) ≠ 0 by decide, ite_false, Option.some.injEq] at hru hrv
        subst hru; subst hrv
        exact ⟨fun hp => by simp [dir4bTG] at hp, fun _ => ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩⟩)
      (receiverExternalRootAnchor_of_direct_root (by decide) (by decide))
      (fun _ _ => by decide)).1
  have ⟨r1_1, hr1_1⟩ : ∃ r, σ_s1.heap 1 = some r := by
    have hne := (σ_s1.heap_dom 1).mpr (by decide)
    cases h : σ_s1.heap 1 with
    | none => simp [h] at hne
    | some r => exact ⟨r, rfl⟩
  have hr1_ty : r1_1.ty = 0 := by
    have h : (σ_s1.heap 1).map ObjRecord.ty = some 0 := by decide
    rw [hr1_1] at h; simpa using h
  have hwf2 : WF dir4bTG (execStoreCopy dir4bTG σ_s1 1 1 (Val.ptr 0) .barrier) :=
    (storeCopy_barrier_preserves_wf hwf1 (u := 1) (ru := r1_1) (s := 1) (y := Val.ptr 0)
      hr1_1 (by rw [hr1_ty]; decide) (fun v hv => by cases hv; decide)
      (fun ru v rv hru hv hrv => by
        cases hv
        have hty1 : ru.ty = 0 := by
          have h : (σ_s1.heap 1).map ObjRecord.ty = some 0 := by decide
          rw [hru] at h; simpa using h
        have hty0 : rv.ty = 0 := by
          have h : (σ_s1.heap 0).map ObjRecord.ty = some 0 := by decide
          rw [hrv] at h; simpa using h
        rw [hty1, hty0]
        exact ⟨fun hp => by simp [dir4bTG] at hp, fun _ => ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩⟩)
      (receiverExternalRootAnchor_of_direct_root (by decide) (by decide))
      (fun _ _ => by decide)).1
  have hwf3_s : StructuralWF dir4bTG (execDropRoot dir4bTG (execStoreCopy dir4bTG σ_s1 1 1 (Val.ptr 0) .barrier) 0) :=
    theorem_1_arc_preservation hwf2.toStructural (MutatorStep.dropRoot (by decide))
  have hF_s : StructuralWF dir4bTG σFvs :=
    theorem_1_arc_preservation hwf3_s (MutatorStep.dropRoot (by decide))
  have hF_dfvs : IsDFVS (σFvs.G_heap dir4bTG) σFvs.witnesses := by
    intro v hcyc
    have hE : (inducedSubgraph (σFvs.G_heap dir4bTG) (fun x => ¬ σFvs.witnesses x)).edges = [] := by decide
    cases hcyc with
    | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
    | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
  have hF_wf : WF dir4bTG σFvs := hF_s.toWF hF_dfvs
  have hF_U0 : SafeState.Unreachable dir4bTG σFvs 0 :=
    ⟨by decide, fun ⟨_, r0, hr0, _⟩ => by unfold SafeState.rootSupp at hr0; have := hF_roots r0; omega⟩
  have hF_U1 : SafeState.Unreachable dir4bTG σFvs 1 :=
    ⟨by decide, fun ⟨_, r0, hr0, _⟩ => by unfold SafeState.rootSupp at hr0; have := hF_roots r0; omega⟩
  letI : DecidablePred (SafeState.Unreachable dir4bTG σFvs) := decPred _
  have h01_GU : Adj (inducedSubgraph (σFvs.G_heap dir4bTG) (SafeState.Unreachable dir4bTG σFvs)) 0 1 :=
    ⟨⟨0, 0, 1⟩, mem_inducedSubgraph_edges.mpr ⟨by rw [hF_edges]; decide, hF_U0, hF_U1⟩, rfl, rfl⟩
  have h10_GU : Adj (inducedSubgraph (σFvs.G_heap dir4bTG) (SafeState.Unreachable dir4bTG σFvs)) 1 0 :=
    ⟨⟨1, 0, 0⟩, mem_inducedSubgraph_edges.mpr ⟨by rw [hF_edges]; decide, hF_U1, hF_U0⟩, rfl, rfl⟩
  have hsame01 : SameSCC (inducedSubgraph (σFvs.G_heap dir4bTG) (SafeState.Unreachable dir4bTG σFvs)) 0 1 :=
    ⟨Reach.single h01_GU, Reach.single h10_GU⟩
  have hsrc0 : InSourceSCC (σFvs.G_heap dir4bTG) (SafeState.Unreachable dir4bTG σFvs) 0 := by
    refine ⟨mem_inducedSubgraph_verts.mpr ⟨by change 0 ∈ σFvs.liveIds; rw [hF_live]; decide, hF_U0⟩, fun x hx => ?_⟩
    have hx01 : x = 0 ∨ x = 1 := by
      cases hx with
      | refl => exact Or.inl rfl
      | step hadj _ =>
        have hmem : x ∈ σFvs.liveIds := (mem_inducedSubgraph_verts.mp hadj.src_mem).1
        rw [hF_live] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; exact hmem
    rcases hx01 with rfl | rfl
    · exact Reach.refl 0
    · exact Reach.single h01_GU
  have hrecl := (minorGC_reclaims_sNew_seeded_sourceSCC (baseSurvivorOp dir4bTG) hF_wf hsrc0
    ⟨1, hsame01, by rw [hF_sNew]; decide⟩).1
  exact ⟨hB_sNew, hB_sOld, hB_live, hF_sNew, hF_sOld, hF_live, hF_roots,
    hrecl 0 ⟨Reach.refl 0, Reach.refl 0⟩, hrecl 1 hsame01⟩

/-- **Theorem 5.10 Counterexample (`ce510_indirect_minor_feedback_divergence`, `kit/traces.py:46-60`)**:
    With `N = B_max = 2^20 = 1,048,576` disconnected rooted 2-cycles (`L_base = 2N = 2,097,152`):
    1. For EVERY `b_min : Nat`, `T_minor_AI (2 * N) b_min = N`; parallel unproved writes + root drops
       on the first `N - 1` pairs yield `sNew_base = 0 < N ≤ N = sNew_fvs`, so ONLY FVS triggers
       Minor GC, reclaiming `N - 1` unrooted pairs and dropping `L` from `2N` to `2` (keeping the
       last rooted pair so `S_old ≠ []`);
    2. Over subsequent rooted non-writing cycle-capable allocations `k` (for EVERY `b_maj : Nat`):
       - FVS (`L(k) = 2 + k`) first crosses `T_major_AI` at **EXACTLY `k = 2N = 2,097,152`**;
       - Base (`L(k) = 2N + k`) first crosses `T_major_AI` at **EXACTLY `k = 4N - 2 = 4,194,302`**! -/
theorem ce510_indirect_minor_feedback_divergence (b_min b_maj : Nat) :
    let N := B_max
    let L_base := 2 * N
    let sNew_base := 0
    let sNew_fvs := N
    let L_after_base := 2 * N
    let L_after_fvs := 2
    T_minor_AI (2 * N) b_min = N ∧
    sNew_base < T_minor_AI (2 * N) b_min ∧
    T_minor_AI (2 * N) b_min ≤ sNew_fvs ∧
    (∀ k < 2 * N, k < T_major_AI L_base (L_after_fvs + k) b_maj) ∧
    (2 * N ≥ T_major_AI L_base (L_after_fvs + 2 * N) b_maj) ∧
    2 * N = 2097152 ∧
    (∀ k < 4 * N - 2, k < T_major_AI L_base (L_after_base + k) b_maj) ∧
    (4 * N - 2 ≥ T_major_AI L_base (L_after_base + (4 * N - 2)) b_maj) ∧
    4 * N - 2 = 4194302 := by
  unfold T_minor_AI T_major_AI T_min B_max
  refine ⟨by omega, by omega, by omega,
    fun k hk => by omega, by omega, by omega,
    fun k hk => by omega, by omega, by omega⟩

/-! ### 5.8.3 Explicit Theorem 5.13 DFS-FVS Full Uniform Instantiation (Incl. Refined 5.7 & 5.12) -/

/-- Major-GC collection mode for DFS-FVS instantiation. -/
inductive DfsFvsMajorMode where
  | fullDrain
  | dirtySeedWide
  | dirtySeedNarrow (filterCycOut : Bool)

/-- Execute Major GC with `dfsFvsSurvivorOp TG oracle` in the chosen mode. -/
noncomputable def runDfsFvsMajor (TG : TypeGraph) (oracle : DfsFvsOracle)
    (mode : DfsFvsMajorMode) (σ : SafeState) : SafeState × Nat :=
  match mode with
  | .fullDrain => majorGC TG (dfsFvsSurvivorOp TG oracle) σ
  | .dirtySeedWide => dirtySeedMajorGC TG (dfsFvsSurvivorOp TG oracle) σ
  | .dirtySeedNarrow f => dirtySeedMajorGCNarrow TG (dfsFvsSurvivorOp TG oracle) f σ

/-- Soundness, completeness, height bound, and zero-extra-rescan for `runDfsFvsMajor` across all modes. -/
theorem runDfsFvsMajor_complete_and_sound {TG : TypeGraph} (oracle : DfsFvsOracle)
    (mode : DfsFvsMajorMode) {σ : SafeState} (hwf : WF TG σ) :
    let res := runDfsFvsMajor TG oracle mode σ
    let U := dfsFvsSurvivorOp TG oracle
    WF TG res.1 ∧
    (∀ o, ¬ SafeState.Unreachable TG res.1 o) ∧
    (∀ o, o ∈ res.1.liveIds ↔ o ∈ (majorGC TG U σ).1.liveIds) ∧
    (∀ h, (letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
           CondHeightBounded (σ.G_heap TG) (SafeState.Unreachable TG σ) h) →
      res.2 ≤ h + 1) ∧
    verifyFullRescanGammaCount TG res.1 = 0 := by
  let U := dfsFvsSurvivorOp TG oracle
  cases mode with
  | fullDrain =>
    have h3a := theorem_3A_majorGC_complete U hwf
    refine ⟨h3a.1, h3a.2.1, fun _ => Iff.rfl,
      fun h hb => theorem_3A_majorGC_height_bound U h hwf hb (Nat.le_refl _), ?_⟩
    unfold verifyFullRescanGammaCount
    dsimp only [runDfsFvsMajor]
    let σ' := (majorGC TG U σ).1
    let M := markGrayM TG σ' σ'.witnesses
    letI dM : DecidablePred M := decPred M
    letI dG : DecidablePred (whiteGamma TG σ' M) := decPred _
    exact cardIn_eq_zero_iff.mpr fun w _ hgw =>
      h3a.2.1 w ⟨h3a.1.isCycObj_isArc (markGrayM_subset_cyc hgw.1),
        fun hr => reach_disjoint_gamma h3a.1 hr hgw⟩
  | dirtySeedWide =>
    have h3c := theorem_3C_dirtySeedMajorGC_refinement U hwf
    exact ⟨h3c.1, h3c.2.1, h3c.2.2.1, h3c.2.2.2.2.2.2.2.2, theorem_3C_verify_full_rescan_zero U hwf⟩
  | dirtySeedNarrow f =>
    have h4b := theorem_4B_narrowDirtySeedMajorGC_refinement U f hwf
    exact ⟨h4b.1, h4b.2.1, h4b.2.2.1, h4b.2.2.2.2.2.2.2.2.2, theorem_4B_verify_full_rescan_zero U f hwf⟩

/-- Concrete decoupled generational trace whose Major GC transitions explicitly execute
    `runDfsFvsMajor TG oracle mode` (so `major_reclaims_all` is PROVED from Theorem 5.13 / 3A / 3C / 4B,
    not assumed!). -/
structure DfsFvsDecoupledTrace (TG : TypeGraph) (oracle : DfsFvsOracle) (mode : DfsFvsMajorMode) where
  state : Nat → SafeState
  wf : ∀ t, WF TG (state t)
  isCycAlloc : Nat → Bool
  isMajor : Nat → Bool
  isMinor : Nat → Bool
  majorLiveBase : Nat → Nat
  majorBackoff : Nat → Nat
  wAllocCtr : Nat → Nat
  wLiveBase : Nat → Nat
  /-- Every Major GC step explicitly executes `runDfsFvsMajor TG oracle mode`. -/
  major_step_dfsFvs : ∀ t, isMajor t = true →
    state (t + 1) = (runDfsFvsMajor TG oracle mode (state t)).1
  liveCyc_step : ∀ t, isMajor t = false →
    liveCycCount TG (state (t + 1)) ≤ liveCycCount TG (state t) + if isCycAlloc t then 1 else 0
  major_epoch_step_nonempty : ∀ t, isMajor t = false →
    (state t).sOld ≠ [] → (state (t + 1)).sOld ≠ [] →
    (state (t + 1)).allocCtr = (state t).allocCtr + (if isCycAlloc t then 1 else 0) ∧
    majorLiveBase (t + 1) = majorLiveBase t ∧
    majorBackoff (t + 1) = majorBackoff t
  major_trigger_AI : ∀ t, isMajor t = false → isCycAlloc t = true →
    (state t).sOld ≠ [] → (state (t + 1)).sOld ≠ [] →
    (state (t + 1)).allocCtr ≥
      T_major_AI (majorLiveBase (t + 1)) (liveCycCount TG (state (t + 1))) (majorBackoff (t + 1)) →
    isMajor (t + 1) = true
  w_only_step : ∀ t, isMajor t = false → isMinor t = false →
    (state t).sOld = [] → (state t).sNew ≠ [] →
    (state (t + 1)).sOld = [] → (state (t + 1)).sNew ≠ [] →
    wAllocCtr (t + 1) = wAllocCtr t + (if isCycAlloc t then 1 else 0) ∧
    wLiveBase (t + 1) = wLiveBase t
  w_backstop_trigger : ∀ t, isMajor t = false → isMinor t = false → isCycAlloc t = true →
    (state t).sOld = [] → (state t).sNew ≠ [] →
    (state (t + 1)).sOld = [] → (state (t + 1)).sNew ≠ [] →
    wAllocCtr (t + 1) ≥ T_backstop (wLiveBase (t + 1)) →
    isMinor (t + 1) = true ∨ isMajor (t + 1) = true
  sOld_empty_no_gc : ∀ t, isMajor t = false → isMinor t = false →
    (state t).sOld = [] → (state (t + 1)).sOld = []
  persistent_sOld_sticky : ∀ t0 o,
    (∀ t ≥ t0, o ∈ (state t).liveIds → SafeState.Unreachable TG (state t) o) →
    (∀ t ≥ t0, o ∈ (state t).liveIds) →
    ∃ t_star ≥ t0,
      (∀ t ≥ t_star, (state t).sNew ≠ [] ∨ (state t).sOld ≠ []) ∧
      (∀ t ≥ t_star, isMinor t = true →
        ∀ t' ≥ t + 1, (∀ j, t + 1 ≤ j → j < t' → isMajor j = false) → (state t').sOld ≠ [])
  reentry_only_via_weakUpgrade : ∀ t o,
    SafeState.Unreachable TG (state t) o →
    SafeState.Reach_heap TG (state (t + 1)) o →
    WeakUpgradeAncestorStep TG (state t) (state (t + 1)) o

/-- Lift any `DfsFvsDecoupledTrace` to `DecoupledGenTrace`, proving `major_reclaims_all` directly
    from `runDfsFvsMajor_complete_and_sound`. -/
def DfsFvsDecoupledTrace.toDecoupledGenTrace {TG : TypeGraph} {oracle : DfsFvsOracle}
    {mode : DfsFvsMajorMode} (tr : DfsFvsDecoupledTrace TG oracle mode) : DecoupledGenTrace TG where
  state := tr.state
  wf := tr.wf
  isCycAlloc := tr.isCycAlloc
  isMajor := tr.isMajor
  isMinor := tr.isMinor
  majorLiveBase := tr.majorLiveBase
  majorBackoff := tr.majorBackoff
  wAllocCtr := tr.wAllocCtr
  wLiveBase := tr.wLiveBase
  major_reclaims_all := fun t hm o => by
    rw [tr.major_step_dfsFvs t hm]
    exact (runDfsFvsMajor_complete_and_sound oracle mode (tr.wf t)).2.1 o
  liveCyc_step := tr.liveCyc_step
  major_epoch_step_nonempty := tr.major_epoch_step_nonempty
  major_trigger_AI := tr.major_trigger_AI
  w_only_step := tr.w_only_step
  w_backstop_trigger := tr.w_backstop_trigger
  sOld_empty_no_gc := tr.sOld_empty_no_gc
  persistent_sOld_sticky := tr.persistent_sOld_sticky
  reentry_only_via_weakUpgrade := tr.reentry_only_via_weakUpgrade

/-- **Theorem 5.13 Instantiation of Theorem 5.12 (`theorem_5_13_dfs_fvs_instantiates_5_12`)**:
    For ANY `DfsFvsDecoupledTrace TG oracle mode` (full-drain, wide CSR, or narrow CSR `P_r^{casc}`/`P_r^{casc+}`),
    under `FairF2_W` alone, BOTH clauses of Theorem 5.12 hold:
    1. `theorem_3B_AI_automatic_liveness` for persistently strongly unreachable `o`;
    2. Tightened `theorem_3B_AI_reclaimed_or_weak_resurrected` for any initially unreachable
       `o ∈ U(tr.state t0)` (`Reclaimed ∨ WeakResurrected`). -/
theorem theorem_5_13_dfs_fvs_instantiates_5_12 {TG : TypeGraph} {oracle : DfsFvsOracle}
    {mode : DfsFvsMajorMode} (tr : DfsFvsDecoupledTrace TG oracle mode)
    {t0 : Nat} {o : ObjId} (hF2W : FairF2_W tr.toDecoupledGenTrace t0) :
    ((∀ t ≥ t0, o ∈ (tr.state t).liveIds → SafeState.Unreachable TG (tr.state t) o) →
      ∃ t2 ≥ t0, o ∉ (tr.state t2).liveIds) ∧
    (SafeState.Unreachable TG (tr.state t0) o →
      (∀ t ≥ t0, o ∈ (tr.state t).liveIds → (tr.state t).isArc o = true) →
      ∃ t2 ≥ t0, o ∉ (tr.state t2).liveIds ∨ WeakResurrected TG tr.state t0 t2 o) :=
  ⟨fun hpers => theorem_3B_AI_automatic_liveness tr.toDecoupledGenTrace hpers hF2W,
   fun hU0 ho_arc => theorem_3B_AI_reclaimed_or_weak_resurrected tr.toDecoupledGenTrace hU0 ho_arc hF2W⟩

/-- **Theorem 5.13 Complete Explicit DFS-FVS Uniform Instantiation (`theorem_5_13_dfs_fvs_full_instantiation`)**
    (Audit A3 / p. 5): Machine-proves Major-GC DFS-FVS (`dfsFvsSurvivorOp TG oracle`) instantiation of
    ALL inherited Section 5 theorems:
    - **5.2 (Soundness)**: `MultiRoundSoundSpec` across full-drain, wide CSR, and narrow CSR, plus `minorGC`;
    - **5.4 (Completeness — 3A)**: `WF`, `U = ∅`, exact `V_arc = Reach ∩ V_arc`;
    - **5.5 (Dirty-Seed Refinement — 3C)**: `WF`, `U = ∅`, surviving-heap equivalence, `verifyFullRescanGammaCount = 0`;
    - **5.6 (Termination — 5)**: `≤ |V| + 1` and tight `≤ h + 1` height bound across all modes;
    - **Refined 5.7 (Narrow Dirty-Seed — 4B)**: `WF`, `U = ∅`, surviving-heap equivalence, exact per-round
      white-set formula `Γ = V_cyc \ Reach_{G_cyc}(A_0)`, `verifyFullRescanGammaCount = 0`;
    - **5.9 (Coupled Liveness — 3B)** & **Refined 5.12 (Anti-Inversion Liveness — 3B-AI)**: both
      `automatic_liveness` and tightened `reclaimed_or_weak_resurrected` (requiring `Unreachable (state t0) o`),
      plus non-empty cyclic witness retention (`∃ w, dfsFvsSurvivorOp.select ... w` whenever `G[D]` has a cycle). -/
theorem theorem_5_13_dfs_fvs_full_instantiation {TG : TypeGraph} (oracle : DfsFvsOracle)
    (filterCycOut : Bool) {σ : SafeState} (hwf : WF TG σ) :
    let U := dfsFvsSurvivorOp TG oracle
    -- 5.2 Soundness
    MultiRoundSoundSpec TG σ (majorGC TG U σ).1 ∧
    MultiRoundSoundSpec TG σ (dirtySeedMajorGC TG U σ).1 ∧
    MultiRoundSoundSpec TG σ (dirtySeedMajorGCNarrow TG U filterCycOut σ).1 ∧
    -- 5.4 Completeness (3A) & 5.6 Termination (5)
    (∀ o, ¬ SafeState.Unreachable TG (majorGC TG U σ).1 o) ∧
    (majorGC TG U σ).2 ≤ σ.liveIds.length + 1 ∧
    -- 5.5 Dirty-Seed Refinement (3C)
    (∀ o, ¬ SafeState.Unreachable TG (dirtySeedMajorGC TG U σ).1 o) ∧
    (∀ o, o ∈ (dirtySeedMajorGC TG U σ).1.liveIds ↔ o ∈ (majorGC TG U σ).1.liveIds) ∧
    verifyFullRescanGammaCount TG (dirtySeedMajorGC TG U σ).1 = 0 ∧
    -- Refined 5.7 Narrow Dirty-Seed Refinement (4B) + Exact White-Set Formula
    WF TG (dirtySeedMajorGCNarrow TG U filterCycOut σ).1 ∧
    (∀ o, ¬ SafeState.Unreachable TG (dirtySeedMajorGCNarrow TG U filterCycOut σ).1 o) ∧
    (∀ o, o ∈ (dirtySeedMajorGCNarrow TG U filterCycOut σ).1.liveIds ↔ o ∈ (majorGC TG U σ).1.liveIds) ∧
    verifyFullRescanGammaCount TG (dirtySeedMajorGCNarrow TG U filterCycOut σ).1 = 0 ∧
    (letI : DecidablePred (markGrayM TG σ (roundSeeds TG σ true (fun _ => False))) := decPred _
     ∀ v, whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ true (fun _ => False))) v ↔
       exactSourceGamma TG σ v) ∧
    -- Tight height bound across all modes (5.6 / 5.7)
    (∀ mode h, (letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
                CondHeightBounded (σ.G_heap TG) (SafeState.Unreachable TG σ) h) →
      (runDfsFvsMajor TG oracle mode σ).2 ≤ h + 1) ∧
    -- Non-empty cyclic witness preservation (supporting 5.12 `FairF2_W`)
    (∀ (W0 D S_old1 : ObjId → Prop) [DecidablePred D],
      (∀ v, σ.witnesses v ↔ W0 v ∨ S_old1 v) →
      (∀ v, D v → σ.isCycObj TG v = true) →
      ∀ u, Cyclic (inducedSubgraph (σ.G_heap TG) D) u →
      ∃ w, D w ∧ U.select σ W0 D S_old1 w) ∧
    -- Refined 5.12 (3B-AI) for any DFS-FVS decoupled trace
    (∀ (mode : DfsFvsMajorMode) (tr : DfsFvsDecoupledTrace TG oracle mode) (t0 : Nat) (o : ObjId),
      FairF2_W tr.toDecoupledGenTrace t0 →
      ((∀ t ≥ t0, o ∈ (tr.state t).liveIds → SafeState.Unreachable TG (tr.state t) o) →
        ∃ t2 ≥ t0, o ∉ (tr.state t2).liveIds) ∧
      (SafeState.Unreachable TG (tr.state t0) o →
        (∀ t ≥ t0, o ∈ (tr.state t).liveIds → (tr.state t).isArc o = true) →
        ∃ t2 ≥ t0, o ∉ (tr.state t2).liveIds ∨ WeakResurrected TG tr.state t0 t2 o)) := by
  let U := dfsFvsSurvivorOp TG oracle
  have h2_full := theorem_2_majorGC_sound U hwf
  have h2_csr := theorem_2_dirtySeedMajorGC_sound U hwf
  have h2_nar := theorem_4B_dirtySeedMajorGCNarrow_sound U filterCycOut hwf
  have h3a := theorem_3A_majorGC_complete U hwf
  have h5a := theorem_5_3_majorGC_termination U hwf
  have h3c := theorem_3C_dirtySeedMajorGC_refinement U hwf
  have h4b := theorem_4B_narrowDirtySeedMajorGC_refinement U filterCycOut hwf
  refine ⟨h2_full, h2_csr, h2_nar, h3a.2.1, h5a.1, h3c.2.1, h3c.2.2.1,
    theorem_3C_verify_full_rescan_zero U hwf,
    h4b.1, h4b.2.1, h4b.2.2.1, theorem_4B_verify_full_rescan_zero U filterCycOut hwf,
    (by letI : DecidablePred (markGrayM TG σ (roundSeeds TG σ true (fun _ => False))) := decPred _
        exact theorem_5_7_round0_exact_whiteGamma hwf (fun _ => False)),
    fun mode h hb => (runDfsFvsMajor_complete_and_sound oracle mode hwf).2.2.2.1 h hb,
    ?_, fun mode tr t0 o hF2W => theorem_5_13_dfs_fvs_instantiates_5_12 tr hF2W⟩
  intro W0 D S_old1 _ hpart hD_cyc u hcyc
  letI : DecidablePred (U.select σ W0 D S_old1) := decPred _
  obtain ⟨C, _⟩ := exists_simpleCycle_through_of_cyclic hcyc
  have hdfvs := U.dfvs_D σ W0 D S_old1 hwf hpart hD_cyc
  obtain ⟨w, hwC, hwSel⟩ := (isDFVS_iff_hits_all_simpleCycles _ _).mp hdfvs C
  exact ⟨w, (mem_inducedSubgraph_verts.mp (C.verts_mem_graph hwC)).2, hwSel⟩

end Theorem3B_AntiInversion

/-! ## 5.9 Stage A1.3 — Machine-Checked Source-of-New-Roots Lemma & `S_new`-Only Lazy Backstop Alignment -/

section StageA13SourceOfNewRootsAndBackstop

/-- **Valid Safe-Point Program Step (`ValidProgramStep`, Stage A1.3 / Theorem 5.12)**:
    Every runtime mutator or collector step executable by an R8-checked program — covering:
    - `alloc`, `addRootAnchored` (requiring `SafeState.Reach_heap TG σ o_arg`, ruling out naked
      `AddRoot` resurrection of unreachable cycles), `dropRoot`,
    - `storeCopy` (requiring reachable receiver `u` and reachable pointer payload `v`),
    - `storeMove` (requiring `ReceiverMoveAnchor` and rooted pointer payload `1 ≤ σ.roots v`),
    - `storeMoveNullOrOOB`, `clearSlot`,
    - `weakDowngrade`, `weakUpgrade`, `weakRelease`,
    - `minorGC`, `majorGC`, `dirtySeedMajorGC`, and `narrowDirtySeedMajorGC`. -/
inductive ValidProgramStep (TG : TypeGraph) : SafeState → SafeState → Prop where
  | alloc {σ : SafeState} {o : ObjId} (hfresh : o ∉ σ.liveIds) (t : TypeId) :
      ValidProgramStep TG σ (execAlloc TG σ o hfresh t)
  | addRootAnchored {σ : SafeState} {o_arg : ObjId}
      (hreach : SafeState.Reach_heap TG σ o_arg) :
      ValidProgramStep TG σ (execAddRoot σ o_arg)
  | dropRoot {σ : SafeState} {o : ObjId} (hroot : σ.roots o ≥ 1) :
      ValidProgramStep TG σ (execDropRoot TG σ o)
  | storeCopy {σ : SafeState} {u : ObjId} {ru : ObjRecord} {s : SlotId} {y : Val}
      (π : StoreBarrierPolicy)
      (hu : σ.heap u = some ru) (harc : ru.immortal = false)
      (hs : s ∈ TG.strongSlots ru.ty)
      (hu_reach : SafeState.Reach_heap TG σ u)
      (hy_reach : ∀ v, y = Val.ptr v → SafeState.Reach_heap TG σ v)
      (hty : StoreTypeCompat TG σ u y) :
      ValidProgramStep TG σ (execStoreCopy TG σ u s y π)
  | storeMove {σ : SafeState} {u : ObjId} {ru : ObjRecord} {s : SlotId} {y : Val}
      (π : StoreBarrierPolicy)
      (hu : σ.heap u = some ru) (harc : ru.immortal = false)
      (hs : s ∈ TG.strongSlots ru.ty)
      (hanchor : ReceiverMoveAnchor TG σ u s y)
      (hy_root : ∀ v, y = Val.ptr v → 1 ≤ σ.roots v)
      (hty : StoreTypeCompat TG σ u y) :
      ValidProgramStep TG σ (execStoreMove TG σ u s y π)
  | storeMoveNullOrOOB {σ : SafeState} {y : Val}
      (hy_root : ∀ v, y = Val.ptr v → 1 ≤ σ.roots v) :
      ValidProgramStep TG σ (execStoreMoveNullOrOOB TG σ y)
  | clearSlot {σ : SafeState} {u : ObjId} {ru : ObjRecord} {s : SlotId}
      (hu : σ.heap u = some ru) (harc : ru.immortal = false)
      (hs : s ∈ TG.strongSlots ru.ty)
      (hanchor : ReceiverExternalRootAnchor TG σ u s) :
      ValidProgramStep TG σ (execClearSlot TG σ u s)
  | weakDowngrade {σ : SafeState} {o : ObjId} {cbFresh : WeakId}
      (ho_arc : σ.isArc o = true) (hfresh : cbFresh ∉ σ.weakIds) :
      ValidProgramStep TG σ (execWeakDowngrade σ o cbFresh hfresh)
  | weakUpgrade {σ : SafeState} {cb : WeakId} (hcb : cb ∈ σ.weakIds) :
      ValidProgramStep TG σ (execWeakUpgrade σ cb)
  | weakRelease {σ : SafeState} {cb : WeakId} (hcb : cb ∈ σ.weakIds)
      (hflag : ∀ c wr o r, σ.weakCB c = some wr → wr.target = some o → σ.heap o = some r → r.hasWeak = true) :
      ValidProgramStep TG σ (execWeakRelease σ cb)
  | minorGC {σ : SafeState} (U : SurvivorOperator TG) :
      ValidProgramStep TG σ (minorGC TG U σ).1
  | majorGC {σ : SafeState} (U : SurvivorOperator TG) :
      ValidProgramStep TG σ (majorGC TG U σ).1
  | dirtySeedMajorGC {σ : SafeState} (U : SurvivorOperator TG) :
      ValidProgramStep TG σ (dirtySeedMajorGC TG U σ).1
  | narrowDirtySeedMajorGC {σ : SafeState} (U : SurvivorOperator TG) (filterCycOut : Bool) :
      ValidProgramStep TG σ (dirtySeedMajorGCNarrow TG U filterCycOut σ).1

/-- Core reachability-closure helper: if every root of `σ'` is already root-reachable in `σ`,
    and every heap edge of `σ'` either already existed in `σ` or targets an object already
    root-reachable in `σ`, then `Reach_heap TG σ' x → Reach_heap TG σ x`. -/
private theorem reach_heap_backward_of_anchored_roots_and_edges {TG : TypeGraph} {σ σ' : SafeState}
    (hroots : ∀ r, σ'.rootSupp r → SafeState.Reach_heap TG σ r)
    (hedges : ∀ e ∈ (σ'.G_heap TG).edges,
      e ∈ (σ.G_heap TG).edges ∨ SafeState.Reach_heap TG σ e.dst) :
    ∀ x, SafeState.Reach_heap TG σ' x → SafeState.Reach_heap TG σ x := by
  have hwalk : ∀ a b, Reach (σ'.G_heap TG) a b →
      SafeState.Reach_heap TG σ a → SafeState.Reach_heap TG σ b := by
    intro a b hr
    induction hr with
    | refl => exact id
    | @step p q w hadj _ ih =>
      intro hp
      apply ih
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      rcases hedges e he with he0 | hq_reach
      · obtain ⟨_, r0, hr0, hpath⟩ := hp
        exact ⟨hdst ▸ ((σ.G_heap TG).edges_valid e he0).2, r0, hr0,
          hpath.trans (Reach.single ⟨e, he0, hsrc, hdst⟩)⟩
      · exact hdst ▸ hq_reach
  intro x ⟨_, r, hr, hpath⟩
  exact hwalk r x hpath (hroots r hr)

/-- Helper: `cascadeReleaseFuel` only shrinks `G_heap` and preserves `roots`. -/
private theorem cascadeReleaseFuel_sub_and_roots (TG : TypeGraph) :
    ∀ fuel (σ : SafeState) (Q popped : List ObjId) (pops frees : Nat),
      IsSubgraph ((cascadeReleaseFuel TG fuel σ Q popped pops frees).1.G_heap TG) (σ.G_heap TG) ∧
      (cascadeReleaseFuel TG fuel σ Q popped pops frees).1.roots = σ.roots := by
  intro fuel
  induction fuel with
  | zero => intros; exact ⟨⟨fun _ h => h, fun _ h => h⟩, rfl⟩
  | succ fuel ih =>
    intro σ Q popped pops frees
    cases Q with
    | nil => exact ⟨⟨fun _ h => h, fun _ h => h⟩, rfl⟩
    | cons z rest =>
      dsimp only [cascadeReleaseFuel]
      have ⟨hsub_rec, hroots_rec⟩ := ih (cascadeStep TG σ z rest).1 (cascadeStep TG σ z rest).2.1
        (z :: popped) (pops + 1) (if (cascadeStep TG σ z rest).2.2 then frees + 1 else frees)
      have hstep : IsSubgraph ((cascadeStep TG σ z rest).1.G_heap TG) (σ.G_heap TG) ∧
          (cascadeStep TG σ z rest).1.roots = σ.roots := by
        unfold cascadeStep
        cases hrz : σ.heap z with
        | none => exact ⟨⟨fun _ h => h, fun _ h => h⟩, rfl⟩
        | some rz =>
          by_cases hgt : rz.rc > 1
          · simp only [hgt, ite_true]
            exact ⟨⟨fun _ h => h, fun e he => (SafeState.setRc_G_heap_edges TG σ z (rz.rc - 1) e).mp he⟩, rfl⟩
          · simp only [hgt, ite_false]
            exact ⟨SafeState.deleteObj_isSubgraph TG σ z, rfl⟩
      exact ⟨⟨fun v hv => hstep.1.1 v (hsub_rec.1 v hv),
              fun e he => hstep.1.2 e (hsub_rec.2 e he)⟩,
             hroots_rec.trans hstep.2⟩

/-- Helper: `micro4_releaseOld` produces a subgraph of `σ3` with identical `roots`. -/
private theorem micro4_sub_and_roots (TG : TypeGraph) (σ3 : SafeState) (zOld : Option Val) :
    IsSubgraph ((micro4_releaseOld TG σ3 zOld).G_heap TG) (σ3.G_heap TG) ∧
    (micro4_releaseOld TG σ3 zOld).roots = σ3.roots := by
  unfold micro4_releaseOld
  cases zOld with
  | none => exact ⟨⟨fun _ h => h, fun _ h => h⟩, rfl⟩
  | some val =>
    cases val with
    | null => exact ⟨⟨fun _ h => h, fun _ h => h⟩, rfl⟩
    | scalar => exact ⟨⟨fun _ h => h, fun _ h => h⟩, rfl⟩
    | ptr z =>
      dsimp only
      split
      · exact cascadeReleaseFuel_sub_and_roots TG ([z].length + (σ3.G_heap TG).edges.length) σ3 [z] [] 0 0
      · exact ⟨⟨fun _ h => h, fun _ h => h⟩, rfl⟩

/-- Helper: `micro5_witnessBarrier` preserves `G_heap` edges and `roots`. -/
private theorem micro5_edges_and_roots (TG : TypeGraph) (σ4 : SafeState) (u : ObjId) (y : Val)
    (π : StoreBarrierPolicy) :
    (∀ e, e ∈ ((micro5_witnessBarrier TG σ4 u y π).G_heap TG).edges ↔ e ∈ (σ4.G_heap TG).edges) ∧
    (micro5_witnessBarrier TG σ4 u y π).roots = σ4.roots := by
  unfold micro5_witnessBarrier
  cases π with
  | elide => exact ⟨fun _ => Iff.rfl, rfl⟩
  | barrier =>
    cases y with
    | null => exact ⟨fun _ => Iff.rfl, rfl⟩
    | scalar => exact ⟨fun _ => Iff.rfl, rfl⟩
    | ptr _ =>
      dsimp only
      split
      · unfold SafeState.recordWitness
        split
        · exact ⟨fun _ => Iff.rfl, rfl⟩
        · refine ⟨fun e => ?_, rfl⟩
          simp only [SafeState.G_heap, SafeState.mem_heapEdges_iff, SafeState.updateObj]
          by_cases hsrc : e.src = u
          · subst hsrc; simp only [ite_true]; cases σ4.heap e.src <;> simp
          · simp [hsrc]
      · exact ⟨fun _ => Iff.rfl, rfl⟩

/-- Helper: `execDropRoot` produces a subgraph of `σ` with `rootSupp` contained in `σ.rootSupp`. -/
private theorem execDropRoot_sub_and_rootSupp (TG : TypeGraph) (σ : SafeState) (o : ObjId) :
    IsSubgraph ((execDropRoot TG σ o).G_heap TG) (σ.G_heap TG) ∧
    ∀ r, (execDropRoot TG σ o).rootSupp r → σ.rootSupp r := by
  have hdec_root : ∀ r, (σ.decRoot o).rootSupp r → σ.rootSupp r := by
    intro r hr
    unfold SafeState.rootSupp at hr ⊢
    unfold SafeState.decRoot at hr
    by_cases hro : r = o
    · subst hro; simp only [ite_true] at hr; omega
    · simp only [hro, ite_false] at hr; exact hr
  unfold execDropRoot
  dsimp only
  split
  · have ⟨hsub, hroots⟩ := cascadeReleaseFuel_sub_and_roots TG
      ([o].length + ((σ.decRoot o).G_heap TG).edges.length) (σ.decRoot o) [o] [] 0 0
    refine ⟨hsub, fun r hr => hdec_root r ?_⟩
    unfold SafeState.rootSupp at hr ⊢; rw [← hroots]; exact hr
  · exact ⟨⟨fun _ h => h, fun _ h => h⟩, hdec_root⟩

/-- **A1.3 Machine-Checked Source-of-New-Roots Lemma (`source_of_new_roots_lemma`)**:
    For ANY well-formed state `σ` (`WF TG σ`), ANY valid program or GC step
    `ValidProgramStep TG σ σ'`, and ANY strongly unreachable ARC object `o ∈ U(σ)`:
    if `o` becomes strongly root-reachable in `σ'` (`SafeState.Reach_heap TG σ' o`), then the step
    **MUST** be a `WeakUpgrade` targeting an unreachable ancestor `x ∈ U_o(σ)` (including `x = o`),
    i.e. `WeakUpgradeAncestorStep TG σ σ' o`!
    This machine-checks the `reentry_only_via_weakUpgrade` premise of Theorem 5.12 (`3B-AI`) and
    Theorem 3B directly from operational semantics (ruling out naked `AddRoot` resurrection). -/
theorem source_of_new_roots_lemma {TG : TypeGraph} {σ σ' : SafeState}
    (hwf : WF TG σ) (hstep : ValidProgramStep TG σ σ')
    {o : ObjId} (hU : SafeState.Unreachable TG σ o)
    (hreach' : SafeState.Reach_heap TG σ' o) :
    WeakUpgradeAncestorStep TG σ σ' o := by
  have ho_live : o ∈ σ.liveIds := SafeState.isArc_mem_liveIds hU.1
  have hroot_reach : ∀ r, σ.rootSupp r → SafeState.Reach_heap TG σ r :=
    fun r hr => ⟨hwf.i3_root_closure r hr, r, hr, Reach.refl r⟩
  cases hstep with
  | @alloc o_new hfresh t =>
    exfalso
    have hE_alloc : ∀ e, e ∈ ((execAlloc TG σ o_new hfresh t).G_heap TG).edges →
        e ∈ (σ.G_heap TG).edges ∧ e.src ≠ o_new := by
      intro e he
      obtain ⟨r, hr, hs_slot, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he
      simp only [execAlloc] at hr
      by_cases hsrc : e.src = o_new
      · subst hsrc; simp only [ite_true, Option.some.injEq] at hr; subst hr
        simp [hs_slot] at hval
      · simp only [hsrc, ite_false] at hr
        exact ⟨SafeState.mem_heapEdges_iff.mpr
          ⟨r, hr, hs_slot, hval, hwf.i3_heap_closure e.src r e.slot e.dst hr hs_slot hval⟩, hsrc⟩
    obtain ⟨_, r, hr', hpath⟩ := hreach'
    by_cases hreq : r = o_new
    · subst hreq
      cases hpath with
      | refl => exact hfresh ho_live
      | step hadj _ =>
        obtain ⟨e, he, hsrc, _⟩ := hadj
        exact (hE_alloc e he).2 hsrc
    · have hr0 : σ.rootSupp r := by
        unfold SafeState.rootSupp at hr' ⊢
        simpa [execAlloc, hreq] using hr'
      exact hU.2 ⟨ho_live, r, hr0, hpath.mono fun e he => (hE_alloc e he).1⟩
  | @addRootAnchored o_arg harg_reach =>
    exfalso
    obtain ⟨_, hroots, hedges⟩ := execAddRoot_basic TG σ o_arg
    apply hU.2
    refine reach_heap_backward_of_anchored_roots_and_edges ?_ (fun e he => Or.inl ((hedges e).mp he)) o hreach'
    intro r hr'
    unfold SafeState.rootSupp at hr'
    rw [hroots r] at hr'
    by_cases hro : r = o_arg
    · subst hro; exact harg_reach
    · simp only [hro, ite_false] at hr'; exact hroot_reach r hr'
  | @dropRoot o_d _ =>
    exfalso
    have ⟨hsub, hsupp⟩ := execDropRoot_sub_and_rootSupp TG σ o_d
    exact hU.2 (reach_heap_backward_of_anchored_roots_and_edges
      (fun r hr => hroot_reach r (hsupp r hr)) (fun e he => Or.inl (hsub.2 e he)) o hreach')
  | @storeCopy u ru s y π hu _ hs _ hy_reach _ =>
    exfalso
    let σ1 := micro1_copy σ y
    let zOld := micro2_loadOld σ1 u s
    let σ3 := micro3_overwrite σ1 u s y
    let σ4 := micro4_releaseOld TG σ3 zOld
    have h1_roots : σ1.roots = σ.roots := by
      unfold σ1 micro1_copy
      cases y with
      | null => rfl | scalar => rfl
      | ptr v => dsimp only; cases σ.heap v with | none => rfl | some rv => cases h : rv.immortal <;> simp [h, SafeState.setRc, SafeState.updateObj]
    have h1_edges : ∀ e, e ∈ (σ1.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
      intro e; unfold σ1 micro1_copy
      cases y with
      | null => exact Iff.rfl | scalar => exact Iff.rfl
      | ptr v =>
        dsimp only
        cases σ.heap v with
        | none => exact Iff.rfl
        | some rv =>
          cases h : rv.immortal with
          | false => simp only [h, Bool.false_eq_true, ite_false]; exact SafeState.setRc_G_heap_edges TG σ v (rv.rc + 1) e
          | true => simp only [h, ite_true]
    have hu1 : ∃ ru1, σ1.heap u = some ru1 ∧ ru1.ty = ru.ty := by
      unfold σ1 micro1_copy
      cases y with
      | null => exact ⟨ru, hu, rfl⟩ | scalar => exact ⟨ru, hu, rfl⟩
      | ptr v =>
        dsimp only
        cases σ.heap v with
        | none => exact ⟨ru, hu, rfl⟩
        | some rv =>
          cases h : rv.immortal with
          | true => simp only [h, ite_true]; exact ⟨ru, hu, rfl⟩
          | false =>
            simp only [h, Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj]
            by_cases huv : u = v
            · subst huv; simp only [ite_true, hu, Option.map_some]; exact ⟨_, rfl, rfl⟩
            · simp only [huv, ite_false]; exact ⟨ru, hu, rfl⟩
    obtain ⟨ru1, hru1, hty1⟩ := hu1
    have ⟨hsub4, hroots4⟩ := micro4_sub_and_roots TG σ3 zOld
    have ⟨hedges5, hroots5⟩ := micro5_edges_and_roots TG σ4 u y π
    apply hU.2
    refine reach_heap_backward_of_anchored_roots_and_edges ?_ ?_ o hreach'
    · intro r hr'
      apply hroot_reach r
      unfold SafeState.rootSupp at hr' ⊢
      change (micro5_witnessBarrier TG σ4 u y π).roots r ≥ 1 at hr'
      rw [hroots5, hroots4] at hr'
      change σ1.roots r ≥ 1 at hr'
      rw [h1_roots] at hr'
      exact hr'
    · intro e he'
      have he4 : e ∈ (σ4.G_heap TG).edges := (hedges5 e).mp he'
      have he3 : e ∈ (σ3.G_heap TG).edges := hsub4.2 e he4
      rcases (SafeState.setSlot_G_heap_edges TG σ1 hru1 (hty1 ▸ hs) y e).mp he3 with
        ⟨_, _, hy_eq, _⟩ | ⟨he1, _⟩
      · exact Or.inr (hy_reach e.dst hy_eq)
      · exact Or.inl ((h1_edges e).mp he1)
  | @storeMove u ru s y π hu _ hs _ hy_root _ =>
    exfalso
    let σ1 := micro1_move σ y
    let zOld := micro2_loadOld σ1 u s
    let σ3 := micro3_overwrite σ1 u s y
    let σ4 := micro4_releaseOld TG σ3 zOld
    have h1_heap : σ1.heap = σ.heap := by unfold σ1 micro1_move; cases y <;> rfl
    have h1_edges : ∀ e, e ∈ (σ1.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
      intro e; unfold σ1 micro1_move; cases y <;> exact Iff.rfl
    have h1_supp : ∀ r, σ1.rootSupp r → σ.rootSupp r := by
      intro r hr
      unfold SafeState.rootSupp at hr ⊢
      unfold σ1 micro1_move at hr
      cases y with
      | null => exact hr | scalar => exact hr
      | ptr v =>
        unfold SafeState.decRoot at hr
        by_cases hrv : r = v
        · subst hrv; simp only [ite_true] at hr; omega
        · simp only [hrv, ite_false] at hr; exact hr
    have ⟨hsub4, hroots4⟩ := micro4_sub_and_roots TG σ3 zOld
    have ⟨hedges5, hroots5⟩ := micro5_edges_and_roots TG σ4 u y π
    apply hU.2
    refine reach_heap_backward_of_anchored_roots_and_edges ?_ ?_ o hreach'
    · intro r hr'
      apply hroot_reach r
      apply h1_supp r
      unfold SafeState.rootSupp at hr' ⊢
      change (micro5_witnessBarrier TG σ4 u y π).roots r ≥ 1 at hr'
      rw [hroots5, hroots4] at hr'
      exact hr'
    · intro e he'
      have he4 : e ∈ (σ4.G_heap TG).edges := (hedges5 e).mp he'
      have he3 : e ∈ (σ3.G_heap TG).edges := hsub4.2 e he4
      rcases (SafeState.setSlot_G_heap_edges TG σ1 (h1_heap ▸ hu) hs y e).mp he3 with
        ⟨_, _, hy_eq, _⟩ | ⟨he1, _⟩
      · exact Or.inr (hroot_reach e.dst (hy_root e.dst hy_eq))
      · exact Or.inl ((h1_edges e).mp he1)
  | @storeMoveNullOrOOB y _ =>
    exfalso
    cases y with
    | null => exact hU.2 hreach'
    | scalar => exact hU.2 hreach'
    | ptr v =>
      change SafeState.Reach_heap TG (execDropRoot TG σ v) o at hreach'
      have ⟨hsub, hsupp⟩ := execDropRoot_sub_and_rootSupp TG σ v
      exact hU.2 (reach_heap_backward_of_anchored_roots_and_edges
        (fun r hr => hroot_reach r (hsupp r hr)) (fun e he => Or.inl (hsub.2 e he)) o hreach')
  | @clearSlot u ru s hu _ hs _ =>
    exfalso
    let zOld := micro2_loadOld σ u s
    let σ3 := micro3_overwrite σ u s Val.null
    have ⟨hsub4, hroots4⟩ := micro4_sub_and_roots TG σ3 zOld
    apply hU.2
    refine reach_heap_backward_of_anchored_roots_and_edges ?_ ?_ o hreach'
    · intro r hr'
      apply hroot_reach r
      unfold SafeState.rootSupp at hr' ⊢
      change (micro4_releaseOld TG σ3 zOld).roots r ≥ 1 at hr'
      rw [hroots4] at hr'; exact hr'
    · intro e he'
      have he3 : e ∈ (σ3.G_heap TG).edges := hsub4.2 e he'
      rcases (SafeState.setSlot_G_heap_edges TG σ hu hs Val.null e).mp he3 with
        ⟨_, _, hnull, _⟩ | ⟨he0, _⟩
      · cases hnull
      · exact Or.inl he0
  | @weakDowngrade o_t cbFresh _ hfresh =>
    exfalso
    have hroots : (execWeakDowngrade σ o_t cbFresh hfresh).roots = σ.roots := by
      unfold execWeakDowngrade; split <;> rfl
    have hedges : ∀ e, e ∈ ((execWeakDowngrade σ o_t cbFresh hfresh).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
      intro e; unfold execWeakDowngrade
      split
      · exact Iff.rfl
      · simp only [SafeState.G_heap, SafeState.mem_heapEdges_iff, SafeState.updateObj]
        by_cases hsrc : e.src = o_t
        · subst hsrc; simp only [ite_true]; cases σ.heap e.src <;> simp
        · simp [hsrc]
    exact hU.2 (reach_heap_backward_of_anchored_roots_and_edges
      (fun r hr => hroot_reach r (by unfold SafeState.rootSupp at hr ⊢; rw [hroots] at hr; exact hr))
      (fun e he => Or.inl ((hedges e).mp he)) o hreach')
  | @weakUpgrade cb hcb =>
    exact (execWeakUpgrade_reentry_iff_ancestor hwf hcb hU).mp hreach'
  | @weakRelease cb _ _ =>
    exfalso
    have hroots : (execWeakRelease σ cb).roots = σ.roots := by
      unfold execWeakRelease
      split
      · rfl
      · next wr _ =>
        split
        · rfl
        · cases wr.target <;> rfl
    have hedges : ∀ e, e ∈ ((execWeakRelease σ cb).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
      intro e; unfold execWeakRelease
      split
      · exact Iff.rfl
      · next wr _ =>
        split
        · exact Iff.rfl
        · cases wr.target with
          | none => exact Iff.rfl
          | some o_t =>
            simp only [SafeState.G_heap, SafeState.mem_heapEdges_iff, SafeState.updateObj]
            by_cases hsrc : e.src = o_t
            · subst hsrc; simp only [ite_true]; cases σ.heap e.src <;> simp
            · simp [hsrc]
    exact hU.2 (reach_heap_backward_of_anchored_roots_and_edges
      (fun r hr => hroot_reach r (by unfold SafeState.rootSupp at hr ⊢; rw [hroots] at hr; exact hr))
      (fun e he => Or.inl ((hedges e).mp he)) o hreach')
  | minorGC U =>
    exfalso
    exact hU.2 (((theorem_2_collectRound_sound U hwf false (fun _ => False)).reach_iff o).mp hreach')
  | majorGC U =>
    exfalso
    exact hU.2 (((theorem_2_majorGC_sound U hwf).reach_iff o).mp hreach')
  | dirtySeedMajorGC U =>
    exfalso
    exact hU.2 (((theorem_2_dirtySeedMajorGC_sound U hwf).reach_iff o).mp hreach')
  | narrowDirtySeedMajorGC U f =>
    exfalso
    exact hU.2 (((theorem_4B_dirtySeedMajorGCNarrow_sound U f hwf).reach_iff o).mp hreach')

/-- **Trace-Level Corollary (`validProgramTrace_reentry_only_via_weakUpgrade`)**:
    Any trace whose transitions satisfy `ValidProgramStep` automatically discharges the
    `reentry_only_via_weakUpgrade` field of `DecoupledGenTrace` / `GenTrace` as a proved theorem! -/
theorem validProgramTrace_reentry_only_via_weakUpgrade {TG : TypeGraph}
    (state : Nat → SafeState)
    (hwf : ∀ t, WF TG (state t))
    (hsteps : ∀ t, ValidProgramStep TG (state t) (state (t + 1))) :
    ∀ t o,
      SafeState.Unreachable TG (state t) o →
      SafeState.Reach_heap TG (state (t + 1)) o →
      WeakUpgradeAncestorStep TG (state t) (state (t + 1)) o :=
  fun t _ hU hreach' => source_of_new_roots_lemma (hwf t) (hsteps t) hU hreach'

/-! ### 5.9.1 `S_new`-Only Lazy Backstop Clock Alignment (`runtime_sscc.rs:501-506`) -/

/-- Exact runtime `S_new`-only liveness backstop clock state (`runtime_sscc.rs`:
    `w_only_allocs_since_gc`, `w_only_live_base`). -/
structure WOnlyBackstopClock where
  wAllocsSinceGc : Nat
  wLiveBase : Nat
  deriving DecidableEq, Repr

/-- Reset clock `(0, 0)` (on `W = ∅`, `drain_minor`, `drain_major`, or promotion into `S_old`). -/
def WOnlyBackstopClock.zero : WOnlyBackstopClock := ⟨0, 0⟩

/-- Single cycle-capable allocation step while `sOld = [] ∧ sNew ≠ []` (`runtime_sscc.rs:501-506`):
    lazily latches `wLiveBase := liveCyc` when `wLiveBase = 0`, increments `wAllocsSinceGc` by `+1`,
    and triggers when `wAllocsSinceGc' ≥ max(wLiveBase', B_max)`. -/
def WOnlyBackstopClock.stepCycAlloc (c : WOnlyBackstopClock) (liveCyc : Nat) :
    WOnlyBackstopClock × Bool :=
  let base' := if c.wLiveBase == 0 then liveCyc else c.wLiveBase
  let allocs' := c.wAllocsSinceGc + 1
  (⟨allocs', base'⟩, decide (allocs' ≥ max base' B_max))

/-- Execute `n` cycle-capable allocations with live cycle-capable counts `L 0, L 1, ...` while
    `sOld = [] ∧ sNew ≠ []`. -/
def WOnlyBackstopClock.runCycAllocs (c : WOnlyBackstopClock) (L : Nat → Nat) :
    Nat → WOnlyBackstopClock × Bool
  | 0 => (c, false)
  | n + 1 => (c.runCycAllocs L n).1.stepCycAlloc (L n)

/-- **A1.3 `S_new`-Only Lazy Backstop Clock Alignment (`backstop_lazy_latch_crosses_threshold`)**:
    Starting from reset `WOnlyBackstopClock.zero = ⟨0, 0⟩` while `sOld = [] ∧ sNew ≠ []`, across
    any stream of cycle-capable allocations with `L_first := L 0 ≥ 1` (guaranteed since the
    newly allocated object itself is cycle-capable and `sNew ≠ []`):
    1. The first cycle-capable allocation lazily latches `wLiveBase : 0 → L_first` and sets
       `wAllocsSinceGc = 1`;
    2. For every `k ≥ 1`, `wLiveBase` stays frozen at `L_first`, `wAllocsSinceGc = k`, and the
       backstop fires iff `k ≥ max(L_first, B_max) = T_backstop L_first`;
    3. Strictly before `k* := max L_first B_max` (`1 ≤ k < k*`), the backstop does not fire;
    4. At `k* := max L_first B_max`, `wAllocsSinceGc = k* ≥ T_backstop L_first` and the backstop
       fires (`fired = true`)! -/
theorem backstop_lazy_latch_crosses_threshold (L : Nat → Nat) (hL0 : L 0 ≥ 1) :
    let L_first := L 0
    let k_star := max L_first B_max
    (WOnlyBackstopClock.zero.runCycAllocs L 1).1 = ⟨1, L_first⟩ ∧
    (∀ k ≥ 1,
      (WOnlyBackstopClock.zero.runCycAllocs L k).1 = ⟨k, L_first⟩ ∧
      (WOnlyBackstopClock.zero.runCycAllocs L k).2 = decide (k ≥ max L_first B_max)) ∧
    max L_first B_max = T_backstop L_first ∧
    k_star ≥ 1 ∧
    (∀ k, 1 ≤ k → k < k_star → (WOnlyBackstopClock.zero.runCycAllocs L k).2 = false) ∧
    (WOnlyBackstopClock.zero.runCycAllocs L k_star).1 = ⟨k_star, L_first⟩ ∧
    (WOnlyBackstopClock.zero.runCycAllocs L k_star).2 = true := by
  intro L_first k_star
  have h1 : (WOnlyBackstopClock.zero.runCycAllocs L 1).1 = ⟨1, L_first⟩ := by
    simp [WOnlyBackstopClock.runCycAllocs, WOnlyBackstopClock.stepCycAlloc, WOnlyBackstopClock.zero, L_first]
  have hall : ∀ k ≥ 1,
      (WOnlyBackstopClock.zero.runCycAllocs L k).1 = ⟨k, L_first⟩ ∧
      (WOnlyBackstopClock.zero.runCycAllocs L k).2 = decide (k ≥ max L_first B_max) := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp [WOnlyBackstopClock.runCycAllocs, WOnlyBackstopClock.stepCycAlloc, WOnlyBackstopClock.zero, L_first]
      | succ m' =>
        have ⟨hprev, _⟩ := ih (by omega)
        have hne0 : (L_first == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        change ((WOnlyBackstopClock.zero.runCycAllocs L (m' + 1)).1.stepCycAlloc (L (m' + 1))).1 = _ ∧
               ((WOnlyBackstopClock.zero.runCycAllocs L (m' + 1)).1.stepCycAlloc (L (m' + 1))).2 = _
        rw [hprev]
        simp [WOnlyBackstopClock.stepCycAlloc, hne0]
  have hT : max L_first B_max = T_backstop L_first := by unfold T_backstop; omega
  have hk_pos : k_star ≥ 1 := by dsimp only [k_star, B_max]; omega
  refine ⟨h1, hall, hT, hk_pos, ?_, (hall k_star hk_pos).1, ?_⟩
  · intro k hk1 hklt
    rw [(hall k hk1).2]
    exact decide_eq_false (by dsimp only [k_star] at hklt; omega)
  · rw [(hall k_star hk_pos).2]
    exact decide_eq_true (Nat.le_refl k_star)

end StageA13SourceOfNewRootsAndBackstop

/-! ## 5.10 Stage Fix-1A — Complete AI Scheduler State, Tightened Theorem 26(2b),
    `FullAIMajorSchedule`, 4-Step Backstop Divergence Regression, & Complete Theorem 30 Liveness Chain -/

section StageFix1ASchedulerAndLiveness

/-! ### 5.10.1 Complete Runtime Scheduler State & Concrete Update Laws (`runtime_sscc.rs`, `runtime.rs`) -/

/-- Complete concrete Anti-Inversion scheduler state mirroring `GenerationalWitnessState`
    (`crates/talqor/src/runtime_sscc.rs:332-354`) paired with thread-local `DeferGate`
    (`crates/talqor/src/runtime.rs:7040-7054`). -/
structure AISchedulerState where
  /-- Whether `S_new ≠ ∅` (`!self.s_new.is_empty()`). -/
  sNewNonEmpty : Bool
  /-- Whether `S_old ≠ ∅` (`!self.s_old.is_empty()`). -/
  sOldNonEmpty : Bool
  /-- `cycle_allocs_since_major` (`alloc_ctr`). -/
  allocCtr : Nat
  /-- `total_cycle_allocs` (monotonic cumulative cycle-capable allocation index `alloc_idx`). -/
  totalCycleAllocs : Nat
  /-- `major_epoch_live_base` (`L_base`). -/
  majorLiveBase : Nat
  /-- `adaptive_major_threshold` (`b_maj`). -/
  majorBackoff : Nat
  /-- `adaptive_minor_threshold` (`b_min`). -/
  minorBackoff : Nat
  /-- `w_only_allocs_since_gc` (backstop counter while `S_old = ∅ ∧ S_new ≠ ∅`). -/
  wOnlyAllocs : Nat
  /-- `w_only_live_base` (lazily/post-GC latched live base while `S_old = ∅ ∧ S_new ≠ ∅`). -/
  wOnlyLiveBase : Nat
  /-- Thread-local Axiom A1 deferred GC gate (`GC_DEFER_DEPTH`, `ARC_RELEASE_DEPTH`, `IN_GC`, `PENDING_GC_KIND`). -/
  gate : DeferGate
  deriving DecidableEq, Repr

/-- The paper's 6-tuple Major-trigger projection `(S_old ≠ ∅, isCycAlloc, alloc_ctr, L_base, L, b_maj)`. -/
structure SixTupleTriggerInput where
  sOldNonEmpty : Bool
  isCycAlloc : Bool
  allocCtr : Nat
  majorLiveBase : Nat
  liveCyc : Nat
  majorBackoff : Nat
  deriving DecidableEq, Repr

/-- Complete trigger input for Anti-Inversion Major GC requests and execution, extending the
    6-tuple with `S_new ≠ ∅`, `w_only_allocs_since_gc`, `w_only_live_base`, `DeferGate`
    (`gcDeferDepth`, `arcReleaseDepth`, `inGc`, `pending`), `explicitGc`, and `flushPoint`. -/
structure FullAIMajorTriggerInput where
  sOldNonEmpty : Bool
  sNewNonEmpty : Bool
  isCycAlloc : Bool
  allocCtr : Nat
  majorLiveBase : Nat
  liveCyc : Nat
  majorBackoff : Nat
  wOnlyAllocs : Nat
  wOnlyLiveBase : Nat
  gate : DeferGate
  explicitGc : Bool
  flushPoint : Bool
  deriving DecidableEq, Repr

/-- Project a concrete `AISchedulerState` (at a cycle-capable allocation check with live count
    `liveCyc`) to its 6-tuple `(S_old ≠ ∅, isCycAlloc, alloc_ctr, L_base, L, b_maj)`. -/
def AISchedulerState.toSixTuple (st : AISchedulerState) (isCycAlloc : Bool) (liveCyc : Nat) :
    SixTupleTriggerInput :=
  ⟨st.sOldNonEmpty, isCycAlloc, st.allocCtr, st.majorLiveBase, liveCyc, st.majorBackoff⟩

/-- Project a concrete `AISchedulerState` to its full Major-GC trigger input. -/
def AISchedulerState.toFullInput (st : AISchedulerState) (isCycAlloc : Bool) (liveCyc : Nat)
    (explicitGc flushPoint : Bool) : FullAIMajorTriggerInput :=
  ⟨st.sOldNonEmpty, st.sNewNonEmpty, isCycAlloc, st.allocCtr, st.majorLiveBase, liveCyc,
   st.majorBackoff, st.wOnlyAllocs, st.wOnlyLiveBase, st.gate, explicitGc, flushPoint⟩

/-- Exact Major backoff update law (`runtime_sscc.rs:671-686`, `update_major_backoff_after_collect`). -/
def aiUpdateMajorBackoff (cur liveAfter reclaimed totalVisited : Nat) : Nat :=
  let c := max cur T_min
  if reclaimed = 0 then
    min (2 * c) B_max
  else if 4 * reclaimed ≥ totalVisited then
    min (max (max (c / 2) (liveAfter / 2)) T_min) B_max
  else
    min c B_max

/-- Exact Minor backoff update law (`runtime_sscc.rs:565-584`, `update_minor_backoff_after_collect`). -/
def aiUpdateMinorBackoff (cur liveAfter reclaimed totalVisited : Nat) : Nat :=
  let liveScaled := T_minor liveAfter
  let c := max cur T_min
  if reclaimed = 0 then
    min (max (2 * c) liveScaled) B_max
  else if 4 * reclaimed ≥ totalVisited then
    min (max (max (c / 2) liveScaled) T_min) B_max
  else
    min (max c liveScaled) B_max

/-- Concrete `insert_new` update (`runtime_sscc.rs:375-384`): preserves all clocks and `b_maj`/`L_base`. -/
def AISchedulerState.onInsertNew (st : AISchedulerState) (newlyInserted : Bool) : AISchedulerState :=
  { st with sNewNonEmpty := st.sNewNonEmpty || newlyInserted }

/-- Concrete `remove_any` update (`runtime_sscc.rs:401-420`):
    - Emptying `S_old` resets `allocCtr := 0` and `majorLiveBase := 0`;
    - Emptying `W = S_new ∪ S_old` (`!sNewAfter && !sOldAfter`) resets `wOnlyAllocs := 0`, `wOnlyLiveBase := 0`;
    - Preserves `majorBackoff` and `minorBackoff`. -/
def AISchedulerState.onRemoveAny (st : AISchedulerState) (removedFromOld : Bool)
    (sNewAfter sOldAfter : Bool) : AISchedulerState :=
  let resetMajor := removedFromOld && !sOldAfter
  let resetW := !sNewAfter && !sOldAfter
  { st with
    sNewNonEmpty := sNewAfter
    sOldNonEmpty := sOldAfter
    allocCtr := if resetMajor then 0 else st.allocCtr
    majorLiveBase := if resetMajor then 0 else st.majorLiveBase
    wOnlyAllocs := if resetW then 0 else st.wOnlyAllocs
    wOnlyLiveBase := if resetW then 0 else st.wOnlyLiveBase }

/-- Concrete `drain_minor` update (`runtime_sscc.rs:424-428`). -/
def AISchedulerState.onDrainMinor (st : AISchedulerState) : AISchedulerState :=
  { st with sNewNonEmpty := false, wOnlyAllocs := 0, wOnlyLiveBase := 0 }

/-- Concrete `drain_major` update (`runtime_sscc.rs:431-446`). -/
def AISchedulerState.onDrainMajor (st : AISchedulerState) : AISchedulerState :=
  { st with
    sNewNonEmpty := false
    sOldNonEmpty := false
    allocCtr := 0
    majorLiveBase := 0
    wOnlyAllocs := 0
    wOnlyLiveBase := 0 }

/-- Concrete `MinorGC` completion update (`runtime_sscc.rs:637-649`, `on_minor_collect_completed`,
    plus optional `update_minor_backoff_after_collect` at `runtime.rs:9242-9262`):
    - **NEVER** mutates `majorBackoff` (`b_maj`);
    - Mutates `majorLiveBase` (`L_base`) ONLY when `S_old` transitions `∅ → ≠∅` (`liveAfter`)
      or ends empty (`0`), leaving `L_base` strictly **unchanged** when `S_old` stays non-empty! -/
def AISchedulerState.onMinorCollectCompleted (st : AISchedulerState)
    (liveAfter : Nat) (sOldWasEmpty sNewAfter sOldAfter minorBackoffEnabled : Bool)
    (reclaimed totalVisited : Nat) : AISchedulerState :=
  let base' :=
    if sOldWasEmpty && sOldAfter then liveAfter
    else if !sOldAfter then 0
    else st.majorLiveBase
  let wBase' := if !sOldAfter && sNewAfter then liveAfter else 0
  let bMin' :=
    if minorBackoffEnabled then
      aiUpdateMinorBackoff st.minorBackoff liveAfter reclaimed totalVisited
    else
      st.minorBackoff
  { st with
    sNewNonEmpty := sNewAfter
    sOldNonEmpty := sOldAfter
    majorLiveBase := base'
    minorBackoff := bMin'
    wOnlyAllocs := 0
    wOnlyLiveBase := wBase' }

/-- Concrete `MajorGC` completion update (`runtime_sscc.rs:654-687`, `update_major_backoff_after_collect`,
    called at `runtime.rs:9232-9241`). -/
def AISchedulerState.onMajorCollectCompleted (st : AISchedulerState)
    (liveAfter : Nat) (sNewAfter sOldAfter : Bool)
    (reclaimed totalVisited : Nat) : AISchedulerState :=
  let base' := if !sOldAfter then 0 else liveAfter
  let wBase' := if !sOldAfter && sNewAfter then liveAfter else 0
  let bMaj' := aiUpdateMajorBackoff st.majorBackoff liveAfter reclaimed totalVisited
  { st with
    sNewNonEmpty := sNewAfter
    sOldNonEmpty := sOldAfter
    allocCtr := 0
    majorLiveBase := base'
    majorBackoff := bMaj'
    wOnlyAllocs := 0
    wOnlyLiveBase := wBase' }

/-- Concrete `note_cycle_alloc_needs_major_with_policy(..., SSCC_MAJOR_BUDGET_ANTI_INVERSION, 0)`
    (`runtime_sscc.rs:463-512`), returning `(nextState, needsMajor)`. -/
def AISchedulerState.noteCycleAllocWitnessAI (st : AISchedulerState) (liveAfterInc : Nat) :
    AISchedulerState × Bool :=
  let total' := st.totalCycleAllocs + 1
  if st.sOldNonEmpty then
    let base' := if st.majorLiveBase == 0 then liveAfterInc else st.majorLiveBase
    let ctr' := st.allocCtr + 1
    let trig := decide (ctr' ≥ T_major_AI base' liveAfterInc st.majorBackoff)
    ({ st with
       totalCycleAllocs := total'
       allocCtr := ctr'
       majorLiveBase := base'
       wOnlyAllocs := 0
       wOnlyLiveBase := 0 }, trig)
  else if st.sNewNonEmpty then
    let wBase' := if st.wOnlyLiveBase == 0 then liveAfterInc else st.wOnlyLiveBase
    let wCtr' := st.wOnlyAllocs + 1
    let trig := decide (wCtr' ≥ T_backstop wBase')
    ({ st with
       totalCycleAllocs := total'
       wOnlyAllocs := wCtr'
       wOnlyLiveBase := wBase' }, trig)
  else
    ({ st with
       totalCycleAllocs := total'
       wOnlyAllocs := 0
       wOnlyLiveBase := 0 }, false)

/-- Full cycle-capable allocation hook combining `note_cycle_alloc_needs_major_with_policy` with
    the `DeferGate` latch & flush (`runtime.rs:7716-7728`).
    Returns `(nextState, majorRequested, flushedKind)`. -/
def AISchedulerState.stepCycleAllocWithGateAI (st : AISchedulerState) (liveAfterInc : Nat) :
    AISchedulerState × Bool × PendingGcKind :=
  let (st1, needsMajor) := st.noteCycleAllocWitnessAI liveAfterInc
  let reqMajor := needsMajor && !st1.gate.inGc
  let latched := if reqMajor then st1.gate.pending.merge .major else st1.gate.pending
  if st1.gate.canFlush then
    ({ st1 with gate := { st1.gate with pending := .none } }, reqMajor, latched)
  else
    ({ st1 with gate := { st1.gate with pending := latched } }, reqMajor, .none)

/-- Iterated `n` cycle-capable allocations with live counts `L 0, L 1, ...` (`L (k-1)` is the
    post-increment live count passed to `note_cycle_alloc_needs_major_with_policy` on the `k`-th
    allocation), returning `(stateAfter, lastRequestedMajor)`. -/
def AISchedulerState.runCycleAllocsWitnessAI (st : AISchedulerState) (L : Nat → Nat) :
    Nat → AISchedulerState × Bool
  | 0 => (st, false)
  | n + 1 => (st.runCycleAllocsWitnessAI L n).1.noteCycleAllocWitnessAI (L n)

/-- **Runtime Update Law 1 (`minorGC_never_mutates_majorBackoff`)**:
    `MinorGC` (`on_minor_collect_completed` + optional `update_minor_backoff_after_collect`)
    NEVER mutates `b_maj` (`adaptive_major_threshold`). -/
theorem minorGC_never_mutates_majorBackoff (st : AISchedulerState)
    (liveAfter : Nat) (sOldWasEmpty sNewAfter sOldAfter minorBackoffEnabled : Bool)
    (reclaimed totalVisited : Nat) :
    (st.onMinorCollectCompleted liveAfter sOldWasEmpty sNewAfter sOldAfter minorBackoffEnabled
      reclaimed totalVisited).majorBackoff = st.majorBackoff :=
  rfl

/-- **Runtime Update Law 2 (`minorGC_majorLiveBase_update_laws`)**:
    Exact 3-way characterization of `L_base` (`major_epoch_live_base`) across `MinorGC`
    (`runtime_sscc.rs:637-649`):
    1. If `S_old` was empty before `MinorGC` and becomes non-empty (`∅ → ≠∅`), `L_base := liveAfter`;
    2. If `S_old` is empty after `MinorGC`, `L_base := 0`;
    3. If `S_old` was non-empty before `MinorGC` AND stays non-empty (`≠∅ → ≠∅`), `L_base` is
       **strictly preserved** — confirming `MinorGC` does NOT exclude the Audit p. 5 trajectory! -/
theorem minorGC_majorLiveBase_update_laws (st : AISchedulerState)
    (liveAfter : Nat) (sNewAfter minorBackoffEnabled : Bool)
    (reclaimed totalVisited : Nat) :
    (st.onMinorCollectCompleted liveAfter true sNewAfter true minorBackoffEnabled
      reclaimed totalVisited).majorLiveBase = liveAfter ∧
    (∀ sOldWasEmpty,
      (st.onMinorCollectCompleted liveAfter sOldWasEmpty sNewAfter false minorBackoffEnabled
        reclaimed totalVisited).majorLiveBase = 0) ∧
    (st.onMinorCollectCompleted liveAfter false sNewAfter true minorBackoffEnabled
      reclaimed totalVisited).majorLiveBase = st.majorLiveBase := by
  refine ⟨rfl, fun b => ?_, rfl⟩
  cases b <;> rfl

/-- **Runtime Update Law 3 (`removeAny_emptying_sOld_resets_major_clock`)**:
    Removing the last witness of `S_old` via `remove_any` (`runtime_sscc.rs:410-418`) resets
    `allocCtr := 0` and `majorLiveBase := 0`, preserves `majorBackoff`, and preserves
    `(wOnlyAllocs, wOnlyLiveBase)` iff `S_new ≠ ∅` (resetting them to `(0, 0)` iff `W = ∅`). -/
theorem removeAny_emptying_sOld_resets_major_clock (st : AISchedulerState) (sNewAfter : Bool) :
    let st' := st.onRemoveAny true sNewAfter false
    st'.allocCtr = 0 ∧
    st'.majorLiveBase = 0 ∧
    st'.majorBackoff = st.majorBackoff ∧
    (sNewAfter = true → st'.wOnlyAllocs = st.wOnlyAllocs ∧ st'.wOnlyLiveBase = st.wOnlyLiveBase) ∧
    (sNewAfter = false → st'.wOnlyAllocs = 0 ∧ st'.wOnlyLiveBase = 0) := by
  cases sNewAfter <;> simp [AISchedulerState.onRemoveAny]

/-- **Runtime Update Law 4 (`aiUpdateMajorBackoff_bounded` & `aiUpdateMinorBackoff_bounded`)**:
    Both adaptive backoff updates remain unconditionally bounded by `B_max = 2^20`. -/
theorem aiUpdateMajorBackoff_bounded (cur liveAfter reclaimed totalVisited : Nat) :
    aiUpdateMajorBackoff cur liveAfter reclaimed totalVisited ≤ B_max := by
  unfold aiUpdateMajorBackoff
  split
  · exact Nat.min_le_right _ _
  · split <;> exact Nat.min_le_right _ _

theorem aiUpdateMinorBackoff_bounded (cur liveAfter reclaimed totalVisited : Nat) :
    aiUpdateMinorBackoff cur liveAfter reclaimed totalVisited ≤ B_max := by
  unfold aiUpdateMinorBackoff
  split
  · exact Nat.min_le_right _ _
  · split <;> exact Nat.min_le_right _ _

/-! ### 5.10.2 Complete Trigger Predicates, Tightened Theorem 26(2b), & `FullAIMajorSchedule` -/

/-- Complete automatic Anti-Inversion Major-GC trigger predicate covering BOTH branches of
    `runtime_sscc.rs:486-512`:
    - `S_old ≠ ∅` branch: `allocCtr ≥ T_major_AI L_base L bMaj`;
    - `S_old = ∅ ∧ S_new ≠ ∅` backstop branch: `wOnlyAllocs ≥ T_backstop wOnlyLiveBase`;
    - `W = ∅` branch: `false`. -/
def fullAIMajorAutoTrigger (sOldNonEmpty sNewNonEmpty isCycAlloc : Bool)
    (allocCtr L_base L bMaj wOnlyAllocs wOnlyLiveBase : Nat) : Bool :=
  isCycAlloc &&
    (if sOldNonEmpty then
      decide (allocCtr ≥ T_major_AI L_base L bMaj)
    else if sNewNonEmpty then
      decide (wOnlyAllocs ≥ T_backstop wOnlyLiveBase)
    else
      false)

/-- Complete Major-GC **request** predicate incorporating `!inGc`, `explicitGc`, and
    `fullAIMajorAutoTrigger`. -/
def fullAIMajorRequestPred (inp : FullAIMajorTriggerInput) : Bool :=
  (!inp.gate.inGc) &&
    (inp.explicitGc ||
      fullAIMajorAutoTrigger inp.sOldNonEmpty inp.sNewNonEmpty inp.isCycAlloc
        inp.allocCtr inp.majorLiveBase inp.liveCyc inp.majorBackoff
        inp.wOnlyAllocs inp.wOnlyLiveBase)

/-- Latched `PendingGcKind` after merging a step's Major/Minor request into `gate.pending`. -/
def fullAILatchedPending (gate : DeferGate) (reqMajor reqMinor : Bool) : PendingGcKind :=
  if gate.inGc then
    gate.pending
  else
    let k : PendingGcKind :=
      if reqMajor then .major else if reqMinor then .minor else .none
    gate.pending.merge k

/-- Complete Major-GC **execution** predicate explicitly separated from request latching via
    `flushPoint`, `gate.canFlush`, latched `PendingGcKind.major`, and `hasWitnesses`
    (`W = S_new ∪ S_old ≠ ∅`, matching `runtime.rs:9117-9132`). -/
def fullAIMajorExecPred (gate : DeferGate) (reqMajor reqMinor flushPoint hasWitnesses : Bool) : Bool :=
  flushPoint && gate.canFlush &&
    (fullAILatchedPending gate reqMajor reqMinor == .major) && hasWitnesses

/-- Cumulative cycle-capable allocation index `total_cycle_allocs` reached at step `t`. -/
def cumCycAllocIdx (isCycAlloc : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => cumCycAllocIdx isCycAlloc t + if isCycAlloc t then 1 else 0

private theorem cumCycAllocIdx_eq_of_same_allocs {f₁ f₂ : Nat → Bool}
    (h : ∀ t, f₁ t = f₂ t) : ∀ t, cumCycAllocIdx f₁ t = cumCycAllocIdx f₂ t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp [cumCycAllocIdx, ih, h t]

/-- **Request vs. Execution Allocation-Index Separation (`fullAI_req_vs_exec_alloc_idx_separation`)**:
    Under `DeferGate` nesting (`gcDeferDepth = 1`), a Major GC request latched at allocation index
    `k_req = 1` (while nested inside a macro-step) is deferred across a nested cycle-capable
    allocation and only executes at `exitMacro` (`gcDeferDepth: 1 → 0`) at execution allocation
    index `k_exec = 2 > 1 = k_req`. -/
theorem fullAI_req_vs_exec_alloc_idx_separation :
    let st0 : AISchedulerState :=
      ⟨false, true, T_min - 1, 0, T_min, T_min, T_min, 0, 0, ⟨1, 0, false, .none⟩⟩
    -- Alloc 1 (nested, `gcDeferDepth = 1`): crosses `T_major_AI`, latches `.major` at `alloc_idx = 1`, does NOT flush!
    let (st1, req1, flush1) := st0.stepCycleAllocWithGateAI T_min
    -- Alloc 2 (still nested, `gcDeferDepth = 1`): increments `totalCycleAllocs` to `2`, still does NOT flush!
    let (st2, _, flush2) := st1.stepCycleAllocWithGateAI (T_min + 1)
    -- Outermost `exitMacro` (`gcDeferDepth: 1 → 0`): flushes `.major` at `alloc_idx = 2 > 1`!
    let (g3, flush3) := st2.gate.exitMacro
    req1 = true ∧
    st1.totalCycleAllocs = 1 ∧
    flush1 = .none ∧
    st1.gate.pending = .major ∧
    st2.totalCycleAllocs = 2 ∧
    flush2 = .none ∧
    st2.gate.pending = .major ∧
    flush3 = .major ∧
    g3.pending = .none ∧
    g3.canFlush = true ∧
    st1.totalCycleAllocs < st2.totalCycleAllocs := by
  unfold AISchedulerState.stepCycleAllocWithGateAI AISchedulerState.noteCycleAllocWitnessAI
    T_major_AI T_min B_max DeferGate.canFlush DeferGate.exitMacro PendingGcKind.merge
  decide

/-- Extended decoupled generational trace incorporating the full runtime scheduler & gate state
    (`DeferGate`, `explicitGc`, `flushPoint`, `majorReq`, `minorReq`), explicitly distinguishing
    **Major request steps** (`majorReq t`) from **Major execution steps** (`isMajor t`). -/
structure FullAITrace (TG : TypeGraph) extends DecoupledGenTrace TG where
  /-- Thread-local `DeferGate` entering step `t` (before latching/flushing at step `t`). -/
  gate : Nat → DeferGate
  /-- Explicit `gc_collect()` / exit-cleanup call at step `t`. -/
  explicitGc : Nat → Bool
  /-- Whether step `t` invokes `flush_pending_gc()` (`false` on W1 inline fast-path store hit). -/
  flushPoint : Nat → Bool
  /-- Whether a Major GC request is issued at step `t` (distinct from execution `isMajor t`!). -/
  majorReq : Nat → Bool
  /-- Whether a Minor GC request is issued at step `t` (distinct from execution `isMinor t`). -/
  minorReq : Nat → Bool

/-- Step `t` issues a Major GC request at cumulative allocation index `k_req`. -/
def MajorRequestedAtAllocIdx {TG : TypeGraph} (tr : FullAITrace TG) (t k_req : Nat) : Prop :=
  tr.majorReq t = true ∧ cumCycAllocIdx tr.isCycAlloc t = k_req

/-- Step `t` executes a Major GC at cumulative allocation index `k_exec`. -/
def MajorExecutedAtAllocIdx {TG : TypeGraph} (tr : FullAITrace TG) (t k_exec : Nat) : Prop :=
  tr.isMajor t = true ∧ cumCycAllocIdx tr.isCycAlloc t = k_exec

/-- **Complete Deterministic Anti-Inversion Schedule (`FullAIMajorSchedule`)**:
    Captures the FULL runtime Major-GC trigger, backstop-clock, `DeferGate` pending-latch,
    and execution laws from `runtime_sscc.rs:401-512, 637-687` and `runtime.rs:7081-7172, 7716-7728, 9097-9132`. -/
structure FullAIMajorSchedule {TG : TypeGraph} (tr : FullAITrace TG) : Prop where
  /-- `allocCtr` reset/step laws (`drain_major`, `S_old = []`, `∅ → ≠∅`, and `≠∅ → ≠∅`). -/
  allocCtr_zero_after_major : ∀ t, tr.isMajor t = true → (tr.state (t + 1)).allocCtr = 0
  allocCtr_zero_when_sOld_empty : ∀ t, (tr.state t).sOld = [] → (tr.state t).allocCtr = 0
  allocCtr_step_from_empty : ∀ t, tr.isMajor t = false →
    (tr.state t).sOld = [] → (tr.state (t + 1)).sOld ≠ [] → (tr.state (t + 1)).allocCtr = 0
  /-- `wOnly` backstop clock laws: reset on `MajorGC`, `MinorGC`, `S_old ≠ []`, or `W = ∅`;
      lazy-latch `wLiveBase` + `+1` increment on cycle-capable allocs while `S_old = [] ∧ S_new ≠ []`. -/
  w_after_gc : ∀ t, (tr.isMajor t = true ∨ tr.isMinor t = true) →
    tr.wAllocCtr (t + 1) = 0 ∧
    tr.wLiveBase (t + 1) =
      if (tr.state (t + 1)).sOld.isEmpty && !(tr.state (t + 1)).sNew.isEmpty then
        liveCycCount TG (tr.state (t + 1))
      else 0
  w_zero_outside_wonly : ∀ t,
    ((tr.state t).sOld ≠ [] ∨ (tr.state t).sNew = []) →
    tr.wAllocCtr t = 0 ∧ tr.wLiveBase t = 0
  w_step_mutator_wonly : ∀ t, tr.isMajor t = false → tr.isMinor t = false →
    (tr.state (t + 1)).sOld = [] → (tr.state (t + 1)).sNew ≠ [] →
    tr.wAllocCtr (t + 1) =
      (if (tr.state t).sOld.isEmpty && !(tr.state t).sNew.isEmpty then tr.wAllocCtr t else 0) +
      (if tr.isCycAlloc t then 1 else 0) ∧
    tr.wLiveBase (t + 1) =
      (let prevBase := if (tr.state t).sOld.isEmpty && !(tr.state t).sNew.isEmpty then tr.wLiveBase t else 0
       if tr.isCycAlloc t && (prevBase == 0) then liveCycCount TG (tr.state (t + 1)) else prevBase)
  /-- Exact Major request predicate at step `t + 1` (covers `T_major_AI`, `T_backstop`, and `explicitGc`). -/
  majorReq_succ : ∀ t, tr.majorReq (t + 1) =
    fullAIMajorRequestPred
      ⟨!(tr.state (t + 1)).sOld.isEmpty && !(tr.state t).sOld.isEmpty,
       !(tr.state (t + 1)).sNew.isEmpty,
       (tr.isMajor t == false) && (tr.isMinor t == false) && tr.isCycAlloc t,
       (tr.state (t + 1)).allocCtr,
       tr.majorLiveBase (t + 1),
       liveCycCount TG (tr.state (t + 1)),
       tr.majorBackoff (t + 1),
       tr.wAllocCtr (t + 1),
       tr.wLiveBase (t + 1),
       tr.gate (t + 1),
       tr.explicitGc (t + 1),
       tr.flushPoint (t + 1)⟩
  /-- Exact `DeferGate.pending` transition across step `t → t + 1`:
      clears to `.none` on a flushable flush point; otherwise carries `fullAILatchedPending`. -/
  pending_succ : ∀ t, (tr.gate (t + 1)).pending =
    if tr.flushPoint t && (tr.gate t).canFlush then
      .none
    else
      fullAILatchedPending (tr.gate t) (tr.majorReq t) (tr.minorReq t)
  /-- Exact Major execution predicate at every step `t` (distinct from `majorReq t`). -/
  majorExec_eq : ∀ t, tr.isMajor t =
    fullAIMajorExecPred (tr.gate t) (tr.majorReq t) (tr.minorReq t) (tr.flushPoint t)
      (!(tr.state t).sNew.isEmpty || !(tr.state t).sOld.isEmpty)

private theorem isEmpty_eq_of_ne_iff {α : Type} {l₁ l₂ : List α} (h : l₁ ≠ [] ↔ l₂ ≠ []) :
    l₁.isEmpty = l₂.isEmpty := by
  cases l₁ <;> cases l₂ <;> simp at h ⊢

/-- **Theorem 26 Full Schedule Equality (`theorem_26_full_AI_cross_variant_major_index_equality`)**:
    Under `FullAIMajorSchedule`, if two traces `tr₁, tr₂` (e.g., Base SSCC vs Major-GC DFS-FVS)
    share identical full trigger-input trajectories — `(isCycAlloc, explicitGc, flushPoint, isMinor,
    minorReq, S_old ≠ ∅, S_new ≠ ∅, L, L_base, b_maj, DeferGate blocking flags)` and matching
    initial clocks/gate — with **ZERO** equality requirement on `|S_old|` or `|S_new|`, then at
    EVERY step `t`:
    1. `allocCtr`, `wAllocCtr`, `wLiveBase`, and `gate.pending` are bit-identical;
    2. `majorReq t` is bit-identical (identical **request allocation indices**);
    3. `isMajor t` is bit-identical (identical **execution allocation indices**);
    4. Cumulative `alloc_idx` (`cumCycAllocIdx`) is bit-identical! -/
theorem theorem_26_full_AI_cross_variant_major_index_equality {TG : TypeGraph}
    (tr₁ tr₂ : FullAITrace TG)
    (hsched₁ : FullAIMajorSchedule tr₁) (hsched₂ : FullAIMajorSchedule tr₂)
    (halloc : ∀ t, tr₁.isCycAlloc t = tr₂.isCycAlloc t)
    (hinit : (tr₁.state 0).allocCtr = (tr₂.state 0).allocCtr ∧
             tr₁.wAllocCtr 0 = tr₂.wAllocCtr 0 ∧
             tr₁.wLiveBase 0 = tr₂.wLiveBase 0 ∧
             (tr₁.gate 0).pending = (tr₂.gate 0).pending ∧
             tr₁.majorReq 0 = tr₂.majorReq 0)
    (htraj : ∀ t,
      liveCycCount TG (tr₁.state t) = liveCycCount TG (tr₂.state t) ∧
      tr₁.majorLiveBase t = tr₂.majorLiveBase t ∧
      tr₁.majorBackoff t = tr₂.majorBackoff t ∧
      ((tr₁.state t).sOld ≠ [] ↔ (tr₂.state t).sOld ≠ []) ∧
      ((tr₁.state t).sNew ≠ [] ↔ (tr₂.state t).sNew ≠ []) ∧
      tr₁.isMinor t = tr₂.isMinor t ∧
      tr₁.explicitGc t = tr₂.explicitGc t ∧
      tr₁.flushPoint t = tr₂.flushPoint t ∧
      tr₁.minorReq t = tr₂.minorReq t ∧
      (tr₁.gate t).gcDeferDepth = (tr₂.gate t).gcDeferDepth ∧
      (tr₁.gate t).arcReleaseDepth = (tr₂.gate t).arcReleaseDepth ∧
      (tr₁.gate t).inGc = (tr₂.gate t).inGc) :
    ∀ t,
      (tr₁.state t).allocCtr = (tr₂.state t).allocCtr ∧
      tr₁.wAllocCtr t = tr₂.wAllocCtr t ∧
      tr₁.wLiveBase t = tr₂.wLiveBase t ∧
      tr₁.gate t = tr₂.gate t ∧
      tr₁.majorReq t = tr₂.majorReq t ∧
      tr₁.isMajor t = tr₂.isMajor t ∧
      cumCycAllocIdx tr₁.isCycAlloc t = cumCycAllocIdx tr₂.isCycAlloc t ∧
      (∀ k, MajorRequestedAtAllocIdx tr₁ t k ↔ MajorRequestedAtAllocIdx tr₂ t k) ∧
      (∀ k, MajorExecutedAtAllocIdx tr₁ t k ↔ MajorExecutedAtAllocIdx tr₂ t k) := by
  have hgate_eq : ∀ t, (tr₁.gate t).pending = (tr₂.gate t).pending → tr₁.gate t = tr₂.gate t := by
    intro t hp
    have ht := htraj t
    cases g1 : tr₁.gate t
    cases g2 : tr₂.gate t
    simp only [g1, g2] at ht hp
    cases ht.2.2.2.2.2.2.2.2.2.1
    cases ht.2.2.2.2.2.2.2.2.2.2.1
    cases ht.2.2.2.2.2.2.2.2.2.2.2
    cases hp
    rfl
  have hind : ∀ t,
      (tr₁.state t).allocCtr = (tr₂.state t).allocCtr ∧
      tr₁.wAllocCtr t = tr₂.wAllocCtr t ∧
      tr₁.wLiveBase t = tr₂.wLiveBase t ∧
      tr₁.gate t = tr₂.gate t ∧
      tr₁.majorReq t = tr₂.majorReq t ∧
      tr₁.isMajor t = tr₂.isMajor t := by
    intro t
    induction t with
    | zero =>
      have hg0 : tr₁.gate 0 = tr₂.gate 0 := hgate_eq 0 hinit.2.2.2.1
      have h0 := htraj 0
      have hne_old0 : (tr₁.state 0).sOld.isEmpty = (tr₂.state 0).sOld.isEmpty :=
        isEmpty_eq_of_ne_iff h0.2.2.2.1
      have hne_new0 : (tr₁.state 0).sNew.isEmpty = (tr₂.state 0).sNew.isEmpty :=
        isEmpty_eq_of_ne_iff h0.2.2.2.2.1
      have hmaj0 : tr₁.isMajor 0 = tr₂.isMajor 0 := by
        rw [hsched₁.majorExec_eq 0, hsched₂.majorExec_eq 0, hg0, hinit.2.2.2.2,
          h0.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.1, hne_old0, hne_new0]
      exact ⟨hinit.1, hinit.2.1, hinit.2.2.1, hg0, hinit.2.2.2.2, hmaj0⟩
    | succ t ih =>
      obtain ⟨hctr_t, hwctr_t, hwbase_t, hgate_t, hreq_t, hmaj_t⟩ := ih
      have ht := htraj t
      have hs := htraj (t + 1)
      have hne_old_t : (tr₁.state t).sOld.isEmpty = (tr₂.state t).sOld.isEmpty :=
        isEmpty_eq_of_ne_iff ht.2.2.2.1
      have hne_new_t : (tr₁.state t).sNew.isEmpty = (tr₂.state t).sNew.isEmpty :=
        isEmpty_eq_of_ne_iff ht.2.2.2.2.1
      have hne_old_s : (tr₁.state (t + 1)).sOld.isEmpty = (tr₂.state (t + 1)).sOld.isEmpty :=
        isEmpty_eq_of_ne_iff hs.2.2.2.1
      have hne_new_s : (tr₁.state (t + 1)).sNew.isEmpty = (tr₂.state (t + 1)).sNew.isEmpty :=
        isEmpty_eq_of_ne_iff hs.2.2.2.2.1
      have hctr_s : (tr₁.state (t + 1)).allocCtr = (tr₂.state (t + 1)).allocCtr := by
        cases hm : tr₁.isMajor t with
        | true =>
          have hm2 : tr₂.isMajor t = true := hmaj_t.symm.trans hm
          rw [hsched₁.allocCtr_zero_after_major t hm, hsched₂.allocCtr_zero_after_major t hm2]
        | false =>
          have hm2 : tr₂.isMajor t = false := hmaj_t.symm.trans hm
          by_cases hso_s : (tr₁.state (t + 1)).sOld = []
          · have hso_s2 : (tr₂.state (t + 1)).sOld = [] :=
              Classical.byContradiction fun h => (hs.2.2.2.1.mpr h) hso_s
            rw [hsched₁.allocCtr_zero_when_sOld_empty (t + 1) hso_s,
                hsched₂.allocCtr_zero_when_sOld_empty (t + 1) hso_s2]
          · have hso_s2 : (tr₂.state (t + 1)).sOld ≠ [] := hs.2.2.2.1.mp hso_s
            by_cases hso_t : (tr₁.state t).sOld = []
            · have hso_t2 : (tr₂.state t).sOld = [] :=
                Classical.byContradiction fun h => (ht.2.2.2.1.mpr h) hso_t
              rw [hsched₁.allocCtr_step_from_empty t hm hso_t hso_s,
                  hsched₂.allocCtr_step_from_empty t hm2 hso_t2 hso_s2]
            · have hso_t2 : (tr₂.state t).sOld ≠ [] := ht.2.2.2.1.mp hso_t
              rw [(tr₁.major_epoch_step_nonempty t hm hso_t hso_s).1,
                  (tr₂.major_epoch_step_nonempty t hm2 hso_t2 hso_s2).1, hctr_t, halloc t]
      have hw_s : tr₁.wAllocCtr (t + 1) = tr₂.wAllocCtr (t + 1) ∧
                  tr₁.wLiveBase (t + 1) = tr₂.wLiveBase (t + 1) := by
        cases hm : tr₁.isMajor t with
        | true =>
          have hm2 : tr₂.isMajor t = true := hmaj_t.symm.trans hm
          have ⟨hc1, hb1⟩ := hsched₁.w_after_gc t (Or.inl hm)
          have ⟨hc2, hb2⟩ := hsched₂.w_after_gc t (Or.inl hm2)
          rw [hc1, hc2, hb1, hb2, hne_old_s, hne_new_s, hs.1]; exact ⟨rfl, rfl⟩
        | false =>
          have hm2 : tr₂.isMajor t = false := hmaj_t.symm.trans hm
          cases hmin : tr₁.isMinor t with
          | true =>
            have hmin2 : tr₂.isMinor t = true := ht.2.2.2.2.2.1.symm.trans hmin
            have ⟨hc1, hb1⟩ := hsched₁.w_after_gc t (Or.inr hmin)
            have ⟨hc2, hb2⟩ := hsched₂.w_after_gc t (Or.inr hmin2)
            rw [hc1, hc2, hb1, hb2, hne_old_s, hne_new_s, hs.1]; exact ⟨rfl, rfl⟩
          | false =>
            have hmin2 : tr₂.isMinor t = false := ht.2.2.2.2.2.1.symm.trans hmin
            by_cases hwonly : (tr₁.state (t + 1)).sOld = [] ∧ (tr₁.state (t + 1)).sNew ≠ []
            · have hso_s2 : (tr₂.state (t + 1)).sOld = [] :=
                Classical.byContradiction fun h => (hs.2.2.2.1.mpr h) hwonly.1
              have hsn_s2 : (tr₂.state (t + 1)).sNew ≠ [] := hs.2.2.2.2.1.mp hwonly.2
              have ⟨hc1, hb1⟩ := hsched₁.w_step_mutator_wonly t hm hmin hwonly.1 hwonly.2
              have ⟨hc2, hb2⟩ := hsched₂.w_step_mutator_wonly t hm2 hmin2 hso_s2 hsn_s2
              rw [hc1, hc2, hb1, hb2, hne_old_t, hne_new_t, hwctr_t, hwbase_t, halloc t, hs.1]
              exact ⟨rfl, rfl⟩
            · have hnot1 : (tr₁.state (t + 1)).sOld ≠ [] ∨ (tr₁.state (t + 1)).sNew = [] := by
                by_cases h1 : (tr₁.state (t + 1)).sOld = []
                · exact Or.inr (Classical.byContradiction fun h2 => hwonly ⟨h1, h2⟩)
                · exact Or.inl h1
              have hnot2 : (tr₂.state (t + 1)).sOld ≠ [] ∨ (tr₂.state (t + 1)).sNew = [] := by
                rcases hnot1 with h1 | h2
                · exact Or.inl (hs.2.2.2.1.mp h1)
                · exact Or.inr (Classical.byContradiction fun h => (hs.2.2.2.2.1.mpr h) h2)
              have ⟨hc1, hb1⟩ := hsched₁.w_zero_outside_wonly (t + 1) hnot1
              have ⟨hc2, hb2⟩ := hsched₂.w_zero_outside_wonly (t + 1) hnot2
              rw [hc1, hc2, hb1, hb2]; exact ⟨rfl, rfl⟩
      have hp_s : (tr₁.gate (t + 1)).pending = (tr₂.gate (t + 1)).pending := by
        rw [hsched₁.pending_succ t, hsched₂.pending_succ t, hgate_t, hreq_t,
          ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1]
      have hgate_s : tr₁.gate (t + 1) = tr₂.gate (t + 1) := hgate_eq (t + 1) hp_s
      have hreq_s : tr₁.majorReq (t + 1) = tr₂.majorReq (t + 1) := by
        rw [hsched₁.majorReq_succ t, hsched₂.majorReq_succ t, hne_old_s, hne_old_t, hne_new_s,
          hmaj_t, ht.2.2.2.2.2.1, halloc t, hctr_s, hs.2.1, hs.1, hs.2.2.1, hw_s.1, hw_s.2,
          hgate_s, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1]
      have hmaj_s : tr₁.isMajor (t + 1) = tr₂.isMajor (t + 1) := by
        rw [hsched₁.majorExec_eq (t + 1), hsched₂.majorExec_eq (t + 1), hgate_s, hreq_s,
          hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hne_new_s, hne_old_s]
      exact ⟨hctr_s, hw_s.1, hw_s.2, hgate_s, hreq_s, hmaj_s⟩
  intro t
  obtain ⟨hctr, hwctr, hwbase, hgate, hreq, hmaj⟩ := hind t
  have hcum := cumCycAllocIdx_eq_of_same_allocs halloc t
  refine ⟨hctr, hwctr, hwbase, hgate, hreq, hmaj, hcum, ?_, ?_⟩
  · intro k; unfold MajorRequestedAtAllocIdx; rw [hreq, hcum]
  · intro k; unfold MajorExecutedAtAllocIdx; rw [hmaj, hcum]

/-- **Tightened Theorem 26(2b) (`theorem_26_2b_six_tuple_sOld_nonempty_interval`)**:
    Bounds the 6-tuple Major-GC schedule equality **strictly** to any interval `[t_start, t_end]`
    where:
    1. `S_old` remains **continuously non-empty** on both traces (`∀ t ∈ [t_start, t_end], sOld ≠ []`);
    2. No other Major requests occur (`explicitGc = false` on `[t_start, t_end]`);
    3. `DeferGate` state (`gcDeferDepth`, `arcReleaseDepth`, `inGc`, `flushPoint`, `minorReq`,
       and initial `pending` at `t_start`) and `isMinor` match on `[t_start, t_end]`;
    4. The 6-tuple trigger inputs `(isCycAlloc, L, L_base, b_maj)` and initial `(allocCtr, majorReq)`
       at `t_start` agree — with **ZERO** assumption on `S_new ≠ ∅`, `w_only_allocs_since_gc`,
       `w_only_live_base`, `|S_old|`, or `|S_new|`!
    Then `allocCtr`, `majorReq`, `isMajor` (execution), and both request & execution allocation
    indices are bit-identical at every step `t ∈ [t_start, t_end]`! -/
theorem theorem_26_2b_six_tuple_sOld_nonempty_interval {TG : TypeGraph}
    (tr₁ tr₂ : FullAITrace TG)
    (hsched₁ : FullAIMajorSchedule tr₁) (hsched₂ : FullAIMajorSchedule tr₂)
    (t_start t_end : Nat)
    (halloc_prefix : ∀ t < t_end, tr₁.isCycAlloc t = tr₂.isCycAlloc t)
    (hinit : (tr₁.state t_start).allocCtr = (tr₂.state t_start).allocCtr ∧
             (tr₁.gate t_start).pending = (tr₂.gate t_start).pending ∧
             tr₁.majorReq t_start = tr₂.majorReq t_start)
    (hinterval : ∀ t, t_start ≤ t → t ≤ t_end →
      (tr₁.state t).sOld ≠ [] ∧
      (tr₂.state t).sOld ≠ [] ∧
      tr₁.explicitGc t = false ∧
      tr₂.explicitGc t = false ∧
      liveCycCount TG (tr₁.state t) = liveCycCount TG (tr₂.state t) ∧
      tr₁.majorLiveBase t = tr₂.majorLiveBase t ∧
      tr₁.majorBackoff t = tr₂.majorBackoff t ∧
      tr₁.isMinor t = tr₂.isMinor t ∧
      tr₁.flushPoint t = tr₂.flushPoint t ∧
      tr₁.minorReq t = tr₂.minorReq t ∧
      (tr₁.gate t).gcDeferDepth = (tr₂.gate t).gcDeferDepth ∧
      (tr₁.gate t).arcReleaseDepth = (tr₂.gate t).arcReleaseDepth ∧
      (tr₁.gate t).inGc = (tr₂.gate t).inGc) :
    ∀ t, t_start ≤ t → t ≤ t_end →
      (tr₁.state t).allocCtr = (tr₂.state t).allocCtr ∧
      tr₁.gate t = tr₂.gate t ∧
      tr₁.majorReq t = tr₂.majorReq t ∧
      tr₁.isMajor t = tr₂.isMajor t ∧
      cumCycAllocIdx tr₁.isCycAlloc t = cumCycAllocIdx tr₂.isCycAlloc t ∧
      (∀ k, MajorRequestedAtAllocIdx tr₁ t k ↔ MajorRequestedAtAllocIdx tr₂ t k) ∧
      (∀ k, MajorExecutedAtAllocIdx tr₁ t k ↔ MajorExecutedAtAllocIdx tr₂ t k) := by
  have hcum_eq : ∀ t ≤ t_end, cumCycAllocIdx tr₁.isCycAlloc t = cumCycAllocIdx tr₂.isCycAlloc t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [cumCycAllocIdx, ih (by omega), halloc_prefix t (by omega)]
  have hgate_eq : ∀ t, t_start ≤ t → t ≤ t_end →
      (tr₁.gate t).pending = (tr₂.gate t).pending → tr₁.gate t = tr₂.gate t := by
    intro t h1 h2 hp
    have hi := hinterval t h1 h2
    cases g1 : tr₁.gate t
    cases g2 : tr₂.gate t
    simp only [g1, g2] at hi hp
    cases hi.2.2.2.2.2.2.2.2.2.2.1
    cases hi.2.2.2.2.2.2.2.2.2.2.2.1
    cases hi.2.2.2.2.2.2.2.2.2.2.2.2
    cases hp
    rfl
  have hnotEmpty : ∀ {α : Type} {l : List α}, l ≠ [] → l.isEmpty = false := by
    intro α l h; cases l with | nil => exact absurd rfl h | cons _ _ => rfl
  have hcore : ∀ d, t_start + d ≤ t_end →
      (tr₁.state (t_start + d)).allocCtr = (tr₂.state (t_start + d)).allocCtr ∧
      tr₁.gate (t_start + d) = tr₂.gate (t_start + d) ∧
      tr₁.majorReq (t_start + d) = tr₂.majorReq (t_start + d) ∧
      tr₁.isMajor (t_start + d) = tr₂.isMajor (t_start + d) := by
    intro d
    induction d with
    | zero =>
      intro hle
      have h0 := hinterval t_start (Nat.le_refl _) (by omega)
      have hg0 := hgate_eq t_start (Nat.le_refl _) (by omega) hinit.2.1
      have hne1 : (tr₁.state t_start).sOld.isEmpty = false := hnotEmpty h0.1
      have hne2 : (tr₂.state t_start).sOld.isEmpty = false := hnotEmpty h0.2.1
      have hmaj0 : tr₁.isMajor t_start = tr₂.isMajor t_start := by
        rw [hsched₁.majorExec_eq t_start, hsched₂.majorExec_eq t_start, hg0, hinit.2.2,
          h0.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.2.1, hne1, hne2]
        simp
      simpa using And.intro hinit.1 (And.intro hg0 (And.intro hinit.2.2 hmaj0))
    | succ d ih =>
      intro hle
      have ⟨hctr_t, hgate_t, hreq_t, hmaj_t⟩ := ih (by omega)
      let t := t_start + d
      have ht := hinterval t (by omega) (by omega)
      have hs := hinterval (t + 1) (by omega) (by omega)
      have hne1_t : (tr₁.state t).sOld.isEmpty = false := hnotEmpty ht.1
      have hne2_t : (tr₂.state t).sOld.isEmpty = false := hnotEmpty ht.2.1
      have hne1_s : (tr₁.state (t + 1)).sOld.isEmpty = false := hnotEmpty hs.1
      have hne2_s : (tr₂.state (t + 1)).sOld.isEmpty = false := hnotEmpty hs.2.1
      have hctr_s : (tr₁.state (t + 1)).allocCtr = (tr₂.state (t + 1)).allocCtr := by
        cases hm : tr₁.isMajor t with
        | true =>
          have hm2 : tr₂.isMajor t = true := hmaj_t.symm.trans hm
          rw [hsched₁.allocCtr_zero_after_major t hm, hsched₂.allocCtr_zero_after_major t hm2]
        | false =>
          have hm2 : tr₂.isMajor t = false := hmaj_t.symm.trans hm
          rw [(tr₁.major_epoch_step_nonempty t hm ht.1 hs.1).1,
              (tr₂.major_epoch_step_nonempty t hm2 ht.2.1 hs.2.1).1,
              hctr_t, halloc_prefix t (by omega)]
      have hp_s : (tr₁.gate (t + 1)).pending = (tr₂.gate (t + 1)).pending := by
        rw [hsched₁.pending_succ t, hsched₂.pending_succ t, hgate_t, hreq_t,
          ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.1]
      have hgate_s := hgate_eq (t + 1) (by omega) (by omega) hp_s
      have hmaj_t' : tr₁.isMajor t = tr₂.isMajor t := hmaj_t
      have hreq_s : tr₁.majorReq (t + 1) = tr₂.majorReq (t + 1) := by
        rw [hsched₁.majorReq_succ t, hsched₂.majorReq_succ t]
        unfold fullAIMajorRequestPred fullAIMajorAutoTrigger
        simp only [hne1_s, hne2_s, hne1_t, hne2_t, Bool.not_false, Bool.and_true, ite_true,
          hs.2.2.1, hs.2.2.2.1, Bool.false_or, hmaj_t', ht.2.2.2.2.2.2.2.1,
          halloc_prefix t (by omega), hctr_s, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
          hgate_s]
      have hmaj_s : tr₁.isMajor (t + 1) = tr₂.isMajor (t + 1) := by
        rw [hsched₁.majorExec_eq (t + 1), hsched₂.majorExec_eq (t + 1), hgate_s, hreq_s,
          hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hne1_s, hne2_s]
        simp
      have heq : t_start + (d + 1) = t + 1 := by omega
      rw [heq]
      exact ⟨hctr_s, hgate_s, hreq_s, hmaj_s⟩
  intro t h1 h2
  have heq : t_start + (t - t_start) = t := by omega
  have ⟨hctr, hgate, hreq, hmaj⟩ := hcore (t - t_start) (by omega)
  rw [heq] at hctr hgate hreq hmaj
  have hcum := hcum_eq t h2
  refine ⟨hctr, hgate, hreq, hmaj, hcum, ?_, ?_⟩
  · intro k; unfold MajorRequestedAtAllocIdx; rw [hreq, hcum]
  · intro k; unfold MajorExecutedAtAllocIdx; rw [hmaj, hcum]

/-- **Corollary (`theorem_26_2b_outermost_safepoint_req_eq_exec`)**:
    When a `FullAIMajorSchedule` trace executes at unblocked outermost safe points (`canFlush = true`,
    `flushPoint = true`, `pending = .none`, `explicitGc = false`) with `S_old` continuously non-empty
    across `[t_start, t_end]`, EVERY Major request executes immediately at the exact same step and
    allocation index (`tr.majorReq t = tr.isMajor t`), recovering the pure 6-tuple `T_major_AI` trigger! -/
theorem theorem_26_2b_outermost_safepoint_req_eq_exec {TG : TypeGraph}
    (tr : FullAITrace TG) (hsched : FullAIMajorSchedule tr)
    (t_start t_end : Nat)
    (hpend0 : (tr.gate t_start).pending = .none)
    (hopen : ∀ t, t_start ≤ t → t ≤ t_end →
      (tr.state t).sOld ≠ [] ∧
      tr.explicitGc t = false ∧
      tr.flushPoint t = true ∧
      (tr.gate t).canFlush = true) :
    ∀ t, t_start ≤ t → t ≤ t_end →
      (tr.gate t).pending = .none ∧
      tr.isMajor t = tr.majorReq t ∧
      (∀ k, MajorRequestedAtAllocIdx tr t k ↔ MajorExecutedAtAllocIdx tr t k) := by
  have hnotEmpty : ∀ {α : Type} {l : List α}, l ≠ [] → l.isEmpty = false := by
    intro α l h; cases l with | nil => exact absurd rfl h | cons _ _ => rfl
  have hpend : ∀ d, t_start + d ≤ t_end → (tr.gate (t_start + d)).pending = .none := by
    intro d
    induction d with
    | zero => intro _; simpa using hpend0
    | succ d _ =>
      intro hle
      have hprev := hopen (t_start + d) (by omega) (by omega)
      have heq : t_start + (d + 1) = t_start + d + 1 := by omega
      rw [heq, hsched.pending_succ (t_start + d), hprev.2.2.1, hprev.2.2.2]
      rfl
  intro t h1 h2
  have heq : t_start + (t - t_start) = t := by omega
  have hpt : (tr.gate t).pending = .none := by
    have h := hpend (t - t_start) (by omega); rwa [heq] at h
  have ho := hopen t h1 h2
  have hcf := ho.2.2.2
  have hinGc : (tr.gate t).inGc = false := by
    unfold DeferGate.canFlush at hcf
    cases h : (tr.gate t).inGc <;> simp [h] at hcf ⊢
  have hne : (tr.state t).sOld.isEmpty = false := hnotEmpty ho.1
  have hmaj_eq : tr.isMajor t = tr.majorReq t := by
    rw [hsched.majorExec_eq t]
    unfold fullAIMajorExecPred fullAILatchedPending
    simp only [ho.2.2.1, hcf, hinGc, hpt, hne, Bool.not_false, Bool.or_true, Bool.and_true,
      Bool.true_and, Bool.false_eq_true, ite_false]
    cases tr.majorReq t <;> cases tr.minorReq t <;> rfl
  refine ⟨hpt, hmaj_eq, fun k => ?_⟩
  unfold MajorRequestedAtAllocIdx MajorExecutedAtAllocIdx
  rw [hmaj_eq]

/-! ### 5.10.3 Machine-Proved 4-Step Backstop-Clock Divergence Regression Theorem (Audit p. 5) -/

/-- Concrete 4-object post-Major state on `dir4bTG` modeling the Audit p. 5 heap mechanism:
    `0` (`a`), `1` (`b`) form the sole cycle `0 <-> 1` (`slot 0`); `2` (`t`) is the rooted target;
    `3` (`x`) represents the `N - 1` rooted acyclic cycle-capable objects.
    After synchronized `MajorGC`, Base keeps `sOld = [0, 1]` while DFS-FVS keeps `sOld = [0]`. -/
def ce26_postMajorState (fvsCompressed : Bool) : SafeState where
  liveIds := [0, 1, 2, 3]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 2, false, fun s => if s = 0 then some (Val.ptr 1) else if s = 1 then some Val.null else none, false, true⟩
    else if o = 1 then some ⟨0, 2, false, fun s => if s = 0 then some (Val.ptr 0) else if s = 1 then some Val.null else none, false, !fvsCompressed⟩
    else if o = 2 then some ⟨0, 1, false, fun s => if s = 0 ∨ s = 1 then some Val.null else none, false, false⟩
    else if o = 3 then some ⟨0, 1, false, fun s => if s = 0 ∨ s = 1 then some Val.null else none, false, false⟩
    else none
  heap_dom := fun o => by
    by_cases h0 : o = 0
    · subst h0; simp
    · by_cases h1 : o = 1
      · subst h1; simp
      · by_cases h2 : o = 2
        · subst h2; simp
        · by_cases h3 : o = 3
          · subst h3; simp
          · simp [h0, h1, h2, h3]
  roots := fun o => if o < 4 then 1 else 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := []
  sNew_nodup := by decide
  sOld := if fvsCompressed then [0] else [0, 1]
  sOld_nodup := by cases fvsCompressed <;> decide
  allocCtr := 0

private theorem ce26_postMajorState_edges (fvs : Bool) :
    ((ce26_postMajorState fvs).G_heap dir4bTG).edges = [⟨0, 0, 1⟩, ⟨1, 0, 0⟩] := by
  cases fvs <;> decide

theorem ce26_postMajorState_wf (fvs : Bool) : WF dir4bTG (ce26_postMajorState fvs) := by
  have hin0 : inDeg ((ce26_postMajorState fvs).G_heap dir4bTG) 0 = 1 := by
    unfold inDeg; rw [ce26_postMajorState_edges]; decide
  have hin1 : inDeg ((ce26_postMajorState fvs).G_heap dir4bTG) 1 = 1 := by
    unfold inDeg; rw [ce26_postMajorState_edges]; decide
  have hin2 : inDeg ((ce26_postMajorState fvs).G_heap dir4bTG) 2 = 0 := by
    unfold inDeg; rw [ce26_postMajorState_edges]; decide
  have hin3 : inDeg ((ce26_postMajorState fvs).G_heap dir4bTG) 3 = 0 := by
    unfold inDeg; rw [ce26_postMajorState_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce26_postMajorState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp [dir4bTG]
        · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
      · by_cases h1 : o = 1
        · subst h1; simp only [ce26_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp [dir4bTG]
          · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
        · by_cases h2 : o = 2
          · subst h2; simp only [ce26_postMajorState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
            by_cases hs : s = 0 ∨ s = 1 <;> simp [dir4bTG, hs]
          · by_cases h3 : o = 3
            · subst h3; simp only [ce26_postMajorState, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
              by_cases hs : s = 0 ∨ s = 1 <;> simp [dir4bTG, hs]
            · simp [ce26_postMajorState, h0, h1, h2, h3] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce26_postMajorState, ite_true, Option.some.injEq] at hr; subst hr; change 2 = inDeg _ 0 + 1; omega
      · by_cases h1 : o = 1
        · subst h1; simp only [ce26_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; change 2 = inDeg _ 1 + 1; omega
        · by_cases h2 : o = 2
          · subst h2; simp only [ce26_postMajorState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; change 1 = inDeg _ 2 + 1; omega
          · by_cases h3 : o = 3
            · subst h3; simp only [ce26_postMajorState, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; change 1 = inDeg _ 3 + 1; omega
            · simp [ce26_postMajorState, h0, h1, h2, h3] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce26_postMajorState, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · by_cases h1 : o = 1
        · subst h1; simp only [ce26_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
        · by_cases h2 : o = 2
          · subst h2; simp only [ce26_postMajorState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
          · by_cases h3 : o = 3
            · subst h3; simp only [ce26_postMajorState, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
            · simp [ce26_postMajorState, h0, h1, h2, h3] at hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce26_postMajorState, ite_true, Option.some.injEq] at hr; subst hr; dsimp; omega
      · by_cases h1 : o = 1
        · subst h1; simp only [ce26_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; dsimp; omega
        · by_cases h2 : o = 2
          · subst h2; simp only [ce26_postMajorState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; dsimp; omega
          · by_cases h3 : o = 3
            · subst h3; simp only [ce26_postMajorState, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; dsimp; omega
            · simp [ce26_postMajorState, h0, h1, h2, h3] at hr
    i3_root_closure := fun o ho => by
      by_cases hlt : o < 4
      · match o with
        | 0 | 1 | 2 | 3 => simp [ce26_postMajorState]
      · simp [ce26_postMajorState, hlt] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce26_postMajorState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; simp [ce26_postMajorState]
        · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
      · by_cases h1 : o = 1
        · subst h1; simp only [ce26_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; simp [ce26_postMajorState]
          · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
        · by_cases h2 : o = 2
          · subst h2; simp only [ce26_postMajorState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
            by_cases hs : s = 0 ∨ s = 1 <;> simp [hs] at hval
          · by_cases h3 : o = 3
            · subst h3; simp only [ce26_postMajorState, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
              by_cases hs : s = 0 ∨ s = 1 <;> simp [hs] at hval
            · simp [ce26_postMajorState, h0, h1, h2, h3] at hr
    i3_weak_closure := fun _ _ h => by simp [ce26_postMajorState] at h
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce26_postMajorState, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · by_cases h1 : o = 1
        · subst h1; simp only [ce26_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
        · by_cases h2 : o = 2
          · subst h2; simp only [ce26_postMajorState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
          · by_cases h3 : o = 3
            · subst h3; simp only [ce26_postMajorState, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
            · simp [ce26_postMajorState, h0, h1, h2, h3] at hr
    i4_disjoint := fun _ ⟨h, _⟩ => by cases h
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h
      · cases h
      · cases fvs <;> simp only [ce26_postMajorState, ite_true, Bool.false_eq_true, ite_false,
          List.mem_cons, List.not_mem_nil, or_false] at h
        · rcases h with rfl | rfl <;> decide
        · subst h; decide
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce26_postMajorState, ite_true, Option.some.injEq] at hr; subst hr
        cases fvs <;> simp [SafeState.witnesses, ce26_postMajorState]
      · by_cases h1 : o = 1
        · subst h1; simp only [ce26_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          cases fvs <;> simp [SafeState.witnesses, ce26_postMajorState]
        · by_cases h2 : o = 2
          · subst h2; simp only [ce26_postMajorState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
            cases fvs <;> simp [SafeState.witnesses, ce26_postMajorState]
          · by_cases h3 : o = 3
            · subst h3; simp only [ce26_postMajorState, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide, show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
              cases fvs <;> simp [SafeState.witnesses, ce26_postMajorState]
            · simp [ce26_postMajorState, h0, h1, h2, h3] at hr
    i5_dfvs := fun v hcyc => by
      have hE : (inducedSubgraph ((ce26_postMajorState fvs).G_heap dir4bTG)
          (fun x => ¬ (ce26_postMajorState fvs).witnesses x)).edges = [] := by
        cases fvs <;> decide
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
    i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
      rw [ce26_postMajorState_edges] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp only [ce26_postMajorState, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
      · simp only [ce26_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      rw [ce26_postMajorState_edges] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp only [ce26_postMajorState, ite_true, show (1 : ObjId) ≠ 0 by decide, ite_false, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by dsimp; decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce26_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by dsimp; decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }

/-- **Concrete Heap-Level 4-Step Mechanism (`ce26_heap_4step_mechanism`)**:
    Mechanizes Steps 1–4 of Audit p. 5 directly on `SafeState` + `WF` + `execStoreCopy` +
    `minorGC` + `execClearSlot` + `execDropRoot`:
    - Step 2 writes (`x.f = t`, `b.g = t`, barrier active): Base gets `sNew = [3]` (`+1`),
      while DFS-FVS gets `sNew = [1, 3]` (`+2`, extra witness `b = 1`!);
    - Step 3 DFS-FVS `minorGC`: reclaims **0 objects** (`res.2.1 = 0`, `liveIds = [0, 1, 2, 3]`),
      prunes acyclic witness `3`, and promotes `1` to `sOld`, so BOTH sides have `sOld = [0, 1]`
      and identical `liveIds`, while Base still has `sNew = [3] ≠ []` and DFS-FVS has `sNew = []`;
    - Step 4 clear `a, b` slots & drop roots: BOTH sides free `{0, 1}` (`liveIds = [2, 3]`) and
      simultaneously empty `sOld = []`, leaving Base with `sNew = [3] ≠ []` and DFS-FVS with `sNew = []`! -/
theorem ce26_heap_4step_mechanism :
    let step2 := fun σ =>
      let σ1 := execStoreCopy dir4bTG σ 3 0 (Val.ptr 2) .barrier
      execStoreCopy dir4bTG σ1 1 1 (Val.ptr 2) .barrier
    let step4 := fun σ =>
      let σ1 := execClearSlot dir4bTG σ 0 0
      let σ2 := execClearSlot dir4bTG σ1 1 0
      let σ3 := execClearSlot dir4bTG σ2 1 1
      let σ4 := execDropRoot dir4bTG σ3 0
      execDropRoot dir4bTG σ4 1
    let σB2 := step2 (ce26_postMajorState false)
    let σF2 := step2 (ce26_postMajorState true)
    let resF3 := minorGC dir4bTG (baseSurvivorOp dir4bTG) σF2
    let σF3 := resF3.1
    let σB4 := step4 σB2
    let σF4 := step4 σF3
    WF dir4bTG (ce26_postMajorState false) ∧
    WF dir4bTG (ce26_postMajorState true) ∧
    -- Step 2: Base has 1 new witness `[3]`, DFS-FVS has 2 new witnesses `[1, 3]`
    σB2.sNew = [3] ∧ σB2.sOld = [0, 1] ∧
    σF2.sNew = [1, 3] ∧ σF2.sOld = [0] ∧
    -- Step 3: DFS-FVS MinorGC reclaims 0 objects, prunes acyclic `3`, promotes `1` into `sOld`
    resF3.2.1 = 0 ∧
    σF3.liveIds = [0, 1, 2, 3] ∧ σB2.liveIds = [0, 1, 2, 3] ∧
    σF3.sOld = [0, 1] ∧ σF3.sNew = [] ∧
    -- Step 4: clearing & dropping `0, 1` frees both and empties `sOld` simultaneously on both sides
    σB4.liveIds = [2, 3] ∧ σF4.liveIds = [2, 3] ∧
    σB4.sOld = [] ∧ σF4.sOld = [] ∧
    σB4.sNew = [3] ∧ σF4.sNew = [] := by
  intro step2 step4 σB2 σF2 resF3 σF3 σB4 σF4
  have hB2_sNew : σB2.sNew = [3] := by decide
  have hB2_sOld : σB2.sOld = [0, 1] := by decide
  have hB2_live : σB2.liveIds = [0, 1, 2, 3] := by decide
  have hF2_sNew : σF2.sNew = [1, 3] := by decide
  have hF2_sOld : σF2.sOld = [0] := by decide
  have hF2_live : σF2.liveIds = [0, 1, 2, 3] := by decide
  have hF2_edges : (σF2.G_heap dir4bTG).edges = [⟨0, 0, 1⟩, ⟨1, 0, 0⟩, ⟨1, 1, 2⟩, ⟨3, 0, 2⟩] := by decide
  have hF2_Gcyc : (σF2.G_cyc dir4bTG).edges = [⟨0, 0, 1⟩, ⟨1, 0, 0⟩, ⟨1, 1, 2⟩, ⟨3, 0, 2⟩] := by decide
  -- Show `WF dir4bTG σF2` by stepping from `ce26_postMajorState_wf true` via `storeCopy_barrier_preserves_wf`.
  let σF1 := execStoreCopy dir4bTG (ce26_postMajorState true) 3 0 (Val.ptr 2) .barrier
  have hwf_F1 : WF dir4bTG σF1 :=
    (storeCopy_barrier_preserves_wf (ce26_postMajorState_wf true)
      (u := 3) (ru := ⟨0, 1, false, fun s => if s = 0 ∨ s = 1 then some Val.null else none, false, false⟩)
      (s := 0) (y := Val.ptr 2) rfl (by decide) (fun v hv => by cases hv; decide)
      (fun ru v rv hru hv hrv => by
        cases hv
        simp only [ce26_postMajorState, show (3 : ObjId) ≠ 0 by decide, show (3 : ObjId) ≠ 1 by decide,
          show (3 : ObjId) ≠ 2 by decide, ite_false, ite_true, Option.some.injEq] at hru
        simp only [ce26_postMajorState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide,
          ite_false, ite_true, Option.some.injEq] at hrv
        subst hru; subst hrv
        exact ⟨fun hp => by simp [dir4bTG] at hp,
          fun _ => ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩⟩)
      (receiverExternalRootAnchor_of_direct_root (by decide) (by decide))
      (fun _ _ => by decide)).1
  have ⟨r1_F1, hr1_F1⟩ : ∃ r, σF1.heap 1 = some r := by
    have hne := (σF1.heap_dom 1).mpr (by decide)
    cases h : σF1.heap 1 with
    | none => simp [h] at hne
    | some r => exact ⟨r, rfl⟩
  have hr1_ty : r1_F1.ty = 0 := by
    have h : (σF1.heap 1).map ObjRecord.ty = some 0 := by decide
    rw [hr1_F1] at h; simpa using h
  have hwf_F2 : WF dir4bTG σF2 :=
    (storeCopy_barrier_preserves_wf hwf_F1 (u := 1) (ru := r1_F1) (s := 1) (y := Val.ptr 2)
      hr1_F1 (by rw [hr1_ty]; decide) (fun v hv => by cases hv; decide)
      (fun ru v rv hru hv hrv => by
        cases hv
        have hty1 : ru.ty = 0 := by
          have h : (σF1.heap 1).map ObjRecord.ty = some 0 := by decide
          rw [hru] at h; simpa using h
        have hty2 : rv.ty = 0 := by
          have h : (σF1.heap 2).map ObjRecord.ty = some 0 := by decide
          rw [hrv] at h; simpa using h
        rw [hty1, hty2]
        exact ⟨fun hp => by simp [dir4bTG] at hp,
          fun _ => ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩⟩)
      (receiverExternalRootAnchor_of_direct_root (by decide) (by decide))
      (fun _ _ => by decide)).1
  -- Evaluate `resF3 = minorGC dir4bTG (baseSurvivorOp dir4bTG) σF2` via `collectRound_eval_zero`!
  have hF2_roots : ∀ o, o < 4 → σF2.roots o = 1 := by
    intro o ho
    match o with
    | 0 | 1 | 2 | 3 => decide
  have hM_iff : ∀ v, markGrayM dir4bTG σF2 (roundSeeds dir4bTG σF2 false (fun _ => False)) v ↔
      v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
    intro v
    constructor
    · rintro ⟨s, hs, hs_cyc, hr⟩
      have hmem : v ∈ σF2.liveIds := SafeState.isCycObj_mem_liveIds (markGrayM_subset_cyc ⟨s, hs, hs_cyc, hr⟩)
      rw [hF2_live] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact hmem
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, Or.inl (by simp [roundW0, hF2_sNew]), by decide,
          Reach.single ⟨⟨1, 0, 0⟩, by rw [hF2_Gcyc]; decide, rfl, rfl⟩⟩
      · exact ⟨1, Or.inl (by simp [roundW0, hF2_sNew]), by decide, Reach.refl 1⟩
      · exact ⟨1, Or.inl (by simp [roundW0, hF2_sNew]), by decide,
          Reach.single ⟨⟨1, 1, 2⟩, by rw [hF2_Gcyc]; decide, rfl, rfl⟩⟩
      · exact ⟨3, Or.inl (by simp [roundW0, hF2_sNew]), by decide, Reach.refl 3⟩
  letI dM : DecidablePred (markGrayM dir4bTG σF2 (roundSeeds dir4bTG σF2 false (fun _ => False))) := decPred _
  have hD_iff : ∀ v, rescueD dir4bTG σF2 (markGrayM dir4bTG σF2 (roundSeeds dir4bTG σF2 false (fun _ => False))) v ↔
      v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
    intro v
    constructor
    · intro hD; exact (hM_iff v).mp (rescueD_subset_M hD)
    · intro hv
      have hMv : markGrayM dir4bTG σF2 (roundSeeds dir4bTG σF2 false (fun _ => False)) v := (hM_iff v).mpr hv
      have hroot : σF2.roots v = 1 := by
        rcases hv with rfl | rfl | rfl | rfl <;> exact hF2_roots _ (by decide)
      have htr : trialRc dir4bTG σF2 (markGrayM dir4bTG σF2 (roundSeeds dir4bTG σF2 false (fun _ => False))) v > 0 := by
        rw [lemma_2_5_trialRc_exact hwf_F2 hMv, hroot]; omega
      exact rescueD0_subset_rescueD ⟨hMv, htr⟩
  have hG_emp : ∀ v ∈ σF2.liveIds, ¬ whiteGamma dir4bTG σF2 (markGrayM dir4bTG σF2 (roundSeeds dir4bTG σF2 false (fun _ => False))) v := by
    intro v _ ⟨hM, hnotD⟩
    exact hnotD ((hD_iff v).mpr ((hM_iff v).mp hM))
  letI dD : DecidablePred (rescueD dir4bTG σF2 (markGrayM dir4bTG σF2 (roundSeeds dir4bTG σF2 false (fun _ => False)))) := decPred _
  have h3_not_cyc : ¬ Cyclic (inducedSubgraph (σF2.G_cyc dir4bTG)
      (rescueD dir4bTG σF2 (markGrayM dir4bTG σF2 (roundSeeds dir4bTG σF2 false (fun _ => False))))) 3 := by
    intro hcyc
    have hno_in3 : ∀ a b, Reach (inducedSubgraph (σF2.G_cyc dir4bTG)
        (rescueD dir4bTG σF2 (markGrayM dir4bTG σF2 (roundSeeds dir4bTG σF2 false (fun _ => False))))) a b →
        a = 2 → b = 2 := by
      intro a b hr
      induction hr with
      | refl => exact id
      | step hadj _ ih =>
        intro ha; subst ha
        obtain ⟨e, he, hs, _⟩ := hadj
        have hec := (mem_inducedSubgraph_edges.mp he).1
        rw [hF2_Gcyc] at hec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hec
        rcases hec with rfl | rfl | rfl | rfl <;> simp at hs
    cases hcyc with
    | single hadj =>
      obtain ⟨e, he, hs, hd⟩ := hadj
      have hec := (mem_inducedSubgraph_edges.mp he).1
      rw [hF2_Gcyc] at hec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hec
      rcases hec with rfl | rfl | rfl | rfl <;> simp at hs hd
    | step hadj hr =>
      obtain ⟨e, he, hs, hd⟩ := hadj
      have hec := (mem_inducedSubgraph_edges.mp he).1
      rw [hF2_Gcyc] at hec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hec
      rcases hec with rfl | rfl | rfl | rfl
      · simp at hs
      · simp at hs
      · simp at hs
      · have h2 : (3 : ObjId) = 2 := hno_in3 _ 3 hr.toReach (by simpa using hd.symm)
        cases h2
  have hS2_iff : ∀ v,
      ((roundSOld1 σF2 false v ∧ ¬ rescueD dir4bTG σF2 (markGrayM dir4bTG σF2 (roundSeeds dir4bTG σF2 false (fun _ => False))) v) ∨
        (baseSurvivorOp dir4bTG).select σF2 (roundW0 σF2 false)
          (rescueD dir4bTG σF2 (markGrayM dir4bTG σF2 (roundSeeds dir4bTG σF2 false (fun _ => False))))
          (roundSOld1 σF2 false) v) ↔ (v = 0 ∨ v = 1) := by
    intro v
    simp only [roundSOld1, roundW0, Bool.false_eq_true, ite_false, hF2_sNew, hF2_sOld,
      List.mem_cons, List.not_mem_nil, or_false, baseSurvivorOp, baseSurvivorSelect]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl | rfl, _, hcyc⟩)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hcyc h3_not_cyc
    · rintro (rfl | rfl)
      · exact Or.inr (Or.inl ⟨rfl, (hD_iff 0).mpr (Or.inl rfl)⟩)
      · refine Or.inr (Or.inr ⟨Or.inl rfl, (hD_iff 1).mpr (Or.inr (Or.inl rfl)), ?_⟩)
        have h10 : Adj (inducedSubgraph (σF2.G_cyc dir4bTG)
            (rescueD dir4bTG σF2 (markGrayM dir4bTG σF2 (roundSeeds dir4bTG σF2 false (fun _ => False))))) 1 0 :=
          ⟨(⟨1, 0, 0⟩ : Edge ObjId SlotId), mem_inducedSubgraph_edges.mpr ⟨by rw [hF2_Gcyc]; decide,
            (hD_iff 1).mpr (Or.inr (Or.inl rfl)), (hD_iff 0).mpr (Or.inl rfl)⟩, rfl, rfl⟩
        have h01 : Adj (inducedSubgraph (σF2.G_cyc dir4bTG)
            (rescueD dir4bTG σF2 (markGrayM dir4bTG σF2 (roundSeeds dir4bTG σF2 false (fun _ => False))))) 0 1 :=
          ⟨(⟨0, 0, 1⟩ : Edge ObjId SlotId), mem_inducedSubgraph_edges.mpr ⟨by rw [hF2_Gcyc]; decide,
            (hD_iff 0).mpr (Or.inl rfl), (hD_iff 1).mpr (Or.inr (Or.inl rfl))⟩, rfl, rfl⟩
        exact ReachPlus.step h10 (ReachPlus.single h01)
  have hresF3_eq : resF3 = (phase2bState σF2 false (fun v => v = 0 ∨ v = 1), 0, []) :=
    collectRound_eval_zero (baseSurvivorOp dir4bTG) false (fun _ => False) (fun v => v = 0 ∨ v = 1)
      ⟨1, by rw [hF2_live]; decide, Or.inl (by simp [roundW0, hF2_sNew])⟩ hG_emp hS2_iff
  have hσF3_eq : σF3 = phase2bState σF2 false (fun v => v = 0 ∨ v = 1) := by
    dsimp only [σF3]; rw [hresF3_eq]
  refine ⟨ce26_postMajorState_wf false, ce26_postMajorState_wf true,
    hB2_sNew, hB2_sOld, hF2_sNew, hF2_sOld,
    by rw [hresF3_eq],
    by rw [hσF3_eq]; decide, hB2_live,
    by rw [hσF3_eq]; decide, by rw [hσF3_eq]; decide,
    by decide, by dsimp only [σF4]; rw [hσF3_eq]; decide,
    by decide, by dsimp only [σF4]; rw [hσF3_eq]; decide,
    by decide, by dsimp only [σF4]; rw [hσF3_eq]; decide⟩

private theorem runCycleAllocs_wonly_base (st0 : AISchedulerState) (L : Nat → Nat)
    (hso : st0.sOldNonEmpty = false) (hsn : st0.sNewNonEmpty = true)
    (hwc : st0.wOnlyAllocs = 0) (hwb : st0.wOnlyLiveBase = 0)
    (hL0 : L 0 ≥ 1) :
    ∀ k ≥ 1,
      st0.runCycleAllocsWitnessAI L k =
        ({ st0 with
           totalCycleAllocs := st0.totalCycleAllocs + k
           wOnlyAllocs := k
           wOnlyLiveBase := L 0 },
         decide (k ≥ T_backstop (L 0))) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [AISchedulerState.runCycleAllocsWitnessAI, AISchedulerState.noteCycleAllocWitnessAI,
        hso, Bool.false_eq_true, ite_false, hsn, ite_true, hwb, beq_self_eq_true, hwc,
        Nat.zero_add]
    | succ m' =>
      have hprev := ih (by omega)
      have hne0 : (L 0 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hstep : st0.runCycleAllocsWitnessAI L (m' + 2) =
          (st0.runCycleAllocsWitnessAI L (m' + 1)).1.noteCycleAllocWitnessAI (L (m' + 1)) := rfl
      rw [hstep, hprev]
      simp only [AISchedulerState.noteCycleAllocWitnessAI, hso, Bool.false_eq_true, ite_false,
        hsn, ite_true, hne0, Nat.add_assoc]

private theorem runCycleAllocs_empty_fvs (st0 : AISchedulerState) (L : Nat → Nat)
    (hso : st0.sOldNonEmpty = false) (hsn : st0.sNewNonEmpty = false)
    (hwc : st0.wOnlyAllocs = 0) (hwb : st0.wOnlyLiveBase = 0) :
    ∀ k,
      st0.runCycleAllocsWitnessAI L k =
        ({ st0 with totalCycleAllocs := st0.totalCycleAllocs + k }, false) := by
  intro k
  induction k with
  | zero =>
    simp [AISchedulerState.runCycleAllocsWitnessAI]
  | succ m ih =>
    have hstep : st0.runCycleAllocsWitnessAI L (m + 1) =
        (st0.runCycleAllocsWitnessAI L m).1.noteCycleAllocWitnessAI (L m) := rfl
    rw [hstep, ih]
    cases st0 with
    | mk sn so ac tc ml bm bmin wa wb g =>
      simp only at hso hsn hwc hwb
      subst hso; subst hsn; subst hwc; subst hwb
      simp only [AISchedulerState.noteCycleAllocWitnessAI, Bool.false_eq_true, ite_false,
        Nat.add_assoc]

/-- **4-Step Backstop-Clock Divergence Regression Theorem (`theorem_26_4step_backstop_clock_divergence`, Audit p. 5)**:
    Machine-proves the FULL Audit p. 5 trajectory at exact scale `N = B_max = 2^20 = 1,048,576`,
    `L_init = 2N = 2,097,152` using the exact concrete `AISchedulerState` runtime update laws
    (valid for EVERY `b_min b_maj_pre : Nat` and `minorBackoffEnabled : Bool`):
    1. **Step 1**: Synchronized `MajorGC` leaves identical `L_base = 2N`, identical `b_maj`,
       `allocCtr = 0`, `wOnly = (0, 0)`, with Base `S_old = {a, b}` and DFS-FVS `S_old = {a}`;
    2. **Step 2**: `N - 1` unelided writes to acyclic objects + `b.g = t` (0 allocations) give
       Base `|S_new| = N - 1 < N = T_minor_AI(2N, b_min)` vs DFS-FVS `|S_new| = N ≥ N`;
    3. **Step 3**: DFS-FVS alone executes `MinorGC` (`reclaimed = 0`, `sOldWasEmpty = false`,
       `sOldAfter = true`), preserving `L_base = 2N` AND `b_maj`, emptying `S_new`, and promoting
       `b` so both have `S_old = {a, b}` while Base still has `S_new ≠ ∅` (`N - 1` witnesses)
       and DFS-FVS has `S_new = ∅` (**with identical `0` MinorGC reclamations on both sides**);
    4. **Step 4**: Clearing and dropping `a, b` empties `S_old` simultaneously on both sides
       (`L = 2N - 2 = 2,097,150`), resetting `allocCtr = 0` and `L_base = 0` on both; then
       allocating `k = 1, ..., 2N - 1` rooted empty cycle-capable objects (`L(k) = (2N - 2) + k`):
       - Before **EVERY** allocation check `1 ≤ k ≤ 2N - 1`, the 6-tuple
         `(S_old ≠ ∅, isCycAlloc, alloc_ctr, L_base, L, b_maj)` is **bit-identical** on both sides!
       - For every `1 ≤ k < 2N - 1`, neither side requests `MajorGC`;
       - At **exact first divergence `k = 2N - 1 = 2,097,151`**:
         - `L = 4N - 3 = 4,194,301`, `alloc_ctr = 0`, `L_base = 0`, identical `b_maj` on both;
         - **Base**: `w_only_allocs = 2,097,151`, `w_only_live_base = 2,097,151`, **`reqMajor = true`**;
         - **DFS-FVS**: `w_only_allocs = 0`, `w_only_live_base = 0`, **`reqMajor = false`**! -/
theorem theorem_26_4step_backstop_clock_divergence (b_min b_maj_pre : Nat)
    (minorBackoffEnabled : Bool) :
    let N := B_max
    let L_init := 2 * N
    let stInit : AISchedulerState := ⟨false, false, 0, L_init, 0, b_maj_pre, b_min, 0, 0, ⟨0, 0, false, .none⟩⟩
    -- Step 1: Synchronized MajorGC (`reclaimed = 0`, `total_visited = 2`, `live_after = 2N`, `S_old ≠ ∅`, `S_new = ∅`)
    let stBase1 := stInit.onMajorCollectCompleted L_init false true 0 2
    let stFvs1  := stInit.onMajorCollectCompleted L_init false true 0 2
    -- Step 2: `N - 1` writes to acyclic objects + `b.g = t` (0 allocations)
    let sNewBase2 := N - 1
    let sNewFvs2  := N
    let stBase2 := stBase1.onInsertNew true
    let stFvs2  := stFvs1.onInsertNew true
    -- Step 3: DFS-FVS alone executes MinorGC (`reclaimed = 0`, `sOldWasEmpty = false`, `sNewAfter = false`, `sOldAfter = true`)
    let stBase3 := stBase2
    let stFvs3  := stFvs2.onDrainMinor.onMinorCollectCompleted L_init false false true minorBackoffEnabled 0 (N + 1)
    -- Step 4: Clear & drop `a, b` -> both empty `S_old` simultaneously (`L = 2N - 2`)
    let stBase4 := stBase3.onRemoveAny true true false
    let stFvs4  := stFvs3.onRemoveAny true false false
    -- Step 4 allocation loop: `k`-th allocation (`i = k - 1`) passes `L(i) = (2N - 2) + (i + 1) = (2N - 1) + i`
    let L_stream : Nat → Nat := fun i => (2 * N - 1) + i
    let k_div := 2 * N - 1
    -- Step 1 & 2 exact constants & MinorGC trigger separation
    N = 1048576 ∧
    L_init = 2097152 ∧
    T_minor L_init = N ∧
    T_minor_AI L_init b_min = N ∧
    sNewBase2 < T_minor_AI L_init b_min ∧
    T_minor_AI L_init b_min ≤ sNewFvs2 ∧
    -- Step 3: DFS-FVS MinorGC leaves `L_base` and `b_maj` strictly equal to Base (`0` reclaimed on both!)
    stBase3.majorLiveBase = L_init ∧
    stFvs3.majorLiveBase = L_init ∧
    stBase3.majorBackoff = stFvs3.majorBackoff ∧
    stBase3.sOldNonEmpty = true ∧ stFvs3.sOldNonEmpty = true ∧
    stBase3.sNewNonEmpty = true ∧ stFvs3.sNewNonEmpty = false ∧
    -- Step 4 pre-loop: identical 6-tuple before EVERY allocation check `1 ≤ k ≤ 2N - 1`
    2 * N - 2 = 2097150 ∧
    (∀ k, 1 ≤ k → k ≤ k_div →
      (stBase4.runCycleAllocsWitnessAI L_stream (k - 1)).1.toSixTuple true (L_stream (k - 1)) =
      (stFvs4.runCycleAllocsWitnessAI L_stream (k - 1)).1.toSixTuple true (L_stream (k - 1))) ∧
    -- No divergence strictly before `k = 2N - 1`
    (∀ k, 1 ≤ k → k < k_div →
      (stBase4.runCycleAllocsWitnessAI L_stream k).2 = false ∧
      (stFvs4.runCycleAllocsWitnessAI L_stream k).2 = false) ∧
    -- Exact first divergence at `k = 2N - 1 = 2,097,151` (`L = 4N - 3 = 4,194,301`)
    k_div = 2097151 ∧
    L_stream (k_div - 1) = 4194301 ∧
    (∃ stBaseDiv reqBaseDiv stFvsDiv reqFvsDiv,
      stBase4.runCycleAllocsWitnessAI L_stream k_div = (stBaseDiv, reqBaseDiv) ∧
      stFvs4.runCycleAllocsWitnessAI L_stream k_div = (stFvsDiv, reqFvsDiv) ∧
      stBaseDiv.allocCtr = 0 ∧ stFvsDiv.allocCtr = 0 ∧
      stBaseDiv.majorLiveBase = 0 ∧ stFvsDiv.majorLiveBase = 0 ∧
      stBaseDiv.majorBackoff = stFvsDiv.majorBackoff ∧
      stBaseDiv.wOnlyAllocs = 2097151 ∧ stBaseDiv.wOnlyLiveBase = 2097151 ∧
      stFvsDiv.wOnlyAllocs = 0 ∧ stFvsDiv.wOnlyLiveBase = 0 ∧
      reqBaseDiv = true ∧
      reqFvsDiv = false) := by
  intro N L_init stInit stBase1 stFvs1 sNewBase2 sNewFvs2 stBase2 stFvs2
    stBase3 stFvs3 stBase4 stFvs4 L_stream k_div
  have hBase3_fields :
      stBase3.majorLiveBase = L_init ∧
      stBase3.sOldNonEmpty = true ∧ stBase3.sNewNonEmpty = true := by
    simp [stBase3, stBase2, stBase1, stInit,
      AISchedulerState.onMajorCollectCompleted, AISchedulerState.onInsertNew]
  have hFvs3_fields :
      stFvs3.majorLiveBase = L_init ∧
      stFvs3.sOldNonEmpty = true ∧ stFvs3.sNewNonEmpty = false := by
    simp [stFvs3, stFvs2, stFvs1, stInit,
      AISchedulerState.onMajorCollectCompleted, AISchedulerState.onInsertNew,
      AISchedulerState.onDrainMinor, AISchedulerState.onMinorCollectCompleted]
  have hbm_eq3 : stBase3.majorBackoff = stFvs3.majorBackoff := by
    simp [stBase3, stBase2, stBase1, stFvs3, stFvs2, stFvs1, stInit,
      AISchedulerState.onMajorCollectCompleted, AISchedulerState.onInsertNew,
      AISchedulerState.onDrainMinor, AISchedulerState.onMinorCollectCompleted]
  have hBase4_fields :
      stBase4.sOldNonEmpty = false ∧ stBase4.sNewNonEmpty = true ∧
      stBase4.allocCtr = 0 ∧ stBase4.majorLiveBase = 0 ∧
      stBase4.wOnlyAllocs = 0 ∧ stBase4.wOnlyLiveBase = 0 := by
    simp [stBase4, stBase3, stBase2, stBase1, stInit,
      AISchedulerState.onMajorCollectCompleted, AISchedulerState.onInsertNew,
      AISchedulerState.onRemoveAny]
  have hFvs4_fields :
      stFvs4.sOldNonEmpty = false ∧ stFvs4.sNewNonEmpty = false ∧
      stFvs4.allocCtr = 0 ∧ stFvs4.majorLiveBase = 0 ∧
      stFvs4.wOnlyAllocs = 0 ∧ stFvs4.wOnlyLiveBase = 0 := by
    simp [stFvs4, stFvs3, stFvs2, stFvs1, stInit,
      AISchedulerState.onMajorCollectCompleted, AISchedulerState.onInsertNew,
      AISchedulerState.onDrainMinor, AISchedulerState.onMinorCollectCompleted,
      AISchedulerState.onRemoveAny]
  have hbm_eq4 : stBase4.majorBackoff = stFvs4.majorBackoff := by
    simp [stBase4, stBase3, stBase2, stBase1, stFvs4, stFvs3, stFvs2, stFvs1, stInit,
      AISchedulerState.onMajorCollectCompleted, AISchedulerState.onInsertNew,
      AISchedulerState.onDrainMinor, AISchedulerState.onMinorCollectCompleted,
      AISchedulerState.onRemoveAny]
  have hBase_loop := runCycleAllocs_wonly_base stBase4 L_stream
    hBase4_fields.1 hBase4_fields.2.1
    hBase4_fields.2.2.2.2.1 hBase4_fields.2.2.2.2.2 (by dsimp only [L_stream, N, B_max]; omega)
  have hFvs_loop := runCycleAllocs_empty_fvs stFvs4 L_stream
    hFvs4_fields.1 hFvs4_fields.2.1 hFvs4_fields.2.2.2.2.1 hFvs4_fields.2.2.2.2.2
  have hT_bs : T_backstop (L_stream 0) = k_div := by
    unfold T_backstop; dsimp only [L_stream, k_div, N, B_max]; omega
  have hdiv_ge1 : k_div ≥ 1 := by dsimp only [k_div, N, B_max]; omega
  have hk_div_val : k_div = 2097151 := by show 2 * B_max - 1 = 2097151; unfold B_max; omega
  have hL0_val : L_stream 0 = 2097151 := by show (2 * B_max - 1) + 0 = 2097151; unfold B_max; omega
  refine ⟨rfl,
    by show 2 * B_max = 2097152; unfold B_max; omega,
    by unfold T_minor T_min; dsimp only [L_init, N, B_max]; omega,
    by unfold T_minor_AI T_min; dsimp only [L_init, N, B_max]; omega,
    by unfold T_minor_AI T_min; dsimp only [sNewBase2, L_init, N, B_max]; omega,
    by unfold T_minor_AI T_min; dsimp only [sNewFvs2, L_init, N, B_max]; omega,
    hBase3_fields.1, hFvs3_fields.1, hbm_eq3,
    hBase3_fields.2.1, hFvs3_fields.2.1,
    hBase3_fields.2.2, hFvs3_fields.2.2,
    by show 2 * B_max - 2 = 2097150; unfold B_max; omega,
    ?_, ?_,
    hk_div_val,
    by show (2 * B_max - 1) + ((2 * B_max - 1) - 1) = 4194301; unfold B_max; omega,
    ?_⟩
  · -- Identical 6-tuple before EVERY allocation check `1 ≤ k ≤ 2N - 1`
    intro k hk1 _
    cases km : k - 1 with
    | zero =>
      simp only [AISchedulerState.runCycleAllocsWitnessAI, AISchedulerState.toSixTuple,
        hBase4_fields.1, hFvs4_fields.1, hBase4_fields.2.2.1, hFvs4_fields.2.2.1,
        hBase4_fields.2.2.2.1, hFvs4_fields.2.2.2.1, hbm_eq4]
    | succ m =>
      rw [hBase_loop (m + 1) (by omega), hFvs_loop (m + 1)]
      simp only [AISchedulerState.toSixTuple, hBase4_fields.1, hFvs4_fields.1,
        hBase4_fields.2.2.1, hFvs4_fields.2.2.1, hBase4_fields.2.2.2.1, hFvs4_fields.2.2.2.1, hbm_eq4]
  · -- No divergence strictly before `k = 2N - 1`
    intro k hk1 hklt
    rw [hBase_loop k hk1, hFvs_loop k, hT_bs]
    exact ⟨decide_eq_false (by omega), rfl⟩
  · -- Exact first divergence at `k = 2N - 1 = 2,097,151` (`L = 4N - 3 = 4,194,301`)
    refine ⟨{ stBase4 with totalCycleAllocs := stBase4.totalCycleAllocs + k_div,
                           wOnlyAllocs := k_div,
                           wOnlyLiveBase := L_stream 0 },
            true,
            { stFvs4 with totalCycleAllocs := stFvs4.totalCycleAllocs + k_div },
            false,
            ?_, hFvs_loop k_div,
            hBase4_fields.2.2.1, hFvs4_fields.2.2.1,
            hBase4_fields.2.2.2.1, hFvs4_fields.2.2.2.1,
            hbm_eq4, hk_div_val, hL0_val,
            hFvs4_fields.2.2.2.2.1, hFvs4_fields.2.2.2.2.2,
            rfl, rfl⟩
    have hBase_div := hBase_loop k_div hdiv_ge1
    rw [hT_bs, decide_eq_true (Nat.le_refl k_div)] at hBase_div
    exact hBase_div

/-! ### 5.10.4 Complete Theorem 30 Liveness Proof Chain (Audit p. 6) -/

/-- Unreachable ancestor set `U_o(σ) := {x ∈ U(σ) | x →*_{G_heap(σ)} o}` (`SPEC.md` §5.6, Audit p. 6). -/
def unreachAncestors (TG : TypeGraph) (σ : SafeState) (o : ObjId) (x : ObjId) : Prop :=
  SafeState.Unreachable TG σ x ∧ Reach (σ.G_heap TG) x o

/-- Finite cardinality `|U_o(σ)|` over `σ.liveIds`. -/
noncomputable def unreachAncestorsCount (TG : TypeGraph) (σ : SafeState) (o : ObjId) : Nat :=
  letI : DecidablePred (unreachAncestors TG σ o) := decPred _
  cardIn σ.liveIds (unreachAncestors TG σ o)

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a rest ih =>
    intro ys hnd hsub
    rw [List.nodup_cons] at hnd
    have ha_ys : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ rest, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have her : (ys.erase a).length + 1 = ys.length := by
      rw [List.length_erase_of_mem ha_ys]
      have hpos : ys.length ≥ 1 := List.length_pos_of_mem ha_ys
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_ssubset_length_lt {α : Type} [DecidableEq α]
    {xs ys : List α} (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys)
    {s : α} (hs_ys : s ∈ ys) (hs_not_xs : s ∉ xs) :
    xs.length < ys.length := by
  have hsub' : ∀ x ∈ xs, x ∈ ys.erase s := by
    intro x hx
    have hne : x ≠ s := fun h => hs_not_xs (h ▸ hx)
    exact (List.mem_erase_of_ne hne).mpr (hsub x hx)
  have hle := nodup_subset_length_le hnd hsub'
  have her : (ys.erase s).length + 1 = ys.length := by
    rw [List.length_erase_of_mem hs_ys]
    have hpos : ys.length ≥ 1 := List.length_pos_of_mem hs_ys
    omega
  omega

/-- Well-founded stabilization of any monotonically non-increasing `Nat` sequence from `t0`. -/
theorem nat_seq_monotone_stabilizes (f : Nat → Nat) (t0 : Nat)
    (hmono : ∀ t ≥ t0, f (t + 1) ≤ f t) :
    ∃ t_star ≥ t0, ∀ t ≥ t_star, f t = f t_star := by
  have haux : ∀ n t1, f t1 ≤ n → (∀ t ≥ t1, f (t + 1) ≤ f t) →
      ∃ t_star ≥ t1, ∀ t ≥ t_star, f t = f t_star := by
    intro n
    induction n with
    | zero =>
      intro t1 hf1 hm
      refine ⟨t1, Nat.le_refl _, fun t ht => ?_⟩
      have hle : ∀ d, f (t1 + d) ≤ f t1 := by
        intro d
        induction d with
        | zero => exact Nat.le_refl _
        | succ d ih =>
          have heq : t1 + (d + 1) = t1 + d + 1 := by omega
          rw [heq]; exact Nat.le_trans (hm (t1 + d) (by omega)) ih
      have h := hle (t - t1)
      have heq : t1 + (t - t1) = t := by omega
      rw [heq] at h
      omega
    | succ n ih =>
      intro t1 hf1 hm
      by_cases hdrop : ∃ t2 ≥ t1, f t2 ≤ n
      · obtain ⟨t2, ht2, hf2⟩ := hdrop
        obtain ⟨t_star, hts, hconst⟩ := ih t2 hf2 (fun t ht => hm t (by omega))
        exact ⟨t_star, by omega, hconst⟩
      · refine ⟨t1, Nat.le_refl _, fun t ht => ?_⟩
        have hle : ∀ d, f (t1 + d) ≤ f t1 := by
          intro d
          induction d with
          | zero => exact Nat.le_refl _
          | succ d ihd =>
            have heq : t1 + (d + 1) = t1 + d + 1 := by omega
            rw [heq]; exact Nat.le_trans (hm (t1 + d) (by omega)) ihd
        have ht_le : f t ≤ f t1 := by
          have h := hle (t - t1)
          have heq : t1 + (t - t1) = t := by omega
          rwa [heq] at h
        have ht_gt : ¬ f t ≤ n := fun hle_n => hdrop ⟨t, ht, hle_n⟩
        have ht1_gt : ¬ f t1 ≤ n := fun hle_n => hdrop ⟨t1, Nat.le_refl _, hle_n⟩
        omega
  exact haux (f t0) t0 (Nat.le_refl _) hmono

private theorem reach_to_unreach_backward_of_anchored_edges {TG : TypeGraph} {σ σ' : SafeState}
    (hedges : ∀ e ∈ (σ'.G_heap TG).edges,
      e ∈ (σ.G_heap TG).edges ∨ SafeState.Reach_heap TG σ e.dst)
    {o : ObjId} (hUo : SafeState.Unreachable TG σ o) :
    ∀ x, Reach (σ'.G_heap TG) x o →
      ¬ SafeState.Reach_heap TG σ x ∧ Reach (σ.G_heap TG) x o := by
  intro x hwalk
  revert hUo
  induction hwalk with
  | refl =>
    intro hUo
    exact ⟨hUo.2, Reach.refl _⟩
  | @step p q w hadj _ ih =>
    intro hUo
    have ⟨hq_not_reach, hq_to_o⟩ := ih hUo
    obtain ⟨e, he, hsrc, hdst⟩ := hadj
    rcases hedges e he with he0 | hdst_reach
    · have hp_not_reach : ¬ SafeState.Reach_heap TG σ p := by
        intro ⟨_, r0, hr0, hpath⟩
        exact hq_not_reach ⟨hdst ▸ ((σ.G_heap TG).edges_valid e he0).2, r0, hr0,
          hpath.trans (Reach.single ⟨e, he0, hsrc, hdst⟩)⟩
      exact ⟨hp_not_reach, Reach.step ⟨e, he0, hsrc, hdst⟩ hq_to_o⟩
    · exact absurd (hdst ▸ hdst_reach) hq_not_reach

private theorem cascadeReleaseFuel_isArc_backward (TG : TypeGraph) :
    ∀ fuel (σ : SafeState) (Q popped : List ObjId) (pops frees : Nat) (x : ObjId),
      (cascadeReleaseFuel TG fuel σ Q popped pops frees).1.isArc x = true → σ.isArc x = true := by
  intro fuel
  induction fuel with
  | zero => intros _ _ _ _ _ _ h; exact h
  | succ fuel ih =>
    intro σ Q popped pops frees x hx
    cases Q with
    | nil => exact hx
    | cons z rest =>
      dsimp only [cascadeReleaseFuel] at hx
      have h1 := ih _ _ _ _ _ x hx
      unfold cascadeStep at h1
      cases hrz : σ.heap z with
      | none => simpa [hrz] using h1
      | some rz =>
        by_cases hgt : rz.rc > 1
        · simp only [hrz, hgt, ite_true] at h1
          unfold SafeState.setRc SafeState.updateObj at h1
          unfold SafeState.isArc at h1 ⊢
          by_cases hxz : x = z
          · subst hxz; simp only [ite_true, hrz, Option.map_some] at h1 ⊢; exact h1
          · simpa [hxz] using h1
        · simp only [hrz, hgt, ite_false] at h1
          unfold SafeState.deleteObj at h1
          unfold SafeState.isArc at h1 ⊢
          by_cases hxz : x = z
          · subst hxz; simp at h1
          · simpa [hxz] using h1

private theorem cascadeReleaseFuel_preserves_sOld_empty (TG : TypeGraph) :
    ∀ fuel (σ : SafeState) (Q popped : List ObjId) (pops frees : Nat),
      σ.sOld = [] → (cascadeReleaseFuel TG fuel σ Q popped pops frees).1.sOld = [] := by
  intro fuel
  induction fuel with
  | zero => intros _ _ _ _ _ h; exact h
  | succ fuel ih =>
    intro σ Q popped pops frees hso
    cases Q with
    | nil => exact hso
    | cons z rest =>
      dsimp only [cascadeReleaseFuel]
      apply ih
      unfold cascadeStep
      cases hrz : σ.heap z with
      | none => exact hso
      | some rz =>
        by_cases hgt : rz.rc > 1
        · simp [hgt, SafeState.setRc, SafeState.updateObj, hso]
        · simp [hgt, SafeState.deleteObj, hso]

private theorem micro4_isArc_backward (TG : TypeGraph) (σ3 : SafeState) (zOld : Option Val) (x : ObjId)
    (hx : (micro4_releaseOld TG σ3 zOld).isArc x = true) : σ3.isArc x = true := by
  unfold micro4_releaseOld at hx
  cases zOld with
  | none => exact hx
  | some val =>
    cases val with
    | null => exact hx
    | scalar => exact hx
    | ptr z =>
      dsimp only at hx
      split at hx
      · exact cascadeReleaseFuel_isArc_backward TG _ σ3 [z] [] 0 0 x hx
      · exact hx

private theorem micro5_isArc_backward (TG : TypeGraph) (σ4 : SafeState) (u : ObjId) (y : Val)
    (π : StoreBarrierPolicy) (x : ObjId)
    (hx : (micro5_witnessBarrier TG σ4 u y π).isArc x = true) : σ4.isArc x = true := by
  unfold micro5_witnessBarrier at hx
  cases π with
  | elide => exact hx
  | barrier =>
    cases y with
    | null => exact hx
    | scalar => exact hx
    | ptr _ =>
      dsimp only at hx
      split at hx
      · unfold SafeState.recordWitness at hx
        split at hx
        · exact hx
        · unfold SafeState.updateObj at hx
          unfold SafeState.isArc at hx ⊢
          by_cases hxu : x = u
          · subst hxu; simp only [ite_true] at hx; cases h : σ4.heap x <;> simp [h] at hx ⊢; exact hx
          · simpa [hxu] using hx
      · exact hx

private theorem validProgramStep_anchored_edges_and_isArc {TG : TypeGraph} {σ σ' : SafeState}
    (hwf : WF TG σ) (hstep : ValidProgramStep TG σ σ') :
    (∀ e ∈ (σ'.G_heap TG).edges, e ∈ (σ.G_heap TG).edges ∨ SafeState.Reach_heap TG σ e.dst) ∧
    (∀ x, SafeState.Unreachable TG σ' x → σ.isArc x = true) := by
  have hroot_reach : ∀ r, σ.rootSupp r → SafeState.Reach_heap TG σ r :=
    fun r hr => ⟨hwf.i3_root_closure r hr, r, hr, Reach.refl r⟩
  cases hstep with
  | @alloc o_new hfresh t =>
    constructor
    · intro e he
      obtain ⟨r, hr, hs_slot, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he
      simp only [execAlloc] at hr
      by_cases hsrc : e.src = o_new
      · subst hsrc; simp only [ite_true, Option.some.injEq] at hr; subst hr; simp [hs_slot] at hval
      · simp only [hsrc, ite_false] at hr
        exact Or.inl (SafeState.mem_heapEdges_iff.mpr
          ⟨r, hr, hs_slot, hval, hwf.i3_heap_closure e.src r e.slot e.dst hr hs_slot hval⟩)
    · intro x hUx'
      have hne : x ≠ o_new := by
        intro heq; subst heq
        apply hUx'.2
        exact ⟨by change x ∈ (execAlloc TG σ x hfresh t).liveIds; simp [execAlloc], x,
          by simp [SafeState.rootSupp, execAlloc], Reach.refl x⟩
      have hx_arc' := hUx'.1
      unfold SafeState.isArc execAlloc at hx_arc'
      simp only [hne, ite_false] at hx_arc'
      exact hx_arc'
  | @addRootAnchored o_arg _ =>
    obtain ⟨_, _, hedges⟩ := execAddRoot_basic TG σ o_arg
    refine ⟨fun e he => Or.inl ((hedges e).mp he), fun x hUx' => ?_⟩
    have hx := hUx'.1
    unfold execAddRoot at hx
    unfold SafeState.isArc at hx ⊢
    cases h0 : σ.heap o_arg with
    | none => simpa [h0, SafeState.incRoot] using hx
    | some r0 =>
      cases himm : r0.immortal with
      | true => simpa [h0, himm, SafeState.incRoot] using hx
      | false =>
        simp only [h0, himm, Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj,
          SafeState.incRoot] at hx
        by_cases hxo : x = o_arg
        · subst hxo; simp only [ite_true, h0, Option.map_some] at hx ⊢; exact hx
        · simpa [hxo] using hx
  | @dropRoot o_d _ =>
    have ⟨hsub, _⟩ := execDropRoot_sub_and_rootSupp TG σ o_d
    refine ⟨fun e he => Or.inl (hsub.2 e he), fun x hUx' => ?_⟩
    have hx := hUx'.1
    unfold execDropRoot at hx; dsimp only at hx
    split at hx
    · exact cascadeReleaseFuel_isArc_backward TG _ (σ.decRoot o_d) [o_d] [] 0 0 x hx
    · exact hx
  | @storeCopy u ru s y π hu _ hs _ hy_reach _ =>
    let σ1 := micro1_copy σ y
    let zOld := micro2_loadOld σ1 u s
    let σ3 := micro3_overwrite σ1 u s y
    let σ4 := micro4_releaseOld TG σ3 zOld
    have h1_edges : ∀ e, e ∈ (σ1.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
      intro e; unfold σ1 micro1_copy
      cases y with
      | null => exact Iff.rfl | scalar => exact Iff.rfl
      | ptr v =>
        dsimp only
        cases σ.heap v with
        | none => exact Iff.rfl
        | some rv =>
          cases h : rv.immortal with
          | false => simp only [h, Bool.false_eq_true, ite_false]; exact SafeState.setRc_G_heap_edges TG σ v (rv.rc + 1) e
          | true => simp only [h, ite_true]
    have hu1 : ∃ ru1, σ1.heap u = some ru1 ∧ ru1.ty = ru.ty := by
      unfold σ1 micro1_copy
      cases y with
      | null => exact ⟨ru, hu, rfl⟩ | scalar => exact ⟨ru, hu, rfl⟩
      | ptr v =>
        dsimp only
        cases σ.heap v with
        | none => exact ⟨ru, hu, rfl⟩
        | some rv =>
          cases h : rv.immortal with
          | true => simp only [h, ite_true]; exact ⟨ru, hu, rfl⟩
          | false =>
            simp only [h, Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj]
            by_cases huv : u = v
            · subst huv; simp only [ite_true, hu, Option.map_some]; exact ⟨_, rfl, rfl⟩
            · simp only [huv, ite_false]; exact ⟨ru, hu, rfl⟩
    obtain ⟨ru1, hru1, hty1⟩ := hu1
    have ⟨hsub4, _⟩ := micro4_sub_and_roots TG σ3 zOld
    have ⟨hedges5, _⟩ := micro5_edges_and_roots TG σ4 u y π
    constructor
    · intro e he'
      have he3 : e ∈ (σ3.G_heap TG).edges := hsub4.2 e ((hedges5 e).mp he')
      rcases (SafeState.setSlot_G_heap_edges TG σ1 hru1 (hty1 ▸ hs) y e).mp he3 with
        ⟨_, _, hy_eq, _⟩ | ⟨he1, _⟩
      · exact Or.inr (hy_reach e.dst hy_eq)
      · exact Or.inl ((h1_edges e).mp he1)
    · intro x hUx'
      have h4 := micro5_isArc_backward TG σ4 u y π x hUx'.1
      have h3 := micro4_isArc_backward TG σ3 zOld x h4
      have h1 : σ1.isArc x = true := by
        unfold σ3 micro3_overwrite SafeState.setSlot SafeState.updateObj at h3
        unfold SafeState.isArc at h3 ⊢
        by_cases hxu : x = u
        · subst hxu; simp only [ite_true] at h3; cases h : σ1.heap x <;> simp [h] at h3 ⊢; exact h3
        · simpa [hxu] using h3
      unfold σ1 micro1_copy at h1
      cases y with
      | null => exact h1 | scalar => exact h1
      | ptr v =>
        dsimp only at h1
        cases hv : σ.heap v with
        | none => simpa [hv] using h1
        | some rv =>
          cases himm : rv.immortal with
          | true => simpa [hv, himm] using h1
          | false =>
            simp only [hv, himm, Bool.false_eq_true, ite_false] at h1
            unfold SafeState.setRc SafeState.updateObj at h1
            unfold SafeState.isArc at h1 ⊢
            by_cases hxv : x = v
            · subst hxv; simp only [ite_true, hv, Option.map_some] at h1 ⊢; exact h1
            · simpa [hxv] using h1
  | @storeMove u ru s y π hu _ hs _ hy_root _ =>
    let σ1 := micro1_move σ y
    let zOld := micro2_loadOld σ1 u s
    let σ3 := micro3_overwrite σ1 u s y
    let σ4 := micro4_releaseOld TG σ3 zOld
    have h1_heap : σ1.heap = σ.heap := by unfold σ1 micro1_move; cases y <;> rfl
    have h1_edges : ∀ e, e ∈ (σ1.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
      intro e; unfold σ1 micro1_move; cases y <;> exact Iff.rfl
    have ⟨hsub4, _⟩ := micro4_sub_and_roots TG σ3 zOld
    have ⟨hedges5, _⟩ := micro5_edges_and_roots TG σ4 u y π
    constructor
    · intro e he'
      have he3 : e ∈ (σ3.G_heap TG).edges := hsub4.2 e ((hedges5 e).mp he')
      rcases (SafeState.setSlot_G_heap_edges TG σ1 (h1_heap ▸ hu) hs y e).mp he3 with
        ⟨_, _, hy_eq, _⟩ | ⟨he1, _⟩
      · exact Or.inr (hroot_reach e.dst (hy_root e.dst hy_eq))
      · exact Or.inl ((h1_edges e).mp he1)
    · intro x hUx'
      have h4 := micro5_isArc_backward TG σ4 u y π x hUx'.1
      have h3 := micro4_isArc_backward TG σ3 zOld x h4
      have h1 : σ1.isArc x = true := by
        unfold σ3 micro3_overwrite SafeState.setSlot SafeState.updateObj at h3
        unfold SafeState.isArc at h3 ⊢
        by_cases hxu : x = u
        · subst hxu; simp only [ite_true] at h3; cases h : σ1.heap x <;> simp [h] at h3 ⊢; exact h3
        · simpa [hxu] using h3
      unfold SafeState.isArc at h1 ⊢
      rwa [h1_heap] at h1
  | @storeMoveNullOrOOB y _ =>
    cases y with
    | null => exact ⟨fun _ h => Or.inl h, fun _ h => h.1⟩
    | scalar => exact ⟨fun _ h => Or.inl h, fun _ h => h.1⟩
    | ptr v =>
      have ⟨hsub, _⟩ := execDropRoot_sub_and_rootSupp TG σ v
      refine ⟨fun e he => Or.inl (hsub.2 e he), fun x hUx' => ?_⟩
      have hx : (execDropRoot TG σ v).isArc x = true := hUx'.1
      unfold execDropRoot at hx; dsimp only at hx
      split at hx
      · exact cascadeReleaseFuel_isArc_backward TG _ (σ.decRoot v) [v] [] 0 0 x hx
      · exact hx
  | @clearSlot u ru s hu _ hs _ =>
    let zOld := micro2_loadOld σ u s
    let σ3 := micro3_overwrite σ u s Val.null
    have ⟨hsub4, _⟩ := micro4_sub_and_roots TG σ3 zOld
    constructor
    · intro e he'
      rcases (SafeState.setSlot_G_heap_edges TG σ hu hs Val.null e).mp (hsub4.2 e he') with
        ⟨_, _, hnull, _⟩ | ⟨he0, _⟩
      · cases hnull
      · exact Or.inl he0
    · intro x hUx'
      have h3 := micro4_isArc_backward TG σ3 zOld x hUx'.1
      unfold σ3 micro3_overwrite SafeState.setSlot SafeState.updateObj at h3
      unfold SafeState.isArc at h3 ⊢
      by_cases hxu : x = u
      · subst hxu; simp only [ite_true] at h3; cases h : σ.heap x <;> simp [h] at h3 ⊢; exact h3
      · simpa [hxu] using h3
  | @weakDowngrade o_t cbFresh _ hfresh =>
    constructor
    · intro e he; apply Or.inl
      unfold execWeakDowngrade at he; split at he
      · exact he
      · simp only [SafeState.G_heap, SafeState.mem_heapEdges_iff, SafeState.updateObj] at he ⊢
        by_cases hsrc : e.src = o_t
        · subst hsrc; simp only [ite_true] at he; cases h : σ.heap e.src <;> simp [h] at he ⊢; exact he
        · simpa [hsrc] using he
    · intro x hUx'
      have hx := hUx'.1
      unfold execWeakDowngrade at hx; split at hx
      · exact hx
      · unfold SafeState.updateObj at hx
        unfold SafeState.isArc at hx ⊢
        by_cases hxo : x = o_t
        · subst hxo; simp only [ite_true] at hx; cases h : σ.heap x <;> simp [h] at hx ⊢; exact hx
        · simpa [hxo] using hx
  | @weakUpgrade cb _ =>
    constructor
    · intro e he; apply Or.inl
      unfold execWeakUpgrade at he
      cases hcb : σ.weakCB cb with
      | none => simpa [hcb] using he
      | some wr =>
        cases wr with
        | mk tar _ =>
          cases tar with
          | none => simp only [hcb] at he; exact he
          | some o_t =>
            simp only [hcb] at he
            exact ((execAddRoot_basic TG σ o_t).2.2 e).mp he
    · intro x hUx'
      have hx := hUx'.1
      unfold execWeakUpgrade at hx
      cases hcb : σ.weakCB cb with
      | none => simpa [hcb] using hx
      | some wr =>
        cases wr with
        | mk tar _ =>
          cases tar with
          | none => simp only [hcb] at hx; exact hx
          | some o_t =>
            simp only [hcb] at hx
            unfold execAddRoot at hx
            unfold SafeState.isArc at hx ⊢
            cases h0 : σ.heap o_t with
            | none => simpa [h0, SafeState.incRoot] using hx
            | some r0 =>
              cases himm : r0.immortal with
              | true => simpa [h0, himm, SafeState.incRoot] using hx
              | false =>
                simp only [h0, himm, Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj,
                  SafeState.incRoot] at hx
                by_cases hxo : x = o_t
                · subst hxo; simp only [ite_true, h0, Option.map_some] at hx ⊢; exact hx
                · simpa [hxo] using hx
  | @weakRelease cb _ _ =>
    constructor
    · intro e he; apply Or.inl
      unfold execWeakRelease at he; split at he
      · exact he
      · next wr _ =>
        split at he
        · exact he
        · cases ht : wr.target with
          | none =>
            simp only [ht, SafeState.G_heap, SafeState.mem_heapEdges_iff] at he ⊢
            exact he
          | some o_t =>
            simp only [ht, SafeState.G_heap, SafeState.mem_heapEdges_iff, SafeState.updateObj] at he ⊢
            by_cases hsrc : e.src = o_t
            · subst hsrc; simp only [ite_true] at he; cases h : σ.heap e.src <;> simp [h] at he ⊢; exact he
            · simpa [hsrc] using he
    · intro x hUx'
      have hx := hUx'.1
      unfold execWeakRelease at hx; split at hx
      · exact hx
      · next wr _ =>
        split at hx
        · exact hx
        · cases ht : wr.target with
          | none =>
            simp only [ht, SafeState.isArc] at hx ⊢
            exact hx
          | some o_t =>
            simp only [ht] at hx
            unfold SafeState.updateObj at hx
            unfold SafeState.isArc at hx ⊢
            by_cases hxo : x = o_t
            · subst hxo; simp only [ite_true] at hx; cases h : σ.heap x <;> simp [h] at hx ⊢; exact hx
            · simpa [hxo] using hx
  | minorGC U =>
    have hs := (theorem_2_collectRound_sound U hwf false (fun _ => False)).toMulti
    refine ⟨fun e he => Or.inl (hs.sub.2 e he), fun x hUx' => ?_⟩
    exact ((hs.unreach_iff x).mp hUx').1.1
  | majorGC U =>
    have hs := theorem_2_majorGC_sound U hwf
    refine ⟨fun e he => Or.inl (hs.sub.2 e he), fun x hUx' => ?_⟩
    exact ((hs.unreach_iff x).mp hUx').1.1
  | dirtySeedMajorGC U =>
    have hs := theorem_2_dirtySeedMajorGC_sound U hwf
    refine ⟨fun e he => Or.inl (hs.sub.2 e he), fun x hUx' => ?_⟩
    exact ((hs.unreach_iff x).mp hUx').1.1
  | narrowDirtySeedMajorGC U f =>
    have hs := theorem_4B_dirtySeedMajorGCNarrow_sound U f hwf
    refine ⟨fun e he => Or.inl (hs.sub.2 e he), fun x hUx' => ?_⟩
    exact ((hs.unreach_iff x).mp hUx').1.1

/-- **Theorem 30 Step 1 (`validProgramStep_unreachAncestors_monotone`)** (Audit p. 6):
    Along ANY `ValidProgramStep TG σ σ'` from `WF TG σ` where `o` remains strongly unreachable
    (`Unreachable TG σ o` and `Unreachable TG σ' o`), the unreachable ancestor set `U_o` can ONLY
    shrink:
    1. `∀ x, unreachAncestors TG σ' o x → unreachAncestors TG σ o x`;
    2. `unreachAncestorsCount TG σ' o ≤ unreachAncestorsCount TG σ o`;
    3. If ANY `s ∈ U_o(σ)` is deleted (`s ∉ σ'.liveIds`), then `|U_o(σ')| < |U_o(σ)|` strictly! -/
theorem validProgramStep_unreachAncestors_monotone {TG : TypeGraph} {σ σ' : SafeState}
    (hwf : WF TG σ) (hstep : ValidProgramStep TG σ σ') {o : ObjId}
    (hUo : SafeState.Unreachable TG σ o) :
    (∀ x, unreachAncestors TG σ' o x → unreachAncestors TG σ o x) ∧
    unreachAncestorsCount TG σ' o ≤ unreachAncestorsCount TG σ o ∧
    ((∃ s, unreachAncestors TG σ o s ∧ s ∉ σ'.liveIds) →
      unreachAncestorsCount TG σ' o < unreachAncestorsCount TG σ o) := by
  have ⟨hedges, harc⟩ := validProgramStep_anchored_edges_and_isArc hwf hstep
  have hsub : ∀ x, unreachAncestors TG σ' o x → unreachAncestors TG σ o x := by
    intro x ⟨hUx', hwalk'⟩
    have ⟨hnotReach, hwalk⟩ := reach_to_unreach_backward_of_anchored_edges hedges hUo x hwalk'
    exact ⟨⟨harc x hUx', hnotReach⟩, hwalk⟩
  letI : DecidablePred (unreachAncestors TG σ o) := decPred _
  letI : DecidablePred (unreachAncestors TG σ' o) := decPred _
  have hlist_sub : ∀ x ∈ σ'.liveIds.filter (fun v => decide (unreachAncestors TG σ' o v)),
      x ∈ σ.liveIds.filter (fun v => decide (unreachAncestors TG σ o v)) := by
    intro x hx
    have hUa' : unreachAncestors TG σ' o x := of_decide_eq_true (List.mem_filter.mp hx).2
    have hUa : unreachAncestors TG σ o x := hsub x hUa'
    exact List.mem_filter.mpr ⟨SafeState.isArc_mem_liveIds hUa.1.1, decide_eq_true hUa⟩
  refine ⟨hsub, ?_, ?_⟩
  · unfold unreachAncestorsCount cardIn
    exact nodup_subset_length_le (list_nodup_filter σ'.liveIds_nodup _) hlist_sub
  · rintro ⟨s, hs_Ua, hs_not_live'⟩
    unfold unreachAncestorsCount cardIn
    exact nodup_ssubset_length_lt (list_nodup_filter σ'.liveIds_nodup _) hlist_sub
      (List.mem_filter.mpr ⟨SafeState.isArc_mem_liveIds hs_Ua.1.1, decide_eq_true hs_Ua⟩)
      (fun hmem => hs_not_live' (List.mem_filter.mp hmem).1)

/-- **Theorem 30 Step 1b (`unreachAncestors_eventually_stabilizes`)** (Audit p. 6):
    On any trace of `ValidProgramStep`s where `o` is persistently strongly unreachable and stays
    live forever (`∀ t ≥ t0, o ∈ (state t).liveIds`), `U_o` monotonically shrinks and stabilizes
    at a finite step `t_star ≥ t0` after which NO vertex of `U_o(state t_star)` is ever deleted! -/
theorem unreachAncestors_eventually_stabilizes {TG : TypeGraph}
    (state : Nat → SafeState)
    (hwf : ∀ t, WF TG (state t))
    (hsteps : ∀ t, ValidProgramStep TG (state t) (state (t + 1)))
    {t0 : Nat} {o : ObjId}
    (hpers : ∀ t ≥ t0, o ∈ (state t).liveIds → SafeState.Unreachable TG (state t) o)
    (halways : ∀ t ≥ t0, o ∈ (state t).liveIds) :
    ∃ t_star ≥ t0,
      (∀ t ≥ t_star, unreachAncestorsCount TG (state t) o = unreachAncestorsCount TG (state t_star) o) ∧
      (∀ t ≥ t_star, ∀ x, unreachAncestors TG (state t) o x ↔ unreachAncestors TG (state t_star) o x) ∧
      (∀ t ≥ t_star, ∀ x, unreachAncestors TG (state t_star) o x → x ∈ (state t).liveIds) := by
  have hU : ∀ t ≥ t0, SafeState.Unreachable TG (state t) o :=
    fun t ht => hpers t ht (halways t ht)
  have hmono : ∀ t ≥ t0, unreachAncestorsCount TG (state (t + 1)) o ≤ unreachAncestorsCount TG (state t) o :=
    fun t ht => (validProgramStep_unreachAncestors_monotone (hwf t) (hsteps t) (hU t ht)).2.1
  obtain ⟨t_star, ht_star, hconst⟩ := nat_seq_monotone_stabilizes (fun t => unreachAncestorsCount TG (state t) o) t0 hmono
  have hiff : ∀ t ≥ t_star, ∀ x, unreachAncestors TG (state t) o x ↔ unreachAncestors TG (state t_star) o x := by
    intro t ht
    have hstep_iff : ∀ k, ∀ x, unreachAncestors TG (state (t_star + k)) o x ↔ unreachAncestors TG (state t_star) o x := by
      intro k
      induction k with
      | zero => intro _; exact Iff.rfl
      | succ k ih =>
        intro x
        have heq : t_star + (k + 1) = t_star + k + 1 := by omega
        rw [heq]
        have hm := validProgramStep_unreachAncestors_monotone (hwf (t_star + k)) (hsteps (t_star + k))
          (hU (t_star + k) (by omega))
        constructor
        · intro h1; exact (ih x).mp (hm.1 x h1)
        · intro h0
          have hk0 : unreachAncestors TG (state (t_star + k)) o x := (ih x).mpr h0
          exact Classical.byContradiction fun hnot => by
            letI : DecidablePred (unreachAncestors TG (state (t_star + k)) o) := decPred _
            letI : DecidablePred (unreachAncestors TG (state (t_star + k + 1)) o) := decPred _
            have hlt : unreachAncestorsCount TG (state (t_star + k + 1)) o <
                unreachAncestorsCount TG (state (t_star + k)) o := by
              unfold unreachAncestorsCount cardIn
              refine nodup_ssubset_length_lt (list_nodup_filter (state (t_star + k + 1)).liveIds_nodup _) ?_
                (List.mem_filter.mpr ⟨SafeState.isArc_mem_liveIds hk0.1.1, decide_eq_true hk0⟩)
                (fun hmem => hnot (of_decide_eq_true (List.mem_filter.mp hmem).2))
              intro y hy
              have hy' := hm.1 y (of_decide_eq_true (List.mem_filter.mp hy).2)
              exact List.mem_filter.mpr ⟨SafeState.isArc_mem_liveIds hy'.1.1, decide_eq_true hy'⟩
            have hc1 := hconst (t_star + k + 1) (by omega)
            have hc0 := hconst (t_star + k) (by omega)
            omega
    have heq : t_star + (t - t_star) = t := by omega
    intro x; simpa [heq] using hstep_iff (t - t_star) x
  exact ⟨t_star, ht_star, hconst, hiff,
    fun t ht x hx => SafeState.isArc_mem_liveIds ((hiff t ht x).mpr hx).1.1⟩

/-- **Theorem 30 Step 2 (`sourceSCC_of_unreachAncestors_is_sourceSCC_of_U`)** (Audit p. 6):
    Whenever `WF TG σ` and `o ∈ U(σ)`, the finite non-empty ancestor subgraph `G_heap[U_o(σ)]`
    contains a source SCC `K` that is ALSO a source SCC of `G_heap[U(σ)]` (because `U_o` is
    backward-closed in `U`), and hence `W(σ) ≠ ∅` (`σ.sNew ≠ [] ∨ σ.sOld ≠ []`). -/
theorem sourceSCC_of_unreachAncestors_is_sourceSCC_of_U {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {o : ObjId} (hUo : SafeState.Unreachable TG σ o) :
    letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
    (∃ s, unreachAncestors TG σ o s ∧ InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s) ∧
    (σ.sNew ≠ [] ∨ σ.sOld ≠ []) := by
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  letI : DecidablePred (unreachAncestors TG σ o) := decPred _
  let GUo := inducedSubgraph (σ.G_heap TG) (unreachAncestors TG σ o)
  let GU := inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)
  have ho_mem : o ∈ GUo.verts :=
    mem_inducedSubgraph_verts.mpr ⟨SafeState.isArc_mem_liveIds hUo.1, hUo, Reach.refl o⟩
  obtain ⟨s, hs, _, _⟩ := exists_sourceSCC_reaching ho_mem
  have ⟨hs_live, hs_Ua⟩ := mem_inducedSubgraph_verts.mp hs.1
  have hs_srcU : InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s := by
    refine ⟨mem_inducedSubgraph_verts.mpr ⟨hs_live, hs_Ua.1⟩, fun x hxs => ?_⟩
    have hlift : ∀ a b, Reach GU a b → unreachAncestors TG σ o b → Reach GUo a b := by
      intro a b hr
      induction hr with
      | refl => intro _; exact Reach.refl _
      | @step p q w hadj _ ih =>
        intro hwb
        have hqw := ih hwb
        have hq_Ua : unreachAncestors TG σ o q := by
          cases hqw with
          | refl => exact hwb
          | step h1 _ => exact (mem_inducedSubgraph_verts.mp h1.src_mem).2
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        have ⟨he0, hp_U, _⟩ := mem_inducedSubgraph_edges.mp he
        have hp_Ua : unreachAncestors TG σ o p :=
          ⟨hsrc ▸ hp_U, Reach.step ⟨e, he0, hsrc, hdst⟩ hq_Ua.2⟩
        have he_GUo : e ∈ GUo.edges :=
          mem_inducedSubgraph_edges.mpr ⟨he0, hsrc ▸ hp_Ua, hdst ▸ hq_Ua⟩
        exact Reach.step ⟨e, he_GUo, hsrc, hdst⟩ hqw
    have hxs_Uo : Reach GUo x s := hlift x s hxs hs_Ua
    have hsx_Uo : Reach GUo s x := hs.2 x hxs_Uo
    exact hsx_Uo.mono fun e he => by
      have ⟨he0, hs1, hd1⟩ := mem_inducedSubgraph_edges.mp he
      exact mem_inducedSubgraph_edges.mpr ⟨he0, hs1.1, hd1.1⟩
  obtain ⟨_, _, _, w, _, hwW⟩ := lemma_3_1_sourceSCC_props hwf hs_srcU
  have hW_ne : σ.sNew ≠ [] ∨ σ.sOld ≠ [] := by
    rcases hwW with hsn | hso
    · exact Or.inl (fun h => by rw [h] at hsn; cases hsn)
    · exact Or.inr (fun h => by rw [h] at hso; cases hso)
  exact ⟨⟨s, hs_Ua, hs_srcU⟩, hW_ne⟩

/-- **Theorem 30 Step 3 (`stabilized_minorGC_when_sOld_empty_contradiction`)** (Audit p. 6):
    Once `U_o` has stabilized, executing `MinorGC` from any state with `S_old = ∅` directly
    reclaims a source SCC `K ⊆ U_o` (via `minorGC_sOld_empty_reclaims_all_sources`), contradicting
    the survival of `U_o`! -/
theorem stabilized_minorGC_when_sOld_empty_contradiction {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) {o : ObjId} (hUo : SafeState.Unreachable TG σ o)
    (hsOld : σ.sOld = [])
    (hsurv : ∀ x, unreachAncestors TG σ o x → x ∈ (minorGC TG U σ).1.liveIds) :
    False := by
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  obtain ⟨⟨s, hs_Ua, hs_srcU⟩, _⟩ := sourceSCC_of_unreachAncestors_is_sourceSCC_of_U hwf hUo
  have hdel := (minorGC_sOld_empty_reclaims_all_sources U hwf hsOld).1 s hs_srcU s
    ⟨Reach.refl s, Reach.refl s⟩
  exact hdel (hsurv s hs_Ua)

/-- Non-GC valid program mutator steps (the 10 mutator constructors of `ValidProgramStep`). -/
inductive ValidProgramStepNonGC (TG : TypeGraph) : SafeState → SafeState → Prop where
  | alloc {σ : SafeState} {o : ObjId} (hfresh : o ∉ σ.liveIds) (t : TypeId) :
      ValidProgramStepNonGC TG σ (execAlloc TG σ o hfresh t)
  | addRootAnchored {σ : SafeState} {o_arg : ObjId}
      (hreach : SafeState.Reach_heap TG σ o_arg) :
      ValidProgramStepNonGC TG σ (execAddRoot σ o_arg)
  | dropRoot {σ : SafeState} {o : ObjId} (hroot : σ.roots o ≥ 1) :
      ValidProgramStepNonGC TG σ (execDropRoot TG σ o)
  | storeCopy {σ : SafeState} {u : ObjId} {ru : ObjRecord} {s : SlotId} {y : Val}
      (π : StoreBarrierPolicy)
      (hu : σ.heap u = some ru) (harc : ru.immortal = false)
      (hs : s ∈ TG.strongSlots ru.ty)
      (hu_reach : SafeState.Reach_heap TG σ u)
      (hy_reach : ∀ v, y = Val.ptr v → SafeState.Reach_heap TG σ v)
      (hty : StoreTypeCompat TG σ u y) :
      ValidProgramStepNonGC TG σ (execStoreCopy TG σ u s y π)
  | storeMove {σ : SafeState} {u : ObjId} {ru : ObjRecord} {s : SlotId} {y : Val}
      (π : StoreBarrierPolicy)
      (hu : σ.heap u = some ru) (harc : ru.immortal = false)
      (hs : s ∈ TG.strongSlots ru.ty)
      (hanchor : ReceiverMoveAnchor TG σ u s y)
      (hy_root : ∀ v, y = Val.ptr v → 1 ≤ σ.roots v)
      (hty : StoreTypeCompat TG σ u y) :
      ValidProgramStepNonGC TG σ (execStoreMove TG σ u s y π)
  | storeMoveNullOrOOB {σ : SafeState} {y : Val}
      (hy_root : ∀ v, y = Val.ptr v → 1 ≤ σ.roots v) :
      ValidProgramStepNonGC TG σ (execStoreMoveNullOrOOB TG σ y)
  | clearSlot {σ : SafeState} {u : ObjId} {ru : ObjRecord} {s : SlotId}
      (hu : σ.heap u = some ru) (harc : ru.immortal = false)
      (hs : s ∈ TG.strongSlots ru.ty)
      (hanchor : ReceiverExternalRootAnchor TG σ u s) :
      ValidProgramStepNonGC TG σ (execClearSlot TG σ u s)
  | weakDowngrade {σ : SafeState} {o : ObjId} {cbFresh : WeakId}
      (ho_arc : σ.isArc o = true) (hfresh : cbFresh ∉ σ.weakIds) :
      ValidProgramStepNonGC TG σ (execWeakDowngrade σ o cbFresh hfresh)
  | weakUpgrade {σ : SafeState} {cb : WeakId} (hcb : cb ∈ σ.weakIds) :
      ValidProgramStepNonGC TG σ (execWeakUpgrade σ cb)
  | weakRelease {σ : SafeState} {cb : WeakId} (hcb : cb ∈ σ.weakIds)
      (hflag : ∀ c wr o r, σ.weakCB c = some wr → wr.target = some o → σ.heap o = some r → r.hasWeak = true) :
      ValidProgramStepNonGC TG σ (execWeakRelease σ cb)

theorem ValidProgramStepNonGC.toValidProgramStep {TG : TypeGraph} {σ σ' : SafeState}
    (h : ValidProgramStepNonGC TG σ σ') : ValidProgramStep TG σ σ' := by
  cases h with
  | alloc hf t => exact .alloc hf t
  | addRootAnchored hr => exact .addRootAnchored hr
  | dropRoot hr => exact .dropRoot hr
  | storeCopy π hu ha hs hur hyr hty => exact .storeCopy π hu ha hs hur hyr hty
  | storeMove π hu ha hs hanc hyr hty => exact .storeMove π hu ha hs hanc hyr hty
  | storeMoveNullOrOOB hyr => exact .storeMoveNullOrOOB hyr
  | clearSlot hu ha hs hanc => exact .clearSlot hu ha hs hanc
  | weakDowngrade ha hf => exact .weakDowngrade ha hf
  | weakUpgrade hcb => exact .weakUpgrade hcb
  | weakRelease hcb hf => exact .weakRelease hcb hf

/-- Every non-GC mutator step preserves `S_old = []` (mutators never promote into `S_old`). -/
theorem validProgramStepNonGC_preserves_sOld_empty {TG : TypeGraph} {σ σ' : SafeState}
    (h : ValidProgramStepNonGC TG σ σ') (hso : σ.sOld = []) : σ'.sOld = [] := by
  have hmicro4 : ∀ s zOld, s.sOld = [] → (micro4_releaseOld TG s zOld).sOld = [] := by
    intro s zOld hs0
    unfold micro4_releaseOld
    cases zOld with
    | none => exact hs0
    | some val =>
      cases val with
      | null => exact hs0
      | scalar => exact hs0
      | ptr z =>
        dsimp only; split
        · exact cascadeReleaseFuel_preserves_sOld_empty TG _ s [z] [] 0 0 hs0
        · exact hs0
  have hmicro5 : ∀ s u y π, s.sOld = [] → (micro5_witnessBarrier TG s u y π).sOld = [] := by
    intro s u y π hs0
    unfold micro5_witnessBarrier
    cases π with
    | elide => exact hs0
    | barrier =>
      cases y with
      | null => exact hs0 | scalar => exact hs0
      | ptr _ =>
        dsimp only; split
        · unfold SafeState.recordWitness; split <;> exact hs0
        · exact hs0
  cases h with
  | alloc _ _ => exact hso
  | addRootAnchored _ =>
    unfold execAddRoot; split
    · split <;> simp [SafeState.setRc, SafeState.updateObj, SafeState.incRoot, hso]
    · simp [SafeState.incRoot, hso]
  | dropRoot _ =>
    unfold execDropRoot; dsimp only; split
    · exact cascadeReleaseFuel_preserves_sOld_empty TG _ _ _ [] 0 0 hso
    · exact hso
  | @storeCopy _ _ _ y _ _ _ _ _ _ _ =>
    apply hmicro5; apply hmicro4
    unfold micro3_overwrite SafeState.setSlot SafeState.updateObj
    simp only
    unfold micro1_copy
    cases y with
    | null => exact hso | scalar => exact hso
    | ptr _ =>
      dsimp only; split
      · split <;> simp [SafeState.setRc, SafeState.updateObj, hso]
      · exact hso
  | @storeMove _ _ _ y _ _ _ _ _ _ _ =>
    apply hmicro5; apply hmicro4
    unfold micro3_overwrite SafeState.setSlot SafeState.updateObj micro1_move
    cases y <;> exact hso
  | @storeMoveNullOrOOB y _ =>
    cases y with
    | null => exact hso | scalar => exact hso
    | ptr _ =>
      unfold execStoreMoveNullOrOOB; dsimp only; split
      · exact cascadeReleaseFuel_preserves_sOld_empty TG _ _ _ [] 0 0 hso
      · exact hso
  | clearSlot _ _ _ _ =>
    apply hmicro4; exact hso
  | weakDowngrade _ _ =>
    unfold execWeakDowngrade; split <;> exact hso
  | weakUpgrade _ =>
    unfold execWeakUpgrade; split
    · unfold execAddRoot; split
      · split <;> simp [SafeState.setRc, SafeState.updateObj, SafeState.incRoot, hso]
      · simp [SafeState.incRoot, hso]
    · exact hso
  | weakRelease _ _ =>
    unfold execWeakRelease; split
    · exact hso
    · next wr _ =>
      split
      · exact hso
      · cases wr.target <;> exact hso

/-- Execute `MajorGC` under ANY admissible `SurvivorOperator` and any of the 3 collection modes
    (full-drain, wide CSR, narrow CSR `P_r^{casc}`/`P_r^{casc+}`). -/
noncomputable def runMajorMode (TG : TypeGraph) (U : SurvivorOperator TG)
    (mode : DfsFvsMajorMode) (σ : SafeState) : SafeState :=
  match mode with
  | .fullDrain => (majorGC TG U σ).1
  | .dirtySeedWide => (dirtySeedMajorGC TG U σ).1
  | .dirtySeedNarrow f => (dirtySeedMajorGCNarrow TG U f σ).1

theorem runMajorMode_validProgramStep {TG : TypeGraph} (U : SurvivorOperator TG)
    (mode : DfsFvsMajorMode) (σ : SafeState) :
    ValidProgramStep TG σ (runMajorMode TG U mode σ) := by
  cases mode with
  | fullDrain => exact .majorGC U
  | dirtySeedWide => exact .dirtySeedMajorGC U
  | dirtySeedNarrow f => exact .narrowDirtySeedMajorGC U f

theorem runMajorMode_reclaims_all {TG : TypeGraph} (U : SurvivorOperator TG)
    (mode : DfsFvsMajorMode) {σ : SafeState} (hwf : WF TG σ) :
    WF TG (runMajorMode TG U mode σ) ∧
    (∀ o, ¬ SafeState.Unreachable TG (runMajorMode TG U mode σ) o) ∧
    (∀ o, SafeState.Unreachable TG σ o → o ∉ (runMajorMode TG U mode σ).liveIds) := by
  cases mode with
  | fullDrain =>
    have h2 := theorem_2_majorGC_sound U hwf
    have ⟨hwf', hU', _⟩ := theorem_3A_majorGC_complete U hwf
    exact ⟨hwf', hU', fun o hU hmem => hU' o ((h2.unreach_iff o).mpr ⟨hU, hmem⟩)⟩
  | dirtySeedWide =>
    have h2 := theorem_2_dirtySeedMajorGC_sound U hwf
    have h3c := theorem_3C_dirtySeedMajorGC_refinement U hwf
    exact ⟨h3c.1, h3c.2.1, fun o hU hmem => h3c.2.1 o ((h2.unreach_iff o).mpr ⟨hU, hmem⟩)⟩
  | dirtySeedNarrow f =>
    have h2 := theorem_4B_dirtySeedMajorGCNarrow_sound U f hwf
    have h4b := theorem_4B_narrowDirtySeedMajorGC_refinement U f hwf
    exact ⟨h4b.1, h4b.2.1, fun o hU hmem => h4b.2.1 o ((h2.unreach_iff o).mpr ⟨hU, hmem⟩)⟩

/-- Helper: under `WF`, `σ.sNew ≠ []` implies `liveCycCount TG σ ≥ 1`. -/
private theorem liveCycCount_pos_of_sNew_ne {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) (hne : σ.sNew ≠ []) : liveCycCount TG σ ≥ 1 := by
  cases hsn : σ.sNew with
  | nil => exact absurd hsn hne
  | cons w _ =>
    have hcyc : σ.isCycObj TG w = true := hwf.i4_subset_cyc w (Or.inl (by rw [hsn]; exact List.mem_cons_self ..))
    have hmem : w ∈ σ.liveIds.filter (fun o => σ.isCycObj TG o) :=
      List.mem_filter.mpr ⟨SafeState.isCycObj_mem_liveIds hcyc, hcyc⟩
    exact List.length_pos_of_mem hmem

/-- **Full Operational Anti-Inversion Trace (`FullOperationalAITrace`)**:
    Operational trace with **ZERO `persistent_sOld_sticky` assumption**, **ZERO
    `reentry_only_via_weakUpgrade` assumption**, **ZERO `major_reclaims_all` assumption**, and
    explicit `DeferGate` pending-request latching and cross-step deferred execution (W1)! -/
structure FullOperationalAITrace (TG : TypeGraph) where
  state : Nat → SafeState
  wf : ∀ t, WF TG (state t)
  isCycAlloc : Nat → Bool
  isMajor : Nat → Bool
  isMinor : Nat → Bool
  majorLiveBase : Nat → Nat
  majorBackoff : Nat → Nat
  wAllocCtr : Nat → Nat
  wLiveBase : Nat → Nat
  gate : Nat → DeferGate
  flushPoint : Nat → Bool
  step_minor : ∀ t, isMinor t = true →
    isMajor t = false ∧ ∃ U : SurvivorOperator TG, state (t + 1) = (minorGC TG U (state t)).1
  step_major : ∀ t, isMajor t = true →
    ∃ (U : SurvivorOperator TG) (mode : DfsFvsMajorMode),
      state (t + 1) = runMajorMode TG U mode (state t)
  step_mutator : ∀ t, isMajor t = false → isMinor t = false →
    ValidProgramStepNonGC TG (state t) (state (t + 1))
  liveCyc_step : ∀ t, isMajor t = false →
    liveCycCount TG (state (t + 1)) ≤ liveCycCount TG (state t) + if isCycAlloc t then 1 else 0
  /-- Justified by `minorGC_never_mutates_majorBackoff` and `minorGC_majorLiveBase_update_laws`. -/
  major_epoch_step_nonempty : ∀ t, isMajor t = false →
    (state t).sOld ≠ [] → (state (t + 1)).sOld ≠ [] →
    (state (t + 1)).allocCtr = (state t).allocCtr + (if isCycAlloc t then 1 else 0) ∧
    majorLiveBase (t + 1) = majorLiveBase t ∧
    majorBackoff (t + 1) = majorBackoff t
  /-- Exact `WOnlyBackstopClock` lazy-latch and `+1` increment while `S_old = ∅ ∧ S_new ≠ ∅`
      across non-GC steps (`runtime_sscc.rs:501-506`). -/
  w_only_step : ∀ t, isMajor t = false → isMinor t = false →
    (state t).sOld = [] → (state t).sNew ≠ [] →
    (state (t + 1)).sOld = [] → (state (t + 1)).sNew ≠ [] →
    wAllocCtr (t + 1) = wAllocCtr t + (if isCycAlloc t then 1 else 0) ∧
    wLiveBase (t + 1) =
      if isCycAlloc t && (wLiveBase t == 0) then liveCycCount TG (state (t + 1)) else wLiveBase t
  /-- Crossing `T_major_AI` latches `PendingGcKind.major` (or executes MajorGC immediately). -/
  major_threshold_latches : ∀ t, isMajor t = false → isCycAlloc t = true →
    (state t).sOld ≠ [] → (state (t + 1)).sOld ≠ [] →
    (state (t + 1)).allocCtr ≥
      T_major_AI (majorLiveBase (t + 1)) (liveCycCount TG (state (t + 1))) (majorBackoff (t + 1)) →
    (gate (t + 1)).pending = .major ∨ isMajor (t + 1) = true
  /-- Crossing `T_backstop` latches `PendingGcKind.major` (or executes MajorGC immediately). -/
  w_backstop_latches : ∀ t, isMajor t = false → isMinor t = false → isCycAlloc t = true →
    (state t).sOld = [] → (state t).sNew ≠ [] →
    (state (t + 1)).sOld = [] → (state (t + 1)).sNew ≠ [] →
    wAllocCtr (t + 1) ≥ T_backstop (wLiveBase (t + 1)) →
    (gate (t + 1)).pending = .major ∨ isMajor (t + 1) = true
  /-- `PendingGcKind.major` stickiness (`deferGate_major_dominates`): stays `.major` until MajorGC runs. -/
  pending_major_sticky : ∀ t, (gate t).pending = .major → isMajor t = false →
    (gate (t + 1)).pending = .major
  /-- Flush execution: at a flush point with `canFlush = true`, latched `.major`, and `W ≠ ∅`,
      `MajorGC` executes (`runtime.rs:7110-7125, 9097-9132`). -/
  pending_major_flushes : ∀ t, (gate t).pending = .major →
    flushPoint t = true → (gate t).canFlush = true →
    ((state t).sNew ≠ [] ∨ (state t).sOld ≠ []) →
    isMajor t = true
  /-- Bounded macro-step deferral / safe-point flush fairness: while `pending = .major` and
      `W ≠ ∅` persist without `MajorGC`, a flush point with `canFlush = true` is eventually reached
      (e.g., outermost `GcDeferGuard::drop` or the next cycle-capable allocation under `FairF2_W`). -/
  bounded_deferral_flush : ∀ t, (gate t).pending = .major →
    (∀ j ≥ t, isMajor j = false ∧ ((state j).sNew ≠ [] ∨ (state j).sOld ≠ [])) →
    ∃ tf ≥ t, flushPoint tf = true ∧ (gate tf).canFlush = true

/-- Cumulative cycle-capable allocations in `[t1, t1 + m)` for `FullOperationalAITrace`. -/
def opCycAllocCount {TG : TypeGraph} (tr : FullOperationalAITrace TG) (t1 : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => opCycAllocCount tr t1 m + if tr.isCycAlloc (t1 + m) then 1 else 0

/-- Single fairness condition `FairF2_W` over `FullOperationalAITrace`. -/
def OpFairF2_W {TG : TypeGraph} (tr : FullOperationalAITrace TG) (t0 : Nat) : Prop :=
  ∀ t1 ≥ t0,
    (∀ m, tr.isMajor (t1 + m) = false ∧ ((tr.state (t1 + m)).sNew ≠ [] ∨ (tr.state (t1 + m)).sOld ≠ [])) →
    ∀ k ≥ 1, ∃ m, tr.isCycAlloc (t1 + m) = true ∧ opCycAllocCount tr t1 (m + 1) = k

/-- Every step of `FullOperationalAITrace` is a `ValidProgramStep`. -/
theorem FullOperationalAITrace.step_valid {TG : TypeGraph} (tr : FullOperationalAITrace TG) (t : Nat) :
    ValidProgramStep TG (tr.state t) (tr.state (t + 1)) := by
  cases hm : tr.isMajor t with
  | true =>
    obtain ⟨U, mode, heq⟩ := tr.step_major t hm
    rw [heq]; exact runMajorMode_validProgramStep U mode (tr.state t)
  | false =>
    cases hmin : tr.isMinor t with
    | true =>
      obtain ⟨_, U, heq⟩ := tr.step_minor t hmin
      rw [heq]; exact .minorGC U
    | false =>
      exact (tr.step_mutator t hm hmin).toValidProgramStep

/-- **Theorem 30 Step 4 (`latched_pending_major_eventually_executes`)** (Audit p. 6):
    Once `PendingGcKind.major` is latched at `t_req` while `W ≠ ∅` persists, `MajorGC` MUST
    execute at some finite step `t_exec ≥ t_req` (even across `DeferGate` nesting or a W1 inline
    fast-path store deferral!). -/
theorem latched_pending_major_eventually_executes {TG : TypeGraph} (tr : FullOperationalAITrace TG)
    {t_req : Nat}
    (hlatched : (tr.gate t_req).pending = .major ∨ tr.isMajor t_req = true)
    (hW_persist : ∀ j ≥ t_req, (∀ i, t_req ≤ i → i < j → tr.isMajor i = false) →
      (tr.state j).sNew ≠ [] ∨ (tr.state j).sOld ≠ []) :
    ∃ t_exec ≥ t_req, tr.isMajor t_exec = true := by
  exact Classical.byContradiction fun hno => by
    have hno_maj : ∀ j ≥ t_req, tr.isMajor j = false := fun j hj =>
      Bool.eq_false_iff.mpr fun hm => hno ⟨j, hj, hm⟩
    have hpend_req : (tr.gate t_req).pending = .major := by
      rcases hlatched with hp | hm
      · exact hp
      · exact absurd hm (by rw [hno_maj t_req (Nat.le_refl _)]; decide)
    have hpend_all : ∀ d, (tr.gate (t_req + d)).pending = .major := by
      intro d
      induction d with
      | zero => simpa using hpend_req
      | succ d ih =>
        have heq : t_req + (d + 1) = t_req + d + 1 := by omega
        rw [heq]
        exact tr.pending_major_sticky (t_req + d) ih (hno_maj (t_req + d) (by omega))
    obtain ⟨tf, htf, hfp, hcf⟩ := tr.bounded_deferral_flush t_req hpend_req
      (fun j hj => ⟨hno_maj j hj, hW_persist j hj (fun i hi _ => hno_maj i hi)⟩)
    have hpend_tf : (tr.gate tf).pending = .major := by
      have h := hpend_all (tf - t_req)
      have heq : t_req + (tf - t_req) = tf := by omega
      rwa [heq] at h
    have hmaj_tf := tr.pending_major_flushes tf hpend_tf hfp hcf
      (hW_persist tf htf (fun i hi _ => hno_maj i hi))
    have hf := hno_maj tf htf
    rw [hf] at hmaj_tf; cases hmaj_tf

private theorem opTrace_major_suffix_bounds {TG : TypeGraph} (tr : FullOperationalAITrace TG) (t1 : Nat) :
    ∀ m,
      (∀ j ≤ m, tr.isMajor (t1 + j) = false ∧ (tr.state (t1 + j)).sOld ≠ []) →
      (tr.state (t1 + m)).allocCtr = (tr.state t1).allocCtr + opCycAllocCount tr t1 m ∧
      tr.majorLiveBase (t1 + m) = tr.majorLiveBase t1 ∧
      tr.majorBackoff (t1 + m) = tr.majorBackoff t1 ∧
      liveCycCount TG (tr.state (t1 + m)) ≤ liveCycCount TG (tr.state t1) + opCycAllocCount tr t1 m := by
  intro m
  induction m with
  | zero => intro _; simp [opCycAllocCount]
  | succ m ih =>
    intro hall
    have ⟨hctr, hbase, hbm, hL⟩ := ih fun j hj => hall j (Nat.le_succ_of_le hj)
    have hnm := (hall m (Nat.le_succ m)).1
    have hne_m := (hall m (Nat.le_succ m)).2
    have hne_s := (hall (m + 1) (Nat.le_refl _)).2
    have heq : t1 + (m + 1) = t1 + m + 1 := by omega
    rw [heq] at hne_s ⊢
    have ⟨hctr_s, hbase_s, hbm_s⟩ := tr.major_epoch_step_nonempty (t1 + m) hnm hne_m hne_s
    have hL_s := tr.liveCyc_step (t1 + m) hnm
    unfold opCycAllocCount
    exact ⟨by omega, by rw [hbase_s, hbase], by rw [hbm_s, hbm], by omega⟩

private theorem opTrace_w_only_frozen_bounds {TG : TypeGraph} (tr : FullOperationalAITrace TG) (t1 : Nat)
    (hpos : tr.wLiveBase t1 ≥ 1) :
    ∀ m,
      (∀ j ≤ m, tr.isMajor (t1 + j) = false ∧ tr.isMinor (t1 + j) = false ∧
        (tr.state (t1 + j)).sOld = [] ∧ (tr.state (t1 + j)).sNew ≠ []) →
      tr.wAllocCtr (t1 + m) = tr.wAllocCtr t1 + opCycAllocCount tr t1 m ∧
      tr.wLiveBase (t1 + m) = tr.wLiveBase t1 := by
  intro m
  induction m with
  | zero => intro _; simp [opCycAllocCount]
  | succ m ih =>
    intro hall
    have ⟨hctr, hbase⟩ := ih fun j hj => hall j (Nat.le_succ_of_le hj)
    have h0 := hall m (Nat.le_succ m)
    have h1 := hall (m + 1) (Nat.le_refl _)
    have heq : t1 + (m + 1) = t1 + m + 1 := by omega
    rw [heq] at h1 ⊢
    have ⟨hctr_s, hbase_s⟩ := tr.w_only_step (t1 + m) h0.1 h0.2.1 h0.2.2.1 h0.2.2.2 h1.2.2.1 h1.2.2.2
    have hne0 : (tr.wLiveBase (t1 + m) == 0) = false := by
      rw [hbase]; exact beq_eq_false_iff_ne.mpr (by omega)
    rw [hne0] at hbase_s
    simp only [Bool.and_false, Bool.false_eq_true, ite_false] at hbase_s
    unfold opCycAllocCount
    exact ⟨by omega, by rw [hbase_s, hbase]⟩

/-- **Theorem 30 Step 5a (`stabilized_sOld_empty_no_minor_backstop_never_resets`)** (Audit p. 6):
    When `U_o` has stabilized at `t_star`, `MajorGC` never runs, and `S_old` is empty at some
    `t' ≥ t_star`:
    1. No `MinorGC` can EVER run for `t ≥ t'` (the first such `MinorGC` would hit the stabilized
       source SCC `K ⊆ U_o` with `S_old = []` and reclaim it, contradicting stabilization);
    2. Consequently `S_old = []` and `S_new ≠ []` hold forever on `[t', ∞)`, so NONE of the 4
       backstop-clock reset conditions ever fires;
    3. Under `OpFairF2_W`, the backstop clock latches its frozen live base (at most once) and
       crosses `T_backstop` to latch `PendingGcKind.major` (or execute `MajorGC`) in finite steps! -/
theorem stabilized_sOld_empty_no_minor_backstop_never_resets {TG : TypeGraph}
    (tr : FullOperationalAITrace TG) {t0 t_star t' : Nat} {o : ObjId}
    (ht_star : t_star ≥ t0) (ht' : t' ≥ t_star)
    (hno_major : ∀ t ≥ t0, tr.isMajor t = false)
    (hU : ∀ t ≥ t0, SafeState.Unreachable TG (tr.state t) o)
    (hstab_surv : ∀ t ≥ t_star, ∀ x, unreachAncestors TG (tr.state t_star) o x → x ∈ (tr.state t).liveIds)
    (hstab_iff : ∀ t ≥ t_star, ∀ x, unreachAncestors TG (tr.state t) o x ↔ unreachAncestors TG (tr.state t_star) o x)
    (hsOld_nil : (tr.state t').sOld = [])
    (hF2W : OpFairF2_W tr t0) :
    (∀ t ≥ t', tr.isMinor t = false ∧ (tr.state t).sOld = [] ∧ (tr.state t).sNew ≠ []) ∧
    ∃ t_req ≥ t', (tr.gate t_req).pending = .major ∨ tr.isMajor t_req = true := by
  -- 1. Prove NO `MinorGC` runs for any `t ≥ t'` (by minimal-index contradiction + Step 3)!
  have hno_minor : ∀ t ≥ t', tr.isMinor t = false := by
    intro t ht
    exact Bool.eq_false_iff.mpr fun hmin_t => by
      have hex_min : ∃ d, tr.isMinor (t' + d) = true ∧ ∀ j < d, tr.isMinor (t' + j) = false := by
        have haux : ∀ n, tr.isMinor (t' + n) = true →
            ∃ d, tr.isMinor (t' + d) = true ∧ ∀ j < d, tr.isMinor (t' + j) = false := by
          intro n
          induction n using Nat.strongRecOn with
          | ind n ih =>
            intro hn
            by_cases hprev : ∃ j < n, tr.isMinor (t' + j) = true
            · obtain ⟨j, hjn, hmj⟩ := hprev
              exact ih j hjn hmj
            · exact ⟨n, hn, fun j hjn => Bool.eq_false_iff.mpr fun hmj => hprev ⟨j, hjn, hmj⟩⟩
        have heq : t' + (t - t') = t := by omega
        exact haux (t - t') (by rwa [heq])
      obtain ⟨d, hmin_d, hnone_before⟩ := hex_min
      -- On `[t', t' + d)`, every step is a non-GC mutator step, so `S_old` stays `[]` at `t' + d`!
      have hsOld_d : (tr.state (t' + d)).sOld = [] := by
        have hstep : ∀ k ≤ d, (tr.state (t' + k)).sOld = [] := by
          intro k
          induction k with
          | zero => intro _; exact hsOld_nil
          | succ k ihk =>
            intro hkle
            have heq : t' + (k + 1) = t' + k + 1 := by omega
            rw [heq]
            have hmut := tr.step_mutator (t' + k) (hno_major _ (by omega)) (hnone_before k (by omega))
            exact validProgramStepNonGC_preserves_sOld_empty hmut (ihk (by omega))
        exact hstep d (Nat.le_refl _)
      obtain ⟨_, U, hnext_eq⟩ := tr.step_minor (t' + d) hmin_d
      exact stabilized_minorGC_when_sOld_empty_contradiction U (tr.wf (t' + d))
        (hU (t' + d) (by omega)) hsOld_d
        (fun x hx => by
          rw [← hnext_eq]
          exact hstab_surv (t' + d + 1) (by omega) x ((hstab_iff (t' + d) (by omega) x).mp hx))
  -- 2. Therefore `S_old = []` and `S_new ≠ []` hold continuously on `[t', ∞)`!
  have hall_wonly : ∀ t ≥ t', tr.isMinor t = false ∧ (tr.state t).sOld = [] ∧ (tr.state t).sNew ≠ [] := by
    have hsOld_all : ∀ d, (tr.state (t' + d)).sOld = [] := by
      intro d
      induction d with
      | zero => exact hsOld_nil
      | succ d ih =>
        have heq : t' + (d + 1) = t' + d + 1 := by omega
        rw [heq]
        exact validProgramStepNonGC_preserves_sOld_empty
          (tr.step_mutator (t' + d) (hno_major _ (by omega)) (hno_minor _ (by omega))) ih
    intro t ht
    have heq : t' + (t - t') = t := by omega
    have hso : (tr.state t).sOld = [] := by have h := hsOld_all (t - t'); rwa [heq] at h
    have hW := (sourceSCC_of_unreachAncestors_is_sourceSCC_of_U (tr.wf t) (hU t (by omega))).2
    have hsn : (tr.state t).sNew ≠ [] := by
      rcases hW with hn | ho'
      · exact hn
      · exact absurd hso ho'
    exact ⟨hno_minor t ht, hso, hsn⟩
  -- 3. Obtain a step `t_latched ≥ t'` where `wLiveBase t_latched ≥ 1` (either already > 0 or latched on first alloc)!
  have hex_latched : ∃ t_lat ≥ t', tr.wLiveBase t_lat ≥ 1 := by
    by_cases hpos : tr.wLiveBase t' ≥ 1
    · exact ⟨t', Nat.le_refl _, hpos⟩
    · have hzero : tr.wLiveBase t' = 0 := by omega
      obtain ⟨m0, hcyc0, _⟩ := hF2W t' (by omega)
        (fun j => ⟨hno_major _ (by omega), Or.inl (hall_wonly _ (by omega)).2.2⟩) 1 (Nat.le_refl 1)
      -- Either `wLiveBase (t' + m0) ≥ 1` already, or `wLiveBase (t' + m0) = 0` so step `t' + m0` latches it to `liveCyc ≥ 1`!
      by_cases hp0 : tr.wLiveBase (t' + m0) ≥ 1
      · exact ⟨t' + m0, by omega, hp0⟩
      · have hz0 : tr.wLiveBase (t' + m0) = 0 := by omega
        have h0 := hall_wonly (t' + m0) (by omega)
        have h1 := hall_wonly (t' + m0 + 1) (by omega)
        have ⟨_, hbase_s⟩ := tr.w_only_step (t' + m0) (hno_major _ (by omega)) h0.1 h0.2.1 h0.2.2 h1.2.1 h1.2.2
        rw [hcyc0, hz0] at hbase_s
        simp only [beq_self_eq_true, Bool.and_self, ite_true] at hbase_s
        refine ⟨t' + m0 + 1, by omega, ?_⟩
        rw [hbase_s]
        exact liveCycCount_pos_of_sNew_ne (tr.wf (t' + m0 + 1)) h1.2.2
  obtain ⟨t_lat, ht_lat, hlat_pos⟩ := hex_latched
  -- 4. From `t_lat` onward, `wLiveBase` stays frozen and `wAllocCtr` never resets; cross `T_backstop`!
  let kw : Nat := max 1 (T_backstop (tr.wLiveBase t_lat) - tr.wAllocCtr t_lat)
  have hkw_pos : kw ≥ 1 := Nat.le_max_left ..
  obtain ⟨m, hcyc_m, hcnt_m⟩ := hF2W t_lat (by omega)
    (fun j => ⟨hno_major _ (by omega), Or.inl (hall_wonly _ (by omega)).2.2⟩) kw hkw_pos
  have ⟨hwctr_eq, hwbase_eq⟩ := opTrace_w_only_frozen_bounds tr t_lat hlat_pos (m + 1)
    (fun j _ => ⟨hno_major _ (by omega), (hall_wonly _ (by omega)).1,
      (hall_wonly _ (by omega)).2.1, (hall_wonly _ (by omega)).2.2⟩)
  have heq : t_lat + (m + 1) = t_lat + m + 1 := by omega
  have hge : tr.wAllocCtr (t_lat + m + 1) ≥ T_backstop (tr.wLiveBase (t_lat + m + 1)) := by
    rw [← heq, hwctr_eq, hwbase_eq, hcnt_m]; dsimp only [kw]; omega
  have h0 := hall_wonly (t_lat + m) (by omega)
  have h1 := hall_wonly (t_lat + m + 1) (by omega)
  have hlat := tr.w_backstop_latches (t_lat + m) (hno_major _ (by omega)) h0.1 hcyc_m
    h0.2.1 h0.2.2 h1.2.1 h1.2.2 hge
  exact ⟨hall_wonly, t_lat + m + 1, by omega, hlat⟩

/-- **Theorem 30 Step 5b (`stabilized_sOld_nonempty_latches_major_via_lemma28`)** (Audit p. 6):
    When `S_old` remains continuously non-empty for all `t ≥ t_star` without `MajorGC`,
    **Lemma 28 (`explicit_k_star_crosses_T_major_AI`)** + `OpFairF2_W` forces `allocCtr` to cross
    `T_major_AI` and latch `PendingGcKind.major` (or execute `MajorGC`) in finite steps! -/
theorem stabilized_sOld_nonempty_latches_major_via_lemma28 {TG : TypeGraph}
    (tr : FullOperationalAITrace TG) {t0 t_star : Nat}
    (ht_star : t_star ≥ t0)
    (hno_major : ∀ t ≥ t0, tr.isMajor t = false)
    (hsOld_ne : ∀ t ≥ t_star, (tr.state t).sOld ≠ [])
    (hF2W : OpFairF2_W tr t0) :
    ∃ t_req ≥ t_star, (tr.gate t_req).pending = .major ∨ tr.isMajor t_req = true := by
  let L0 := tr.majorLiveBase t_star
  let b0 := tr.majorBackoff t_star
  let L1 := liveCycCount TG (tr.state t_star)
  let ctr1 := (tr.state t_star).allocCtr
  obtain ⟨hk_pos, hk_cross⟩ := explicit_k_star_crosses_T_major_AI L0 L1 ctr1 b0
  let k_star := max 1 (max (T_min - ctr1) (max (B_max - ctr1) (max (L0 - ctr1) (2 * L1 + 1))))
  obtain ⟨m, hcyc_m, hcnt_m⟩ := hF2W t_star ht_star
    (fun j => ⟨hno_major _ (by omega), Or.inr (hsOld_ne _ (by omega))⟩) k_star hk_pos
  have ⟨hctr_eq, hbase_eq, hbm_eq, hL_le⟩ := opTrace_major_suffix_bounds tr t_star (m + 1)
    (fun j _ => ⟨hno_major _ (by omega), hsOld_ne _ (by omega)⟩)
  have hL_le' : liveCycCount TG (tr.state (t_star + (m + 1))) ≤ L1 + k_star := by
    rw [← hcnt_m]; exact hL_le
  have hctr_ge : (tr.state (t_star + (m + 1))).allocCtr ≥
      T_major_AI (tr.majorLiveBase (t_star + (m + 1)))
        (liveCycCount TG (tr.state (t_star + (m + 1))))
        (tr.majorBackoff (t_star + (m + 1))) := by
    rw [hctr_eq, hbase_eq, hbm_eq, hcnt_m]
    exact hk_cross _ hL_le'
  have heq : t_star + (m + 1) = t_star + m + 1 := by omega
  rw [heq] at hctr_ge
  have hlat := tr.major_threshold_latches (t_star + m) (hno_major _ (by omega)) hcyc_m
    (hsOld_ne _ (by omega)) (hsOld_ne _ (by omega)) hctr_ge
  exact ⟨t_star + m + 1, by omega, hlat⟩

/-- **Complete Theorem 30 — Clause (1) (`theorem_30_full_automatic_liveness`, Audit p. 6)**:
    End-to-end machine-checked proof of Theorem 30(1) directly over `FullOperationalAITrace`
    with **ZERO** `persistent_sOld_sticky` assumption, **ZERO** `major_reclaims_all` assumption,
    and explicit `DeferGate` pending-request execution:
    `U_o` monotonic shrink & stabilization → case split on `S_old = ∅` (contradiction on `MinorGC`
    or non-resetting backstop crossing) vs `S_old ≠ ∅` continuously (Lemma 28 crossing) → latched
    `PendingGcKind.major` eventual execution → `MajorGC` completeness contradiction! -/
theorem theorem_30_full_automatic_liveness {TG : TypeGraph} (tr : FullOperationalAITrace TG)
    {t0 : Nat} {o : ObjId}
    (hpers : ∀ t ≥ t0, o ∈ (tr.state t).liveIds → SafeState.Unreachable TG (tr.state t) o)
    (hF2W : OpFairF2_W tr t0) :
    ∃ t2 ≥ t0, o ∉ (tr.state t2).liveIds := by
  exact Classical.byContradiction fun hnever => by
    have halways : ∀ t ≥ t0, o ∈ (tr.state t).liveIds := fun t ht =>
      Classical.byContradiction fun hnot => hnever ⟨t, ht, hnot⟩
    have hU : ∀ t ≥ t0, SafeState.Unreachable TG (tr.state t) o :=
      fun t ht => hpers t ht (halways t ht)
    have hno_major : ∀ t ≥ t0, tr.isMajor t = false := by
      intro t ht
      cases hm : tr.isMajor t with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨U, mode, heq⟩ := tr.step_major t hm
        have hnotU := (runMajorMode_reclaims_all U mode (tr.wf t)).2.1 o
        rw [← heq] at hnotU
        exact hnotU (hU (t + 1) (by omega))
    -- Step 1: `U_o` monotonically shrinks and stabilizes at `t_star ≥ t0`
    obtain ⟨t_star, ht_star, _, hstab_iff, hstab_surv⟩ :=
      unreachAncestors_eventually_stabilizes tr.state tr.wf tr.step_valid hpers halways
    -- Step 2: Obtain a latched `PendingGcKind.major` request in BOTH cases (`S_old = ∅` vs `S_old ≠ ∅`)
    have hex_req : ∃ t_req ≥ t_star, (tr.gate t_req).pending = .major ∨ tr.isMajor t_req = true := by
      by_cases hex_empty : ∃ t' ≥ t_star, (tr.state t').sOld = []
      · obtain ⟨t', ht', hsOld_nil⟩ := hex_empty
        obtain ⟨_, t_req, ht_req, hlat⟩ :=
          stabilized_sOld_empty_no_minor_backstop_never_resets tr ht_star ht' hno_major hU
            hstab_surv hstab_iff hsOld_nil hF2W
        exact ⟨t_req, by omega, hlat⟩
      · have hsOld_ne : ∀ t ≥ t_star, (tr.state t).sOld ≠ [] := fun t ht hnil =>
          hex_empty ⟨t, ht, hnil⟩
        exact stabilized_sOld_nonempty_latches_major_via_lemma28 tr ht_star hno_major hsOld_ne hF2W
    -- Step 3: Latched `pending = .major` eventually executes `MajorGC` → contradiction!
    obtain ⟨t_req, ht_req, hlat⟩ := hex_req
    obtain ⟨t_exec, ht_exec, hmaj_exec⟩ :=
      latched_pending_major_eventually_executes tr hlat
        (fun j hj _ => (sourceSCC_of_unreachAncestors_is_sourceSCC_of_U (tr.wf j) (hU j (by omega))).2)
    have hf := hno_major t_exec (by omega)
    rw [hf] at hmaj_exec; cases hmaj_exec

/-- **Complete Theorem 30 — Clause (2) (`theorem_30_reclaimed_or_weak_resurrected`, Audit p. 6)**:
    Explicitly separates the `WeakUpgrade` resurrection branch from automatic reclamation:
    for ANY initially strongly unreachable ARC object `o ∈ U(tr.state t0)` under `OpFairF2_W`
    (with ZERO `reentry_only_via_weakUpgrade` or `persistent_sOld_sticky` assumptions — both
    discharged directly via Lemma 29 / `source_of_new_roots_lemma` and Step 1–5 above!), either:
    1. `o` is reclaimed automatically (`o ∉ (tr.state t2).liveIds`), OR
    2. `o` is weakly resurrected (`WeakResurrected TG tr.state t0 t2 o`) via `WeakUpgrade`
       targeting an unreachable ancestor `x ∈ U_o` (including `x = o`). -/
theorem theorem_30_reclaimed_or_weak_resurrected {TG : TypeGraph} (tr : FullOperationalAITrace TG)
    {t0 : Nat} {o : ObjId}
    (hU0 : SafeState.Unreachable TG (tr.state t0) o)
    (ho_arc : ∀ t ≥ t0, o ∈ (tr.state t).liveIds → (tr.state t).isArc o = true)
    (hF2W : OpFairF2_W tr t0) :
    ∃ t2 ≥ t0, o ∉ (tr.state t2).liveIds ∨ WeakResurrected TG tr.state t0 t2 o := by
  have hreentry := validProgramTrace_reentry_only_via_weakUpgrade tr.state tr.wf tr.step_valid
  by_cases hres : ∃ t ≥ t0, o ∈ (tr.state t).liveIds ∧ SafeState.Reach_heap TG (tr.state t) o
  · obtain ⟨t, ht, _, hr⟩ := hres
    exact exists_reclaimed_or_first_weak_resurrection tr.state hU0 ho_arc hreentry ht hr
  · have hpers : ∀ t ≥ t0, o ∈ (tr.state t).liveIds → SafeState.Unreachable TG (tr.state t) o :=
      fun t ht hlive => ⟨ho_arc t ht hlive, fun hr => hres ⟨t, ht, hlive, hr⟩⟩
    obtain ⟨t2, ht2, hrecl⟩ := theorem_30_full_automatic_liveness tr hpers hF2W
    exact ⟨t2, ht2, Or.inl hrecl⟩

/-- **Finite-Program Tail Cleanup Corollary (`theorem_30_finite_program_exit_cleanup`, Audit p. 6)**:
    Explicitly separated from infinite-trace `FairF2_W` automatic liveness: when a finite program
    reaches termination at safe-point state `σ_end` (with `WF TG σ_end`) before automatic
    thresholds are crossed — or with a deferred `PendingGcKind.major` still latched after a W1
    inline fast-path store and zero subsequent cycle-capable allocations — invoking final exit
    cleanup `talqor_gc_collect_exit_cleanup()` (`runMajorMode TG U mode σ_end`) deterministically
    reclaims EVERY unreachable object `o ∈ U(σ_end)`, restoring `WF` and `U = ∅` for BOTH Base
    SSCC and Major-GC DFS-FVS across all 3 Major collection modes! -/
theorem theorem_30_finite_program_exit_cleanup {TG : TypeGraph}
    (U : SurvivorOperator TG) (mode : DfsFvsMajorMode)
    {σ_end : SafeState} (hwf : WF TG σ_end) :
    let σ_clean := runMajorMode TG U mode σ_end
    WF TG σ_clean ∧
    (∀ o, SafeState.Unreachable TG σ_end o → o ∉ σ_clean.liveIds) ∧
    (∀ o, ¬ SafeState.Unreachable TG σ_clean o) := by
  have h := runMajorMode_reclaims_all U mode hwf
  exact ⟨h.1, h.2.2, h.2.1⟩

end StageFix1ASchedulerAndLiveness

/-! ## 5.11 Stage Fix-2A — Four Major-GC Events, Exogenous-Clock Empty-Candidate Trajectory,
    Algorithm 1 Atomic `SyncWitnessSet`, and Theorem 12 Converse (Single-Round Minimum Seeds &
    Minimum Scan Domain + `n`-Cycle+Self-Loops Three-Count Separation) -/

section StageFix2ACompletenessTheorems

/-! ### 5.11.1 P0·02A — Four Explicit Major-GC Events, Theorem 13(2a) Tightening, &
    External-Clock Empty-Candidate Distinguishing Trajectory -/

/-- Event 1 (`issue_request`): a Major-GC request is issued at step `t`. -/
def MajorIssueRequestAt {TG : TypeGraph} (tr : FullAITrace TG) (t : Nat) : Prop :=
  tr.majorReq t = true

/-- Event 2 (`enter_collector`): at a flushable safe point with `canFlush = true`, the latched
    pending kind is `.major`, so the runtime enters the Major-GC routine BEFORE checking whether
    `W = S_new ∪ S_old` is non-empty. -/
def MajorEnterCollectorAt {TG : TypeGraph} (tr : FullAITrace TG) (t : Nat) : Prop :=
  tr.flushPoint t = true ∧
  (tr.gate t).canFlush = true ∧
  fullAILatchedPending (tr.gate t) (tr.majorReq t) (tr.minorReq t) = .major

/-- Event 3 (`nonempty_candidates`): the runtime enters the Major-GC routine AND the candidate
    witness set `W = S_new ∪ S_old` is non-empty (equivalent under `FullAIMajorSchedule` to
    `tr.isMajor t = true`). -/
def MajorNonemptyCandidatesAt {TG : TypeGraph} (tr : FullAITrace TG) (t : Nat) : Prop :=
  MajorEnterCollectorAt tr t ∧ ((tr.state t).sNew ≠ [] ∨ (tr.state t).sOld ≠ [])

/-- Event 4 (`actual_scan`): the runtime enters Major-GC with non-empty candidates AND CSR Phase 1
    (`markGrayM`) visits at least one live cycle-capable vertex (`|M| ≥ 1`). -/
def MajorActualScanAt (TG : TypeGraph) (tr : FullAITrace TG) (t : Nat) : Prop :=
  MajorNonemptyCandidatesAt tr t ∧
  ∃ v ∈ (tr.state t).liveIds,
    markGrayM TG (tr.state t) (roundSeeds TG (tr.state t) true (fun _ => False)) v

/-- Allocation-index predicate for Event 2 (`enter_collector`). -/
def MajorEnterCollectorAtAllocIdx {TG : TypeGraph} (tr : FullAITrace TG) (t k_enter : Nat) : Prop :=
  MajorEnterCollectorAt tr t ∧ cumCycAllocIdx tr.isCycAlloc t = k_enter

/-- Allocation-index predicate for Event 3 (`nonempty_candidates`). -/
def MajorNonemptyCandidatesAtAllocIdx {TG : TypeGraph} (tr : FullAITrace TG) (t k_cand : Nat) : Prop :=
  MajorNonemptyCandidatesAt tr t ∧ cumCycAllocIdx tr.isCycAlloc t = k_cand

/-- Allocation-index predicate for Event 4 (`actual_scan`). -/
def MajorActualScanAtAllocIdx (TG : TypeGraph) (tr : FullAITrace TG) (t k_scan : Nat) : Prop :=
  MajorActualScanAt TG tr t ∧ cumCycAllocIdx tr.isCycAlloc t = k_scan

/-- Under `FullAIMajorSchedule`, `MajorNonemptyCandidatesAt tr t` is equivalent to `tr.isMajor t = true`. -/
theorem majorNonemptyCandidates_iff_isMajor {TG : TypeGraph} (tr : FullAITrace TG)
    (hsched : FullAIMajorSchedule tr) (t : Nat) :
    MajorNonemptyCandidatesAt tr t ↔ tr.isMajor t = true := by
  rw [hsched.majorExec_eq t]
  unfold MajorNonemptyCandidatesAt MajorEnterCollectorAt fullAIMajorExecPred
  have hne : ∀ {α : Type} (l : List α), (!l.isEmpty) = true ↔ l ≠ [] := by
    intro α l; cases l <;> simp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hne, and_assoc]

/-- Under `WF TG (tr.state t)`, `MajorActualScanAt TG tr t ↔ MajorNonemptyCandidatesAt tr t`,
    because `(I4)` guarantees every `w ∈ W(σ)` is a live cycle-capable vertex lying in `markGrayM`. -/
theorem majorActualScan_iff_nonemptyCandidates {TG : TypeGraph} (tr : FullAITrace TG) (t : Nat)
    (hwf : WF TG (tr.state t)) :
    MajorActualScanAt TG tr t ↔ MajorNonemptyCandidatesAt tr t := by
  constructor
  · exact fun h => h.1
  · intro hcand
    refine ⟨hcand, ?_⟩
    rcases hcand.2 with hsn | hso
    · cases hs : (tr.state t).sNew with
      | nil => exact absurd hs hsn
      | cons w _ =>
        have hwW : (tr.state t).witnesses w := Or.inl (by rw [hs]; exact List.mem_cons_self ..)
        have hcyc := hwf.i4_subset_cyc w hwW
        exact ⟨w, SafeState.isCycObj_mem_liveIds hcyc,
          seed_mem_markGrayM (Or.inl (by simpa [roundW0] using hwW)) hcyc⟩
    · cases hs : (tr.state t).sOld with
      | nil => exact absurd hs hso
      | cons w _ =>
        have hwW : (tr.state t).witnesses w := Or.inr (by rw [hs]; exact List.mem_cons_self ..)
        have hcyc := hwf.i4_subset_cyc w hwW
        exact ⟨w, SafeState.isCycObj_mem_liveIds hcyc,
          seed_mem_markGrayM (Or.inl (by simpa [roundW0] using hwW)) hcyc⟩

/-- Strict implication chain among the collector entry/candidate/scan events. -/
theorem majorEvents_hierarchy {TG : TypeGraph} (tr : FullAITrace TG) (t : Nat) :
    (MajorActualScanAt TG tr t → MajorNonemptyCandidatesAt tr t) ∧
    (MajorNonemptyCandidatesAt tr t → MajorEnterCollectorAt tr t) :=
  ⟨fun h => h.1, fun h => h.1⟩

/-- **Tightened Theorem 13(2a) (`theorem_13_2a_exogenous_clock_four_events`)**:
    Under a shared exogenous clock (identical `isCycAlloc`, exogenous `majorReq`, `minorReq`,
    `flushPoint`, `DeferGate` blocking depths `(gcDeferDepth, arcReleaseDepth, inGc)` for `t ≥ t_start`,
    and matching initial `gate.pending` at `t_start`), Base SSCC and Major-GC DFS-FVS agree
    bit-identically on **`issue_request`** (`k_req`) AND **`enter_collector`** (`k_enter`) at EVERY
    step `t ≥ t_start` unconditionally; they ALSO agree on **`nonempty_candidates`** (`tr.isMajor`,
    `k_exec`) and **`actual_scan`** (`k_scan`) at step `t` iff `W(σ₁) ≠ ∅ ↔ W(σ₂) ≠ ∅` whenever
    `enter_collector` fires at `t`! -/
theorem theorem_13_2a_exogenous_clock_four_events {TG : TypeGraph}
    (tr₁ tr₂ : FullAITrace TG)
    (hsched₁ : FullAIMajorSchedule tr₁) (hsched₂ : FullAIMajorSchedule tr₂)
    (t_start : Nat)
    (halloc : ∀ t, tr₁.isCycAlloc t = tr₂.isCycAlloc t)
    (hpend0 : (tr₁.gate t_start).pending = (tr₂.gate t_start).pending)
    (hexog : ∀ t ≥ t_start,
      tr₁.majorReq t = tr₂.majorReq t ∧
      tr₁.minorReq t = tr₂.minorReq t ∧
      tr₁.flushPoint t = tr₂.flushPoint t ∧
      (tr₁.gate t).gcDeferDepth = (tr₂.gate t).gcDeferDepth ∧
      (tr₁.gate t).arcReleaseDepth = (tr₂.gate t).arcReleaseDepth ∧
      (tr₁.gate t).inGc = (tr₂.gate t).inGc) :
    ∀ t ≥ t_start,
      tr₁.gate t = tr₂.gate t ∧
      cumCycAllocIdx tr₁.isCycAlloc t = cumCycAllocIdx tr₂.isCycAlloc t ∧
      (MajorIssueRequestAt tr₁ t ↔ MajorIssueRequestAt tr₂ t) ∧
      (∀ k, MajorRequestedAtAllocIdx tr₁ t k ↔ MajorRequestedAtAllocIdx tr₂ t k) ∧
      (MajorEnterCollectorAt tr₁ t ↔ MajorEnterCollectorAt tr₂ t) ∧
      (∀ k, MajorEnterCollectorAtAllocIdx tr₁ t k ↔ MajorEnterCollectorAtAllocIdx tr₂ t k) ∧
      ((MajorNonemptyCandidatesAt tr₁ t ↔ MajorNonemptyCandidatesAt tr₂ t) ↔
        (MajorEnterCollectorAt tr₁ t →
          (((tr₁.state t).sNew ≠ [] ∨ (tr₁.state t).sOld ≠ []) ↔
           ((tr₂.state t).sNew ≠ [] ∨ (tr₂.state t).sOld ≠ [])))) ∧
      ((tr₁.isMajor t = tr₂.isMajor t) ↔
        (MajorEnterCollectorAt tr₁ t →
          (((tr₁.state t).sNew ≠ [] ∨ (tr₁.state t).sOld ≠ []) ↔
           ((tr₂.state t).sNew ≠ [] ∨ (tr₂.state t).sOld ≠ [])))) ∧
      ((MajorActualScanAt TG tr₁ t ↔ MajorActualScanAt TG tr₂ t) ↔
        (MajorEnterCollectorAt tr₁ t →
          (((tr₁.state t).sNew ≠ [] ∨ (tr₁.state t).sOld ≠ []) ↔
           ((tr₂.state t).sNew ≠ [] ∨ (tr₂.state t).sOld ≠ [])))) := by
  have hgate_of_pend : ∀ t ≥ t_start, (tr₁.gate t).pending = (tr₂.gate t).pending →
      tr₁.gate t = tr₂.gate t := by
    intro t ht hp
    have hx := hexog t ht
    cases g1 : tr₁.gate t
    cases g2 : tr₂.gate t
    simp only [g1, g2] at hx hp
    cases hx.2.2.2.1; cases hx.2.2.2.2.1; cases hx.2.2.2.2.2; cases hp; rfl
  have hgate_all : ∀ d, tr₁.gate (t_start + d) = tr₂.gate (t_start + d) := by
    intro d
    induction d with
    | zero => simpa using hgate_of_pend t_start (Nat.le_refl _) hpend0
    | succ d ih =>
      have ht := hexog (t_start + d) (by omega)
      have heq : t_start + (d + 1) = t_start + d + 1 := by omega
      rw [heq]
      apply hgate_of_pend (t_start + d + 1) (by omega)
      rw [hsched₁.pending_succ (t_start + d), hsched₂.pending_succ (t_start + d),
          ih, ht.1, ht.2.1, ht.2.2.1]
  intro t ht
  have heq : t_start + (t - t_start) = t := by omega
  have hgate : tr₁.gate t = tr₂.gate t := by have h := hgate_all (t - t_start); rwa [heq] at h
  have hcum := cumCycAllocIdx_eq_of_same_allocs halloc t
  have hx := hexog t ht
  have hreq_iff : MajorIssueRequestAt tr₁ t ↔ MajorIssueRequestAt tr₂ t := by
    unfold MajorIssueRequestAt; rw [hx.1]
  have henter_iff : MajorEnterCollectorAt tr₁ t ↔ MajorEnterCollectorAt tr₂ t := by
    unfold MajorEnterCollectorAt; rw [hx.2.2.1, hgate, hx.1, hx.2.1]
  have hcand_iff :
      (MajorNonemptyCandidatesAt tr₁ t ↔ MajorNonemptyCandidatesAt tr₂ t) ↔
      (MajorEnterCollectorAt tr₁ t →
        (((tr₁.state t).sNew ≠ [] ∨ (tr₁.state t).sOld ≠ []) ↔
         ((tr₂.state t).sNew ≠ [] ∨ (tr₂.state t).sOld ≠ []))) := by
    unfold MajorNonemptyCandidatesAt
    constructor
    · intro hiff he1
      have he2 := henter_iff.mp he1
      exact ⟨fun hw1 => (hiff.mp ⟨he1, hw1⟩).2, fun hw2 => (hiff.mpr ⟨he2, hw2⟩).2⟩
    · intro hcond
      exact ⟨fun ⟨he1, hw1⟩ => ⟨henter_iff.mp he1, (hcond he1).mp hw1⟩,
             fun ⟨he2, hw2⟩ => ⟨henter_iff.mpr he2, (hcond (henter_iff.mpr he2)).mpr hw2⟩⟩
  have hmaj_iff : (tr₁.isMajor t = tr₂.isMajor t) ↔
      (MajorNonemptyCandidatesAt tr₁ t ↔ MajorNonemptyCandidatesAt tr₂ t) := by
    rw [majorNonemptyCandidates_iff_isMajor tr₁ hsched₁ t,
        majorNonemptyCandidates_iff_isMajor tr₂ hsched₂ t]
    cases tr₁.isMajor t <;> cases tr₂.isMajor t <;> simp
  have hscan_iff :
      (MajorActualScanAt TG tr₁ t ↔ MajorActualScanAt TG tr₂ t) ↔
      (MajorNonemptyCandidatesAt tr₁ t ↔ MajorNonemptyCandidatesAt tr₂ t) := by
    rw [majorActualScan_iff_nonemptyCandidates tr₁ t (tr₁.wf t),
        majorActualScan_iff_nonemptyCandidates tr₂ t (tr₂.wf t)]
  refine ⟨hgate, hcum, hreq_iff, ?_, henter_iff, ?_, hcand_iff, hmaj_iff.trans hcand_iff,
    hscan_iff.trans hcand_iff⟩
  · intro k; unfold MajorRequestedAtAllocIdx; rw [hx.1, hcum]
  · intro k; unfold MajorEnterCollectorAtAllocIdx; rw [henter_iff, hcum]

/-- **Theorem 13(2b′) Initial-Pending & Synchronized Reset Corollary
    (`theorem_26_2b_prime_new_requests_or_same_initial_pending`)**:
    1. Immediately after ANY flushable safe point (`flushPoint t_sync = true ∧ (gate t_sync).canFlush = true`),
       `FullAIMajorSchedule` resets `(gate (t_sync + 1)).pending = .none`;
    2. On ANY interval `[t_start, t_end]` where `S_old ≠ []`, `explicitGc = false`, the 6-tuple
       trigger inputs and `DeferGate` blocking flags match, `allocCtr` matches at `t_start`, and
       initial `pending = .none` on BOTH traces at `t_start` (with matching `majorReq t_start`,
       e.g., `false` after reset), BOTH `majorReq` and `isMajor` (and all 4 collector events &
       allocation indices) agree bit-identically across `[t_start, t_end]`! -/
theorem theorem_26_2b_prime_new_requests_or_same_initial_pending {TG : TypeGraph}
    (tr₁ tr₂ : FullAITrace TG)
    (hsched₁ : FullAIMajorSchedule tr₁) (hsched₂ : FullAIMajorSchedule tr₂) :
    (∀ t_sync, tr₁.flushPoint t_sync = true → (tr₁.gate t_sync).canFlush = true →
      (tr₁.gate (t_sync + 1)).pending = .none) ∧
    (∀ t_start t_end,
      (∀ t < t_end, tr₁.isCycAlloc t = tr₂.isCycAlloc t) →
      (tr₁.state t_start).allocCtr = (tr₂.state t_start).allocCtr →
      (tr₁.gate t_start).pending = .none →
      (tr₂.gate t_start).pending = .none →
      tr₁.majorReq t_start = tr₂.majorReq t_start →
      (∀ t, t_start ≤ t → t ≤ t_end →
        (tr₁.state t).sOld ≠ [] ∧
        (tr₂.state t).sOld ≠ [] ∧
        tr₁.explicitGc t = false ∧
        tr₂.explicitGc t = false ∧
        liveCycCount TG (tr₁.state t) = liveCycCount TG (tr₂.state t) ∧
        tr₁.majorLiveBase t = tr₂.majorLiveBase t ∧
        tr₁.majorBackoff t = tr₂.majorBackoff t ∧
        tr₁.isMinor t = tr₂.isMinor t ∧
        tr₁.flushPoint t = tr₂.flushPoint t ∧
        tr₁.minorReq t = tr₂.minorReq t ∧
        (tr₁.gate t).gcDeferDepth = (tr₂.gate t).gcDeferDepth ∧
        (tr₁.gate t).arcReleaseDepth = (tr₂.gate t).arcReleaseDepth ∧
        (tr₁.gate t).inGc = (tr₂.gate t).inGc) →
      ∀ t, t_start ≤ t → t ≤ t_end →
        tr₁.majorReq t = tr₂.majorReq t ∧
        tr₁.isMajor t = tr₂.isMajor t ∧
        (MajorIssueRequestAt tr₁ t ↔ MajorIssueRequestAt tr₂ t) ∧
        (MajorEnterCollectorAt tr₁ t ↔ MajorEnterCollectorAt tr₂ t) ∧
        (MajorNonemptyCandidatesAt tr₁ t ↔ MajorNonemptyCandidatesAt tr₂ t) ∧
        (MajorActualScanAt TG tr₁ t ↔ MajorActualScanAt TG tr₂ t)) := by
  refine ⟨fun t_sync hfp hcf => by rw [hsched₁.pending_succ t_sync, hfp, hcf]; rfl, ?_⟩
  intro t_start t_end halloc hctr0 hp1 hp2 hreq0 hint t h1 h2
  have hmain := theorem_26_2b_six_tuple_sOld_nonempty_interval tr₁ tr₂ hsched₁ hsched₂
    t_start t_end halloc ⟨hctr0, hp1.trans hp2.symm, hreq0⟩ hint t h1 h2
  obtain ⟨_, hgate, hreq, hmaj, _, _, _⟩ := hmain
  have hi := hint t h1 h2
  have hcand : MajorNonemptyCandidatesAt tr₁ t ↔ MajorNonemptyCandidatesAt tr₂ t := by
    rw [majorNonemptyCandidates_iff_isMajor tr₁ hsched₁ t,
        majorNonemptyCandidates_iff_isMajor tr₂ hsched₂ t, hmaj]
  have hscan : MajorActualScanAt TG tr₁ t ↔ MajorActualScanAt TG tr₂ t := by
    rw [majorActualScan_iff_nonemptyCandidates tr₁ t (tr₁.wf t),
        majorActualScan_iff_nonemptyCandidates tr₂ t (tr₂.wf t)]
    exact hcand
  refine ⟨hreq, hmaj, ?_, ?_, hcand, hscan⟩
  · unfold MajorIssueRequestAt; rw [hreq]
  · unfold MajorEnterCollectorAt; rw [hi.2.2.2.2.2.2.2.2.1, hgate, hreq, hi.2.2.2.2.2.2.2.2.2.1]

/-- Concrete 2-object rooted 2-cycle (`a = 0 ↔ b = 1`) post-Major state for the Review p. 4
    external-clock empty-candidate distinguishing trajectory:
    Base retains `sOld = [0, 1]`, while DFS-FVS retains `sOld = [0]`. -/
def ce13_2a_postMajorState (fvsCompressed : Bool) : SafeState where
  liveIds := [0, 1]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 2, false, fun s => if s = 0 then some (Val.ptr 1) else if s = 1 then some Val.null else none, false, true⟩
    else if o = 1 then some ⟨0, 2, false, fun s => if s = 0 then some (Val.ptr 0) else if s = 1 then some Val.null else none, false, !fvsCompressed⟩
    else none
  heap_dom := fun o => by
    by_cases h0 : o = 0
    · subst h0; simp
    · by_cases h1 : o = 1
      · subst h1; simp
      · simp [h0, h1]
  roots := fun o => if o < 2 then 1 else 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := []
  sNew_nodup := by decide
  sOld := if fvsCompressed then [0] else [0, 1]
  sOld_nodup := by cases fvsCompressed <;> decide
  allocCtr := 0

private theorem ce13_2a_postMajorState_edges (fvs : Bool) :
    ((ce13_2a_postMajorState fvs).G_heap dir4bTG).edges = [⟨0, 0, 1⟩, ⟨1, 0, 0⟩] := by
  cases fvs <;> decide

theorem ce13_2a_postMajorState_wf (fvs : Bool) : WF dir4bTG (ce13_2a_postMajorState fvs) := by
  have hin0 : inDeg ((ce13_2a_postMajorState fvs).G_heap dir4bTG) 0 = 1 := by
    unfold inDeg; rw [ce13_2a_postMajorState_edges]; decide
  have hin1 : inDeg ((ce13_2a_postMajorState fvs).G_heap dir4bTG) 1 = 1 := by
    unfold inDeg; rw [ce13_2a_postMajorState_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce13_2a_postMajorState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp [dir4bTG]
        · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
      · by_cases h1 : o = 1
        · subst h1; simp only [ce13_2a_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp [dir4bTG]
          · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
        · simp [ce13_2a_postMajorState, h0, h1] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce13_2a_postMajorState, ite_true, Option.some.injEq] at hr; subst hr
        change 2 = inDeg _ 0 + 1; omega
      · by_cases h1 : o = 1
        · subst h1; simp only [ce13_2a_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          change 2 = inDeg _ 1 + 1; omega
        · simp [ce13_2a_postMajorState, h0, h1] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce13_2a_postMajorState, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · by_cases h1 : o = 1
        · subst h1; simp only [ce13_2a_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
        · simp [ce13_2a_postMajorState, h0, h1] at hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce13_2a_postMajorState, ite_true, Option.some.injEq] at hr; subst hr; dsimp; omega
      · by_cases h1 : o = 1
        · subst h1; simp only [ce13_2a_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; dsimp; omega
        · simp [ce13_2a_postMajorState, h0, h1] at hr
    i3_root_closure := fun o ho => by
      by_cases hlt : o < 2
      · match o with | 0 | 1 => simp [ce13_2a_postMajorState]
      · simp [ce13_2a_postMajorState, hlt] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce13_2a_postMajorState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; simp [ce13_2a_postMajorState]
        · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
      · by_cases h1 : o = 1
        · subst h1; simp only [ce13_2a_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; simp [ce13_2a_postMajorState]
          · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
        · simp [ce13_2a_postMajorState, h0, h1] at hr
    i3_weak_closure := fun _ _ h => by simp [ce13_2a_postMajorState] at h
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce13_2a_postMajorState, ite_true, Option.some.injEq] at hr; subst hr
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · by_cases h1 : o = 1
        · subst h1; simp only [ce13_2a_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
        · simp [ce13_2a_postMajorState, h0, h1] at hr
    i4_disjoint := fun _ ⟨h, _⟩ => by cases h
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h
      · cases h
      · cases fvs <;> simp only [ce13_2a_postMajorState, ite_true, Bool.false_eq_true, ite_false,
          List.mem_cons, List.not_mem_nil, or_false] at h
        · rcases h with rfl | rfl <;> decide
        · subst h; decide
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [ce13_2a_postMajorState, ite_true, Option.some.injEq] at hr; subst hr
        cases fvs <;> simp [SafeState.witnesses, ce13_2a_postMajorState]
      · by_cases h1 : o = 1
        · subst h1; simp only [ce13_2a_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          cases fvs <;> simp [SafeState.witnesses, ce13_2a_postMajorState]
        · simp [ce13_2a_postMajorState, h0, h1] at hr
    i5_dfvs := fun v hcyc => by
      have hE : (inducedSubgraph ((ce13_2a_postMajorState fvs).G_heap dir4bTG)
          (fun x => ¬ (ce13_2a_postMajorState fvs).witnesses x)).edges = [] := by
        cases fvs <;> decide
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
    i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
      rw [ce13_2a_postMajorState_edges] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp only [ce13_2a_postMajorState, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
      · simp only [ce13_2a_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      rw [ce13_2a_postMajorState_edges] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp only [ce13_2a_postMajorState, ite_true, show (1 : ObjId) ≠ 0 by decide, ite_false, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by dsimp; decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [ce13_2a_postMajorState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
        exact ⟨by dsimp; decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }

/-- Helper: promoting `StructuralWF` + `IsDFVS` to full `WF`. -/
private theorem wf_of_structural_and_dfvs {TG : TypeGraph} {σ : SafeState}
    (hs : StructuralWF TG σ) (hdfvs : IsDFVS (σ.G_heap TG) σ.witnesses) : WF TG σ :=
  { slots_dom := hs.slots_dom
    i1_arc_accounting := hs.i1_arc_accounting
    i1_immortal := hs.i1_immortal
    i2_live_pos := hs.i2_live_pos
    i3_root_closure := hs.i3_root_closure
    i3_heap_closure := hs.i3_heap_closure
    i3_weak_closure := hs.i3_weak_closure
    i3_weak_unique := hs.i3_weak_unique
    i4_disjoint := hs.i4_disjoint
    i4_subset_cyc := hs.i4_subset_cyc
    i4_header_bit := hs.i4_header_bit
    i5_dfvs := hdfvs
    i6_prim_leaf_closure := hs.i6_prim_leaf_closure
    i6_type_graph := hs.i6_type_graph }

/-- Concrete Step-2 and Step-3 states for `ce13_2a_exogenous_empty_candidate_separation`
    (extracted as top-level helpers to keep kernel reduction fast). -/
private def ce13_2a_step2 (fvs : Bool) : SafeState :=
  execClearSlot dir4bTG (ce13_2a_postMajorState fvs) 1 0

private def ce13_2a_step3 (fvs : Bool) : SafeState :=
  execDropRoot dir4bTG (ce13_2a_step2 fvs) 0

private theorem ce13_2a_step2_wf (fvs : Bool) : WF dir4bTG (ce13_2a_step2 fvs) := by
  have hsw : StructuralWF dir4bTG (ce13_2a_step2 fvs) :=
    (theorem_1_clearSlot_preservation (ce13_2a_postMajorState_wf fvs).toStructural
      (u := 1) (ru := ⟨0, 2, false, fun s => if s = 0 then some (Val.ptr 0) else if s = 1 then some Val.null else none, false, !fvs⟩)
      (s := 0) rfl (by dsimp; decide)
      (receiverExternalRootAnchor_of_direct_root (by cases fvs <;> decide) (by cases fvs <;> decide))).1
  apply wf_of_structural_and_dfvs hsw
  have hE2 : ((ce13_2a_step2 fvs).G_heap dir4bTG).edges = [⟨0, 0, 1⟩] := by
    cases fvs <;> decide
  intro v hcyc
  have hstep1 : ∀ a b, Reach (inducedSubgraph ((ce13_2a_step2 fvs).G_heap dir4bTG)
      (fun x => ¬ (ce13_2a_step2 fvs).witnesses x)) a b → a = 1 → b = 1 := by
    intro a b hr
    induction hr with
    | refl => exact id
    | step hadj _ ih =>
      intro ha; subst ha
      obtain ⟨e, he, hsrc, _⟩ := hadj
      have he0 := (mem_inducedSubgraph_edges.mp he).1
      rw [hE2] at he0; simp at he0; subst he0; simp at hsrc
  cases hcyc with
  | single hadj =>
    obtain ⟨e, he, hsrc, hdst⟩ := hadj
    have he0 := (mem_inducedSubgraph_edges.mp he).1
    rw [hE2] at he0; simp at he0; subst he0
    have hv0 : v = 0 := by simpa using hsrc.symm
    have hv1 : v = 1 := by simpa using hdst.symm
    rw [hv0] at hv1; cases hv1
  | step hadj hr =>
    obtain ⟨e, he, hsrc, hdst⟩ := hadj
    have he0 := (mem_inducedSubgraph_edges.mp he).1
    rw [hE2] at he0; simp at he0; subst he0
    have hv0 : v = 0 := by simpa using hsrc.symm
    have hv1 : v = 1 := hstep1 _ v hr.toReach (by simpa using hdst.symm)
    rw [hv0] at hv1; cases hv1

private theorem ce13_2a_step3_wf (fvs : Bool) : WF dir4bTG (ce13_2a_step3 fvs) := by
  have hroot : (ce13_2a_step2 fvs).roots 0 ≥ 1 := by cases fvs <;> decide
  have hsw : StructuralWF dir4bTG (ce13_2a_step3 fvs) :=
    theorem_1_arc_preservation (ce13_2a_step2_wf fvs).toStructural (MutatorStep.dropRoot hroot)
  apply wf_of_structural_and_dfvs hsw
  have hE3 : ((ce13_2a_step3 fvs).G_heap dir4bTG).edges = [] := by cases fvs <;> decide
  intro v hcyc
  cases hcyc with
  | single hadj =>
    obtain ⟨e, he, _, _⟩ := hadj
    have he0 := (mem_inducedSubgraph_edges.mp he).1; rw [hE3] at he0; cases he0
  | step hadj _ =>
    obtain ⟨e, he, _, _⟩ := hadj
    have he0 := (mem_inducedSubgraph_edges.mp he).1; rw [hE3] at he0; cases he0

private theorem ce13_2a_step3_core_equiv : HeapCoreEquiv (ce13_2a_step3 false) (ce13_2a_step3 true) := by
  have hwfB3 := ce13_2a_step3_wf false
  have hwfF3 := ce13_2a_step3_wf true
  have hB3_live : (ce13_2a_step3 false).liveIds = [1] := by decide
  have hF3_live : (ce13_2a_step3 true).liveIds = [1] := by decide
  have hB3_weakIds : (ce13_2a_step3 false).weakIds = [] := by decide
  have hF3_weakIds : (ce13_2a_step3 true).weakIds = [] := by decide
  refine ⟨by decide, funext fun o => ?_, by decide, funext fun cb => ?_, fun o => ?_⟩
  · by_cases h1 : o = 1
    · subst h1; decide
    · by_cases h0 : o = 0
      · subst h0; decide
      · have hnotB : o ∉ (ce13_2a_step3 false).liveIds := by rw [hB3_live]; simp [h1]
        have hnotF : o ∉ (ce13_2a_step3 true).liveIds := by rw [hF3_live]; simp [h1]
        have hrB : (ce13_2a_step3 false).roots o = 0 := Classical.byContradiction fun hne =>
          hnotB (hwfB3.i3_root_closure o (Nat.pos_of_ne_zero hne))
        have hrF : (ce13_2a_step3 true).roots o = 0 := Classical.byContradiction fun hne =>
          hnotF (hwfF3.i3_root_closure o (Nat.pos_of_ne_zero hne))
        rw [hrB, hrF]
  · have hBcb : (ce13_2a_step3 false).weakCB cb = none := by
      cases hc : (ce13_2a_step3 false).weakCB cb with
      | none => rfl
      | some _ =>
        have hm := ((ce13_2a_step3 false).weakCB_dom cb).mp (by simp [hc])
        rw [hB3_weakIds] at hm; cases hm
    have hFcb : (ce13_2a_step3 true).weakCB cb = none := by
      cases hc : (ce13_2a_step3 true).weakCB cb with
      | none => rfl
      | some _ =>
        have hm := ((ce13_2a_step3 true).weakCB_dom cb).mp (by simp [hc])
        rw [hF3_weakIds] at hm; cases hm
    rw [hBcb, hFcb]
  · by_cases h1 : o = 1
    · subst h1
      have hB1 : ((ce13_2a_step3 false).heap 1).isSome := ((ce13_2a_step3 false).heap_dom 1).mpr (by decide)
      have hF1 : ((ce13_2a_step3 true).heap 1).isSome := ((ce13_2a_step3 true).heap_dom 1).mpr (by decide)
      cases hrB : (ce13_2a_step3 false).heap 1 with
      | none => simp [hrB] at hB1
      | some rB =>
        cases hrF : (ce13_2a_step3 true).heap 1 with
        | none => simp [hrF] at hF1
        | some rF =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
          have htyB : rB.ty = 0 := by
            have h : ((ce13_2a_step3 false).heap 1).map ObjRecord.ty = some 0 := by decide
            rw [hrB] at h; simpa using h
          have htyF : rF.ty = 0 := by
            have h : ((ce13_2a_step3 true).heap 1).map ObjRecord.ty = some 0 := by decide
            rw [hrF] at h; simpa using h
          have hrcB : rB.rc = 1 := by
            have h : ((ce13_2a_step3 false).heap 1).map ObjRecord.rc = some 1 := by decide
            rw [hrB] at h; simpa using h
          have hrcF : rF.rc = 1 := by
            have h : ((ce13_2a_step3 true).heap 1).map ObjRecord.rc = some 1 := by decide
            rw [hrF] at h; simpa using h
          have himB : rB.immortal = false := by
            have h : ((ce13_2a_step3 false).heap 1).map ObjRecord.immortal = some false := by decide
            rw [hrB] at h; simpa using h
          have himF : rF.immortal = false := by
            have h : ((ce13_2a_step3 true).heap 1).map ObjRecord.immortal = some false := by decide
            rw [hrF] at h; simpa using h
          have hwB : rB.hasWeak = false := by
            have h : ((ce13_2a_step3 false).heap 1).map ObjRecord.hasWeak = some false := by decide
            rw [hrB] at h; simpa using h
          have hwF : rF.hasWeak = false := by
            have h : ((ce13_2a_step3 true).heap 1).map ObjRecord.hasWeak = some false := by decide
            rw [hrF] at h; simpa using h
          refine ⟨by rw [htyB, htyF], by rw [hrcB, hrcF], by rw [himB, himF], funext fun s => ?_, by rw [hwB, hwF]⟩
          by_cases hs0 : s = 0
          · subst hs0
            have h1s : ((ce13_2a_step3 false).heap 1).map (fun r => r.slots 0) = some (some Val.null) := by decide
            have h2s : ((ce13_2a_step3 true).heap 1).map (fun r => r.slots 0) = some (some Val.null) := by decide
            rw [hrB] at h1s; rw [hrF] at h2s; simp at h1s h2s; rw [h1s, h2s]
          · by_cases hs1 : s = 1
            · subst hs1
              have h1s : ((ce13_2a_step3 false).heap 1).map (fun r => r.slots 1) = some (some Val.null) := by decide
              have h2s : ((ce13_2a_step3 true).heap 1).map (fun r => r.slots 1) = some (some Val.null) := by decide
              rw [hrB] at h1s; rw [hrF] at h2s; simp at h1s h2s; rw [h1s, h2s]
            · have hnB : rB.slots s = none := by
                cases hsB : rB.slots s with
                | none => rfl
                | some _ =>
                  have hm := (hwfB3.slots_dom 1 rB hrB s).mp (by simp [hsB])
                  rw [htyB] at hm; simp [dir4bTG, hs0, hs1] at hm
              have hnF : rF.slots s = none := by
                cases hsF : rF.slots s with
                | none => rfl
                | some _ =>
                  have hm := (hwfF3.slots_dom 1 rF hrF s).mp (by simp [hsF])
                  rw [htyF] at hm; simp [dir4bTG, hs0, hs1] at hm
              rw [hnB, hnF]
    · have hnotB : (ce13_2a_step3 false).heap o = none := by
        cases hc : (ce13_2a_step3 false).heap o with
        | none => rfl
        | some _ =>
          have hm := ((ce13_2a_step3 false).heap_dom o).mp (by simp [hc])
          rw [hB3_live] at hm; simp [h1] at hm
      have hnotF : (ce13_2a_step3 true).heap o = none := by
        cases hc : (ce13_2a_step3 true).heap o with
        | none => rfl
        | some _ =>
          have hm := ((ce13_2a_step3 true).heap_dom o).mp (by simp [hc])
          rw [hF3_live] at hm; simp [h1] at hm
      rw [hnotB, hnotF]

private theorem ce13_2a_step4_base_eval :
    collectRound dir4bTG (baseSurvivorOp dir4bTG) (ce13_2a_step3 false) true (fun _ => False) =
      (phase2bState (ce13_2a_step3 false) true (fun _ => False), 0, []) := by
  let σB3 := ce13_2a_step3 false
  have hwfB3 := ce13_2a_step3_wf false
  have hB3_live : σB3.liveIds = [1] := by decide
  have hB3_sOld : σB3.sOld = [1] := by decide
  have hB3_Gcyc : (σB3.G_cyc dir4bTG).edges = [] := by decide
  have hM_B3 : ∀ v, markGrayM dir4bTG σB3 (roundSeeds dir4bTG σB3 true (fun _ => False)) v ↔ v = 1 := by
    intro v
    constructor
    · intro hM
      have hl := markGrayM_subset_live hM
      rw [hB3_live] at hl; simpa using hl
    · rintro rfl
      exact seed_mem_markGrayM (Or.inl (Or.inr (by rw [hB3_sOld]; decide))) (by decide)
  letI dMB3 : DecidablePred (markGrayM dir4bTG σB3 (roundSeeds dir4bTG σB3 true (fun _ => False))) := decPred _
  have hD_B3 : ∀ v, rescueD dir4bTG σB3 (markGrayM dir4bTG σB3 (roundSeeds dir4bTG σB3 true (fun _ => False))) v ↔ v = 1 := by
    intro v
    constructor
    · intro hD; exact (hM_B3 v).mp (rescueD_subset_M hD)
    · rintro rfl
      have hM1 := (hM_B3 1).mpr rfl
      have hrt : σB3.roots 1 = 1 := by decide
      have htr : trialRc dir4bTG σB3 (markGrayM dir4bTG σB3 (roundSeeds dir4bTG σB3 true (fun _ => False))) 1 > 0 := by
        rw [lemma_2_5_trialRc_exact hwfB3 hM1, hrt]; omega
      exact rescueD0_subset_rescueD ⟨hM1, htr⟩
  have hG_emp_B3 : ∀ v ∈ σB3.liveIds, ¬ whiteGamma dir4bTG σB3
      (markGrayM dir4bTG σB3 (roundSeeds dir4bTG σB3 true (fun _ => False))) v := by
    intro v _ ⟨hM, hnotD⟩
    exact hnotD ((hD_B3 v).mpr ((hM_B3 v).mp hM))
  have hno_cyc_B3 : ∀ {D : ObjId → Prop} [DecidablePred D] (v : ObjId),
      ¬ Cyclic (inducedSubgraph (σB3.G_cyc dir4bTG) D) v := by
    intro D _ v hcyc
    cases hcyc with
    | single hadj =>
      obtain ⟨e, he, _, _⟩ := hadj
      have hec := (mem_inducedSubgraph_edges.mp he).1; rw [hB3_Gcyc] at hec; cases hec
    | step hadj _ =>
      obtain ⟨e, he, _, _⟩ := hadj
      have hec := (mem_inducedSubgraph_edges.mp he).1; rw [hB3_Gcyc] at hec; cases hec
  have hS2_B3 : ∀ v,
      ((roundSOld1 σB3 true v ∧ ¬ rescueD dir4bTG σB3 (markGrayM dir4bTG σB3 (roundSeeds dir4bTG σB3 true (fun _ => False))) v) ∨
        (baseSurvivorOp dir4bTG).select σB3 (roundW0 σB3 true)
          (rescueD dir4bTG σB3 (markGrayM dir4bTG σB3 (roundSeeds dir4bTG σB3 true (fun _ => False))))
          (roundSOld1 σB3 true) v) ↔ False := by
    intro v
    constructor
    · rintro (⟨h, _⟩ | (⟨h, _⟩ | ⟨_, _, hcyc⟩))
      · exact h
      · exact h
      · exact @hno_cyc_B3 _ (decPred _) v hcyc
    · exact False.elim
  exact collectRound_eval_zero (baseSurvivorOp dir4bTG) true (fun _ => False) (fun _ => False)
    ⟨1, by rw [hB3_live]; decide, Or.inl (Or.inr (by rw [hB3_sOld]; decide))⟩ hG_emp_B3 hS2_B3

private theorem ce13_2a_concrete_facts :
    (ce13_2a_step2 false).liveIds = [0, 1] ∧
    (ce13_2a_step2 true).liveIds = [0, 1] ∧
    (ce13_2a_step2 false).sOld = [0, 1] ∧
    (ce13_2a_step2 true).sOld = [0] ∧
    (ce13_2a_step2 false).sNew = [] ∧
    (ce13_2a_step2 true).sNew = [] ∧
    (ce13_2a_step2 false).allocCtr = 0 ∧
    (ce13_2a_step2 true).allocCtr = 0 ∧
    (ce13_2a_step3 false).liveIds = [1] ∧
    (ce13_2a_step3 true).liveIds = [1] ∧
    (ce13_2a_step3 false).sOld = [1] ∧
    (ce13_2a_step3 false).sNew = [] ∧
    (ce13_2a_step3 true).sOld = [] ∧
    (ce13_2a_step3 true).sNew = [] ∧
    (ce13_2a_step3 false).allocCtr = 0 ∧
    (ce13_2a_step3 true).allocCtr = 0 ∧
    liveCycCount dir4bTG (ce13_2a_postMajorState false) = 2 ∧
    liveCycCount dir4bTG (ce13_2a_postMajorState true) = 2 ∧
    liveCycCount dir4bTG (ce13_2a_step2 false) = 2 ∧
    liveCycCount dir4bTG (ce13_2a_step2 true) = 2 ∧
    liveCycCount dir4bTG (ce13_2a_step3 false) = 1 ∧
    liveCycCount dir4bTG (ce13_2a_step3 true) = 1 ∧
    (ce13_2a_step2 false).roots 0 = 1 ∧ (ce13_2a_step2 false).roots 1 = 1 ∧
    (ce13_2a_step2 true).roots 0 = 1 ∧ (ce13_2a_step2 true).roots 1 = 1 ∧
    (ce13_2a_step3 false).roots 1 = 1 ∧ (ce13_2a_step3 true).roots 1 = 1 := by
  decide

private theorem phase2bState_liveCycCount {TG : TypeGraph} (σ : SafeState) (fullDrain : Bool)
    (S_old2 : ObjId → Prop) [DecidablePred S_old2] :
    liveCycCount TG (phase2bState σ fullDrain S_old2) = liveCycCount TG σ := by
  unfold liveCycCount
  have hfun : (fun o => (phase2bState σ fullDrain S_old2).isCycObj TG o) = (fun o => σ.isCycObj TG o) := by
    funext o; unfold SafeState.isCycObj; simp only [phase2bState]
    cases σ.heap o <;> rfl
  rw [hfun]; rfl

/-- **Review p. 4 External-Clock Empty-Candidate Distinguishing Trajectory
    (`ce13_2a_exogenous_empty_candidate_separation`)**:
    Mechanizes all 4 steps on `SafeState` + `WF` + `execClearSlot` + `execDropRoot` + `FullAITrace`
    with `FullAIMajorSchedule`:
    - Step 1: Rooted 2-cycle `a ↔ b` (`0 ↔ 1`) post-Major: Base `W = [0, 1]`, DFS-FVS `W = [0]`, both `WF`.
    - Step 2: Clear `b.f` (`execClearSlot` slot `0` on `1`): Base `W = [0, 1]`, DFS-FVS `W = [0]`, both `WF`.
    - Step 3: Drop `a`'s root (`execDropRoot` on `0`): `rc(a): 1 → 0`, ARC frees `a = 0` and unbuffers `0`
      from `sOld`, leaving identical live heap `liveIds = [1]` (`HeapCoreEquiv`), both `WF`, yet Base has
      `sOld = [1] ≠ []` (`W = {b} ≠ ∅`) while DFS-FVS has `sOld = [] ∧ sNew = []` (`W = ∅`)!
    - Step 4: Under the **exact same exogenous trigger** at an unblocked flushable safe point (`t = 2`),
      BOTH `FullAIMajorSchedule` traces satisfy `issue_request` and `enter_collector`, YET Base satisfies
      `nonempty_candidates`, `actual_scan`, and `isMajor 2 = true` (scanning `{b}`, `Γ = ∅`, pruning
      trivial witness `b`), whereas DFS-FVS has `¬ nonempty_candidates`, `¬ actual_scan`, and
      `isMajor 2 = false` (early return with 0 candidates)! -/
theorem ce13_2a_exogenous_empty_candidate_separation :
    let σB1 := ce13_2a_postMajorState false
    let σF1 := ce13_2a_postMajorState true
    let σB2 := execClearSlot dir4bTG σB1 1 0
    let σF2 := execClearSlot dir4bTG σF1 1 0
    let σB3 := execDropRoot dir4bTG σB2 0
    let σF3 := execDropRoot dir4bTG σF2 0
    let resB4 := collectRound dir4bTG (baseSurvivorOp dir4bTG) σB3 true (fun _ => False)
    -- Step 1–3 heap states, `WF`, `HeapCoreEquiv`, and witness separation
    WF dir4bTG σB1 ∧ WF dir4bTG σF1 ∧
    WF dir4bTG σB2 ∧ WF dir4bTG σF2 ∧
    WF dir4bTG σB3 ∧ WF dir4bTG σF3 ∧
    σB2.liveIds = [0, 1] ∧ σF2.liveIds = [0, 1] ∧
    σB2.sOld = [0, 1] ∧ σF2.sOld = [0] ∧
    σB3.liveIds = [1] ∧ σF3.liveIds = [1] ∧
    HeapCoreEquiv σB3 σF3 ∧
    σB3.sOld = [1] ∧ σB3.sNew = [] ∧
    σF3.sOld = [] ∧ σF3.sNew = [] ∧
    -- Base Step 4 collection scans `{1}`, gets `Γ = ∅`, and prunes trivial witness `1`
    resB4.2.1 = 0 ∧ resB4.1.liveIds = [1] ∧ resB4.1.sOld = [] ∧ resB4.1.sNew = [] ∧
    -- Full `FullAITrace` + `FullAIMajorSchedule` separation under identical exogenous clock
    ∃ (trB trF : FullAITrace dir4bTG),
      FullAIMajorSchedule trB ∧ FullAIMajorSchedule trF ∧
      trB.state 0 = σB1 ∧ trF.state 0 = σF1 ∧
      trB.state 1 = σB2 ∧ trF.state 1 = σF2 ∧
      trB.state 2 = σB3 ∧ trF.state 2 = σF3 ∧
      trB.state 3 = resB4.1 ∧ trF.state 3 = σF3 ∧
      (∀ t, trB.isCycAlloc t = trF.isCycAlloc t ∧
            trB.explicitGc t = trF.explicitGc t ∧
            trB.majorReq t = trF.majorReq t ∧
            trB.minorReq t = trF.minorReq t ∧
            trB.flushPoint t = trF.flushPoint t ∧
            trB.gate t = trF.gate t) ∧
      MajorIssueRequestAt trB 2 ∧ MajorIssueRequestAt trF 2 ∧
      MajorEnterCollectorAt trB 2 ∧ MajorEnterCollectorAt trF 2 ∧
      MajorNonemptyCandidatesAt trB 2 ∧ ¬ MajorNonemptyCandidatesAt trF 2 ∧
      MajorActualScanAt dir4bTG trB 2 ∧ ¬ MajorActualScanAt dir4bTG trF 2 ∧
      trB.isMajor 2 = true ∧ trF.isMajor 2 = false := by
  change
    let σB1 := ce13_2a_postMajorState false
    let σF1 := ce13_2a_postMajorState true
    let σB2 := ce13_2a_step2 false
    let σF2 := ce13_2a_step2 true
    let σB3 := ce13_2a_step3 false
    let σF3 := ce13_2a_step3 true
    let resB4 := collectRound dir4bTG (baseSurvivorOp dir4bTG) σB3 true (fun _ => False)
    WF dir4bTG σB1 ∧ WF dir4bTG σF1 ∧
    WF dir4bTG σB2 ∧ WF dir4bTG σF2 ∧
    WF dir4bTG σB3 ∧ WF dir4bTG σF3 ∧
    σB2.liveIds = [0, 1] ∧ σF2.liveIds = [0, 1] ∧
    σB2.sOld = [0, 1] ∧ σF2.sOld = [0] ∧
    σB3.liveIds = [1] ∧ σF3.liveIds = [1] ∧
    HeapCoreEquiv σB3 σF3 ∧
    σB3.sOld = [1] ∧ σB3.sNew = [] ∧
    σF3.sOld = [] ∧ σF3.sNew = [] ∧
    resB4.2.1 = 0 ∧ resB4.1.liveIds = [1] ∧ resB4.1.sOld = [] ∧ resB4.1.sNew = [] ∧
    ∃ (trB trF : FullAITrace dir4bTG),
      FullAIMajorSchedule trB ∧ FullAIMajorSchedule trF ∧
      trB.state 0 = σB1 ∧ trF.state 0 = σF1 ∧
      trB.state 1 = σB2 ∧ trF.state 1 = σF2 ∧
      trB.state 2 = σB3 ∧ trF.state 2 = σF3 ∧
      trB.state 3 = resB4.1 ∧ trF.state 3 = σF3 ∧
      (∀ t, trB.isCycAlloc t = trF.isCycAlloc t ∧
            trB.explicitGc t = trF.explicitGc t ∧
            trB.majorReq t = trF.majorReq t ∧
            trB.minorReq t = trF.minorReq t ∧
            trB.flushPoint t = trF.flushPoint t ∧
            trB.gate t = trF.gate t) ∧
      MajorIssueRequestAt trB 2 ∧ MajorIssueRequestAt trF 2 ∧
      MajorEnterCollectorAt trB 2 ∧ MajorEnterCollectorAt trF 2 ∧
      MajorNonemptyCandidatesAt trB 2 ∧ ¬ MajorNonemptyCandidatesAt trF 2 ∧
      MajorActualScanAt dir4bTG trB 2 ∧ ¬ MajorActualScanAt dir4bTG trF 2 ∧
      trB.isMajor 2 = true ∧ trF.isMajor 2 = false
  intro σB1 σF1 σB2 σF2 σB3 σF3 resB4
  have hwfB1 : WF dir4bTG σB1 := ce13_2a_postMajorState_wf false
  have hwfF1 : WF dir4bTG σF1 := ce13_2a_postMajorState_wf true
  have hwfB2 : WF dir4bTG σB2 := ce13_2a_step2_wf false
  have hwfF2 : WF dir4bTG σF2 := ce13_2a_step2_wf true
  have hwfB3 : WF dir4bTG σB3 := ce13_2a_step3_wf false
  have hwfF3 : WF dir4bTG σF3 := ce13_2a_step3_wf true
  obtain ⟨hB2_live, hF2_live, hB2_sOld, hF2_sOld, hB2_sNew, hF2_sNew, hB2_ctr, hF2_ctr,
    hB3_live, hF3_live, hB3_sOld, hB3_sNew, hF3_sOld, hF3_sNew, hB3_ctr, hF3_ctr,
    hL_B1, hL_F1, hL_B2, hL_F2, hL_B3, hL_F3,
    hrB2_0, hrB2_1, hrF2_0, hrF2_1, hrB3_1, hrF3_1⟩ := ce13_2a_concrete_facts
  have hcore3 : HeapCoreEquiv σB3 σF3 := ce13_2a_step3_core_equiv
  have hresB4_eq : resB4 = (phase2bState σB3 true (fun _ => False), 0, []) := ce13_2a_step4_base_eval
  have hσB4_eq : resB4.1 = phase2bState σB3 true (fun _ => False) := by rw [hresB4_eq]
  have hwfB4 : WF dir4bTG resB4.1 := (theorem_2_collectRound_sound (baseSurvivorOp dir4bTG) hwfB3 true (fun _ => False)).wf'
  have hB4_live : resB4.1.liveIds = [1] := by rw [hσB4_eq]; exact hB3_live
  have hB4_sOld : resB4.1.sOld = [] := by
    rw [hσB4_eq]; change σB3.liveIds.filter (fun _ => false) = []; rw [hB3_live]; rfl
  have hB4_sNew : resB4.1.sNew = [] := by rw [hσB4_eq]; rfl
  have hB4_ctr : resB4.1.allocCtr = 0 := by rw [hσB4_eq]; rfl
  have hB4_roots1 : resB4.1.roots 1 = 1 := by rw [hσB4_eq]; exact hrB3_1
  have hL_B4 : liveCycCount dir4bTG resB4.1 = 1 := by
    rw [hσB4_eq, phase2bState_liveCycCount]; exact hL_B3
  have hnoU_all : ∀ σ : SafeState,
      (∀ o ∈ σ.liveIds, σ.roots o ≥ 1) → ∀ o, ¬ SafeState.Unreachable dir4bTG σ o := by
    intro σ hrt o ⟨harc, hnotr⟩
    have hl := SafeState.isArc_mem_liveIds harc
    exact hnotr ⟨hl, o, hrt o hl, Reach.refl o⟩
  have hnoU_B1 : ∀ o, ¬ SafeState.Unreachable dir4bTG σB1 o := hnoU_all σB1 (by
    intro o ho; simp [σB1, ce13_2a_postMajorState] at ho; rcases ho with rfl | rfl <;> decide)
  have hnoU_F1 : ∀ o, ¬ SafeState.Unreachable dir4bTG σF1 o := hnoU_all σF1 (by
    intro o ho; simp [σF1, ce13_2a_postMajorState] at ho; rcases ho with rfl | rfl <;> decide)
  have hnoU_B2 : ∀ o, ¬ SafeState.Unreachable dir4bTG σB2 o := hnoU_all σB2 (by
    intro o ho; rw [hB2_live] at ho; simp at ho; rcases ho with rfl | rfl
    · rw [hrB2_0]; omega
    · rw [hrB2_1]; omega)
  have hnoU_F2 : ∀ o, ¬ SafeState.Unreachable dir4bTG σF2 o := hnoU_all σF2 (by
    intro o ho; rw [hF2_live] at ho; simp at ho; rcases ho with rfl | rfl
    · rw [hrF2_0]; omega
    · rw [hrF2_1]; omega)
  have hnoU_B3 : ∀ o, ¬ SafeState.Unreachable dir4bTG σB3 o := hnoU_all σB3 (by
    intro o ho; rw [hB3_live] at ho; simp at ho; subst ho; rw [hrB3_1]; omega)
  have hnoU_F3 : ∀ o, ¬ SafeState.Unreachable dir4bTG σF3 o := hnoU_all σF3 (by
    intro o ho; rw [hF3_live] at ho; simp at ho; subst ho; rw [hrF3_1]; omega)
  have hnoU_B4 : ∀ o, ¬ SafeState.Unreachable dir4bTG resB4.1 o := hnoU_all resB4.1 (by
    intro o ho; rw [hB4_live] at ho; simp at ho; subst ho; rw [hB4_roots1]; omega)
  let stB : Nat → SafeState := fun t => match t with
    | 0 => σB1 | 1 => σB2 | 2 => σB3 | _ => resB4.1
  let stF : Nat → SafeState := fun t => match t with
    | 0 => σF1 | 1 => σF2 | _ => σF3
  have hB_sNew_nil : ∀ t, (stB t).sNew = [] := fun t => by
    match t with | 0 => rfl | 1 => exact hB2_sNew | 2 => exact hB3_sNew | _ + 3 => exact hB4_sNew
  have hF_sNew_nil : ∀ t, (stF t).sNew = [] := fun t => by
    match t with | 0 => rfl | 1 => exact hF2_sNew | _ + 2 => exact hF3_sNew
  have hB_ctr0 : ∀ t, (stB t).allocCtr = 0 := fun t => by
    match t with | 0 => rfl | 1 => exact hB2_ctr | 2 => exact hB3_ctr | _ + 3 => exact hB4_ctr
  have hF_ctr0 : ∀ t, (stF t).allocCtr = 0 := fun t => by
    match t with | 0 => rfl | 1 => exact hF2_ctr | _ + 2 => exact hF3_ctr
  have hnoU_stB : ∀ t o, ¬ SafeState.Unreachable dir4bTG (stB t) o := fun t o => by
    match t with | 0 => exact hnoU_B1 o | 1 => exact hnoU_B2 o | 2 => exact hnoU_B3 o | _ + 3 => exact hnoU_B4 o
  have hnoU_stF : ∀ t o, ¬ SafeState.Unreachable dir4bTG (stF t) o := fun t o => by
    match t with | 0 => exact hnoU_F1 o | 1 => exact hnoU_F2 o | _ + 2 => exact hnoU_F3 o
  let trB : FullAITrace dir4bTG := {
    state := stB
    wf := fun t => by match t with | 0 => exact hwfB1 | 1 => exact hwfB2 | 2 => exact hwfB3 | _ + 3 => exact hwfB4
    isCycAlloc := fun _ => false
    isMajor := fun t => decide (t = 2)
    isMinor := fun _ => false
    majorLiveBase := fun _ => 2
    majorBackoff := fun _ => T_min
    wAllocCtr := fun _ => 0
    wLiveBase := fun _ => 0
    major_reclaims_all := fun t _ o => hnoU_stB (t + 1) o
    liveCyc_step := fun t _ => by
      match t with
      | 0 => change liveCycCount dir4bTG σB2 ≤ liveCycCount dir4bTG σB1 + 0; rw [hL_B1, hL_B2]; omega
      | 1 => change liveCycCount dir4bTG σB3 ≤ liveCycCount dir4bTG σB2 + 0; rw [hL_B2, hL_B3]; omega
      | 2 => change liveCycCount dir4bTG resB4.1 ≤ liveCycCount dir4bTG σB3 + 0; rw [hL_B3, hL_B4]; omega
      | _ + 3 => change liveCycCount dir4bTG resB4.1 ≤ liveCycCount dir4bTG resB4.1 + 0; omega
    major_epoch_step_nonempty := fun t _ _ _ => ⟨by rw [hB_ctr0, hB_ctr0]; rfl, rfl, rfl⟩
    major_trigger_AI := fun _ _ h => by cases h
    w_only_step := fun t _ _ _ hsn => absurd (hB_sNew_nil t) hsn
    w_backstop_trigger := fun _ _ _ h => by cases h
    sOld_empty_no_gc := fun t _ _ hs => by
      match t with
      | 0 => change [0, 1] = [] at hs; cases hs
      | 1 => change σB2.sOld = [] at hs; rw [hB2_sOld] at hs; cases hs
      | 2 => change σB3.sOld = [] at hs; rw [hB3_sOld] at hs; cases hs
      | _ + 3 => exact hB4_sOld
    persistent_sOld_sticky := fun t0 o hpers halways =>
      absurd (hpers t0 (Nat.le_refl _) (halways t0 (Nat.le_refl _))) (hnoU_stB t0 o)
    reentry_only_via_weakUpgrade := fun t o hU _ => absurd hU (hnoU_stB t o)
    gate := fun _ => ⟨0, 0, false, .none⟩
    explicitGc := fun t => decide (t = 2)
    flushPoint := fun _ => true
    majorReq := fun t => decide (t = 2)
    minorReq := fun _ => false
  }
  let trF : FullAITrace dir4bTG := {
    state := stF
    wf := fun t => by match t with | 0 => exact hwfF1 | 1 => exact hwfF2 | _ + 2 => exact hwfF3
    isCycAlloc := fun _ => false
    isMajor := fun _ => false
    isMinor := fun _ => false
    majorLiveBase := fun _ => 2
    majorBackoff := fun _ => T_min
    wAllocCtr := fun _ => 0
    wLiveBase := fun _ => 0
    major_reclaims_all := fun _ h => by cases h
    liveCyc_step := fun t _ => by
      match t with
      | 0 => change liveCycCount dir4bTG σF2 ≤ liveCycCount dir4bTG σF1 + 0; rw [hL_F1, hL_F2]; omega
      | 1 => change liveCycCount dir4bTG σF3 ≤ liveCycCount dir4bTG σF2 + 0; rw [hL_F2, hL_F3]; omega
      | _ + 2 => change liveCycCount dir4bTG σF3 ≤ liveCycCount dir4bTG σF3 + 0; omega
    major_epoch_step_nonempty := fun t _ _ _ => ⟨by rw [hF_ctr0, hF_ctr0]; rfl, rfl, rfl⟩
    major_trigger_AI := fun _ _ h => by cases h
    w_only_step := fun t _ _ _ hsn => absurd (hF_sNew_nil t) hsn
    w_backstop_trigger := fun _ _ _ h => by cases h
    sOld_empty_no_gc := fun t _ _ hs => by
      match t with
      | 0 => change [0] = [] at hs; cases hs
      | 1 => change σF2.sOld = [] at hs; rw [hF2_sOld] at hs; cases hs
      | _ + 2 => exact hF3_sOld
    persistent_sOld_sticky := fun t0 o hpers halways =>
      absurd (hpers t0 (Nat.le_refl _) (halways t0 (Nat.le_refl _))) (hnoU_stF t0 o)
    reentry_only_via_weakUpgrade := fun t o hU _ => absurd hU (hnoU_stF t o)
    gate := fun _ => ⟨0, 0, false, .none⟩
    explicitGc := fun t => decide (t = 2)
    flushPoint := fun _ => true
    majorReq := fun t => decide (t = 2)
    minorReq := fun _ => false
  }
  have hschedB : FullAIMajorSchedule trB := {
    allocCtr_zero_after_major := fun t _ => hB_ctr0 (t + 1)
    allocCtr_zero_when_sOld_empty := fun t _ => hB_ctr0 t
    allocCtr_step_from_empty := fun t _ _ _ => hB_ctr0 (t + 1)
    w_after_gc := fun t _ => ⟨rfl, by simp [trB, hB_sNew_nil (t + 1)]⟩
    w_zero_outside_wonly := fun _ _ => ⟨rfl, rfl⟩
    w_step_mutator_wonly := fun t _ _ _ hsn => absurd (hB_sNew_nil (t + 1)) hsn
    majorReq_succ := fun t => by simp [trB, fullAIMajorRequestPred, fullAIMajorAutoTrigger]
    pending_succ := fun _ => by simp [trB, DeferGate.canFlush]
    majorExec_eq := fun t => by
      match t with
      | 0 => simp [trB, fullAIMajorExecPred, fullAILatchedPending, DeferGate.canFlush, PendingGcKind.merge]
      | 1 => simp [trB, fullAIMajorExecPred, fullAILatchedPending, DeferGate.canFlush, PendingGcKind.merge]
      | 2 =>
        change true = fullAIMajorExecPred ⟨0, 0, false, .none⟩ true false true (!σB3.sNew.isEmpty || !σB3.sOld.isEmpty)
        rw [hB3_sOld, hB3_sNew]; rfl
      | _ + 3 => simp [trB, fullAIMajorExecPred, fullAILatchedPending, DeferGate.canFlush, PendingGcKind.merge]
  }
  have hschedF : FullAIMajorSchedule trF := {
    allocCtr_zero_after_major := fun t _ => hF_ctr0 (t + 1)
    allocCtr_zero_when_sOld_empty := fun t _ => hF_ctr0 t
    allocCtr_step_from_empty := fun t _ _ _ => hF_ctr0 (t + 1)
    w_after_gc := fun t _ => ⟨rfl, by simp [trF, hF_sNew_nil (t + 1)]⟩
    w_zero_outside_wonly := fun _ _ => ⟨rfl, rfl⟩
    w_step_mutator_wonly := fun t _ _ _ hsn => absurd (hF_sNew_nil (t + 1)) hsn
    majorReq_succ := fun t => by simp [trF, fullAIMajorRequestPred, fullAIMajorAutoTrigger]
    pending_succ := fun _ => by simp [trF, DeferGate.canFlush]
    majorExec_eq := fun t => by
      match t with
      | 0 => simp [trF, fullAIMajorExecPred, fullAILatchedPending, DeferGate.canFlush, PendingGcKind.merge]
      | 1 => simp [trF, fullAIMajorExecPred, fullAILatchedPending, DeferGate.canFlush, PendingGcKind.merge]
      | 2 =>
        change false = fullAIMajorExecPred ⟨0, 0, false, .none⟩ true false true (!σF3.sNew.isEmpty || !σF3.sOld.isEmpty)
        rw [hF3_sOld, hF3_sNew]; rfl
      | _ + 3 => simp [trF, fullAIMajorExecPred, fullAILatchedPending, DeferGate.canFlush, PendingGcKind.merge]
  }
  have hreqB2 : MajorIssueRequestAt trB 2 := rfl
  have hreqF2 : MajorIssueRequestAt trF 2 := rfl
  have henterB2 : MajorEnterCollectorAt trB 2 := ⟨rfl, rfl, rfl⟩
  have henterF2 : MajorEnterCollectorAt trF 2 := ⟨rfl, rfl, rfl⟩
  have hcandB2 : MajorNonemptyCandidatesAt trB 2 :=
    ⟨henterB2, Or.inr (by change σB3.sOld ≠ []; rw [hB3_sOld]; decide)⟩
  have hcandF2 : ¬ MajorNonemptyCandidatesAt trF 2 := by
    intro ⟨_, hw⟩
    change σF3.sNew ≠ [] ∨ σF3.sOld ≠ [] at hw
    rw [hF3_sNew, hF3_sOld] at hw
    rcases hw with h | h <;> exact h rfl
  have hscanB2 : MajorActualScanAt dir4bTG trB 2 :=
    (majorActualScan_iff_nonemptyCandidates trB 2 (trB.wf 2)).mpr hcandB2
  have hscanF2 : ¬ MajorActualScanAt dir4bTG trF 2 := fun h => hcandF2 h.1
  exact ⟨hwfB1, hwfF1, hwfB2, hwfF2, hwfB3, hwfF3,
    hB2_live, hF2_live, hB2_sOld, hF2_sOld, hB3_live, hF3_live,
    hcore3, hB3_sOld, hB3_sNew, hF3_sOld, hF3_sNew,
    by rw [hresB4_eq], hB4_live, hB4_sOld, hB4_sNew,
    ⟨trB, trF, hschedB, hschedF, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hreqB2, hreqF2, henterB2, henterF2, hcandB2, hcandF2, hscanB2, hscanF2,
      rfl, rfl⟩⟩

/-! ### 5.11.2 P0·02B — Algorithm 1 Atomic `SyncWitnessSet` & Rooted Self-Loop `Γ = ∅`
    Early-Return Regression (`(I4)` Preservation vs. Set-Only Bug) -/

/-- **Algorithm 1 Atomic `SyncWitnessSet` Preservation on `Γ = ∅`
    (`syncWitnessSet_preserves_I4_on_empty_gamma`)**:
    `phase2bState` atomically updates `sNew := []`, `sOld := S_old_2 ∩ V(σ)`, and EVERY object's
    `inWitness` header bit (`false` on evicted witnesses `W(σ) \ S_old_2`, `true` on retained
    witnesses `S_old_2 ∩ V(σ)`), preserving full `WF TG` and `(I4)` (`i4_header_bit`) on the
    `Γ = ∅` early-return branch (Algorithm 1 Lines 6–7). -/
theorem syncWitnessSet_preserves_I4_on_empty_gamma {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) (fullDrain : Bool)
    (S_old2 : ObjId → Prop) [DecidablePred S_old2]
    (hS_cyc : ∀ v, S_old2 v → σ.isCycObj TG v = true)
    (hS_dfvs : IsDFVS (σ.G_heap TG) S_old2) :
    let σ' := phase2bState σ fullDrain S_old2
    WF TG σ' ∧
    σ'.sNew = [] ∧
    (∀ o, o ∈ σ'.sOld ↔ o ∈ σ.liveIds ∧ S_old2 o) ∧
    (∀ o r', σ'.heap o = some r' → (r'.inWitness = true ↔ σ'.witnesses o)) ∧
    (∀ o r', σ'.heap o = some r' → σ.witnesses o → ¬ S_old2 o → r'.inWitness = false) ∧
    (∀ o r', σ'.heap o = some r' → S_old2 o → r'.inWitness = true) := by
  intro σ'
  have hwf' := phase2bState_wf hwf fullDrain S_old2 hS_cyc hS_dfvs
  refine ⟨hwf', rfl, ?_, hwf'.i4_header_bit, ?_, ?_⟩
  · intro o; simp [σ', phase2bState]
  · intro o r' hr' _ hnotS
    simp only [σ', phase2bState, Option.map_eq_some_iff] at hr'
    obtain ⟨r, _, rfl⟩ := hr'
    simp [hnotS]
  · intro o r' hr' hS
    simp only [σ', phase2bState, Option.map_eq_some_iff] at hr'
    obtain ⟨r, _, rfl⟩ := hr'
    simp [hS]

/-- Concrete 1-object rooted self-loop state (`0 → 0`, `roots 0 = 1`, `rc 0 = 2`, `sNew = [0]`,
    `sOld = []`, `inWitness 0 = true`) on `dir4bTG`. -/
def rootedSelfLoopState : SafeState where
  liveIds := [0]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 2, false, fun s => if s = 0 then some (Val.ptr 0) else if s = 1 then some Val.null else none, false, true⟩
    else none
  heap_dom := fun o => by by_cases h0 : o = 0 <;> simp [h0]
  roots := fun o => if o = 0 then 1 else 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := [0]
  sNew_nodup := by decide
  sOld := []
  sOld_nodup := by decide
  allocCtr := 0

private theorem rootedSelfLoopState_edges :
    (rootedSelfLoopState.G_heap dir4bTG).edges = [⟨0, 0, 0⟩] := by decide

theorem rootedSelfLoopState_wf : WF dir4bTG rootedSelfLoopState := by
  have hin0 : inDeg (rootedSelfLoopState.G_heap dir4bTG) 0 = 1 := by
    unfold inDeg; rw [rootedSelfLoopState_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; simp only [rootedSelfLoopState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp [dir4bTG]
        · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
      · simp [rootedSelfLoopState, h0] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; simp only [rootedSelfLoopState, ite_true, Option.some.injEq] at hr; subst hr
        change 2 = inDeg _ 0 + 1; omega
      · simp [rootedSelfLoopState, h0] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; simp only [rootedSelfLoopState, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · simp [rootedSelfLoopState, h0] at hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [rootedSelfLoopState, ite_true, Option.some.injEq] at hr; subst hr; dsimp; omega
      · simp [rootedSelfLoopState, h0] at hr
    i3_root_closure := fun o ho => by
      by_cases h0 : o = 0
      · subst h0; simp [rootedSelfLoopState]
      · simp [rootedSelfLoopState, h0] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; simp only [rootedSelfLoopState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; simp [rootedSelfLoopState]
        · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
      · simp [rootedSelfLoopState, h0] at hr
    i3_weak_closure := fun _ _ h => by simp [rootedSelfLoopState] at h
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [rootedSelfLoopState, ite_true, Option.some.injEq] at hr; subst hr
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · simp [rootedSelfLoopState, h0] at hr
    i4_disjoint := fun _ ⟨_, h⟩ => by cases h
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h
      · simp only [rootedSelfLoopState, List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; decide
      · cases h
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [rootedSelfLoopState, ite_true, Option.some.injEq] at hr; subst hr
        simp [SafeState.witnesses, rootedSelfLoopState]
      · simp [rootedSelfLoopState, h0] at hr
    i5_dfvs := fun v hcyc => by
      have hE : (inducedSubgraph (rootedSelfLoopState.G_heap dir4bTG)
          (fun x => ¬ rootedSelfLoopState.witnesses x)).edges = [] := by decide
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
    i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
      rw [rootedSelfLoopState_edges] at he; simp at he; subst he
      simp only [rootedSelfLoopState, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      rw [rootedSelfLoopState_edges] at he; simp at he; subst he
      simp only [rootedSelfLoopState, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
      exact ⟨by dsimp; decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }

/-- Buggy post-Line-6 state if Algorithm 1 Line 3 clears `inWitness` on `W_0` and Line 6 only
    assigns `sOld := [0], sNew := []` WITHOUT writing back `inWitness := true` on retained `W'_surv`
    before returning early on `Γ = ∅`. -/
def rootedSelfLoopSetOnlyBugState : SafeState :=
  { rootedSelfLoopState with
    heap := fun o => (rootedSelfLoopState.heap o).map (fun r => { r with inWitness := false })
    heap_dom := fun o => by
      have h := rootedSelfLoopState.heap_dom o
      cases hh : rootedSelfLoopState.heap o <;> simp [hh] at h ⊢ <;> exact h
    sNew := []
    sNew_nodup := List.nodup_nil
    sOld := [0]
    sOld_nodup := by decide }

/-- **Algorithm 1 Rooted Self-Loop `Γ = ∅` Early-Return Regression (`ce_alg1_rooted_self_loop_empty_gamma_I4`)**:
    1. On the 1-object rooted self-loop `0 → 0` (`WF`), running `collectRound` (`full = true`, `baseSurvivorOp`)
       yields `M = {0}`, `D = {0}`, `Γ = ∅` (early return at Algorithm 1 Line 7!), and atomic `phase2bState`
       (`SyncWitnessSet`) restores full `WF` and `(I4)` with `sOld' = [0], sNew' = [], inWitness' 0 = true`;
    2. In contrast, if Line 3 clears `inWitness` on `W_0` and Line 6 performs a set-only assignment
       `sOld := [0]` WITHOUT restoring `inWitness := true` on `W'_surv`, then `0 ∈ sOld` while
       `inWitness 0 = false`, directly violating `(I4)` (`¬ WF dir4bTG rootedSelfLoopSetOnlyBugState`)! -/
theorem ce_alg1_rooted_self_loop_empty_gamma_I4 :
    let σ := rootedSelfLoopState
    let Seeds := roundSeeds dir4bTG σ true (fun _ => False)
    let M := markGrayM dir4bTG σ Seeds
    letI : DecidablePred M := decPred M
    let D := rescueD dir4bTG σ M
    let res := collectRound dir4bTG (baseSurvivorOp dir4bTG) σ true (fun _ => False)
    WF dir4bTG σ ∧
    (∀ v, M v ↔ v = 0) ∧
    (∀ v, D v ↔ v = 0) ∧
    (∀ v ∈ σ.liveIds, ¬ whiteGamma dir4bTG σ M v) ∧
    res.2.1 = 0 ∧
    res.2.2 = [] ∧
    res.1 = phase2bState σ true (fun v => v = 0) ∧
    WF dir4bTG res.1 ∧
    res.1.sOld = [0] ∧ res.1.sNew = [] ∧
    (∃ r', res.1.heap 0 = some r' ∧ r'.inWitness = true) ∧
    -- Set-only Line 6 without `SyncWitnessSet` header-bit writeback violates `(I4)`!
    0 ∈ rootedSelfLoopSetOnlyBugState.sOld ∧
    (∃ r_bug, rootedSelfLoopSetOnlyBugState.heap 0 = some r_bug ∧ r_bug.inWitness = false) ∧
    ¬ WF dir4bTG rootedSelfLoopSetOnlyBugState := by
  intro σ Seeds M D res
  letI : DecidablePred M := decPred M
  letI : DecidablePred D := decPred D
  have hwf := rootedSelfLoopState_wf
  have hGcyc : (σ.G_cyc dir4bTG).edges = [⟨0, 0, 0⟩] := by decide
  have hM_iff : ∀ v, M v ↔ v = 0 := by
    intro v
    constructor
    · intro hM; have hl := markGrayM_subset_live hM; simpa [σ, rootedSelfLoopState] using hl
    · rintro rfl; exact seed_mem_markGrayM (Or.inl (Or.inl (by decide))) (by decide)
  have hD_iff : ∀ v, D v ↔ v = 0 := by
    intro v
    constructor
    · intro hD; exact (hM_iff v).mp (rescueD_subset_M hD)
    · rintro rfl
      have hM0 := (hM_iff 0).mpr rfl
      have htr : trialRc dir4bTG σ M 0 > 0 := by
        rw [lemma_2_5_trialRc_exact hwf hM0]; change 1 + _ > 0; omega
      exact rescueD0_subset_rescueD ⟨hM0, htr⟩
  have hG_emp : ∀ v ∈ σ.liveIds, ¬ whiteGamma dir4bTG σ M v := by
    intro v _ ⟨hM, hnotD⟩
    exact hnotD ((hD_iff v).mpr ((hM_iff v).mp hM))
  have hS2 : ∀ v, ((roundSOld1 σ true v ∧ ¬ D v) ∨
      (baseSurvivorOp dir4bTG).select σ (roundW0 σ true) D (roundSOld1 σ true) v) ↔ v = 0 := by
    intro v
    simp only [roundSOld1, roundW0, ite_true, false_and, false_or, baseSurvivorOp, baseSurvivorSelect]
    constructor
    · rintro ⟨_, hDv, _⟩
      exact (hD_iff v).mp hDv
    · rintro rfl
      refine ⟨Or.inl (by decide), (hD_iff 0).mpr rfl, ?_⟩
      exact ReachPlus.single ⟨⟨0, 0, 0⟩, mem_inducedSubgraph_edges.mpr
        ⟨by rw [hGcyc]; decide, (hD_iff 0).mpr rfl, (hD_iff 0).mpr rfl⟩, rfl, rfl⟩
  have hres_eq : res = (phase2bState σ true (fun v => v = 0), 0, []) :=
    collectRound_eval_zero (baseSurvivorOp dir4bTG) true (fun _ => False) (fun v => v = 0)
      ⟨0, by decide, Or.inl (Or.inl (by decide))⟩ hG_emp hS2
  have hres1_eq : res.1 = phase2bState σ true (fun v => v = 0) := by rw [hres_eq]
  have hwf' : WF dir4bTG res.1 :=
    (theorem_2_collectRound_sound (baseSurvivorOp dir4bTG) hwf true (fun _ => False)).wf'
  have hnot_wf_bug : ¬ WF dir4bTG rootedSelfLoopSetOnlyBugState := by
    intro hwf_bug
    have hi4 := hwf_bug.i4_header_bit 0
      ⟨0, 2, false, fun s => if s = 0 then some (Val.ptr 0) else if s = 1 then some Val.null else none, false, false⟩
      rfl
    have hw : rootedSelfLoopSetOnlyBugState.witnesses 0 := Or.inr (by decide)
    have htrue : false = true := hi4.mpr hw
    cases htrue
  refine ⟨hwf, hM_iff, hD_iff, hG_emp, by rw [hres_eq], by rw [hres_eq], hres1_eq, hwf',
    by rw [hres1_eq]; decide, by rw [hres1_eq]; decide,
    ⟨⟨0, 2, false, fun s => if s = 0 then some (Val.ptr 0) else if s = 1 then some Val.null else none, false, true⟩,
      by rw [hres1_eq]; rfl, rfl⟩,
    by decide,
    ⟨⟨0, 2, false, fun s => if s = 0 then some (Val.ptr 0) else if s = 1 then some Val.null else none, false, false⟩,
      rfl, rfl⟩,
    hnot_wf_bug⟩

/-! ### 5.11.3 P1·05 Theory — Theorem 12 Converse Corollary (Single-Round Minimum Seeds &
    Minimum Scan Domain) + `n`-Vertex Cycle+Self-Loops Three-Count Separation -/

/-- An unreachable source SCC `K : ObjId → Prop` of `G_heap(σ)[U(σ)]`: the `SameSCC` equivalence
    class of a source-SCC vertex `s` (`InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s`). -/
def IsUnreachSourceSCC (TG : TypeGraph) (σ : SafeState) (K : ObjId → Prop) : Prop :=
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  ∃ s, InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s ∧
    ∀ v, K v ↔ SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s v

/-- Explicit 3-clause equivalence for `IsUnreachSourceSCC`:
    (i) non-empty subset of live vertices;
    (ii) mutual-reachability equivalence class inside `G_heap[U(σ)]`;
    (iii) zero incoming edges in `G_heap[U(σ)]` from outside `K`. -/
theorem isUnreachSourceSCC_iff {TG : TypeGraph} {σ : SafeState} {K : ObjId → Prop} :
    letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
    let GU := inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)
    IsUnreachSourceSCC TG σ K ↔
      (∃ u0 ∈ σ.liveIds, K u0) ∧
      (∀ u0, K u0 → ∀ v, K v ↔
        (v ∈ σ.liveIds ∧ SafeState.Unreachable TG σ v ∧ Reach GU u0 v ∧ Reach GU v u0)) ∧
      (∀ e ∈ (σ.G_heap TG).edges, SafeState.Unreachable TG σ e.src → K e.dst → K e.src) := by
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  let GU := inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)
  constructor
  · rintro ⟨s, hs, hK⟩
    have hs_mem : s ∈ σ.liveIds ∧ SafeState.Unreachable TG σ s := mem_inducedSubgraph_verts.mp hs.1
    have hK_mem : ∀ v, K v → v ∈ σ.liveIds ∧ SafeState.Unreachable TG σ v := by
      intro v hv
      have ⟨hsv, _⟩ := (hK v).mp hv
      cases hsv with
      | refl => exact hs_mem
      | step hadj hr =>
        have hlast : ∀ a b, Reach GU a b → a ∈ GU.verts → b ∈ GU.verts := by
          intro a b h ha
          induction h with | refl => exact ha | step hd _ ih => exact ih hd.dst_mem
        exact mem_inducedSubgraph_verts.mp (hlast _ _ hr hadj.dst_mem)
    refine ⟨⟨s, hs_mem.1, (hK s).mpr ⟨Reach.refl s, Reach.refl s⟩⟩, ?_, ?_⟩
    · intro u0 hu0 v
      have ⟨hsu, hus⟩ := (hK u0).mp hu0
      constructor
      · intro hv
        have ⟨hvl, hvU⟩ := hK_mem v hv
        have ⟨hsv, hvs⟩ := (hK v).mp hv
        exact ⟨hvl, hvU, hus.trans hsv, hvs.trans hsu⟩
      · rintro ⟨_, _, huv, hvu⟩
        exact (hK v).mpr ⟨hsu.trans huv, hvu.trans hus⟩
    · intro e he hsrcU hdstK
      have ⟨_, hdstU⟩ := hK_mem e.dst hdstK
      have heGU : e ∈ GU.edges := mem_inducedSubgraph_edges.mpr ⟨he, hsrcU, hdstU⟩
      exact (hK e.src).mpr (inSourceSCC_no_external_edge hs ((hK e.dst).mp hdstK) ⟨e, heGU, rfl, rfl⟩)
  · rintro ⟨⟨u0, hu0_live, hu0K⟩, hclass, hclosed⟩
    have hu0_U : SafeState.Unreachable TG σ u0 := ((hclass u0 hu0K u0).mp hu0K).2.1
    have hback_K : ∀ x y, Reach GU x y → K y → K x := by
      intro x y hr
      induction hr with
      | refl => exact id
      | step hadj _ ih =>
        intro hyK
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        have ⟨he0, hsrcU, _⟩ := mem_inducedSubgraph_edges.mp he
        exact hsrc ▸ hclosed e he0 hsrcU (hdst ▸ ih hyK)
    have hsrc : InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) u0 := by
      refine ⟨mem_inducedSubgraph_verts.mpr ⟨hu0_live, hu0_U⟩, fun x hxu => ?_⟩
      exact ((hclass u0 hu0K x).mp (hback_K x u0 hxu hu0K)).2.2.1
    refine ⟨u0, hsrc, fun v => ?_⟩
    constructor
    · intro hv
      have ⟨_, _, huv, hvu⟩ := (hclass u0 hu0K v).mp hv
      exact ⟨huv, hvu⟩
    · rintro ⟨huv, hvu⟩
      have hv_mem : v ∈ GU.verts := by
        cases huv with
        | refl => exact hsrc.1
        | step hadj hr =>
          have hlast : ∀ a b, Reach GU a b → a ∈ GU.verts → b ∈ GU.verts := by
            intro a b h ha
            induction h with | refl => exact ha | step hd _ ih => exact ih hd.dst_mem
          exact hlast _ _ hr hadj.dst_mem
      have ⟨hvl, hvU⟩ := mem_inducedSubgraph_verts.mp hv_mem
      exact (hclass u0 hu0K v).mpr ⟨hvl, hvU, huv, hvu⟩

/-- **Structural Lemma 1 (`unreachSourceSCC_closed_all_incoming`)**:
    Every unreachable source SCC `K` of `G_heap[U(σ)]` is non-empty, has ZERO external roots, and
    has ZERO incoming edges from outside `K` in the ENTIRE heap `G_heap(σ)`! -/
theorem unreachSourceSCC_closed_all_incoming {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {K : ObjId → Prop} (hK : IsUnreachSourceSCC TG σ K) :
    (∃ u0 ∈ σ.liveIds, K u0) ∧
    (∀ v, K v → v ∈ σ.liveIds ∧ SafeState.Unreachable TG σ v ∧ σ.roots v = 0) ∧
    (∀ e ∈ (σ.G_heap TG).edges, K e.dst → K e.src) := by
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  obtain ⟨s, hs, hKeq⟩ := hK
  obtain ⟨h1, _, _, _⟩ := lemma_3_1_sourceSCC_props hwf hs
  have hsK : K s := (hKeq s).mpr ⟨Reach.refl s, Reach.refl s⟩
  have hs1 := h1 s ⟨Reach.refl s, Reach.refl s⟩
  refine ⟨⟨s, hs1.1, hsK⟩, fun v hv => ?_, fun e he hdst => ?_⟩
  · have hv1 := h1 v ((hKeq v).mp hv)
    exact ⟨hv1.1, hv1.2.1, hv1.2.2.1⟩
  · exact (hKeq e.src).mpr ((h1 e.dst ((hKeq e.dst).mp hdst)).2.2.2 e he rfl)

/-- **Structural Lemma 2 (`unreachSourceSCC_every_vertex_on_cycle_and_in_C_and_X`)**:
    For every unreachable source SCC `K` of `G_heap[U(σ)]` under `WF TG σ`:
    1. Every `v ∈ K` lies on a directed cycle wholly inside `K` (`ReachPlus (G_heap[K]) v v`);
    2. `K ⊆ V_cyc(σ)` (`∀ v, K v → σ.isCycObj TG v = true`);
    3. `K ⊆ X` (`∀ v, K v → exactSourceGamma TG σ v`);
    4. `K` is strongly connected inside `σ.G_cyc TG` (`∀ u v, K u → K v → Reach (σ.G_cyc TG) u v`). -/
theorem unreachSourceSCC_every_vertex_on_cycle_and_in_C_and_X {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {K : ObjId → Prop} [DecidablePred K] (hK : IsUnreachSourceSCC TG σ K) :
    (∀ v, K v → ReachPlus (inducedSubgraph (σ.G_heap TG) K) v v) ∧
    (∀ v, K v → σ.isCycObj TG v = true) ∧
    (∀ v, K v → exactSourceGamma TG σ v) ∧
    (∀ u v, K u → K v → Reach (σ.G_cyc TG) u v) := by
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  let GU := inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)
  obtain ⟨s, hs, hKeq⟩ := hK
  obtain ⟨h1, h2, h3_cyc, _⟩ := lemma_3_1_sourceSCC_props hwf hs
  have hK_cyc : ∀ v, K v → σ.isCycObj TG v = true := fun v hv => h3_cyc v ((hKeq v).mp hv)
  have hK_closed := (unreachSourceSCC_closed_all_incoming hwf ⟨s, hs, hKeq⟩).2.2
  have hback_K : ∀ a b, Reach (σ.G_heap TG) a b → K b → K a := by
    intro a b hr
    induction hr with
    | refl => exact id
    | step hadj _ ih =>
      intro hbK
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      exact hsrc ▸ hK_closed e he (hdst ▸ ih hbK)
  have hK_in_X : ∀ v, K v → exactSourceGamma TG σ v := by
    intro v hv
    refine ⟨hK_cyc v hv, fun ⟨a, ⟨_, hanch⟩, hreach_cyc⟩ => ?_⟩
    have hreach_heap : Reach (σ.G_heap TG) a v :=
      hreach_cyc.mono fun e he => (mem_G_cyc_edges_iff.mp he).1
    have haK : K a := hback_K a v hreach_heap hv
    have ha1 := h1 a ((hKeq a).mp haK)
    rcases hanch with hroot | ⟨e, he, hsrc_f, hdst⟩
    · have := ha1.2.2.1; omega
    · have hsrcK : K e.src := hK_closed e he (hdst ▸ haK)
      have hsrcT := hK_cyc e.src hsrcK
      rw [hsrc_f] at hsrcT; cases hsrcT
  have hK_mut_cyc : ∀ u v, K u → K v → Reach (σ.G_cyc TG) u v := by
    intro u v hu hv
    have hgu : Reach GU u v := ((hKeq u).mp hu).2.trans ((hKeq v).mp hv).1
    have hwalk : ∀ a b, Reach GU a b → K a → K b → Reach (σ.G_cyc TG) a b := by
      intro a b hr
      induction hr with
      | refl => intro _ _; exact Reach.refl _
      | @step p q w hadj hr' ih =>
        intro hKp hKw
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        have he0 := (mem_inducedSubgraph_edges.mp he).1
        have hKq : K q := (hKeq q).mpr
          ⟨((hKeq p).mp hKp).1.trans (Reach.single ⟨e, he, hsrc, hdst⟩), hr'.trans ((hKeq w).mp hKw).2⟩
        have he_cyc : e ∈ (σ.G_cyc TG).edges :=
          mem_G_cyc_edges_iff.mpr ⟨he0, hsrc ▸ hK_cyc p hKp, hdst ▸ hK_cyc q hKq⟩
        exact Reach.step ⟨e, he_cyc, hsrc, hdst⟩ (ih hKq hKw)
    exact hwalk u v hgu hu hv
  refine ⟨fun v hv => ?_, hK_cyc, hK_in_X, hK_mut_cyc⟩
  obtain ⟨C, hvC, hCK⟩ := h2 v ((hKeq v).mp hv)
  exact (C.toInduced (fun x hx => (hKeq x).mpr (hCK x hx))).all_cyclic hvC

/-- Any two unreachable source SCCs are either identical or disjoint. -/
theorem unreachSourceSCC_eq_or_disjoint {TG : TypeGraph} {σ : SafeState}
    {K₁ K₂ : ObjId → Prop}
    (h1 : IsUnreachSourceSCC TG σ K₁) (h2 : IsUnreachSourceSCC TG σ K₂) :
    (∀ v, K₁ v ↔ K₂ v) ∨ (∀ v, ¬ (K₁ v ∧ K₂ v)) := by
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  obtain ⟨s₁, _, hK1⟩ := h1
  obtain ⟨s₂, _, hK2⟩ := h2
  by_cases hover : ∃ w, K₁ w ∧ K₂ w
  · obtain ⟨w, hw1, hw2⟩ := hover
    have h1w := (hK1 w).mp hw1
    have h2w := (hK2 w).mp hw2
    have h12 : SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s₁ s₂ :=
      ⟨h1w.1.trans h2w.2, h2w.1.trans h1w.2⟩
    left; intro v
    rw [hK1 v, hK2 v]
    exact ⟨fun hv => ⟨h12.2.trans hv.1, hv.2.trans h12.1⟩,
           fun hv => ⟨h12.1.trans hv.1, hv.2.trans h12.2⟩⟩
  · right; intro v hv; exact hover ⟨v, hv⟩

/-- **Theorem 12 Necessary & Sufficient Exact White-Set Characterization
    (`theorem_12_exact_whiteGamma_iff_hits_every_sourceSCC`)** (Review p. 3):
    For ANY cycle-capable seed set `Seeds ⊆ V_cyc(σ)` under `WF TG σ`, the single-round white set
    `Γ(Seeds)` equals `X = V_cyc(σ) \ Reach_{G_cyc(σ)}(A_0)` (`exactSourceGamma TG σ`) on all live
    vertices **if and only if** `Seeds` intersects EVERY unreachable source SCC `K` of `G_heap[U(σ)]`! -/
theorem theorem_12_exact_whiteGamma_iff_hits_every_sourceSCC {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {Seeds : ObjId → Prop}
    [DecidablePred (markGrayM TG σ Seeds)]
    (hSeeds_sub : ∀ s, Seeds s → s ∈ σ.liveIds ∧ σ.isCycObj TG s = true) :
    (∀ v ∈ σ.liveIds, whiteGamma TG σ (markGrayM TG σ Seeds) v ↔ exactSourceGamma TG σ v) ↔
    (∀ K, IsUnreachSourceSCC TG σ K → ∃ s, K s ∧ Seeds s) := by
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  constructor
  · intro hexact K hK
    letI : DecidablePred K := decPred K
    have ⟨⟨u0, hu0_live, hu0K⟩, _, hclosed⟩ := unreachSourceSCC_closed_all_incoming hwf hK
    have hback_K : ∀ a b, Reach (σ.G_heap TG) a b → K b → K a := by
      intro a b hr
      induction hr with
      | refl => exact id
      | step hadj _ ih =>
        intro hbK
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        exact hsrc ▸ hclosed e he (hdst ▸ ih hbK)
    exact Classical.byContradiction fun hmiss => by
      have hnotM : ¬ markGrayM TG σ Seeds u0 := by
        rintro ⟨s, hs, _, hr_cyc⟩
        have hr_heap : Reach (σ.G_heap TG) s u0 :=
          hr_cyc.mono fun e he => (mem_G_cyc_edges_iff.mp he).1
        have hsK : K s := hback_K s u0 hr_heap hu0K
        exact hmiss ⟨s, hsK, hs⟩
      have hu0X : exactSourceGamma TG σ u0 :=
        (unreachSourceSCC_every_vertex_on_cycle_and_in_C_and_X hwf hK).2.2.1 u0 hu0K
      have hu0G : whiteGamma TG σ (markGrayM TG σ Seeds) u0 := (hexact u0 hu0_live).mpr hu0X
      exact hnotM hu0G.1
  · intro hhits v _
    have _ := hSeeds_sub
    apply theorem_5_7_exact_whiteGamma_formula hwf
    intro s hs
    let K : ObjId → Prop := fun x =>
      SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s x
    obtain ⟨u, hKu, huS⟩ := hhits K ⟨s, hs, fun _ => Iff.rfl⟩
    exact ⟨u, hKu, huS⟩

/-- **Unique Minimum Scan Domain (`minScanDomain`)** (Review p. 3):
    the forward closure in `G_cyc(σ)` of all unreachable source SCCs of `G_heap[U(σ)]`. -/
def minScanDomain (TG : TypeGraph) (σ : SafeState) (v : ObjId) : Prop :=
  ∃ K, IsUnreachSourceSCC TG σ K ∧ ∃ u, K u ∧ Reach (σ.G_cyc TG) u v

/-- Helper: duplicate-free subset length bound (`l₁.Nodup → l₁ ⊆ l₂ → l₁.length ≤ l₂.length`). -/
private theorem nodup_length_le_of_subset_local {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun hxa => hnd.1 (by rw [← hxa]; exact hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset_local hnd.2 hsub'
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := list_length_pos_of_ne_nil (by rintro rfl; cases ha)
      omega
    simp only [List.length_cons]
    omega

/-- Helper: structural deduplication of a list modulo a relation `R`. -/
private noncomputable def dedupByRelAux {α : Type} (R : α → α → Prop) : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc =>
    letI : DecidablePred (fun y => R x y) := decPred _
    if acc.any (fun y => decide (R x y)) then
      dedupByRelAux R xs acc
    else
      dedupByRelAux R xs (x :: acc)

private theorem dedupByRelAux_props {α : Type} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) (hsym : ∀ x y, R x y → R y x) :
    ∀ (xs acc : List α),
      (∀ a ∈ acc, ∀ b ∈ acc, R a b → a = b) →
      acc.Nodup →
      let out := dedupByRelAux R xs acc
      (∀ z ∈ out, z ∈ xs ∨ z ∈ acc) ∧
      (∀ x ∈ xs, ∃ r ∈ out, R x r) ∧
      (∀ a ∈ acc, a ∈ out) ∧
      out.Nodup ∧
      (∀ a ∈ out, ∀ b ∈ out, R a b → a = b) := by
  intro xs
  induction xs with
  | nil =>
    intro acc huniq hnd
    exact ⟨fun z hz => Or.inr hz, (fun _ hx => nomatch hx), fun _ ha => ha, hnd, huniq⟩
  | cons x rest ih =>
    intro acc huniq hnd
    unfold dedupByRelAux
    letI : DecidablePred (fun y => R x y) := decPred _
    split
    · next hany =>
      obtain ⟨y, hy_acc, hxy_dec⟩ := List.any_eq_true.mp hany
      have hxy : R x y := of_decide_eq_true hxy_dec
      have ⟨hsub, hcov, hacc_in, hnd_out, huniq_out⟩ := ih acc huniq hnd
      refine ⟨fun z hz => (hsub z hz).elim (fun hr => Or.inl (List.mem_cons_of_mem x hr)) Or.inr,
        fun z hz => ?_, hacc_in, hnd_out, huniq_out⟩
      cases List.mem_cons.mp hz with
      | inl hzx => subst hzx; exact ⟨y, hacc_in y hy_acc, hxy⟩
      | inr hz_rest => exact hcov z hz_rest
    · next hno =>
      have hno_rel : ∀ y ∈ acc, ¬ R x y := fun y hy hxy =>
        hno (List.any_eq_true.mpr ⟨y, hy, decide_eq_true_eq.mpr hxy⟩)
      have hx_not_acc : x ∉ acc := fun hx => hno_rel x hx (hrefl x)
      have huniq' : ∀ a ∈ x :: acc, ∀ b ∈ x :: acc, R a b → a = b := by
        intro a ha b hb hab
        cases List.mem_cons.mp ha with
        | inl hax =>
          subst hax
          cases List.mem_cons.mp hb with
          | inl hbx => exact hbx.symm
          | inr hb_acc => exact absurd hab (hno_rel b hb_acc)
        | inr ha_acc =>
          cases List.mem_cons.mp hb with
          | inl hbx => subst hbx; exact absurd (hsym _ _ hab) (hno_rel a ha_acc)
          | inr hb_acc => exact huniq a ha_acc b hb_acc hab
      have hnd' : (x :: acc).Nodup := List.nodup_cons.mpr ⟨hx_not_acc, hnd⟩
      have ⟨hsub, hcov, hacc_in, hnd_out, huniq_out⟩ := ih (x :: acc) huniq' hnd'
      refine ⟨fun z hz => ?_, fun z hz => ?_,
        fun a ha => hacc_in a (List.mem_cons_of_mem x ha), hnd_out, huniq_out⟩
      · rcases hsub z hz with hz_r | hz_xa
        · exact Or.inl (List.mem_cons_of_mem x hz_r)
        · cases List.mem_cons.mp hz_xa with
          | inl hzx => exact Or.inl (hzx ▸ List.mem_cons_self ..)
          | inr hz_acc => exact Or.inr hz_acc
      · cases List.mem_cons.mp hz with
        | inl hzx => exact ⟨z, hacc_in z (hzx ▸ List.mem_cons_self ..), hrefl z⟩
        | inr hz_rest => exact hcov z hz_rest

/-- Helper: if `Seeds` hits every predicate in a finite list `Ks` of pairwise-disjoint predicates
    inside `V`, then `cardIn V Seeds ≥ Ks.length`. -/
private theorem cardIn_ge_of_pairwise_disjoint_hits {α : Type} {V : List α} :
    ∀ (Ks : List (α → Prop)) (Seeds : α → Prop) [DecidablePred Seeds],
      Ks.Pairwise (fun K₁ K₂ => ∀ x ∈ V, ¬ (K₁ x ∧ K₂ x)) →
      (∀ K ∈ Ks, ∃ s ∈ V, K s ∧ Seeds s) →
      cardIn V Seeds ≥ Ks.length := by
  intro Ks
  induction Ks with
  | nil => intro _ _ _ _; exact Nat.zero_le _
  | cons K rest ih =>
    intro Seeds _ hpw hhits
    rw [List.pairwise_cons] at hpw
    letI : DecidablePred K := decPred K
    letI : DecidablePred (fun x => ¬ K x ∧ Seeds x) := decPred _
    letI : DecidablePred (fun x => K x ∧ Seeds x) := decPred _
    have hrest_hits : ∀ K' ∈ rest, ∃ s ∈ V, K' s ∧ (¬ K s ∧ Seeds s) := by
      intro K' hK'
      obtain ⟨s, hsV, hsK', hsS⟩ := hhits K' (List.mem_cons_of_mem K hK')
      exact ⟨s, hsV, hsK', ⟨fun hsK => hpw.1 K' hK' s hsV ⟨hsK, hsK'⟩, hsS⟩⟩
    have hrest_ge : cardIn V (fun x => ¬ K x ∧ Seeds x) ≥ rest.length :=
      ih (fun x => ¬ K x ∧ Seeds x) hpw.2 hrest_hits
    have hK_ge : cardIn V (fun x => K x ∧ Seeds x) ≥ 1 :=
      cardIn_pos_iff.mpr (hhits K (List.mem_cons_self ..))
    have hsplit : cardIn V Seeds =
        cardIn V (fun x => K x ∧ Seeds x) + cardIn V (fun x => ¬ K x ∧ Seeds x) := by
      have h1 : cardIn V Seeds = cardIn V (fun x => (K x ∧ Seeds x) ∨ (¬ K x ∧ Seeds x)) :=
        cardIn_congr fun x _ => by by_cases h : K x <;> simp [h]
      rw [h1]
      exact cardIn_union_disjoint fun _ _ ⟨h1, h2⟩ => h2.1 h1.1
    simp only [List.length_cons]
    omega

/-- Canonical finite list of distinct unreachable source-SCC representatives of `G_heap(σ)[U(σ)]`. -/
noncomputable def unreachSourceSCCReps (TG : TypeGraph) (σ : SafeState) : List ObjId :=
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  letI : DecidablePred (InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ)) := decPred _
  let GU := inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)
  dedupByRelAux (SameSCC GU)
    (σ.liveIds.filter (fun s => decide (InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s))) []

/-- **Theorem 12 Converse Corollary — Single-Round Minimum Seed Count & Unique Minimum Scan Domain
    (`theorem_12_min_seed_count_and_min_scan_domain`)** (Review p. 3):
    Under `WF TG σ`, let `m := (unreachSourceSCCReps TG σ).length` be the exact number of distinct
    unreachable source SCCs of `G_heap[U(σ)]`. Then:
    1. **Lower bound on EVERY exact seed set `Seeds ⊆ V_cyc(σ)`**:
       - `∀ v, minScanDomain TG σ v → markGrayM TG σ Seeds v` (every exact scan visits all of `minScanDomain`);
       - `cardIn σ.liveIds Seeds ≥ m` (at least one seed per distinct unreachable source SCC);
       - For ANY finite list `Ks` of pairwise-disjoint `IsUnreachSourceSCC TG σ` classes,
         `(σ.liveIds.filter (fun s => decide (Seeds s))).length ≥ Ks.length`.
    2. **Exact tightness achieved by `Seeds_opt := (· ∈ unreachSourceSCCReps TG σ)`**:
       - `Seeds_opt ⊆ V_cyc(σ)` and `cardIn σ.liveIds Seeds_opt = m`;
       - `∀ v ∈ σ.liveIds, whiteGamma TG σ (markGrayM TG σ Seeds_opt) v ↔ exactSourceGamma TG σ v`;
       - `∀ v, markGrayM TG σ Seeds_opt v ↔ minScanDomain TG σ v` (exact minimum scan domain!). -/
theorem theorem_12_min_seed_count_and_min_scan_domain {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) :
    let reps := unreachSourceSCCReps TG σ
    let Seeds_opt : ObjId → Prop := fun v => v ∈ reps
    letI : DecidablePred Seeds_opt := decPred Seeds_opt
    letI : DecidablePred (markGrayM TG σ Seeds_opt) := decPred _
    -- (1) Lower bounds on ANY exact `Seeds ⊆ V_cyc(σ)`
    (∀ (Seeds : ObjId → Prop) [DecidablePred Seeds] [DecidablePred (markGrayM TG σ Seeds)],
      (∀ s, Seeds s → s ∈ σ.liveIds ∧ σ.isCycObj TG s = true) →
      (∀ v ∈ σ.liveIds, whiteGamma TG σ (markGrayM TG σ Seeds) v ↔ exactSourceGamma TG σ v) →
      (∀ v, minScanDomain TG σ v → markGrayM TG σ Seeds v) ∧
      cardIn σ.liveIds Seeds ≥ reps.length ∧
      (∀ (Ks : List (ObjId → Prop)),
        (∀ K ∈ Ks, IsUnreachSourceSCC TG σ K) →
        Ks.Pairwise (fun K₁ K₂ => ∀ x, ¬ (K₁ x ∧ K₂ x)) →
        (σ.liveIds.filter (fun s => decide (Seeds s))).length ≥ Ks.length)) ∧
    -- (2) Exact achievability by `Seeds_opt` (one representative per distinct unreachable source SCC)
    (∀ s, Seeds_opt s → s ∈ σ.liveIds ∧ σ.isCycObj TG s = true) ∧
    cardIn σ.liveIds Seeds_opt = reps.length ∧
    (∀ v ∈ σ.liveIds, whiteGamma TG σ (markGrayM TG σ Seeds_opt) v ↔ exactSourceGamma TG σ v) ∧
    (∀ v, markGrayM TG σ Seeds_opt v ↔ minScanDomain TG σ v) := by
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  letI : DecidablePred (InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ)) := decPred _
  let GU := inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)
  let srcList := σ.liveIds.filter (fun s => decide (InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) s))
  let reps := unreachSourceSCCReps TG σ
  let Seeds_opt : ObjId → Prop := fun v => v ∈ reps
  letI : DecidablePred Seeds_opt := decPred Seeds_opt
  letI : DecidablePred (markGrayM TG σ Seeds_opt) := decPred _
  have hdedup := dedupByRelAux_props (R := SameSCC GU)
    (fun x => ⟨Reach.refl x, Reach.refl x⟩)
    (fun _ _ h => ⟨h.2, h.1⟩)
    srcList [] (fun _ h => by cases h) List.nodup_nil
  obtain ⟨hreps_sub, hreps_cov, _, hreps_nd, hreps_uniq⟩ := hdedup
  have hreps_info : ∀ r ∈ reps, r ∈ σ.liveIds ∧ InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) r ∧
      σ.isCycObj TG r = true := by
    intro r hr
    have hmem : r ∈ srcList := (hreps_sub r hr).elim id (fun h => by cases h)
    have ⟨hlive, hsrc_dec⟩ := List.mem_filter.mp hmem
    have hsrc : InSourceSCC (σ.G_heap TG) (SafeState.Unreachable TG σ) r := of_decide_eq_true hsrc_dec
    have hcyc := (lemma_3_1_sourceSCC_props hwf hsrc).2.2.1 r ⟨Reach.refl r, Reach.refl r⟩
    exact ⟨hlive, hsrc, hcyc⟩
  -- Build the list of `reps.length` pairwise-disjoint `IsUnreachSourceSCC` classes
  let repClasses : List (ObjId → Prop) := reps.map (fun r => fun x => SameSCC GU r x)
  have hrepClasses_src : ∀ K ∈ repClasses, IsUnreachSourceSCC TG σ K := by
    intro K hK
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hK
    exact ⟨r, (hreps_info r hr).2.1, fun _ => Iff.rfl⟩
  have hrepClasses_pw : repClasses.Pairwise (fun K₁ K₂ => ∀ x, ¬ (K₁ x ∧ K₂ x)) := by
    have hpw_reps : reps.Pairwise (fun r₁ r₂ => r₁ ≠ r₂) := hreps_nd
    rw [List.pairwise_map]
    refine hpw_reps.imp_of_mem fun {r₁ r₂} hr₁ hr₂ hne x ⟨h1, h2⟩ => ?_
    have hsame : SameSCC GU r₁ r₂ := ⟨h1.1.trans h2.2, h2.1.trans h1.2⟩
    exact hne (hreps_uniq r₁ hr₁ r₂ hr₂ hsame)
  -- Lower bounds on any exact `Seeds ⊆ V_cyc(σ)`
  have hlower :
      ∀ (Seeds : ObjId → Prop) [DecidablePred Seeds] [DecidablePred (markGrayM TG σ Seeds)],
        (∀ s, Seeds s → s ∈ σ.liveIds ∧ σ.isCycObj TG s = true) →
        (∀ v ∈ σ.liveIds, whiteGamma TG σ (markGrayM TG σ Seeds) v ↔ exactSourceGamma TG σ v) →
        (∀ v, minScanDomain TG σ v → markGrayM TG σ Seeds v) ∧
        cardIn σ.liveIds Seeds ≥ reps.length ∧
        (∀ (Ks : List (ObjId → Prop)),
          (∀ K ∈ Ks, IsUnreachSourceSCC TG σ K) →
          Ks.Pairwise (fun K₁ K₂ => ∀ x, ¬ (K₁ x ∧ K₂ x)) →
          (σ.liveIds.filter (fun s => decide (Seeds s))).length ≥ Ks.length) := by
    intro Seeds _ _ hSub hexact
    have hhits := (theorem_12_exact_whiteGamma_iff_hits_every_sourceSCC hwf hSub).mp hexact
    have hscan_lb : ∀ v, minScanDomain TG σ v → markGrayM TG σ Seeds v := by
      rintro v ⟨K, hK, u, huK, huv⟩
      letI : DecidablePred K := decPred K
      obtain ⟨s, hsK, hsS⟩ := hhits K hK
      have ⟨_, hK_cyc, _, hK_mut⟩ := unreachSourceSCC_every_vertex_on_cycle_and_in_C_and_X hwf hK
      exact ⟨s, hsS, hK_cyc s hsK, (hK_mut s u hsK huK).trans huv⟩
    have hks_lb : ∀ (Ks : List (ObjId → Prop)),
        (∀ K ∈ Ks, IsUnreachSourceSCC TG σ K) →
        Ks.Pairwise (fun K₁ K₂ => ∀ x, ¬ (K₁ x ∧ K₂ x)) →
        (σ.liveIds.filter (fun s => decide (Seeds s))).length ≥ Ks.length := by
      intro Ks hKs_src hKs_pw
      apply cardIn_ge_of_pairwise_disjoint_hits Ks Seeds
        (hKs_pw.imp fun h x _ => h x)
      intro K hK
      obtain ⟨s, hsK, hsS⟩ := hhits K (hKs_src K hK)
      exact ⟨s, (hSub s hsS).1, hsK, hsS⟩
    have hm_lb : cardIn σ.liveIds Seeds ≥ reps.length := by
      have h := hks_lb repClasses hrepClasses_src hrepClasses_pw
      simpa [repClasses, cardIn] using h
    exact ⟨hscan_lb, hm_lb, hks_lb⟩
  -- Achievability by `Seeds_opt`
  have hopt_sub : ∀ s, Seeds_opt s → s ∈ σ.liveIds ∧ σ.isCycObj TG s = true :=
    fun s hs => ⟨(hreps_info s hs).1, (hreps_info s hs).2.2⟩
  have hopt_card : cardIn σ.liveIds Seeds_opt = reps.length := by
    have hle1 : reps.length ≤ (σ.liveIds.filter (fun v => decide (Seeds_opt v))).length :=
      nodup_length_le_of_subset_local hreps_nd fun r hr =>
        List.mem_filter.mpr ⟨(hreps_info r hr).1, decide_eq_true_eq.mpr hr⟩
    have hle2 : (σ.liveIds.filter (fun v => decide (Seeds_opt v))).length ≤ reps.length :=
      nodup_length_le_of_subset_local (list_nodup_filter σ.liveIds_nodup _) fun v hv =>
        of_decide_eq_true (List.mem_filter.mp hv).2
    unfold cardIn; omega
  have hopt_hits : ∀ K, IsUnreachSourceSCC TG σ K → ∃ s, K s ∧ Seeds_opt s := by
    rintro K ⟨s, hs, hKeq⟩
    have hs_mem : s ∈ srcList :=
      List.mem_filter.mpr ⟨(mem_inducedSubgraph_verts.mp hs.1).1, decide_eq_true_eq.mpr hs⟩
    obtain ⟨r, hr, hsr⟩ := hreps_cov s hs_mem
    exact ⟨r, (hKeq r).mpr hsr, hr⟩
  have hopt_exact : ∀ v ∈ σ.liveIds,
      whiteGamma TG σ (markGrayM TG σ Seeds_opt) v ↔ exactSourceGamma TG σ v :=
    (theorem_12_exact_whiteGamma_iff_hits_every_sourceSCC hwf hopt_sub).mpr hopt_hits
  have hopt_scan : ∀ v, markGrayM TG σ Seeds_opt v ↔ minScanDomain TG σ v := by
    intro v
    constructor
    · rintro ⟨r, hr, _, hrv⟩
      let K : ObjId → Prop := fun x => SameSCC GU r x
      exact ⟨K, ⟨r, (hreps_info r hr).2.1, fun _ => Iff.rfl⟩, r, ⟨Reach.refl r, Reach.refl r⟩, hrv⟩
    · exact (hlower Seeds_opt hopt_sub hopt_exact).1 v
  exact ⟨hlower, hopt_sub, hopt_card, hopt_exact, hopt_scan⟩

/-! ### 5.11.4 `n`-Vertex Cycle + All Self-Loops Three-Count Separation (`n ≥ 1` & `n = 3`) -/

/-- `n`-vertex unreachable cycle `0 → 1 → … → n-1 → 0` (`slot 0`) with a self-loop `i → i`
    (`slot 1`) on every vertex `i < n`, on `dir4bTG` (`roots = 0`, `rc = 2`, `sOld = List.range n`). -/
def nCycleSelfLoopState (n : Nat) (_hn : n ≥ 1) : SafeState where
  liveIds := List.range n
  liveIds_nodup := List.nodup_range
  heap := fun o =>
    if o < n then
      some ⟨0, 2, false,
        fun s => if s = 0 then some (Val.ptr ((o + 1) % n))
                 else if s = 1 then some (Val.ptr o)
                 else none,
        false, true⟩
    else none
  heap_dom := fun o => by
    by_cases h : o < n <;> simp [h, List.mem_range]
  roots := fun _ => 0
  weakIds := []
  weakIds_nodup := List.nodup_nil
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := []
  sNew_nodup := List.nodup_nil
  sOld := List.range n
  sOld_nodup := List.nodup_range
  allocCtr := 0

private theorem nCycleSelfLoopState_objStrongEdges (n : Nat) (hn : n ≥ 1) (u : ObjId) (hu : u < n) :
    SafeState.objStrongEdges dir4bTG (nCycleSelfLoopState n hn) u =
      [⟨u, 0, (u + 1) % n⟩, ⟨u, 1, u⟩] := by
  have hmod : (u + 1) % n < n := Nat.mod_lt _ (by omega)
  simp [SafeState.objStrongEdges, nCycleSelfLoopState, dir4bTG, hu, hmod, List.mem_range]

private theorem nCycleSelfLoopState_mem_edges_iff (n : Nat) (hn : n ≥ 1) (e : Edge ObjId SlotId) :
    e ∈ ((nCycleSelfLoopState n hn).G_heap dir4bTG).edges ↔
      e.src < n ∧ ((e.slot = 0 ∧ e.dst = (e.src + 1) % n) ∨ (e.slot = 1 ∧ e.dst = e.src)) := by
  change e ∈ SafeState.heapEdges dir4bTG (nCycleSelfLoopState n hn) ↔ _
  rw [SafeState.mem_heapEdges_iff]
  constructor
  · rintro ⟨r, hr, hslot, hval, _⟩
    by_cases hlt : e.src < n
    · simp only [nCycleSelfLoopState, hlt, ite_true, Option.some.injEq] at hr
      subst hr
      have hslot' : e.slot = 0 ∨ e.slot = 1 := by simpa [dir4bTG] using hslot
      rcases hslot' with hs0 | hs1
      · simp only [hs0, ite_true, Option.some.injEq, Val.ptr.injEq] at hval
        exact ⟨hlt, Or.inl ⟨hs0, hval.symm⟩⟩
      · simp only [hs1, show (1 : SlotId) ≠ 0 by decide, ite_false, ite_true,
          Option.some.injEq, Val.ptr.injEq] at hval
        exact ⟨hlt, Or.inr ⟨hs1, hval.symm⟩⟩
    · simp [nCycleSelfLoopState, hlt] at hr
  · rintro ⟨hlt, ⟨hs0, hdst⟩ | ⟨hs1, hdst⟩⟩
    · have hmod : (e.src + 1) % n < n := Nat.mod_lt _ (by omega)
      refine ⟨⟨0, 2, false, fun s => if s = 0 then some (Val.ptr ((e.src + 1) % n))
          else if s = 1 then some (Val.ptr e.src) else none, false, true⟩,
        by simp [nCycleSelfLoopState, hlt], by dsimp; rw [hs0]; decide, by simp [hs0, hdst],
        by simp [nCycleSelfLoopState, List.mem_range, hdst, hmod]⟩
    · refine ⟨⟨0, 2, false, fun s => if s = 0 then some (Val.ptr ((e.src + 1) % n))
          else if s = 1 then some (Val.ptr e.src) else none, false, true⟩,
        by simp [nCycleSelfLoopState, hlt], by dsimp; rw [hs1]; decide, by simp [hs1, hdst],
        by simp [nCycleSelfLoopState, List.mem_range, hdst, hlt]⟩

private theorem nCycleSelfLoopState_inDeg (n : Nat) (hn : n ≥ 1) (o : Nat) (ho : o < n) :
    inDeg ((nCycleSelfLoopState n hn).G_heap dir4bTG) o = 2 := by
  have hflat : ∀ (L : List Nat), (∀ u ∈ L, u < n) →
      ((L.flatMap (SafeState.objStrongEdges dir4bTG (nCycleSelfLoopState n hn))).filter
        (fun e => decide (e.dst = o))).length =
      (L.filter (fun u => decide ((u + 1) % n = o))).length +
      (L.filter (fun u => decide (u = o))).length := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons u rest ih =>
      intro hlt
      have hu : u < n := hlt u (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, x < n := fun x hx => hlt x (List.mem_cons_of_mem u hx)
      rw [List.flatMap_cons, nCycleSelfLoopState_objStrongEdges n hn u hu, List.filter_append,
        List.length_append, ih hrest]
      simp only [List.filter_cons, List.filter_nil]
      cases h1 : decide ((u + 1) % n = o) <;> cases h2 : decide (u = o) <;> simp <;> omega
  unfold inDeg
  change (((List.range n).flatMap (SafeState.objStrongEdges dir4bTG (nCycleSelfLoopState n hn))).filter
    (fun e => decide (e.dst = o))).length = 2
  rw [hflat (List.range n) (fun u hu => List.mem_range.mp hu)]
  let pred : Nat := if o = 0 then n - 1 else o - 1
  have hpred_lt : pred < n := by
    dsimp only [pred]; by_cases ho0 : o = 0 <;> simp [ho0] <;> omega
  have h1 : ((List.range n).filter (fun u => decide ((u + 1) % n = o))).length = 1 := by
    have hcongr : cardIn (List.range n) (fun u => (u + 1) % n = o) =
        cardIn (List.range n) (fun u => u = pred) := by
      apply cardIn_congr
      intro u hu
      have hult : u < n := List.mem_range.mp hu
      dsimp only [pred]
      by_cases ho0 : o = 0
      · subst ho0; simp only [ite_true]
        constructor
        · intro hmod
          by_cases hu1 : u + 1 < n
          · rw [Nat.mod_eq_of_lt hu1] at hmod; omega
          · omega
        · intro hueq; subst hueq
          rw [show n - 1 + 1 = n by omega, Nat.mod_self]
      · simp only [ho0, ite_false]
        constructor
        · intro hmod
          by_cases hu1 : u + 1 < n
          · rw [Nat.mod_eq_of_lt hu1] at hmod; omega
          · have hun : u + 1 = n := by omega
            rw [hun, Nat.mod_self] at hmod; exact absurd hmod.symm ho0
        · intro hueq; subst hueq
          have ho_sub : o - 1 + 1 = o := by omega
          rw [ho_sub, Nat.mod_eq_of_lt ho]
    change cardIn (List.range n) (fun u => (u + 1) % n = o) = 1
    rw [hcongr]
    exact cardIn_singleton List.nodup_range (List.mem_range.mpr hpred_lt)
  have h2 : ((List.range n).filter (fun u => decide (u = o))).length = 1 :=
    cardIn_singleton List.nodup_range (List.mem_range.mpr ho)
  omega

theorem nCycleSelfLoopState_wf (n : Nat) (hn : n ≥ 1) : WF dir4bTG (nCycleSelfLoopState n hn) := by
  exact {
    slots_dom := fun o r hr s => by
      by_cases ho : o < n
      · simp only [nCycleSelfLoopState, ho, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp [dir4bTG]
        · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
      · simp [nCycleSelfLoopState, ho] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases ho : o < n
      · simp only [nCycleSelfLoopState, ho, ite_true, Option.some.injEq] at hr; subst hr
        change 2 = inDeg ((nCycleSelfLoopState n hn).G_heap dir4bTG) o + 0
        rw [nCycleSelfLoopState_inDeg n hn o ho]
      · simp [nCycleSelfLoopState, ho] at hr
    i1_immortal := fun o r hr himm => by
      by_cases ho : o < n
      · simp only [nCycleSelfLoopState, ho, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · simp [nCycleSelfLoopState, ho] at hr
    i2_live_pos := fun o r hr => by
      by_cases ho : o < n
      · simp only [nCycleSelfLoopState, ho, ite_true, Option.some.injEq] at hr; subst hr; dsimp; omega
      · simp [nCycleSelfLoopState, ho] at hr
    i3_root_closure := fun _ h => by simp [nCycleSelfLoopState] at h
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases ho : o < n
      · simp only [nCycleSelfLoopState, ho, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval
          have hmod : (o + 1) % n < n := Nat.mod_lt _ (by omega)
          simp [nCycleSelfLoopState, List.mem_range, hmod]
        · by_cases hs1 : s = 1
          · subst hs1; simp only [show (1 : SlotId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq, Val.ptr.injEq] at hval
            subst hval; simp [nCycleSelfLoopState, List.mem_range, ho]
          · simp [hs0, hs1] at hval
      · simp [nCycleSelfLoopState, ho] at hr
    i3_weak_closure := fun _ _ h => by simp [nCycleSelfLoopState] at h
    i3_weak_unique := fun o r hr => by
      by_cases ho : o < n
      · simp only [nCycleSelfLoopState, ho, ite_true, Option.some.injEq] at hr; subst hr
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · simp [nCycleSelfLoopState, ho] at hr
    i4_disjoint := fun _ ⟨h, _⟩ => by cases h
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h
      · cases h
      · have ho : o < n := List.mem_range.mp h
        simp [SafeState.isCycObj, nCycleSelfLoopState, ho]; decide
    i4_header_bit := fun o r hr => by
      by_cases ho : o < n
      · simp only [nCycleSelfLoopState, ho, ite_true, Option.some.injEq] at hr; subst hr
        simp [SafeState.witnesses, nCycleSelfLoopState, List.mem_range, ho]
      · simp [nCycleSelfLoopState, ho] at hr
    i5_dfvs := fun v hcyc => by
      have hno : ∀ e ∈ (inducedSubgraph ((nCycleSelfLoopState n hn).G_heap dir4bTG)
          (fun x => ¬ (nCycleSelfLoopState n hn).witnesses x)).edges, False := by
        intro e he
        have ⟨he0, hns, _⟩ := mem_inducedSubgraph_edges.mp he
        have hlt := ((nCycleSelfLoopState_mem_edges_iff n hn e).mp he0).1
        exact hns (Or.inr (List.mem_range.mpr hlt))
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; exact hno e he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; exact hno e he
    i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
      have hlt := ((nCycleSelfLoopState_mem_edges_iff n hn e).mp he).1
      simp only [nCycleSelfLoopState, hlt, ite_true, Option.some.injEq] at hru; subst hru
      simp [dir4bTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      have hlt := ((nCycleSelfLoopState_mem_edges_iff n hn e).mp he).1
      have hdst_lt : e.dst < n := List.mem_range.mp ((nCycleSelfLoopState n hn).G_heap dir4bTG |>.edges_valid e he).2
      simp only [nCycleSelfLoopState, hlt, hdst_lt, ite_true, Option.some.injEq] at hru hrv
      subst hru; subst hrv
      exact ⟨by dsimp; decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }

/-- **Theorem 12 `n`-Vertex Cycle + All Self-Loops Three-Count Separation
    (`theorem_12_nCycleWithSelfLoops_three_counts`)** (Review p. 3, P1·05):
    For EVERY `n ≥ 1`, on `σ := nCycleSelfLoopState n hn`:
    1. `WF dir4bTG σ`;
    2. **Persistent DFVS lower bound `= n`**: every `W : List ObjId` satisfying
       `IsDFVS (σ.G_heap dir4bTG) (· ∈ W)` must contain EVERY `i < n` (so `W.Nodup → W.length ≥ n`,
       tightly achieved by `List.range n` of size `n`);
    3. **Single-round minimum seed count `= 1`**: singleton seed `Seeds := (· = 0)` (`cardIn = 1`)
       lies in `V_cyc(σ)` and achieves `∀ v ∈ σ.liveIds, whiteGamma ... v ↔ exactSourceGamma ... v`
       (reclaiming all `n` vertices in 1 round!), while `∅` fails (`1` is exact minimum);
    4. **Single-round minimum scan domain `= n`**: `∀ v, minScanDomain dir4bTG σ v ↔ v < n`, so
       `cardIn σ.liveIds (minScanDomain dir4bTG σ) = n`! -/
theorem theorem_12_nCycleWithSelfLoops_three_counts (n : Nat) (hn : n ≥ 1) :
    let σ := nCycleSelfLoopState n hn
    letI : DecidablePred (markGrayM dir4bTG σ (fun x => x = 0)) := decPred _
    letI : DecidablePred (markGrayM dir4bTG σ (fun _ => False)) := decPred _
    letI : DecidablePred (minScanDomain dir4bTG σ) := decPred _
    WF dir4bTG σ ∧
    -- (1) Persistent DFVS lower bound = `n` (tightly achieved by `List.range n`)
    (∀ W : List ObjId, IsDFVS (σ.G_heap dir4bTG) (fun x => x ∈ W) →
      (∀ i < n, i ∈ W) ∧ (W.Nodup → W.length ≥ n)) ∧
    (IsDFVS (σ.G_heap dir4bTG) (fun x => x ∈ List.range n) ∧ (List.range n).length = n) ∧
    -- (2) Single-round minimum seed count = `1` (singleton `{0}` achieves exact `Γ = X = [0..n-1]`, `∅` fails)
    (cardIn σ.liveIds (fun x => x = 0) = 1) ∧
    (∀ v ∈ σ.liveIds, whiteGamma dir4bTG σ (markGrayM dir4bTG σ (fun x => x = 0)) v ↔ exactSourceGamma dir4bTG σ v) ∧
    (∀ v, exactSourceGamma dir4bTG σ v ↔ v < n) ∧
    (¬ ∀ v ∈ σ.liveIds, whiteGamma dir4bTG σ (markGrayM dir4bTG σ (fun _ => False)) v ↔ exactSourceGamma dir4bTG σ v) ∧
    -- (3) Single-round minimum scan domain = `n`
    (∀ v, minScanDomain dir4bTG σ v ↔ v < n) ∧
    cardIn σ.liveIds (minScanDomain dir4bTG σ) = n := by
  intro σ
  letI : DecidablePred (markGrayM dir4bTG σ (fun x => x = 0)) := decPred _
  letI : DecidablePred (markGrayM dir4bTG σ (fun _ => False)) := decPred _
  letI : DecidablePred (minScanDomain dir4bTG σ) := decPred _
  have hn0 : (0 : Nat) < n := by omega
  have hwf := nCycleSelfLoopState_wf n hn
  letI : DecidablePred (SafeState.Unreachable dir4bTG σ) := decPred _
  let GU := inducedSubgraph (σ.G_heap dir4bTG) (SafeState.Unreachable dir4bTG σ)
  have hcyc_iff : ∀ v, σ.isCycObj dir4bTG v = true ↔ v < n := by
    intro v
    by_cases hv : v < n
    · simp [SafeState.isCycObj, σ, nCycleSelfLoopState, hv]; decide
    · simp [SafeState.isCycObj, σ, nCycleSelfLoopState, hv]
  have hU_iff : ∀ v, SafeState.Unreachable dir4bTG σ v ↔ v < n := by
    intro v
    constructor
    · intro hU
      have hl := SafeState.isArc_mem_liveIds hU.1
      exact List.mem_range.mp hl
    · intro hv
      refine ⟨hwf.isCycObj_isArc ((hcyc_iff v).mpr hv), fun ⟨_, r0, hr0, _⟩ => ?_⟩
      simp [SafeState.rootSupp, σ, nCycleSelfLoopState] at hr0
  -- Forward steps along the `n`-cycle in `GU` and in `σ.G_cyc dir4bTG`
  have hstep_GU : ∀ i < n, Adj GU i ((i + 1) % n) := fun i hi =>
    ⟨⟨i, 0, (i + 1) % n⟩,
      mem_inducedSubgraph_edges.mpr
        ⟨(nCycleSelfLoopState_mem_edges_iff n hn _).mpr ⟨hi, Or.inl ⟨rfl, rfl⟩⟩,
         (hU_iff i).mpr hi, (hU_iff _).mpr (Nat.mod_lt _ (by omega))⟩,
      rfl, rfl⟩
  have hreach_GU_steps : ∀ k i, i < n → Reach GU i ((i + k) % n) := by
    intro k
    induction k with
    | zero => intro i hi; simp [Nat.mod_eq_of_lt hi]; exact Reach.refl i
    | succ k ih =>
      intro i hi
      have h1 := ih i hi
      have hmod : (i + k) % n < n := Nat.mod_lt _ (by omega)
      have h2 := hstep_GU ((i + k) % n) hmod
      have heq : ((i + k) % n + 1) % n = (i + (k + 1)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + k + 1 = i + (k + 1) by omega]
      rw [heq] at h2
      exact h1.trans (Reach.single h2)
  have hsame_all : ∀ i < n, SameSCC GU 0 i := by
    intro i hi
    have h0i : Reach GU 0 i := by
      have h := hreach_GU_steps i 0 (by omega)
      simpa [Nat.mod_eq_of_lt hi] using h
    have hi0 : Reach GU i 0 := by
      have h := hreach_GU_steps (n - i) i hi
      have heq : (i + (n - i)) % n = 0 := by rw [show i + (n - i) = n by omega, Nat.mod_self]
      simpa [heq] using h
    exact ⟨h0i, hi0⟩
  have hsrc0 : InSourceSCC (σ.G_heap dir4bTG) (SafeState.Unreachable dir4bTG σ) 0 := by
    refine ⟨mem_inducedSubgraph_verts.mpr ⟨List.mem_range.mpr hn0, (hU_iff 0).mpr hn0⟩,
      fun x hx0 => ?_⟩
    cases hx0 with
    | refl => exact Reach.refl 0
    | step hadj _ =>
      have hxlt : x < n := (hU_iff x).mp (mem_inducedSubgraph_verts.mp hadj.src_mem).2
      exact (hsame_all x hxlt).1
  have hall_srcSCC : IsUnreachSourceSCC dir4bTG σ (fun v => v < n) := by
    refine ⟨0, hsrc0, fun v => ?_⟩
    constructor
    · exact hsame_all v
    · rintro ⟨h0v, _⟩
      cases h0v with
      | refl => exact hn0
      | step hadj hr =>
        have hlast : ∀ a b, Reach GU a b → a ∈ GU.verts → b ∈ GU.verts := by
          intro a b h ha
          induction h with | refl => exact ha | step hd _ ih => exact ih hd.dst_mem
        exact (hU_iff v).mp (mem_inducedSubgraph_verts.mp (hlast _ _ hr hadj.dst_mem)).2
  have huniq_srcSCC : ∀ K, IsUnreachSourceSCC dir4bTG σ K → ∀ v, K v ↔ v < n := by
    intro K hK
    rcases unreachSourceSCC_eq_or_disjoint hK hall_srcSCC with heq | hdisj
    · exact heq
    · obtain ⟨u0, hu0_live, hu0K⟩ := (unreachSourceSCC_closed_all_incoming hwf hK).1
      exact absurd ⟨hu0K, List.mem_range.mp hu0_live⟩ (hdisj u0)
  -- (1) Persistent DFVS lower bound = `n`
  have hdfvs_lb : ∀ W : List ObjId, IsDFVS (σ.G_heap dir4bTG) (fun x => x ∈ W) →
      (∀ i < n, i ∈ W) ∧ (W.Nodup → W.length ≥ n) := by
    intro W hW
    have hall_in : ∀ i < n, i ∈ W := fun i hi =>
      Classical.byContradiction fun hni => by
        have he_loop : (⟨i, 1, i⟩ : Edge ObjId SlotId) ∈
            (inducedSubgraph (σ.G_heap dir4bTG) (fun x => x ∉ W)).edges :=
          mem_inducedSubgraph_edges.mpr
            ⟨(nCycleSelfLoopState_mem_edges_iff n hn _).mpr ⟨hi, Or.inr ⟨rfl, rfl⟩⟩, hni, hni⟩
        exact hW i (ReachPlus.single ⟨⟨i, 1, i⟩, he_loop, rfl, rfl⟩)
    refine ⟨hall_in, fun _ => ?_⟩
    have hle := nodup_length_le_of_subset_local (l₁ := List.range n) (l₂ := W)
      List.nodup_range fun x hx => hall_in x (List.mem_range.mp hx)
    simpa [List.length_range] using hle
  have hdfvs_tight : IsDFVS (σ.G_heap dir4bTG) (fun x => x ∈ List.range n) ∧ (List.range n).length = n := by
    refine ⟨fun v hcyc => ?_, List.length_range⟩
    have hno : ∀ e ∈ (inducedSubgraph (σ.G_heap dir4bTG) (fun x => x ∉ List.range n)).edges, False := by
      intro e he
      have ⟨he0, hns, _⟩ := mem_inducedSubgraph_edges.mp he
      exact hns (List.mem_range.mpr ((nCycleSelfLoopState_mem_edges_iff n hn e).mp he0).1)
    cases hcyc with
    | single hadj => obtain ⟨e, he, _, _⟩ := hadj; exact hno e he
    | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; exact hno e he
  -- (2) Single-round minimum seed count = `1`
  have hcard1 : cardIn σ.liveIds (fun x => x = 0) = 1 :=
    cardIn_singleton List.nodup_range (List.mem_range.mpr hn0)
  have hexact0 : ∀ v ∈ σ.liveIds,
      whiteGamma dir4bTG σ (markGrayM dir4bTG σ (fun x => x = 0)) v ↔ exactSourceGamma dir4bTG σ v :=
    (theorem_12_exact_whiteGamma_iff_hits_every_sourceSCC hwf (Seeds := fun x => x = 0)
      (fun s hs => by subst hs; exact ⟨List.mem_range.mpr hn0, (hcyc_iff 0).mpr hn0⟩)).mpr
      (fun K hK => ⟨0, (huniq_srcSCC K hK 0).mpr hn0, rfl⟩)
  have hX_iff : ∀ v, exactSourceGamma dir4bTG σ v ↔ v < n := by
    intro v
    constructor
    · intro hX; exact (hcyc_iff v).mp hX.1
    · intro hv
      letI : DecidablePred (fun x : ObjId => x < n) := inferInstance
      exact (unreachSourceSCC_every_vertex_on_cycle_and_in_C_and_X hwf hall_srcSCC).2.2.1 v hv
  have hempty_fails : ¬ ∀ v ∈ σ.liveIds,
      whiteGamma dir4bTG σ (markGrayM dir4bTG σ (fun _ => False)) v ↔ exactSourceGamma dir4bTG σ v := by
    intro h
    have hhits := (theorem_12_exact_whiteGamma_iff_hits_every_sourceSCC hwf (Seeds := fun _ => False)
      (fun _ hs => False.elim hs)).mp h
    obtain ⟨_, _, hfalse⟩ := hhits (fun v => v < n) hall_srcSCC
    exact hfalse
  -- (3) Single-round minimum scan domain = `n`
  have hminScan_iff : ∀ v, minScanDomain dir4bTG σ v ↔ v < n := by
    intro v
    constructor
    · rintro ⟨K, hK, u, huK, huv⟩
      have hu_cyc : σ.isCycObj dir4bTG u = true := (hcyc_iff u).mpr ((huniq_srcSCC K hK u).mp huK)
      have hv_cyc : σ.isCycObj dir4bTG v = true :=
        markGrayM_subset_cyc (Seeds := fun x => x = u) ⟨u, rfl, hu_cyc, huv⟩
      exact (hcyc_iff v).mp hv_cyc
    · intro hv
      exact ⟨fun x => x < n, hall_srcSCC, v, hv, Reach.refl v⟩
  have hminScan_card : cardIn σ.liveIds (minScanDomain dir4bTG σ) = n := by
    have hcongr : cardIn σ.liveIds (minScanDomain dir4bTG σ) = cardIn (List.range n) (fun x => x < n) :=
      cardIn_congr fun x _ => hminScan_iff x
    rw [hcongr]
    have hfilt : (List.range n).filter (fun x => decide (x < n)) = List.range n :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true_eq.mpr (List.mem_range.mp hx)
    unfold cardIn
    rw [hfilt, List.length_range]
  exact ⟨hwf, hdfvs_lb, hdfvs_tight, hcard1, hexact0, hX_iff, hempty_fails, hminScan_iff, hminScan_card⟩

/-- **Concrete `n = 3` Three-Count Separation Corollary (`theorem_12_threeCycleWithSelfLoops_3_1_3`)**:
    Instantiates `theorem_12_nCycleWithSelfLoops_three_counts` at `n = 3`:
    - Persistent DFVS lower bound `= 3` (`[0, 1, 2]`),
    - Single-round minimum seed count `= 1` (`{0}`),
    - Single-round minimum scan domain `= 3` (`{0, 1, 2}`). -/
theorem theorem_12_threeCycleWithSelfLoops_3_1_3 :
    let σ := nCycleSelfLoopState 3 (by decide)
    letI : DecidablePred (markGrayM dir4bTG σ (fun x => x = 0)) := decPred _
    letI : DecidablePred (markGrayM dir4bTG σ (fun _ => False)) := decPred _
    letI : DecidablePred (minScanDomain dir4bTG σ) := decPred _
    WF dir4bTG σ ∧
    (∀ W : List ObjId, IsDFVS (σ.G_heap dir4bTG) (fun x => x ∈ W) →
      (∀ i < 3, i ∈ W) ∧ (W.Nodup → W.length ≥ 3)) ∧
    cardIn σ.liveIds (fun x => x = 0) = 1 ∧
    (∀ v ∈ σ.liveIds, whiteGamma dir4bTG σ (markGrayM dir4bTG σ (fun x => x = 0)) v ↔ exactSourceGamma dir4bTG σ v) ∧
    (¬ ∀ v ∈ σ.liveIds, whiteGamma dir4bTG σ (markGrayM dir4bTG σ (fun _ => False)) v ↔ exactSourceGamma dir4bTG σ v) ∧
    cardIn σ.liveIds (minScanDomain dir4bTG σ) = 3 := by
  have h := theorem_12_nCycleWithSelfLoops_three_counts 3 (by decide)
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

end StageFix2ACompletenessTheorems

/-! ## 5.12 Stage Fix-3A — Async `canFlush` Entry-Time Divergence, Theorem 14(2a) Flush/Pending
    Closure, Incomplete-Seed Exact White-Set Formula `Γ(S) = X \ Reach_{G[C]}(B)`, and
    Three-Distinct-Numbers (`2 / 1 / 3`) Separation Example -/

section StageFix3ACompletenessTheorems

/-! ### 5.12.1 P0·03(b) — Async `canFlush` Entry-Time Divergence Counterexample &
    Theorem 14(2a) Shared-Flush / Pending-Latch Laws -/

/-- Concrete 1-object rooted self-loop state (`0 → 0`, `roots 0 = 1`, `rc 0 = 2`, `sNew = []`,
    `sOld = [0]`, `inWitness 0 = true`) on `dir4bTG`, with continuously non-empty `S_old`. -/
def rootedSelfLoopSOldState : SafeState where
  liveIds := [0]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 2, false, fun s => if s = 0 then some (Val.ptr 0) else if s = 1 then some Val.null else none, false, true⟩
    else none
  heap_dom := fun o => by by_cases h0 : o = 0 <;> simp [h0]
  roots := fun o => if o = 0 then 1 else 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := []
  sNew_nodup := by decide
  sOld := [0]
  sOld_nodup := by decide
  allocCtr := 0

private theorem rootedSelfLoopSOldState_edges :
    (rootedSelfLoopSOldState.G_heap dir4bTG).edges = [⟨0, 0, 0⟩] := by decide

theorem rootedSelfLoopSOldState_wf : WF dir4bTG rootedSelfLoopSOldState := by
  have hin0 : inDeg (rootedSelfLoopSOldState.G_heap dir4bTG) 0 = 1 := by
    unfold inDeg; rw [rootedSelfLoopSOldState_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; simp only [rootedSelfLoopSOldState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp [dir4bTG]
        · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
      · simp [rootedSelfLoopSOldState, h0] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; simp only [rootedSelfLoopSOldState, ite_true, Option.some.injEq] at hr; subst hr
        change 2 = inDeg _ 0 + 1; omega
      · simp [rootedSelfLoopSOldState, h0] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; simp only [rootedSelfLoopSOldState, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · simp [rootedSelfLoopSOldState, h0] at hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [rootedSelfLoopSOldState, ite_true, Option.some.injEq] at hr; subst hr; dsimp; omega
      · simp [rootedSelfLoopSOldState, h0] at hr
    i3_root_closure := fun o ho => by
      by_cases h0 : o = 0
      · subst h0; simp [rootedSelfLoopSOldState]
      · simp [rootedSelfLoopSOldState, h0] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; simp only [rootedSelfLoopSOldState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; simp [rootedSelfLoopSOldState]
        · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
      · simp [rootedSelfLoopSOldState, h0] at hr
    i3_weak_closure := fun _ _ h => by simp [rootedSelfLoopSOldState] at h
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [rootedSelfLoopSOldState, ite_true, Option.some.injEq] at hr; subst hr
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · simp [rootedSelfLoopSOldState, h0] at hr
    i4_disjoint := fun _ ⟨h, _⟩ => by cases h
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h
      · cases h
      · simp only [rootedSelfLoopSOldState, List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; decide
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [rootedSelfLoopSOldState, ite_true, Option.some.injEq] at hr; subst hr
        simp [SafeState.witnesses, rootedSelfLoopSOldState]
      · simp [rootedSelfLoopSOldState, h0] at hr
    i5_dfvs := fun v hcyc => by
      have hE : (inducedSubgraph (rootedSelfLoopSOldState.G_heap dir4bTG)
          (fun x => ¬ rootedSelfLoopSOldState.witnesses x)).edges = [] := by decide
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
    i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
      rw [rootedSelfLoopSOldState_edges] at he; simp at he; subst he
      simp only [rootedSelfLoopSOldState, ite_true, Option.some.injEq] at hru; subst hru; simp [dir4bTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      rw [rootedSelfLoopSOldState_edges] at he; simp at he; subst he
      simp only [rootedSelfLoopSOldState, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
      exact ⟨by dsimp; decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }

/-- **P0·03(b) Async `canFlush` Entry-Time Divergence Counterexample
    (`ce14_2a_async_canFlush_entry_divergence`)** (Audit p. 3):
    Two valid `FullAITrace`s `tr₁, tr₂` satisfying `FullAIMajorSchedule`, sharing initial
    `pending = .none`, continuously non-empty `W` (`sOld = [0] ≠ []`), identical `isCycAlloc`,
    identical `flushPoint = true`, and identical exogenous `majorReq` (`true` at step `0`,
    `false` thereafter) with `minorReq = false`, yet differing in `canFlush` at step `0`:
    - `tr₁` has `(tr₁.gate 0).canFlush = true`, entering the collector at step `0`
      (`MajorEnterCollectorAt tr₁ 0`, `tr₁.isMajor 0 = true`, `MajorActualScanAt dir4bTG tr₁ 0`);
    - `tr₂` has `(tr₂.gate 0).gcDeferDepth = 1` (`canFlush = false`), latching
      `(tr₂.gate 1).pending = .major` and unblocking at step `1` (`flushPoint 1 = true`,
      `canFlush = true`), entering the collector at step `1` instead (`0` vs `1`). -/
theorem ce14_2a_async_canFlush_entry_divergence :
    ∃ (tr₁ tr₂ : FullAITrace dir4bTG),
      FullAIMajorSchedule tr₁ ∧ FullAIMajorSchedule tr₂ ∧
      (tr₁.gate 0).pending = .none ∧ (tr₂.gate 0).pending = .none ∧
      (∀ t, (tr₁.state t).sOld ≠ [] ∧ (tr₂.state t).sOld ≠ []) ∧
      (∀ t, tr₁.isCycAlloc t = tr₂.isCycAlloc t ∧
            tr₁.majorReq t = tr₂.majorReq t ∧
            tr₁.minorReq t = tr₂.minorReq t ∧
            tr₁.explicitGc t = tr₂.explicitGc t ∧
            tr₁.flushPoint t = tr₂.flushPoint t) ∧
      tr₁.majorReq 0 = true ∧ tr₂.majorReq 0 = true ∧
      (∀ t ≥ 1, tr₁.majorReq t = false ∧ tr₂.majorReq t = false) ∧
      (∀ t, tr₁.minorReq t = false ∧ tr₂.minorReq t = false) ∧
      tr₁.flushPoint 0 = true ∧ (tr₁.gate 0).canFlush = true ∧
      (tr₂.gate 0).gcDeferDepth = 1 ∧ (tr₂.gate 0).canFlush = false ∧
      (tr₂.gate 1).pending = .major ∧
      tr₂.flushPoint 1 = true ∧ (tr₂.gate 1).canFlush = true ∧
      MajorEnterCollectorAt tr₁ 0 ∧ ¬ MajorEnterCollectorAt tr₂ 0 ∧
      ¬ MajorEnterCollectorAt tr₁ 1 ∧ MajorEnterCollectorAt tr₂ 1 ∧
      tr₁.isMajor 0 = true ∧ tr₂.isMajor 0 = false ∧
      tr₁.isMajor 1 = false ∧ tr₂.isMajor 1 = true ∧
      MajorActualScanAt dir4bTG tr₁ 0 ∧ ¬ MajorActualScanAt dir4bTG tr₂ 0 ∧
      ¬ MajorActualScanAt dir4bTG tr₁ 1 ∧ MajorActualScanAt dir4bTG tr₂ 1 := by
  let σ := rootedSelfLoopSOldState
  have hwf : WF dir4bTG σ := rootedSelfLoopSOldState_wf
  have hnoU : ∀ o, ¬ SafeState.Unreachable dir4bTG σ o := by
    intro o ⟨harc, hnotr⟩
    have hl := SafeState.isArc_mem_liveIds harc
    simp only [σ, rootedSelfLoopSOldState, List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    exact hnotr ⟨by decide, 0, by decide, Reach.refl 0⟩
  let tr₁ : FullAITrace dir4bTG := {
    state := fun _ => σ
    wf := fun _ => hwf
    isCycAlloc := fun _ => false
    isMajor := fun t => decide (t = 0)
    isMinor := fun _ => false
    majorLiveBase := fun _ => 1
    majorBackoff := fun _ => T_min
    wAllocCtr := fun _ => 0
    wLiveBase := fun _ => 0
    major_reclaims_all := fun _ _ o => hnoU o
    liveCyc_step := fun _ _ => by simp
    major_epoch_step_nonempty := fun _ _ _ _ => ⟨rfl, rfl, rfl⟩
    major_trigger_AI := fun _ _ h => by cases h
    w_only_step := fun _ _ _ _ hsn => absurd rfl hsn
    w_backstop_trigger := fun _ _ _ h => by cases h
    sOld_empty_no_gc := fun _ _ _ hs => by cases hs
    persistent_sOld_sticky := fun t0 o hpers halways =>
      absurd (hpers t0 (Nat.le_refl _) (halways t0 (Nat.le_refl _))) (hnoU o)
    reentry_only_via_weakUpgrade := fun _ o hU _ => absurd hU (hnoU o)
    gate := fun _ => ⟨0, 0, false, .none⟩
    explicitGc := fun t => decide (t = 0)
    flushPoint := fun _ => true
    majorReq := fun t => decide (t = 0)
    minorReq := fun _ => false
  }
  let tr₂ : FullAITrace dir4bTG := {
    state := fun _ => σ
    wf := fun _ => hwf
    isCycAlloc := fun _ => false
    isMajor := fun t => decide (t = 1)
    isMinor := fun _ => false
    majorLiveBase := fun _ => 1
    majorBackoff := fun _ => T_min
    wAllocCtr := fun _ => 0
    wLiveBase := fun _ => 0
    major_reclaims_all := fun _ _ o => hnoU o
    liveCyc_step := fun _ _ => by simp
    major_epoch_step_nonempty := fun _ _ _ _ => ⟨rfl, rfl, rfl⟩
    major_trigger_AI := fun _ _ h => by cases h
    w_only_step := fun _ _ _ _ hsn => absurd rfl hsn
    w_backstop_trigger := fun _ _ _ h => by cases h
    sOld_empty_no_gc := fun _ _ _ hs => by cases hs
    persistent_sOld_sticky := fun t0 o hpers halways =>
      absurd (hpers t0 (Nat.le_refl _) (halways t0 (Nat.le_refl _))) (hnoU o)
    reentry_only_via_weakUpgrade := fun _ o hU _ => absurd hU (hnoU o)
    gate := fun t => match t with
      | 0 => ⟨1, 0, false, .none⟩
      | 1 => ⟨0, 0, false, .major⟩
      | _ => ⟨0, 0, false, .none⟩
    explicitGc := fun t => decide (t = 0)
    flushPoint := fun _ => true
    majorReq := fun t => decide (t = 0)
    minorReq := fun _ => false
  }
  have hsched₁ : FullAIMajorSchedule tr₁ := {
    allocCtr_zero_after_major := fun _ _ => rfl
    allocCtr_zero_when_sOld_empty := fun _ _ => rfl
    allocCtr_step_from_empty := fun _ _ _ _ => rfl
    w_after_gc := fun _ _ => ⟨rfl, rfl⟩
    w_zero_outside_wonly := fun _ _ => ⟨rfl, rfl⟩
    w_step_mutator_wonly := fun _ _ _ hs _ => by cases hs
    majorReq_succ := fun t => by simp [tr₁, fullAIMajorRequestPred, fullAIMajorAutoTrigger]
    pending_succ := fun _ => by simp [tr₁, DeferGate.canFlush]
    majorExec_eq := fun t => by
      match t with
      | 0 => rfl
      | _ + 1 => simp [tr₁, σ, rootedSelfLoopSOldState, fullAIMajorExecPred, fullAILatchedPending, DeferGate.canFlush, PendingGcKind.merge]
  }
  have hsched₂ : FullAIMajorSchedule tr₂ := {
    allocCtr_zero_after_major := fun _ _ => rfl
    allocCtr_zero_when_sOld_empty := fun _ _ => rfl
    allocCtr_step_from_empty := fun _ _ _ _ => rfl
    w_after_gc := fun _ _ => ⟨rfl, rfl⟩
    w_zero_outside_wonly := fun _ _ => ⟨rfl, rfl⟩
    w_step_mutator_wonly := fun _ _ _ hs _ => by cases hs
    majorReq_succ := fun t => by simp [tr₂, fullAIMajorRequestPred, fullAIMajorAutoTrigger]
    pending_succ := fun t => by
      match t with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl
    majorExec_eq := fun t => by
      match t with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl
  }
  have henter1_0 : MajorEnterCollectorAt tr₁ 0 := ⟨rfl, rfl, rfl⟩
  have hnot_enter2_0 : ¬ MajorEnterCollectorAt tr₂ 0 := fun ⟨_, hcf, _⟩ => by cases hcf
  have hnot_enter1_1 : ¬ MajorEnterCollectorAt tr₁ 1 := fun ⟨_, _, hl⟩ => by cases hl
  have henter2_1 : MajorEnterCollectorAt tr₂ 1 := ⟨rfl, rfl, rfl⟩
  have hscan1_0 : MajorActualScanAt dir4bTG tr₁ 0 :=
    ((majorActualScan_iff_nonemptyCandidates tr₁ 0 (tr₁.wf 0)).trans
      (majorNonemptyCandidates_iff_isMajor tr₁ hsched₁ 0)).mpr rfl
  have hnot_scan2_0 : ¬ MajorActualScanAt dir4bTG tr₂ 0 := fun h => by
    have hm := ((majorActualScan_iff_nonemptyCandidates tr₂ 0 (tr₂.wf 0)).trans
      (majorNonemptyCandidates_iff_isMajor tr₂ hsched₂ 0)).mp h
    cases hm
  have hnot_scan1_1 : ¬ MajorActualScanAt dir4bTG tr₁ 1 := fun h => by
    have hm := ((majorActualScan_iff_nonemptyCandidates tr₁ 1 (tr₁.wf 1)).trans
      (majorNonemptyCandidates_iff_isMajor tr₁ hsched₁ 1)).mp h
    cases hm
  have hscan2_1 : MajorActualScanAt dir4bTG tr₂ 1 :=
    ((majorActualScan_iff_nonemptyCandidates tr₂ 1 (tr₂.wf 1)).trans
      (majorNonemptyCandidates_iff_isMajor tr₂ hsched₂ 1)).mpr rfl
  refine ⟨tr₁, tr₂, hsched₁, hsched₂, rfl, rfl,
    fun _ => ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl,
    fun t ht => ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩,
    fun _ => ⟨rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    henter1_0, hnot_enter2_0, hnot_enter1_1, henter2_1,
    rfl, rfl, rfl, rfl,
    hscan1_0, hnot_scan2_0, hnot_scan1_1, hscan2_1⟩

/-- Monotone lattice rank on `PendingGcKind`: `none (0) < minor (1) < major (2)`. -/
def PendingGcKind.rank : PendingGcKind → Nat
  | .none => 0
  | .minor => 1
  | .major => 2

/-- `t_flush` is the first allowed flushable safe point at or after `t_req` on trace `tr`. -/
def FirstFlushAfter {TG : TypeGraph} (tr : FullAITrace TG) (t_req t_flush : Nat) : Prop :=
  t_req ≤ t_flush ∧
  (tr.flushPoint t_flush && (tr.gate t_flush).canFlush) = true ∧
  ∀ s, t_req ≤ s → s < t_flush → (tr.flushPoint s && (tr.gate s).canFlush) = false

private theorem pending_rank_le_merge (a b : PendingGcKind) :
    a.rank ≤ (a.merge b).rank ∧ b.rank ≤ (a.merge b).rank := by
  cases a <;> cases b <;> decide

private theorem fullAILatchedPending_false_false (g : DeferGate) :
    fullAILatchedPending g false false = g.pending := by
  cases g with
  | mk _ _ ig p => cases ig <;> cases p <;> rfl

private theorem canFlush_implies_inGc_false {g : DeferGate} (h : g.canFlush = true) :
    g.inGc = false := by
  unfold DeferGate.canFlush at h
  cases hg : g.inGc <;> simp [hg] at h ⊢

/-- **Theorem 14(2a) Shared-Flush & Pending-Latch Closure
    (`theorem_14_2a_shared_flush_and_pending_laws`)** (Audit p. 3, P0·03(b)):
    Packages all three scheduler-gate closure laws under `FullAIMajorSchedule`:
    (i) Monotone pending merge (`none < minor < major`), never cancelled while unflushable
        (`(flushPoint t && (gate t).canFlush) = false`);
    (ii) Pending cleared to `.none` after every flushable safe point, and every Major request
        (outside `inGc`) stays latched until the exact `FirstFlushAfter` step `t_flush`, where
        `MajorEnterCollectorAt` fires and `(gate (t_flush + 1)).pending` clears to `.none`;
    (iii) Under identical `isCycAlloc`, exogenous `majorReq`/`minorReq` (respecting the runtime
        `!inGc` request guard), initial `pending` at `t_start`, and matching combined flushable
        safe-point booleans `(tr₁.flushPoint t && (tr₁.gate t).canFlush) =
        (tr₂.flushPoint t && (tr₂.gate t).canFlush)` — WITHOUT requiring individual `gcDeferDepth`,
        `arcReleaseDepth`, or `inGc` equality — BOTH traces share identical `FirstFlushAfter`
        points and align bit-identically on `gate.pending`, `cumCycAllocIdx`,
        `MajorIssueRequestAt`, and `MajorEnterCollectorAt` across all `t ≥ t_start` (and agree
        on `MajorNonemptyCandidatesAt`, `isMajor`, and `MajorActualScanAt` iff `W ≠ ∅` matches at
        each entry step). -/
theorem theorem_14_2a_shared_flush_and_pending_laws {TG : TypeGraph}
    (tr₁ tr₂ : FullAITrace TG)
    (hsched₁ : FullAIMajorSchedule tr₁) (hsched₂ : FullAIMajorSchedule tr₂) :
    -- (i) Monotone pending merge (`none < minor < major`) and no cancellation while unflushable
    (PendingGcKind.rank .none < PendingGcKind.rank .minor ∧
     PendingGcKind.rank .minor < PendingGcKind.rank .major ∧
     (∀ a b : PendingGcKind, a.rank ≤ (a.merge b).rank ∧ b.rank ≤ (a.merge b).rank) ∧
     (∀ t, (tr₁.flushPoint t && (tr₁.gate t).canFlush) = false →
       ((tr₁.gate t).pending).rank ≤ ((tr₁.gate (t + 1)).pending).rank) ∧
     (∀ t, (tr₁.flushPoint t && (tr₁.gate t).canFlush) = false →
       (tr₁.gate t).pending = .major → (tr₁.gate (t + 1)).pending = .major)) ∧
    -- (ii) Clear to `.none` after every flushable safe point & exact `FirstFlushAfter` entry law
    ((∀ t, (tr₁.flushPoint t && (tr₁.gate t).canFlush) = true →
       (tr₁.gate (t + 1)).pending = .none) ∧
     (∀ t_req t_flush,
       tr₁.majorReq t_req = true →
       (tr₁.gate t_req).inGc = false →
       FirstFlushAfter tr₁ t_req t_flush →
       (∀ s, t_req ≤ s → s < t_flush → ¬ MajorEnterCollectorAt tr₁ s) ∧
       MajorEnterCollectorAt tr₁ t_flush ∧
       (tr₁.gate (t_flush + 1)).pending = .none)) ∧
    -- (iii) Shared flushable-safepoint alignment across `tr₁, tr₂` (without per-field depth equality)
    (∀ t_start,
      (∀ t, tr₁.isCycAlloc t = tr₂.isCycAlloc t) →
      (tr₁.gate t_start).pending = (tr₂.gate t_start).pending →
      (∀ t ≥ t_start,
        tr₁.majorReq t = tr₂.majorReq t ∧
        tr₁.minorReq t = tr₂.minorReq t ∧
        (tr₁.flushPoint t && (tr₁.gate t).canFlush) =
          (tr₂.flushPoint t && (tr₂.gate t).canFlush)) →
      (∀ t ≥ t_start, (tr₁.majorReq t = true ∨ tr₁.minorReq t = true) → (tr₁.gate t).inGc = false) →
      (∀ t ≥ t_start, (tr₂.majorReq t = true ∨ tr₂.minorReq t = true) → (tr₂.gate t).inGc = false) →
      (∀ t_req ≥ t_start, ∀ t_flush,
        FirstFlushAfter tr₁ t_req t_flush ↔ FirstFlushAfter tr₂ t_req t_flush) ∧
      (∀ t ≥ t_start,
        (tr₁.gate t).pending = (tr₂.gate t).pending ∧
        cumCycAllocIdx tr₁.isCycAlloc t = cumCycAllocIdx tr₂.isCycAlloc t ∧
        (MajorIssueRequestAt tr₁ t ↔ MajorIssueRequestAt tr₂ t) ∧
        (∀ k, MajorRequestedAtAllocIdx tr₁ t k ↔ MajorRequestedAtAllocIdx tr₂ t k) ∧
        (MajorEnterCollectorAt tr₁ t ↔ MajorEnterCollectorAt tr₂ t) ∧
        (∀ k, MajorEnterCollectorAtAllocIdx tr₁ t k ↔ MajorEnterCollectorAtAllocIdx tr₂ t k) ∧
        ((MajorNonemptyCandidatesAt tr₁ t ↔ MajorNonemptyCandidatesAt tr₂ t) ↔
          (MajorEnterCollectorAt tr₁ t →
            (((tr₁.state t).sNew ≠ [] ∨ (tr₁.state t).sOld ≠ []) ↔
             ((tr₂.state t).sNew ≠ [] ∨ (tr₂.state t).sOld ≠ [])))) ∧
        ((tr₁.isMajor t = tr₂.isMajor t) ↔
          (MajorEnterCollectorAt tr₁ t →
            (((tr₁.state t).sNew ≠ [] ∨ (tr₁.state t).sOld ≠ []) ↔
             ((tr₂.state t).sNew ≠ [] ∨ (tr₂.state t).sOld ≠ [])))) ∧
        ((MajorActualScanAt TG tr₁ t ↔ MajorActualScanAt TG tr₂ t) ↔
          (MajorEnterCollectorAt tr₁ t →
            (((tr₁.state t).sNew ≠ [] ∨ (tr₁.state t).sOld ≠ []) ↔
             ((tr₂.state t).sNew ≠ [] ∨ (tr₂.state t).sOld ≠ [])))))) := by
  have hmono_step : ∀ t, (tr₁.flushPoint t && (tr₁.gate t).canFlush) = false →
      ((tr₁.gate t).pending).rank ≤ ((tr₁.gate (t + 1)).pending).rank := by
    intro t hnf
    rw [hsched₁.pending_succ t, hnf]
    simp only [Bool.false_eq_true, ite_false]
    unfold fullAILatchedPending
    split
    · exact Nat.le_refl _
    · exact (pending_rank_le_merge _ _).1
  have hmaj_sticky : ∀ t, (tr₁.flushPoint t && (tr₁.gate t).canFlush) = false →
      (tr₁.gate t).pending = .major → (tr₁.gate (t + 1)).pending = .major := by
    intro t hnf hpm
    have hle := hmono_step t hnf
    rw [hpm] at hle
    cases hp : (tr₁.gate (t + 1)).pending with
    | none => simp [hp, PendingGcKind.rank] at hle
    | minor => simp [hp, PendingGcKind.rank] at hle
    | major => rfl
  have hclear : ∀ t, (tr₁.flushPoint t && (tr₁.gate t).canFlush) = true →
      (tr₁.gate (t + 1)).pending = .none := fun t hf => by
    rw [hsched₁.pending_succ t, hf]; rfl
  have hfirst_entry : ∀ t_req t_flush,
      tr₁.majorReq t_req = true →
      (tr₁.gate t_req).inGc = false →
      FirstFlushAfter tr₁ t_req t_flush →
      (∀ s, t_req ≤ s → s < t_flush → ¬ MajorEnterCollectorAt tr₁ s) ∧
      MajorEnterCollectorAt tr₁ t_flush ∧
      (tr₁.gate (t_flush + 1)).pending = .none := by
    intro t_req t_flush hreq hngc ⟨hle, hf_flush, hno_before⟩
    have ⟨hfp_fl, hcf_fl⟩ := Bool.and_eq_true_iff.mp hf_flush
    have hno_enter : ∀ s, t_req ≤ s → s < t_flush → ¬ MajorEnterCollectorAt tr₁ s := by
      intro s hs1 hs2 ⟨hfp, hcf, _⟩
      have hnf := hno_before s hs1 hs2
      rw [hfp, hcf] at hnf; cases hnf
    have henter_fl : MajorEnterCollectorAt tr₁ t_flush := by
      refine ⟨hfp_fl, hcf_fl, ?_⟩
      by_cases heq : t_req = t_flush
      · subst heq
        unfold fullAILatchedPending
        rw [hngc, hreq]
        cases (tr₁.gate t_req).pending <;> rfl
      · have hlt : t_req < t_flush := Nat.lt_of_le_of_ne hle heq
        have hpend1 : (tr₁.gate (t_req + 1)).pending = .major := by
          rw [hsched₁.pending_succ t_req, hno_before t_req (Nat.le_refl _) hlt]
          simp only [Bool.false_eq_true, ite_false]
          unfold fullAILatchedPending
          rw [hngc, hreq]
          cases (tr₁.gate t_req).pending <;> rfl
        have hstay : ∀ d, t_req + 1 + d ≤ t_flush → (tr₁.gate (t_req + 1 + d)).pending = .major := by
          intro d
          induction d with
          | zero => intro _; simpa using hpend1
          | succ d ih =>
            intro hd
            have hlt_s : t_req + 1 + d < t_flush := by omega
            have hge_s : t_req ≤ t_req + 1 + d := by omega
            have hstep := hmaj_sticky (t_req + 1 + d) (hno_before _ hge_s hlt_s) (ih (by omega))
            simpa [Nat.add_assoc] using hstep
        have hpend_fl : (tr₁.gate t_flush).pending = .major := by
          have h := hstay (t_flush - (t_req + 1)) (by omega)
          rwa [show t_req + 1 + (t_flush - (t_req + 1)) = t_flush by omega] at h
        unfold fullAILatchedPending
        rw [canFlush_implies_inGc_false hcf_fl, hpend_fl]
        cases tr₁.majorReq t_flush <;> cases tr₁.minorReq t_flush <;> rfl
    exact ⟨hno_enter, henter_fl, hclear t_flush hf_flush⟩
  refine ⟨⟨by decide, by decide, pending_rank_le_merge, hmono_step, hmaj_sticky⟩,
    ⟨hclear, hfirst_entry⟩, ?_⟩
  intro t_start halloc hpend0 hexog hngc₁ hngc₂
  have hfirst_iff : ∀ t_req ≥ t_start, ∀ t_flush,
      FirstFlushAfter tr₁ t_req t_flush ↔ FirstFlushAfter tr₂ t_req t_flush := by
    intro t_req ht_req t_flush
    unfold FirstFlushAfter
    constructor
    · rintro ⟨hle, hf, hnb⟩
      exact ⟨hle, by rw [← (hexog t_flush (by omega)).2.2]; exact hf,
        fun s hs1 hs2 => by rw [← (hexog s (by omega)).2.2]; exact hnb s hs1 hs2⟩
    · rintro ⟨hle, hf, hnb⟩
      exact ⟨hle, by rw [(hexog t_flush (by omega)).2.2]; exact hf,
        fun s hs1 hs2 => by rw [(hexog s (by omega)).2.2]; exact hnb s hs1 hs2⟩
  have hlatched_eq : ∀ t ≥ t_start, (tr₁.gate t).pending = (tr₂.gate t).pending →
      fullAILatchedPending (tr₁.gate t) (tr₁.majorReq t) (tr₁.minorReq t) =
      fullAILatchedPending (tr₂.gate t) (tr₂.majorReq t) (tr₂.minorReq t) := by
    intro t ht hp
    have ⟨hrm, hrmn, _⟩ := hexog t ht
    rw [← hrm, ← hrmn]
    cases hm : tr₁.majorReq t with
    | false =>
      cases hmn : tr₁.minorReq t with
      | false => rw [fullAILatchedPending_false_false, fullAILatchedPending_false_false, hp]
      | true =>
        have hg1 := hngc₁ t ht (Or.inr hmn)
        have hg2 := hngc₂ t ht (Or.inr (hrmn ▸ hmn))
        unfold fullAILatchedPending; rw [hg1, hg2, hp]
    | true =>
      have hg1 := hngc₁ t ht (Or.inl hm)
      have hg2 := hngc₂ t ht (Or.inl (hrm ▸ hm))
      unfold fullAILatchedPending; rw [hg1, hg2, hp]
  have hpend_all : ∀ d, (tr₁.gate (t_start + d)).pending = (tr₂.gate (t_start + d)).pending := by
    intro d
    induction d with
    | zero => simpa using hpend0
    | succ d ih =>
      have heq : t_start + (d + 1) = t_start + d + 1 := by omega
      rw [heq, hsched₁.pending_succ, hsched₂.pending_succ]
      have hfl := (hexog (t_start + d) (by omega)).2.2
      rw [hfl]
      cases (tr₂.flushPoint (t_start + d) && (tr₂.gate (t_start + d)).canFlush) with
      | true => rfl
      | false => exact hlatched_eq (t_start + d) (by omega) ih
  refine ⟨hfirst_iff, fun t ht => ?_⟩
  have hpend : (tr₁.gate t).pending = (tr₂.gate t).pending := by
    have h := hpend_all (t - t_start)
    rwa [show t_start + (t - t_start) = t by omega] at h
  have hcum := cumCycAllocIdx_eq_of_same_allocs halloc t
  have ⟨hrm, _, hfl⟩ := hexog t ht
  have hreq_iff : MajorIssueRequestAt tr₁ t ↔ MajorIssueRequestAt tr₂ t := by
    unfold MajorIssueRequestAt; rw [hrm]
  have hlat := hlatched_eq t ht hpend
  have henter_iff : MajorEnterCollectorAt tr₁ t ↔ MajorEnterCollectorAt tr₂ t := by
    unfold MajorEnterCollectorAt
    have hfl_iff : (tr₁.flushPoint t = true ∧ (tr₁.gate t).canFlush = true) ↔
        (tr₂.flushPoint t = true ∧ (tr₂.gate t).canFlush = true) := by
      rw [← Bool.and_eq_true_iff, ← Bool.and_eq_true_iff, hfl]
    constructor
    · rintro ⟨hfp, hcf, hl⟩
      have ⟨hfp2, hcf2⟩ := hfl_iff.mp ⟨hfp, hcf⟩
      exact ⟨hfp2, hcf2, hlat ▸ hl⟩
    · rintro ⟨hfp, hcf, hl⟩
      have ⟨hfp1, hcf1⟩ := hfl_iff.mpr ⟨hfp, hcf⟩
      exact ⟨hfp1, hcf1, hlat.symm ▸ hl⟩
  have hcand_iff :
      (MajorNonemptyCandidatesAt tr₁ t ↔ MajorNonemptyCandidatesAt tr₂ t) ↔
      (MajorEnterCollectorAt tr₁ t →
        (((tr₁.state t).sNew ≠ [] ∨ (tr₁.state t).sOld ≠ []) ↔
         ((tr₂.state t).sNew ≠ [] ∨ (tr₂.state t).sOld ≠ []))) := by
    unfold MajorNonemptyCandidatesAt
    constructor
    · intro hiff he1
      have he2 := henter_iff.mp he1
      exact ⟨fun hw1 => (hiff.mp ⟨he1, hw1⟩).2, fun hw2 => (hiff.mpr ⟨he2, hw2⟩).2⟩
    · intro hcond
      exact ⟨fun ⟨he1, hw1⟩ => ⟨henter_iff.mp he1, (hcond he1).mp hw1⟩,
             fun ⟨he2, hw2⟩ => ⟨henter_iff.mpr he2, (hcond (henter_iff.mpr he2)).mpr hw2⟩⟩
  have hmaj_iff : (tr₁.isMajor t = tr₂.isMajor t) ↔
      (MajorNonemptyCandidatesAt tr₁ t ↔ MajorNonemptyCandidatesAt tr₂ t) := by
    rw [majorNonemptyCandidates_iff_isMajor tr₁ hsched₁ t,
        majorNonemptyCandidates_iff_isMajor tr₂ hsched₂ t]
    cases tr₁.isMajor t <;> cases tr₂.isMajor t <;> simp
  have hscan_iff :
      (MajorActualScanAt TG tr₁ t ↔ MajorActualScanAt TG tr₂ t) ↔
      (MajorNonemptyCandidatesAt tr₁ t ↔ MajorNonemptyCandidatesAt tr₂ t) := by
    rw [majorActualScan_iff_nonemptyCandidates tr₁ t (tr₁.wf t),
        majorActualScan_iff_nonemptyCandidates tr₂ t (tr₂.wf t)]
  refine ⟨hpend, hcum, hreq_iff, ?_, henter_iff, ?_, hcand_iff, hmaj_iff.trans hcand_iff,
    hscan_iff.trans hcand_iff⟩
  · intro k; unfold MajorRequestedAtAllocIdx; rw [hrm, hcum]
  · intro k; unfold MajorEnterCollectorAtAllocIdx; rw [henter_iff, hcum]

/-! ### 5.12.2 P1·01(a) — Exact Incomplete-Seed White-Set Formula `Γ(S) = X \ Reach_{G[C]}(B)` -/

/-- Union `B` of all unreachable source SCCs `K` of `G_heap(σ)[U(σ)]` missed by `Seeds`
    (`K ∩ Seeds = ∅`). -/
def MissedUnreachSourceUnion (TG : TypeGraph) (σ : SafeState) (Seeds : ObjId → Prop) (u : ObjId) : Prop :=
  ∃ K, IsUnreachSourceSCC TG σ K ∧ (∀ s, ¬ (K s ∧ Seeds s)) ∧ K u

/-- **Theorem 13 Exact Incomplete-Seed White-Set Formula
    (`theorem_13_partial_reclamation_exact_whiteGamma`)** (Audit p. 4, P1·01(a)):
    For ANY well-formed state `σ` (`WF TG σ`) and ANY (possibly incomplete) cycle-capable seed
    predicate `Seeds ⊆ V_cyc(σ)`, the single-round white set equals **EXACTLY**
    `Γ(Seeds) = X \ Reach_{G_cyc(σ)}(B)`, where `X = exactSourceGamma TG σ` and
    `B = MissedUnreachSourceUnion TG σ Seeds` is the union of all unreachable source SCCs missed
    by `Seeds`. -/
theorem theorem_13_partial_reclamation_exact_whiteGamma {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {Seeds : ObjId → Prop}
    [DecidablePred (markGrayM TG σ Seeds)]
    (hSeeds_sub : ∀ s, Seeds s → s ∈ σ.liveIds ∧ σ.isCycObj TG s = true) :
    ∀ v ∈ σ.liveIds,
      whiteGamma TG σ (markGrayM TG σ Seeds) v ↔
        exactSourceGamma TG σ v ∧
        ¬ (∃ b, MissedUnreachSourceUnion TG σ Seeds b ∧ Reach (σ.G_cyc TG) b v) := by
  have _ := hSeeds_sub
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  let M := markGrayM TG σ Seeds
  let B := MissedUnreachSourceUnion TG σ Seeds
  let Good : ObjId → Prop := fun y =>
    exactSourceGamma TG σ y ∧ ¬ (∃ b, B b ∧ Reach (σ.G_cyc TG) b y)
  have hB_not_M : ∀ b, B b → ¬ M b := by
    rintro b ⟨K, hK, hmiss, hbK⟩ ⟨s, hsS, _, hreach_cyc⟩
    have hclosed := (unreachSourceSCC_closed_all_incoming hwf hK).2.2
    have hback_K : ∀ x y, Reach (σ.G_heap TG) x y → K y → K x := by
      intro x y hr
      induction hr with
      | refl => exact id
      | step hadj _ ih =>
        intro hyK
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        exact hsrc ▸ hclosed e he (hdst ▸ ih hyK)
    have hreach_heap : Reach (σ.G_heap TG) s b :=
      hreach_cyc.mono fun e he => (mem_G_cyc_edges_iff.mp he).1
    exact hmiss s ⟨hback_K s b hreach_heap hbK, hsS⟩
  have hGood_closed_in : ∀ y, Good y → ∀ e ∈ (σ.G_heap TG).edges, e.dst = y → Good e.src := by
    intro y ⟨hyX, hyNoB⟩ e he hdst
    have hsrcX : exactSourceGamma TG σ e.src := (exactSourceGamma_closed_in hwf hyX).2.1 e he hdst
    have he_cyc : e ∈ (σ.G_cyc TG).edges :=
      mem_G_cyc_edges_iff.mpr ⟨he, hsrcX.1, hdst ▸ hyX.1⟩
    refine ⟨hsrcX, fun ⟨b, hbB, hreach_bs⟩ => ?_⟩
    exact hyNoB ⟨b, hbB, hreach_bs.trans (Reach.single ⟨e, he_cyc, rfl, hdst⟩)⟩
  have hGood_sub_M : ∀ y, Good y → M y := by
    intro y ⟨hyX, hyNoB⟩
    have hyU : SafeState.Unreachable TG σ y := (exactSourceGamma_closed_in hwf hyX).2.2
    have hy_mem : y ∈ (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)).verts :=
      mem_inducedSubgraph_verts.mpr ⟨SafeState.isArc_mem_liveIds hyU.1, hyU⟩
    obtain ⟨s, hs, hreach_sy, _⟩ := exists_sourceSCC_reaching hy_mem
    have hlift : ∀ a b, Reach (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) a b →
        exactSourceGamma TG σ b → exactSourceGamma TG σ a ∧ Reach (σ.G_cyc TG) a b := by
      intro a b hr
      induction hr with
      | refl => intro hb; exact ⟨hb, Reach.refl _⟩
      | @step p q w hadj _ ih =>
        intro hw
        have ⟨hqX, hqw⟩ := ih hw
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        have he0 := (mem_inducedSubgraph_edges.mp he).1
        have hpX : exactSourceGamma TG σ p :=
          hsrc ▸ (exactSourceGamma_closed_in hwf hqX).2.1 e he0 hdst
        have he_cyc : e ∈ (σ.G_cyc TG).edges :=
          mem_G_cyc_edges_iff.mpr ⟨he0, hsrc ▸ hpX.1, hdst ▸ hqX.1⟩
        exact ⟨hpX, Reach.step ⟨e, he_cyc, hsrc, hdst⟩ hqw⟩
    have ⟨_, hreach_cyc⟩ := hlift s y hreach_sy hyX
    let K : ObjId → Prop := fun x =>
      SameSCC (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) s x
    have hK_src : IsUnreachSourceSCC TG σ K := ⟨s, hs, fun _ => Iff.rfl⟩
    have hhit : ∃ u, K u ∧ Seeds u :=
      Classical.byContradiction fun hmiss =>
        hyNoB ⟨s, ⟨K, hK_src, fun u hu => hmiss ⟨u, hu⟩, ⟨Reach.refl s, Reach.refl s⟩⟩, hreach_cyc⟩
    have hMs : M s :=
      (lemma_3_2_seeded_sourceSCC_progress hwf hs hhit s ⟨Reach.refl s, Reach.refl s⟩).1
    have hM_walk : ∀ a b, Reach (σ.G_cyc TG) a b → M a → M b := by
      intro a b hr
      induction hr with
      | refl => exact id
      | step hadj _ ih =>
        intro hMa
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        have ⟨he0, _, hdst_cyc⟩ := mem_G_cyc_edges_iff.mp he
        exact ih (lemma_2_5_M_out_closed hMa ⟨e, he0, hsrc, hdst⟩ (hdst ▸ hdst_cyc))
    exact hM_walk s y hreach_cyc hMs
  intro v _
  constructor
  · intro hg
    refine ⟨whiteGamma_subset_exactSourceGamma hwf hg, fun ⟨b, hbB, hreach_cyc⟩ => ?_⟩
    have hreach_heap : Reach (σ.G_heap TG) b v :=
      hreach_cyc.mono fun e he => (mem_G_cyc_edges_iff.mp he).1
    exact hg.2 (reach_into_M_enters_D_local hwf hreach_heap (Or.inr (hB_not_M b hbB)) hg.1)
  · intro hvGood
    refine ⟨hGood_sub_M v hvGood, fun ⟨d, hd0, hreach_dv⟩ => ?_⟩
    have hback_Good : ∀ a b, Reach (inducedSubgraph (σ.G_cyc TG) M) a b → Good b → Good a := by
      intro a b hr
      induction hr with
      | refl => exact id
      | step hadj _ ih =>
        intro hb
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        have he0 := (mem_G_cyc_edges_iff.mp (mem_inducedSubgraph_edges.mp he).1).1
        exact hsrc ▸ hGood_closed_in _ (ih hb) e he0 hdst
    have hdGood : Good d := hback_Good d v hreach_dv hvGood
    have hd_root0 : σ.roots d = 0 := (exactSourceGamma_closed_in hwf hdGood.1).1
    have hnotM_in0 : inDegIn (σ.G_heap TG) (fun u => ¬ M u) d = 0 :=
      cardIn_eq_zero_iff.mpr fun e he ⟨hnotM, hdst⟩ =>
        hnotM (hGood_sub_M e.src (hGood_closed_in d hdGood e he hdst))
    have htr0 : trialRc TG σ M d = 0 := by
      rw [lemma_2_5_trialRc_exact hwf hd0.1, hd_root0, hnotM_in0]
    exact absurd htr0 (Nat.ne_of_gt hd0.2)

/-- Boundary corollaries of `theorem_13_partial_reclamation_exact_whiteGamma`:
    1. `B = ∅ → Γ(Seeds) = X` (complete reclamation when no unreachable source SCC is missed);
    2. `X ⊆ Reach_{G[C]}(B) → Γ(Seeds) = ∅` (total suppression when every `v ∈ X` is reached from `B`). -/
theorem theorem_13_partial_reclamation_corollaries {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {Seeds : ObjId → Prop}
    [DecidablePred (markGrayM TG σ Seeds)]
    (hSeeds_sub : ∀ s, Seeds s → s ∈ σ.liveIds ∧ σ.isCycObj TG s = true) :
    ((∀ b, ¬ MissedUnreachSourceUnion TG σ Seeds b) →
      ∀ v ∈ σ.liveIds, whiteGamma TG σ (markGrayM TG σ Seeds) v ↔ exactSourceGamma TG σ v) ∧
    ((∀ v ∈ σ.liveIds, exactSourceGamma TG σ v →
        ∃ b, MissedUnreachSourceUnion TG σ Seeds b ∧ Reach (σ.G_cyc TG) b v) →
      ∀ v ∈ σ.liveIds, ¬ whiteGamma TG σ (markGrayM TG σ Seeds) v) := by
  have hmain := theorem_13_partial_reclamation_exact_whiteGamma hwf hSeeds_sub
  refine ⟨fun hBemp v hv => ?_, fun hXsub v hv hg => ?_⟩
  · rw [hmain v hv]
    exact ⟨fun h => h.1, fun hX => ⟨hX, fun ⟨b, hb, _⟩ => hBemp b hb⟩⟩
  · have ⟨hX, hnoB⟩ := (hmain v hv).mp hg
    exact hnoB (hXsub v hv hX)

/-! ### 5.12.3 P1·01(b) — New Three-Distinct-Numbers (`2 / 1 / 3`) Separation Example -/

/-- Minimal 1-vertex cyclic type graph (`verts = [0]`, `edges = [0 → 0]`). -/
def threeSlotCycGraph : MultiGraph TypeId Unit where
  verts := [0]
  edges := [⟨0, (), 0⟩]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

/-- Minimal 3-slot cycle-capable `TypeGraph`: single cycle-capable type `0` with strong slots
    `[0, 1, 2]` and `vTop = 0`. -/
def threeSlotCycTG : TypeGraph where
  graph := threeSlotCycGraph
  vTop := 0
  vTop_mem := by decide
  universal_fanout := fun u hu => by
    simp only [threeSlotCycGraph, List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu
    exact ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩
  isPrimLeaf := fun _ => false
  primDepth := fun _ => 0
  isLeaf := fun _ => false
  strongSlots := fun t => if t = 0 then [0, 1, 2] else []
  strongSlots_nodup := fun t => by by_cases ht : t = 0 <;> simp [ht]
  prim_zero_no_slots := fun _ hprim _ => by cases hprim
  alpha := fun _ => 0
  alpha_mem := fun _ _ => by decide
  alpha_vTop := rfl
  superClass := fun _ => none
  superClass_non_prim := fun _ _ h => by cases h
  subtype_edge := fun _ _ h => by cases h
  sccId := fun _ => SCC_ID_UNIVERSAL
  isCyclicScc := fun _ => true
  scc_universal := rfl
  isCyclic_universal := rfl
  scc_spec := fun u hu v hv => by
    simp only [threeSlotCycGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    subst hu; subst hv
    exact ⟨fun _ => ⟨Reach.refl 0, Reach.refl 0⟩, fun _ => rfl⟩
  isCyclic_spec := fun u hu => by
    simp only [threeSlotCycGraph, List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu
    exact ⟨fun _ => ReachPlus.single ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, fun _ => rfl⟩
  prim_implies_leaf := fun _ h => by cases h
  leaf_no_cyclic_reach := fun _ hl _ => by cases hl
  leaf_reach_closed := fun _ _ hl _ _ _ => by cases hl

/-- Audit p. 4 three-distinct-numbers (`2 / 1 / 3`) separation state on `threeSlotCycTG`:
    - `a = 0`: `0 → 1` (slot 0), `0 → 0` (slot 1), `null` (slot 2), `roots 0 = 0`, `rc 0 = 2`;
    - `b = 1`: `1 → 0` (slot 0), `1 → 1` (slot 1), `1 → 2` (slot 2), `roots 1 = 0`, `rc 1 = 2`;
    - `c = 2`: all slots `null`, `roots 2 = 1`, `rc 2 = 2` (rooted and reachable!).
    Persistent DFVS minimum size `= 2` (`{0, 1}`), offline 1-round minimum seed count `= 1`
    (`{0}` or `{1}`), and offline 1-round minimum scan domain `= 3` (`{0, 1, 2} supsetneq {0, 1} = X`). -/
def twoOneThreeSepState : SafeState where
  liveIds := [0, 1, 2]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then
      some ⟨0, 2, false, fun s =>
        if s = 0 then some (Val.ptr 1)
        else if s = 1 then some (Val.ptr 0)
        else if s = 2 then some Val.null
        else none, false, true⟩
    else if o = 1 then
      some ⟨0, 2, false, fun s =>
        if s = 0 then some (Val.ptr 0)
        else if s = 1 then some (Val.ptr 1)
        else if s = 2 then some (Val.ptr 2)
        else none, false, true⟩
    else if o = 2 then
      some ⟨0, 2, false, fun s =>
        if s = 0 ∨ s = 1 ∨ s = 2 then some Val.null
        else none, false, false⟩
    else none
  heap_dom := fun o => by
    by_cases h0 : o = 0
    · subst h0; simp
    · by_cases h1 : o = 1
      · subst h1; simp
      · by_cases h2 : o = 2
        · subst h2; simp
        · simp [h0, h1, h2]
  roots := fun o => if o = 2 then 1 else 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := []
  sNew_nodup := by decide
  sOld := [0, 1]
  sOld_nodup := by decide
  allocCtr := 0

private theorem twoOneThreeSepState_edges :
    (twoOneThreeSepState.G_heap threeSlotCycTG).edges =
      [⟨0, 0, 1⟩, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩, ⟨1, 1, 1⟩, ⟨1, 2, 2⟩] := by decide

theorem twoOneThreeSepState_wf : WF threeSlotCycTG twoOneThreeSepState := by
  have hin0 : inDeg (twoOneThreeSepState.G_heap threeSlotCycTG) 0 = 2 := by
    unfold inDeg; rw [twoOneThreeSepState_edges]; decide
  have hin1 : inDeg (twoOneThreeSepState.G_heap threeSlotCycTG) 1 = 2 := by
    unfold inDeg; rw [twoOneThreeSepState_edges]; decide
  have hin2 : inDeg (twoOneThreeSepState.G_heap threeSlotCycTG) 2 = 1 := by
    unfold inDeg; rw [twoOneThreeSepState_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; simp only [twoOneThreeSepState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp [threeSlotCycTG]
        · by_cases hs1 : s = 1
          · subst hs1; simp [threeSlotCycTG]
          · by_cases hs2 : s = 2 <;> simp [threeSlotCycTG, hs0, hs1, hs2]
      · by_cases h1 : o = 1
        · subst h1; simp only [twoOneThreeSepState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp [threeSlotCycTG]
          · by_cases hs1 : s = 1
            · subst hs1; simp [threeSlotCycTG]
            · by_cases hs2 : s = 2 <;> simp [threeSlotCycTG, hs0, hs1, hs2]
        · by_cases h2 : o = 2
          · subst h2; simp only [twoOneThreeSepState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
            by_cases hs : s = 0 ∨ s = 1 ∨ s = 2
            · rcases hs with rfl | rfl | rfl <;> simp [threeSlotCycTG]
            · have hs0 : s ≠ 0 := fun h => hs (Or.inl h)
              have hs1 : s ≠ 1 := fun h => hs (Or.inr (Or.inl h))
              have hs2 : s ≠ 2 := fun h => hs (Or.inr (Or.inr h))
              simp [threeSlotCycTG, hs0, hs1, hs2]
          · simp [twoOneThreeSepState, h0, h1, h2] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; simp only [twoOneThreeSepState, ite_true, Option.some.injEq] at hr; subst hr
        change 2 = inDeg _ 0 + 0; omega
      · by_cases h1 : o = 1
        · subst h1; simp only [twoOneThreeSepState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          change 2 = inDeg _ 1 + 0; omega
        · by_cases h2 : o = 2
          · subst h2; simp only [twoOneThreeSepState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
            change 2 = inDeg _ 2 + 1; omega
          · simp [twoOneThreeSepState, h0, h1, h2] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; simp only [twoOneThreeSepState, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · by_cases h1 : o = 1
        · subst h1; simp only [twoOneThreeSepState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
        · by_cases h2 : o = 2
          · subst h2; simp only [twoOneThreeSepState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; cases himm
          · simp [twoOneThreeSepState, h0, h1, h2] at hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [twoOneThreeSepState, ite_true, Option.some.injEq] at hr; subst hr; dsimp; omega
      · by_cases h1 : o = 1
        · subst h1; simp only [twoOneThreeSepState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; dsimp; omega
        · by_cases h2 : o = 2
          · subst h2; simp only [twoOneThreeSepState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; dsimp; omega
          · simp [twoOneThreeSepState, h0, h1, h2] at hr
    i3_root_closure := fun o ho => by
      by_cases h2 : o = 2
      · subst h2; simp [twoOneThreeSepState]
      · simp [twoOneThreeSepState, h2] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; simp only [twoOneThreeSepState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
        · by_cases hs1 : s = 1
          · subst hs1; simp only [hs0, ite_false, ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · by_cases hs2 : s = 2 <;> simp [hs0, hs1, hs2] at hval
      · by_cases h1 : o = 1
        · subst h1; simp only [twoOneThreeSepState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · by_cases hs1 : s = 1
            · subst hs1; simp only [hs0, ite_false, ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
            · by_cases hs2 : s = 2
              · subst hs2; simp only [hs0, hs1, ite_false, ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
              · simp [hs0, hs1, hs2] at hval
        · by_cases h2 : o = 2
          · subst h2; simp only [twoOneThreeSepState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
            by_cases hs : s = 0 ∨ s = 1 ∨ s = 2 <;> simp [hs] at hval
          · simp [twoOneThreeSepState, h0, h1, h2] at hr
    i3_weak_closure := fun _ _ h => by simp [twoOneThreeSepState] at h
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [twoOneThreeSepState, ite_true, Option.some.injEq] at hr; subst hr
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · by_cases h1 : o = 1
        · subst h1; simp only [twoOneThreeSepState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
        · by_cases h2 : o = 2
          · subst h2; simp only [twoOneThreeSepState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
            simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
          · simp [twoOneThreeSepState, h0, h1, h2] at hr
    i4_disjoint := fun _ ⟨h, _⟩ => by cases h
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h
      · cases h
      · simp only [twoOneThreeSepState, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> decide
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [twoOneThreeSepState, ite_true, Option.some.injEq] at hr; subst hr
        simp [SafeState.witnesses, twoOneThreeSepState]
      · by_cases h1 : o = 1
        · subst h1; simp only [twoOneThreeSepState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
          simp [SafeState.witnesses, twoOneThreeSepState]
        · by_cases h2 : o = 2
          · subst h2; simp only [twoOneThreeSepState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr
            simp [SafeState.witnesses, twoOneThreeSepState]
          · simp [twoOneThreeSepState, h0, h1, h2] at hr
    i5_dfvs := fun v hcyc => by
      have hE : (inducedSubgraph (twoOneThreeSepState.G_heap threeSlotCycTG)
          (fun x => ¬ twoOneThreeSepState.witnesses x)).edges = [] := by decide
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
    i6_prim_leaf_closure := fun _ _ _ _ _ _ hprim => by simp [threeSlotCycTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      have hty0 : ∀ o r, twoOneThreeSepState.heap o = some r → r.ty = 0 := by
        intro o r hr
        by_cases h0 : o = 0
        · subst h0; simp only [twoOneThreeSepState, ite_true, Option.some.injEq] at hr; subst hr; rfl
        · by_cases h1 : o = 1
          · subst h1; simp only [twoOneThreeSepState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; rfl
          · by_cases h2 : o = 2
            · subst h2; simp only [twoOneThreeSepState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr; subst hr; rfl
            · simp [twoOneThreeSepState, h0, h1, h2] at hr
      have _ := he
      rw [hty0 _ _ hru, hty0 _ _ hrv]
      exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }

/-- **Three-Distinct-Numbers (`2 / 1 / 3`) Separation Theorem
    (`theorem_13_two_one_three_separation`)** (Audit p. 4, P1·01(b)):
    On `σ := twoOneThreeSepState` over `threeSlotCycTG`:
    (i) `WF threeSlotCycTG σ`;
    (ii) **Persistent DFVS minimum size `= 2`**: every `W : List ObjId` with
        `IsDFVS (σ.G_heap threeSlotCycTG) (· ∈ W)` satisfies `0 ∈ W ∧ 1 ∈ W`
        (`W.Nodup → W.length ≥ 2`), tightly achieved by `W = [0, 1]` (`[0, 1].length = 2`);
    (iii) **Offline 1-round minimum seed count `= 1`**: singleton `{0}` (and `{1}`) has
        `cardIn = 1` and achieves exact white set `Γ = X = {0, 1}` (`cardIn = 2`), while `∅` fails;
    (iv) **Offline 1-round minimum scan domain `= 3`**: `minScanDomain` equals `{0, 1, 2}`
        (`cardIn = 3`), strictly exceeding the white-set cardinality `|X| = 2` (`3 > 2`)! -/
theorem theorem_13_two_one_three_separation :
    let σ := twoOneThreeSepState
    letI : DecidablePred (markGrayM threeSlotCycTG σ (fun x => x = 0)) := decPred _
    letI : DecidablePred (markGrayM threeSlotCycTG σ (fun x => x = 1)) := decPred _
    letI : DecidablePred (markGrayM threeSlotCycTG σ (fun _ => False)) := decPred _
    letI : DecidablePred (exactSourceGamma threeSlotCycTG σ) := decPred _
    letI : DecidablePred (minScanDomain threeSlotCycTG σ) := decPred _
    -- (i) Well-formedness
    WF threeSlotCycTG σ ∧
    -- (ii) Persistent DFVS minimum size = `2` (tightly achieved by `[0, 1]`)
    (∀ W : List ObjId, IsDFVS (σ.G_heap threeSlotCycTG) (fun x => x ∈ W) →
      (0 ∈ W ∧ 1 ∈ W) ∧ (W.Nodup → W.length ≥ 2)) ∧
    (IsDFVS (σ.G_heap threeSlotCycTG) (fun x => x ∈ ([0, 1] : List ObjId)) ∧
      ([0, 1] : List ObjId).length = 2) ∧
    -- (iii) Offline 1-round minimum seed count = `1` (`{0}` and `{1}` achieve exact `Γ = X = {0, 1}`, `∅` fails)
    cardIn σ.liveIds (fun x => x = 0) = 1 ∧
    (∀ v ∈ σ.liveIds, whiteGamma threeSlotCycTG σ (markGrayM threeSlotCycTG σ (fun x => x = 0)) v ↔
      exactSourceGamma threeSlotCycTG σ v) ∧
    cardIn σ.liveIds (fun x => x = 1) = 1 ∧
    (∀ v ∈ σ.liveIds, whiteGamma threeSlotCycTG σ (markGrayM threeSlotCycTG σ (fun x => x = 1)) v ↔
      exactSourceGamma threeSlotCycTG σ v) ∧
    (∀ v, exactSourceGamma threeSlotCycTG σ v ↔ v = 0 ∨ v = 1) ∧
    cardIn σ.liveIds (exactSourceGamma threeSlotCycTG σ) = 2 ∧
    (¬ ∀ v ∈ σ.liveIds, whiteGamma threeSlotCycTG σ (markGrayM threeSlotCycTG σ (fun _ => False)) v ↔
      exactSourceGamma threeSlotCycTG σ v) ∧
    -- (iv) Offline 1-round minimum scan domain = `3` (`{0, 1, 2}`), strictly exceeding `|X| = 2`
    (∀ v, minScanDomain threeSlotCycTG σ v ↔ v = 0 ∨ v = 1 ∨ v = 2) ∧
    cardIn σ.liveIds (minScanDomain threeSlotCycTG σ) = 3 ∧
    cardIn σ.liveIds (minScanDomain threeSlotCycTG σ) >
      cardIn σ.liveIds (exactSourceGamma threeSlotCycTG σ) := by
  intro σ
  letI : DecidablePred (markGrayM threeSlotCycTG σ (fun x => x = 0)) := decPred _
  letI : DecidablePred (markGrayM threeSlotCycTG σ (fun x => x = 1)) := decPred _
  letI : DecidablePred (markGrayM threeSlotCycTG σ (fun _ => False)) := decPred _
  letI : DecidablePred (exactSourceGamma threeSlotCycTG σ) := decPred _
  letI : DecidablePred (minScanDomain threeSlotCycTG σ) := decPred _
  letI : DecidablePred (SafeState.Unreachable threeSlotCycTG σ) := decPred _
  let GU := inducedSubgraph (σ.G_heap threeSlotCycTG) (SafeState.Unreachable threeSlotCycTG σ)
  have hwf : WF threeSlotCycTG σ := twoOneThreeSepState_wf
  have hcyc_iff : ∀ v, σ.isCycObj threeSlotCycTG v = true ↔ v = 0 ∨ v = 1 ∨ v = 2 := by
    intro v
    by_cases h0 : v = 0
    · subst h0; simp; decide
    · by_cases h1 : v = 1
      · subst h1; simp; decide
      · by_cases h2 : v = 2
        · subst h2; simp; decide
        · simp [SafeState.isCycObj, σ, twoOneThreeSepState, h0, h1, h2]
  have hreach_from_2 : ∀ a b, Reach (σ.G_heap threeSlotCycTG) a b → a = 2 → b = 2 := by
    intro a b hr
    induction hr with
    | refl => exact id
    | step hadj _ _ =>
      intro ha; subst ha
      obtain ⟨e, he, hsrc, _⟩ := hadj
      rw [twoOneThreeSepState_edges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> simp at hsrc
  have hU_iff : ∀ v, SafeState.Unreachable threeSlotCycTG σ v ↔ v = 0 ∨ v = 1 := by
    intro v
    constructor
    · intro ⟨harc, hnotr⟩
      have hl : v = 0 ∨ v = 1 ∨ v = 2 := by
        simpa [σ, twoOneThreeSepState] using SafeState.isArc_mem_liveIds harc
      rcases hl with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; exact hnotr ⟨by decide, 2, by decide, Reach.refl 2⟩
    · intro hv
      have hcy : σ.isCycObj threeSlotCycTG v = true :=
        (hcyc_iff v).mpr (hv.elim Or.inl (fun h => Or.inr (Or.inl h)))
      refine ⟨hwf.isCycObj_isArc hcy, fun ⟨_, r0, hr0, hwalk⟩ => ?_⟩
      have hr0_2 : r0 = 2 := by
        by_cases h2 : r0 = 2
        · exact h2
        · exfalso; simp [SafeState.rootSupp, σ, twoOneThreeSepState, h2] at hr0
      have hv2 := hreach_from_2 r0 v hwalk hr0_2
      rcases hv with rfl | rfl <;> cases hv2
  have hadj01 : Adj GU 0 1 :=
    ⟨⟨0, 0, 1⟩, mem_inducedSubgraph_edges.mpr
      ⟨by rw [twoOneThreeSepState_edges]; decide, (hU_iff 0).mpr (Or.inl rfl),
       (hU_iff 1).mpr (Or.inr rfl)⟩, rfl, rfl⟩
  have hadj10 : Adj GU 1 0 :=
    ⟨⟨1, 0, 0⟩, mem_inducedSubgraph_edges.mpr
      ⟨by rw [twoOneThreeSepState_edges]; decide, (hU_iff 1).mpr (Or.inr rfl),
       (hU_iff 0).mpr (Or.inl rfl)⟩, rfl, rfl⟩
  have hsame0 : ∀ v, SameSCC GU 0 v ↔ v = 0 ∨ v = 1 := by
    intro v
    constructor
    · rintro ⟨h0v, _⟩
      cases h0v with
      | refl => exact Or.inl rfl
      | step hadj hr =>
        have hlast : ∀ a b, Reach GU a b → a ∈ GU.verts → b ∈ GU.verts := by
          intro a b h ha
          induction h with | refl => exact ha | step hd _ ih => exact ih hd.dst_mem
        exact (hU_iff v).mp (mem_inducedSubgraph_verts.mp (hlast _ _ hr hadj.dst_mem)).2
    · rintro (rfl | rfl)
      · exact ⟨Reach.refl 0, Reach.refl 0⟩
      · exact ⟨Reach.single hadj01, Reach.single hadj10⟩
  have hsrc0 : InSourceSCC (σ.G_heap threeSlotCycTG) (SafeState.Unreachable threeSlotCycTG σ) 0 := by
    refine ⟨mem_inducedSubgraph_verts.mpr ⟨by decide, (hU_iff 0).mpr (Or.inl rfl)⟩, fun x hx0 => ?_⟩
    cases hx0 with
    | refl => exact Reach.refl 0
    | step hadj _ =>
      have hxU := (hU_iff x).mp (mem_inducedSubgraph_verts.mp hadj.src_mem).2
      exact ((hsame0 x).mpr hxU).1
  have hK01 : IsUnreachSourceSCC threeSlotCycTG σ (fun v => v = 0 ∨ v = 1) :=
    ⟨0, hsrc0, fun v => (hsame0 v).symm⟩
  have huniq_srcSCC : ∀ K, IsUnreachSourceSCC threeSlotCycTG σ K → ∀ v, K v ↔ v = 0 ∨ v = 1 := by
    intro K hK
    rcases unreachSourceSCC_eq_or_disjoint hK hK01 with heq | hdisj
    · exact heq
    · obtain ⟨u0, _, hu0K⟩ := (unreachSourceSCC_closed_all_incoming hwf hK).1
      have hu0U := ((unreachSourceSCC_closed_all_incoming hwf hK).2.1 u0 hu0K).2.1
      exact absurd ⟨hu0K, (hU_iff u0).mp hu0U⟩ (hdisj u0)
  -- (ii) Persistent DFVS minimum size = `2`
  have hdfvs_lb : ∀ W : List ObjId, IsDFVS (σ.G_heap threeSlotCycTG) (fun x => x ∈ W) →
      (0 ∈ W ∧ 1 ∈ W) ∧ (W.Nodup → W.length ≥ 2) := by
    intro W hW
    have h0 : 0 ∈ W := Classical.byContradiction fun hni => by
      have he : (⟨0, 1, 0⟩ : Edge ObjId SlotId) ∈
          (inducedSubgraph (σ.G_heap threeSlotCycTG) (fun x => x ∉ W)).edges :=
        mem_inducedSubgraph_edges.mpr ⟨by rw [twoOneThreeSepState_edges]; decide, hni, hni⟩
      exact hW 0 (ReachPlus.single ⟨⟨0, 1, 0⟩, he, rfl, rfl⟩)
    have h1 : 1 ∈ W := Classical.byContradiction fun hni => by
      have he : (⟨1, 1, 1⟩ : Edge ObjId SlotId) ∈
          (inducedSubgraph (σ.G_heap threeSlotCycTG) (fun x => x ∉ W)).edges :=
        mem_inducedSubgraph_edges.mpr ⟨by rw [twoOneThreeSepState_edges]; decide, hni, hni⟩
      exact hW 1 (ReachPlus.single ⟨⟨1, 1, 1⟩, he, rfl, rfl⟩)
    refine ⟨⟨h0, h1⟩, fun _ => ?_⟩
    have hle := nodup_length_le_of_subset_local (l₁ := ([0, 1] : List ObjId)) (l₂ := W)
      (by decide) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact h0
        · exact h1
    simpa using hle
  have hdfvs_tight : IsDFVS (σ.G_heap threeSlotCycTG) (fun x => x ∈ ([0, 1] : List ObjId)) ∧
      ([0, 1] : List ObjId).length = 2 := by
    refine ⟨fun v hcyc => ?_, rfl⟩
    have hE : (inducedSubgraph (σ.G_heap threeSlotCycTG)
        (fun x => x ∉ ([0, 1] : List ObjId))).edges = [] := by decide
    cases hcyc with
    | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
    | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
  -- (iii) Offline 1-round minimum seed count = `1`, white set `X = {0, 1}`
  have hcard0 : cardIn σ.liveIds (fun x => x = 0) = 1 := by decide
  have hcard1 : cardIn σ.liveIds (fun x => x = 1) = 1 := by decide
  have hexact0 : ∀ v ∈ σ.liveIds,
      whiteGamma threeSlotCycTG σ (markGrayM threeSlotCycTG σ (fun x => x = 0)) v ↔
      exactSourceGamma threeSlotCycTG σ v :=
    (theorem_12_exact_whiteGamma_iff_hits_every_sourceSCC hwf (Seeds := fun x => x = 0)
      (fun s hs => by subst hs; exact ⟨by decide, by decide⟩)).mpr
      (fun K hK => ⟨0, (huniq_srcSCC K hK 0).mpr (Or.inl rfl), rfl⟩)
  have hexact1 : ∀ v ∈ σ.liveIds,
      whiteGamma threeSlotCycTG σ (markGrayM threeSlotCycTG σ (fun x => x = 1)) v ↔
      exactSourceGamma threeSlotCycTG σ v :=
    (theorem_12_exact_whiteGamma_iff_hits_every_sourceSCC hwf (Seeds := fun x => x = 1)
      (fun s hs => by subst hs; exact ⟨by decide, by decide⟩)).mpr
      (fun K hK => ⟨1, (huniq_srcSCC K hK 1).mpr (Or.inr rfl), rfl⟩)
  have hX_iff : ∀ v, exactSourceGamma threeSlotCycTG σ v ↔ v = 0 ∨ v = 1 := by
    intro v
    constructor
    · intro ⟨hcy, hnotp⟩
      rcases (hcyc_iff v).mp hcy with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; exact hnotp ⟨2, ⟨by decide, Or.inl (by decide)⟩, Reach.refl 2⟩
    · intro hv
      letI : DecidablePred (fun x : ObjId => x = 0 ∨ x = 1) := inferInstance
      exact (unreachSourceSCC_every_vertex_on_cycle_and_in_C_and_X hwf hK01).2.2.1 v hv
  have hX_card : cardIn σ.liveIds (exactSourceGamma threeSlotCycTG σ) = 2 := by
    rw [cardIn_congr (fun x _ => hX_iff x)]
    decide
  have hempty_fails : ¬ ∀ v ∈ σ.liveIds,
      whiteGamma threeSlotCycTG σ (markGrayM threeSlotCycTG σ (fun _ => False)) v ↔
      exactSourceGamma threeSlotCycTG σ v := by
    intro h
    have hhits := (theorem_12_exact_whiteGamma_iff_hits_every_sourceSCC hwf (Seeds := fun _ => False)
      (fun _ hs => False.elim hs)).mp h
    obtain ⟨_, _, hfalse⟩ := hhits (fun v => v = 0 ∨ v = 1) hK01
    exact hfalse
  -- (iv) Offline 1-round minimum scan domain = `3` (`{0, 1, 2}` > `|X| = 2`)
  have hminScan_iff : ∀ v, minScanDomain threeSlotCycTG σ v ↔ v = 0 ∨ v = 1 ∨ v = 2 := by
    intro v
    constructor
    · rintro ⟨K, hK, u, huK, huv⟩
      have hu_cyc : σ.isCycObj threeSlotCycTG u = true :=
        (hcyc_iff u).mpr (((huniq_srcSCC K hK u).mp huK).elim Or.inl (fun h => Or.inr (Or.inl h)))
      have hv_cyc : σ.isCycObj threeSlotCycTG v = true :=
        markGrayM_subset_cyc (Seeds := fun x => x = u) ⟨u, rfl, hu_cyc, huv⟩
      exact (hcyc_iff v).mp hv_cyc
    · rintro (rfl | rfl | rfl)
      · exact ⟨fun x => x = 0 ∨ x = 1, hK01, 0, Or.inl rfl, Reach.refl 0⟩
      · exact ⟨fun x => x = 0 ∨ x = 1, hK01, 1, Or.inr rfl, Reach.refl 1⟩
      · have he12 : (⟨1, 2, 2⟩ : Edge ObjId SlotId) ∈ (σ.G_cyc threeSlotCycTG).edges :=
          mem_G_cyc_edges_iff.mpr
            ⟨by rw [twoOneThreeSepState_edges]; decide, by decide, by decide⟩
        exact ⟨fun x => x = 0 ∨ x = 1, hK01, 1, Or.inr rfl, Reach.single ⟨⟨1, 2, 2⟩, he12, rfl, rfl⟩⟩
  have hminScan_card : cardIn σ.liveIds (minScanDomain threeSlotCycTG σ) = 3 := by
    rw [cardIn_congr (fun x _ => hminScan_iff x)]
    decide
  exact ⟨hwf, hdfvs_lb, hdfvs_tight, hcard0, hexact0, hcard1, hexact1, hX_iff, hX_card,
    hempty_fails, hminScan_iff, hminScan_card, by omega⟩

end StageFix3ACompletenessTheorems

/-! ## 5.13 Stage Fix-5A — First-Round Persistent-DFVS Scan Lower-Bound Lemma & Two-Cycle `(n + 1)` Separation (Audit p. 3) -/

section StageFix5AScanLowerBound

/-! ### 5.13.1 Pure-Graph Definitions (`Z`, `Q`, `M(W)`) & General First-Round Scan Lower-Bound Lemma -/

theorem reach_src_mem_of_dst_mem {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {H : MultiGraph α ι} {u v : α} (hr : Reach H u v) (hv : v ∈ H.verts) : u ∈ H.verts := by
  cases hr with
  | refl => exact hv
  | step hadj _ => exact hadj.src_mem

theorem reach_dst_mem_of_src_mem {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {H : MultiGraph α ι} {u v : α} (hr : Reach H u v) (hu : u ∈ H.verts) : v ∈ H.verts := by
  induction hr with
  | refl => exact hu
  | step hadj _ ih => exact ih hadj.dst_mem

/-- Vertices of `H` lying on at least one directed cycle of `H` (`Z := {v ∈ V(H) | v ->^+_H v}`). -/
def OnDirectedCycle {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (H : MultiGraph α ι) (v : α) : Prop :=
  Cyclic H v

/-- Forward reachability closure `Q := Reach_H(Z)` of all cycle-bearing vertices in `H`. -/
def cycleClosure {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (H : MultiGraph α ι) (v : α) : Prop :=
  ReachSet H (OnDirectedCycle H) v

/-- Forward BFS scan domain `M(W) := Reach_H(W)` from witness set `W` inside `H`. -/
def scanDomain {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (H : MultiGraph α ι) (W : α → Prop) (v : α) : Prop :=
  ReachSet H W v

theorem onDirectedCycle_mem_verts {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {H : MultiGraph α ι} {v : α} (hv : OnDirectedCycle H v) : v ∈ H.verts :=
  hv.src_mem

theorem onDirectedCycle_iff_exists_simpleCycle {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {H : MultiGraph α ι} {v : α} :
    OnDirectedCycle H v ↔ ∃ Cyc : SimpleCycle H, v ∈ Cyc.verts :=
  ⟨exists_simpleCycle_through_of_cyclic, fun ⟨Cyc, hv⟩ => Cyc.all_cyclic hv⟩

theorem onDirectedCycle_subset_cycleClosure {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {H : MultiGraph α ι} {z : α} (hz : OnDirectedCycle H z) : cycleClosure H z :=
  ⟨hz.src_mem, z, hz, Reach.refl z⟩

theorem isDFVS_onDirectedCycle {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (H : MultiGraph α ι) [DecidablePred (OnDirectedCycle H)] :
    IsDFVS H (OnDirectedCycle H) := by
  rw [isDFVS_iff_hits_all_simpleCycles]
  intro Cyc
  have hv0 : Cyc.verts[0]'Cyc.length_pos ∈ Cyc.verts := List.getElem_mem Cyc.length_pos
  exact ⟨Cyc.verts[0]'Cyc.length_pos, hv0, Cyc.all_cyclic hv0⟩

/-- **Theorem A (Pure-Graph Form on any finite directed multigraph `H`, hence any `G[C]`)** (Audit p. 3):
    Let `Z := OnDirectedCycle H` and `Q := cycleClosure H = Reach_H(Z)`. Then:
    1. For EVERY DFVS `W ⊆ V(H)` of `H`, `Z ⊆ M(W)`, `Q ⊆ M(W)`, and exactness holds iff `W ⊆ Q`:
       `M(W) = Q ↔ W ⊆ Q`;
    2. `Z` itself is a valid DFVS `Z ⊆ V(H)` with `Z ⊆ Q` and `M(Z) = Q`, and every cycle-supported
       DFVS `W ⊆ Z` achieves `M(W) = Q`;
    3. Exact intersection tightness across all DFVSs `W ⊆ V(H)`: `⋂_{W} M(W) = Q`. -/
theorem theorem_scan_lower_bound_graph {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (H : MultiGraph α ι) :
    -- (1) Lower bound & exactness criterion for every DFVS `W ⊆ V(H)`
    (∀ (W : α → Prop) [DecidablePred W],
      (∀ w, W w → w ∈ H.verts) →
      IsDFVS H W →
      (∀ z, OnDirectedCycle H z → scanDomain H W z) ∧
      (∀ v, cycleClosure H v → scanDomain H W v) ∧
      ((∀ v, scanDomain H W v ↔ cycleClosure H v) ↔ (∀ w, W w → cycleClosure H w))) ∧
    -- (2) Attainability by `Z` and by any cycle-supported DFVS `W ⊆ Z`
    (letI : DecidablePred (OnDirectedCycle H) := decPred _
     (∀ z, OnDirectedCycle H z → z ∈ H.verts) ∧
     IsDFVS H (OnDirectedCycle H) ∧
     (∀ z, OnDirectedCycle H z → cycleClosure H z) ∧
     (∀ v, scanDomain H (OnDirectedCycle H) v ↔ cycleClosure H v)) ∧
    (∀ (W : α → Prop) [DecidablePred W],
      IsDFVS H W →
      (∀ w, W w → OnDirectedCycle H w) →
      ∀ v, scanDomain H W v ↔ cycleClosure H v) ∧
    -- (3) Exact intersection tightness: `⋂_{W ⊆ V(H), IsDFVS H W} M(W) = Q`
    (∀ v, (∀ (W : α → Prop) [DecidablePred W],
        (∀ w, W w → w ∈ H.verts) → IsDFVS H W → scanDomain H W v) ↔
      cycleClosure H v) := by
  have hZ_sub_M : ∀ (W : α → Prop) [DecidablePred W], IsDFVS H W →
      ∀ z, OnDirectedCycle H z → scanDomain H W z := by
    intro W _ hW z hz
    obtain ⟨Cyc, hzC⟩ := exists_simpleCycle_through_of_cyclic hz
    obtain ⟨w, hwC, hwW⟩ := (isDFVS_iff_hits_all_simpleCycles H W).mp hW Cyc
    exact ⟨hz.src_mem, w, hwW, (Cyc.reachPlus_all hwC hzC).toReach⟩
  have hQ_sub_M : ∀ (W : α → Prop) [DecidablePred W], IsDFVS H W →
      ∀ v, cycleClosure H v → scanDomain H W v := by
    intro W _ hW v ⟨hv_mem, z, hz, hzv⟩
    obtain ⟨_, w, hwW, hwz⟩ := hZ_sub_M W hW z hz
    exact ⟨hv_mem, w, hwW, hwz.trans hzv⟩
  have hexact : ∀ (W : α → Prop) [DecidablePred W],
      (∀ w, W w → w ∈ H.verts) → IsDFVS H W →
      ((∀ v, scanDomain H W v ↔ cycleClosure H v) ↔ (∀ w, W w → cycleClosure H w)) := by
    intro W _ hW_sub hW
    constructor
    · intro heq w hw
      exact (heq w).mp ⟨hW_sub w hw, w, hw, Reach.refl w⟩
    · intro hWQ v
      constructor
      · rintro ⟨hv_mem, w, hw, hwv⟩
        obtain ⟨_, z, hz, hzw⟩ := hWQ w hw
        exact ⟨hv_mem, z, hz, hzw.trans hwv⟩
      · exact hQ_sub_M W hW v
  letI : DecidablePred (OnDirectedCycle H) := decPred _
  have hZ_verts : ∀ z, OnDirectedCycle H z → z ∈ H.verts := fun _ hz => hz.src_mem
  have hZ_dfvs : IsDFVS H (OnDirectedCycle H) := isDFVS_onDirectedCycle H
  have hZ_sub_Q : ∀ z, OnDirectedCycle H z → cycleClosure H z :=
    fun _ hz => onDirectedCycle_subset_cycleClosure hz
  have hZ_exact : ∀ v, scanDomain H (OnDirectedCycle H) v ↔ cycleClosure H v :=
    (hexact (OnDirectedCycle H) hZ_verts hZ_dfvs).mpr hZ_sub_Q
  refine ⟨fun W _ hW_sub hW => ⟨hZ_sub_M W hW, hQ_sub_M W hW, hexact W hW_sub hW⟩,
    ⟨hZ_verts, hZ_dfvs, hZ_sub_Q, hZ_exact⟩,
    fun W _ hW hWZ => (hexact W (fun w hw => (hWZ w hw).src_mem) hW).mpr
      (fun w hw => hZ_sub_Q w (hWZ w hw)),
    fun v => ⟨fun hall => (hZ_exact v).mp (hall (OnDirectedCycle H) hZ_verts hZ_dfvs),
      fun hvQ W _ _ hW => hQ_sub_M W hW v hvQ⟩⟩

/-- Induced-subgraph specialization of `theorem_scan_lower_bound_graph` on `G[C] = inducedSubgraph G C`. -/
theorem theorem_scan_lower_bound_induced {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (G : MultiGraph α ι) (C : α → Prop) [DecidablePred C] :
    let GC := inducedSubgraph G C
    (∀ (W : α → Prop) [DecidablePred W],
      (∀ w, W w → w ∈ GC.verts) →
      IsDFVS GC W →
      (∀ z, OnDirectedCycle GC z → scanDomain GC W z) ∧
      (∀ v, cycleClosure GC v → scanDomain GC W v) ∧
      ((∀ v, scanDomain GC W v ↔ cycleClosure GC v) ↔ (∀ w, W w → cycleClosure GC w))) ∧
    (letI : DecidablePred (OnDirectedCycle GC) := decPred _
     (∀ z, OnDirectedCycle GC z → z ∈ GC.verts) ∧
     IsDFVS GC (OnDirectedCycle GC) ∧
     (∀ z, OnDirectedCycle GC z → cycleClosure GC z) ∧
     (∀ v, scanDomain GC (OnDirectedCycle GC) v ↔ cycleClosure GC v)) ∧
    (∀ (W : α → Prop) [DecidablePred W],
      IsDFVS GC W →
      (∀ w, W w → OnDirectedCycle GC w) →
      ∀ v, scanDomain GC W v ↔ cycleClosure GC v) ∧
    (∀ v, (∀ (W : α → Prop) [DecidablePred W],
        (∀ w, W w → w ∈ GC.verts) → IsDFVS GC W → scanDomain GC W v) ↔
      cycleClosure GC v) :=
  theorem_scan_lower_bound_graph (inducedSubgraph G C)

/-! ### 5.13.2 Heap-State Definitions (`cycZ`, `Q_cyc`) & Theorem A on `G_cyc(σ)` -/

/-- Cycle-bearing subset `Z := {v ∈ V_cyc(σ) | v lies on a directed cycle in G_cyc(σ)}`. -/
def cycZ (TG : TypeGraph) (σ : SafeState) (v : ObjId) : Prop :=
  OnDirectedCycle (σ.G_cyc TG) v

/-- Forward reachability closure `Q := Reach_{G_cyc(σ)}(Z)` inside `G_cyc(σ)`. -/
def Q_cyc (TG : TypeGraph) (σ : SafeState) (v : ObjId) : Prop :=
  cycleClosure (σ.G_cyc TG) v

theorem markGrayM_iff_scanDomain_G_cyc {TG : TypeGraph} {σ : SafeState}
    {Seeds : ObjId → Prop} {v : ObjId} :
    markGrayM TG σ Seeds v ↔ scanDomain (σ.G_cyc TG) Seeds v := by
  constructor
  · rintro ⟨s, hs, hscyc, hr⟩
    have hs_mem : s ∈ (σ.G_cyc TG).verts := mem_G_cyc_verts_iff.mpr hscyc
    exact ⟨reach_dst_mem_of_src_mem hr hs_mem, s, hs, hr⟩
  · rintro ⟨hv_mem, s, hs, hr⟩
    have hs_mem : s ∈ (σ.G_cyc TG).verts := reach_src_mem_of_dst_mem hr hv_mem
    exact ⟨s, hs, mem_G_cyc_verts_iff.mp hs_mem, hr⟩

theorem isDFVS_G_heap_iff_G_cyc {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {W : ObjId → Prop} [DecidablePred W] :
    IsDFVS (σ.G_heap TG) W ↔ IsDFVS (σ.G_cyc TG) W := by
  rw [isDFVS_iff_hits_all_simpleCycles, isDFVS_iff_hits_all_simpleCycles]
  constructor
  · intro h C
    exact h (C.mapSubgraph (inducedSubgraph_isSubgraph (σ.G_heap TG) _).2)
  · intro h C
    have hcyc : ∀ v ∈ C.verts, σ.isCycObj TG v = true := fun v hv =>
      ((lemma_2_0_cycle_homogeneity hwf C).1 v hv).1
    exact h (C.toInduced (X := fun o => σ.isCycObj TG o = true) hcyc)

/-- Every unreachable source SCC `K` lies inside `Z`, hence `M_min ⊆ Q = Reach_{G_cyc}(Z)`. -/
theorem minScanDomain_subset_Q_cyc {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {v : ObjId} (hv : minScanDomain TG σ v) : Q_cyc TG σ v := by
  obtain ⟨K, hK, u, huK, hreach_uv⟩ := hv
  letI : DecidablePred K := decPred K
  have ⟨hK_cyc_in, hK_isCyc, _, _⟩ :=
    unreachSourceSCC_every_vertex_on_cycle_and_in_C_and_X hwf hK
  have huZ : cycZ TG σ u :=
    (hK_cyc_in u huK).mono fun e he => by
      have ⟨he0, hsK, hdK⟩ := mem_inducedSubgraph_edges.mp he
      exact mem_G_cyc_edges_iff.mpr ⟨he0, hK_isCyc e.src hsK, hK_isCyc e.dst hdK⟩
  exact ⟨reach_dst_mem_of_src_mem hreach_uv (mem_G_cyc_verts_iff.mpr (hK_isCyc u huK)),
    u, huZ, hreach_uv⟩

/-- **Theorem A — First-Round Persistent-DFVS Scan Lower-Bound Lemma (`theorem_scan_lower_bound_state`)**
    (Audit p. 3, *"首轮扫描下界引理"*):
    For any well-formed state `WF TG σ`:
    1. **Lower-bound chain & exactness criterion**: for every persistent DFVS `W ⊆ C` of `G[C]`:
       `M_min ⊆ Q ⊆ M(W) = Reach_{G[C]}(W)` (both set-theoretically and in `cardIn σ.liveIds` / `card (σ.G_cyc TG)`),
       and `M(W) = Q ↔ W ⊆ Q`;
    2. **Attainability**: `Z = cycZ TG σ` is a valid DFVS (`Z ⊆ C`, `IsDFVS G_cyc Z`, `Z ⊆ Q`) achieving
       `M(Z) = Q`, and every cycle-supported DFVS `W ⊆ Z` achieves `M(W) = Q`;
    3. **Intersection tightness**: `⋂_{W ⊆ C, IsDFVS G[C] W} M(W) = Q`;
    4. **Algorithm 1 Round-0 specialization**: draining `σ.witnesses` (`fullDrain = true`, `P_extra = ∅`)
       scans `M_0 = markGrayM TG σ (roundSeeds TG σ true (fun _ => False))` satisfying
       `M_min ⊆ Q ⊆ M_0`, with `M_0 = Q ↔ σ.witnesses ⊆ Q`. -/
theorem theorem_scan_lower_bound_state {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    [DecidablePred (minScanDomain TG σ)] [DecidablePred (Q_cyc TG σ)] :
    -- (1) Lower-bound chain, cardinality bounds, and exactness criterion for every DFVS `W ⊆ C`
    (∀ (W : ObjId → Prop) [DecidablePred W] [DecidablePred (markGrayM TG σ W)],
      (∀ w, W w → σ.isCycObj TG w = true) →
      IsDFVS (σ.G_cyc TG) W →
      (∀ v, minScanDomain TG σ v → Q_cyc TG σ v) ∧
      (∀ v, Q_cyc TG σ v → markGrayM TG σ W v) ∧
      (∀ v, minScanDomain TG σ v → markGrayM TG σ W v) ∧
      (cardIn σ.liveIds (minScanDomain TG σ) ≤ cardIn σ.liveIds (Q_cyc TG σ) ∧
       cardIn σ.liveIds (Q_cyc TG σ) ≤ cardIn σ.liveIds (markGrayM TG σ W)) ∧
      (card (σ.G_cyc TG) (minScanDomain TG σ) ≤ card (σ.G_cyc TG) (Q_cyc TG σ) ∧
       card (σ.G_cyc TG) (Q_cyc TG σ) ≤ card (σ.G_cyc TG) (markGrayM TG σ W)) ∧
      ((∀ v, markGrayM TG σ W v ↔ Q_cyc TG σ v) ↔ (∀ w, W w → Q_cyc TG σ w))) ∧
    -- (2) Attainability by `Z = cycZ TG σ` and any cycle-supported DFVS `W ⊆ Z`
    (letI : DecidablePred (cycZ TG σ) := decPred _
     (∀ z, cycZ TG σ z → σ.isCycObj TG z = true) ∧
     IsDFVS (σ.G_cyc TG) (cycZ TG σ) ∧
     (∀ z, cycZ TG σ z → Q_cyc TG σ z) ∧
     (∀ v, markGrayM TG σ (cycZ TG σ) v ↔ Q_cyc TG σ v)) ∧
    (∀ (W : ObjId → Prop) [DecidablePred W],
      IsDFVS (σ.G_cyc TG) W →
      (∀ w, W w → cycZ TG σ w) →
      ∀ v, markGrayM TG σ W v ↔ Q_cyc TG σ v) ∧
    -- (3) Exact intersection tightness across all DFVSs `W ⊆ C`: `⋂_{W} M(W) = Q`
    (∀ v, (∀ (W : ObjId → Prop) [DecidablePred W],
        (∀ w, W w → σ.isCycObj TG w = true) → IsDFVS (σ.G_cyc TG) W → markGrayM TG σ W v) ↔
      Q_cyc TG σ v) ∧
    -- (4) Algorithm 1 Round-0 specialization (`fullDrain = true`, `P_extra = ∅`)
    (let M0 := markGrayM TG σ (roundSeeds TG σ true (fun _ => False))
     (∀ v, M0 v ↔ markGrayM TG σ σ.witnesses v) ∧
     (∀ v, minScanDomain TG σ v → Q_cyc TG σ v) ∧
     (∀ v, Q_cyc TG σ v → M0 v) ∧
     ((∀ v, M0 v ↔ Q_cyc TG σ v) ↔ (∀ w, σ.witnesses w → Q_cyc TG σ w))) := by
  obtain ⟨hG_dfvs, hG_Z, hG_cycSup, hG_inter⟩ := theorem_scan_lower_bound_graph (σ.G_cyc TG)
  have h1 :
      ∀ (W : ObjId → Prop) [DecidablePred W] [DecidablePred (markGrayM TG σ W)],
        (∀ w, W w → σ.isCycObj TG w = true) →
        IsDFVS (σ.G_cyc TG) W →
        (∀ v, minScanDomain TG σ v → Q_cyc TG σ v) ∧
        (∀ v, Q_cyc TG σ v → markGrayM TG σ W v) ∧
        (∀ v, minScanDomain TG σ v → markGrayM TG σ W v) ∧
        (cardIn σ.liveIds (minScanDomain TG σ) ≤ cardIn σ.liveIds (Q_cyc TG σ) ∧
         cardIn σ.liveIds (Q_cyc TG σ) ≤ cardIn σ.liveIds (markGrayM TG σ W)) ∧
        (card (σ.G_cyc TG) (minScanDomain TG σ) ≤ card (σ.G_cyc TG) (Q_cyc TG σ) ∧
         card (σ.G_cyc TG) (Q_cyc TG σ) ≤ card (σ.G_cyc TG) (markGrayM TG σ W)) ∧
        ((∀ v, markGrayM TG σ W v ↔ Q_cyc TG σ v) ↔ (∀ w, W w → Q_cyc TG σ w)) := by
    intro W _ _ hW_sub hW_dfvs
    have hW_verts : ∀ w, W w → w ∈ (σ.G_cyc TG).verts :=
      fun w hw => mem_G_cyc_verts_iff.mpr (hW_sub w hw)
    obtain ⟨_, hQ_sub_scan, hexact_scan⟩ := hG_dfvs W hW_verts hW_dfvs
    have hMmin_Q : ∀ v, minScanDomain TG σ v → Q_cyc TG σ v :=
      fun _ hv => minScanDomain_subset_Q_cyc hwf hv
    have hQ_M : ∀ v, Q_cyc TG σ v → markGrayM TG σ W v :=
      fun v hv => markGrayM_iff_scanDomain_G_cyc.mpr (hQ_sub_scan v hv)
    have hMmin_M : ∀ v, minScanDomain TG σ v → markGrayM TG σ W v :=
      fun v hv => hQ_M v (hMmin_Q v hv)
    have hexact : (∀ v, markGrayM TG σ W v ↔ Q_cyc TG σ v) ↔ (∀ w, W w → Q_cyc TG σ w) := by
      have heq_iff : (∀ v, markGrayM TG σ W v ↔ Q_cyc TG σ v) ↔
          (∀ v, scanDomain (σ.G_cyc TG) W v ↔ cycleClosure (σ.G_cyc TG) v) :=
        ⟨fun h v => markGrayM_iff_scanDomain_G_cyc.symm.trans (h v),
         fun h v => markGrayM_iff_scanDomain_G_cyc.trans (h v)⟩
      exact heq_iff.trans hexact_scan
    exact ⟨hMmin_Q, hQ_M, hMmin_M,
      ⟨cardIn_mono fun x _ hx => hMmin_Q x hx, cardIn_mono fun x _ hx => hQ_M x hx⟩,
      ⟨cardIn_mono fun x _ hx => hMmin_Q x hx, cardIn_mono fun x _ hx => hQ_M x hx⟩,
      hexact⟩
  have h2 :
      letI : DecidablePred (cycZ TG σ) := decPred _
      (∀ z, cycZ TG σ z → σ.isCycObj TG z = true) ∧
      IsDFVS (σ.G_cyc TG) (cycZ TG σ) ∧
      (∀ z, cycZ TG σ z → Q_cyc TG σ z) ∧
      (∀ v, markGrayM TG σ (cycZ TG σ) v ↔ Q_cyc TG σ v) := by
    letI : DecidablePred (cycZ TG σ) := decPred _
    obtain ⟨hZ_verts, hZ_dfvs, hZ_Q, hZ_scan⟩ := hG_Z
    exact ⟨fun z hz => mem_G_cyc_verts_iff.mp (hZ_verts z hz),
      hZ_dfvs,
      hZ_Q,
      fun v => markGrayM_iff_scanDomain_G_cyc.trans (hZ_scan v)⟩
  have h2_sup : ∀ (W : ObjId → Prop) [DecidablePred W],
      IsDFVS (σ.G_cyc TG) W →
      (∀ w, W w → cycZ TG σ w) →
      ∀ v, markGrayM TG σ W v ↔ Q_cyc TG σ v :=
    fun W _ hW hWZ v => markGrayM_iff_scanDomain_G_cyc.trans (hG_cycSup W hW hWZ v)
  have h3 : ∀ v, (∀ (W : ObjId → Prop) [DecidablePred W],
      (∀ w, W w → σ.isCycObj TG w = true) → IsDFVS (σ.G_cyc TG) W → markGrayM TG σ W v) ↔
      Q_cyc TG σ v := by
    intro v
    constructor
    · intro hall
      exact (hG_inter v).mp fun W _ hW_verts hW =>
        markGrayM_iff_scanDomain_G_cyc.mp (hall W (fun w hw => mem_G_cyc_verts_iff.mp (hW_verts w hw)) hW)
    · intro hvQ W _ hW_sub hW
      exact markGrayM_iff_scanDomain_G_cyc.mpr
        ((hG_inter v).mpr hvQ W (fun w hw => mem_G_cyc_verts_iff.mpr (hW_sub w hw)) hW)
  have h4 :
      let M0 := markGrayM TG σ (roundSeeds TG σ true (fun _ => False))
      (∀ v, M0 v ↔ markGrayM TG σ σ.witnesses v) ∧
      (∀ v, minScanDomain TG σ v → Q_cyc TG σ v) ∧
      (∀ v, Q_cyc TG σ v → M0 v) ∧
      ((∀ v, M0 v ↔ Q_cyc TG σ v) ↔ (∀ w, σ.witnesses w → Q_cyc TG σ w)) := by
    have hM0_iff : ∀ v,
        markGrayM TG σ (roundSeeds TG σ true (fun _ => False)) v ↔
        markGrayM TG σ σ.witnesses v := by
      intro v
      constructor
      · rintro ⟨s, hs, hscyc, hr⟩
        have hsw : σ.witnesses s := by simpa [roundSeeds, roundW0] using hs
        exact ⟨s, hsw, hscyc, hr⟩
      · rintro ⟨s, hsw, hscyc, hr⟩
        exact ⟨s, by simp [roundSeeds, roundW0, hsw], hscyc, hr⟩
    letI : DecidablePred (markGrayM TG σ σ.witnesses) := decPred _
    have hW_dfvs : IsDFVS (σ.G_cyc TG) σ.witnesses := (isDFVS_G_heap_iff_G_cyc hwf).mp hwf.i5_dfvs
    obtain ⟨hMmin_Q, hQ_Mw, _, _, _, hexact_w⟩ := h1 σ.witnesses hwf.i4_subset_cyc hW_dfvs
    refine ⟨hM0_iff, hMmin_Q, fun v hv => (hM0_iff v).mpr (hQ_Mw v hv), ?_⟩
    exact ⟨fun h => hexact_w.mp (fun v => (hM0_iff v).symm.trans (h v)),
      fun h v => (hM0_iff v).trans (hexact_w.mpr h v)⟩
  exact ⟨h1, h2, h2_sup, h3, h4⟩

/-! ### 5.13.3 Theorem B — Parametric Two-Cycle `(n + 1)` Scan-Domain Separation Family (`n ≥ 1`, Audit p. 3) -/

/-- Minimal 1-slot cycle-capable `TypeGraph`: single cycle-capable type `0` with strong slot `[0]`
    and `vTop = 0`, reusing `threeSlotCycGraph`. -/
def oneSlotCycTG : TypeGraph where
  graph := threeSlotCycGraph
  vTop := 0
  vTop_mem := by decide
  universal_fanout := fun u hu => by
    simp only [threeSlotCycGraph, List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu
    exact ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩
  isPrimLeaf := fun _ => false
  primDepth := fun _ => 0
  isLeaf := fun _ => false
  strongSlots := fun t => if t = 0 then [0] else []
  strongSlots_nodup := fun t => by by_cases ht : t = 0 <;> simp [ht]
  prim_zero_no_slots := fun _ hprim _ => by cases hprim
  alpha := fun _ => 0
  alpha_mem := fun _ _ => by decide
  alpha_vTop := rfl
  superClass := fun _ => none
  superClass_non_prim := fun _ _ h => by cases h
  subtype_edge := fun _ _ h => by cases h
  sccId := fun _ => SCC_ID_UNIVERSAL
  isCyclicScc := fun _ => true
  scc_universal := rfl
  isCyclic_universal := rfl
  scc_spec := fun u hu v hv => by
    simp only [threeSlotCycGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    subst hu; subst hv
    exact ⟨fun _ => ⟨Reach.refl 0, Reach.refl 0⟩, fun _ => rfl⟩
  isCyclic_spec := fun u hu => by
    simp only [threeSlotCycGraph, List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu
    exact ⟨fun _ => ReachPlus.single ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, fun _ => rfl⟩
  prim_implies_leaf := fun _ h => by cases h
  leaf_no_cyclic_reach := fun _ hl _ => by cases hl
  leaf_reach_closed := fun _ _ hl _ _ _ => by cases hl

/-- Successor map for the two-cycle family on `{0, 1, …, n}` (`n ≥ 1`):
    `0 → 0` (left unrooted self-loop) and `1 → 2 → ⋯ → n → 1` (right rooted `n`-cycle). -/
def twoCycleNext (n : Nat) (o : Nat) : Nat :=
  if o = 0 then 0
  else if o < n then o + 1
  else 1

/-- Predecessor map (inverse of `twoCycleNext` on `{0, 1, …, n}` for `n ≥ 1`). -/
def twoCyclePrev (n : Nat) (o : Nat) : Nat :=
  if o = 0 then 0
  else if o = 1 then n
  else o - 1

private theorem twoCycleNext_lt {n : Nat} (hn : n ≥ 1) {o : Nat} (ho : o < n + 1) :
    twoCycleNext n o < n + 1 := by
  unfold twoCycleNext
  split
  · omega
  · split <;> omega

private theorem twoCyclePrev_lt {n : Nat} (hn : n ≥ 1) {o : Nat} (ho : o < n + 1) :
    twoCyclePrev n o < n + 1 := by
  unfold twoCyclePrev
  split
  · omega
  · split <;> omega

private theorem twoCycleNext_eq_iff {n : Nat} (hn : n ≥ 1) {u o : Nat}
    (hu : u < n + 1) (ho : o < n + 1) :
    twoCycleNext n u = o ↔ u = twoCyclePrev n o := by
  unfold twoCycleNext twoCyclePrev
  split
  · split
    · constructor <;> intro _ <;> omega
    · split <;> constructor <;> intro _ <;> omega
  · split <;> split
    · constructor <;> intro _ <;> omega
    · split <;> constructor <;> intro _ <;> omega
    · constructor <;> intro _ <;> omega
    · split <;> constructor <;> intro _ <;> omega

/-- Parametric two-cycle `(n + 1)` scan-domain separation state on `oneSlotCycTG` (`n ≥ 1`):
    - Left component: unrooted self-loop `0 → 0`, `roots 0 = 0`, `rc 0 = 1` (unique unreachable source SCC);
    - Right component: rooted `n`-cycle `1 → 2 → ⋯ → n → 1` (`1 → 1` when `n = 1`),
      `roots 1 = 1`, `rc 1 = 2`, `roots i = 0` and `rc i = 1` for `2 ≤ i ≤ n`;
    - Minimal persistent DFVS witness set `sOld = [0, 1]` (`τ_DFVS = 2`). -/
def twoCycleScanSepState (n : Nat) (_hn : n ≥ 1) : SafeState where
  liveIds := List.range (n + 1)
  liveIds_nodup := List.nodup_range
  heap := fun o =>
    if o < n + 1 then
      some ⟨0, if o = 1 then 2 else 1, false,
        fun s => if s = 0 then some (Val.ptr (twoCycleNext n o)) else none,
        false, decide (o = 0 ∨ o = 1)⟩
    else none
  heap_dom := fun o => by
    by_cases h : o < n + 1 <;> simp [h, List.mem_range]
  roots := fun o => if o = 1 then 1 else 0
  weakIds := []
  weakIds_nodup := List.nodup_nil
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := []
  sNew_nodup := List.nodup_nil
  sOld := [0, 1]
  sOld_nodup := by decide
  allocCtr := 0

private theorem twoCycleScanSepState_objStrongEdges (n : Nat) (hn : n ≥ 1)
    (u : ObjId) (hu : u < n + 1) :
    SafeState.objStrongEdges oneSlotCycTG (twoCycleScanSepState n hn) u =
      [⟨u, 0, twoCycleNext n u⟩] := by
  have hnext : twoCycleNext n u < n + 1 := twoCycleNext_lt hn hu
  simp [SafeState.objStrongEdges, twoCycleScanSepState, oneSlotCycTG, hu, hnext, List.mem_range]

private theorem twoCycleScanSepState_mem_edges_iff (n : Nat) (hn : n ≥ 1)
    (e : Edge ObjId SlotId) :
    e ∈ ((twoCycleScanSepState n hn).G_heap oneSlotCycTG).edges ↔
      e.src < n + 1 ∧ e.slot = 0 ∧ e.dst = twoCycleNext n e.src := by
  change e ∈ SafeState.heapEdges oneSlotCycTG (twoCycleScanSepState n hn) ↔ _
  rw [SafeState.mem_heapEdges_iff]
  constructor
  · rintro ⟨r, hr, hslot, hval, _⟩
    by_cases hlt : e.src < n + 1
    · simp only [twoCycleScanSepState, hlt, ite_true, Option.some.injEq] at hr
      subst hr
      have hs0 : e.slot = 0 := by simpa [oneSlotCycTG] using hslot
      simp only [hs0, ite_true, Option.some.injEq, Val.ptr.injEq] at hval
      exact ⟨hlt, hs0, hval.symm⟩
    · simp [twoCycleScanSepState, hlt] at hr
  · rintro ⟨hlt, hs0, hdst⟩
    have hnext : twoCycleNext n e.src < n + 1 := twoCycleNext_lt hn hlt
    refine ⟨⟨0, if e.src = 1 then 2 else 1, false,
        fun s => if s = 0 then some (Val.ptr (twoCycleNext n e.src)) else none,
        false, decide (e.src = 0 ∨ e.src = 1)⟩,
      by simp [twoCycleScanSepState, hlt],
      by dsimp; rw [hs0]; decide,
      by simp [hs0, hdst],
      by simp [twoCycleScanSepState, List.mem_range, hdst, hnext]⟩

private theorem twoCycleScanSepState_inDeg (n : Nat) (hn : n ≥ 1) (o : ObjId) (ho : o < n + 1) :
    inDeg ((twoCycleScanSepState n hn).G_heap oneSlotCycTG) o = 1 := by
  have hflat : ∀ (L : List Nat), (∀ u ∈ L, u < n + 1) →
      ((L.flatMap (SafeState.objStrongEdges oneSlotCycTG (twoCycleScanSepState n hn))).filter
        (fun e => decide (e.dst = o))).length =
      (L.filter (fun u => decide (twoCycleNext n u = o))).length := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons u rest ih =>
      intro hlt
      have hu : u < n + 1 := hlt u (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, x < n + 1 := fun x hx => hlt x (List.mem_cons_of_mem u hx)
      rw [List.flatMap_cons, twoCycleScanSepState_objStrongEdges n hn u hu, List.filter_append,
        List.length_append, ih hrest]
      simp only [List.filter_cons, List.filter_nil]
      cases decide (twoCycleNext n u = o) <;> simp <;> omega
  unfold inDeg
  change (((List.range (n + 1)).flatMap
    (SafeState.objStrongEdges oneSlotCycTG (twoCycleScanSepState n hn))).filter
      (fun e => decide (e.dst = o))).length = 1
  rw [hflat (List.range (n + 1)) (fun u hu => List.mem_range.mp hu)]
  have hcongr : cardIn (List.range (n + 1)) (fun u => twoCycleNext n u = o) =
      cardIn (List.range (n + 1)) (fun u => u = twoCyclePrev n o) :=
    cardIn_congr fun u hu => twoCycleNext_eq_iff hn (List.mem_range.mp hu) ho
  change cardIn (List.range (n + 1)) (fun u => twoCycleNext n u = o) = 1
  rw [hcongr]
  exact cardIn_singleton List.nodup_range (List.mem_range.mpr (twoCyclePrev_lt hn ho))

theorem twoCycleScanSepState_wf (n : Nat) (hn : n ≥ 1) :
    WF oneSlotCycTG (twoCycleScanSepState n hn) := by
  exact {
    slots_dom := fun o r hr s => by
      by_cases ho : o < n + 1
      · simp only [twoCycleScanSepState, ho, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp [oneSlotCycTG]
        · simp [oneSlotCycTG, hs0]
      · simp [twoCycleScanSepState, ho] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases ho : o < n + 1
      · simp only [twoCycleScanSepState, ho, ite_true, Option.some.injEq] at hr; subst hr
        have hin := twoCycleScanSepState_inDeg n hn o ho
        by_cases ho1 : o = 1
        · subst ho1
          change (if (1 : ObjId) = 1 then 2 else 1) =
            inDeg ((twoCycleScanSepState n hn).G_heap oneSlotCycTG) 1 + (if (1 : ObjId) = 1 then 1 else 0)
          simp [hin]
        · change (if o = 1 then 2 else 1) =
            inDeg ((twoCycleScanSepState n hn).G_heap oneSlotCycTG) o + (if o = 1 then 1 else 0)
          simp [ho1, hin]
      · simp [twoCycleScanSepState, ho] at hr
    i1_immortal := fun o r hr himm => by
      by_cases ho : o < n + 1
      · simp only [twoCycleScanSepState, ho, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · simp [twoCycleScanSepState, ho] at hr
    i2_live_pos := fun o r hr => by
      by_cases ho : o < n + 1
      · simp only [twoCycleScanSepState, ho, ite_true, Option.some.injEq] at hr; subst hr
        dsimp; split <;> omega
      · simp [twoCycleScanSepState, ho] at hr
    i3_root_closure := fun o ho => by
      by_cases h1 : o = 1
      · subst h1; simp [twoCycleScanSepState, List.mem_range]; omega
      · simp [twoCycleScanSepState, h1] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases ho : o < n + 1
      · simp only [twoCycleScanSepState, ho, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0
          simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval
          have hnext : twoCycleNext n o < n + 1 := twoCycleNext_lt hn ho
          simp [twoCycleScanSepState, List.mem_range, hnext]
        · simp [hs0] at hval
      · simp [twoCycleScanSepState, ho] at hr
    i3_weak_closure := fun _ _ h => by simp [twoCycleScanSepState] at h
    i3_weak_unique := fun o r hr => by
      by_cases ho : o < n + 1
      · simp only [twoCycleScanSepState, ho, ite_true, Option.some.injEq] at hr; subst hr
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · simp [twoCycleScanSepState, ho] at hr
    i4_disjoint := fun _ ⟨h, _⟩ => by cases h
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h
      · cases h
      · simp only [twoCycleScanSepState, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · have hlt : (0 : Nat) < n + 1 := by omega
          simp [SafeState.isCycObj, twoCycleScanSepState, hlt]; decide
        · have hlt : (1 : Nat) < n + 1 := by omega
          simp [SafeState.isCycObj, twoCycleScanSepState, hlt]; decide
    i4_header_bit := fun o r hr => by
      by_cases ho : o < n + 1
      · simp only [twoCycleScanSepState, ho, ite_true, Option.some.injEq] at hr; subst hr
        simp [SafeState.witnesses, twoCycleScanSepState]
      · simp [twoCycleScanSepState, ho] at hr
    i5_dfvs := fun v hcyc => by
      have hinc : ∀ e ∈ (inducedSubgraph ((twoCycleScanSepState n hn).G_heap oneSlotCycTG)
          (fun x => ¬ (twoCycleScanSepState n hn).witnesses x)).edges, e.src < e.dst := by
        intro e he
        have ⟨he0, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
        have ⟨_, _, hdst⟩ := (twoCycleScanSepState_mem_edges_iff n hn e).mp he0
        have hs0 : e.src ≠ 0 := fun h => hns (Or.inr (by rw [h]; simp [twoCycleScanSepState]))
        have hs1 : e.src ≠ 1 := fun h => hns (Or.inr (by rw [h]; simp [twoCycleScanSepState]))
        have hd1 : e.dst ≠ 1 := fun h => hnd (Or.inr (by rw [h]; simp [twoCycleScanSepState]))
        unfold twoCycleNext at hdst
        simp only [hs0, ite_false] at hdst
        by_cases hsn : e.src < n
        · simp only [hsn, ite_true] at hdst
          rw [hdst]
          exact Nat.lt_succ_self e.src
        · simp only [hsn, ite_false] at hdst; exact absurd hdst hd1
      have hlt_rp : ∀ {a b}, ReachPlus (inducedSubgraph ((twoCycleScanSepState n hn).G_heap oneSlotCycTG)
          (fun x => ¬ (twoCycleScanSepState n hn).witnesses x)) a b → a < b := by
        intro a b hr
        induction hr with
        | single hadj =>
          obtain ⟨e, he, rfl, rfl⟩ := hadj
          exact hinc e he
        | step hadj _ ih =>
          obtain ⟨e, he, rfl, rfl⟩ := hadj
          exact Nat.lt_trans (hinc e he) ih
      exact Nat.lt_irrefl v (hlt_rp hcyc)
    i6_prim_leaf_closure := fun _ _ _ _ _ _ hprim => by simp [oneSlotCycTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      have hlt := ((twoCycleScanSepState_mem_edges_iff n hn e).mp he).1
      have hdst_lt : e.dst < n + 1 :=
        List.mem_range.mp (((twoCycleScanSepState n hn).G_heap oneSlotCycTG).edges_valid e he).2
      simp only [twoCycleScanSepState, hlt, hdst_lt, ite_true, Option.some.injEq] at hru hrv
      subst hru; subst hrv
      exact ⟨by dsimp; decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }

/-- **Theorem B — Parametric Two-Cycle `(n + 1)` Scan-Domain Separation Theorem
    (`theorem_scan_domain_two_cycle_separation`)** (Audit p. 3):
    For EVERY `n ≥ 1`, on `σ := twoCycleScanSepState n hn` over `oneSlotCycTG`:
    1. `WF oneSlotCycTG σ`;
    2. `|C| = |Z| = |Q| = n + 1` with `Z = Q = C`;
    3. Minimum persistent DFVS cardinality is **`τ_DFVS(G[C]) = τ_DFVS(G_heap) = 2`**
       (every DFVS must hit `0` and at least one vertex `w ∈ {1, …, n}`, tightly achieved by `{0, 1}`);
    4. Unique unreachable source SCC is `{0}`, offline 1-round minimum scan domain is `M_min = {0}`
       (`|M_min| = 1`), tightly achieved with exact white set `Γ({0}) = X = {0}` by singleton seed `{0}`;
    5. For **EVERY** valid persistent DFVS `W ⊆ C` of `G[C]`, `M(W) = Q = C` has cardinality
       **`|M(W)| = n + 1 = (n + 1) * |M_min|`**! -/
theorem theorem_scan_domain_two_cycle_separation (n : Nat) (hn : n ≥ 1) :
    let σ := twoCycleScanSepState n hn
    letI : DecidablePred (cycZ oneSlotCycTG σ) := decPred _
    letI : DecidablePred (Q_cyc oneSlotCycTG σ) := decPred _
    letI : DecidablePred (minScanDomain oneSlotCycTG σ) := decPred _
    letI : DecidablePred (exactSourceGamma oneSlotCycTG σ) := decPred _
    letI : DecidablePred (markGrayM oneSlotCycTG σ (fun x => x = 0)) := decPred _
    -- (1) Well-formedness
    WF oneSlotCycTG σ ∧
    -- (2) `|C| = |Z| = |Q| = n + 1` with `Z = Q = C`
    (∀ v, σ.isCycObj oneSlotCycTG v = true ↔ v < n + 1) ∧
    cardIn σ.liveIds (fun v => σ.isCycObj oneSlotCycTG v = true) = n + 1 ∧
    (∀ v, cycZ oneSlotCycTG σ v ↔ v < n + 1) ∧
    cardIn σ.liveIds (cycZ oneSlotCycTG σ) = n + 1 ∧
    (∀ v, Q_cyc oneSlotCycTG σ v ↔ v < n + 1) ∧
    cardIn σ.liveIds (Q_cyc oneSlotCycTG σ) = n + 1 ∧
    -- (3) Persistent DFVS minimum cardinality `τ_DFVS(G[C]) = τ_DFVS(G_heap) = 2`
    (∀ (W : ObjId → Prop) [DecidablePred W], IsDFVS (σ.G_cyc oneSlotCycTG) W →
      W 0 ∧ (∃ w, 1 ≤ w ∧ w ≤ n ∧ W w) ∧ 2 ≤ card (σ.G_cyc oneSlotCycTG) W) ∧
    tauDFVS (σ.G_cyc oneSlotCycTG) = 2 ∧
    tauDFVS (σ.G_heap oneSlotCycTG) = 2 ∧
    -- (4) Offline 1-round minimum scan domain `M_min = {0}` (`|M_min| = 1`), exact seed `{0}`
    (∀ v, minScanDomain oneSlotCycTG σ v ↔ v = 0) ∧
    cardIn σ.liveIds (minScanDomain oneSlotCycTG σ) = 1 ∧
    (∀ v, exactSourceGamma oneSlotCycTG σ v ↔ v = 0) ∧
    (∀ v ∈ σ.liveIds,
      whiteGamma oneSlotCycTG σ (markGrayM oneSlotCycTG σ (fun x => x = 0)) v ↔
      exactSourceGamma oneSlotCycTG σ v) ∧
    (∀ v, markGrayM oneSlotCycTG σ (fun x => x = 0) v ↔ minScanDomain oneSlotCycTG σ v) ∧
    -- (5) Universal `(n + 1)` scan-domain separation for EVERY persistent DFVS `W ⊆ C`
    (∀ (W : ObjId → Prop) [DecidablePred W] [DecidablePred (markGrayM oneSlotCycTG σ W)],
      (∀ w, W w → σ.isCycObj oneSlotCycTG w = true) →
      IsDFVS (σ.G_cyc oneSlotCycTG) W →
      (∀ v, markGrayM oneSlotCycTG σ W v ↔ Q_cyc oneSlotCycTG σ v) ∧
      (∀ v, markGrayM oneSlotCycTG σ W v ↔ v < n + 1) ∧
      cardIn σ.liveIds (markGrayM oneSlotCycTG σ W) = n + 1 ∧
      cardIn σ.liveIds (markGrayM oneSlotCycTG σ W) =
        (n + 1) * cardIn σ.liveIds (minScanDomain oneSlotCycTG σ)) := by
  intro σ
  letI : DecidablePred (cycZ oneSlotCycTG σ) := decPred _
  letI : DecidablePred (Q_cyc oneSlotCycTG σ) := decPred _
  letI : DecidablePred (minScanDomain oneSlotCycTG σ) := decPred _
  letI : DecidablePred (exactSourceGamma oneSlotCycTG σ) := decPred _
  letI : DecidablePred (markGrayM oneSlotCycTG σ (fun x => x = 0)) := decPred _
  letI : DecidablePred (SafeState.Unreachable oneSlotCycTG σ) := decPred _
  have hwf : WF oneSlotCycTG σ := twoCycleScanSepState_wf n hn
  let G_cyc := σ.G_cyc oneSlotCycTG
  have hcyc_iff : ∀ (v : Nat), σ.isCycObj oneSlotCycTG v = true ↔ v < n + 1 := by
    intro v
    by_cases hv : v < n + 1
    · simp [SafeState.isCycObj, σ, twoCycleScanSepState, hv]; decide
    · simp [SafeState.isCycObj, σ, twoCycleScanSepState, hv]
  have hGcyc_verts : G_cyc.verts = List.range (n + 1) := by
    change (List.range (n + 1)).filter (fun o => decide (σ.isCycObj oneSlotCycTG o = true)) =
      List.range (n + 1)
    exact List.filter_eq_self.mpr fun x hx =>
      decide_eq_true_eq.mpr ((hcyc_iff x).mpr (List.mem_range.mp hx))
  have hGcyc_edges_iff : ∀ e, e ∈ G_cyc.edges ↔
      e.src < n + 1 ∧ e.slot = 0 ∧ e.dst = twoCycleNext n e.src := by
    intro e
    rw [mem_G_cyc_edges_iff, twoCycleScanSepState_mem_edges_iff n hn]
    constructor
    · exact fun h => h.1
    · rintro ⟨hlt, hs0, hdst⟩
      have hdst_lt : e.dst < n + 1 := by rw [hdst]; exact twoCycleNext_lt hn hlt
      exact ⟨⟨hlt, hs0, hdst⟩, (hcyc_iff e.src).mpr hlt, (hcyc_iff e.dst).mpr hdst_lt⟩
  have hcard_range_lt : cardIn (List.range (n + 1)) (fun x => x < n + 1) = n + 1 := by
    have hfilt : (List.range (n + 1)).filter (fun x => decide (x < n + 1)) = List.range (n + 1) :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true_eq.mpr (List.mem_range.mp hx)
    unfold cardIn
    rw [hfilt, List.length_range]
  have hC_card : cardIn σ.liveIds (fun v => σ.isCycObj oneSlotCycTG v = true) = n + 1 := by
    rw [cardIn_congr fun x _ => hcyc_iff x]
    exact hcard_range_lt
  -- Reachability isolation of left component `{0}` and right component `{1, …, n}`
  have hreach_from_0 : ∀ a b, Reach (σ.G_heap oneSlotCycTG) a b → a = 0 → b = 0 := by
    intro a b hr
    induction hr with
    | refl => exact id
    | step hadj _ ih =>
      intro ha; subst ha
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      have ⟨_, _, hed⟩ := (twoCycleScanSepState_mem_edges_iff n hn e).mp he
      rw [hsrc] at hed
      simp [twoCycleNext] at hed
      exact ih (hdst.symm.trans hed)
  have hreach_from_right : ∀ (a b : Nat), Reach (σ.G_heap oneSlotCycTG) a b →
      (1 ≤ a ∧ a ≤ n) → 1 ≤ b ∧ b ≤ n := by
    intro a b hr
    induction hr with
    | refl => exact id
    | @step x y _ hadj _ ih =>
      intro ⟨hx1, hxn⟩
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      have ⟨_, _, hed⟩ := (twoCycleScanSepState_mem_edges_iff n hn e).mp he
      rw [hsrc] at hed
      apply ih
      have hy : (y : Nat) = twoCycleNext n x := hdst.symm.trans hed
      change 1 ≤ (y : Nat) ∧ (y : Nat) ≤ n
      rw [hy]
      unfold twoCycleNext
      split
      · omega
      · split <;> omega
  -- Explicit cyclic walks in `G_cyc`
  have hstep_cyc : ∀ (i : Nat), i < n + 1 → Adj G_cyc i (twoCycleNext n i) := fun i hi =>
    ⟨⟨i, 0, twoCycleNext n i⟩, (hGcyc_edges_iff _).mpr ⟨hi, rfl, rfl⟩, rfl, rfl⟩
  have h0_cyc : Cyclic G_cyc 0 := by
    have h := hstep_cyc 0 (by omega)
    simp [twoCycleNext] at h
    exact ReachPlus.single h
  have hright_add : ∀ (k a : Nat), 1 ≤ a → a + k ≤ n → Reach G_cyc a (a + k) := by
    intro k
    induction k with
    | zero => intro a _ _; exact Reach.refl a
    | succ k ih =>
      intro a ha hle
      have hadj := hstep_cyc (a + k) (by omega)
      have hnext_eq : twoCycleNext n (a + k) = a + (k + 1) := by
        unfold twoCycleNext
        have hne0 : a + k ≠ 0 := by omega
        have hlt : a + k < n := by omega
        simp only [hne0, hlt, ite_false, ite_true]
        omega
      rw [hnext_eq] at hadj
      exact (ih a ha (by omega)).trans (Reach.single hadj)
  have hadj_wrap : Adj G_cyc n 1 := by
    have h := hstep_cyc n (by omega)
    have hnext_n : twoCycleNext n n = 1 := by
      unfold twoCycleNext
      have hne0 : n ≠ 0 := by omega
      simp [hne0]
    rwa [hnext_n] at h
  have hright_reachPlus : ∀ (u v : Nat), 1 ≤ u → u ≤ n → 1 ≤ v → v ≤ n → ReachPlus G_cyc u v := by
    intro u v hu1 hun hv1 hvn
    have h_un : Reach G_cyc u n := by
      have h := hright_add (n - u) u hu1 (by omega)
      rwa [show u + (n - u) = n by omega] at h
    have h_1v : Reach G_cyc 1 v := by
      have h := hright_add (v - 1) 1 (by omega) (by omega)
      rwa [show 1 + (v - 1) = v by omega] at h
    exact h_un.trans_reachPlus (ReachPlus.of_adj_reach hadj_wrap h_1v)
  have hZ_iff : ∀ (v : Nat), cycZ oneSlotCycTG σ v ↔ v < n + 1 := by
    intro v
    constructor
    · intro hv
      exact (hcyc_iff v).mp (mem_G_cyc_verts_iff.mp hv.src_mem)
    · intro hv
      by_cases hv0 : v = 0
      · subst hv0; exact h0_cyc
      · exact hright_reachPlus v v (by omega) (by omega) (by omega) (by omega)
  have hZ_card : cardIn σ.liveIds (cycZ oneSlotCycTG σ) = n + 1 := by
    rw [cardIn_congr fun x _ => hZ_iff x]
    exact hcard_range_lt
  have hQ_iff : ∀ (v : Nat), Q_cyc oneSlotCycTG σ v ↔ v < n + 1 := by
    intro v
    constructor
    · rintro ⟨hv_mem, _, _, _⟩
      exact (hcyc_iff v).mp (mem_G_cyc_verts_iff.mp hv_mem)
    · intro hv
      exact onDirectedCycle_subset_cycleClosure ((hZ_iff v).mpr hv)
  have hQ_card : cardIn σ.liveIds (Q_cyc oneSlotCycTG σ) = n + 1 := by
    rw [cardIn_congr fun x _ => hQ_iff x]
    exact hcard_range_lt
  -- Root reachability, `U(σ) = {0}`, unique unreachable source SCC `{0}`, and `M_min = {0}`
  have hReach_iff : ∀ (v : Nat), SafeState.Reach_heap oneSlotCycTG σ v ↔ 1 ≤ v ∧ v ≤ n := by
    intro v
    constructor
    · rintro ⟨_, r0, hr0, hr⟩
      have hr0_1 : r0 = 1 := by
        by_cases h1 : r0 = 1
        · exact h1
        · exfalso; simp [SafeState.rootSupp, σ, twoCycleScanSepState, h1] at hr0
      subst hr0_1
      exact hreach_from_right 1 v hr ⟨by omega, by omega⟩
    · rintro ⟨hv1, hvn⟩
      refine ⟨List.mem_range.mpr (by omega), 1, by simp [SafeState.rootSupp, σ, twoCycleScanSepState], ?_⟩
      exact (hright_reachPlus 1 v (by omega) (by omega) hv1 hvn).toReach.mono
        (inducedSubgraph_isSubgraph (σ.G_heap oneSlotCycTG) _).2
  have hU_iff : ∀ (v : Nat), SafeState.Unreachable oneSlotCycTG σ v ↔ v = 0 := by
    intro v
    constructor
    · rintro ⟨harc, hnr⟩
      have hlt : v < n + 1 := List.mem_range.mp (SafeState.isArc_mem_liveIds harc)
      by_cases hv0 : v = 0
      · exact hv0
      · exfalso; exact hnr ((hReach_iff v).mpr ⟨by omega, by omega⟩)
    · rintro rfl
      refine ⟨hwf.isCycObj_isArc ((hcyc_iff 0).mpr (by omega)), fun hr => ?_⟩
      have ⟨h1, _⟩ := (hReach_iff 0).mp hr
      omega
  have hsrc0 : InSourceSCC (σ.G_heap oneSlotCycTG) (SafeState.Unreachable oneSlotCycTG σ) 0 := by
    refine ⟨mem_inducedSubgraph_verts.mpr ⟨List.mem_range.mpr (by omega), (hU_iff 0).mpr rfl⟩,
      fun x hx0 => ?_⟩
    cases hx0 with
    | refl => exact Reach.refl 0
    | step hadj _ =>
      have hx0' : x = 0 := (hU_iff x).mp (mem_inducedSubgraph_verts.mp hadj.src_mem).2
      subst hx0'
      exact Reach.refl 0
  have hK0 : IsUnreachSourceSCC oneSlotCycTG σ (fun v => v = 0) := by
    refine ⟨0, hsrc0, fun v => ?_⟩
    constructor
    · rintro rfl; exact ⟨Reach.refl 0, Reach.refl 0⟩
    · rintro ⟨h0v, _⟩
      exact hreach_from_0 0 v (h0v.mono (inducedSubgraph_isSubgraph (σ.G_heap oneSlotCycTG) _).2) rfl
  have huniq_srcSCC : ∀ K, IsUnreachSourceSCC oneSlotCycTG σ K → ∀ v, K v ↔ v = 0 := by
    intro K hK
    rcases unreachSourceSCC_eq_or_disjoint hK hK0 with heq | hdisj
    · exact heq
    · obtain ⟨u0, _, hu0K⟩ := (unreachSourceSCC_closed_all_incoming hwf hK).1
      have hu0U := ((unreachSourceSCC_closed_all_incoming hwf hK).2.1 u0 hu0K).2.1
      exact absurd ⟨hu0K, (hU_iff u0).mp hu0U⟩ (hdisj u0)
  have hminScan_iff : ∀ (v : Nat), minScanDomain oneSlotCycTG σ v ↔ v = 0 := by
    intro v
    constructor
    · rintro ⟨K, hK, u, huK, huv⟩
      have hu0 : u = 0 := (huniq_srcSCC K hK u).mp huK
      subst hu0
      exact hreach_from_0 0 v (huv.mono (inducedSubgraph_isSubgraph (σ.G_heap oneSlotCycTG) _).2) rfl
    · rintro rfl
      exact ⟨fun x => x = 0, hK0, 0, rfl, Reach.refl 0⟩
  have hminScan_card : cardIn σ.liveIds (minScanDomain oneSlotCycTG σ) = 1 := by
    rw [cardIn_congr fun x _ => hminScan_iff x]
    exact cardIn_singleton List.nodup_range (List.mem_range.mpr (by omega))
  have hX_iff : ∀ (v : Nat), exactSourceGamma oneSlotCycTG σ v ↔ v = 0 := by
    intro v
    constructor
    · rintro ⟨hcy, hnotp⟩
      have hlt : v < n + 1 := (hcyc_iff v).mp hcy
      by_cases hv0 : v = 0
      · exact hv0
      · exfalso
        have hanch1 : cycExternalAnchors oneSlotCycTG σ 1 :=
          ⟨(hcyc_iff 1).mpr (by omega), Or.inl (by simp [σ, twoCycleScanSepState])⟩
        exact hnotp ⟨1, hanch1, (hright_reachPlus 1 v (by omega) (by omega) (by omega) (by omega)).toReach⟩
    · rintro rfl
      letI : DecidablePred (fun x : ObjId => x = 0) := inferInstance
      exact (unreachSourceSCC_every_vertex_on_cycle_and_in_C_and_X hwf hK0).2.2.1 0 rfl
  have hexact0 : ∀ v ∈ σ.liveIds,
      whiteGamma oneSlotCycTG σ (markGrayM oneSlotCycTG σ (fun x => x = 0)) v ↔
      exactSourceGamma oneSlotCycTG σ v :=
    (theorem_12_exact_whiteGamma_iff_hits_every_sourceSCC hwf (Seeds := fun x => x = 0)
      (fun s hs => by subst hs; exact ⟨List.mem_range.mpr (by omega), (hcyc_iff 0).mpr (by omega)⟩)).mpr
      (fun K hK => ⟨0, (huniq_srcSCC K hK 0).mpr rfl, rfl⟩)
  have hM0_eq_minScan : ∀ v, markGrayM oneSlotCycTG σ (fun x => x = 0) v ↔
      minScanDomain oneSlotCycTG σ v := by
    intro v
    constructor
    · rintro ⟨s, rfl, _, hr⟩
      have hv0 : v = 0 :=
        hreach_from_0 0 v (hr.mono (inducedSubgraph_isSubgraph (σ.G_heap oneSlotCycTG) _).2) rfl
      exact (hminScan_iff v).mpr hv0
    · intro hv
      have hv0 : v = 0 := (hminScan_iff v).mp hv
      subst hv0
      exact seed_mem_markGrayM rfl ((hcyc_iff 0).mpr (by omega))
  -- Persistent DFVS lower bound and exact `τ_DFVS = 2`
  have hdfvs_hits : ∀ (W : ObjId → Prop) [DecidablePred W], IsDFVS G_cyc W →
      W 0 ∧ (∃ w, 1 ≤ w ∧ w ≤ n ∧ W w) ∧ 2 ≤ card G_cyc W := by
    intro W _ hW
    have hW0 : W 0 := Classical.byContradiction fun h0 => by
      have he0 : (⟨0, 0, 0⟩ : Edge ObjId SlotId) ∈
          (inducedSubgraph G_cyc (fun x => ¬ W x)).edges :=
        mem_inducedSubgraph_edges.mpr
          ⟨(hGcyc_edges_iff _).mpr ⟨show (0 : Nat) < n + 1 by omega, rfl, by simp [twoCycleNext]⟩, h0, h0⟩
      exact hW 0 (ReachPlus.single ⟨⟨0, 0, 0⟩, he0, rfl, rfl⟩)
    have hWright : ∃ (w : Nat), 1 ≤ w ∧ w ≤ n ∧ W w := Classical.byContradiction fun hno => by
      have hnotW : ∀ (x : Nat), 1 ≤ x → x ≤ n → ¬ W x := fun x h1 hn' hWx => hno ⟨x, h1, hn', hWx⟩
      have hlift : ∀ {a b : Nat}, ReachPlus G_cyc a b → (1 ≤ a ∧ a ≤ n) →
          ReachPlus (inducedSubgraph G_cyc (fun x => ¬ W x)) a b := by
        intro a b hr
        induction hr with
        | single hadj =>
          intro ha
          obtain ⟨e, he, rfl, rfl⟩ := hadj
          have hb : 1 ≤ e.dst ∧ e.dst ≤ n :=
            hreach_from_right e.src e.dst (Reach.single ⟨e, (mem_G_cyc_edges_iff.mp he).1, rfl, rfl⟩) ha
          exact ReachPlus.single
            ⟨e, mem_inducedSubgraph_edges.mpr ⟨he, hnotW _ ha.1 ha.2, hnotW _ hb.1 hb.2⟩, rfl, rfl⟩
        | step hadj _ ih =>
          intro ha
          obtain ⟨e, he, rfl, rfl⟩ := hadj
          have hb : 1 ≤ e.dst ∧ e.dst ≤ n :=
            hreach_from_right e.src e.dst (Reach.single ⟨e, (mem_G_cyc_edges_iff.mp he).1, rfl, rfl⟩) ha
          exact ReachPlus.step
            ⟨e, mem_inducedSubgraph_edges.mpr ⟨he, hnotW _ ha.1 ha.2, hnotW _ hb.1 hb.2⟩, rfl, rfl⟩
            (ih hb)
      exact hW 1 (hlift (hright_reachPlus 1 1 (by omega) (by omega) (by omega) (by omega)) ⟨by omega, by omega⟩)
    obtain ⟨w, hw1, hwn, hWw⟩ := hWright
    have hcard_ge2 : 2 ≤ card G_cyc W :=
      cardIn_ge_two_of_disjoint_hits
        (P₁ := fun x => x = 0) (P₂ := fun x => 1 ≤ x ∧ x ≤ n) (W := W)
        (fun x _ ⟨hx0, hx1, _⟩ => by omega)
        ⟨0, by rw [hGcyc_verts]; exact List.mem_range.mpr (by omega), rfl, hW0⟩
        ⟨w, by rw [hGcyc_verts]; exact List.mem_range.mpr (by omega), ⟨hw1, hwn⟩, hWw⟩
    exact ⟨hW0, ⟨w, hw1, hwn, hWw⟩, hcard_ge2⟩
  have hcard_wit : card G_cyc σ.witnesses = 2 := by
    unfold card
    rw [hGcyc_verts]
    have hcongr : cardIn (List.range (n + 1)) σ.witnesses =
        cardIn (List.range (n + 1)) (fun x => x = 0 ∨ x = 1) :=
      cardIn_congr fun x _ => by simp [SafeState.witnesses, σ, twoCycleScanSepState]
    rw [hcongr, cardIn_union_disjoint (fun x _ ⟨h0, h1⟩ => by omega),
      cardIn_singleton List.nodup_range (List.mem_range.mpr (by omega)),
      cardIn_singleton List.nodup_range (List.mem_range.mpr (by omega))]
  have htau_cyc : tauDFVS G_cyc = 2 :=
    tauDFVS_eq_of_bounds
      (fun W _ hW => (hdfvs_hits W hW).2.2)
      ⟨σ.witnesses, inferInstance, (isDFVS_G_heap_iff_G_cyc hwf).mp hwf.i5_dfvs, hcard_wit⟩
  have htau_heap : tauDFVS (σ.G_heap oneSlotCycTG) = 2 :=
    tauDFVS_eq_of_bounds
      (fun W _ hW => by
        have h := (hdfvs_hits W ((isDFVS_G_heap_iff_G_cyc hwf).mp hW)).2.2
        unfold card at h ⊢
        rw [hGcyc_verts] at h
        exact h)
      ⟨σ.witnesses, inferInstance, hwf.i5_dfvs, by
        unfold card at hcard_wit ⊢
        rw [hGcyc_verts] at hcard_wit
        exact hcard_wit⟩
  -- Universal `(n + 1)` scan-domain separation for EVERY persistent DFVS `W ⊆ C`
  have hsep_all :
      ∀ (W : ObjId → Prop) [DecidablePred W] [DecidablePred (markGrayM oneSlotCycTG σ W)],
        (∀ w, W w → σ.isCycObj oneSlotCycTG w = true) →
        IsDFVS G_cyc W →
        (∀ v, markGrayM oneSlotCycTG σ W v ↔ Q_cyc oneSlotCycTG σ v) ∧
        (∀ v, markGrayM oneSlotCycTG σ W v ↔ v < n + 1) ∧
        cardIn σ.liveIds (markGrayM oneSlotCycTG σ W) = n + 1 ∧
        cardIn σ.liveIds (markGrayM oneSlotCycTG σ W) =
          (n + 1) * cardIn σ.liveIds (minScanDomain oneSlotCycTG σ) := by
    intro W _ _ hW_sub hW_dfvs
    obtain ⟨_, _, _, _, _, hexact⟩ := (theorem_scan_lower_bound_state hwf).1 W hW_sub hW_dfvs
    have hW_sub_Q : ∀ w, W w → Q_cyc oneSlotCycTG σ w :=
      fun w hw => (hQ_iff w).mpr ((hcyc_iff w).mp (hW_sub w hw))
    have hMW_eq_Q : ∀ v, markGrayM oneSlotCycTG σ W v ↔ Q_cyc oneSlotCycTG σ v :=
      hexact.mpr hW_sub_Q
    have hMW_iff : ∀ v, markGrayM oneSlotCycTG σ W v ↔ v < n + 1 :=
      fun v => (hMW_eq_Q v).trans (hQ_iff v)
    have hMW_card : cardIn σ.liveIds (markGrayM oneSlotCycTG σ W) = n + 1 := by
      rw [cardIn_congr fun x _ => hMW_iff x]
      exact hcard_range_lt
    exact ⟨hMW_eq_Q, hMW_iff, hMW_card, by rw [hMW_card, hminScan_card, Nat.mul_one]⟩
  exact ⟨hwf, hcyc_iff, hC_card, hZ_iff, hZ_card, hQ_iff, hQ_card, hdfvs_hits, htau_cyc, htau_heap,
    hminScan_iff, hminScan_card, hX_iff, hexact0, hM0_eq_minScan, hsep_all⟩

/-- **Concrete `n = 3` Audit p. 3 Corollary (`theorem_scan_domain_two_cycle_separation_n3`)**:
    Instantiates `theorem_scan_domain_two_cycle_separation` at `n = 3` (matching Audit p. 3's
    `{a} + {b, c, d}` 4-vertex diagram):
    - `|C| = |Z| = |Q| = 4`;
    - `τ_DFVS(G[C]) = 2`;
    - `|M_min| = 1` (offline exact seed `{0}`);
    - For EVERY persistent DFVS `W ⊆ C`, `|M(W)| = 4 = 4 * |M_min|`. -/
theorem theorem_scan_domain_two_cycle_separation_n3 :
    let σ := twoCycleScanSepState 3 (by decide)
    letI : DecidablePred (cycZ oneSlotCycTG σ) := decPred _
    letI : DecidablePred (Q_cyc oneSlotCycTG σ) := decPred _
    letI : DecidablePred (minScanDomain oneSlotCycTG σ) := decPred _
    WF oneSlotCycTG σ ∧
    cardIn σ.liveIds (fun v => σ.isCycObj oneSlotCycTG v = true) = 4 ∧
    cardIn σ.liveIds (cycZ oneSlotCycTG σ) = 4 ∧
    cardIn σ.liveIds (Q_cyc oneSlotCycTG σ) = 4 ∧
    tauDFVS (σ.G_cyc oneSlotCycTG) = 2 ∧
    cardIn σ.liveIds (minScanDomain oneSlotCycTG σ) = 1 ∧
    (∀ (W : ObjId → Prop) [DecidablePred W] [DecidablePred (markGrayM oneSlotCycTG σ W)],
      (∀ w, W w → σ.isCycObj oneSlotCycTG w = true) →
      IsDFVS (σ.G_cyc oneSlotCycTG) W →
      cardIn σ.liveIds (markGrayM oneSlotCycTG σ W) = 4 ∧
      cardIn σ.liveIds (markGrayM oneSlotCycTG σ W) =
        4 * cardIn σ.liveIds (minScanDomain oneSlotCycTG σ)) := by
  obtain ⟨hwf, _, hC, _, hZ, _, hQ, _, htau, _, _, hMmin, _, _, _, hsep⟩ :=
    theorem_scan_domain_two_cycle_separation 3 (by decide)
  exact ⟨hwf, hC, hZ, hQ, htau, hMmin, fun W _ _ hW_sub hW_dfvs =>
    let ⟨_, _, hcard, hratio⟩ := hsep W hW_sub hW_dfvs
    ⟨hcard, hratio⟩⟩

end StageFix5AScanLowerBound


/-! ## 5.14 Stage Fix-7B — Total-Allocation Byte Backstop (`--sscc-total-alloc-backstop=<B_bytes>`),
    Request-Boundary Polling (`gcCollectIfPending`), Weakened Liveness (`FairF2_total_alloc`),
    Pure Acyclic Service-Stream Separation, & Quiescent Zero-Allocation Boundary (Closing M3 & Q3) -/

section StageFix7BTotalAllocBackstop

/-! ### 5.14.1 Concrete Runtime Byte-Backstop Clock & Request-Boundary `gcCollectIfPending` -/

/-- Concrete runtime state of the `--sscc-total-alloc-backstop=<B_bytes>` byte accumulator paired
    with the thread-local Rule A1 `DeferGate` (`GC_DEFER_DEPTH + ARC_RELEASE_DEPTH + IN_GC + PENDING_GC_KIND`). -/
structure TotalAllocBackstopClock where
  /-- Cumulative heap bytes allocated since the last `MajorGC` (or since `W` became empty),
      counting BOTH cycle-capable (`MayCycle = true`) AND acyclic/primitive (`MayCycle = false`,
      e.g., `String`, `Vector`, `Tensor`, acyclic `class`, boxed `struct`) allocations. -/
  totalAllocBytes : Nat
  /-- Backstop byte threshold `B_bytes ≥ 1` configured by `--sscc-total-alloc-backstop=<B_bytes>`. -/
  thresholdBytes : Nat
  /-- Thread-local Axiom A1 deferred GC gate. -/
  gate : DeferGate
  deriving DecidableEq, Repr

/-- Fresh reset clock at threshold `B_bytes` and initial `DeferGate`. -/
def TotalAllocBackstopClock.init (B_bytes : Nat)
    (g : DeferGate := ⟨0, 0, false, .none⟩) : TotalAllocBackstopClock :=
  ⟨0, B_bytes, g⟩

/-- Single heap allocation hook (`allocBytes` bytes, whether `MayCycle = true` or `MayCycle = false`):
    - If `W(σ) = ∅` (`wNonEmpty = false`), resets `totalAllocBytes := 0` and requests no collection;
    - If `W(σ) ≠ ∅` (`wNonEmpty = true`), adds `allocBytes` to `totalAllocBytes`; when
      `thresholdBytes ≥ 1 ∧ totalAllocBytes' ≥ thresholdBytes`, requests `PendingGcKind.major`
      through `DeferGate.requestGc` (executing immediately and resetting `totalAllocBytes := 0` if
      `gate.canFlush = true`, or latching `.major` in `gate.pending` if nested/deferred). -/
def TotalAllocBackstopClock.stepAlloc (c : TotalAllocBackstopClock)
    (wNonEmpty : Bool) (allocBytes : Nat) : TotalAllocBackstopClock × PendingGcKind :=
  if !wNonEmpty then
    ({ c with totalAllocBytes := 0 }, .none)
  else
    let bytes' := c.totalAllocBytes + allocBytes
    if c.thresholdBytes ≥ 1 ∧ bytes' ≥ c.thresholdBytes then
      let (g', flushed) := c.gate.requestGc .major
      if flushed == .major then
        ({ c with totalAllocBytes := 0, gate := g' }, .major)
      else
        ({ c with totalAllocBytes := bytes', gate := g' }, flushed)
    else
      ({ c with totalAllocBytes := bytes' }, .none)

/-- Post-`MajorGC` reset: zeros `totalAllocBytes` and clears any pending GC request. -/
def TotalAllocBackstopClock.onMajorComplete (c : TotalAllocBackstopClock) :
    TotalAllocBackstopClock :=
  { c with totalAllocBytes := 0, gate := { c.gate with pending := .none } }

/-- Witness-empty reset (`W(σ) = ∅`): zeros `totalAllocBytes`. -/
def TotalAllocBackstopClock.onWitnessesEmptied (c : TotalAllocBackstopClock) :
    TotalAllocBackstopClock :=
  { c with totalAllocBytes := 0 }

/-- Explicit request-boundary safe-point polling (`gcCollectIfPending`):
    - When `gate.canFlush = true` (in particular `gcDeferDepth = 0`, `arcReleaseDepth = 0`, `inGc = false`):
      immediately drains `gate.pending` to `.none`; executes `.major` (resetting `totalAllocBytes := 0`)
      or `.minor` (preserving `totalAllocBytes` while `W ≠ ∅`) whenever `wNonEmpty = true`, or returns
      `.none` (resetting `totalAllocBytes := 0`) when `wNonEmpty = false` or `pending = .none`;
    - When `gate.canFlush = false` (nested inside a macro-step/release/GC): strictly defers without
      flushing or losing `gate.pending`. -/
def TotalAllocBackstopClock.gcCollectIfPending (c : TotalAllocBackstopClock)
    (wNonEmpty : Bool) : TotalAllocBackstopClock × PendingGcKind :=
  if c.gate.canFlush then
    let k := c.gate.pending
    let g' := { c.gate with pending := .none }
    if !wNonEmpty then
      ({ c with totalAllocBytes := 0, gate := g' }, .none)
    else if k == .major then
      ({ c with totalAllocBytes := 0, gate := g' }, .major)
    else
      ({ c with gate := g' }, k)
  else
    (c, .none)

/-- When `W(σ) = ∅`, `stepAlloc` resets `totalAllocBytes := 0` and requests no collection. -/
theorem totalAllocClock_stepAlloc_resets_when_W_empty (c : TotalAllocBackstopClock)
    (allocBytes : Nat) :
    (c.stepAlloc false allocBytes).1.totalAllocBytes = 0 ∧
    (c.stepAlloc false allocBytes).2 = .none := by
  simp [TotalAllocBackstopClock.stepAlloc]

/-- When `W(σ) ≠ ∅` and `totalAllocBytes + allocBytes ≥ thresholdBytes` (`thresholdBytes ≥ 1`),
    `stepAlloc` either immediately flushes `.major` (resetting `totalAllocBytes := 0`) when
    `gate.canFlush = true`, or latches `pending = .major` (dominating any prior `.minor`) when
    `gate.canFlush = false`. -/
theorem totalAllocClock_crosses_threshold_latches_or_flushes (c : TotalAllocBackstopClock)
    (allocBytes : Nat) (hB : c.thresholdBytes ≥ 1)
    (hcross : c.totalAllocBytes + allocBytes ≥ c.thresholdBytes) :
    let res := c.stepAlloc true allocBytes
    (c.gate.canFlush = true →
      res.2 = .major ∧ res.1.totalAllocBytes = 0 ∧ res.1.gate.pending = .none) ∧
    (c.gate.canFlush = false →
      res.2 = .none ∧ res.1.totalAllocBytes = c.totalAllocBytes + allocBytes ∧
      res.1.gate.pending = .major) := by
  dsimp only [TotalAllocBackstopClock.stepAlloc]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, hB, hcross, and_self, ite_true]
  unfold DeferGate.requestGc
  have hdom : c.gate.pending.merge .major = .major := (deferGate_major_dominates c.gate.pending).2
  constructor
  · intro hcf
    simp [hcf, hdom]
  · intro hcf
    simp [hcf, hdom]

/-- Request-boundary safe-point polling `gcCollectIfPending` flushes any latched `.major` or `.minor`
    immediately when `gcDeferDepth = 0`, `arcReleaseDepth = 0`, `inGc = false` (and respects deferral
    whenever `gcDeferDepth > 0 ∨ arcReleaseDepth > 0 ∨ inGc = true`). -/
theorem totalAllocClock_gcCollectIfPending_spec (c : TotalAllocBackstopClock) :
    (c.gate.gcDeferDepth = 0 → c.gate.arcReleaseDepth = 0 → c.gate.inGc = false →
      (c.gate.pending = .major →
        (c.gcCollectIfPending true).2 = .major ∧
        (c.gcCollectIfPending true).1.totalAllocBytes = 0 ∧
        (c.gcCollectIfPending true).1.gate.pending = .none) ∧
      (c.gate.pending = .minor →
        (c.gcCollectIfPending true).2 = .minor ∧
        (c.gcCollectIfPending true).1.totalAllocBytes = c.totalAllocBytes ∧
        (c.gcCollectIfPending true).1.gate.pending = .none) ∧
      (c.gate.pending = .none →
        (c.gcCollectIfPending true).2 = .none ∧
        (c.gcCollectIfPending true).1.totalAllocBytes = c.totalAllocBytes ∧
        (c.gcCollectIfPending true).1.gate.pending = .none) ∧
      ((c.gcCollectIfPending false).2 = .none ∧
       (c.gcCollectIfPending false).1.totalAllocBytes = 0 ∧
       (c.gcCollectIfPending false).1.gate.pending = .none)) ∧
    ((c.gate.gcDeferDepth > 0 ∨ c.gate.arcReleaseDepth > 0 ∨ c.gate.inGc = true) →
      ∀ wNonEmpty,
        (c.gcCollectIfPending wNonEmpty).1 = c ∧
        (c.gcCollectIfPending wNonEmpty).2 = .none) := by
  constructor
  · intro h1 h2 h3
    have hcf : c.gate.canFlush = true := by simp [DeferGate.canFlush, h1, h2, h3]
    refine ⟨fun hp => by simp [TotalAllocBackstopClock.gcCollectIfPending, hcf, hp],
            fun hp => by simp [TotalAllocBackstopClock.gcCollectIfPending, hcf, hp],
            fun hp => by simp [TotalAllocBackstopClock.gcCollectIfPending, hcf, hp],
            by simp [TotalAllocBackstopClock.gcCollectIfPending, hcf]⟩
  · intro hblk wNonEmpty
    have hcf : c.gate.canFlush = false := by
      unfold DeferGate.canFlush
      rcases hblk with h1 | h2 | h3
      · have hne : (c.gate.gcDeferDepth == 0) = false := by
          cases hd : c.gate.gcDeferDepth with | zero => omega | succ _ => rfl
        simp [hne]
      · have hne : (c.gate.arcReleaseDepth == 0) = false := by
          cases hd : c.gate.arcReleaseDepth with | zero => omega | succ _ => rfl
        simp [hne]
      · simp [h3]
    simp [TotalAllocBackstopClock.gcCollectIfPending, hcf]

/-- Concrete replay: nested acyclic allocation (`gcDeferDepth = 1`) crosses `B_bytes = 128`,
    latches `.major` without mid-macro GC, exits deferral to `gcDeferDepth = 0`, and request-boundary
    `gcCollectIfPending` flushes `.major` immediately and resets `totalAllocBytes := 0`. -/
theorem totalAllocClock_deferred_then_request_boundary_poll :
    let c0 := TotalAllocBackstopClock.init 128 ⟨1, 0, false, .none⟩
    let (c1, fl1) := c0.stepAlloc true 64
    let (c2, fl2) := c1.stepAlloc true 64
    let c2_depth0 : TotalAllocBackstopClock := { c2 with gate := { c2.gate with gcDeferDepth := 0 } }
    let (c3, fl3) := c2_depth0.gcCollectIfPending true
    fl1 = .none ∧ c1.totalAllocBytes = 64 ∧ c1.gate.pending = .none ∧
    fl2 = .none ∧ c2.totalAllocBytes = 128 ∧ c2.gate.pending = .major ∧
    fl3 = .major ∧ c3.totalAllocBytes = 0 ∧ c3.gate.pending = .none := by
  decide

/-! ### 5.14.2 Operational Trace Model (`TotalAllocBackstopTrace`), `FairF2_total_alloc`,
    & Quantitative Byte-Delay + Bounded Deferral Liveness (`theorem_30_total_alloc_backstop_liveness`) -/

/-- Helper: whenever `WF TG σ` and `U(σ) = ∅`, Tier-3 verification `verifyFullRescanGammaCount TG σ = 0`. -/
theorem verifyFullRescanGammaCount_eq_zero_of_U_empty {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) (hU : ∀ o, ¬ SafeState.Unreachable TG σ o) :
    verifyFullRescanGammaCount TG σ = 0 := by
  unfold verifyFullRescanGammaCount
  dsimp only
  let M := markGrayM TG σ σ.witnesses
  letI dM : DecidablePred M := decPred M
  let Gamma := whiteGamma TG σ M
  letI dG : DecidablePred Gamma := decPred Gamma
  exact cardIn_eq_zero_iff.mpr fun w _ hgw =>
    hU w ⟨hwf.isCycObj_isArc (markGrayM_subset_cyc hgw.1),
      fun hreach => reach_disjoint_gamma hwf hreach hgw⟩

/-- Helper: whenever `WF TG σ` and `W(σ) = ∅` (`sNew = [] ∧ sOld = []`), `U(σ) = ∅`. -/
theorem unreachable_empty_of_witnesses_empty {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) (hsNew : σ.sNew = []) (hsOld : σ.sOld = []) :
    ∀ o, ¬ SafeState.Unreachable TG σ o := by
  intro o hUo
  obtain ⟨_, hW⟩ := sourceSCC_of_unreachAncestors_is_sourceSCC_of_U hwf hUo
  rcases hW with hn | ho'
  · exact hn hsNew
  · exact ho' hsOld

/-- Helper: across ALL 3 Major GC modes (`fullDrain`, `dirtySeedWide`, `dirtySeedNarrow f`) and
    ANY admissible `SurvivorOperator U`, `runMajorMode TG U mode σ` achieves
    `verifyFullRescanGammaCount = 0`. -/
theorem runMajorMode_verify_full_rescan_zero {TG : TypeGraph}
    (U : SurvivorOperator TG) (mode : DfsFvsMajorMode) {σ : SafeState} (hwf : WF TG σ) :
    verifyFullRescanGammaCount TG (runMajorMode TG U mode σ) = 0 :=
  verifyFullRescanGammaCount_eq_zero_of_U_empty
    (runMajorMode_reclaims_all U mode hwf).1
    (runMajorMode_reclaims_all U mode hwf).2.1

/-- Helper: least offset in `Nat` satisfying a predicate `P`. -/
private theorem exists_least_offset (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ d, P d ∧ ∀ j < d, ¬ P j := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hprev : ∃ j < n, P j
    · obtain ⟨j, hjn, hpj⟩ := hprev
      exact ih j hjn hpj
    · exact ⟨n, hn, fun j hjn hpj => hprev ⟨j, hjn, hpj⟩⟩

/-- Helper: if `o ∈ U(state t0)` stays live continuously through `[t0, t]` and becomes strongly
    reachable at `t`, then there is a first ancestor `WeakUpgrade` step yielding `WeakResurrected`
    at some `t2 ∈ [t0, t]`. -/
private theorem exists_first_weak_resurrection_of_live_prefix {TG : TypeGraph}
    (state : Nat → SafeState) {t0 t : Nat} {o : ObjId}
    (hU0 : SafeState.Unreachable TG (state t0) o)
    (ho_arc : ∀ j ≥ t0, o ∈ (state j).liveIds → (state j).isArc o = true)
    (hreentry : ∀ j o', SafeState.Unreachable TG (state j) o' →
      SafeState.Reach_heap TG (state (j + 1)) o' →
      WeakUpgradeAncestorStep TG (state j) (state (j + 1)) o')
    (ht : t ≥ t0)
    (hlive : ∀ j, t0 ≤ j → j ≤ t → o ∈ (state j).liveIds)
    (hreach : SafeState.Reach_heap TG (state t) o) :
    ∃ t2, t0 ≤ t2 ∧ t2 ≤ t ∧ WeakResurrected TG state t0 t2 o := by
  have haux : ∀ d,
      (∀ j, t0 ≤ j → j ≤ t0 + d → o ∈ (state j).liveIds) →
      SafeState.Reach_heap TG (state (t0 + d)) o →
      ∃ t2, t0 ≤ t2 ∧ t2 ≤ t0 + d ∧ WeakResurrected TG state t0 t2 o := by
    intro d
    induction d with
    | zero => intro _ hr0; exact absurd (by simpa using hr0) hU0.2
    | succ d ih =>
      intro hlv hr_succ
      by_cases hr_d : SafeState.Reach_heap TG (state (t0 + d)) o
      · obtain ⟨t2, h1, h2, hw⟩ := ih (fun j hj1 hj2 => hlv j hj1 (by omega)) hr_d
        exact ⟨t2, h1, by omega, hw⟩
      · have hUd : SafeState.Unreachable TG (state (t0 + d)) o :=
          ⟨ho_arc (t0 + d) (by omega) (hlv (t0 + d) (by omega) (by omega)), hr_d⟩
        have hr_next : SafeState.Reach_heap TG (state (t0 + d + 1)) o := by
          simpa [Nat.add_assoc] using hr_succ
        have hstep := hreentry (t0 + d) o hUd hr_next
        exact ⟨t0 + d + 1, by omega, by omega,
          ⟨hU0, t0 + d, by omega, Nat.le_refl _, hstep, hr_next⟩⟩
  have heq : t0 + (t - t0) = t := by omega
  have ⟨t2, h1, h2, hw⟩ := haux (t - t0) (fun j hj1 hj2 => hlive j hj1 (by omega)) (by rwa [heq])
  exact ⟨t2, h1, by omega, hw⟩

/-- **Operational Total-Allocation Byte-Backstop Trace (`TotalAllocBackstopTrace`)**:
    Models Talqor's runtime safe-point execution under `--sscc-total-alloc-backstop=<B_bytes>`
    (`B_bytes ≥ 1`) with:
    - Concrete `ValidProgramStep` transitions (`runMajorMode TG U mode` covering full-drain AND
      2-tier wide/narrow dirty-seed CSR under ANY admissible `SurvivorOperator U`, `minorGC TG U`,
      and `ValidProgramStepNonGC` mutator steps — discharging weak-resurrection closure and `MajorGC`
      completeness with ZERO axiomatic trace assumptions);
    - Runtime byte accumulator `totalAllocBytes : Nat → Nat` incremented by every heap allocation
      (both `MayCycle = true` cycle-capable AND `MayCycle = false` acyclic/primitive `String`/
      `Vector`/`Tensor`/acyclic `class`/boxed `struct`, allocating `allocBytes t ≥ 1` bytes) while
      `W(σ) ≠ ∅`, resetting to `0` on `MajorGC` or when `W(σ) = ∅`;
    - Rule A1 `DeferGate` latching of `PendingGcKind.major` upon crossing `B_bytes`, bounded
      deferral flushing within `maxDeferSteps` steps, and explicit request-boundary safe-point
      polling `gcCollectIfPending` (`isPollIfPending`). -/
structure TotalAllocBackstopTrace (TG : TypeGraph) where
  state : Nat → SafeState
  wf : ∀ t, WF TG (state t)
  /-- Byte-backstop threshold `B_bytes ≥ 1` (`--sscc-total-alloc-backstop=<B_bytes>`). -/
  B_bytes : Nat
  B_bytes_pos : B_bytes ≥ 1
  /-- Bounded `DeferGate` deferral window (maximum steps from latching `.major` to a flush safe point). -/
  maxDeferSteps : Nat
  /-- Runtime total-allocation byte accumulator at step `t`. -/
  totalAllocBytes : Nat → Nat
  /-- Bytes allocated by step `t → t + 1` (`0` on non-allocation / GC steps; `≥ 1` on any heap alloc). -/
  allocBytes : Nat → Nat
  /-- `true` iff step `t → t + 1` is a cycle-capable allocation (`MayCycle(ty) = true`). -/
  isCycAlloc : Nat → Bool
  /-- `true` iff step `t → t + 1` is an acyclic/primitive allocation (`MayCycle(ty) = false`, e.g.,
      `String`, `Vector`, `Tensor`, acyclic `class`, boxed `struct`). -/
  isAcyclicAlloc : Nat → Bool
  /-- `true` iff step `t → t + 1` executes a complete `MajorGC` (`runMajorMode TG U mode`). -/
  isMajor : Nat → Bool
  /-- `true` iff step `t → t + 1` executes a `MinorGC`. -/
  isMinor : Nat → Bool
  /-- `true` iff step `t` invokes explicit request-boundary safe-point polling `gcCollectIfPending`. -/
  isPollIfPending : Nat → Bool
  /-- `true` iff step `t` invokes explicit `gc_collect()` / `exit_cleanup()`. -/
  isExplicitMajor : Nat → Bool
  /-- Thread-local `DeferGate` entering step `t`. -/
  gate : Nat → DeferGate
  /-- Whether step `t` is a flush safe point (e.g., outermost `exitMacro` or allocation check). -/
  flushPoint : Nat → Bool
  /-- Concrete `MinorGC` step (`minorGC TG U`, any admissible `U`). -/
  step_minor : ∀ t, isMinor t = true →
    isMajor t = false ∧ ∃ U : SurvivorOperator TG, state (t + 1) = (minorGC TG U (state t)).1
  /-- Concrete `MajorGC` step (`runMajorMode TG U mode`, covering full-drain AND wide/narrow CSR
      under any admissible `SurvivorOperator U`). -/
  step_major : ∀ t, isMajor t = true →
    ∃ (U : SurvivorOperator TG) (mode : DfsFvsMajorMode),
      state (t + 1) = runMajorMode TG U mode (state t)
  /-- Concrete non-GC mutator step (`ValidProgramStepNonGC`). -/
  step_mutator : ∀ t, isMajor t = false → isMinor t = false →
    ValidProgramStepNonGC TG (state t) (state (t + 1))
  /-- Allocation classification hygiene: cycle-capable and acyclic allocations are disjoint,
      GC steps allocate `0` bytes, and `allocBytes t ≥ 1` iff step `t` is a heap allocation. -/
  alloc_disjoint : ∀ t, ¬ (isCycAlloc t = true ∧ isAcyclicAlloc t = true)
  alloc_zero_on_gc : ∀ t, (isMajor t = true ∨ isMinor t = true) →
    allocBytes t = 0 ∧ isCycAlloc t = false ∧ isAcyclicAlloc t = false
  alloc_bytes_pos_iff : ∀ t, allocBytes t ≥ 1 ↔ (isCycAlloc t = true ∨ isAcyclicAlloc t = true)
  /-- Byte-accumulator reset upon `MajorGC`. -/
  totalAllocBytes_reset_major : ∀ t, isMajor t = true → totalAllocBytes (t + 1) = 0
  /-- Byte-accumulator reset whenever `W(σ) = ∅`. -/
  totalAllocBytes_reset_W_empty : ∀ t, (state t).sNew = [] → (state t).sOld = [] →
    totalAllocBytes t = 0
  /-- Byte-accumulator increment law while `W(σ) ≠ ∅` persists across a non-Major step:
      every allocation (cycle-capable OR acyclic/primitive) adds `allocBytes t`, and `MinorGC`
      does NOT reset `totalAllocBytes` while `W ≠ ∅`. -/
  totalAllocBytes_step_W_nonempty : ∀ t, isMajor t = false →
    ((state t).sNew ≠ [] ∨ (state t).sOld ≠ []) →
    ((state (t + 1)).sNew ≠ [] ∨ (state (t + 1)).sOld ≠ []) →
    totalAllocBytes (t + 1) = totalAllocBytes t + allocBytes t
  /-- Backstop threshold latching: whenever any allocation (`allocBytes t ≥ 1`, cycle-capable OR
      acyclic) crosses `totalAllocBytes (t + 1) ≥ B_bytes` while `W ≠ ∅`, `PendingGcKind.major`
      is latched (or `MajorGC` executes immediately at `t + 1`). -/
  backstop_threshold_latches : ∀ t, isMajor t = false → allocBytes t ≥ 1 →
    ((state (t + 1)).sNew ≠ [] ∨ (state (t + 1)).sOld ≠ []) →
    totalAllocBytes (t + 1) ≥ B_bytes →
    (gate (t + 1)).pending = .major ∨ isMajor (t + 1) = true
  /-- Explicit request-boundary `gcCollectIfPending` flushes latched `.major` immediately when
      `canFlush = true` (`gcDeferDepth = 0, arcReleaseDepth = 0, inGc = false`) and `W ≠ ∅`. -/
  poll_if_pending_flushes_major : ∀ t, isPollIfPending t = true →
    (gate t).pending = .major → (gate t).canFlush = true →
    ((state t).sNew ≠ [] ∨ (state t).sOld ≠ []) →
    isMajor t = true
  /-- Explicit `gc_collect()` / `exit_cleanup()` executes `MajorGC` at `canFlush = true` when `W ≠ ∅`. -/
  explicit_major_executes : ∀ t, isExplicitMajor t = true →
    (gate t).canFlush = true →
    ((state t).sNew ≠ [] ∨ (state t).sOld ≠ []) →
    isMajor t = true
  /-- `PendingGcKind.major` stickiness across non-Major steps while `W ≠ ∅`. -/
  pending_major_sticky : ∀ t, (gate t).pending = .major → isMajor t = false →
    ((state (t + 1)).sNew ≠ [] ∨ (state (t + 1)).sOld ≠ []) →
    (gate (t + 1)).pending = .major
  /-- Flush execution: at any flush safe point or `gcCollectIfPending` with `canFlush = true`,
      latched `.major`, and `W ≠ ∅`, `MajorGC` executes. -/
  pending_major_flushes : ∀ t, (gate t).pending = .major →
    (flushPoint t = true ∨ isPollIfPending t = true) → (gate t).canFlush = true →
    ((state t).sNew ≠ [] ∨ (state t).sOld ≠ []) →
    isMajor t = true
  /-- Bounded `DeferGate` deferral window: while `.major` is latched and `W ≠ ∅` persists without
      `MajorGC` across `[t, t + maxDeferSteps]`, a flush safe point or request-boundary
      `gcCollectIfPending` with `canFlush = true` occurs within `≤ maxDeferSteps` steps. -/
  bounded_deferral_flush : ∀ t, (gate t).pending = .major →
    (∀ j, t ≤ j → j ≤ t + maxDeferSteps →
      isMajor j = false ∧ ((state j).sNew ≠ [] ∨ (state j).sOld ≠ [])) →
    ∃ tf, t ≤ tf ∧ tf ≤ t + maxDeferSteps ∧
      (flushPoint tf = true ∨ isPollIfPending tf = true) ∧ (gate tf).canFlush = true

/-- Every step of `TotalAllocBackstopTrace` is a `ValidProgramStep` (discharging Lemma 29). -/
theorem TotalAllocBackstopTrace.step_valid {TG : TypeGraph} (tr : TotalAllocBackstopTrace TG)
    (t : Nat) : ValidProgramStep TG (tr.state t) (tr.state (t + 1)) := by
  cases hm : tr.isMajor t with
  | true =>
    obtain ⟨U, mode, heq⟩ := tr.step_major t hm
    rw [heq]; exact runMajorMode_validProgramStep U mode (tr.state t)
  | false =>
    cases hmin : tr.isMinor t with
    | true =>
      obtain ⟨_, U, heq⟩ := tr.step_minor t hmin
      rw [heq]; exact .minorGC U
    | false =>
      exact (tr.step_mutator t hm hmin).toValidProgramStep

/-- Cumulative allocated bytes across ALL heap allocations (cycle-capable + acyclic/primitive)
    in the half-open interval `[t1, t1 + m)`. -/
def cumAllocBytes {TG : TypeGraph} (tr : TotalAllocBackstopTrace TG) (t1 : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => cumAllocBytes tr t1 m + tr.allocBytes (t1 + m)

/-- Cumulative count of strictly cycle-capable allocations (`isCycAlloc = true`) in `[t1, t1 + m)`. -/
def backstopCycAllocCount {TG : TypeGraph} (tr : TotalAllocBackstopTrace TG) (t1 : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => backstopCycAllocCount tr t1 m + if tr.isCycAlloc (t1 + m) then 1 else 0

/-- Cycle-capable-only progress premise `FairF2_W` formulated over `TotalAllocBackstopTrace`. -/
def BackstopFairF2_W {TG : TypeGraph} (tr : TotalAllocBackstopTrace TG) (t0 : Nat) : Prop :=
  ∀ t1 ≥ t0,
    (∀ m, tr.isMajor (t1 + m) = false ∧
          ((tr.state (t1 + m)).sNew ≠ [] ∨ (tr.state (t1 + m)).sOld ≠ [])) →
    ∀ k ≥ 1, ∃ m, tr.isCycAlloc (t1 + m) = true ∧ backstopCycAllocCount tr t1 (m + 1) = k

/-- **Weakened Total-Allocation Progress Premise (`FairF2_total_alloc`, M3 & Q3)**:
    While `W(σ) ≠ ∅` persists without `MajorGC`, EITHER cumulative allocated bytes across ALL heap
    allocations (including purely acyclic `String`/`Vector`/`Tensor`/acyclic `class` allocations
    with zero cycle-capable allocations!) eventually reach `tr.B_bytes`, OR an explicit
    request-boundary `gcCollectIfPending` (with latched `.major`) / explicit `MajorGC` fires. -/
def FairF2_total_alloc {TG : TypeGraph} (tr : TotalAllocBackstopTrace TG) (t0 : Nat) : Prop :=
  ∀ t1 ≥ t0,
    (∀ m, tr.isMajor (t1 + m) = false ∧
          ((tr.state (t1 + m)).sNew ≠ [] ∨ (tr.state (t1 + m)).sOld ≠ [])) →
    (∃ m, cumAllocBytes tr t1 m ≥ tr.B_bytes) ∨
    (∃ m, tr.isPollIfPending (t1 + m) = true ∧
          (tr.gate (t1 + m)).canFlush = true ∧
          (tr.gate (t1 + m)).pending = .major) ∨
    (∃ m, tr.isExplicitMajor (t1 + m) = true ∧
          (tr.gate (t1 + m)).canFlush = true)

/-- Helper: every cycle-capable allocation contributes at least `1` byte to `cumAllocBytes`. -/
theorem cumAllocBytes_ge_backstopCycAllocCount {TG : TypeGraph}
    (tr : TotalAllocBackstopTrace TG) (t1 : Nat) :
    ∀ m, cumAllocBytes tr t1 m ≥ backstopCycAllocCount tr t1 m := by
  intro m
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    unfold cumAllocBytes backstopCycAllocCount
    cases hc : tr.isCycAlloc (t1 + m) with
    | false => simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; omega
    | true =>
      have hpos : tr.allocBytes (t1 + m) ≥ 1 := (tr.alloc_bytes_pos_iff (t1 + m)).mpr (Or.inl hc)
      simp only [ite_true]; omega

/-- **Strict Weakening Proof Part 1 (`fairF2_W_implies_fairF2_total_alloc`)**:
    Whenever every cycle-capable allocation has size `≥ 1` byte (guaranteed on every
    `TotalAllocBackstopTrace`), `FairF2_W` (`BackstopFairF2_W`) strictly implies `FairF2_total_alloc`. -/
theorem fairF2_W_implies_fairF2_total_alloc {TG : TypeGraph}
    (tr : TotalAllocBackstopTrace TG) {t0 : Nat}
    (hF2W : BackstopFairF2_W tr t0) :
    FairF2_total_alloc tr t0 := by
  intro t1 ht1 hall
  apply Or.inl
  obtain ⟨m, _, hcnt⟩ := hF2W t1 ht1 hall tr.B_bytes tr.B_bytes_pos
  have hge := cumAllocBytes_ge_backstopCycAllocCount tr t1 (m + 1)
  exact ⟨m + 1, by omega⟩

/-- Standalone scheduler-independent stream weakening: on ANY allocation stream `(isCyc, bytes)`
    where every cycle-capable allocation allocates `≥ 1` byte, unbounded cycle-capable allocations
    imply unbounded cumulative allocated bytes crossing any `B_bytes ≥ 1`. -/
theorem stream_unbounded_cyc_implies_unbounded_bytes
    (isCyc : Nat → Bool) (bytes : Nat → Nat) (B_bytes t0 : Nat)
    (hB : B_bytes ≥ 1)
    (hbytes : ∀ t ≥ t0, isCyc t = true → bytes t ≥ 1) :
    let cycCnt : Nat → Nat → Nat := fun t1 =>
      Nat.rec 0 (fun m acc => acc + if isCyc (t1 + m) then 1 else 0)
    let byteSum : Nat → Nat → Nat := fun t1 =>
      Nat.rec 0 (fun m acc => acc + bytes (t1 + m))
    (∀ t1 ≥ t0, ∀ k ≥ 1, ∃ m, isCyc (t1 + m) = true ∧ cycCnt t1 (m + 1) = k) →
    (∀ t1 ≥ t0, ∃ m, byteSum t1 m ≥ B_bytes) := by
  intro cycCnt byteSum hcyc t1 ht1
  have hge : ∀ m, byteSum t1 m ≥ cycCnt t1 m := by
    intro m
    induction m with
    | zero => exact Nat.le_refl 0
    | succ m ih =>
      change byteSum t1 m + bytes (t1 + m) ≥ cycCnt t1 m + if isCyc (t1 + m) then 1 else 0
      cases hc : isCyc (t1 + m) with
      | false => simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; omega
      | true =>
        have hb := hbytes (t1 + m) (by omega) hc
        simp only [ite_true]; omega
  obtain ⟨m, _, hcnt⟩ := hcyc t1 ht1 B_bytes hB
  have h := hge (m + 1)
  exact ⟨m + 1, by omega⟩

/-- Exact byte-accumulator sum along any Major-GC-free, non-empty-`W` suffix `[t1, t1 + m]`. -/
private theorem totalAllocBytes_suffix_eq {TG : TypeGraph}
    (tr : TotalAllocBackstopTrace TG) (t1 : Nat) :
    ∀ m,
      (∀ j < m, tr.isMajor (t1 + j) = false) →
      (∀ j ≤ m, (tr.state (t1 + j)).sNew ≠ [] ∨ (tr.state (t1 + j)).sOld ≠ []) →
      tr.totalAllocBytes (t1 + m) = tr.totalAllocBytes t1 + cumAllocBytes tr t1 m := by
  intro m
  induction m with
  | zero => intro _ _; simp [cumAllocBytes]
  | succ m ih =>
    intro hnm hW
    have hprev := ih (fun j hj => hnm j (Nat.lt_succ_of_lt hj))
      (fun j hj => hW j (Nat.le_succ_of_le hj))
    have hstep := tr.totalAllocBytes_step_W_nonempty (t1 + m) (hnm m (Nat.lt_succ_self m))
      (hW m (Nat.le_succ m)) (by simpa [Nat.add_assoc] using hW (m + 1) (Nat.le_refl _))
    have heq : t1 + (m + 1) = t1 + m + 1 := by omega
    rw [heq, hstep, hprev]
    simp only [cumAllocBytes]
    omega

/-- Helper: if `cumAllocBytes tr t1 m ≥ 1`, there exists a LAST allocation index `j < m` with
    `tr.allocBytes (t1 + j) ≥ 1` and `cumAllocBytes tr t1 (j + 1) = cumAllocBytes tr t1 m`. -/
private theorem exists_last_alloc_of_cumAllocBytes_pos {TG : TypeGraph}
    (tr : TotalAllocBackstopTrace TG) (t1 : Nat) :
    ∀ m, cumAllocBytes tr t1 m ≥ 1 →
      ∃ j < m, tr.allocBytes (t1 + j) ≥ 1 ∧ cumAllocBytes tr t1 (j + 1) = cumAllocBytes tr t1 m := by
  intro m
  induction m with
  | zero => intro h; simp [cumAllocBytes] at h
  | succ m ih =>
    intro hpos
    by_cases hlast : tr.allocBytes (t1 + m) ≥ 1
    · exact ⟨m, Nat.lt_succ_self m, hlast, rfl⟩
    · have hz : tr.allocBytes (t1 + m) = 0 := by omega
      have hsame : cumAllocBytes tr t1 (m + 1) = cumAllocBytes tr t1 m := by
        simp [cumAllocBytes, hz]
      obtain ⟨j, hjm, hjpos, hjeq⟩ := ih (by omega)
      exact ⟨j, Nat.lt_succ_of_lt hjm, hjpos, hjeq.trans hsame.symm⟩

/-- **Core Byte-Crossing Latching Lemma**:
    Whenever `isMajor = false` on `[t1, t1 + m)`, `W ≠ ∅` on `[t1, t1 + m]`, and
    `cumAllocBytes tr t1 m ≥ tr.B_bytes`, `PendingGcKind.major` is guaranteed latched (or `MajorGC`
    already fires) at `t1 + m`. -/
theorem backstop_cumAllocBytes_forces_latch {TG : TypeGraph}
    (tr : TotalAllocBackstopTrace TG) (t1 m : Nat)
    (hnm : ∀ j < m, tr.isMajor (t1 + j) = false)
    (hW : ∀ j ≤ m, (tr.state (t1 + j)).sNew ≠ [] ∨ (tr.state (t1 + j)).sOld ≠ [])
    (hge : cumAllocBytes tr t1 m ≥ tr.B_bytes) :
    (tr.gate (t1 + m)).pending = .major ∨ tr.isMajor (t1 + m) = true := by
  have hB : tr.B_bytes ≥ 1 := tr.B_bytes_pos
  obtain ⟨j, hjm, hjpos, hjeq⟩ := exists_last_alloc_of_cumAllocBytes_pos tr t1 m (by omega)
  have hsum := totalAllocBytes_suffix_eq tr t1 (j + 1)
    (fun i hi => hnm i (by omega)) (fun i hi => hW i (by omega))
  have heq_j : t1 + (j + 1) = t1 + j + 1 := by omega
  have hge_j : tr.totalAllocBytes (t1 + j + 1) ≥ tr.B_bytes := by
    rw [← heq_j, hsum, hjeq]; omega
  have hlat_j : (tr.gate (t1 + j + 1)).pending = .major ∨ tr.isMajor (t1 + j + 1) = true :=
    tr.backstop_threshold_latches (t1 + j) (hnm j hjm) hjpos
      (by rw [← heq_j]; exact hW (j + 1) (by omega)) hge_j
  by_cases hjm_eq : j + 1 = m
  · have hidx : t1 + j + 1 = t1 + m := by omega
    rwa [hidx] at hlat_j
  · have hjm_lt : j + 1 < m := by omega
    have hpend_j : (tr.gate (t1 + j + 1)).pending = .major := by
      rcases hlat_j with hp | hm
      · exact hp
      · have hf := hnm (j + 1) hjm_lt
        rw [heq_j] at hf
        rw [hf] at hm; cases hm
    -- Propagate `pending = .major` from `t1 + j + 1` to `t1 + m` via `pending_major_sticky`
    have hprop : ∀ d, j + 1 + d ≤ m → (tr.gate (t1 + (j + 1 + d))).pending = .major := by
      intro d
      induction d with
      | zero => intro _; simpa [Nat.add_assoc] using hpend_j
      | succ d ih =>
        intro hle
        have heq_d : t1 + (j + 1 + (d + 1)) = t1 + (j + 1 + d) + 1 := by omega
        rw [heq_d]
        exact tr.pending_major_sticky (t1 + (j + 1 + d)) (ih (by omega))
          (hnm (j + 1 + d) (by omega))
          (by rw [← heq_d]; exact hW (j + 1 + (d + 1)) hle)
    have hfin := hprop (m - (j + 1)) (by omega)
    have hidx : t1 + (j + 1 + (m - (j + 1))) = t1 + m := by omega
    rw [hidx] at hfin
    exact Or.inl hfin

/-- **Core Quantitative Clean-State Lemma (Independent of Specific Object `o`)**:
    Under `FairF2_total_alloc tr t0`, there exist `t_lat ≥ t0` and `t_clean` with
    `t_lat ≤ t_clean ≤ t_lat + tr.maxDeferSteps + 1` such that:
    1. Strictly before `t_lat`, cumulative allocated bytes remain `< tr.B_bytes`
       (`∀ t, t0 ≤ t → t < t_lat → cumAllocBytes tr t0 (t - t0) < tr.B_bytes`);
    2. At `t_clean`, `WF TG (tr.state t_clean)`, `U(tr.state t_clean) = ∅`, and
       `verifyFullRescanGammaCount TG (tr.state t_clean) = 0`;
    3. Moreover, EITHER `W` already emptied at `t_clean` (`sNew = [] ∧ sOld = []`) OR `MajorGC`
       executed at `t_exec` (`t_lat ≤ t_exec ≤ t_lat + tr.maxDeferSteps`, `t_clean = t_exec + 1`). -/
theorem total_alloc_backstop_reaches_clean_state {TG : TypeGraph}
    (tr : TotalAllocBackstopTrace TG) {t0 : Nat}
    (hF2 : FairF2_total_alloc tr t0) :
    ∃ t_lat t_clean,
      t0 ≤ t_lat ∧
      t_lat ≤ t_clean ∧
      t_clean ≤ t_lat + tr.maxDeferSteps + 1 ∧
      (∀ t, t0 ≤ t → t < t_lat → cumAllocBytes tr t0 (t - t0) < tr.B_bytes) ∧
      WF TG (tr.state t_clean) ∧
      (∀ x, ¬ SafeState.Unreachable TG (tr.state t_clean) x) ∧
      verifyFullRescanGammaCount TG (tr.state t_clean) = 0 ∧
      (((tr.state t_clean).sNew = [] ∧ (tr.state t_clean).sOld = []) ∨
       ∃ t_exec, t_lat ≤ t_exec ∧ t_exec ≤ t_lat + tr.maxDeferSteps ∧
         t_clean = t_exec + 1 ∧ tr.isMajor t_exec = true) := by
  let Hit : Nat → Prop := fun d =>
    ((tr.state (t0 + d)).sNew = [] ∧ (tr.state (t0 + d)).sOld = []) ∨
    tr.isMajor (t0 + d) = true ∨
    (tr.gate (t0 + d)).pending = .major
  have hex_hit : ∃ d, Hit d := by
    exact Classical.byContradiction fun hno => by
      have hall : ∀ m, tr.isMajor (t0 + m) = false ∧
          ((tr.state (t0 + m)).sNew ≠ [] ∨ (tr.state (t0 + m)).sOld ≠ []) := by
        intro m
        have hnh : ¬ Hit m := fun hm => hno ⟨m, hm⟩
        refine ⟨Bool.eq_false_iff.mpr fun hm => hnh (Or.inr (Or.inl hm)), ?_⟩
        by_cases hsn : (tr.state (t0 + m)).sNew = []
        · exact Or.inr fun hso => hnh (Or.inl ⟨hsn, hso⟩)
        · exact Or.inl hsn
      rcases hF2 t0 (Nat.le_refl t0) hall with ⟨m, hbytes⟩ | ⟨m, hpoll, hcf, hp⟩ | ⟨m, hexp, hcf⟩
      · have hlat := backstop_cumAllocBytes_forces_latch tr t0 m
          (fun j _ => (hall j).1) (fun j _ => (hall j).2) hbytes
        rcases hlat with hp | hm
        · exact hno ⟨m, Or.inr (Or.inr hp)⟩
        · exact hno ⟨m, Or.inr (Or.inl hm)⟩
      · have hm := tr.poll_if_pending_flushes_major (t0 + m) hpoll hp hcf (hall m).2
        exact hno ⟨m, Or.inr (Or.inl hm)⟩
      · have hm := tr.explicit_major_executes (t0 + m) hexp hcf (hall m).2
        exact hno ⟨m, Or.inr (Or.inl hm)⟩
  obtain ⟨d_lat, hhit_lat, hmin_lat⟩ := exists_least_offset Hit hex_hit
  let t_lat := t0 + d_lat
  have hpre_lt : ∀ t, t0 ≤ t → t < t_lat → cumAllocBytes tr t0 (t - t0) < tr.B_bytes := by
    intro t ht1 ht2
    exact Classical.byContradiction fun hnotlt => by
      have hge : cumAllocBytes tr t0 (t - t0) ≥ tr.B_bytes := by omega
      have hdt : t - t0 < d_lat := by omega
      have hnm : ∀ j < t - t0, tr.isMajor (t0 + j) = false := fun j hj =>
        Bool.eq_false_iff.mpr fun hm => hmin_lat j (by omega) (Or.inr (Or.inl hm))
      have hW : ∀ j ≤ t - t0, (tr.state (t0 + j)).sNew ≠ [] ∨ (tr.state (t0 + j)).sOld ≠ [] := by
        intro j hj
        by_cases hsn : (tr.state (t0 + j)).sNew = []
        · exact Or.inr fun hso => hmin_lat j (by omega) (Or.inl ⟨hsn, hso⟩)
        · exact Or.inl hsn
      have hlat := backstop_cumAllocBytes_forces_latch tr t0 (t - t0) hnm hW hge
      rcases hlat with hp | hm
      · exact hmin_lat (t - t0) hdt (Or.inr (Or.inr hp))
      · exact hmin_lat (t - t0) hdt (Or.inr (Or.inl hm))
  rcases hhit_lat with ⟨hsn, hso⟩ | hmaj | hpend
  · -- Case 1: `W(state t_lat) = ∅`
    have hU := unreachable_empty_of_witnesses_empty (tr.wf t_lat) hsn hso
    exact ⟨t_lat, t_lat, by omega, Nat.le_refl _, by omega, hpre_lt,
      tr.wf t_lat, hU, verifyFullRescanGammaCount_eq_zero_of_U_empty (tr.wf t_lat) hU,
      Or.inl ⟨hsn, hso⟩⟩
  · -- Case 2: `MajorGC` runs immediately at `t_lat`
    obtain ⟨U, mode, heq⟩ := tr.step_major t_lat hmaj
    have hrec := runMajorMode_reclaims_all U mode (tr.wf t_lat)
    have hvf := runMajorMode_verify_full_rescan_zero U mode (tr.wf t_lat)
    refine ⟨t_lat, t_lat + 1, by omega, by omega, by omega, hpre_lt,
      tr.wf (t_lat + 1), ?_, ?_, Or.inr ⟨t_lat, Nat.le_refl _, by omega, rfl, hmaj⟩⟩
    · rw [heq]; exact hrec.2.1
    · rw [heq]; exact hvf
  · -- Case 3: `pending = .major` latched at `t_lat`; within `[t_lat, t_lat + maxDeferSteps]`,
    -- either `W` empties or `MajorGC` executes!
    by_cases hex_emp : ∃ t_w, t_lat ≤ t_w ∧ t_w ≤ t_lat + tr.maxDeferSteps ∧
        (tr.state t_w).sNew = [] ∧ (tr.state t_w).sOld = []
    · obtain ⟨t_w, hw1, hw2, hsn, hso⟩ := hex_emp
      have hU := unreachable_empty_of_witnesses_empty (tr.wf t_w) hsn hso
      exact ⟨t_lat, t_w, by omega, hw1, by omega, hpre_lt,
        tr.wf t_w, hU, verifyFullRescanGammaCount_eq_zero_of_U_empty (tr.wf t_w) hU,
        Or.inl ⟨hsn, hso⟩⟩
    · by_cases hex_maj : ∃ t_exec, t_lat ≤ t_exec ∧ t_exec ≤ t_lat + tr.maxDeferSteps ∧
          tr.isMajor t_exec = true
      · obtain ⟨t_exec, he1, he2, hmaj_e⟩ := hex_maj
        obtain ⟨U, mode, heq⟩ := tr.step_major t_exec hmaj_e
        have hrec := runMajorMode_reclaims_all U mode (tr.wf t_exec)
        have hvf := runMajorMode_verify_full_rescan_zero U mode (tr.wf t_exec)
        refine ⟨t_lat, t_exec + 1, by omega, by omega, by omega, hpre_lt,
          tr.wf (t_exec + 1), ?_, ?_, Or.inr ⟨t_exec, he1, he2, rfl, hmaj_e⟩⟩
        · rw [heq]; exact hrec.2.1
        · rw [heq]; exact hvf
      · exfalso
        have hwin : ∀ j, t_lat ≤ j → j ≤ t_lat + tr.maxDeferSteps →
            tr.isMajor j = false ∧ ((tr.state j).sNew ≠ [] ∨ (tr.state j).sOld ≠ []) := by
          intro j hj1 hj2
          refine ⟨Bool.eq_false_iff.mpr fun hm => hex_maj ⟨j, hj1, hj2, hm⟩, ?_⟩
          by_cases hsn : (tr.state j).sNew = []
          · exact Or.inr fun hso => hex_emp ⟨j, hj1, hj2, hsn, hso⟩
          · exact Or.inl hsn
        have hpend_win : ∀ d ≤ tr.maxDeferSteps, (tr.gate (t_lat + d)).pending = .major := by
          intro d
          induction d with
          | zero => intro _; simpa using hpend
          | succ d ih =>
            intro hd
            have heq : t_lat + (d + 1) = t_lat + d + 1 := by omega
            rw [heq]
            exact tr.pending_major_sticky (t_lat + d) (ih (by omega))
              (hwin (t_lat + d) (by omega) (by omega)).1
              (hwin (t_lat + d + 1) (by omega) (by omega)).2
        obtain ⟨tf, htf1, htf2, hfp, hcf⟩ := tr.bounded_deferral_flush t_lat hpend hwin
        have hpend_tf : (tr.gate tf).pending = .major := by
          have h := hpend_win (tf - t_lat) (by omega)
          have heq : t_lat + (tf - t_lat) = tf := by omega
          rwa [heq] at h
        have hmaj_tf := tr.pending_major_flushes tf hpend_tf hfp hcf (hwin tf htf1 htf2).2
        exact hex_maj ⟨tf, htf1, htf2, hmaj_tf⟩

/-- **Companion Corollary (`theorem_30_total_alloc_backstop_forces_majorGC`)**:
    Whenever `W ≠ ∅` persists until the first `MajorGC` at or after `t0`, `FairF2_total_alloc`
    deterministically forces a complete `MajorGC` at some `t_exec ∈ [t_lat, t_lat + tr.maxDeferSteps]`
    (with `< B_bytes` allocated prior to latching at `t_lat`), achieving `WF`, `U(σ*) = ∅`, and
    `verifyFullRescanGammaCount = 0`. -/
theorem theorem_30_total_alloc_backstop_forces_majorGC {TG : TypeGraph}
    (tr : TotalAllocBackstopTrace TG) {t0 : Nat}
    (hF2 : FairF2_total_alloc tr t0)
    (hW_until_major : ∀ t ≥ t0, (∀ j, t0 ≤ j → j < t → tr.isMajor j = false) →
      (tr.state t).sNew ≠ [] ∨ (tr.state t).sOld ≠ []) :
    ∃ t_lat t_exec,
      t0 ≤ t_lat ∧
      t_lat ≤ t_exec ∧
      t_exec ≤ t_lat + tr.maxDeferSteps ∧
      (∀ t, t0 ≤ t → t < t_lat → cumAllocBytes tr t0 (t - t0) < tr.B_bytes) ∧
      tr.isMajor t_exec = true ∧
      WF TG (tr.state (t_exec + 1)) ∧
      (∀ x, ¬ SafeState.Unreachable TG (tr.state (t_exec + 1)) x) ∧
      verifyFullRescanGammaCount TG (tr.state (t_exec + 1)) = 0 := by
  obtain ⟨t_lat, t_clean, h1, h2, h3, hpre, hwf, hU, hvf, hcase⟩ :=
    total_alloc_backstop_reaches_clean_state tr hF2
  rcases hcase with ⟨hsn, hso⟩ | ⟨t_exec, he1, he2, rfl, hmaj⟩
  · -- If `W` emptied at `t_clean`, then some `MajorGC` MUST have already occurred before `t_clean`!
    have hex_maj : ∃ j, t0 ≤ j ∧ j < t_clean ∧ tr.isMajor j = true := by
      exact Classical.byContradiction fun hno => by
        have hnm : ∀ j, t0 ≤ j → j < t_clean → tr.isMajor j = false := fun j hj1 hj2 =>
          Bool.eq_false_iff.mpr fun hm => hno ⟨j, hj1, hj2, hm⟩
        rcases hW_until_major t_clean (by omega) hnm with hne | hne
        · exact hne hsn
        · exact hne hso
    obtain ⟨j, hj1, hj2, hmaj_j⟩ := hex_maj
    -- Pick the FIRST `MajorGC` at or after `t0`
    obtain ⟨d_m, hmaj_d, hmin_d⟩ := exists_least_offset (fun d => tr.isMajor (t0 + d) = true)
      ⟨j - t0, by rwa [show t0 + (j - t0) = j by omega]⟩
    let t_exec := t0 + d_m
    have hdm_le : d_m ≤ j - t0 := Classical.byContradiction fun hlt =>
      hmin_d (j - t0) (by omega) (by rwa [show t0 + (j - t0) = j by omega])
    have ht_exec_le : t_exec ≤ t_lat + tr.maxDeferSteps := by omega
    obtain ⟨U, mode, heq⟩ := tr.step_major t_exec hmaj_d
    have hrec := runMajorMode_reclaims_all U mode (tr.wf t_exec)
    have hvf' := runMajorMode_verify_full_rescan_zero U mode (tr.wf t_exec)
    by_cases hle : t_lat ≤ t_exec
    · refine ⟨t_lat, t_exec, h1, hle, ht_exec_le, hpre, hmaj_d, tr.wf (t_exec + 1), ?_, ?_⟩
      · rw [heq]; exact hrec.2.1
      · rw [heq]; exact hvf'
    · refine ⟨t_exec, t_exec, by omega, Nat.le_refl _, by omega,
        fun t ht1 ht2 => hpre t ht1 (by omega), hmaj_d, tr.wf (t_exec + 1), ?_, ?_⟩
      · rw [heq]; exact hrec.2.1
      · rw [heq]; exact hvf'
  · exact ⟨t_lat, t_exec, h1, he1, he2, hpre, hmaj, hwf, hU, hvf⟩

/-- **Theorem 30 (Total-Allocation Byte-Backstop Liveness — Closing M3 & Q3)**
    (`theorem_30_total_alloc_backstop_liveness`):
    For EVERY initially unreachable ARC object `o ∈ U(tr.state t0)`, under
    `--sscc-total-alloc-backstop=tr.B_bytes` (`tr.B_bytes ≥ 1`), weakened progress premise
    `FairF2_total_alloc tr t0` (requiring ONLY total allocated bytes across ALL heap allocations —
    including purely acyclic `String`/`Vector`/`Tensor`/acyclic `class` streams with ZERO
    cycle-capable allocations — or explicit `gcCollectIfPending`/`MajorGC`), and bounded
    `DeferGate` deferral (`tr.maxDeferSteps`):
    1. **Disjunctive Liveness** (matching `theorem_3B_AI_reclaimed_or_weak_resurrected` /
       `theorem_30_reclaimed_or_weak_resurrected`):
       `∃ t2 ≥ t0, o ∉ (tr.state t2).liveIds ∨ WeakResurrected TG tr.state t0 t2 o`;
    2. **Explicit Quantitative Byte-Delay & Deferral-Window Bound**:
       EITHER `o` is weakly resurrected via an ancestor `WeakUpgrade` prior to collection
       (`∃ t2 ≥ t0, WeakResurrected TG tr.state t0 t2 o`),
       OR there exist `t_lat`, `t_clean`, `t2` with `t0 ≤ t_lat ≤ t_clean ≤ t_lat + tr.maxDeferSteps + 1`,
       `t0 ≤ t2 ≤ t_clean`, strictly `< tr.B_bytes` bytes allocated prior to latching
       (`∀ t, t0 ≤ t → t < t_lat → cumAllocBytes tr t0 (t - t0) < tr.B_bytes`),
       `o ∉ (tr.state t2).liveIds` (reclaimed within `≤ B_bytes` + bounded deferral window!),
       and at `t_clean` full completeness holds:
       `WF TG (tr.state t_clean)`, `U(tr.state t_clean) = ∅`, and
       `verifyFullRescanGammaCount TG (tr.state t_clean) = 0`! -/
theorem theorem_30_total_alloc_backstop_liveness {TG : TypeGraph}
    (tr : TotalAllocBackstopTrace TG) {t0 : Nat} {o : ObjId}
    (hU0 : SafeState.Unreachable TG (tr.state t0) o)
    (ho_arc : ∀ t ≥ t0, o ∈ (tr.state t).liveIds → (tr.state t).isArc o = true)
    (hF2 : FairF2_total_alloc tr t0) :
    (∃ t2 ≥ t0, o ∉ (tr.state t2).liveIds ∨ WeakResurrected TG tr.state t0 t2 o) ∧
    ((∃ t2 ≥ t0, WeakResurrected TG tr.state t0 t2 o) ∨
     (∃ t_lat t_clean t2,
       t0 ≤ t_lat ∧
       t_lat ≤ t_clean ∧
       t_clean ≤ t_lat + tr.maxDeferSteps + 1 ∧
       t0 ≤ t2 ∧ t2 ≤ t_clean ∧
       (∀ t, t0 ≤ t → t < t_lat → cumAllocBytes tr t0 (t - t0) < tr.B_bytes) ∧
       o ∉ (tr.state t2).liveIds ∧
       WF TG (tr.state t_clean) ∧
       (∀ x, ¬ SafeState.Unreachable TG (tr.state t_clean) x) ∧
       verifyFullRescanGammaCount TG (tr.state t_clean) = 0)) := by
  have hreentry := validProgramTrace_reentry_only_via_weakUpgrade tr.state tr.wf tr.step_valid
  by_cases hres : ∃ t ≥ t0, (∀ j, t0 ≤ j → j ≤ t → o ∈ (tr.state j).liveIds) ∧
      SafeState.Reach_heap TG (tr.state t) o
  · obtain ⟨t, ht, hlive, hr⟩ := hres
    obtain ⟨t2, ht2, _, hwr⟩ :=
      exists_first_weak_resurrection_of_live_prefix tr.state hU0 ho_arc hreentry ht hlive hr
    exact ⟨⟨t2, ht2, Or.inr hwr⟩, Or.inl ⟨t2, ht2, hwr⟩⟩
  · obtain ⟨t_lat, t_clean, h1, h2, h3, hpre, hwf, hU, hvf, _⟩ :=
      total_alloc_backstop_reaches_clean_state tr hF2
    have hex_recl : ∃ t2, t0 ≤ t2 ∧ t2 ≤ t_clean ∧ o ∉ (tr.state t2).liveIds := by
      exact Classical.byContradiction fun hno => by
        have hlive_all : ∀ j, t0 ≤ j → j ≤ t_clean → o ∈ (tr.state j).liveIds := fun j hj1 hj2 =>
          Classical.byContradiction fun hnot => hno ⟨j, hj1, hj2, hnot⟩
        have hnot_reach : ¬ SafeState.Reach_heap TG (tr.state t_clean) o := fun hr =>
          hres ⟨t_clean, by omega, hlive_all, hr⟩
        have hUc : SafeState.Unreachable TG (tr.state t_clean) o :=
          ⟨ho_arc t_clean (by omega) (hlive_all t_clean (by omega) (Nat.le_refl _)), hnot_reach⟩
        exact hU o hUc
    obtain ⟨t2, ht2_1, ht2_2, hrecl⟩ := hex_recl
    exact ⟨⟨t2, ht2_1, Or.inl hrecl⟩,
      Or.inr ⟨t_lat, t_clean, t2, h1, h2, h3, ht2_1, ht2_2, hpre, hrecl, hwf, hU, hvf⟩⟩

/-- **Persistent-Unreachability Specialization (`theorem_30_total_alloc_backstop_persistent_liveness`)**:
    When `o` is persistently strongly unreachable (`∀ t ≥ t0, o ∈ (tr.state t).liveIds → Unreachable o`),
    `o` is deterministically reclaimed directly at `t_clean` (`o ∉ (tr.state t_clean).liveIds`)
    with `< tr.B_bytes` allocated prior to latching + `≤ tr.maxDeferSteps + 1` deferral steps,
    achieving `U(tr.state t_clean) = ∅` and `verifyFullRescanGammaCount = 0`. -/
theorem theorem_30_total_alloc_backstop_persistent_liveness {TG : TypeGraph}
    (tr : TotalAllocBackstopTrace TG) {t0 : Nat} {o : ObjId}
    (hpers : ∀ t ≥ t0, o ∈ (tr.state t).liveIds → SafeState.Unreachable TG (tr.state t) o)
    (hF2 : FairF2_total_alloc tr t0) :
    ∃ t_lat t_clean,
      t0 ≤ t_lat ∧
      t_lat ≤ t_clean ∧
      t_clean ≤ t_lat + tr.maxDeferSteps + 1 ∧
      (∀ t, t0 ≤ t → t < t_lat → cumAllocBytes tr t0 (t - t0) < tr.B_bytes) ∧
      o ∉ (tr.state t_clean).liveIds ∧
      WF TG (tr.state t_clean) ∧
      (∀ x, ¬ SafeState.Unreachable TG (tr.state t_clean) x) ∧
      verifyFullRescanGammaCount TG (tr.state t_clean) = 0 := by
  obtain ⟨t_lat, t_clean, h1, h2, h3, hpre, hwf, hU, hvf, _⟩ :=
    total_alloc_backstop_reaches_clean_state tr hF2
  have hrecl : o ∉ (tr.state t_clean).liveIds := fun hmem =>
    hU o (hpers t_clean (by omega) hmem)
  exact ⟨t_lat, t_clean, h1, h2, h3, hpre, hrecl, hwf, hU, hvf⟩

/-! ### 5.14.3 Strict Separation Witness: Pure Acyclic Service Stream (`0` Cycle-Capable Allocations) -/

/-- Concrete detached unreachable 1-cycle state over `dir4bTG`:
    - Object `0` (`NodeA`, `MayCycle = true`, `strongSlots = [0, 1]`): self-loop `0 -(0)-> 0`,
      slot 1 = `null`, `rc = 1`, `roots 0 = 0`, promoted witness `sOld = [0]`, `sNew = []`;
    - `U(σ_0) = {0} ≠ ∅`, `W(σ_0) = {0} ≠ ∅`. -/
def fix7bDetachedCycleState : SafeState where
  liveIds := [0]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then
      some ⟨0, 1, false, fun s => if s = 0 then some (Val.ptr 0) else if s = 1 then some Val.null else none, false, true⟩
    else none
  heap_dom := fun o => by by_cases h : o = 0 <;> simp [h]
  roots := fun _ => 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := []
  sNew_nodup := by decide
  sOld := [0]
  sOld_nodup := by decide
  allocCtr := 0

private theorem fix7bDetachedCycleState_edges :
    (fix7bDetachedCycleState.G_heap dir4bTG).edges = [⟨0, 0, 0⟩] := by
  decide

theorem fix7bDetachedCycleState_wf : WF dir4bTG fix7bDetachedCycleState := by
  have hin0 : inDeg (fix7bDetachedCycleState.G_heap dir4bTG) 0 = 1 := by
    unfold inDeg; rw [fix7bDetachedCycleState_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; simp only [fix7bDetachedCycleState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp [dir4bTG]
        · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
      · simp [fix7bDetachedCycleState, h0] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; simp only [fix7bDetachedCycleState, ite_true, Option.some.injEq] at hr; subst hr
        change 1 = inDeg _ 0 + 0; omega
      · simp [fix7bDetachedCycleState, h0] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; simp only [fix7bDetachedCycleState, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · simp [fix7bDetachedCycleState, h0] at hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [fix7bDetachedCycleState, ite_true, Option.some.injEq] at hr; subst hr; decide
      · simp [fix7bDetachedCycleState, h0] at hr
    i3_root_closure := fun _ ho => by simp [fix7bDetachedCycleState] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; simp only [fix7bDetachedCycleState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs0 : s = 0
        · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
        · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
      · simp [fix7bDetachedCycleState, h0] at hr
    i3_weak_closure := fun _ _ h => by simp [fix7bDetachedCycleState] at h
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [fix7bDetachedCycleState, ite_true, Option.some.injEq] at hr; subst hr
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · simp [fix7bDetachedCycleState, h0] at hr
    i4_disjoint := fun _ ⟨h, _⟩ => by cases h
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h
      · cases h
      · simp only [fix7bDetachedCycleState, List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; decide
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [fix7bDetachedCycleState, ite_true, Option.some.injEq] at hr; subst hr
        simp [SafeState.witnesses, fix7bDetachedCycleState]
      · simp [fix7bDetachedCycleState, h0] at hr
    i5_dfvs := fun v hcyc => by
      have hE : (inducedSubgraph (fix7bDetachedCycleState.G_heap dir4bTG)
          (fun x => ¬ fix7bDetachedCycleState.witnesses x)).edges = [] := by decide
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
    i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
      rw [fix7bDetachedCycleState_edges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      simp only [fix7bDetachedCycleState, ite_true, Option.some.injEq] at hru; subst hru
      simp [dir4bTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      rw [fix7bDetachedCycleState_edges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      simp only [fix7bDetachedCycleState, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
      exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }

theorem fix7bDetachedCycleState_unreach_iff :
    ∀ o, SafeState.Unreachable dir4bTG fix7bDetachedCycleState o ↔ o = 0 := by
  intro o
  constructor
  · intro ⟨harc, _⟩
    have hm := SafeState.isArc_mem_liveIds harc
    simpa [fix7bDetachedCycleState] using hm
  · rintro rfl
    refine ⟨by decide, fun ⟨_, r0, hr0, _⟩ => ?_⟩
    simp [SafeState.rootSupp, fix7bDetachedCycleState] at hr0

/-- State after allocating a single purely acyclic/primitive object (`id = 1`, `ty = 4`,
    `MayCycle 4 = false`, `isPrimLeaf 4 = true`, e.g., `String`/`Vector`/`Tensor`) alongside
    the detached unreachable cycle `0 -> 0`. -/
def fix7bAcyclicAllocState : SafeState :=
  execAlloc dir4bTG fix7bDetachedCycleState 1 (by decide) 4

private theorem fix7bAcyclicAllocState_edges :
    (fix7bAcyclicAllocState.G_heap dir4bTG).edges = [⟨0, 0, 0⟩] := by
  decide

theorem fix7bAcyclicAllocState_wf : WF dir4bTG fix7bAcyclicAllocState := by
  have hin0 : inDeg (fix7bAcyclicAllocState.G_heap dir4bTG) 0 = 1 := by
    unfold inDeg; rw [fix7bAcyclicAllocState_edges]; decide
  have hin1 : inDeg (fix7bAcyclicAllocState.G_heap dir4bTG) 1 = 0 := by
    unfold inDeg; rw [fix7bAcyclicAllocState_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h1 : o = 1
      · subst h1; simp only [fix7bAcyclicAllocState, execAlloc, ite_true, Option.some.injEq] at hr; subst hr
        simp [dir4bTG]
      · by_cases h0 : o = 0
        · subst h0
          simp only [fix7bAcyclicAllocState, execAlloc, h1, ite_false, fix7bDetachedCycleState,
            ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp [dir4bTG]
          · by_cases hs1 : s = 1 <;> simp [dir4bTG, hs0, hs1]
        · simp [fix7bAcyclicAllocState, execAlloc, fix7bDetachedCycleState, h0, h1] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h1 : o = 1
      · subst h1; simp only [fix7bAcyclicAllocState, execAlloc, ite_true, Option.some.injEq] at hr; subst hr
        change 1 = inDeg _ 1 + (0 + 1); omega
      · by_cases h0 : o = 0
        · subst h0
          simp only [fix7bAcyclicAllocState, execAlloc, h1, ite_false, fix7bDetachedCycleState,
            ite_true, Option.some.injEq] at hr; subst hr
          change 1 = inDeg _ 0 + 0; omega
        · simp [fix7bAcyclicAllocState, execAlloc, fix7bDetachedCycleState, h0, h1] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h1 : o = 1
      · subst h1; simp only [fix7bAcyclicAllocState, execAlloc, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · by_cases h0 : o = 0
        · subst h0
          simp only [fix7bAcyclicAllocState, execAlloc, h1, ite_false, fix7bDetachedCycleState,
            ite_true, Option.some.injEq] at hr; subst hr; cases himm
        · simp [fix7bAcyclicAllocState, execAlloc, fix7bDetachedCycleState, h0, h1] at hr
    i2_live_pos := fun o r hr => by
      by_cases h1 : o = 1
      · subst h1; simp only [fix7bAcyclicAllocState, execAlloc, ite_true, Option.some.injEq] at hr; subst hr; decide
      · by_cases h0 : o = 0
        · subst h0
          simp only [fix7bAcyclicAllocState, execAlloc, h1, ite_false, fix7bDetachedCycleState,
            ite_true, Option.some.injEq] at hr; subst hr; decide
        · simp [fix7bAcyclicAllocState, execAlloc, fix7bDetachedCycleState, h0, h1] at hr
    i3_root_closure := fun o ho => by
      by_cases h1 : o = 1
      · subst h1; decide
      · simp [fix7bAcyclicAllocState, execAlloc, fix7bDetachedCycleState, h1] at ho
    i3_heap_closure := fun o r s v hr hs hval => by
      by_cases h1 : o = 1
      · subst h1; simp only [fix7bAcyclicAllocState, execAlloc, ite_true, Option.some.injEq] at hr; subst hr
        simp [dir4bTG] at hs
      · by_cases h0 : o = 0
        · subst h0
          simp only [fix7bAcyclicAllocState, execAlloc, h1, ite_false, fix7bDetachedCycleState,
            ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs0 : s = 0
          · subst hs0; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · by_cases hs1 : s = 1 <;> simp [hs0, hs1] at hval
        · simp [fix7bAcyclicAllocState, execAlloc, fix7bDetachedCycleState, h0, h1] at hr
    i3_weak_closure := fun _ _ h => by simp [fix7bAcyclicAllocState, execAlloc, fix7bDetachedCycleState] at h
    i3_weak_unique := fun o r hr => by
      by_cases h1 : o = 1
      · subst h1; simp only [fix7bAcyclicAllocState, execAlloc, ite_true, Option.some.injEq] at hr; subst hr
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · by_cases h0 : o = 0
        · subst h0
          simp only [fix7bAcyclicAllocState, execAlloc, h1, ite_false, fix7bDetachedCycleState,
            ite_true, Option.some.injEq] at hr; subst hr
          simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
        · simp [fix7bAcyclicAllocState, execAlloc, fix7bDetachedCycleState, h0, h1] at hr
    i4_disjoint := fun _ ⟨h, _⟩ => by cases h
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h
      · cases h
      · simp only [fix7bAcyclicAllocState, execAlloc, fix7bDetachedCycleState, List.mem_cons,
          List.not_mem_nil, or_false] at h
        subst h; decide
    i4_header_bit := fun o r hr => by
      by_cases h1 : o = 1
      · subst h1; simp only [fix7bAcyclicAllocState, execAlloc, ite_true, Option.some.injEq] at hr; subst hr
        simp [SafeState.witnesses, fix7bAcyclicAllocState, execAlloc, fix7bDetachedCycleState]
      · by_cases h0 : o = 0
        · subst h0
          simp only [fix7bAcyclicAllocState, execAlloc, h1, ite_false, fix7bDetachedCycleState,
            ite_true, Option.some.injEq] at hr; subst hr
          simp [SafeState.witnesses, fix7bAcyclicAllocState, execAlloc, fix7bDetachedCycleState]
        · simp [fix7bAcyclicAllocState, execAlloc, fix7bDetachedCycleState, h0, h1] at hr
    i5_dfvs := fun v hcyc => by
      have hE : (inducedSubgraph (fix7bAcyclicAllocState.G_heap dir4bTG)
          (fun x => ¬ fix7bAcyclicAllocState.witnesses x)).edges = [] := by decide
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
    i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
      rw [fix7bAcyclicAllocState_edges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      simp only [fix7bAcyclicAllocState, execAlloc, show (0 : ObjId) ≠ 1 by decide, ite_false,
        fix7bDetachedCycleState, ite_true, Option.some.injEq] at hru; subst hru
      simp [dir4bTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      rw [fix7bAcyclicAllocState_edges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      simp only [fix7bAcyclicAllocState, execAlloc, show (0 : ObjId) ≠ 1 by decide, ite_false,
        fix7bDetachedCycleState, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
      exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }

theorem fix7bAcyclicAllocState_unreach_0 :
    SafeState.Unreachable dir4bTG fix7bAcyclicAllocState 0 := by
  refine ⟨by decide, fun ⟨_, r0, hr0, hwalk⟩ => ?_⟩
  have hr0_1 : r0 = 1 := by
    by_cases h1 : r0 = 1
    · exact h1
    · exfalso; simp [SafeState.rootSupp, fix7bAcyclicAllocState, execAlloc, fix7bDetachedCycleState, h1] at hr0
  subst hr0_1
  cases hwalk with
  | step hadj _ =>
    obtain ⟨e, he, hsrc, _⟩ := hadj
    rw [fix7bAcyclicAllocState_edges] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
    simp at hsrc

private theorem safeState_ext {σ₁ σ₂ : SafeState}
    (h1 : σ₁.liveIds = σ₂.liveIds)
    (h2 : σ₁.heap = σ₂.heap)
    (h3 : σ₁.roots = σ₂.roots)
    (h4 : σ₁.weakIds = σ₂.weakIds)
    (h5 : σ₁.weakCB = σ₂.weakCB)
    (h6 : σ₁.sNew = σ₂.sNew)
    (h7 : σ₁.sOld = σ₂.sOld)
    (h8 : σ₁.allocCtr = σ₂.allocCtr) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂; simp only at *; subst h1 h2 h3 h4 h5 h6 h7 h8; rfl

/-- Dropping the temporary root of the newly allocated acyclic object `1` immediately frees `1`
    via pure ARC `CascadeRelease` (`rc: 1 → 0`), returning bit-identically to `fix7bDetachedCycleState`! -/
theorem fix7bAcyclicAllocState_dropRoot_eq :
    execDropRoot dir4bTG fix7bAcyclicAllocState 1 = fix7bDetachedCycleState := by
  let σd := fix7bAcyclicAllocState.decRoot 1
  have harc : σd.isArc 1 = true := by decide
  have hedges_len : (σd.G_heap dir4bTG).edges.length = 1 := by decide
  have hchildren : σd.arcChildren dir4bTG 1 = [] := by decide
  have hstep1 : cascadeStep dir4bTG σd 1 [] = (σd.deleteObj 1, [], true) := by
    unfold cascadeStep
    have h1 : σd.heap 1 = some ⟨4, 1, false, fun s => if s ∈ dir4bTG.strongSlots 4 then some Val.null else none, false, false⟩ := rfl
    rw [h1]
    simp only [show ¬ (1 > 1) by decide, ite_false, hchildren, List.nil_append]
  have hcr : (cascadeRelease dir4bTG σd [1]).1 = σd.deleteObj 1 := by
    unfold cascadeRelease
    dsimp only
    rw [hedges_len]
    change (cascadeReleaseFuel dir4bTG 2 σd [1] [] 0 0).1 = σd.deleteObj 1
    dsimp only [cascadeReleaseFuel]
    rw [hstep1]
    rfl
  have hdrop : execDropRoot dir4bTG fix7bAcyclicAllocState 1 = σd.deleteObj 1 := by
    unfold execDropRoot
    dsimp only
    change (if σd.isArc 1 = true then (cascadeRelease dir4bTG σd [1]).1 else σd) = σd.deleteObj 1
    simp only [harc, ite_true, hcr]
  rw [hdrop]
  apply safeState_ext
  · decide
  · funext x
    unfold SafeState.deleteObj σd SafeState.decRoot fix7bAcyclicAllocState execAlloc
    dsimp only
    by_cases hx1 : x = 1
    · subst hx1; simp [fix7bDetachedCycleState]
    · simp [hx1]
  · funext x
    unfold SafeState.deleteObj σd SafeState.decRoot fix7bAcyclicAllocState execAlloc
    dsimp only
    by_cases hx1 : x = 1
    · subst hx1; simp [fix7bDetachedCycleState]
    · simp [hx1]
  · decide
  · funext cb
    simp [SafeState.deleteObj, σd, SafeState.decRoot, fix7bAcyclicAllocState, execAlloc,
      fix7bDetachedCycleState]
  · decide
  · decide
  · decide

/-- Concrete empty state (parameterized by `allocCtr`) reached after `MajorGC` reclaims the
    detached cycle in `fix7bDetachedCycleState`. -/
def fix7bEmptyState (ctr : Nat) : SafeState where
  liveIds := []
  liveIds_nodup := List.nodup_nil
  heap := fun _ => none
  heap_dom := fun _ => by simp
  roots := fun _ => 0
  weakIds := []
  weakIds_nodup := List.nodup_nil
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := []
  sNew_nodup := List.nodup_nil
  sOld := []
  sOld_nodup := List.nodup_nil
  allocCtr := ctr

/-- `runMajorMode dir4bTG U mode fix7bDetachedCycleState` reclaims `0` completely, yielding
    `fix7bEmptyState` (regardless of admissible `U` and collection `mode`!). -/
theorem fix7bDetachedCycleState_major_eq_empty (U : SurvivorOperator dir4bTG)
    (mode : DfsFvsMajorMode) :
    let σc := runMajorMode dir4bTG U mode fix7bDetachedCycleState
    σc = fix7bEmptyState σc.allocCtr := by
  intro σc
  have hsound : MultiRoundSoundSpec dir4bTG fix7bDetachedCycleState σc := by
    dsimp only [σc, runMajorMode]
    cases mode with
    | fullDrain => exact theorem_2_majorGC_sound U fix7bDetachedCycleState_wf
    | dirtySeedWide => exact theorem_2_dirtySeedMajorGC_sound U fix7bDetachedCycleState_wf
    | dirtySeedNarrow f => exact theorem_4B_dirtySeedMajorGCNarrow_sound U f fix7bDetachedCycleState_wf
  have hrec := runMajorMode_reclaims_all U mode fix7bDetachedCycleState_wf
  have h0_out : 0 ∉ σc.liveIds := hrec.2.2 0 ((fix7bDetachedCycleState_unreach_iff 0).mpr rfl)
  have hlive_nil : σc.liveIds = [] := by
    cases hl : σc.liveIds with
    | nil => rfl
    | cons x _ =>
      have hx_in : x ∈ σc.liveIds := by rw [hl]; exact List.mem_cons_self ..
      have hx : x ∈ fix7bDetachedCycleState.liveIds := hsound.sub.1 x hx_in
      simp only [fix7bDetachedCycleState, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact absurd hx_in h0_out
  have hheap_none : σc.heap = fun _ => none := by
    funext x
    cases hx : σc.heap x with
    | none => rfl
    | some _ =>
      have hm : x ∈ σc.liveIds := (σc.heap_dom x).mp (by simp [hx])
      rw [hlive_nil] at hm; cases hm
  have hsNew_nil : σc.sNew = [] := by
    cases hsn : σc.sNew with
    | nil => rfl
    | cons w _ =>
      have hm := SafeState.isCycObj_mem_liveIds
        (hrec.1.i4_subset_cyc w (Or.inl (by rw [hsn]; exact List.mem_cons_self ..)))
      rw [hlive_nil] at hm; cases hm
  have hsOld_nil : σc.sOld = [] := by
    cases hso : σc.sOld with
    | nil => rfl
    | cons w _ =>
      have hm := SafeState.isCycObj_mem_liveIds
        (hrec.1.i4_subset_cyc w (Or.inr (by rw [hso]; exact List.mem_cons_self ..)))
      rw [hlive_nil] at hm; cases hm
  apply safeState_ext hlive_nil hheap_none
  · exact hsound.roots_eq
  · exact hsound.weakIds_eq
  · funext cb; rw [hsound.weakCB_spec cb]; rfl
  · exact hsNew_nil
  · exact hsOld_nil
  · rfl

/-- Allocating acyclic type `4` on `fix7bEmptyState ctr` preserves `WF` and immediately returns to
    `fix7bEmptyState ctr` upon `execDropRoot ... 1`. -/
def fix7bEmptyAcyclicState (ctr : Nat) : SafeState :=
  execAlloc dir4bTG (fix7bEmptyState ctr) 1 (by simp [fix7bEmptyState]) 4

private theorem fix7bEmptyAcyclicState_edges (ctr : Nat) :
    ((fix7bEmptyAcyclicState ctr).G_heap dir4bTG).edges = [] := by
  simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, SafeState.G_heap,
    SafeState.heapEdges, SafeState.objStrongEdges, dir4bTG]

theorem fix7bEmptyAcyclicState_wf (ctr : Nat) : WF dir4bTG (fix7bEmptyAcyclicState ctr) := by
  have hin1 : inDeg ((fix7bEmptyAcyclicState ctr).G_heap dir4bTG) 1 = 0 := by
    unfold inDeg; rw [fix7bEmptyAcyclicState_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h1 : o = 1
      · subst h1; simp only [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, ite_true, Option.some.injEq] at hr
        subst hr; simp [dir4bTG]
      · simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, h1] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h1 : o = 1
      · subst h1; simp only [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, ite_true, Option.some.injEq] at hr
        subst hr; change 1 = inDeg _ 1 + (0 + 1); omega
      · simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, h1] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h1 : o = 1
      · subst h1; simp only [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, ite_true, Option.some.injEq] at hr
        subst hr; cases himm
      · simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, h1] at hr
    i2_live_pos := fun o r hr => by
      by_cases h1 : o = 1
      · subst h1; simp only [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, ite_true, Option.some.injEq] at hr
        subst hr; decide
      · simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, h1] at hr
    i3_root_closure := fun o ho => by
      by_cases h1 : o = 1
      · subst h1; simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState]
      · simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, h1] at ho
    i3_heap_closure := fun o r s v hr hs _ => by
      by_cases h1 : o = 1
      · subst h1; simp only [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, ite_true, Option.some.injEq] at hr
        subst hr; simp [dir4bTG] at hs
      · simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, h1] at hr
    i3_weak_closure := fun _ _ h => by simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState] at h
    i3_weak_unique := fun o r hr => by
      by_cases h1 : o = 1
      · subst h1; simp only [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, ite_true, Option.some.injEq] at hr
        subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, h1] at hr
    i4_disjoint := fun _ ⟨h, _⟩ => by cases h
    i4_subset_cyc := fun _ hw => by rcases hw with h | h <;> cases h
    i4_header_bit := fun o r hr => by
      by_cases h1 : o = 1
      · subst h1; simp only [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, ite_true, Option.some.injEq] at hr
        subst hr; simp [SafeState.witnesses, fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState]
      · simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, h1] at hr
    i5_dfvs := fun v hcyc => by
      have hE : (inducedSubgraph ((fix7bEmptyAcyclicState ctr).G_heap dir4bTG)
          (fun x => ¬ (fix7bEmptyAcyclicState ctr).witnesses x)).edges = [] := by
        unfold inducedSubgraph; simp [fix7bEmptyAcyclicState_edges]
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
    i6_prim_leaf_closure := fun e he => by rw [fix7bEmptyAcyclicState_edges] at he; cases he
    i6_type_graph := fun e he => by rw [fix7bEmptyAcyclicState_edges] at he; cases he
  }

theorem fix7bEmptyState_wf (ctr : Nat) : WF dir4bTG (fix7bEmptyState ctr) where
  slots_dom := fun _ _ h => by simp [fix7bEmptyState] at h
  i1_arc_accounting := fun _ _ h => by simp [fix7bEmptyState] at h
  i1_immortal := fun _ _ h => by simp [fix7bEmptyState] at h
  i2_live_pos := fun _ _ h => by simp [fix7bEmptyState] at h
  i3_root_closure := fun _ h => by simp [fix7bEmptyState] at h
  i3_heap_closure := fun _ _ _ _ h => by simp [fix7bEmptyState] at h
  i3_weak_closure := fun _ _ h => by simp [fix7bEmptyState] at h
  i3_weak_unique := fun _ _ h => by simp [fix7bEmptyState] at h
  i4_disjoint := fun _ ⟨h, _⟩ => by cases h
  i4_subset_cyc := fun _ hw => by rcases hw with h | h <;> cases h
  i4_header_bit := fun _ _ h => by simp [fix7bEmptyState] at h
  i5_dfvs := fun _ hcyc => by
    have hE : (inducedSubgraph ((fix7bEmptyState ctr).G_heap dir4bTG)
        (fun x => ¬ (fix7bEmptyState ctr).witnesses x)).edges = [] := by
      unfold inducedSubgraph; simp [SafeState.G_heap, SafeState.heapEdges, fix7bEmptyState]
    cases hcyc with
    | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
    | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE] at he; cases he
  i6_prim_leaf_closure := fun _ he => by
    simp [SafeState.G_heap, SafeState.heapEdges, fix7bEmptyState] at he
  i6_type_graph := fun _ he => by
    simp [SafeState.G_heap, SafeState.heapEdges, fix7bEmptyState] at he

theorem fix7bEmptyAcyclicState_dropRoot_eq (ctr : Nat) :
    execDropRoot dir4bTG (fix7bEmptyAcyclicState ctr) 1 = fix7bEmptyState 0 := by
  let σd := (fix7bEmptyAcyclicState ctr).decRoot 1
  have harc : σd.isArc 1 = true := by
    simp [SafeState.isArc, σd, SafeState.decRoot, fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState]
  have hedges_len : (σd.G_heap dir4bTG).edges.length = 0 := by
    have hE : (σd.G_heap dir4bTG).edges = [] := by
      simp [σd, SafeState.decRoot, fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState,
        SafeState.G_heap, SafeState.heapEdges, SafeState.objStrongEdges, dir4bTG]
    simp [hE]
  have hchildren : σd.arcChildren dir4bTG 1 = [] := by
    simp [SafeState.arcChildren, SafeState.objStrongEdges, σd, SafeState.decRoot,
      fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState, dir4bTG]
  have hstep1 : cascadeStep dir4bTG σd 1 [] = (σd.deleteObj 1, [], true) := by
    unfold cascadeStep
    have h1 : σd.heap 1 = some ⟨4, 1, false, fun s => if s ∈ dir4bTG.strongSlots 4 then some Val.null else none, false, false⟩ := rfl
    rw [h1]
    simp only [show ¬ (1 > 1) by decide, ite_false, hchildren, List.nil_append]
  have hcr : (cascadeRelease dir4bTG σd [1]).1 = σd.deleteObj 1 := by
    unfold cascadeRelease; dsimp only; rw [hedges_len]
    change (cascadeReleaseFuel dir4bTG 1 σd [1] [] 0 0).1 = σd.deleteObj 1
    dsimp only [cascadeReleaseFuel]; rw [hstep1]
  have hdrop : execDropRoot dir4bTG (fix7bEmptyAcyclicState ctr) 1 = σd.deleteObj 1 := by
    unfold execDropRoot; dsimp only
    change (if σd.isArc 1 = true then (cascadeRelease dir4bTG σd [1]).1 else σd) = σd.deleteObj 1
    simp only [harc, ite_true, hcr]
  rw [hdrop]
  apply safeState_ext
  · simp [SafeState.deleteObj, σd, SafeState.decRoot, fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState]
  · funext x
    unfold SafeState.deleteObj σd SafeState.decRoot fix7bEmptyAcyclicState execAlloc fix7bEmptyState
    dsimp only; by_cases hx1 : x = 1 <;> simp [hx1]
  · funext x
    unfold SafeState.deleteObj σd SafeState.decRoot fix7bEmptyAcyclicState execAlloc fix7bEmptyState
    dsimp only; by_cases hx1 : x = 1 <;> simp [hx1]
  · rfl
  · funext cb
    simp [SafeState.deleteObj, σd, SafeState.decRoot, fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState]
  · rfl
  · rfl
  · simp [SafeState.deleteObj, σd, SafeState.decRoot, fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState]

/-- Concrete pure acyclic service-stream trace WITHOUT `--sscc-total-alloc-backstop`
    (`FullOperationalAITrace dir4bTG`): detached cycle `0 -> 0` sits in `S_old = [0]` while the
    service endlessly allocates and drops pure acyclic type-`4` buffers (`0` cycle-capable allocs). -/
def pureAcyclicNoBackstopTrace : FullOperationalAITrace dir4bTG where
  state := fun t => if t % 2 = 0 then fix7bDetachedCycleState else fix7bAcyclicAllocState
  wf := fun t => by split; exact fix7bDetachedCycleState_wf; exact fix7bAcyclicAllocState_wf
  isCycAlloc := fun _ => false
  isMajor := fun _ => false
  isMinor := fun _ => false
  majorLiveBase := fun _ => 1
  majorBackoff := fun _ => T_min
  wAllocCtr := fun _ => 0
  wLiveBase := fun _ => 0
  gate := fun _ => ⟨0, 0, false, .none⟩
  flushPoint := fun _ => true
  step_minor := fun _ h => by cases h
  step_major := fun _ h => by cases h
  step_mutator := fun t _ _ => by
    by_cases heven : t % 2 = 0
    · have hodd : (t + 1) % 2 ≠ 0 := by omega
      simp only [heven, hodd, ite_true, ite_false]
      exact ValidProgramStepNonGC.alloc (by decide) 4
    · have heven' : (t + 1) % 2 = 0 := by omega
      simp only [heven, heven', ite_false, ite_true]
      rw [← fix7bAcyclicAllocState_dropRoot_eq]
      exact ValidProgramStepNonGC.dropRoot (by decide)
  liveCyc_step := fun t _ => by
    have h0 : liveCycCount dir4bTG fix7bDetachedCycleState = 1 := by decide
    have h1 : liveCycCount dir4bTG fix7bAcyclicAllocState = 1 := by decide
    split <;> split <;> simp [h0, h1]
  major_epoch_step_nonempty := fun t _ _ _ => by
    have h0 : fix7bDetachedCycleState.allocCtr = 0 := rfl
    have h1 : fix7bAcyclicAllocState.allocCtr = 0 := by decide
    split <;> split <;> simp [h0, h1]
  major_threshold_latches := fun _ _ hc => by cases hc
  w_only_step := fun t _ _ hso => by
    split at hso <;> simp [fix7bDetachedCycleState, fix7bAcyclicAllocState, execAlloc] at hso
  w_backstop_latches := fun _ _ _ hc => by cases hc
  pending_major_sticky := fun _ hp => by cases hp
  pending_major_flushes := fun _ hp => by cases hp
  bounded_deferral_flush := fun _ hp => by cases hp

/-- Concrete pure acyclic service-stream trace WITH `--sscc-total-alloc-backstop=B_bytes`
    (`B_bytes ≥ 1`, acyclic buffer size `b_bytes ≥ 1`, ANY admissible `U`, ANY `mode : DfsFvsMajorMode`):
    - Steps `0 .. 2 * N - 1` (`N = ⌈B_bytes / b_bytes⌉`): `N` pure acyclic alloc/drop cycles
      (`MayCycle = false`, `b_bytes` bytes each, `0` cycle-capable allocations);
    - On the `N`-th allocation (step `2 * (N - 1) → 2 * N - 1`, nested at `gcDeferDepth = 1`),
      `totalAllocBytes` hits `N * b_bytes ≥ B_bytes` and latches `PendingGcKind.major`;
    - Step `2 * N - 1 → 2 * N` drops the request buffer (`execDropRoot`) and exits deferral (`gcDeferDepth = 0`);
    - Step `2 * N → 2 * N + 1` polls request-boundary `gcCollectIfPending`, executing complete
      `MajorGC` (`runMajorMode dir4bTG U mode`), reclaiming `100%` of `U(σ_0) = {0}` and emptying `W`;
    - For all `t ≥ 2 * N + 1`, the service continues allocating and dropping `b_bytes` acyclic buffers
      forever with `W = ∅`, `totalAllocBytes = 0`, and `U = ∅`! -/
noncomputable def pureAcyclicBackstopTrace (B_bytes b_bytes : Nat) (hB : B_bytes ≥ 1) (hb : b_bytes ≥ 1)
    (U : SurvivorOperator dir4bTG) (mode : DfsFvsMajorMode) : TotalAllocBackstopTrace dir4bTG :=
  let N : Nat := (B_bytes + b_bytes - 1) / b_bytes
  let σc : SafeState := runMajorMode dir4bTG U mode fix7bDetachedCycleState
  let ctr : Nat := σc.allocCtr
  have hσc_eq : σc = fix7bEmptyState ctr := fix7bDetachedCycleState_major_eq_empty U mode
  have hN_pos : N ≥ 1 := by
    dsimp only [N]
    have hge : b_bytes ≤ B_bytes + b_bytes - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hN_lt : (N - 1) * b_bytes < B_bytes := by
    have hdiv := Nat.div_add_mod (B_bytes + b_bytes - 1) b_bytes
    have hmod := Nat.mod_lt (B_bytes + b_bytes - 1) (show 0 < b_bytes by omega)
    have hmul : (N - 1) * b_bytes + b_bytes = N * b_bytes := by
      cases hN : N with | zero => omega | succ k => simp [Nat.succ_mul]
    have : N * b_bytes ≤ B_bytes + b_bytes - 1 := by
      dsimp only [N]; rw [Nat.mul_comm]; omega
    omega
  have hN_ge : N * b_bytes ≥ B_bytes := by
    have hdiv := Nat.div_add_mod (B_bytes + b_bytes - 1) b_bytes
    have hmod := Nat.mod_lt (B_bytes + b_bytes - 1) (show 0 < b_bytes by omega)
    have : N * b_bytes + (B_bytes + b_bytes - 1) % b_bytes = B_bytes + b_bytes - 1 := by
      dsimp only [N]; rw [Nat.mul_comm]; exact hdiv
    omega
  have hσc_wf : WF dir4bTG (fix7bEmptyState ctr) := by
    rw [← hσc_eq]; exact (runMajorMode_reclaims_all U mode fix7bDetachedCycleState_wf).1
  { state := fun t =>
      if t ≤ 2 * N then
        if t % 2 = 0 then fix7bDetachedCycleState else fix7bAcyclicAllocState
      else if t = 2 * N + 1 then
        fix7bEmptyState ctr
      else if t = 2 * N + 2 then
        fix7bEmptyAcyclicState ctr
      else
        if (t - (2 * N + 1)) % 2 = 0 then fix7bEmptyState 0 else fix7bEmptyAcyclicState 0
    wf := fun t => by
      by_cases hle : t ≤ 2 * N
      · simp only [hle, ite_true]
        split; exact fix7bDetachedCycleState_wf; exact fix7bAcyclicAllocState_wf
      · by_cases h1 : t = 2 * N + 1
        · subst h1; simp only [hle, ite_false, ite_true]; exact hσc_wf
        · by_cases h2 : t = 2 * N + 2
          · subst h2; simp only [hle, h1, ite_false, ite_true]; exact fix7bEmptyAcyclicState_wf ctr
          · simp only [hle, h1, h2, ite_false]
            split; exact fix7bEmptyState_wf 0; exact fix7bEmptyAcyclicState_wf 0
    B_bytes := B_bytes
    B_bytes_pos := hB
    maxDeferSteps := 1
    totalAllocBytes := fun t =>
      if t ≤ 2 * N then ((t + 1) / 2) * b_bytes else 0
    allocBytes := fun t =>
      if t < 2 * N then (if t % 2 = 0 then b_bytes else 0)
      else if t = 2 * N then 0
      else if (t - (2 * N + 1)) % 2 = 0 then b_bytes else 0
    isCycAlloc := fun _ => false
    isAcyclicAlloc := fun t =>
      if t < 2 * N then decide (t % 2 = 0)
      else if t = 2 * N then false
      else decide ((t - (2 * N + 1)) % 2 = 0)
    isMajor := fun t => decide (t = 2 * N)
    isMinor := fun _ => false
    isPollIfPending := fun t => decide (t = 2 * N)
    isExplicitMajor := fun _ => false
    gate := fun t =>
      if t = 2 * N - 1 then ⟨1, 0, false, .major⟩
      else if t = 2 * N then ⟨0, 0, false, .major⟩
      else ⟨0, 0, false, .none⟩
    flushPoint := fun t => decide (t ≠ 2 * N - 1)
    step_minor := fun _ h => by cases h
    step_major := fun t hm => by
      have ht : t = 2 * N := of_decide_eq_true hm
      subst ht
      refine ⟨U, mode, ?_⟩
      have h1 : ¬ (2 * N + 1 ≤ 2 * N) := by omega
      have h3 : (2 * N) % 2 = 0 := by omega
      simp only [h1, h3, Nat.le_refl, ite_true, ite_false]
      exact hσc_eq.symm
    step_mutator := fun t hmaj _ => by
      have hne : t ≠ 2 * N := by intro h; subst h; simp at hmaj
      by_cases hlt : t < 2 * N
      · have hle1 : t ≤ 2 * N := by omega
        have hle2 : t + 1 ≤ 2 * N := by omega
        simp only [hle1, hle2, ite_true]
        by_cases heven : t % 2 = 0
        · have hodd : (t + 1) % 2 ≠ 0 := by omega
          simp only [heven, hodd, ite_true, ite_false]
          exact ValidProgramStepNonGC.alloc (by decide) 4
        · have heven' : (t + 1) % 2 = 0 := by omega
          simp only [heven, heven', ite_false, ite_true]
          rw [← fix7bAcyclicAllocState_dropRoot_eq]
          exact ValidProgramStepNonGC.dropRoot (by decide)
      · by_cases ht1 : t = 2 * N + 1
        · subst ht1
          have ha : ¬ (2 * N + 1 ≤ 2 * N) := by omega
          have hb1 : ¬ (2 * N + 1 + 1 ≤ 2 * N) := by omega
          have hc : 2 * N + 1 + 1 ≠ 2 * N + 1 := by omega
          have hd : 2 * N + 1 + 1 = 2 * N + 2 := by omega
          simp only [ha, hb1, hc, hd, ite_false, ite_true]
          exact ValidProgramStepNonGC.alloc (by simp [fix7bEmptyState]) 4
        · by_cases ht2 : t = 2 * N + 2
          · subst ht2
            have ha : ¬ (2 * N + 2 ≤ 2 * N) := by omega
            have hb1 : ¬ (2 * N + 2 + 1 ≤ 2 * N) := by omega
            have hc1 : 2 * N + 2 ≠ 2 * N + 1 := by omega
            have hc2 : 2 * N + 2 + 1 ≠ 2 * N + 1 := by omega
            have hd2 : 2 * N + 2 + 1 ≠ 2 * N + 2 := by omega
            have hev : (2 * N + 2 + 1 - (2 * N + 1)) % 2 = 0 := by omega
            simp only [ha, hb1, hc1, hc2, hd2, hev, ite_false, ite_true]
            rw [← fix7bEmptyAcyclicState_dropRoot_eq ctr]
            exact ValidProgramStepNonGC.dropRoot
              (by simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState])
          · have hgt1 : ¬ (t ≤ 2 * N) := by omega
            have hgt2 : ¬ (t + 1 ≤ 2 * N) := by omega
            have hne1s : t + 1 ≠ 2 * N + 1 := by omega
            have hne2s : t + 1 ≠ 2 * N + 2 := by omega
            simp only [hgt1, hgt2, ht1, ht2, hne1s, hne2s, ite_false]
            by_cases heven : (t - (2 * N + 1)) % 2 = 0
            · have hodd : (t + 1 - (2 * N + 1)) % 2 ≠ 0 := by omega
              simp only [heven, hodd, ite_true, ite_false]
              exact ValidProgramStepNonGC.alloc (by simp [fix7bEmptyState]) 4
            · have heven' : (t + 1 - (2 * N + 1)) % 2 = 0 := by omega
              simp only [heven, heven', ite_false, ite_true]
              rw [← fix7bEmptyAcyclicState_dropRoot_eq 0]
              exact ValidProgramStepNonGC.dropRoot
                (by simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState])
    alloc_disjoint := fun _ ⟨h, _⟩ => by cases h
    alloc_zero_on_gc := fun t hgc => by
      rcases hgc with hm | hmin
      · have ht : t = 2 * N := of_decide_eq_true hm
        subst ht
        simp [Nat.lt_irrefl]
      · cases hmin
    alloc_bytes_pos_iff := fun t => by
      by_cases hlt : t < 2 * N
      · simp only [hlt, ite_true, Bool.false_eq_true, false_or, decide_eq_true_eq]
        by_cases hev : t % 2 = 0 <;> simp [hev, hb]
      · by_cases heq : t = 2 * N
        · subst heq; simp [Nat.lt_irrefl]
        · simp only [hlt, heq, ite_false, Bool.false_eq_true, false_or, decide_eq_true_eq]
          by_cases hev : (t - (2 * N + 1)) % 2 = 0 <;> simp [hev, hb]
    totalAllocBytes_reset_major := fun t hm => by
      have ht : t = 2 * N := of_decide_eq_true hm
      subst ht
      simp [show ¬ (2 * N + 1 ≤ 2 * N) by omega]
    totalAllocBytes_reset_W_empty := fun t _ hso => by
      by_cases hle : t ≤ 2 * N
      · exfalso
        simp only [hle, ite_true] at hso
        split at hso <;> simp [fix7bDetachedCycleState, fix7bAcyclicAllocState, execAlloc] at hso
      · simp [hle]
    totalAllocBytes_step_W_nonempty := fun t hmaj _ hW2 => by
      have hne : t ≠ 2 * N := by intro h; subst h; simp at hmaj
      by_cases hlt : t < 2 * N
      · have hle1 : t ≤ 2 * N := by omega
        have hle2 : t + 1 ≤ 2 * N := by omega
        simp only [hle1, hle2, hlt, ite_true]
        by_cases hev : t % 2 = 0
        · simp only [hev, ite_true]
          have hq : (t + 1 + 1) / 2 = (t + 1) / 2 + 1 := by omega
          rw [hq, Nat.add_mul, Nat.one_mul]
        · simp only [hev, ite_false, Nat.add_zero]
          have hq : (t + 1 + 1) / 2 = (t + 1) / 2 := by omega
          rw [hq]
      · exfalso
        have hgt2 : ¬ (t + 1 ≤ 2 * N) := by omega
        simp only [hgt2, ite_false] at hW2
        split at hW2
        · rcases hW2 with h | h <;> exact h rfl
        · split at hW2
          · rcases hW2 with h | h <;> simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState] at h
          · split at hW2
            · rcases hW2 with h | h <;> exact h rfl
            · rcases hW2 with h | h <;> simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState] at h
    backstop_threshold_latches := fun t hmaj halloc hW2 hge => by
      have hne : t ≠ 2 * N := by intro h; subst h; simp at hmaj
      by_cases hlt : t < 2 * N
      · have hle2 : t + 1 ≤ 2 * N := by omega
        simp only [hle2, ite_true] at hge
        have hev : t % 2 = 0 := by
          simp only [hlt, ite_true] at halloc
          exact Classical.byContradiction fun hne_ev => by simp [hne_ev] at halloc
        have ht_eq : t + 1 = 2 * N - 1 := by
          exact Classical.byContradiction fun hne_last => by
            have hle_prev : (t + 1 + 1) / 2 ≤ N - 1 := by omega
            have hmul_le : ((t + 1 + 1) / 2) * b_bytes ≤ (N - 1) * b_bytes :=
              Nat.mul_le_mul_right b_bytes hle_prev
            omega
        left; simp [ht_eq]
      · exfalso
        have hgt2 : ¬ (t + 1 ≤ 2 * N) := by omega
        simp only [hgt2, ite_false] at hW2
        split at hW2
        · rcases hW2 with h | h <;> exact h rfl
        · split at hW2
          · rcases hW2 with h | h <;> simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState] at h
          · split at hW2
            · rcases hW2 with h | h <;> exact h rfl
            · rcases hW2 with h | h <;> simp [fix7bEmptyAcyclicState, execAlloc, fix7bEmptyState] at h
    poll_if_pending_flushes_major := fun t hpoll _ _ _ => hpoll
    explicit_major_executes := fun _ hexp => by cases hexp
    pending_major_sticky := fun t hp hmaj _ => by
      by_cases h1 : t = 2 * N - 1
      · subst h1
        have heq : 2 * N - 1 + 1 = 2 * N := by omega
        have hne1 : 2 * N ≠ 2 * N - 1 := by omega
        simp [heq, hne1]
      · by_cases h2 : t = 2 * N
        · subst h2; simp at hmaj
        · simp [h1, h2] at hp
    pending_major_flushes := fun t hp _ hcf _ => by
      by_cases h1 : t = 2 * N - 1
      · subst h1; simp [DeferGate.canFlush] at hcf
      · by_cases h2 : t = 2 * N
        · subst h2; simp
        · simp [h1, h2] at hp
    bounded_deferral_flush := fun t hp hwin => by
      by_cases h1 : t = 2 * N - 1
      · subst h1
        refine ⟨2 * N, by omega, by omega, Or.inr (by simp), ?_⟩
        have hne1 : 2 * N ≠ 2 * N - 1 := by omega
        simp [hne1, DeferGate.canFlush]
      · by_cases h2 : t = 2 * N
        · subst h2
          have hmaj := (hwin (2 * N) (Nat.le_refl _) (by omega)).1
          simp at hmaj
        · simp [h1, h2] at hp }

/-- **Strict Separation Witness (`pureAcyclicServiceStream_satisfies_total_alloc_not_F2_W`)**:
    For EVERY `B_bytes ≥ 1`, EVERY acyclic allocation size `b_bytes ≥ 1`, ANY admissible
    `SurvivorOperator U`, and ANY Major collection mode `mode` (full-drain, wide CSR, narrow CSR):
    Starting from `fix7bDetachedCycleState` (`WF`, detached unreachable cycle `U(σ_0) = {0}`),
    on the pure acyclic service stream (`MayCycle = false` type-`4` allocations of `b_bytes` bytes,
    `0` cycle-capable allocations ever):
    1. **Without `--sscc-total-alloc-backstop`** (`pureAcyclicNoBackstopTrace`):
       `0` cycle-capable allocations occur, **`OpFairF2_W` FAILS** (non-vacuously!), and the detached
       cycle `0` leaks forever (`∀ t, 0 ∈ liveIds ∧ Unreachable 0`);
    2. **With `--sscc-total-alloc-backstop=B_bytes`** (`pureAcyclicBackstopTrace`):
       - `0` cycle-capable allocations ever occur (`∀ t, isCycAlloc t = false`),
       - Pure acyclic byte allocations are unbounded across ALL suffixes
         (`∀ t1, ∃ m, cumAllocBytes tr t1 m ≥ B_bytes`),
       - `FairF2_total_alloc tr 0` holds,
       - Within `N = ⌈B_bytes / b_bytes⌉` acyclic allocations (`t_exec = 2 * N`), `MajorGC` fires
         and reclaims **100% of `U(σ_0)`** (`∀ o, Unreachable σ_0 o → o ∉ liveIds`, `U(σ*) = ∅`,
         and `verifyFullRescanGammaCount = 0`)! -/
theorem pureAcyclicServiceStream_satisfies_total_alloc_not_F2_W
    (B_bytes b_bytes : Nat) (hB : B_bytes ≥ 1) (hb : b_bytes ≥ 1)
    (U : SurvivorOperator dir4bTG) (mode : DfsFvsMajorMode) :
    let trNo := pureAcyclicNoBackstopTrace
    let trYes := pureAcyclicBackstopTrace B_bytes b_bytes hB hb U mode
    let N := (B_bytes + b_bytes - 1) / b_bytes
    -- (1) Without backstop: `FairF2_W` fails and detached cycle `0` leaks forever
    (∀ t, trNo.isCycAlloc t = false) ∧
    (¬ OpFairF2_W trNo 0) ∧
    (∀ t, 0 ∈ (trNo.state t).liveIds ∧ SafeState.Unreachable dir4bTG (trNo.state t) 0) ∧
    -- (2) With total-alloc backstop: `0` cycle-capable allocs, unbounded acyclic bytes,
    --     `FairF2_total_alloc` holds, and `MajorGC` reclaims 100% of `U(σ_0)`!
    (∀ t, trYes.isCycAlloc t = false) ∧
    (∀ t1, ∃ m, cumAllocBytes trYes t1 m ≥ B_bytes) ∧
    FairF2_total_alloc trYes 0 ∧
    trYes.isMajor (2 * N) = true ∧
    (∀ o, SafeState.Unreachable dir4bTG (trYes.state 0) o →
      o ∉ (trYes.state (2 * N + 1)).liveIds) ∧
    (∀ o, ¬ SafeState.Unreachable dir4bTG (trYes.state (2 * N + 1)) o) ∧
    verifyFullRescanGammaCount dir4bTG (trYes.state (2 * N + 1)) = 0 := by
  intro trNo trYes N
  have hN_pos : N ≥ 1 := by
    dsimp only [N]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hN_ge : N * b_bytes ≥ B_bytes := by
    have hdiv := Nat.div_add_mod (B_bytes + b_bytes - 1) b_bytes
    have hmod := Nat.mod_lt (B_bytes + b_bytes - 1) (show 0 < b_bytes by omega)
    have : N * b_bytes + (B_bytes + b_bytes - 1) % b_bytes = B_bytes + b_bytes - 1 := by
      dsimp only [N]; rw [Nat.mul_comm]; exact hdiv
    omega
  -- Part 1: Without backstop, `OpFairF2_W` fails and `0` leaks forever
  have hno_F2W : ¬ OpFairF2_W trNo 0 := by
    intro hF2
    have hall : ∀ m, trNo.isMajor (0 + m) = false ∧
        ((trNo.state (0 + m)).sNew ≠ [] ∨ (trNo.state (0 + m)).sOld ≠ []) := by
      intro m
      refine ⟨rfl, Or.inr ?_⟩
      dsimp only [trNo, pureAcyclicNoBackstopTrace]
      split <;> simp [fix7bDetachedCycleState, fix7bAcyclicAllocState, execAlloc]
    obtain ⟨m, hc, _⟩ := hF2 0 (Nat.le_refl 0) hall 1 (Nat.le_refl 1)
    cases hc
  have hno_leak : ∀ t, 0 ∈ (trNo.state t).liveIds ∧ SafeState.Unreachable dir4bTG (trNo.state t) 0 := by
    intro t
    dsimp only [trNo, pureAcyclicNoBackstopTrace]
    split
    · exact ⟨by decide, (fix7bDetachedCycleState_unreach_iff 0).mpr rfl⟩
    · exact ⟨by decide, fix7bAcyclicAllocState_unreach_0⟩
  -- Part 2: Unbounded acyclic bytes on `trYes` across EVERY suffix `t1`
  have hunbounded_bytes : ∀ t1, ∃ m, cumAllocBytes trYes t1 m ≥ B_bytes := by
    intro t1
    -- Every 2-step block starting at or after `2 * N + 1` allocates `b_bytes` bytes!
    have hstart : ∃ s ≥ t1, s ≥ 2 * N + 1 ∧ (s - (2 * N + 1)) % 2 = 0 := by
      let base := max t1 (2 * N + 1)
      by_cases hev : (base - (2 * N + 1)) % 2 = 0
      · exact ⟨base, Nat.le_max_left .., Nat.le_max_right .., hev⟩
      · exact ⟨base + 1, by omega, by omega, by omega⟩
    obtain ⟨s, hs1, hs2, hsev⟩ := hstart
    have hpair : ∀ k, cumAllocBytes trYes t1 ((s - t1) + 2 * k) ≥ k * b_bytes := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have heq1 : (s - t1) + 2 * (k + 1) = ((s - t1) + 2 * k) + 1 + 1 := by omega
        rw [heq1]
        simp only [cumAllocBytes]
        have hidx : t1 + ((s - t1) + 2 * k) = s + 2 * k := by omega
        have hgt : ¬ (s + 2 * k < 2 * N) := by omega
        have hne : s + 2 * k ≠ 2 * N := by omega
        have hev_k : (s + 2 * k - (2 * N + 1)) % 2 = 0 := by omega
        have halloc_k : trYes.allocBytes (t1 + ((s - t1) + 2 * k)) = b_bytes := by
          rw [hidx]
          change (if s + 2 * k < 2 * N then _ else if s + 2 * k = 2 * N then 0
                  else if (s + 2 * k - (2 * N + 1)) % 2 = 0 then b_bytes else 0) = b_bytes
          simp [hgt, hne, hev_k]
        rw [halloc_k]
        have hmul : (k + 1) * b_bytes = k * b_bytes + b_bytes := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
    exact ⟨(s - t1) + 2 * N, Nat.le_trans hN_ge (hpair N)⟩
  have hF2_yes : FairF2_total_alloc trYes 0 := fun t1 _ _ => Or.inl (hunbounded_bytes t1)
  have hmaj_yes : trYes.isMajor (2 * N) = true := by
    change decide (2 * N = 2 * N) = true; simp
  have hstate0 : trYes.state 0 = fix7bDetachedCycleState := by
    let ctr := (runMajorMode dir4bTG U mode fix7bDetachedCycleState).allocCtr
    change (if 0 ≤ 2 * N then if 0 % 2 = 0 then fix7bDetachedCycleState else fix7bAcyclicAllocState
            else if 0 = 2 * N + 1 then fix7bEmptyState ctr
            else if 0 = 2 * N + 2 then fix7bEmptyAcyclicState ctr
            else if (0 - (2 * N + 1)) % 2 = 0 then fix7bEmptyState 0 else fix7bEmptyAcyclicState 0) =
      fix7bDetachedCycleState
    simp
  have hstate_after : trYes.state (2 * N + 1) = runMajorMode dir4bTG U mode fix7bDetachedCycleState := by
    let ctr := (runMajorMode dir4bTG U mode fix7bDetachedCycleState).allocCtr
    have hgt : ¬ (2 * N + 1 ≤ 2 * N) := by omega
    change (if 2 * N + 1 ≤ 2 * N then if (2 * N + 1) % 2 = 0 then fix7bDetachedCycleState else fix7bAcyclicAllocState
            else if 2 * N + 1 = 2 * N + 1 then fix7bEmptyState ctr
            else if 2 * N + 1 = 2 * N + 2 then fix7bEmptyAcyclicState ctr
            else if (2 * N + 1 - (2 * N + 1)) % 2 = 0 then fix7bEmptyState 0 else fix7bEmptyAcyclicState 0) =
      runMajorMode dir4bTG U mode fix7bDetachedCycleState
    simp only [hgt, ite_false, ite_true]
    exact (fix7bDetachedCycleState_major_eq_empty U mode).symm
  have hrec := runMajorMode_reclaims_all U mode fix7bDetachedCycleState_wf
  have hvf := runMajorMode_verify_full_rescan_zero U mode fix7bDetachedCycleState_wf
  refine ⟨fun _ => rfl, hno_F2W, hno_leak, fun _ => rfl, hunbounded_bytes, hF2_yes, hmaj_yes,
    ?_, ?_, ?_⟩
  · rw [hstate0, hstate_after]; exact hrec.2.2
  · rw [hstate_after]; exact hrec.2.1
  · rw [hstate_after]; exact hvf

/-! ### 5.14.4 Quiescent Zero-Allocation Boundary Theorem (Sharpness Without Background Timers) -/

/-- Exact no-spontaneous-GC discipline (no wall-clock background timer):
    - `MajorGC` executes at step `t` ONLY if `pending = .major` or `isExplicitMajor t = true`;
    - `pending` can transition from `.none` to `.major` at `t + 1` ONLY if an allocation occurred
      (`allocBytes t ≥ 1`) or `isExplicitMajor t = true`. -/
structure NoBackgroundTimerDiscipline {TG : TypeGraph} (tr : TotalAllocBackstopTrace TG) : Prop where
  no_spontaneous_major : ∀ t, tr.isMajor t = true →
    (tr.gate t).pending = .major ∨ tr.isExplicitMajor t = true
  no_spontaneous_latch : ∀ t, (tr.gate t).pending = .none →
    tr.allocBytes t = 0 → tr.isExplicitMajor t = false →
    (tr.gate (t + 1)).pending = .none

/-- Concrete quiescent zero-allocation trace over `dir4bTG` for ANY `B_bytes ≥ 1`:
    starts at `fix7bDetachedCycleState` (`U(σ_0) = {0} ≠ ∅`, `totalAllocBytes = 0 < B_bytes`),
    executes only 0-byte non-allocating steps (`storeMoveNullOrOOB Val.null`), `0` explicit GC calls,
    and `0` background timers. -/
def quiescentZeroAllocTrace (B_bytes : Nat) (hB : B_bytes ≥ 1) :
    TotalAllocBackstopTrace dir4bTG where
  state := fun _ => fix7bDetachedCycleState
  wf := fun _ => fix7bDetachedCycleState_wf
  B_bytes := B_bytes
  B_bytes_pos := hB
  maxDeferSteps := 0
  totalAllocBytes := fun _ => 0
  allocBytes := fun _ => 0
  isCycAlloc := fun _ => false
  isAcyclicAlloc := fun _ => false
  isMajor := fun _ => false
  isMinor := fun _ => false
  isPollIfPending := fun _ => false
  isExplicitMajor := fun _ => false
  gate := fun _ => ⟨0, 0, false, .none⟩
  flushPoint := fun _ => true
  step_minor := fun _ h => by cases h
  step_major := fun _ h => by cases h
  step_mutator := fun _ _ _ =>
    ValidProgramStepNonGC.storeMoveNullOrOOB (y := Val.null) (fun _ h => by cases h)
  alloc_disjoint := fun _ ⟨h, _⟩ => by cases h
  alloc_zero_on_gc := fun _ h => by rcases h with h | h <;> cases h
  alloc_bytes_pos_iff := fun _ => by simp
  totalAllocBytes_reset_major := fun _ h => by cases h
  totalAllocBytes_reset_W_empty := fun _ _ _ => rfl
  totalAllocBytes_step_W_nonempty := fun _ _ _ _ => rfl
  backstop_threshold_latches := fun _ _ h => by omega
  poll_if_pending_flushes_major := fun _ h => by cases h
  explicit_major_executes := fun _ h => by cases h
  pending_major_sticky := fun _ h => by cases h
  pending_major_flushes := fun _ h => by cases h
  bounded_deferral_flush := fun _ h => by cases h

/-- **Quiescent Zero-Allocation Boundary Theorem (`quiescent_zero_alloc_no_timer_boundary`)**
    (Sharpness of `FairF2_total_alloc` without wall-clock background timers — Closing M3 & Q3):
    1. **General trace sharpness**: Under `NoBackgroundTimerDiscipline`, if at `t0` a trace has
       `totalAllocBytes t0 < tr.B_bytes`, `(tr.gate t0).pending = .none`, and across a quiescent
       suffix `∀ t ≥ t0, allocBytes t = 0 ∧ isExplicitMajor t = false ∧ W(state t) ≠ ∅`, then for
       EVERY `t ≥ t0`, `totalAllocBytes t = totalAllocBytes t0 < tr.B_bytes`, `(tr.gate t).pending = .none`,
       and `tr.isMajor t = false` (zero automatic Major GCs ever fire without allocations or explicit calls!);
    2. **Concrete detached-cycle witness & deterministic recovery**: For ANY `B_bytes ≥ 1`,
       ANY admissible `U : SurvivorOperator dir4bTG`, and ANY `mode : DfsFvsMajorMode`:
       - `trQ := quiescentZeroAllocTrace B_bytes hB` satisfies `NoBackgroundTimerDiscipline`,
       - `0` bytes are ever allocated (`∀ t, trQ.allocBytes t = 0`),
       - `∀ t, trQ.totalAllocBytes t = 0 ∧ trQ.totalAllocBytes t < B_bytes`,
       - `∀ t, trQ.isMajor t = false`,
       - `¬ FairF2_total_alloc trQ 0` (exact sharpness of `FairF2_total_alloc`!),
       - `∀ t, 0 ∈ (trQ.state t).liveIds ∧ SafeState.Unreachable dir4bTG (trQ.state t) 0`
         (`U(σ_0) = {0}` remains uncollected throughout quiescence!),
       - AND deterministic recovery holds upon explicit `gc_collect()` / `exit_cleanup`
         (`runMajorMode dir4bTG U mode fix7bDetachedCycleState` achieves `0 ∉ liveIds`, `U = ∅`,
         `verifyFullRescanGammaCount = 0`), OR upon the next allocation batch crossing `B_bytes`
         (by `pureAcyclicServiceStream_satisfies_total_alloc_not_F2_W`). -/
theorem quiescent_zero_alloc_no_timer_boundary :
    -- (1) General trace-level sharpness under `NoBackgroundTimerDiscipline`
    (∀ {TG : TypeGraph} (tr : TotalAllocBackstopTrace TG)
      (_hnoTimer : NoBackgroundTimerDiscipline tr) (t0 : Nat),
      tr.totalAllocBytes t0 < tr.B_bytes →
      (tr.gate t0).pending = .none →
      (∀ t ≥ t0, tr.allocBytes t = 0 ∧ tr.isExplicitMajor t = false ∧
        ((tr.state t).sNew ≠ [] ∨ (tr.state t).sOld ≠ [])) →
      ∀ t ≥ t0,
        tr.totalAllocBytes t = tr.totalAllocBytes t0 ∧
        tr.totalAllocBytes t < tr.B_bytes ∧
        (tr.gate t).pending = .none ∧
        tr.isMajor t = false) ∧
    -- (2) Concrete detached-cycle counterexample + deterministic explicit/exit recovery
    (∀ (B_bytes : Nat) (hB : B_bytes ≥ 1)
      (U : SurvivorOperator dir4bTG) (mode : DfsFvsMajorMode),
      let trQ := quiescentZeroAllocTrace B_bytes hB
      NoBackgroundTimerDiscipline trQ ∧
      (∀ t, trQ.allocBytes t = 0) ∧
      (∀ t, trQ.totalAllocBytes t = 0 ∧ trQ.totalAllocBytes t < B_bytes) ∧
      (∀ t, trQ.isMajor t = false) ∧
      (¬ FairF2_total_alloc trQ 0) ∧
      (∀ t, 0 ∈ (trQ.state t).liveIds ∧ SafeState.Unreachable dir4bTG (trQ.state t) 0) ∧
      (let σ_clean := runMajorMode dir4bTG U mode (trQ.state 0)
       WF dir4bTG σ_clean ∧
       0 ∉ σ_clean.liveIds ∧
       (∀ o, ¬ SafeState.Unreachable dir4bTG σ_clean o) ∧
       verifyFullRescanGammaCount dir4bTG σ_clean = 0)) := by
  constructor
  · intro TG tr hnoTimer t0 hlt0 hpend0 hquiesc
    have hind : ∀ d,
        tr.totalAllocBytes (t0 + d) = tr.totalAllocBytes t0 ∧
        (tr.gate (t0 + d)).pending = .none ∧
        tr.isMajor (t0 + d) = false := by
      intro d
      induction d with
      | zero =>
        have hmaj0 : tr.isMajor t0 = false :=
          Bool.eq_false_iff.mpr fun hm => by
            rcases hnoTimer.no_spontaneous_major t0 hm with hp | hexp
            · rw [hpend0] at hp; cases hp
            · have hf := (hquiesc t0 (Nat.le_refl _)).2.1
              rw [hf] at hexp; cases hexp
        exact ⟨by simp, by simpa using hpend0, by simpa using hmaj0⟩
      | succ d ih =>
        obtain ⟨hbytes_d, hpend_d, hmaj_d⟩ := ih
        have hqd := hquiesc (t0 + d) (by omega)
        have hqs := hquiesc (t0 + d + 1) (by omega)
        have heq : t0 + (d + 1) = t0 + d + 1 := by omega
        rw [heq]
        have hbytes_s : tr.totalAllocBytes (t0 + d + 1) = tr.totalAllocBytes t0 := by
          rw [tr.totalAllocBytes_step_W_nonempty (t0 + d) hmaj_d hqd.2.2 hqs.2.2,
            hbytes_d, hqd.1, Nat.add_zero]
        have hpend_s : (tr.gate (t0 + d + 1)).pending = .none :=
          hnoTimer.no_spontaneous_latch (t0 + d) hpend_d hqd.1 hqd.2.1
        have hmaj_s : tr.isMajor (t0 + d + 1) = false :=
          Bool.eq_false_iff.mpr fun hm => by
            rcases hnoTimer.no_spontaneous_major (t0 + d + 1) hm with hp | hexp
            · rw [hpend_s] at hp; cases hp
            · rw [hqs.2.1] at hexp; cases hexp
        exact ⟨hbytes_s, hpend_s, hmaj_s⟩
    intro t ht
    have h := hind (t - t0)
    have heq : t0 + (t - t0) = t := by omega
    rw [heq] at h
    exact ⟨h.1, h.1 ▸ hlt0, h.2.1, h.2.2⟩
  · intro B_bytes hB U mode
    let trQ := quiescentZeroAllocTrace B_bytes hB
    have hnoT : NoBackgroundTimerDiscipline trQ :=
      ⟨(fun _ h => by cases h), fun _ _ _ _ => rfl⟩
    have hnotF2 : ¬ FairF2_total_alloc trQ 0 := by
      intro hF2
      have hall : ∀ m, trQ.isMajor (0 + m) = false ∧
          ((trQ.state (0 + m)).sNew ≠ [] ∨ (trQ.state (0 + m)).sOld ≠ []) :=
        fun _ => ⟨rfl, Or.inr (by simp [trQ, quiescentZeroAllocTrace, fix7bDetachedCycleState])⟩
      rcases hF2 0 (Nat.le_refl 0) hall with ⟨m, hbytes⟩ | ⟨_, hpoll, _, _⟩ | ⟨_, hexp, _⟩
      · have hzero : ∀ k, cumAllocBytes trQ 0 k = 0 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            change cumAllocBytes trQ 0 k + trQ.allocBytes (0 + k) = 0
            rw [ih]
            rfl
        rw [hzero m] at hbytes
        have hB' : trQ.B_bytes = B_bytes := rfl
        omega
      · cases hpoll
      · cases hexp
    have hrec := runMajorMode_reclaims_all U mode fix7bDetachedCycleState_wf
    have hvf := runMajorMode_verify_full_rescan_zero U mode fix7bDetachedCycleState_wf
    exact ⟨hnoT, fun _ => rfl, fun _ => ⟨rfl, by change 0 < B_bytes; omega⟩, fun _ => rfl, hnotF2,
      fun _ => ⟨by change 0 ∈ fix7bDetachedCycleState.liveIds; decide,
                (fix7bDetachedCycleState_unreach_iff 0).mpr rfl⟩,
      hrec.1, hrec.2.2 0 ((fix7bDetachedCycleState_unreach_iff 0).mpr rfl), hrec.2.1, hvf⟩

end StageFix7BTotalAllocBackstop

end SSCC
