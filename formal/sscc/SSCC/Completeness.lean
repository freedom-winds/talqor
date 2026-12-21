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

end SSCC
