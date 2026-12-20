import SSCC.Collector

/-!
# SSCC.Soundness — Parametric Collector Soundness & Full Invariant Preservation (Theorem 2)

Mechanizes `formal/sscc/SPEC.md` §5.3:
- **Zero False Reclamation (`reach_disjoint_gamma`)**: `Reach(σ) ∩ Γ = ∅` via a 6-line structural
  induction along root-anchored walks using Lemma 2.5(2) and Lemma 2.5(3).
- **White Isolation (`whiteGamma_no_incoming_outside`)**: every incoming edge to `Γ` originates
  inside `Γ`, and `supp(R) ∩ Γ = ∅`.
- **Phase 2b & Phase 3 Invariant Lemmas (`phase2bState_wf`, `phase3WhiteState_preRelease`)**:
  full preservation of `WF` (I1–I6) when `Γ = ∅`, and exact `PreReleaseWF` + `IsDFVS` setup prior
  to `CascadeRelease(Q_ext)` when `Γ ≠ ∅`.
- **Theorem 2 (`theorem_2_collectRound_sound`)**: Master parametric round soundness specification
  (`RoundSpec`) holding for ANY admissible `SurvivorOperator U`, any `fullDrain`, and any `P_extra`,
  including exact reachable-subgraph preservation, zero dangling pointers/witnesses, strict heap
  shrinkage `|V'| + |Γ| ≤ |V|`, full-drain witness inclusion `W(σ') ⊆ D`, and dirty-seed tracking
  for freed parents (supplying Theorems 3A, 3C, and 5).
- **Multi-Round Corollaries**: `theorem_2_minorGC_sound`, `theorem_2_majorGC_sound`, and
  `theorem_2_dirtySeedMajorGC_sound`.

Kernel-verified using only standard Lean 4 core logic (no holes or extra assumptions).
-/

namespace SSCC

/-! ## 5.3.1 Zero False Reclamation (`Reach(σ) ∩ Γ = ∅`) & White Isolation -/

section ReachDisjointAndWhiteIsolation

/-- Core inductive invariant for Zero False Reclamation: along any path `a ->* b` in `G_heap(σ)`,
    if the start satisfies `D a ∨ ¬ M a` and the end satisfies `M b`, then `D b` holds. -/
private theorem reach_into_M_enters_D {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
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

/-- **Zero False Reclamation (`SPEC.md` §5.3)**:
    No root-reachable object `x ∈ Reach(σ)` can ever belong to the white set `Γ = M \ D`. -/
theorem reach_disjoint_gamma {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {Seeds : ObjId → Prop} [DecidablePred (markGrayM TG σ Seeds)]
    {x : ObjId} (hreach : SafeState.Reach_heap TG σ x) :
    ¬ whiteGamma TG σ (markGrayM TG σ Seeds) x := by
  rintro ⟨hMx, hNotDx⟩
  obtain ⟨_, r0, hr0, hr⟩ := hreach
  have hstart : rescueD TG σ (markGrayM TG σ Seeds) r0 ∨ ¬ markGrayM TG σ Seeds r0 := by
    by_cases hMr0 : markGrayM TG σ Seeds r0
    · have htpos : trialRc TG σ (markGrayM TG σ Seeds) r0 > 0 :=
        (lemma_2_5_trialRc_pos_iff hwf hMr0).mpr (Or.inl hr0)
      exact Or.inl (rescueD0_subset_rescueD ⟨hMr0, htpos⟩)
    · exact Or.inr hMr0
  exact hNotDx (reach_into_M_enters_D hwf hr hstart hMx)

/-- **White Isolation (`SPEC.md` §5.3)**:
    Every `w ∈ Γ` has zero external roots (`roots w = 0`) and every incoming heap edge to `w`
    originates strictly inside `Γ`. -/
theorem whiteGamma_isolated {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {Seeds : ObjId → Prop} [DecidablePred (markGrayM TG σ Seeds)]
    {w : ObjId} (hw : whiteGamma TG σ (markGrayM TG σ Seeds) w) :
    σ.roots w = 0 ∧
    ∀ e ∈ (σ.G_heap TG).edges, e.dst = w → whiteGamma TG σ (markGrayM TG σ Seeds) e.src := by
  have htr0 : trialRc TG σ (markGrayM TG σ Seeds) w = 0 :=
    Classical.byContradiction fun hne =>
      hw.2 (rescueD0_subset_rescueD ⟨hw.1, Nat.pos_of_ne_zero hne⟩)
  have hexact := lemma_2_5_trialRc_exact hwf hw.1
  constructor
  · omega
  · intro e he hdst
    have hsrcM : markGrayM TG σ Seeds e.src :=
      Classical.byContradiction fun hnotM => by
        have hpos : 0 < inDegIn (σ.G_heap TG) (fun u => ¬ markGrayM TG σ Seeds u) w :=
          (inDegIn_pos_iff (σ.G_heap TG) _ w).mpr ⟨e, he, hnotM, hdst⟩
        omega
    have hsrcNotD : ¬ rescueD TG σ (markGrayM TG σ Seeds) e.src := fun hsrcD =>
      hw.2 (lemma_2_5_D_out_closed hsrcD ⟨e, he, rfl, hdst⟩ (markGrayM_subset_cyc hw.1))
    exact ⟨hsrcM, hsrcNotD⟩

/-- Helper: if `G'` is a subgraph of `G` keeping all vertices reachable from `roots` and all
    outgoing edges of surviving vertices, then `Reach_heap TG σ' o ↔ Reach_heap TG σ o`. -/
theorem reach_heap_iff_of_surviving_subgraph {TG : TypeGraph} {σ σ' : SafeState}
    (hsub : IsSubgraph (σ'.G_heap TG) (σ.G_heap TG))
    (hroots : σ'.roots = σ.roots)
    (hreach_live : ∀ o, SafeState.Reach_heap TG σ o → o ∈ σ'.liveIds)
    (hslots : ∀ o, o ∈ σ'.liveIds → ∀ r', σ'.heap o = some r' →
      ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.slots = r.slots)
    (hroot_cl : ∀ o, σ.rootSupp o → o ∈ σ.liveIds) :
    ∀ o, SafeState.Reach_heap TG σ' o ↔ SafeState.Reach_heap TG σ o := by
  have hwalk_fwd : ∀ a b, SafeState.Reach_heap TG σ a → Reach (σ.G_heap TG) a b →
      Reach (σ'.G_heap TG) a b := by
    intro a b ha hr
    induction hr with
    | refl => exact Reach.refl _
    | @step x y w hadj _ ih =>
      have hy_reach : SafeState.Reach_heap TG σ y := by
        obtain ⟨_, r0, hr0, hra⟩ := ha
        exact ⟨hadj.dst_mem, r0, hr0, hra.trans (Reach.single hadj)⟩
      have hx_live' : x ∈ σ'.liveIds := hreach_live x ha
      have hy_live' : y ∈ σ'.liveIds := hreach_live y hy_reach
      obtain ⟨e, he, rfl, rfl⟩ := hadj
      obtain ⟨r, hr_x, hs, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he
      have hsome' : (σ'.heap e.src).isSome := (σ'.heap_dom e.src).mpr hx_live'
      cases hr' : σ'.heap e.src with
      | none => simp [hr'] at hsome'
      | some r' =>
        obtain ⟨r0, hr0, hty, hsl⟩ := hslots e.src hx_live' r' hr'
        rw [hr_x] at hr0; cases hr0
        have he' : e ∈ (σ'.G_heap TG).edges :=
          SafeState.mem_heapEdges_iff.mpr ⟨r', hr', hty ▸ hs, hsl ▸ hval, hy_live'⟩
        exact Reach.step ⟨e, he', rfl, rfl⟩ (ih hy_reach)
  intro o
  constructor
  · rintro ⟨ho', r0, hr0', hr'⟩
    have hr0 : σ.rootSupp r0 := by unfold SafeState.rootSupp at hr0' ⊢; rw [← hroots]; exact hr0'
    exact ⟨hsub.1 o ho', r0, hr0, hr'.mono hsub.2⟩
  · intro hreach
    obtain ⟨ho0, r0, hr0, hr⟩ := hreach
    have hr0_reach : SafeState.Reach_heap TG σ r0 := ⟨hroot_cl r0 hr0, r0, hr0, Reach.refl r0⟩
    have hr0' : σ'.rootSupp r0 := by unfold SafeState.rootSupp at hr0 ⊢; rw [hroots]; exact hr0
    exact ⟨hreach_live o ⟨ho0, r0, hr0, hr⟩, r0, hr0', hwalk_fwd r0 o hr0_reach hr⟩

end ReachDisjointAndWhiteIsolation

/-! ## 5.3.2 Phase 2b (`Γ = ∅`) and Phase 3 (`Γ ≠ ∅`) Well-Formedness Lemmas -/

section Phase2bAndPhase3

private theorem phase2bState_G_heap_edges {TG : TypeGraph} (σ : SafeState) (fullDrain : Bool)
    (S_old2 : ObjId → Prop) [DecidablePred S_old2] (e : Edge ObjId SlotId) :
    e ∈ ((phase2bState σ fullDrain S_old2).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
  simp only [SafeState.G_heap, SafeState.mem_heapEdges_iff, phase2bState]
  constructor
  · rintro ⟨r', hr', hs, hval, hdst⟩
    rw [Option.map_eq_some_iff] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'
    exact ⟨r, hr, hs, hval, hdst⟩
  · rintro ⟨r, hr, hs, hval, hdst⟩
    exact ⟨{ r with inWitness := decide (S_old2 e.src) }, by simp [hr], hs, hval, hdst⟩

/-- When `Γ = ∅`, `phase2bState` preserves full `WF TG` (all of I1–I6) provided `S_old2 ⊆ V_cyc(σ)`
    and `IsDFVS (G_heap σ) S_old2`. -/
theorem phase2bState_wf {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    (fullDrain : Bool) (S_old2 : ObjId → Prop) [DecidablePred S_old2]
    (hS_cyc : ∀ v, S_old2 v → σ.isCycObj TG v = true)
    (hS_dfvs : IsDFVS (σ.G_heap TG) S_old2) :
    WF TG (phase2bState σ fullDrain S_old2) := by
  let σ2 := phase2bState σ fullDrain S_old2
  have hE := phase2bState_G_heap_edges (TG := TG) σ fullDrain S_old2
  have hW : ∀ o, σ2.witnesses o ↔ o ∈ σ.liveIds ∧ S_old2 o := by
    intro o
    simp only [SafeState.witnesses, σ2, phase2bState, List.not_mem_nil, false_or,
      List.mem_filter, decide_eq_true_eq]
  have hisArc : ∀ o, σ2.isArc o = σ.isArc o := by
    intro o; unfold SafeState.isArc; simp only [σ2, phase2bState]
    cases σ.heap o <;> simp
  have hisCyc : ∀ o, σ2.isCycObj TG o = σ.isCycObj TG o := by
    intro o; unfold SafeState.isCycObj; simp only [σ2, phase2bState]
    cases σ.heap o <;> simp
  exact {
    slots_dom := fun o r' hr' => by
      simp only [phase2bState, Option.map_eq_some_iff] at hr'
      obtain ⟨r, hr, rfl⟩ := hr'; exact hwf.slots_dom o r hr
    i1_arc_accounting := fun o r' hr' himm => by
      have hin := inDeg_eq_of_same_edges hE o
      change r'.rc = inDeg (σ2.G_heap TG) o + σ.roots o
      rw [hin]
      simp only [phase2bState, Option.map_eq_some_iff] at hr'
      obtain ⟨r, hr, rfl⟩ := hr'; exact hwf.i1_arc_accounting o r hr himm
    i1_immortal := fun o r' hr' himm => by
      simp only [phase2bState, Option.map_eq_some_iff] at hr'
      obtain ⟨r, hr, rfl⟩ := hr'; exact hwf.i1_immortal o r hr himm
    i2_live_pos := fun o r' hr' => by
      simp only [phase2bState, Option.map_eq_some_iff] at hr'
      obtain ⟨r, hr, rfl⟩ := hr'; exact hwf.i2_live_pos o r hr
    i3_root_closure := hwf.i3_root_closure
    i3_heap_closure := fun o r' s v hr' hs hval => by
      simp only [phase2bState, Option.map_eq_some_iff] at hr'
      obtain ⟨r, hr, rfl⟩ := hr'; exact hwf.i3_heap_closure o r s v hr hs hval
    i3_weak_closure := fun cb wr hcb => by
      have ⟨hc, ht⟩ := hwf.i3_weak_closure cb wr hcb
      exact ⟨hc, fun o ho => by rw [hisArc]; exact ht o ho⟩
    i3_weak_unique := fun o r' hr' => by
      simp only [phase2bState, Option.map_eq_some_iff] at hr'
      obtain ⟨r, hr, rfl⟩ := hr'; exact hwf.i3_weak_unique o r hr
    i4_disjoint := fun _ ⟨h, _⟩ => by cases h
    i4_subset_cyc := fun o hw => by
      rw [hisCyc]; exact hS_cyc o ((hW o).mp hw).2
    i4_header_bit := fun o r' hr' => by
      have ho_live : o ∈ σ.liveIds := (σ2.heap_dom o).mp (by rw [show σ2.heap o = some r' from hr']; rfl)
      rw [hW o]
      simp only [phase2bState, Option.map_eq_some_iff] at hr'
      obtain ⟨r, _, rfl⟩ := hr'
      simp [ho_live]
    i5_dfvs := fun v hcyc => by
      have hsub : ∀ e ∈ (inducedSubgraph (σ2.G_heap TG) (fun x => ¬ σ2.witnesses x)).edges,
          e ∈ (inducedSubgraph (σ.G_heap TG) (fun x => ¬ S_old2 x)).edges := by
        intro e he
        have ⟨he2, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
        have he0 := (hE e).mp he2
        have ⟨hsrc_l, hdst_l⟩ := (σ.G_heap TG).edges_valid e he0
        exact mem_inducedSubgraph_edges.mpr
          ⟨he0, fun hs => hns ((hW _).mpr ⟨hsrc_l, hs⟩), fun hd => hnd ((hW _).mpr ⟨hdst_l, hd⟩)⟩
      exact hS_dfvs v (hcyc.mono hsub)
    i6_prim_leaf_closure := fun e he ru' rv' hru' hrv' hprim => by
      simp only [phase2bState, Option.map_eq_some_iff] at hru' hrv'
      obtain ⟨ru, hru, rfl⟩ := hru'; obtain ⟨rv, hrv, rfl⟩ := hrv'
      exact hwf.i6_prim_leaf_closure e ((hE e).mp he) ru rv hru hrv hprim
    i6_type_graph := fun e he ru' rv' hru' hrv' hnp => by
      simp only [phase2bState, Option.map_eq_some_iff] at hru' hrv'
      obtain ⟨ru, hru, rfl⟩ := hru'; obtain ⟨rv, hrv, rfl⟩ := hrv'
      exact hwf.i6_type_graph e ((hE e).mp he) ru rv hru hrv hnp
  }

/-- Edges of `phase3WhiteState` are exactly edges of `G_heap(σ)` whose endpoints avoid `Γ`. -/
theorem phase3WhiteState_G_heap_edges {TG : TypeGraph} (σ : SafeState) (fullDrain : Bool)
    (S_old3 Gamma : ObjId → Prop) [DecidablePred S_old3] [DecidablePred Gamma]
    (e : Edge ObjId SlotId) :
    e ∈ ((phase3WhiteState σ fullDrain S_old3 Gamma).G_heap TG).edges ↔
      e ∈ (σ.G_heap TG).edges ∧ ¬ Gamma e.src ∧ ¬ Gamma e.dst := by
  simp only [SafeState.G_heap, SafeState.mem_heapEdges_iff, phase3WhiteState,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨r', hr', hs, hval, hdst_l, hdst_ng⟩
    by_cases hg : Gamma e.src
    · simp [hg] at hr'
    · simp only [hg, ite_false, Option.map_eq_some_iff] at hr'
      obtain ⟨r, hr, rfl⟩ := hr'
      exact ⟨⟨r, hr, hs, hval, hdst_l⟩, hg, hdst_ng⟩
  · rintro ⟨⟨r, hr, hs, hval, hdst_l⟩, hsrc_ng, hdst_ng⟩
    exact ⟨{ r with inWitness := decide (S_old3 e.src) }, by simp [hsrc_ng, hr], hs, hval, hdst_l, hdst_ng⟩

/-- Under White Isolation (`Γ` has no incoming edges from outside `Γ` and `roots = 0` on `Γ`),
    `phase3WhiteState` satisfies `PreReleaseWF TG σ_w Q_ext` AND `IsDFVS (σ_w.G_heap TG) σ_w.witnesses`. -/
theorem phase3WhiteState_preRelease {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    (fullDrain : Bool) (S_old3 Gamma : ObjId → Prop)
    [DecidablePred S_old3] [DecidablePred Gamma]
    (hiso : ∀ w, Gamma w → σ.roots w = 0 ∧ ∀ e ∈ (σ.G_heap TG).edges, e.dst = w → Gamma e.src)
    (hS3_cyc : ∀ v, S_old3 v → σ.isCycObj TG v = true ∧ ¬ Gamma v)
    (hS3_dfvs : IsDFVS (inducedSubgraph (σ.G_heap TG) (fun v => ¬ Gamma v)) S_old3) :
    let σw := phase3WhiteState σ fullDrain S_old3 Gamma
    let Q := phase3QExt TG σ Gamma
    PreReleaseWF TG σw Q ∧
    IsDFVS (σw.G_heap TG) σw.witnesses ∧
    (∀ o, SafeState.Reach_heap TG σ o → ¬ Gamma o) ∧
    (∀ o, SafeState.Reach_heap TG σ o → SafeState.Reach_heap TG σw o) := by
  intro σw Q
  have hE := phase3WhiteState_G_heap_edges (TG := TG) σ fullDrain S_old3 Gamma
  have hW : ∀ o, σw.witnesses o ↔ o ∈ σ.liveIds ∧ ¬ Gamma o ∧ S_old3 o := by
    intro o
    simp only [SafeState.witnesses, σw, phase3WhiteState, List.not_mem_nil, false_or,
      List.mem_filter, decide_eq_true_eq, and_assoc]
  have hisArc : ∀ o, σw.isArc o = true ↔ ¬ Gamma o ∧ σ.isArc o = true := by
    intro o
    unfold SafeState.isArc
    simp only [σw, phase3WhiteState]
    by_cases hg : Gamma o
    · simp [hg]
    · simp only [hg, ite_false, not_false_eq_true, true_and]
      cases σ.heap o <;> simp
  have hisCyc : ∀ o, σw.isCycObj TG o = true ↔ ¬ Gamma o ∧ σ.isCycObj TG o = true := by
    intro o
    unfold SafeState.isCycObj
    simp only [σw, phase3WhiteState]
    by_cases hg : Gamma o
    · simp [hg]
    · simp only [hg, ite_false, not_false_eq_true, true_and]
      cases σ.heap o <;> simp
  have hinDeg_w : ∀ z, ¬ Gamma z →
      inDeg (σw.G_heap TG) z = inDegIn (σ.G_heap TG) (fun u => ¬ Gamma u) z := by
    intro z hngz
    unfold inDeg inDegIn
    apply list_filter_length_eq_of_perm_mem
      (list_nodup_filter (σw.G_heap TG).edges_nodup _)
      (list_nodup_filter (σ.G_heap TG).edges_nodup _)
    intro e
    have hEw : e ∈ (σw.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges ∧ ¬ Gamma e.src ∧ ¬ Gamma e.dst := hE e
    simp only [List.mem_filter, decide_eq_true_eq, hEw]
    constructor
    · rintro ⟨⟨he, hns, _⟩, hdst⟩; exact ⟨he, hns, hdst⟩
    · rintro ⟨he, hns, hdst⟩; exact ⟨⟨he, hns, hdst ▸ hngz⟩, hdst⟩
  have hQ_count : ∀ z, ¬ Gamma z → σ.isArc z = true →
      Q.count z = inDegIn (σ.G_heap TG) Gamma z := by
    intro z hngz harc
    unfold Q phase3QExt inDegIn
    rw [list_map_dst_filter_count]
    apply cardIn_congr
    intro e _
    constructor
    · rintro ⟨⟨hgs, _, _⟩, hdst⟩; exact ⟨hgs, hdst⟩
    · rintro ⟨hgs, hdst⟩; exact ⟨⟨hgs, hdst ▸ hngz, hdst ▸ harc⟩, hdst⟩
  have hpre : PreReleaseWF TG σw Q := {
    slots_dom := fun o r' hr' => by
      simp only [σw, phase3WhiteState] at hr'
      by_cases hg : Gamma o
      · simp [hg] at hr'
      · simp only [hg, ite_false, Option.map_eq_some_iff] at hr'
        obtain ⟨r, hr, rfl⟩ := hr'; exact hwf.slots_dom o r hr
    modified_accounting := fun z r' hr' himm => by
      simp only [σw, phase3WhiteState] at hr'
      by_cases hg : Gamma z
      · simp [hg] at hr'
      · simp only [hg, ite_false, Option.map_eq_some_iff] at hr'
        obtain ⟨r, hr, rfl⟩ := hr'
        dsimp only at himm
        have harc : σ.isArc z = true := by simp [SafeState.isArc, hr, himm]
        have hacc := hwf.i1_arc_accounting z r hr himm
        have hsplit := inDeg_split (σ.G_heap TG) Gamma z
        rw [hinDeg_w z hg, hQ_count z hg harc]
        change r.rc = inDegIn (σ.G_heap TG) (fun u => ¬ Gamma u) z + σ.roots z + inDegIn (σ.G_heap TG) Gamma z
        omega
    i1_immortal := fun o r' hr' himm => by
      simp only [σw, phase3WhiteState] at hr'
      by_cases hg : Gamma o
      · simp [hg] at hr'
      · simp only [hg, ite_false, Option.map_eq_some_iff] at hr'
        obtain ⟨r, hr, rfl⟩ := hr'; exact hwf.i1_immortal o r hr himm
    i2_live_pos := fun o r' hr' => by
      simp only [σw, phase3WhiteState] at hr'
      by_cases hg : Gamma o
      · simp [hg] at hr'
      · simp only [hg, ite_false, Option.map_eq_some_iff] at hr'
        obtain ⟨r, hr, rfl⟩ := hr'; exact hwf.i2_live_pos o r hr
    i3_root_closure := fun o ho => by
      simp only [σw, phase3WhiteState, List.mem_filter, decide_eq_true_eq]
      refine ⟨hwf.i3_root_closure o ho, fun hg => ?_⟩
      have h0 := (hiso o hg).1
      change σ.roots o ≥ 1 at ho
      omega
    i3_heap_closure := fun o r' s v hr' hs hval => by
      simp only [σw, phase3WhiteState, List.mem_filter, decide_eq_true_eq] at hr' ⊢
      by_cases hg : Gamma o
      · simp [hg] at hr'
      · simp only [hg, ite_false, Option.map_eq_some_iff] at hr'
        obtain ⟨r, hr, rfl⟩ := hr'
        have hv_live := hwf.i3_heap_closure o r s v hr hs hval
        refine ⟨hv_live, fun hgv => ?_⟩
        have he : (⟨o, s, v⟩ : Edge ObjId SlotId) ∈ (σ.G_heap TG).edges :=
          SafeState.mem_heapEdges_iff.mpr ⟨r, hr, hs, hval, hv_live⟩
        exact hg ((hiso v hgv).2 ⟨o, s, v⟩ he rfl)
    i3_weak_closure := fun cb wr' hcb => by
      simp only [σw, phase3WhiteState, Option.map_eq_some_iff] at hcb
      obtain ⟨wr, hwr, heq⟩ := hcb
      have ⟨hc, ht⟩ := hwf.i3_weak_closure cb wr hwr
      cases htar : wr.target with
      | none =>
        simp only [htar] at heq; subst heq
        exact ⟨hc, fun o ho => by rw [htar] at ho; cases ho⟩
      | some o =>
        simp only [htar] at heq
        by_cases hg : Gamma o
        · simp only [hg, ite_true] at heq; subst heq
          exact ⟨hc, fun _ h => by cases h⟩
        · simp only [hg, ite_false] at heq; subst heq
          refine ⟨hc, fun x hx => ?_⟩
          rw [htar] at hx; cases hx
          exact (hisArc o).mpr ⟨hg, ht o htar⟩
    i3_weak_unique := fun o r' hr' => by
      simp only [σw, phase3WhiteState] at hr'
      by_cases hg : Gamma o
      · simp [hg] at hr'
      · simp only [hg, ite_false, Option.map_eq_some_iff] at hr'
        obtain ⟨r, hr, rfl⟩ := hr'
        rw [hwf.i3_weak_unique o r hr]
        constructor
        · rintro ⟨cb, wr, hcb, htar, huniq⟩
          refine ⟨cb, wr, ?_, htar, ?_⟩
          · simp only [σw, phase3WhiteState, hcb, Option.map_some, htar, hg, ite_false]
          · intro c' wr' hc' ht'
            simp only [σw, phase3WhiteState, Option.map_eq_some_iff] at hc'
            obtain ⟨wr0, hwr0, heq⟩ := hc'
            cases htar0 : wr0.target with
            | none => simp only [htar0] at heq; subst heq; rw [htar0] at ht'; cases ht'
            | some x =>
              simp only [htar0] at heq
              by_cases hgx : Gamma x
              · simp only [hgx, ite_true] at heq; subst heq; cases ht'
              · simp only [hgx, ite_false] at heq; subst heq; exact huniq c' wr0 hwr0 ht'
        · rintro ⟨cb, wr', hcb', htar', huniq'⟩
          simp only [σw, phase3WhiteState, Option.map_eq_some_iff] at hcb'
          obtain ⟨wr0, hwr0, heq⟩ := hcb'
          cases htar0 : wr0.target with
          | none => simp only [htar0] at heq; subst heq; rw [htar0] at htar'; cases htar'
          | some x =>
            simp only [htar0] at heq
            by_cases hgx : Gamma x
            · simp only [hgx, ite_true] at heq; subst heq; cases htar'
            · simp only [hgx, ite_false] at heq; subst heq
              refine ⟨cb, wr0, hwr0, htar', fun c' wr'' hc'' ht'' => ?_⟩
              have hc''_w : σw.weakCB c' = some wr'' := by
                simp only [σw, phase3WhiteState, hc'', Option.map_some, ht'', hg, ite_false]
              exact huniq' c' wr'' hc''_w ht''
    i4_disjoint := fun _ ⟨h, _⟩ => by cases h
    i4_subset_cyc := fun o hw => by
      obtain ⟨_, hng, hs3⟩ := (hW o).mp hw
      exact (hisCyc o).mpr ⟨hng, (hS3_cyc o hs3).1⟩
    i4_header_bit := fun o r' hr' => by
      have ho_live : o ∈ σw.liveIds := (σw.heap_dom o).mp (by simp [hr'])
      have ⟨ho_l0, hng⟩ := List.mem_filter.mp ho_live
      have hng' : ¬ Gamma o := of_decide_eq_true hng
      rw [hW o]
      simp only [σw, phase3WhiteState, hng', ite_false, Option.map_eq_some_iff] at hr'
      obtain ⟨r, _, rfl⟩ := hr'
      simp [ho_l0, hng']
    i6_prim_leaf_closure := fun e he ru' rv' hru' hrv' hprim => by
      obtain ⟨he0, hns, hnd⟩ := (hE e).mp he
      simp only [σw, phase3WhiteState, hns, hnd, ite_false, Option.map_eq_some_iff] at hru' hrv'
      obtain ⟨ru, hru, rfl⟩ := hru'; obtain ⟨rv, hrv, rfl⟩ := hrv'
      exact hwf.i6_prim_leaf_closure e he0 ru rv hru hrv hprim
    i6_type_graph := fun e he ru' rv' hru' hrv' hnp => by
      obtain ⟨he0, hns, hnd⟩ := (hE e).mp he
      simp only [σw, phase3WhiteState, hns, hnd, ite_false, Option.map_eq_some_iff] at hru' hrv'
      obtain ⟨ru, hru, rfl⟩ := hru'; obtain ⟨rv, hrv, rfl⟩ := hrv'
      exact hwf.i6_type_graph e he0 ru rv hru hrv hnp
    worklist_arc := fun z hz => by
      unfold Q phase3QExt at hz
      rw [List.mem_map] at hz
      obtain ⟨e, he, rfl⟩ := hz
      rw [List.mem_filter] at he
      have ⟨_, hng, harc⟩ := of_decide_eq_true he.2
      exact (hisArc e.dst).mpr ⟨hng, harc⟩
  }
  have hdfvs_w : IsDFVS (σw.G_heap TG) σw.witnesses := by
    intro v hcyc
    have hsub : ∀ e ∈ (inducedSubgraph (σw.G_heap TG) (fun x => ¬ σw.witnesses x)).edges,
        e ∈ (inducedSubgraph (inducedSubgraph (σ.G_heap TG) (fun x => ¬ Gamma x))
          (fun x => ¬ S_old3 x)).edges := by
      intro e he
      have ⟨hew, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
      obtain ⟨he0, hnsg, hndg⟩ := (hE e).mp hew
      have ⟨hsrc_l, hdst_l⟩ := (σ.G_heap TG).edges_valid e he0
      exact mem_inducedSubgraph_edges.mpr
        ⟨mem_inducedSubgraph_edges.mpr ⟨he0, hnsg, hndg⟩,
         fun hs => hns ((hW _).mpr ⟨hsrc_l, hnsg, hs⟩),
         fun hd => hnd ((hW _).mpr ⟨hdst_l, hndg, hd⟩)⟩
    exact hS3_dfvs v (hcyc.mono hsub)
  have hreach_ng : ∀ o, SafeState.Reach_heap TG σ o → ¬ Gamma o := by
    intro o ⟨_, r0, hr0, hr⟩ hgo
    have hwalk : ∀ a b, Reach (σ.G_heap TG) a b → Gamma b → Gamma a := by
      intro a b h
      induction h with
      | refl => exact id
      | step hadj _ ih =>
        intro hgb
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        exact hsrc ▸ (hiso _ (ih hgb)).2 e he hdst
    have hgr0 : Gamma r0 := hwalk r0 o hr hgo
    have h0 := (hiso r0 hgr0).1
    unfold SafeState.rootSupp at hr0
    omega
  have hreach_w : ∀ o, SafeState.Reach_heap TG σ o → SafeState.Reach_heap TG σw o := by
    have hsub_w : IsSubgraph (σw.G_heap TG) (σ.G_heap TG) :=
      ⟨fun v hv => (List.mem_filter.mp hv).1, fun e he => ((hE e).mp he).1⟩
    have hslots_w : ∀ o, o ∈ σw.liveIds → ∀ r', σw.heap o = some r' →
        ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.slots = r.slots := by
      intro o ho r' hr'
      have hng : ¬ Gamma o := of_decide_eq_true (List.mem_filter.mp ho).2
      simp only [σw, phase3WhiteState, hng, ite_false, Option.map_eq_some_iff] at hr'
      obtain ⟨r, hr, rfl⟩ := hr'; exact ⟨r, hr, rfl, rfl⟩
    have hlive_w : ∀ o, SafeState.Reach_heap TG σ o → o ∈ σw.liveIds := fun o hr =>
      List.mem_filter.mpr ⟨hr.1, decide_eq_true_eq.mpr (hreach_ng o hr)⟩
    intro o ho
    exact (reach_heap_iff_of_surviving_subgraph hsub_w rfl hlive_w hslots_w hwf.i3_root_closure o).mpr ho
  exact ⟨hpre, hdfvs_w, hreach_ng, hreach_w⟩

end Phase2bAndPhase3

/-! ## 5.3.3 Theorem 2 — Parametric Collector Soundness (`CollectRound`, `MinorGC`, `MajorGC`, `MajorGC_CSR`) -/

section Theorem2

/-- Auxiliary property of `cascadeReleaseFuel`: immortal objects (`isArc = false`) always survive,
    `hasWeak` is preserved on surviving objects, and `weakCB` invalidates exactly deleted targets. -/
private theorem cascadeReleaseFuel_immortal_and_weakCB (TG : TypeGraph) :
    ∀ fuel σ Q popped pops frees,
      (∀ z ∈ Q, σ.heap z = none ∨ σ.isArc z = true) →
      (∀ cb wr, σ.weakCB cb = some wr → ∀ o, wr.target = some o → o ∈ σ.liveIds) →
      let σ' := (cascadeReleaseFuel TG fuel σ Q popped pops frees).1
      (∀ o, o ∈ σ'.liveIds → o ∈ σ.liveIds) ∧
      (∀ o, o ∈ σ.liveIds → σ.isArc o = false → o ∈ σ'.liveIds) ∧
      (∀ o, o ∈ σ'.liveIds → ∀ r', σ'.heap o = some r' → ∃ r, σ.heap o = some r ∧ r'.hasWeak = r.hasWeak) ∧
      σ'.weakIds = σ.weakIds ∧
      (∀ cb, σ'.weakCB cb = (σ.weakCB cb).map (fun wr =>
        match wr.target with
        | some o => if o ∈ σ'.liveIds then wr else { wr with target := none }
        | none => wr)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro σ Q popped pops frees _ hwk
    dsimp only [cascadeReleaseFuel]
    refine ⟨fun _ h => h, fun _ h _ => h, fun _ _ r hr => ⟨r, hr, rfl⟩, rfl, fun cb => ?_⟩
    cases h : σ.weakCB cb with
    | none => rfl
    | some wr =>
      simp only [Option.map_some, Option.some.injEq]
      cases htar : wr.target with
      | none => rfl
      | some o => simp [hwk cb wr h o htar]
  | succ fuel ih =>
    intro σ Q popped pops frees hQ hwk
    cases Q with
    | nil =>
      dsimp only [cascadeReleaseFuel]
      refine ⟨fun _ h => h, fun _ h _ => h, fun _ _ r hr => ⟨r, hr, rfl⟩, rfl, fun cb => ?_⟩
      cases h : σ.weakCB cb with
      | none => rfl
      | some wr =>
        simp only [Option.map_some, Option.some.injEq]
        cases htar : wr.target with
        | none => rfl
        | some o => simp [hwk cb wr h o htar]
    | cons z rest =>
      dsimp only [cascadeReleaseFuel]
      cases hz : σ.heap z with
      | none =>
        simp only [cascadeStep, hz]
        exact ih σ rest (z :: popped) (pops + 1) frees
          (fun w hw => hQ w (List.mem_cons_of_mem z hw)) hwk
      | some rz =>
        have hz_arc : σ.isArc z = true := by
          rcases hQ z (List.mem_cons_self ..) with hnone | harc
          · rw [hz] at hnone; cases hnone
          · exact harc
        by_cases hgt : rz.rc > 1
        · simp only [cascadeStep, hz, hgt, ite_true]
          let σ1 := σ.setRc z (rz.rc - 1)
          have hQ1 : ∀ w ∈ rest, σ1.heap w = none ∨ σ1.isArc w = true := by
            intro w hw
            rcases hQ w (List.mem_cons_of_mem z hw) with hnone | harc
            · apply Or.inl
              unfold σ1 SafeState.setRc SafeState.updateObj
              by_cases hwz : w = z
              · subst hwz; rw [hz] at hnone; cases hnone
              · simp [hwz, hnone]
            · exact Or.inr (by rw [SafeState.setRc_isArc]; exact harc)
          have hrec := ih σ1 rest (z :: popped) (pops + 1) frees hQ1 hwk
          refine ⟨hrec.1, fun o ho himm => hrec.2.1 o ho (by rw [SafeState.setRc_isArc]; exact himm),
            fun o ho r' hr' => ?_, hrec.2.2.2.1, hrec.2.2.2.2⟩
          obtain ⟨r1, hr1, hhw⟩ := hrec.2.2.1 o ho r' hr'
          unfold σ1 SafeState.setRc SafeState.updateObj at hr1
          by_cases hoz : o = z
          · subst hoz; simp only [ite_true, Option.map_eq_some_iff] at hr1
            obtain ⟨r0, hr0, rfl⟩ := hr1; exact ⟨r0, hr0, hhw⟩
          · simp only [hoz, ite_false] at hr1; exact ⟨r1, hr1, hhw⟩
        · simp only [cascadeStep, hz, hgt, ite_false]
          let σ1 := σ.deleteObj z
          let Q1 := σ.arcChildren TG z ++ rest
          have hQ1 : ∀ w ∈ Q1, σ1.heap w = none ∨ σ1.isArc w = true := by
            intro w hw
            by_cases hwz : w = z
            · subst hwz; exact Or.inl (by simp [σ1, SafeState.deleteObj])
            · have hw_old : σ.heap w = none ∨ σ.isArc w = true := by
                cases List.mem_append.mp hw with
                | inl hch => exact Or.inr (SafeState.arcChildren_mem_isArc hch)
                | inr hr => exact hQ w (List.mem_cons_of_mem z hr)
              rcases hw_old with hnone | harc
              · exact Or.inl (by simp [σ1, SafeState.deleteObj, hwz, hnone])
              · exact Or.inr (by unfold σ1 SafeState.deleteObj SafeState.isArc; simp only [hwz, ite_false]; exact harc)
          have hwk1 : ∀ cb wr, σ1.weakCB cb = some wr → ∀ o, wr.target = some o → o ∈ σ1.liveIds := by
            intro cb wr hcb o htar
            simp only [σ1, SafeState.deleteObj, Option.map_eq_some_iff] at hcb
            obtain ⟨wr0, hwr0, heq⟩ := hcb
            cases htar0 : wr0.target with
            | none =>
              simp only [htar0, reduceCtorEq, ite_false] at heq; subst heq
              rw [htar0] at htar; cases htar
            | some x =>
              by_cases hxz : x = z
              · subst hxz; simp only [htar0, ite_true] at heq; subst heq; cases htar
              · have hne : (some x : Option ObjId) ≠ some z := fun h => hxz (Option.some.inj h)
                simp only [htar0, hne, ite_false] at heq; subst heq
                rw [htar0] at htar; cases htar
                exact List.mem_filter.mpr ⟨hwk cb wr0 hwr0 o htar0, decide_eq_true_eq.mpr hxz⟩
          have hrec := ih σ1 Q1 (z :: popped) (pops + 1) (frees + 1) hQ1 hwk1
          refine ⟨fun o ho => (List.mem_filter.mp (hrec.1 o ho)).1, ?_, ?_, hrec.2.2.2.1, ?_⟩
          · intro o ho himm
            have hoz : o ≠ z := fun h => by subst h; rw [hz_arc] at himm; cases himm
            have ho1 : o ∈ σ1.liveIds := List.mem_filter.mpr ⟨ho, decide_eq_true_eq.mpr hoz⟩
            have himm1 : σ1.isArc o = false := by
              unfold σ1 SafeState.deleteObj SafeState.isArc; simp only [hoz, ite_false]; exact himm
            exact hrec.2.1 o ho1 himm1
          · intro o ho r' hr'
            obtain ⟨r1, hr1, hhw⟩ := hrec.2.2.1 o ho r' hr'
            have hoz : o ≠ z := of_decide_eq_true (List.mem_filter.mp (hrec.1 o ho)).2
            simp only [σ1, SafeState.deleteObj, hoz, ite_false] at hr1
            exact ⟨r1, hr1, hhw⟩
          · intro cb
            let σ' := (cascadeReleaseFuel TG fuel σ1 Q1 (z :: popped) (pops + 1) (frees + 1)).1
            change σ'.weakCB cb = Option.map (fun wr =>
              match wr.target with
              | some o => if o ∈ σ'.liveIds then wr else { target := none, weakCount := wr.weakCount }
              | none => wr) (σ.weakCB cb)
            rw [hrec.2.2.2.2 cb]
            have hwk_cb : σ1.weakCB cb = (σ.weakCB cb).map
                (fun wr => if wr.target = some z then { target := none, weakCount := wr.weakCount } else wr) := rfl
            rw [hwk_cb, Option.map_map]
            cases hcb : σ.weakCB cb with
            | none => rfl
            | some wr =>
              simp only [Option.map_some, Option.some.injEq, Function.comp_apply]
              cases htar : wr.target with
              | none => simp only [htar, reduceCtorEq, ite_false]
              | some o =>
                by_cases hoz : o = z
                · subst hoz
                  have hnot_in : o ∉ σ'.liveIds :=
                    fun hmem => of_decide_eq_true (List.mem_filter.mp (hrec.1 o hmem)).2 rfl
                  simp only [ite_true, hnot_in, ite_false]
                · have hne : (some o : Option ObjId) ≠ some z := fun h => hoz (Option.some.inj h)
                  simp only [htar, hne, ite_false]; rfl

/-- Complete soundness & behavioral postcondition of a single parametric `CollectRound`. -/
structure RoundSpec (TG : TypeGraph) (σ : SafeState) (fullDrain : Bool) (P_extra : ObjId → Prop)
    (σ' : SafeState) (k : Nat) (dirty : List ObjId) : Prop where
  wf' : WF TG σ'
  sub : IsSubgraph (σ'.G_heap TG) (σ.G_heap TG)
  roots_eq : σ'.roots = σ.roots
  reach_sub_live : ∀ o, SafeState.Reach_heap TG σ o → o ∈ σ'.liveIds
  immortal_survives : ∀ o, o ∈ σ.liveIds → σ.isArc o = false → o ∈ σ'.liveIds
  reach_iff : ∀ o, SafeState.Reach_heap TG σ' o ↔ SafeState.Reach_heap TG σ o
  unreach_iff : ∀ o, SafeState.Unreachable TG σ' o ↔ SafeState.Unreachable TG σ o ∧ o ∈ σ'.liveIds
  surv_pres : ∀ o, o ∈ σ'.liveIds → ∀ r', σ'.heap o = some r' →
    ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak
  weakIds_eq : σ'.weakIds = σ.weakIds
  weakCB_spec : ∀ cb, σ'.weakCB cb = (σ.weakCB cb).map (fun wr =>
    match wr.target with
    | some o => if o ∈ σ'.liveIds then wr else { wr with target := none }
    | none => wr)
  gamma_disjoint_reach : ∀ [DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra))],
    ∀ o, SafeState.Reach_heap TG σ o →
      ¬ whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) o
  live_len_le : σ'.liveIds.length + k ≤ σ.liveIds.length
  k_pos_iff : k > 0 ↔
    ∃ (_ : DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra))),
      ∃ w ∈ σ.liveIds, whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) w
  gamma_freed : ∀ [DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra))],
    ∀ w, whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) w → w ∉ σ'.liveIds
  k_zero_same : k = 0 →
    σ'.liveIds = σ.liveIds ∧
    (∀ e, e ∈ (σ'.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges) ∧
    (∀ o, SafeState.Unreachable TG σ' o ↔ SafeState.Unreachable TG σ o)
  k_zero_fullDrain_w_sub_D :
    fullDrain = true → k = 0 →
    (∃ v ∈ σ.liveIds, roundSeeds TG σ fullDrain P_extra v) →
    ∀ [DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra))],
      ∀ w, σ'.witnesses w → rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) w
  sNew_empty_of_seeds : (∃ v ∈ σ.liveIds, roundSeeds TG σ fullDrain P_extra v) → σ'.sNew = []
  dirty_subset_cyc : ∀ u ∈ dirty, σ'.isCycObj TG u = true
  dirty_tracks_freed_parent :
    k > 0 →
    ∀ u, u ∈ σ'.liveIds → σ'.isCycObj TG u = true →
      (∃ e ∈ (σ.G_heap TG).edges, e.src ∉ σ'.liveIds ∧ e.dst = u) → u ∈ dirty

/-- Helper: if `o ∈ σ'.liveIds` and `surv_pres` holds, then `isArc` and `Unreachable` agree. -/
private theorem unreach_iff_of_surv_pres {TG : TypeGraph} {σ σ' : SafeState}
    (hreach_iff : ∀ o, SafeState.Reach_heap TG σ' o ↔ SafeState.Reach_heap TG σ o)
    (hsurv : ∀ o, o ∈ σ'.liveIds → ∀ r', σ'.heap o = some r' →
      ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak) :
    ∀ o, SafeState.Unreachable TG σ' o ↔ SafeState.Unreachable TG σ o ∧ o ∈ σ'.liveIds := by
  intro o
  have harc : o ∈ σ'.liveIds → (σ'.isArc o = true ↔ σ.isArc o = true) := by
    intro ho'
    have hsome' : (σ'.heap o).isSome := (σ'.heap_dom o).mpr ho'
    cases hr' : σ'.heap o with
    | none => simp [hr'] at hsome'
    | some r' =>
      obtain ⟨r, hr, _, himm, _, _⟩ := hsurv o ho' r' hr'
      simp [SafeState.isArc, hr', hr, himm]
  constructor
  · rintro ⟨harc', hnr'⟩
    have ho' : o ∈ σ'.liveIds := SafeState.isArc_mem_liveIds harc'
    exact ⟨⟨(harc ho').mp harc', fun hr => hnr' ((hreach_iff o).mpr hr)⟩, ho'⟩
  · rintro ⟨⟨harc0, hnr0⟩, ho'⟩
    exact ⟨(harc ho').mpr harc0, fun hr' => hnr0 ((hreach_iff o).mp hr')⟩

/-- Helper: `whiteGamma` is independent of the `DecidablePred M` instance. -/
theorem whiteGamma_congr_dec {TG : TypeGraph} {σ : SafeState} {M : ObjId → Prop}
    (d1 d2 : DecidablePred M) (v : ObjId) :
    @whiteGamma TG σ M d1 v ↔ @whiteGamma TG σ M d2 v := by
  have heq : d1 = d2 := Subsingleton.elim d1 d2
  rw [heq]

theorem rescueD_congr_dec {TG : TypeGraph} {σ : SafeState} {M : ObjId → Prop}
    (d1 d2 : DecidablePred M) (v : ObjId) :
    @rescueD TG σ M d1 v ↔ @rescueD TG σ M d2 v := by
  have heq : d1 = d2 := Subsingleton.elim d1 d2
  rw [heq]

/-- **Theorem 2 (Parametric Collector Soundness — Single `CollectRound`)** (`SPEC.md` §5.3):
    For any well-formed state `σ`, any admissible `SurvivorOperator U`, any `fullDrain`, and any
    `P_extra`, `collectRound TG U σ fullDrain P_extra` satisfies the complete `RoundSpec`. -/
theorem theorem_2_collectRound_sound {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) (fullDrain : Bool) (P_extra : ObjId → Prop) :
    let res := collectRound TG U σ fullDrain P_extra
    RoundSpec TG σ fullDrain P_extra res.1 res.2.1 res.2.2 := by
  unfold collectRound
  dsimp only
  let Seeds := roundSeeds TG σ fullDrain P_extra
  letI dSeeds : DecidablePred Seeds := decPred Seeds
  split
  · -- Branch A: `Seeds = ∅` on live vertices -> no-op (only `allocCtr` reset on fullDrain)
    next hempty =>
    dsimp only
    have hnoM : ∀ v, ¬ markGrayM TG σ Seeds v := by
      intro v ⟨s, hs, hscyc, _⟩
      exact hempty s (SafeState.isCycObj_mem_liveIds hscyc) hs
    have hwf' : WF TG { σ with allocCtr := if fullDrain then 0 else σ.allocCtr } :=
      { slots_dom := hwf.slots_dom
        i1_arc_accounting := hwf.i1_arc_accounting
        i1_immortal := hwf.i1_immortal
        i2_live_pos := hwf.i2_live_pos
        i3_root_closure := hwf.i3_root_closure
        i3_heap_closure := hwf.i3_heap_closure
        i3_weak_closure := hwf.i3_weak_closure
        i3_weak_unique := hwf.i3_weak_unique
        i4_disjoint := hwf.i4_disjoint
        i4_subset_cyc := hwf.i4_subset_cyc
        i4_header_bit := hwf.i4_header_bit
        i5_dfvs := hwf.i5_dfvs
        i6_prim_leaf_closure := hwf.i6_prim_leaf_closure
        i6_type_graph := hwf.i6_type_graph }
    exact {
      wf' := hwf'
      sub := ⟨fun _ h => h, fun _ h => h⟩
      roots_eq := rfl
      reach_sub_live := fun _ h => h.1
      immortal_survives := fun _ h _ => h
      reach_iff := fun _ => Iff.rfl
      unreach_iff := fun o => ⟨fun h => ⟨h, SafeState.isArc_mem_liveIds h.1⟩, fun h => h.1⟩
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
            simp [ho]
      gamma_disjoint_reach := fun _ _ hg => hnoM _ hg.1
      live_len_le := Nat.le_refl _
      k_pos_iff := ⟨fun h => by omega, fun ⟨_, w, _, hg⟩ => absurd hg.1 (hnoM w)⟩
      gamma_freed := fun w hg => absurd hg.1 (hnoM w)
      k_zero_same := fun _ => ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
      k_zero_fullDrain_w_sub_D := fun _ _ ⟨v, hv, hs⟩ => absurd hs (hempty v hv)
      sNew_empty_of_seeds := fun ⟨v, hv, hs⟩ => absurd hs (hempty v hv)
      dirty_subset_cyc := fun _ h => by cases h
      dirty_tracks_freed_parent := fun h => by omega
    }
  · -- Branch B: `Seeds ≠ ∅`
    next hempty =>
    let W0 := roundW0 σ fullDrain
    let S_old1 := roundSOld1 σ fullDrain
    let M := markGrayM TG σ Seeds
    letI dM : DecidablePred M := decPred M
    let D := rescueD TG σ M
    letI dD : DecidablePred D := decPred D
    let Gamma := whiteGamma TG σ M
    letI dGamma : DecidablePred Gamma := decPred Gamma
    let W'_surv := U.select σ W0 D S_old1
    let S_old2 := fun v => (S_old1 v ∧ ¬ D v) ∨ W'_surv v
    letI dS2 : DecidablePred S_old2 := decPred S_old2
    let gammaCount := card (σ.G_heap TG) Gamma
    have hD_cyc : ∀ v, D v → σ.isCycObj TG v = true := fun v h => markGrayM_subset_cyc (rescueD_subset_M h)
    have hW'_sub_D : ∀ v, W'_surv v → D v := U.subset_D σ W0 D S_old1 hwf hD_cyc
    have hS2_cyc : ∀ v, S_old2 v → σ.isCycObj TG v = true := by
      intro v hv
      rcases hv with ⟨hs1, _⟩ | hw'
      · apply hwf.i4_subset_cyc v
        exact (roundW0_union_roundSOld1 σ fullDrain v).mpr (Or.inr hs1)
      · exact hD_cyc v (hW'_sub_D v hw')
    have hphase2b_dfvs := lemma_2_5_phase2b_dfvs hwf U fullDrain P_extra
    split
    · -- Subbranch B1: `Γ = ∅` -> `phase2bState`
      next hgc0 =>
      dsimp only
      have hnoG_live : ∀ v ∈ σ.liveIds, ¬ Gamma v :=
        cardIn_eq_zero_iff.mp hgc0
      have hnoG : ∀ v, ¬ Gamma v := fun v hg =>
        hnoG_live v (markGrayM_subset_live hg.1) hg
      have hS2_dfvs : IsDFVS (σ.G_heap TG) S_old2 := by
        intro v hcyc
        apply hphase2b_dfvs v
        apply ReachPlus.mono _ hcyc
        intro e he
        have ⟨he0, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
        simp only [inducedSubgraph, List.mem_filter, decide_eq_true_eq]
        exact ⟨⟨he0, hnoG _, hnoG _⟩, fun h => hns h.1, fun h => hnd h.1⟩
      have hwf2 := phase2bState_wf hwf fullDrain S_old2 hS2_cyc hS2_dfvs
      have hE2 := phase2bState_G_heap_edges (TG := TG) σ fullDrain S_old2
      have hsurv2 : ∀ o, o ∈ (phase2bState σ fullDrain S_old2).liveIds →
          ∀ r', (phase2bState σ fullDrain S_old2).heap o = some r' →
          ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak := by
        intro o _ r' hr'
        simp only [phase2bState, Option.map_eq_some_iff] at hr'
        obtain ⟨r, hr, rfl⟩ := hr'; exact ⟨r, hr, rfl, rfl, rfl, rfl⟩
      have hsub2 : IsSubgraph ((phase2bState σ fullDrain S_old2).G_heap TG) (σ.G_heap TG) :=
        ⟨fun _ h => h, fun e he => (hE2 e).mp he⟩
      have hreach2 : ∀ o, SafeState.Reach_heap TG (phase2bState σ fullDrain S_old2) o ↔ SafeState.Reach_heap TG σ o :=
        reach_heap_iff_of_surviving_subgraph hsub2 rfl (fun _ h => h.1)
          (fun o ho r' hr' => let ⟨r, hr, hty, _, hsl, _⟩ := hsurv2 o ho r' hr'; ⟨r, hr, hty, hsl⟩)
          hwf.i3_root_closure
      have hunreach2 := unreach_iff_of_surv_pres hreach2 hsurv2
      exact {
        wf' := hwf2
        sub := hsub2
        roots_eq := rfl
        reach_sub_live := fun _ h => h.1
        immortal_survives := fun _ h _ => h
        reach_iff := hreach2
        unreach_iff := hunreach2
        surv_pres := hsurv2
        weakIds_eq := rfl
        weakCB_spec := fun cb => by
          cases hcb : σ.weakCB cb with
          | none => simp [phase2bState, hcb]
          | some wr =>
            simp only [phase2bState, hcb, Option.map_some, Option.some.injEq]
            cases htar : wr.target with
            | none => rfl
            | some o =>
              have ho := SafeState.isArc_mem_liveIds ((hwf.i3_weak_closure cb wr hcb).2 o htar)
              simp [ho]
        gamma_disjoint_reach := by
          intro d' o hreach
          exact @reach_disjoint_gamma TG σ hwf Seeds d' o hreach
        live_len_le := Nat.le_refl _
        k_pos_iff := ⟨fun h => by omega, fun ⟨d', w, _, hg⟩ =>
          absurd ((whiteGamma_congr_dec d' dM w).mp hg) (hnoG w)⟩
        gamma_freed := by
          intro d' w hg
          exact absurd ((whiteGamma_congr_dec d' dM w).mp hg) (hnoG w)
        k_zero_same := fun _ =>
          ⟨rfl, hE2, fun o => ⟨fun h => (hunreach2 o).mp h |>.1,
            fun h => (hunreach2 o).mpr ⟨h, (SafeState.isArc_mem_liveIds h.1 : o ∈ σ.liveIds)⟩⟩⟩
        k_zero_fullDrain_w_sub_D := by
          intro hfd _ _ d' w hw
          rw [rescueD_congr_dec d' dM w]
          simp only [SafeState.witnesses, phase2bState, List.not_mem_nil, false_or,
            List.mem_filter, decide_eq_true_eq] at hw
          rcases hw.2 with ⟨hs1, _⟩ | hw'
          · simp [roundSOld1, hfd] at hs1
          · exact hW'_sub_D w hw'
        sNew_empty_of_seeds := fun _ => rfl
        dirty_subset_cyc := fun _ h => by cases h
        dirty_tracks_freed_parent := fun h => by omega
      }
    · -- Subbranch B2: `Γ ≠ ∅` -> `phase3WhiteState` + `cascadeRelease`!
      next hgc0 =>
      dsimp only
      let S_old3 := fun v => S_old2 v ∧ ¬ Gamma v
      letI dS3 : DecidablePred S_old3 := decPred S_old3
      let σw := phase3WhiteState σ fullDrain S_old3 Gamma
      let Q := phase3QExt TG σ Gamma
      have hiso : ∀ w, Gamma w → σ.roots w = 0 ∧ ∀ e ∈ (σ.G_heap TG).edges, e.dst = w → Gamma e.src :=
        fun w hw => whiteGamma_isolated hwf hw
      have hS3_cyc : ∀ v, S_old3 v → σ.isCycObj TG v = true ∧ ¬ Gamma v :=
        fun v ⟨hs2, hng⟩ => ⟨hS2_cyc v hs2, hng⟩
      obtain ⟨hpre_w, hdfvs_w, hreach_ng, hreach_w⟩ :=
        phase3WhiteState_preRelease hwf fullDrain S_old3 Gamma hiso hS3_cyc hphase2b_dfvs
      have hlem := lemma_1_1_cascadeRelease hpre_w
      let res := cascadeRelease TG σw Q
      let σ' := res.1
      let dirty := res.2.1
      have hsw' : StructuralWF TG σ' := hlem.2.2.2.1
      have hsub_c : IsSubgraph (σ'.G_heap TG) (σw.G_heap TG) := hlem.2.2.2.2.1
      have hroots_c : σ'.roots = σw.roots := hlem.2.2.2.2.2.1
      have hslots_c := hlem.2.2.2.2.2.2.1
      have hsNew_c := hlem.2.2.2.2.2.2.2.1
      have hsOld_c := hlem.2.2.2.2.2.2.2.2.1
      have hreach_c := hlem.2.2.2.2.2.2.2.2.2.1
      have hdfvs_c := hlem.2.2.2.2.2.2.2.2.2.2.2.1 σw.witnesses hdfvs_w
      have hdirty_spec := hlem.2.2.2.2.2.2.2.2.2.2.2.2
      have hwf' : WF TG σ' := by
        apply hsw'.toWF
        intro v hcyc
        have hE_sub : ∀ e ∈ (inducedSubgraph (σ'.G_heap TG) (fun x => ¬ σ'.witnesses x)).edges,
            e ∈ (inducedSubgraph (σ'.G_heap TG) (fun x => ¬ (σw.witnesses x ∧ x ∈ σ'.liveIds))).edges := by
          intro e he
          have ⟨he', hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
          refine mem_inducedSubgraph_edges.mpr ⟨he', ?_, ?_⟩
          · rintro ⟨hw, hl⟩; apply hns
            rcases hw with hn | ho
            · exact Or.inl ((hsNew_c _).mpr ⟨hn, hl⟩)
            · exact Or.inr ((hsOld_c _).mpr ⟨ho, hl⟩)
          · rintro ⟨hw, hl⟩; apply hnd
            rcases hw with hn | ho
            · exact Or.inl ((hsNew_c _).mpr ⟨hn, hl⟩)
            · exact Or.inr ((hsOld_c _).mpr ⟨ho, hl⟩)
        exact hdfvs_c v (hcyc.mono hE_sub)
      have hEw := phase3WhiteState_G_heap_edges (TG := TG) σ fullDrain S_old3 Gamma
      have hsub_w : IsSubgraph (σw.G_heap TG) (σ.G_heap TG) :=
        ⟨fun v hv => (List.mem_filter.mp hv).1, fun e he => ((hEw e).mp he).1⟩
      have hsub' : IsSubgraph (σ'.G_heap TG) (σ.G_heap TG) :=
        ⟨fun v hv => hsub_w.1 v (hsub_c.1 v hv), fun e he => hsub_w.2 e (hsub_c.2 e he)⟩
      have himm_wk := cascadeReleaseFuel_immortal_and_weakCB TG
        (Q.length + (σw.G_heap TG).edges.length) σw Q [] 0 0
        (fun z hz => Or.inr (hpre_w.worklist_arc z hz))
        (fun cb wr hcb o htar => SafeState.isArc_mem_liveIds ((hpre_w.i3_weak_closure cb wr hcb).2 o htar))
      have hsurv' : ∀ o, o ∈ σ'.liveIds → ∀ r', σ'.heap o = some r' →
          ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak := by
        intro o ho' r' hr'
        obtain ⟨rw_, hrw, hty, himm, hsl⟩ := hslots_c o ho' r' hr'
        obtain ⟨rw2, hrw2, hhw⟩ := himm_wk.2.2.1 o ho' r' hr'
        rw [hrw] at hrw2; cases hrw2
        have ho_w : o ∈ σw.liveIds := hsub_c.1 o ho'
        have hng : ¬ Gamma o := of_decide_eq_true (List.mem_filter.mp ho_w).2
        simp only [phase3WhiteState, hng, ite_false, Option.map_eq_some_iff] at hrw
        obtain ⟨r, hr, rfl⟩ := hrw
        exact ⟨r, hr, hty, himm, hsl, hhw⟩
      have himm_surv' : ∀ o, o ∈ σ.liveIds → σ.isArc o = false → o ∈ σ'.liveIds := by
        intro o ho himm
        have hng : ¬ Gamma o := fun hgo => by
          have harc := hwf.isCycObj_isArc (markGrayM_subset_cyc hgo.1)
          rw [harc] at himm; cases himm
        have ho_w : o ∈ σw.liveIds := List.mem_filter.mpr ⟨ho, decide_eq_true_eq.mpr hng⟩
        have himm_w : σw.isArc o = false := by
          unfold SafeState.isArc at himm ⊢
          simp only [σw, phase3WhiteState, hng, ite_false]
          cases h : σ.heap o <;> simp [h] at himm ⊢ <;> exact himm
        exact himm_wk.2.1 o ho_w himm_w
      have hwk_spec' : ∀ cb, σ'.weakCB cb = (σ.weakCB cb).map (fun wr =>
          match wr.target with
          | some o => if o ∈ σ'.liveIds then wr else { wr with target := none }
          | none => wr) := by
        intro cb
        have hcb_c : σ'.weakCB cb = (σw.weakCB cb).map (fun wr =>
            match wr.target with
            | some o => if o ∈ σ'.liveIds then wr else { wr with target := none }
            | none => wr) := himm_wk.2.2.2.2 cb
        have hwk_w : σw.weakCB cb = (σ.weakCB cb).map (fun wr =>
            match wr.target with
            | some o => if Gamma o then { wr with target := none } else wr
            | none => wr) := rfl
        rw [hcb_c, hwk_w, Option.map_map]
        cases hcb : σ.weakCB cb with
        | none => rfl
        | some wr =>
          simp only [Option.map_some, Option.some.injEq, Function.comp_apply]
          cases htar : wr.target with
          | none => simp only [htar]
          | some o =>
            by_cases hgo : Gamma o
            · have hnot' : o ∉ σ'.liveIds := fun hmem =>
                of_decide_eq_true (List.mem_filter.mp (hsub_c.1 o hmem)).2 hgo
              simp only [hgo, ite_true, hnot', ite_false]
            · simp only [hgo, ite_false, htar]
      have hreach_live' : ∀ o, SafeState.Reach_heap TG σ o → o ∈ σ'.liveIds :=
        fun o hr => hreach_c o (hreach_w o hr)
      have hreach_iff' := reach_heap_iff_of_surviving_subgraph hsub' hroots_c hreach_live'
        (fun o ho r' hr' => let ⟨r, hr, hty, _, hsl, _⟩ := hsurv' o ho r' hr'; ⟨r, hr, hty, hsl⟩)
        hwf.i3_root_closure
      have hunreach' := unreach_iff_of_surv_pres hreach_iff' hsurv'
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
      have hlen_c : σ'.liveIds.length ≤ σw.liveIds.length := by
        have hfree : res.2.2.2 + σ'.liveIds.length = σw.liveIds.length := hlem.2.2.1
        omega
      have hgamma_freed : ∀ w, Gamma w → w ∉ σ'.liveIds := fun w hgw hw' =>
        of_decide_eq_true (List.mem_filter.mp (hsub_c.1 w hw')).2 hgw
      have hsNew_nil : σ'.sNew = [] := by
        cases h : σ'.sNew with
        | nil => rfl
        | cons x xs =>
          have hx : x ∈ σw.sNew := ((hsNew_c x).mp (by rw [h]; exact List.mem_cons_self ..)).1
          cases hx
      have hdirty_tracks : ∀ u, u ∈ σ'.liveIds → σ'.isCycObj TG u = true →
          (∃ e ∈ (σ.G_heap TG).edges, e.src ∉ σ'.liveIds ∧ e.dst = u) → u ∈ dirty := by
        intro u hu' hu_cyc' ⟨e, he, hsrc_not', hdst⟩
        have hu_w : u ∈ σw.liveIds := hsub_c.1 u hu'
        have hu_ng : ¬ Gamma u := of_decide_eq_true (List.mem_filter.mp hu_w).2
        have hu_arc' : σ'.isArc u = true := hwf'.isCycObj_isArc hu_cyc'
        have hu_arc_w : σw.isArc u = true := by
          have hsome' : (σ'.heap u).isSome := (σ'.heap_dom u).mpr hu'
          cases hr' : σ'.heap u with
          | none => simp [hr'] at hsome'
          | some r' =>
            obtain ⟨rw_, hrw, _, himm, _⟩ := hslots_c u hu' r' hr'
            unfold SafeState.isArc at hu_arc' ⊢
            simp only [hr'] at hu_arc'; simp only [σw, hrw, ← himm]; exact hu_arc'
        have hu_arc0 : σ.isArc u = true := by
          have hsome' : (σ'.heap u).isSome := (σ'.heap_dom u).mpr hu'
          cases hr' : σ'.heap u with
          | none => simp [hr'] at hsome'
          | some r' =>
            obtain ⟨r0, hr0, _, himm, _, _⟩ := hsurv' u hu' r' hr'
            unfold SafeState.isArc at hu_arc' ⊢
            simp only [hr'] at hu_arc'; simp only [hr0, ← himm]; exact hu_arc'
        by_cases hsrc_g : Gamma e.src
        · -- Case 1: `e.src ∈ Γ` -> `u ∈ Q_ext` -> `u ∈ dirty` by Lemma 1.1(5a)!
          have hu_in_Q : u ∈ Q := by
            unfold Q phase3QExt
            rw [List.mem_map]
            exact ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true_eq.mpr ⟨hsrc_g, hdst ▸ hu_ng, hdst ▸ hu_arc0⟩⟩, hdst⟩
          exact hdirty_spec.2.1 u hu_cyc' hu_in_Q
        · -- Case 2: `e.src ∉ Γ` -> `e ∈ E(σ_w)` with `e.src ∉ σ'.liveIds` -> `u ∈ dirty` by Lemma 1.1(5b)!
          have he_w : e ∈ (σw.G_heap TG).edges := (hEw e).mpr ⟨he, hsrc_g, hdst ▸ hu_ng⟩
          exact hdirty_spec.2.2 u hu_cyc' hu_arc_w ⟨e, he_w, hsrc_not', hdst⟩
      exact {
        wf' := hwf'
        sub := hsub'
        roots_eq := hroots_c
        reach_sub_live := hreach_live'
        immortal_survives := himm_surv'
        reach_iff := hreach_iff'
        unreach_iff := hunreach'
        surv_pres := hsurv'
        weakIds_eq := himm_wk.2.2.2.1
        weakCB_spec := hwk_spec'
        gamma_disjoint_reach := by
          intro d' o hreach
          exact @reach_disjoint_gamma TG σ hwf Seeds d' o hreach
        live_len_le := by
          change σ'.liveIds.length + gammaCount ≤ σ.liveIds.length
          omega
        k_pos_iff := by
          have hpos : gammaCount > 0 := Nat.pos_of_ne_zero hgc0
          refine ⟨fun _ => ?_, fun _ => hpos⟩
          obtain ⟨w, hw_l, hgw⟩ := cardIn_pos_iff.mp hpos
          exact ⟨dM, w, hw_l, hgw⟩
        gamma_freed := by
          intro d' w hgw
          exact hgamma_freed w ((whiteGamma_congr_dec d' dM w).mp hgw)
        k_zero_same := fun h0 => absurd h0 hgc0
        k_zero_fullDrain_w_sub_D := fun _ h0 => absurd h0 hgc0
        sNew_empty_of_seeds := fun _ => hsNew_nil
        dirty_subset_cyc := hdirty_spec.1
        dirty_tracks_freed_parent := fun _ => hdirty_tracks
      }

/-- **Theorem 2 Corollary (`MinorGC`)**: `minorGC` preserves `WF`, `Reach`, and surviving slots. -/
theorem theorem_2_minorGC_sound {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) :
    let res := minorGC TG U σ
    WF TG res.1 ∧
    IsSubgraph (res.1.G_heap TG) (σ.G_heap TG) ∧
    res.1.roots = σ.roots ∧
    (∀ o, SafeState.Reach_heap TG res.1 o ↔ SafeState.Reach_heap TG σ o) ∧
    (∀ o, o ∈ res.1.liveIds → ∀ r', res.1.heap o = some r' →
      ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak) := by
  have h := theorem_2_collectRound_sound U hwf false (fun _ => False)
  exact ⟨h.wf', h.sub, h.roots_eq, h.reach_iff, h.surv_pres⟩

/-- Multi-round soundness summary predicate shared by `majorGC` and `dirtySeedMajorGC`. -/
structure MultiRoundSoundSpec (TG : TypeGraph) (σ σ' : SafeState) : Prop where
  wf' : WF TG σ'
  sub : IsSubgraph (σ'.G_heap TG) (σ.G_heap TG)
  roots_eq : σ'.roots = σ.roots
  reach_sub_live : ∀ o, SafeState.Reach_heap TG σ o → o ∈ σ'.liveIds
  immortal_survives : ∀ o, o ∈ σ.liveIds → σ.isArc o = false → o ∈ σ'.liveIds
  reach_iff : ∀ o, SafeState.Reach_heap TG σ' o ↔ SafeState.Reach_heap TG σ o
  unreach_iff : ∀ o, SafeState.Unreachable TG σ' o ↔ SafeState.Unreachable TG σ o ∧ o ∈ σ'.liveIds
  surv_pres : ∀ o, o ∈ σ'.liveIds → ∀ r', σ'.heap o = some r' →
    ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak
  weakIds_eq : σ'.weakIds = σ.weakIds
  weakCB_spec : ∀ cb, σ'.weakCB cb = (σ.weakCB cb).map (fun wr =>
    match wr.target with
    | some o => if o ∈ σ'.liveIds then wr else { wr with target := none }
    | none => wr)

theorem MultiRoundSoundSpec.refl {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ) :
    MultiRoundSoundSpec TG σ σ where
  wf' := hwf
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
        simp [ho]

theorem MultiRoundSoundSpec.trans {TG : TypeGraph} {σ₁ σ₂ σ₃ : SafeState}
    (h12 : MultiRoundSoundSpec TG σ₁ σ₂) (h23 : MultiRoundSoundSpec TG σ₂ σ₃) :
    MultiRoundSoundSpec TG σ₁ σ₃ where
  wf' := h23.wf'
  sub := ⟨fun v hv => h12.sub.1 v (h23.sub.1 v hv), fun e he => h12.sub.2 e (h23.sub.2 e he)⟩
  roots_eq := h23.roots_eq.trans h12.roots_eq
  reach_sub_live := fun o hr => h23.reach_sub_live o ((h12.reach_iff o).mpr hr)
  immortal_survives := fun o ho himm => by
    have ho2 := h12.immortal_survives o ho himm
    have himm2 : σ₂.isArc o = false := by
      have hsome2 : (σ₂.heap o).isSome := (σ₂.heap_dom o).mpr ho2
      cases hr2 : σ₂.heap o with
      | none => simp [hr2] at hsome2
      | some r2 =>
        obtain ⟨r1, hr1, _, himm_eq, _, _⟩ := h12.surv_pres o ho2 r2 hr2
        unfold SafeState.isArc at himm ⊢
        rw [hr1] at himm; simp only [hr2, himm_eq]; exact himm
    exact h23.immortal_survives o ho2 himm2
  reach_iff := fun o => (h23.reach_iff o).trans (h12.reach_iff o)
  unreach_iff := fun o => by
    rw [h23.unreach_iff, h12.unreach_iff]
    exact ⟨fun ⟨⟨hu, _⟩, hl3⟩ => ⟨hu, hl3⟩, fun ⟨hu, hl3⟩ => ⟨⟨hu, h23.sub.1 o hl3⟩, hl3⟩⟩
  surv_pres := fun o ho3 r3 hr3 => by
    obtain ⟨r2, hr2, hty2, himm2, hsl2, hhw2⟩ := h23.surv_pres o ho3 r3 hr3
    obtain ⟨r1, hr1, hty1, himm1, hsl1, hhw1⟩ := h12.surv_pres o (h23.sub.1 o ho3) r2 hr2
    exact ⟨r1, hr1, hty2.trans hty1, himm2.trans himm1, hsl2.trans hsl1, hhw2.trans hhw1⟩
  weakIds_eq := h23.weakIds_eq.trans h12.weakIds_eq
  weakCB_spec := fun cb => by
    rw [h23.weakCB_spec cb, h12.weakCB_spec cb, Option.map_map]
    cases hcb : σ₁.weakCB cb with
    | none => rfl
    | some wr =>
      simp only [Option.map_some, Option.some.injEq, Function.comp_apply]
      cases htar : wr.target with
      | none => simp [htar]
      | some o =>
        by_cases ho2 : o ∈ σ₂.liveIds
        · simp only [ho2, ite_true, htar]
        · have ho3 : o ∉ σ₃.liveIds := fun h => ho2 (h23.sub.1 o h)
          simp [ho2, ho3]

theorem RoundSpec.toMulti {TG : TypeGraph} {σ σ' : SafeState} {fd : Bool} {P : ObjId → Prop}
    {k : Nat} {dirty : List ObjId} (h : RoundSpec TG σ fd P σ' k dirty) :
    MultiRoundSoundSpec TG σ σ' where
  wf' := h.wf'
  sub := h.sub
  roots_eq := h.roots_eq
  reach_sub_live := h.reach_sub_live
  immortal_survives := h.immortal_survives
  reach_iff := h.reach_iff
  unreach_iff := h.unreach_iff
  surv_pres := h.surv_pres
  weakIds_eq := h.weakIds_eq
  weakCB_spec := h.weakCB_spec

private theorem multiRound_resetAllocCtr {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ) :
    MultiRoundSoundSpec TG σ { σ with allocCtr := 0 } where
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
        simp [ho]

/-- **Theorem 2 Corollary (`majorGCFuel`)**: Full-drain `MajorGC` preserves `WF` and `Reach` for any fuel. -/
theorem theorem_2_majorGCFuel_sound {TG : TypeGraph} (U : SurvivorOperator TG) :
    ∀ fuel {σ : SafeState}, WF TG σ → MultiRoundSoundSpec TG σ (majorGCFuel TG U fuel σ).1 := by
  intro fuel
  induction fuel with
  | zero => intro σ hwf; exact MultiRoundSoundSpec.refl hwf
  | succ fuel ih =>
    intro σ hwf
    unfold majorGCFuel
    dsimp only
    split
    · exact multiRound_resetAllocCtr hwf
    · have hr := theorem_2_collectRound_sound U hwf true (fun _ => False)
      by_cases hk0 : (collectRound TG U σ true (fun _ => False)).2.1 = 0
      · simp only [hk0, ite_true]; exact hr.toMulti
      · simp only [hk0, ite_false]
        exact hr.toMulti.trans (ih hr.wf')

/-- **Theorem 2 Corollary (`majorGC`)**: Parametric full-drain `MajorGC` soundness. -/
theorem theorem_2_majorGC_sound {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) :
    MultiRoundSoundSpec TG σ (majorGC TG U σ).1 :=
  theorem_2_majorGCFuel_sound U (σ.liveIds.length + 1) hwf

/-- **Theorem 2 Corollary (`dirtySeedRoundsFuel`)**: Dirty-Seed rounds `r ≥ 1` preserve `WF` and `Reach`. -/
theorem theorem_2_dirtySeedRoundsFuel_sound {TG : TypeGraph} (U : SurvivorOperator TG) :
    ∀ fuel {σ : SafeState} (P : List ObjId), WF TG σ →
      MultiRoundSoundSpec TG σ (dirtySeedRoundsFuel TG U fuel σ P).1 := by
  intro fuel
  induction fuel with
  | zero => intro σ _ hwf; exact MultiRoundSoundSpec.refl hwf
  | succ fuel ih =>
    intro σ P hwf
    unfold dirtySeedRoundsFuel
    by_cases hstop : P = [] ∧ σ.sNew = []
    · simp only [hstop, and_self, ite_true]; exact MultiRoundSoundSpec.refl hwf
    · simp only [hstop, ite_false]
      have hr := theorem_2_collectRound_sound U hwf false (fun v => v ∈ P)
      by_cases hk0 : (collectRound TG U σ false (fun v => v ∈ P)).2.1 = 0
      · simp only [hk0, ite_true]; exact hr.toMulti
      · simp only [hk0, ite_false]
        exact hr.toMulti.trans (ih _ hr.wf')

/-- **Theorem 2 Corollary (`dirtySeedMajorGCFuel` & `dirtySeedMajorGC`)**:
    Parametric 2-Tier Dirty-Seed CSR `MajorGC_CSR` soundness. -/
theorem theorem_2_dirtySeedMajorGCFuel_sound {TG : TypeGraph} (U : SurvivorOperator TG)
    (fuel : Nat) {σ : SafeState} (hwf : WF TG σ) :
    MultiRoundSoundSpec TG σ (dirtySeedMajorGCFuel TG U fuel σ).1 := by
  cases fuel with
  | zero => exact MultiRoundSoundSpec.refl hwf
  | succ fuel' =>
    unfold dirtySeedMajorGCFuel
    dsimp only
    split
    · exact multiRound_resetAllocCtr hwf
    · have hr0 := theorem_2_collectRound_sound U hwf true (fun _ => False)
      by_cases hk0 : (collectRound TG U σ true (fun _ => False)).2.1 = 0
      · simp only [hk0, ite_true]; exact hr0.toMulti
      · simp only [hk0, ite_false]
        exact hr0.toMulti.trans (theorem_2_dirtySeedRoundsFuel_sound U fuel' _ hr0.wf')

theorem theorem_2_dirtySeedMajorGC_sound {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) :
    MultiRoundSoundSpec TG σ (dirtySeedMajorGC TG U σ).1 :=
  theorem_2_dirtySeedMajorGCFuel_sound U (σ.liveIds.length + 1) hwf

end Theorem2

end SSCC
