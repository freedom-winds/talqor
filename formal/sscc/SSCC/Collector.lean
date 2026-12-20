import SSCC.ReferenceCounting
import SSCC.CycleCoverage

/-!
# SSCC.Collector — Parametric Functional Collector Specification & Lemma 2.5

Mechanizes `formal/sscc/SPEC.md` §5.1–§5.2 (`runtime.rs:7310-7815`, `runtime_sscc.rs:458-1026`):
- **Definition 5.1**: Parametric `SurvivorOperator` (`UpdateSurvivors`) with domain inclusion
  `W'_surv ⊆ D ⊆ V_cyc(σ)` and local DFVS coverage `IsDFVS(G_heap(σ)[D], W'_surv)`, together with
  the canonical **Base SSCC** instantiation (`baseSurvivorOp`) keeping `S_old_1 ∩ D` plus
  non-trivial-SCC witnesses of `W_0 ∩ D` in `G_cyc(σ)[D]`.
- **Phases 0–3 (`CollectRound`)**: Witness draining (`fullDrain`), seed formation `Seeds`,
  Phase 1 `MarkGray` (`M = Reach_{G_cyc}(Seeds)` and `trialRc`), Phase 2 `RescueBlack`
  (`D_0`, `D = Reach_{G_cyc[M]}(D_0)`), Phase 2b parametric survivor witness update, and Phase 3
  white reclamation `Γ = M \ D` (unlinking white witnesses, invalidating weak targets, computing
  external release multiset `Q_ext`, freeing white shells, and invoking instrumented `CascadeRelease`
  producing dirty seeds `P_next`).
- **Collection Modes**: `minorGC`, naive full-drain `majorGC` (`majorGCFuel`), and 2-tier
  Dirty-Seed CSR `dirtySeedMajorGC` (`dirtySeedMajorGCFuel` / `dirtySeedRoundsFuel`).
  (See `SSCC.Completeness` §5.7 for the Phase 6B Direction 4B cascade-only narrow dirty-seed
  refinement `cascadeReleaseNarrow`, `collectRoundNarrow`, `dirtySeedMajorGCNarrow`,
  `theorem_4B_narrowDirtySeedMajorGC_refinement`, and its sharpness boundary counterexamples.)
- **Lemma 2.5 (1)–(5)**:
  1. Out-closure of `M` in `G_cyc(σ)`;
  2. Out-closure of `D` in `G_cyc(σ)`;
  3. Exact trial-RC identity `trialRc(v) = roots(v) + inDegIn (V \ M) v`;
  4. Cycle Trichotomy (`V(C) ⊆ D`, `V(C) ⊆ Γ`, or `V(C) ⊆ V \ M`);
  5. Parametric Phase 2b DFVS preservation `IsDFVS(G_heap[V \ Γ], S_old_2 \ Γ)` for ANY
     admissible `SurvivorOperator`, plus Base SSCC admissibility and acyclicity of discarded
     trivial-SCC witnesses `W_acyc`.

Kernel-verified using only standard Lean 4 core logic (no holes or extra assumptions).
-/

namespace SSCC

/-! ## 5.0 Helper Lemmas on `G_cyc`, Induced Subgraphs, and Multiset Counts -/

section CollectorHelpers

/-- Classical `DecidablePred` helper using Lean 4 core `Classical.propDecidable`. -/
@[instance_reducible]
noncomputable def decPred {α : Type} (P : α → Prop) : DecidablePred P :=
  fun x => Classical.propDecidable (P x)

/-- Under `WF TG σ`, every cycle-capable object `v` (`isCycObj TG v = true`) is an ARC object
    (`isArc v = true`, i.e., `immortal = false`). -/
theorem WF.isCycObj_isArc {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ) {v : ObjId}
    (hcyc : σ.isCycObj TG v = true) : σ.isArc v = true := by
  unfold SafeState.isCycObj at hcyc
  unfold SafeState.isArc
  cases hr : σ.heap v with
  | none => simp [hr] at hcyc
  | some r =>
    simp only [hr] at hcyc ⊢
    cases himm : r.immortal with
    | false => rfl
    | true =>
      have hleaf : TG.isLeaf r.ty = true := (hwf.i1_immortal v r hr himm).1
      have ⟨hnp, hcycg⟩ := (TG.mayCycle_eq_true_iff r.ty).mp hcyc
      exact absurd hcycg (TG.leaf_no_cyclic_reach r.ty hleaf hnp (TG.alpha r.ty) (Reach.refl _))

/-- Under `WF TG σ`, every cycle-capable object `v` has `r.immortal = false`. -/
theorem WF.isCycObj_nonimmortal {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ) {v : ObjId}
    {r : ObjRecord} (hcyc : σ.isCycObj TG v = true) (hr : σ.heap v = some r) :
    r.immortal = false := by
  have harc := hwf.isCycObj_isArc hcyc
  unfold SafeState.isArc at harc
  rw [hr] at harc
  cases himm : r.immortal with
  | false => rfl
  | true => simp [himm] at harc

/-- `v ∈ (σ.G_cyc TG).verts ↔ σ.isCycObj TG v = true`. -/
theorem mem_G_cyc_verts_iff {TG : TypeGraph} {σ : SafeState} {v : ObjId} :
    v ∈ (σ.G_cyc TG).verts ↔ σ.isCycObj TG v = true := by
  simp only [SafeState.G_cyc, mem_inducedSubgraph_verts]
  exact ⟨fun h => h.2, fun h => ⟨SafeState.isCycObj_mem_liveIds h, h⟩⟩

/-- `e ∈ (σ.G_cyc TG).edges ↔ e ∈ (σ.G_heap TG).edges ∧ isCycObj e.src ∧ isCycObj e.dst`. -/
theorem mem_G_cyc_edges_iff {TG : TypeGraph} {σ : SafeState} {e : Edge ObjId SlotId} :
    e ∈ (σ.G_cyc TG).edges ↔
      e ∈ (σ.G_heap TG).edges ∧ σ.isCycObj TG e.src = true ∧ σ.isCycObj TG e.dst = true :=
  mem_inducedSubgraph_edges

/-- When `D ⊆ V_cyc(σ)`, `inducedSubgraph (G_cyc σ) D` and `inducedSubgraph (G_heap σ) D` have
    the exact same vertices. -/
theorem inducedSubgraph_G_cyc_verts_iff_G_heap {TG : TypeGraph} {σ : SafeState}
    {D : ObjId → Prop} [DecidablePred D] (hD_cyc : ∀ v, D v → σ.isCycObj TG v = true)
    (v : ObjId) :
    v ∈ (inducedSubgraph (σ.G_cyc TG) D).verts ↔
      v ∈ (inducedSubgraph (σ.G_heap TG) D).verts := by
  simp only [mem_inducedSubgraph_verts, mem_G_cyc_verts_iff]
  exact ⟨fun ⟨hcyc, hD⟩ => ⟨SafeState.isCycObj_mem_liveIds hcyc, hD⟩,
         fun ⟨_, hD⟩ => ⟨hD_cyc v hD, hD⟩⟩

/-- When `D ⊆ V_cyc(σ)`, `inducedSubgraph (G_cyc σ) D` and `inducedSubgraph (G_heap σ) D` have
    the exact same edges. -/
theorem inducedSubgraph_G_cyc_edges_iff_G_heap {TG : TypeGraph} {σ : SafeState}
    {D : ObjId → Prop} [DecidablePred D] (hD_cyc : ∀ v, D v → σ.isCycObj TG v = true)
    (e : Edge ObjId SlotId) :
    e ∈ (inducedSubgraph (σ.G_cyc TG) D).edges ↔
      e ∈ (inducedSubgraph (σ.G_heap TG) D).edges := by
  simp only [mem_inducedSubgraph_edges, mem_G_cyc_edges_iff]
  exact ⟨fun ⟨⟨he, _, _⟩, hs, hd⟩ => ⟨he, hs, hd⟩,
         fun ⟨he, hs, hd⟩ => ⟨⟨he, hD_cyc e.src hs, hD_cyc e.dst hd⟩, hs, hd⟩⟩

/-- `Cyclic (inducedSubgraph (G_cyc σ) D) v ↔ Cyclic (inducedSubgraph (G_heap σ) D) v`
    whenever `D ⊆ V_cyc(σ)`. -/
theorem cyclic_inducedSubgraph_G_cyc_iff_G_heap {TG : TypeGraph} {σ : SafeState}
    {D : ObjId → Prop} [DecidablePred D] (hD_cyc : ∀ v, D v → σ.isCycObj TG v = true)
    (v : ObjId) :
    Cyclic (inducedSubgraph (σ.G_cyc TG) D) v ↔
      Cyclic (inducedSubgraph (σ.G_heap TG) D) v := by
  constructor
  · intro h; exact h.mono fun e he => (inducedSubgraph_G_cyc_edges_iff_G_heap hD_cyc e).mp he
  · intro h; exact h.mono fun e he => (inducedSubgraph_G_cyc_edges_iff_G_heap hD_cyc e).mpr he

/-- `IsDFVS (inducedSubgraph (G_cyc σ) D) W ↔ IsDFVS (inducedSubgraph (G_heap σ) D) W`
    whenever `D ⊆ V_cyc(σ)`. -/
theorem isDFVS_inducedSubgraph_G_cyc_iff_G_heap {TG : TypeGraph} {σ : SafeState}
    {D W : ObjId → Prop} [DecidablePred D] [DecidablePred W]
    (hD_cyc : ∀ v, D v → σ.isCycObj TG v = true) :
    IsDFVS (inducedSubgraph (σ.G_cyc TG) D) W ↔
      IsDFVS (inducedSubgraph (σ.G_heap TG) D) W := by
  constructor
  · intro h v hcyc
    refine h v (hcyc.mono fun e he => ?_)
    have ⟨he', hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
    exact mem_inducedSubgraph_edges.mpr
      ⟨(inducedSubgraph_G_cyc_edges_iff_G_heap hD_cyc e).mpr he', hns, hnd⟩
  · intro h v hcyc
    refine h v (hcyc.mono fun e he => ?_)
    have ⟨he', hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
    exact mem_inducedSubgraph_edges.mpr
      ⟨(inducedSubgraph_G_cyc_edges_iff_G_heap hD_cyc e).mp he', hns, hnd⟩

/-- Multiset count identity for `((es.filter P).map Edge.dst).count z`: equals `cardIn es (P ∧ dst = z)`. -/
theorem list_map_dst_filter_count {es : List (Edge ObjId SlotId)}
    (P : Edge ObjId SlotId → Prop) [DecidablePred P] (z : ObjId) :
    ((es.filter (fun e => decide (P e))).map Edge.dst).count z =
      cardIn es (fun e => P e ∧ e.dst = z) := by
  induction es with
  | nil => simp [cardIn]
  | cons e rest ih =>
    unfold cardIn at ih ⊢
    dsimp only at ih ⊢
    simp only [List.filter_cons]
    by_cases hp : P e
    · simp only [decide_eq_true_eq.mpr hp, ite_true, List.map_cons, List.count_cons]
      by_cases hd : e.dst = z
      · have h1 : decide (P e ∧ e.dst = z) = true := decide_eq_true_eq.mpr ⟨hp, hd⟩
        rw [h1]
        simp only [ite_true, hd, beq_self_eq_true, List.length_cons]
        omega
      · have h1 : decide (P e ∧ e.dst = z) = false :=
          decide_eq_false_iff_not.mpr (fun h => hd h.2)
        have hbeq : (e.dst == z) = false := beq_eq_false_iff_ne.mpr hd
        simp only [h1, Bool.false_eq_true, ite_false, hbeq]
        omega
    · have h1 : decide (P e ∧ e.dst = z) = false :=
        decide_eq_false_iff_not.mpr (fun h => hp h.1)
      simp only [decide_eq_false_iff_not.mpr hp, h1, Bool.false_eq_true, ite_false]
      exact ih

end CollectorHelpers

/-! ## 5.1 Phases 0–2 Definitions & Admissible Survivor Operator (`SPEC.md` §5.1, Def. 5.1) -/

section PhasesAndOperator

/-- Phase 0 drained witness set `W_0`: all witnesses on full drain, else `S_new`. -/
def roundW0 (σ : SafeState) (fullDrain : Bool) (v : ObjId) : Prop :=
  if fullDrain then σ.witnesses v else v ∈ σ.sNew

/-- Phase 0 remaining undrained old witnesses `S_old_1`: empty on full drain, else `S_old`. -/
def roundSOld1 (σ : SafeState) (fullDrain : Bool) (v : ObjId) : Prop :=
  if fullDrain then False else v ∈ σ.sOld

/-- Phase 0 witnesses partition: `σ.witnesses v ↔ roundW0 σ fullDrain v ∨ roundSOld1 σ fullDrain v`. -/
theorem roundW0_union_roundSOld1 (σ : SafeState) (fullDrain : Bool) (v : ObjId) :
    σ.witnesses v ↔ roundW0 σ fullDrain v ∨ roundSOld1 σ fullDrain v := by
  cases fullDrain with
  | true => simp [roundW0, roundSOld1]
  | false => simp [roundW0, roundSOld1, SafeState.witnesses]

/-- Phase 0 round seeds `Seeds := W_0 ∪ (P_extra ∩ V_cyc(σ))`. -/
def roundSeeds (TG : TypeGraph) (σ : SafeState) (fullDrain : Bool)
    (P_extra : ObjId → Prop) (v : ObjId) : Prop :=
  roundW0 σ fullDrain v ∨ (P_extra v ∧ σ.isCycObj TG v = true)

theorem roundSeeds_subset_cyc {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    (fullDrain : Bool) (P_extra : ObjId → Prop) {v : ObjId}
    (hs : roundSeeds TG σ fullDrain P_extra v) :
    σ.isCycObj TG v = true := by
  rcases hs with hw0 | ⟨_, hcyc⟩
  · apply hwf.i4_subset_cyc v
    exact (roundW0_union_roundSOld1 σ fullDrain v).mpr (Or.inl hw0)
  · exact hcyc

/-- Phase 1 (`MarkGray`): forward reachability closure `M := Reach_{G_cyc(σ)}(Seeds ∩ V_cyc(σ))`. -/
def markGrayM (TG : TypeGraph) (σ : SafeState) (Seeds : ObjId → Prop) (v : ObjId) : Prop :=
  ∃ s, Seeds s ∧ σ.isCycObj TG s = true ∧ Reach (σ.G_cyc TG) s v

theorem markGrayM_subset_cyc {TG : TypeGraph} {σ : SafeState} {Seeds : ObjId → Prop} {v : ObjId}
    (hm : markGrayM TG σ Seeds v) : σ.isCycObj TG v = true := by
  obtain ⟨s, _, hscyc, hreach⟩ := hm
  cases hreach with
  | refl => exact hscyc
  | step hadj hr =>
    cases hr with
    | refl => exact mem_G_cyc_verts_iff.mp hadj.dst_mem
    | step hadj2 hr2 =>
      have hlast : ∀ {a b}, Reach (σ.G_cyc TG) a b → a ∈ (σ.G_cyc TG).verts → b ∈ (σ.G_cyc TG).verts := by
        intro a b h ha
        induction h with
        | refl => exact ha
        | step had _ ih => exact ih had.dst_mem
      exact mem_G_cyc_verts_iff.mp (hlast hr2 hadj2.dst_mem)

theorem markGrayM_subset_live {TG : TypeGraph} {σ : SafeState} {Seeds : ObjId → Prop} {v : ObjId}
    (hm : markGrayM TG σ Seeds v) : v ∈ σ.liveIds :=
  SafeState.isCycObj_mem_liveIds (markGrayM_subset_cyc hm)

theorem seed_mem_markGrayM {TG : TypeGraph} {σ : SafeState} {Seeds : ObjId → Prop} {s : ObjId}
    (hs : Seeds s) (hcyc : σ.isCycObj TG s = true) : markGrayM TG σ Seeds s :=
  ⟨s, hs, hcyc, Reach.refl s⟩

/-- Phase 1 trial reference count `trial_rc(v) := H(v).rc - deg^-_M(v)`. -/
def trialRc (TG : TypeGraph) (σ : SafeState) (M : ObjId → Prop) [DecidablePred M] (v : ObjId) : Nat :=
  match σ.heap v with
  | some r => r.rc - inDegIn (σ.G_heap TG) M v
  | none => 0

/-- Phase 2 externally anchored frontier `D_0 := {v ∈ M | trial_rc(v) > 0}`. -/
def rescueD0 (TG : TypeGraph) (σ : SafeState) (M : ObjId → Prop) [DecidablePred M] (v : ObjId) : Prop :=
  M v ∧ trialRc TG σ M v > 0

/-- Phase 2 rescued black set `D := Reach_{G_cyc(σ)[M]}(D_0)`. -/
def rescueD (TG : TypeGraph) (σ : SafeState) (M : ObjId → Prop) [DecidablePred M] (v : ObjId) : Prop :=
  ∃ d, rescueD0 TG σ M d ∧ Reach (inducedSubgraph (σ.G_cyc TG) M) d v

theorem rescueD0_subset_rescueD {TG : TypeGraph} {σ : SafeState} {M : ObjId → Prop}
    [DecidablePred M] {v : ObjId} (hd0 : rescueD0 TG σ M v) : rescueD TG σ M v :=
  ⟨v, hd0, Reach.refl v⟩

theorem rescueD_subset_M {TG : TypeGraph} {σ : SafeState} {M : ObjId → Prop}
    [DecidablePred M] {v : ObjId} (hd : rescueD TG σ M v) : M v := by
  obtain ⟨d, hd0, hr⟩ := hd
  cases hr with
  | refl => exact hd0.1
  | step hadj hr2 =>
    have hlast : ∀ {a b}, Reach (inducedSubgraph (σ.G_cyc TG) M) a b → M a → M b := by
      intro a b h ha
      induction h with
      | refl => exact ha
      | step had _ ih => exact ih (mem_inducedSubgraph_verts.mp had.dst_mem).2
    exact hlast hr2 (mem_inducedSubgraph_verts.mp hadj.dst_mem).2

/-- Phase 3 white set `Γ := M \ D`. -/
def whiteGamma (TG : TypeGraph) (σ : SafeState) (M : ObjId → Prop) [DecidablePred M] (v : ObjId) : Prop :=
  M v ∧ ¬ rescueD TG σ M v

theorem whiteGamma_subset_M {TG : TypeGraph} {σ : SafeState} {M : ObjId → Prop}
    [DecidablePred M] {v : ObjId} (hg : whiteGamma TG σ M v) : M v :=
  hg.1

theorem whiteGamma_not_D {TG : TypeGraph} {σ : SafeState} {M : ObjId → Prop}
    [DecidablePred M] {v : ObjId} (hg : whiteGamma TG σ M v) : ¬ rescueD TG σ M v :=
  hg.2

/-- **Definition 5.1 (Admissible Survivor-Witness Operator `UpdateSurvivors`)** (`SPEC.md` §5.1):
    Given `σ`, drained witnesses `W_0`, rescued black set `D ⊆ V_cyc(σ)`, and remaining undrained
    old witnesses `S_old_1`, returns `W'_surv` satisfying:
    1. Domain inclusion: `W'_surv ⊆ D` (hence `⊆ V_cyc(σ)`);
    2. Local DFVS coverage on `D`: `IsDFVS (G_heap(σ)[D]) W'_surv`. -/
structure SurvivorOperator (TG : TypeGraph) where
  select : SafeState → (ObjId → Prop) → (ObjId → Prop) → (ObjId → Prop) → (ObjId → Prop)
  subset_D : ∀ σ W0 D S_old1, WF TG σ → (∀ v, D v → σ.isCycObj TG v = true) →
    ∀ v, select σ W0 D S_old1 v → D v
  dfvs_D : ∀ σ W0 D S_old1 [DecidablePred D] [DecidablePred (select σ W0 D S_old1)],
    WF TG σ →
    (∀ v, σ.witnesses v ↔ W0 v ∨ S_old1 v) →
    (∀ v, D v → σ.isCycObj TG v = true) →
    IsDFVS (inducedSubgraph (σ.G_heap TG) D) (select σ W0 D S_old1)

/-- Canonical **Base SSCC** survivor-witness operator (`SPEC.md` §5.1, `--cycle-collector=sscc`):
    retains `S_old_1 ∩ D` plus every drained witness `w ∈ W_0 ∩ D` lying in a non-trivial SCC of
    `G_cyc(σ)[D]` (`Cyclic (G_cyc(σ)[D]) w`). -/
noncomputable def baseSurvivorSelect (TG : TypeGraph) (σ : SafeState)
    (W0 D S_old1 : ObjId → Prop) : ObjId → Prop :=
  letI : DecidablePred D := decPred D
  fun v => (S_old1 v ∧ D v) ∨ (W0 v ∧ D v ∧ Cyclic (inducedSubgraph (σ.G_cyc TG) D) v)

/-- **Lemma 2.5(5b) — Base SSCC Admissibility** (`SPEC.md` §5.2):
    `baseSurvivorSelect` is an admissible `SurvivorOperator`. -/
noncomputable def baseSurvivorOp (TG : TypeGraph) : SurvivorOperator TG where
  select := baseSurvivorSelect TG
  subset_D := fun _ _ _ _ _ _ _ h => h.elim (fun h1 => h1.2) (fun h2 => h2.2.1)
  dfvs_D := by
    intro σ W0 D S_old1 hdecD hdecSel hwf hpart hD_cyc
    rw [isDFVS_iff_hits_all_simpleCycles]
    intro C
    have hsub : ∀ e ∈ (inducedSubgraph (σ.G_heap TG) D).edges, e ∈ (σ.G_heap TG).edges := fun e he =>
      (mem_inducedSubgraph_edges.mp he).1
    let C_heap : SimpleCycle (σ.G_heap TG) := C.mapSubgraph hsub
    obtain ⟨w, hwC, hwW⟩ := (isDFVS_iff_hits_all_simpleCycles _ _).mp hwf.i5_dfvs C_heap
    have hwD : D w := (mem_inducedSubgraph_verts.mp (C.verts_mem_graph hwC)).2
    rcases (hpart w).mp hwW with hw0 | hsold
    · refine ⟨w, hwC, Or.inr ⟨hw0, hwD, ?_⟩⟩
      have hcyc_h : Cyclic (inducedSubgraph (σ.G_heap TG) D) w := C.all_cyclic hwC
      have hcyc_c : Cyclic (inducedSubgraph (σ.G_cyc TG) D) w :=
        (cyclic_inducedSubgraph_G_cyc_iff_G_heap hD_cyc w).mpr hcyc_h
      exact hcyc_c.mono fun e he => by
        have ⟨he0, hs, hd⟩ := mem_inducedSubgraph_edges.mp he
        exact (@mem_inducedSubgraph_edges _ _ _ _ (σ.G_cyc TG) D (decPred D) e).mpr ⟨he0, hs, hd⟩
    · exact ⟨w, hwC, Or.inl ⟨hsold, hwD⟩⟩

end PhasesAndOperator

/-! ## 5.2 Lemma 2.5 — Out-Closure, Exact Trial-RC, Cycle Trichotomy, and Phase 2b Safety -/

section Lemma25

/-- **Lemma 2.5(1) (Out-closure of `M` in `G_cyc`)** (`SPEC.md` §5.2):
    If `u ∈ M` and `(u, s, v) ∈ E_heap(σ)` with `v ∈ V_cyc(σ)`, then `v ∈ M`. -/
theorem lemma_2_5_M_out_closed {TG : TypeGraph} {σ : SafeState} {Seeds : ObjId → Prop}
    {u v : ObjId} (hu : markGrayM TG σ Seeds u)
    (hadj : Adj (σ.G_heap TG) u v) (hv_cyc : σ.isCycObj TG v = true) :
    markGrayM TG σ Seeds v := by
  obtain ⟨s, hs, hscyc, hreach⟩ := hu
  obtain ⟨e, he, hsrc, hdst⟩ := hadj
  have hu_cyc : σ.isCycObj TG u = true := markGrayM_subset_cyc ⟨s, hs, hscyc, hreach⟩
  have he_cyc : e ∈ (σ.G_cyc TG).edges :=
    mem_G_cyc_edges_iff.mpr ⟨he, hsrc ▸ hu_cyc, hdst ▸ hv_cyc⟩
  exact ⟨s, hs, hscyc, hreach.trans (Reach.single ⟨e, he_cyc, hsrc, hdst⟩)⟩

/-- **Lemma 2.5(2) (Out-closure of `D` in `G_cyc`)** (`SPEC.md` §5.2):
    If `u ∈ D` and `(u, s, v) ∈ E_heap(σ)` with `v ∈ V_cyc(σ)`, then `v ∈ D`. -/
theorem lemma_2_5_D_out_closed {TG : TypeGraph} {σ : SafeState} {Seeds : ObjId → Prop}
    [DecidablePred (markGrayM TG σ Seeds)]
    {u v : ObjId} (hu : rescueD TG σ (markGrayM TG σ Seeds) u)
    (hadj : Adj (σ.G_heap TG) u v) (hv_cyc : σ.isCycObj TG v = true) :
    rescueD TG σ (markGrayM TG σ Seeds) v := by
  obtain ⟨d, hd0, hreach⟩ := hu
  have huM : markGrayM TG σ Seeds u := rescueD_subset_M ⟨d, hd0, hreach⟩
  have hvM : markGrayM TG σ Seeds v := lemma_2_5_M_out_closed huM hadj hv_cyc
  have hu_cyc : σ.isCycObj TG u = true := markGrayM_subset_cyc huM
  obtain ⟨e, he, hsrc, hdst⟩ := hadj
  have he_cyc : e ∈ (σ.G_cyc TG).edges :=
    mem_G_cyc_edges_iff.mpr ⟨he, hsrc ▸ hu_cyc, hdst ▸ hv_cyc⟩
  have he_M : e ∈ (inducedSubgraph (σ.G_cyc TG) (markGrayM TG σ Seeds)).edges :=
    mem_inducedSubgraph_edges.mpr ⟨he_cyc, hsrc ▸ huM, hdst ▸ hvM⟩
  exact ⟨d, hd0, hreach.trans (Reach.single ⟨e, he_M, hsrc, hdst⟩)⟩

/-- **Lemma 2.5(3) (Exact Trial-RC Identity)** (`SPEC.md` §5.2):
    For every `v ∈ M` under `WF TG σ`,
    `trialRc(v) = σ.roots v + inDegIn (G_heap σ) (fun u => ¬ M u) v`
    and `inDegIn (G_heap σ) M v ≤ H(v).rc`. -/
theorem lemma_2_5_trialRc_exact {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {Seeds : ObjId → Prop} [DecidablePred (markGrayM TG σ Seeds)]
    {v : ObjId} (hvM : markGrayM TG σ Seeds v) :
    trialRc TG σ (markGrayM TG σ Seeds) v =
      σ.roots v + inDegIn (σ.G_heap TG) (fun u => ¬ markGrayM TG σ Seeds u) v := by
  have hv_cyc : σ.isCycObj TG v = true := markGrayM_subset_cyc hvM
  have hv_live : v ∈ σ.liveIds := SafeState.isCycObj_mem_liveIds hv_cyc
  have hsome : (σ.heap v).isSome := (σ.heap_dom v).mpr hv_live
  cases hr : σ.heap v with
  | none => simp [hr] at hsome
  | some r =>
    have himm : r.immortal = false := hwf.isCycObj_nonimmortal hv_cyc hr
    have hacc := hwf.i1_arc_accounting v r hr himm
    have hsplit := inDeg_split (σ.G_heap TG) (markGrayM TG σ Seeds) v
    unfold trialRc
    simp only [hr]
    omega

/-- Corollary of Lemma 2.5(3): `trialRc > 0 ↔ roots ≥ 1 ∨ inDegIn (V \ M) ≥ 1`. -/
theorem lemma_2_5_trialRc_pos_iff {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {Seeds : ObjId → Prop} [DecidablePred (markGrayM TG σ Seeds)]
    {v : ObjId} (hvM : markGrayM TG σ Seeds v) :
    trialRc TG σ (markGrayM TG σ Seeds) v > 0 ↔
      σ.roots v ≥ 1 ∨ inDegIn (σ.G_heap TG) (fun u => ¬ markGrayM TG σ Seeds u) v ≥ 1 := by
  rw [lemma_2_5_trialRc_exact hwf hvM]
  omega

/-- **Lemma 2.5(4) (Cycle Trichotomy)** (`SPEC.md` §5.2):
    Every simple directed cycle `C` of `G_heap(σ)` lies wholly inside one of the three disjoint
    regions: `V(C) ⊆ D`, `V(C) ⊆ Γ = M \ D`, or `V(C) ⊆ V \ M`. -/
theorem lemma_2_5_cycle_trichotomy {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {Seeds : ObjId → Prop} [DecidablePred (markGrayM TG σ Seeds)]
    (C : SimpleCycle (σ.G_heap TG)) :
    (∀ v ∈ C.verts, rescueD TG σ (markGrayM TG σ Seeds) v) ∨
    (∀ v ∈ C.verts, whiteGamma TG σ (markGrayM TG σ Seeds) v) ∨
    (∀ v ∈ C.verts, ¬ markGrayM TG σ Seeds v) := by
  let M := markGrayM TG σ Seeds
  let D := rescueD TG σ M
  have hall_cyc : ∀ v ∈ C.verts, σ.isCycObj TG v = true := fun v hv =>
    ((lemma_2_0_cycle_homogeneity hwf C).1 v hv).1
  have hwalk_M : ∀ u ∈ C.verts, M u → ∀ v ∈ C.verts, M v := by
    intro u hu hMu v hv
    have hr : Reach (σ.G_heap TG) u v := (C.reachPlus_all hu hv).toReach
    have hstep : ∀ a b, Reach (inducedSubgraph (σ.G_heap TG) (fun x => x ∈ C.verts)) a b → M a → M b := by
      intro a b h hMa
      induction h with
      | refl => exact hMa
      | step hadj _ ih =>
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        have ⟨he0, _, hdv⟩ := mem_inducedSubgraph_edges.mp he
        have hMb : M e.dst := lemma_2_5_M_out_closed (hsrc ▸ hMa) ⟨e, he0, rfl, rfl⟩ (hall_cyc e.dst hdv)
        exact ih (hdst ▸ hMb)
    let C_in := C.toInduced (X := fun x => x ∈ C.verts) (fun _ h => h)
    exact hstep u v (C_in.reachPlus_all hu hv).toReach hMu
  have hwalk_D : ∀ u ∈ C.verts, D u → ∀ v ∈ C.verts, D v := by
    intro u hu hDu v hv
    have hstep : ∀ a b, Reach (inducedSubgraph (σ.G_heap TG) (fun x => x ∈ C.verts)) a b → D a → D b := by
      intro a b h hDa
      induction h with
      | refl => exact hDa
      | step hadj _ ih =>
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        have ⟨he0, _, hdv⟩ := mem_inducedSubgraph_edges.mp he
        have hDb : D e.dst := lemma_2_5_D_out_closed (hsrc ▸ hDa) ⟨e, he0, rfl, rfl⟩ (hall_cyc e.dst hdv)
        exact ih (hdst ▸ hDb)
    let C_in := C.toInduced (X := fun x => x ∈ C.verts) (fun _ h => h)
    exact hstep u v (C_in.reachPlus_all hu hv).toReach hDu
  by_cases hM : ∃ u ∈ C.verts, M u
  · obtain ⟨u, huC, huM⟩ := hM
    have hallM : ∀ v ∈ C.verts, M v := hwalk_M u huC huM
    by_cases hD : ∃ w ∈ C.verts, D w
    · obtain ⟨w, hwC, hwD⟩ := hD
      exact Or.inl (hwalk_D w hwC hwD)
    · refine Or.inr (Or.inl fun v hv => ⟨hallM v hv, fun hvD => hD ⟨v, hv, hvD⟩⟩)
  · exact Or.inr (Or.inr fun v hv hvM => hM ⟨v, hv, hvM⟩)

/-- **Lemma 2.5(5a) (Parametric Phase 2b DFVS Preservation)** (`SPEC.md` §5.2):
    For ANY admissible `SurvivorOperator U`, setting `S_old_2 := (S_old_1 \ D) ∪ W'_surv`
    yields `IsDFVS (G_heap(σ)[V \ Γ]) (S_old_2 \ Γ)`. -/
theorem lemma_2_5_phase2b_dfvs {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    (U : SurvivorOperator TG) (fullDrain : Bool) (P_extra : ObjId → Prop)
    [DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra))]
    [DecidablePred (whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)))]
    [DecidablePred (fun v => ¬ whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v)] :
    let W0 := roundW0 σ fullDrain
    let S_old1 := roundSOld1 σ fullDrain
    let Seeds := roundSeeds TG σ fullDrain P_extra
    let M := markGrayM TG σ Seeds
    let D := rescueD TG σ M
    let Gamma := whiteGamma TG σ M
    let W'_surv := U.select σ W0 D S_old1
    let S_old2 := fun v => (S_old1 v ∧ ¬ D v) ∨ W'_surv v
    letI : DecidablePred (fun v => S_old2 v ∧ ¬ Gamma v) := decPred _
    IsDFVS (inducedSubgraph (σ.G_heap TG) (fun v => ¬ Gamma v)) (fun v => S_old2 v ∧ ¬ Gamma v) := by
  intro W0 S_old1 Seeds M D Gamma W'_surv S_old2
  letI : DecidablePred D := decPred D
  letI : DecidablePred W'_surv := decPred W'_surv
  letI : DecidablePred (fun v => S_old2 v ∧ ¬ Gamma v) := decPred _
  rw [isDFVS_iff_hits_all_simpleCycles]
  intro C
  have hsub : ∀ e ∈ (inducedSubgraph (σ.G_heap TG) (fun v => ¬ Gamma v)).edges,
      e ∈ (σ.G_heap TG).edges := fun e he => (mem_inducedSubgraph_edges.mp he).1
  let C_heap : SimpleCycle (σ.G_heap TG) := C.mapSubgraph hsub
  have hno_gamma : ∀ v ∈ C.verts, ¬ Gamma v := fun v hv =>
    (mem_inducedSubgraph_verts.mp (C.verts_mem_graph hv)).2
  have hD_cyc : ∀ v, D v → σ.isCycObj TG v = true := fun v hvD =>
    markGrayM_subset_cyc (rescueD_subset_M hvD)
  rcases lemma_2_5_cycle_trichotomy (Seeds := Seeds) hwf C_heap with hallD | hallG | hallNotM
  · -- Case 1: `V(C) ⊆ D` -> covered by admissibility `U.dfvs_D`!
    let C_D : SimpleCycle (inducedSubgraph (σ.G_heap TG) D) := C_heap.toInduced hallD
    have hdfvsD := U.dfvs_D σ W0 D S_old1 hwf (roundW0_union_roundSOld1 σ fullDrain) hD_cyc
    obtain ⟨w, hwC, hwSel⟩ := (isDFVS_iff_hits_all_simpleCycles _ _).mp hdfvsD C_D
    have hwD : D w := U.subset_D σ W0 D S_old1 hwf hD_cyc w hwSel
    exact ⟨w, hwC, Or.inr hwSel, fun hG => hG.2 hwD⟩
  · -- Case 2: `V(C) ⊆ Γ` -> impossible since `C` is non-empty and avoids `Γ`!
    have hv0 := List.getElem_mem C.length_pos
    exact absurd (hallG _ hv0) (hno_gamma _ hv0)
  · -- Case 3: `V(C) ⊆ V \ M` -> covered by undrained `S_old_1 \ M ⊆ S_old_2 \ Γ`!
    obtain ⟨w, hwC, hwW⟩ := (isDFVS_iff_hits_all_simpleCycles _ _).mp hwf.i5_dfvs C_heap
    have hwNotM : ¬ M w := hallNotM w hwC
    have hwNotW0 : ¬ W0 w := fun hw0 =>
      hwNotM (seed_mem_markGrayM (Or.inl hw0) (hwf.i4_subset_cyc w hwW))
    have hwSOld1 : S_old1 w := by
      rcases (roundW0_union_roundSOld1 σ fullDrain w).mp hwW with hw0 | hsold
      · exact absurd hw0 hwNotW0
      · exact hsold
    have hwNotD : ¬ D w := fun hwD => hwNotM (rescueD_subset_M hwD)
    have hwNotG : ¬ Gamma w := fun hwG => hwNotM hwG.1
    exact ⟨w, hwC, Or.inl ⟨hwSOld1, hwNotD⟩, hwNotG⟩

/-- **Lemma 2.5(5c) — Acyclicity of Discarded Trivial-SCC Witnesses in Base SSCC** (`SPEC.md` §5.2):
    Every drained witness `w ∈ (W_0 ∩ D) \ W'_base` lies on NO directed cycle anywhere in `G_heap(σ)`. -/
theorem lemma_2_5_base_discarded_acyclic {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    (fullDrain : Bool) (P_extra : ObjId → Prop)
    [DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra))]
    {w : ObjId}
    (hwD : rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) w)
    (hdisc : ¬ baseSurvivorSelect TG σ (roundW0 σ fullDrain)
      (rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)))
      (roundSOld1 σ fullDrain) w)
    (hw0 : roundW0 σ fullDrain w) :
    ¬ Cyclic (σ.G_heap TG) w := by
  intro hcyc
  let M := markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)
  let D := rescueD TG σ M
  letI : DecidablePred D := decPred D
  obtain ⟨C, hwC⟩ := exists_simpleCycle_through_of_cyclic hcyc
  rcases lemma_2_5_cycle_trichotomy (Seeds := roundSeeds TG σ fullDrain P_extra) hwf C with hallD | hallG | hallNotM
  · apply hdisc
    apply Or.inr
    refine ⟨hw0, hwD, ?_⟩
    have hD_cyc : ∀ v, D v → σ.isCycObj TG v = true := fun v hvD =>
      markGrayM_subset_cyc (rescueD_subset_M hvD)
    have hcyc_h : Cyclic (inducedSubgraph (σ.G_heap TG) D) w :=
      (C.toInduced hallD).all_cyclic hwC
    exact (cyclic_inducedSubgraph_G_cyc_iff_G_heap hD_cyc w).mpr hcyc_h
  · exact (hallG w hwC).2 hwD
  · exact hallNotM w hwC (rescueD_subset_M hwD)

end Lemma25

/-! ## 5.3 Executable Functional Specification of `CollectRound`, `MinorGC`, `MajorGC`, and `MajorGC_CSR` -/

section FunctionalCollector

/-- Phase 2b state update when `Γ = ∅`: updates `sNew := []`, `sOld := S_old_2 ∩ V`,
    `inWitness` header bits, and `allocCtr` without modifying heap domain, slots, rc, roots, or weakCB. -/
def phase2bState (σ : SafeState) (fullDrain : Bool)
    (S_old2 : ObjId → Prop) [DecidablePred S_old2] : SafeState :=
  let newSOld := σ.liveIds.filter (fun o => decide (S_old2 o))
  { liveIds := σ.liveIds
    liveIds_nodup := σ.liveIds_nodup
    heap := fun o => (σ.heap o).map (fun r => { r with inWitness := decide (S_old2 o) })
    heap_dom := fun o => by
      have h := σ.heap_dom o
      cases hho : σ.heap o <;> simp [hho] at h ⊢ <;> exact h
    roots := σ.roots
    weakIds := σ.weakIds
    weakIds_nodup := σ.weakIds_nodup
    weakCB := σ.weakCB
    weakCB_dom := σ.weakCB_dom
    sNew := []
    sNew_nodup := List.nodup_nil
    sOld := newSOld
    sOld_nodup := list_nodup_filter σ.liveIds_nodup _
    allocCtr := if fullDrain || newSOld.isEmpty then 0 else σ.allocCtr }

/-- Phase 3 Steps 1–4 intermediate state `σ_white` prior to `CascadeRelease(Q_ext)`:
    deletes `Γ` from `liveIds`/`heap`, clears `sNew`, restricts `sOld` to `S_old_3 \ Γ`,
    updates `inWitness` header bits in lockstep, and invalidates weak targets pointing into `Γ`. -/
def phase3WhiteState (σ : SafeState) (fullDrain : Bool)
    (S_old3 Gamma : ObjId → Prop) [DecidablePred S_old3] [DecidablePred Gamma] : SafeState :=
  let newLive := σ.liveIds.filter (fun o => decide (¬ Gamma o))
  let newSOld := newLive.filter (fun o => decide (S_old3 o))
  { liveIds := newLive
    liveIds_nodup := list_nodup_filter σ.liveIds_nodup _
    heap := fun o =>
      if Gamma o then none
      else (σ.heap o).map (fun r => { r with inWitness := decide (S_old3 o) })
    heap_dom := fun o => by
      simp only [newLive, List.mem_filter, decide_eq_true_eq]
      by_cases hg : Gamma o
      · simp [hg]
      · simp only [hg, ite_false]
        have h := σ.heap_dom o
        cases hho : σ.heap o with
        | none =>
          simp only [hho, Option.isSome_none, Bool.false_eq_true, false_iff] at h
          simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, false_iff]
          exact fun hmem => h hmem.1
        | some r =>
          simp only [hho, Option.isSome_some, true_iff] at h
          simp only [Option.map_some, Option.isSome_some, true_iff]
          exact ⟨h, not_false⟩
    roots := σ.roots
    weakIds := σ.weakIds
    weakIds_nodup := σ.weakIds_nodup
    weakCB := fun cb =>
      (σ.weakCB cb).map (fun wr =>
        match wr.target with
        | some o => if Gamma o then { wr with target := none } else wr
        | none => wr)
    weakCB_dom := fun cb => by
      have h := σ.weakCB_dom cb
      cases hcb : σ.weakCB cb <;> simp [hcb] at h ⊢ <;> exact h
    sNew := []
    sNew_nodup := List.nodup_nil
    sOld := newSOld
    sOld_nodup := list_nodup_filter (list_nodup_filter σ.liveIds_nodup _) _
    allocCtr := if fullDrain || newSOld.isEmpty then 0 else σ.allocCtr }

/-- Phase 3 Step 3 external release worklist `Q_ext`: every strong ARC target `c ∈ V_arc \ Γ`
    of an outgoing strong edge `(w, s, c)` with `w ∈ Γ`. -/
def phase3QExt (TG : TypeGraph) (σ : SafeState) (Gamma : ObjId → Prop) [DecidablePred Gamma] :
    List ObjId :=
  ((σ.G_heap TG).edges.filter (fun e => decide (Gamma e.src ∧ ¬ Gamma e.dst ∧ σ.isArc e.dst = true))).map
    Edge.dst

/-- **Parametric `CollectRound_U(σ, fullDrain, P_extra)`** (`SPEC.md` §5.1):
    Returns `(σ', |Γ|, P_next)` where `P_next` is the list of surviving cycle-capable nodes
    decremented during Phase 3's `CascadeRelease(Q_ext)` (`DIRTY_CASCADE_SEEDS`). -/
noncomputable def collectRound (TG : TypeGraph) (U : SurvivorOperator TG)
    (σ : SafeState) (fullDrain : Bool) (P_extra : ObjId → Prop) :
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
      let res := cascadeRelease TG σ_w Q_ext
      (res.1, gammaCount, res.2.1)

/-- **`MinorGC_U(σ)`**: single round with `fullDrain = false`, `P_extra = ∅`. -/
noncomputable def minorGC (TG : TypeGraph) (U : SurvivorOperator TG) (σ : SafeState) :
    SafeState × Nat × List ObjId :=
  collectRound TG U σ false (fun _ => False)

/-- Fuel-bounded naive full-drain **`MajorGC_U`** loop (`run_sscc_collect_legacy_rounds`):
    returns `(σ_final, roundsExecuted)`. -/
noncomputable def majorGCFuel (TG : TypeGraph) (U : SurvivorOperator TG) :
    Nat → SafeState → SafeState × Nat
  | 0, σ => (σ, 0)
  | fuel + 1, σ =>
    if σ.sNew = [] ∧ σ.sOld = [] then
      ({ σ with allocCtr := 0 }, 0)
    else
      let res := collectRound TG U σ true (fun _ => False)
      if res.2.1 = 0 then
        (res.1, 1)
      else
        let next := majorGCFuel TG U fuel res.1
        (next.1, next.2 + 1)

/-- Canonical naive full-drain **`MajorGC_U(σ)`** with sufficient fuel `|V(σ)| + 1`. -/
noncomputable def majorGC (TG : TypeGraph) (U : SurvivorOperator TG) (σ : SafeState) :
    SafeState × Nat :=
  majorGCFuel TG U (σ.liveIds.length + 1) σ

/-- Fuel-bounded **Dirty-Seed CSR Rounds `r ≥ 1`** (`run_sscc_collect_csr_rounds`, `fullDrain = false`,
    `check_old = true`, seeded from `P_r ∪ S_new` with Tier-1 short-circuit `P = [] ∧ sNew = []`). -/
noncomputable def dirtySeedRoundsFuel (TG : TypeGraph) (U : SurvivorOperator TG) :
    Nat → SafeState → List ObjId → SafeState × Nat
  | 0, σ, _ => (σ, 0)
  | fuel + 1, σ, P =>
    if P = [] ∧ σ.sNew = [] then
      (σ, 0)
    else
      let res := collectRound TG U σ false (fun v => v ∈ P)
      if res.2.1 = 0 then
        (res.1, 1)
      else
        let next := dirtySeedRoundsFuel TG U fuel res.1 res.2.2
        (next.1, next.2 + 1)

/-- Fuel-bounded **2-Tier Dirty-Seed CSR `MajorGC_CSR,U`** (`SPEC.md` §5.1, `runtime.rs:7521-7815`):
    Round 0 executes full drain (`fullDrain = true`), followed by `dirtySeedRoundsFuel` for Rounds `r ≥ 1`. -/
noncomputable def dirtySeedMajorGCFuel (TG : TypeGraph) (U : SurvivorOperator TG) :
    Nat → SafeState → SafeState × Nat
  | 0, σ => (σ, 0)
  | fuel + 1, σ =>
    if σ.sNew = [] ∧ σ.sOld = [] then
      ({ σ with allocCtr := 0 }, 0)
    else
      let r0 := collectRound TG U σ true (fun _ => False)
      if r0.2.1 = 0 then
        (r0.1, 1)
      else
        let next := dirtySeedRoundsFuel TG U fuel r0.1 r0.2.2
        (next.1, next.2 + 1)

/-- Canonical **2-Tier Dirty-Seed CSR `MajorGC_CSR,U(σ)`** with sufficient fuel `|V(σ)| + 1`. -/
noncomputable def dirtySeedMajorGC (TG : TypeGraph) (U : SurvivorOperator TG) (σ : SafeState) :
    SafeState × Nat :=
  dirtySeedMajorGCFuel TG U (σ.liveIds.length + 1) σ

/-- **Tier-3 Debug Cross-Check Predicate (`TALQOR_SSCC_VERIFY_FULL_RESCAN`, `SPEC.md` §5.5)**:
    Non-mutating full-`W` Phase 1 + Phase 2 trial-RC and rescue verification returning `|Γ_verify|`. -/
noncomputable def verifyFullRescanGammaCount (TG : TypeGraph) (σ : SafeState) : Nat :=
  let M := markGrayM TG σ σ.witnesses
  letI : DecidablePred M := decPred M
  let Gamma := whiteGamma TG σ M
  letI : DecidablePred Gamma := decPred Gamma
  card (σ.G_heap TG) Gamma

end FunctionalCollector

end SSCC
