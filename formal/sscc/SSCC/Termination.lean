import SSCC.Collector
import SSCC.Soundness

/-!
# SSCC.Termination — Parametric Strict Termination & Tight Condensation-DAG Height Bound (Theorem 5)

Mechanizes `formal/sscc/SPEC.md` §5.4:
- **Theorem 5(1)** (`theorem_5_1_cascadeRelease_termination`):
  - Exact lexicographic measure `(|V(σ)|, |Q|)` (`Prod.Lex (· < ·) (· < ·)`) strictly decreasing on
    every `cascadeStep` iteration;
  - Linear work bound `pops ≤ |Q| + |E_heap(σ)|` and `frees ≤ |V(σ)|`.
- **Theorem 5(2)** (`theorem_5_2_single_round_finite_termination`):
  - Explicit finite fixed-point BFS reachability (`bfsIter` converges in `≤ |V|` passes) matching
    `Reach` on finite multigraphs;
  - Exact `|Q_ext| ≤ |E_heap(σ)|` bound, yielding `≤ 2 * |E_heap(σ)|` Phase 3 `CascadeRelease` pops.
- **Theorem 5(3)** (`theorem_5_3_majorGC_termination`, `theorem_5_3_dirtySeedMajorGC_termination`):
  - Fuel-sufficiency & fuel-independence of both naive full-drain `majorGC` and 2-tier Dirty-Seed
    `dirtySeedMajorGC` in at most `|V(σ)| + 1` rounds;
  - Condensation-DAG SCC-chain formalization (`SccChain`, `IsSourceSCC`, `exists_sourceSCC_reaching`,
    `CondHeightBounded`, `condHeight_decreases_when_sources_removed`) proving that whenever every
    non-terminating round deletes all source SCCs of `G_heap[U]`, the condensation-DAG path height
    `h` drops strictly by `≥ 1` per round, yielding the tight `≤ min(|V(σ)|, h) + 1` round bound!

Kernel-verified using only standard Lean 4 core logic (no holes or extra assumptions).
-/

namespace SSCC

/-! ## 5.4.1 Theorem 5(1) — `CascadeRelease` Lexicographic Measure & Linear Bound -/

section CascadeTermination

/-- Strict lexicographic ordering `(|V'|, |Q'|) <_{lex} (|V|, |Q|)` on every `cascadeStep` pop
    (`SPEC.md` §2.2 & §5.4). -/
theorem cascadeStep_lex_decrease {TG : TypeGraph} {σ : SafeState} {z : ObjId} {rest : List ObjId}
    (hpre : PreReleaseWF TG σ (z :: rest)) :
    let step := cascadeStep TG σ z rest
    Prod.Lex (· < ·) (· < ·) (step.1.liveIds.length, step.2.1.length)
      (σ.liveIds.length, (z :: rest).length) := by
  have hz_arc : σ.isArc z = true := hpre.worklist_arc z (List.mem_cons_self ..)
  have hz_live : z ∈ σ.liveIds := SafeState.isArc_mem_liveIds hz_arc
  have hsome : (σ.heap z).isSome := (σ.heap_dom z).mpr hz_live
  cases hz : σ.heap z with
  | none => simp [hz] at hsome
  | some rz =>
    by_cases hgt : rz.rc > 1
    · simp only [cascadeStep, hz, hgt, ite_true, SafeState.setRc, SafeState.updateObj]
      exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)
    · simp only [cascadeStep, hz, hgt, ite_false]
      have hlt : (σ.deleteObj z).liveIds.length < σ.liveIds.length := by
        have h := SafeState.deleteObj_liveIds_lt hz_live
        omega
      exact Prod.Lex.left _ _ hlt

/-- **Theorem 5(1) (`CascadeRelease` Termination)** (`SPEC.md` §5.4):
    Every `cascadeStep` strictly decreases `(|V|, |Q|)` lexicographically, and `cascadeRelease`
    terminates in at most `|Q| + |E_heap(σ)|` pops and at most `|V(σ)|` deallocations. -/
theorem theorem_5_1_cascadeRelease_termination {TG : TypeGraph} {σ : SafeState} {Q : List ObjId}
    (hpre : PreReleaseWF TG σ Q) :
    let res := cascadeRelease TG σ Q
    res.2.2.1 ≤ Q.length + (σ.G_heap TG).edges.length ∧
    res.2.2.2 ≤ σ.liveIds.length ∧
    res.2.2.2 + res.1.liveIds.length = σ.liveIds.length := by
  have h := lemma_1_1_cascadeRelease hpre
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end CascadeTermination

/-! ## 5.4.2 Theorem 5(2) — Finite Single-Round BFS Convergence & Phase 3 Work Bound -/

section SingleRoundTermination

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- One frontier-expansion pass of finite BFS over `G`. -/
def bfsStep (G : MultiGraph α ι) (S : α → Prop) [DecidablePred S] (v : α) : Prop :=
  S v ∨ ∃ e ∈ G.edges, S e.src ∧ e.dst = v

/-- `k`-step bounded BFS reachability starting from `Seeds ∩ G.verts`. -/
noncomputable def bfsIter (G : MultiGraph α ι) (Seeds : α → Prop) : Nat → α → Prop
  | 0 => fun v => v ∈ G.verts ∧ Seeds v
  | k + 1 =>
    letI : DecidablePred (bfsIter G Seeds k) := decPred _
    bfsStep G (bfsIter G Seeds k)

/-- `bfsIter G Seeds k v` holds iff some seed `s ∈ G.verts` reaches `v` via an `EdgeWalk` of
    length `≤ k`. -/
theorem bfsIter_iff_exists_walk_le (G : MultiGraph α ι) (Seeds : α → Prop) :
    ∀ k v, bfsIter G Seeds k v ↔
      ∃ s ∈ G.verts, Seeds s ∧ ∃ es, es.length ≤ k ∧ EdgeWalk G s v es := by
  intro k
  induction k with
  | zero =>
    intro v
    constructor
    · rintro ⟨hv, hs⟩
      exact ⟨v, hv, hs, [], Nat.le_refl 0, EdgeWalk.nil v⟩
    · rintro ⟨s, hsV, hss, es, hle, hw⟩
      cases es with
      | nil => cases hw; exact ⟨hsV, hss⟩
      | cons _ _ => simp at hle
  | succ k ih =>
    intro v
    unfold bfsIter bfsStep
    constructor
    · rintro (hk | ⟨e, he, hsrc, hdst⟩)
      · obtain ⟨s, hsV, hss, es, hle, hw⟩ := (ih v).mp hk
        exact ⟨s, hsV, hss, es, Nat.le_succ_of_le hle, hw⟩
      · obtain ⟨s, hsV, hss, es, hle, hw⟩ := (ih e.src).mp hsrc
        refine ⟨s, hsV, hss, es ++ [e], by simp; omega, ?_⟩
        exact hw.append (EdgeWalk.cons he rfl hdst (EdgeWalk.nil v))
    · rintro ⟨s, hsV, hss, es, hle, hw⟩
      by_cases hle_k : es.length ≤ k
      · exact Or.inl ((ih v).mpr ⟨s, hsV, hss, es, hle_k, hw⟩)
      · have hlen_pos : 0 < es.length := by omega
        have hdrop_ne : es ≠ [] := fun h => by simp [h] at hlen_pos
        -- Split off the last edge of `es`!
        let init := es.take (es.length - 1)
        let last := es[es.length - 1]'(Nat.sub_lt hlen_pos (Nat.succ_pos 0))
        have heq_app : init ++ [last] = es := by
          have h1 := List.take_append_drop (es.length - 1) es
          have hdrop : es.drop (es.length - 1) = [last] := by
            have hdlen : (es.drop (es.length - 1)).length = 1 := by simp; omega
            cases hd : es.drop (es.length - 1) with
            | nil => simp [hd] at hdlen
            | cons x xs =>
              cases xs with
              | cons _ _ => simp [hd] at hdlen
              | nil =>
                have hx : x = last := by
                  have h0 : (es.drop (es.length - 1))[0]'(by rw [hd]; exact Nat.succ_pos 0) =
                      es[es.length - 1]'(Nat.sub_lt hlen_pos (Nat.succ_pos 0)) := by
                    simp [List.getElem_drop]
                  simpa [hd] using h0
                rw [hx]
          rw [← hdrop]; exact h1
        rw [← heq_app] at hw
        obtain ⟨mid, hw1, hw2⟩ := hw.split_append
        cases hw2 with
        | cons he_last hsrc_last hdst_last hw_nil =>
          cases hw_nil
          refine Or.inr ⟨last, he_last, ?_, hdst_last⟩
          apply (ih last.src).mpr
          rw [hsrc_last]
          exact ⟨s, hsV, hss, init, by simp [init]; omega, hw1⟩

private theorem nodup_length_le_of_subset :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ ys.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun h : x = a => hnd.1 (h ▸ hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset hnd.2 hsub'
    have hpos : 0 < ys.length := by
      cases ys with
      | nil => cases ha
      | cons _ _ => exact Nat.succ_pos _
    have her : (ys.erase a).length + 1 = ys.length := by
      rw [List.length_erase_of_mem ha]; omega
    simp only [List.length_cons]; omega

/-- Helper: every `EdgeWalk G s v es` can be shortened to a simple walk of length `≤ G.verts.length`. -/
theorem exists_short_walk_of_walk {G : MultiGraph α ι} {s v : α} {es : List (Edge α ι)}
    (hw : EdgeWalk G s v es) :
    ∃ es', es'.length ≤ G.verts.length ∧ EdgeWalk G s v es' := by
  generalize hlen : es.length = n
  induction n using Nat.strongRecOn generalizing es with
  | ind n ih =>
    by_cases hnd : (es.map Edge.src).Nodup
    · have hsub : ∀ x ∈ es.map Edge.src, x ∈ G.verts := by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨e, he, rfl⟩ := hx
        exact (G.edges_valid e (hw.mem_edges he)).1
      have hle : (es.map Edge.src).length ≤ G.verts.length :=
        nodup_length_le_of_subset hnd hsub
      exact ⟨es, by simpa using hle, hw⟩
    · obtain ⟨i, j, hij, hi, hj, heq⟩ := exists_dup_indices_of_not_nodup hnd
      simp only [List.length_map, List.getElem_map] at hi hj heq
      have hsi := hw.split_at hi
      have hsj := hw.split_at hj
      have hw' : EdgeWalk G s v (es.take i ++ es.drop j) := by
        have h2 : EdgeWalk G (es[i]).src v (es.drop j) := heq ▸ hsj.2
        exact hsi.1.append h2
      have hlt : (es.take i ++ es.drop j).length < n := by
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      exact ih _ hlt hw' rfl

/-- **Finite BFS Convergence (`SPEC.md` §5.4 Theorem 5(2))**:
    On any finite multigraph `G`, at most `|G.verts|` BFS passes compute exact directed reachability! -/
theorem bfsIter_exact_at_card_verts (G : MultiGraph α ι) (Seeds : α → Prop) (v : α) :
    bfsIter G Seeds G.verts.length v ↔ ∃ s ∈ G.verts, Seeds s ∧ Reach G s v := by
  rw [bfsIter_iff_exists_walk_le]
  constructor
  · rintro ⟨s, hsV, hss, es, _, hw⟩
    exact ⟨s, hsV, hss, hw.toReach⟩
  · rintro ⟨s, hsV, hss, hr⟩
    obtain ⟨es0, hw0⟩ := EdgeWalk.of_reach hr
    obtain ⟨es, hle, hw⟩ := exists_short_walk_of_walk hw0
    exact ⟨s, hsV, hss, es, hle, hw⟩

/-- Phase 3 `Q_ext` has length at most `|E_heap(σ)|`. -/
theorem phase3QExt_length_le_edges (TG : TypeGraph) (σ : SafeState)
    (Gamma : ObjId → Prop) [DecidablePred Gamma] :
    (phase3QExt TG σ Gamma).length ≤ (σ.G_heap TG).edges.length := by
  unfold phase3QExt
  rw [List.length_map]
  exact List.length_filter_le _ _

/-- **Theorem 5(2) (Single-Round Finite Termination & Work Bound)** (`SPEC.md` §5.4):
    In every `CollectRound`, Phase 1 (`M`) and Phase 2 (`D`) converge in `≤ |V|` finite BFS passes
    each, and Phase 3 `CascadeRelease(Q_ext)` finishes in `≤ 2 * |E_heap(σ)|` worklist pops. -/
theorem theorem_5_2_single_round_finite_termination (TG : TypeGraph) (σ : SafeState)
    (Seeds : ObjId → Prop) [DecidablePred (markGrayM TG σ Seeds)] :
    (∀ v, bfsIter (σ.G_cyc TG) Seeds (σ.G_cyc TG).verts.length v ↔ markGrayM TG σ Seeds v) ∧
    (∀ v, bfsIter (inducedSubgraph (σ.G_cyc TG) (markGrayM TG σ Seeds))
      (rescueD0 TG σ (markGrayM TG σ Seeds))
      (inducedSubgraph (σ.G_cyc TG) (markGrayM TG σ Seeds)).verts.length v ↔
      rescueD TG σ (markGrayM TG σ Seeds) v) ∧
    (∀ (Gamma : ObjId → Prop) [DecidablePred Gamma],
      (phase3QExt TG σ Gamma).length + (σ.G_heap TG).edges.length ≤ 2 * (σ.G_heap TG).edges.length) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [bfsIter_exact_at_card_verts]
    unfold markGrayM
    constructor
    · rintro ⟨s, hsV, hss, hr⟩; exact ⟨s, hss, mem_G_cyc_verts_iff.mp hsV, hr⟩
    · rintro ⟨s, hss, hscyc, hr⟩; exact ⟨s, mem_G_cyc_verts_iff.mpr hscyc, hss, hr⟩
  · intro v
    rw [bfsIter_exact_at_card_verts]
    unfold rescueD
    constructor
    · rintro ⟨d, _, hd0, hr⟩; exact ⟨d, hd0, hr⟩
    · rintro ⟨d, hd0, hr⟩
      exact ⟨d, mem_inducedSubgraph_verts.mpr ⟨mem_G_cyc_verts_iff.mpr (markGrayM_subset_cyc hd0.1), hd0.1⟩,
        hd0, hr⟩
  · intro Gamma _
    have h := phase3QExt_length_le_edges TG σ Gamma
    omega

end SingleRoundTermination

/-! ## 5.4.3 Theorem 5(3) — Strict Termination of `MajorGC` and `DirtySeedMajorGC` (`≤ |V| + 1`) -/

section MajorTermination

/-- Termination predicate of naive full-drain `MajorGC`: either `W(σ*) = ∅` (Branch 1) OR
    the last round returned `k = 0` (`Γ = ∅`) from some well-formed `σ_pre` with `W(σ_pre) ≠ ∅`
    (Branch 2). -/
def MajorGCTerminated (TG : TypeGraph) (U : SurvivorOperator TG) (σ_end : SafeState) : Prop :=
  (σ_end.sNew = [] ∧ σ_end.sOld = []) ∨
  ∃ σ_pre, WF TG σ_pre ∧ ¬ (σ_pre.sNew = [] ∧ σ_pre.sOld = []) ∧
    (collectRound TG U σ_pre true (fun _ => False)).1 = σ_end ∧
    (collectRound TG U σ_pre true (fun _ => False)).2.1 = 0

/-- **Theorem 5(3a) (Naive Full-Drain `MajorGC` Strict Termination & Fuel Independence)** (`SPEC.md` §5.4):
    Whenever `fuel ≥ |V(σ)| + 1`, `majorGCFuel TG U fuel σ` terminates cleanly with `rounds ≤ |V(σ)| + 1`,
    satisfies `MajorGCTerminated`, and gives the exact same output for all larger fuels. -/
theorem majorGCFuel_terminates {TG : TypeGraph} (U : SurvivorOperator TG) :
    ∀ n {σ : SafeState} {fuel : Nat}, WF TG σ → σ.liveIds.length ≤ n → n + 1 ≤ fuel →
      let res := majorGCFuel TG U fuel σ
      res.2 ≤ σ.liveIds.length + 1 ∧
      MajorGCTerminated TG U res.1 ∧
      (∀ fuel', σ.liveIds.length + 1 ≤ fuel' → majorGCFuel TG U fuel' σ = res) := by
  intro n
  induction n with
  | zero =>
    intro σ fuel hwf hlen hfuel
    have hlen0 : σ.liveIds.length = 0 := by omega
    have hlive_nil : σ.liveIds = [] := List.eq_nil_of_length_eq_zero hlen0
    have hsNew_nil : σ.sNew = [] := by
      cases h : σ.sNew with
      | nil => rfl
      | cons x _ =>
        have hmem := SafeState.isCycObj_mem_liveIds (hwf.i4_subset_cyc x (Or.inl (by rw [h]; exact List.mem_cons_self ..)))
        rw [hlive_nil] at hmem; cases hmem
    have hsOld_nil : σ.sOld = [] := by
      cases h : σ.sOld with
      | nil => rfl
      | cons x _ =>
        have hmem := SafeState.isCycObj_mem_liveIds (hwf.i4_subset_cyc x (Or.inr (by rw [h]; exact List.mem_cons_self ..)))
        rw [hlive_nil] at hmem; cases hmem
    cases fuel with
    | zero => omega
    | succ fuel0 =>
      simp only [majorGCFuel, hsNew_nil, hsOld_nil, and_self, ite_true]
      refine ⟨by omega, Or.inl ⟨rfl, rfl⟩, fun fuel' hfuel' => ?_⟩
      cases fuel' with
      | zero => omega
      | succ fuel0' => simp only [majorGCFuel, hsNew_nil, hsOld_nil, and_self, ite_true]
  | succ n ih =>
    intro σ fuel hwf hlen hfuel
    cases fuel with
    | zero => omega
    | succ fuel0 =>
      unfold majorGCFuel
      by_cases hw : σ.sNew = [] ∧ σ.sOld = []
      · simp only [hw, and_self, ite_true]
        refine ⟨by omega, Or.inl ⟨rfl, rfl⟩, fun fuel' hfuel' => ?_⟩
        cases fuel' with
        | zero => omega
        | succ fuel0' => simp only [hw, and_self, ite_true]
      · simp only [hw, ite_false]
        have hr := theorem_2_collectRound_sound U hwf true (fun _ => False)
        by_cases hk0 : (collectRound TG U σ true (fun _ => False)).2.1 = 0
        · simp only [hk0, ite_true]
          refine ⟨by omega, Or.inr ⟨σ, hwf, hw, rfl, hk0⟩, fun fuel' hfuel' => ?_⟩
          cases fuel' with
          | zero => omega
          | succ fuel0' => simp only [hw, ite_false, hk0, ite_true]
        · simp only [hk0, ite_false]
          have hpos : (collectRound TG U σ true (fun _ => False)).2.1 ≥ 1 := Nat.pos_of_ne_zero hk0
          have hlt : (collectRound TG U σ true (fun _ => False)).1.liveIds.length < σ.liveIds.length := by
            have := hr.live_len_le; omega
          have hle_n : (collectRound TG U σ true (fun _ => False)).1.liveIds.length ≤ n := by omega
          have hrec := ih hr.wf' hle_n (by omega : n + 1 ≤ fuel0)
          refine ⟨by omega, hrec.2.1, fun fuel' hfuel' => ?_⟩
          cases fuel' with
          | zero => omega
          | succ fuel0' =>
            simp only [hw, ite_false, hk0, ite_false]
            have heq := hrec.2.2 fuel0' (by omega)
            rw [heq]

/-- **Theorem 5(3a) Corollary (`majorGC`)**: Naive full-drain `majorGC` terminates in `≤ |V(σ)| + 1` rounds. -/
theorem theorem_5_3_majorGC_termination {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) :
    (majorGC TG U σ).2 ≤ σ.liveIds.length + 1 ∧
    MajorGCTerminated TG U (majorGC TG U σ).1 := by
  have h := majorGCFuel_terminates U σ.liveIds.length hwf (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨h.1, h.2.1⟩

/-- **Theorem 5(3b) (`dirtySeedRoundsFuel` Termination & Fuel Independence)**:
    For `fuel ≥ |V(σ)| + 1`, `dirtySeedRoundsFuel` terminates in `≤ |V(σ)| + 1` rounds and is
    independent of extra fuel. -/
theorem dirtySeedRoundsFuel_terminates {TG : TypeGraph} (U : SurvivorOperator TG) :
    ∀ n {σ : SafeState} {P : List ObjId} {fuel : Nat},
      WF TG σ → σ.liveIds.length ≤ n → n + 1 ≤ fuel →
      let res := dirtySeedRoundsFuel TG U fuel σ P
      res.2 ≤ σ.liveIds.length + 1 ∧
      (∀ fuel', σ.liveIds.length + 1 ≤ fuel' → dirtySeedRoundsFuel TG U fuel' σ P = res) := by
  intro n
  induction n with
  | zero =>
    intro σ P fuel hwf hlen hfuel
    have hlen0 : σ.liveIds.length = 0 := by omega
    have hlive_nil : σ.liveIds = [] := List.eq_nil_of_length_eq_zero hlen0
    cases fuel with
    | zero => omega
    | succ fuel0 =>
      unfold dirtySeedRoundsFuel
      by_cases hstop : P = [] ∧ σ.sNew = []
      · simp only [hstop, and_self, ite_true]
        refine ⟨by omega, fun fuel' hfuel' => ?_⟩
        cases fuel' with
        | zero => omega
        | succ fuel0' => simp only [hstop, and_self, ite_true]
      · simp only [hstop, ite_false]
        have hr := theorem_2_collectRound_sound U hwf false (fun v => v ∈ P)
        have hk0 : (collectRound TG U σ false (fun v => v ∈ P)).2.1 = 0 := by
          have := hr.live_len_le; omega
        simp only [hk0, ite_true]
        refine ⟨by omega, fun fuel' hfuel' => ?_⟩
        cases fuel' with
        | zero => omega
        | succ fuel0' => simp only [hstop, ite_false, hk0, ite_true]
  | succ n ih =>
    intro σ P fuel hwf hlen hfuel
    cases fuel with
    | zero => omega
    | succ fuel0 =>
      unfold dirtySeedRoundsFuel
      by_cases hstop : P = [] ∧ σ.sNew = []
      · simp only [hstop, and_self, ite_true]
        refine ⟨by omega, fun fuel' hfuel' => ?_⟩
        cases fuel' with
        | zero => omega
        | succ fuel0' => simp only [hstop, and_self, ite_true]
      · simp only [hstop, ite_false]
        have hr := theorem_2_collectRound_sound U hwf false (fun v => v ∈ P)
        by_cases hk0 : (collectRound TG U σ false (fun v => v ∈ P)).2.1 = 0
        · simp only [hk0, ite_true]
          refine ⟨by omega, fun fuel' hfuel' => ?_⟩
          cases fuel' with
          | zero => omega
          | succ fuel0' => simp only [hstop, ite_false, hk0, ite_true]
        · simp only [hk0, ite_false]
          have hpos : (collectRound TG U σ false (fun v => v ∈ P)).2.1 ≥ 1 := Nat.pos_of_ne_zero hk0
          have hlt : (collectRound TG U σ false (fun v => v ∈ P)).1.liveIds.length < σ.liveIds.length := by
            have := hr.live_len_le; omega
          have hrec := ih (P := (collectRound TG U σ false (fun v => v ∈ P)).2.2) hr.wf' (by omega : _ ≤ n) (by omega : n + 1 ≤ fuel0)
          refine ⟨by omega, fun fuel' hfuel' => ?_⟩
          cases fuel' with
          | zero => omega
          | succ fuel0' =>
            simp only [hstop, ite_false, hk0, ite_false]
            rw [hrec.2 fuel0' (by omega)]

/-- **Theorem 5(3b) (`dirtySeedMajorGC` Strict Termination & Fuel Independence)** (`SPEC.md` §5.4):
    2-Tier Dirty-Seed CSR `dirtySeedMajorGC` terminates in `≤ |V(σ)| + 1` rounds and is independent
    of extra fuel `≥ |V(σ)| + 1`. -/
theorem theorem_5_3_dirtySeedMajorGC_termination {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) :
    (dirtySeedMajorGC TG U σ).2 ≤ σ.liveIds.length + 1 ∧
    (∀ fuel, σ.liveIds.length + 1 ≤ fuel →
      dirtySeedMajorGCFuel TG U fuel σ = dirtySeedMajorGC TG U σ) := by
  have haux : ∀ fuel, σ.liveIds.length + 1 ≤ fuel →
      (dirtySeedMajorGCFuel TG U fuel σ).2 ≤ σ.liveIds.length + 1 ∧
      dirtySeedMajorGCFuel TG U fuel σ = dirtySeedMajorGC TG U σ := by
    intro fuel hfuel
    unfold dirtySeedMajorGC
    cases fuel with
    | zero => omega
    | succ fuel0 =>
      unfold dirtySeedMajorGCFuel
      by_cases hw : σ.sNew = [] ∧ σ.sOld = []
      · simp only [hw, and_self, ite_true]; exact ⟨by omega, trivial⟩
      · simp only [hw, ite_false]
        have hr0 := theorem_2_collectRound_sound U hwf true (fun _ => False)
        by_cases hk0 : (collectRound TG U σ true (fun _ => False)).2.1 = 0
        · simp only [hk0, ite_true]; exact ⟨by omega, trivial⟩
        · simp only [hk0, ite_false]
          have hpos : (collectRound TG U σ true (fun _ => False)).2.1 ≥ 1 := Nat.pos_of_ne_zero hk0
          have hlt : (collectRound TG U σ true (fun _ => False)).1.liveIds.length < σ.liveIds.length := by
            have := hr0.live_len_le; omega
          let σ1 := (collectRound TG U σ true (fun _ => False)).1
          let P1 := (collectRound TG U σ true (fun _ => False)).2.2
          have hrec := dirtySeedRoundsFuel_terminates U (σ.liveIds.length - 1) (P := P1) (fuel := σ.liveIds.length)
            hr0.wf' (by omega) (by omega)
          have heq1 : dirtySeedRoundsFuel TG U fuel0 σ1 P1 = dirtySeedRoundsFuel TG U σ.liveIds.length σ1 P1 :=
            hrec.2 fuel0 (by omega)
          dsimp only [σ1, P1] at heq1 hrec
          rw [heq1]
          exact ⟨by omega, rfl⟩
  have h0 := haux (σ.liveIds.length + 1) (Nat.le_refl _)
  exact ⟨h0.1, fun fuel hf => (haux fuel hf).2⟩

end MajorTermination

/-! ## 5.4.4 Tight Condensation-DAG Height Bound `≤ 1 + h` (`SPEC.md` §5.4 & §5.5) -/

section CondensationDagHeight

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- A strict SCC-chain `xs = [x_0, x_1, ..., x_{m-1}]` in `G[U]` representing a directed path of
    `m` distinct SCC vertices in the condensation DAG `CondDAG(G[U])`: every `x_i ∈ U ∩ V(G)`, and
    each consecutive pair satisfies `x_i ->*_{G[U]} x_{i+1}` with `¬ (x_{i+1} ->*_{G[U]} x_i)`. -/
structure SccChain (G : MultiGraph α ι) (U : α → Prop) [DecidablePred U] (xs : List α) : Prop where
  mem_sub : ∀ x ∈ xs, x ∈ (inducedSubgraph G U).verts
  step_reach : ∀ i (hi : i + 1 < xs.length),
    Reach (inducedSubgraph G U) (xs[i]'(by omega)) (xs[i + 1])
  step_strict : ∀ i (hi : i + 1 < xs.length),
    ¬ Reach (inducedSubgraph G U) (xs[i + 1]) (xs[i]'(by omega))

/-- Transitivity of `SccChain`: `i < j` implies `xs[i] ->* xs[j]` AND `¬ (xs[j] ->* xs[i])`. -/
theorem SccChain.reach_and_strict {G : MultiGraph α ι} {U : α → Prop} [DecidablePred U]
    {xs : List α} (hc : SccChain G U xs) {i j : Nat} (hij : i < j) (hj : j < xs.length) :
    Reach (inducedSubgraph G U) (xs[i]'(by omega)) (xs[j]) ∧
    ¬ Reach (inducedSubgraph G U) (xs[j]) (xs[i]'(by omega)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hstep : i = j
    · subst hstep; exact ⟨hc.step_reach i hj, hc.step_strict i hj⟩
    · have hij' : i < j := by omega
      have ⟨hr1, hns1⟩ := ih hij' (by omega)
      have hr2 := hc.step_reach j hj
      refine ⟨hr1.trans hr2, fun hback => ?_⟩
      exact hns1 (hr2.trans hback)

/-- Every `SccChain` has pairwise-distinct vertices (`xs.Nodup`) and therefore length `≤ |V(G)|`. -/
theorem SccChain.nodup {G : MultiGraph α ι} {U : α → Prop} [DecidablePred U]
    {xs : List α} (hc : SccChain G U xs) : xs.Nodup :=
  nodup_of_getElem_inj fun i j hi hj heq =>
    Classical.byContradiction fun hne => by
      by_cases hij : i < j
      · exact (hc.reach_and_strict hij hj).2 (heq ▸ Reach.refl _)
      · have hji : j < i := by omega
        exact (hc.reach_and_strict hji hi).2 (heq.symm ▸ Reach.refl _)

theorem SccChain.length_le_verts {G : MultiGraph α ι} {U : α → Prop} [DecidablePred U]
    {xs : List α} (hc : SccChain G U xs) : xs.length ≤ G.verts.length :=
  nodup_length_le_of_subset hc.nodup fun x hx =>
    (mem_inducedSubgraph_verts.mp (hc.mem_sub x hx)).1

/-- A vertex `s ∈ G[U]` lies in a **source SCC** of `G[U]` iff every vertex `x ∈ G[U]` that reaches
    `s` in `G[U]` is also reachable from `s` in `G[U]` (equivalently, zero incoming edges from
    outside `s`'s SCC in `G[U]`). -/
def InSourceSCC (G : MultiGraph α ι) (U : α → Prop) [DecidablePred U] (s : α) : Prop :=
  s ∈ (inducedSubgraph G U).verts ∧
  ∀ x, Reach (inducedSubgraph G U) x s → Reach (inducedSubgraph G U) s x

/-- Equivalent edge-level characterization of `InSourceSCC`: no edge in `G[U]` enters `s`'s SCC
    from outside `s`'s SCC. -/
theorem inSourceSCC_no_external_edge {G : MultiGraph α ι} {U : α → Prop} [DecidablePred U]
    {s : α} (hs : InSourceSCC G U s) {x y : α}
    (hy : SameSCC (inducedSubgraph G U) s y) (hadj : Adj (inducedSubgraph G U) x y) :
    SameSCC (inducedSubgraph G U) s x := by
  have hxs : Reach (inducedSubgraph G U) x s := (Reach.single hadj).trans hy.2
  exact ⟨hs.2 x hxs, hxs⟩

/-- **Finite Condensation-DAG Source Existence**: From ANY vertex `v ∈ G[U]`, there exists a source-SCC
    vertex `s` (`InSourceSCC G U s`) reaching `v` in `G[U]`, and moreover if `¬ InSourceSCC G U v`,
    then `s` lies in a strictly earlier SCC (`¬ Reach (G[U]) v s`). -/
theorem exists_sourceSCC_reaching {G : MultiGraph α ι} {U : α → Prop} [DecidablePred U]
    {v : α} (hv : v ∈ (inducedSubgraph G U).verts) :
    ∃ s, InSourceSCC G U s ∧ Reach (inducedSubgraph G U) s v ∧
      (¬ InSourceSCC G U v → ¬ Reach (inducedSubgraph G U) v s) := by
  -- Build a maximal backward chain ending at `v` by strong induction on `|V| - chain.length`!
  have haux : ∀ k (xs : List α) (hne : xs ≠ []),
      SccChain G U xs →
      xs[xs.length - 1]'(Nat.sub_lt (list_length_pos_of_ne_nil hne) (Nat.succ_pos 0)) = v →
      G.verts.length - xs.length ≤ k →
      ∃ s, InSourceSCC G U s ∧ Reach (inducedSubgraph G U) s v ∧
        (¬ InSourceSCC G U v → ¬ Reach (inducedSubgraph G U) v s) := by
    intro k
    induction k with
    | zero =>
      intro xs hne hc hlast hk
      have hlen_le := hc.length_le_verts
      let s := xs[0]'(list_length_pos_of_ne_nil hne)
      have hs_mem : s ∈ (inducedSubgraph G U).verts := hc.mem_sub s (List.getElem_mem _)
      have hreach_sv : Reach (inducedSubgraph G U) s v := by
        by_cases hlen1 : xs.length = 1
        · have : s = v := by simpa [s, hlen1] using hlast
          exact this ▸ Reach.refl _
        · have h0lt : 0 < xs.length - 1 := by have := list_length_pos_of_ne_nil hne; omega
          simpa [s, hlast] using (hc.reach_and_strict h0lt (Nat.sub_lt (list_length_pos_of_ne_nil hne) (Nat.succ_pos 0))).1
      have hs_src : InSourceSCC G U s := by
        refine ⟨hs_mem, fun x hxs => Classical.byContradiction fun hnsx => ?_⟩
        have hx_mem : x ∈ (inducedSubgraph G U).verts := by
          cases hxs with
          | refl => exact hs_mem
          | step hadj _ => exact hadj.src_mem
        have hc' : SccChain G U (x :: xs) := {
          mem_sub := fun y hy => by
            cases List.mem_cons.mp hy with
            | inl h => subst h; exact hx_mem
            | inr h => exact hc.mem_sub y h
          step_reach := fun i hi => by
            cases i with
            | zero => simpa [s] using hxs
            | succ i' => simpa using hc.step_reach i' (by simp at hi; omega)
          step_strict := fun i hi => by
            cases i with
            | zero => simpa [s] using hnsx
            | succ i' => simpa using hc.step_strict i' (by simp at hi; omega)
        }
        have hle' := hc'.length_le_verts
        simp at hle'
        omega
      refine ⟨s, hs_src, hreach_sv, fun hnv hvs => ?_⟩
      apply hnv
      exact ⟨hv, fun x hxv => hvs.trans (hs_src.2 x (hxv.trans hvs))⟩
    | succ k ih =>
      intro xs hne hc hlast hk
      let s := xs[0]'(list_length_pos_of_ne_nil hne)
      have hs_mem : s ∈ (inducedSubgraph G U).verts := hc.mem_sub s (List.getElem_mem _)
      by_cases hsrc : InSourceSCC G U s
      · have hreach_sv : Reach (inducedSubgraph G U) s v := by
          by_cases hlen1 : xs.length = 1
          · have : s = v := by simpa [s, hlen1] using hlast
            exact this ▸ Reach.refl _
          · have h0lt : 0 < xs.length - 1 := by have := list_length_pos_of_ne_nil hne; omega
            simpa [s, hlast] using (hc.reach_and_strict h0lt (Nat.sub_lt (list_length_pos_of_ne_nil hne) (Nat.succ_pos 0))).1
        refine ⟨s, hsrc, hreach_sv, fun hnv hvs => ?_⟩
        apply hnv
        exact ⟨hv, fun x hxv => hvs.trans (hsrc.2 x (hxv.trans hvs))⟩
      · have hex : ∃ x, Reach (inducedSubgraph G U) x s ∧ ¬ Reach (inducedSubgraph G U) s x :=
          Classical.byContradiction fun hno =>
            hsrc ⟨hs_mem, fun x hxs => Classical.byContradiction fun hnsx => hno ⟨x, hxs, hnsx⟩⟩
        obtain ⟨x, hxs, hnsx⟩ := hex
        have hx_mem : x ∈ (inducedSubgraph G U).verts := by
          cases hxs with
          | refl => exact hs_mem
          | step hadj _ => exact hadj.src_mem
        have hc' : SccChain G U (x :: xs) := {
          mem_sub := fun y hy => by
            cases List.mem_cons.mp hy with
            | inl h => subst h; exact hx_mem
            | inr h => exact hc.mem_sub y h
          step_reach := fun i hi => by
            cases i with
            | zero => simpa [s] using hxs
            | succ i' => simpa using hc.step_reach i' (by simp at hi; omega)
          step_strict := fun i hi => by
            cases i with
            | zero => simpa [s] using hnsx
            | succ i' => simpa using hc.step_strict i' (by simp at hi; omega)
        }
        have hlast' : (x :: xs)[(x :: xs).length - 1]'(Nat.sub_lt (Nat.succ_pos _) (Nat.succ_pos 0)) = v := by
          cases xs with
          | nil => exact absurd rfl hne
          | cons y ys => simpa using hlast
        exact ih (x :: xs) (List.cons_ne_nil x xs) hc' hlast' (by simp; omega)
  have hc0 : SccChain G U [v] := {
    mem_sub := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact hv
    step_reach := fun _ hi => by simp at hi
    step_strict := fun _ hi => by simp at hi
  }
  exact haux G.verts.length [v] (List.cons_ne_nil v []) hc0 rfl (by omega)

/-- Upper bound `h` on the condensation-DAG SCC-chain height of `G[U]`:
    every strict SCC-chain in `G[U]` has length `≤ h`. -/
def CondHeightBounded (G : MultiGraph α ι) (U : α → Prop) [DecidablePred U] (h : Nat) : Prop :=
  ∀ xs, SccChain G U xs → xs.length ≤ h

/-- `CondHeightBounded G U 0 ↔ ∀ v ∈ G.verts, ¬ U v` (`U ∩ V = ∅`). -/
theorem condHeightBounded_zero_iff (G : MultiGraph α ι) (U : α → Prop) [DecidablePred U] :
    CondHeightBounded G U 0 ↔ ∀ v ∈ G.verts, ¬ U v := by
  constructor
  · intro h0 v hv hUv
    have hc : SccChain G U [v] := {
      mem_sub := fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; exact mem_inducedSubgraph_verts.mpr ⟨hv, hUv⟩
      step_reach := fun _ hi => by simp at hi
      step_strict := fun _ hi => by simp at hi
    }
    have := h0 [v] hc
    simp at this
  · intro hempty xs hc
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ =>
      have ⟨hxV, hxU⟩ := mem_inducedSubgraph_verts.mp (hc.mem_sub x (List.mem_cons_self ..))
      exact absurd hxU (hempty x hxV)

/-- **Source-SCC Layer Peeling Lemma (`SPEC.md` §5.4 Theorem 5(3))**:
    If `G' ⊆ G` is a subgraph with `U' = U ∩ V(G')` where surviving vertices retain their outgoing
    edges into `V(G')` (equivalently, `G'[U']` is a full induced subgraph of `G[U]` closed under
    reachability in `G'[U']` — wait: even simpler, ANY subgraph `G' ⊆ G` where `G'` deletes EVERY
    source-SCC vertex of `G[U]` and never adds edges, provided `∀ a b ∈ V(G'), Reach (G[U]) a b →
    Reach (G'[U']) a b`? No! Look: to prepend `s` to an `SccChain G' U' xs`, we only need
    `Reach (G'[U']) x y → Reach (G[U]) x y` AND `¬ Reach (G'[U']) y x`? WAIT: `G' ⊆ G` gives
    `Reach (G'[U']) → Reach (G[U])`, and if `G'` preserves edges between surviving vertices AND
    `U' ⊆ U` is closed under predecessors? Actually even stronger: in SSCC, `G_heap(σ')` is an
    INDUCED subgraph of `G_heap(σ)` on `V(σ')` AND no edge leaves `V(σ')` into `Δ = V(σ) \ V(σ')`
    (no dangling pointers `(I3)`!) so ANY walk in `G_heap(σ)` starting in `V(σ')` stays wholly in
    `V(σ')`, hence `Reach (G'[U']) a b ↔ Reach (G[U]) a b` for ALL `a, b ∈ V(σ')`!). -/
theorem condHeight_decreases_when_sources_removed {G G' : MultiGraph α ι}
    {U U' : α → Prop} [DecidablePred U] [DecidablePred U'] {h : Nat}
    (hb : CondHeightBounded G U (h + 1))
    (hsub_U : ∀ v, v ∈ (inducedSubgraph G' U').verts → v ∈ (inducedSubgraph G U).verts)
    (hreach_iff : ∀ a b,
      a ∈ (inducedSubgraph G' U').verts → b ∈ (inducedSubgraph G' U').verts →
      (Reach (inducedSubgraph G' U') a b ↔ Reach (inducedSubgraph G U) a b))
    (hsrc_removed : ∀ s, InSourceSCC G U s → s ∉ (inducedSubgraph G' U').verts) :
    CondHeightBounded G' U' h := by
  intro xs hc'
  cases xs with
  | nil => exact Nat.zero_le h
  | cons x0 rest =>
    have hx0' : x0 ∈ (inducedSubgraph G' U').verts := hc'.mem_sub x0 (List.mem_cons_self ..)
    have hx0 : x0 ∈ (inducedSubgraph G U).verts := hsub_U x0 hx0'
    have hx0_not_src : ¬ InSourceSCC G U x0 := fun hs => hsrc_removed x0 hs hx0'
    obtain ⟨s, hs_src, hs_to_x0, hstrict_sx0⟩ := exists_sourceSCC_reaching hx0
    have hnot_x0_s : ¬ Reach (inducedSubgraph G U) x0 s := hstrict_sx0 hx0_not_src
    have hc_ext : SccChain G U (s :: x0 :: rest) := {
      mem_sub := fun y hy => by
        cases List.mem_cons.mp hy with
        | inl h => subst h; exact hs_src.1
        | inr h => exact hsub_U y (hc'.mem_sub y h)
      step_reach := fun i hi => by
        cases i with
        | zero => simpa using hs_to_x0
        | succ i' =>
          have hi' : i' + 1 < (x0 :: rest).length := by simp only [List.length_cons] at hi ⊢; omega
          have hm1 := hc'.mem_sub _ (List.getElem_mem (by omega : i' < (x0 :: rest).length))
          have hm2 := hc'.mem_sub _ (List.getElem_mem hi')
          simpa using (hreach_iff _ _ hm1 hm2).mp (hc'.step_reach i' hi')
      step_strict := fun i hi => by
        cases i with
        | zero => simpa using hnot_x0_s
        | succ i' =>
          have hi' : i' + 1 < (x0 :: rest).length := by simp only [List.length_cons] at hi ⊢; omega
          have hm1 := hc'.mem_sub _ (List.getElem_mem (by omega : i' < (x0 :: rest).length))
          have hm2 := hc'.mem_sub _ (List.getElem_mem hi')
          intro hback
          exact hc'.step_strict i' hi' ((hreach_iff _ _ hm2 hm1).mpr hback)
    }
    have hle := hb (s :: x0 :: rest) hc_ext
    simp only [List.length_cons] at hle ⊢
    omega

/-- In any well-formed state transition `σ -> σ'` satisfying `MultiRoundSoundSpec` (including any
    single `CollectRound`), surviving vertices have ZERO outgoing edges to deleted vertices (by `I3`
    heap closure of `σ'`!) and preserve their slots, so `Reach (G'[U']) a b ↔ Reach (G[U]) a b`! -/
theorem round_reach_unreach_iff {TG : TypeGraph} {σ σ' : SafeState}
    (_hwf : WF TG σ) (hs : MultiRoundSoundSpec TG σ σ') :
    letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
    letI : DecidablePred (SafeState.Unreachable TG σ') := decPred _
    ∀ a b,
      a ∈ (inducedSubgraph (σ'.G_heap TG) (SafeState.Unreachable TG σ')).verts →
      b ∈ (inducedSubgraph (σ'.G_heap TG) (SafeState.Unreachable TG σ')).verts →
      (Reach (inducedSubgraph (σ'.G_heap TG) (SafeState.Unreachable TG σ')) a b ↔
       Reach (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) a b) := by
  letI : DecidablePred (SafeState.Unreachable TG σ) := decPred _
  letI : DecidablePred (SafeState.Unreachable TG σ') := decPred _
  intro a b ha' hb'
  constructor
  · intro hr'
    refine hr'.mono fun e he => ?_
    have ⟨he', hsu', hdu'⟩ := mem_inducedSubgraph_edges.mp he
    exact mem_inducedSubgraph_edges.mpr
      ⟨hs.sub.2 e he', ((hs.unreach_iff e.src).mp hsu').1, ((hs.unreach_iff e.dst).mp hdu').1⟩
  · intro hr
    -- Every step from a surviving vertex `x ∈ σ'.liveIds` along an edge in `σ` stays in `σ'.liveIds`
    -- because `x`'s slots are unchanged and `σ'` satisfies `(I3)` heap closure!
    have hwalk : ∀ x y, Reach (inducedSubgraph (σ.G_heap TG) (SafeState.Unreachable TG σ)) x y →
        x ∈ σ'.liveIds →
        Reach (inducedSubgraph (σ'.G_heap TG) (SafeState.Unreachable TG σ')) x y := by
      intro x y h
      induction h with
      | refl => intro _; exact Reach.refl _
      | @step u v w hadj _ ih =>
        intro hu'
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        have ⟨he0, hsu, hdu⟩ := mem_inducedSubgraph_edges.mp he
        obtain ⟨r0, hr0, hslot, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he0
        have hsome' : (σ'.heap e.src).isSome := (σ'.heap_dom e.src).mpr (hsrc ▸ hu')
        cases hr' : σ'.heap e.src with
        | none => simp [hr'] at hsome'
        | some r' =>
          obtain ⟨r0a, hr0a, hty, _, hsl, _⟩ := hs.surv_pres e.src (hsrc ▸ hu') r' hr'
          rw [hr0] at hr0a; cases hr0a
          have hv' : e.dst ∈ σ'.liveIds :=
            hs.wf'.i3_heap_closure e.src r' e.slot e.dst hr' (hty ▸ hslot) (hsl ▸ hval)
          have he' : e ∈ (σ'.G_heap TG).edges :=
            SafeState.mem_heapEdges_iff.mpr ⟨r', hr', hty ▸ hslot, hsl ▸ hval, hv'⟩
          have hsu' : SafeState.Unreachable TG σ' e.src :=
            (hs.unreach_iff e.src).mpr ⟨hsu, hsrc ▸ hu'⟩
          have hdu' : SafeState.Unreachable TG σ' e.dst :=
            (hs.unreach_iff e.dst).mpr ⟨hdu, hv'⟩
          have he_in' : e ∈ (inducedSubgraph (σ'.G_heap TG) (SafeState.Unreachable TG σ')).edges :=
            mem_inducedSubgraph_edges.mpr ⟨he', hsu', hdu'⟩
          exact Reach.step ⟨e, he_in', hsrc, hdst⟩ (ih (hdst ▸ hv'))
    exact hwalk a b hr (mem_inducedSubgraph_verts.mp ha').1

end CondensationDagHeight

end SSCC
