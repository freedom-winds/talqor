import SSCC.CoreIR
import SSCC.VerifierSoundness

/-!
# SSCC.ProductionReplay — Production `LowVerifier` -> `CoreIR` Replay Artifact

Generated automatically by `talqor::mir::lean_export::export_production_coreir_lean`.
- Selected production function: `build_tree`
- Barrier-elided witness site: `b2:i17` (`UniqueOwnedDisjoint(non_alias=ReceiverFreshAfterValue)`)
- Kernel-verified using standard Lean 4 core logic (zero proof holes or extra assumptions).
-/

namespace SSCC.ProductionReplay

open SSCC
open SSCC.CoreIR

section ProductionReplayProofs

/-- Closed-world vertices (1..=2; 0 is synthetic primitive leaf). -/
-- TypeId 1 = `TreeNode` (sccId = 1, isLeaf = false, slots = 2)
-- TypeId 2 = `vTop` (universal vertex, sccId = 0)

def replayVTop : TypeId := 2
def replayMaxSubDepth : Nat := 3

def replayGraph : MultiGraph TypeId Unit where
  verts := [1, 2]
  edges := [⟨1, (), 1⟩, ⟨2, (), 1⟩, ⟨2, (), 2⟩]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

private def replayDistTable : List (List (Option Nat)) := [
  [],
  [none, some 0, none],
  [none, some 1, some 0]
]

private def replayDist (u v : TypeId) : Option Nat :=
  match replayDistTable[u]? with
  | some row => (row[v]?).getD none
  | none => none

private theorem replayDist_spec :
    replayGraph.verts.all (fun u =>
      replayGraph.verts.all (fun v =>
        match replayDist u v with
        | none => true
        | some 0 => u == v
        | some (d + 1) =>
          replayGraph.edges.any (fun e => e.src == u && replayDist e.dst v == some d))) = true := by
  decide

private theorem replayDist_sound :
    ∀ d u v, u ∈ replayGraph.verts → v ∈ replayGraph.verts →
      replayDist u v = some d → Reach replayGraph u v
  | 0, u, v, hu, hv, hd => by
    have hsp := List.all_eq_true.mp (List.all_eq_true.mp replayDist_spec u hu) v hv
    rw [hd] at hsp
    have heq : u = v := beq_iff_eq.mp hsp
    subst heq
    exact Reach.refl u
  | d + 1, u, v, hu, hv, hd => by
    have hsp := List.all_eq_true.mp (List.all_eq_true.mp replayDist_spec u hu) v hv
    rw [hd] at hsp
    obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp hsp
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact Reach.step ⟨e, he, hcond.1, rfl⟩
      (replayDist_sound d e.dst v (replayGraph.edges_valid e he).2 hv hcond.2)

private theorem replayReach_refl_bool :
    replayGraph.verts.all (fun u => (replayDist u u).isSome) = true := by
  decide

private theorem replayReach_edge_closed_bool :
    replayGraph.edges.all (fun e =>
      replayGraph.verts.all (fun w =>
        !(replayDist e.dst w).isSome || (replayDist e.src w).isSome)) = true := by
  decide

private theorem reach_implies_isSome {u v : TypeId} (hv : v ∈ replayGraph.verts)
    (hr : Reach replayGraph u v) : (replayDist u v).isSome = true := by
  induction hr with
  | refl a => exact List.all_eq_true.mp replayReach_refl_bool a hv
  | step hadj _ ih =>
    have hsub := ih hv
    obtain ⟨e, he, hsrc, hdst⟩ := hadj
    subst hsrc; subst hdst
    have hc := List.all_eq_true.mp (List.all_eq_true.mp replayReach_edge_closed_bool e he) _ hv
    simp only [hsub, Bool.not_true, Bool.false_or] at hc
    exact hc

private theorem replayReach_iff {u v : TypeId}
    (hu : u ∈ replayGraph.verts) (hv : v ∈ replayGraph.verts) :
    Reach replayGraph u v ↔ (replayDist u v).isSome = true := by
  constructor
  · exact reach_implies_isSome hv
  · intro hs
    cases hd : replayDist u v with
    | none => rw [hd] at hs; cases hs
    | some d => exact replayDist_sound d u v hu hv hd

private theorem replayCyclic_iff {u : TypeId} (hu : u ∈ replayGraph.verts) :
    Cyclic replayGraph u ↔
      replayGraph.edges.any (fun e => e.src == u && (replayDist e.dst u).isSome) = true := by
  constructor
  · intro hcyc
    cases hcyc with
    | single hadj =>
      obtain ⟨e, he, hs, hd⟩ := hadj
      rw [List.any_eq_true]
      refine ⟨e, he, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hs, hd ▸ List.all_eq_true.mp replayReach_refl_bool u hu⟩
    | step hadj hr =>
      obtain ⟨e, he, hs, hd⟩ := hadj
      rw [List.any_eq_true]
      refine ⟨e, he, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hs, hd ▸ reach_implies_isSome hu hr.toReach⟩
  · intro hany
    obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hdst_mem := (replayGraph.edges_valid e he).2
    cases hdist : replayDist e.dst u with
    | none => rw [hdist] at hcond; cases hcond.2
    | some d =>
      exact ReachPlus.of_adj_reach ⟨e, he, hcond.1, rfl⟩
        (replayDist_sound d e.dst u hdst_mem hu hdist)

private def replayIsLeafList : List TypeId := [0]
private def replayIsLeaf (t : TypeId) : Bool := replayIsLeafList.contains t

private def replaySlotTyTable : List (List (Option StaticTy)) := [
  [],
  [some (.nominal 1), some (.nominal 1)],
  []
]
private def replaySlotCount (t : TypeId) : Nat :=
  match replaySlotTyTable[t]? with
  | some row => row.length
  | none => 0

private def replaySlotTy (t : TypeId) (s : SlotId) : Option StaticTy :=
  match replaySlotTyTable[t]? with
  | some row => (row[s]?).getD none
  | none => none

private def replaySuperTable : List (TypeId × TypeId) := []

private def replaySuper (t : TypeId) : Option TypeId :=
  (replaySuperTable.find? (fun p => p.1 == t)).map Prod.snd

private def replaySccId (v : TypeId) : SccId :=
  if v == 0 || v == 2 then 0
  else if v == 1 then 1
  else 0

private def replayIsCyclicScc (id : SccId) : Bool :=
  [0, 1].contains id

private def replayAlpha (t : TypeId) : TypeId :=
  if t == 0 then replayVTop
  else if t ≤ replayVTop then t
  else replayVTop

private theorem replay_universal_fanout_bool :
    replayGraph.verts.all (fun u =>
      replayGraph.edges.any (fun e => e.src == replayVTop && e.dst == u)) = true := by
  decide

private theorem replay_scc_iff_bool :
    replayGraph.verts.all (fun u =>
      replayGraph.verts.all (fun v =>
        (replaySccId u == replaySccId v) ==
          ((replayDist u v).isSome && (replayDist v u).isSome))) = true := by
  decide

private theorem replay_cyclic_iff_bool :
    replayGraph.verts.all (fun u =>
      replayIsCyclicScc (replaySccId u) ==
        replayGraph.edges.any (fun e => e.src == u && (replayDist e.dst u).isSome)) = true := by
  decide

private theorem replay_leaf_no_cyclic_bool :
    replayGraph.verts.all (fun t =>
      !replayIsLeaf t ||
      replayGraph.verts.all (fun w =>
        !(replayDist t w).isSome ||
        !replayGraph.edges.any (fun e => e.src == w && (replayDist e.dst w).isSome))) = true := by
  decide

private theorem replay_leaf_closed_bool :
    replayGraph.verts.all (fun t1 =>
      !replayIsLeaf t1 ||
      replayGraph.verts.all (fun t2 =>
        !(replayDist t1 t2).isSome || replayIsLeaf t2)) = true := by
  decide

private theorem replay_super_table_valid_bool :
    replaySuperTable.all (fun p =>
      p.1 != 0 && p.2 != 0 &&
      p.1 < replayVTop && p.2 < replayVTop &&
      replayGraph.edges.any (fun e => e.src == p.2 && e.dst == p.1)) = true := by
  decide

private theorem replaySuper_lt_bounds {sub base : TypeId} (h : replaySuper sub = some base) :
    sub ≠ 0 ∧ base ≠ 0 ∧ sub < replayVTop ∧ base < replayVTop ∧
    Adj replayGraph base sub := by
  unfold replaySuper at h
  cases hfind : replaySuperTable.find? (fun p => p.1 == sub) with
  | none => rw [hfind] at h; cases h
  | some p =>
    rw [hfind] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hmem : p ∈ replaySuperTable := List.mem_of_find?_eq_some hfind
    have hp1_b : (p.1 == sub) = true := List.find?_some (p := fun (q : TypeId × TypeId) => q.1 == sub) hfind
    have hp1 : p.1 = sub := beq_iff_eq.mp hp1_b
    have hb := List.all_eq_true.mp replay_super_table_valid_bool p hmem
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hb
    obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp hb.2
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rw [hp1, h] at hb
    rw [hp1, h] at hcond
    exact ⟨hb.1.1.1.1, hb.1.1.1.2, hb.1.1.2, hb.1.2, ⟨e, he, hcond.1, hcond.2⟩⟩

private theorem replayAlpha_of_pos_le {t : TypeId} (h0 : t ≠ 0) (hle : t ≤ replayVTop) :
    replayAlpha t = t := by
  unfold replayAlpha
  have hf : (t == 0) = false := beq_eq_false_iff_ne.mpr h0
  simp [hf, hle]

private theorem replay_verts_bounds_bool :
    replayGraph.verts.all (fun x => decide (1 ≤ x) && decide (x ≤ replayVTop)) = true := by
  decide

private theorem replay_range_in_verts_bool :
    (List.range (replayVTop + 1)).all (fun x =>
      !(decide (1 ≤ x) && decide (x ≤ replayVTop)) || replayGraph.verts.contains x) = true := by
  decide

private theorem mem_verts_iff_range {t : TypeId} :
    t ∈ replayGraph.verts ↔ 1 ≤ t ∧ t ≤ replayVTop := by
  constructor
  · intro ht
    have h := List.all_eq_true.mp replay_verts_bounds_bool t ht
    simpa [Bool.and_eq_true, decide_eq_true_eq] using h
  · intro ⟨h1, h2⟩
    have h := List.all_eq_true.mp replay_range_in_verts_bool t (List.mem_range.mpr (Nat.lt_succ_of_le h2))
    simp only [decide_eq_true_eq.mpr h1, decide_eq_true_eq.mpr h2, Bool.and_self, Bool.not_true, Bool.false_or] at h
    exact list_contains_iff_mem.mp h

private theorem replay_isLeaf_verts_bool :
    replayIsLeafList.all (fun x => x == 0 || replayGraph.verts.contains x) = true := by
  decide

private theorem replayIsLeaf_mem_verts {t : TypeId} (hl : replayIsLeaf t = true) (hnp : t ≠ 0) :
    t ∈ replayGraph.verts := by
  unfold replayIsLeaf at hl
  have hmem : t ∈ replayIsLeafList := list_contains_iff_mem.mp hl
  have h := List.all_eq_true.mp replay_isLeaf_verts_bool t hmem
  have hne : (t == 0) = false := beq_eq_false_iff_ne.mpr hnp
  rw [hne, Bool.false_or] at h
  exact list_contains_iff_mem.mp h

def replayTG : TypeGraph where
  graph := replayGraph
  vTop := replayVTop
  vTop_mem := by decide
  universal_fanout := by
    intro u hu
    have h := List.all_eq_true.mp replay_universal_fanout_bool u hu
    obtain ⟨e, he, hc⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨e, he, hc.1, hc.2⟩
  isPrimLeaf := fun t => t == 0
  primDepth := fun _ => 0
  isLeaf := replayIsLeaf
  strongSlots := fun t => List.range (replaySlotCount t)
  strongSlots_nodup := fun _ => List.nodup_range
  prim_zero_no_slots := fun t hprim _ => by
    have h0 : t = 0 := beq_iff_eq.mp hprim
    subst h0; decide
  alpha := replayAlpha
  alpha_mem := fun t hnp => by
    have h0 : t ≠ 0 := by simpa using hnp
    by_cases hle : t ≤ replayVTop
    · rw [replayAlpha_of_pos_le h0 hle]
      exact mem_verts_iff_range.mpr ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0), hle⟩
    · unfold replayAlpha
      have hf : (t == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [hf, Bool.false_eq_true, ite_false, hle]
      decide
  alpha_vTop := by decide
  superClass := replaySuper
  superClass_non_prim := fun sub base h => by
    have hb := replaySuper_lt_bounds h
    simp [hb.1, hb.2.1]
  subtype_edge := fun sub base h => by
    have hb := replaySuper_lt_bounds h
    rw [replayAlpha_of_pos_le hb.2.1 (Nat.le_of_lt hb.2.2.2.1),
        replayAlpha_of_pos_le hb.1 (Nat.le_of_lt hb.2.2.1)]
    exact hb.2.2.2.2
  sccId := replaySccId
  isCyclicScc := replayIsCyclicScc
  scc_universal := by decide
  isCyclic_universal := by decide
  scc_spec := by
    intro u hu v hv
    simp only [SameSCC, replayReach_iff hu hv, replayReach_iff hv hu]
    have h := List.all_eq_true.mp (List.all_eq_true.mp replay_scc_iff_bool u hu) v hv
    have heq := beq_iff_eq.mp h
    rw [show (replaySccId u = replaySccId v) ↔ ((replaySccId u == replaySccId v) = true) from beq_iff_eq.symm]
    rw [heq, Bool.and_eq_true]
  isCyclic_spec := by
    intro u hu
    rw [replayCyclic_iff hu]
    have h := List.all_eq_true.mp replay_cyclic_iff_bool u hu
    rw [beq_iff_eq.mp h]
  prim_implies_leaf := fun t hp => by
    have h0 : t = 0 := beq_iff_eq.mp hp
    subst h0; decide
  leaf_no_cyclic_reach := fun t hl hnp w hr hcyc => by
    have ht0 : t ≠ 0 := by simpa using hnp
    have ht_mem := replayIsLeaf_mem_verts hl ht0
    have hbound : replayAlpha t = t := by
      have hm := mem_verts_iff_range.mp ht_mem
      exact replayAlpha_of_pos_le ht0 hm.2
    rw [hbound] at hr
    have hw_mem : w ∈ replayGraph.verts := hcyc.src_mem
    have hdist := reach_implies_isSome hw_mem hr
    have hcb := (replayCyclic_iff hw_mem).mp hcyc
    have hrow := List.all_eq_true.mp replay_leaf_no_cyclic_bool t ht_mem
    simp only [hl, Bool.not_true, Bool.false_or] at hrow
    have hwchk := List.all_eq_true.mp hrow w hw_mem
    simp only [hdist, hcb, Bool.not_true, Bool.false_or] at hwchk
    cases hwchk
  leaf_reach_closed := fun t1 t2 hl1 hnp1 hnp2 hr => by
    have h10 : t1 ≠ 0 := by simpa using hnp1
    have h20 : t2 ≠ 0 := by simpa using hnp2
    have h1_mem := replayIsLeaf_mem_verts hl1 h10
    rw [replayAlpha_of_pos_le h10 (mem_verts_iff_range.mp h1_mem).2] at hr
    by_cases h2le : t2 ≤ replayVTop
    · rw [replayAlpha_of_pos_le h20 h2le] at hr
      have h2_mem := mem_verts_iff_range.mpr ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero h20), h2le⟩
      have hdist := reach_implies_isSome h2_mem hr
      have hrow := List.all_eq_true.mp replay_leaf_closed_bool t1 h1_mem
      simp only [hl1, Bool.not_true, Bool.false_or] at hrow
      have hres := List.all_eq_true.mp hrow t2 h2_mem
      simp only [hdist, Bool.not_true, Bool.false_or] at hres
      exact hres
    · have ha2 : replayAlpha t2 = replayVTop := by
        unfold replayAlpha
        have hf : (t2 == 0) = false := beq_eq_false_iff_ne.mpr h20
        simp [hf, h2le]
      rw [ha2] at hr
      have hvt_mem : replayVTop ∈ replayGraph.verts := by decide
      have hdist := reach_implies_isSome hvt_mem hr
      have hrow := List.all_eq_true.mp replay_leaf_no_cyclic_bool t1 h1_mem
      simp only [hl1, Bool.not_true, Bool.false_or] at hrow
      have hres := List.all_eq_true.mp hrow replayVTop hvt_mem
      have hvt_cyc : replayGraph.edges.any (fun e => e.src == replayVTop && (replayDist e.dst replayVTop).isSome) = true := by decide
      simp only [hdist, hvt_cyc, Bool.not_true, Bool.false_or] at hres
      cases hres

def replayAllNominalTypes : List TypeId := [0, 1]

private theorem replay_slotTy_all_some_bool :
    replaySlotTyTable.all (fun row => row.all Option.isSome) = true := by
  decide

private theorem replay_slotTy_dom_iff (t : TypeId) (s : SlotId) :
    (replaySlotTy t s).isSome = true ↔ s ∈ List.range (replaySlotCount t) := by
  unfold replaySlotTy replaySlotCount
  cases hrow : replaySlotTyTable[t]? with
  | none => simp
  | some row =>
    simp only [List.mem_range]
    have hmem : row ∈ replaySlotTyTable := List.mem_of_getElem? hrow
    have hall := List.all_eq_true.mp replay_slotTy_all_some_bool row hmem
    by_cases hs : s < row.length
    · have hget := List.getElem_mem hs
      have hsome := List.all_eq_true.mp hall row[s] hget
      simp [hs, hsome]
    · simp [hs]

private theorem replay_isSubtype_step_bool :
    replayAllNominalTypes.all (fun s =>
      replayAllNominalTypes.all (fun m =>
        replayAllNominalTypes.all (fun b =>
          !(replaySuper s == some m) ||
          !isSubtypeBool replayTG replayMaxSubDepth m b ||
          isSubtypeBool replayTG replayMaxSubDepth s b))) = true := by
  decide

private theorem replay_range_mem_allNom_bool :
    (List.range replayVTop).all (fun x => replayAllNominalTypes.contains x) = true := by
  decide

private theorem replay_allNom_lt_bool :
    replayAllNominalTypes.all (fun x => decide (x < replayVTop)) = true := by
  decide

private theorem replay_slotTyTable_len :
    replaySlotTyTable.length = replayVTop + 1 := by
  decide

private theorem replay_slot_nominal_lt_bool :
    replayAllNominalTypes.all (fun t =>
      (List.range (replaySlotCount t)).all (fun s =>
        match replaySlotTy t s with
        | some (.nominal x) => decide (x < replayVTop)
        | _ => true)) = true := by
  decide

private theorem replay_super_mem_allNom {sub base : TypeId} (h : replaySuper sub = some base) :
    sub ∈ replayAllNominalTypes ∧ base ∈ replayAllNominalTypes := by
  have hb := replaySuper_lt_bounds h
  have h1 := List.all_eq_true.mp replay_range_mem_allNom_bool sub (List.mem_range.mpr hb.2.2.1)
  have h2 := List.all_eq_true.mp replay_range_mem_allNom_bool base (List.mem_range.mpr hb.2.2.2.1)
  exact ⟨list_contains_iff_mem.mp h1, list_contains_iff_mem.mp h2⟩

private theorem replay_isSubtype_mem {sub base : TypeId} (h : replayTG.IsSubtype sub base) :
    base ∈ replayAllNominalTypes → sub ∈ replayAllNominalTypes := by
  induction h with
  | refl _ => exact id
  | step hsup _ _ =>
    intro _
    exact (replay_super_mem_allNom (show replaySuper _ = some _ from hsup)).1

private theorem replay_isSubtype_target_mem {x y : TypeId}
    (hx : x ∈ replayAllNominalTypes) (h : replayTG.IsSubtype x y) :
    y ∈ replayAllNominalTypes := by
  induction h with
  | refl _ => exact hx
  | @step s m _ hsup _ ih =>
    have hsup' : replaySuper s = some m := hsup
    exact ih (replay_super_mem_allNom hsup').2

private theorem replay_isSubtype_zero_eq {x y : TypeId}
    (h : replayTG.IsSubtype x y) : y = 0 → x = 0 := by
  induction h with
  | refl _ => exact id
  | @step s m _ hsup _ ih =>
    intro hy0
    have hsup' : replaySuper s = some m := hsup
    have hmid0 := ih hy0
    exact absurd hmid0 (replaySuper_lt_bounds hsup').2.1

private theorem isSubtypeBool_refl_all (d : Nat) (t : TypeId) :
    isSubtypeBool replayTG d t t = true := by
  cases d <;> simp [isSubtypeBool]

private theorem replay_subtype_complete {sub base : TypeId} (h : replayTG.IsSubtype sub base) :
    isSubtypeBool replayTG replayMaxSubDepth sub base = true := by
  induction h with
  | refl t => exact isSubtypeBool_refl_all replayMaxSubDepth t
  | @step s m b hsup hmb ih =>
    have hsup' : replaySuper s = some m := hsup
    have ⟨hs_m, hm_m⟩ := replay_super_mem_allNom hsup'
    have hb_m := replay_isSubtype_target_mem hm_m hmb
    have hc1 := List.all_eq_true.mp replay_isSubtype_step_bool s hs_m
    have hc2 := List.all_eq_true.mp hc1 m hm_m
    have hc3 := List.all_eq_true.mp hc2 b hb_m
    simp only [hsup', ih, beq_self_eq_true, Bool.not_true, Bool.false_or] at hc3
    exact hc3

private theorem replay_slotTy_inherit_step_bool :
    replayAllNominalTypes.all (fun sub =>
      replayAllNominalTypes.all (fun base =>
        !(replaySuper sub == some base) ||
        (List.range (replaySlotCount base)).all (fun s =>
          replaySlotTy sub s == replaySlotTy base s))) = true := by
  decide

private theorem replay_slotTy_inherit {sub base : TypeId} {s : SlotId} {T : StaticTy}
    (hsub : replayTG.IsSubtype sub base) (hsl : replaySlotTy base s = some T) :
    replaySlotTy sub s = some T := by
  induction hsub with
  | refl _ => exact hsl
  | @step s' m b hsup _ ih =>
    have hsup' : replaySuper s' = some m := hsup
    have hmb := ih hsl
    have ⟨hs_m, hm_m⟩ := replay_super_mem_allNom hsup'
    have hsmem : s ∈ List.range (replaySlotCount m) :=
      (replay_slotTy_dom_iff m s).mp (by simp [hmb])
    have hc1 := List.all_eq_true.mp replay_slotTy_inherit_step_bool s' hs_m
    have hc2 := List.all_eq_true.mp hc1 m hm_m
    simp only [hsup', beq_self_eq_true, Bool.not_true, Bool.false_or] at hc2
    have hres := beq_iff_eq.mp (List.all_eq_true.mp hc2 s hsmem)
    exact hres.trans hmb

private theorem replay_nonprim_slot_edge_bool :
    replayAllNominalTypes.all (fun t =>
      (List.range (replaySlotCount t)).all (fun s =>
        match replaySlotTy t s with
        | some (.nominal ts) =>
          (ts == 0) ||
          ((t != 0) && replayGraph.edges.any (fun e => e.src == t && e.dst == ts))
        | _ => true)) = true := by
  decide

private theorem replay_open_slot_edge_bool :
    replayAllNominalTypes.all (fun t =>
      (List.range (replaySlotCount t)).all (fun s =>
        match replaySlotTy t s with
        | some .openAny =>
          (t != 0) && replayGraph.edges.any (fun e => e.src == t && e.dst == replayVTop)
        | _ => true)) = true := by
  decide

private theorem replay_slotTy_none_outside {t : TypeId} {s : SlotId}
    (hnot : t ∉ replayAllNominalTypes) : replaySlotTy t s = none := by
  have hge : replayVTop ≤ t := by
    by_cases hlt : t < replayVTop
    · have hm := list_contains_iff_mem.mp
        (List.all_eq_true.mp replay_range_mem_allNom_bool t (List.mem_range.mpr hlt))
      exact absurd hm hnot
    · exact Nat.le_of_not_lt hlt
  unfold replaySlotTy
  by_cases heq : t = replayVTop
  · subst heq; simp [replaySlotTyTable, replayVTop]
  · have hgt : replayVTop < t := Nat.lt_of_le_of_ne hge (Ne.symm heq)
    have hlen : replaySlotTyTable.length ≤ t := by
      rw [replay_slotTyTable_len]
      exact Nat.succ_le_of_lt hgt
    rw [List.getElem?_eq_none hlen]

def replayFS : FieldSchema replayTG where
  allNominalTypes := replayAllNominalTypes
  maxSubDepth := replayMaxSubDepth
  subtype_complete := fun _ _ h => replay_subtype_complete h
  closed_subtypes_mem := fun _ _ hmem hsub _ => replay_isSubtype_mem hsub hmem
  slotTy := replaySlotTy
  slotTy_dom := fun t s => replay_slotTy_dom_iff t s
  slotTy_inherit := fun _ _ _ _ hsub hsl => replay_slotTy_inherit hsub hsl
  prim_slot_depth := fun t s _ hprim hsl => by
    have h0 : t = 0 := beq_iff_eq.mp hprim
    subst h0
    simp [replaySlotTy, replaySlotTyTable] at hsl
  prim_no_open_slot := fun t s hprim hsl => by
    have h0 : t = 0 := beq_iff_eq.mp hprim
    subst h0
    simp [replaySlotTy, replaySlotTyTable] at hsl
  nonprim_slot_edge := fun t s ts hnp_t hsl hnp_s => by
    have ht_mem : t ∈ replayAllNominalTypes := by
      by_cases hmem : t ∈ replayAllNominalTypes
      · exact hmem
      · rw [replay_slotTy_none_outside hmem] at hsl; cases hsl
    have hs_mem : s ∈ List.range (replaySlotCount t) :=
      (replay_slotTy_dom_iff t s).mp (by simp [hsl])
    have hc := List.all_eq_true.mp (List.all_eq_true.mp replay_nonprim_slot_edge_bool t ht_mem) s hs_mem
    rw [hsl] at hc
    dsimp only at hc
    have hts0 : (ts == 0) = false := hnp_s
    rw [hts0, Bool.false_or, Bool.and_eq_true] at hc
    have ht0 : t ≠ 0 := by intro h; subst h; simp [replayTG] at hnp_t
    have htle : t ≤ replayVTop :=
      Nat.le_of_lt (of_decide_eq_true (List.all_eq_true.mp replay_allNom_lt_bool t ht_mem))
    have hts_row := List.all_eq_true.mp replay_slot_nominal_lt_bool t ht_mem
    have hts_lt := of_decide_eq_true (by
      have := List.all_eq_true.mp hts_row s hs_mem
      rw [hsl] at this
      exact this)
    have hts0_ne : ts ≠ 0 := by intro h; subst h; simp [replayTG] at hnp_s
    change Adj replayGraph (replayAlpha t) (replayAlpha ts)
    rw [replayAlpha_of_pos_le ht0 htle, replayAlpha_of_pos_le hts0_ne (Nat.le_of_lt hts_lt)]
    obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp hc.2
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨e, he, hcond.1, hcond.2⟩
  open_slot_edge := fun t s hnp_t hsl => by
    have ht_mem : t ∈ replayAllNominalTypes := by
      by_cases hmem : t ∈ replayAllNominalTypes
      · exact hmem
      · rw [replay_slotTy_none_outside hmem] at hsl; cases hsl
    have hs_mem : s ∈ List.range (replaySlotCount t) :=
      (replay_slotTy_dom_iff t s).mp (by simp [hsl])
    have hc := List.all_eq_true.mp (List.all_eq_true.mp replay_open_slot_edge_bool t ht_mem) s hs_mem
    rw [hsl] at hc
    dsimp only at hc
    rw [Bool.and_eq_true] at hc
    have ht0 : t ≠ 0 := by intro h; subst h; simp [replayTG] at hnp_t
    have htle : t ≤ replayVTop :=
      Nat.le_of_lt (of_decide_eq_true (List.all_eq_true.mp replay_allNom_lt_bool t ht_mem))
    change Adj replayGraph (replayAlpha t) replayVTop
    rw [replayAlpha_of_pos_le ht0 htle]
    obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp hc.2
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨e, he, hcond.1, hcond.2⟩
  nonprim_slot_src_nonprim := fun t s _ hsl _ => by
    by_cases h0 : t = 0
    · subst h0; simp [replaySlotTy, replaySlotTyTable] at hsl
    · exact beq_eq_false_iff_ne.mpr h0
  prim_subtype_eq := fun sub base hprim hsub => by
    have h0 : base = 0 := beq_iff_eq.mp hprim
    exact (replay_isSubtype_zero_eq hsub h0).trans h0.symm

/-- Production `LowVerifier`-accepted function lowered to `CoreIR.CoreFunction`. -/
def prodAcceptedFn : CoreFunction where
  params := [⟨0, .scalar, .borrowed⟩, ⟨1, .scalar, .borrowed⟩]
  retTy := .nominal 1
  retOwn := .fresh
  blocks := [
    { params := []
      insts := [
        ⟨some 22, .scalar, .scalarOp .add (.reg 0) (.reg 1), 0, 1⟩
      ]
      term := .condBranch (.reg 22) 1 [] 2 [] },
    { params := []
      insts := []
      term := .ret (.constNull) },
    { params := []
      insts := [
        ⟨some 23, .scalar, .scalarOp .sub (.reg 1) (.reg 0), 1, 2⟩,
        ⟨some 24, .scalar, .scalarOp .add (.reg 23) (.constScalar 2), 2, 3⟩,
        ⟨some 25, .scalar, .scalarOp .add (.reg 0) (.reg 24), 3, 4⟩,
        ⟨some 26, .scalar, .scalarOp .sub (.reg 25) (.constScalar 1), 4, 5⟩,
        ⟨some 27, .nominal 1, .call 0 [.reg 0, .reg 26] ⟨[.borrowed, .borrowed], .fresh, [.none, .none], true⟩, 2, 3⟩,
        ⟨some 28, .nominal 1, .copy (.reg 27), 5, 6⟩,
        ⟨some 29, .scalar, .scalarOp .add (.reg 25) (.constScalar 1), 6, 7⟩,
        ⟨some 30, .nominal 1, .call 0 [.reg 29, .reg 1] ⟨[.borrowed, .borrowed], .fresh, [.none, .none], true⟩, 3, 4⟩,
        ⟨some 31, .nominal 1, .copy (.reg 30), 7, 8⟩,
        ⟨some 32, .nominal 1, .alloc 1, 4, 5⟩,
        ⟨none, .scalar, .fieldStore (.reg 32) 0 (.constNull) .move (.elide ⟨.reg 32, .constNull, 5, .leafVal⟩), 5, 6⟩,
        ⟨none, .scalar, .fieldStore (.reg 32) 1 (.constNull) .move (.elide ⟨.reg 32, .constNull, 6, .leafVal⟩), 6, 7⟩,
        ⟨some 33, .nominal 1, .copy (.reg 32), 8, 9⟩,
        ⟨some 34, .scalar, .copy (.reg 25), 9, 10⟩,
        ⟨some 35, .nominal 1, .copy (.reg 28), 10, 11⟩,
        ⟨some 36, .nominal 1, .copy (.reg 31), 11, 12⟩,
        ⟨some 37, .scalar, .call 1 [.reg 33, .constScalar 24, .reg 34, .constScalar 1] ⟨[.borrowed, .borrowed, .borrowed, .borrowed], .owned, [.none, .none, .none, .none], false⟩, 7, 8⟩,
        ⟨none, .scalar, .fieldStore (.reg 33) 0 (.reg 35) .move (.elide ⟨.reg 33, .reg 35, 8, .uniqueOwnedDisjoint .receiverFreshAfterValue⟩), 8, 9⟩,
        ⟨none, .scalar, .fieldStore (.reg 33) 1 (.reg 36) .move (.elide ⟨.reg 33, .reg 36, 9, .uniqueOwnedDisjoint .receiverFreshAfterValue⟩), 9, 10⟩
      ]
      term := .ret (.reg 32) }
  ]
  numRegs := 38
  regTy := fun r =>
    if r == 0 then .scalar
    else if r == 1 then .scalar
    else if r == 2 then .nominal 1
    else if r == 3 then .nominal 1
    else if r == 4 then .nominal 1
    else if r == 5 then .nominal 1
    else if r == 6 then .nominal 1
    else if r == 7 then .nominal 1
    else if r == 8 then .nominal 1
    else if r == 9 then .nominal 1
    else if r == 10 then .nullTy
    else if r == 11 then .nullTy
    else if r == 12 then .nullTy
    else if r == 13 then .nullTy
    else if r == 14 then .nullTy
    else if r == 15 then .nullTy
    else if r == 16 then .nullTy
    else if r == 17 then .nullTy
    else if r == 18 then .nullTy
    else if r == 19 then .nullTy
    else if r == 20 then .nullTy
    else if r == 21 then .nullTy
    else if r == 22 then .scalar
    else if r == 23 then .scalar
    else if r == 24 then .scalar
    else if r == 25 then .scalar
    else if r == 26 then .scalar
    else if r == 27 then .nominal 1
    else if r == 28 then .nominal 1
    else if r == 29 then .scalar
    else if r == 30 then .nominal 1
    else if r == 31 then .nominal 1
    else if r == 32 then .nominal 1
    else if r == 33 then .nominal 1
    else if r == 34 then .scalar
    else if r == 35 then .nominal 1
    else if r == 36 then .nominal 1
    else if r == 37 then .scalar
    else .scalar
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.param 1)
    else if r == 2 then some (.zeroInit)
    else if r == 3 then some (.zeroInit)
    else if r == 4 then some (.zeroInit)
    else if r == 5 then some (.zeroInit)
    else if r == 6 then some (.zeroInit)
    else if r == 7 then some (.zeroInit)
    else if r == 8 then some (.zeroInit)
    else if r == 9 then some (.zeroInit)
    else if r == 10 then some (.zeroInit)
    else if r == 11 then some (.zeroInit)
    else if r == 12 then some (.zeroInit)
    else if r == 13 then some (.zeroInit)
    else if r == 14 then some (.zeroInit)
    else if r == 15 then some (.zeroInit)
    else if r == 16 then some (.zeroInit)
    else if r == 17 then some (.zeroInit)
    else if r == 18 then some (.zeroInit)
    else if r == 19 then some (.zeroInit)
    else if r == 20 then some (.zeroInit)
    else if r == 21 then some (.zeroInit)
    else if r == 22 then some (.inst ⟨0, 0⟩)
    else if r == 23 then some (.inst ⟨2, 0⟩)
    else if r == 24 then some (.inst ⟨2, 1⟩)
    else if r == 25 then some (.inst ⟨2, 2⟩)
    else if r == 26 then some (.inst ⟨2, 3⟩)
    else if r == 27 then some (.inst ⟨2, 4⟩)
    else if r == 28 then some (.inst ⟨2, 5⟩)
    else if r == 29 then some (.inst ⟨2, 6⟩)
    else if r == 30 then some (.inst ⟨2, 7⟩)
    else if r == 31 then some (.inst ⟨2, 8⟩)
    else if r == 32 then some (.inst ⟨2, 9⟩)
    else if r == 33 then some (.inst ⟨2, 12⟩)
    else if r == 34 then some (.inst ⟨2, 13⟩)
    else if r == 35 then some (.inst ⟨2, 14⟩)
    else if r == 36 then some (.inst ⟨2, 15⟩)
    else if r == 37 then some (.inst ⟨2, 16⟩)
    else none
  dom := fun b =>
    if b == 0 then [0]
    else if b == 1 then [0, 1]
    else if b == 2 then [0, 2]
    else []
  linIn := fun _ _ => .uninit

/-- Mutated production function (forged self-store (value := receiver) violating R1/R7 Guardrail B).
    Exact Rust `LowVerifier` rejection diagnostic:
    `LowMIR verify 'build_tree': acyclic store witness p2 rejects self-store or Copy-aliased value` -/
def prodRejectedFn : CoreFunction where
  params := [⟨0, .scalar, .borrowed⟩, ⟨1, .scalar, .borrowed⟩]
  retTy := .nominal 1
  retOwn := .fresh
  blocks := [
    { params := []
      insts := [
        ⟨some 22, .scalar, .scalarOp .add (.reg 0) (.reg 1), 0, 1⟩
      ]
      term := .condBranch (.reg 22) 1 [] 2 [] },
    { params := []
      insts := []
      term := .ret (.constNull) },
    { params := []
      insts := [
        ⟨some 23, .scalar, .scalarOp .sub (.reg 1) (.reg 0), 1, 2⟩,
        ⟨some 24, .scalar, .scalarOp .add (.reg 23) (.constScalar 2), 2, 3⟩,
        ⟨some 25, .scalar, .scalarOp .add (.reg 0) (.reg 24), 3, 4⟩,
        ⟨some 26, .scalar, .scalarOp .sub (.reg 25) (.constScalar 1), 4, 5⟩,
        ⟨some 27, .nominal 1, .call 0 [.reg 0, .reg 26] ⟨[.borrowed, .borrowed], .fresh, [.none, .none], true⟩, 2, 3⟩,
        ⟨some 28, .nominal 1, .copy (.reg 27), 5, 6⟩,
        ⟨some 29, .scalar, .scalarOp .add (.reg 25) (.constScalar 1), 6, 7⟩,
        ⟨some 30, .nominal 1, .call 0 [.reg 29, .reg 1] ⟨[.borrowed, .borrowed], .fresh, [.none, .none], true⟩, 3, 4⟩,
        ⟨some 31, .nominal 1, .copy (.reg 30), 7, 8⟩,
        ⟨some 32, .nominal 1, .alloc 1, 4, 5⟩,
        ⟨none, .scalar, .fieldStore (.reg 32) 0 (.constNull) .move (.elide ⟨.reg 32, .constNull, 5, .leafVal⟩), 5, 6⟩,
        ⟨none, .scalar, .fieldStore (.reg 32) 1 (.constNull) .move (.elide ⟨.reg 32, .constNull, 6, .leafVal⟩), 6, 7⟩,
        ⟨some 33, .nominal 1, .copy (.reg 32), 8, 9⟩,
        ⟨some 34, .scalar, .copy (.reg 25), 9, 10⟩,
        ⟨some 35, .nominal 1, .copy (.reg 28), 10, 11⟩,
        ⟨some 36, .nominal 1, .copy (.reg 31), 11, 12⟩,
        ⟨some 37, .scalar, .call 1 [.reg 33, .constScalar 24, .reg 34, .constScalar 1] ⟨[.borrowed, .borrowed, .borrowed, .borrowed], .owned, [.none, .none, .none, .none], false⟩, 7, 8⟩,
        ⟨none, .scalar, .fieldStore (.reg 33) 0 (.reg 33) .move (.elide ⟨.reg 33, .reg 33, 8, .uniqueOwnedDisjoint .receiverFreshAfterValue⟩), 8, 9⟩,
        ⟨none, .scalar, .fieldStore (.reg 33) 1 (.reg 36) .move (.elide ⟨.reg 33, .reg 36, 9, .uniqueOwnedDisjoint .receiverFreshAfterValue⟩), 9, 10⟩
      ]
      term := .ret (.reg 32) }
  ]
  numRegs := 38
  regTy := fun r =>
    if r == 0 then .scalar
    else if r == 1 then .scalar
    else if r == 2 then .nominal 1
    else if r == 3 then .nominal 1
    else if r == 4 then .nominal 1
    else if r == 5 then .nominal 1
    else if r == 6 then .nominal 1
    else if r == 7 then .nominal 1
    else if r == 8 then .nominal 1
    else if r == 9 then .nominal 1
    else if r == 10 then .nullTy
    else if r == 11 then .nullTy
    else if r == 12 then .nullTy
    else if r == 13 then .nullTy
    else if r == 14 then .nullTy
    else if r == 15 then .nullTy
    else if r == 16 then .nullTy
    else if r == 17 then .nullTy
    else if r == 18 then .nullTy
    else if r == 19 then .nullTy
    else if r == 20 then .nullTy
    else if r == 21 then .nullTy
    else if r == 22 then .scalar
    else if r == 23 then .scalar
    else if r == 24 then .scalar
    else if r == 25 then .scalar
    else if r == 26 then .scalar
    else if r == 27 then .nominal 1
    else if r == 28 then .nominal 1
    else if r == 29 then .scalar
    else if r == 30 then .nominal 1
    else if r == 31 then .nominal 1
    else if r == 32 then .nominal 1
    else if r == 33 then .nominal 1
    else if r == 34 then .scalar
    else if r == 35 then .nominal 1
    else if r == 36 then .nominal 1
    else if r == 37 then .scalar
    else .scalar
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.param 1)
    else if r == 2 then some (.zeroInit)
    else if r == 3 then some (.zeroInit)
    else if r == 4 then some (.zeroInit)
    else if r == 5 then some (.zeroInit)
    else if r == 6 then some (.zeroInit)
    else if r == 7 then some (.zeroInit)
    else if r == 8 then some (.zeroInit)
    else if r == 9 then some (.zeroInit)
    else if r == 10 then some (.zeroInit)
    else if r == 11 then some (.zeroInit)
    else if r == 12 then some (.zeroInit)
    else if r == 13 then some (.zeroInit)
    else if r == 14 then some (.zeroInit)
    else if r == 15 then some (.zeroInit)
    else if r == 16 then some (.zeroInit)
    else if r == 17 then some (.zeroInit)
    else if r == 18 then some (.zeroInit)
    else if r == 19 then some (.zeroInit)
    else if r == 20 then some (.zeroInit)
    else if r == 21 then some (.zeroInit)
    else if r == 22 then some (.inst ⟨0, 0⟩)
    else if r == 23 then some (.inst ⟨2, 0⟩)
    else if r == 24 then some (.inst ⟨2, 1⟩)
    else if r == 25 then some (.inst ⟨2, 2⟩)
    else if r == 26 then some (.inst ⟨2, 3⟩)
    else if r == 27 then some (.inst ⟨2, 4⟩)
    else if r == 28 then some (.inst ⟨2, 5⟩)
    else if r == 29 then some (.inst ⟨2, 6⟩)
    else if r == 30 then some (.inst ⟨2, 7⟩)
    else if r == 31 then some (.inst ⟨2, 8⟩)
    else if r == 32 then some (.inst ⟨2, 9⟩)
    else if r == 33 then some (.inst ⟨2, 12⟩)
    else if r == 34 then some (.inst ⟨2, 13⟩)
    else if r == 35 then some (.inst ⟨2, 14⟩)
    else if r == 36 then some (.inst ⟨2, 15⟩)
    else if r == 37 then some (.inst ⟨2, 16⟩)
    else none
  dom := fun b =>
    if b == 0 then [0]
    else if b == 1 then [0, 1]
    else if b == 2 then [0, 2]
    else []
  linIn := fun _ _ => .uninit

/-- Kernel-checked acceptance of the real production `LowVerifier`-accepted function. -/
theorem production_accepted_check :
    checkFunction replayTG replayFS prodAcceptedFn = true := by
  decide

/-- Kernel-checked rejection of the real `LowVerifier`-rejected mutated copy. -/
theorem production_rejected_check :
    checkFunction replayTG replayFS prodRejectedFn = false := by
  decide

/-- Instantiation of `VerifierSoundness.theorem_1_checker_soundness_trace` with `production_accepted_check`. -/
theorem production_accepted_sound_trace
    {oracle : CallOracle} {em : Bool}
    (hstrong_slots : StrongSlotsTyped replayTG replayFS)
    (horacle : CallOracleSound replayTG replayFS oracle)
    (horacle_extra : CallOracleExtra replayTG replayFS oracle)
    {tr : List ExecState} (ht : CoreTrace replayTG oracle em prodAcceptedFn tr)
    (hinit : InitFrameInv replayTG replayFS prodAcceptedFn (tr[0]'(ht.nonempty))) :
    ∀ k (hk : k < tr.length),
      FrameInv replayTG replayFS prodAcceptedFn tr[k] ∧
      WF replayTG tr[k].heap ∧
      WeakFlagFwd tr[k].heap :=
  theorem_1_checker_soundness_trace production_accepted_check
    hstrong_slots horacle horacle_extra ht hinit

/-- Instantiation of `VerifierSoundness.theorem_1_elide_sites_satisfy_barrier_elimination`. -/
theorem production_accepted_elide_sites_valid
    {oracle : CallOracle} {em : Bool}
    (hstrong_slots : StrongSlotsTyped replayTG replayFS)
    (horacle : CallOracleSound replayTG replayFS oracle)
    (horacle_extra : CallOracleExtra replayTG replayFS oracle)
    {tr : List ExecState} (ht : CoreTrace replayTG oracle em prodAcceptedFn tr)
    (hinit : InitFrameInv replayTG replayFS prodAcceptedFn (tr[0]'(ht.nonempty)))
    {k : Nat} (hk : k < tr.length)
    {blk : Block} {inst : Inst} {recv val : Operand} {slot : SlotId} {mode : StoreMode}
    {w : AcyclicStoreWitness} {u : ObjId} {yv : CoreVal}
    (hblk : prodAcceptedFn.blocks[tr[k].blk]? = some blk)
    (hinst : blk.insts[tr[k].idx]? = some inst)
    (hop : inst.op = .fieldStore recv slot val mode (.elide w))
    (hrecv : evalOperand tr[k].regs recv = some (.ptr u))
    (hval : evalOperand tr[k].regs val = some yv) :
    AcyclicWitnessEvidence replayTG tr[k].heap u slot yv.toHeapVal ∧
    SafeState.Reach_heap replayTG tr[k].heap u :=
  theorem_1_elide_sites_satisfy_barrier_elimination production_accepted_check
    hstrong_slots horacle horacle_extra ht hinit hk hblk hinst hop hrecv hval

/-- Instantiation of `VerifierSoundness.theorem_1_checked_majorGC_base_sscc`. -/
theorem production_accepted_majorGC_base_sscc
    {oracle : CallOracle} {em : Bool}
    (hstrong_slots : StrongSlotsTyped replayTG replayFS)
    (horacle : CallOracleSound replayTG replayFS oracle)
    (horacle_extra : CallOracleExtra replayTG replayFS oracle)
    {tr : List ExecState} (ht : CoreTrace replayTG oracle em prodAcceptedFn tr)
    (hinit : InitFrameInv replayTG replayFS prodAcceptedFn (tr[0]'(ht.nonempty)))
    {k : Nat} (hk : k < tr.length) :
    let U := baseSurvivorOp replayTG
    WF replayTG (majorGC replayTG U tr[k].heap).1 ∧
    (∀ o, ¬ SafeState.Unreachable replayTG (majorGC replayTG U tr[k].heap).1 o) ∧
    WF replayTG (dirtySeedMajorGC replayTG U tr[k].heap).1 ∧
    (∀ o, ¬ SafeState.Unreachable replayTG (dirtySeedMajorGC replayTG U tr[k].heap).1 o) ∧
    verifyFullRescanGammaCount replayTG (dirtySeedMajorGC replayTG U tr[k].heap).1 = 0 :=
  theorem_1_checked_majorGC_base_sscc production_accepted_check
    hstrong_slots horacle horacle_extra ht hinit hk

end ProductionReplayProofs

end SSCC.ProductionReplay
