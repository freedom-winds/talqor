import SSCC.CoreIR

/-!
# SSCC.CoreIRTests — Executable Positive & Adversarial Negative Validation of `checkFunction` (R1–R8)

Machine-checked `by decide` validation suite for `SSCC.CoreIR.checkFunction` (`LowVerifier` R1–R8):
- **Closed-world 6-type hierarchy (`coreTestTG`, `coreTestFS`)**:
  - `Leaf = 0` (`isPrimLeaf = true`, `isLeaf = true`, `strongSlots = []`),
  - `Base = 1` (acyclic class `Base -> Node`, `sccId = 1`, `isCyclic = false`, has cyclic subtype `Sub <: Base`),
  - `Sub = 2` (`superClass 2 = some 1`, cyclic `Sub <-> Node`, `sccId = 2`, `isCyclic = true`),
  - `Node = 3` (cyclic `Node -> Node`, `Node -> Sub`, `Node -> Leaf`, `sccId = 2`, `isCyclic = true`),
  - `vTop = 4` (universal vertex `sccId = 0`, `isCyclic = true`),
  - `AcycBox = 5` (closed acyclic wrapper `AcycBox -> Node`, `sccId = 3`, `isCyclic = false`, NO cyclic subtypes).
- **4 Positive Valid Functions (`checkFunction = true`)**:
  1. `test_pos_fresh_alloc_loop`: 2-block loop allocating fresh `Node` and eliding `FieldStore` via
     `freshDisjoint` + `receiverFreshAfterValue` (`LinState.join` `.uninit ⊔ .consumed = .consumed`).
  2. `test_pos_moveUnique_pigeonhole`: `MoveUnique` receiver + distinct `Move` owner eliding via
     `uniqueOwnedDisjoint` + `uniqueReceiverDistinctOwner` (Pigeonhole Principle).
  3. `test_pos_leafVal`: storing `Leaf` nominal value and `constNull` via `leafVal`.
  4. `test_pos_diffScc_closed_acyclic`: storing `Node` into closed acyclic `AcycBox` via `diffScc`.
- **6 Adversarial Negative Rejections (`checkFunction = false`)**:
  5. `test_neg_guardrail_A1_borrowed_recv`: `Borrowed` receiver claiming `uniqueOwnedDisjoint`.
  6. `test_neg_guardrail_A2_weak_escape`: fresh `Alloc` escaped by `WeakDowngrade` before `FieldStore`.
  7. `test_neg_guardrail_B_self_cycle`: fresh `Alloc` self-store `r0.slot0 := r0`.
  8. `test_neg_adr0015_base_sub_diffScc`: unquantified `Base`/`Sub` `DiffScc` (`Sub <: Base` shares cyclic SCC with `Node`).
  9. `test_neg_r8_double_consume`: R8 double consume of a `Move` parameter.
  10. `test_neg_r8c_dangling_borrow`: R8c use of a `Borrow` after its anchor owner is released.

Kernel-verified using only standard Lean 4 core logic (no proof holes or extra assumptions).
-/

namespace SSCC.CoreIR

open SSCC

section ExecutableCheckerTests

/-- 5-vertex non-primitive type graph (`Base=1`, `Sub=2`, `Node=3`, `vTop=4`, `AcycBox=5`):
    - `Base (1)` -> `Sub (2)` (subtype edge), `Base (1)` -> `Node (3)` (slot 0);
    - `Sub (2)` -> `Node (3)` (inherited slot 0);
    - `Node (3)` -> `Node (3)` (slot 0), `Node (3)` -> `Sub (2)` (slot 1);
    - `AcycBox (5)` -> `Node (3)` (slot 0, NO cyclic subtypes);
    - `vTop (4)` -> `{1, 2, 3, 4, 5}` (universal). -/
def coreTestGraph : MultiGraph TypeId Unit where
  verts := [1, 2, 3, 4, 5]
  edges := [
    ⟨1, (), 2⟩, ⟨1, (), 3⟩,
    ⟨2, (), 3⟩,
    ⟨3, (), 3⟩, ⟨3, (), 2⟩,
    ⟨5, (), 3⟩,
    ⟨4, (), 1⟩, ⟨4, (), 2⟩, ⟨4, (), 3⟩, ⟨4, (), 4⟩, ⟨4, (), 5⟩
  ]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

private theorem coreTest_reach23 : ∀ a w, Reach coreTestGraph a w → (a = 2 ∨ a = 3) → w = 2 ∨ w = 3 := by
  intro a w hr
  induction hr with
  | refl => exact id
  | step hadj _ ih =>
    intro ha
    obtain ⟨e, he, hsrc, hdst⟩ := hadj
    simp only [coreTestGraph, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rcases ha with rfl | rfl <;> try (simp at hsrc)
    · exact ih (Or.inr hdst.symm)
    · exact ih (Or.inr hdst.symm)
    · exact ih (Or.inl hdst.symm)

private theorem coreTest_reach1 : ∀ w, Reach coreTestGraph 1 w → w = 1 ∨ w = 2 ∨ w = 3 := by
  have haux : ∀ a w, Reach coreTestGraph a w → a = 1 → w = 1 ∨ w = 2 ∨ w = 3 := by
    intro a w hr
    induction hr with
    | refl => intro ha; exact Or.inl ha
    | step hadj hr' _ =>
      intro ha; subst ha
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      simp only [coreTestGraph, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp at hsrc)
      · cases hdst; exact Or.inr (coreTest_reach23 2 _ hr' (Or.inl rfl))
      · cases hdst; exact Or.inr (coreTest_reach23 3 _ hr' (Or.inr rfl))
  intro w hr; exact haux 1 w hr rfl

private theorem coreTest_reach5 : ∀ w, Reach coreTestGraph 5 w → w = 5 ∨ w = 2 ∨ w = 3 := by
  have haux : ∀ a w, Reach coreTestGraph a w → a = 5 → w = 5 ∨ w = 2 ∨ w = 3 := by
    intro a w hr
    induction hr with
    | refl => intro ha; exact Or.inl ha
    | step hadj hr' _ =>
      intro ha; subst ha
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      simp only [coreTestGraph, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp at hsrc)
      cases hdst; exact Or.inr (coreTest_reach23 3 _ hr' (Or.inr rfl))
  intro w hr; exact haux 5 w hr rfl

/-- Closed-world concrete `TypeGraph` exercising `Leaf`, `Base`/`Sub` inheritance, cyclic `Node`,
    closed acyclic `AcycBox`, and universal `vTop`. -/
def coreTestTG : TypeGraph where
  graph := coreTestGraph
  vTop := 4
  vTop_mem := by decide
  universal_fanout := by
    intro v hv
    simp only [coreTestGraph, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨4, (), 1⟩, by decide, rfl, rfl⟩
    · exact ⟨⟨4, (), 2⟩, by decide, rfl, rfl⟩
    · exact ⟨⟨4, (), 3⟩, by decide, rfl, rfl⟩
    · exact ⟨⟨4, (), 4⟩, by decide, rfl, rfl⟩
    · exact ⟨⟨4, (), 5⟩, by decide, rfl, rfl⟩
  isPrimLeaf := fun t => decide (t == 0)
  primDepth := fun _ => 0
  isLeaf := fun t => decide (t == 0)
  strongSlots := fun t =>
    if t = 1 ∨ t = 2 ∨ t = 5 then [0]
    else if t = 3 then [0, 1, 2]
    else []
  strongSlots_nodup := fun t => by
    by_cases h1 : t = 1 ∨ t = 2 ∨ t = 5
    · simp [h1]
    · by_cases h3 : t = 3 <;> simp [h1, h3]
  prim_zero_no_slots := fun t hprim _ => by
    have ht0 : t = 0 := by simpa using hprim
    subst ht0; decide
  alpha := fun t =>
    if t = 1 then 1 else if t = 2 then 2 else if t = 3 then 3 else if t = 5 then 5 else 4
  alpha_mem := fun t _ => by
    by_cases h1 : t = 1
    · simp [coreTestGraph, h1]
    · by_cases h2 : t = 2
      · simp [coreTestGraph, h2]
      · by_cases h3 : t = 3
        · simp [coreTestGraph, h3]
        · by_cases h5 : t = 5 <;> simp [coreTestGraph, h1, h2, h3, h5]
  alpha_vTop := by decide
  superClass := fun t => if t = 2 then some 1 else none
  superClass_non_prim := fun sub base h => by
    by_cases h2 : sub = 2
    · subst h2; simp only [ite_true, Option.some.injEq] at h; subst h; exact ⟨by decide, by decide⟩
    · simp [h2] at h
  subtype_edge := fun sub base h => by
    by_cases h2 : sub = 2
    · subst h2; simp only [ite_true, Option.some.injEq] at h; subst h
      exact ⟨⟨1, (), 2⟩, by decide, rfl, rfl⟩
    · simp [h2] at h
  sccId := fun v =>
    if v = 1 then 1 else if v = 2 ∨ v = 3 then 2 else if v = 5 then 3 else 0
  isCyclicScc := fun id => decide (id == 0 || id == 2)
  scc_universal := by decide
  isCyclic_universal := by decide
  scc_spec := by
    intro u hu v hv
    simp only [coreTestGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
    · simp; rintro ⟨_, h21⟩; rcases coreTest_reach23 2 1 h21 (Or.inl rfl) with h | h <;> cases h
    · simp; rintro ⟨_, h31⟩; rcases coreTest_reach23 3 1 h31 (Or.inr rfl) with h | h <;> cases h
    · simp; rintro ⟨h14, _⟩; rcases coreTest_reach1 4 h14 with h | h | h <;> cases h
    · simp; rintro ⟨h15, _⟩; rcases coreTest_reach1 5 h15 with h | h | h <;> cases h
    · simp; rintro ⟨h21, _⟩; rcases coreTest_reach23 2 1 h21 (Or.inl rfl) with h | h <;> cases h
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
    · simp; exact ⟨Reach.single ⟨⟨2, (), 3⟩, by decide, rfl, rfl⟩, Reach.single ⟨⟨3, (), 2⟩, by decide, rfl, rfl⟩⟩
    · simp; rintro ⟨h24, _⟩; rcases coreTest_reach23 2 4 h24 (Or.inl rfl) with h | h <;> cases h
    · simp; rintro ⟨h25, _⟩; rcases coreTest_reach23 2 5 h25 (Or.inl rfl) with h | h <;> cases h
    · simp; rintro ⟨h31, _⟩; rcases coreTest_reach23 3 1 h31 (Or.inr rfl) with h | h <;> cases h
    · simp; exact ⟨Reach.single ⟨⟨3, (), 2⟩, by decide, rfl, rfl⟩, Reach.single ⟨⟨2, (), 3⟩, by decide, rfl, rfl⟩⟩
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
    · simp; rintro ⟨h34, _⟩; rcases coreTest_reach23 3 4 h34 (Or.inr rfl) with h | h <;> cases h
    · simp; rintro ⟨h35, _⟩; rcases coreTest_reach23 3 5 h35 (Or.inr rfl) with h | h <;> cases h
    · simp; rintro ⟨_, h14⟩; rcases coreTest_reach1 4 h14 with h | h | h <;> cases h
    · simp; rintro ⟨_, h24⟩; rcases coreTest_reach23 2 4 h24 (Or.inl rfl) with h | h <;> cases h
    · simp; rintro ⟨_, h34⟩; rcases coreTest_reach23 3 4 h34 (Or.inr rfl) with h | h <;> cases h
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
    · simp; rintro ⟨_, h54⟩; rcases coreTest_reach5 4 h54 with h | h | h <;> cases h
    · simp; rintro ⟨h51, _⟩; rcases coreTest_reach5 1 h51 with h | h | h <;> cases h
    · simp; rintro ⟨_, h25⟩; rcases coreTest_reach23 2 5 h25 (Or.inl rfl) with h | h <;> cases h
    · simp; rintro ⟨_, h35⟩; rcases coreTest_reach23 3 5 h35 (Or.inr rfl) with h | h <;> cases h
    · simp; rintro ⟨h54, _⟩; rcases coreTest_reach5 4 h54 with h | h | h <;> cases h
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
  isCyclic_spec := by
    intro u hu
    simp only [coreTestGraph, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · constructor
      · intro h; simp at h
      · intro hcyc
        cases hcyc with
        | single hadj =>
          obtain ⟨e, he, hs, hd⟩ := hadj
          simp only [coreTestGraph, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hs hd
        | step hadj hr =>
          obtain ⟨e, he, hs, hd⟩ := hadj
          simp only [coreTestGraph, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals try (simp at hs)
          · cases hd; rcases coreTest_reach23 2 1 hr.toReach (Or.inl rfl) with h | h <;> cases h
          · cases hd; rcases coreTest_reach23 3 1 hr.toReach (Or.inr rfl) with h | h <;> cases h
    · exact ⟨fun _ => ReachPlus.step ⟨⟨2, (), 3⟩, by decide, rfl, rfl⟩
        (ReachPlus.single ⟨⟨3, (), 2⟩, by decide, rfl, rfl⟩), fun _ => by decide⟩
    · exact ⟨fun _ => ReachPlus.single ⟨⟨3, (), 3⟩, by decide, rfl, rfl⟩, fun _ => by decide⟩
    · exact ⟨fun _ => ReachPlus.single ⟨⟨4, (), 4⟩, by decide, rfl, rfl⟩, fun _ => by decide⟩
    · constructor
      · intro h; simp at h
      · intro hcyc
        cases hcyc with
        | single hadj =>
          obtain ⟨e, he, hs, hd⟩ := hadj
          simp only [coreTestGraph, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hs hd
        | step hadj hr =>
          obtain ⟨e, he, hs, hd⟩ := hadj
          simp only [coreTestGraph, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals try (simp at hs)
          cases hd; rcases coreTest_reach23 3 5 hr.toReach (Or.inr rfl) with h | h <;> cases h
  prim_implies_leaf := fun _ h => h
  leaf_no_cyclic_reach := fun t hl hnp => by rw [hl] at hnp; cases hnp
  leaf_reach_closed := fun t₁ _ hl hnp => by rw [hl] at hnp; cases hnp

private theorem coreTest_isSubtype_cases {sub base : TypeId} (h : coreTestTG.IsSubtype sub base) :
    sub = base ∨ (sub = 2 ∧ base = 1) := by
  induction h with
  | refl _ => exact Or.inl rfl
  | @step sub' mid' base' hsup _ ih =>
    unfold coreTestTG at hsup; dsimp only at hsup
    by_cases h2 : sub' = 2
    · subst h2; simp only [ite_true, Option.some.injEq] at hsup; subst hsup
      rcases ih with rfl | ⟨hbad, _⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · cases hbad
    · simp [h2] at hsup

/-- Closed-world `FieldSchema coreTestTG` matching `coreTestTG`. -/
def coreTestFS : FieldSchema coreTestTG where
  allNominalTypes := [0, 1, 2, 3, 5]
  maxSubDepth := 2
  subtype_complete := fun sub base h => by
    rcases coreTest_isSubtype_cases h with rfl | ⟨rfl, rfl⟩
    · simp [isSubtypeBool]
    · decide
  closed_subtypes_mem := fun R' T_rx hmem hsub _ => by
    rcases coreTest_isSubtype_cases hsub with rfl | ⟨rfl, rfl⟩
    · exact hmem
    · decide
  slotTy := fun t s =>
    if t = 1 ∨ t = 2 ∨ t = 5 then if s = 0 then some (.nominal 3) else none
    else if t = 3 then
      if s = 0 then some (.nominal 3)
      else if s = 1 then some (.nominal 2)
      else if s = 2 then some (.nominal 0)
      else none
    else none
  slotTy_dom := fun t s => by
    by_cases h1 : t = 1 ∨ t = 2 ∨ t = 5
    · by_cases hs0 : s = 0 <;> simp [coreTestTG, h1, hs0]
    · by_cases h3 : t = 3
      · by_cases hs0 : s = 0
        · simp [coreTestTG, h3, hs0]
        · by_cases hs1 : s = 1
          · simp [coreTestTG, h3, hs1]
          · by_cases hs2 : s = 2 <;> simp [coreTestTG, h3, hs0, hs1, hs2]
      · simp [coreTestTG, h1, h3]
  slotTy_inherit := fun sub base s T hsub hsl => by
    rcases coreTest_isSubtype_cases hsub with rfl | ⟨rfl, rfl⟩
    · exact hsl
    · by_cases hs0 : s = 0
      · simp only [hs0, ite_true] at hsl ⊢; exact hsl
      · simp [hs0] at hsl
  prim_slot_depth := fun t s T_slot hprim hsl => by
    have ht0 : t = 0 := by simpa [coreTestTG] using hprim
    subst ht0; simp at hsl
  prim_no_open_slot := fun t s hprim hsl => by
    have ht0 : t = 0 := by simpa [coreTestTG] using hprim
    subst ht0; simp at hsl
  nonprim_slot_edge := fun t s T_slot _ hsl hnp_s => by
    by_cases h1 : t = 1 ∨ t = 2 ∨ t = 5
    · simp only [h1, ite_true] at hsl
      by_cases hs0 : s = 0
      · subst hs0; simp only [ite_true, Option.some.injEq, StaticTy.nominal.injEq] at hsl; subst hsl
        rcases h1 with rfl | rfl | rfl
        · exact ⟨⟨1, (), 3⟩, by decide, rfl, rfl⟩
        · exact ⟨⟨2, (), 3⟩, by decide, rfl, rfl⟩
        · exact ⟨⟨5, (), 3⟩, by decide, rfl, rfl⟩
      · simp [hs0] at hsl
    · simp only [h1, ite_false] at hsl
      by_cases h3 : t = 3
      · subst h3; simp only [ite_true] at hsl
        by_cases hs0 : s = 0
        · subst hs0; simp only [ite_true, Option.some.injEq, StaticTy.nominal.injEq] at hsl; subst hsl
          exact ⟨⟨3, (), 3⟩, by decide, rfl, rfl⟩
        · simp only [hs0, ite_false] at hsl
          by_cases hs1 : s = 1
          · subst hs1; simp only [ite_true, Option.some.injEq, StaticTy.nominal.injEq] at hsl; subst hsl
            exact ⟨⟨3, (), 2⟩, by decide, rfl, rfl⟩
          · simp only [hs1, ite_false] at hsl
            by_cases hs2 : s = 2
            · subst hs2; simp only [ite_true, Option.some.injEq, StaticTy.nominal.injEq] at hsl; subst hsl
              simp [coreTestTG] at hnp_s
            · simp [hs2] at hsl
      · simp [h3] at hsl
  open_slot_edge := fun t s _ hsl => by
    by_cases h1 : t = 1 ∨ t = 2 ∨ t = 5
    · by_cases hs0 : s = 0 <;> simp [h1, hs0] at hsl
    · by_cases h3 : t = 3
      · by_cases hs0 : s = 0
        · simp [h3, hs0] at hsl
        · by_cases hs1 : s = 1
          · simp [h3, hs1] at hsl
          · by_cases hs2 : s = 2 <;> simp [h3, hs0, hs1, hs2] at hsl
      · simp [h1, h3] at hsl
  nonprim_slot_src_nonprim := fun t s T_slot hsl _ => by
    by_cases h0 : t = 0
    · subst h0; simp at hsl
    · simp [coreTestTG, h0]
  prim_subtype_eq := fun sub base hprim hsub => by
    have hb0 : base = 0 := by simpa [coreTestTG] using hprim
    subst hb0
    rcases coreTest_isSubtype_cases hsub with rfl | ⟨_, hbad⟩
    · rfl
    · cases hbad

/-! ### Positive Valid Checked Functions (`checkFunction = true`) -/

/-- **Positive Test 1 (`fnPosFreshLoop`)**: 2-block loop allocating a fresh `Node` (`r2`) inside
    block 1, eliding `r2.slot0 := r0` (copy store of existing param `r0 : Node`) via
    `freshDisjoint` + `receiverFreshAfterValue`, releasing `r2`, and looping on scalar condition `r1`. -/
def fnPosFreshLoop : CoreFunction where
  params := [⟨0, .nominal 3, .move⟩, ⟨1, .scalar, .borrowed⟩]
  retTy := .nominal 3
  retOwn := .owned
  blocks := [
    { params := []
      insts := []
      term := .jump 1 [] },
    { params := []
      insts := [
        ⟨some 2, .nominal 3, .alloc 3, 0, 1⟩,
        ⟨none, .scalar, .fieldStore (.reg 2) 0 (.reg 0) .copy
          (.elide ⟨.reg 2, .reg 0, 1, .freshDisjoint ⟨1, 0⟩ .receiverFreshAfterValue⟩), 1, 2⟩,
        ⟨none, .scalar, .release (.reg 2), 2, 3⟩
      ]
      term := .condBranch (.reg 1) 1 [] 2 [] },
    { params := []
      insts := []
      term := .ret (.reg 0) }
  ]
  numRegs := 3
  regTy := fun r => if r == 0 || r == 2 then .nominal 3 else .scalar
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.param 1)
    else if r == 2 then some (.inst ⟨1, 0⟩)
    else none
  dom := fun b =>
    if b == 0 then [0]
    else if b == 1 then [0, 1]
    else if b == 2 then [0, 1, 2]
    else []
  linIn := fun b r =>
    if b == 0 then
      if r == 0 then .owned 1 else .uninit
    else if b == 1 then
      if r == 0 then .owned 1 else if r == 2 then .consumed else .uninit
    else
      if r == 0 then .owned 1 else if r == 2 then .consumed else .uninit

theorem test_pos_fresh_alloc_loop :
    checkFunction coreTestTG coreTestFS fnPosFreshLoop = true := by
  decide

/-- **Positive Test 2 (`fnPosMoveUniquePigeonhole`)**: `MoveUnique` receiver `r0 : Node` + distinct
    `Move` owner `r1 : Node`, eliding `r0.slot0 := r1` via `uniqueOwnedDisjoint` +
    `uniqueReceiverDistinctOwner` (Pigeonhole Principle). -/
def fnPosMoveUniquePigeonhole : CoreFunction where
  params := [⟨0, .nominal 3, .moveUnique⟩, ⟨1, .nominal 3, .move⟩]
  retTy := .nominal 3
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨none, .scalar, .fieldStore (.reg 0) 0 (.reg 1) .move
          (.elide ⟨.reg 0, .reg 1, 0, .uniqueOwnedDisjoint .uniqueReceiverDistinctOwner⟩), 0, 1⟩
      ]
      term := .ret (.reg 0) }
  ]
  numRegs := 2
  regTy := fun _ => .nominal 3
  regDef := fun r => if r == 0 then some (.param 0) else if r == 1 then some (.param 1) else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 || r == 1 then .owned 1 else .uninit

theorem test_pos_moveUnique_pigeonhole :
    checkFunction coreTestTG coreTestFS fnPosMoveUniquePigeonhole = true := by
  decide

/-- **Positive Test 3 (`fnPosLeafVal`)**: storing both `Leaf` (`0`) and `constNull` into cyclic
    `Node` (`3`) via `leafVal`. -/
def fnPosLeafVal : CoreFunction where
  params := [⟨0, .nominal 3, .move⟩, ⟨1, .nominal 0, .move⟩]
  retTy := .nominal 3
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨none, .scalar, .fieldStore (.reg 0) 2 (.reg 1) .move
          (.elide ⟨.reg 0, .reg 1, 0, .leafVal⟩), 0, 1⟩,
        ⟨none, .scalar, .fieldStore (.reg 0) 0 .constNull .copy
          (.elide ⟨.reg 0, .constNull, 1, .leafVal⟩), 1, 2⟩
      ]
      term := .ret (.reg 0) }
  ]
  numRegs := 2
  regTy := fun r => if r == 0 then .nominal 3 else .nominal 0
  regDef := fun r => if r == 0 then some (.param 0) else if r == 1 then some (.param 1) else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 || r == 1 then .owned 1 else .uninit

theorem test_pos_leafVal :
    checkFunction coreTestTG coreTestFS fnPosLeafVal = true := by
  decide

/-- **Positive Test 4 (`fnPosDiffSccClosedAcyclic`)**: storing cyclic `Node` (`3`, SCC `2`) into
    closed acyclic `AcycBox` (`5`, SCC `3`, NO cyclic subtypes!) via `diffScc 3 2 false true`. -/
def fnPosDiffSccClosedAcyclic : CoreFunction where
  params := [⟨0, .nominal 5, .move⟩, ⟨1, .nominal 3, .move⟩]
  retTy := .nominal 5
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨none, .scalar, .fieldStore (.reg 0) 0 (.reg 1) .move
          (.elide ⟨.reg 0, .reg 1, 0, .diffScc 3 2 false true⟩), 0, 1⟩
      ]
      term := .ret (.reg 0) }
  ]
  numRegs := 2
  regTy := fun r => if r == 0 then .nominal 5 else .nominal 3
  regDef := fun r => if r == 0 then some (.param 0) else if r == 1 then some (.param 1) else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 || r == 1 then .owned 1 else .uninit

theorem test_pos_diffScc_closed_acyclic :
    checkFunction coreTestTG coreTestFS fnPosDiffSccClosedAcyclic = true := by
  decide

/-! ### Adversarial Negative Checker Rejections (`checkFunction = false`) -/

/-- **Adversarial Negative Test 5 (Guardrail A1 — `Borrowed` Receiver)**:
    Attempting `uniqueOwnedDisjoint` on a `Borrowed` receiver parameter `r0` MUST be rejected! -/
def fnNegGuardrailA1Borrowed : CoreFunction where
  params := [⟨0, .nominal 3, .borrowed⟩, ⟨1, .nominal 3, .move⟩]
  retTy := .scalar
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨none, .scalar, .fieldStore (.reg 0) 0 (.reg 1) .move
          (.elide ⟨.reg 0, .reg 1, 0, .uniqueOwnedDisjoint .uniqueReceiverDistinctOwner⟩), 0, 1⟩
      ]
      term := .ret (.constScalar 0) }
  ]
  numRegs := 2
  regTy := fun _ => .nominal 3
  regDef := fun r => if r == 0 then some (.param 0) else if r == 1 then some (.param 1) else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 then .borrowed 0 else if r == 1 then .owned 1 else .uninit

theorem test_neg_guardrail_A1_borrowed_recv :
    checkFunction coreTestTG coreTestFS fnNegGuardrailA1Borrowed = false := by
  decide

/-- **Adversarial Negative Test 6 (Guardrail A2 — `WeakDowngrade` Escape)**:
    Fresh `Alloc(Node)` (`r1`) followed by `WeakDowngrade(r1)` (`r2`) before `FieldStore` claiming
    `freshDisjoint` MUST be rejected (`valueUnescapedBetween` rejects `WeakDowngrade`)! -/
def fnNegGuardrailA2WeakEscape : CoreFunction where
  params := [⟨0, .nominal 3, .move⟩]
  retTy := .nominal 3
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 1, .nominal 3, .alloc 3, 0, 1⟩,
        ⟨some 2, .weak (some 3), .weakDowngrade (.reg 1), 1, 2⟩,
        ⟨none, .scalar, .fieldStore (.reg 1) 0 (.reg 0) .move
          (.elide ⟨.reg 1, .reg 0, 2, .freshDisjoint ⟨0, 0⟩ .receiverFreshAfterValue⟩), 2, 3⟩
      ]
      term := .ret (.reg 1) }
  ]
  numRegs := 3
  regTy := fun r => if r == 2 then .weak (some 3) else .nominal 3
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.inst ⟨0, 0⟩)
    else if r == 2 then some (.inst ⟨0, 1⟩)
    else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 then .owned 1 else .uninit

theorem test_neg_guardrail_A2_weak_escape :
    checkFunction coreTestTG coreTestFS fnNegGuardrailA2WeakEscape = false := by
  decide

/-- **Adversarial Negative Test 7 (Guardrail B — Self-Cycle `r0.slot0 := r0`)**:
    Fresh `Alloc(Node)` (`r0`) storing itself into `slot 0` claiming `freshDisjoint` MUST be
    rejected under EVERY `MayNotAliasReason` (here `uniqueReceiverDistinctOwner` & `receiverFreshAfterValue`)! -/
def fnNegGuardrailBSelfCycle (mna : MayNotAliasReason) : CoreFunction where
  params := []
  retTy := .nominal 3
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 0, .nominal 3, .alloc 3, 0, 1⟩,
        ⟨none, .scalar, .fieldStore (.reg 0) 0 (.reg 0) .copy
          (.elide ⟨.reg 0, .reg 0, 1, .freshDisjoint ⟨0, 0⟩ mna⟩), 1, 2⟩
      ]
      term := .ret (.reg 0) }
  ]
  numRegs := 1
  regTy := fun _ => .nominal 3
  regDef := fun r => if r == 0 then some (.inst ⟨0, 0⟩) else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ _ => .uninit

theorem test_neg_guardrail_B_self_cycle :
    (checkFunction coreTestTG coreTestFS (fnNegGuardrailBSelfCycle .nullOrDisjointTypes) = false) ∧
    (checkFunction coreTestTG coreTestFS (fnNegGuardrailBSelfCycle .receiverFreshAfterValue) = false) ∧
    (checkFunction coreTestTG coreTestFS (fnNegGuardrailBSelfCycle .valueFreshAfterReceiver) = false) ∧
    (checkFunction coreTestTG coreTestFS (fnNegGuardrailBSelfCycle .uniqueReceiverDistinctOwner) = false) := by
  decide

/-- **Adversarial Negative Test 8 (ADR 0015 — Unquantified `Base`/`Sub` `DiffScc`)**:
    Static `Base` (`1`, acyclic SCC `1`) storing `Node` (`3`, cyclic SCC `2`) looks safe to a naive
    unquantified `DiffScc` check, BUT closed subclass `Sub <: Base` (`2`) lies in cyclic SCC `2`
    with `Node`! `receiverSubtypesSafeForDiffScc` MUST reject `diffScc 1 2 false true`! -/
def fnNegAdr0015BaseSubDiffScc : CoreFunction where
  params := [⟨0, .nominal 1, .move⟩, ⟨1, .nominal 3, .move⟩]
  retTy := .nominal 1
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨none, .scalar, .fieldStore (.reg 0) 0 (.reg 1) .move
          (.elide ⟨.reg 0, .reg 1, 0, .diffScc 1 2 false true⟩), 0, 1⟩
      ]
      term := .ret (.reg 0) }
  ]
  numRegs := 2
  regTy := fun r => if r == 0 then .nominal 1 else .nominal 3
  regDef := fun r => if r == 0 then some (.param 0) else if r == 1 then some (.param 1) else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 || r == 1 then .owned 1 else .uninit

theorem test_neg_adr0015_base_sub_diffScc :
    checkFunction coreTestTG coreTestFS fnNegAdr0015BaseSubDiffScc = false := by
  decide

/-- **Adversarial Negative Test 9 (R8 — Double Consume of Owning Root)**:
    Releasing `r0 : Node` twice violates R8 linearity (`owned 1 -> consumed -> none`) and MUST be rejected! -/
def fnNegR8DoubleConsume : CoreFunction where
  params := [⟨0, .nominal 3, .move⟩]
  retTy := .scalar
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨none, .scalar, .release (.reg 0), 0, 1⟩,
        ⟨none, .scalar, .release (.reg 0), 1, 2⟩
      ]
      term := .ret (.constScalar 0) }
  ]
  numRegs := 1
  regTy := fun _ => .nominal 3
  regDef := fun r => if r == 0 then some (.param 0) else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 then .owned 1 else .uninit

theorem test_neg_r8_double_consume :
    checkFunction coreTestTG coreTestFS fnNegR8DoubleConsume = false := by
  decide

/-- **Adversarial Negative Test 10 (R8c — Dangling Borrow After Anchor Release)**:
    `r1 := Borrow(r0)`, then `Release(r0)` consumes anchor `r0`, then `FieldStore(r1, 0, constNull)`
    uses dangling borrow `r1` (violating E4 receiver anchoring!). R8c MUST reject! -/
def fnNegR8cDanglingBorrow : CoreFunction where
  params := [⟨0, .nominal 3, .move⟩]
  retTy := .scalar
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 1, .nominal 3, .borrow (.reg 0), 0, 1⟩,
        ⟨none, .scalar, .release (.reg 0), 1, 2⟩,
        ⟨none, .scalar, .fieldStore (.reg 1) 0 .constNull .copy .barrier, 2, 3⟩
      ]
      term := .ret (.constScalar 0) }
  ]
  numRegs := 2
  regTy := fun _ => .nominal 3
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.inst ⟨0, 0⟩)
    else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 then .owned 1 else .uninit

theorem test_neg_r8c_dangling_borrow :
    checkFunction coreTestTG coreTestFS fnNegR8cDanglingBorrow = false := by
  decide

/-! ### Fix-7A Slot-Borrow (`BorrowFieldLoad` + R8c `Severed`) Positive & Adversarial Negative Tests -/

/-- **Positive Test 11 (Fix-7A — Chained `BorrowFieldLoad` + Read-Only Call + Disjoint-Type & Different-Slot Stores)**:
    - `r1 := borrowFieldLoad r0 0` (`Node.slot0 : Node`), `r2 := borrowFieldLoad r1 0` (`Node.slot0 : Node`);
    - Read-only `call` (`argumentAccess := [.read]`) preserves `r1` and `r2`;
    - `fieldStore` on disjoint nominal type `AcycBox` (`r3 : AcycBox`, `classesDisjointBool Node AcycBox = true`)
      to slot `0` preserves `r1` and `r2`;
    - `fieldStore` on `r0 : Node` to different slot `1 ≠ 0` preserves `r1` and `r2`;
    - `retain r2` → `release r2` (no intervening conflicting write!) → `fieldLoad r2 0` MUST be accepted! -/
def fnPosSlotBorrowChainPreserved : CoreFunction where
  params := [⟨0, .nominal 3, .move⟩, ⟨3, .nominal 5, .borrowed⟩]
  retTy := .nominal 3
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 1, .nominal 3, .borrowFieldLoad (.reg 0) 0, 0, 1⟩,
        ⟨some 2, .nominal 3, .borrowFieldLoad (.reg 1) 0, 1, 2⟩,
        ⟨none, .scalar, .call 0 [.reg 2] ⟨[.borrowed], .owned, [.read], false⟩, 2, 3⟩,
        ⟨none, .scalar, .fieldStore (.reg 3) 0 .constNull .copy .barrier, 3, 4⟩,
        ⟨none, .scalar, .fieldStore (.reg 0) 1 .constNull .copy .barrier, 4, 5⟩,
        ⟨none, .scalar, .retain (.reg 2), 5, 6⟩,
        ⟨none, .scalar, .release (.reg 2), 6, 7⟩,
        ⟨some 4, .nominal 3, .fieldLoad (.reg 2) 0, 7, 8⟩,
        ⟨none, .scalar, .release (.reg 0), 8, 9⟩
      ]
      term := .ret (.reg 4) }
  ]
  numRegs := 5
  regTy := fun r => if r == 3 then .nominal 5 else .nominal 3
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 3 then some (.param 1)
    else if r == 1 then some (.inst ⟨0, 0⟩)
    else if r == 2 then some (.inst ⟨0, 1⟩)
    else if r == 4 then some (.inst ⟨0, 7⟩)
    else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r =>
    if r == 0 then .owned 1
    else if r == 3 then .borrowed 0
    else .uninit

theorem test_pos_fix7a_slot_borrow_chain_preserved :
    checkFunction coreTestTG coreTestFS fnPosSlotBorrowChainPreserved = true := by
  decide

/-- **Positive Test 12 (Fix-7A — `Retain` Upgrades `BorrowFieldLoad` Through Conflicting Overwrite)**:
    `r1 := borrowFieldLoad r0 0` (`Borrowed 0`) → `retain r1` (`Borrowed 1`) →
    `fieldStore r0 0 constNull` (severs slot-borrow provenance: `Borrowed 1 → Owned 1`) →
    `fieldLoad r1 0` (valid because `Owned 1` holds its retained root!) → `release r1` (`Owned 1 → Consumed`). -/
def fnPosSlotBorrowRetainSurvivesOverwrite : CoreFunction where
  params := [⟨0, .nominal 3, .move⟩]
  retTy := .nominal 3
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 1, .nominal 3, .borrowFieldLoad (.reg 0) 0, 0, 1⟩,
        ⟨none, .scalar, .retain (.reg 1), 1, 2⟩,
        ⟨none, .scalar, .fieldStore (.reg 0) 0 .constNull .copy .barrier, 2, 3⟩,
        ⟨some 2, .nominal 3, .fieldLoad (.reg 1) 0, 3, 4⟩,
        ⟨none, .scalar, .release (.reg 1), 4, 5⟩,
        ⟨none, .scalar, .release (.reg 0), 5, 6⟩
      ]
      term := .ret (.reg 2) }
  ]
  numRegs := 3
  regTy := fun _ => .nominal 3
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.inst ⟨0, 0⟩)
    else if r == 2 then some (.inst ⟨0, 3⟩)
    else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 then .owned 1 else .uninit

theorem test_pos_fix7a_slot_borrow_retain_survives_overwrite :
    checkFunction coreTestTG coreTestFS fnPosSlotBorrowRetainSurvivesOverwrite = true := by
  decide

/-- **Positive Test 13 (Fix-7A — `BorrowFieldLoad` Receiver with `LeafVal` Elided Store)**:
    Storing a `Leaf` (`0`) into slot `2` of a `borrowFieldLoad` `Node` receiver passes R1–R8c! -/
def fnPosSlotBorrowLeafValElide : CoreFunction where
  params := [⟨0, .nominal 3, .borrowed⟩, ⟨1, .nominal 0, .borrowed⟩]
  retTy := .scalar
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 2, .nominal 3, .borrowFieldLoad (.reg 0) 0, 0, 1⟩,
        ⟨none, .scalar, .fieldStore (.reg 2) 2 (.reg 1) .copy (.elide ⟨.reg 2, .reg 1, 1, .leafVal⟩), 1, 2⟩
      ]
      term := .ret (.constScalar 0) }
  ]
  numRegs := 3
  regTy := fun r => if r == 1 then .nominal 0 else .nominal 3
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.param 1)
    else if r == 2 then some (.inst ⟨0, 0⟩)
    else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 || r == 1 then .borrowed 0 else .uninit

theorem test_pos_fix7a_slot_borrow_leafVal_elide :
    checkFunction coreTestTG coreTestFS fnPosSlotBorrowLeafValElide = true := by
  decide

/-- **Adversarial Negative Test 11 (Fix-7A — R8c Severed by Same-Slot `FieldStore`)**:
    `r1 := borrowFieldLoad r0 0`, then `fieldStore r0 0 constNull` severs `r1` (`Borrowed 0 → Severed`),
    so subsequent `retain r1` MUST be rejected! -/
def fnNegSlotBorrowSeveredByStore : CoreFunction where
  params := [⟨0, .nominal 3, .borrowed⟩]
  retTy := .scalar
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 1, .nominal 3, .borrowFieldLoad (.reg 0) 0, 0, 1⟩,
        ⟨none, .scalar, .fieldStore (.reg 0) 0 .constNull .copy .barrier, 1, 2⟩,
        ⟨none, .scalar, .retain (.reg 1), 2, 3⟩
      ]
      term := .ret (.constScalar 0) }
  ]
  numRegs := 2
  regTy := fun _ => .nominal 3
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.inst ⟨0, 0⟩)
    else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 then .borrowed 0 else .uninit

theorem test_neg_fix7a_slot_borrow_severed_by_store :
    checkFunction coreTestTG coreTestFS fnNegSlotBorrowSeveredByStore = false := by
  decide

/-- **Adversarial Negative Test 12 (Fix-7A — R8c Severed by Subtype-Aliasing `FieldStore` & `ClearSlot`)**:
    `r0 : Base (1)`, `r1 : Sub (2)` (`Sub <: Base`, NOT disjoint!). `r2 := borrowFieldLoad r0 0`,
    then `clearSlot r1 0` MUST sever `r2`! -/
def fnNegSlotBorrowSeveredBySubtypeClear : CoreFunction where
  params := [⟨0, .nominal 1, .borrowed⟩, ⟨1, .nominal 2, .borrowed⟩]
  retTy := .scalar
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 2, .nominal 3, .borrowFieldLoad (.reg 0) 0, 0, 1⟩,
        ⟨none, .scalar, .clearSlot (.reg 1) 0, 1, 2⟩,
        ⟨some 3, .nominal 3, .fieldLoad (.reg 2) 0, 2, 3⟩
      ]
      term := .ret (.constScalar 0) }
  ]
  numRegs := 4
  regTy := fun r => if r == 0 then .nominal 1 else if r == 1 then .nominal 2 else .nominal 3
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.param 1)
    else if r == 2 then some (.inst ⟨0, 0⟩)
    else if r == 3 then some (.inst ⟨0, 2⟩)
    else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 || r == 1 then .borrowed 0 else .uninit

theorem test_neg_fix7a_slot_borrow_severed_by_subtype_clear :
    checkFunction coreTestTG coreTestFS fnNegSlotBorrowSeveredBySubtypeClear = false := by
  decide

/-- **Adversarial Negative Test 13 (Fix-7A — R8c Severed by Mutating `Call`)**:
    `r1 := borrowFieldLoad r0 0`, then mutating `call` (`argumentAccess := [.write]`) severs `r1`,
    so subsequent `fieldLoad r1 0` MUST be rejected! -/
def fnNegSlotBorrowSeveredByMutatingCall : CoreFunction where
  params := [⟨0, .nominal 3, .borrowed⟩]
  retTy := .scalar
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 1, .nominal 3, .borrowFieldLoad (.reg 0) 0, 0, 1⟩,
        ⟨none, .scalar, .call 0 [.reg 0] ⟨[.borrowed], .owned, [.write], false⟩, 1, 2⟩,
        ⟨some 2, .nominal 3, .fieldLoad (.reg 1) 0, 2, 3⟩
      ]
      term := .ret (.constScalar 0) }
  ]
  numRegs := 3
  regTy := fun _ => .nominal 3
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.inst ⟨0, 0⟩)
    else if r == 2 then some (.inst ⟨0, 2⟩)
    else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 then .borrowed 0 else .uninit

theorem test_neg_fix7a_slot_borrow_severed_by_mutating_call :
    checkFunction coreTestTG coreTestFS fnNegSlotBorrowSeveredByMutatingCall = false := by
  decide

/-- **Adversarial Negative Test 14 (Fix-7A — Sneak-Past-Sever `Retain → Overwrite → Release → Use`)**:
    `r1 := borrowFieldLoad r0 0` (`Borrowed 0`) → `retain r1` (`Borrowed 1`) →
    `fieldStore r0 0 constNull` (`severSlotState`: `Borrowed 1 → Owned 1`) →
    `release r1` (`Owned 1 → Consumed`, NOT `Borrowed 0`!) → `fieldLoad r1 0` MUST be rejected! -/
def fnNegSlotBorrowRetainOverwriteReleaseUse : CoreFunction where
  params := [⟨0, .nominal 3, .borrowed⟩]
  retTy := .scalar
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 1, .nominal 3, .borrowFieldLoad (.reg 0) 0, 0, 1⟩,
        ⟨none, .scalar, .retain (.reg 1), 1, 2⟩,
        ⟨none, .scalar, .fieldStore (.reg 0) 0 .constNull .copy .barrier, 2, 3⟩,
        ⟨none, .scalar, .release (.reg 1), 3, 4⟩,
        ⟨some 2, .nominal 3, .fieldLoad (.reg 1) 0, 4, 5⟩
      ]
      term := .ret (.constScalar 0) }
  ]
  numRegs := 3
  regTy := fun _ => .nominal 3
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.inst ⟨0, 0⟩)
    else if r == 2 then some (.inst ⟨0, 4⟩)
    else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 then .borrowed 0 else .uninit

theorem test_neg_fix7a_slot_borrow_retain_overwrite_release_use :
    checkFunction coreTestTG coreTestFS fnNegSlotBorrowRetainOverwriteReleaseUse = false := by
  decide

/-- **Adversarial Negative Test 15 (Fix-7A — E4 Sole-Anchor Move Attack)**:
    `r0 : Node` (`Owned 1`), `r1 := borrowFieldLoad r0 0`, then `fieldStore r1 0 r0 .move .barrier`
    consumes the sole owning root of `r0` (leaving `r0 -> r1 -> r0` as a rootless 2-cycle violating E4!).
    Post-move-consume `checkR8UseOp fn s1 recv` MUST reject! -/
def fnNegSlotBorrowSoleAnchorMove : CoreFunction where
  params := [⟨0, .nominal 3, .move⟩]
  retTy := .scalar
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 1, .nominal 3, .borrowFieldLoad (.reg 0) 0, 0, 1⟩,
        ⟨none, .scalar, .fieldStore (.reg 1) 0 (.reg 0) .move .barrier, 1, 2⟩
      ]
      term := .ret (.constScalar 0) }
  ]
  numRegs := 2
  regTy := fun _ => .nominal 3
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.inst ⟨0, 0⟩)
    else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 then .owned 1 else .uninit

theorem test_neg_fix7a_slot_borrow_sole_anchor_move :
    checkFunction coreTestTG coreTestFS fnNegSlotBorrowSoleAnchorMove = false := by
  decide

/-- **Adversarial Negative Test 16 (Fix-7A — Transitive Chain Severing)**:
    `r1 := borrowFieldLoad r0 0`, `r2 := borrowFieldLoad r1 0`, `clearSlot r0 0` severs `r1`,
    so using downstream `r2` fails `checkBorrowAnchoredFuel` at `r1 = .severed`! -/
def fnNegSlotBorrowTransitiveChainSevered : CoreFunction where
  params := [⟨0, .nominal 3, .borrowed⟩]
  retTy := .scalar
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 1, .nominal 3, .borrowFieldLoad (.reg 0) 0, 0, 1⟩,
        ⟨some 2, .nominal 3, .borrowFieldLoad (.reg 1) 0, 1, 2⟩,
        ⟨none, .scalar, .clearSlot (.reg 0) 0, 2, 3⟩,
        ⟨some 3, .nominal 3, .fieldLoad (.reg 2) 0, 3, 4⟩
      ]
      term := .ret (.constScalar 0) }
  ]
  numRegs := 4
  regTy := fun _ => .nominal 3
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.inst ⟨0, 0⟩)
    else if r == 2 then some (.inst ⟨0, 1⟩)
    else if r == 3 then some (.inst ⟨0, 3⟩)
    else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 then .borrowed 0 else .uninit

theorem test_neg_fix7a_slot_borrow_transitive_chain_severed :
    checkFunction coreTestTG coreTestFS fnNegSlotBorrowTransitiveChainSevered = false := by
  decide

/-- **Adversarial Negative Test 17 (Fix-7A — R6 Rejection of `BorrowFieldLoad` Receiver for `UniqueOwnedDisjoint`)**:
    `r1 := borrowFieldLoad r0 0` is non-owning and NOT a fresh producer or `MoveUnique` param;
    claiming `uniqueOwnedDisjoint` on `r1` MUST be rejected by R6! -/
def fnNegSlotBorrowR6UniqueOwned : CoreFunction where
  params := [⟨0, .nominal 3, .moveUnique⟩, ⟨1, .nominal 3, .move⟩]
  retTy := .scalar
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 2, .nominal 3, .borrowFieldLoad (.reg 0) 0, 0, 1⟩,
        ⟨none, .scalar, .fieldStore (.reg 2) 0 (.reg 1) .copy
          (.elide ⟨.reg 2, .reg 1, 1, .uniqueOwnedDisjoint .uniqueReceiverDistinctOwner⟩), 1, 2⟩
      ]
      term := .ret (.constScalar 0) }
  ]
  numRegs := 3
  regTy := fun _ => .nominal 3
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.param 1)
    else if r == 2 then some (.inst ⟨0, 0⟩)
    else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ r => if r == 0 || r == 1 then .owned 1 else .uninit

theorem test_neg_fix7a_slot_borrow_r6_uniqueOwned :
    checkFunction coreTestTG coreTestFS fnNegSlotBorrowR6UniqueOwned = false := by
  decide

/-- **Positive Test 18 (Fix-7A Tier-2 `PhiBorrow` — Read-Only Cursor Traversal Loop)**:
    `r0` is an owned parameter (NOT externally pinned), `r1 := borrowFieldLoad r0 0`, and
    loop header `b1(r2 : borrowed)` merges `r1` on entry with `r3 := borrowFieldLoad r2 0`
    on the back-edge. `r2` is classified as `isPhiBorrowDef` (NOT `isExtPinnedBorrowDef`),
    verified by `checkFunction = true` without retaining `r2` or `r3`! -/
def fnPosTier2PhiBorrowCursorLoop : CoreFunction where
  params := [⟨0, .nominal 3, .move⟩]
  retTy := .scalar
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 1, .nominal 3, .borrowFieldLoad (.reg 0) 0, 0, 1⟩
      ]
      term := .jump 1 [.reg 1] },
    { params := [⟨2, .nominal 3, .borrowed⟩]
      insts := [
        ⟨some 3, .nominal 3, .borrowFieldLoad (.reg 2) 0, 1, 2⟩
      ]
      term := .condBranch (.constScalar 1) 1 [.reg 3] 2 [] },
    { params := []
      insts := [
        ⟨none, .scalar, .release (.reg 0), 2, 3⟩
      ]
      term := .ret (.constScalar 0) }
  ]
  numRegs := 4
  regTy := fun _ => .nominal 3
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.inst ⟨0, 0⟩)
    else if r == 2 then some (.blockParam 1 0)
    else if r == 3 then some (.inst ⟨1, 0⟩)
    else none
  dom := fun b =>
    if b == 0 then [0]
    else if b == 1 then [0, 1]
    else if b == 2 then [0, 1, 2]
    else []
  linIn := fun b r =>
    if b == 0 then (if r == 0 then .owned 1 else .uninit)
    else if b == 1 then
      (if r == 0 then .owned 1
       else if r == 1 || r == 2 then .borrowed 0
       else if r == 3 then .severed
       else .uninit)
    else if b == 2 then
      (if r == 0 then .owned 1
       else if r == 1 || r == 2 || r == 3 then .borrowed 0
       else .uninit)
    else .uninit

theorem test_pos_tier2_phi_borrow_is_phi_not_ext :
    fnPosTier2PhiBorrowCursorLoop.isExtPinnedBorrowDef 2 = false ∧
    fnPosTier2PhiBorrowCursorLoop.isPhiBorrowDef 2 = true := by
  decide

theorem test_pos_tier2_phi_borrow_cursor_loop :
    checkFunction coreTestTG coreTestFS fnPosTier2PhiBorrowCursorLoop = true := by
  decide

/-- **Adversarial Negative Test 19 (Fix-7A Tier-2 `PhiBorrow` — Severed by `FieldStore`)**:
    Using a Tier-2 phi-borrow `r2` after ANY `FieldStore` (which severs all phi-borrows)
    MUST be rejected by R8c! -/
def fnNegTier2PhiBorrowSeveredByStore : CoreFunction where
  params := [⟨0, .nominal 3, .move⟩]
  retTy := .scalar
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 1, .nominal 3, .borrowFieldLoad (.reg 0) 0, 0, 1⟩
      ]
      term := .jump 1 [.reg 1] },
    { params := [⟨2, .nominal 3, .borrowed⟩]
      insts := [
        ⟨none, .scalar, .fieldStore (.reg 0) 0 .constNull .copy .barrier, 1, 2⟩,
        ⟨some 3, .nominal 3, .borrowFieldLoad (.reg 2) 0, 2, 3⟩,
        ⟨none, .scalar, .release (.reg 0), 3, 4⟩
      ]
      term := .ret (.constScalar 0) }
  ]
  numRegs := 4
  regTy := fun _ => .nominal 3
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.inst ⟨0, 0⟩)
    else if r == 2 then some (.blockParam 1 0)
    else if r == 3 then some (.inst ⟨1, 1⟩)
    else none
  dom := fun b =>
    if b == 0 then [0]
    else if b == 1 then [0, 1]
    else []
  linIn := fun b r =>
    if b == 0 then (if r == 0 then .owned 1 else .uninit)
    else if b == 1 then
      (if r == 0 then .owned 1
       else if r == 1 || r == 2 then .borrowed 0
       else .uninit)
    else .uninit

theorem test_neg_tier2_phi_borrow_severed_by_store :
    checkFunction coreTestTG coreTestFS fnNegTier2PhiBorrowSeveredByStore = false := by
  decide

/-- **Adversarial Negative Test 20 (Fix-7A Tier-2 `PhiBorrow` — Severed by `Release`)**:
    Using a Tier-2 phi-borrow `r2` after `Release` (which may free the owning anchor)
    MUST be rejected by R8c! -/
def fnNegTier2PhiBorrowSeveredByRelease : CoreFunction where
  params := [⟨0, .nominal 3, .move⟩]
  retTy := .scalar
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 1, .nominal 3, .borrowFieldLoad (.reg 0) 0, 0, 1⟩
      ]
      term := .jump 1 [.reg 1] },
    { params := [⟨2, .nominal 3, .borrowed⟩]
      insts := [
        ⟨none, .scalar, .release (.reg 0), 1, 2⟩,
        ⟨some 3, .nominal 3, .borrowFieldLoad (.reg 2) 0, 2, 3⟩
      ]
      term := .ret (.constScalar 0) }
  ]
  numRegs := 4
  regTy := fun _ => .nominal 3
  regDef := fun r =>
    if r == 0 then some (.param 0)
    else if r == 1 then some (.inst ⟨0, 0⟩)
    else if r == 2 then some (.blockParam 1 0)
    else if r == 3 then some (.inst ⟨1, 1⟩)
    else none
  dom := fun b =>
    if b == 0 then [0]
    else if b == 1 then [0, 1]
    else []
  linIn := fun b r =>
    if b == 0 then (if r == 0 then .owned 1 else .uninit)
    else if b == 1 then
      (if r == 0 then .owned 1
       else if r == 1 || r == 2 then .borrowed 0
       else .uninit)
    else .uninit

theorem test_neg_tier2_phi_borrow_severed_by_release :
    checkFunction coreTestTG coreTestFS fnNegTier2PhiBorrowSeveredByRelease = false := by
  decide

end ExecutableCheckerTests

end SSCC.CoreIR
