import SSCC.CoreIR

/-!
# SSCC.VerifierSoundness — Machine-Checked Soundness of the Core-IR Checker (`LowVerifier` R1–R8)

Phase 6B Direction 3 (ECOOP Core Pillar): closes the Tier-1 <-> Tier-2 verification gap identified
in the 2026-12-20 ECOOP audit (Item E5) by proving that any Core-IR function accepted by the
executable static checker `checkFunction TG FS fn = true` preserves every semantic precondition
required by `ReferenceCounting.lean`, `BarrierElimination.lean`, and `Completeness.lean`.

Companion Phase 6B modules built on `SSCC.CoreIR`:
- `SSCC.ObsEquiv` (`obs_equiv_ready.lean`): Theorems 2A & 2B (lockstep full-heap bisimulation and
  asynchronous GC-stuttering reachable-heap observational equivalence).
- `SSCC.CoreIRTests`: executable `by decide` positive & adversarial negative validation suite for
  `checkFunction` (R1–R8).

## Principal Machine-Checked Theorems (no proof holes or extra assumptions)
1. **Dominance & CFG-Path Non-Escape Soundness**:
   - `dominators_trace_visited`: every block in `fn.dom st_k.blk` executed earlier on the trace.
   - `strictlyDominates_last_exec`: maximal prior execution `k_d < k_s` of any strictly dominating
     instruction (handling arbitrary loops and back-edges cleanly).
   - `unescaped_between_trace_sound`: `valueUnescapedBetween` guarantees zero escaping/retaining/
     weak-downgrading instructions and zero phi-argument aliases along `[k_start, k_s)`.
   - `defined_strictly_before_no_redef`: backward dominator-antisymmetry proof that operands
     defined strictly before `allocSite` are never redefined between `k_d` and `k_s`.
2. **Root Partition, Pigeonhole, E4 Anchoring, and R1–R8 Witness Soundness**:
   - `regRootCount_distinct_rootSlots`: constructs explicit `DistinctOwningRootSlots` for
     `UniqueReceiverDistinctOwner` (Pigeonhole Principle, `BarrierElimination.lean` Lemma 2.4).
   - `r8_guarantees_E4_receiver_anchor`: proves E4 receiver survival (`Reach_heap TG σ3 u ∨ Adj σ3 u u`)
     for BOTH owning and R8c-anchored `Borrowed` receivers across `StoreCopy`/`StoreMove`/`ClearSlot`.
   - `uniqueAt_trace_induction`: inductive uniqueness invariant along arbitrary CFG paths/loops.
   - `checked_witness_implies_acyclicEvidence`: proves `AcyclicWitnessEvidence` for ALL 4 rules
     (`LeafVal`, subtype-quantified `DiffScc`, `FreshDisjoint`, `UniqueOwnedDisjoint`) and ALL 4
     `MayNotAliasReason` rules.
3. **Theorem 1 (`theorem_1_checker_soundness_step`, `theorem_1_checker_soundness_trace`)**:
   Every reachable state along any trace of a checked Core-IR function (under `StrongSlotsTyped`,
   `CallOracleSound`, `CallOracleExtra`, and `InitFrameInv`) preserves `FrameInv` and full
   `WF TG st.heap` (I1–I6, including `IsDFVS` I5) and `WeakFlagFwd` under BOTH `elideMode = true`
   and `elideMode = false`.
4. **Barrier-Elimination Premise Discharge & `MajorGC` Completeness Corollaries**:
   - `theorem_1_elide_sites_satisfy_barrier_elimination`: every reachable `.elide w` store discharges
     `AcyclicWitnessEvidence` and E4 receiver anchoring (`roots u ≥ 1`).
   - `theorem_1_checked_majorGC_complete`, `theorem_1_checked_majorGC_base_sscc`,
     `theorem_1_checked_majorGC_dfs_fvs`: from any reachable state of a checked function, both
     naive full-drain `MajorGC` and 2-tier dirty-seed CSR `MajorGC` under ANY admissible
     `SurvivorOperator` (Base SSCC or Major-GC DFS-FVS) preserve `WF`, achieve full completeness
     (`U(σ*) = ∅`), and satisfy `verifyFullRescanGammaCount = 0`.

## Explicit Remaining TCB Disclosure (Tier-2 / Tier-3 Boundary)
What `VerifierSoundness.lean` proves vs. what remains explicitly outside the mechanized boundary:
- **Proved (Tier 1 + Core-IR Tier 2)**: Exact soundness of R1–R8 checking, dominators, CFG-wide
  non-escape, copy-alias resolution, subtype-quantified `DiffScc`, all 4 `MayNotAlias` rules,
  R8 linearity / R8c borrow anchoring, E4 receiver survival, `WF` / `IsDFVS` preservation, and
  `MajorGC` completeness (Theorem 1 + corollaries; Theorems 2A/2B in companion `SSCC.ObsEquiv`).
- **Explicit TCB Interface Assumptions (named Lean parameters, zero extra assumptions)**:
  1. `FieldSchema TG` & `StrongSlotsTyped TG FS` — closed-world faithfulness of `MirTypeLayout` +
     `TypeSccGraph` (`G_T`), strong-slot pointer typing, and single-inheritance subclass enumeration
     (`SPEC.md` §4.4.2 row 1).
  2. `CallOracleSound TG FS oracle` & `CallOracleExtra TG FS oracle` — interprocedural soundness of
     transitive `CallAbi` summaries (non-`Capture` `ArgumentAccess`, `ReturnOwnership::Fresh` /
     `Borrowed`, whitelisted runtime allocators, strong-slot typing & weak-CB target stability;
     `SPEC.md` §4.4.2 rows 4–7).
  3. `InitFrameInv` — caller-side satisfaction of entry ABI preconditions (caller pinning of
     `Borrowed` parameters, exclusivity of `MoveUnique` parameters, typed initial heap slots).
- **Unverified Engineering Boundary (Tier 3)**: Correspondence between `CoreIR.lean` and the
  Rust implementation `LowVerifier` (`crates/talqor/src/mir/low.rs`), plus unverified Cranelift /
  LLVM 18 codegen (`low_clif.rs`, `low_llvm.rs`) and low-level Rust runtime (`runtime.rs`,
  `runtime_sscc.rs`), assured empirically via Rust tests + Shadow Graph Oracle + full-rescan checks.

Kernel-verified using only standard Lean 4 core logic (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace SSCC.CoreIR

open SSCC

/-! ## 1. Checker Extraction Helpers & Root-Multiset Accounting / Pigeonhole Lemmas -/

section CheckerExtraction

theorem all_range_iff {n : Nat} {p : Nat → Bool} :
    (List.range n).all p = true ↔ ∀ i, i < n → p i = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi; exact h i (List.mem_range.mpr hi)
  · intro h i hi; exact h i (List.mem_range.mp hi)

theorem list_contains_iff_mem {α : Type} [DecidableEq α] [LawfulBEq α] {xs : List α} {x : α} :
    xs.contains x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

/-- Extracted Prop properties of a valid dominator certificate (`checkDominators fn = true`). -/
structure DomValid (fn : CoreFunction) : Prop where
  nonempty : 0 < fn.blocks.length
  dom0_self : 0 ∈ fn.dom 0
  dom0_only : ∀ d ∈ fn.dom 0, d = 0
  entry_no_pred : ∀ b, b < fn.blocks.length → 0 ∉ fn.blockSuccs b
  dom_refl : ∀ b, b < fn.blocks.length → b ∈ fn.dom b
  dom_lt : ∀ b, b < fn.blocks.length → ∀ d ∈ fn.dom b, d < fn.blocks.length
  dom_antisymm : ∀ b, b < fn.blocks.length → ∀ d ∈ fn.dom b, b ∈ fn.dom d → d = b
  succ_lt : ∀ b, b < fn.blocks.length → ∀ s ∈ fn.blockSuccs b, s < fn.blocks.length
  dom_edge : ∀ b, b < fn.blocks.length → ∀ s ∈ fn.blockSuccs b,
    ∀ d ∈ fn.dom s, d = s ∨ d ∈ fn.dom b

theorem checkDominators_sound {fn : CoreFunction} (h : checkDominators fn = true) :
    DomValid fn := by
  unfold checkDominators at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpos, h0mem, h0all⟩, hnopred⟩, hallb⟩ := h
  rw [all_range_iff] at hnopred hallb
  rw [List.all_eq_true] at h0all
  refine {
    nonempty := hpos
    dom0_self := list_contains_iff_mem.mp h0mem
    dom0_only := fun d hd => beq_iff_eq.mp (h0all d hd)
    entry_no_pred := fun b hb hmem => by
      have h1 := hnopred b hb
      have h2 := list_contains_iff_mem.mpr hmem
      rw [h2] at h1; cases h1
    dom_refl := fun b hb => by
      have hb' := hallb b hb
      simp only [Bool.and_eq_true] at hb'
      exact list_contains_iff_mem.mp hb'.1.1.1
    dom_lt := fun b hb d hd => by
      have hb' := hallb b hb
      simp only [Bool.and_eq_true] at hb'
      exact of_decide_eq_true (List.all_eq_true.mp hb'.1.1.2 d hd)
    dom_antisymm := fun b hb d hd hbd => by
      have hb' := hallb b hb
      simp only [Bool.and_eq_true] at hb'
      have ha := List.all_eq_true.mp hb'.1.2 d hd
      rw [list_contains_iff_mem.mpr hbd] at ha
      simp only [ite_true, beq_iff_eq] at ha
      exact ha
    succ_lt := fun b hb s hs => by
      have hb' := hallb b hb
      simp only [Bool.and_eq_true] at hb'
      have hs' := List.all_eq_true.mp hb'.2 s hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs'
      exact hs'.1
    dom_edge := fun b hb s hs d hd => by
      have hb' := hallb b hb
      simp only [Bool.and_eq_true] at hb'
      have hs' := List.all_eq_true.mp hb'.2 s hs
      simp only [Bool.and_eq_true] at hs'
      have hd' := List.all_eq_true.mp hs'.2 d hd
      simp only [Bool.or_eq_true, beq_iff_eq] at hd'
      exact hd'.elim Or.inl (fun hm => Or.inr (list_contains_iff_mem.mp hm))
  }

/-- Extracted Prop properties of `checkRegDefs fn = true`. -/
structure RegDefsValid (fn : CoreFunction) : Prop where
  param_ok : ∀ i p, fn.params[i]? = some p →
    p.reg < fn.numRegs ∧ fn.regDef p.reg = some (.param i) ∧ fn.regTy p.reg = p.ty
  entry_no_bparams : ∀ blk, fn.blocks[0]? = some blk → blk.params = []
  bparam_ok : ∀ b blk i bp, fn.blocks[b]? = some blk → blk.params[i]? = some bp →
    bp.reg < fn.numRegs ∧ fn.regDef bp.reg = some (.blockParam b i) ∧
    fn.regTy bp.reg = bp.ty ∧ (bp.own = .move ∨ bp.own = .borrowed)
  inst_dst_ok : ∀ b blk i inst d, fn.blocks[b]? = some blk → blk.insts[i]? = some inst →
    inst.dst = some d →
    d < fn.numRegs ∧ fn.regDef d = some (.inst ⟨b, i⟩) ∧ fn.regTy d = inst.dstTy
  def_inv_param : ∀ r, r < fn.numRegs → ∀ i, fn.regDef r = some (.param i) →
    ∃ p, fn.params[i]? = some p ∧ p.reg = r ∧ fn.regTy r = p.ty
  def_inv_bparam : ∀ r, r < fn.numRegs → ∀ b i, fn.regDef r = some (.blockParam b i) →
    ∃ blk bp, fn.blocks[b]? = some blk ∧ blk.params[i]? = some bp ∧ bp.reg = r ∧ fn.regTy r = bp.ty
  def_inv_inst : ∀ r, r < fn.numRegs → ∀ loc, fn.regDef r = some (.inst loc) →
    ∃ inst, fn.getInst? loc = some inst ∧ inst.dst = some r ∧ fn.regTy r = inst.dstTy
  copy_root_lt : ∀ r, r < fn.numRegs → fn.stripCopyAliases r < fn.numRegs
  copy_root_not_copy : ∀ r, r < fn.numRegs → fn.stepCopyAlias (fn.stripCopyAliases r) = none
  copy_self_of_none : ∀ r, r < fn.numRegs → fn.stepCopyAlias r = none → fn.stripCopyAliases r = r
  copy_step_ok : ∀ r, r < fn.numRegs → ∀ src, fn.stepCopyAlias r = some src →
    src < fn.numRegs ∧ fn.stripCopyAliases src = fn.stripCopyAliases r ∧ fn.regTy r = fn.regTy src

theorem checkRegDefs_sound {fn : CoreFunction} (h : checkRegDefs fn = true) :
    RegDefsValid fn := by
  unfold checkRegDefs at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hP, hB⟩, hInv⟩, hCopy⟩ := h
  rw [all_range_iff] at hP hB hInv hCopy
  refine {
    param_ok := fun i p hp => by
      have hi : i < fn.params.length := by
        cases hlt : decide (i < fn.params.length) with
        | true => exact of_decide_eq_true hlt
        | false =>
          have hge : fn.params.length ≤ i := Nat.le_of_not_lt (of_decide_eq_false hlt)
          rw [List.getElem?_eq_none hge] at hp; cases hp
      have h1 := hP i hi
      simp only [hp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      exact ⟨h1.1.1, h1.1.2, h1.2⟩
    entry_no_bparams := fun blk hblk => by
      have h0 : 0 < fn.blocks.length := by
        cases hlt : decide (0 < fn.blocks.length) with
        | true => exact of_decide_eq_true hlt
        | false =>
          have hge : fn.blocks.length ≤ 0 := Nat.le_of_not_lt (of_decide_eq_false hlt)
          rw [List.getElem?_eq_none hge] at hblk; cases hblk
      have h1 := hB 0 h0
      simp only [hblk, beq_self_eq_true, ite_true, Bool.and_eq_true] at h1
      exact List.isEmpty_iff.mp h1.1.1
    bparam_ok := fun b blk i bp hblk hbp => by
      have hb : b < fn.blocks.length := by
        cases hlt : decide (b < fn.blocks.length) with
        | true => exact of_decide_eq_true hlt
        | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hblk; cases hblk
      have hi : i < blk.params.length := by
        cases hlt : decide (i < blk.params.length) with
        | true => exact of_decide_eq_true hlt
        | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hbp; cases hbp
      have h1 := hB b hb
      simp only [hblk, Bool.and_eq_true] at h1
      have h2 := all_range_iff.mp h1.1.2 i hi
      simp only [hbp, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
      exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
    inst_dst_ok := fun b blk i inst d hblk hinst hdst => by
      have hb : b < fn.blocks.length := by
        cases hlt : decide (b < fn.blocks.length) with
        | true => exact of_decide_eq_true hlt
        | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hblk; cases hblk
      have hi : i < blk.insts.length := by
        cases hlt : decide (i < blk.insts.length) with
        | true => exact of_decide_eq_true hlt
        | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hinst; cases hinst
      have h1 := hB b hb
      simp only [hblk, Bool.and_eq_true] at h1
      have h2 := all_range_iff.mp h1.2 i hi
      simp only [hinst, hdst, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
      exact ⟨h2.1.1, h2.1.2, h2.2⟩
    def_inv_param := fun r hr i hdef => by
      have h1 := hInv r hr
      rw [hdef] at h1
      cases hp : fn.params[i]? with
      | none => simp [hp] at h1
      | some p =>
        simp only [hp, Bool.and_eq_true, beq_iff_eq] at h1
        exact ⟨p, rfl, h1.1, h1.2⟩
    def_inv_bparam := fun r hr b i hdef => by
      have h1 := hInv r hr
      rw [hdef] at h1
      cases hblk : fn.blocks[b]? with
      | none => simp [hblk] at h1
      | some blk =>
        simp only [hblk] at h1
        cases hbp : blk.params[i]? with
        | none => simp [hbp] at h1
        | some bp =>
          simp only [hbp, Bool.and_eq_true, beq_iff_eq] at h1
          exact ⟨blk, bp, rfl, hbp, h1.1, h1.2⟩
    def_inv_inst := fun r hr loc hdef => by
      have h1 := hInv r hr
      rw [hdef] at h1
      cases hi : fn.getInst? loc with
      | none => simp [hi] at h1
      | some inst =>
        simp only [hi, Bool.and_eq_true, beq_iff_eq] at h1
        exact ⟨inst, rfl, h1.1, h1.2⟩
    copy_root_lt := fun r hr => by
      have h1 := hCopy r hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1.1.1
    copy_root_not_copy := fun r hr => by
      have h1 := hCopy r hr
      simp only [Bool.and_eq_true] at h1
      exact Option.isNone_iff_eq_none.mp h1.1.2
    copy_self_of_none := fun r hr hnone => by
      have h1 := hCopy r hr
      simp only [Bool.and_eq_true, hnone, beq_iff_eq] at h1
      exact h1.2
    copy_step_ok := fun r hr src hsrc => by
      have h1 := hCopy r hr
      simp only [Bool.and_eq_true, hsrc, decide_eq_true_eq, beq_iff_eq] at h1
      exact ⟨h1.2.1.1, h1.2.1.2, h1.2.2⟩
  }

theorem RegDefsValid.stripCopy_idemp {fn : CoreFunction} (hv : RegDefsValid fn)
    {r : RegId} (hr : r < fn.numRegs) :
    fn.stripCopyAliases (fn.stripCopyAliases r) = fn.stripCopyAliases r :=
  hv.copy_self_of_none (fn.stripCopyAliases r) (hv.copy_root_lt r hr) (hv.copy_root_not_copy r hr)

theorem RegDefsValid.stripCopy_regTy_eq {fn : CoreFunction} (hv : RegDefsValid fn) :
    ∀ fuel r, r < fn.numRegs → fn.regTy (fn.stripCopyFuel fuel r) = fn.regTy r := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro r hr
    unfold CoreFunction.stripCopyFuel
    cases hstep : fn.stepCopyAlias r with
    | none => rfl
    | some src =>
      obtain ⟨hsrc_lt, _, hty⟩ := hv.copy_step_ok r hr src hstep
      exact (ih src hsrc_lt).trans hty.symm

theorem RegDefsValid.canon_regTy_eq {fn : CoreFunction} (hv : RegDefsValid fn)
    {r : RegId} (hr : r < fn.numRegs) :
    fn.regTy (fn.stripCopyAliases r) = fn.regTy r :=
  hv.stripCopy_regTy_eq fn.numRegs r hr

end CheckerExtraction

/-! ## 2. Root-Multiset Accounting & Formal Pigeonhole Construction (`DistinctOwningRootSlots`) -/

section RootAccounting

theorem list_sum_map_le_of_mem {α : Type} {xs : List α} {f : α → Nat} {a : α}
    (ha : a ∈ xs) : f a ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases ha
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons]
    cases List.mem_cons.mp ha with
    | inl h => subst h; omega
    | inr ht => have := ih ht; omega

theorem list_sum_map_update {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (f g : α → Nat) {a : α} (ha : a ∈ xs) (hother : ∀ x ∈ xs, x ≠ a → g x = f x) :
    (xs.map g).sum + f a = (xs.map f).sum + g a := by
  induction xs with
  | nil => cases ha
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    cases List.mem_cons.mp ha with
    | inl heq =>
      subst heq
      have hrest : t.map g = t.map f :=
        List.map_congr_left fun y hy => hother y (List.mem_cons_of_mem a hy) (fun h => hnd.1 (h ▸ hy))
      rw [hrest]; omega
    | inr hat =>
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hat)
      have hgx : g x = f x := hother x (List.mem_cons_self ..) hne
      have hrec := ih hnd.2 hat (fun y hy hne' => hother y (List.mem_cons_of_mem x hy) hne')
      omega

theorem list_sum_map_eq_zero_of_all_zero {α : Type} {xs : List α} {f : α → Nat}
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, h x (List.mem_cons_self ..), Nat.zero_add]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem regRootCount_ge_of_mem (fn : CoreFunction) (regs : RegId → Option CoreVal) (m : RegId → Nat)
    {r : RegId} {o : ObjId} (hr : r < fn.numRegs) (hcanon : fn.stripCopyAliases r = r)
    (hreg : regs r = some (.ptr o)) :
    m r ≤ regRootCount fn regs m o := by
  unfold regRootCount
  have hmem : r ∈ List.range fn.numRegs := List.mem_range.mpr hr
  have hle := list_sum_map_le_of_mem
    (f := fun x => if fn.stripCopyAliases x == x && regs x == some (.ptr o) then m x else 0) hmem
  simpa [hcanon, hreg] using hle

theorem regRootCount_incMult (fn : CoreFunction) (regs : RegId → Option CoreVal) (m : RegId → Nat)
    {r : RegId} (hr : r < fn.numRegs) (hcanon : fn.stripCopyAliases r = r) (o : ObjId) :
    regRootCount fn regs (incMult m r) o =
      regRootCount fn regs m o + (if regs r = some (.ptr o) then 1 else 0) := by
  have hupd := list_sum_map_update (List.nodup_range)
    (f := fun x => if fn.stripCopyAliases x == x && regs x == some (.ptr o) then m x else 0)
    (g := fun x => if fn.stripCopyAliases x == x && regs x == some (.ptr o) then incMult m r x else 0)
    (List.mem_range.mpr hr)
    (fun x _ hne => by simp [incMult, hne])
  change regRootCount fn regs (incMult m r) o + _ = regRootCount fn regs m o + _ at hupd
  by_cases hro : regs r = some (.ptr o)
  · have hinc_r : incMult m r r = m r + 1 := by simp [incMult]
    simp only [hcanon, hro, beq_self_eq_true, Bool.and_self, ite_true, hinc_r] at hupd ⊢
    omega
  · have hbeq : (regs r == some (.ptr o)) = false := beq_eq_false_iff_ne.mpr hro
    simp only [hcanon, hro, hbeq, beq_self_eq_true, Bool.and_false, Bool.false_eq_true, ite_false] at hupd ⊢
    omega

theorem regRootCount_decMult (fn : CoreFunction) (regs : RegId → Option CoreVal) (m : RegId → Nat)
    {r : RegId} (hr : r < fn.numRegs) (hcanon : fn.stripCopyAliases r = r) (hpos : m r ≥ 1) (o : ObjId) :
    regRootCount fn regs (decMult m r) o + (if regs r = some (.ptr o) then 1 else 0) =
      regRootCount fn regs m o := by
  have hupd := list_sum_map_update (List.nodup_range)
    (f := fun x => if fn.stripCopyAliases x == x && regs x == some (.ptr o) then m x else 0)
    (g := fun x => if fn.stripCopyAliases x == x && regs x == some (.ptr o) then decMult m r x else 0)
    (List.mem_range.mpr hr)
    (fun x _ hne => by simp [decMult, hne])
  change regRootCount fn regs (decMult m r) o + _ = regRootCount fn regs m o + _ at hupd
  by_cases hro : regs r = some (.ptr o)
  · have hdec_r : decMult m r r = m r - 1 := by simp [decMult]
    simp only [hcanon, hro, beq_self_eq_true, Bool.and_self, ite_true, hdec_r] at hupd ⊢
    omega
  · have hbeq : (regs r == some (.ptr o)) = false := beq_eq_false_iff_ne.mpr hro
    simp only [hcanon, hro, hbeq, beq_self_eq_true, Bool.and_false, Bool.false_eq_true, ite_false] at hupd ⊢
    omega

theorem regRootCount_setReg_nonCanon (fn : CoreFunction) (regs : RegId → Option CoreVal)
    (m : RegId → Nat) {dst : RegId} (hnc : fn.stripCopyAliases dst ≠ dst) (v : CoreVal) (o : ObjId) :
    regRootCount fn (setReg regs dst v) m o = regRootCount fn regs m o := by
  unfold regRootCount
  congr 1
  apply List.map_congr_left
  intro x _
  by_cases hx : x = dst
  · subst hx
    have hbf : (fn.stripCopyAliases x == x) = false := beq_eq_false_iff_ne.mpr hnc
    simp [hbf]
  · simp [setReg, hx]

theorem regRootCount_setReg_zeroMult (fn : CoreFunction) (regs : RegId → Option CoreVal)
    (m : RegId → Nat) {dst : RegId} (hdst : dst < fn.numRegs) (hcanon : fn.stripCopyAliases dst = dst)
    (hzero : m dst = 0) (v : CoreVal) (k : Nat) (o : ObjId) :
    regRootCount fn (setReg regs dst v) (setMult m dst k) o =
      regRootCount fn regs m o + (if v = .ptr o then k else 0) := by
  unfold regRootCount
  have hupd := list_sum_map_update (List.nodup_range)
    (f := fun x => if fn.stripCopyAliases x == x && regs x == some (.ptr o) then m x else 0)
    (g := fun x => if fn.stripCopyAliases x == x && setReg regs dst v x == some (.ptr o) then setMult m dst k x else 0)
    (List.mem_range.mpr hdst)
    (fun x _ hne => by simp [setReg, setMult, hne])
  have hf0 : (if fn.stripCopyAliases dst == dst && regs dst == some (.ptr o) then m dst else 0) = 0 := by
    rw [hzero]; split <;> rfl
  rw [hf0] at hupd
  by_cases hvo : v = .ptr o
  · subst hvo
    simp only [hcanon, setReg, setMult, beq_self_eq_true, ite_true, Bool.and_self] at hupd ⊢
    omega
  · have hbeq : (some v == some (.ptr o)) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hvo (Option.some.inj h))
    simp only [hcanon, setReg, setMult, beq_self_eq_true, ite_true, hbeq, Bool.and_false,
      Bool.false_eq_true, ite_false, hvo] at hupd ⊢
    omega

private theorem count_flatMap_replicate_nodup {α : Type} [DecidableEq α]
    {xs : List α} (hnd : xs.Nodup) (f : α → Nat) (o : α) :
    (xs.flatMap fun x => List.replicate (f x) x).count o = if o ∈ xs then f o else 0 := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.count_append, ih hnd.2]
    by_cases hoa : o = a
    · subst hoa
      simp [hnd.1]
    · have hne : (a == o) = false := beq_eq_false_iff_ne.mpr (Ne.symm hoa)
      simp only [List.count_replicate, hne, ite_false, Bool.false_eq_true, Nat.zero_add,
        List.mem_cons, hoa, false_or]

private theorem count_flatMap_eq_sum_count {α β : Type} [DecidableEq β]
    (xs : List α) (f : α → List β) (b : β) :
    (xs.flatMap f).count b = (xs.map fun x => (f x).count b).sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.count_append, ih, List.map_cons, List.sum_cons]

private theorem flatMap_distinct_indices {α β : Type}
    {xs : List α} {f : α → List β} {a b : α} {va vb : β}
    (hnd : xs.Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b)
    (hva : va ∈ f a) (hvb : vb ∈ f b) :
    ∃ (ia ib : Nat) (hia : ia < (xs.flatMap f).length) (hib : ib < (xs.flatMap f).length),
      ia ≠ ib ∧ (xs.flatMap f)[ia] = va ∧ (xs.flatMap f)[ib] = vb := by
  induction xs with
  | nil => cases ha
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    cases List.mem_cons.mp ha with
    | inl hxa =>
      subst hxa
      cases List.mem_cons.mp hb with
      | inl hxb => exact absurd hxb.symm hne
      | inr hbt =>
        obtain ⟨i1, hi1, hget1⟩ := List.getElem_of_mem hva
        have hvb_t : vb ∈ t.flatMap f := List.mem_flatMap.mpr ⟨b, hbt, hvb⟩
        obtain ⟨i2, hi2, hget2⟩ := List.getElem_of_mem hvb_t
        refine ⟨i1, (f a).length + i2, by rw [List.length_append]; omega,
          by rw [List.length_append]; omega, by omega, ?_, ?_⟩
        · rw [List.getElem_append_left hi1]; exact hget1
        · rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simpa [Nat.add_sub_cancel_left] using hget2
    | inr hat =>
      cases List.mem_cons.mp hb with
      | inl hxb =>
        subst hxb
        have hva_t : va ∈ t.flatMap f := List.mem_flatMap.mpr ⟨a, hat, hva⟩
        obtain ⟨i1, hi1, hget1⟩ := List.getElem_of_mem hva_t
        obtain ⟨i2, hi2, hget2⟩ := List.getElem_of_mem hvb
        refine ⟨(f b).length + i1, i2, by rw [List.length_append]; omega,
          by rw [List.length_append]; omega, by omega, ?_, ?_⟩
        · rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simpa [Nat.add_sub_cancel_left] using hget1
        · rw [List.getElem_append_left hi2]; exact hget2
      | inr hbt =>
        obtain ⟨i1, i2, hi1, hi2, hneq, hget1, hget2⟩ := ih hnd.2 hat hbt
        refine ⟨(f x).length + i1, (f x).length + i2,
          by rw [List.length_append]; omega, by rw [List.length_append]; omega, by omega, ?_, ?_⟩
        · rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simpa [Nat.add_sub_cancel_left] using hget1
        · rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simpa [Nat.add_sub_cancel_left] using hget2

/-- **Explicit Pigeonhole Bridge for `UniqueReceiverDistinctOwner` (R7 Rule 4)**:
    Under the Root Partition Invariant `∀ o, σ.roots o = extRoots o + regRootCount fn regs m o`,
    two distinct canonical owning registers (`r1 ≠ r2`, `m r1 ≥ 1`, `m r2 ≥ 1`) holding `u` and `v`
    directly construct `DistinctOwningRootSlots σ u v` (`BarrierElimination.lean` Lemma 2.4)! -/
theorem regRootCount_distinct_rootSlots {TG : TypeGraph} {fn : CoreFunction} {σ : SafeState}
    {regs : RegId → Option CoreVal} {m : RegId → Nat} {extR : ObjId → Nat}
    (hwf : WF TG σ)
    (hpart : ∀ o, σ.roots o = extR o + regRootCount fn regs m o)
    {r1 r2 : RegId} {u v : ObjId}
    (hr1 : r1 < fn.numRegs) (hr2 : r2 < fn.numRegs) (hne : r1 ≠ r2)
    (hc1 : fn.stripCopyAliases r1 = r1) (hc2 : fn.stripCopyAliases r2 = r2)
    (hreg1 : regs r1 = some (.ptr u)) (hreg2 : regs r2 = some (.ptr v))
    (hm1 : m r1 ≥ 1) (hm2 : m r2 ≥ 1) :
    DistinctOwningRootSlots σ u v := by
  let extSlots : List ObjId := σ.liveIds.flatMap fun o => List.replicate (extR o) o
  let regSlotFn : RegId → List ObjId := fun r =>
    if fn.stripCopyAliases r == r then
      match regs r with
      | some (.ptr o) => List.replicate (m r) o
      | _ => []
    else []
  let regSlots : List ObjId := (List.range fn.numRegs).flatMap regSlotFn
  let rootSlots : List ObjId := extSlots ++ regSlots
  have hcount : ∀ o, σ.roots o = rootSlots.count o := by
    intro o
    rw [hpart o]
    dsimp only [rootSlots]
    rw [List.count_append]
    have hreg_c : regSlots.count o = regRootCount fn regs m o := by
      dsimp only [regSlots, regRootCount]
      rw [count_flatMap_eq_sum_count]
      congr 1
      apply List.map_congr_left
      intro r _
      dsimp only [regSlotFn]
      by_cases hc : fn.stripCopyAliases r == r
      · simp only [hc, ite_true, Bool.true_and]
        cases hr : regs r with
        | none => simp
        | some cv =>
          cases cv with
          | ptr x =>
            simp only [List.count_replicate]
            by_cases hxo : x = o
            · subst hxo; simp
            · have h1 : (x == o) = false := beq_eq_false_iff_ne.mpr hxo
              have h2 : (some (CoreVal.ptr x) == some (CoreVal.ptr o)) = false :=
                beq_eq_false_iff_ne.mpr (fun h => hxo (by cases h; rfl))
              simp [h1, h2]
          | null => simp
          | scalar _ => simp
          | weak _ => simp
      · simp [hc]
    have hext_c : extSlots.count o = extR o := by
      dsimp only [extSlots]
      rw [count_flatMap_replicate_nodup σ.liveIds_nodup extR o]
      by_cases hlive : o ∈ σ.liveIds
      · simp [hlive]
      · simp only [hlive, ite_false]
        have h0 : σ.roots o = 0 := Classical.byContradiction fun hnz =>
          hlive (hwf.i3_root_closure o (Nat.pos_of_ne_zero hnz))
        have hpart0 := hpart o
        omega
    omega
  have hu_mem : u ∈ regSlotFn r1 := by
    dsimp only [regSlotFn]
    simp only [hc1, beq_self_eq_true, ite_true, hreg1, List.mem_replicate]
    exact ⟨by omega, trivial⟩
  have hv_mem : v ∈ regSlotFn r2 := by
    dsimp only [regSlotFn]
    simp only [hc2, beq_self_eq_true, ite_true, hreg2, List.mem_replicate]
    exact ⟨by omega, trivial⟩
  obtain ⟨i1, i2, hi1, hi2, hneq, hget1, hget2⟩ :=
    flatMap_distinct_indices List.nodup_range (List.mem_range.mpr hr1) (List.mem_range.mpr hr2) hne hu_mem hv_mem
  refine ⟨rootSlots, extSlots.length + i1, extSlots.length + i2,
    by dsimp only [rootSlots, regSlots]; rw [List.length_append]; omega,
    by dsimp only [rootSlots, regSlots]; rw [List.length_append]; omega,
    hcount, by omega, ?_, ?_⟩
  · dsimp only [rootSlots]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simpa [Nat.add_sub_cancel_left] using hget1
  · dsimp only [rootSlots]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simpa [Nat.add_sub_cancel_left] using hget2

end RootAccounting

/-! ## 3. Trace Dominance, Maximal Execution, No-Redefinition, and CFG-Path Non-Escape Soundness -/

section TraceDominance

/-- Extract step relation between consecutive states of a `CoreTrace`. -/
theorem CoreTrace.nonempty {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr) : 0 < tr.length := by
  cases ht with
  | single _ => simp
  | snoc _ _ => simp

theorem CoreTrace.step_at {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr) :
    ∀ k, (hk : k + 1 < tr.length) →
      CoreStep TG oracle em fn tr[k] tr[k + 1] := by
  induction ht with
  | single _ => intro k hk; simp at hk
  | @snoc tr0 st st' ht0 hstep ih =>
    intro k hk
    have hlen : (tr0 ++ [st, st']).length = tr0.length + 2 := by simp
    by_cases hlt : k + 1 < tr0.length + 1
    · have h0 : k < tr0.length := by omega
      have h1 : k + 1 < (tr0 ++ [st]).length := by simp; omega
      have heq1 : (tr0 ++ [st, st'])[k] = (tr0 ++ [st])[k] := by
        rw [List.getElem_append_left h0, List.getElem_append_left h0]
      have heq2 : (tr0 ++ [st, st'])[k + 1] = (tr0 ++ [st])[k + 1] := by
        by_cases hk1 : k + 1 < tr0.length
        · rw [List.getElem_append_left hk1, List.getElem_append_left hk1]
        · have hk_eq : k + 1 = tr0.length := by omega
          simp [hk_eq]
      rw [heq1, heq2]
      exact ih k h1
    · have hk_eq : k = tr0.length := by omega
      have heq1 : (tr0 ++ [st, st'])[k] = st := by simp [hk_eq]
      have heq2 : (tr0 ++ [st, st'])[k + 1] = st' := by
        have hidx : k + 1 = tr0.length + 1 := by omega
        simp [hidx]
      rw [heq1, heq2]
      exact hstep

/-- Every `CoreStep` either stays in the same block (advancing `idx` by 0 or 1, or setting `returned`)
    or jumps along a valid CFG edge `st.blk → st'.blk` from `st.idx = blk.insts.length` to `st'.idx = 0`. -/
theorem coreStep_pc_cases {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    {st st' : ExecState} (hs : CoreStep TG oracle em fn st st') :
    st.returned = none ∧
    ((st'.blk = st.blk ∧ st'.idx = st.idx) ∨
     (∃ blk inst, fn.blocks[st.blk]? = some blk ∧ blk.insts[st.idx]? = some inst ∧
        st'.blk = st.blk ∧ st'.idx = st.idx + 1 ∧ st'.returned = none) ∨
     (∃ blk, fn.blocks[st.blk]? = some blk ∧ st.idx = blk.insts.length ∧
        st'.blk ∈ fn.blockSuccs st.blk ∧ st'.idx = 0 ∧ st'.returned = none)) := by
  cases hs with
  | alloc hret hblk hinst _ _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | copy hret hblk hinst _ _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | move hret hblk hinst _ _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | borrow hret hblk hinst _ _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | retain hret hblk hinst _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | release hret hblk hinst _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | fieldStorePtr hret hblk hinst _ _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | fieldStoreNull hret hblk hinst _ _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | fieldLoadPtr hret hblk hinst _ _ _ _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | fieldLoadNull hret hblk hinst _ _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | borrowFieldLoadPtr hret hblk hinst _ _ _ _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | borrowFieldLoadNull hret hblk hinst _ _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | clearSlotPtr hret hblk hinst _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | clearSlotNull hret hblk hinst _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | weakDowngradePtr hret hblk hinst _ _ _ _ _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | weakUpgrade hret hblk hinst _ _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | weakRelease hret hblk hinst _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | scalarOp hret hblk hinst _ _ _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | zeroInit hret hblk hinst _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | call hret hblk hinst _ _ _ _ =>
    exact ⟨hret, Or.inr (Or.inl ⟨_, _, hblk, hinst, rfl, rfl, hret⟩)⟩
  | jump hret hblk hend hterm _ _ =>
    exact ⟨hret, Or.inr (Or.inr ⟨_, hblk, hend, by simp [CoreFunction.blockSuccs, hblk, hterm, CoreFunction.termSuccs], rfl, hret⟩)⟩
  | condBranch hret hblk hend hterm _ _ _ =>
    refine ⟨hret, Or.inr (Or.inr ⟨_, hblk, hend, ?_, rfl, hret⟩)⟩
    simp only [CoreFunction.blockSuccs, hblk, hterm, CoreFunction.termSuccs, List.mem_cons, List.not_mem_nil, or_false]
    split <;> simp
  | ret hret _ _ _ _ =>
    exact ⟨hret, Or.inl ⟨rfl, rfl⟩⟩
  | minorGC _ hret =>
    exact ⟨hret, Or.inl ⟨rfl, rfl⟩⟩
  | majorGC _ hret =>
    exact ⟨hret, Or.inl ⟨rfl, rfl⟩⟩

/-- **Dominance Trace Soundness (`dominators_trace_visited`)**:
    Along any trace starting at entry `(blk = 0, idx = 0)`, every block `d ∈ fn.dom tr[k].blk`
    was visited at some step `j ≤ k` (and `tr[k].blk < fn.blocks.length`). -/
theorem dominators_trace_visited {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hdom : DomValid fn) {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinit : (tr[0]'(ht.nonempty)).blk = 0) :
    ∀ k (hk : k < tr.length),
      tr[k].blk < fn.blocks.length ∧
      ∀ d ∈ fn.dom tr[k].blk, ∃ j, ∃ (hj : j ≤ k), (tr[j]'(Nat.lt_of_le_of_lt hj hk)).blk = d := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨by rw [hinit]; exact hdom.nonempty, fun d hd => ?_⟩
    rw [hinit] at hd
    have hd0 : d = 0 := hdom.dom0_only d hd
    exact ⟨0, Nat.le_refl 0, by rw [hinit, hd0]⟩
  | succ k ih =>
    intro hk
    have hk0 : k < tr.length := Nat.lt_of_succ_lt hk
    obtain ⟨hblk_k, hdom_k⟩ := ih hk0
    have hstep := ht.step_at k hk
    obtain ⟨_, hcases⟩ := coreStep_pc_cases hstep
    rcases hcases with ⟨hbe, _⟩ | ⟨_, _, _, _, hbe, _, _⟩ | ⟨_, _, _, hsucc, _, _⟩
    · refine ⟨hbe ▸ hblk_k, fun d hd => ?_⟩
      rw [hbe] at hd
      obtain ⟨j, hj, hjb⟩ := hdom_k d hd
      exact ⟨j, Nat.le_succ_of_le hj, hjb⟩
    · refine ⟨hbe ▸ hblk_k, fun d hd => ?_⟩
      rw [hbe] at hd
      obtain ⟨j, hj, hjb⟩ := hdom_k d hd
      exact ⟨j, Nat.le_succ_of_le hj, hjb⟩
    · refine ⟨hdom.succ_lt _ hblk_k _ hsucc, fun d hd => ?_⟩
      rcases hdom.dom_edge _ hblk_k _ hsucc d hd with rfl | hdk
      · exact ⟨k + 1, Nat.le_refl _, rfl⟩
      · obtain ⟨j, hj, hjb⟩ := hdom_k d hdk
        exact ⟨j, Nat.le_succ_of_le hj, hjb⟩

/-- Predicate: step `k` of `tr` executes instruction at `loc` (advancing `idx` from `loc.index` to `loc.index + 1`). -/
def ExecutesInstAt (tr : List ExecState) (loc : InstLoc) (k : Nat) : Prop :=
  ∃ (hk : k + 1 < tr.length),
    tr[k].blk = loc.block ∧ tr[k].idx = loc.index ∧
    tr[k + 1].blk = loc.block ∧ tr[k + 1].idx = loc.index + 1

/-- Finite Nat maximum lemma: any nonempty predicate on `{0, ..., bound - 1}` has a maximal witness. -/
theorem exists_max_below {P : Nat → Prop} :
    ∀ bound, (∃ k < bound, P k) → ∃ m < bound, P m ∧ ∀ j, m < j → j < bound → ¬ P j := by
  intro bound
  induction bound with
  | zero => rintro ⟨k, hk, _⟩; omega
  | succ b ih =>
    intro hex
    by_cases hb : P b
    · exact ⟨b, Nat.lt_succ_self b, hb, fun j h1 h2 => by omega⟩
    · obtain ⟨k, hk, hpk⟩ := hex
      have hk' : k < b := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hlt
        · exact absurd hpk hb
      obtain ⟨m, hm, hpm, hmax⟩ := ih ⟨k, hk', hpk⟩
      refine ⟨m, Nat.lt_succ_of_lt hm, hpm, fun j hmj hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hmax j hmj hlt
      · exact hb

/-- Walking backward inside a single block visit: if `tr[k_end]` has `blk = b` and `idx = endIdx`
    with `targetIdx < endIdx`, and `tr[0].idx = 0`, then some step `k < k_end` executes `(b, targetIdx)`
    within the same continuous block stay (all states `j ∈ [k, k_end]` have `blk = b` and `idx ≥ targetIdx`). -/
theorem exists_exec_in_block_visit {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitIdx : (tr[0]'(ht.nonempty)).idx = 0) :
    ∀ k_end (hk : k_end < tr.length) (b targetIdx : Nat),
      tr[k_end].blk = b → targetIdx < tr[k_end].idx →
      ∃ k, k < k_end ∧ ExecutesInstAt tr ⟨b, targetIdx⟩ k ∧
        ∀ j (hj : j ≤ k_end), k < j →
          (tr[j]'(Nat.lt_of_le_of_lt hj hk)).blk = b ∧
          targetIdx < (tr[j]'(Nat.lt_of_le_of_lt hj hk)).idx := by
  intro k_end
  induction k_end with
  | zero => intro _ _ _ _ hlt; omega
  | succ k ih =>
    intro hk b targetIdx hblk hlt
    have hk0 : k < tr.length := Nat.lt_of_succ_lt hk
    have hstep := ht.step_at k hk
    obtain ⟨_, hcases⟩ := coreStep_pc_cases hstep
    rcases hcases with ⟨hbe, hie⟩ | ⟨_, _, _, _, hbe, hie, _⟩ | ⟨_, _, _, _, hie, _⟩
    · -- Same block, same idx (GC / ret)
      obtain ⟨k0, hk0_lt, hexec, hstay⟩ := ih hk0 b targetIdx (hbe.symm.trans hblk) (hie ▸ hlt)
      refine ⟨k0, Nat.lt_succ_of_lt hk0_lt, hexec, fun j hj hkj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_of_le_of_lt hj (Nat.lt_succ_self _)) with hjl | rfl
      · exact hstay j (Nat.le_of_lt_succ hjl) hkj
      · exact ⟨hblk, hlt⟩
    · -- Instruction step: `idx` increased by 1 inside block `b`
      have hblk_k : tr[k].blk = b := hbe.symm.trans hblk
      by_cases heq : tr[k].idx = targetIdx
      · refine ⟨k, Nat.lt_succ_self k, ⟨hk, hblk_k, heq, hblk, by dsimp only; omega⟩, fun j hj hkj => ?_⟩
        have hjk : j = k + 1 := by omega
        subst hjk
        exact ⟨hblk, hlt⟩
      · have hlt_k : targetIdx < tr[k].idx := by omega
        obtain ⟨k0, hk0_lt, hexec, hstay⟩ := ih hk0 b targetIdx hblk_k hlt_k
        refine ⟨k0, Nat.lt_succ_of_lt hk0_lt, hexec, fun j hj hkj => ?_⟩
        rcases Nat.lt_or_eq_of_le hj with hjl | rfl
        · exact hstay j (Nat.le_of_lt_succ hjl) hkj
        · exact ⟨hblk, hlt⟩
    · -- Jump step: `tr[k+1].idx = 0`, contradicting `targetIdx < tr[k+1].idx`!
      omega

/-- **Maximal Execution Theorem for Strictly Dominating Instructions (`strictlyDominates_last_exec`)**:
    Whenever `fn.strictlyDominates d s = true` (with `d` a valid instruction in `fn`) and `tr[k_s]`
    is at `(s.block, s.index)`, there exists a **maximal** step index `k_d < k_s` executing `d`
    such that NO step `j ∈ (k_d, k_s)` executes `d`. -/
private theorem list_getElem_eq_of_eq {α : Type} {l : List α} {a b : Nat}
    (ha : a < l.length) (hb : b < l.length) (h : a = b) : l[a] = l[b] := by
  subst h; rfl

theorem strictlyDominates_last_exec {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hdom : DomValid fn) {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0)
    (hinitI : (tr[0]'(ht.nonempty)).idx = 0)
    {d s : InstLoc} {blkD : Block}
    (hblkD : fn.blocks[d.block]? = some blkD) (hd_lt : d.index < blkD.insts.length)
    (hsdom : fn.strictlyDominates d s = true)
    {k_s : Nat} (hks : k_s < tr.length)
    (hks_blk : tr[k_s].blk = s.block) (hks_idx : tr[k_s].idx = s.index) :
    ∃ k_d < k_s, ExecutesInstAt tr d k_d ∧ ∀ j, k_d < j → j < k_s → ¬ ExecutesInstAt tr d j := by
  apply exists_max_below k_s
  unfold CoreFunction.strictlyDominates at hsdom
  by_cases hsame : d.block = s.block
  · simp only [hsame, beq_self_eq_true, ite_true, decide_eq_true_eq] at hsdom
    obtain ⟨k0, hk0, hex, _⟩ :=
      exists_exec_in_block_visit ht hinitI k_s hks s.block d.index hks_blk (hks_idx ▸ hsdom)
    exact ⟨k0, hk0, by cases d; simp only at hsame; subst hsame; exact hex⟩
  · have hbf : (d.block == s.block) = false := beq_eq_false_iff_ne.mpr hsame
    simp only [hbf, Bool.false_eq_true, ite_false] at hsdom
    have hd_mem : d.block ∈ fn.dom tr[k_s].blk := hks_blk ▸ list_contains_iff_mem.mp hsdom
    obtain ⟨j0, hj0, hjb0⟩ := (dominators_trace_visited hdom ht hinitB k_s hks).2 d.block hd_mem
    have hj0_lt : j0 < k_s := by
      rcases Nat.lt_or_eq_of_le hj0 with hlt | rfl
      · exact hlt
      · exact absurd (hjb0.symm.trans hks_blk) hsame
    -- Pick the maximal index `j_last < k_s` where `tr[j_last].blk = d.block`!
    obtain ⟨j_last, hj_last_lt, hj_last_blk, hj_last_max⟩ :=
      exists_max_below k_s (P := fun j => ∃ (hj : j < tr.length), tr[j].blk = d.block)
        ⟨j0, hj0_lt, Nat.lt_of_lt_of_le hj0_lt (Nat.le_of_lt hks), hjb0⟩
    have hj_succ_lt : j_last + 1 < tr.length := Nat.lt_of_le_of_lt hj_last_lt hks
    have hj_succ_ne : tr[j_last + 1].blk ≠ d.block := by
      intro heq
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj_last_lt) with hlt | heq_ks
      · exact hj_last_max (j_last + 1) (Nat.lt_succ_self _) hlt ⟨hj_succ_lt, heq⟩
      · have hidx_eq : tr[j_last + 1].blk = tr[k_s].blk :=
          congrArg ExecState.blk (list_getElem_eq_of_eq hj_succ_lt hks heq_ks)
        exact hsame (heq.symm.trans (hidx_eq.trans hks_blk))
    -- Step `j_last → j_last + 1` leaves `d.block`, so `tr[j_last].idx = blkD.insts.length > d.index`!
    have hstep := ht.step_at j_last hj_succ_lt
    obtain ⟨_, hcases⟩ := coreStep_pc_cases hstep
    rcases hcases with ⟨hbe, _⟩ | ⟨_, _, _, _, hbe, _, _⟩ | ⟨blk', hblk', hend', _, _, _⟩
    · exact absurd (hbe.trans hj_last_blk.2) hj_succ_ne
    · exact absurd (hbe.trans hj_last_blk.2) hj_succ_ne
    · rw [hj_last_blk.2, hblkD] at hblk'; cases hblk'
      obtain ⟨k0, hk0_lt, hex, _⟩ :=
        exists_exec_in_block_visit ht hinitI j_last hj_last_blk.1 d.block d.index hj_last_blk.2 (hend' ▸ hd_lt)
      exact ⟨k0, Nat.lt_trans hk0_lt hj_last_lt, hex⟩

/-- Helper: walking forward inside a block `b` from `idx ≤ idxD` (where `idxD < blk.insts.length`)
    without executing `(b, idxD)` can NEVER reach `idx > idxD` nor leave block `b`! -/
theorem cannot_pass_idx_without_exec {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    {b idxD : Nat} (hidx_lt : ∀ blk, fn.blocks[b]? = some blk → idxD < blk.insts.length)
    {k1 k2 : Nat} (hk2 : k2 < tr.length) (hle : k1 ≤ k2)
    (hb1 : (tr[k1]'(Nat.lt_of_le_of_lt hle hk2)).blk = b)
    (hi1 : (tr[k1]'(Nat.lt_of_le_of_lt hle hk2)).idx ≤ idxD)
    (hno : ∀ j, k1 ≤ j → j < k2 → ¬ ExecutesInstAt tr ⟨b, idxD⟩ j) :
    tr[k2].blk = b ∧ tr[k2].idx ≤ idxD := by
  induction k2 with
  | zero =>
    have hk10 : k1 = 0 := by omega
    subst hk10; exact ⟨hb1, hi1⟩
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · have hk_le : k1 ≤ k := Nat.le_of_lt_succ hlt
      have hk_lt : k < tr.length := Nat.lt_of_succ_lt hk2
      obtain ⟨hbk, hik⟩ := ih hk_lt hk_le hb1 hi1 (fun j h1 h2 => hno j h1 (Nat.lt_succ_of_lt h2))
      have hstep := ht.step_at k hk2
      obtain ⟨_, hcases⟩ := coreStep_pc_cases hstep
      rcases hcases with ⟨hbe, hie⟩ | ⟨_, _, _, _, hbe, hie, _⟩ | ⟨blk, hblk, hend, _, _, _⟩
      · exact ⟨hbe.trans hbk, hie ▸ hik⟩
      · by_cases heq : tr[k].idx = idxD
        · exfalso
          exact hno k hk_le (Nat.lt_succ_self k) ⟨hk2, hbk, heq, hbe.trans hbk, by dsimp only; omega⟩
        · exact ⟨hbe.trans hbk, by omega⟩
      · exfalso
        rw [hbk] at hblk
        have hlt_len := hidx_lt blk hblk
        omega
    · exact ⟨hb1, hi1⟩

/-- Finite Nat minimum lemma: any nonempty predicate on `{k1, ..., k2}` has a minimal witness. -/
theorem exists_min_in_range {P : Nat → Prop} :
    ∀ k1 k2, (∃ k, k1 ≤ k ∧ k ≤ k2 ∧ P k) →
      ∃ m, k1 ≤ m ∧ m ≤ k2 ∧ P m ∧ ∀ j, k1 ≤ j → j < m → ¬ P j := by
  intro k1 k2
  induction k2 with
  | zero =>
    rintro ⟨k, h1, h2, hpk⟩
    have hk0 : k = 0 := by omega
    have hk10 : k1 = 0 := by omega
    subst hk0; subst hk10
    exact ⟨0, Nat.le_refl 0, Nat.le_refl 0, hpk, fun _ _ hlt => by omega⟩
  | succ b ih =>
    rintro ⟨k, h1, h2, hpk⟩
    by_cases hex : ∃ k', k1 ≤ k' ∧ k' ≤ b ∧ P k'
    · obtain ⟨m, hm1, hm2, hpm, hmin⟩ := ih hex
      exact ⟨m, hm1, Nat.le_succ_of_le hm2, hpm, hmin⟩
    · have hk_eq : k = b + 1 := by
        rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
        · exact absurd ⟨k, h1, Nat.le_of_lt_succ hlt, hpk⟩ hex
        · rfl
      subst hk_eq
      refine ⟨b + 1, h1, Nat.le_refl _, hpk, fun j hj1 hj2 hpj => ?_⟩
      exact hex ⟨j, hj1, Nat.le_of_lt_succ hj2, hpj⟩

/-- Predicate: step `k` of `tr` is a CFG jump/branch (`Jump` or `CondBranch`) from `tr[k].blk` to `tr[k+1].blk`. -/
def IsJumpStep (fn : CoreFunction) (tr : List ExecState) (k : Nat) : Prop :=
  ∃ (hk : k + 1 < tr.length) (blk : Block),
    fn.blocks[tr[k].blk]? = some blk ∧
    tr[k].idx = blk.insts.length ∧
    tr[k + 1].blk ∈ fn.blockSuccs tr[k].blk ∧
    tr[k + 1].idx = 0

/-- Helper: if no step in `[k1, k2)` is a jump step, then block stays constant and `idx` is
    monotonically non-decreasing (`idx' = idx` or `idx' = idx + 1`). -/
theorem no_jump_stay_mono {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    {k1 k2 : Nat} (hk2 : k2 < tr.length) (hle : k1 ≤ k2)
    (hnoJ : ∀ j, k1 ≤ j → j < k2 → ¬ IsJumpStep fn tr j) :
    (tr[k2].blk = (tr[k1]'(Nat.lt_of_le_of_lt hle hk2)).blk) ∧
    ((tr[k1]'(Nat.lt_of_le_of_lt hle hk2)).idx ≤ tr[k2].idx) := by
  induction k2 with
  | zero =>
    have : k1 = 0 := by omega
    subst this; exact ⟨rfl, Nat.le_refl _⟩
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · have hk_le : k1 ≤ k := Nat.le_of_lt_succ hlt
      have hk_lt : k < tr.length := Nat.lt_of_succ_lt hk2
      obtain ⟨hbk, hik⟩ := ih hk_lt hk_le (fun j h1 h2 => hnoJ j h1 (Nat.lt_succ_of_lt h2))
      have hstep := ht.step_at k hk2
      obtain ⟨_, hcases⟩ := coreStep_pc_cases hstep
      rcases hcases with ⟨hbe, hie⟩ | ⟨_, _, _, _, hbe, hie, _⟩ | ⟨blk, hblk, hend, hsucc, hi0, _⟩
      · exact ⟨hbe.trans hbk, hie ▸ hik⟩
      · exact ⟨hbe.trans hbk, by omega⟩
      · exfalso; exact hnoJ k hk_le (Nat.lt_succ_self k) ⟨hk2, blk, hblk, hend, hsucc, hi0⟩
    · exact ⟨rfl, Nat.le_refl _⟩

def optStartBlock : Option InstLoc → BlockId
  | some d => d.block
  | none => 0

def optStartIdx : Option InstLoc → Nat
  | some d => d.index + 1
  | none => 0

/-- **No-Revisit Partition Theorem (`after_start_partition`)**:
    Given `k_start ≤ k_s` from either maximal execution `k_d` of `d` (`start = some d`, `k_start = k_d + 1`)
    or function entry (`start = none`, `k_start = 0`), proves the exact block-stay & no-revisit
    decomposition matching `valueUnescapedBetween` (`low.rs:6550-6628`). -/
theorem after_start_partition {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hdom : DomValid fn) {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0)
    {start : Option InstLoc} {k_start k_s : Nat} (hks : k_s < tr.length) (hle : k_start ≤ k_s)
    (hstart_ok : match start with
      | some d =>
        (∀ blk, fn.blocks[d.block]? = some blk → d.index < blk.insts.length) ∧
        (tr[k_start]'(Nat.lt_of_le_of_lt hle hks)).blk = d.block ∧
        (tr[k_start]'(Nat.lt_of_le_of_lt hle hks)).idx = d.index + 1 ∧
        (∀ j, k_start ≤ j → j < k_s → ¬ ExecutesInstAt tr d j)
      | none =>
        k_start = 0 ∧
        (tr[0]'(ht.nonempty)).blk = 0 ∧
        (tr[0]'(ht.nonempty)).idx = 0) :
    let sb := optStartBlock start
    let startIdx := optStartIdx start
    let eb := tr[k_s].blk
    let endIdx := tr[k_s].idx
    (sb = eb → startIdx ≤ endIdx →
      (∀ j, k_start ≤ j → j < k_s → ¬ IsJumpStep fn tr j) ∧
      (∀ j, k_start ≤ j → (hj : j ≤ k_s) →
        (tr[j]'(Nat.lt_of_le_of_lt hj hks)).blk = sb ∧
        startIdx ≤ (tr[j]'(Nat.lt_of_le_of_lt hj hks)).idx ∧
        (tr[j]'(Nat.lt_of_le_of_lt hj hks)).idx ≤ endIdx)) ∧
    (sb ≠ eb →
      ∃ k_exit, ∃ (_hkx1 : k_start ≤ k_exit) (hkx2 : k_exit < k_s),
        IsJumpStep fn tr k_exit ∧
        (∀ j, k_start ≤ j → j < k_exit → ¬ IsJumpStep fn tr j) ∧
        (∀ j, k_start ≤ j → (hj : j ≤ k_exit) →
          (tr[j]'(Nat.lt_of_le_of_lt (Nat.le_trans hj (Nat.le_of_lt hkx2)) hks)).blk = sb ∧
          startIdx ≤ (tr[j]'(Nat.lt_of_le_of_lt (Nat.le_trans hj (Nat.le_of_lt hkx2)) hks)).idx) ∧
        (∀ j, k_exit < j → (hj : j ≤ k_s) →
          (tr[j]'(Nat.lt_of_le_of_lt hj hks)).blk ≠ sb)) := by
  intro sb startIdx eb endIdx
  have hks_blk_start : (tr[k_start]'(Nat.lt_of_le_of_lt hle hks)).blk = sb ∧
      (tr[k_start]'(Nat.lt_of_le_of_lt hle hks)).idx = startIdx := by
    cases start with
    | none => obtain ⟨rfl, h0b, h0i⟩ := hstart_ok; exact ⟨h0b, h0i⟩
    | some d => obtain ⟨_, hdb, hdi, _⟩ := hstart_ok; exact ⟨hdb, hdi⟩
  have hno_jump_into_sb : ∀ j, k_start ≤ j → (hj : j < k_s) →
      IsJumpStep fn tr j → (tr[j + 1]'(Nat.lt_of_le_of_lt hj hks)).blk = sb →
      (sb = eb → startIdx ≤ endIdx → False) ∧ (sb ≠ eb → False) := by
    intro j hj1 hj2 ⟨hkj, blk, _, _, hsucc, hi0⟩ hjb
    cases start with
    | none =>
      have hblt := (dominators_trace_visited hdom ht hinitB j (Nat.lt_trans hj2 hks)).1
      have hjb0 : (tr[j + 1]'(Nat.lt_of_le_of_lt hj2 hks)).blk = 0 := hjb
      have h0mem : 0 ∈ fn.blockSuccs tr[j].blk := by rw [← hjb0]; exact hsucc
      exact ⟨fun _ _ => hdom.entry_no_pred _ hblt h0mem, fun _ => hdom.entry_no_pred _ hblt h0mem⟩
    | some d =>
      obtain ⟨hd_lt, _, _, hno⟩ := hstart_ok
      have hreach := cannot_pass_idx_without_exec ht hd_lt hks (Nat.succ_le_of_lt hj2) hjb
        (by rw [hi0]; exact Nat.zero_le _)
        (fun t ht1 ht2 => hno t (by omega) ht2)
      exact ⟨fun hsame hle_end => by omega, fun hne => hne hreach.1.symm⟩
  constructor
  · intro hsame hle_end
    have hnoJ_all : ∀ j, k_start ≤ j → j < k_s → ¬ IsJumpStep fn tr j := by
      intro j hj1 hj2 hJ
      have hjs_lt : j + 1 < tr.length := Nat.lt_of_le_of_lt hj2 hks
      by_cases hjb : tr[j + 1].blk = sb
      · exact (hno_jump_into_sb j hj1 hj2 hJ hjb).1 hsame hle_end
      · obtain ⟨m, hm1, hm2, hmb, hmin⟩ :=
          exists_min_in_range (j + 1) k_s (P := fun x => ∃ (hx : x < tr.length), tr[x].blk = sb)
            ⟨k_s, Nat.succ_le_of_lt hj2, Nat.le_refl _, hks, hsame.symm⟩
        have hm_gt : j + 1 < m := by
          rcases Nat.lt_or_eq_of_le hm1 with hlt | heq
          · exact hlt
          · subst heq; exact absurd hmb.2 hjb
        let p := m - 1
        have hp_succ : p + 1 = m := by omega
        have hp_lt : p < k_s := by omega
        have hp_ge : k_start ≤ p := by omega
        have hpb_ne : (tr[p]'(Nat.lt_trans hp_lt hks)).blk ≠ sb := fun hpb =>
          hmin p (by omega) (by omega) ⟨Nat.lt_trans hp_lt hks, hpb⟩
        have hstep := ht.step_at p (Nat.lt_of_le_of_lt hp_lt hks)
        obtain ⟨_, hcases⟩ := coreStep_pc_cases hstep
        rcases hcases with ⟨hbe, _⟩ | ⟨_, _, _, _, hbe, _, _⟩ | ⟨blk, hblk, hend, hsucc, hi0, _⟩
        · exact hpb_ne (hbe.symm.trans (by simpa [hp_succ] using hmb.2))
        · exact hpb_ne (hbe.symm.trans (by simpa [hp_succ] using hmb.2))
        · exact (hno_jump_into_sb p hp_ge hp_lt ⟨Nat.lt_of_le_of_lt hp_lt hks, blk, hblk, hend, hsucc, hi0⟩
            (by simpa [hp_succ] using hmb.2)).1 hsame hle_end
    refine ⟨hnoJ_all, fun j hj1 hj2 => ?_⟩
    have h1 := no_jump_stay_mono ht (Nat.lt_of_le_of_lt hj2 hks) hj1
      (fun t ht1 ht2 => hnoJ_all t ht1 (Nat.lt_of_lt_of_le ht2 hj2))
    have h2 := no_jump_stay_mono ht hks hj2
      (fun t ht1 ht2 => hnoJ_all t (Nat.le_trans hj1 ht1) ht2)
    exact ⟨h1.1.trans hks_blk_start.1, hks_blk_start.2 ▸ h1.2, h2.2⟩
  · intro hne
    obtain ⟨m, hm1, hm2, hmb, hmin⟩ :=
      exists_min_in_range k_start k_s (P := fun x => ∃ (hx : x < tr.length), tr[x].blk ≠ sb)
        ⟨k_s, hle, Nat.le_refl _, hks, Ne.symm hne⟩
    have hm_gt : k_start < m := by
      rcases Nat.lt_or_eq_of_le hm1 with hlt | heq
      · exact hlt
      · subst heq; exact absurd hks_blk_start.1 hmb.2
    let k_exit := m - 1
    have hkx_succ : k_exit + 1 = m := by omega
    have hkx1 : k_start ≤ k_exit := by omega
    have hkx2 : k_exit < k_s := by omega
    have hkx_sb : (tr[k_exit]'(Nat.lt_trans hkx2 hks)).blk = sb :=
      Classical.byContradiction fun hnot => hmin k_exit hkx1 (by omega) ⟨Nat.lt_trans hkx2 hks, hnot⟩
    have hkx_jump : IsJumpStep fn tr k_exit := by
      have hstep := ht.step_at k_exit (Nat.lt_of_le_of_lt hkx2 hks)
      obtain ⟨_, hcases⟩ := coreStep_pc_cases hstep
      rcases hcases with ⟨hbe, _⟩ | ⟨_, _, _, _, hbe, _, _⟩ | ⟨blk, hblk, hend, hsucc, hi0, _⟩
      · exact absurd (hbe.trans hkx_sb) (by simpa [hkx_succ] using hmb.2)
      · exact absurd (hbe.trans hkx_sb) (by simpa [hkx_succ] using hmb.2)
      · exact ⟨Nat.lt_of_le_of_lt hkx2 hks, blk, hblk, hend, hsucc, hi0⟩
    have hnoJ_pre : ∀ j, k_start ≤ j → j < k_exit → ¬ IsJumpStep fn tr j := by
      intro j hj1 hj2 hJ
      have hjs_sb : (tr[j + 1]'(Nat.lt_of_le_of_lt (Nat.lt_trans hj2 hkx2) hks)).blk = sb :=
        Classical.byContradiction fun hnot =>
          hmin (j + 1) (by omega) (by omega) ⟨Nat.lt_of_le_of_lt (Nat.lt_trans hj2 hkx2) hks, hnot⟩
      exact (hno_jump_into_sb j hj1 (Nat.lt_trans hj2 hkx2) hJ hjs_sb).2 hne
    have hno_revisit : ∀ j, k_exit < j → (hj : j ≤ k_s) →
        (tr[j]'(Nat.lt_of_le_of_lt hj hks)).blk ≠ sb := by
      intro j hj1 hj2 hjsb
      obtain ⟨m2, hm2_1, hm2_2, hm2b, hmin2⟩ :=
        exists_min_in_range (k_exit + 1) k_s (P := fun x => ∃ (hx : x < tr.length), tr[x].blk = sb)
          ⟨j, hj1, hj2, Nat.lt_of_le_of_lt hj2 hks, hjsb⟩
      have hm2_gt : k_exit + 1 < m2 := by
        rcases Nat.lt_or_eq_of_le hm2_1 with hlt | heq
        · exact hlt
        · subst heq; exact absurd hm2b.2 (by simpa [hkx_succ] using hmb.2)
      let p := m2 - 1
      have hp_succ : p + 1 = m2 := by omega
      have hp_lt : p < k_s := by omega
      have hp_ge : k_start ≤ p := by omega
      have hpb_ne : (tr[p]'(Nat.lt_trans hp_lt hks)).blk ≠ sb := fun hpb =>
        hmin2 p (by omega) (by omega) ⟨Nat.lt_trans hp_lt hks, hpb⟩
      have hstep := ht.step_at p (Nat.lt_of_le_of_lt hp_lt hks)
      obtain ⟨_, hcases⟩ := coreStep_pc_cases hstep
      rcases hcases with ⟨hbe, _⟩ | ⟨_, _, _, _, hbe, _, _⟩ | ⟨blk, hblk, hend, hsucc, hi0, _⟩
      · exact hpb_ne (hbe.symm.trans (by simpa [hp_succ] using hm2b.2))
      · exact hpb_ne (hbe.symm.trans (by simpa [hp_succ] using hm2b.2))
      · exact (hno_jump_into_sb p hp_ge hp_lt ⟨Nat.lt_of_le_of_lt hp_lt hks, blk, hblk, hend, hsucc, hi0⟩
          (by simpa [hp_succ] using hm2b.2)).2 hne
    refine ⟨k_exit, hkx1, hkx2, hkx_jump, hnoJ_pre, fun j hj1 hj2 => ?_, hno_revisit⟩
    have hm := no_jump_stay_mono ht (Nat.lt_of_le_of_lt (Nat.le_trans hj2 (Nat.le_of_lt hkx2)) hks) hj1
      (fun t ht1 ht2 => hnoJ_pre t ht1 (Nat.lt_of_lt_of_le ht2 hj2))
    exact ⟨hm.1.trans hks_blk_start.1, hks_blk_start.2 ▸ hm.2⟩

private theorem valueUnescapedBetween_unfold (fn : CoreFunction) (root : RegId)
    (start : Option InstLoc) (endLoc : InstLoc) (allowWrite : Bool) :
    valueUnescapedBetween fn root start endLoc allowWrite =
      (let sb := optStartBlock start
       let startIdx := optStartIdx start
       let eb := endLoc.block
       let endIdx := endLoc.index
       let n := fn.blocks.length
       let instEsc := fun inst => fn.instMayEscape root inst allowWrite
       if sb == eb then
         match fn.blocks[sb]? with
         | none => false
         | some blk =>
           if startIdx ≤ endIdx && endIdx ≤ blk.insts.length then
             ((List.range (endIdx - startIdx)).all fun off =>
               match blk.insts[startIdx + off]? with
               | some inst => !instEsc inst
               | none => false)
           else false
       else
         let fwdAdj : BlockId → List BlockId := fun b =>
           (fn.blockSuccs b).filter (fun s => s != sb && s < n)
         let bwdAdj : BlockId → List BlockId := fun b =>
           (List.range n).filter (fun p => p != sb && (fn.blockSuccs p).contains b)
         let initFwd := fwdAdj sb
         let initBwd := bwdAdj eb
         let forward := iterateClosure fwdAdj n initFwd
         let backward := iterateClosure bwdAdj n initBwd
         let closedOk :=
           initFwd.all (fun x => forward.contains x) &&
           initBwd.all (fun x => backward.contains x) &&
           isClosedUnder fwdAdj forward &&
           isClosedUnder bwdAdj backward
         let between := (List.range n).filter (fun b =>
           b != eb && forward.contains b && backward.contains b)
         let ebLoops := backward.contains eb
         let sbTailOk :=
           match fn.blocks[sb]? with
           | none => false
           | some blk =>
             if startIdx ≤ blk.insts.length then
               (List.range (blk.insts.length - startIdx)).all fun off =>
                 match blk.insts[startIdx + off]? with
                 | some inst => !instEsc inst
                 | none => false
             else false
         let betweenOk := between.all fun b =>
           match fn.blocks[b]? with
           | none => false
           | some blk => blk.insts.all (fun inst => !instEsc inst)
         let ebHeadOk :=
           match fn.blocks[eb]? with
           | none => false
           | some blk =>
             let limit := if ebLoops then blk.insts.length else endIdx
             if limit ≤ blk.insts.length then
               (List.range limit).all fun i =>
                 match blk.insts[i]? with
                 | some inst => !instEsc inst
                 | none => false
             else false
         let phiArgsOk :=
           let activePreds := sb :: (between ++ (if ebLoops then [eb] else []))
           let activeTargets := eb :: between
           activePreds.all fun pred =>
             (fn.blockEdges pred).all fun (tgt, args) =>
               if activeTargets.contains tgt then
                 args.all (fun arg => !fn.opInAliases root arg)
               else true
         closedOk && sbTailOk && betweenOk && ebHeadOk && phiArgsOk) := by
  cases start <;> rfl

/-- **CFG-Path Non-Escape Soundness (`unescaped_between_trace_sound`)**:
    If `valueUnescapedBetween fn root start ⟨tr[k_s].blk, tr[k_s].idx⟩ allowWrite = true`, then
    for EVERY step `j ∈ [k_start, k_s)`:
    1. If step `j` executes an instruction `inst`, then `fn.instMayEscape root inst allowWrite = false`.
    2. If step `j` is a jump/branch `(tr[j].blk → tr[j+1].blk)` carrying block args `args`, then
       NO `arg ∈ args` satisfies `fn.opInAliases root arg = true`! -/
theorem unescaped_between_trace_sound {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hdom : DomValid fn) {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0)
    {root : RegId} {start : Option InstLoc} {allowWrite : Bool}
    {k_start k_s : Nat} (hks : k_s < tr.length) (hle : k_start ≤ k_s)
    (hstart_ok : match start with
      | some d =>
        (∀ blk, fn.blocks[d.block]? = some blk → d.index < blk.insts.length) ∧
        (tr[k_start]'(Nat.lt_of_le_of_lt hle hks)).blk = d.block ∧
        (tr[k_start]'(Nat.lt_of_le_of_lt hle hks)).idx = d.index + 1 ∧
        (∀ j, k_start ≤ j → j < k_s → ¬ ExecutesInstAt tr d j)
      | none =>
        k_start = 0 ∧
        (tr[0]'(ht.nonempty)).blk = 0 ∧
        (tr[0]'(ht.nonempty)).idx = 0)
    (hunesc : valueUnescapedBetween fn root start ⟨tr[k_s].blk, tr[k_s].idx⟩ allowWrite = true) :
    (∀ j (hj : j < k_s), k_start ≤ j →
      ∀ blk inst, fn.blocks[(tr[j]'(Nat.lt_trans hj hks)).blk]? = some blk →
        blk.insts[(tr[j]'(Nat.lt_trans hj hks)).idx]? = some inst →
        (tr[j + 1]'(Nat.lt_of_le_of_lt hj hks)).idx = (tr[j]'(Nat.lt_trans hj hks)).idx + 1 →
        fn.instMayEscape root inst allowWrite = false) ∧
    (∀ j (hj : j < k_s), k_start ≤ j →
      IsJumpStep fn tr j →
      ∀ args, ((tr[j + 1]'(Nat.lt_of_le_of_lt hj hks)).blk, args) ∈ fn.blockEdges (tr[j]'(Nat.lt_trans hj hks)).blk →
        ∀ arg ∈ args, fn.opInAliases root arg = false) := by
  let sb := optStartBlock start
  let startIdx := optStartIdx start
  let eb := tr[k_s].blk
  let endIdx := tr[k_s].idx
  have hpart := after_start_partition hdom ht hinitB hks hle hstart_ok
  rw [valueUnescapedBetween_unfold] at hunesc
  dsimp only at hunesc
  by_cases hsame : sb = eb
  · have hbeq : (sb == eb) = true := beq_iff_eq.mpr hsame
    simp only [sb, eb] at hbeq hpart hunesc ⊢
    rw [hbeq] at hunesc
    simp only [ite_true] at hunesc
    cases hblksb : fn.blocks[sb]? with
    | none => rw [hblksb] at hunesc; cases hunesc
    | some blkSb =>
      rw [hblksb] at hunesc
      dsimp only at hunesc
      by_cases hle_b : startIdx ≤ endIdx ∧ endIdx ≤ blkSb.insts.length
      · have hcond : (decide (startIdx ≤ endIdx) && decide (endIdx ≤ blkSb.insts.length)) = true := by
          simp [hle_b.1, hle_b.2]
        rw [hcond] at hunesc
        simp only [ite_true] at hunesc
        obtain ⟨hnoJ, hstay⟩ := hpart.1 hsame hle_b.1
        refine ⟨fun j hj hj1 blk inst hblk hinst hinc => ?_, fun j hj hj1 hJ => absurd hJ (hnoJ j hj1 hj)⟩
        have ⟨hjb, hji1, _⟩ := hstay j hj1 (Nat.le_of_lt hj)
        have ⟨_, _, hji2⟩ := hstay (j + 1) (by omega) (Nat.succ_le_of_lt hj)
        have hoff : tr[j].idx - startIdx < endIdx - startIdx := by omega
        have hall := all_range_iff.mp hunesc (tr[j].idx - startIdx) hoff
        have hadd : startIdx + (tr[j].idx - startIdx) = tr[j].idx := by omega
        rw [hadd] at hall
        rw [hjb, hblksb] at hblk; cases hblk
        rw [hinst] at hall
        exact Bool.eq_false_iff.mpr (by simpa using hall)
      · have hcond : (decide (startIdx ≤ endIdx) && decide (endIdx ≤ blkSb.insts.length)) = false := by
          by_cases h1 : startIdx ≤ endIdx
          · have h2 : ¬ endIdx ≤ blkSb.insts.length := fun h => hle_b ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
        rw [hcond] at hunesc; cases hunesc
  · have hbeq : (sb == eb) = false := beq_eq_false_iff_ne.mpr hsame
    simp only [sb, eb] at hbeq hpart hunesc ⊢
    rw [hbeq] at hunesc
    simp only [Bool.false_eq_true, ite_false] at hunesc
    let n := fn.blocks.length
    let fwdAdj : BlockId → List BlockId := fun b => (fn.blockSuccs b).filter (fun s => s != sb && s < n)
    let bwdAdj : BlockId → List BlockId := fun b => (List.range n).filter (fun p => p != sb && (fn.blockSuccs p).contains b)
    let initFwd := fwdAdj sb
    let initBwd := bwdAdj eb
    let forward := iterateClosure fwdAdj n initFwd
    let backward := iterateClosure bwdAdj n initBwd
    let between := (List.range n).filter (fun b => b != eb && forward.contains b && backward.contains b)
    let ebLoops := backward.contains eb
    simp only [Bool.and_eq_true] at hunesc
    obtain ⟨⟨⟨⟨⟨⟨⟨hinitF, hinitB_cl⟩, hclF⟩, hclB⟩, hsbTail⟩, hbetOk⟩, hebHead⟩, hphiOk⟩ := hunesc
    obtain ⟨k_exit, hkx1, hkx2, hkxJ, hnoJ_pre, hstay_pre, hno_rev⟩ := hpart.2 hsame
    have hfwd_all : ∀ j, k_exit < j → (hj : j ≤ k_s) →
        (tr[j]'(Nat.lt_of_le_of_lt hj hks)).blk ∈ forward := by
      intro j
      induction j with
      | zero => intro hlt; omega
      | succ j ih =>
        intro hj1 hj2
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj1) with hlt | heq
        · have hj_lt : j < k_s := Nat.lt_of_succ_le hj2
          have hj_fwd : (tr[j]'(Nat.lt_trans hj_lt hks)).blk ∈ forward := ih hlt (Nat.le_of_lt hj_lt)
          have hstep := ht.step_at j (Nat.lt_of_le_of_lt hj_lt hks)
          obtain ⟨_, hcases⟩ := coreStep_pc_cases hstep
          rcases hcases with ⟨hbe, _⟩ | ⟨_, _, _, _, hbe, _, _⟩ | ⟨_, _, _, hsucc, _, _⟩
          · exact hbe.symm ▸ hj_fwd
          · exact hbe.symm ▸ hj_fwd
          · have hlt_next := (dominators_trace_visited hdom ht hinitB (j + 1) (Nat.lt_of_le_of_lt hj2 hks)).1
            have hne_sb := hno_rev (j + 1) hj1 hj2
            have hadj : (tr[j + 1]'(Nat.lt_of_le_of_lt hj2 hks)).blk ∈ fwdAdj (tr[j]'(Nat.lt_trans hj_lt hks)).blk :=
              List.mem_filter.mpr ⟨hsucc, by simp [hlt_next, n]; exact hne_sb⟩
            have hcl1 := List.all_eq_true.mp hclF _ hj_fwd
            exact list_contains_iff_mem.mp (List.all_eq_true.mp hcl1 _ hadj)
        · subst heq
          have hkx_sb : (tr[k_exit]'(Nat.lt_trans hkx2 hks)).blk = sb := (hstay_pre k_exit hkx1 (Nat.le_refl _)).1
          obtain ⟨_, _, _, _, hsucc, _⟩ := hkxJ
          have hlt_next := (dominators_trace_visited hdom ht hinitB (k_exit + 1) (Nat.lt_of_le_of_lt hj2 hks)).1
          have hne_sb := hno_rev (k_exit + 1) (Nat.lt_succ_self _) hj2
          have hadj : (tr[k_exit + 1]'(Nat.lt_of_le_of_lt hj2 hks)).blk ∈ initFwd :=
            List.mem_filter.mpr ⟨hkx_sb ▸ hsucc, by simp [hlt_next, n]; exact hne_sb⟩
          exact list_contains_iff_mem.mp (List.all_eq_true.mp hinitF _ hadj)
    obtain ⟨k_lastJ, hkl2, ⟨hkl1, hklJ⟩, hkl_max⟩ :=
      exists_max_below k_s (P := fun x => k_exit ≤ x ∧ IsJumpStep fn tr x) ⟨k_exit, hkx2, ⟨Nat.le_refl _, hkxJ⟩⟩
    have hnoJ_post : ∀ j, k_lastJ + 1 ≤ j → j < k_s → ¬ IsJumpStep fn tr j := fun j hj1 hj2 hJ =>
      hkl_max j (by omega) hj2 ⟨by omega, hJ⟩
    have hstay_eb : ∀ j, k_lastJ + 1 ≤ j → (hj : j ≤ k_s) →
        (tr[j]'(Nat.lt_of_le_of_lt hj hks)).blk = eb ∧
        (tr[j]'(Nat.lt_of_le_of_lt hj hks)).idx ≤ endIdx := by
      intro j hj1 hj2
      have hm := no_jump_stay_mono ht hks hj2 (fun t ht1 ht2 => hnoJ_post t (Nat.le_trans hj1 ht1) ht2)
      exact ⟨hm.1.symm, hm.2⟩
    have hbwd_all : ∀ d, ∀ j, k_exit < j → (hj2 : j ≤ k_lastJ) → k_lastJ - j = d →
        (tr[j]'(Nat.lt_trans (Nat.lt_of_le_of_lt hj2 hkl2) hks)).blk ∈ backward := by
      intro d
      induction d with
      | zero =>
        intro j hj1 hj2 hdiff
        have hjeq : j = k_lastJ := by omega
        subst hjeq
        obtain ⟨_, _, _, _, hsucc, _⟩ := hklJ
        have hlt_j := (dominators_trace_visited hdom ht hinitB j (Nat.lt_trans hkl2 hks)).1
        have hne_sb := hno_rev j hj1 (Nat.le_of_lt hkl2)
        have hnext_eb : (tr[j + 1]'(Nat.lt_of_le_of_lt hkl2 hks)).blk = eb :=
          (hstay_eb (j + 1) (Nat.le_refl _) (Nat.succ_le_of_lt hkl2)).1
        have hadj : (tr[j]'(Nat.lt_trans hkl2 hks)).blk ∈ initBwd :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hlt_j,
            by simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨hne_sb, list_contains_iff_mem.mpr (hnext_eb ▸ hsucc)⟩⟩
        exact list_contains_iff_mem.mp (List.all_eq_true.mp hinitB_cl _ hadj)
      | succ d ih =>
        intro j hj1 hj2 hdiff
        have hj_lt : j < k_lastJ := by omega
        have hj1_mem : (tr[j + 1]'(Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj_lt) hkl2) hks)).blk ∈ backward :=
          ih (j + 1) (by omega) (Nat.succ_le_of_lt hj_lt) (by omega)
        have hstep := ht.step_at j (Nat.lt_of_le_of_lt (Nat.lt_trans hj_lt hkl2) hks)
        obtain ⟨_, hcases⟩ := coreStep_pc_cases hstep
        rcases hcases with ⟨hbe, _⟩ | ⟨_, _, _, _, hbe, _, _⟩ | ⟨_, _, _, hsucc, _, _⟩
        · exact hbe ▸ hj1_mem
        · exact hbe ▸ hj1_mem
        · have hlt_j := (dominators_trace_visited hdom ht hinitB j (Nat.lt_trans (Nat.lt_trans hj_lt hkl2) hks)).1
          have hne_sb := hno_rev j hj1 (Nat.le_of_lt (Nat.lt_trans hj_lt hkl2))
          have hadj : (tr[j]'(Nat.lt_trans (Nat.lt_trans hj_lt hkl2) hks)).blk ∈
              bwdAdj (tr[j + 1]'(Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj_lt) hkl2) hks)).blk :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hlt_j,
              by simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨hne_sb, list_contains_iff_mem.mpr hsucc⟩⟩
          have hcl1 := List.all_eq_true.mp hclB _ hj1_mem
          exact list_contains_iff_mem.mp (List.all_eq_true.mp hcl1 _ hadj)
    have hbetween_or_eb : ∀ j, k_exit < j → (hj : j ≤ k_lastJ) →
        let b := (tr[j]'(Nat.lt_trans (Nat.lt_of_le_of_lt hj hkl2) hks)).blk
        b ∈ between ∨ (b = eb ∧ ebLoops = true) := by
      intro j hj1 hj2
      have hlt_b := (dominators_trace_visited hdom ht hinitB j (Nat.lt_trans (Nat.lt_of_le_of_lt hj2 hkl2) hks)).1
      have hfw := hfwd_all j hj1 (Nat.le_of_lt (Nat.lt_of_le_of_lt hj2 hkl2))
      have hbw := hbwd_all (k_lastJ - j) j hj1 hj2 rfl
      by_cases hbeb : (tr[j]'(Nat.lt_trans (Nat.lt_of_le_of_lt hj2 hkl2) hks)).blk = eb
      · exact Or.inr ⟨hbeb, list_contains_iff_mem.mpr (hbeb ▸ hbw)⟩
      · left
        refine List.mem_filter.mpr ⟨List.mem_range.mpr hlt_b, ?_⟩
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨⟨hbeb, list_contains_iff_mem.mpr hfw⟩, list_contains_iff_mem.mpr hbw⟩
    constructor
    · intro j hj hj1 blk inst hblk hinst hinc
      by_cases hle_ex : j ≤ k_exit
      · obtain ⟨hjb, hji⟩ := hstay_pre j hj1 hle_ex
        cases hblksb : fn.blocks[sb]? with
        | none => rw [hblksb] at hsbTail; cases hsbTail
        | some blkSb =>
          rw [hblksb] at hsbTail
          dsimp only at hsbTail
          rw [hjb, hblksb] at hblk; cases hblk
          have hj_lt_len : tr[j].idx < blk.insts.length := by
            cases hlt : decide (tr[j].idx < blk.insts.length) with
            | true => exact of_decide_eq_true hlt
            | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hinst; cases hinst
          have hst_le : startIdx ≤ blk.insts.length := by omega
          change (if startIdx ≤ blk.insts.length then
            (List.range (blk.insts.length - startIdx)).all (fun off =>
              match blk.insts[startIdx + off]? with
              | some inst => !fn.instMayEscape root inst allowWrite
              | none => false) else false) = true at hsbTail
          simp only [hst_le, ite_true] at hsbTail
          have hoff : tr[j].idx - startIdx < blk.insts.length - startIdx := by omega
          have hok := all_range_iff.mp hsbTail (tr[j].idx - startIdx) hoff
          have hadd : startIdx + (tr[j].idx - startIdx) = tr[j].idx := by omega
          rw [hadd, hinst] at hok
          exact Bool.eq_false_iff.mpr (by simpa using hok)
      · by_cases hle_last : j ≤ k_lastJ
        · rcases hbetween_or_eb j (by omega) hle_last with hmemB | ⟨hbeb, hloop⟩
          · have hok := List.all_eq_true.mp hbetOk _ hmemB
            rw [hblk] at hok
            have hmem_inst : inst ∈ blk.insts := List.mem_of_getElem? hinst
            exact Bool.eq_false_iff.mpr (by simpa using List.all_eq_true.mp hok inst hmem_inst)
          · cases hblkeb : fn.blocks[eb]? with
            | none => rw [hblkeb] at hebHead; cases hebHead
            | some blkEb =>
              rw [hblkeb] at hebHead
              dsimp only at hebHead
              change (if (if ebLoops then blkEb.insts.length else endIdx) ≤ blkEb.insts.length then
                (List.range (if ebLoops then blkEb.insts.length else endIdx)).all (fun i =>
                  match blkEb.insts[i]? with
                  | some inst => !fn.instMayEscape root inst allowWrite
                  | none => false) else false) = true at hebHead
              rw [hloop] at hebHead
              simp only [ite_true, Nat.le_refl] at hebHead
              rw [hbeb, hblkeb] at hblk; cases hblk
              have hj_lt_len : tr[j].idx < blk.insts.length := by
                cases hlt : decide (tr[j].idx < blk.insts.length) with
                | true => exact of_decide_eq_true hlt
                | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hinst; cases hinst
              have hok := all_range_iff.mp hebHead tr[j].idx hj_lt_len
              rw [hinst] at hok
              exact Bool.eq_false_iff.mpr (by simpa using hok)
        · have ⟨hjb, _⟩ := hstay_eb j (by omega) (Nat.le_of_lt hj)
          have ⟨_, hji2⟩ := hstay_eb (j + 1) (by omega) (Nat.succ_le_of_lt hj)
          have hj_lt_end : tr[j].idx < endIdx := by omega
          cases hblkeb : fn.blocks[eb]? with
          | none => rw [hblkeb] at hebHead; cases hebHead
          | some blkEb =>
            rw [hblkeb] at hebHead
            dsimp only at hebHead
            change (if (if ebLoops then blkEb.insts.length else endIdx) ≤ blkEb.insts.length then
              (List.range (if ebLoops then blkEb.insts.length else endIdx)).all (fun i =>
                match blkEb.insts[i]? with
                | some inst => !fn.instMayEscape root inst allowWrite
                | none => false) else false) = true at hebHead
            rw [hjb, hblkeb] at hblk; cases hblk
            have hj_lt_len : tr[j].idx < blk.insts.length := by
              cases hlt : decide (tr[j].idx < blk.insts.length) with
              | true => exact of_decide_eq_true hlt
              | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hinst; cases hinst
            cases hlp : ebLoops with
            | true =>
              simp only [hlp, ite_true, Nat.le_refl] at hebHead
              have hok := all_range_iff.mp hebHead tr[j].idx hj_lt_len
              rw [hinst] at hok
              exact Bool.eq_false_iff.mpr (by simpa using hok)
            | false =>
              simp only [hlp, Bool.false_eq_true, ite_false] at hebHead
              by_cases hle_eb : endIdx ≤ blk.insts.length
              · simp only [hle_eb, ite_true] at hebHead
                have hok := all_range_iff.mp hebHead tr[j].idx hj_lt_end
                rw [hinst] at hok
                exact Bool.eq_false_iff.mpr (by simpa using hok)
              · simp only [hle_eb, ite_false] at hebHead; cases hebHead
    · intro j hj hj1 hJ args hedge arg harg
      have hge_ex : k_exit ≤ j :=
        Classical.byContradiction fun hlt => hnoJ_pre j hj1 (by omega) hJ
      have hle_last : j ≤ k_lastJ :=
        Classical.byContradiction fun hgt => hnoJ_post j (by omega) hj hJ
      have hpred_mem : (tr[j]'(Nat.lt_trans hj hks)).blk ∈ sb :: (between ++ (if ebLoops then [eb] else [])) := by
        rcases Nat.lt_or_eq_of_le hge_ex with hgt | rfl
        · rcases hbetween_or_eb j hgt hle_last with hmemB | ⟨hbeb, hloop⟩
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ hmemB)
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [hloop, hbeb]))
        · rw [(hstay_pre k_exit hj1 (Nat.le_refl _)).1]; exact List.mem_cons_self ..
      have htgt_mem : (tr[j + 1]'(Nat.lt_of_le_of_lt hj hks)).blk ∈ eb :: between := by
        rcases Nat.lt_or_eq_of_le hle_last with hlt | rfl
        · rcases hbetween_or_eb (j + 1) (by omega) (Nat.succ_le_of_lt hlt) with hmemB | ⟨hbeb, _⟩
          · exact List.mem_cons_of_mem _ hmemB
          · rw [hbeb]; exact List.mem_cons_self ..
        · rw [(hstay_eb (j + 1) (Nat.le_refl _) (Nat.succ_le_of_lt hj)).1]; exact List.mem_cons_self ..
      have h1 := List.all_eq_true.mp hphiOk _ hpred_mem
      have h2 := List.all_eq_true.mp h1 _ hedge
      change (if (eb :: between).contains (tr[j + 1]'(Nat.lt_of_le_of_lt hj hks)).blk then
        args.all (fun arg => !fn.opInAliases root arg) else true) = true at h2
      rw [list_contains_iff_mem.mpr htgt_mem] at h2
      simp only [ite_true] at h2
      have h3 := List.all_eq_true.mp h2 arg harg
      exact Bool.eq_false_iff.mpr (by simpa using h3)

/-- Backward dominator propagation: if `d ∈ fn.dom tr[k2].blk` and NO state in `(k1, k2]` visits
    block `d`, then `d ∈ fn.dom tr[k1].blk`! -/
theorem dom_propagates_backward {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hdom : DomValid fn) {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0)
    {d k1 k2 : Nat} (hk2 : k2 < tr.length) (hle : k1 ≤ k2)
    (hd_end : d ∈ fn.dom tr[k2].blk)
    (havoid : ∀ j, k1 < j → (hj : j ≤ k2) → (tr[j]'(Nat.lt_of_le_of_lt hj hk2)).blk ≠ d) :
    d ∈ fn.dom (tr[k1]'(Nat.lt_of_le_of_lt hle hk2)).blk := by
  induction k2 with
  | zero =>
    have : k1 = 0 := by omega
    subst this; exact hd_end
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · have hk_le : k1 ≤ k := Nat.le_of_lt_succ hlt
      have hk_lt : k < tr.length := Nat.lt_of_succ_lt hk2
      have hne_succ : tr[k + 1].blk ≠ d := havoid (k + 1) (by omega) (Nat.le_refl _)
      have hd_k : d ∈ fn.dom tr[k].blk := by
        have hstep := ht.step_at k hk2
        obtain ⟨_, hcases⟩ := coreStep_pc_cases hstep
        rcases hcases with ⟨hbe, _⟩ | ⟨_, _, _, _, hbe, _, _⟩ | ⟨_, _, _, hsucc, _, _⟩
        · exact hbe ▸ hd_end
        · exact hbe ▸ hd_end
        · have hblt := (dominators_trace_visited hdom ht hinitB k hk_lt).1
          rcases hdom.dom_edge _ hblt _ hsucc d hd_end with heq | hmem
          · exact absurd heq.symm hne_succ
          · exact hmem
      exact ih hk_lt hk_le hd_k (fun j hj1 hj2 => havoid j hj1 (Nat.le_succ_of_le hj2))
    · exact hd_end

/-- **No-Redefinition Theorem (`defined_strictly_before_no_redef`)**:
    Suppose `d : InstLoc` strictly dominates `s = (tr[k_s].blk, tr[k_s].idx)`, `k_d < k_s` is the
    maximal execution of `d`, and canonical register `y` (`fn.stripCopyAliases y = y`) is defined
    strictly before `d` (`fn.operandDefinedStrictlyBefore (.reg y) d = true`).
    Then NO step `j ∈ [k_d, k_s)` writes to `regs y` (`tr[k_s].regs y = tr[k_d].regs y`)! -/
theorem defined_strictly_before_no_redef {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hdom : DomValid fn) (hreg : RegDefsValid fn)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0)
    {d : InstLoc} {k_d k_s : Nat} (hks : k_s < tr.length) (hkd : k_d < k_s)
    (hd_lt : ∀ blk, fn.blocks[d.block]? = some blk → d.index < blk.insts.length)
    (hexec : ExecutesInstAt tr d k_d)
    (hmax : ∀ j, k_d < j → j < k_s → ¬ ExecutesInstAt tr d j)
    (hsdom : fn.strictlyDominates d ⟨tr[k_s].blk, tr[k_s].idx⟩ = true)
    {y : RegId} (hy_canon : fn.stripCopyAliases y = y)
    (hbefore : fn.operandDefinedStrictlyBefore (.reg y) d = true) :
    tr[k_s].regs y = (tr[k_d]'(Nat.lt_trans hkd hks)).regs y := by
  have hstep_pres_y : ∀ j (hj : j < k_s), k_d ≤ j →
      (tr[j + 1]'(Nat.lt_of_le_of_lt hj hks)).regs y = (tr[j]'(Nat.lt_trans hj hks)).regs y := by
    intro j hj hj1
    have hnot_at_d : ∀ inst, fn.getInst? d = some inst → inst.dst ≠ some y := by
      intro inst hinst hdst
      have hblk_d : ∃ blk, fn.blocks[d.block]? = some blk ∧ blk.insts[d.index]? = some inst := by
        unfold CoreFunction.getInst? at hinst
        cases hb : fn.blocks[d.block]? with
        | none => rw [hb] at hinst; cases hinst
        | some blk => rw [hb] at hinst; exact ⟨blk, rfl, hinst⟩
      obtain ⟨blk, hb, hi⟩ := hblk_d
      have hdef_y := (hreg.inst_dst_ok d.block blk d.index inst y hb hi hdst).2.1
      unfold CoreFunction.operandDefinedStrictlyBefore at hbefore
      dsimp only at hbefore
      rw [hy_canon, hdef_y] at hbefore
      unfold CoreFunction.strictlyDominates at hbefore
      simp at hbefore
    obtain ⟨_, hkd_b, hkd_i, hkd1_b, hkd1_i⟩ := hexec
    have hpart := after_start_partition hdom ht hinitB hks (Nat.succ_le_of_lt hkd)
      (start := some d) ⟨hd_lt, hkd1_b, hkd1_i, fun t ht1 ht2 => hmax t (by omega) ht2⟩
    dsimp only [optStartBlock, optStartIdx] at hpart
    have hno_write_inst : ∀ blk inst dst,
        fn.blocks[(tr[j]'(Nat.lt_trans hj hks)).blk]? = some blk →
        blk.insts[(tr[j]'(Nat.lt_trans hj hks)).idx]? = some inst →
        inst.dst = some dst → dst ≠ y := by
      intro blk inst dst hblk hinst hdst heq
      subst heq
      have hdef_y := (hreg.inst_dst_ok _ blk _ inst dst hblk hinst hdst).2.1
      unfold CoreFunction.operandDefinedStrictlyBefore at hbefore
      dsimp only at hbefore
      rw [hy_canon, hdef_y] at hbefore
      rcases Nat.lt_or_eq_of_le hj1 with hgt | rfl
      · by_cases hsame_ds : d.block = tr[k_s].blk
        · have hsdom' : d.index < tr[k_s].idx := by
            unfold CoreFunction.strictlyDominates at hsdom
            simpa [hsame_ds] using hsdom
          obtain ⟨_, hstay⟩ := hpart.1 hsame_ds hsdom'
          have ⟨hjb, hji, _⟩ := hstay j hgt (Nat.le_of_lt hj)
          unfold CoreFunction.strictlyDominates at hbefore
          simp only [hjb, beq_self_eq_true, ite_true, decide_eq_true_eq] at hbefore
          omega
        · have hd_dom_s : d.block ∈ fn.dom tr[k_s].blk := by
            unfold CoreFunction.strictlyDominates at hsdom
            have hbf : (d.block == tr[k_s].blk) = false := beq_eq_false_iff_ne.mpr hsame_ds
            simp only [hbf, Bool.false_eq_true, ite_false] at hsdom
            exact list_contains_iff_mem.mp hsdom
          obtain ⟨k_exit, hkx1, hkx2, _, _, hstay_pre, hno_rev⟩ := hpart.2 hsame_ds
          by_cases hle_ex : j ≤ k_exit
          · have ⟨hjb, hji⟩ := hstay_pre j hgt hle_ex
            unfold CoreFunction.strictlyDominates at hbefore
            simp only [hjb, beq_self_eq_true, ite_true, decide_eq_true_eq] at hbefore
            omega
          · have hjb_ne : (tr[j]'(Nat.lt_trans hj hks)).blk ≠ d.block := hno_rev j (by omega) (Nat.le_of_lt hj)
            have hdom_d_j : d.block ∈ fn.dom (tr[j]'(Nat.lt_trans hj hks)).blk :=
              dom_propagates_backward hdom ht hinitB hks (Nat.le_of_lt hj) hd_dom_s
                (fun t ht1 ht2 => hno_rev t (by omega) ht2)
            have hdom_j_d : (tr[j]'(Nat.lt_trans hj hks)).blk ∈ fn.dom d.block := by
              unfold CoreFunction.strictlyDominates at hbefore
              have hbf : ((tr[j]'(Nat.lt_trans hj hks)).blk == d.block) = false := beq_eq_false_iff_ne.mpr hjb_ne
              simp only [hbf, Bool.false_eq_true, ite_false] at hbefore
              exact list_contains_iff_mem.mp hbefore
            have hd_lt_n : d.block < fn.blocks.length := (dominators_trace_visited hdom ht hinitB k_d (Nat.lt_trans hkd hks)).1 |> (hkd_b ▸ ·)
            exact hjb_ne (hdom.dom_antisymm d.block hd_lt_n _ hdom_j_d hdom_d_j)
      · have hget : fn.getInst? d = some inst := by
          unfold CoreFunction.getInst?
          rw [← hkd_b, hblk]
          dsimp only
          rw [← hkd_i, hinst]
        exact hnot_at_d inst hget hdst
    have hno_write_bparam : ∀ target targetBlk,
        IsJumpStep fn tr j →
        (tr[j + 1]'(Nat.lt_of_le_of_lt hj hks)).blk = target →
        fn.blocks[target]? = some targetBlk →
        ∀ bp ∈ targetBlk.params, bp.reg ≠ y := by
      intro target targetBlk hJ hjb_next htblk bp hbp heq
      subst heq
      obtain ⟨i_bp, hi_bp, hget_bp⟩ := List.getElem_of_mem hbp
      have hdef_y := (hreg.bparam_ok target targetBlk i_bp bp htblk (List.getElem?_eq_getElem hi_bp ▸ congrArg some hget_bp)).2.1
      unfold CoreFunction.operandDefinedStrictlyBefore at hbefore
      dsimp only at hbefore
      rw [hy_canon, hdef_y] at hbefore
      have htgt_dom_d : target ∈ fn.dom d.block := list_contains_iff_mem.mp hbefore
      rcases Nat.lt_or_eq_of_le hj1 with hgt | rfl
      · by_cases hsame_ds : d.block = tr[k_s].blk
        · have hsdom' : d.index < tr[k_s].idx := by
            unfold CoreFunction.strictlyDominates at hsdom
            simpa [hsame_ds] using hsdom
          exact (hpart.1 hsame_ds hsdom').1 j hgt hj hJ
        · have hd_dom_s : d.block ∈ fn.dom tr[k_s].blk := by
            unfold CoreFunction.strictlyDominates at hsdom
            have hbf : (d.block == tr[k_s].blk) = false := beq_eq_false_iff_ne.mpr hsame_ds
            simp only [hbf, Bool.false_eq_true, ite_false] at hsdom
            exact list_contains_iff_mem.mp hsdom
          obtain ⟨k_exit, hkx1, hkx2, _, hnoJ_pre, _, hno_rev⟩ := hpart.2 hsame_ds
          have hge_ex : k_exit ≤ j :=
            Classical.byContradiction fun hlt => hnoJ_pre j hgt (by omega) hJ
          have htgt_ne : target ≠ d.block := hjb_next ▸ hno_rev (j + 1) (by omega) (Nat.succ_le_of_lt hj)
          have hdom_d_t : d.block ∈ fn.dom target :=
            hjb_next ▸ dom_propagates_backward hdom ht hinitB hks (Nat.succ_le_of_lt hj) hd_dom_s
              (fun t ht1 ht2 => hno_rev t (by omega) ht2)
          have hd_lt_n : d.block < fn.blocks.length := (dominators_trace_visited hdom ht hinitB k_d (Nat.lt_trans hkd hks)).1 |> (hkd_b ▸ ·)
          exact htgt_ne (hdom.dom_antisymm d.block hd_lt_n target htgt_dom_d hdom_d_t)
      · obtain ⟨_, _, _, _, _, hi0⟩ := hJ
        omega
    have hstep := ht.step_at j (Nat.lt_of_le_of_lt hj hks)
    have hbind_pres : ∀ bps vs rM mM, (∀ bp ∈ bps, bp.reg ≠ y) →
        (bindBranchParams bps vs rM mM).1 y = rM y := by
      intro bps
      induction bps with
      | nil => intro vs rM mM _; cases vs <;> rfl
      | cons bp rest ih =>
        intro vs rM mM hall
        cases vs with
        | nil => rfl
        | cons v vs' =>
          dsimp only [bindBranchParams]
          rw [ih vs' _ _ (fun b hb => hall b (List.mem_cons_of_mem _ hb))]
          have hne : y ≠ bp.reg := Ne.symm (hall bp (List.mem_cons_self ..))
          simp [setReg, hne]
    have happly_pres : ∀ (bps : List BlockParam) (args : List Operand) (regs' : RegId → Option CoreVal) (m' : RegId → Nat),
        applyBranchArgs fn (tr[j]'(Nat.lt_trans hj hks)).regs (tr[j]'(Nat.lt_trans hj hks)).ownedMult bps args = some (regs', m') →
        (∀ bp ∈ bps, bp.reg ≠ y) →
        regs' y = (tr[j]'(Nat.lt_trans hj hks)).regs y := by
      intro bps args regs' m' happly hne
      unfold applyBranchArgs at happly
      split at happly
      · cases happly
      · cases hev : evalOperands (tr[j]'(Nat.lt_trans hj hks)).regs args with
        | none => rw [hev] at happly; cases happly
        | some vs =>
          rw [hev] at happly
          have hpair := Option.some.inj happly
          have hregs' : regs' = (bindBranchParams bps vs (tr[j]'(Nat.lt_trans hj hks)).regs
              (consumeBranchMults fn bps args (tr[j]'(Nat.lt_trans hj hks)).ownedMult)).1 :=
            congrArg Prod.fst hpair.symm
          rw [hregs']
          exact hbind_pres bps vs _ _ hne
    generalize hst_next : tr[j + 1]'(Nat.lt_of_le_of_lt hj hks) = stNext at hstep ⊢
    cases hstep with
    | alloc _ hblk hinst _ hdst _ =>
      simp [setReg, Ne.symm (hno_write_inst _ _ _ hblk hinst hdst)]
    | copy _ hblk hinst _ hdst _ =>
      simp [setReg, Ne.symm (hno_write_inst _ _ _ hblk hinst hdst)]
    | move _ hblk hinst _ hdst _ =>
      simp [setReg, Ne.symm (hno_write_inst _ _ _ hblk hinst hdst)]
    | borrow _ hblk hinst _ hdst _ =>
      simp [setReg, Ne.symm (hno_write_inst _ _ _ hblk hinst hdst)]
    | retain _ _ _ _ _ => rfl
    | release _ _ _ _ _ => rfl
    | fieldStorePtr _ _ _ _ _ _ => rfl
    | fieldStoreNull _ _ _ _ _ _ => rfl
    | fieldLoadPtr _ hblk hinst _ hdst _ _ _ =>
      simp [setReg, Ne.symm (hno_write_inst _ _ _ hblk hinst hdst)]
    | fieldLoadNull _ hblk hinst _ hdst _ =>
      simp [setReg, Ne.symm (hno_write_inst _ _ _ hblk hinst hdst)]
    | borrowFieldLoadPtr _ hblk hinst _ hdst _ _ _ =>
      simp [setReg, Ne.symm (hno_write_inst _ _ _ hblk hinst hdst)]
    | borrowFieldLoadNull _ hblk hinst _ hdst _ =>
      simp [setReg, Ne.symm (hno_write_inst _ _ _ hblk hinst hdst)]
    | clearSlotPtr _ _ _ _ _ => rfl
    | clearSlotNull _ _ _ _ _ => rfl
    | weakDowngradePtr _ hblk hinst _ hdst _ _ _ _ =>
      simp [setReg, Ne.symm (hno_write_inst _ _ _ hblk hinst hdst)]
    | weakUpgrade _ hblk hinst _ hdst _ =>
      simp [setReg, Ne.symm (hno_write_inst _ _ _ hblk hinst hdst)]
    | weakRelease _ _ _ _ _ => rfl
    | scalarOp _ hblk hinst _ hdst _ _ =>
      simp [setReg, Ne.symm (hno_write_inst _ _ _ hblk hinst hdst)]
    | zeroInit _ hblk hinst _ hdst =>
      simp [setReg, Ne.symm (hno_write_inst _ _ _ hblk hinst hdst)]
    | call _hret hblk hinst _hop _hargsLen _hargsEval _horacle =>
      rename_i blk inst _ _ _ _ _ _ _ _ _
      cases hdst : inst.dst with
      | none => simp [stepCallRegs]
      | some dst => simp [stepCallRegs, setReg, Ne.symm (hno_write_inst _ _ _ hblk hinst hdst)]
    | jump _hret hblk hend hterm htarget happly =>
      rename_i blk targetBlk target args regs' m'
      have hJ : IsJumpStep fn tr j :=
        ⟨Nat.lt_of_le_of_lt hj hks, _, hblk, hend,
          by rw [hst_next]; simp [CoreFunction.blockSuccs, hblk, hterm, CoreFunction.termSuccs],
          by rw [hst_next]⟩
      exact happly_pres _ _ _ _ happly (hno_write_bparam target targetBlk hJ (by rw [hst_next]) htarget)
    | condBranch _hret hblk hend hterm _hcond htarget happly =>
      rename_i blk targetBlk cond n tT fT tArgs fArgs regs' m'
      have hsucc : (if n ≠ 0 then tT else fT) ∈ fn.blockSuccs tr[j].blk := by
        simp only [CoreFunction.blockSuccs, hblk, hterm, CoreFunction.termSuccs,
          List.mem_cons, List.not_mem_nil, or_false]
        by_cases hn : n ≠ 0 <;> simp [hn]
      have hJ : IsJumpStep fn tr j :=
        ⟨Nat.lt_of_le_of_lt hj hks, _, hblk, hend, by rw [hst_next]; exact hsucc, by rw [hst_next]⟩
      exact happly_pres _ _ _ _ happly (hno_write_bparam (if n ≠ 0 then tT else fT) targetBlk hJ (by rw [hst_next]) htarget)
    | ret _ _ _ _ _ => rfl
    | minorGC _ _ => rfl
    | majorGC _ _ => rfl
  have hchain : ∀ m (hm : m ≤ k_s), k_d ≤ m →
      (tr[m]'(Nat.lt_of_le_of_lt hm hks)).regs y = (tr[k_d]'(Nat.lt_trans hkd hks)).regs y := by
    intro m
    induction m with
    | zero =>
      intro hm hge
      have hkd0 : 0 = k_d := by omega
      exact congrArg (fun st => st.regs y) (list_getElem_eq_of_eq (Nat.lt_of_le_of_lt hm hks) (Nat.lt_trans hkd hks) hkd0)
    | succ m ih =>
      intro hm hge
      rcases Nat.lt_or_eq_of_le hge with hlt | heq
      · exact (hstep_pres_y m hm (Nat.le_of_lt_succ hlt)).trans (ih (Nat.le_of_lt hm) (Nat.le_of_lt_succ hlt))
      · exact congrArg (fun st => st.regs y) (list_getElem_eq_of_eq (Nat.lt_of_le_of_lt hm hks) (Nat.lt_trans hkd hks) heq.symm)
  exact hchain k_s (Nat.le_refl _) (Nat.le_of_lt hkd)

end TraceDominance

/-! ## 4. Layer 2A: Typing/R8 Extraction & Transitive Chain-Dominance -/

section Layer2AExtraction

/-- Extracted semantic contract from `checkTypingAndSSA TG FS fn = true`. -/
structure TypingValid (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction) : Prop where
  inst_ops_dom : ∀ (b : BlockId) (blk : Block) (i : Nat) (inst : Inst),
    fn.blocks[b]? = some blk → blk.insts[i]? = some inst →
    ∀ op ∈ CoreFunction.instOperands inst.op, fn.operandDominatesInst op ⟨b, i⟩ = true
  inst_ty_ok : ∀ (b : BlockId) (blk : Block) (i : Nat) (inst : Inst),
    fn.blocks[b]? = some blk → blk.insts[i]? = some inst →
    match inst.op with
    | .alloc ty => inst.dst.isSome ∧ inst.dstTy = .nominal ty
    | .copy src => inst.dst.isSome ∧ inst.dstTy = fn.opTy src
    | .move src => inst.dst.isSome ∧ SubStaticTy TG (fn.opTy src) inst.dstTy
    | .borrow src => inst.dst.isSome ∧ inst.dstTy = fn.opTy src ∧ (fn.opTy src).isStrongPtr = true
    | .retain src | .release src => inst.dst = none ∧ (fn.opTy src).isStrongPtr = true
    | .fieldStore recv slot val _ _ =>
      inst.dst = none ∧
      ∃ T_rx T_slot, fn.opTy recv = .nominal T_rx ∧ FS.slotTy T_rx slot = some T_slot ∧
        SubStaticTy TG (fn.opTy val) T_slot
    | .fieldLoad recv slot | .borrowFieldLoad recv slot =>
      inst.dst.isSome ∧
      ∃ T_rx T_slot, fn.opTy recv = .nominal T_rx ∧ FS.slotTy T_rx slot = some T_slot ∧
        inst.dstTy = T_slot
    | .clearSlot recv slot =>
      inst.dst = none ∧
      ∃ T_rx T_slot, fn.opTy recv = .nominal T_rx ∧ FS.slotTy T_rx slot = some T_slot
    | .weakDowngrade src =>
      inst.dst.isSome ∧
      ((∃ T, fn.opTy src = .nominal T ∧ inst.dstTy = .weak (some T)) ∨
       (fn.opTy src = .openAny ∧ inst.dstTy = .weak none))
    | .weakUpgrade wh =>
      inst.dst.isSome ∧
      ((∃ T, fn.opTy wh = .weak (some T) ∧ inst.dstTy = .nominal T) ∨
       (fn.opTy wh = .weak none ∧ inst.dstTy = .openAny))
    | .weakRelease wh =>
      inst.dst = none ∧ ∃ wt, fn.opTy wh = .weak wt
    | .scalarOp _ lhs rhs =>
      inst.dst.isSome ∧ fn.opTy lhs = .scalar ∧ fn.opTy rhs = .scalar ∧ inst.dstTy = .scalar
    | .call _ args abi =>
      args.length = abi.paramOwnership.length ∧
      args.length = abi.argumentAccess.length ∧
      abi.returnsFresh = (abi.returnOwnership == .fresh) ∧
      (inst.dst = none → inst.dstTy.isStrongPtr = false) ∧
      (∀ k, abi.returnOwnership = .borrowed (some k) →
        ∃ arg, args[k]? = some arg ∧ inst.dst.isSome ∧ SubStaticTy TG (fn.opTy arg) inst.dstTy)
    | .zeroInit =>
      inst.dst.isSome ∧ (inst.dstTy = .nullTy ∨ (∃ T, inst.dstTy = .nominal T) ∨ inst.dstTy = .openAny)
  term_ops_dom : ∀ (b : BlockId) (blk : Block), fn.blocks[b]? = some blk →
    ∀ op ∈ CoreFunction.termOperands blk.term, fn.operandDominatesTerm op b = true
  term_ret_ty : ∀ (b : BlockId) (blk : Block) (val : Operand), fn.blocks[b]? = some blk → blk.term = .ret val →
    SubStaticTy TG (fn.opTy val) fn.retTy
  term_jump_ty : ∀ (b : BlockId) (blk : Block) (tgt : BlockId) (args : List Operand),
    fn.blocks[b]? = some blk → blk.term = .jump tgt args →
    ∃ (tblk : Block), fn.blocks[tgt]? = some tblk ∧ args.length = tblk.params.length ∧
      ∀ (k : Nat) (a : Operand) (bp : BlockParam), args[k]? = some a → tblk.params[k]? = some bp → SubStaticTy TG (fn.opTy a) bp.ty
  term_cond_ty : ∀ (b : BlockId) (blk : Block) (cond : Operand)
    (tT : BlockId) (tA : List Operand) (fT : BlockId) (fA : List Operand),
    fn.blocks[b]? = some blk → blk.term = .condBranch cond tT tA fT fA →
    fn.opTy cond = .scalar ∧
    (∃ (tblk : Block), fn.blocks[tT]? = some tblk ∧ tA.length = tblk.params.length ∧
      ∀ (k : Nat) (a : Operand) (bp : BlockParam), tA[k]? = some a → tblk.params[k]? = some bp → SubStaticTy TG (fn.opTy a) bp.ty) ∧
    (∃ (fblk : Block), fn.blocks[fT]? = some fblk ∧ fA.length = fblk.params.length ∧
      ∀ (k : Nat) (a : Operand) (bp : BlockParam), fA[k]? = some a → fblk.params[k]? = some bp → SubStaticTy TG (fn.opTy a) bp.ty)

theorem checkTypingAndSSA_valid {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction}
    (h : checkTypingAndSSA TG FS fn = true) : TypingValid TG FS fn := by
  have hblk_all : ∀ b blk, fn.blocks[b]? = some blk →
      ((List.range blk.insts.length).all fun i =>
        match blk.insts[i]? with
        | none => false
        | some inst =>
          (CoreFunction.instOperands inst.op).all (fun op => fn.operandDominatesInst op ⟨b, i⟩) &&
          match inst.op with
          | .alloc ty => inst.dst.isSome && inst.dstTy == .nominal ty
          | .copy src => inst.dst.isSome && inst.dstTy == fn.opTy src
          | .move src => inst.dst.isSome && subStaticTyBool TG FS.maxSubDepth (fn.opTy src) inst.dstTy
          | .borrow src => inst.dst.isSome && inst.dstTy == fn.opTy src && (fn.opTy src).isStrongPtr
          | .retain src | .release src => inst.dst.isNone && (fn.opTy src).isStrongPtr
          | .fieldStore recv slot val _ _ =>
            inst.dst.isNone &&
            match fn.opTy recv with
            | .nominal T_rx =>
              match FS.slotTy T_rx slot with
              | some T_slot => subStaticTyBool TG FS.maxSubDepth (fn.opTy val) T_slot
              | none => false
            | _ => false
          | .fieldLoad recv slot | .borrowFieldLoad recv slot =>
            inst.dst.isSome &&
            match fn.opTy recv with
            | .nominal T_rx =>
              match FS.slotTy T_rx slot with
              | some T_slot => inst.dstTy == T_slot
              | none => false
            | _ => false
          | .clearSlot recv slot =>
            inst.dst.isNone &&
            match fn.opTy recv with
            | .nominal T_rx => (FS.slotTy T_rx slot).isSome
            | _ => false
          | .weakDowngrade src =>
            inst.dst.isSome &&
            match fn.opTy src, inst.dstTy with
            | .nominal T, .weak (some T') => T == T'
            | .openAny, .weak none => true
            | _, _ => false
          | .weakUpgrade wh =>
            inst.dst.isSome &&
            match fn.opTy wh, inst.dstTy with
            | .weak (some T), .nominal T' => T == T'
            | .weak none, .openAny => true
            | _, _ => false
          | .weakRelease wh =>
            inst.dst.isNone &&
            match fn.opTy wh with
            | .weak _ => true
            | _ => false
          | .scalarOp _ lhs rhs =>
            inst.dst.isSome &&
            fn.opTy lhs == .scalar && fn.opTy rhs == .scalar && inst.dstTy == .scalar
          | .call _ args abi =>
            (args.length == abi.paramOwnership.length) &&
            (args.length == abi.argumentAccess.length) &&
            (abi.returnsFresh == (abi.returnOwnership == .fresh)) &&
            (inst.dst.isSome || !inst.dstTy.isStrongPtr) &&
            match abi.returnOwnership with
            | .borrowed (some k) =>
              match args[k]? with
              | some arg => inst.dst.isSome && subStaticTyBool TG FS.maxSubDepth (fn.opTy arg) inst.dstTy
              | none => false
            | _ => true
          | .zeroInit =>
            inst.dst.isSome &&
            match inst.dstTy with
            | .nullTy | .nominal _ | .openAny => true
            | _ => false) = true ∧
      ((CoreFunction.termOperands blk.term).all (fun op => fn.operandDominatesTerm op b)) = true ∧
      (match blk.term with
       | .ret val => subStaticTyBool TG FS.maxSubDepth (fn.opTy val) fn.retTy
       | .jump tgt args =>
         match fn.blocks[tgt]? with
         | none => false
         | some tblk =>
           (args.length == tblk.params.length) &&
           (List.range args.length).all fun k =>
             match args[k]?, tblk.params[k]? with
             | some a, some bp => subStaticTyBool TG FS.maxSubDepth (fn.opTy a) bp.ty
             | _, _ => false
       | .condBranch cond tTgt tArgs fTgt fArgs =>
         (fn.opTy cond == .scalar) &&
         (match fn.blocks[tTgt]? with
          | none => false
          | some tblk =>
            (tArgs.length == tblk.params.length) &&
            (List.range tArgs.length).all fun k =>
              match tArgs[k]?, tblk.params[k]? with
              | some a, some bp => subStaticTyBool TG FS.maxSubDepth (fn.opTy a) bp.ty
              | _, _ => false) &&
         (match fn.blocks[fTgt]? with
          | none => false
          | some fblk =>
            (fArgs.length == fblk.params.length) &&
            (List.range fArgs.length).all fun k =>
              match fArgs[k]?, fblk.params[k]? with
              | some a, some bp => subStaticTyBool TG FS.maxSubDepth (fn.opTy a) bp.ty
              | _, _ => false)) = true := by
    intro b blk hblk
    have hb_lt : b < fn.blocks.length := by
      cases hlt : decide (b < fn.blocks.length) with
      | true => exact of_decide_eq_true hlt
      | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hblk; cases hblk
    have h1 := all_range_iff.mp h b hb_lt
    rw [hblk] at h1
    dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  have hinst_all : ∀ b blk i inst, fn.blocks[b]? = some blk → blk.insts[i]? = some inst →
      ((CoreFunction.instOperands inst.op).all (fun op => fn.operandDominatesInst op ⟨b, i⟩)) = true ∧
      (match inst.op with
       | .alloc ty => inst.dst.isSome && inst.dstTy == .nominal ty
       | .copy src => inst.dst.isSome && inst.dstTy == fn.opTy src
       | .move src => inst.dst.isSome && subStaticTyBool TG FS.maxSubDepth (fn.opTy src) inst.dstTy
       | .borrow src => inst.dst.isSome && inst.dstTy == fn.opTy src && (fn.opTy src).isStrongPtr
       | .retain src | .release src => inst.dst.isNone && (fn.opTy src).isStrongPtr
       | .fieldStore recv slot val _ _ =>
         inst.dst.isNone &&
         match fn.opTy recv with
         | .nominal T_rx =>
           match FS.slotTy T_rx slot with
           | some T_slot => subStaticTyBool TG FS.maxSubDepth (fn.opTy val) T_slot
           | none => false
         | _ => false
       | .fieldLoad recv slot | .borrowFieldLoad recv slot =>
         inst.dst.isSome &&
         match fn.opTy recv with
         | .nominal T_rx =>
           match FS.slotTy T_rx slot with
           | some T_slot => inst.dstTy == T_slot
           | none => false
         | _ => false
       | .clearSlot recv slot =>
         inst.dst.isNone &&
         match fn.opTy recv with
         | .nominal T_rx => (FS.slotTy T_rx slot).isSome
         | _ => false
       | .weakDowngrade src =>
         inst.dst.isSome &&
         match fn.opTy src, inst.dstTy with
         | .nominal T, .weak (some T') => T == T'
         | .openAny, .weak none => true
         | _, _ => false
       | .weakUpgrade wh =>
         inst.dst.isSome &&
         match fn.opTy wh, inst.dstTy with
         | .weak (some T), .nominal T' => T == T'
         | .weak none, .openAny => true
         | _, _ => false
       | .weakRelease wh =>
         inst.dst.isNone &&
         match fn.opTy wh with
         | .weak _ => true
         | _ => false
       | .scalarOp _ lhs rhs =>
         inst.dst.isSome &&
         fn.opTy lhs == .scalar && fn.opTy rhs == .scalar && inst.dstTy == .scalar
       | .call _ args abi =>
         (args.length == abi.paramOwnership.length) &&
         (args.length == abi.argumentAccess.length) &&
         (abi.returnsFresh == (abi.returnOwnership == .fresh)) &&
         (inst.dst.isSome || !inst.dstTy.isStrongPtr) &&
         match abi.returnOwnership with
         | .borrowed (some k) =>
           match args[k]? with
           | some arg => inst.dst.isSome && subStaticTyBool TG FS.maxSubDepth (fn.opTy arg) inst.dstTy
           | none => false
         | _ => true
       | .zeroInit =>
         inst.dst.isSome &&
         match inst.dstTy with
         | .nullTy | .nominal _ | .openAny => true
         | _ => false) = true := by
    intro b blk i inst hblk hinst
    have hi_lt : i < blk.insts.length := by
      cases hlt : decide (i < blk.insts.length) with
      | true => exact of_decide_eq_true hlt
      | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hinst; cases hinst
    have h1 := all_range_iff.mp (hblk_all b blk hblk).1 i hi_lt
    rw [hinst] at h1
    exact Bool.and_eq_true _ _ |>.mp h1
  refine {
    inst_ops_dom := fun b blk i inst hblk hinst op hop =>
      List.all_eq_true.mp (hinst_all b blk i inst hblk hinst).1 op hop
    inst_ty_ok := fun b blk i inst hblk hinst => by
      have ht := (hinst_all b blk i inst hblk hinst).2
      cases hop : inst.op <;> rw [hop] at ht <;> dsimp only at ht ⊢
      · simp only [Bool.and_eq_true, beq_iff_eq] at ht; exact ht
      · simp only [Bool.and_eq_true, beq_iff_eq] at ht; exact ht
      · simp only [Bool.and_eq_true] at ht; exact ⟨ht.1, subStaticTyBool_sound ht.2⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at ht; exact ⟨ht.1.1, ht.1.2, ht.2⟩
      · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ht; exact ht
      · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ht; exact ht
      · rename_i recv slot val mode ann
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ht
        refine ⟨ht.1, ?_⟩
        cases hrx : fn.opTy recv <;> rw [hrx] at ht <;> dsimp only at ht
        all_goals first | cases ht.2 | skip
        rename_i T_rx
        cases hsl : FS.slotTy T_rx slot with
        | none => rw [hsl] at ht; cases ht.2
        | some T_slot =>
          rw [hsl] at ht; dsimp only at ht
          exact ⟨T_rx, T_slot, rfl, hsl, subStaticTyBool_sound ht.2⟩
      · rename_i recv slot
        simp only [Bool.and_eq_true] at ht
        refine ⟨ht.1, ?_⟩
        cases hrx : fn.opTy recv <;> rw [hrx] at ht <;> dsimp only at ht
        all_goals first | cases ht.2 | skip
        rename_i T_rx
        cases hsl : FS.slotTy T_rx slot with
        | none => rw [hsl] at ht; cases ht.2
        | some T_slot =>
          rw [hsl] at ht; dsimp only at ht
          exact ⟨T_rx, T_slot, rfl, hsl, beq_iff_eq.mp ht.2⟩
      · rename_i recv slot
        simp only [Bool.and_eq_true] at ht
        refine ⟨ht.1, ?_⟩
        cases hrx : fn.opTy recv <;> rw [hrx] at ht <;> dsimp only at ht
        all_goals first | cases ht.2 | skip
        rename_i T_rx
        cases hsl : FS.slotTy T_rx slot with
        | none => rw [hsl] at ht; cases ht.2
        | some T_slot =>
          rw [hsl] at ht; dsimp only at ht
          exact ⟨T_rx, T_slot, rfl, hsl, beq_iff_eq.mp ht.2⟩
      · rename_i recv slot
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ht
        refine ⟨ht.1, ?_⟩
        cases hrx : fn.opTy recv <;> rw [hrx] at ht <;> dsimp only at ht
        all_goals first | cases ht.2 | skip
        rename_i T_rx
        cases hsl : FS.slotTy T_rx slot with
        | none => rw [hsl] at ht; cases ht.2
        | some T_slot => exact ⟨T_rx, T_slot, rfl, hsl⟩
      · rename_i src
        simp only [Bool.and_eq_true] at ht
        refine ⟨ht.1, ?_⟩
        cases h1 : fn.opTy src with
        | nominal T =>
          cases h2 : inst.dstTy with
          | weak wt =>
            cases wt with
            | none => rw [h1, h2] at ht; simp at ht
            | some T' =>
              rw [h1, h2] at ht; simp at ht
              exact Or.inl ⟨T, rfl, congrArg (StaticTy.weak ∘ some) ht.2.symm⟩
          | _ => rw [h1, h2] at ht; simp at ht
        | openAny =>
          cases h2 : inst.dstTy with
          | weak wt =>
            cases wt with
            | none => exact Or.inr ⟨rfl, rfl⟩
            | some _ => rw [h1, h2] at ht; simp at ht
          | _ => rw [h1, h2] at ht; simp at ht
        | _ => rw [h1] at ht; simp at ht
      · rename_i wh
        simp only [Bool.and_eq_true] at ht
        refine ⟨ht.1, ?_⟩
        cases h1 : fn.opTy wh with
        | weak wt =>
          cases wt with
          | none =>
            cases h2 : inst.dstTy with
            | openAny => exact Or.inr ⟨rfl, rfl⟩
            | _ => rw [h1, h2] at ht; simp at ht
          | some T =>
            cases h2 : inst.dstTy with
            | nominal T' =>
              rw [h1, h2] at ht; simp at ht
              exact Or.inl ⟨T, rfl, congrArg StaticTy.nominal ht.2.symm⟩
            | _ => rw [h1, h2] at ht; simp at ht
        | _ => rw [h1] at ht; simp at ht
      · rename_i wh
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ht
        refine ⟨ht.1, ?_⟩
        cases h1 : fn.opTy wh with
        | weak wt => exact ⟨wt, rfl⟩
        | _ => rw [h1] at ht; simp at ht
      · simp only [Bool.and_eq_true, beq_iff_eq] at ht
        exact ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
      · rename_i callee args abi
        simp only [Bool.and_eq_true, beq_iff_eq] at ht
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := ht
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · intro hnone
          rw [hnone] at h4
          simp only [Option.isSome_none, Bool.false_or, Bool.not_eq_true'] at h4
          exact h4
        · intro k hbk
          rw [hbk] at h5; dsimp only at h5
          cases ha : args[k]? with
          | none => rw [ha] at h5; cases h5
          | some arg =>
            rw [ha] at h5; dsimp only at h5
            have ⟨hs, hsub⟩ := Bool.and_eq_true _ _ |>.mp h5
            exact ⟨arg, rfl, hs, subStaticTyBool_sound hsub⟩
      · simp only [Bool.and_eq_true] at ht
        refine ⟨ht.1, ?_⟩
        cases h2 : inst.dstTy <;> rw [h2] at ht <;> try dsimp only at ht
        · cases ht.2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨_, rfl⟩)
        · exact Or.inr (Or.inr rfl)
        · cases ht.2
    term_ops_dom := fun b blk hblk op hop =>
      List.all_eq_true.mp (hblk_all b blk hblk).2.1 op hop
    term_ret_ty := fun b blk val hblk hterm => by
      have ht := (hblk_all b blk hblk).2.2
      rw [hterm] at ht; dsimp only at ht
      exact subStaticTyBool_sound ht
    term_jump_ty := fun b blk tgt args hblk hterm => by
      have ht := (hblk_all b blk hblk).2.2
      rw [hterm] at ht; dsimp only at ht
      cases htb : fn.blocks[tgt]? with
      | none => rw [htb] at ht; cases ht
      | some tblk =>
        rw [htb] at ht; dsimp only at ht
        have ⟨hlen, hall⟩ := Bool.and_eq_true _ _ |>.mp ht
        refine ⟨tblk, rfl, beq_iff_eq.mp hlen, fun k a bp ha hbp => ?_⟩
        have hk : k < args.length := by
          cases hlt : decide (k < args.length) with
          | true => exact of_decide_eq_true hlt
          | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at ha; cases ha
        have hok := all_range_iff.mp hall k hk
        rw [ha, hbp] at hok; dsimp only at hok
        exact subStaticTyBool_sound hok
    term_cond_ty := fun b blk cond tT tA fT fA hblk hterm => by
      have ht := (hblk_all b blk hblk).2.2
      rw [hterm] at ht; dsimp only at ht
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨⟨hcond, ht1⟩, ht2⟩ := ht
      refine ⟨hcond, ?_, ?_⟩
      · cases htb : fn.blocks[tT]? with
        | none => rw [htb] at ht1; cases ht1
        | some tblk =>
          rw [htb] at ht1; dsimp only at ht1
          have ⟨hlen, hall⟩ := Bool.and_eq_true _ _ |>.mp ht1
          refine ⟨tblk, rfl, beq_iff_eq.mp hlen, fun k a bp ha hbp => ?_⟩
          have hk : k < tA.length := by
            cases hlt : decide (k < tA.length) with
            | true => exact of_decide_eq_true hlt
            | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at ha; cases ha
          have hok := all_range_iff.mp hall k hk
          rw [ha, hbp] at hok; dsimp only at hok
          exact subStaticTyBool_sound hok
      · cases hfb : fn.blocks[fT]? with
        | none => rw [hfb] at ht2; cases ht2
        | some fblk =>
          rw [hfb] at ht2; dsimp only at ht2
          have ⟨hlen, hall⟩ := Bool.and_eq_true _ _ |>.mp ht2
          refine ⟨fblk, rfl, beq_iff_eq.mp hlen, fun k a bp ha hbp => ?_⟩
          have hk : k < fA.length := by
            cases hlt : decide (k < fA.length) with
            | true => exact of_decide_eq_true hlt
            | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at ha; cases ha
          have hok := all_range_iff.mp hall k hk
          rw [ha, hbp] at hok; dsimp only at hok
          exact subStaticTyBool_sound hok
  }

/-- Backward existence lemma for `runR8Prefix`: if `runR8Prefix TG FS fn b k` succeeds, every `j ≤ k` succeeds. -/
theorem runR8Prefix_le_some {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction} {b k : Nat} {stK : RegId → LinState}
    (h : runR8Prefix TG FS fn b k = some stK) :
    ∀ j ≤ k, ∃ stJ, runR8Prefix TG FS fn b j = some stJ := by
  induction k generalizing stK with
  | zero => intro j hj; cases Nat.le_zero.mp hj; exact ⟨stK, h⟩
  | succ k ih =>
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · unfold runR8Prefix at h
      cases hk : runR8Prefix TG FS fn b k with
      | none => rw [hk] at h; cases h
      | some stP => exact ih hk j (Nat.le_of_lt_succ hlt)
    · exact ⟨stK, h⟩

/-- Step extraction from `runR8Prefix`: if `runR8Prefix TG FS fn b (k + 1) = some stNext`, then
    `runR8Prefix TG FS fn b k = some stCur` and `stepR8Inst TG FS fn ⟨b, k⟩ inst stCur = some stNext`. -/
theorem runR8Prefix_step_eq {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction} {b k : Nat} {blk : Block} {inst : Inst}
    {stCur stNext : RegId → LinState}
    (hblk : fn.blocks[b]? = some blk) (hinst : blk.insts[k]? = some inst)
    (hcur : runR8Prefix TG FS fn b k = some stCur)
    (hnext : runR8Prefix TG FS fn b (k + 1) = some stNext) :
    stepR8Inst TG FS fn ⟨b, k⟩ inst stCur = some stNext := by
  unfold runR8Prefix at hnext
  rw [hcur] at hnext
  have hget : fn.getInst? ⟨b, k⟩ = some inst := by unfold CoreFunction.getInst?; rw [hblk]; exact hinst
  rw [hget] at hnext
  exact hnext

/-- Extracted semantic contract from `checkR8AndWitnesses TG FS fn = true`. -/
structure R8Valid (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction) : Prop where
  entry_param : ∀ r i p, r < fn.numRegs → fn.regDef r = some (.param i) → fn.params[i]? = some p →
    (p.ty.isStrongPtr = false → fn.linIn 0 r = .uninit) ∧
    (p.ty.isStrongPtr = true → p.own = .borrowed → fn.linIn 0 r = .borrowed 0) ∧
    (p.ty.isStrongPtr = true → (p.own = .move ∨ p.own = .moveUnique) → fn.linIn 0 r = .owned 1)
  entry_nonparam : ∀ r, r < fn.numRegs → (∀ i, fn.regDef r ≠ some (.param i)) →
    fn.linIn 0 r = .uninit
  block_end : ∀ b blk, fn.blocks[b]? = some blk →
    ∃ stEnd, runR8Prefix TG FS fn b blk.insts.length = some stEnd ∧
      (∀ op ∈ CoreFunction.termOperands blk.term, checkR8UseOp fn stEnd op = true) ∧
      (∀ tgt args tblk, (tgt, args) ∈ CoreFunction.termEdges blk.term →
        fn.blocks[tgt]? = some tblk →
        ∃ stC stT,
          consumeBranchLin fn tblk.params args stEnd = some stC ∧
          bindBranchParamsLin fn tblk.params stC = some stT ∧
          ∀ r < fn.numRegs, fn.stripCopyAliases r = r → (stT r).le (fn.linIn tgt r) = true)
  elide_witness_ok : ∀ b blk idx inst st recv slot val mode w,
    fn.blocks[b]? = some blk → blk.insts[idx]? = some inst →
    runR8Prefix TG FS fn b idx = some st →
    inst.op = .fieldStore recv slot val mode (.elide w) →
    checkAcyclicWitness TG FS fn st ⟨b, idx⟩ inst recv val w = true

theorem checkR8AndWitnesses_valid {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction}
    (h : checkR8AndWitnesses TG FS fn = true) : R8Valid TG FS fn := by
  unfold checkR8AndWitnesses at h
  have ⟨hentry, hblks⟩ := Bool.and_eq_true _ _ |>.mp h
  refine {
    entry_param := fun r i p hr hdef hp => by
      have h1 := all_range_iff.mp hentry r hr
      rw [hdef] at h1; dsimp only at h1; rw [hp] at h1
      dsimp only at h1
      refine ⟨fun hf => ?_, fun ht hb => ?_, fun ht hm => ?_⟩
      · simp only [hf, Bool.not_false, ite_true, beq_iff_eq] at h1; exact h1
      · simp only [ht, Bool.not_true, Bool.false_eq_true, ite_false, hb, beq_iff_eq] at h1; exact h1
      · rcases hm with hm | hm <;>
          (simp only [ht, Bool.not_true, Bool.false_eq_true, ite_false, hm, beq_iff_eq] at h1; exact h1)
    entry_nonparam := fun r hr hnp => by
      have h1 := all_range_iff.mp hentry r hr
      cases hd : fn.regDef r with
      | none => rw [hd] at h1; exact beq_iff_eq.mp h1
      | some d =>
        cases d with
        | param i => exact absurd hd (hnp i)
        | zeroInit => rw [hd] at h1; exact beq_iff_eq.mp h1
        | blockParam _ _ => rw [hd] at h1; exact beq_iff_eq.mp h1
        | inst _ => rw [hd] at h1; exact beq_iff_eq.mp h1
    block_end := fun b blk hblk => by
      have hb_lt : b < fn.blocks.length := by
        cases hlt : decide (b < fn.blocks.length) with
        | true => exact of_decide_eq_true hlt
        | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hblk; cases hblk
      have h1 := all_range_iff.mp hblks b hb_lt
      rw [hblk] at h1
      dsimp only at h1
      cases hrun : runR8Prefix TG FS fn b blk.insts.length with
      | none => rw [hrun] at h1; cases h1
      | some stEnd =>
        rw [hrun] at h1
        simp only [Bool.and_eq_true] at h1
        obtain ⟨⟨_, huses⟩, hedges⟩ := h1
        refine ⟨stEnd, rfl, fun op hop => List.all_eq_true.mp huses op hop, fun tgt args tblk hedge htblk => ?_⟩
        cases hterm : blk.term with
        | ret _ => rw [hterm] at hedge; simp [CoreFunction.termEdges] at hedge
        | jump _ _ =>
          rw [hterm] at hedges hedge
          have h2 := List.all_eq_true.mp hedges (tgt, args) hedge
          dsimp only at h2
          rw [htblk] at h2; dsimp only at h2
          cases hc : consumeBranchLin fn tblk.params args stEnd with
          | none => rw [hc] at h2; cases h2
          | some stC =>
            rw [hc] at h2; dsimp only at h2
            cases hb : bindBranchParamsLin fn tblk.params stC with
            | none => rw [hb] at h2; cases h2
            | some stT =>
              rw [hb] at h2; dsimp only at h2
              refine ⟨stC, stT, rfl, hb, fun r hr hcanon => ?_⟩
              have h3 := all_range_iff.mp h2 r hr
              simp [hcanon] at h3; exact h3
        | condBranch _ _ _ _ _ =>
          rw [hterm] at hedges hedge
          have h2 := List.all_eq_true.mp hedges (tgt, args) hedge
          dsimp only at h2
          rw [htblk] at h2; dsimp only at h2
          cases hc : consumeBranchLin fn tblk.params args stEnd with
          | none => rw [hc] at h2; cases h2
          | some stC =>
            rw [hc] at h2; dsimp only at h2
            cases hb : bindBranchParamsLin fn tblk.params stC with
            | none => rw [hb] at h2; cases h2
            | some stT =>
              rw [hb] at h2; dsimp only at h2
              refine ⟨stC, stT, rfl, hb, fun r hr hcanon => ?_⟩
              have h3 := all_range_iff.mp h2 r hr
              simp [hcanon] at h3; exact h3
    elide_witness_ok := fun b blk idx inst st recv slot val mode w hblk hinst hrun hop => by
      have hb_lt : b < fn.blocks.length := by
        cases hlt : decide (b < fn.blocks.length) with
        | true => exact of_decide_eq_true hlt
        | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hblk; cases hblk
      have hi_lt : idx < blk.insts.length := by
        cases hlt : decide (idx < blk.insts.length) with
        | true => exact of_decide_eq_true hlt
        | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hinst; cases hinst
      have h1 := all_range_iff.mp hblks b hb_lt
      rw [hblk] at h1
      dsimp only at h1
      cases hrunE : runR8Prefix TG FS fn b blk.insts.length with
      | none => rw [hrunE] at h1; cases h1
      | some stEnd =>
        rw [hrunE] at h1
        simp only [Bool.and_eq_true] at h1
        have hw := all_range_iff.mp h1.1.1 idx hi_lt
        rw [hrun, hinst] at hw; dsimp only at hw; rw [hop] at hw
        exact hw
  }

/-- Transitive closure of `fn.dom`: `ChainDom fn a b` means `a` dominates `b` along a finite
    chain of `fn.dom` edges. Automatically reflexive, transitive, and antisymmetric on reachable blocks! -/
inductive ChainDom (fn : CoreFunction) : BlockId → BlockId → Prop where
  | refl (b : BlockId) : ChainDom fn b b
  | step {a b c : BlockId} : a ∈ fn.dom b → ChainDom fn b c → ChainDom fn a c

theorem ChainDom.trans {fn : CoreFunction} {a b c : BlockId}
    (h1 : ChainDom fn a b) (h2 : ChainDom fn b c) : ChainDom fn a c := by
  induction h1 with
  | refl => exact h2
  | step hab _ ih => exact ChainDom.step hab (ih h2)

theorem chainDom_visited {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hdom : DomValid fn) {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0)
    {a b : BlockId} (hcd : ChainDom fn a b) :
    ∀ k (hk : k < tr.length), tr[k].blk = b →
      ∃ j, ∃ (hle : j ≤ k), (tr[j]'(Nat.lt_of_le_of_lt hle hk)).blk = a := by
  induction hcd with
  | refl => intro k hk hkb; exact ⟨k, Nat.le_refl _, hkb⟩
  | @step x y z hxy _ ih =>
    intro k hk hkz
    obtain ⟨m, hm_le, hmy⟩ := ih k hk hkz
    have hm_lt : m < tr.length := Nat.lt_of_le_of_lt hm_le hk
    obtain ⟨j, hj_le, hjx⟩ := (dominators_trace_visited hdom ht hinitB m hm_lt).2 x (hmy ▸ hxy)
    exact ⟨j, Nat.le_trans hj_le hm_le, hjx⟩

theorem chainDom_antisymm {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hdom : DomValid fn) {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0)
    {a b : BlockId} {k : Nat} (hk : k < tr.length) (hka : tr[k].blk = a)
    (hab : ChainDom fn a b) (hba : ChainDom fn b a) : a = b := by
  obtain ⟨ja, _, hja_le, hja_blk, hja_min⟩ :=
    exists_min_in_range 0 k (P := fun x => ∃ (hx : x < tr.length), tr[x].blk = a)
      ⟨k, Nat.zero_le _, Nat.le_refl _, hk, hka⟩
  obtain ⟨kb0, hkb0_le, hkb0_blk⟩ := chainDom_visited hdom ht hinitB hba k hk hka
  obtain ⟨jb, _, hjb_le, hjb_blk, hjb_min⟩ :=
    exists_min_in_range 0 k (P := fun x => ∃ (hx : x < tr.length), tr[x].blk = b)
      ⟨kb0, Nat.zero_le _, hkb0_le, Nat.lt_of_le_of_lt hkb0_le hk, hkb0_blk⟩
  obtain ⟨j1, hj1_le, hj1_blk⟩ := chainDom_visited hdom ht hinitB hab jb hjb_blk.1 hjb_blk.2
  obtain ⟨j2, hj2_le, hj2_blk⟩ := chainDom_visited hdom ht hinitB hba ja hja_blk.1 hja_blk.2
  have hle1 : ja ≤ jb :=
    Classical.byContradiction fun hgt =>
      hja_min j1 (Nat.zero_le _) (by omega) ⟨Nat.lt_of_le_of_lt hj1_le hjb_blk.1, hj1_blk⟩
  have hle2 : jb ≤ ja :=
    Classical.byContradiction fun hgt =>
      hjb_min j2 (Nat.zero_le _) (by omega) ⟨Nat.lt_of_le_of_lt hj2_le hja_blk.1, hj2_blk⟩
  have heq : ja = jb := Nat.le_antisymm hle1 hle2
  have hst := list_getElem_eq_of_eq hja_blk.1 hjb_blk.1 heq
  exact hja_blk.2.symm.trans ((congrArg ExecState.blk hst).trans hjb_blk.2)

end Layer2AExtraction

/-! ## 5. Layer 2A: `WeakFlagFwd` & Full `WF` Preservation for All Mutator Operations -/

section MutatorWFPreservation

/-- Forward direction of weak-CB header bit soundness: every live weak CB targeting `o` implies
    `r.hasWeak = true` (discharging `MutatorStep.weakRelease` and `WeakUpgrade` uniqueness). -/
def WeakFlagFwd (σ : SafeState) : Prop :=
  ∀ c wr o r, σ.weakCB c = some wr → wr.target = some o → σ.heap o = some r → r.hasWeak = true

/-- Helper: `cascadeReleaseFuel` preserves `weakIds`, never introduces new weak targets,
    and preserves `hasWeak` on surviving objects. -/
theorem cascadeReleaseFuel_weak_pres {TG : TypeGraph} :
    ∀ fuel (σ : SafeState) (Q popped : List ObjId) (pops frees : Nat),
      let σ' := (cascadeReleaseFuel TG fuel σ Q popped pops frees).1
      σ'.weakIds = σ.weakIds ∧
      (∀ cb wr', σ'.weakCB cb = some wr' → ∀ o, wr'.target = some o →
        ∃ wr, σ.weakCB cb = some wr ∧ wr.target = some o) ∧
      (∀ o r', σ'.heap o = some r' → ∃ r, σ.heap o = some r ∧ r'.hasWeak = r.hasWeak) := by
  intro fuel
  induction fuel with
  | zero =>
    intro σ Q popped pops frees
    exact ⟨rfl, fun _ wr' h _ ht => ⟨wr', h, ht⟩, fun _ r' h => ⟨r', h, rfl⟩⟩
  | succ fuel ih =>
    intro σ Q popped pops frees
    cases Q with
    | nil =>
      exact ⟨rfl, fun _ wr' h _ ht => ⟨wr', h, ht⟩, fun _ r' h => ⟨r', h, rfl⟩⟩
    | cons z rest =>
      unfold cascadeReleaseFuel
      dsimp only
      have hstep_weak :
          let res := cascadeStep TG σ z rest
          res.1.weakIds = σ.weakIds ∧
          (∀ cb wr', res.1.weakCB cb = some wr' → ∀ o, wr'.target = some o →
            ∃ wr, σ.weakCB cb = some wr ∧ wr.target = some o) ∧
          (∀ o r', res.1.heap o = some r' → ∃ r, σ.heap o = some r ∧ r'.hasWeak = r.hasWeak) := by
        unfold cascadeStep
        cases hz : σ.heap z with
        | none => exact ⟨rfl, fun _ wr' h _ ht => ⟨wr', h, ht⟩, fun _ r' h => ⟨r', h, rfl⟩⟩
        | some rz =>
          by_cases hgt : rz.rc > 1
          · simp only [hgt, ite_true]
            refine ⟨rfl, fun _ wr' h _ ht => ⟨wr', h, ht⟩, fun o r' hr' => ?_⟩
            unfold SafeState.setRc SafeState.updateObj at hr'
            by_cases ho : o = z
            · subst ho; simp only [ite_true, hz, Option.map_some, Option.some.injEq] at hr'
              subst hr'; exact ⟨rz, hz, rfl⟩
            · simp only [ho, ite_false] at hr'; exact ⟨r', hr', rfl⟩
          · simp only [hgt, ite_false]
            refine ⟨rfl, ?_, ?_⟩
            · intro cb wr' hcb o htar
              simp only [SafeState.deleteObj, Option.map_eq_some_iff] at hcb
              obtain ⟨wr0, hcb0, hwr⟩ := hcb
              by_cases htz : wr0.target = some z
              · simp only [htz, ite_true] at hwr; subst hwr; cases htar
              · simp only [htz, ite_false] at hwr; subst hwr; exact ⟨wr0, hcb0, htar⟩
            · intro o r' hr'
              unfold SafeState.deleteObj at hr'
              by_cases ho : o = z
              · simp [ho] at hr'
              · simp only [ho, ite_false] at hr'; exact ⟨r', hr', rfl⟩
      have hrec := ih (cascadeStep TG σ z rest).1 (cascadeStep TG σ z rest).2.1
        (z :: popped) (pops + 1) (if (cascadeStep TG σ z rest).2.2 then frees + 1 else frees)
      refine ⟨hrec.1.trans hstep_weak.1, ?_, ?_⟩
      · intro cb wr' hcb o htar
        obtain ⟨wr1, hcb1, htar1⟩ := hrec.2.1 cb wr' hcb o htar
        exact hstep_weak.2.1 cb wr1 hcb1 o htar1
      · intro o r' hr'
        obtain ⟨r1, hr1, hw1⟩ := hrec.2.2 o r' hr'
        obtain ⟨r0, hr0, hw0⟩ := hstep_weak.2.2 o r1 hr1
        exact ⟨r0, hr0, hw1.trans hw0⟩

theorem cascadeRelease_weakFlagFwd {TG : TypeGraph} {σ : SafeState} {Q : List ObjId}
    (hflag : WeakFlagFwd σ) : WeakFlagFwd (cascadeRelease TG σ Q).1 := by
  have hp := cascadeReleaseFuel_weak_pres (TG := TG) (Q.length + (σ.G_heap TG).edges.length) σ Q [] 0 0
  intro c wr' o r' hc ht hr'
  obtain ⟨wr, hc0, ht0⟩ := hp.2.1 c wr' hc o ht
  obtain ⟨r, hr0, hw⟩ := hp.2.2 o r' hr'
  rw [hw]; exact hflag c wr o r hc0 ht0 hr0

theorem multiRound_weakFlagFwd {TG : TypeGraph} {σ σ' : SafeState}
    (hspec : MultiRoundSoundSpec TG σ σ') (hflag : WeakFlagFwd σ) : WeakFlagFwd σ' := by
  intro c wr' o r' hc ht hr'
  rw [hspec.weakCB_spec c] at hc
  cases hc0 : σ.weakCB c with
  | none => rw [hc0] at hc; cases hc
  | some wr0 =>
    rw [hc0] at hc
    simp only [Option.map_some, Option.some.injEq] at hc
    subst hc
    cases htar0 : wr0.target with
    | none => simp [htar0] at ht
    | some o0 =>
      rw [htar0] at ht
      by_cases hlive : o0 ∈ σ'.liveIds
      · simp only [hlive, ite_true] at ht
        rw [htar0] at ht; cases ht
        obtain ⟨r0, hr0, _, _, _, hhw⟩ := hspec.surv_pres o hlive r' hr'
        rw [hhw]; exact hflag c wr0 o r0 hc0 htar0 hr0
      · simp only [hlive, ite_false] at ht; cases ht

/-- Helper: `IsDFVS` is preserved whenever edges and witness membership are unchanged. -/
theorem isDFVS_of_same_edges_witnesses {TG : TypeGraph} {σ σ' : SafeState}
    (hdfvs : IsDFVS (σ.G_heap TG) σ.witnesses)
    (hE : ∀ e, e ∈ (σ'.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges)
    (hW : ∀ o, σ'.witnesses o ↔ σ.witnesses o) :
    IsDFVS (σ'.G_heap TG) σ'.witnesses := by
  intro v hcyc
  have hsub : ∀ e ∈ (inducedSubgraph (σ'.G_heap TG) (fun x => ¬ σ'.witnesses x)).edges,
      e ∈ (inducedSubgraph (σ.G_heap TG) (fun x => ¬ σ.witnesses x)).edges := by
    intro e he
    have ⟨he', hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
    exact mem_inducedSubgraph_edges.mpr
      ⟨(hE e).mp he', fun h => hns ((hW _).mpr h), fun h => hnd ((hW _).mpr h)⟩
  exact hdfvs v (hcyc.mono hsub)

/-- `execAlloc` preserves full `WF TG` and `WeakFlagFwd`. -/
theorem execAlloc_preserves_wf {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) (hflag : WeakFlagFwd σ) {o : ObjId} (hfresh : o ∉ σ.liveIds) (t : TypeId) :
    WF TG (execAlloc TG σ o hfresh t) ∧ WeakFlagFwd (execAlloc TG σ o hfresh t) := by
  have hsw := theorem_1_arc_preservation hwf.toStructural (MutatorStep.alloc hfresh t)
  have hE : ∀ e, e ∈ ((execAlloc TG σ o hfresh t).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
    intro e
    simp only [execAlloc, SafeState.G_heap, SafeState.mem_heapEdges_iff]
    constructor
    · rintro ⟨r, hr, hs_slot, hval, _⟩
      by_cases hsrc : e.src = o
      · subst hsrc; simp only [ite_true, Option.some.injEq] at hr; subst hr; simp [hs_slot] at hval
      · simp only [hsrc, ite_false] at hr
        exact ⟨r, hr, hs_slot, hval, hwf.i3_heap_closure e.src r e.slot e.dst hr hs_slot hval⟩
    · rintro ⟨r, hr, hs_slot, hval, hdst⟩
      have hsrc : e.src ≠ o := fun h => hfresh (h ▸ (σ.heap_dom e.src).mp (by simp [hr]))
      exact ⟨r, by simp [hsrc, hr], hs_slot, hval, List.mem_cons_of_mem o hdst⟩
  refine ⟨hsw.toWF (isDFVS_of_same_edges_witnesses hwf.i5_dfvs hE (fun _ => Iff.rfl)), ?_⟩
  intro c wr x r hc ht hr
  simp only [execAlloc] at hc hr
  by_cases hxo : x = o
  · subst hxo
    exact absurd (SafeState.isArc_mem_liveIds ((hwf.i3_weak_closure c wr hc).2 x ht)) hfresh
  · simp only [hxo, ite_false] at hr; exact hflag c wr x r hc ht hr

/-- `execAddRoot` preserves full `WF TG` and `WeakFlagFwd`. -/
theorem execAddRoot_preserves_wf {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) (hflag : WeakFlagFwd σ) {o : ObjId} (ho : o ∈ σ.liveIds) :
    WF TG (execAddRoot σ o) ∧ WeakFlagFwd (execAddRoot σ o) := by
  have hsw := theorem_1_arc_preservation hwf.toStructural (MutatorStep.addRoot ho)
  have hE : ∀ e, e ∈ ((execAddRoot σ o).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
    intro e; unfold execAddRoot
    cases hro : σ.heap o with
    | none => exact Iff.rfl
    | some ro =>
      dsimp only
      cases hi : ro.immortal with
      | true => exact Iff.rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact SafeState.setRc_G_heap_edges TG (σ.incRoot o) o (ro.rc + 1) e
  have hW : ∀ x, (execAddRoot σ o).witnesses x ↔ σ.witnesses x := by
    intro x; unfold execAddRoot SafeState.witnesses
    cases hro : σ.heap o with
    | none => exact Iff.rfl
    | some ro =>
      dsimp only
      cases hi : ro.immortal <;> simp [SafeState.setRc, SafeState.updateObj, SafeState.incRoot]
  refine ⟨hsw.toWF (isDFVS_of_same_edges_witnesses hwf.i5_dfvs hE hW), ?_⟩
  intro c wr x r hc ht hr
  unfold execAddRoot at hc hr
  cases hro : σ.heap o with
  | none => rw [hro] at hc hr; exact hflag c wr x r hc ht hr
  | some ro =>
    rw [hro] at hc hr; dsimp only at hc hr
    cases hi : ro.immortal with
    | true => rw [hi] at hc hr; simp only [ite_true] at hc hr; exact hflag c wr x r hc ht hr
    | false =>
      rw [hi] at hc hr
      simp only [Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj, SafeState.incRoot] at hc hr
      by_cases hxo : x = o
      · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
        subst hr; exact hflag c wr x ro hc ht hro
      · simp only [hxo, ite_false] at hr; exact hflag c wr x r hc ht hr

/-- `execDropRoot` preserves full `WF TG` and `WeakFlagFwd`. -/
theorem execDropRoot_preserves_wf {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) (hflag : WeakFlagFwd σ) {o : ObjId} (hroot : σ.roots o ≥ 1) :
    WF TG (execDropRoot TG σ o) ∧ WeakFlagFwd (execDropRoot TG σ o) := by
  have hsw := theorem_1_arc_preservation hwf.toStructural (MutatorStep.dropRoot hroot)
  refine ⟨hsw.toWF ?_, ?_⟩
  · unfold execDropRoot
    by_cases harc : (σ.decRoot o).isArc o = true
    · simp only [harc, ite_true]
      have harc0 : σ.isArc o = true := harc
      have ho_live : o ∈ σ.liveIds := SafeState.isArc_mem_liveIds harc0
      have hpre : PreReleaseWF TG (σ.decRoot o) [o] := {
        slots_dom := hwf.slots_dom
        modified_accounting := fun x r hr himm => by
          have hacc := hwf.i1_arc_accounting x r hr himm
          change r.rc = inDeg (σ.G_heap TG) x + (if x = o then σ.roots o - 1 else σ.roots x) + [o].count x
          by_cases hxo : x = o
          · subst hxo; simp; omega
          · have hcnt : [o].count x = 0 := by simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hxo)]
            simp only [hxo, ite_false, hcnt, Nat.add_zero]; exact hacc
        i1_immortal := hwf.i1_immortal
        i2_live_pos := hwf.i2_live_pos
        i3_root_closure := fun x hx => by
          by_cases hxo : x = o
          · subst hxo; exact ho_live
          · exact hwf.i3_root_closure x (by simpa [SafeState.decRoot, hxo] using hx)
        i3_heap_closure := hwf.i3_heap_closure
        i3_weak_closure := hwf.i3_weak_closure
        i3_weak_unique := hwf.i3_weak_unique
        i4_disjoint := hwf.i4_disjoint
        i4_subset_cyc := hwf.i4_subset_cyc
        i4_header_bit := hwf.i4_header_bit
        i6_prim_leaf_closure := hwf.i6_prim_leaf_closure
        i6_type_graph := hwf.i6_type_graph
        worklist_arc := fun z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact harc
      }
      have hlem := lemma_1_1_cascadeRelease hpre
      have hdfvs_c := hlem.2.2.2.2.2.2.2.2.2.2.2.1 σ.witnesses hwf.i5_dfvs
      intro w hcyc
      have hsub : ∀ e ∈ (inducedSubgraph ((cascadeRelease TG (σ.decRoot o) [o]).1.G_heap TG)
            (fun x => ¬ (cascadeRelease TG (σ.decRoot o) [o]).1.witnesses x)).edges,
          e ∈ (inducedSubgraph ((cascadeRelease TG (σ.decRoot o) [o]).1.G_heap TG)
            (fun x => ¬ (σ.witnesses x ∧ x ∈ (cascadeRelease TG (σ.decRoot o) [o]).1.liveIds))).edges := by
        intro e he
        have ⟨he', hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
        refine mem_inducedSubgraph_edges.mpr ⟨he', ?_, ?_⟩
        · rintro ⟨hw, hl⟩; apply hns
          rcases hw with hn | ho'
          · exact Or.inl ((hlem.2.2.2.2.2.2.2.1 _).mpr ⟨hn, hl⟩)
          · exact Or.inr ((hlem.2.2.2.2.2.2.2.2.1 _).mpr ⟨ho', hl⟩)
        · rintro ⟨hw, hl⟩; apply hnd
          rcases hw with hn | ho'
          · exact Or.inl ((hlem.2.2.2.2.2.2.2.1 _).mpr ⟨hn, hl⟩)
          · exact Or.inr ((hlem.2.2.2.2.2.2.2.2.1 _).mpr ⟨ho', hl⟩)
      exact hdfvs_c w (hcyc.mono hsub)
    · simp only [harc]; exact hwf.i5_dfvs
  · unfold execDropRoot
    by_cases harc : (σ.decRoot o).isArc o = true
    · simp only [harc, ite_true]; exact cascadeRelease_weakFlagFwd hflag
    · simp only [harc]; exact hflag

/-- `execStoreMoveNullOrOOB` preserves full `WF TG` and `WeakFlagFwd`. -/
theorem execStoreMoveNullOrOOB_preserves_wf {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) (hflag : WeakFlagFwd σ) {y : Val}
    (hy_root : ∀ v, y = Val.ptr v → σ.roots v ≥ 1) :
    WF TG (execStoreMoveNullOrOOB TG σ y) ∧ WeakFlagFwd (execStoreMoveNullOrOOB TG σ y) := by
  unfold execStoreMoveNullOrOOB
  cases y with
  | null => exact ⟨hwf, hflag⟩
  | scalar => exact ⟨hwf, hflag⟩
  | ptr v => exact execDropRoot_preserves_wf hwf hflag (hy_root v rfl)

/-- Helper: `micro4_releaseOld` and `micro5_witnessBarrier` preserve `WeakFlagFwd`. -/
theorem micro4_5_weakFlagFwd {TG : TypeGraph} {σ3 : SafeState} {u : ObjId} {y : Val} {π : StoreBarrierPolicy}
    (zOld : Option Val) (hflag3 : WeakFlagFwd σ3) :
    WeakFlagFwd (micro5_witnessBarrier TG (micro4_releaseOld TG σ3 zOld) u y π) := by
  have hflag4 : WeakFlagFwd (micro4_releaseOld TG σ3 zOld) := by
    unfold micro4_releaseOld
    cases zOld with
    | none => exact hflag3
    | some val =>
      cases val with
      | null | scalar => exact hflag3
      | ptr z =>
        by_cases hz : σ3.isArc z = true
        · simp only [hz, ite_true]; exact cascadeRelease_weakFlagFwd hflag3
        · simp only [hz]; exact hflag3
  unfold micro5_witnessBarrier
  cases π with
  | elide => exact hflag4
  | barrier =>
    cases y with
    | null | scalar => exact hflag4
    | ptr _ =>
      dsimp only
      split
      · unfold SafeState.recordWitness
        split
        · exact hflag4
        · intro c wr x r hc ht hr
          simp only [SafeState.updateObj] at hc hr
          by_cases hxu : x = u
          · subst hxu; simp only [ite_true, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr; exact hflag4 c wr x r0 hc ht hr0
          · simp only [hxu, ite_false] at hr; exact hflag4 c wr x r hc ht hr
      · exact hflag4

/-- Helper: `execStoreCopy` and `execStoreMove` always preserve `WeakFlagFwd` (for ANY policy). -/
theorem execStoreCopy_weakFlagFwd {TG : TypeGraph} {σ : SafeState} {u : ObjId} {s : SlotId} {y : Val}
    {π : StoreBarrierPolicy} (hflag : WeakFlagFwd σ) :
    WeakFlagFwd (execStoreCopy TG σ u s y π) := by
  have hflag1 : WeakFlagFwd (micro1_copy σ y) := by
    unfold micro1_copy
    cases y with
    | null | scalar => exact hflag
    | ptr v =>
      dsimp only
      cases hv : σ.heap v with
      | none => exact hflag
      | some rv =>
        dsimp only
        cases hi : rv.immortal with
        | true => exact hflag
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          intro c wr x r hc ht hr
          simp only [SafeState.setRc, SafeState.updateObj] at hc hr
          by_cases hxv : x = v
          · subst hxv; simp only [ite_true, hv, Option.map_some, Option.some.injEq] at hr
            subst hr; exact hflag c wr x rv hc ht hv
          · simp only [hxv, ite_false] at hr; exact hflag c wr x r hc ht hr
  have hflag3 : WeakFlagFwd (micro3_overwrite (micro1_copy σ y) u s y) := by
    intro c wr x r hc ht hr
    simp only [micro3_overwrite, SafeState.setSlot, SafeState.updateObj] at hc hr
    by_cases hxu : x = u
    · subst hxu; simp only [ite_true, Option.map_eq_some_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr; exact hflag1 c wr x r0 hc ht hr0
    · simp only [hxu, ite_false] at hr; exact hflag1 c wr x r hc ht hr
  exact micro4_5_weakFlagFwd _ hflag3

theorem execStoreMove_weakFlagFwd {TG : TypeGraph} {σ : SafeState} {u : ObjId} {s : SlotId} {y : Val}
    {π : StoreBarrierPolicy} (hflag : WeakFlagFwd σ) :
    WeakFlagFwd (execStoreMove TG σ u s y π) := by
  have hflag1 : WeakFlagFwd (micro1_move σ y) := by
    unfold micro1_move; cases y <;> exact hflag
  have hflag3 : WeakFlagFwd (micro3_overwrite (micro1_move σ y) u s y) := by
    intro c wr x r hc ht hr
    simp only [micro3_overwrite, SafeState.setSlot, SafeState.updateObj] at hc hr
    by_cases hxu : x = u
    · subst hxu; simp only [ite_true, Option.map_eq_some_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr; exact hflag1 c wr x r0 hc ht hr0
    · simp only [hxu, ite_false] at hr; exact hflag1 c wr x r hc ht hr
  exact micro4_5_weakFlagFwd _ hflag3

/-- `execClearSlot` preserves full `WF TG` and `WeakFlagFwd`. -/
theorem execClearSlot_preserves_wf {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) (hflag : WeakFlagFwd σ) {u : ObjId} {ru : ObjRecord} {s : SlotId}
    (hu : σ.heap u = some ru) (hslot : s ∈ TG.strongSlots ru.ty) :
    WF TG (execClearSlot TG σ u s) ∧ WeakFlagFwd (execClearSlot TG σ u s) := by
  have hev : AcyclicWitnessEvidence TG σ u s Val.null :=
    AcyclicWitnessEvidence.leafVal (fun _ h => by cases h)
  have hwf' := theorem_2_3_storeCopy_elide_preserves_wf hwf hu hslot
    (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) hev
  exact ⟨hwf', execStoreCopy_weakFlagFwd hflag⟩

/-- `execWeakDowngrade` preserves full `WF TG` and `WeakFlagFwd`. -/
theorem execWeakDowngrade_preserves_wf {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) (hflag : WeakFlagFwd σ) {o : ObjId} {cbFresh : WeakId}
    (ho_arc : σ.isArc o = true) (hfresh : cbFresh ∉ σ.weakIds) :
    WF TG (execWeakDowngrade σ o cbFresh hfresh) ∧ WeakFlagFwd (execWeakDowngrade σ o cbFresh hfresh) := by
  have hsw := theorem_1_arc_preservation hwf.toStructural (MutatorStep.weakDowngrade ho_arc hfresh)
  refine ⟨hsw.toWF ?_, ?_⟩
  · unfold execWeakDowngrade
    split
    · exact hwf.i5_dfvs
    · have hE : ∀ e, e ∈ ((σ.updateObj o (fun r => { r with hasWeak := true })).G_heap TG).edges ↔
          e ∈ (σ.G_heap TG).edges := by
        intro e; simp only [SafeState.G_heap, SafeState.mem_heapEdges_iff, SafeState.updateObj]
        by_cases hsrc : e.src = o
        · subst hsrc; simp only [ite_true]; cases σ.heap e.src <;> simp
        · simp [hsrc]
      exact isDFVS_of_same_edges_witnesses hwf.i5_dfvs hE (fun _ => Iff.rfl)
  · unfold execWeakDowngrade
    split
    · next cb _ =>
      intro c wr x r hc ht hr
      by_cases hcc : c = cb
      · subst hcc; simp only [ite_true, Option.map_eq_some_iff] at hc
        obtain ⟨wr0, hc0, rfl⟩ := hc; exact hflag c wr0 x r hc0 ht hr
      · simp only [hcc, ite_false] at hc; exact hflag c wr x r hc ht hr
    · intro c wr x r hc ht hr
      simp only [SafeState.updateObj] at hr
      by_cases hcc : c = cbFresh
      · subst hcc; simp only [ite_true, Option.some.injEq] at hc; subst hc
        cases ht
        simp only [ite_true, Option.map_eq_some_iff] at hr
        obtain ⟨r0, _, rfl⟩ := hr; rfl
      · simp only [hcc, ite_false] at hc
        by_cases hxo : x = o
        · subst hxo; simp only [ite_true, Option.map_eq_some_iff] at hr
          obtain ⟨r0, _, rfl⟩ := hr; rfl
        · simp only [hxo, ite_false] at hr; exact hflag c wr x r hc ht hr

/-- `execWeakUpgrade` preserves full `WF TG` and `WeakFlagFwd` (even if `cb` was already freed). -/
theorem execWeakUpgrade_preserves_wf {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) (hflag : WeakFlagFwd σ) (cb : WeakId) :
    WF TG (execWeakUpgrade σ cb) ∧ WeakFlagFwd (execWeakUpgrade σ cb) := by
  unfold execWeakUpgrade
  cases hwr : σ.weakCB cb with
  | none => exact ⟨hwf, hflag⟩
  | some wr =>
    cases wr with
    | mk tar cnt =>
      cases tar with
      | none => exact ⟨hwf, hflag⟩
      | some o =>
        have ho_arc := (hwf.i3_weak_closure cb ⟨some o, cnt⟩ hwr).2 o rfl
        exact execAddRoot_preserves_wf hwf hflag (SafeState.isArc_mem_liveIds ho_arc)

/-- `execWeakRelease` preserves full `WF TG` and `WeakFlagFwd` (even if `cb` was already freed). -/
theorem execWeakRelease_preserves_wf {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) (hflag : WeakFlagFwd σ) (cb : WeakId) :
    WF TG (execWeakRelease σ cb) ∧ WeakFlagFwd (execWeakRelease σ cb) := by
  by_cases hcb : cb ∈ σ.weakIds
  · have hsw := theorem_1_arc_preservation hwf.toStructural (MutatorStep.weakRelease hcb hflag)
    refine ⟨hsw.toWF ?_, ?_⟩
    · unfold execWeakRelease
      split
      · exact hwf.i5_dfvs
      · next wr _ =>
        by_cases hgt : wr.weakCount > 1
        · simp only [hgt, ite_true]; exact hwf.i5_dfvs
        · simp only [hgt, ite_false]
          cases htar : wr.target with
          | none => exact hwf.i5_dfvs
          | some o =>
            have hE : ∀ e, e ∈ ((σ.updateObj o (fun r => { r with hasWeak := false })).G_heap TG).edges ↔
                e ∈ (σ.G_heap TG).edges := by
              intro e; simp only [SafeState.G_heap, SafeState.mem_heapEdges_iff, SafeState.updateObj]
              by_cases hsrc : e.src = o
              · subst hsrc; simp only [ite_true]; cases σ.heap e.src <;> simp
              · simp [hsrc]
            exact isDFVS_of_same_edges_witnesses hwf.i5_dfvs hE (fun _ => Iff.rfl)
    · unfold execWeakRelease
      split
      · exact hflag
      · next wr hwr =>
        by_cases hgt : wr.weakCount > 1
        · simp only [hgt, ite_true]
          intro c wr' x r hc ht hr
          by_cases hcc : c = cb
          · subst hcc; simp only [ite_true, Option.some.injEq] at hc; subst hc
            exact hflag c wr x r hwr ht hr
          · simp only [hcc, ite_false] at hc; exact hflag c wr' x r hc ht hr
        · simp only [hgt, ite_false]
          cases htar : wr.target with
          | none =>
            intro c wr' x r hc ht hr
            by_cases hcc : c = cb
            · simp [hcc] at hc
            · simp only [hcc, ite_false] at hc; exact hflag c wr' x r hc ht hr
          | some o =>
            intro c wr' x r hc ht hr
            by_cases hcc : c = cb
            · simp [hcc] at hc
            · simp only [hcc, ite_false] at hc
              simp only [SafeState.updateObj] at hr
              by_cases hxo : x = o
              · subst hxo
                simp only [ite_true, Option.map_eq_some_iff] at hr
                obtain ⟨ro, hro, rfl⟩ := hr
                have ho_hw : ro.hasWeak = true := hflag cb wr x ro hwr htar hro
                obtain ⟨c0, wr0, hc0, ht0, huniq⟩ := (hwf.i3_weak_unique x ro hro).mp ho_hw
                have heq : c = cb := (huniq c wr' hc ht).trans (huniq cb wr hwr htar).symm
                exact absurd heq hcc
              · simp only [hxo, ite_false] at hr; exact hflag c wr' x r hc ht hr
  · have hnone : σ.weakCB cb = none := by
      cases hc : σ.weakCB cb with
      | none => rfl
      | some wr => exact absurd ((σ.weakCB_dom cb).mp (by simp [hc])) hcb
    unfold execWeakRelease
    split
    · exact ⟨hwf, hflag⟩
    · next wr hwr => rw [hnone] at hwr; cases hwr

/-- **Unconditional Barrier-Store `WF` Preservation (`store_barrier_preserves_wf_any`)**:
    Works for ANY receiver `u` (both `σ.isCycObj TG u = true` via `store_barrier_preserves_wf`
    AND `σ.isCycObj TG u = false` via `lemma_2_0_cycle_homogeneity_graph`, where `u` cannot lie on
    any cycle in `G_heap(σ_3)` so `μ_5` being a no-op still preserves `(I5)` `IsDFVS`). -/
theorem store_barrier_preserves_wf_any {TG : TypeGraph} {σ σ1 σ3 : SafeState}
    {u : ObjId} {ru : ObjRecord} {s : SlotId} {y : Val}
    (hwf : WF TG σ) (hu : σ.heap u = some ru)
    (hslot : s ∈ TG.strongSlots ru.ty)
    (hy_live : ∀ v, y = Val.ptr v → v ∈ σ.liveIds)
    (hcompat : StoreTypeCompat TG σ u y)
    (h1_edges : ∀ e, e ∈ (σ1.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges)
    (h1_live : σ1.liveIds = σ.liveIds)
    (h1_w : ∀ o, σ1.witnesses o ↔ σ.witnesses o)
    (hu1 : ∃ ru1, σ1.heap u = some ru1 ∧ ru1.ty = ru.ty)
    (h3_eq : σ3 = micro3_overwrite σ1 u s y)
    (zOld : Option Val)
    (hpre : PreReleaseWF TG σ3
      (match zOld with | some (Val.ptr z) => if σ3.isArc z then [z] else [] | _ => []))
    (hlive : SafeState.Reach_heap TG σ3 u ∨ Adj (σ3.G_heap TG) u u) :
    WF TG (micro5_witnessBarrier TG (micro4_releaseOld TG σ3 zOld) u y .barrier) := by
  by_cases hcyc : σ.isCycObj TG u = true
  · exact store_barrier_preserves_wf hwf hu hslot h1_edges h1_live h1_w hu1 h3_eq zOld hpre hlive
      (fun _ _ => hcyc)
  · -- `σ.isCycObj TG u = false`: `TG.MayCycle ru.ty = false`, so `u` CANNOT lie on any cycle in `σ3`!
    have hsw := micro4_5_preserves_structural (u := u) (y := y) .barrier hpre
    apply hsw.toWF
    obtain ⟨ru1, hru1, hty1⟩ := hu1
    have hslot1 : s ∈ TG.strongSlots ru1.ty := hty1 ▸ hslot
    have h3_w : ∀ o, σ3.witnesses o ↔ σ.witnesses o := fun o => by rw [h3_eq]; exact h1_w o
    have hu_not_may : TG.MayCycle ru.ty = false := by
      have himm : ru.immortal = false := by
        cases hi : ru.immortal with
        | false => rfl
        | true =>
          have hnil := (hwf.i1_immortal u ru hu hi).2.1
          rw [hnil] at hslot; cases hslot
      have hcycf : σ.isCycObj TG u = false := Bool.eq_false_iff.mpr hcyc
      simpa [SafeState.isCycObj, hu, himm] using hcycf
    -- First show `IsDFVS (σ3.G_heap TG) σ3.witnesses`!
    have hdfvs3 : IsDFVS (σ3.G_heap TG) σ3.witnesses := by
      cases y with
      | null =>
        intro w hcycw
        have hE : ∀ e ∈ (inducedSubgraph (σ3.G_heap TG) (fun x => ¬ σ3.witnesses x)).edges,
            e ∈ (inducedSubgraph (σ.G_heap TG) (fun x => ¬ σ.witnesses x)).edges := by
          intro e he
          have ⟨he3, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
          rw [h3_eq] at he3
          rcases (SafeState.setSlot_G_heap_edges TG σ1 hru1 hslot1 Val.null e).mp he3 with
            ⟨_, _, hbad, _⟩ | ⟨he1, _⟩
          · cases hbad
          · exact mem_inducedSubgraph_edges.mpr
              ⟨(h1_edges e).mp he1, fun hw => hns ((h3_w _).mpr hw), fun hw => hnd ((h3_w _).mpr hw)⟩
        exact hwf.i5_dfvs w (hcycw.mono hE)
      | scalar =>
        intro w hcycw
        have hE : ∀ e ∈ (inducedSubgraph (σ3.G_heap TG) (fun x => ¬ σ3.witnesses x)).edges,
            e ∈ (inducedSubgraph (σ.G_heap TG) (fun x => ¬ σ.witnesses x)).edges := by
          intro e he
          have ⟨he3, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
          rw [h3_eq] at he3
          rcases (SafeState.setSlot_G_heap_edges TG σ1 hru1 hslot1 Val.scalar e).mp he3 with
            ⟨_, _, hbad, _⟩ | ⟨he1, _⟩
          · cases hbad
          · exact mem_inducedSubgraph_edges.mpr
              ⟨(h1_edges e).mp he1, fun hw => hns ((h3_w _).mpr hw), fun hw => hnd ((h3_w _).mpr hw)⟩
        exact hwf.i5_dfvs w (hcycw.mono hE)
      | ptr v0 =>
        have hv0_live : v0 ∈ σ.liveIds := hy_live v0 rfl
        have hsome_v0 : (σ.heap v0).isSome := (σ.heap_dom v0).mpr hv0_live
        cases hrv0 : σ.heap v0 with
        | none => simp [hrv0] at hsome_v0
        | some rv0 =>
          have hu_mem : u ∈ (σ.G_heap TG).verts := (σ.heap_dom u).mp (by simp [hu])
          let tyOf : ObjId → TypeId := fun o => match σ.heap o with | some r => r.ty | none => TG.vTop
          have hsound0 : TypeGraphSound TG (σ.G_heap TG) tyOf := hwf.toTypeGraphSound
          have hsound' : TypeGraphSound TG (addEdge (σ.G_heap TG) ⟨u, s, v0⟩ hu_mem hv0_live) tyOf := by
            constructor
            · intro e he hprim
              cases mem_addEdge_edges.mp he with
              | inl heq =>
                subst heq; simp only [tyOf, hu, hrv0] at hprim ⊢
                exact (hcompat ru v0 rv0 hu rfl hrv0).1 hprim
              | inr hin => exact hsound0.1 e hin hprim
            · intro e he hnp
              cases mem_addEdge_edges.mp he with
              | inl heq =>
                subst heq; simp only [tyOf, hu, hrv0] at hnp ⊢
                exact (hcompat ru v0 rv0 hu rfl hrv0).2 hnp
              | inr hin => exact hsound0.2 e hin hnp
          have hdfvs_add : IsDFVS (addEdge (σ.G_heap TG) ⟨u, s, v0⟩ hu_mem hv0_live) σ.witnesses :=
            Classical.byContradiction fun hbreak => by
              obtain ⟨⟨C, he_in, _⟩, _, _, _⟩ :=
                theorem_2_1a_necessary_conditions hwf.i5_dfvs hu_mem hv0_live hsound' hbreak
              have hu_in_C : u ∈ C.verts := (C.edges_endpoints_mem he_in).1
              have hhom := (lemma_2_0_cycle_homogeneity_graph hsound' C).1 u hu_in_C
              simp only [tyOf, hu] at hhom
              rw [hhom.2.2] at hu_not_may; cases hu_not_may
          intro w hcycw
          have hE : ∀ e ∈ (inducedSubgraph (σ3.G_heap TG) (fun x => ¬ σ3.witnesses x)).edges,
              e ∈ (inducedSubgraph (addEdge (σ.G_heap TG) ⟨u, s, v0⟩ hu_mem hv0_live)
                (fun x => ¬ σ.witnesses x)).edges := by
            intro e he
            have ⟨he3, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
            rw [h3_eq] at he3
            refine mem_inducedSubgraph_edges.mpr
              ⟨?_, fun hw => hns ((h3_w _).mpr hw), fun hw => hnd ((h3_w _).mpr hw)⟩
            rcases (SafeState.setSlot_G_heap_edges TG σ1 hru1 hslot1 (Val.ptr v0) e).mp he3 with
              ⟨hsrc, hsl, hval, _⟩ | ⟨he1, _⟩
            · cases hval
              have he_eq : e = ⟨u, s, e.dst⟩ := by cases e; cases hsrc; cases hsl; rfl
              exact mem_addEdge_edges.mpr (Or.inl he_eq)
            · exact mem_addEdge_edges.mpr (Or.inr ((h1_edges e).mp he1))
          exact hdfvs_add w (hcycw.mono hE)
    -- Push `hdfvs3` through `μ_4` (`CascadeRelease`), and observe `μ_5` is a no-op (or only adds witnesses)!
    let σ4 := micro4_releaseOld TG σ3 zOld
    have hdfvs4 : IsDFVS (σ4.G_heap TG) σ4.witnesses := by
      unfold σ4 micro4_releaseOld
      cases zOld with
      | none => exact hdfvs3
      | some val =>
        cases val with
        | null | scalar => exact hdfvs3
        | ptr z =>
          by_cases hz : σ3.isArc z = true
          · simp only [hz, ite_true] at hpre ⊢
            have hlem := lemma_1_1_cascadeRelease hpre
            have hdfvs_c := hlem.2.2.2.2.2.2.2.2.2.2.2.1 _ hdfvs3
            intro w hcycw
            have hE : ∀ e ∈ (inducedSubgraph ((cascadeRelease TG σ3 [z]).1.G_heap TG)
                  (fun x => ¬ (cascadeRelease TG σ3 [z]).1.witnesses x)).edges,
                e ∈ (inducedSubgraph ((cascadeRelease TG σ3 [z]).1.G_heap TG)
                  (fun x => ¬ (σ3.witnesses x ∧ x ∈ (cascadeRelease TG σ3 [z]).1.liveIds))).edges := by
              intro e he
              have ⟨he4, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
              refine mem_inducedSubgraph_edges.mpr ⟨he4, ?_, ?_⟩
              · rintro ⟨hw, hl⟩; apply hns
                rcases hw with hn | ho
                · exact Or.inl ((hlem.2.2.2.2.2.2.2.1 _).mpr ⟨hn, hl⟩)
                · exact Or.inr ((hlem.2.2.2.2.2.2.2.2.1 _).mpr ⟨ho, hl⟩)
              · rintro ⟨hw, hl⟩; apply hnd
                rcases hw with hn | ho
                · exact Or.inl ((hlem.2.2.2.2.2.2.2.1 _).mpr ⟨hn, hl⟩)
                · exact Or.inr ((hlem.2.2.2.2.2.2.2.2.1 _).mpr ⟨ho, hl⟩)
            exact hdfvs_c w (hcycw.mono hE)
          · simp only [hz]; exact hdfvs3
    unfold micro5_witnessBarrier
    cases y with
    | null | scalar => exact hdfvs4
    | ptr _ =>
      dsimp only
      change IsDFVS ((if σ4.isCycObj TG u then σ4.recordWitness u else σ4).G_heap TG)
        (if σ4.isCycObj TG u then σ4.recordWitness u else σ4).witnesses
      by_cases hcyc4 : σ4.isCycObj TG u = true
      · simp only [hcyc4, ite_true]
        have hrec := recordWitness_preserves_structural (micro4_5_preserves_structural (u := u) (y := Val.null) .elide hpre) hcyc4
        intro w hcycw
        have hE : ∀ e ∈ (inducedSubgraph ((σ4.recordWitness u).G_heap TG) (fun x => ¬ (σ4.recordWitness u).witnesses x)).edges,
            e ∈ (inducedSubgraph (σ4.G_heap TG) (fun x => ¬ σ4.witnesses x)).edges := by
          intro e he
          have ⟨he', hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
          exact mem_inducedSubgraph_edges.mpr
            ⟨(hrec.2.1 e).mp he', fun h => hns ((hrec.2.2 _).mpr (Or.inl h)), fun h => hnd ((hrec.2.2 _).mpr (Or.inl h))⟩
        exact hdfvs4 w (hcycw.mono hE)
      · simp only [hcyc4]; exact hdfvs4

/-- Wrapper: `execStoreCopy` with `.barrier` preserves full `WF TG` for ANY receiver `u`. -/
theorem execStoreCopy_barrier_preserves_wf {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {u : ObjId} {ru : ObjRecord} (hu : σ.heap u = some ru)
    {s : SlotId} (hslot : s ∈ TG.strongSlots ru.ty) {y : Val}
    (hy_live : ∀ v, y = Val.ptr v → v ∈ σ.liveIds)
    (hcompat : StoreTypeCompat TG σ u y)
    (hlive : SafeState.Reach_heap TG (micro3_overwrite (micro1_copy σ y) u s y) u ∨
             Adj ((micro3_overwrite (micro1_copy σ y) u s y).G_heap TG) u u) :
    WF TG (execStoreCopy TG σ u s y .barrier) := by
  unfold execStoreCopy; dsimp only
  have hpre := storeCopy_preRelease hwf.toStructural hu hslot hy_live hcompat
  have h1_edges : ∀ e, e ∈ ((micro1_copy σ y).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
    intro e; unfold micro1_copy
    cases y with
    | null | scalar => exact Iff.rfl
    | ptr v =>
      dsimp only
      cases σ.heap v with
      | none => exact Iff.rfl
      | some rv =>
        cases h : rv.immortal with
        | false => simp only [h, Bool.false_eq_true, ite_false]; exact SafeState.setRc_G_heap_edges TG σ v (rv.rc + 1) e
        | true => simp only [h, ite_true]
  have h1_live : (micro1_copy σ y).liveIds = σ.liveIds := by
    unfold micro1_copy; cases y with
    | null | scalar => rfl
    | ptr v => dsimp only; cases σ.heap v with | none => rfl | some rv => dsimp only; cases rv.immortal <;> rfl
  have h1_w : ∀ o, (micro1_copy σ y).witnesses o ↔ σ.witnesses o := by
    intro o; unfold micro1_copy SafeState.witnesses
    cases y with
    | null | scalar => exact Iff.rfl
    | ptr v => dsimp only; cases σ.heap v with | none => exact Iff.rfl | some rv => dsimp only; cases rv.immortal <;> simp [SafeState.setRc, SafeState.updateObj]
  have hu1 : ∃ ru1, (micro1_copy σ y).heap u = some ru1 ∧ ru1.ty = ru.ty := by
    unfold micro1_copy; cases y with
    | null | scalar => exact ⟨ru, hu, rfl⟩
    | ptr v =>
      dsimp only
      cases hv : σ.heap v with
      | none => exact ⟨ru, hu, rfl⟩
      | some rv =>
        dsimp only
        cases hi : rv.immortal with
        | true => exact ⟨ru, hu, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj]
          by_cases huv : u = v
          · subst huv; simp only [ite_true, hu, Option.map_some]; exact ⟨_, rfl, rfl⟩
          · simp only [huv, ite_false]; exact ⟨ru, hu, rfl⟩
  exact store_barrier_preserves_wf_any hwf hu hslot hy_live hcompat h1_edges h1_live h1_w hu1 rfl _ hpre hlive

/-- Wrapper: `execStoreMove` with `.barrier` preserves full `WF TG` for ANY receiver `u`. -/
theorem execStoreMove_barrier_preserves_wf {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {u : ObjId} {ru : ObjRecord} (hu : σ.heap u = some ru)
    {s : SlotId} (hslot : s ∈ TG.strongSlots ru.ty) {y : Val}
    (hy_root : ∀ v, y = Val.ptr v → σ.roots v ≥ 1)
    (hcompat : StoreTypeCompat TG σ u y)
    (hlive : SafeState.Reach_heap TG (micro3_overwrite (micro1_move σ y) u s y) u ∨
             Adj ((micro3_overwrite (micro1_move σ y) u s y).G_heap TG) u u) :
    WF TG (execStoreMove TG σ u s y .barrier) := by
  unfold execStoreMove; dsimp only
  have hpre := storeMove_preRelease hwf.toStructural hu hslot hy_root hcompat
  have hy_live : ∀ v, y = Val.ptr v → v ∈ σ.liveIds := fun v hv => hwf.i3_root_closure v (hy_root v hv)
  have h1_edges : ∀ e, e ∈ ((micro1_move σ y).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
    intro e; unfold micro1_move; cases y <;> exact Iff.rfl
  have h1_live : (micro1_move σ y).liveIds = σ.liveIds := by
    unfold micro1_move; cases y <;> rfl
  have h1_w : ∀ o, (micro1_move σ y).witnesses o ↔ σ.witnesses o := by
    intro o; unfold micro1_move SafeState.witnesses; cases y <;> exact Iff.rfl
  have hu1 : ∃ ru1, (micro1_move σ y).heap u = some ru1 ∧ ru1.ty = ru.ty := by
    unfold micro1_move; cases y <;> exact ⟨ru, hu, rfl⟩
  exact store_barrier_preserves_wf_any hwf hu hslot hy_live hcompat h1_edges h1_live h1_w hu1 rfl _ hpre hlive

end MutatorWFPreservation

/-! ## 6. Layer 2B-1: `LinSound`, `InitFrameInv`, `FrameInv`, `RegDomLoc`, and E4 Receiver Anchoring -/

section FrameInvariantAndAnchoring

/-- Single-register static-to-dynamic multiplicity agreement predicate. -/
def LinMultMatch (m : Nat) : LinState → Prop
  | .owned c => m = c ∧ c ≥ 1
  | .borrowed k => m = k
  | .uninit => m = 0
  | .consumed => m = 0
  | .severed => m = 0
  | .maybeConsumed => True

/-- Static-to-dynamic R8 linearity agreement between `st.ownedMult` and `lin` on canonical roots. -/
def LinSound (fn : CoreFunction) (st : ExecState) (lin : RegId → LinState) : Prop :=
  ∀ r < fn.numRegs, fn.stripCopyAliases r = r → LinMultMatch (st.ownedMult r) (lin r)

/-- Conditionally-live runtime soundness of un-severed slot-borrows (`CoreOp.borrowFieldLoad`):
    every canonical slot-borrow register `r` (`slotBorrowOf r = some (bRecv, bSlot)`) whose R8 state
    is `.borrowed k` (for ANY `k : Nat`, closing `Retain → Overwrite → Release → Use`) holds `.ptr o`
    only when `bRecv` holds `.ptr u` and, whenever `u` is live in `st.heap`, `u`'s slot `bSlot`
    still holds `Val.ptr o`. -/
def SlotBorrowSound (fn : CoreFunction) (st : ExecState) (lin : RegId → LinState) : Prop :=
  ∀ r < fn.numRegs, fn.stripCopyAliases r = r →
    (∃ k, lin r = .borrowed k) →
    ∀ bRecv bSlot, fn.slotBorrowOf r = some (bRecv, bSlot) →
      ∀ o, st.regs r = some (.ptr o) →
        ∃ u, st.regs bRecv = some (.ptr u) ∧
          ∀ ru, st.heap.heap u = some ru → ru.slots bSlot = some (Val.ptr o)

/-- Parameterized Tier-2 phi-borrow soundness wrt multiplicity map `m`:
    every canonical `.borrowed` block-param register `r` (`isPhiBorrowDef r = true`) still in
    `LinState.borrowed 0` holding `.ptr o` is reachable in `st.heap.G_heap TG` from an anchor `w`
    with `st.extRoots w + regRootCount fn st.regs m w ≥ 1` and `o ∈ st.heap.liveIds`. -/
def PhiBorrowSoundWithMult (TG : TypeGraph) (fn : CoreFunction) (st : ExecState)
    (m : RegId → Nat) (lin : RegId → LinState) : Prop :=
  ∀ r < fn.numRegs, fn.stripCopyAliases r = r → fn.isPhiBorrowDef r = true →
    lin r = .borrowed 0 → ∀ o, st.regs r = some (.ptr o) →
      ∃ w, st.extRoots w + regRootCount fn st.regs m w ≥ 1 ∧
        Reach (st.heap.G_heap TG) w o ∧ o ∈ st.heap.liveIds

/-- Runtime soundness of un-severed Tier-2 phi-borrows (`PhiBorrowSound`). -/
def PhiBorrowSound (TG : TypeGraph) (fn : CoreFunction) (st : ExecState) (lin : RegId → LinState) : Prop :=
  PhiBorrowSoundWithMult TG fn st st.ownedMult lin

theorem linState_le_borrowed_iff {a : LinState} {k : Nat} :
    a.le (.borrowed k) = true → a = .borrowed k := by
  intro hle
  by_cases heq : a = .borrowed k
  · exact heq
  · unfold LinState.le LinState.join at hle
    dsimp only at hle
    have hbe : (a == .borrowed k) = false := beq_eq_false_iff_ne.mpr heq
    rw [hbe] at hle; simp only [Bool.false_eq_true, ite_false] at hle
    cases a with
    | uninit | consumed | severed =>
      cases k <;> simp [LinState.isZeroMult] at hle
    | owned _ | maybeConsumed =>
      cases k <;> simp [LinState.isZeroMult] at hle
    | borrowed j =>
      cases j <;> cases k <;> simp [LinState.isZeroMult] at hle

theorem slotBorrowSound_mono {fn : CoreFunction} {st : ExecState} {s1 s2 : RegId → LinState}
    (hsb : SlotBorrowSound fn st s1)
    (hle : ∀ r < fn.numRegs, fn.stripCopyAliases r = r → (s1 r).le (s2 r) = true) :
    SlotBorrowSound fn st s2 := by
  intro r hr hcan ⟨k, hk2⟩ bRecv bSlot hsbR o ho
  have hk1 : s1 r = .borrowed k := linState_le_borrowed_iff (hk2 ▸ hle r hr hcan)
  exact hsb r hr hcan ⟨k, hk1⟩ bRecv bSlot hsbR o ho

theorem phiBorrowSound_mono {TG : TypeGraph} {fn : CoreFunction} {st : ExecState} {s1 s2 : RegId → LinState}
    (hpb : PhiBorrowSound TG fn st s1)
    (hle : ∀ r < fn.numRegs, fn.stripCopyAliases r = r → (s1 r).le (s2 r) = true) :
    PhiBorrowSound TG fn st s2 := by
  intro r hr hcan hphi h0 o ho
  have h1 : s1 r = .borrowed 0 := linState_le_borrowed_iff (h0 ▸ hle r hr hcan)
  exact hpb r hr hcan hphi h1 o ho

theorem linMultMatch_severSlotState {m : Nat} {s : LinState} (h : LinMultMatch m s) :
    LinMultMatch m (severSlotState s) := by
  cases s with
  | borrowed k =>
    cases k with
    | zero => exact h
    | succ k' => exact ⟨h, Nat.succ_pos _⟩
  | uninit | owned _ | consumed | severed | maybeConsumed => exact h

theorem severSlotState_ne_borrowed (s : LinState) (k : Nat) :
    severSlotState s ≠ .borrowed k := by
  cases s with
  | borrowed j => cases j <;> simp [severSlotState]
  | uninit | owned _ | consumed | severed | maybeConsumed => simp [severSlotState]

theorem linSound_severAllPhiBorrows {fn : CoreFunction} {st : ExecState} {lin : RegId → LinState}
    (h : LinSound fn st lin) :
    LinSound fn st (severAllPhiBorrows fn lin) := by
  intro r hr hcan
  unfold severAllPhiBorrows
  split
  · exact linMultMatch_severSlotState (h r hr hcan)
  · exact h r hr hcan

theorem severAllPhiBorrows_ne_borrowed {fn : CoreFunction} {lin : RegId → LinState} {r : RegId}
    (hphi : fn.isPhiBorrowDef r = true) (k : Nat) :
    severAllPhiBorrows fn lin r ≠ .borrowed k := by
  unfold severAllPhiBorrows
  simp only [hphi, ite_true]
  exact severSlotState_ne_borrowed _ k

theorem severAllPhiBorrows_borrowed_inv {fn : CoreFunction} {lin : RegId → LinState} {r : RegId} {j : Nat}
    (h : severAllPhiBorrows fn lin r = .borrowed j) : lin r = .borrowed j := by
  unfold severAllPhiBorrows at h
  by_cases hp : fn.isPhiBorrowDef r = true
  · simp only [hp, ite_true] at h; exact absurd h (severSlotState_ne_borrowed _ _)
  · simp only [hp] at h; exact h

theorem consumeLinState_severSlotState_isSome {a : LinState}
    (h : (consumeLinState (severSlotState a)).isSome = true) :
    (consumeLinState a).isSome = true := by
  cases a with
  | borrowed k => cases k with | zero => cases h | succ _ => rfl
  | owned c => exact h
  | uninit | consumed | severed | maybeConsumed => cases h

theorem consumeLinState_severAllPhiBorrows_isSome {fn : CoreFunction} {lin : RegId → LinState} {r : RegId}
    (h : (consumeLinState (severAllPhiBorrows fn lin r)).isSome = true) :
    (consumeLinState (lin r)).isSome = true := by
  unfold severAllPhiBorrows at h
  by_cases hp : fn.isPhiBorrowDef r = true
  · simp only [hp, ite_true] at h; exact consumeLinState_severSlotState_isSome h
  · simp only [hp] at h; exact h

theorem extPinnedBPs_valid {fn : CoreFunction} {r : RegId}
    (h : fn.extPinnedBPs.contains r = true) :
    fn.extPinnedBPValid fn.extPinnedBPs r = true := by
  unfold CoreFunction.extPinnedBPs at h ⊢
  dsimp only at h ⊢
  split at h
  · next hclosed =>
    simp only [hclosed, ite_true]
    exact List.all_eq_true.mp hclosed r (list_contains_iff_mem.mp h)
  · simp at h

theorem extPinnedBPs_contains_false_of_not_blockParam {fn : CoreFunction} {r : RegId}
    (h : ∀ b i, fn.regDef r ≠ some (.blockParam b i)) :
    fn.extPinnedBPs.contains r = false := by
  cases hc : fn.extPinnedBPs.contains r with
  | false => rfl
  | true =>
    have hv := extPinnedBPs_valid hc
    unfold CoreFunction.extPinnedBPValid at hv
    cases hd : fn.regDef r with
    | none => rw [hd] at hv; cases hv
    | some rd =>
      rw [hd] at hv
      cases rd with
      | blockParam b i => exact absurd hd (h b i)
      | param _ | zeroInit | inst _ => cases hv

theorem isPhiBorrowDef_slotBorrowOf_none {fn : CoreFunction} {r : RegId}
    (hcan : fn.stripCopyAliases r = r) (hphi : fn.isPhiBorrowDef r = true) :
    fn.slotBorrowOf r = none := by
  simp only [CoreFunction.isPhiBorrowDef, hcan] at hphi
  simp only [CoreFunction.slotBorrowOf, hcan]
  cases hd : fn.regDef r with
  | none => simp [hd] at hphi
  | some rd =>
    cases rd with
    | blockParam _ _ => simp
    | param _ | zeroInit | inst _ => simp [hd] at hphi

theorem isPhiBorrowDef_ne_inst_dst {fn : CoreFunction} (hreg : RegDefsValid fn)
    {b : BlockId} {blk : Block} {i : Nat} {inst : Inst} {dst r : RegId}
    (hblk : fn.blocks[b]? = some blk) (hinst : blk.insts[i]? = some inst)
    (hdst : inst.dst = some dst) (hcan : fn.stripCopyAliases r = r)
    (hphi : fn.isPhiBorrowDef r = true) : r ≠ dst := by
  intro heq; subst heq
  have hdef := (hreg.inst_dst_ok b blk i inst r hblk hinst hdst).2.1
  simp only [CoreFunction.isPhiBorrowDef, hcan, hdef] at hphi
  cases hphi

theorem linSound_severOnDef {fn : CoreFunction} {st : ExecState} {lin : RegId → LinState}
    (h : LinSound fn st lin) (dst : RegId) :
    LinSound fn st (severOnDef fn dst lin) := by
  intro r hr hcan
  unfold severOnDef
  cases fn.slotBorrowOf r with
  | none => exact h r hr hcan
  | some p =>
    dsimp only
    split
    · exact linMultMatch_severSlotState (h r hr hcan)
    · exact h r hr hcan

theorem linSound_severOnWrite {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction}
    {st : ExecState} {lin : RegId → LinState}
    (h : LinSound fn st lin) (recv : Operand) (slot : SlotId) :
    LinSound fn st (severOnWrite TG FS fn recv slot lin) := by
  intro r hr hcan
  unfold severOnWrite
  cases fn.slotBorrowOf r with
  | none => exact h r hr hcan
  | some p =>
    dsimp only
    split
    · exact linMultMatch_severSlotState (h r hr hcan)
    · exact h r hr hcan

theorem linSound_severAllSlotBorrows {fn : CoreFunction} {st : ExecState} {lin : RegId → LinState}
    (h : LinSound fn st lin) :
    LinSound fn st (severAllSlotBorrows fn lin) := by
  intro r hr hcan
  unfold severAllSlotBorrows
  cases fn.slotBorrowOf r with
  | none => exact h r hr hcan
  | some _ => exact linMultMatch_severSlotState (h r hr hcan)

theorem consumeLinState_borrowed_inv {a : LinState} {k : Nat}
    (h : consumeLinState a = some (.borrowed k)) : a = .borrowed (k + 1) := by
  cases a with
  | borrowed c =>
    unfold consumeLinState at h
    by_cases hc : c ≥ 1
    · simp only [hc, ite_true, Option.some.injEq, LinState.borrowed.injEq] at h
      exact congrArg LinState.borrowed (by omega)
    · simp [hc] at h
  | owned c =>
    unfold consumeLinState at h
    by_cases h1 : c > 1
    · simp [h1] at h
    · simp only [h1, ite_false] at h
      by_cases h2 : c = 1 <;> simp [h2] at h
  | uninit | consumed | severed | maybeConsumed => cases h

theorem retainLinState_borrowed_inv {a : LinState} {k : Nat}
    (h : retainLinState a = some (.borrowed k)) : ∃ j, a = .borrowed j := by
  cases a with
  | borrowed j => exact ⟨j, rfl⟩
  | owned c => unfold retainLinState at h; by_cases hc : c ≥ 1 <;> simp [hc] at h
  | uninit | consumed | severed | maybeConsumed => cases h

theorem linMultMatch_zero_of_isZeroMult {m : Nat} {a : LinState}
    (h : LinMultMatch m a) (hz : a.isZeroMult = true) : m = 0 := by
  cases a with
  | uninit | consumed | severed => exact h
  | borrowed k => cases k with | zero => exact h | succ _ => cases hz
  | owned _ | maybeConsumed => cases hz

theorem linSound_mono {fn : CoreFunction} {st : ExecState} {s1 s2 : RegId → LinState}
    (hs : LinSound fn st s1)
    (hle : ∀ r < fn.numRegs, fn.stripCopyAliases r = r → (s1 r).le (s2 r) = true) :
    LinSound fn st s2 := by
  intro r hr hcan
  have h1 := hs r hr hcan
  have hle' := hle r hr hcan
  by_cases heq : s1 r = s2 r
  · rw [← heq]; exact h1
  · unfold LinState.le LinState.join at hle'
    dsimp only at hle'
    have hbe : (s1 r == s2 r) = false := beq_eq_false_iff_ne.mpr heq
    rw [hbe] at hle'
    simp only [Bool.false_eq_true, ite_false] at hle'
    generalize s1 r = a at h1 hle' heq
    generalize s2 r = b at hle' heq ⊢
    cases a <;> cases b <;> dsimp only at hle' h1 ⊢
    all_goals first
      | exact trivial
      | exact h1
      | (simp at hle'; done)
      | (split at hle'
         · first
             | (simp at hle'; done)
             | (rename_i hcond; exact linMultMatch_zero_of_isZeroMult h1 (Bool.and_eq_true _ _ |>.mp hcond).1)
         · simp at hle')

theorem canDefineOwned_mult_zero {fn : CoreFunction} {st : ExecState} {lin : RegId → LinState}
    (hs : LinSound fn st lin) {r : RegId} (hr : r < fn.numRegs) (hcan : fn.stripCopyAliases r = r)
    (hdef : canDefineOwned lin r = true) : st.ownedMult r = 0 := by
  have h1 := hs r hr hcan
  unfold canDefineOwned at hdef
  cases h : lin r <;> rw [h] at hdef h1
  all_goals first | exact h1 | cases hdef

theorem canDefineNonOwned_mult_zero {fn : CoreFunction} {st : ExecState} {lin : RegId → LinState}
    (hs : LinSound fn st lin) {r : RegId} (hr : r < fn.numRegs) (hcan : fn.stripCopyAliases r = r)
    (hdef : canDefineNonOwned lin r = true) : st.ownedMult r = 0 := by
  have h1 := hs r hr hcan
  unfold canDefineNonOwned at hdef
  cases h : lin r with
  | uninit => rw [h] at h1; exact h1
  | consumed => rw [h] at h1; exact h1
  | severed => rw [h] at h1; exact h1
  | borrowed k =>
    rw [h] at hdef h1
    cases k with
    | zero => exact h1
    | succ _ => cases hdef
  | owned _ => rw [h] at hdef; cases hdef
  | maybeConsumed => rw [h] at hdef; cases hdef

theorem consumeLinState_sound {fn : CoreFunction} {st : ExecState} {lin : RegId → LinState}
    (hs : LinSound fn st lin) {root : RegId} (hr : root < fn.numRegs) (hcan : fn.stripCopyAliases root = root)
    {ns : LinState} (hcons : consumeLinState (lin root) = some ns) :
    st.ownedMult root ≥ 1 ∧
    LinSound fn { st with ownedMult := decMult st.ownedMult root } (setLin lin root ns) := by
  have h1 := hs root hr hcan
  unfold consumeLinState at hcons
  have hpos : st.ownedMult root ≥ 1 ∧ LinMultMatch (st.ownedMult root - 1) ns := by
    cases h : lin root <;> rw [h] at hcons h1
    · cases hcons
    · rename_i c
      dsimp only [LinMultMatch] at h1
      by_cases hgt : c > 1
      · simp only [hgt, ite_true, Option.some.injEq] at hcons; subst hcons
        exact ⟨by omega, by dsimp [LinMultMatch]; omega⟩
      · simp only [hgt, ite_false] at hcons
        by_cases heq1 : c = 1
        · simp only [heq1, beq_self_eq_true, ite_true, Option.some.injEq] at hcons; subst hcons
          exact ⟨by omega, by dsimp [LinMultMatch]; omega⟩
        · have hbe : (c == 1) = false := beq_eq_false_iff_ne.mpr heq1
          rw [hbe] at hcons; cases hcons
    · rename_i k
      dsimp only [LinMultMatch] at h1
      by_cases hge : k ≥ 1
      · simp only [hge, ite_true, Option.some.injEq] at hcons; subst hcons
        exact ⟨by omega, by dsimp [LinMultMatch]; omega⟩
      · simp only [hge, ite_false] at hcons; cases hcons
    · cases hcons
    · cases hcons
    · cases hcons
  refine ⟨hpos.1, fun r hrr hrc => ?_⟩
  by_cases hreq : r = root
  · subst hreq
    simp only [setLin, beq_self_eq_true, ite_true, decMult]
    exact hpos.2
  · have hbe : (r == root) = false := beq_eq_false_iff_ne.mpr hreq
    simp only [setLin, hbe, Bool.false_eq_true, ite_false, decMult]
    exact hs r hrr hrc

theorem retainLinState_sound {fn : CoreFunction} {st : ExecState} {lin : RegId → LinState}
    (hs : LinSound fn st lin) {root : RegId} (hr : root < fn.numRegs) (hcan : fn.stripCopyAliases root = root)
    {ns : LinState} (hret : retainLinState (lin root) = some ns) :
    LinSound fn { st with ownedMult := incMult st.ownedMult root } (setLin lin root ns) := by
  have h1 := hs root hr hcan
  unfold retainLinState at hret
  intro r hrr hrc
  by_cases hreq : r = root
  · subst hreq
    simp only [setLin, beq_self_eq_true, ite_true, incMult]
    cases h : lin r <;> rw [h] at hret h1
    · cases hret
    · rename_i c
      dsimp only [LinMultMatch] at h1
      by_cases hge : c ≥ 1
      · simp only [hge, ite_true, Option.some.injEq] at hret; subst hret
        dsimp only [LinMultMatch]; exact ⟨by omega, by omega⟩
      · simp only [hge, ite_false] at hret; cases hret
    · cases hret; dsimp only [LinMultMatch] at h1 ⊢; omega
    · cases hret
    · cases hret
    · cases hret
  · have hbe : (r == root) = false := beq_eq_false_iff_ne.mpr hreq
    simp only [setLin, hbe, Bool.false_eq_true, ite_false, incMult]
    exact hs r hrr hrc

/-- Dynamic typing judgment `ValHasDynTy TG σ v T` agreeing definitionally with `ValHasStaticTy`
    on scalars, `null`, and strong pointers, while typing weak handles directly by their live
    target's runtime subtype (invariant under weak control-block reuse across supertypes). -/
def ValHasDynTy (TG : TypeGraph) (σ : SafeState) : CoreVal → StaticTy → Prop
  | .scalar _, .scalar => True
  | .null, .nullTy => True
  | .null, .nominal _ => True
  | .null, .openAny => True
  | .ptr o, .nominal T => ∃ r, σ.heap o = some r ∧ TG.IsSubtype r.ty T
  | .ptr o, .openAny => ∃ r, σ.heap o = some r
  | .weak cb, .weak wt =>
    cb ∈ σ.weakIds ∧
    ∀ wr o, σ.weakCB cb = some wr → wr.target = some o →
      ∀ t, wt = some t → ∃ r, σ.heap o = some r ∧ TG.IsSubtype r.ty t
  | _, _ => False

theorem valHasStaticTy_to_dyn {TG : TypeGraph} {σ : SafeState} {wT : WeakId → Option TypeId}
    (hwk : ∀ cb wr o, σ.weakCB cb = some wr → wr.target = some o →
      ∀ t, wT cb = some t → ∃ r, σ.heap o = some r ∧ TG.IsSubtype r.ty t)
    {v : CoreVal} {T : StaticTy} (h : ValHasStaticTy TG σ wT v T) :
    ValHasDynTy TG σ v T := by
  cases v <;> cases T <;> simp only [ValHasStaticTy, ValHasDynTy] at h ⊢
  all_goals first
    | exact h
    | exact ⟨h.1, fun wr o hcb htar t hwt => hwk _ wr o hcb htar t (h.2.trans hwt)⟩

theorem valHasDynTy_sub {TG : TypeGraph} {σ : SafeState} {v : CoreVal} {T1 T2 : StaticTy}
    (hv : ValHasDynTy TG σ v T1) (hsub : SubStaticTy TG T1 T2) :
    ValHasDynTy TG σ v T2 := by
  cases v <;> cases T1 <;> cases T2 <;> simp only [ValHasDynTy, SubStaticTy] at hv hsub ⊢
  all_goals first
    | trivial
    | exact False.elim hv
    | exact False.elim hsub
    | (obtain ⟨r, hr, hst⟩ := hv; exact ⟨r, hr, isSubtype_trans hst hsub⟩)
    | (obtain ⟨r, hr, _⟩ := hv; exact ⟨r, hr⟩)
    | (subst hsub; exact hv)

theorem valHasDynTy_ptr_strong {TG : TypeGraph} {σ : SafeState} {o : ObjId} {T : StaticTy}
    (h : ValHasDynTy TG σ (.ptr o) T) : T.isStrongPtr = true := by
  cases T <;> simp [ValHasDynTy] at h <;> rfl

/-- Closed-world strong-slot static-type restriction: every declared strong field slot holds a
    nullable strong pointer type (`.nominal _` or `.openAny`). -/
def StrongSlotsTyped (TG : TypeGraph) (FS : FieldSchema TG) : Prop :=
  ∀ t s T, FS.slotTy t s = some T → (∃ tn, T = .nominal tn) ∨ T = .openAny

/-- Heap-slot static typing invariant: every strong slot in every live heap object holds either
    `Val.null` or `Val.ptr v` dynamically inhabiting the slot's declared `FieldSchema` type. -/
def HeapSlotsTyped (TG : TypeGraph) (FS : FieldSchema TG) (σ : SafeState) : Prop :=
  ∀ o r s hv T_slot, σ.heap o = some r → FS.slotTy r.ty s = some T_slot → r.slots s = some hv →
    hv = Val.null ∨ ∃ v, hv = Val.ptr v ∧ ValHasDynTy TG σ (.ptr v) T_slot

/-- Supplementary Tier-2 callee TCB contract (`CallOracleExtra`):
    (1) callees preserve `HeapSlotsTyped` on strong heap slots,
    (2) callees never retarget an already-allocated weak control block to a different object, and
    (3) read-only callees (`isReadOnlyCallAbi abi = true`) do not mutate strong slots of surviving
        pre-existing objects (`o < nO`). -/
structure CallOracleExtra (TG : TypeGraph) (FS : FieldSchema TG) (oracle : CallOracle) : Prop where
  preserves_slots_typed :
    ∀ fid args abi retTy σ extR wT nO nW σ' rv wT' nO' nW',
      WF TG σ → HeapSlotsTyped TG FS σ →
      oracle fid args abi retTy (σ, extR, wT, nO, nW) (σ', rv, wT', nO', nW') →
      HeapSlotsTyped TG FS σ'
  weakCB_target_stable :
    ∀ fid args abi retTy σ extR wT nO nW σ' rv wT' nO' nW',
      WF TG σ →
      oracle fid args abi retTy (σ, extR, wT, nO, nW) (σ', rv, wT', nO', nW') →
      ∀ cb wr' o, cb ∈ σ.weakIds → σ'.weakCB cb = some wr' → wr'.target = some o →
        ∃ wr, σ.weakCB cb = some wr ∧ wr.target = some o
  readonly_preserves_slots :
    ∀ fid args abi retTy σ extR wT nO nW σ' rv wT' nO' nW',
      WF TG σ →
      (∀ o ∈ σ.liveIds, o < nO) →
      isReadOnlyCallAbi abi = true →
      oracle fid args abi retTy (σ, extR, wT, nO, nW) (σ', rv, wT', nO', nW') →
      ∀ o r r', o < nO → σ.heap o = some r → σ'.heap o = some r' → r'.slots = r.slots

/-- **Explicit Entry-State TCB Interface (`InitFrameInv`)**:
    Captures the caller-side ABI preconditions at function entry `(blk = 0, idx = 0)`:
    well-formed initial heap, strict monotonic fresh-ID upper bounds, exact root-multiset partition,
    properly typed/owned parameters (with caller pinning of `Borrowed` params and exclusivity of
    `MoveUnique` params), null-initialized `ZeroInit` registers, and statically typed strong slots. -/
structure InitFrameInv (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction) (st₀ : ExecState) : Prop where
  pc_entry : st₀.blk = 0 ∧ st₀.idx = 0 ∧ st₀.returned = none
  wf : WF TG st₀.heap
  weak_flag : WeakFlagFwd st₀.heap
  heap_slots_typed : HeapSlotsTyped TG FS st₀.heap
  fresh_bounds : (∀ o ∈ st₀.heap.liveIds, o < st₀.nextObj) ∧ (∀ cb ∈ st₀.heap.weakIds, cb < st₀.nextWeak)
  regs_bounded :
    (∀ r < fn.numRegs, ∀ o, st₀.regs r = some (.ptr o) → o < st₀.nextObj) ∧
    (∀ r < fn.numRegs, ∀ cb, st₀.regs r = some (.weak cb) → cb < st₀.nextWeak)
  weakTys_ok :
    ∀ cb wr o, st₀.heap.weakCB cb = some wr → wr.target = some o →
      ∀ t, st₀.weakTys cb = some t → ∃ r, st₀.heap.heap o = some r ∧ TG.IsSubtype r.ty t
  root_partition : ∀ o, st₀.heap.roots o = st₀.extRoots o + regRootCount fn st₀.regs st₀.ownedMult o
  params_init : ∀ (i : Nat) (p : ParamDecl), fn.params[i]? = some p →
    (∃ v, st₀.regs p.reg = some v ∧ ValHasStaticTy TG st₀.heap st₀.weakTys v p.ty) ∧
    (p.ty.isStrongPtr = false → st₀.ownedMult p.reg = 0) ∧
    (p.ty.isStrongPtr = true → p.own = .borrowed →
      st₀.ownedMult p.reg = 0 ∧ ∀ o, st₀.regs p.reg = some (.ptr o) → st₀.extRoots o ≥ 1) ∧
    (p.ty.isStrongPtr = true → p.own = .move → st₀.ownedMult p.reg = 1) ∧
    (p.ty.isStrongPtr = true → p.own = .moveUnique →
      st₀.ownedMult p.reg = 1 ∧
      ∀ o, st₀.regs p.reg = some (.ptr o) →
        gammaO TG st₀.heap (.ptr o) .uniqueOwned ∧ st₀.extRoots o = 0 ∧
        ∀ r' < fn.numRegs, fn.stripCopyAliases r' ≠ p.reg → st₀.regs r' ≠ some (.ptr o))
  zeroInit_init : ∀ r < fn.numRegs, fn.isZeroInitReg r = true →
    (∀ v, st₀.regs r = some v → v = .null) ∧ st₀.ownedMult r = 0 ∧
    ValHasStaticTy TG st₀.heap st₀.weakTys .null (fn.regTy r)
  nonparam_init : ∀ r < fn.numRegs, (∀ i, fn.regDef r ≠ some (.param i)) →
    st₀.ownedMult r = 0 ∧
    (fn.regDef r = some .zeroInit → st₀.regs r = some .null) ∧
    (fn.regDef r ≠ some .zeroInit → st₀.regs r = none)

/-- **Per-State Execution Invariant (`FrameInv`)** preserved across every step of a checked function. -/
structure FrameInv (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction) (st : ExecState) : Prop where
  wf : WF TG st.heap
  weak_flag : WeakFlagFwd st.heap
  heap_slots_typed : HeapSlotsTyped TG FS st.heap
  pc_valid : ∃ blk, fn.blocks[st.blk]? = some blk ∧ st.idx ≤ blk.insts.length
  lin_sound : ∃ linCur, runR8Prefix TG FS fn st.blk st.idx = some linCur ∧
    LinSound fn st linCur ∧ SlotBorrowSound fn st linCur ∧ PhiBorrowSound TG fn st linCur
  fresh_bounds : (∀ o ∈ st.heap.liveIds, o < st.nextObj) ∧ (∀ cb ∈ st.heap.weakIds, cb < st.nextWeak)
  regs_bounded :
    (∀ r < fn.numRegs, ∀ o, st.regs r = some (.ptr o) → o < st.nextObj) ∧
    (∀ r < fn.numRegs, ∀ cb, st.regs r = some (.weak cb) → cb < st.nextWeak)
  weakTys_ok :
    ∀ cb wr o, st.heap.weakCB cb = some wr → wr.target = some o →
      ∀ t, st.weakTys cb = some t → ∃ r, st.heap.heap o = some r ∧ TG.IsSubtype r.ty t
  root_partition : ∀ o, st.heap.roots o = st.extRoots o + regRootCount fn st.regs st.ownedMult o
  zeroInit_null : ∀ r < fn.numRegs, fn.isZeroInitReg r = true → ∀ v, st.regs r = some v → v = .null
  extPinned_root : ∀ r < fn.numRegs, fn.stripCopyAliases r = r → fn.isExtPinnedBorrowDef r = true →
    ∀ o, st.regs r = some (.ptr o) → st.extRoots o ≥ 1
  regs_ty_live : ∀ r < fn.numRegs, ∀ v, st.regs r = some v →
    (∀ o, v = .ptr o → o ∈ st.heap.liveIds) →
    (∀ cb, v = .weak cb → cb ∈ st.heap.weakIds) →
    ValHasDynTy TG st.heap v (fn.regTy r)
  regs_ptr_strong : ∀ r < fn.numRegs, ∀ o, st.regs r = some (.ptr o) → (fn.regTy r).isStrongPtr = true
  regs_weak_ty : ∀ r < fn.numRegs, ∀ cb, st.regs r = some (.weak cb) → ∃ wt, fn.regTy r = .weak wt
  ret_ty_ok : ∀ rv, st.returned = some rv →
    (∀ o, rv = .ptr o → o ∈ st.heap.liveIds) →
    (∀ cb, rv = .weak cb → cb ∈ st.heap.weakIds) →
    ValHasDynTy TG st.heap rv fn.retTy

/-- `InitFrameInv` implies `FrameInv` at entry state `st₀` for any checked function. -/
theorem initFrameInv_to_frameInv {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction}
    {st₀ : ExecState} (hchk : checkFunction TG FS fn = true) (hinit : InitFrameInv TG FS fn st₀) :
    FrameInv TG FS fn st₀ := by
  unfold checkFunction at hchk
  simp only [Bool.and_eq_true] at hchk
  have hdom := checkDominators_sound hchk.1.1.1
  have hreg := checkRegDefs_sound hchk.1.1.2
  have hr8 := checkR8AndWitnesses_valid hchk.2
  obtain ⟨hb0, hi0, hret0⟩ := hinit.pc_entry
  have hblk0 : ∃ blk, fn.blocks[0]? = some blk := by
    have hlt : 0 < fn.blocks.length := hdom.nonempty
    exact ⟨fn.blocks[0], List.getElem?_eq_getElem hlt⟩
  obtain ⟨blk0, hblk0⟩ := hblk0
  refine {
    wf := hinit.wf
    weak_flag := hinit.weak_flag
    heap_slots_typed := hinit.heap_slots_typed
    pc_valid := ⟨blk0, hb0 ▸ hblk0, hi0 ▸ Nat.zero_le _⟩
    lin_sound := ⟨fn.linIn 0, by rw [hb0, hi0]; rfl, ?_⟩
    fresh_bounds := hinit.fresh_bounds
    regs_bounded := hinit.regs_bounded
    weakTys_ok := hinit.weakTys_ok
    root_partition := hinit.root_partition
    zeroInit_null := fun r hr hz v hv => (hinit.zeroInit_init r hr hz).1 v hv
    extPinned_root := fun r hr _ hpin o ho => by
      cases hd : fn.regDef r with
      | none =>
        have hnone := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.2 (by rw [hd]; intro h; cases h)
        rw [hnone] at ho; cases ho
      | some d =>
        cases d with
        | param i =>
          have hnbp : fn.extPinnedBPs.contains r = false :=
            extPinnedBPs_contains_false_of_not_blockParam (fun _ _ h => by rw [hd] at h; cases h)
          unfold CoreFunction.isExtPinnedBorrowDef CoreFunction.isDirectExtPinnedDef at hpin
          rw [hnbp, hd] at hpin; simp only [Bool.or_false] at hpin
          cases hp : fn.params[i]? with
          | none => rw [hp] at hpin; cases hpin
          | some p =>
            rw [hp] at hpin; dsimp only at hpin
            have hown : p.own = .borrowed := beq_iff_eq.mp hpin
            obtain ⟨p', hp', hpr, _⟩ := hreg.def_inv_param r hr i hd
            rw [hp] at hp'; cases hp'
            subst hpr
            have ⟨⟨v0, hv0, hty0⟩, _, hbor, _, _⟩ := hinit.params_init i p hp
            rw [ho] at hv0; cases hv0
            have hstr : p.ty.isStrongPtr = true := by
              cases hpt : p.ty <;> rw [hpt] at hty0 <;> simp [ValHasStaticTy] at hty0 <;> rfl
            exact (hbor hstr hown).2 o ho
        | blockParam _ _ =>
          have hnone := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.2 (by rw [hd]; intro h; cases h)
          rw [hnone] at ho; cases ho
        | inst _ =>
          have hnone := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.2 (by rw [hd]; intro h; cases h)
          rw [hnone] at ho; cases ho
        | zeroInit =>
          have hnull := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.1 hd
          rw [hnull] at ho; cases ho
    regs_ty_live := fun r hr v hv _ _ => by
      cases hd : fn.regDef r with
      | none =>
        have hnone := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.2 (by rw [hd]; intro h; cases h)
        rw [hnone] at hv; cases hv
      | some d =>
        cases d with
        | param i =>
          obtain ⟨p, hp, hpr, hty⟩ := hreg.def_inv_param r hr i hd
          subst hpr
          obtain ⟨⟨v0, hv0, htv⟩, _, _, _, _⟩ := hinit.params_init i p hp
          rw [hv] at hv0; cases hv0
          rw [hty]; exact valHasStaticTy_to_dyn hinit.weakTys_ok htv
        | zeroInit =>
          have hnull := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.1 hd
          rw [hnull] at hv; cases hv
          have hzi : fn.isZeroInitReg r = true := by simp [CoreFunction.isZeroInitReg, hd]
          exact valHasStaticTy_to_dyn hinit.weakTys_ok (hinit.zeroInit_init r hr hzi).2.2
        | blockParam _ _ =>
          have hnone := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.2 (by rw [hd]; intro h; cases h)
          rw [hnone] at hv; cases hv
        | inst _ =>
          have hnone := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.2 (by rw [hd]; intro h; cases h)
          rw [hnone] at hv; cases hv
    regs_ptr_strong := fun r hr o ho => by
      cases hd : fn.regDef r with
      | none =>
        have hnone := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.2 (by rw [hd]; intro h; cases h)
        rw [hnone] at ho; cases ho
      | some d =>
        cases d with
        | param i =>
          obtain ⟨p, hp, hpr, hty⟩ := hreg.def_inv_param r hr i hd
          subst hpr
          obtain ⟨⟨v0, hv0, htv⟩, _, _, _, _⟩ := hinit.params_init i p hp
          rw [ho] at hv0; cases hv0
          rw [hty]
          cases hpt : p.ty <;> rw [hpt] at htv <;> simp [ValHasStaticTy] at htv <;> rfl
        | zeroInit =>
          have hnull := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.1 hd
          rw [hnull] at ho; cases ho
        | blockParam _ _ =>
          have hnone := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.2 (by rw [hd]; intro h; cases h)
          rw [hnone] at ho; cases ho
        | inst _ =>
          have hnone := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.2 (by rw [hd]; intro h; cases h)
          rw [hnone] at ho; cases ho
    regs_weak_ty := fun r hr cb hcb => by
      cases hd : fn.regDef r with
      | none =>
        have hnone := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.2 (by rw [hd]; intro h; cases h)
        rw [hnone] at hcb; cases hcb
      | some d =>
        cases d with
        | param i =>
          obtain ⟨p, hp, hpr, hty⟩ := hreg.def_inv_param r hr i hd
          subst hpr
          obtain ⟨⟨v0, hv0, htv⟩, _, _, _, _⟩ := hinit.params_init i p hp
          rw [hcb] at hv0; cases hv0
          rw [hty]
          cases hpt : p.ty with
          | weak wt => exact ⟨wt, rfl⟩
          | scalar | nullTy | nominal _ | openAny => rw [hpt] at htv; exact False.elim htv
        | zeroInit =>
          have hnull := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.1 hd
          rw [hnull] at hcb; cases hcb
        | blockParam _ _ =>
          have hnone := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.2 (by rw [hd]; intro h; cases h)
          rw [hnone] at hcb; cases hcb
        | inst _ =>
          have hnone := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.2 (by rw [hd]; intro h; cases h)
          rw [hnone] at hcb; cases hcb
    ret_ty_ok := fun rv hrv _ _ => by rw [hret0] at hrv; cases hrv
  }
  · refine ⟨?_, ?_, ?_⟩
    · intro r hr _
      cases hd : fn.regDef r with
      | none =>
        have hnp : ∀ i, fn.regDef r ≠ some (.param i) := fun i h => by rw [hd] at h; cases h
        rw [hr8.entry_nonparam r hr hnp]
        exact (hinit.nonparam_init r hr hnp).1
      | some d =>
        cases d with
        | param i =>
          obtain ⟨p, hp, hpr, _⟩ := hreg.def_inv_param r hr i hd
          subst hpr
          have ⟨hpf, hpb, hpm⟩ := hr8.entry_param p.reg i p hr hd hp
          have ⟨_, hmf, hmb, hmm, hmu⟩ := hinit.params_init i p hp
          cases hstr : p.ty.isStrongPtr with
          | false => rw [hpf hstr]; exact hmf hstr
          | true =>
            cases hown : p.own with
            | borrowed => rw [hpb hstr hown]; exact (hmb hstr hown).1
            | move => rw [hpm hstr (Or.inl hown)]; exact ⟨hmm hstr hown, Nat.le_refl 1⟩
            | moveUnique => rw [hpm hstr (Or.inr hown)]; exact ⟨(hmu hstr hown).1, Nat.le_refl 1⟩
        | blockParam _ _ | inst _ | zeroInit =>
          have hnp : ∀ i, fn.regDef r ≠ some (.param i) := fun i h => by rw [hd] at h; cases h
          rw [hr8.entry_nonparam r hr hnp]
          exact (hinit.nonparam_init r hr hnp).1
    · intro r hr hcan _ bRecv bSlot hsb o ho
      unfold CoreFunction.slotBorrowOf at hsb
      rw [hcan] at hsb; dsimp only at hsb
      cases hd : fn.regDef r with
      | none => rw [hd] at hsb; cases hsb
      | some d =>
        rw [hd] at hsb
        cases d with
        | param _ | zeroInit | blockParam _ _ => cases hsb
        | inst _ =>
          have hnone := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.2 (by rw [hd]; intro h; cases h)
          rw [hnone] at ho; cases ho
    · intro r hr hcan hphi _ o ho
      unfold CoreFunction.isPhiBorrowDef at hphi
      rw [hcan] at hphi; dsimp only at hphi
      cases hd : fn.regDef r with
      | none => rw [hd] at hphi; cases hphi
      | some d =>
        rw [hd] at hphi
        cases d with
        | param _ | zeroInit | inst _ => cases hphi
        | blockParam _ _ =>
          have hnone := (hinit.nonparam_init r hr (fun _ h => by rw [hd] at h; cases h)).2.2 (by rw [hd]; intro h; cases h)
          rw [hnone] at ho; cases ho

/-- Generic typing preservation across any heap transition that keeps surviving object types and
    surviving weak-CB target types stable. -/
theorem valHasStaticTy_preserved_of_surv {TG : TypeGraph}
    {σ σ' : SafeState} {wT wT' : WeakId → Option TypeId} {v : CoreVal} {T : StaticTy}
    (hsurv_obj : ∀ o r', σ'.heap o = some r' → ∃ r, σ.heap o = some r ∧ r'.ty = r.ty)
    (hsurv_weak : ∀ cb, cb ∈ σ'.weakIds → cb ∈ σ.weakIds ∧ wT' cb = wT cb)
    (hv_live : ∀ o, v = .ptr o → o ∈ σ'.liveIds)
    (hw_live : ∀ cb, v = .weak cb → cb ∈ σ'.weakIds)
    (hpre : (∀ o, v = .ptr o → o ∈ σ.liveIds) → (∀ cb, v = .weak cb → cb ∈ σ.weakIds) →
      ValHasStaticTy TG σ wT v T) :
    ValHasStaticTy TG σ' wT' v T := by
  cases v with
  | scalar n => cases T <;> exact hpre (fun _ h => by cases h) (fun _ h => by cases h)
  | null => cases T <;> exact hpre (fun _ h => by cases h) (fun _ h => by cases h)
  | ptr o =>
    have ho' : o ∈ σ'.liveIds := hv_live o rfl
    have hsome' : (σ'.heap o).isSome := (σ'.heap_dom o).mpr ho'
    cases hr' : σ'.heap o with
    | none => simp [hr'] at hsome'
    | some r' =>
      obtain ⟨r, hr, hty⟩ := hsurv_obj o r' hr'
      have ho : o ∈ σ.liveIds := (σ.heap_dom o).mp (by simp [hr])
      have hp := hpre (fun _ h => by cases h; exact ho) (fun _ h => by cases h)
      cases T with
      | nominal Tid =>
        obtain ⟨r0, hr0, hsub⟩ := hp
        rw [hr] at hr0; cases hr0
        exact ⟨r', hr', hty.symm ▸ hsub⟩
      | openAny => exact ⟨r', hr'⟩
      | scalar | nullTy | weak _ => exact hp
  | weak cb =>
    have hcb' : cb ∈ σ'.weakIds := hw_live cb rfl
    have ⟨hcb, hwt⟩ := hsurv_weak cb hcb'
    have hp := hpre (fun _ h => by cases h) (fun _ h => by cases h; exact hcb)
    cases T with
    | weak wt => exact ⟨hcb', hwt.trans hp.2⟩
    | scalar | nullTy | nominal _ | openAny => exact hp

/-- Transitive definition-to-location dominance predicate `RegDomLoc fn r loc`.
    Closes `operandDominatesInst` and `operandDominatesTerm` under arbitrary copy/borrow chains. -/
def RegDomLoc (fn : CoreFunction) (r : RegId) (loc : InstLoc) : Prop :=
  r < fn.numRegs ∧
  match fn.regDef r with
  | some (.param _) | some .zeroInit => True
  | some (.blockParam b _) => ChainDom fn b loc.block
  | some (.inst d) =>
    (d.block = loc.block ∧ d.index < loc.index) ∨
    (d.block ≠ loc.block ∧ ChainDom fn d.block loc.block)
  | none => False

theorem operandDominatesInst_to_regDomLoc {fn : CoreFunction} {r : RegId} {loc : InstLoc}
    (h : fn.operandDominatesInst (.reg r) loc = true) : RegDomLoc fn r loc := by
  unfold CoreFunction.operandDominatesInst at h
  by_cases hlt : r < fn.numRegs
  · simp only [hlt, ite_true] at h
    refine ⟨hlt, ?_⟩
    cases hd : fn.regDef r with
    | none => rw [hd] at h; cases h
    | some rd =>
      rw [hd] at h
      cases rd with
      | param _ | zeroInit => trivial
      | blockParam b _ =>
        exact ChainDom.step (list_contains_iff_mem.mp h) (ChainDom.refl _)
      | inst d =>
        unfold CoreFunction.strictlyDominates at h
        by_cases hsame : d.block = loc.block
        · simp only [hsame, beq_self_eq_true, ite_true, decide_eq_true_eq] at h
          exact Or.inl ⟨hsame, h⟩
        · have hbf : (d.block == loc.block) = false := beq_eq_false_iff_ne.mpr hsame
          simp only [hbf, Bool.false_eq_true, ite_false] at h
          exact Or.inr ⟨hsame, ChainDom.step (list_contains_iff_mem.mp h) (ChainDom.refl _)⟩
  · simp only [hlt, ite_false] at h; cases h

theorem operandDominatesTerm_to_regDomLoc {fn : CoreFunction} (hreg : RegDefsValid fn)
    {r : RegId} {b : BlockId} {blk : Block}
    (hblk : fn.blocks[b]? = some blk)
    (h : fn.operandDominatesTerm (.reg r) b = true) : RegDomLoc fn r ⟨b, blk.insts.length⟩ := by
  unfold CoreFunction.operandDominatesTerm at h
  by_cases hlt : r < fn.numRegs
  · simp only [hlt, ite_true] at h
    refine ⟨hlt, ?_⟩
    cases hd : fn.regDef r with
    | none => rw [hd] at h; cases h
    | some rd =>
      rw [hd] at h
      cases rd with
      | param _ | zeroInit => trivial
      | blockParam bp _ =>
        exact ChainDom.step (list_contains_iff_mem.mp h) (ChainDom.refl _)
      | inst d =>
        by_cases hsame : d.block = b
        · obtain ⟨instD, hgetD, _, _⟩ := hreg.def_inv_inst r hlt d hd
          unfold CoreFunction.getInst? at hgetD
          rw [hsame, hblk] at hgetD; dsimp only at hgetD
          have hilt : d.index < blk.insts.length := by
            cases hc : decide (d.index < blk.insts.length) with
            | true => exact of_decide_eq_true hc
            | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hc))] at hgetD; cases hgetD
          exact Or.inl ⟨hsame, hilt⟩
        · exact Or.inr ⟨hsame, ChainDom.step (list_contains_iff_mem.mp h) (ChainDom.refl _)⟩
  · simp only [hlt, ite_false] at h; cases h

/-- Transitivity of `RegDomLoc` across an intermediate instruction `d` on a reachable trace state. -/
theorem regDomLoc_trans_inst {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hdom : DomValid fn) {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0)
    {r : RegId} {d : InstLoc} {k : Nat} (hk : k < tr.length)
    (h1 : RegDomLoc fn r d)
    (h2 : (d.block = tr[k].blk ∧ d.index < tr[k].idx) ∨
          (d.block ≠ tr[k].blk ∧ ChainDom fn d.block tr[k].blk)) :
    RegDomLoc fn r ⟨tr[k].blk, tr[k].idx⟩ := by
  refine ⟨h1.1, ?_⟩
  have h1' := h1.2
  cases hd : fn.regDef r with
  | none => rw [hd] at h1'; exact False.elim h1'
  | some rd =>
    rw [hd] at h1'
    cases rd with
    | param _ | zeroInit => trivial
    | blockParam b _ =>
      rcases h2 with ⟨hsame, _⟩ | ⟨_, hcd⟩
      · exact hsame ▸ h1'
      · exact h1'.trans hcd
    | inst d0 =>
      rcases h2 with ⟨hsame, hilt⟩ | ⟨hne, hcd⟩
      · rcases h1' with ⟨hs1, hi1⟩ | ⟨hn1, hcd1⟩
        · exact Or.inl ⟨hs1.trans hsame, Nat.lt_trans hi1 hilt⟩
        · exact Or.inr ⟨hsame ▸ hn1, hsame ▸ hcd1⟩
      · rcases h1' with ⟨hs1, _⟩ | ⟨_, hcd1⟩
        · exact Or.inr ⟨hs1.symm ▸ hne, hs1.symm ▸ hcd⟩
        · by_cases hsame0 : d0.block = tr[k].blk
          · exfalso
            have hba : ChainDom fn d.block d0.block := hsame0 ▸ hcd
            have heq := chainDom_antisymm hdom ht hinitB hk hsame0.symm hcd1 hba
            exact hne (hsame0 ▸ heq.symm)
          · exact Or.inr ⟨hsame0, hcd1.trans hcd⟩

/-- Every strictly dominating instruction `d` (even via transitive `ChainDom`) has a maximal
    execution `k_d < k_s` along any trace starting at `(0, 0)`. -/
theorem chainDom_inst_last_exec {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hdom : DomValid fn) {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0)
    (hinitI : (tr[0]'(ht.nonempty)).idx = 0)
    {d : InstLoc} {blkD : Block} (hblkD : fn.blocks[d.block]? = some blkD)
    (hd_lt : d.index < blkD.insts.length)
    {k_s : Nat} (hks : k_s < tr.length)
    (hdom_ds : (d.block = tr[k_s].blk ∧ d.index < tr[k_s].idx) ∨
               (d.block ≠ tr[k_s].blk ∧ ChainDom fn d.block tr[k_s].blk)) :
    ∃ k_d, k_d < k_s ∧ ExecutesInstAt tr d k_d ∧
      ∀ j, k_d < j → j < k_s → ¬ ExecutesInstAt tr d j := by
  suffices hex : ∃ k0, k0 < k_s ∧ ExecutesInstAt tr d k0 by
    exact exists_max_below k_s hex
  rcases hdom_ds with ⟨hsame, hilt⟩ | ⟨hne, hcd⟩
  · obtain ⟨k0, hk0, hex, _⟩ :=
      exists_exec_in_block_visit ht hinitI k_s hks d.block d.index hsame.symm hilt
    exact ⟨k0, hk0, hex⟩
  · obtain ⟨j0, hj0, hjb0⟩ := chainDom_visited hdom ht hinitB hcd k_s hks rfl
    have hj0_lt : j0 < k_s := by
      rcases Nat.lt_or_eq_of_le hj0 with hlt | rfl
      · exact hlt
      · exact absurd hjb0.symm hne
    obtain ⟨j_last, hj_last_lt, hj_last_blk, hj_last_max⟩ :=
      exists_max_below k_s (P := fun j => ∃ (hj : j < tr.length), tr[j].blk = d.block)
        ⟨j0, hj0_lt, Nat.lt_of_lt_of_le hj0_lt (Nat.le_of_lt hks), hjb0⟩
    have hj_succ_lt : j_last + 1 < tr.length := Nat.lt_of_le_of_lt hj_last_lt hks
    have hj_succ_ne : tr[j_last + 1].blk ≠ d.block := by
      intro heq
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj_last_lt) with hlt | heq_ks
      · exact hj_last_max (j_last + 1) (Nat.lt_succ_self _) hlt ⟨hj_succ_lt, heq⟩
      · have hidx_eq : tr[j_last + 1].blk = tr[k_s].blk :=
          congrArg ExecState.blk (list_getElem_eq_of_eq hj_succ_lt hks heq_ks)
        exact hne (heq.symm.trans hidx_eq)
    have hstep := ht.step_at j_last hj_succ_lt
    obtain ⟨_, hcases⟩ := coreStep_pc_cases hstep
    rcases hcases with ⟨hbe, _⟩ | ⟨_, _, _, _, hbe, _, _⟩ | ⟨blk', hblk', hend', _, _, _⟩
    · exact absurd (hbe.trans hj_last_blk.2) hj_succ_ne
    · exact absurd (hbe.trans hj_last_blk.2) hj_succ_ne
    · rw [hj_last_blk.2, hblkD] at hblk'; cases hblk'
      obtain ⟨k0, hk0_lt, hex, _⟩ :=
        exists_exec_in_block_visit ht hinitI j_last hj_last_blk.1 d.block d.index hj_last_blk.2 (hend' ▸ hd_lt)
      exact ⟨k0, Nat.lt_trans hk0_lt hj_last_lt, hex⟩

/-- Backward propagation for transitive `ChainDom`: if `ChainDom fn d tr[k2].blk` and no step in
    `(k1, k2]` visits block `d`, then `ChainDom fn d tr[k1].blk`. -/
theorem chainDom_propagates_backward {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hdom : DomValid fn) {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0)
    {d k1 k2 : Nat} (hk2 : k2 < tr.length) (hle : k1 ≤ k2)
    (hd_end : ChainDom fn d tr[k2].blk)
    (havoid : ∀ j, k1 < j → (hj : j ≤ k2) → (tr[j]'(Nat.lt_of_le_of_lt hj hk2)).blk ≠ d) :
    ChainDom fn d (tr[k1]'(Nat.lt_of_le_of_lt hle hk2)).blk := by
  -- Use `dom_propagates_backward` on each step of `ChainDom`? Even simpler: induct on `k2`!
  -- Wait: on a jump `u → v` with `ChainDom fn d v` and `v ≠ d`, does `ChainDom fn d u` hold?
  -- Proof by induction on `ChainDom fn d v`:
  have hstep_cd : ∀ {a b u : BlockId}, u < fn.blocks.length → b ∈ fn.blockSuccs u →
      a ≠ b → ChainDom fn a b → ChainDom fn a u := by
    intro a b u hu hsucc hne hcd
    -- Induct on `hcd : ChainDom fn a b`:
    induction hcd with
    | refl => exact absurd rfl hne
    | @step x y z hxy hrest ih =>
      by_cases hyz : y = z
      · subst hyz
        rcases hdom.dom_edge u hu y hsucc x hxy with rfl | hx
        · exact absurd rfl hne
        · exact ChainDom.step hx (ChainDom.refl _)
      · exact ChainDom.step hxy (ih hsucc hyz)
  induction k2 with
  | zero =>
    have : k1 = 0 := by omega
    subst this; exact hd_end
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · have hk_le : k1 ≤ k := Nat.le_of_lt_succ hlt
      have hk_lt : k < tr.length := Nat.lt_of_succ_lt hk2
      have hne_succ : d ≠ tr[k + 1].blk := Ne.symm (havoid (k + 1) (by omega) (Nat.le_refl _))
      have hd_k : ChainDom fn d tr[k].blk := by
        have hstep := ht.step_at k hk2
        obtain ⟨_, hcases⟩ := coreStep_pc_cases hstep
        rcases hcases with ⟨hbe, _⟩ | ⟨_, _, _, _, hbe, _, _⟩ | ⟨_, _, _, hsucc, _, _⟩
        · exact hbe ▸ hd_end
        · exact hbe ▸ hd_end
        · have hblt := (dominators_trace_visited hdom ht hinitB k hk_lt).1
          exact hstep_cd hblt hsucc hne_succ hd_end
      exact ih hk_lt hk_le hd_k (fun j hj1 hj2 => havoid j hj1 (Nat.le_succ_of_le hj2))
    · exact hd_end

/-- Helper: if step `j` does not write to `y` (for either instruction dst or target block params),
    then `tr[j + 1].regs y = tr[j].regs y`. -/
theorem coreStep_regs_eq_of_no_write {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    {j : Nat} (hj1 : j + 1 < tr.length) (y : RegId)
    (hno_inst : ∀ blk inst dst,
      fn.blocks[(tr[j]'(Nat.lt_of_succ_lt hj1)).blk]? = some blk →
      blk.insts[(tr[j]'(Nat.lt_of_succ_lt hj1)).idx]? = some inst →
      inst.dst = some dst →
      tr[j + 1].blk = (tr[j]'(Nat.lt_of_succ_lt hj1)).blk →
      tr[j + 1].idx = (tr[j]'(Nat.lt_of_succ_lt hj1)).idx + 1 →
      dst ≠ y)
    (hno_bp : ∀ target targetBlk,
      IsJumpStep fn tr j → tr[j + 1].blk = target → fn.blocks[target]? = some targetBlk →
      ∀ bp ∈ targetBlk.params, bp.reg ≠ y) :
    tr[j + 1].regs y = (tr[j]'(Nat.lt_of_succ_lt hj1)).regs y := by
  have hbind_pres : ∀ bps vs rM mM, (∀ bp ∈ bps, bp.reg ≠ y) →
      (bindBranchParams bps vs rM mM).1 y = rM y := by
    intro bps
    induction bps with
    | nil => intro vs rM mM _; cases vs <;> rfl
    | cons bp rest ih =>
      intro vs rM mM hall
      cases vs with
      | nil => rfl
      | cons v vs' =>
        dsimp only [bindBranchParams]
        rw [ih vs' _ _ (fun b hb => hall b (List.mem_cons_of_mem _ hb))]
        simp [setReg, Ne.symm (hall bp (List.mem_cons_self ..))]
  have happly_pres : ∀ bps args regs' m',
      applyBranchArgs fn (tr[j]'(Nat.lt_of_succ_lt hj1)).regs (tr[j]'(Nat.lt_of_succ_lt hj1)).ownedMult bps args = some (regs', m') →
      (∀ bp ∈ bps, bp.reg ≠ y) →
      regs' y = (tr[j]'(Nat.lt_of_succ_lt hj1)).regs y := by
    intro bps args regs' m' happly hne
    unfold applyBranchArgs at happly
    split at happly
    · cases happly
    · cases hev : evalOperands (tr[j]'(Nat.lt_of_succ_lt hj1)).regs args with
      | none => rw [hev] at happly; cases happly
      | some vs =>
        rw [hev] at happly
        have hp := Option.some.inj happly
        have hr : regs' = (bindBranchParams bps vs (tr[j]'(Nat.lt_of_succ_lt hj1)).regs
            (consumeBranchMults fn bps args (tr[j]'(Nat.lt_of_succ_lt hj1)).ownedMult)).1 :=
          congrArg Prod.fst hp.symm
        rw [hr]; exact hbind_pres bps vs _ _ hne
  have hstep := ht.step_at j hj1
  generalize hst_next : tr[j + 1] = stNext at hstep ⊢
  cases hstep with
  | alloc _ hblk hinst _ hdst _ => simp [setReg, Ne.symm (hno_inst _ _ _ hblk hinst hdst (by rw [hst_next]) (by rw [hst_next]))]
  | copy _ hblk hinst _ hdst _ => simp [setReg, Ne.symm (hno_inst _ _ _ hblk hinst hdst (by rw [hst_next]) (by rw [hst_next]))]
  | move _ hblk hinst _ hdst _ => simp [setReg, Ne.symm (hno_inst _ _ _ hblk hinst hdst (by rw [hst_next]) (by rw [hst_next]))]
  | borrow _ hblk hinst _ hdst _ => simp [setReg, Ne.symm (hno_inst _ _ _ hblk hinst hdst (by rw [hst_next]) (by rw [hst_next]))]
  | retain _ _ _ _ _ => rfl
  | release _ _ _ _ _ => rfl
  | fieldStorePtr _ _ _ _ _ _ => rfl
  | fieldStoreNull _ _ _ _ _ _ => rfl
  | fieldLoadPtr _ hblk hinst _ hdst _ _ _ => simp [setReg, Ne.symm (hno_inst _ _ _ hblk hinst hdst (by rw [hst_next]) (by rw [hst_next]))]
  | fieldLoadNull _ hblk hinst _ hdst _ => simp [setReg, Ne.symm (hno_inst _ _ _ hblk hinst hdst (by rw [hst_next]) (by rw [hst_next]))]
  | borrowFieldLoadPtr _ hblk hinst _ hdst _ _ _ => simp [setReg, Ne.symm (hno_inst _ _ _ hblk hinst hdst (by rw [hst_next]) (by rw [hst_next]))]
  | borrowFieldLoadNull _ hblk hinst _ hdst _ => simp [setReg, Ne.symm (hno_inst _ _ _ hblk hinst hdst (by rw [hst_next]) (by rw [hst_next]))]
  | clearSlotPtr _ _ _ _ _ => rfl
  | clearSlotNull _ _ _ _ _ => rfl
  | weakDowngradePtr _ hblk hinst _ hdst _ _ _ _ => simp [setReg, Ne.symm (hno_inst _ _ _ hblk hinst hdst (by rw [hst_next]) (by rw [hst_next]))]
  | weakUpgrade _ hblk hinst _ hdst _ => simp [setReg, Ne.symm (hno_inst _ _ _ hblk hinst hdst (by rw [hst_next]) (by rw [hst_next]))]
  | weakRelease _ _ _ _ _ => rfl
  | scalarOp _ hblk hinst _ hdst _ _ => simp [setReg, Ne.symm (hno_inst _ _ _ hblk hinst hdst (by rw [hst_next]) (by rw [hst_next]))]
  | zeroInit _ hblk hinst _ hdst => simp [setReg, Ne.symm (hno_inst _ _ _ hblk hinst hdst (by rw [hst_next]) (by rw [hst_next]))]
  | call _hret hblk hinst _hop _hargsLen _hargsEval _horacle =>
    rename_i blk inst _ _ _ _ _ _ _ _ _
    cases hdst : inst.dst with
    | none => simp [stepCallRegs]
    | some dst => simp [stepCallRegs, setReg, Ne.symm (hno_inst _ _ _ hblk hinst hdst (by rw [hst_next]) (by rw [hst_next]))]
  | jump _hret hblk hend hterm htarget happly =>
    rename_i blk targetBlk target args regs' m'
    have hJ : IsJumpStep fn tr j :=
      ⟨hj1, _, hblk, hend,
        by rw [hst_next]; simp [CoreFunction.blockSuccs, hblk, hterm, CoreFunction.termSuccs],
        by rw [hst_next]⟩
    exact happly_pres _ _ _ _ happly (hno_bp target targetBlk hJ (by rw [hst_next]) htarget)
  | condBranch _hret hblk hend hterm _hcond htarget happly =>
    rename_i blk targetBlk cond n tT fT tArgs fArgs regs' m'
    have hsucc : (if n ≠ 0 then tT else fT) ∈ fn.blockSuccs (tr[j]'(Nat.lt_of_succ_lt hj1)).blk := by
      simp only [CoreFunction.blockSuccs, hblk, hterm, CoreFunction.termSuccs,
        List.mem_cons, List.not_mem_nil, or_false]
      by_cases hn : n ≠ 0 <;> simp [hn]
    have hJ : IsJumpStep fn tr j :=
      ⟨hj1, _, hblk, hend, by rw [hst_next]; exact hsucc, by rw [hst_next]⟩
    exact happly_pres _ _ _ _ happly (hno_bp (if n ≠ 0 then tT else fT) targetBlk hJ (by rw [hst_next]) htarget)
  | ret _ _ _ _ _ => rfl
  | minorGC _ _ => rfl
  | majorGC _ _ => rfl

/-- **Unified Non-Redefinition Lemma (`reg_unchanged_after_inst_last_exec`)**:
    Suppose instruction `d` dominates `tr[k_s]` (via `ChainDom`), `k_d < k_s` is the maximal
    execution of `d` prior to `k_s`. Then:
    1. If `fn.regDef r = some (.inst d)`, then `tr[k_s].regs r = tr[k_d + 1].regs r`.
    2. If `RegDomLoc fn y d`, then `tr[k_s].regs y = tr[k_d].regs y`! -/
theorem reg_unchanged_after_inst_last_exec {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hdom : DomValid fn) (hreg : RegDefsValid fn)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0)
    {d : InstLoc} {k_d k_s : Nat} (hks : k_s < tr.length) (hkd : k_d < k_s)
    (hd_lt : ∀ blk, fn.blocks[d.block]? = some blk → d.index < blk.insts.length)
    (hexec : ExecutesInstAt tr d k_d)
    (hmax : ∀ j, k_d < j → j < k_s → ¬ ExecutesInstAt tr d j)
    (hdom_ds : (d.block = tr[k_s].blk ∧ d.index < tr[k_s].idx) ∨
               (d.block ≠ tr[k_s].blk ∧ ChainDom fn d.block tr[k_s].blk)) :
    (∀ r, fn.regDef r = some (.inst d) →
      tr[k_s].regs r = (tr[k_d + 1]'(Nat.lt_of_le_of_lt hkd hks)).regs r) ∧
    (∀ y, RegDomLoc fn y d →
      tr[k_s].regs y = (tr[k_d]'(Nat.lt_trans hkd hks)).regs y) := by
  obtain ⟨_, hkd_b, hkd_i, hkd1_b, hkd1_i⟩ := hexec
  have hpart := after_start_partition hdom ht hinitB hks (Nat.succ_le_of_lt hkd)
    (start := some d) ⟨hd_lt, hkd1_b, hkd1_i, fun t ht1 ht2 => hmax t (by omega) ht2⟩
  dsimp only [optStartBlock, optStartIdx] at hpart
  constructor
  · intro r hr_def
    have hstep_r : ∀ j (hj : j < k_s), k_d + 1 ≤ j →
        (tr[j + 1]'(Nat.lt_of_le_of_lt hj hks)).regs r = (tr[j]'(Nat.lt_trans hj hks)).regs r := by
      intro j hj hj1
      apply coreStep_regs_eq_of_no_write ht (Nat.lt_of_le_of_lt hj hks) r
      · intro blk inst dst hblk hinst hdst hbe hinc heq
        subst heq
        have hdef := (hreg.inst_dst_ok _ blk _ inst dst hblk hinst hdst).2.1
        rw [hr_def] at hdef
        cases hdef
        exact hmax j (by omega) hj ⟨Nat.lt_of_le_of_lt hj hks, rfl, rfl, hbe, hinc⟩
      · intro target targetBlk _ _ htblk bp hbp heq
        subst heq
        obtain ⟨i_bp, hi_bp, hget_bp⟩ := List.getElem_of_mem hbp
        have hdef := (hreg.bparam_ok target targetBlk i_bp bp htblk (List.getElem?_eq_getElem hi_bp ▸ congrArg some hget_bp)).2.1
        rw [hr_def] at hdef; cases hdef
    have hchain : ∀ m (hm : m ≤ k_s), k_d + 1 ≤ m →
        (tr[m]'(Nat.lt_of_le_of_lt hm hks)).regs r = (tr[k_d + 1]'(Nat.lt_of_le_of_lt hkd hks)).regs r := by
      intro m
      induction m with
      | zero => intro _ hge; omega
      | succ m ih =>
        intro hm hge
        rcases Nat.lt_or_eq_of_le hge with hlt | heq
        · exact (hstep_r m hm (Nat.le_of_lt_succ hlt)).trans (ih (Nat.le_of_lt hm) (Nat.le_of_lt_succ hlt))
        · exact congrArg (fun st => st.regs r)
            (list_getElem_eq_of_eq (Nat.lt_of_le_of_lt hm hks) (Nat.lt_of_le_of_lt hkd hks) heq.symm)
    exact hchain k_s (Nat.le_refl _) (Nat.succ_le_of_lt hkd)
  · intro y hy_dom
    have hstep_y : ∀ j (hj : j < k_s), k_d ≤ j →
        (tr[j + 1]'(Nat.lt_of_le_of_lt hj hks)).regs y = (tr[j]'(Nat.lt_trans hj hks)).regs y := by
      intro j hj hj1
      apply coreStep_regs_eq_of_no_write ht (Nat.lt_of_le_of_lt hj hks) y
      · intro blk inst dst hblk hinst hdst _ _ heq
        subst heq
        have hdef := (hreg.inst_dst_ok _ blk _ inst dst hblk hinst hdst).2.1
        have hy2 := hy_dom.2
        rw [hdef] at hy2
        dsimp only at hy2
        rcases Nat.lt_or_eq_of_le hj1 with hgt | rfl
        · rcases hdom_ds with ⟨hsame_ds, hilt_ds⟩ | ⟨hne_ds, hcd_ds⟩
          · obtain ⟨_, hstay⟩ := hpart.1 hsame_ds hilt_ds
            have ⟨hjb, hji, _⟩ := hstay j hgt (Nat.le_of_lt hj)
            rcases hy2 with ⟨_, hlt⟩ | ⟨hne, _⟩
            · omega
            · exact hne hjb
          · obtain ⟨k_exit, _, _, _, _, hstay_pre, hno_rev⟩ := hpart.2 hne_ds
            by_cases hle_ex : j ≤ k_exit
            · have ⟨hjb, hji⟩ := hstay_pre j hgt hle_ex
              rcases hy2 with ⟨_, hlt⟩ | ⟨hne, _⟩
              · omega
              · exact hne hjb
            · have hjb_ne : (tr[j]'(Nat.lt_trans hj hks)).blk ≠ d.block := hno_rev j (by omega) (Nat.le_of_lt hj)
              have hcd_dj : ChainDom fn d.block (tr[j]'(Nat.lt_trans hj hks)).blk :=
                chainDom_propagates_backward hdom ht hinitB hks (Nat.le_of_lt hj) hcd_ds
                  (fun t ht1 ht2 => hno_rev t (by omega) ht2)
              rcases hy2 with ⟨hs, _⟩ | ⟨_, hcd_jd⟩
              · exact hjb_ne hs
              · exact hjb_ne (chainDom_antisymm hdom ht hinitB (Nat.lt_trans hj hks) rfl hcd_jd hcd_dj)
        · rcases hy2 with ⟨_, hlt⟩ | ⟨hne, _⟩
          · omega
          · exact hne hkd_b
      · intro target targetBlk hJ hjb_next htblk bp hbp heq
        subst heq
        obtain ⟨i_bp, hi_bp, hget_bp⟩ := List.getElem_of_mem hbp
        have hdef := (hreg.bparam_ok target targetBlk i_bp bp htblk (List.getElem?_eq_getElem hi_bp ▸ congrArg some hget_bp)).2.1
        have hy2 := hy_dom.2
        rw [hdef] at hy2
        dsimp only at hy2
        rcases Nat.lt_or_eq_of_le hj1 with hgt | rfl
        · rcases hdom_ds with ⟨hsame_ds, hilt_ds⟩ | ⟨hne_ds, hcd_ds⟩
          · exact (hpart.1 hsame_ds hilt_ds).1 j hgt hj hJ
          · obtain ⟨k_exit, _, _, _, hnoJ_pre, _, hno_rev⟩ := hpart.2 hne_ds
            have hge_ex : k_exit ≤ j := Classical.byContradiction fun hlt => hnoJ_pre j hgt (by omega) hJ
            have htgt_ne : target ≠ d.block := hjb_next ▸ hno_rev (j + 1) (by omega) (Nat.succ_le_of_lt hj)
            have hcd_dt : ChainDom fn d.block target :=
              hjb_next ▸ chainDom_propagates_backward hdom ht hinitB hks (Nat.succ_le_of_lt hj) hcd_ds
                (fun t ht1 ht2 => hno_rev t (by omega) ht2)
            exact htgt_ne (chainDom_antisymm hdom ht hinitB (Nat.lt_of_le_of_lt hj hks) hjb_next hy2 hcd_dt)
        · obtain ⟨_, _, _, _, _, hi0⟩ := hJ
          omega
    have hchain : ∀ m (hm : m ≤ k_s), k_d ≤ m →
        (tr[m]'(Nat.lt_of_le_of_lt hm hks)).regs y = (tr[k_d]'(Nat.lt_trans hkd hks)).regs y := by
      intro m
      induction m with
      | zero =>
        intro hm hge
        have hkd0 : 0 = k_d := by omega
        exact congrArg (fun st => st.regs y) (list_getElem_eq_of_eq (Nat.lt_of_le_of_lt hm hks) (Nat.lt_trans hkd hks) hkd0)
      | succ m ih =>
        intro hm hge
        rcases Nat.lt_or_eq_of_le hge with hlt | heq
        · exact (hstep_y m hm (Nat.le_of_lt_succ hlt)).trans (ih (Nat.le_of_lt hm) (Nat.le_of_lt_succ hlt))
        · exact congrArg (fun st => st.regs y) (list_getElem_eq_of_eq (Nat.lt_of_le_of_lt hm hks) (Nat.lt_trans hkd hks) heq.symm)
    exact hchain k_s (Nat.le_refl _) (Nat.le_of_lt hkd)

/-- `extRoots` is completely invariant along any `CoreTrace`. -/
theorem trace_extRoots_const {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr) :
    ∀ k (hk : k < tr.length), tr[k].extRoots = (tr[0]'(ht.nonempty)).extRoots := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hstep := ht.step_at k hk
    have heq : tr[k + 1].extRoots = (tr[k]'(Nat.lt_of_succ_lt hk)).extRoots := by
      generalize hst : tr[k + 1] = stNext at hstep ⊢
      cases hstep <;> rfl
    exact heq.trans (ih (Nat.lt_of_succ_lt hk))

/-- **Copy-Alias Value Equality (`trace_copy_alias_eq`)**:
    Along any trace starting at `(0, 0)`, every register `r` dominating `tr[k]` (`RegDomLoc`)
    holds the EXACT same runtime value as its canonical root `fn.stripCopyAliases r`, and
    `fn.stripCopyAliases r` likewise satisfies `RegDomLoc` at `tr[k]`! -/
theorem trace_copy_alias_eq {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} (hdom : DomValid fn) (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0) (hinitI : (tr[0]'(ht.nonempty)).idx = 0)
    {k : Nat} (hk : k < tr.length) :
    ∀ fuel r, RegDomLoc fn r ⟨tr[k].blk, tr[k].idx⟩ →
      tr[k].regs r = tr[k].regs (fn.stripCopyFuel fuel r) ∧
      RegDomLoc fn (fn.stripCopyFuel fuel r) ⟨tr[k].blk, tr[k].idx⟩ := by
  intro fuel
  induction fuel with
  | zero => intro r hr; exact ⟨rfl, hr⟩
  | succ fuel ih =>
    intro r hr
    unfold CoreFunction.stripCopyFuel
    cases hstep_c : fn.stepCopyAlias r with
    | none => exact ⟨rfl, hr⟩
    | some src =>
      unfold CoreFunction.stepCopyAlias at hstep_c
      cases hd : fn.regDef r with
      | none => rw [hd] at hstep_c; cases hstep_c
      | some rd =>
        rw [hd] at hstep_c
        cases rd with
        | param _ | zeroInit | blockParam _ _ => cases hstep_c
        | inst d =>
          dsimp only at hstep_c
          cases hget : fn.getInst? d with
          | none => rw [hget] at hstep_c; cases hstep_c
          | some instD =>
            rw [hget] at hstep_c; dsimp only at hstep_c
            cases hop : instD.op <;> rw [hop] at hstep_c
            all_goals try cases hstep_c
            rename_i opSrc
            cases opSrc with
            | constNull | constScalar _ => cases hstep_c
            | reg src0 =>
              cases hstep_c
              have ⟨blkD, hblkD, hinstD⟩ : ∃ blkD, fn.blocks[d.block]? = some blkD ∧ blkD.insts[d.index]? = some instD := by
                unfold CoreFunction.getInst? at hget
                cases hb : fn.blocks[d.block]? with
                | none => rw [hb] at hget; cases hget
                | some b => rw [hb] at hget; exact ⟨b, rfl, hget⟩
              have hd_lt : d.index < blkD.insts.length := by
                cases hc : decide (d.index < blkD.insts.length) with
                | true => exact of_decide_eq_true hc
                | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hc))] at hinstD; cases hinstD
              have hdom_ds := hr.2; rw [hd] at hdom_ds
              obtain ⟨k_d, hkd_lt, hexec, hmax⟩ :=
                chainDom_inst_last_exec hdom ht hinitB hinitI hblkD hd_lt hk hdom_ds
              have hsrc_dom_d : RegDomLoc fn src d := by
                have hd_op := hty.inst_ops_dom d.block blkD d.index instD hblkD hinstD (.reg src)
                  (by rw [hop]; exact List.mem_cons_self ..)
                exact operandDominatesInst_to_regDomLoc hd_op
              have hsrc_dom_k : RegDomLoc fn src ⟨tr[k].blk, tr[k].idx⟩ :=
                regDomLoc_trans_inst hdom ht hinitB hk hsrc_dom_d hdom_ds
              have ⟨hr_eq, hsrc_eq⟩ := reg_unchanged_after_inst_last_exec hdom hreg ht hinitB hk hkd_lt
                (fun b hb => by rw [hblkD] at hb; cases hb; exact hd_lt) hexec hmax hdom_ds
              have hr_val_kd : (tr[k_d + 1]'(Nat.lt_of_le_of_lt hkd_lt hk)).regs r =
                  (tr[k_d]'(Nat.lt_trans hkd_lt hk)).regs src := by
                have hdst_r : instD.dst = some r := by
                  obtain ⟨i0, hg0, hd0, _⟩ := hreg.def_inv_inst r hr.1 d hd
                  rw [hget] at hg0; cases hg0; exact hd0
                obtain ⟨_, hkd_b, hkd_i, _, hkd1_i⟩ := hexec
                have hst := ht.step_at k_d (Nat.lt_of_le_of_lt hkd_lt hk)
                generalize hst0 : (tr[k_d]'(Nat.lt_trans hkd_lt hk)) = s0 at hst hkd_b hkd_i ⊢
                generalize hst1 : (tr[k_d + 1]'(Nat.lt_of_le_of_lt hkd_lt hk)) = s1 at hst hkd1_i ⊢
                cases hst with
                | copy _ hbk hins hop' hdst' hev =>
                  rw [hkd_b, hblkD] at hbk; cases hbk
                  rw [hkd_i, hinstD] at hins; cases hins
                  rw [hop] at hop'; cases hop'
                  rw [hdst_r] at hdst'; cases hdst'
                  simp only [setReg, beq_self_eq_true, ite_true]
                  exact hev.symm
                | alloc _ hbk hins hop' _ _ | move _ hbk hins hop' _ _ | borrow _ hbk hins hop' _ _
                | retain _ hbk hins hop' _ | release _ hbk hins hop' _ | fieldStorePtr _ hbk hins hop' _ _
                | fieldStoreNull _ hbk hins hop' _ _ | fieldLoadPtr _ hbk hins hop' _ _ _ _
                | fieldLoadNull _ hbk hins hop' _ _ | borrowFieldLoadPtr _ hbk hins hop' _ _ _ _
                | borrowFieldLoadNull _ hbk hins hop' _ _ | clearSlotPtr _ hbk hins hop' _
                | clearSlotNull _ hbk hins hop' _ | weakDowngradePtr _ hbk hins hop' _ _ _ _ _
                | weakUpgrade _ hbk hins hop' _ _ | weakRelease _ hbk hins hop' _
                | scalarOp _ hbk hins hop' _ _ _ | zeroInit _ hbk hins hop' _ | call _ hbk hins hop' _ _ _ =>
                  rw [hkd_b, hblkD] at hbk; cases hbk; rw [hkd_i, hinstD] at hins; cases hins; rw [hop] at hop'; cases hop'
                | jump _ _ _ _ _ _ | condBranch _ _ _ _ _ _ _ | ret _ _ _ _ _ | minorGC _ _ | majorGC _ _ =>
                  dsimp only at hkd1_i; omega
              have hstep_val : tr[k].regs r = tr[k].regs src :=
                (hr_eq r hd).trans (hr_val_kd.trans (hsrc_eq src hsrc_dom_d).symm)
              have ⟨hrest_eq, hrest_dom⟩ := ih src hsrc_dom_k
              exact ⟨hstep_val.trans hrest_eq, hrest_dom⟩

/-- **Same-Object Alias Value Equality (`trace_sameObj_alias_eq`)**:
    Along any trace starting at `(0, 0)`, every register `r` dominating `tr[k]` holds the EXACT
    same runtime value as `fn.stripSameObjFuel fuel r` (chasing only `Copy` and `Borrow`, never
    crossing `BorrowFieldLoad` or `Call`). -/
theorem trace_sameObj_alias_eq {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} (hdom : DomValid fn) (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0) (hinitI : (tr[0]'(ht.nonempty)).idx = 0)
    {k : Nat} (hk : k < tr.length) :
    ∀ fuel r, RegDomLoc fn r ⟨tr[k].blk, tr[k].idx⟩ →
      tr[k].regs r = tr[k].regs (fn.stripSameObjFuel fuel r) ∧
      RegDomLoc fn (fn.stripSameObjFuel fuel r) ⟨tr[k].blk, tr[k].idx⟩ := by
  intro fuel
  induction fuel with
  | zero => intro r hr; exact ⟨rfl, hr⟩
  | succ fuel ih =>
    intro r hr
    unfold CoreFunction.stripSameObjFuel
    cases hstep_s : fn.stepSameObjAlias r with
    | none => exact ⟨rfl, hr⟩
    | some src =>
      unfold CoreFunction.stepSameObjAlias at hstep_s
      cases hd : fn.regDef r with
      | none => rw [hd] at hstep_s; cases hstep_s
      | some rd =>
        rw [hd] at hstep_s
        cases rd with
        | param _ | zeroInit | blockParam _ _ => cases hstep_s
        | inst d =>
          dsimp only at hstep_s
          cases hget : fn.getInst? d with
          | none => rw [hget] at hstep_s; cases hstep_s
          | some instD =>
            rw [hget] at hstep_s; dsimp only at hstep_s
            have ⟨blkD, hblkD, hinstD⟩ : ∃ blkD, fn.blocks[d.block]? = some blkD ∧ blkD.insts[d.index]? = some instD := by
              unfold CoreFunction.getInst? at hget
              cases hb : fn.blocks[d.block]? with
              | none => rw [hb] at hget; cases hget
              | some b => rw [hb] at hget; exact ⟨b, rfl, hget⟩
            have hd_lt : d.index < blkD.insts.length := by
              cases hc : decide (d.index < blkD.insts.length) with
              | true => exact of_decide_eq_true hc
              | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hc))] at hinstD; cases hinstD
            have hdom_ds := hr.2; rw [hd] at hdom_ds
            obtain ⟨k_d, hkd_lt, hexec, hmax⟩ :=
              chainDom_inst_last_exec hdom ht hinitB hinitI hblkD hd_lt hk hdom_ds
            have ⟨hr_eq, hsrc_eq⟩ := reg_unchanged_after_inst_last_exec hdom hreg ht hinitB hk hkd_lt
              (fun b hb => by rw [hblkD] at hb; cases hb; exact hd_lt) hexec hmax hdom_ds
            have hdst_r : instD.dst = some r := by
              obtain ⟨i0, hg0, hd0, _⟩ := hreg.def_inv_inst r hr.1 d hd
              rw [hget] at hg0; cases hg0; exact hd0
            cases hop : instD.op <;> rw [hop] at hstep_s
            all_goals try cases hstep_s
            · rename_i opSrc
              cases opSrc with
              | constNull | constScalar _ => cases hstep_s
              | reg src0 =>
                cases hstep_s
                have hsrc_dom_d : RegDomLoc fn src d := operandDominatesInst_to_regDomLoc
                  (hty.inst_ops_dom d.block blkD d.index instD hblkD hinstD (.reg src) (by rw [hop]; exact List.mem_cons_self ..))
                have hsrc_dom_k := regDomLoc_trans_inst hdom ht hinitB hk hsrc_dom_d hdom_ds
                have hr_val_kd : (tr[k_d + 1]'(Nat.lt_of_le_of_lt hkd_lt hk)).regs r =
                    (tr[k_d]'(Nat.lt_trans hkd_lt hk)).regs src := by
                  obtain ⟨_, hkd_b, hkd_i, _, hkd1_i⟩ := hexec
                  have hst := ht.step_at k_d (Nat.lt_of_le_of_lt hkd_lt hk)
                  generalize hst0 : (tr[k_d]'(Nat.lt_trans hkd_lt hk)) = s0 at hst hkd_b hkd_i ⊢
                  generalize hst1 : (tr[k_d + 1]'(Nat.lt_of_le_of_lt hkd_lt hk)) = s1 at hst hkd1_i ⊢
                  cases hst with
                  | copy _ hbk hins hop' hdst' hev =>
                    rw [hkd_b, hblkD] at hbk; cases hbk; rw [hkd_i, hinstD] at hins; cases hins
                    rw [hop] at hop'; cases hop'; rw [hdst_r] at hdst'; cases hdst'
                    simp only [setReg, beq_self_eq_true, ite_true]; exact hev.symm
                  | alloc _ hbk hins hop' _ _ | move _ hbk hins hop' _ _ | borrow _ hbk hins hop' _ _
                  | retain _ hbk hins hop' _ | release _ hbk hins hop' _ | fieldStorePtr _ hbk hins hop' _ _
                  | fieldStoreNull _ hbk hins hop' _ _ | fieldLoadPtr _ hbk hins hop' _ _ _ _
                  | fieldLoadNull _ hbk hins hop' _ _ | borrowFieldLoadPtr _ hbk hins hop' _ _ _ _
                  | borrowFieldLoadNull _ hbk hins hop' _ _ | clearSlotPtr _ hbk hins hop' _
                  | clearSlotNull _ hbk hins hop' _ | weakDowngradePtr _ hbk hins hop' _ _ _ _ _
                  | weakUpgrade _ hbk hins hop' _ _ | weakRelease _ hbk hins hop' _
                  | scalarOp _ hbk hins hop' _ _ _ | zeroInit _ hbk hins hop' _ | call _ hbk hins hop' _ _ _ =>
                    rw [hkd_b, hblkD] at hbk; cases hbk; rw [hkd_i, hinstD] at hins; cases hins; rw [hop] at hop'; cases hop'
                  | jump _ _ _ _ _ _ | condBranch _ _ _ _ _ _ _ | ret _ _ _ _ _ | minorGC _ _ | majorGC _ _ =>
                    dsimp only at hkd1_i; omega
                have hstep_val : tr[k].regs r = tr[k].regs src :=
                  (hr_eq r hd).trans (hr_val_kd.trans (hsrc_eq src hsrc_dom_d).symm)
                have ⟨hrest_eq, hrest_dom⟩ := ih src hsrc_dom_k
                exact ⟨hstep_val.trans hrest_eq, hrest_dom⟩
            · rename_i opSrc
              cases opSrc with
              | constNull | constScalar _ => cases hstep_s
              | reg src0 =>
                cases hstep_s
                have hsrc_dom_d : RegDomLoc fn src d := operandDominatesInst_to_regDomLoc
                  (hty.inst_ops_dom d.block blkD d.index instD hblkD hinstD (.reg src) (by rw [hop]; exact List.mem_cons_self ..))
                have hsrc_dom_k := regDomLoc_trans_inst hdom ht hinitB hk hsrc_dom_d hdom_ds
                have hr_val_kd : (tr[k_d + 1]'(Nat.lt_of_le_of_lt hkd_lt hk)).regs r =
                    (tr[k_d]'(Nat.lt_trans hkd_lt hk)).regs src := by
                  obtain ⟨_, hkd_b, hkd_i, _, hkd1_i⟩ := hexec
                  have hst := ht.step_at k_d (Nat.lt_of_le_of_lt hkd_lt hk)
                  generalize hst0 : (tr[k_d]'(Nat.lt_trans hkd_lt hk)) = s0 at hst hkd_b hkd_i ⊢
                  generalize hst1 : (tr[k_d + 1]'(Nat.lt_of_le_of_lt hkd_lt hk)) = s1 at hst hkd1_i ⊢
                  cases hst with
                  | borrow _ hbk hins hop' hdst' hev =>
                    rw [hkd_b, hblkD] at hbk; cases hbk; rw [hkd_i, hinstD] at hins; cases hins
                    rw [hop] at hop'; cases hop'; rw [hdst_r] at hdst'; cases hdst'
                    simp only [setReg, beq_self_eq_true, ite_true]; exact hev.symm
                  | alloc _ hbk hins hop' _ _ | copy _ hbk hins hop' _ _ | move _ hbk hins hop' _ _
                  | retain _ hbk hins hop' _ | release _ hbk hins hop' _ | fieldStorePtr _ hbk hins hop' _ _
                  | fieldStoreNull _ hbk hins hop' _ _ | fieldLoadPtr _ hbk hins hop' _ _ _ _
                  | fieldLoadNull _ hbk hins hop' _ _ | borrowFieldLoadPtr _ hbk hins hop' _ _ _ _
                  | borrowFieldLoadNull _ hbk hins hop' _ _ | clearSlotPtr _ hbk hins hop' _
                  | clearSlotNull _ hbk hins hop' _ | weakDowngradePtr _ hbk hins hop' _ _ _ _ _
                  | weakUpgrade _ hbk hins hop' _ _ | weakRelease _ hbk hins hop' _
                  | scalarOp _ hbk hins hop' _ _ _ | zeroInit _ hbk hins hop' _ | call _ hbk hins hop' _ _ _ =>
                    rw [hkd_b, hblkD] at hbk; cases hbk; rw [hkd_i, hinstD] at hins; cases hins; rw [hop] at hop'; cases hop'
                  | jump _ _ _ _ _ _ | condBranch _ _ _ _ _ _ _ | ret _ _ _ _ _ | minorGC _ _ | majorGC _ _ =>
                    dsimp only at hkd1_i; omega
                have hstep_val : tr[k].regs r = tr[k].regs src :=
                  (hr_eq r hd).trans (hr_val_kd.trans (hsrc_eq src hsrc_dom_d).symm)
                have ⟨hrest_eq, hrest_dom⟩ := ih src hsrc_dom_k
                exact ⟨hstep_val.trans hrest_eq, hrest_dom⟩

theorem maySameObjAlias_eval_eq {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} (hdom : DomValid fn) (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0) (hinitI : (tr[0]'(ht.nonempty)).idx = 0)
    {k : Nat} (hk : k < tr.length) {a b : Operand}
    (ha_dom : ∀ r, a = .reg r → RegDomLoc fn r ⟨tr[k].blk, tr[k].idx⟩)
    (hb_dom : ∀ r, b = .reg r → RegDomLoc fn r ⟨tr[k].blk, tr[k].idx⟩)
    (hmay : fn.maySameObjAlias a b = true) :
    evalOperand tr[k].regs a = evalOperand tr[k].regs b := by
  unfold CoreFunction.maySameObjAlias at hmay
  by_cases hab : a = b
  · rw [hab]
  · have hbf : (a == b) = false := beq_eq_false_iff_ne.mpr hab
    rw [hbf] at hmay; simp only [Bool.false_eq_true, ite_false] at hmay
    cases a <;> cases b <;> try cases hmay
    rename_i ra rb
    have heq := beq_iff_eq.mp hmay
    have ⟨ha_eq, _⟩ := trace_sameObj_alias_eq hdom hreg hty ht hinitB hinitI hk fn.numRegs ra (ha_dom ra rfl)
    have ⟨hb_eq, _⟩ := trace_sameObj_alias_eq hdom hreg hty ht hinitB hinitI hk fn.numRegs rb (hb_dom rb rfl)
    simp only [evalOperand]
    rw [ha_eq, heq, ← hb_eq]

private theorem regRootCount_mono (fn : CoreFunction) (regs : RegId → Option CoreVal)
    {m1 m2 : RegId → Nat} (hle : ∀ r < fn.numRegs, m1 r ≤ m2 r) (o : ObjId) :
    regRootCount fn regs m1 o ≤ regRootCount fn regs m2 o := by
  unfold regRootCount
  have hsum : ∀ (l : List RegId), (∀ r ∈ l, r < fn.numRegs) →
      (l.map fun r => if fn.stripCopyAliases r == r && regs r == some (.ptr o) then m1 r else 0).sum ≤
      (l.map fun r => if fn.stripCopyAliases r == r && regs r == some (.ptr o) then m2 r else 0).sum := by
    intro l hl
    induction l with
    | nil => exact Nat.le_refl 0
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hle a (hl a (List.mem_cons_self ..))
      have ht := ih (fun r hr => hl r (List.mem_cons_of_mem a hr))
      split <;> omega
  exact hsum (List.range fn.numRegs) (fun r hr => List.mem_range.mp hr)

/-- **Parameterized R8c Borrow-Anchoring Reachability Soundness (`trace_borrow_anchored_reach_with_mult`)**:
    Whenever `checkBorrowAnchoredFuel fn lin' fuel cur = true` on a dominating `Borrowed(0)` register `cur`
    holding `.ptr o` at step `k` (with `m' ≤ tr[k].ownedMult`, `LinSound fn { tr[k] with ownedMult := m' } lin'`,
    and `SlotBorrowSound fn tr[k] lin'`), `o` is reachable in `tr[k].heap.G_heap TG` from an anchor `w`
    satisfying `tr[k].extRoots w + regRootCount fn tr[k].regs m' w ≥ 1` (and `o ∈ tr[k].heap.liveIds`)! -/
theorem trace_borrow_anchored_reach_with_mult {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} (hdom : DomValid fn) (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    (horacle : CallOracleSound TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0) (hinitI : (tr[0]'(ht.nonempty)).idx = 0)
    {k : Nat} (hk : k < tr.length)
    (hinv_prefix : ∀ j (hj : j ≤ k), FrameInv TG FS fn (tr[j]'(Nat.lt_of_le_of_lt hj hk)))
    {m' : RegId → Nat} {lin' : RegId → LinState}
    (hm'_le : ∀ r < fn.numRegs, m' r ≤ tr[k].ownedMult r)
    (hlin' : LinSound fn { tr[k] with ownedMult := m' } lin')
    (hsb' : SlotBorrowSound fn tr[k] lin')
    (hpb' : PhiBorrowSoundWithMult TG fn tr[k] m' lin') :
    ∀ fuel cur o,
      RegDomLoc fn cur ⟨tr[k].blk, tr[k].idx⟩ →
      lin' (fn.stripCopyAliases cur) = .borrowed 0 →
      checkBorrowAnchoredFuel fn lin' fuel cur = true →
      tr[k].regs cur = some (.ptr o) →
      ∃ w, (tr[k].extRoots w + regRootCount fn tr[k].regs m' w ≥ 1) ∧
        Reach (tr[k].heap.G_heap TG) w o ∧ o ∈ tr[k].heap.liveIds := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h _; cases h
  | succ fuel ih =>
    intro cur o hcur_dom hbor0 hanch hcur_val
    unfold checkBorrowAnchoredFuel at hanch
    dsimp only at hanch
    let root := fn.stripCopyAliases cur
    have ⟨hcur_eq, hroot_dom⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hk fn.numRegs cur hcur_dom
    have hroot_val : tr[k].regs root = some (.ptr o) := hcur_eq.symm.trans hcur_val
    have hroot_can : fn.stripCopyAliases root = root := hreg.stripCopy_idemp hcur_dom.1
    have hinv_k := hinv_prefix k (Nat.le_refl k)
    have hlive_of_m' : ∀ w, tr[k].extRoots w + regRootCount fn tr[k].regs m' w ≥ 1 → w ∈ tr[k].heap.liveIds := by
      intro w hw
      have hmono := regRootCount_mono fn tr[k].regs hm'_le w
      have hpart := hinv_k.root_partition w
      exact hinv_k.wf.i3_root_closure w (by omega)
    by_cases hpin : fn.isExtPinnedBorrowDef root = true
    · have hext := hinv_k.extPinned_root root hroot_dom.1 hroot_can hpin o hroot_val
      have hpos : tr[k].extRoots o + regRootCount fn tr[k].regs m' o ≥ 1 := by omega
      exact ⟨o, hpos, Reach.refl o, hlive_of_m' o hpos⟩
    · by_cases hphi : fn.isPhiBorrowDef root = true
      · exact hpb' root hroot_dom.1 hroot_can hphi hbor0 o hroot_val
      have hpinF : fn.isExtPinnedBorrowDef root = false := Bool.eq_false_iff.mpr hpin
      have hphiF : fn.isPhiBorrowDef root = false := Bool.eq_false_iff.mpr hphi
      change (if (fn.isExtPinnedBorrowDef root || fn.isPhiBorrowDef root) then true else _) = true at hanch
      rw [hpinF, hphiF] at hanch
      simp only [Bool.or_false, Bool.false_eq_true, ite_false] at hanch
      cases hanc : fn.borrowAnchorOf root with
      | none => rw [hanc] at hanch; cases hanch
      | some anc =>
        rw [hanc] at hanch
        unfold CoreFunction.borrowAnchorOf at hanc
        rw [hroot_can] at hanc
        dsimp only at hanc
        cases hd : fn.regDef root with
        | none => rw [hd] at hanc; cases hanc
        | some rd =>
          rw [hd] at hanc
          cases rd with
          | param _ | zeroInit | blockParam _ _ => cases hanc
          | inst d =>
            dsimp only at hanc
            cases hget : fn.getInst? d with
            | none => rw [hget] at hanc; cases hanc
            | some instD =>
              rw [hget] at hanc; dsimp only at hanc
              have ⟨blkD, hblkD, hinstD⟩ : ∃ blkD, fn.blocks[d.block]? = some blkD ∧ blkD.insts[d.index]? = some instD := by
                unfold CoreFunction.getInst? at hget
                cases hb : fn.blocks[d.block]? with
                | none => rw [hb] at hget; cases hget
                | some b => rw [hb] at hget; exact ⟨b, rfl, hget⟩
              have hd_lt : d.index < blkD.insts.length := by
                cases hc : decide (d.index < blkD.insts.length) with
                | true => exact of_decide_eq_true hc
                | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hc))] at hinstD; cases hinstD
              have hdom_ds := hroot_dom.2
              dsimp only [root, CoreFunction.stripCopyAliases] at hd
              rw [hd] at hdom_ds
              cases hop : instD.op <;> rw [hop] at hanc <;> try dsimp only at hanc
              all_goals try cases hanc
              · -- Case 1: `borrow (.reg srcR)`
                rename_i srcOp
                cases srcOp with
                | constNull | constScalar _ => cases hanc
                | reg srcR =>
                  cases hanc
                  obtain ⟨k_d, hkd_lt, hexec, hmax⟩ :=
                    chainDom_inst_last_exec hdom ht hinitB hinitI hblkD hd_lt hk hdom_ds
                  have ⟨hr_eq, hy_eq⟩ := reg_unchanged_after_inst_last_exec hdom hreg ht hinitB hk hkd_lt
                    (fun b hb => by rw [hblkD] at hb; cases hb; exact hd_lt) hexec hmax hdom_ds
                  have hdst_root : instD.dst = some root := by
                    obtain ⟨i0, hg0, hd0, _⟩ := hreg.def_inv_inst root hroot_dom.1 d hd
                    rw [hget] at hg0; cases hg0; exact hd0
                  have hsrc_dom_d : RegDomLoc fn srcR d := operandDominatesInst_to_regDomLoc
                    (hty.inst_ops_dom d.block blkD d.index instD hblkD hinstD (.reg srcR) (by rw [hop]; exact List.mem_cons_self ..))
                  have ⟨hsrc_ca, hanc_dom_d⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI (Nat.lt_trans hkd_lt hk)
                    fn.numRegs srcR (by rw [hexec.2.1, hexec.2.2.1]; exact hsrc_dom_d)
                  have hanc_dom_d' : RegDomLoc fn (fn.stripCopyAliases srcR) d := by
                    rw [hexec.2.1, hexec.2.2.1] at hanc_dom_d; exact hanc_dom_d
                  have hanc_dom_k := regDomLoc_trans_inst hdom ht hinitB hk hanc_dom_d' hdom_ds
                  have hanc_can : fn.stripCopyAliases (fn.stripCopyAliases srcR) = fn.stripCopyAliases srcR :=
                    hreg.stripCopy_idemp hsrc_dom_d.1
                  have hr_kd1 : (tr[k_d + 1]'(Nat.lt_of_le_of_lt hkd_lt hk)).regs root = some (.ptr o) :=
                    (hr_eq root hd).symm.trans hroot_val
                  have hkd_src : (tr[k_d]'(Nat.lt_trans hkd_lt hk)).regs srcR = some (.ptr o) := by
                    obtain ⟨_, hkd_b, hkd_i, _, hkd1_i⟩ := hexec
                    have hst := ht.step_at k_d (Nat.lt_of_le_of_lt hkd_lt hk)
                    generalize hs0 : (tr[k_d]'(Nat.lt_trans hkd_lt hk)) = s0 at hst hkd_b hkd_i ⊢
                    generalize hs1 : (tr[k_d + 1]'(Nat.lt_of_le_of_lt hkd_lt hk)) = s1 at hst hkd1_i hr_kd1
                    cases hst with
                    | borrow _ hbk hins hop' hdst' hev =>
                      rw [hkd_b, hblkD] at hbk; cases hbk; rw [hkd_i, hinstD] at hins; cases hins
                      rw [hop] at hop'; cases hop'; rw [hdst_root] at hdst'; cases hdst'
                      simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hr_kd1
                      rw [← hr_kd1]; exact hev
                    | alloc _ hbk hins hop' _ _ | copy _ hbk hins hop' _ _ | move _ hbk hins hop' _ _
                    | retain _ hbk hins hop' _ | release _ hbk hins hop' _ | fieldStorePtr _ hbk hins hop' _ _
                    | fieldStoreNull _ hbk hins hop' _ _ | fieldLoadPtr _ hbk hins hop' _ _ _ _
                    | fieldLoadNull _ hbk hins hop' _ _ | borrowFieldLoadPtr _ hbk hins hop' _ _ _ _
                    | borrowFieldLoadNull _ hbk hins hop' _ _ | clearSlotPtr _ hbk hins hop' _
                    | clearSlotNull _ hbk hins hop' _ | weakDowngradePtr _ hbk hins hop' _ _ _ _ _
                    | weakUpgrade _ hbk hins hop' _ _ | weakRelease _ hbk hins hop' _
                    | scalarOp _ hbk hins hop' _ _ _ | zeroInit _ hbk hins hop' _ | call _ hbk hins hop' _ _ _ =>
                      rw [hkd_b, hblkD] at hbk; cases hbk; rw [hkd_i, hinstD] at hins; cases hins; rw [hop] at hop'; cases hop'
                    | jump _ _ _ _ _ _ | condBranch _ _ _ _ _ _ _ | ret _ _ _ _ _ | minorGC _ _ | majorGC _ _ =>
                      dsimp only at hkd1_i; omega
                  have hanc_val : tr[k].regs (fn.stripCopyAliases srcR) = some (.ptr o) :=
                    (hy_eq _ hanc_dom_d').trans (hsrc_ca.symm.trans hkd_src)
                  have hlin_anc := hlin' _ hanc_dom_k.1 hanc_can
                  dsimp only at hanch
                  cases hla : lin' (fn.stripCopyAliases srcR) with
                  | owned c =>
                    rw [hla] at hanch hlin_anc; dsimp only [LinMultMatch] at hlin_anc
                    have hrc := regRootCount_ge_of_mem fn tr[k].regs m' hanc_dom_k.1 hanc_can hanc_val
                    have hpos : tr[k].extRoots o + regRootCount fn tr[k].regs m' o ≥ 1 := by omega
                    exact ⟨o, hpos, Reach.refl o, hlive_of_m' o hpos⟩
                  | borrowed j =>
                    rw [hla] at hanch hlin_anc; dsimp only [LinMultMatch] at hlin_anc
                    by_cases hj : j ≥ 1
                    · have hrc := regRootCount_ge_of_mem fn tr[k].regs m' hanc_dom_k.1 hanc_can hanc_val
                      have hpos : tr[k].extRoots o + regRootCount fn tr[k].regs m' o ≥ 1 := by omega
                      exact ⟨o, hpos, Reach.refl o, hlive_of_m' o hpos⟩
                    · dsimp only at hanch
                      simp only [hj, ite_false] at hanch
                      have hj0 : j = 0 := by omega
                      subst hj0
                      exact ih _ o hanc_dom_k (by rw [hanc_can]; exact hla) hanch hanc_val
                  | uninit | consumed | severed | maybeConsumed => rw [hla] at hanch; cases hanch
              · -- Case 2: `borrowFieldLoad (.reg recvR) bSlot` — direct via `SlotBorrowSound`!
                rename_i recvOp bSlot
                cases recvOp with
                | constNull | constScalar _ => cases hanc
                | reg recvR =>
                  cases hanc
                  have hsb_root : fn.slotBorrowOf root = some (fn.stripCopyAliases recvR, bSlot) := by
                    unfold CoreFunction.slotBorrowOf
                    rw [hroot_can]; dsimp only [root, CoreFunction.stripCopyAliases]; rw [hd]; dsimp only; rw [hget]; dsimp only; rw [hop]
                  obtain ⟨u, hanc_val, hslot_u⟩ :=
                    hsb' root hroot_dom.1 hroot_can ⟨0, hbor0⟩ (fn.stripCopyAliases recvR) bSlot hsb_root o hroot_val
                  have hrecv_dom_d : RegDomLoc fn recvR d := operandDominatesInst_to_regDomLoc
                    (hty.inst_ops_dom d.block blkD d.index instD hblkD hinstD (.reg recvR) (by rw [hop]; exact List.mem_cons_self ..))
                  have hrecv_dom_k := regDomLoc_trans_inst hdom ht hinitB hk hrecv_dom_d hdom_ds
                  have hanc_dom_k := (trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hk fn.numRegs recvR hrecv_dom_k).2
                  change RegDomLoc fn (fn.stripCopyAliases recvR) ⟨tr[k].blk, tr[k].idx⟩ at hanc_dom_k
                  have hanc_can : fn.stripCopyAliases (fn.stripCopyAliases recvR) = fn.stripCopyAliases recvR :=
                    hreg.stripCopy_idemp hrecv_dom_k.1
                  have hlin_anc := hlin' _ hanc_dom_k.1 hanc_can
                  change LinMultMatch (m' (fn.stripCopyAliases recvR)) (lin' (fn.stripCopyAliases recvR)) at hlin_anc
                  have hu_reach : ∃ w, (tr[k].extRoots w + regRootCount fn tr[k].regs m' w ≥ 1) ∧
                      Reach (tr[k].heap.G_heap TG) w u ∧ u ∈ tr[k].heap.liveIds := by
                    dsimp only at hanch
                    cases hla : lin' (fn.stripCopyAliases recvR) with
                    | owned c =>
                      rw [hla] at hanch hlin_anc; dsimp only [LinMultMatch] at hlin_anc
                      have hrc := regRootCount_ge_of_mem fn tr[k].regs m' hanc_dom_k.1 hanc_can hanc_val
                      have hpos : tr[k].extRoots u + regRootCount fn tr[k].regs m' u ≥ 1 := by omega
                      exact ⟨u, hpos, Reach.refl u, hlive_of_m' u hpos⟩
                    | borrowed j =>
                      rw [hla] at hanch hlin_anc; dsimp only [LinMultMatch] at hlin_anc
                      by_cases hj : j ≥ 1
                      · have hrc := regRootCount_ge_of_mem fn tr[k].regs m' hanc_dom_k.1 hanc_can hanc_val
                        have hpos : tr[k].extRoots u + regRootCount fn tr[k].regs m' u ≥ 1 := by omega
                        exact ⟨u, hpos, Reach.refl u, hlive_of_m' u hpos⟩
                      · dsimp only at hanch
                        simp only [hj, ite_false] at hanch
                        have hj0 : j = 0 := by omega
                        subst hj0
                        exact ih _ u hanc_dom_k (by rw [hanc_can]; exact hla) hanch hanc_val
                    | uninit | consumed | severed | maybeConsumed => rw [hla] at hanch; cases hanch
                  obtain ⟨w, hw_pos, hw_reach_u, hu_live⟩ := hu_reach
                  have hsome_u : (tr[k].heap.heap u).isSome := (tr[k].heap.heap_dom u).mpr hu_live
                  cases hru : tr[k].heap.heap u with
                  | none => simp [hru] at hsome_u
                  | some ru =>
                    have hsl := hslot_u ru hru
                    have hslot_mem : bSlot ∈ TG.strongSlots ru.ty :=
                      (hinv_k.wf.slots_dom u ru hru bSlot).mp (by simp [hsl])
                    have ho_live : o ∈ tr[k].heap.liveIds :=
                      hinv_k.wf.i3_heap_closure u ru bSlot o hru hslot_mem hsl
                    have hedge : ⟨u, bSlot, o⟩ ∈ (tr[k].heap.G_heap TG).edges :=
                      SafeState.mem_heapEdges_iff.mpr ⟨ru, hru, hslot_mem, hsl, ho_live⟩
                    exact ⟨w, hw_pos, hw_reach_u.trans (Reach.single ⟨⟨u, bSlot, o⟩, hedge, rfl, rfl⟩), ho_live⟩
              · -- Case 3: `call _ args abi` with `returnOwnership = .borrowed (some idxK)`
                rename_i fid args abi
                cases hro : abi.returnOwnership with
                | owned | fresh => rw [hro] at hanc; cases hanc
                | borrowed optK =>
                  rw [hro] at hanc
                  cases optK with
                  | none => cases hanc
                  | some idxK =>
                    dsimp only at hanc
                    cases hargK : args[idxK]? with
                    | none => rw [hargK] at hanc; cases hanc
                    | some opK =>
                      rw [hargK] at hanc
                      cases opK with
                      | constNull | constScalar _ => cases hanc
                      | reg srcR =>
                        cases hanc
                        obtain ⟨k_d, hkd_lt, hexec, hmax⟩ :=
                          chainDom_inst_last_exec hdom ht hinitB hinitI hblkD hd_lt hk hdom_ds
                        have ⟨hr_eq, hy_eq⟩ := reg_unchanged_after_inst_last_exec hdom hreg ht hinitB hk hkd_lt
                          (fun b hb => by rw [hblkD] at hb; cases hb; exact hd_lt) hexec hmax hdom_ds
                        have hdst_root : instD.dst = some root := by
                          obtain ⟨i0, hg0, hd0, _⟩ := hreg.def_inv_inst root hroot_dom.1 d hd
                          rw [hget] at hg0; cases hg0; exact hd0
                        have hsrc_mem : Operand.reg srcR ∈ CoreFunction.instOperands instD.op := by
                          rw [hop]; exact List.mem_of_getElem? hargK
                        have hsrc_dom_d : RegDomLoc fn srcR d := operandDominatesInst_to_regDomLoc
                          (hty.inst_ops_dom d.block blkD d.index instD hblkD hinstD (.reg srcR) hsrc_mem)
                        have ⟨hsrc_ca, hanc_dom_d⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI (Nat.lt_trans hkd_lt hk)
                          fn.numRegs srcR (by rw [hexec.2.1, hexec.2.2.1]; exact hsrc_dom_d)
                        have hanc_dom_d' : RegDomLoc fn (fn.stripCopyAliases srcR) d := by
                          rw [hexec.2.1, hexec.2.2.1] at hanc_dom_d; exact hanc_dom_d
                        have hanc_dom_k := regDomLoc_trans_inst hdom ht hinitB hk hanc_dom_d' hdom_ds
                        have hanc_can : fn.stripCopyAliases (fn.stripCopyAliases srcR) = fn.stripCopyAliases srcR :=
                          hreg.stripCopy_idemp hsrc_dom_d.1
                        have hinv_kd := hinv_prefix k_d (Nat.le_of_lt hkd_lt)
                        have hce := (trace_extRoots_const ht k hk).trans (trace_extRoots_const ht k_d (Nat.lt_trans hkd_lt hk)).symm
                        have hr_kd1 : (tr[k_d + 1]'(Nat.lt_of_le_of_lt hkd_lt hk)).regs root = some (.ptr o) :=
                          (hr_eq root hd).symm.trans hroot_val
                        have hkd_or_ext : (tr[k_d]'(Nat.lt_trans hkd_lt hk)).extRoots o ≥ 1 ∨
                            (tr[k_d]'(Nat.lt_trans hkd_lt hk)).regs srcR = some (.ptr o) := by
                          obtain ⟨_, hkd_b, hkd_i, _, hkd1_i⟩ := hexec
                          have hst := ht.step_at k_d (Nat.lt_of_le_of_lt hkd_lt hk)
                          generalize hs0 : (tr[k_d]'(Nat.lt_trans hkd_lt hk)) = s0 at hst hinv_kd hkd_b hkd_i ⊢
                          generalize hs1 : (tr[k_d + 1]'(Nat.lt_of_le_of_lt hkd_lt hk)) = s1 at hst hkd1_i hr_kd1
                          cases hst with
                          | call _ hbk hins hop' _ hargsEval hor =>
                            rw [hkd_b, hblkD] at hbk; cases hbk; rw [hkd_i, hinstD] at hins; cases hins
                            rw [hop] at hop'; cases hop'
                            simp only [stepCallRegs, hdst_root, setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hr_kd1
                            have hret := (horacle.ret_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv_kd.wf hor).2.2.1 idxK hro o hr_kd1
                            rcases hret with hext_kd | harg_val
                            · exact Or.inl hext_kd
                            · right
                              have hidx_lt : idxK < args.length := by
                                cases hc : decide (idxK < args.length) with
                                | true => exact of_decide_eq_true hc
                                | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hc))] at hargK; cases hargK
                              have hevK := hargsEval idxK hidx_lt
                              rw [hargK, harg_val] at hevK
                              exact hevK
                          | alloc _ hbk hins hop' _ _ | copy _ hbk hins hop' _ _ | move _ hbk hins hop' _ _
                          | borrow _ hbk hins hop' _ _ | retain _ hbk hins hop' _ | release _ hbk hins hop' _
                          | fieldStorePtr _ hbk hins hop' _ _ | fieldStoreNull _ hbk hins hop' _ _
                          | fieldLoadPtr _ hbk hins hop' _ _ _ _ | fieldLoadNull _ hbk hins hop' _ _
                          | borrowFieldLoadPtr _ hbk hins hop' _ _ _ _ | borrowFieldLoadNull _ hbk hins hop' _ _
                          | clearSlotPtr _ hbk hins hop' _ | clearSlotNull _ hbk hins hop' _
                          | weakDowngradePtr _ hbk hins hop' _ _ _ _ _ | weakUpgrade _ hbk hins hop' _ _
                          | weakRelease _ hbk hins hop' _ | scalarOp _ hbk hins hop' _ _ _ | zeroInit _ hbk hins hop' _ =>
                            rw [hkd_b, hblkD] at hbk; cases hbk; rw [hkd_i, hinstD] at hins; cases hins; rw [hop] at hop'; cases hop'
                          | jump _ _ _ _ _ _ | condBranch _ _ _ _ _ _ _ | ret _ _ _ _ _ | minorGC _ _ | majorGC _ _ =>
                            dsimp only at hkd1_i; omega
                        rcases hkd_or_ext with hext_kd | hevK
                        · have hpos : tr[k].extRoots o + regRootCount fn tr[k].regs m' o ≥ 1 := by
                            have hek : tr[k].extRoots o ≥ 1 := hce ▸ hext_kd; omega
                          exact ⟨o, hpos, Reach.refl o, hlive_of_m' o hpos⟩
                        · have hanc_val : tr[k].regs (fn.stripCopyAliases srcR) = some (.ptr o) :=
                            (hy_eq _ hanc_dom_d').trans (hsrc_ca.symm.trans hevK)
                          have hlin_anc := hlin' _ hanc_dom_k.1 hanc_can
                          dsimp only at hanch
                          cases hla : lin' (fn.stripCopyAliases srcR) with
                          | owned c =>
                            rw [hla] at hanch hlin_anc; dsimp only [LinMultMatch] at hlin_anc
                            have hrc := regRootCount_ge_of_mem fn tr[k].regs m' hanc_dom_k.1 hanc_can hanc_val
                            have hpos : tr[k].extRoots o + regRootCount fn tr[k].regs m' o ≥ 1 := by omega
                            exact ⟨o, hpos, Reach.refl o, hlive_of_m' o hpos⟩
                          | borrowed j =>
                            rw [hla] at hanch hlin_anc; dsimp only [LinMultMatch] at hlin_anc
                            by_cases hj : j ≥ 1
                            · have hrc := regRootCount_ge_of_mem fn tr[k].regs m' hanc_dom_k.1 hanc_can hanc_val
                              have hpos : tr[k].extRoots o + regRootCount fn tr[k].regs m' o ≥ 1 := by omega
                              exact ⟨o, hpos, Reach.refl o, hlive_of_m' o hpos⟩
                            · dsimp only at hanch
                              simp only [hj, ite_false] at hanch
                              have hj0 : j = 0 := by omega
                              subst hj0
                              exact ih _ o hanc_dom_k (by rw [hanc_can]; exact hla) hanch hanc_val
                          | uninit | consumed | severed | maybeConsumed => rw [hla] at hanch; cases hanch

/-- **Parameterized R8 Use-Op Reachability Guarantee (`checkR8UseOp_implies_reach_with_mult`)**:
    Any operand `op` passing `checkR8UseOp fn lin' op = true` (under `m' ≤ tr[k].ownedMult`,
    `LinSound`, and `SlotBorrowSound`) that dominates `tr[k]` and evaluates to `some (.ptr o)`
    guarantees an intact heap path `w ->* o` from an anchor `w` with `extRoots w + regRootCount m' w ≥ 1`
    and `o ∈ tr[k].heap.liveIds`! -/
theorem checkR8UseOp_implies_reach_with_mult {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} (hdom : DomValid fn) (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    (horacle : CallOracleSound TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0) (hinitI : (tr[0]'(ht.nonempty)).idx = 0)
    {k : Nat} (hk : k < tr.length)
    (hinv_prefix : ∀ j (hj : j ≤ k), FrameInv TG FS fn (tr[j]'(Nat.lt_of_le_of_lt hj hk)))
    {m' : RegId → Nat} {lin' : RegId → LinState}
    (hm'_le : ∀ r < fn.numRegs, m' r ≤ tr[k].ownedMult r)
    (hlin' : LinSound fn { tr[k] with ownedMult := m' } lin')
    (hsb' : SlotBorrowSound fn tr[k] lin')
    (hpb' : PhiBorrowSoundWithMult TG fn tr[k] m' lin')
    {op : Operand} {o : ObjId}
    (hop_dom : ∀ r, op = .reg r → RegDomLoc fn r ⟨tr[k].blk, tr[k].idx⟩)
    (huse : checkR8UseOp fn lin' op = true)
    (heval : evalOperand tr[k].regs op = some (.ptr o)) :
    ∃ w, (tr[k].extRoots w + regRootCount fn tr[k].regs m' w ≥ 1) ∧
      Reach (tr[k].heap.G_heap TG) w o ∧ o ∈ tr[k].heap.liveIds := by
  have hinv_k := hinv_prefix k (Nat.le_refl k)
  have hlive_of_m' : ∀ w, tr[k].extRoots w + regRootCount fn tr[k].regs m' w ≥ 1 → w ∈ tr[k].heap.liveIds := by
    intro w hw
    have hmono := regRootCount_mono fn tr[k].regs hm'_le w
    have hpart := hinv_k.root_partition w
    exact hinv_k.wf.i3_root_closure w (by omega)
  cases op with
  | constNull => simp [evalOperand] at heval
  | constScalar _ => simp [evalOperand] at heval
  | reg r =>
    have hr_dom := hop_dom r rfl
    have ⟨hca_eq, hroot_dom⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hk fn.numRegs r hr_dom
    let root := fn.stripCopyAliases r
    have hroot_can : fn.stripCopyAliases root = root := hreg.stripCopy_idemp hr_dom.1
    have hroot_val : tr[k].regs root = some (.ptr o) := hca_eq.symm.trans heval
    have hnot_zi : fn.isZeroInitReg root = false := by
      cases hzi : fn.isZeroInitReg root with
      | false => rfl
      | true =>
        have hnull := hinv_k.zeroInit_null root hroot_dom.1 hzi (.ptr o) hroot_val
        cases hnull
    have hstrong : (fn.regTy root).isStrongPtr = true := hinv_k.regs_ptr_strong root hroot_dom.1 o hroot_val
    have htracked : fn.isTrackedRoot root = true := by simp [CoreFunction.isTrackedRoot, hstrong, hnot_zi]
    unfold checkR8UseOp at huse
    dsimp only at huse
    change (if !fn.isTrackedRoot root then true else _) = true at huse
    rw [htracked] at huse
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at huse
    have hlin_r := hlin' root hroot_dom.1 hroot_can
    cases hla : lin' root with
    | owned c =>
      rw [hla] at huse hlin_r
      dsimp only [LinMultMatch, root, CoreFunction.stripCopyAliases] at hlin_r
      have hrc := regRootCount_ge_of_mem fn tr[k].regs m' hroot_dom.1 hroot_can hroot_val
      have hpos : tr[k].extRoots o + regRootCount fn tr[k].regs m' o ≥ 1 := by omega
      exact ⟨o, hpos, Reach.refl o, hlive_of_m' o hpos⟩
    | borrowed j =>
      rw [hla] at huse hlin_r
      dsimp only [LinMultMatch, root, CoreFunction.stripCopyAliases] at hlin_r
      by_cases hj : j ≥ 1
      · have hrc := regRootCount_ge_of_mem fn tr[k].regs m' hroot_dom.1 hroot_can hroot_val
        have hpos : tr[k].extRoots o + regRootCount fn tr[k].regs m' o ≥ 1 := by omega
        exact ⟨o, hpos, Reach.refl o, hlive_of_m' o hpos⟩
      · dsimp only at huse
        simp only [hj, ite_false] at huse
        have hj0 : j = 0 := by omega
        subst hj0
        exact trace_borrow_anchored_reach_with_mult hdom hreg hty horacle ht hinitB hinitI hk hinv_prefix
          hm'_le hlin' hsb' hpb' fn.numRegs root o hroot_dom (by rw [hroot_can]; exact hla) huse hroot_val
    | uninit | consumed | severed | maybeConsumed => rw [hla] at huse; cases huse

/-- **R8 Use-Op Reachability Guarantee (`checkR8UseOp_implies_reach`)**:
    Any operand `op` passing `checkR8UseOp fn linCur op = true` that dominates `tr[k]` and
    evaluates to `some (.ptr o)` guarantees `SafeState.Reach_heap TG tr[k].heap o` and `o ∈ tr[k].heap.liveIds`! -/
theorem checkR8UseOp_implies_reach {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} (hdom : DomValid fn) (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    (horacle : CallOracleSound TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0) (hinitI : (tr[0]'(ht.nonempty)).idx = 0)
    {k : Nat} (hk : k < tr.length)
    (hinv_prefix : ∀ j (hj : j ≤ k), FrameInv TG FS fn (tr[j]'(Nat.lt_of_le_of_lt hj hk)))
    {linCur : RegId → LinState} (hlin : LinSound fn tr[k] linCur)
    (hsb : SlotBorrowSound fn tr[k] linCur) (hpb : PhiBorrowSound TG fn tr[k] linCur)
    {op : Operand} {o : ObjId}
    (hop_dom : ∀ r, op = .reg r → RegDomLoc fn r ⟨tr[k].blk, tr[k].idx⟩)
    (huse : checkR8UseOp fn linCur op = true)
    (heval : evalOperand tr[k].regs op = some (.ptr o)) :
    SafeState.Reach_heap TG tr[k].heap o ∧ o ∈ tr[k].heap.liveIds := by
  have hinv_k := hinv_prefix k (Nat.le_refl k)
  obtain ⟨w, hw_pos, hw_reach, ho_live⟩ :=
    checkR8UseOp_implies_reach_with_mult hdom hreg hty horacle ht hinitB hinitI hk hinv_prefix
      (m' := tr[k].ownedMult) (lin' := linCur) (fun _ _ => Nat.le_refl _) hlin hsb hpb hop_dom huse heval
  have hw_root : tr[k].heap.roots w ≥ 1 := by rw [hinv_k.root_partition w]; exact hw_pos
  exact ⟨⟨ho_live, w, hw_root, hw_reach⟩, ho_live⟩

/-- **R8 Consume-Op Root Guarantee (`stepR8Inst_consume_implies_root_pos`)**:
    Any operand `op` whose canonical root passes `consumeLinState` (`Release`, `Move`, `FieldStore .move`,
    `Call .move/.moveUnique`, `Ret .owned/.fresh`) and evaluates to `some (.ptr o)` guarantees
    `tr[k].heap.roots o ≥ 1` directly from `ownedMult ≥ 1` and `root_partition`! -/
theorem stepR8Inst_consume_implies_root_pos {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} (hdom : DomValid fn) (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0) (hinitI : (tr[0]'(ht.nonempty)).idx = 0)
    {k : Nat} (hk : k < tr.length)
    (hinv_k : FrameInv TG FS fn tr[k])
    {linCur : RegId → LinState} (hlin : LinSound fn tr[k] linCur)
    {op : Operand} {o : ObjId}
    (hop_dom : ∀ r, op = .reg r → RegDomLoc fn r ⟨tr[k].blk, tr[k].idx⟩)
    (hcons : ∀ r, op = .reg r → fn.isTrackedRoot (fn.stripCopyAliases r) = true →
      (consumeLinState (linCur (fn.stripCopyAliases r))).isSome = true)
    (heval : evalOperand tr[k].regs op = some (.ptr o)) :
    tr[k].heap.roots o ≥ 1 := by
  cases op with
  | constNull => simp [evalOperand] at heval
  | constScalar _ => simp [evalOperand] at heval
  | reg r =>
    have hr_dom := hop_dom r rfl
    have ⟨hca, _⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hk fn.numRegs r hr_dom
    let root := fn.stripCopyAliases r
    have hroot_lt : root < fn.numRegs := hreg.copy_root_lt r hr_dom.1
    have hroot_can : fn.stripCopyAliases root = root := hreg.stripCopy_idemp hr_dom.1
    have hroot_val : tr[k].regs root = some (.ptr o) := hca.symm.trans heval
    have hstr := hinv_k.regs_ptr_strong root hroot_lt o hroot_val
    have hnz : fn.isZeroInitReg root = false := by
      cases hz : fn.isZeroInitReg root with
      | false => rfl
      | true => cases hinv_k.zeroInit_null root hroot_lt hz (.ptr o) hroot_val
    have htr : fn.isTrackedRoot root = true := by simp [CoreFunction.isTrackedRoot, hstr, hnz]
    have hcs := hcons r rfl htr
    cases hcl : consumeLinState (linCur root) with
    | none => rw [hcl] at hcs; cases hcs
    | some ns =>
      have ⟨hm_pos, _⟩ := consumeLinState_sound hlin hroot_lt hroot_can hcl
      have hge := regRootCount_ge_of_mem fn tr[k].regs tr[k].ownedMult hroot_lt hroot_can hroot_val
      have hpart := hinv_k.root_partition o
      omega

/-- **Shortest-Prefix Path Truncation (`reach_preserved_of_edges_ne_target`)**:
    If `w ->*_{G1} u` and every edge of `G1` whose source `≠ u` survives in `G2`,
    then `w ->*_{G2} u` (truncating at the first hit of `u` so overwritten outgoing edges of `u`
    are never traversed)! -/
theorem reach_preserved_of_edges_ne_target
    {G1 G2 : MultiGraph ObjId SlotId} {w u : ObjId}
    (hreach : Reach G1 w u)
    (hedge : ∀ e ∈ G1.edges, e.src ≠ u → e ∈ G2.edges) :
    Reach G2 w u := by
  induction hreach with
  | refl => exact Reach.refl _
  | @step a b c hadj _ ih =>
    by_cases hau : a = c
    · subst hau; exact Reach.refl _
    · obtain ⟨e, he, rfl, rfl⟩ := hadj
      exact Reach.step ⟨e, hedge e he hau, rfl, rfl⟩ (ih hedge)

/-- **Generalized E4 Receiver Anchoring Theorem (`r8_guarantees_E4_receiver_anchor_of_reach`)**:
    Works uniformly for BOTH direct-root receivers AND arbitrary-depth `borrowFieldLoad` receivers! -/
theorem r8_guarantees_E4_receiver_anchor_of_reach {TG : TypeGraph} {σ : SafeState}
    {u : ObjId} {ru : ObjRecord} {slot : SlotId} {y : Val} {mode : StoreMode}
    (hu : σ.heap u = some ru) (hslot : slot ∈ TG.strongSlots ru.ty)
    (hanchor :
      let σ1 := match mode with | .copy => micro1_copy σ y | .move => micro1_move σ y
      (mode = .move ∧ y = Val.ptr u) ∨ SafeState.Reach_heap TG σ1 u) :
    let σ1 := match mode with | .copy => micro1_copy σ y | .move => micro1_move σ y
    let σ3 := micro3_overwrite σ1 u slot y
    SafeState.Reach_heap TG σ3 u ∨ Adj (σ3.G_heap TG) u u := by
  have hstep_reach : ∀ (σ1 : SafeState),
      (∃ ru1, σ1.heap u = some ru1 ∧ ru1.ty = ru.ty) →
      SafeState.Reach_heap TG σ1 u →
      SafeState.Reach_heap TG (micro3_overwrite σ1 u slot y) u := by
    intro σ1 ⟨ru1, hru1, hty1⟩ ⟨hu1_live, w, hw_root1, hreach1⟩
    let σ3 := micro3_overwrite σ1 u slot y
    change u ∈ σ1.liveIds at hu1_live
    have hu3_live : u ∈ σ3.liveIds := by simpa [σ3, micro3_overwrite, SafeState.setSlot, SafeState.updateObj] using hu1_live
    have hroots3 : σ3.roots w = σ1.roots w := rfl
    have hedge : ∀ e ∈ (σ1.G_heap TG).edges, e.src ≠ u → e ∈ (σ3.G_heap TG).edges := fun e he hne =>
      (SafeState.setSlot_G_heap_edges TG σ1 hru1 (hty1 ▸ hslot) y e).mpr (Or.inr ⟨he, fun ⟨hs, _⟩ => hne hs⟩)
    exact ⟨hu3_live, w, by unfold SafeState.rootSupp; rw [hroots3]; exact hw_root1,
      reach_preserved_of_edges_ne_target hreach1 hedge⟩
  dsimp only at hanchor ⊢
  cases mode with
  | copy =>
    rcases hanchor with ⟨hmode, _⟩ | hreach1
    · cases hmode
    · left
      apply hstep_reach (micro1_copy σ y) _ hreach1
      unfold micro1_copy; cases y with
      | null | scalar => exact ⟨ru, hu, rfl⟩
      | ptr v =>
        dsimp only; cases hv : σ.heap v with
        | none => exact ⟨ru, hu, rfl⟩
        | some rv =>
          dsimp only; cases rv.immortal with
          | true => exact ⟨ru, hu, rfl⟩
          | false =>
            by_cases huv : u = v
            · subst huv; rw [hu] at hv; cases hv
              exact ⟨{ ru with rc := ru.rc + 1 }, by simp [SafeState.setRc, SafeState.updateObj, hu], rfl⟩
            · exact ⟨ru, by simp [SafeState.setRc, SafeState.updateObj, huv, hu], rfl⟩
  | move =>
    rcases hanchor with ⟨_, hself⟩ | hreach1
    · right
      subst hself
      have hu_live : u ∈ σ.liveIds := (σ.heap_dom u).mp (by simp [hu])
      have hru1 : (micro1_move σ (Val.ptr u)).heap u = some ru := hu
      have he : ⟨u, slot, u⟩ ∈ ((micro3_overwrite (micro1_move σ (Val.ptr u)) u slot (Val.ptr u)).G_heap TG).edges :=
        (SafeState.setSlot_G_heap_edges TG (micro1_move σ (Val.ptr u)) hru1 hslot (Val.ptr u) ⟨u, slot, u⟩).mpr
          (Or.inl ⟨rfl, rfl, rfl, hu_live⟩)
      exact ⟨⟨u, slot, u⟩, he, rfl, rfl⟩
    · left
      apply hstep_reach (micro1_move σ y) _ hreach1
      unfold micro1_move; cases y <;> exact ⟨ru, hu, rfl⟩

/-- **E4 Receiver Anchoring Theorem (`r8_guarantees_E4_receiver_anchor`)**:
    Direct-root specialization of `r8_guarantees_E4_receiver_anchor_of_reach`. -/
theorem r8_guarantees_E4_receiver_anchor {TG : TypeGraph} {σ : SafeState}
    {u : ObjId} {ru : ObjRecord} {slot : SlotId} {y : Val} {mode : StoreMode}
    (hu : σ.heap u = some ru) (hslot : slot ∈ TG.strongSlots ru.ty)
    (hu_root : σ.roots u ≥ 1) :
    let σ1 := match mode with | .copy => micro1_copy σ y | .move => micro1_move σ y
    let σ3 := micro3_overwrite σ1 u slot y
    SafeState.Reach_heap TG σ3 u ∨ Adj (σ3.G_heap TG) u u := by
  intro σ1 σ3
  have hu_live : u ∈ σ.liveIds := (σ.heap_dom u).mp (by simp [hu])
  have h1_live : σ1.liveIds = σ.liveIds := by
    cases mode with
    | copy =>
      unfold σ1 micro1_copy; cases y with
      | null | scalar => rfl
      | ptr v => dsimp only; cases σ.heap v with | none => rfl | some rv => dsimp only; cases rv.immortal <;> rfl
    | move => unfold σ1 micro1_move; cases y <;> rfl
  have hu3_live : u ∈ σ3.liveIds := by simpa [σ3, micro3_overwrite, SafeState.setSlot, SafeState.updateObj, h1_live] using hu_live
  cases mode with
  | copy =>
    left
    have hroots3 : σ3.roots u = σ.roots u := by
      simp only [σ3, σ1, micro3_overwrite, SafeState.setSlot, SafeState.updateObj, micro1_copy]
      cases y with
      | null | scalar => rfl
      | ptr v =>
        dsimp only; cases σ.heap v with
        | none => rfl
        | some rv => dsimp only; cases rv.immortal <;> rfl
    exact ⟨hu3_live, u, by unfold SafeState.rootSupp; rw [hroots3]; exact hu_root, Reach.refl u⟩
  | move =>
    by_cases hself : y = Val.ptr u
    · right
      subst hself
      have hru1 : ∃ ru1, σ1.heap u = some ru1 ∧ ru1.ty = ru.ty :=
        ⟨ru, by simpa [σ1, micro1_move, SafeState.decRoot] using hu, rfl⟩
      obtain ⟨ru1, hru1, hty1⟩ := hru1
      have he : ⟨u, slot, u⟩ ∈ (σ3.G_heap TG).edges :=
        (SafeState.setSlot_G_heap_edges TG σ1 hru1 (hty1 ▸ hslot) (Val.ptr u) ⟨u, slot, u⟩).mpr
          (Or.inl ⟨rfl, rfl, rfl, h1_live.symm ▸ hu_live⟩)
      exact ⟨⟨u, slot, u⟩, he, rfl, rfl⟩
    · left
      have hroots3 : σ3.roots u = σ.roots u := by
        simp only [σ3, σ1, micro3_overwrite, SafeState.setSlot, SafeState.updateObj, micro1_move]
        cases y with
        | null | scalar => rfl
        | ptr v =>
          have hne : u ≠ v := fun h => hself (congrArg Val.ptr h.symm)
          simp [SafeState.decRoot, hne]
      exact ⟨hu3_live, u, by unfold SafeState.rootSupp; rw [hroots3]; exact hu_root, Reach.refl u⟩

end FrameInvariantAndAnchoring

/-! ## 7. Monotonicity, Call/Branch Root Conservation, `UniqueAt` Non-Escape, and R1–R7 Witness Soundness -/

section WitnessAndCallBranchSoundness

/-- Unconditional structural monotonicity of `cascadeReleaseFuel` (no `PreReleaseWF` required):
    `liveIds` only shrink, `roots` and `weakIds` are unchanged, surviving records preserve
    `ty`, `immortal`, `slots`, `hasWeak`, weak targets are monotone, and `G_heap` edges only shrink. -/
theorem cascadeReleaseFuel_mono_props {TG : TypeGraph} :
    ∀ fuel (σ : SafeState) (Q popped : List ObjId) (pops frees : Nat),
      let σ' := (cascadeReleaseFuel TG fuel σ Q popped pops frees).1
      (∀ o ∈ σ'.liveIds, o ∈ σ.liveIds) ∧
      σ'.roots = σ.roots ∧
      σ'.weakIds = σ.weakIds ∧
      (∀ cb wr', σ'.weakCB cb = some wr' → ∀ o, wr'.target = some o →
        ∃ wr, σ.weakCB cb = some wr ∧ wr.target = some o) ∧
      (∀ o r', σ'.heap o = some r' →
        ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧
          r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak) := by
  intro fuel
  induction fuel with
  | zero =>
    intro σ Q popped pops frees
    exact ⟨fun _ h => h, rfl, rfl, fun _ wr' h _ ht => ⟨wr', h, ht⟩,
      fun _ r' h => ⟨r', h, rfl, rfl, rfl, rfl⟩⟩
  | succ fuel ih =>
    intro σ Q popped pops frees
    cases Q with
    | nil =>
      exact ⟨fun _ h => h, rfl, rfl, fun _ wr' h _ ht => ⟨wr', h, ht⟩,
        fun _ r' h => ⟨r', h, rfl, rfl, rfl, rfl⟩⟩
    | cons z rest =>
      unfold cascadeReleaseFuel
      dsimp only
      have hstep :
          let res := cascadeStep TG σ z rest
          (∀ o ∈ res.1.liveIds, o ∈ σ.liveIds) ∧
          res.1.roots = σ.roots ∧
          res.1.weakIds = σ.weakIds ∧
          (∀ cb wr', res.1.weakCB cb = some wr' → ∀ o, wr'.target = some o →
            ∃ wr, σ.weakCB cb = some wr ∧ wr.target = some o) ∧
          (∀ o r', res.1.heap o = some r' →
            ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧
              r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak) := by
        unfold cascadeStep
        cases hz : σ.heap z with
        | none =>
          exact ⟨fun _ h => h, rfl, rfl, fun _ wr' h _ ht => ⟨wr', h, ht⟩,
            fun _ r' h => ⟨r', h, rfl, rfl, rfl, rfl⟩⟩
        | some rz =>
          by_cases hgt : rz.rc > 1
          · simp only [hgt, ite_true]
            refine ⟨fun _ h => h, rfl, rfl, fun _ wr' h _ ht => ⟨wr', h, ht⟩, fun o r' hr' => ?_⟩
            unfold SafeState.setRc SafeState.updateObj at hr'
            by_cases ho : o = z
            · subst ho; simp only [ite_true, hz, Option.map_some, Option.some.injEq] at hr'
              subst hr'; exact ⟨rz, hz, rfl, rfl, rfl, rfl⟩
            · simp only [ho, ite_false] at hr'; exact ⟨r', hr', rfl, rfl, rfl, rfl⟩
          · simp only [hgt, ite_false]
            refine ⟨fun o ho => (List.mem_filter.mp ho).1, rfl, rfl, ?_, ?_⟩
            · intro cb wr' hcb o htar
              simp only [SafeState.deleteObj, Option.map_eq_some_iff] at hcb
              obtain ⟨wr0, hcb0, hwr⟩ := hcb
              by_cases htz : wr0.target = some z
              · simp only [htz, ite_true] at hwr; subst hwr; cases htar
              · simp only [htz, ite_false] at hwr; subst hwr; exact ⟨wr0, hcb0, htar⟩
            · intro o r' hr'
              unfold SafeState.deleteObj at hr'
              by_cases ho : o = z
              · simp [ho] at hr'
              · simp only [ho, ite_false] at hr'; exact ⟨r', hr', rfl, rfl, rfl, rfl⟩
      have hrec := ih (cascadeStep TG σ z rest).1 (cascadeStep TG σ z rest).2.1
        (z :: popped) (pops + 1) (if (cascadeStep TG σ z rest).2.2 then frees + 1 else frees)
      refine ⟨fun o ho => hstep.1 o (hrec.1 o ho), hrec.2.1.trans hstep.2.1,
        hrec.2.2.1.trans hstep.2.2.1, ?_, ?_⟩
      · intro cb wr' hcb o htar
        obtain ⟨wr1, hcb1, htar1⟩ := hrec.2.2.2.1 cb wr' hcb o htar
        exact hstep.2.2.2.1 cb wr1 hcb1 o htar1
      · intro o r' hr'
        obtain ⟨r1, hr1, ht1, hi1, hs1, hw1⟩ := hrec.2.2.2.2 o r' hr'
        obtain ⟨r0, hr0, ht0, hi0, hs0, hw0⟩ := hstep.2.2.2.2 o r1 hr1
        exact ⟨r0, hr0, ht1.trans ht0, hi1.trans hi0, hs1.trans hs0, hw1.trans hw0⟩

theorem cascadeRelease_mono_props {TG : TypeGraph} (σ : SafeState) (Q : List ObjId) :
    let σ' := (cascadeRelease TG σ Q).1
    (∀ o ∈ σ'.liveIds, o ∈ σ.liveIds) ∧
    σ'.roots = σ.roots ∧
    σ'.weakIds = σ.weakIds ∧
    (∀ cb wr', σ'.weakCB cb = some wr' → ∀ o, wr'.target = some o →
      ∃ wr, σ.weakCB cb = some wr ∧ wr.target = some o) ∧
    (∀ o r', σ'.heap o = some r' →
      ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧
        r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak) ∧
    (∀ e ∈ (σ'.G_heap TG).edges, e ∈ (σ.G_heap TG).edges) := by
  have hp := cascadeReleaseFuel_mono_props (TG := TG) (Q.length + (σ.G_heap TG).edges.length) σ Q [] 0 0
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, fun e he => ?_⟩
  obtain ⟨r', hr', hslot, hval, hdst⟩ := SafeState.mem_heapEdges_iff.mp he
  obtain ⟨r, hr, hty, _, hsl, _⟩ := hp.2.2.2.2 e.src r' hr'
  exact SafeState.mem_heapEdges_iff.mpr ⟨r, hr, hty ▸ hslot, hsl ▸ hval, hp.1 e.dst hdst⟩

theorem micro4_5_mono_props {TG : TypeGraph} (σ : SafeState) (zOld : Option Val)
    (u : ObjId) (y : Val) (pol : StoreBarrierPolicy) :
    let σ' := micro5_witnessBarrier TG (micro4_releaseOld TG σ zOld) u y pol
    (∀ o ∈ σ'.liveIds, o ∈ σ.liveIds) ∧
    σ'.roots = σ.roots ∧
    σ'.weakIds = σ.weakIds ∧
    (∀ cb wr', σ'.weakCB cb = some wr' → ∀ o, wr'.target = some o →
      ∃ wr, σ.weakCB cb = some wr ∧ wr.target = some o) ∧
    (∀ o r', σ'.heap o = some r' →
      ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧
        r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak) ∧
    (∀ e ∈ (σ'.G_heap TG).edges, e ∈ (σ.G_heap TG).edges) := by
  have h5 : ∀ s : SafeState,
      let s' := micro5_witnessBarrier TG s u y pol
      s'.liveIds = s.liveIds ∧ s'.roots = s.roots ∧ s'.weakIds = s.weakIds ∧
      s'.weakCB = s.weakCB ∧
      (∀ o r', s'.heap o = some r' →
        ∃ r, s.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧
          r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak) ∧
      (∀ e, e ∈ (s'.G_heap TG).edges ↔ e ∈ (s.G_heap TG).edges) := by
    intro s
    unfold micro5_witnessBarrier
    cases pol with
    | elide =>
      exact ⟨rfl, rfl, rfl, rfl, fun _ r' h => ⟨r', h, rfl, rfl, rfl, rfl⟩, fun _ => Iff.rfl⟩
    | barrier =>
      cases y with
      | null | scalar =>
        exact ⟨rfl, rfl, rfl, rfl, fun _ r' h => ⟨r', h, rfl, rfl, rfl, rfl⟩, fun _ => Iff.rfl⟩
      | ptr _ =>
        dsimp only
        by_cases hc : s.isCycObj TG u = true
        · simp only [hc, ite_true]
          unfold SafeState.recordWitness SafeState.updateObj
          dsimp only
          split
          · exact ⟨rfl, rfl, rfl, rfl, fun _ r' h => ⟨r', h, rfl, rfl, rfl, rfl⟩, fun _ => Iff.rfl⟩
          · refine ⟨rfl, rfl, rfl, rfl, fun o r' hr' => ?_, fun e => ?_⟩
            · by_cases ho : o = u
              · subst ho; cases hsu : s.heap o with
                | none => simp [hsu] at hr'
                | some r => simp only [ite_true, hsu, Option.map_some, Option.some.injEq] at hr'; subst hr'; exact ⟨r, rfl, rfl, rfl, rfl, rfl⟩
              · simp only [ho, ite_false] at hr'; exact ⟨r', hr', rfl, rfl, rfl, rfl⟩
            · simp only [SafeState.G_heap, SafeState.mem_heapEdges_iff]
              constructor
              · rintro ⟨r', hr', hslot, hval, hdst⟩
                by_cases ho : e.src = u
                · rw [ho] at hr'
                  cases hsu : s.heap u with
                  | none => simp [hsu] at hr'
                  | some r => simp only [ite_true, hsu, Option.map_some, Option.some.injEq] at hr'; subst hr'; exact ⟨r, ho.symm ▸ hsu, hslot, hval, hdst⟩
                · simp only [ho, ite_false] at hr'; exact ⟨r', hr', hslot, hval, hdst⟩
              · rintro ⟨r, hr, hslot, hval, hdst⟩
                by_cases ho : e.src = u
                · exact ⟨{ r with inWitness := true }, by simp [ho, ho ▸ hr], hslot, hval, hdst⟩
                · exact ⟨r, by simp [ho, hr], hslot, hval, hdst⟩
        · simp only [hc]
          exact ⟨rfl, rfl, rfl, rfl, fun _ r' h => ⟨r', h, rfl, rfl, rfl, rfl⟩, fun _ => Iff.rfl⟩
  have h4 :
      let s4 := micro4_releaseOld TG σ zOld
      (∀ o ∈ s4.liveIds, o ∈ σ.liveIds) ∧
      s4.roots = σ.roots ∧
      s4.weakIds = σ.weakIds ∧
      (∀ cb wr', s4.weakCB cb = some wr' → ∀ o, wr'.target = some o →
        ∃ wr, σ.weakCB cb = some wr ∧ wr.target = some o) ∧
      (∀ o r', s4.heap o = some r' →
        ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧
          r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak) ∧
      (∀ e ∈ (s4.G_heap TG).edges, e ∈ (σ.G_heap TG).edges) := by
    unfold micro4_releaseOld
    cases zOld with
    | none => exact ⟨fun _ h => h, rfl, rfl, fun _ wr' h _ ht => ⟨wr', h, ht⟩, fun _ r' h => ⟨r', h, rfl, rfl, rfl, rfl⟩, fun _ h => h⟩
    | some v =>
      cases v with
      | null | scalar => exact ⟨fun _ h => h, rfl, rfl, fun _ wr' h _ ht => ⟨wr', h, ht⟩, fun _ r' h => ⟨r', h, rfl, rfl, rfl, rfl⟩, fun _ h => h⟩
      | ptr z =>
        dsimp only
        by_cases hz : σ.isArc z = true
        · simp only [hz, ite_true]; exact cascadeRelease_mono_props σ [z]
        · simp only [hz]; exact ⟨fun _ h => h, rfl, rfl, fun _ wr' h _ ht => ⟨wr', h, ht⟩, fun _ r' h => ⟨r', h, rfl, rfl, rfl, rfl⟩, fun _ h => h⟩
  have h5' := h5 (micro4_releaseOld TG σ zOld)
  refine ⟨fun o ho => h4.1 o (h5'.1 ▸ ho), h5'.2.1.trans h4.2.1, h5'.2.2.1.trans h4.2.2.1, ?_, ?_, ?_⟩
  · intro cb wr' hcb o htar
    exact h4.2.2.2.1 cb wr' (h5'.2.2.2.1 ▸ hcb) o htar
  · intro o r' hr'
    obtain ⟨r1, hr1, ht1, hi1, hs1, hw1⟩ := h5'.2.2.2.2.1 o r' hr'
    obtain ⟨r0, hr0, ht0, hi0, hs0, hw0⟩ := h4.2.2.2.2.1 o r1 hr1
    exact ⟨r0, hr0, ht1.trans ht0, hi1.trans hi0, hs1.trans hs0, hw1.trans hw0⟩
  · intro e he
    exact h4.2.2.2.2.2 e ((h5'.2.2.2.2.2 e).mp he)

/-- Monotonic non-reuse of freed object IDs across a single `CoreStep`. -/
theorem coreStep_no_obj_reuse {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} (horacle : CallOracleSound TG FS oracle)
    {st st' : ExecState} (hinv : FrameInv TG FS fn st) (hstep : CoreStep TG oracle em fn st st') :
    st.nextObj ≤ st'.nextObj ∧
    (∀ o ∈ st'.heap.liveIds, o < st.nextObj → o ∈ st.heap.liveIds) := by
  cases hstep with
  | alloc _ _ _ _ _ _ =>
    refine ⟨Nat.le_succ _, fun o ho hlt => ?_⟩
    rcases List.mem_cons.mp ho with h1 | hmem
    · exact absurd h1 (Nat.ne_of_lt hlt)
    · exact hmem
  | copy _ _ _ _ _ _ => exact ⟨Nat.le_refl _, fun _ h _ => h⟩
  | move _ _ _ _ _ _ => exact ⟨Nat.le_refl _, fun _ h _ => h⟩
  | borrow _ _ _ _ _ _ => exact ⟨Nat.le_refl _, fun _ h _ => h⟩
  | scalarOp _ _ _ _ _ _ _ => exact ⟨Nat.le_refl _, fun _ h _ => h⟩
  | zeroInit _ _ _ _ _ => exact ⟨Nat.le_refl _, fun _ h _ => h⟩
  | jump _ _ _ _ _ _ => exact ⟨Nat.le_refl _, fun _ h _ => h⟩
  | condBranch _ _ _ _ _ _ _ => exact ⟨Nat.le_refl _, fun _ h _ => h⟩
  | ret _ _ _ _ _ => exact ⟨Nat.le_refl _, fun _ h _ => h⟩
  | @fieldStoreNull _ _ _ _ _ mode _ yv _ _ _ _ _ _ =>
    refine ⟨Nat.le_refl _, fun o ho _ => ?_⟩
    unfold stepFieldStoreNullHeap at ho
    cases mode with
    | copy => exact ho
    | move =>
      dsimp only at ho; unfold execStoreMoveNullOrOOB at ho
      cases hv : yv.toHeapVal with
      | ptr v =>
        rw [hv] at ho; dsimp only at ho
        by_cases ha : (st.heap.decRoot v).isArc v = true
        · simp only [ha, ite_true] at ho
          exact (cascadeRelease_mono_props (st.heap.decRoot v) [v]).1 o ho
        · simp only [ha] at ho; exact ho
      | null | scalar => rw [hv] at ho; exact ho
  | clearSlotNull _ _ _ _ _ => exact ⟨Nat.le_refl _, fun _ h _ => h⟩
  | fieldLoadNull _ _ _ _ _ _ => exact ⟨Nat.le_refl _, fun _ h _ => h⟩
  | borrowFieldLoadPtr _ _ _ _ _ _ _ _ => exact ⟨Nat.le_refl _, fun _ h _ => h⟩
  | borrowFieldLoadNull _ _ _ _ _ _ => exact ⟨Nat.le_refl _, fun _ h _ => h⟩
  | @retain _ _ _ v _ _ _ _ _ =>
    refine ⟨Nat.le_refl _, fun o ho _ => ?_⟩
    unfold stepRetainHeap at ho
    cases v with
    | ptr p =>
      dsimp only at ho; unfold execAddRoot at ho; dsimp only at ho
      cases h : st.heap.heap p with
      | none => rw [h] at ho; exact ho
      | some rp => rw [h] at ho; dsimp only at ho; cases hi : rp.immortal <;> simp [hi, SafeState.setRc, SafeState.updateObj, SafeState.incRoot] at ho <;> exact ho
    | null | scalar _ | weak _ => exact ho
  | @release _ _ _ v _ _ _ _ _ =>
    refine ⟨Nat.le_refl _, fun o ho _ => ?_⟩
    unfold stepReleaseHeap at ho
    cases v with
    | ptr p =>
      dsimp only at ho; unfold execDropRoot at ho; dsimp only at ho
      by_cases ha : (st.heap.decRoot p).isArc p = true
      · simp only [ha, ite_true] at ho
        exact (cascadeRelease_mono_props (st.heap.decRoot p) [p]).1 o ho
      · simp only [ha] at ho; exact ho
    | null | scalar _ | weak _ => exact ho
  | @fieldStorePtr _ _ _ _ slot mode ann u yv _ _ _ _ _ _ =>
    refine ⟨Nat.le_refl _, fun o ho _ => ?_⟩
    unfold stepFieldStorePtrHeap at ho
    cases mode with
    | copy =>
      dsimp only at ho; unfold execStoreCopy at ho; dsimp only at ho
      have h1 := (micro4_5_mono_props _ _ u yv.toHeapVal (effectiveStorePolicy em ann)).1 o ho
      simp only [micro3_overwrite, SafeState.setSlot, SafeState.updateObj, micro1_copy] at h1
      cases hv : yv.toHeapVal with
      | ptr v =>
        rw [hv] at h1; dsimp only at h1; cases h : st.heap.heap v with
        | none => rw [h] at h1; exact h1
        | some rv => rw [h] at h1; dsimp only at h1; cases hi : rv.immortal <;> simp [hi, SafeState.setRc, SafeState.updateObj] at h1 <;> exact h1
      | null | scalar => rw [hv] at h1; exact h1
    | move =>
      dsimp only at ho; unfold execStoreMove at ho; dsimp only at ho
      have h1 := (micro4_5_mono_props _ _ u yv.toHeapVal (effectiveStorePolicy em ann)).1 o ho
      simp only [micro3_overwrite, SafeState.setSlot, SafeState.updateObj, micro1_move] at h1
      cases hv : yv.toHeapVal <;> rw [hv] at h1 <;> exact h1
  | @fieldLoadPtr _ _ _ _ _ _ _ hv _ _ _ _ _ _ _ _ =>
    refine ⟨Nat.le_refl _, fun o ho _ => ?_⟩
    unfold stepFieldLoadHeap at ho
    cases hv with
    | ptr v =>
      dsimp only at ho; unfold execAddRoot at ho; dsimp only at ho
      cases h : st.heap.heap v with
      | none => rw [h] at ho; exact ho
      | some rv => rw [h] at ho; dsimp only at ho; cases hi : rv.immortal <;> simp [hi, SafeState.setRc, SafeState.updateObj, SafeState.incRoot] at ho <;> exact ho
    | null | scalar => exact ho
  | @clearSlotPtr _ _ _ slot u _ _ _ _ _ =>
    refine ⟨Nat.le_refl _, fun o ho _ => ?_⟩
    unfold execClearSlot execStoreCopy at ho; dsimp only at ho
    have h1 := (micro4_5_mono_props _ _ u Val.null .elide).1 o ho
    simpa [micro1_copy, micro3_overwrite, SafeState.setSlot, SafeState.updateObj] using h1
  | @weakDowngradePtr _ _ _ _ p wt _ _ _ _ _ _ _ _ hfw =>
    refine ⟨Nat.le_refl _, fun o ho _ => ?_⟩
    unfold execWeakDowngradeCore at ho
    split at ho
    · unfold execWeakDowngrade at ho; split at ho <;> exact ho
    · unfold execWeakDowngrade at ho; split at ho <;> exact ho
  | @weakUpgrade _ _ _ _ cb _ _ _ _ _ _ =>
    refine ⟨Nat.le_refl _, fun o ho _ => ?_⟩
    unfold execWeakUpgrade at ho
    cases hcb : st.heap.weakCB cb with
    | none => rw [hcb] at ho; exact ho
    | some wr =>
      rw [hcb] at ho; dsimp only at ho
      cases wr with
      | mk target wc =>
        cases target with
        | none => exact ho
        | some p =>
          dsimp only at ho; unfold execAddRoot at ho; dsimp only at ho
          cases h : st.heap.heap p with
          | none => rw [h] at ho; exact ho
          | some rp => rw [h] at ho; dsimp only at ho; cases hi : rp.immortal <;> simp [hi, SafeState.setRc, SafeState.updateObj, SafeState.incRoot] at ho <;> exact ho
  | @weakRelease _ _ _ cb _ _ _ _ _ =>
    refine ⟨Nat.le_refl _, fun o ho _ => ?_⟩
    unfold execWeakRelease at ho
    split at ho
    · exact ho
    · next wr _ =>
      by_cases hgt : wr.weakCount > 1
      · simp only [hgt, ite_true] at ho; exact ho
      · simp only [hgt, ite_false] at ho
        cases htar : wr.target with
        | none => rw [htar] at ho; exact ho
        | some p => rw [htar] at ho; exact ho
  | @call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hor =>
    have hfb := horacle.fresh_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hinv.wf hinv.fresh_bounds.1 hinv.fresh_bounds.2 hor
    refine ⟨hfb.1, fun o ho hlt => ?_⟩
    exact Classical.byContradiction fun hnot =>
      Nat.not_le.mpr hlt (hfb.2.2.2.2.1 o ho hnot)
  | minorGC U _ =>
    have hm := theorem_2_collectRound_sound U hinv.wf false (fun _ => False)
    exact ⟨Nat.le_refl _, fun o ho _ => hm.sub.1 o ho⟩
  | majorGC U _ =>
    have hm := theorem_2_majorGC_sound U hinv.wf
    exact ⟨Nat.le_refl _, fun o ho _ => hm.sub.1 o ho⟩

/-- Monotonicity of `nextObj` across a prefix of a trace satisfying `FrameInv`. -/
theorem trace_nextObj_mono {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} {em : Bool} {fn : CoreFunction} (horacle : CallOracleSound TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    {k1 k2 : Nat} (hk2 : k2 < tr.length) (hle : k1 ≤ k2)
    (hinv_prefix : ∀ j (hj : j ≤ k2), FrameInv TG FS fn (tr[j]'(Nat.lt_of_le_of_lt hj hk2))) :
    (tr[k1]'(Nat.lt_of_le_of_lt hle hk2)).nextObj ≤ tr[k2].nextObj := by
  induction k2 with
  | zero =>
    have h0 : k1 = 0 := by omega
    subst h0; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hle with hlt_k | rfl
    · have hk_le : k1 ≤ k := Nat.le_of_lt_succ hlt_k
      have hk_lt : k < tr.length := Nat.lt_of_succ_lt hk2
      have h1 := ih hk_lt hk_le (fun j hj => hinv_prefix j (Nat.le_succ_of_le hj))
      have h2 := (coreStep_no_obj_reuse horacle (hinv_prefix k (Nat.le_succ k)) (ht.step_at k hk2)).1
      exact Nat.le_trans h1 h2
    · exact Nat.le_refl _

/-- Trace corollary: if `v < tr[k1].nextObj` and `v` is live at `k2 ≥ k1`, then `v` was ALREADY
    live at `k1` (discharges `ReceiverFreshAfterValue` and `ValueFreshAfterReceiver`!). -/
theorem live_at_later_and_lt_nextObj_implies_live_at_earlier {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} {em : Bool} {fn : CoreFunction} (horacle : CallOracleSound TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    {k1 k2 : Nat} (hk2 : k2 < tr.length) (hle : k1 ≤ k2)
    (hinv_prefix : ∀ j (hj : j ≤ k2), FrameInv TG FS fn (tr[j]'(Nat.lt_of_le_of_lt hj hk2)))
    {v : ObjId} (hlt : v < (tr[k1]'(Nat.lt_of_le_of_lt hle hk2)).nextObj)
    (hlive : v ∈ tr[k2].heap.liveIds) :
    v ∈ (tr[k1]'(Nat.lt_of_le_of_lt hle hk2)).heap.liveIds := by
  induction k2 with
  | zero =>
    have h0 : k1 = 0 := by omega
    subst h0; exact hlive
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hle with hlt_k | rfl
    · have hk_le : k1 ≤ k := Nat.le_of_lt_succ hlt_k
      have hk_lt : k < tr.length := Nat.lt_of_succ_lt hk2
      have hmono := trace_nextObj_mono horacle ht hk_lt hk_le
        (fun j hj => hinv_prefix j (Nat.le_succ_of_le hj))
      have hstep := coreStep_no_obj_reuse horacle (hinv_prefix k (Nat.le_succ k)) (ht.step_at k hk2)
      have hlive_k : v ∈ tr[k].heap.liveIds := hstep.2 v hlive (Nat.lt_of_lt_of_le hlt hmono)
      exact ih hk_lt hk_le (fun j hj => hinv_prefix j (Nat.le_succ_of_le hj)) hlt hlive_k
    · exact hlive

/-- Helper: operand evaluation yields `ValHasDynTy` under live pointer/weak guards. -/
theorem evalOperand_ty_live {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction}
    {st : ExecState} (hinv : FrameInv TG FS fn st) {op : Operand} {v : CoreVal}
    (hop : ∀ r, op = .reg r → r < fn.numRegs)
    (heval : evalOperand st.regs op = some v)
    (hp : ∀ o, v = .ptr o → o ∈ st.heap.liveIds)
    (hw : ∀ cb, v = .weak cb → cb ∈ st.heap.weakIds) :
    ValHasDynTy TG st.heap v (fn.opTy op) := by
  cases op with
  | constNull => simp [evalOperand] at heval; subst heval; trivial
  | constScalar n => simp [evalOperand] at heval; subst heval; trivial
  | reg r => exact hinv.regs_ty_live r (hop r rfl) v heval hp hw

/-- Helper: `regs_ty_live` is preserved across any heap transition that preserves surviving
    object types and weak-CB targets and never recycles IDs `< st.nextObj` / `< st.nextWeak`. -/
theorem regs_ty_live_of_heap_step {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction}
    {st : ExecState} (hinv : FrameInv TG FS fn st)
    {heap' : SafeState}
    (hwf' : WF TG heap')
    (hsurv_ty : ∀ o r r', st.heap.heap o = some r → heap'.heap o = some r' → r'.ty = r.ty)
    (hsurv_wk_target : ∀ cb wr' o, cb ∈ st.heap.weakIds → heap'.weakCB cb = some wr' → wr'.target = some o →
      ∃ wr, st.heap.weakCB cb = some wr ∧ wr.target = some o)
    (hno_obj : ∀ o ∈ heap'.liveIds, o < st.nextObj → o ∈ st.heap.liveIds)
    (hno_wk : ∀ cb ∈ heap'.weakIds, cb < st.nextWeak → cb ∈ st.heap.weakIds) :
    ∀ r < fn.numRegs, ∀ v, st.regs r = some v →
      (∀ o, v = .ptr o → o ∈ heap'.liveIds) →
      (∀ cb, v = .weak cb → cb ∈ heap'.weakIds) →
      ValHasDynTy TG heap' v (fn.regTy r) := by
  intro r hr v hrv hp hw
  have hty0 := hinv.regs_ty_live r hr v hrv
    (fun o ho => hno_obj o (hp o ho) (hinv.regs_bounded.1 r hr o (ho ▸ hrv)))
    (fun cb hcb => hno_wk cb (hw cb hcb) (hinv.regs_bounded.2 r hr cb (hcb ▸ hrv)))
  cases v with
  | scalar _ => cases hrt : fn.regTy r <;> rw [hrt] at hty0 <;> exact hty0
  | null => cases hrt : fn.regTy r <;> rw [hrt] at hty0 <;> exact hty0
  | ptr o =>
    have ho' : o ∈ heap'.liveIds := hp o rfl
    have hsome' : (heap'.heap o).isSome := (heap'.heap_dom o).mpr ho'
    cases hr' : heap'.heap o with
    | none => simp [hr'] at hsome'
    | some r' =>
      cases hrt : fn.regTy r with
      | nominal Tid =>
        rw [hrt] at hty0; obtain ⟨r0, hr0, hsub⟩ := hty0
        exact ⟨r', hr', (hsurv_ty o r0 r' hr0 hr').symm ▸ hsub⟩
      | openAny => exact ⟨r', hr'⟩
      | scalar | nullTy | weak _ => rw [hrt] at hty0; exact hty0
  | weak cb =>
    have hcb' : cb ∈ heap'.weakIds := hw cb rfl
    have hcb0 : cb ∈ st.heap.weakIds := hno_wk cb hcb' (hinv.regs_bounded.2 r hr cb hrv)
    cases hrt : fn.regTy r with
    | weak wt =>
      rw [hrt] at hty0
      refine ⟨hcb', fun wr' o hcb_eq htar t hwt => ?_⟩
      obtain ⟨wr, hwr0, htar0⟩ := hsurv_wk_target cb wr' o hcb0 hcb_eq htar
      obtain ⟨r0, hr0, hsub0⟩ := hty0.2 wr o hwr0 htar0 t hwt
      have ho_live' : o ∈ heap'.liveIds := SafeState.isArc_mem_liveIds ((hwf'.i3_weak_closure cb wr' hcb_eq).2 o htar)
      have hsome' : (heap'.heap o).isSome := (heap'.heap_dom o).mpr ho_live'
      cases hr' : heap'.heap o with
      | none => simp [hr'] at hsome'
      | some r' => exact ⟨r', rfl, (hsurv_ty o r0 r' hr0 hr').symm ▸ hsub0⟩
    | scalar | nullTy | nominal _ | openAny => rw [hrt] at hty0; exact hty0

/-- Helper: any instruction destination that is NOT `.copy (.reg _)` is a canonical register `< numRegs`. -/
theorem dst_canon_of_not_copy {fn : CoreFunction} (hreg : RegDefsValid fn)
    {b : BlockId} {blk : Block} {i : Nat} {inst : Inst} {dst : RegId}
    (hblk : fn.blocks[b]? = some blk) (hinst : blk.insts[i]? = some inst)
    (hdst : inst.dst = some dst) (hnc : ∀ s, inst.op ≠ .copy (.reg s)) :
    dst < fn.numRegs ∧ fn.regDef dst = some (.inst ⟨b, i⟩) ∧
    fn.regTy dst = inst.dstTy ∧ fn.stripCopyAliases dst = dst := by
  obtain ⟨hlt, hdef, hty⟩ := hreg.inst_dst_ok b blk i inst dst hblk hinst hdst
  have hstep_none : fn.stepCopyAlias dst = none := by
    unfold CoreFunction.stepCopyAlias CoreFunction.getInst?
    rw [hdef]; dsimp only; rw [hblk]; dsimp only; rw [hinst]; dsimp only
    cases hop : inst.op with
    | copy op =>
      cases op with
      | reg s => exact absurd hop (hnc s)
      | constNull | constScalar _ => rfl
    | _ => rfl
  exact ⟨hlt, hdef, hty, hreg.copy_self_of_none dst hlt hstep_none⟩

/-- Soundness of `consumeCallArgsLin` vs. `consumeCallArgMults` and `CallOracleSound.roots_conserved`
    `movedCnt`! -/
theorem consumeCallArgsLin_sound {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction}
    (hreg : RegDefsValid fn) {st : ExecState} (hinv : FrameInv TG FS fn st)
    (stOrig : RegId → LinState) (loc : InstLoc) (allArgs : List Operand) :
    ∀ (i : Nat) (args : List Operand) (owns : List ParamOwnership) (argVals : List CoreVal)
      (cur s1 : RegId → LinState) (m : RegId → Nat),
      argVals.length = args.length →
      (∀ j, j < args.length → args[j]?.bind (evalOperand st.regs) = argVals[j]?) →
      (∀ arg ∈ args, ∀ r, arg = .reg r → r < fn.numRegs ∧ st.regs r = st.regs (fn.stripCopyAliases r)) →
      LinSound fn { st with ownedMult := m } cur →
      consumeCallArgsLin fn stOrig loc allArgs i args owns cur = some s1 →
      LinSound fn { st with ownedMult := consumeCallArgMults fn args owns m } s1 ∧
      (∀ o, regRootCount fn st.regs (consumeCallArgMults fn args owns m) o +
        ((argVals.zip owns).filter fun p =>
          (p.2 == .move || p.2 == .moveUnique) && (p.1 == .ptr o)).length =
        regRootCount fn st.regs m o) ∧
      (∀ r, (∀ (j : Nat) (arg : Operand) (own : ParamOwnership), args[j]? = some arg → owns[j]? = some own →
          (own = .move ∨ own = .moveUnique) → fn.opInAliases r arg = false) →
        consumeCallArgMults fn args owns m r = m r) := by
  intro i args
  induction args generalizing i with
  | nil =>
    intro owns argVals cur s1 m hlen _ _ hlin hcons
    cases argVals with
    | nil =>
      cases owns with
      | nil =>
        simp only [consumeCallArgsLin, Option.some.injEq] at hcons; subst hcons
        exact ⟨hlin, fun _ => rfl, fun _ _ => rfl⟩
      | cons _ _ =>
        simp only [consumeCallArgsLin, Option.some.injEq] at hcons; subst hcons
        exact ⟨hlin, fun _ => rfl, fun _ _ => rfl⟩
    | cons _ _ => simp at hlen
  | cons arg restA ih =>
    intro owns argVals cur s1 m hlen hev hdoms hlin hcons
    cases argVals with
    | nil => simp at hlen
    | cons av restV =>
      have hlen' : restV.length = restA.length := by simp at hlen; exact hlen
      have hev0 : evalOperand st.regs arg = some av := by
        have h0 := hev 0 (Nat.zero_lt_succ _)
        simpa using h0
      have hev' : ∀ j, j < restA.length → restA[j]?.bind (evalOperand st.regs) = restV[j]? := by
        intro j hj; exact hev (j + 1) (Nat.succ_lt_succ hj)
      have hdoms' : ∀ a ∈ restA, ∀ r, a = .reg r → r < fn.numRegs ∧ st.regs r = st.regs (fn.stripCopyAliases r) :=
        fun a ha => hdoms a (List.mem_cons_of_mem arg ha)
      cases owns with
      | nil =>
        simp only [consumeCallArgsLin, Option.some.injEq] at hcons
        subst hcons
        exact ⟨hlin, fun _ => by simp [consumeCallArgMults], fun _ _ => rfl⟩
      | cons own restO =>
        have hstep_dec : ∀ (r : RegId) (ns : LinState),
            arg = .reg r → (own = .move ∨ own = .moveUnique) →
            fn.isTrackedRoot (fn.stripCopyAliases r) = true →
            consumeLinState (cur (fn.stripCopyAliases r)) = some ns →
            consumeCallArgsLin fn stOrig loc allArgs (i + 1) restA restO
              (setLin cur (fn.stripCopyAliases r) ns) = some s1 →
            LinSound fn { st with ownedMult := consumeCallArgMults fn (arg :: restA) (own :: restO) m } s1 ∧
            (∀ o, regRootCount fn st.regs (consumeCallArgMults fn (arg :: restA) (own :: restO) m) o +
              (((av :: restV).zip (own :: restO)).filter fun p =>
                (p.2 == .move || p.2 == .moveUnique) && (p.1 == .ptr o)).length =
              regRootCount fn st.regs m o) ∧
            (∀ rx, (∀ (j : Nat) (a : Operand) (ow : ParamOwnership), (arg :: restA)[j]? = some a → (own :: restO)[j]? = some ow →
                (ow = .move ∨ ow = .moveUnique) → fn.opInAliases rx a = false) →
              consumeCallArgMults fn (arg :: restA) (own :: restO) m rx = m rx) := by
          intro r ns harg hown htr hcl hrest
          subst harg
          have ⟨hr_lt, hr_eq⟩ := hdoms (.reg r) (List.mem_cons_self ..) r rfl
          let root := fn.stripCopyAliases r
          have hroot_lt : root < fn.numRegs := hreg.copy_root_lt r hr_lt
          have hroot_can : fn.stripCopyAliases root = root := hreg.stripCopy_idemp hr_lt
          have ⟨hm_pos, hlin1⟩ := consumeLinState_sound hlin hroot_lt hroot_can hcl
          have hrec := ih (i + 1) restO restV (setLin cur root ns) s1 (decMult m root)
            hlen' hev' hdoms' hlin1 hrest
          have hcm_eq : consumeCallArgMults fn (.reg r :: restA) (own :: restO) m =
              consumeCallArgMults fn restA restO (decMult m root) := by
            rcases hown with rfl | rfl <;> simp [consumeCallArgMults, root, htr]
          rw [hcm_eq]
          refine ⟨hrec.1, fun o => ?_, fun rx hno => ?_⟩
          · have hown_b : (own == .move || own == .moveUnique) = true := by rcases hown with rfl | rfl <;> rfl
            have hdec := regRootCount_decMult fn st.regs m hroot_lt hroot_can hm_pos o
            have hrec_o := hrec.2.1 o
            have hroot_val : st.regs root = some av := hr_eq.symm.trans hev0
            simp only [List.zip_cons_cons, List.filter_cons, hown_b, Bool.true_and]
            by_cases hav : av = .ptr o
            · subst hav
              simp only [beq_self_eq_true, ite_true, List.length_cons, hroot_val] at hdec ⊢
              omega
            · have hbf : (av == .ptr o) = false := beq_eq_false_iff_ne.mpr hav
              have hne_reg : st.regs root ≠ some (.ptr o) := by rw [hroot_val]; intro h; exact hav (Option.some.inj h)
              simp only [hbf, Bool.false_eq_true, ite_false, hne_reg] at hdec ⊢
              omega
          · have hno0 := hno 0 (.reg r) own rfl rfl hown
            have hrx_ne : rx ≠ root := by
              intro heq; subst heq
              unfold CoreFunction.opInAliases CoreFunction.isCopyAliasOf at hno0
              rw [hroot_can] at hno0
              change (root == root) = false at hno0
              simp at hno0
            have hrec_rx := hrec.2.2 rx (fun j a ow ha how hmo => hno (j + 1) a ow ha how hmo)
            rw [hrec_rx]
            simp [decMult, hrx_ne]
        cases own with
        | borrowed =>
          simp only [consumeCallArgsLin, consumeCallArgMults] at hcons ⊢
          have hrec := ih (i + 1) restO restV cur s1 m hlen' hev' hdoms' hlin hcons
          refine ⟨hrec.1, fun o => ?_, fun rx hno => ?_⟩
          · simp only [List.zip_cons_cons, List.filter_cons]; exact hrec.2.1 o
          · exact hrec.2.2 rx (fun j a ow ha how hmo => hno (j + 1) a ow ha how hmo)
        | move =>
          unfold consumeCallArgsLin at hcons
          cases arg with
          | reg r =>
            dsimp only at hcons
            by_cases htr : fn.isTrackedRoot (fn.stripCopyAliases r) = true
            · simp only [htr, ite_true] at hcons
              cases hcl : consumeLinState (cur (fn.stripCopyAliases r)) with
              | none => rw [hcl] at hcons; cases hcons
              | some ns =>
                rw [hcl] at hcons
                exact hstep_dec r ns rfl (Or.inl rfl) htr hcl hcons
            · have htrF : fn.isTrackedRoot (fn.stripCopyAliases r) = false := Bool.eq_false_iff.mpr htr
              simp only [htrF, Bool.false_eq_true, ite_false] at hcons
              have hrec := ih (i + 1) restO restV cur s1 m hlen' hev' hdoms' hlin hcons
              have hcm_eq : consumeCallArgMults fn (.reg r :: restA) (.move :: restO) m =
                  consumeCallArgMults fn restA restO m := by simp [consumeCallArgMults, htrF]
              rw [hcm_eq]
              refine ⟨hrec.1, fun o => ?_, fun rx hno => hrec.2.2 rx (fun j a ow ha how hmo => hno (j + 1) a ow ha how hmo)⟩
              have hav_ne : av ≠ .ptr o := by
                intro heq; subst heq
                have ⟨hr_lt, hr_eq⟩ := hdoms (.reg r) (List.mem_cons_self ..) r rfl
                have hroot_lt := hreg.copy_root_lt r hr_lt
                have hroot_val : st.regs (fn.stripCopyAliases r) = some (.ptr o) := hr_eq.symm.trans hev0
                have hstr := hinv.regs_ptr_strong _ hroot_lt o hroot_val
                have hnz : fn.isZeroInitReg (fn.stripCopyAliases r) = false := by
                  cases hz : fn.isZeroInitReg (fn.stripCopyAliases r) with
                  | false => rfl
                  | true => cases hinv.zeroInit_null _ hroot_lt hz (.ptr o) hroot_val
                have htrT : fn.isTrackedRoot (fn.stripCopyAliases r) = true := by simp [CoreFunction.isTrackedRoot, hstr, hnz]
                rw [htrT] at htrF; cases htrF
              have hbf : (av == .ptr o) = false := beq_eq_false_iff_ne.mpr hav_ne
              simp only [List.zip_cons_cons, List.filter_cons, beq_self_eq_true, Bool.true_or, Bool.true_and, hbf, Bool.false_eq_true, ite_false]
              exact hrec.2.1 o
          | constNull =>
            dsimp only at hcons
            have hrec := ih (i + 1) restO restV cur s1 m hlen' hev' hdoms' hlin hcons
            simp only [evalOperand, Option.some.injEq] at hev0; subst hev0
            refine ⟨hrec.1, fun o => ?_, fun rx hno => hrec.2.2 rx (fun j a ow ha how hmo => hno (j + 1) a ow ha how hmo)⟩
            simp only [consumeCallArgMults, List.zip_cons_cons, List.filter_cons]
            exact hrec.2.1 o
          | constScalar n =>
            dsimp only at hcons
            have hrec := ih (i + 1) restO restV cur s1 m hlen' hev' hdoms' hlin hcons
            simp only [evalOperand, Option.some.injEq] at hev0; subst hev0
            refine ⟨hrec.1, fun o => ?_, fun rx hno => hrec.2.2 rx (fun j a ow ha how hmo => hno (j + 1) a ow ha how hmo)⟩
            simp only [consumeCallArgMults, List.zip_cons_cons, List.filter_cons]
            exact hrec.2.1 o
        | moveUnique =>
          unfold consumeCallArgsLin at hcons
          dsimp only at hcons
          by_cases hmu : checkMoveUniqueCallArg fn stOrig loc allArgs i arg = true
          · simp only [hmu, Bool.not_true, Bool.false_eq_true, ite_false] at hcons
            cases arg with
            | reg r =>
              dsimp only at hcons
              by_cases htr : fn.isTrackedRoot (fn.stripCopyAliases r) = true
              · simp only [htr, ite_true] at hcons
                cases hcl : consumeLinState (cur (fn.stripCopyAliases r)) with
                | none => rw [hcl] at hcons; cases hcons
                | some ns =>
                  rw [hcl] at hcons
                  exact hstep_dec r ns rfl (Or.inr rfl) htr hcl hcons
              · have htrF : fn.isTrackedRoot (fn.stripCopyAliases r) = false := Bool.eq_false_iff.mpr htr
                simp only [htrF, Bool.false_eq_true, ite_false] at hcons
                have hrec := ih (i + 1) restO restV cur s1 m hlen' hev' hdoms' hlin hcons
                have hcm_eq : consumeCallArgMults fn (.reg r :: restA) (.moveUnique :: restO) m =
                    consumeCallArgMults fn restA restO m := by simp [consumeCallArgMults, htrF]
                rw [hcm_eq]
                refine ⟨hrec.1, fun o => ?_, fun rx hno => hrec.2.2 rx (fun j a ow ha how hmo => hno (j + 1) a ow ha how hmo)⟩
                have hav_ne : av ≠ .ptr o := by
                  intro heq; subst heq
                  have ⟨hr_lt, hr_eq⟩ := hdoms (.reg r) (List.mem_cons_self ..) r rfl
                  have hroot_lt := hreg.copy_root_lt r hr_lt
                  have hroot_val : st.regs (fn.stripCopyAliases r) = some (.ptr o) := hr_eq.symm.trans hev0
                  have hstr := hinv.regs_ptr_strong _ hroot_lt o hroot_val
                  have hnz : fn.isZeroInitReg (fn.stripCopyAliases r) = false := by
                    cases hz : fn.isZeroInitReg (fn.stripCopyAliases r) with
                    | false => rfl
                    | true => cases hinv.zeroInit_null _ hroot_lt hz (.ptr o) hroot_val
                  have htrT : fn.isTrackedRoot (fn.stripCopyAliases r) = true := by simp [CoreFunction.isTrackedRoot, hstr, hnz]
                  rw [htrT] at htrF; cases htrF
                have hbf : (av == .ptr o) = false := beq_eq_false_iff_ne.mpr hav_ne
                simp only [List.zip_cons_cons, List.filter_cons, beq_self_eq_true, Bool.or_true, Bool.true_and, hbf, Bool.false_eq_true, ite_false]
                exact hrec.2.1 o
            | constNull =>
              dsimp only at hcons
              have hrec := ih (i + 1) restO restV cur s1 m hlen' hev' hdoms' hlin hcons
              simp only [evalOperand, Option.some.injEq] at hev0; subst hev0
              refine ⟨hrec.1, fun o => ?_, fun rx hno => hrec.2.2 rx (fun j a ow ha how hmo => hno (j + 1) a ow ha how hmo)⟩
              simp only [consumeCallArgMults, List.zip_cons_cons, List.filter_cons]
              exact hrec.2.1 o
            | constScalar n =>
              dsimp only at hcons
              have hrec := ih (i + 1) restO restV cur s1 m hlen' hev' hdoms' hlin hcons
              simp only [evalOperand, Option.some.injEq] at hev0; subst hev0
              refine ⟨hrec.1, fun o => ?_, fun rx hno => hrec.2.2 rx (fun j a ow ha how hmo => hno (j + 1) a ow ha how hmo)⟩
              simp only [consumeCallArgMults, List.zip_cons_cons, List.filter_cons]
              exact hrec.2.1 o
          · have hmuF : checkMoveUniqueCallArg fn stOrig loc allArgs i arg = false := Bool.eq_false_iff.mpr hmu
            simp only [hmuF, Bool.not_false, ite_true] at hcons
            cases hcons

theorem consumeCallArgsLin_borrowed_inv {fn : CoreFunction}
    (stOrig : RegId → LinState) (loc : InstLoc) (allArgs : List Operand) :
    ∀ (i : Nat) (args : List Operand) (owns : List ParamOwnership) (cur s1 : RegId → LinState),
      consumeCallArgsLin fn stOrig loc allArgs i args owns cur = some s1 →
      ∀ r k, s1 r = .borrowed k → ∃ k', cur r = .borrowed k' := by
  intro i args
  induction args generalizing i with
  | nil =>
    intro owns cur s1 hcons r k hk
    cases owns <;> (simp only [consumeCallArgsLin, Option.some.injEq] at hcons; subst hcons; exact ⟨k, hk⟩)
  | cons arg restA ih =>
    intro owns cur s1 hcons r k hk
    cases owns with
    | nil => simp only [consumeCallArgsLin, Option.some.injEq] at hcons; subst hcons; exact ⟨k, hk⟩
    | cons own restO =>
      unfold consumeCallArgsLin at hcons
      cases own with
      | borrowed => exact ih (i + 1) restO cur s1 hcons r k hk
      | move =>
        cases arg with
        | constNull | constScalar _ => exact ih (i + 1) restO cur s1 hcons r k hk
        | reg rx =>
          dsimp only at hcons
          by_cases htr : fn.isTrackedRoot (fn.stripCopyAliases rx) = true
          · simp only [htr, ite_true] at hcons
            cases hcl : consumeLinState (cur (fn.stripCopyAliases rx)) with
            | none => rw [hcl] at hcons; cases hcons
            | some ns =>
              rw [hcl] at hcons
              obtain ⟨k', hk'⟩ := ih (i + 1) restO _ s1 hcons r k hk
              by_cases hreq : r = fn.stripCopyAliases rx
              · subst hreq; simp only [setLin, beq_self_eq_true, ite_true] at hk'
                exact ⟨k' + 1, consumeLinState_borrowed_inv (hk' ▸ hcl)⟩
              · simp only [setLin, beq_eq_false_iff_ne.mpr hreq, Bool.false_eq_true, ite_false] at hk'
                exact ⟨k', hk'⟩
          · simp only [Bool.eq_false_iff.mpr htr, Bool.false_eq_true, ite_false] at hcons
            exact ih (i + 1) restO cur s1 hcons r k hk
      | moveUnique =>
        dsimp only at hcons
        by_cases hmu : checkMoveUniqueCallArg fn stOrig loc allArgs i arg = true
        · simp only [hmu, Bool.not_true, Bool.false_eq_true, ite_false] at hcons
          cases arg with
          | constNull | constScalar _ => exact ih (i + 1) restO cur s1 hcons r k hk
          | reg rx =>
            dsimp only at hcons
            by_cases htr : fn.isTrackedRoot (fn.stripCopyAliases rx) = true
            · simp only [htr, ite_true] at hcons
              cases hcl : consumeLinState (cur (fn.stripCopyAliases rx)) with
              | none => rw [hcl] at hcons; cases hcons
              | some ns =>
                rw [hcl] at hcons
                obtain ⟨k', hk'⟩ := ih (i + 1) restO _ s1 hcons r k hk
                by_cases hreq : r = fn.stripCopyAliases rx
                · subst hreq; simp only [setLin, beq_self_eq_true, ite_true] at hk'
                  exact ⟨k' + 1, consumeLinState_borrowed_inv (hk' ▸ hcl)⟩
                · simp only [setLin, beq_eq_false_iff_ne.mpr hreq, Bool.false_eq_true, ite_false] at hk'
                  exact ⟨k', hk'⟩
            · simp only [Bool.eq_false_iff.mpr htr, Bool.false_eq_true, ite_false] at hcons
              exact ih (i + 1) restO cur s1 hcons r k hk
        · simp only [Bool.eq_false_iff.mpr hmu, Bool.not_false, ite_true] at hcons; cases hcons

/-- Phase-1 soundness of `consumeBranchMovesLin` vs. `consumeBranchMults`:
    proves `LinSound`, exact root-count consumption, monotonicity `mAfter ≤ m`, `.borrowed _`
    provenance inversion (for `SlotBorrowSound`), and the exact Tier-2 phi-borrow dichotomy
    (either zero tracked roots were consumed so `stC = cur ∧ mAfter = m`, or EVERY `isPhiBorrowDef`
    register was severed away from `.borrowed _`). -/
theorem consumeBranchMovesLin_sound {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction}
    (hreg : RegDefsValid fn) {st : ExecState} (hinv : FrameInv TG FS fn st) :
    ∀ (bps : List BlockParam) (args : List Operand) (vals : List CoreVal)
      (cur stC : RegId → LinState) (m : RegId → Nat),
      evalOperands st.regs args = some vals →
      (∀ a ∈ args, ∀ r, a = .reg r → r < fn.numRegs ∧ st.regs r = st.regs (fn.stripCopyAliases r)) →
      LinSound fn { st with ownedMult := m } cur →
      consumeBranchMovesLin fn bps args cur = some stC →
      LinSound fn { st with ownedMult := consumeBranchMults fn bps args m } stC ∧
      (∀ o, regRootCount fn st.regs (consumeBranchMults fn bps args m) o +
        ((bps.zip vals).filter fun p => p.1.own == .move && p.1.ty.isStrongPtr && (p.2 == .ptr o)).length =
        regRootCount fn st.regs m o) ∧
      (∀ r < fn.numRegs, consumeBranchMults fn bps args m r ≤ m r) ∧
      (∀ r k, stC r = .borrowed k → ∃ k', cur r = .borrowed k') ∧
      ((stC = cur ∧ consumeBranchMults fn bps args m = m) ∨
        (∀ x, fn.isPhiBorrowDef x = true → ∀ k, stC x ≠ .borrowed k)) := by
  intro bps
  induction bps with
  | nil =>
    intro args vals cur stC m hev _ hlin hcons
    cases args with
    | nil =>
      simp only [evalOperands, Option.some.injEq] at hev; subst hev
      simp only [consumeBranchMovesLin, Option.some.injEq] at hcons; subst hcons
      exact ⟨hlin, fun _ => rfl, fun _ _ => Nat.le_refl _, fun _ k hk => ⟨k, hk⟩, Or.inl ⟨rfl, rfl⟩⟩
    | cons _ _ => cases hcons
  | cons bp restB ih =>
    intro args vals cur stC m hev hdoms hlin hcons
    cases args with
    | nil => cases hcons
    | cons a restA =>
      unfold evalOperands at hev
      cases ha_ev : evalOperand st.regs a with
      | none => rw [ha_ev] at hev; cases hev
      | some v =>
        rw [ha_ev] at hev
        cases hr_ev : evalOperands st.regs restA with
        | none => rw [hr_ev] at hev; cases hev
        | some restV =>
          rw [hr_ev] at hev; simp only [Option.some.injEq] at hev; subst hev
          have hdoms' := fun x hx => hdoms x (List.mem_cons_of_mem a hx)
          unfold consumeBranchMovesLin at hcons
          cases hown : bp.own with
          | moveUnique => rw [hown] at hcons; cases hcons
          | borrowed =>
            rw [hown] at hcons; dsimp only at hcons
            have hrec := ih restA restV cur stC m hr_ev hdoms' hlin hcons
            have hcm : consumeBranchMults fn (bp :: restB) (a :: restA) m = consumeBranchMults fn restB restA m := by
              simp [consumeBranchMults, hown]
            rw [hcm]
            refine ⟨hrec.1, fun o => ?_, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩
            simp only [List.zip_cons_cons, List.filter_cons, hown]; exact hrec.2.1 o
          | move =>
            rw [hown] at hcons; dsimp only at hcons
            by_cases hstr : bp.ty.isStrongPtr = true
            · simp only [hstr, ite_true] at hcons
              cases a with
              | reg r =>
                dsimp only at hcons
                by_cases htr : fn.isTrackedRoot (fn.stripCopyAliases r) = true
                · simp only [htr, ite_true] at hcons
                  let root := fn.stripCopyAliases r
                  let cur0 := severAllPhiBorrows fn cur
                  cases hcl : consumeLinState (cur0 root) with
                  | none => dsimp only [root, cur0] at hcl; rw [hcl] at hcons; cases hcons
                  | some ns =>
                    have hcl' : consumeLinState (severAllPhiBorrows fn cur (fn.stripCopyAliases r)) = some ns := hcl
                    rw [hcl'] at hcons
                    have ⟨hr_lt, hr_eq⟩ := hdoms (.reg r) (List.mem_cons_self ..) r rfl
                    have hroot_lt : root < fn.numRegs := hreg.copy_root_lt r hr_lt
                    have hroot_can : fn.stripCopyAliases root = root := hreg.stripCopy_idemp hr_lt
                    have hlin0 : LinSound fn { st with ownedMult := m } cur0 := linSound_severAllPhiBorrows hlin
                    have ⟨hm_pos, hlin1⟩ := consumeLinState_sound hlin0 hroot_lt hroot_can hcl
                    have hrec := ih restA restV (setLin cur0 root ns) stC (decMult m root) hr_ev hdoms' hlin1 hcons
                    have hcm : consumeBranchMults fn (bp :: restB) (.reg r :: restA) m =
                        consumeBranchMults fn restB restA (decMult m root) := by
                      simp [consumeBranchMults, hown, hstr, root, htr]
                    rw [hcm]
                    have hcur1_bor : ∀ x k, setLin cur0 root ns x = .borrowed k → ∃ k', cur x = .borrowed k' := by
                      intro x k hk
                      by_cases hxr : x = root
                      · subst hxr; simp only [setLin, beq_self_eq_true, ite_true] at hk
                        exact ⟨k + 1, severAllPhiBorrows_borrowed_inv (consumeLinState_borrowed_inv (hk ▸ hcl))⟩
                      · simp only [setLin, beq_eq_false_iff_ne.mpr hxr, Bool.false_eq_true, ite_false] at hk
                        exact ⟨k, severAllPhiBorrows_borrowed_inv hk⟩
                    have hcur1_nphi : ∀ x, fn.isPhiBorrowDef x = true → ∀ k, setLin cur0 root ns x ≠ .borrowed k := by
                      intro x hx k hk
                      by_cases hxr : x = root
                      · subst hxr; simp only [setLin, beq_self_eq_true, ite_true] at hk
                        exact severAllPhiBorrows_ne_borrowed hx (k + 1) (consumeLinState_borrowed_inv (hk ▸ hcl))
                      · simp only [setLin, beq_eq_false_iff_ne.mpr hxr, Bool.false_eq_true, ite_false] at hk
                        exact severAllPhiBorrows_ne_borrowed hx k hk
                    refine ⟨hrec.1, fun o => ?_, fun x hx => ?_, fun x k hk => ?_, Or.inr fun x hx k hk => ?_⟩
                    · have hdec := regRootCount_decMult fn st.regs m hroot_lt hroot_can hm_pos o
                      have hrec_o := hrec.2.1 o
                      have hroot_val : st.regs root = some v := hr_eq.symm.trans ha_ev
                      simp only [List.zip_cons_cons, List.filter_cons, hown, hstr, beq_self_eq_true, Bool.true_and]
                      by_cases hv : v = .ptr o
                      · subst hv; simp only [beq_self_eq_true, ite_true, List.length_cons, hroot_val] at hdec ⊢; omega
                      · have hbf : (v == .ptr o) = false := beq_eq_false_iff_ne.mpr hv
                        have hne : st.regs root ≠ some (.ptr o) := by
                          rw [hroot_val]; intro h; exact hv (Option.some.inj h)
                        simp only [hbf, Bool.false_eq_true, ite_false, hne] at hdec ⊢; omega
                    · have hle1 := hrec.2.2.1 x hx
                      have hle2 : decMult m root x ≤ m x := by
                        unfold decMult; by_cases hxr : x = root
                        · subst hxr; simp
                        · simp [beq_eq_false_iff_ne.mpr hxr]
                      exact Nat.le_trans hle1 hle2
                    · obtain ⟨k1, hk1⟩ := hrec.2.2.2.1 x k hk
                      exact hcur1_bor x k1 hk1
                    · obtain ⟨k1, hk1⟩ := hrec.2.2.2.1 x k hk
                      exact hcur1_nphi x hx k1 hk1
                · have htrF : fn.isTrackedRoot (fn.stripCopyAliases r) = false := Bool.eq_false_iff.mpr htr
                  simp only [htrF, Bool.false_eq_true, ite_false] at hcons
                  have hrec := ih restA restV cur stC m hr_ev hdoms' hlin hcons
                  have hcm : consumeBranchMults fn (bp :: restB) (.reg r :: restA) m =
                      consumeBranchMults fn restB restA m := by simp [consumeBranchMults, hown, hstr, htrF]
                  rw [hcm]
                  refine ⟨hrec.1, fun o => ?_, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩
                  have hv_ne : v ≠ .ptr o := by
                    intro heq; subst heq
                    have ⟨hr_lt, hr_eq⟩ := hdoms (.reg r) (List.mem_cons_self ..) r rfl
                    have hroot_lt := hreg.copy_root_lt r hr_lt
                    have hroot_val : st.regs (fn.stripCopyAliases r) = some (.ptr o) := hr_eq.symm.trans ha_ev
                    have hstr_r := hinv.regs_ptr_strong _ hroot_lt o hroot_val
                    have hnz_r : fn.isZeroInitReg (fn.stripCopyAliases r) = false := by
                      cases hz : fn.isZeroInitReg (fn.stripCopyAliases r) with
                      | false => rfl
                      | true => cases hinv.zeroInit_null _ hroot_lt hz (.ptr o) hroot_val
                    have htrT : fn.isTrackedRoot (fn.stripCopyAliases r) = true := by
                      simp [CoreFunction.isTrackedRoot, hstr_r, hnz_r]
                    rw [htrT] at htrF; cases htrF
                  have hbf : (v == .ptr o) = false := beq_eq_false_iff_ne.mpr hv_ne
                  simp only [List.zip_cons_cons, List.filter_cons, hown, hstr, beq_self_eq_true, Bool.true_and, hbf, Bool.false_eq_true, ite_false]
                  exact hrec.2.1 o
              | constNull =>
                dsimp only at hcons
                simp only [evalOperand, Option.some.injEq] at ha_ev; subst ha_ev
                have hrec := ih restA restV cur stC m hr_ev hdoms' hlin hcons
                have hcm : consumeBranchMults fn (bp :: restB) (.constNull :: restA) m =
                    consumeBranchMults fn restB restA m := by simp [consumeBranchMults, hown]
                rw [hcm]
                refine ⟨hrec.1, fun o => ?_, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩
                simp only [List.zip_cons_cons, List.filter_cons, hown, hstr]; exact hrec.2.1 o
              | constScalar n =>
                dsimp only at hcons
                simp only [evalOperand, Option.some.injEq] at ha_ev; subst ha_ev
                have hrec := ih restA restV cur stC m hr_ev hdoms' hlin hcons
                have hcm : consumeBranchMults fn (bp :: restB) (.constScalar n :: restA) m =
                    consumeBranchMults fn restB restA m := by simp [consumeBranchMults, hown]
                rw [hcm]
                refine ⟨hrec.1, fun o => ?_, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩
                simp only [List.zip_cons_cons, List.filter_cons, hown, hstr]; exact hrec.2.1 o
            · have hstrF : bp.ty.isStrongPtr = false := Bool.eq_false_iff.mpr hstr
              simp only [hstrF, Bool.false_eq_true, ite_false] at hcons
              have hrec := ih restA restV cur stC m hr_ev hdoms' hlin hcons
              have hcm : consumeBranchMults fn (bp :: restB) (a :: restA) m =
                  consumeBranchMults fn restB restA m := by
                cases a <;> simp [consumeBranchMults, hown, hstrF]
              rw [hcm]
              refine ⟨hrec.1, fun o => ?_, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩
              simp only [List.zip_cons_cons, List.filter_cons, hown, hstrF]; exact hrec.2.1 o

/-- Phase-2 extraction of `checkBranchBorrowsLin` at an arbitrary index `i`. -/
theorem checkBranchBorrowsLin_nth {fn : CoreFunction} {stM : RegId → LinState} :
    ∀ (bps : List BlockParam) (args : List Operand),
      checkBranchBorrowsLin fn stM bps args = true →
      ∀ (i : Nat) (bp : BlockParam) (a : Operand),
        bps[i]? = some bp → args[i]? = some a → bp.own = .borrowed →
        (fn.isExtPinnedBorrowDef bp.reg = true →
          a = .constNull ∨ ∃ r, a = .reg r ∧ fn.isExtPinnedBorrowDef (fn.stripCopyAliases r) = true) ∧
        (fn.isExtPinnedBorrowDef bp.reg = false →
          a = .constNull ∨ ∃ r, a = .reg r ∧ checkR8UseOp fn stM (.reg r) = true) := by
  intro bps
  induction bps with
  | nil =>
    intro args _ i bp _ hbp
    cases i <;> simp at hbp
  | cons bp0 restB ih =>
    intro args hchk i bp a hbp ha hown
    cases args with
    | nil => cases hchk
    | cons a0 restA =>
      unfold checkBranchBorrowsLin at hchk
      simp only [Bool.and_eq_true] at hchk
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hbp ha
        subst hbp; subst ha
        have h1 := hchk.1
        rw [hown] at h1; dsimp only at h1
        constructor
        · intro hpin
          simp only [hpin, ite_true] at h1
          cases a0 with
          | constNull => exact Or.inl rfl
          | constScalar _ => cases h1
          | reg r => exact Or.inr ⟨r, rfl, h1⟩
        · intro hpinF
          simp only [hpinF, Bool.false_eq_true, ite_false] at h1
          cases a0 with
          | constNull => exact Or.inl rfl
          | constScalar _ => cases h1
          | reg r => exact Or.inr ⟨r, rfl, h1⟩
      | succ i' =>
        exact ih restA hchk.2 i' bp a hbp ha hown

/-- Registers NOT among `bps` and NOT slot-borrows preserve their `LinState` across `bindBranchParamsLin`. -/
theorem bindBranchParamsLin_not_mem_eq {fn : CoreFunction} :
    ∀ (bps : List BlockParam) (cur stT : RegId → LinState) (r : RegId),
      bindBranchParamsLin fn bps cur = some stT →
      (∀ bp ∈ bps, bp.reg ≠ r) →
      fn.slotBorrowOf r = none →
      stT r = cur r := by
  intro bps
  induction bps with
  | nil =>
    intro cur stT r hbind _ _
    simp only [bindBranchParamsLin, Option.some.injEq] at hbind; subst hbind; rfl
  | cons bp restB ih =>
    intro cur stT r hbind hne hnsb
    have hne0 : r ≠ bp.reg := Ne.symm (hne bp (List.mem_cons_self ..))
    have hbf := beq_eq_false_iff_ne.mpr hne0
    have hne' := fun bp' h => hne bp' (List.mem_cons_of_mem bp h)
    have hstep : ∀ ls, bindBranchParamsLin fn restB (setLin (severOnDef fn bp.reg cur) bp.reg ls) = some stT →
        stT r = cur r := by
      intro ls hrest
      rw [ih _ stT r hrest hne' hnsb]
      simp only [setLin, hbf, Bool.false_eq_true, ite_false]
      unfold severOnDef; rw [hnsb]
    unfold bindBranchParamsLin at hbind
    by_cases h1 : (bp.own == .move && bp.ty.isStrongPtr) = true
    · simp only [h1, ite_true] at hbind
      by_cases hd : canDefineOwned cur bp.reg = true
      · simp only [hd, ite_true] at hbind; exact hstep (.owned 1) hbind
      · simp only [hd] at hbind; cases hbind
    · simp only [h1] at hbind
      by_cases h2 : (bp.own == .borrowed && bp.ty.isStrongPtr) = true
      · simp only [h2, ite_true] at hbind
        by_cases hd : canDefineNonOwned cur bp.reg = true
        · simp only [hd, ite_true] at hbind; exact hstep (.borrowed 0) hbind
        · simp only [hd] at hbind; cases hbind
      · simp only [h2] at hbind
        by_cases hd : canDefineNonOwned cur bp.reg = true
        · simp only [hd, ite_true] at hbind; exact hstep .uninit hbind
        · simp only [hd] at hbind; cases hbind

/-- Soundness of `bindBranchParamsLin` vs. `bindBranchParams`: preserves `LinSound` and `SlotBorrowSound`,
    adds back exact `.move` root multiplicity, and binds each distinct `bp.reg` to its incoming `v`. -/
theorem bindBranchParams_sound {fn : CoreFunction} {st : ExecState} :
    ∀ (bps : List BlockParam) (vals : List CoreVal)
      (regs : RegId → Option CoreVal) (m : RegId → Nat)
      (cur stT : RegId → LinState),
      bps.length = vals.length →
      (∀ bp ∈ bps, bp.reg < fn.numRegs ∧ fn.stripCopyAliases bp.reg = bp.reg ∧ fn.slotBorrowOf bp.reg = none) →
      LinSound fn { st with regs := regs, ownedMult := m } cur →
      SlotBorrowSound fn { st with regs := regs, ownedMult := m } cur →
      bindBranchParamsLin fn bps cur = some stT →
      let res := bindBranchParams bps vals regs m
      LinSound fn { st with regs := res.1, ownedMult := res.2 } stT ∧
      (∀ o, regRootCount fn res.1 res.2 o =
        regRootCount fn regs m o +
          ((bps.zip vals).filter fun p => p.1.own == .move && p.1.ty.isStrongPtr && (p.2 == .ptr o)).length) ∧
      (∀ r, (∃ bp v, (bp, v) ∈ bps.zip vals ∧ bp.reg = r ∧ res.1 r = some v) ∨
        ((∀ bp ∈ bps, bp.reg ≠ r) ∧ res.1 r = regs r)) ∧
      SlotBorrowSound fn { st with regs := res.1, ownedMult := res.2 } stT := by
  intro bps
  induction bps with
  | nil =>
    intro vals regs m cur stT hlen _ hlin hsb hbind
    cases vals with
    | nil =>
      simp only [bindBranchParamsLin, Option.some.injEq] at hbind; subst hbind
      exact ⟨hlin, fun _ => rfl, fun _ => Or.inr ⟨(fun _ h => by cases h), rfl⟩, hsb⟩
    | cons _ _ => simp at hlen
  | cons bp restB ih =>
    intro vals regs m cur stT hlen hbpOk hlin hsb hbind
    cases vals with
    | nil => simp at hlen
    | cons v restV =>
      have hlen' : restB.length = restV.length := by simp at hlen; exact hlen
      have ⟨hreg_lt, hreg_can, hreg_nbfl⟩ := hbpOk bp (List.mem_cons_self ..)
      have hbpOk' := fun x hx => hbpOk x (List.mem_cons_of_mem bp hx)
      unfold bindBranchParamsLin at hbind
      have hsb_step : ∀ (k : Nat) (ls : LinState),
          SlotBorrowSound fn { st with regs := setReg regs bp.reg v, ownedMult := setMult m bp.reg k }
            (setLin (severOnDef fn bp.reg cur) bp.reg ls) := by
        intro k ls r hr hcan ⟨j, hj⟩ bRecv bSlot hsbR o ho
        by_cases hreq : r = bp.reg
        · subst hreq; rw [hreg_nbfl] at hsbR; cases hsbR
        · have hbf := beq_eq_false_iff_ne.mpr hreq
          simp only [setReg, hbf, Bool.false_eq_true, ite_false] at ho
          simp only [setLin, hbf, Bool.false_eq_true, ite_false] at hj
          unfold severOnDef at hj; rw [hsbR] at hj; dsimp only at hj
          by_cases hbr : bRecv = bp.reg
          · subst hbr; simp only [beq_self_eq_true, ite_true] at hj
            exact absurd hj (severSlotState_ne_borrowed _ _)
          · have hbf2 := beq_eq_false_iff_ne.mpr hbr
            simp only [hbf2, Bool.false_eq_true, ite_false] at hj
            obtain ⟨u, hu, hsu⟩ := hsb r hr hcan ⟨j, hj⟩ bRecv bSlot hsbR o ho
            exact ⟨u, by simp only [setReg, hbf2, Bool.false_eq_true, ite_false]; exact hu, hsu⟩
      have hstep : ∀ (k : Nat) (ls : LinState),
          k = (if bp.own == .move && bp.ty.isStrongPtr then 1 else 0) →
          m bp.reg = 0 →
          LinSound fn { st with regs := setReg regs bp.reg v, ownedMult := setMult m bp.reg k }
            (setLin (severOnDef fn bp.reg cur) bp.reg ls) →
          bindBranchParamsLin fn restB (setLin (severOnDef fn bp.reg cur) bp.reg ls) = some stT →
          let res := bindBranchParams (bp :: restB) (v :: restV) regs m
          LinSound fn { st with regs := res.1, ownedMult := res.2 } stT ∧
          (∀ o, regRootCount fn res.1 res.2 o =
            regRootCount fn regs m o +
              (((bp :: restB).zip (v :: restV)).filter fun p => p.1.own == .move && p.1.ty.isStrongPtr && (p.2 == .ptr o)).length) ∧
          (∀ r, (∃ bp' v', (bp', v') ∈ (bp :: restB).zip (v :: restV) ∧ bp'.reg = r ∧ res.1 r = some v') ∨
            ((∀ bp' ∈ bp :: restB, bp'.reg ≠ r) ∧ res.1 r = regs r)) ∧
          SlotBorrowSound fn { st with regs := res.1, ownedMult := res.2 } stT := by
        intro k ls hk hmz hlin1 hrest
        have hrec := ih restV (setReg regs bp.reg v) (setMult m bp.reg k)
          (setLin (severOnDef fn bp.reg cur) bp.reg ls) stT
          hlen' hbpOk' hlin1 (hsb_step k ls) hrest
        have hres_eq : bindBranchParams (bp :: restB) (v :: restV) regs m =
            bindBranchParams restB restV (setReg regs bp.reg v) (setMult m bp.reg k) := by
          rw [bindBranchParams, hk]
          cases bp.own <;> cases bp.ty.isStrongPtr <;> rfl
        dsimp only
        rw [hres_eq]
        refine ⟨hrec.1, fun o => ?_, fun r => ?_, hrec.2.2.2⟩
        · rw [hrec.2.1 o, regRootCount_setReg_zeroMult fn regs m hreg_lt hreg_can hmz v k o]
          simp only [List.zip_cons_cons, List.filter_cons, hk]
          cases hmo : (bp.own == .move && bp.ty.isStrongPtr) with
          | true =>
            by_cases hv : v = .ptr o
            · subst hv; simp only [beq_self_eq_true, Bool.and_self, ite_true, List.length_cons]; omega
            · have hbf : (v == .ptr o) = false := beq_eq_false_iff_ne.mpr hv
              simp only [hbf, Bool.and_false, Bool.false_eq_true, ite_false, hv]; omega
          | false =>
            by_cases hv : v = .ptr o <;> simp only [Bool.false_and, Bool.false_eq_true, ite_false, ite_true, hv] <;> omega
        · rcases hrec.2.2.1 r with ⟨bp', v', hmem, hreg', hval'⟩ | ⟨hnot_in, hsame⟩
          · exact Or.inl ⟨bp', v', List.mem_cons_of_mem (bp, v) hmem, hreg', hval'⟩
          · by_cases hreq : r = bp.reg
            · subst hreq
              exact Or.inl ⟨bp, v, List.mem_cons_self .., rfl, hsame.trans (by simp [setReg])⟩
            · exact Or.inr ⟨fun bp' hmem' => by
                cases List.mem_cons.mp hmem' with
                | inl heq => subst heq; exact Ne.symm hreq
                | inr htail => exact hnot_in bp' htail,
                hsame.trans (by simp [setReg, hreq])⟩
      have hlin_sev := linSound_severOnDef hlin bp.reg
      by_cases hm1 : (bp.own == .move && bp.ty.isStrongPtr) = true
      · simp only [hm1, ite_true] at hbind
        by_cases hdef : canDefineOwned cur bp.reg = true
        · simp only [hdef, ite_true] at hbind
          have hmz := canDefineOwned_mult_zero hlin hreg_lt hreg_can hdef
          have hlin1 : LinSound fn { st with regs := setReg regs bp.reg v, ownedMult := setMult m bp.reg 1 }
              (setLin (severOnDef fn bp.reg cur) bp.reg (.owned 1)) := by
            intro r hr hcan
            by_cases hreq : r = bp.reg
            · subst hreq; simp only [setLin, setMult, beq_self_eq_true, ite_true]; dsimp only [LinMultMatch]; exact ⟨rfl, Nat.le_refl 1⟩
            · have hbf : (r == bp.reg) = false := beq_eq_false_iff_ne.mpr hreq
              simp only [setLin, setMult, hbf, Bool.false_eq_true, ite_false]; exact hlin_sev r hr hcan
          exact hstep 1 (.owned 1) (by simp [hm1]) hmz hlin1 hbind
        · have hdefF : canDefineOwned cur bp.reg = false := Bool.eq_false_iff.mpr hdef
          simp only [hdefF, Bool.false_eq_true, ite_false] at hbind; cases hbind
      · have hm1F : (bp.own == .move && bp.ty.isStrongPtr) = false := Bool.eq_false_iff.mpr hm1
        simp only [hm1F, Bool.false_eq_true, ite_false] at hbind
        by_cases hm2 : (bp.own == .borrowed && bp.ty.isStrongPtr) = true
        · simp only [hm2, ite_true] at hbind
          by_cases hdef : canDefineNonOwned cur bp.reg = true
          · simp only [hdef, ite_true] at hbind
            have hmz := canDefineNonOwned_mult_zero hlin hreg_lt hreg_can hdef
            have hlin1 : LinSound fn { st with regs := setReg regs bp.reg v, ownedMult := setMult m bp.reg 0 }
                (setLin (severOnDef fn bp.reg cur) bp.reg (.borrowed 0)) := by
              intro r hr hcan
              by_cases hreq : r = bp.reg
              · subst hreq; simp only [setLin, setMult, beq_self_eq_true, ite_true, LinMultMatch]
              · have hbf : (r == bp.reg) = false := beq_eq_false_iff_ne.mpr hreq
                simp only [setLin, setMult, hbf, Bool.false_eq_true, ite_false]; exact hlin_sev r hr hcan
            exact hstep 0 (.borrowed 0) (by simp [hm1F]) hmz hlin1 hbind
          · have hdefF : canDefineNonOwned cur bp.reg = false := Bool.eq_false_iff.mpr hdef
            simp only [hdefF, Bool.false_eq_true, ite_false] at hbind; cases hbind
        · have hm2F : (bp.own == .borrowed && bp.ty.isStrongPtr) = false := Bool.eq_false_iff.mpr hm2
          simp only [hm2F, Bool.false_eq_true, ite_false] at hbind
          by_cases hdef : canDefineNonOwned cur bp.reg = true
          · simp only [hdef, ite_true] at hbind
            have hmz := canDefineNonOwned_mult_zero hlin hreg_lt hreg_can hdef
            have hlin1 : LinSound fn { st with regs := setReg regs bp.reg v, ownedMult := setMult m bp.reg 0 }
                (setLin (severOnDef fn bp.reg cur) bp.reg .uninit) := by
              intro r hr hcan
              by_cases hreq : r = bp.reg
              · subst hreq; simp only [setLin, setMult, beq_self_eq_true, ite_true, LinMultMatch]
              · have hbf : (r == bp.reg) = false := beq_eq_false_iff_ne.mpr hreq
                simp only [setLin, setMult, hbf, Bool.false_eq_true, ite_false]; exact hlin_sev r hr hcan
            exact hstep 0 .uninit (by simp [hm1F]) hmz hlin1 hbind
          · have hdefF : canDefineNonOwned cur bp.reg = false := Bool.eq_false_iff.mpr hdef
            simp only [hdefF, Bool.false_eq_true, ite_false] at hbind; cases hbind

/-! ### 7.2 Unified Exclusivity Invariant (`UniqueAt`) for R4 `FreshDisjoint` & R5 `UniqueOwnedDisjoint` -/

/-- Strong inductive exclusivity predicate connecting static non-escape (`valueUnescapedBetween`)
    directly to `gammaO TG st.heap (.ptr o) .uniqueOwned` (= `gammaO ... .fresh`). -/
def UniqueAt (TG : TypeGraph) (fn : CoreFunction) (root : RegId) (o : ObjId) (st : ExecState) : Prop :=
  gammaO TG st.heap (.ptr o) .uniqueOwned ∧
  st.extRoots o = 0 ∧
  st.regs root = some (.ptr o) ∧
  st.ownedMult root = 1 ∧
  ∀ r < fn.numRegs, fn.stripCopyAliases r ≠ root → st.regs r ≠ some (.ptr o)

/-- Helper: if `UniqueAt` holds at `st`, any non-aliasing operand cannot evaluate to `.ptr o`. -/
theorem uniqueAt_eval_ne_of_not_alias {TG : TypeGraph} {fn : CoreFunction} {root : RegId} {o : ObjId}
    {st : ExecState} (hroot_can : fn.stripCopyAliases root = root)
    (huniq : UniqueAt TG fn root o st) {op : Operand}
    (hop_lt : ∀ r, op = .reg r → r < fn.numRegs)
    (hno : fn.opInAliases root op = false) :
    evalOperand st.regs op ≠ some (.ptr o) := by
  cases op with
  | constNull => simp [evalOperand]
  | constScalar _ => simp [evalOperand]
  | reg r =>
    unfold CoreFunction.opInAliases CoreFunction.isCopyAliasOf at hno
    rw [hroot_can] at hno
    have hne : fn.stripCopyAliases r ≠ root := beq_eq_false_iff_ne.mp hno
    exact huniq.2.2.2.2 r (hop_lt r rfl) hne

/-- Helper: `UniqueAt` + `FrameInv` on `st'` implies `st'.heap.roots o = 1` and `o ∈ st'.heap.liveIds`
    whenever `regs root = some (.ptr o)`, `ownedMult root = 1`, `extRoots o = 0`, and no non-alias holds `o`. -/
theorem uniqueAt_roots_eq_one_of_frameInv {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction}
    {root : RegId} {o : ObjId} {st : ExecState} (hinv : FrameInv TG FS fn st)
    (hroot_lt : root < fn.numRegs) (hroot_can : fn.stripCopyAliases root = root)
    (hext0 : st.extRoots o = 0) (hreg_o : st.regs root = some (.ptr o))
    (hm1 : st.ownedMult root = 1)
    (hother : ∀ r < fn.numRegs, fn.stripCopyAliases r ≠ root → st.regs r ≠ some (.ptr o)) :
    st.heap.roots o = 1 ∧ o ∈ st.heap.liveIds := by
  have hrc : regRootCount fn st.regs st.ownedMult o = 1 := by
    unfold regRootCount
    have hupd := list_sum_map_update (List.nodup_range)
      (f := fun _ => 0)
      (g := fun x => if fn.stripCopyAliases x == x && st.regs x == some (.ptr o) then st.ownedMult x else 0)
      (List.mem_range.mpr hroot_lt)
      (fun x hx hne => by
        have hx_lt := List.mem_range.mp hx
        by_cases hcan : fn.stripCopyAliases x = x
        · have hne_root : fn.stripCopyAliases x ≠ root := hcan.symm ▸ hne
          have hno := hother x hx_lt hne_root
          have hbf : (st.regs x == some (.ptr o)) = false := beq_eq_false_iff_ne.mpr hno
          simp [hbf]
        · have hbf : (fn.stripCopyAliases x == x) = false := beq_eq_false_iff_ne.mpr hcan
          simp [hbf])
    have hsum0 : ((List.range fn.numRegs).map fun _ => 0).sum = 0 :=
      list_sum_map_eq_zero_of_all_zero (fun _ _ => rfl)
    rw [hsum0] at hupd
    simp only [hroot_can, hreg_o, hm1, beq_self_eq_true, Bool.and_self, ite_true] at hupd
    omega
  have hpart := hinv.root_partition o
  have hr1 : st.heap.roots o = 1 := by omega
  exact ⟨hr1, hinv.wf.i3_root_closure o (by omega)⟩

/-- Helper: `inDeg G' o = 0` whenever `inDeg G o = 0` and every edge in `G'` with `dst = o` is in `G`. -/
theorem inDeg_eq_zero_of_dst_edges_sub {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {G G' : MultiGraph α ι} {o : α} (h0 : inDeg G o = 0)
    (hsub : ∀ e ∈ G'.edges, e.dst = o → e ∈ G.edges) :
    inDeg G' o = 0 := by
  exact Classical.byContradiction fun hne => by
    obtain ⟨e, he, hdst⟩ := (inDeg_pos_iff G' o).mp (Nat.pos_of_ne_zero hne)
    have hpos : 0 < inDeg G o := (inDeg_pos_iff G o).mpr ⟨e, hsub e he hdst, hdst⟩
    omega

/-- **Single-Step `UniqueAt` Preservation (`uniqueAt_preserved_step`)**:
    Covers all 18 `CoreStep` constructors under `instMayEscape = false` (for instructions) and
    `phiArgsOk` (for branches), discharging `FieldLoad` via `inDeg = 0`, `WeakUpgrade` via
    `hasWeak = false + WeakFlagFwd`, `Call` via `CallOracleSound.non_escape_unique`, and
    `MinorGC`/`MajorGC` via `MultiRoundSoundSpec`! -/
theorem uniqueAt_preserved_step {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    (horacle : CallOracleSound TG FS oracle)
    {root : RegId} {o : ObjId} {allowWrite : Bool}
    (hroot_lt : root < fn.numRegs) (hroot_can : fn.stripCopyAliases root = root)
    {st st' : ExecState} (hinv : FrameInv TG FS fn st) (hinv' : FrameInv TG FS fn st')
    (huniq : UniqueAt TG fn root o st)
    (hstep : CoreStep TG oracle em fn st st')
    (hno_redef_inst : ∀ blk inst, fn.blocks[st.blk]? = some blk → blk.insts[st.idx]? = some inst →
      inst.dst ≠ some root)
    (hno_redef_bp : ∀ (tgt : BlockId) (tblk : Block), fn.blocks[tgt]? = some tblk → ∀ (bp : BlockParam), bp ∈ tblk.params → bp.reg ≠ root)
    (hno_esc_inst : ∀ blk inst, fn.blocks[st.blk]? = some blk → blk.insts[st.idx]? = some inst →
      st'.idx = st.idx + 1 → fn.instMayEscape root inst allowWrite = false)
    (hno_esc_branch : ∀ args, (st'.blk, args) ∈ fn.blockEdges st.blk →
      (∃ blk, fn.blocks[st.blk]? = some blk ∧ st.idx = blk.insts.length) →
      st'.idx = 0 → ∀ arg ∈ args, fn.opInAliases root arg = false) :
    UniqueAt TG fn root o st' := by
  obtain ⟨hgam, hext0, hreg_o, hm1, hother⟩ := huniq
  obtain ⟨r0, hr0, himm0, hrc0, hin0, hroots0, hwk0⟩ := hgam o rfl
  have hlive0 : o ∈ st.heap.liveIds := (st.heap.heap_dom o).mp (by simp [hr0])
  -- Helper closing `gammaO` on `st'` from `st'.regs`/`ownedMult`/`extRoots` + `inDeg = 0` + surviving record props
  have finish :
      st'.extRoots o = 0 →
      st'.regs root = some (.ptr o) →
      st'.ownedMult root = 1 →
      (∀ r < fn.numRegs, fn.stripCopyAliases r ≠ root → st'.regs r ≠ some (.ptr o)) →
      (∀ r', st'.heap.heap o = some r' → r'.immortal = false ∧ r'.hasWeak = false) →
      (∀ e ∈ (st'.heap.G_heap TG).edges, e.dst = o → e ∈ (st.heap.G_heap TG).edges) →
      UniqueAt TG fn root o st' := by
    intro he' hr' hm' hoth' hrec' hedge'
    have ⟨hroots1, hlive1⟩ := uniqueAt_roots_eq_one_of_frameInv hinv' hroot_lt hroot_can he' hr' hm' hoth'
    have hsome1 : (st'.heap.heap o).isSome := (st'.heap.heap_dom o).mpr hlive1
    cases hro' : st'.heap.heap o with
    | none => simp [hro'] at hsome1
    | some r' =>
      have ⟨himm', hwk'⟩ := hrec' r' hro'
      have hin' : inDeg (st'.heap.G_heap TG) o = 0 := inDeg_eq_zero_of_dst_edges_sub hin0 hedge'
      have hacc' := hinv'.wf.i1_arc_accounting o r' hro' himm'
      have hrc1 : r'.rc = 1 := by omega
      exact ⟨fun o' ho' => by cases ho'; exact ⟨r', hro', himm', hrc1, hin', hroots1, hwk'⟩,
        he', hr', hm', hoth'⟩
  -- Helper extracting `< fn.numRegs` for operands of instruction `inst` at `(st.blk, st.idx)`
  have hop_lt_inst : ∀ blk inst op, fn.blocks[st.blk]? = some blk → blk.insts[st.idx]? = some inst →
      op ∈ CoreFunction.instOperands inst.op → ∀ r, op = .reg r → r < fn.numRegs := by
    intro blk inst op hblk hinst hmem r hr
    have hdom := hty.inst_ops_dom st.blk blk st.idx inst hblk hinst op hmem
    subst hr; exact (operandDominatesInst_to_regDomLoc hdom).1
  cases hstep with
  | @alloc _ _ dst ty _ hblk hinst _ hdst hfresh =>
    have hdst_ne : dst ≠ root := fun h => hno_redef_inst _ _ hblk hinst (h ▸ hdst)
    have hne_o : st.nextObj ≠ o := fun h => hfresh (h ▸ hlive0)
    refine finish hext0 (by simp [setReg, hdst_ne.symm, hreg_o]) (by simp [setMult, hdst_ne.symm, hm1]) ?_ ?_ ?_
    · intro r hr hne
      by_cases hrd : r = dst
      · subst hrd; simp [setReg, hne_o]
      · simp [setReg, hrd]; exact hother r hr hne
    · intro r' hr'
      simp only [execAlloc, hne_o.symm, ite_false] at hr'
      rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
    · intro e he _
      obtain ⟨r', hr', hslot, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he
      simp only [execAlloc] at hr'
      by_cases hs : e.src = st.nextObj
      · rw [hs] at hr'; simp only [ite_true, Option.some.injEq] at hr'; subst hr'; simp [hslot] at hval
      · simp only [hs, ite_false] at hr'
        exact SafeState.mem_heapEdges_iff.mpr ⟨r', hr', hslot, hval, hinv.wf.i3_heap_closure _ _ _ _ hr' hslot hval⟩
  | @copy _ _ dst src v _ hblk hinst hop hdst hev =>
    have hdst_ne : dst ≠ root := fun h => hno_redef_inst _ _ hblk hinst (h ▸ hdst)
    refine finish hext0 (by simp [setReg, hdst_ne.symm, hreg_o]) hm1 ?_
      (fun r' hr' => by rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩) (fun _ h _ => h)
    intro r hr hne
    by_cases hrd : r = dst
    · subst hrd
      simp only [setReg, beq_self_eq_true, ite_true]
      intro hvo; cases hvo
      cases src with
      | constNull => simp [evalOperand] at hev
      | constScalar _ => simp [evalOperand] at hev
      | reg s =>
        have hs_lt := hop_lt_inst _ _ (.reg s) hblk hinst (by rw [hop]; exact List.mem_cons_self ..) s rfl
        have hstep_c : fn.stepCopyAlias r = some s := by
          unfold CoreFunction.stepCopyAlias
          rw [(hreg.inst_dst_ok _ _ _ _ r hblk hinst hdst).2.1]; dsimp only
          unfold CoreFunction.getInst?
          rw [hblk]; dsimp only; rw [hinst]; dsimp only; rw [hop]
        have hca_eq := (hreg.copy_step_ok r hr s hstep_c).2.1
        exact hother s hs_lt (hca_eq.symm ▸ hne) hev
    · simp [setReg, hrd]; exact hother r hr hne
  | @move _ inst dst src v _ hblk hinst hop hdst hev =>
    have hdst_ne : dst ≠ root := fun h => hno_redef_inst _ _ hblk hinst (h ▸ hdst)
    have hno := hno_esc_inst _ _ hblk hinst rfl
    unfold CoreFunction.instMayEscape at hno; rw [hop] at hno; dsimp only at hno
    have hv_ne : v ≠ .ptr o := fun hv =>
      uniqueAt_eval_ne_of_not_alias hroot_can ⟨hgam, hext0, hreg_o, hm1, hother⟩
        (hop_lt_inst _ _ src hblk hinst (by rw [hop]; exact List.mem_cons_self ..)) hno (hv ▸ hev)
    have hm' : stepMoveMult fn st.ownedMult src dst inst.dstTy root = 1 := by
      unfold stepMoveMult
      let m1 := match src with
        | .reg r => if fn.isTrackedRoot (fn.stripCopyAliases r) then decMult st.ownedMult (fn.stripCopyAliases r) else st.ownedMult
        | _ => st.ownedMult
      change (if inst.dstTy.isStrongPtr then setMult m1 dst 1 else setMult m1 dst 0) root = 1
      have hsm : (if inst.dstTy.isStrongPtr then setMult m1 dst 1 else setMult m1 dst 0) root = m1 root := by
        split <;> simp [setMult, hdst_ne.symm]
      rw [hsm]; dsimp only [m1]
      cases src with
      | reg r =>
        unfold CoreFunction.opInAliases CoreFunction.isCopyAliasOf at hno; rw [hroot_can] at hno
        have hne : fn.stripCopyAliases r ≠ root := beq_eq_false_iff_ne.mp hno
        dsimp only; split <;> simp [decMult, hne.symm, hm1]
      | _ => exact hm1
    refine finish hext0 (by simp [setReg, hdst_ne.symm, hreg_o]) hm' ?_
      (fun r' hr' => by rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩) (fun _ h _ => h)
    intro r hr hne
    by_cases hrd : r = dst
    · subst hrd; simp [setReg, hv_ne]
    · simp [setReg, hrd]; exact hother r hr hne
  | @borrow _ _ dst src v _ hblk hinst hop hdst hev =>
    have hdst_ne : dst ≠ root := fun h => hno_redef_inst _ _ hblk hinst (h ▸ hdst)
    have hno := hno_esc_inst _ _ hblk hinst rfl
    unfold CoreFunction.instMayEscape at hno; rw [hop] at hno; dsimp only at hno
    have hv_ne : v ≠ .ptr o := fun hv =>
      uniqueAt_eval_ne_of_not_alias hroot_can ⟨hgam, hext0, hreg_o, hm1, hother⟩
        (hop_lt_inst _ _ src hblk hinst (by rw [hop]; exact List.mem_cons_self ..)) hno (hv ▸ hev)
    refine finish hext0 (by simp [setReg, hdst_ne.symm, hreg_o]) (by simp [setMult, hdst_ne.symm, hm1]) ?_
      (fun r' hr' => by rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩) (fun _ h _ => h)
    intro r hr hne
    by_cases hrd : r = dst
    · subst hrd; simp [setReg, hv_ne]
    · simp [setReg, hrd]; exact hother r hr hne
  | @retain _ _ src v _ hblk hinst hop hev =>
    have hno := hno_esc_inst _ _ hblk hinst rfl
    unfold CoreFunction.instMayEscape at hno; rw [hop] at hno; dsimp only at hno
    have hm' : stepRetainMult fn st.ownedMult src root = 1 := by
      unfold stepRetainMult
      cases src with
      | reg r =>
        unfold CoreFunction.opInAliases CoreFunction.isCopyAliasOf at hno; rw [hroot_can] at hno
        have hne : fn.stripCopyAliases r ≠ root := beq_eq_false_iff_ne.mp hno
        dsimp only; split <;> simp [incMult, hne.symm, hm1]
      | _ => exact hm1
    refine finish hext0 hreg_o hm' hother ?_ ?_
    · intro r' hr'
      unfold stepRetainHeap at hr'
      cases v with
      | ptr p =>
        dsimp only at hr'; unfold execAddRoot at hr'; dsimp only at hr'
        cases hp : st.heap.heap p with
        | none => rw [hp] at hr'; dsimp only [SafeState.incRoot] at hr'; rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
        | some rp =>
          rw [hp] at hr'; dsimp only at hr'
          cases hi : rp.immortal with
          | true => rw [hi] at hr'; simp only [ite_true, SafeState.incRoot] at hr'; rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
          | false =>
            rw [hi] at hr'; simp only [Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj, SafeState.incRoot] at hr'
            by_cases hop' : o = p
            · subst hop'; simp only [ite_true, hr0, Option.map_some, Option.some.injEq] at hr'; subst hr'; exact ⟨himm0, hwk0⟩
            · simp only [hop', ite_false] at hr'; rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
      | null | scalar _ | weak _ => rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
    · intro e he _
      unfold stepRetainHeap at he
      cases v with
      | ptr p =>
        dsimp only at he; unfold execAddRoot at he; dsimp only at he
        cases hp : st.heap.heap p with
        | none => rw [hp] at he; exact he
        | some rp =>
          rw [hp] at he; dsimp only at he
          cases hi : rp.immortal with
          | true => rw [hi] at he; exact he
          | false => rw [hi] at he; simp only [Bool.false_eq_true, ite_false] at he; exact (SafeState.setRc_G_heap_edges TG (st.heap.incRoot p) p (rp.rc + 1) e).mp he
      | null | scalar _ | weak _ => exact he
  | @release _ _ src v _ hblk hinst hop hev =>
    have hno := hno_esc_inst _ _ hblk hinst rfl
    unfold CoreFunction.instMayEscape at hno; rw [hop] at hno; dsimp only at hno
    have hm' : stepReleaseMult fn st.ownedMult src root = 1 := by
      unfold stepReleaseMult
      cases src with
      | reg r =>
        unfold CoreFunction.opInAliases CoreFunction.isCopyAliasOf at hno; rw [hroot_can] at hno
        have hne : fn.stripCopyAliases r ≠ root := beq_eq_false_iff_ne.mp hno
        dsimp only; split <;> simp [decMult, hne.symm, hm1]
      | _ => exact hm1
    refine finish hext0 hreg_o hm' hother ?_ ?_
    · intro r' hr'
      unfold stepReleaseHeap at hr'
      cases v with
      | ptr p =>
        dsimp only at hr'; unfold execDropRoot at hr'; dsimp only at hr'
        by_cases ha : (st.heap.decRoot p).isArc p = true
        · simp only [ha, ite_true] at hr'
          obtain ⟨r1, hr1, _, hi1, _, hw1⟩ := (cascadeRelease_mono_props (st.heap.decRoot p) [p]).2.2.2.2.1 o r' hr'
          dsimp only [SafeState.decRoot] at hr1; rw [hr0] at hr1; cases hr1; exact ⟨hi1.trans himm0, hw1.trans hwk0⟩
        · have haF := Bool.eq_false_iff.mpr ha; simp only [haF, Bool.false_eq_true, ite_false] at hr'; dsimp only [SafeState.decRoot] at hr'; rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
      | null | scalar _ | weak _ => rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
    · intro e he _
      unfold stepReleaseHeap at he
      cases v with
      | ptr p =>
        dsimp only at he; unfold execDropRoot at he; dsimp only at he
        by_cases ha : (st.heap.decRoot p).isArc p = true
        · simp only [ha, ite_true] at he
          exact (cascadeRelease_mono_props (st.heap.decRoot p) [p]).2.2.2.2.2 e he
        · simp only [ha] at he; exact he
      | null | scalar _ | weak _ => exact he
  | @fieldStorePtr _ _ recv val slot mode ann u yv _ hblk hinst hop hrecv hval =>
    have hno := hno_esc_inst _ _ hblk hinst rfl
    unfold CoreFunction.instMayEscape at hno; rw [hop] at hno; dsimp only at hno
    have hno_val : fn.opInAliases root val = false := by
      cases h : fn.opInAliases root val <;> simp [h] at hno ⊢
    have hyv_ne : yv ≠ .ptr o := fun hv =>
      uniqueAt_eval_ne_of_not_alias hroot_can ⟨hgam, hext0, hreg_o, hm1, hother⟩
        (hop_lt_inst _ _ val hblk hinst (by rw [hop]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))) hno_val (hv ▸ hval)
    have hyv_heap_ne : yv.toHeapVal ≠ Val.ptr o := by
      cases yv with
      | ptr v => intro h; exact hyv_ne (congrArg CoreVal.ptr (Val.ptr.inj h))
      | null | scalar _ | weak _ => intro h; cases h
    have hm' : stepFieldStoreMult fn st.ownedMult val mode root = 1 := by
      unfold stepFieldStoreMult
      cases mode with
      | copy => exact hm1
      | move =>
        cases val with
        | reg r =>
          unfold CoreFunction.opInAliases CoreFunction.isCopyAliasOf at hno_val; rw [hroot_can] at hno_val
          have hne : fn.stripCopyAliases r ≠ root := beq_eq_false_iff_ne.mp hno_val
          dsimp only; split <;> simp [decMult, hne.symm, hm1]
        | _ => exact hm1
    have h1_rec : ∀ s1 : SafeState,
        (∀ x r1, s1.heap x = some r1 → ∃ r, st.heap.heap x = some r ∧ r1.ty = r.ty ∧ r1.immortal = r.immortal ∧ r1.hasWeak = r.hasWeak) →
        (∀ e, e ∈ (s1.G_heap TG).edges → e ∈ (st.heap.G_heap TG).edges) →
        ∀ zOld pol,
        let sf := micro5_witnessBarrier TG (micro4_releaseOld TG (micro3_overwrite s1 u slot yv.toHeapVal) zOld) u yv.toHeapVal pol
        (∀ r', sf.heap o = some r' → r'.immortal = false ∧ r'.hasWeak = false) ∧
        (∀ e ∈ (sf.G_heap TG).edges, e.dst = o → e ∈ (st.heap.G_heap TG).edges) := by
      intro s1 hs1_rec hs1_e zOld pol
      have h45 := micro4_5_mono_props (TG := TG) (micro3_overwrite s1 u slot yv.toHeapVal) zOld u yv.toHeapVal pol
      refine ⟨fun r' hr' => ?_, fun e he hdst => ?_⟩
      · obtain ⟨r3, hr3, _, hi3, _, hw3⟩ := h45.2.2.2.2.1 o r' hr'
        unfold micro3_overwrite SafeState.setSlot SafeState.updateObj at hr3
        by_cases hou : o = u
        · subst hou; cases hsu : s1.heap o with
          | none => simp [hsu] at hr3
          | some r1 =>
            simp only [ite_true, hsu, Option.map_some, Option.some.injEq] at hr3; subst hr3
            obtain ⟨r, hr, _, hi1, hw1⟩ := hs1_rec o r1 hsu
            rw [hr0] at hr; cases hr; exact ⟨hi3.trans (hi1.trans himm0), hw3.trans (hw1.trans hwk0)⟩
        · simp only [hou, ite_false] at hr3
          obtain ⟨r, hr, _, hi1, hw1⟩ := hs1_rec o r3 hr3
          rw [hr0] at hr; cases hr; exact ⟨hi3.trans (hi1.trans himm0), hw3.trans (hw1.trans hwk0)⟩
      · have he3 := h45.2.2.2.2.2 e he
        obtain ⟨r3, hr3, hslot3, hval3, hdst3⟩ := SafeState.mem_heapEdges_iff.mp he3
        unfold micro3_overwrite SafeState.setSlot SafeState.updateObj at hr3
        by_cases hsu : e.src = u
        · rw [hsu] at hr3; cases h1u : s1.heap u with
          | none => simp [h1u] at hr3
          | some r1 =>
            simp only [ite_true, h1u, Option.map_some, Option.some.injEq] at hr3; subst hr3
            by_cases hsl : e.slot = slot
            · rw [hsl] at hval3; simp only [ite_true, Option.some.injEq] at hval3
              exact absurd (hval3.trans (congrArg Val.ptr hdst)) hyv_heap_ne
            · simp only [hsl, ite_false] at hval3
              exact hs1_e e (SafeState.mem_heapEdges_iff.mpr ⟨r1, hsu.symm ▸ h1u, hslot3, hval3, hdst3⟩)
        · simp only [hsu, ite_false] at hr3
          exact hs1_e e (SafeState.mem_heapEdges_iff.mpr ⟨r3, hr3, hslot3, hval3, hdst3⟩)
    refine finish hext0 hreg_o hm' hother ?_ ?_
    · cases mode with
      | copy =>
        refine (h1_rec (micro1_copy st.heap yv.toHeapVal) ?_ ?_ _ _).1
        · intro x r1 hr1; unfold micro1_copy at hr1
          cases hv : yv.toHeapVal with
          | ptr v =>
            rw [hv] at hr1; dsimp only at hr1; cases hst_v : st.heap.heap v with
            | none => rw [hst_v] at hr1; exact ⟨r1, hr1, rfl, rfl, rfl⟩
            | some rv =>
              rw [hst_v] at hr1; dsimp only at hr1
              cases hi : rv.immortal with
              | true => rw [hi] at hr1; simp only [ite_true] at hr1; exact ⟨r1, hr1, rfl, rfl, rfl⟩
              | false =>
                rw [hi] at hr1; simp only [Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj] at hr1
                by_cases hxv : x = v
                · subst hxv; simp only [ite_true, hst_v, Option.map_some, Option.some.injEq] at hr1; subst hr1; exact ⟨rv, hst_v, rfl, rfl, rfl⟩
                · simp only [hxv, ite_false] at hr1; exact ⟨r1, hr1, rfl, rfl, rfl⟩
          | null | scalar => rw [hv] at hr1; exact ⟨r1, hr1, rfl, rfl, rfl⟩
        · intro e he; unfold micro1_copy at he
          cases hv : yv.toHeapVal with
          | ptr v =>
            rw [hv] at he; dsimp only at he; cases hst_v : st.heap.heap v with
            | none => rw [hst_v] at he; exact he
            | some rv =>
              rw [hst_v] at he; dsimp only at he
              cases hi : rv.immortal with
              | true => rw [hi] at he; exact he
              | false => rw [hi] at he; simp only [Bool.false_eq_true, ite_false] at he; exact (SafeState.setRc_G_heap_edges TG st.heap v (rv.rc + 1) e).mp he
          | null | scalar => rw [hv] at he; exact he
      | move =>
        exact (h1_rec (micro1_move st.heap yv.toHeapVal)
          (fun x r1 hr1 => ⟨r1, by unfold micro1_move at hr1; cases hv : yv.toHeapVal <;> rw [hv] at hr1 <;> exact hr1, rfl, rfl, rfl⟩)
          (fun e he => by unfold micro1_move at he; cases hv : yv.toHeapVal <;> rw [hv] at he <;> exact he) _ _).1
    · cases mode with
      | copy =>
        refine (h1_rec (micro1_copy st.heap yv.toHeapVal) ?_ ?_ _ _).2
        · intro x r1 hr1; unfold micro1_copy at hr1
          cases hv : yv.toHeapVal with
          | ptr v =>
            rw [hv] at hr1; dsimp only at hr1; cases hst_v : st.heap.heap v with
            | none => rw [hst_v] at hr1; exact ⟨r1, hr1, rfl, rfl, rfl⟩
            | some rv =>
              rw [hst_v] at hr1; dsimp only at hr1
              cases hi : rv.immortal with
              | true => rw [hi] at hr1; simp only [ite_true] at hr1; exact ⟨r1, hr1, rfl, rfl, rfl⟩
              | false =>
                rw [hi] at hr1; simp only [Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj] at hr1
                by_cases hxv : x = v
                · subst hxv; simp only [ite_true, hst_v, Option.map_some, Option.some.injEq] at hr1; subst hr1; exact ⟨rv, hst_v, rfl, rfl, rfl⟩
                · simp only [hxv, ite_false] at hr1; exact ⟨r1, hr1, rfl, rfl, rfl⟩
          | null | scalar => rw [hv] at hr1; exact ⟨r1, hr1, rfl, rfl, rfl⟩
        · intro e he; unfold micro1_copy at he
          cases hv : yv.toHeapVal with
          | ptr v =>
            rw [hv] at he; dsimp only at he; cases hst_v : st.heap.heap v with
            | none => rw [hst_v] at he; exact he
            | some rv =>
              rw [hst_v] at he; dsimp only at he
              cases hi : rv.immortal with
              | true => rw [hi] at he; exact he
              | false => rw [hi] at he; simp only [Bool.false_eq_true, ite_false] at he; exact (SafeState.setRc_G_heap_edges TG st.heap v (rv.rc + 1) e).mp he
          | null | scalar => rw [hv] at he; exact he
      | move =>
        exact (h1_rec (micro1_move st.heap yv.toHeapVal)
          (fun x r1 hr1 => ⟨r1, by unfold micro1_move at hr1; cases hv : yv.toHeapVal <;> rw [hv] at hr1 <;> exact hr1, rfl, rfl, rfl⟩)
          (fun e he => by unfold micro1_move at he; cases hv : yv.toHeapVal <;> rw [hv] at he <;> exact he) _ _).2
  | @fieldStoreNull _ _ recv val slot mode ann yv _ hblk hinst hop _ _ =>
    have hno := hno_esc_inst _ _ hblk hinst rfl
    unfold CoreFunction.instMayEscape at hno; rw [hop] at hno; dsimp only at hno
    have hno_val : fn.opInAliases root val = false := by
      cases h : fn.opInAliases root val <;> simp [h] at hno ⊢
    have hm' : stepFieldStoreMult fn st.ownedMult val mode root = 1 := by
      unfold stepFieldStoreMult
      cases mode with
      | copy => exact hm1
      | move =>
        cases val with
        | reg r =>
          unfold CoreFunction.opInAliases CoreFunction.isCopyAliasOf at hno_val; rw [hroot_can] at hno_val
          have hne : fn.stripCopyAliases r ≠ root := beq_eq_false_iff_ne.mp hno_val
          dsimp only; split <;> simp [decMult, hne.symm, hm1]
        | _ => exact hm1
    refine finish hext0 hreg_o hm' hother ?_ ?_
    · intro r' hr'
      unfold stepFieldStoreNullHeap at hr'
      cases mode with
      | copy => rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
      | move =>
        dsimp only at hr'; unfold execStoreMoveNullOrOOB at hr'
        cases hv : yv.toHeapVal with
        | ptr v =>
          rw [hv] at hr'; dsimp only at hr'
          by_cases ha : (st.heap.decRoot v).isArc v = true
          · simp only [ha, ite_true] at hr'
            obtain ⟨r1, hr1, _, hi1, _, hw1⟩ := (cascadeRelease_mono_props (st.heap.decRoot v) [v]).2.2.2.2.1 o r' hr'
            dsimp only [SafeState.decRoot] at hr1; rw [hr0] at hr1; cases hr1; exact ⟨hi1.trans himm0, hw1.trans hwk0⟩
          · have haF := Bool.eq_false_iff.mpr ha; simp only [haF, Bool.false_eq_true, ite_false] at hr'; dsimp only [SafeState.decRoot] at hr'; rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
        | null | scalar => rw [hv] at hr'; dsimp only at hr'; rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
    · intro e he _
      unfold stepFieldStoreNullHeap at he
      cases mode with
      | copy => exact he
      | move =>
        dsimp only at he; unfold execStoreMoveNullOrOOB at he
        cases hv : yv.toHeapVal with
        | ptr v =>
          rw [hv] at he; dsimp only at he
          by_cases ha : (st.heap.decRoot v).isArc v = true
          · simp only [ha, ite_true] at he
            exact (cascadeRelease_mono_props (st.heap.decRoot v) [v]).2.2.2.2.2 e he
          · simp only [ha] at he; exact he
        | null | scalar => rw [hv] at he; exact he
  | @fieldLoadPtr _ inst dst recv slot u ru hv _ hblk hinst hop hdst _ hu hsl =>
    have hdst_ne : dst ≠ root := fun h => hno_redef_inst _ _ hblk hinst (h ▸ hdst)
    -- `hv ≠ Val.ptr o` because `inDeg (st.heap.G_heap TG) o = 0`!
    have hslot_mem : slot ∈ TG.strongSlots ru.ty := (hinv.wf.slots_dom u ru hu slot).mp (by simp [hsl])
    have hv_ne : hv ≠ Val.ptr o := by
      intro heq; subst heq
      have hedge : ⟨u, slot, o⟩ ∈ (st.heap.G_heap TG).edges :=
        SafeState.mem_heapEdges_iff.mpr ⟨ru, hu, hslot_mem, hsl, hlive0⟩
      have hpos : 0 < inDeg (st.heap.G_heap TG) o := (inDeg_pos_iff (st.heap.G_heap TG) o).mpr ⟨⟨u, slot, o⟩, hedge, rfl⟩
      omega
    have hcv_ne : valToCoreVal hv ≠ .ptr o := by
      cases hv with
      | ptr v => intro h; exact hv_ne (congrArg Val.ptr (CoreVal.ptr.inj h))
      | null | scalar => intro h; cases h
    have hm' : (if inst.dstTy.isStrongPtr then setMult st.ownedMult dst 1 else setMult st.ownedMult dst 0) root = 1 := by
      split <;> simp [setMult, hdst_ne.symm, hm1]
    refine finish hext0 (by simp [setReg, hdst_ne.symm, hreg_o]) hm' ?_ ?_ ?_
    · intro r hr hne
      by_cases hrd : r = dst
      · subst hrd; simp [setReg, hcv_ne]
      · simp [setReg, hrd]; exact hother r hr hne
    · intro r' hr'
      unfold stepFieldLoadHeap at hr'
      cases hv with
      | ptr v =>
        dsimp only at hr'; unfold execAddRoot at hr'; dsimp only at hr'
        cases h : st.heap.heap v with
        | none => rw [h] at hr'; dsimp only [SafeState.incRoot] at hr'; rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
        | some rv =>
          rw [h] at hr'; dsimp only at hr'
          cases hi : rv.immortal with
          | true => rw [hi] at hr'; simp only [ite_true, SafeState.incRoot] at hr'; rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
          | false =>
            rw [hi] at hr'; simp only [Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj, SafeState.incRoot] at hr'
            by_cases hov : o = v
            · subst hov; exact absurd rfl hv_ne
            · simp only [hov, ite_false] at hr'; rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
      | null | scalar => rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
    · intro e he _
      unfold stepFieldLoadHeap at he
      cases hv with
      | ptr v =>
        dsimp only at he; unfold execAddRoot at he; dsimp only at he
        cases h : st.heap.heap v with
        | none => rw [h] at he; exact he
        | some rv =>
          rw [h] at he; dsimp only at he
          cases hi : rv.immortal with
          | true => rw [hi] at he; exact he
          | false => rw [hi] at he; simp only [Bool.false_eq_true, ite_false] at he; exact (SafeState.setRc_G_heap_edges TG (st.heap.incRoot v) v (rv.rc + 1) e).mp he
      | null | scalar => exact he
  | @fieldLoadNull _ inst dst recv slot _ hblk hinst _ hdst _ =>
    have hdst_ne : dst ≠ root := fun h => hno_redef_inst _ _ hblk hinst (h ▸ hdst)
    have hm' : (if inst.dstTy.isStrongPtr then setMult st.ownedMult dst 1 else setMult st.ownedMult dst 0) root = 1 := by
      split <;> simp [setMult, hdst_ne.symm, hm1]
    refine finish hext0 (by simp [setReg, hdst_ne.symm, hreg_o]) hm' ?_
      (fun r' hr' => by rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩) (fun _ h _ => h)
    intro r hr hne
    by_cases hrd : r = dst
    · subst hrd; simp [setReg]
    · simp [setReg, hrd]; exact hother r hr hne
  | @borrowFieldLoadPtr _ inst dst recv slot u ru hv _ hblk hinst _ hdst _ hu hsl =>
    have hdst_ne : dst ≠ root := fun h => hno_redef_inst _ _ hblk hinst (h ▸ hdst)
    have hslot_mem : slot ∈ TG.strongSlots ru.ty := (hinv.wf.slots_dom u ru hu slot).mp (by simp [hsl])
    have hv_ne : hv ≠ Val.ptr o := by
      intro heq; subst heq
      have hedge : ⟨u, slot, o⟩ ∈ (st.heap.G_heap TG).edges :=
        SafeState.mem_heapEdges_iff.mpr ⟨ru, hu, hslot_mem, hsl, hlive0⟩
      have hpos : 0 < inDeg (st.heap.G_heap TG) o := (inDeg_pos_iff (st.heap.G_heap TG) o).mpr ⟨⟨u, slot, o⟩, hedge, rfl⟩
      omega
    have hcv_ne : valToCoreVal hv ≠ .ptr o := by
      cases hv with
      | ptr v => intro h; exact hv_ne (congrArg Val.ptr (CoreVal.ptr.inj h))
      | null | scalar => intro h; cases h
    refine finish hext0 (by simp [setReg, hdst_ne.symm, hreg_o]) (by simp [setMult, hdst_ne.symm, hm1]) ?_
      (fun r' hr' => by rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩) (fun _ h _ => h)
    intro r hr hne
    by_cases hrd : r = dst
    · subst hrd; simp [setReg, hcv_ne]
    · simp [setReg, hrd]; exact hother r hr hne
  | @borrowFieldLoadNull _ inst dst recv slot _ hblk hinst _ hdst _ =>
    have hdst_ne : dst ≠ root := fun h => hno_redef_inst _ _ hblk hinst (h ▸ hdst)
    refine finish hext0 (by simp [setReg, hdst_ne.symm, hreg_o]) (by simp [setMult, hdst_ne.symm, hm1]) ?_
      (fun r' hr' => by rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩) (fun _ h _ => h)
    intro r hr hne
    by_cases hrd : r = dst
    · subst hrd; simp [setReg]
    · simp [setReg, hrd]; exact hother r hr hne
  | @clearSlotPtr _ _ recv slot u _ _ _ _ _ =>
    refine finish hext0 hreg_o hm1 hother ?_ ?_
    · intro r' hr'
      unfold execClearSlot execStoreCopy micro1_copy at hr'; dsimp only at hr'
      have h45 := micro4_5_mono_props (TG := TG) (micro3_overwrite st.heap u slot Val.null) (micro2_loadOld st.heap u slot) u Val.null .elide
      obtain ⟨r3, hr3, _, hi3, _, hw3⟩ := h45.2.2.2.2.1 o r' hr'
      unfold micro3_overwrite SafeState.setSlot SafeState.updateObj at hr3
      by_cases hou : o = u
      · subst hou; simp only [ite_true, hr0, Option.map_some, Option.some.injEq] at hr3; subst hr3
        exact ⟨hi3.trans himm0, hw3.trans hwk0⟩
      · simp only [hou, ite_false] at hr3; rw [hr0] at hr3; cases hr3; exact ⟨hi3.trans himm0, hw3.trans hwk0⟩
    · intro e he _
      unfold execClearSlot execStoreCopy micro1_copy at he; dsimp only at he
      have h45 := micro4_5_mono_props (TG := TG) (micro3_overwrite st.heap u slot Val.null) (micro2_loadOld st.heap u slot) u Val.null .elide
      have he3 := h45.2.2.2.2.2 e he
      obtain ⟨r3, hr3, hslot3, hval3, hdst3⟩ := SafeState.mem_heapEdges_iff.mp he3
      unfold micro3_overwrite SafeState.setSlot SafeState.updateObj at hr3
      by_cases hsu : e.src = u
      · rw [hsu] at hr3; cases h1u : st.heap.heap u with
        | none => simp [h1u] at hr3
        | some r1 =>
          simp only [ite_true, h1u, Option.map_some, Option.some.injEq] at hr3; subst hr3
          by_cases hsl : e.slot = slot
          · rw [hsl] at hval3; simp at hval3
          · simp only [hsl, ite_false] at hval3
            exact SafeState.mem_heapEdges_iff.mpr ⟨r1, hsu.symm ▸ h1u, hslot3, hval3, hdst3⟩
      · simp only [hsu, ite_false] at hr3
        exact SafeState.mem_heapEdges_iff.mpr ⟨r3, hr3, hslot3, hval3, hdst3⟩
  | clearSlotNull _ _ _ _ _ =>
    exact ⟨hgam, hext0, hreg_o, hm1, hother⟩
  | @weakDowngradePtr _ _ dst src p wt _ hblk hinst hop hdst _ hev _ hfw =>
    have hdst_ne : dst ≠ root := fun h => hno_redef_inst _ _ hblk hinst (h ▸ hdst)
    have hno := hno_esc_inst _ _ hblk hinst rfl
    unfold CoreFunction.instMayEscape at hno; rw [hop] at hno; dsimp only at hno
    have hp_ne : p ≠ o := fun hp =>
      uniqueAt_eval_ne_of_not_alias hroot_can ⟨hgam, hext0, hreg_o, hm1, hother⟩
        (hop_lt_inst _ _ src hblk hinst (by rw [hop]; exact List.mem_cons_self ..)) hno (hp ▸ hev)
    refine finish hext0 (by simp [setReg, hdst_ne.symm, hreg_o]) (by simp [setMult, hdst_ne.symm, hm1]) ?_ ?_ ?_
    · intro r hr hne
      by_cases hrd : r = dst
      · subst hrd; simp [setReg]
      · simp [setReg, hrd]; exact hother r hr hne
    · intro r' hr'
      have heq_w : (execWeakDowngradeCore st.heap p st.nextWeak hfw wt st.weakTys st.nextWeak).1 =
          execWeakDowngrade st.heap p st.nextWeak hfw := by
        unfold execWeakDowngradeCore; split <;> rfl
      rw [heq_w] at hr'
      unfold execWeakDowngrade at hr'
      split at hr'
      · rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
      · simp only [SafeState.updateObj, hp_ne.symm, ite_false] at hr'
        rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
    · intro e he _
      have heq_w : (execWeakDowngradeCore st.heap p st.nextWeak hfw wt st.weakTys st.nextWeak).1 =
          execWeakDowngrade st.heap p st.nextWeak hfw := by
        unfold execWeakDowngradeCore; split <;> rfl
      rw [heq_w] at he
      unfold execWeakDowngrade at he
      split at he
      · exact he
      · obtain ⟨r', hr', hslot, hval, hdst'⟩ := SafeState.mem_heapEdges_iff.mp he
        simp only [SafeState.updateObj] at hr'
        by_cases hs : e.src = p
        · rw [hs] at hr'; cases hsp : st.heap.heap p with
          | none => simp [hsp] at hr'
          | some rp => simp only [ite_true, hsp, Option.map_some, Option.some.injEq] at hr'; subst hr'; exact SafeState.mem_heapEdges_iff.mpr ⟨rp, hs.symm ▸ hsp, hslot, hval, hdst'⟩
        · simp only [hs, ite_false] at hr'; exact SafeState.mem_heapEdges_iff.mpr ⟨r', hr', hslot, hval, hdst'⟩
  | @weakUpgrade _ inst dst wh cb _ hblk hinst _ hdst _ =>
    have hdst_ne : dst ≠ root := fun h => hno_redef_inst _ _ hblk hinst (h ▸ hdst)
    -- `stepWeakUpgradeVal st.heap cb ≠ .ptr o` because `r0.hasWeak = false` + `WeakFlagFwd`!
    have hcb_ne : ∀ wr, st.heap.weakCB cb = some wr → wr.target ≠ some o := by
      intro wr hcb htar
      have hT := hinv.weak_flag cb wr o r0 hcb htar hr0
      rw [hwk0] at hT; cases hT
    have hup_ne : stepWeakUpgradeVal st.heap cb ≠ .ptr o := by
      unfold stepWeakUpgradeVal
      cases hcb : st.heap.weakCB cb with
      | none => simp
      | some wr =>
        cases wr with
        | mk target wc =>
          cases target with
          | none => simp
          | some p =>
            intro hpo; exact hcb_ne ⟨some p, wc⟩ hcb (congrArg some (CoreVal.ptr.inj hpo))
    have hm' : (if inst.dstTy.isStrongPtr then setMult st.ownedMult dst 1 else setMult st.ownedMult dst 0) root = 1 := by
      split <;> simp [setMult, hdst_ne.symm, hm1]
    refine finish hext0 (by simp [setReg, hdst_ne.symm, hreg_o]) hm' ?_ ?_ ?_
    · intro r hr hne
      by_cases hrd : r = dst
      · subst hrd; simp [setReg, hup_ne]
      · simp [setReg, hrd]; exact hother r hr hne
    · intro r' hr'
      unfold execWeakUpgrade at hr'
      cases hcb : st.heap.weakCB cb with
      | none => rw [hcb] at hr'; rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
      | some wr =>
        rw [hcb] at hr'; dsimp only at hr'
        cases wr with
        | mk target wc =>
          cases target with
          | none => rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
          | some p =>
            dsimp only at hr'; unfold execAddRoot at hr'; dsimp only at hr'
            have hne_po : o ≠ p := fun h => hcb_ne ⟨some p, wc⟩ hcb (congrArg some h.symm)
            cases hp : st.heap.heap p with
            | none => rw [hp] at hr'; dsimp only [SafeState.incRoot] at hr'; rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
            | some rp =>
              rw [hp] at hr'; dsimp only at hr'
              cases hi : rp.immortal with
              | true => rw [hi] at hr'; simp only [ite_true, SafeState.incRoot] at hr'; rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
              | false =>
                rw [hi] at hr'; simp only [Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj, SafeState.incRoot, hne_po, ite_false] at hr'
                rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
    · intro e he _
      unfold execWeakUpgrade at he
      cases hcb : st.heap.weakCB cb with
      | none => rw [hcb] at he; exact he
      | some wr =>
        rw [hcb] at he; dsimp only at he
        cases wr with
        | mk target wc =>
          cases target with
          | none => exact he
          | some p =>
            dsimp only at he; unfold execAddRoot at he; dsimp only at he
            cases hp : st.heap.heap p with
            | none => rw [hp] at he; exact he
            | some rp =>
              rw [hp] at he; dsimp only at he
              cases hi : rp.immortal with
              | true => rw [hi] at he; exact he
              | false => rw [hi] at he; simp only [Bool.false_eq_true, ite_false] at he; exact (SafeState.setRc_G_heap_edges TG (st.heap.incRoot p) p (rp.rc + 1) e).mp he
  | @weakRelease _ _ wh cb _ _ _ _ _ =>
    refine finish hext0 hreg_o hm1 hother ?_ ?_
    · intro r' hr'
      unfold execWeakRelease at hr'
      split at hr'
      · rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
      · next wr _ =>
        by_cases hgt : wr.weakCount > 1
        · simp only [hgt, ite_true] at hr'; rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
        · simp only [hgt, ite_false] at hr'
          cases htar : wr.target with
          | none => rw [htar] at hr'; rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
          | some p =>
            rw [htar] at hr'; simp only [SafeState.updateObj] at hr'
            by_cases hop' : o = p
            · subst hop'; simp only [ite_true, hr0, Option.map_some, Option.some.injEq] at hr'; subst hr'; exact ⟨himm0, rfl⟩
            · simp only [hop', ite_false] at hr'; rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩
    · intro e he _
      unfold execWeakRelease at he
      split at he
      · exact he
      · next wr _ =>
        by_cases hgt : wr.weakCount > 1
        · simp only [hgt, ite_true] at he; exact he
        · simp only [hgt, ite_false] at he
          cases htar : wr.target with
          | none => rw [htar] at he; exact he
          | some p =>
            rw [htar] at he
            obtain ⟨r', hr', hslot, hval, hdst'⟩ := SafeState.mem_heapEdges_iff.mp he
            simp only [SafeState.updateObj] at hr'
            by_cases hs : e.src = p
            · rw [hs] at hr'; cases hsp : st.heap.heap p with
              | none => simp [hsp] at hr'
              | some rp => simp only [ite_true, hsp, Option.map_some, Option.some.injEq] at hr'; subst hr'; exact SafeState.mem_heapEdges_iff.mpr ⟨rp, hs.symm ▸ hsp, hslot, hval, hdst'⟩
            · simp only [hs, ite_false] at hr'; exact SafeState.mem_heapEdges_iff.mpr ⟨r', hr', hslot, hval, hdst'⟩
  | @scalarOp _ _ dst bop lhs rhs a b _ hblk hinst _ hdst _ _ =>
    have hdst_ne : dst ≠ root := fun h => hno_redef_inst _ _ hblk hinst (h ▸ hdst)
    refine finish hext0 (by simp [setReg, hdst_ne.symm, hreg_o]) (by simp [setMult, hdst_ne.symm, hm1]) ?_
      (fun r' hr' => by rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩) (fun _ h _ => h)
    intro r hr hne
    by_cases hrd : r = dst
    · subst hrd; simp [setReg]
    · simp [setReg, hrd]; exact hother r hr hne
  | @zeroInit _ _ dst _ hblk hinst _ hdst =>
    have hdst_ne : dst ≠ root := fun h => hno_redef_inst _ _ hblk hinst (h ▸ hdst)
    refine finish hext0 (by simp [setReg, hdst_ne.symm, hreg_o]) (by simp [setMult, hdst_ne.symm, hm1]) ?_
      (fun r' hr' => by rw [hr0] at hr'; cases hr'; exact ⟨himm0, hwk0⟩) (fun _ h _ => h)
    intro r hr hne
    by_cases hrd : r = dst
    · subst hrd; simp [setReg]
    · simp [setReg, hrd]; exact hother r hr hne
  | @call _ inst fid args abi argVals heap' rv wT' nO' nW' _ hblk hinst hop hargsLen hargsEval hor =>
    have hno := hno_esc_inst _ _ hblk hinst rfl
    unfold CoreFunction.instMayEscape at hno; rw [hop] at hno; dsimp only at hno
    -- Extract non-escape conditions on every arg holding `.ptr o`!
    have harg_safe : ∀ i arg, argVals[i]? = some arg → arg = .ptr o →
        abi.paramOwnership[i]? = some .borrowed ∧
        (abi.argumentAccess[i]? = some .none ∨ abi.argumentAccess[i]? = some .read ∨
         abi.argumentAccess[i]? = some .write ∨ abi.argumentAccess[i]? = some .readWrite) ∧
        abi.returnOwnership ≠ .borrowed none ∧ abi.returnOwnership ≠ .borrowed (some i) := by
      intro i arg havi hpo; subst hpo
      have hi_lt : i < args.length := by
        cases hc : decide (i < args.length) with
        | true => exact of_decide_eq_true hc
        | false =>
          have hge : argVals.length ≤ i := by have := of_decide_eq_false hc; omega
          rw [List.getElem?_eq_none hge] at havi; cases havi
      have hevi := hargsEval i hi_lt
      rw [havi] at hevi
      cases ha : args[i]? with
      | none => rw [ha] at hevi; cases hevi
      | some a =>
        rw [ha] at hevi; simp only [Option.bind_some] at hevi
        have hhit : fn.opInAliases root a = true := by
          cases h : fn.opInAliases root a with
          | true => rfl
          | false =>
            exact absurd hevi (uniqueAt_eval_ne_of_not_alias hroot_can ⟨hgam, hext0, hreg_o, hm1, hother⟩
              (hop_lt_inst _ _ a hblk hinst (by rw [hop]; exact List.mem_of_getElem? ha)) h)
        have hnot_i : (match args[i]? with
          | none => false
          | some arg =>
            if !fn.opInAliases root arg then false
            else
              let retBorrowAlias := match abi.returnOwnership with
                | .borrowed none => true | .borrowed (some k) => k == i | _ => false
              if retBorrowAlias then true
              else match abi.paramOwnership[i]?, abi.argumentAccess[i]? with
                | some .borrowed, some .none => false
                | some .borrowed, some .read => false
                | some .borrowed, some .write => !allowWrite
                | some .borrowed, some .readWrite => !allowWrite
                | _, _ => true) = false := by
          cases hf : (match args[i]? with
            | none => false
            | some arg =>
              if !fn.opInAliases root arg then false
              else
                let retBorrowAlias := match abi.returnOwnership with
                  | .borrowed none => true | .borrowed (some k) => k == i | _ => false
                if retBorrowAlias then true
                else match abi.paramOwnership[i]?, abi.argumentAccess[i]? with
                  | some .borrowed, some .none => false
                  | some .borrowed, some .read => false
                  | some .borrowed, some .write => !allowWrite
                  | some .borrowed, some .readWrite => !allowWrite
                  | _, _ => true) with
          | false => rfl
          | true =>
            have hany : (List.range args.length).any (fun j => match args[j]? with
              | none => false
              | some arg =>
                if !fn.opInAliases root arg then false
                else
                  let retBorrowAlias := match abi.returnOwnership with
                    | .borrowed none => true | .borrowed (some k) => k == j | _ => false
                  if retBorrowAlias then true
                  else match abi.paramOwnership[j]?, abi.argumentAccess[j]? with
                    | some .borrowed, some .none => false
                    | some .borrowed, some .read => false
                    | some .borrowed, some .write => !allowWrite
                    | some .borrowed, some .readWrite => !allowWrite
                    | _, _ => true) = true := List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi_lt, hf⟩
            exact Bool.noConfusion (hany.symm.trans hno)
        rw [ha] at hnot_i; dsimp only at hnot_i
        rw [hhit] at hnot_i; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hnot_i
        have hret_no : abi.returnOwnership ≠ .borrowed none ∧ abi.returnOwnership ≠ .borrowed (some i) := by
          constructor
          · intro h; simp only [h, ite_true] at hnot_i; cases hnot_i
          · intro h; simp only [h, beq_self_eq_true, ite_true] at hnot_i; cases hnot_i
        have hret_f : (match abi.returnOwnership with | .borrowed none => true | .borrowed (some k) => k == i | _ => false) = false := by
          cases hro : abi.returnOwnership with
          | owned | fresh => rfl
          | borrowed kOpt =>
            cases kOpt with
            | none => exact absurd hro hret_no.1
            | some k => exact beq_eq_false_iff_ne.mpr (fun hk => hret_no.2 (hk ▸ hro))
        rw [hret_f] at hnot_i; simp only [Bool.false_eq_true, ite_false] at hnot_i
        cases hp : abi.paramOwnership[i]? with
        | none => rw [hp] at hnot_i; cases hnot_i
        | some po =>
          rw [hp] at hnot_i
          cases hac : abi.argumentAccess[i]? with
          | none => rw [hac] at hnot_i; cases po <;> cases hnot_i
          | some ac =>
            rw [hac] at hnot_i
            cases po with
            | move | moveUnique => cases ac <;> cases hnot_i
            | borrowed =>
              cases ac with
              | none => exact ⟨rfl, Or.inl rfl, hret_no⟩
              | read => exact ⟨rfl, Or.inr (Or.inl rfl), hret_no⟩
              | write => exact ⟨rfl, Or.inr (Or.inr (Or.inl rfl)), hret_no⟩
              | readWrite => exact ⟨rfl, Or.inr (Or.inr (Or.inr rfl)), hret_no⟩
              | capture => cases hnot_i
    have ⟨hgam', hrv_ne⟩ := horacle.non_escape_unique fid argVals abi inst.dstTy st.heap st.extRoots
      st.weakTys st.nextObj st.nextWeak heap' rv wT' nO' nW' hinv.wf hor o hgam hext0 harg_safe
    -- Every moved/moveUnique arg does NOT alias `root` (since any arg aliasing `root` has `paramOwnership = .borrowed`!)
    have hno_move_alias : ∀ (j : Nat) (a : Operand) (ow : ParamOwnership), args[j]? = some a → abi.paramOwnership[j]? = some ow →
        (ow = ParamOwnership.move ∨ ow = ParamOwnership.moveUnique) → fn.opInAliases root a = false := by
      intro j a ow haj howj hmo
      cases hhit : fn.opInAliases root a with
      | false => rfl
      | true =>
        exfalso
        have hj_lt : j < args.length := by
          cases hc : decide (j < args.length) with
          | true => exact of_decide_eq_true hc
          | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hc))] at haj; cases haj
        have hnot_j : (match args[j]? with
          | none => false
          | some arg =>
            if !fn.opInAliases root arg then false
            else
              let retBorrowAlias := match abi.returnOwnership with
                | .borrowed none => true | .borrowed (some k) => k == j | _ => false
              if retBorrowAlias then true
              else match abi.paramOwnership[j]?, abi.argumentAccess[j]? with
                | some .borrowed, some .none => false
                | some .borrowed, some .read => false
                | some .borrowed, some .write => !allowWrite
                | some .borrowed, some .readWrite => !allowWrite
                | _, _ => true) = false := by
          cases hf : (match args[j]? with
            | none => false
            | some arg =>
              if !fn.opInAliases root arg then false
              else
                let retBorrowAlias := match abi.returnOwnership with
                  | .borrowed none => true | .borrowed (some k) => k == j | _ => false
                if retBorrowAlias then true
                else match abi.paramOwnership[j]?, abi.argumentAccess[j]? with
                  | some .borrowed, some .none => false
                  | some .borrowed, some .read => false
                  | some .borrowed, some .write => !allowWrite
                  | some .borrowed, some .readWrite => !allowWrite
                  | _, _ => true) with
          | false => rfl
          | true =>
            have hany : (List.range args.length).any (fun j =>
                match args[j]? with
                | none => false
                | some arg =>
                  if !fn.opInAliases root arg then false
                  else
                    let retBorrowAlias := match abi.returnOwnership with
                      | .borrowed none => true | .borrowed (some k) => k == j | _ => false
                    if retBorrowAlias then true
                    else match abi.paramOwnership[j]?, abi.argumentAccess[j]? with
                      | some .borrowed, some .none => false
                      | some .borrowed, some .read => false
                      | some .borrowed, some .write => !allowWrite
                      | some .borrowed, some .readWrite => !allowWrite
                      | _, _ => true) = true := List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj_lt, hf⟩
            exact Bool.noConfusion (hany.symm.trans hno)
        rw [haj] at hnot_j; dsimp only at hnot_j
        rw [hhit, howj] at hnot_j
        simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hnot_j
        cases hrb : (match abi.returnOwnership with | .borrowed none => true | .borrowed (some k) => k == j | _ => false) with
        | true => rw [hrb] at hnot_j; cases hnot_j
        | false =>
          rw [hrb] at hnot_j; simp only [Bool.false_eq_true, ite_false] at hnot_j
          rcases hmo with rfl | rfl <;> cases abi.argumentAccess[j]? <;> cases hnot_j
    -- Compute `consumeCallArgMults` preserves `ownedMult root`
    have hcm_root : ∀ (as : List Operand) (os : List ParamOwnership) (m : RegId → Nat),
        (∀ (j : Nat) (a : Operand) (ow : ParamOwnership), as[j]? = some a → os[j]? = some ow → (ow = ParamOwnership.move ∨ ow = ParamOwnership.moveUnique) → fn.opInAliases root a = false) →
        consumeCallArgMults fn as os m root = m root := by
      intro as; induction as with
      | nil => intro os m _; cases os <;> rfl
      | cons a restA iha =>
        intro os m hna
        cases os with
        | nil => rfl
        | cons ow restO =>
          unfold consumeCallArgMults
          rw [iha restO _ (fun j a' ow' ha' how' hmo => hna (j + 1) a' ow' ha' how' hmo)]
          cases ow with
          | borrowed => rfl
          | move =>
            cases a with
            | reg r =>
              have h0 := hna 0 (.reg r) .move rfl rfl (Or.inl rfl)
              unfold CoreFunction.opInAliases CoreFunction.isCopyAliasOf at h0; rw [hroot_can] at h0
              have hne : fn.stripCopyAliases r ≠ root := beq_eq_false_iff_ne.mp h0
              dsimp only; split <;> simp [decMult, hne.symm]
            | _ => rfl
          | moveUnique =>
            cases a with
            | reg r =>
              have h0 := hna 0 (.reg r) .moveUnique rfl rfl (Or.inr rfl)
              unfold CoreFunction.opInAliases CoreFunction.isCopyAliasOf at h0; rw [hroot_can] at h0
              have hne : fn.stripCopyAliases r ≠ root := beq_eq_false_iff_ne.mp h0
              dsimp only; split <;> simp [decMult, hne.symm]
            | _ => rfl
    have hreg_o' : stepCallRegs st.regs inst.dst rv root = some (.ptr o) := by
      unfold stepCallRegs
      cases hd : inst.dst with
      | none => exact hreg_o
      | some dst =>
        have hne : dst ≠ root := fun h => hno_redef_inst _ _ hblk hinst (h ▸ hd)
        simp [setReg, hne.symm, hreg_o]
    have hm' : stepCallMult fn st.ownedMult args abi inst.dst inst.dstTy root = 1 := by
      unfold stepCallMult
      cases hd : inst.dst with
      | none => exact (hcm_root args abi.paramOwnership st.ownedMult hno_move_alias).trans hm1
      | some dst =>
        have hne : dst ≠ root := fun h => hno_redef_inst _ _ hblk hinst (h ▸ hd)
        simp only [setMult, beq_eq_false_iff_ne.mpr hne.symm, Bool.false_eq_true, ite_false]
        exact (hcm_root args abi.paramOwnership st.ownedMult hno_move_alias).trans hm1
    refine ⟨hgam', hext0, hreg_o', hm', fun r hr hne => ?_⟩
    unfold stepCallRegs
    cases hd : inst.dst with
    | none => exact hother r hr hne
    | some dst =>
      by_cases hrd : r = dst
      · subst hrd; simp [setReg, hrv_ne]
      · simp [setReg, hrd]; exact hother r hr hne
  | @jump blk tblk tgt args regs' m' _ hblk hend hterm htarget happly =>
    have hedge : (tgt, args) ∈ fn.blockEdges st.blk := by
      unfold CoreFunction.blockEdges; rw [hblk]; dsimp only; rw [hterm]; exact List.mem_cons_self ..
    have hno_args := hno_esc_branch args hedge ⟨blk, hblk, hend⟩ rfl
    have hargs_lt : ∀ a ∈ args, ∀ r, a = .reg r → r < fn.numRegs := by
      intro a ha r hr; subst hr
      have hd := hty.term_ops_dom st.blk blk hblk (.reg r) (by rw [hterm]; exact ha)
      exact (operandDominatesTerm_to_regDomLoc hreg hblk hd).1
    unfold applyBranchArgs at happly
    by_cases hlen : (tblk.params.length != args.length) = true
    · simp [hlen] at happly
    · simp only [hlen, Bool.false_eq_true, ite_false] at happly
      cases hev : evalOperands st.regs args with
      | none => rw [hev] at happly; cases happly
      | some vals =>
        rw [hev] at happly; simp only [Option.some.injEq] at happly
        have hregs' : (bindBranchParams tblk.params vals st.regs (consumeBranchMults fn tblk.params args st.ownedMult)).1 = regs' :=
          congrArg Prod.fst happly
        have hm' : (bindBranchParams tblk.params vals st.regs (consumeBranchMults fn tblk.params args st.ownedMult)).2 = m' :=
          congrArg Prod.snd happly
        have hvals_ne_aux : ∀ (as : List Operand) (vs : List CoreVal),
            (∀ a ∈ as, fn.opInAliases root a = false) →
            (∀ a ∈ as, ∀ r, a = .reg r → r < fn.numRegs) →
            evalOperands st.regs as = some vs → ∀ v ∈ vs, v ≠ .ptr o := by
          intro as
          induction as with
          | nil => intro vs _ _ hev'; simp [evalOperands] at hev'; subst hev'; intro _ h; cases h
          | cons a restA iha =>
            intro vs hna_a hlt_a hev'
            unfold evalOperands at hev'
            cases ha_ev : evalOperand st.regs a with
            | none => rw [ha_ev] at hev'; cases hev'
            | some v =>
              rw [ha_ev] at hev'
              cases hr_ev : evalOperands st.regs restA with
              | none => rw [hr_ev] at hev'; cases hev'
              | some restV =>
                rw [hr_ev] at hev'; simp only [Option.some.injEq] at hev'; subst hev'
                intro v' hv'
                cases List.mem_cons.mp hv' with
                | inl heq =>
                  subst heq
                  exact fun hv_eq => uniqueAt_eval_ne_of_not_alias hroot_can ⟨hgam, hext0, hreg_o, hm1, hother⟩
                    (hlt_a a (List.mem_cons_self ..)) (hna_a a (List.mem_cons_self ..)) (hv_eq ▸ ha_ev)
                | inr htail =>
                  exact iha restV (fun x hx => hna_a x (List.mem_cons_of_mem a hx))
                    (fun x hx => hlt_a x (List.mem_cons_of_mem a hx)) hr_ev v' htail
        have hvals_ne : ∀ v ∈ vals, v ≠ .ptr o := hvals_ne_aux args vals hno_args hargs_lt hev
        have hcm_root : ∀ (bps : List BlockParam) (as : List Operand) (m : RegId → Nat),
            (∀ a ∈ as, fn.opInAliases root a = false) → consumeBranchMults fn bps as m root = m root := by
          intro bps; induction bps with
          | nil => intro as m _; cases as <;> rfl
          | cons bp restB ihb =>
            intro as m hna
            cases as with
            | nil => rfl
            | cons a restA =>
              unfold consumeBranchMults
              rw [ihb restA _ (fun x hx => hna x (List.mem_cons_of_mem a hx))]
              cases bp.own with
              | move =>
                cases a with
                | reg r =>
                  have h0 := hna (.reg r) (List.mem_cons_self ..)
                  unfold CoreFunction.opInAliases CoreFunction.isCopyAliasOf at h0; rw [hroot_can] at h0
                  have hne : fn.stripCopyAliases r ≠ root := beq_eq_false_iff_ne.mp h0
                  dsimp only; split <;> simp [decMult, hne.symm]
                | _ => rfl
              | _ => rfl
        have hbind_props : ∀ (bps : List BlockParam) (vs : List CoreVal) (rg : RegId → Option CoreVal) (m : RegId → Nat),
            (∀ bp ∈ bps, bp.reg ≠ root) → (∀ v ∈ vs, v ≠ .ptr o) →
            rg root = some (.ptr o) → m root = 1 →
            (∀ r < fn.numRegs, fn.stripCopyAliases r ≠ root → rg r ≠ some (.ptr o)) →
            (bindBranchParams bps vs rg m).1 root = some (.ptr o) ∧
            (bindBranchParams bps vs rg m).2 root = 1 ∧
            (∀ r < fn.numRegs, fn.stripCopyAliases r ≠ root → (bindBranchParams bps vs rg m).1 r ≠ some (.ptr o)) := by
          intro bps; induction bps with
          | nil => intro vs rg m _ _ hr hm ho; cases vs <;> exact ⟨hr, hm, ho⟩
          | cons bp restB ihb =>
            intro vs rg m hnb hnv hr hm ho
            cases vs with
            | nil => exact ⟨hr, hm, ho⟩
            | cons v restV =>
              have hne_bp := hnb bp (List.mem_cons_self ..)
              have hv_ne := hnv v (List.mem_cons_self ..)
              exact ihb restV _ _ (fun x hx => hnb x (List.mem_cons_of_mem bp hx))
                (fun x hx => hnv x (List.mem_cons_of_mem v hx))
                (by simp [setReg, hne_bp.symm, hr])
                (by split <;> simp [setMult, hne_bp.symm, hm])
                (fun r hrl hner => by
                  by_cases hrb : r = bp.reg
                  · subst hrb; simp [setReg, hv_ne]
                  · simp [setReg, hrb]; exact ho r hrl hner)
        have hbp := hbind_props tblk.params vals st.regs (consumeBranchMults fn tblk.params args st.ownedMult)
          (hno_redef_bp tgt tblk htarget) hvals_ne hreg_o
          ((hcm_root tblk.params args st.ownedMult hno_args).trans hm1) hother
        rw [hregs', hm'] at hbp
        exact ⟨hgam, hext0, hbp.1, hbp.2.1, hbp.2.2⟩
  | @condBranch blk tblk cond n tT fT tA fA regs' m' _ hblk hend hterm _ htarget happly =>
    let tgt := if n ≠ 0 then tT else fT
    let args := if n ≠ 0 then tA else fA
    have hedge : (tgt, args) ∈ fn.blockEdges st.blk := by
      unfold CoreFunction.blockEdges; rw [hblk]; dsimp only; rw [hterm]
      by_cases hn : n ≠ 0 <;> simp [tgt, args, hn, CoreFunction.termEdges]
    have hno_args := hno_esc_branch args hedge ⟨blk, hblk, hend⟩ rfl
    have hargs_lt : ∀ a ∈ args, ∀ r, a = .reg r → r < fn.numRegs := by
      intro a ha r hr; subst hr
      have hmem_t : Operand.reg r ∈ CoreFunction.termOperands blk.term := by
        rw [hterm]; unfold CoreFunction.termOperands
        by_cases hn : n ≠ 0
        · have ha' : Operand.reg r ∈ tA := by dsimp only [args] at ha; simp only [eq_true hn, ite_true] at ha; exact ha
          exact List.mem_cons_of_mem _ (List.mem_append_left fA ha')
        · have ha' : Operand.reg r ∈ fA := by dsimp only [args] at ha; simp only [hn, ite_false] at ha; exact ha
          exact List.mem_cons_of_mem _ (List.mem_append_right tA ha')
      have hd := hty.term_ops_dom st.blk blk hblk (.reg r) hmem_t
      exact (operandDominatesTerm_to_regDomLoc hreg hblk hd).1
    change applyBranchArgs fn st.regs st.ownedMult tblk.params args = some (regs', m') at happly
    change fn.blocks[tgt]? = some tblk at htarget
    unfold applyBranchArgs at happly
    by_cases hlen : (tblk.params.length != args.length) = true
    · simp [hlen] at happly
    · simp only [hlen, Bool.false_eq_true, ite_false] at happly
      cases hev : evalOperands st.regs args with
      | none => rw [hev] at happly; cases happly
      | some vals =>
        rw [hev] at happly; simp only [Option.some.injEq] at happly
        have hregs' : (bindBranchParams tblk.params vals st.regs (consumeBranchMults fn tblk.params args st.ownedMult)).1 = regs' :=
          congrArg Prod.fst happly
        have hm' : (bindBranchParams tblk.params vals st.regs (consumeBranchMults fn tblk.params args st.ownedMult)).2 = m' :=
          congrArg Prod.snd happly
        have hvals_ne_aux : ∀ (as : List Operand) (vs : List CoreVal),
            (∀ a ∈ as, fn.opInAliases root a = false) →
            (∀ a ∈ as, ∀ r, a = .reg r → r < fn.numRegs) →
            evalOperands st.regs as = some vs → ∀ v ∈ vs, v ≠ .ptr o := by
          intro as
          induction as with
          | nil => intro vs _ _ hev'; simp [evalOperands] at hev'; subst hev'; intro _ h; cases h
          | cons a restA iha =>
            intro vs hna_a hlt_a hev'
            unfold evalOperands at hev'
            cases ha_ev : evalOperand st.regs a with
            | none => rw [ha_ev] at hev'; cases hev'
            | some v =>
              rw [ha_ev] at hev'
              cases hr_ev : evalOperands st.regs restA with
              | none => rw [hr_ev] at hev'; cases hev'
              | some restV =>
                rw [hr_ev] at hev'; simp only [Option.some.injEq] at hev'; subst hev'
                intro v' hv'
                cases List.mem_cons.mp hv' with
                | inl heq =>
                  subst heq
                  exact fun hv_eq => uniqueAt_eval_ne_of_not_alias hroot_can ⟨hgam, hext0, hreg_o, hm1, hother⟩
                    (hlt_a a (List.mem_cons_self ..)) (hna_a a (List.mem_cons_self ..)) (hv_eq ▸ ha_ev)
                | inr htail =>
                  exact iha restV (fun x hx => hna_a x (List.mem_cons_of_mem a hx))
                    (fun x hx => hlt_a x (List.mem_cons_of_mem a hx)) hr_ev v' htail
        have hvals_ne : ∀ v ∈ vals, v ≠ .ptr o := hvals_ne_aux args vals hno_args hargs_lt hev
        have hcm_root : ∀ (bps : List BlockParam) (as : List Operand) (m : RegId → Nat),
            (∀ a ∈ as, fn.opInAliases root a = false) → consumeBranchMults fn bps as m root = m root := by
          intro bps; induction bps with
          | nil => intro as m _; cases as <;> rfl
          | cons bp restB ihb =>
            intro as m hna
            cases as with
            | nil => rfl
            | cons a restA =>
              unfold consumeBranchMults
              rw [ihb restA _ (fun x hx => hna x (List.mem_cons_of_mem a hx))]
              cases bp.own with
              | move =>
                cases a with
                | reg r =>
                  have h0 := hna (.reg r) (List.mem_cons_self ..)
                  unfold CoreFunction.opInAliases CoreFunction.isCopyAliasOf at h0; rw [hroot_can] at h0
                  have hne : fn.stripCopyAliases r ≠ root := beq_eq_false_iff_ne.mp h0
                  dsimp only; split <;> simp [decMult, hne.symm]
                | _ => rfl
              | _ => rfl
        have hbind_props : ∀ (bps : List BlockParam) (vs : List CoreVal) (rg : RegId → Option CoreVal) (m : RegId → Nat),
            (∀ bp ∈ bps, bp.reg ≠ root) → (∀ v ∈ vs, v ≠ .ptr o) →
            rg root = some (.ptr o) → m root = 1 →
            (∀ r < fn.numRegs, fn.stripCopyAliases r ≠ root → rg r ≠ some (.ptr o)) →
            (bindBranchParams bps vs rg m).1 root = some (.ptr o) ∧
            (bindBranchParams bps vs rg m).2 root = 1 ∧
            (∀ r < fn.numRegs, fn.stripCopyAliases r ≠ root → (bindBranchParams bps vs rg m).1 r ≠ some (.ptr o)) := by
          intro bps; induction bps with
          | nil => intro vs rg m _ _ hr hm ho; cases vs <;> exact ⟨hr, hm, ho⟩
          | cons bp restB ihb =>
            intro vs rg m hnb hnv hr hm ho
            cases vs with
            | nil => exact ⟨hr, hm, ho⟩
            | cons v restV =>
              have hne_bp := hnb bp (List.mem_cons_self ..)
              have hv_ne := hnv v (List.mem_cons_self ..)
              exact ihb restV _ _ (fun x hx => hnb x (List.mem_cons_of_mem bp hx))
                (fun x hx => hnv x (List.mem_cons_of_mem v hx))
                (by simp [setReg, hne_bp.symm, hr])
                (by split <;> simp [setMult, hne_bp.symm, hm])
                (fun r hrl hner => by
                  by_cases hrb : r = bp.reg
                  · subst hrb; simp [setReg, hv_ne]
                  · simp [setReg, hrb]; exact ho r hrl hner)
        have hbp := hbind_props tblk.params vals st.regs (consumeBranchMults fn tblk.params args st.ownedMult)
          (hno_redef_bp tgt tblk htarget) hvals_ne hreg_o
          ((hcm_root tblk.params args st.ownedMult hno_args).trans hm1) hother
        rw [hregs', hm'] at hbp
        exact ⟨hgam, hext0, hbp.1, hbp.2.1, hbp.2.2⟩
  | ret _ _ _ _ _ =>
    exact ⟨hgam, hext0, hreg_o, hm1, hother⟩
  | minorGC U _ =>
    have hm := theorem_2_collectRound_sound U hinv.wf false (fun _ => False)
    refine finish hext0 hreg_o hm1 hother ?_ ?_
    · intro r' hr'
      have hlive' : o ∈ (minorGC TG U st.heap).1.liveIds := ((minorGC TG U st.heap).1.heap_dom o).mp (by rw [hr']; rfl)
      obtain ⟨r1, hr1, _, hi1, _, hw1⟩ := hm.surv_pres o hlive' r' hr'
      rw [hr0] at hr1; cases hr1; exact ⟨hi1.trans himm0, hw1.trans hwk0⟩
    · intro e he _
      exact hm.sub.2 e he
  | majorGC U _ =>
    have hm := theorem_2_majorGC_sound U hinv.wf
    refine finish hext0 hreg_o hm1 hother ?_ ?_
    · intro r' hr'
      have hlive' : o ∈ (majorGC TG U st.heap).1.liveIds := ((majorGC TG U st.heap).1.heap_dom o).mp (by rw [hr']; rfl)
      obtain ⟨r1, hr1, _, hi1, _, hw1⟩ := hm.surv_pres o hlive' r' hr'
      rw [hr0] at hr1; cases hr1; exact ⟨hi1.trans himm0, hw1.trans hwk0⟩
    · intro e he _
      exact hm.sub.2 e he

/-- **Unified Trace Exclusivity Theorem (`uniqueAt_trace_induction`)**:
    Proves `UniqueAt TG fn root o tr[k_s]` (hence `gammaO TG tr[k_s].heap (.ptr o) .uniqueOwned`
    AND `.fresh`!) for BOTH `MoveUnique` parameters (`start = none`) and fresh-producer instructions
    (`Alloc` / `Call` returning `Fresh`, `start = some allocSite`) whenever `valueUnescapedBetween`
    succeeds! -/
theorem uniqueAt_trace_induction {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} (hdom : DomValid fn) (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    (horacle : CallOracleSound TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinit : InitFrameInv TG FS fn (tr[0]'(ht.nonempty)))
    {k_s : Nat} (hks : k_s < tr.length)
    (hinv_prefix : ∀ j (hj : j ≤ k_s), FrameInv TG FS fn (tr[j]'(Nat.lt_of_le_of_lt hj hks)))
    {root : RegId} {o : ObjId} {start : Option InstLoc} {allowWrite : Bool}
    (hroot_lt : root < fn.numRegs) (hroot_can : fn.stripCopyAliases root = root)
    (hval_s : tr[k_s].regs root = some (.ptr o))
    (horigin : match start with
      | none =>
        ∃ (pidx : Nat) (p : ParamDecl), fn.regDef root = some (RegDef.param pidx) ∧ fn.params[pidx]? = some p ∧ p.own = ParamOwnership.moveUnique
      | some d =>
        ∃ (instD : Inst), fn.regDef root = some (RegDef.inst d) ∧ fn.getInst? d = some instD ∧
          CoreFunction.isFreshProducerInst instD = true ∧
          fn.strictlyDominates d ⟨tr[k_s].blk, tr[k_s].idx⟩ = true)
    (hunesc : valueUnescapedBetween fn root start ⟨tr[k_s].blk, tr[k_s].idx⟩ allowWrite = true) :
    UniqueAt TG fn root o tr[k_s] := by
  have hinitB : (tr[0]'(ht.nonempty)).blk = 0 := hinit.pc_entry.1
  have hinitI : (tr[0]'(ht.nonempty)).idx = 0 := hinit.pc_entry.2.1
  -- Common induction driver from `(k_start, o_start)` to `k_s`
  have run_ind : ∀ (k_start : Nat) (hle : k_start ≤ k_s) (o0 : ObjId),
      UniqueAt TG fn root o0 (tr[k_start]'(Nat.lt_of_le_of_lt hle hks)) →
      (∀ j (hj : j < k_s), k_start ≤ j →
        ∀ blk inst, fn.blocks[(tr[j]'(Nat.lt_trans hj hks)).blk]? = some blk →
          blk.insts[(tr[j]'(Nat.lt_trans hj hks)).idx]? = some inst → inst.dst ≠ some root) →
      (∀ (tgt : BlockId) (tblk : Block), fn.blocks[tgt]? = some tblk → ∀ (bp : BlockParam), bp ∈ tblk.params → bp.reg ≠ root) →
      (∀ j (hj : j < k_s), k_start ≤ j →
        ∀ blk inst, fn.blocks[(tr[j]'(Nat.lt_trans hj hks)).blk]? = some blk →
          blk.insts[(tr[j]'(Nat.lt_trans hj hks)).idx]? = some inst →
          (tr[j + 1]'(Nat.lt_of_le_of_lt hj hks)).idx = (tr[j]'(Nat.lt_trans hj hks)).idx + 1 →
          fn.instMayEscape root inst allowWrite = false) →
      (∀ j (hj : j < k_s), k_start ≤ j →
        IsJumpStep fn tr j →
        ∀ args, ((tr[j + 1]'(Nat.lt_of_le_of_lt hj hks)).blk, args) ∈ fn.blockEdges (tr[j]'(Nat.lt_trans hj hks)).blk →
          ∀ arg ∈ args, fn.opInAliases root arg = false) →
      UniqueAt TG fn root o0 tr[k_s] := by
    intro k_start hle o0 hbase hno_di hno_bp hno_ei hno_eb
    have hstep_all : ∀ k (hk : k ≤ k_s), k_start ≤ k →
        UniqueAt TG fn root o0 (tr[k]'(Nat.lt_of_le_of_lt hk hks)) := by
      intro k
      induction k with
      | zero =>
        intro hk hge
        have h0 : k_start = 0 := by omega
        subst h0; exact hbase
      | succ j ih =>
        intro hjs hge
        rcases Nat.lt_or_eq_of_le hge with hgt | rfl
        · have hj_lt : j < k_s := by omega
          have huniq_j := ih (Nat.le_of_lt hj_lt) (Nat.le_of_lt_succ hgt)
          exact uniqueAt_preserved_step hreg hty horacle hroot_lt hroot_can
            (hinv_prefix j (Nat.le_of_lt hj_lt)) (hinv_prefix (j + 1) hjs) huniq_j
            (ht.step_at j (Nat.lt_of_le_of_lt hjs hks))
            (hno_di j hj_lt (Nat.le_of_lt_succ hgt))
            hno_bp
            (hno_ei j hj_lt (Nat.le_of_lt_succ hgt))
            (fun args hedge ⟨blk', hblk', hend'⟩ hidx0 arg harg =>
              have hsucc' : (tr[j + 1]'(Nat.lt_of_le_of_lt hjs hks)).blk ∈ fn.blockSuccs (tr[j]'(Nat.lt_trans hj_lt hks)).blk := by
                unfold CoreFunction.blockSuccs
                unfold CoreFunction.blockEdges at hedge
                rw [hblk'] at hedge ⊢; dsimp only at hedge ⊢
                cases ht_b : blk'.term with
                | jump t a => rw [ht_b] at hedge; simp [CoreFunction.termEdges, CoreFunction.termSuccs] at hedge ⊢; exact hedge.1
                | condBranch c tT tA fT fA =>
                  rw [ht_b] at hedge; simp [CoreFunction.termEdges, CoreFunction.termSuccs] at hedge ⊢
                  rcases hedge with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact Or.inl h1
                  · exact Or.inr h1
                | ret v => rw [ht_b] at hedge; simp [CoreFunction.termEdges] at hedge
              hno_eb j hj_lt (Nat.le_of_lt_succ hgt)
                ⟨Nat.lt_of_le_of_lt hjs hks, blk', hblk', hend', hsucc', hidx0⟩
                args hedge arg harg)
        · exact hbase
    exact hstep_all k_s (Nat.le_refl k_s) hle
  -- Helper: if no step in `[k1, k2)` writes `root`, then `tr[k2].regs root = tr[k1].regs root`
  have regs_const : ∀ (k1 : Nat) (hle : k1 ≤ k_s),
      (∀ j (hj : j < k_s), k1 ≤ j →
        ∀ blk inst, fn.blocks[(tr[j]'(Nat.lt_trans hj hks)).blk]? = some blk →
          blk.insts[(tr[j]'(Nat.lt_trans hj hks)).idx]? = some inst → inst.dst ≠ some root) →
      (∀ (tgt : BlockId) (tblk : Block), fn.blocks[tgt]? = some tblk → ∀ (bp : BlockParam), bp ∈ tblk.params → bp.reg ≠ root) →
      tr[k_s].regs root = (tr[k1]'(Nat.lt_of_le_of_lt hle hks)).regs root := by
    intro k1 hle hno_i hno_b
    have hstep_r : ∀ k (hk : k ≤ k_s), k1 ≤ k →
        (tr[k]'(Nat.lt_of_le_of_lt hk hks)).regs root = (tr[k1]'(Nat.lt_of_le_of_lt hle hks)).regs root := by
      intro k
      induction k with
      | zero =>
        intro hk hge
        have h0 : k1 = 0 := by omega
        simp only [h0]
      | succ j ih =>
        intro hjs hge
        rcases Nat.lt_or_eq_of_le hge with hgt | rfl
        · have hj_lt : j < k_s := by omega
          have heq_step := coreStep_regs_eq_of_no_write ht (Nat.lt_of_le_of_lt hjs hks) root
            (fun blk inst dst hbk hins hdst _ _ heq => hno_i j hj_lt (Nat.le_of_lt_succ hgt) blk inst hbk hins (heq ▸ hdst))
            (fun tgt tblk _ _ htblk bp hbp => hno_b tgt tblk htblk bp hbp)
          exact heq_step.trans (ih (Nat.le_of_lt hj_lt) (Nat.le_of_lt_succ hgt))
        · rfl
    exact hstep_r k_s (Nat.le_refl k_s) hle
  cases start with
  | none =>
    obtain ⟨pidx, p, hdef, hp, hown⟩ := horigin
    obtain ⟨p', hp', hpr, hpty⟩ := hreg.def_inv_param root hroot_lt pidx hdef
    rw [hp] at hp'; cases hp'
    subst hpr
    have hno_i : ∀ j (hj : j < k_s), 0 ≤ j →
        ∀ blk inst, fn.blocks[(tr[j]'(Nat.lt_trans hj hks)).blk]? = some blk →
          blk.insts[(tr[j]'(Nat.lt_trans hj hks)).idx]? = some inst → inst.dst ≠ some p.reg := by
      intro j _ _ blk inst hblk hinst hdst
      have hdi := (hreg.inst_dst_ok _ blk _ inst p.reg hblk hinst hdst).2.1
      rw [hdef] at hdi; cases hdi
    have hno_b : ∀ (tgt : BlockId) (tblk : Block), fn.blocks[tgt]? = some tblk → ∀ (bp : BlockParam), bp ∈ tblk.params → bp.reg ≠ p.reg := by
      intro tgt tblk htblk bp hbp heq
      obtain ⟨ibp, hibp, hgbp⟩ := List.getElem_of_mem hbp
      have hdb := (hreg.bparam_ok tgt tblk ibp bp htblk (List.getElem?_eq_getElem hibp ▸ congrArg some hgbp)).2.1
      rw [heq, hdef] at hdb; cases hdb
    have hreg0 : (tr[0]'(ht.nonempty)).regs p.reg = some (.ptr o) :=
      (regs_const 0 (Nat.zero_le k_s) hno_i hno_b).symm.trans hval_s
    obtain ⟨⟨v0, hv0, htv0⟩, _, _, _, hmu⟩ := hinit.params_init pidx p hp
    rw [hreg0] at hv0; cases hv0
    have hstr : p.ty.isStrongPtr = true := by
      cases hpt : p.ty <;> rw [hpt] at htv0 <;> simp [ValHasStaticTy] at htv0 <;> rfl
    obtain ⟨hm0, hmu_o⟩ := hmu hstr hown
    obtain ⟨hgam0, hext0, hoth0⟩ := hmu_o o hreg0
    have hbase : UniqueAt TG fn p.reg o (tr[0]'(ht.nonempty)) :=
      ⟨hgam0, hext0, hreg0, hm0, hoth0⟩
    have ⟨hno_ei, hno_eb⟩ := unescaped_between_trace_sound hdom ht hinitB hks (Nat.zero_le k_s)
      (start := none) ⟨rfl, hinitB, hinitI⟩ hunesc
    exact run_ind 0 (Nat.zero_le k_s) o hbase hno_i hno_b hno_ei hno_eb
  | some d =>
    obtain ⟨instD, hdef, hget, hfresh_inst, hsdom⟩ := horigin
    obtain ⟨blkD, hblkD, hinstD⟩ : ∃ blkD, fn.blocks[d.block]? = some blkD ∧ blkD.insts[d.index]? = some instD := by
      unfold CoreFunction.getInst? at hget
      cases hb : fn.blocks[d.block]? with
      | none => rw [hb] at hget; cases hget
      | some b => rw [hb] at hget; exact ⟨b, rfl, hget⟩
    have hd_lt : d.index < blkD.insts.length := by
      cases hc : decide (d.index < blkD.insts.length) with
      | true => exact of_decide_eq_true hc
      | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hc))] at hinstD; cases hinstD
    have hdst_r : instD.dst = some root := by
      obtain ⟨i0, hg0, hd0, _⟩ := hreg.def_inv_inst root hroot_lt d hdef
      rw [hget] at hg0; cases hg0; exact hd0
    obtain ⟨k_d, hkd_lt, hexec, hmax⟩ :=
      strictlyDominates_last_exec hdom ht hinitB hinitI hblkD hd_lt hsdom hks rfl rfl
    have hkd1_le : k_d + 1 ≤ k_s := Nat.succ_le_of_lt hkd_lt
    have hkd1_lt : k_d + 1 < tr.length := Nat.lt_of_le_of_lt hkd1_le hks
    have hkd_tr : k_d < tr.length := Nat.lt_trans hkd_lt hks
    have hno_i : ∀ j (hj : j < k_s), k_d + 1 ≤ j →
        ∀ blk inst, fn.blocks[(tr[j]'(Nat.lt_trans hj hks)).blk]? = some blk →
          blk.insts[(tr[j]'(Nat.lt_trans hj hks)).idx]? = some inst → inst.dst ≠ some root := by
      intro j hj hj1 blk inst hblk hinst hdst
      have hdi := (hreg.inst_dst_ok _ blk _ inst root hblk hinst hdst).2.1
      have hd_eq : InstLoc.mk (tr[j]'(Nat.lt_trans hj hks)).blk (tr[j]'(Nat.lt_trans hj hks)).idx = d :=
        RegDef.inst.inj (Option.some.inj (hdi.symm.trans hdef))
      have hb_eq : (tr[j]'(Nat.lt_trans hj hks)).blk = d.block := congrArg InstLoc.block hd_eq
      have hi_eq : (tr[j]'(Nat.lt_trans hj hks)).idx = d.index := congrArg InstLoc.index hd_eq
      have hpart := after_start_partition hdom ht hinitB hks hkd1_le (start := some d)
        ⟨fun b hb => by rw [hblkD] at hb; cases hb; exact hd_lt, hexec.2.2.2.1, hexec.2.2.2.2,
          fun t ht1 ht2 => hmax t (by omega) ht2⟩
      dsimp only [optStartBlock, optStartIdx] at hpart
      by_cases hsame : d.block = tr[k_s].blk
      · have hsdom' : d.index < tr[k_s].idx := by
          unfold CoreFunction.strictlyDominates at hsdom; simpa [hsame] using hsdom
        have ⟨_, hji, _⟩ := (hpart.1 hsame hsdom').2 j hj1 (Nat.le_of_lt hj)
        omega
      · obtain ⟨k_ex, hkx1, hkx2, _, _, hstay_pre, hno_rev⟩ := hpart.2 hsame
        by_cases hle_ex : j ≤ k_ex
        · have ⟨_, hji⟩ := hstay_pre j hj1 hle_ex
          omega
        · exact hno_rev j (by omega) (Nat.le_of_lt hj) hb_eq
    have hno_b : ∀ (tgt : BlockId) (tblk : Block), fn.blocks[tgt]? = some tblk → ∀ (bp : BlockParam), bp ∈ tblk.params → bp.reg ≠ root := by
      intro tgt tblk htblk bp hbp heq
      obtain ⟨ibp, hibp, hgbp⟩ := List.getElem_of_mem hbp
      have hdb := (hreg.bparam_ok tgt tblk ibp bp htblk (List.getElem?_eq_getElem hibp ▸ congrArg some hgbp)).2.1
      rw [heq, hdef] at hdb; cases hdb
    have hreg_kd1 : (tr[k_d + 1]'hkd1_lt).regs root = some (.ptr o) :=
      (regs_const (k_d + 1) hkd1_le hno_i hno_b).symm.trans hval_s
    -- Prove base case `UniqueAt TG fn root o tr[k_d + 1]` by inspecting step `k_d → k_d + 1`!
    have hbase : UniqueAt TG fn root o (tr[k_d + 1]'hkd1_lt) := by
      have hinv_d := hinv_prefix k_d (Nat.le_of_lt hkd_lt)
      have hinv_d1 := hinv_prefix (k_d + 1) hkd1_le
      have hst_d := ht.step_at k_d hkd1_lt
      obtain ⟨_, hkd_b, hkd_i, _, hkd1_i⟩ := hexec
      generalize hs0 : (tr[k_d]'hkd_tr) = s0 at hst_d hinv_d hkd_b hkd_i
      generalize hs1 : (tr[k_d + 1]'hkd1_lt) = s1 at hst_d hinv_d1 hkd1_i hreg_kd1 ⊢
      cases hst_d with
      | @alloc _ _ dst ty _ hbk hins hop hdst hfresh =>
        rw [hkd_b, hblkD] at hbk; cases hbk
        rw [hkd_i, hinstD] at hins; cases hins
        rw [hdst_r] at hdst; cases hdst
        simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq, CoreVal.ptr.injEq] at hreg_kd1
        subst hreg_kd1
        have hroots0 : s0.heap.roots s0.nextObj = 0 :=
          Classical.byContradiction fun hne => hfresh (hinv_d.wf.i3_root_closure _ (Nat.pos_of_ne_zero hne))
        have hext0 : s0.extRoots s0.nextObj = 0 := by have := hinv_d.root_partition s0.nextObj; omega
        have hoth : ∀ r < fn.numRegs, fn.stripCopyAliases r ≠ root →
            setReg s0.regs root (.ptr s0.nextObj) r ≠ some (.ptr s0.nextObj) := by
          intro r hr hne hreg_r
          have hr_ne : r ≠ root := fun h => hne (h ▸ hroot_can)
          simp only [setReg, beq_eq_false_iff_ne.mpr hr_ne, Bool.false_eq_true, ite_false] at hreg_r
          have hlt := hinv_d.regs_bounded.1 r hr s0.nextObj hreg_r
          exact Nat.lt_irrefl _ hlt
        have hgam1 : gammaO TG (execAlloc TG s0.heap s0.nextObj hfresh ty) (.ptr s0.nextObj) .uniqueOwned := by
          intro x hx; cases hx
          have hheap_o : (execAlloc TG s0.heap s0.nextObj hfresh ty).heap s0.nextObj =
              some { ty := ty, rc := 1, immortal := false,
                     slots := fun s => if s ∈ TG.strongSlots ty then some Val.null else none,
                     inWitness := false, hasWeak := false } := by simp [execAlloc]
          have hroots1 : (execAlloc TG s0.heap s0.nextObj hfresh ty).roots s0.nextObj = 1 := by
            simp [execAlloc, hroots0]
          have hacc := hinv_d1.wf.i1_arc_accounting s0.nextObj _ hheap_o rfl
          rw [hroots1] at hacc; dsimp only at hacc
          refine ⟨_, hheap_o, rfl, rfl, by omega, hroots1, rfl⟩
        exact ⟨hgam1, hext0, by simp [setReg], by simp [setMult], hoth⟩
      | @call _ _ fid args abi argVals heap' rv wT' nO' nW' _ hbk hins hop _ _ hor =>
        rw [hkd_b, hblkD] at hbk; cases hbk
        rw [hkd_i, hinstD] at hins; cases hins
        unfold CoreFunction.isFreshProducerInst at hfresh_inst
        rw [hop] at hfresh_inst; dsimp only at hfresh_inst
        simp only [Bool.and_eq_true, beq_iff_eq] at hfresh_inst
        obtain ⟨hretF, hretO⟩ := hfresh_inst
        simp only [stepCallRegs, hdst_r, setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hreg_kd1
        subst hreg_kd1
        obtain ⟨hty_rv, hfresh_spec, _, _⟩ := horacle.ret_spec fid argVals abi instD.dstTy
          s0.heap s0.extRoots s0.weakTys s0.nextObj s0.nextWeak heap' (.ptr o) wT' nO' nW' hinv_d.wf hor
        obtain ⟨ho_not_live, ho_ge, hgam_fresh⟩ := hfresh_spec hretO hretF o rfl
        have hroots0 : s0.heap.roots o = 0 :=
          Classical.byContradiction fun hne => ho_not_live (hinv_d.wf.i3_root_closure _ (Nat.pos_of_ne_zero hne))
        have hext0 : s0.extRoots o = 0 := by have := hinv_d.root_partition o; omega
        have hstr : instD.dstTy.isStrongPtr = true := by
          cases hdt : instD.dstTy <;> rw [hdt] at hty_rv <;> simp [ValHasStaticTy] at hty_rv <;> rfl
        have hoth : ∀ r < fn.numRegs, fn.stripCopyAliases r ≠ root →
            stepCallRegs s0.regs instD.dst (.ptr o) r ≠ some (.ptr o) := by
          intro r hr hne hreg_r
          have hr_ne : r ≠ root := fun h => hne (h ▸ hroot_can)
          simp only [stepCallRegs, hdst_r, setReg, beq_eq_false_iff_ne.mpr hr_ne, Bool.false_eq_true, ite_false] at hreg_r
          have hlt := hinv_d.regs_bounded.1 r hr o hreg_r
          exact Nat.not_le.mpr hlt ho_ge
        refine ⟨hgam_fresh, hext0, by simp [stepCallRegs, hdst_r, setReg], ?_, hoth⟩
        simp [stepCallMult, hdst_r, hretO, hstr, setMult]
      | copy _ hbk hins hop _ _ | move _ hbk hins hop _ _ | borrow _ hbk hins hop _ _
      | retain _ hbk hins hop _ | release _ hbk hins hop _ | fieldStorePtr _ hbk hins hop _ _
      | fieldStoreNull _ hbk hins hop _ _ | fieldLoadPtr _ hbk hins hop _ _ _ _
      | fieldLoadNull _ hbk hins hop _ _ | borrowFieldLoadPtr _ hbk hins hop _ _ _ _
      | borrowFieldLoadNull _ hbk hins hop _ _ | clearSlotPtr _ hbk hins hop _
      | clearSlotNull _ hbk hins hop _ | weakDowngradePtr _ hbk hins hop _ _ _ _ _
      | weakUpgrade _ hbk hins hop _ _ | weakRelease _ hbk hins hop _
      | scalarOp _ hbk hins hop _ _ _ | zeroInit _ hbk hins hop _ =>
        rw [hkd_b, hblkD] at hbk; cases hbk
        rw [hkd_i, hinstD] at hins; cases hins
        unfold CoreFunction.isFreshProducerInst at hfresh_inst
        rw [hop] at hfresh_inst; cases hfresh_inst
      | jump _ _ _ _ _ _ | condBranch _ _ _ _ _ _ _ | ret _ _ _ _ _ | minorGC _ _ | majorGC _ _ =>
        dsimp only at hkd1_i; omega
    have ⟨hno_ei, hno_eb⟩ := unescaped_between_trace_sound hdom ht hinitB hks hkd1_le (start := some d)
      ⟨fun b hb => by rw [hblkD] at hb; cases hb; exact hd_lt, hexec.2.2.2.1, hexec.2.2.2.2,
        fun t ht1 ht2 => hmax t (by omega) ht2⟩ hunesc
    exact run_ind (k_d + 1) hkd1_le o hbase hno_i hno_b hno_ei hno_eb

/-! ### 7.3 Soundness of Rules R1–R7 (`checked_witness_implies_acyclicEvidence`) -/

/-- **Main Witness Soundness Theorem (`checked_witness_implies_acyclicEvidence`)**:
    Whenever `checkAcyclicWitness TG FS fn linCur ⟨tr[k_s].blk, tr[k_s].idx⟩ inst recv val w = true`
    at a `FieldStore(recv, slot, val, mode, .elide w)` executing on non-null `u` and value `yv`,
    ALL FOUR static rules (`LeafVal`, subtype-quantified `DiffScc`, `FreshDisjoint`,
    `UniqueOwnedDisjoint`) and ALL FOUR `MayNotAliasReason` rules (`NullOrDisjointTypes`,
    `ReceiverFreshAfterValue`, `ValueFreshAfterReceiver`, `UniqueReceiverDistinctOwner`) imply
    `AcyclicWitnessEvidence TG tr[k_s].heap u slot yv.toHeapVal`! -/
theorem checked_witness_implies_acyclicEvidence {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hdom : DomValid fn) (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    (horacle : CallOracleSound TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinit : InitFrameInv TG FS fn (tr[0]'(ht.nonempty)))
    {k_s : Nat} (hks : k_s < tr.length)
    (hinv_prefix : ∀ j (hj : j ≤ k_s), FrameInv TG FS fn (tr[j]'(Nat.lt_of_le_of_lt hj hks)))
    {linCur : RegId → LinState} (hlin : LinSound fn tr[k_s] linCur)
    (hsb : SlotBorrowSound fn tr[k_s] linCur) (hpb : PhiBorrowSound TG fn tr[k_s] linCur)
    {blk : Block} {inst : Inst} {recv val : Operand} {slot : SlotId} {mode : StoreMode}
    {w : AcyclicStoreWitness} {u : ObjId} {yv : CoreVal}
    (hblk : fn.blocks[tr[k_s].blk]? = some blk)
    (hinst : blk.insts[tr[k_s].idx]? = some inst)
    (hop : inst.op = .fieldStore recv slot val mode (.elide w))
    (hrecv : evalOperand tr[k_s].regs recv = some (.ptr u))
    (hval : evalOperand tr[k_s].regs val = some yv)
    (huse_recv : checkR8UseOp fn linCur recv = true)
    (huse_val : checkR8UseOp fn linCur val = true)
    (hwit : checkAcyclicWitness TG FS fn linCur ⟨tr[k_s].blk, tr[k_s].idx⟩ inst recv val w = true) :
    AcyclicWitnessEvidence TG tr[k_s].heap u slot yv.toHeapVal := by
  have hinv_k := hinv_prefix k_s (Nat.le_refl k_s)
  have hinitB : (tr[0]'(ht.nonempty)).blk = 0 := hinit.pc_entry.1
  have hinitI : (tr[0]'(ht.nonempty)).idx = 0 := hinit.pc_entry.2.1
  -- Operand dominance & live roots for `recv` and `val`
  have hrecv_dom : ∀ r, recv = .reg r → RegDomLoc fn r ⟨tr[k_s].blk, tr[k_s].idx⟩ := by
    intro r hr; subst hr
    exact operandDominatesInst_to_regDomLoc
      (hty.inst_ops_dom _ blk _ inst hblk hinst (.reg r) (by rw [hop]; exact List.mem_cons_self ..))
  have hval_dom : ∀ r, val = .reg r → RegDomLoc fn r ⟨tr[k_s].blk, tr[k_s].idx⟩ := by
    intro r hr; subst hr
    exact operandDominatesInst_to_regDomLoc
      (hty.inst_ops_dom _ blk _ inst hblk hinst (.reg r) (by rw [hop]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have ⟨_, hu_live⟩ := checkR8UseOp_implies_reach hdom hreg hty horacle ht hinitB hinitI hks
    hinv_prefix hlin hsb hpb hrecv_dom huse_recv hrecv
  have hyv_live : ∀ v, yv = .ptr v → v ∈ tr[k_s].heap.liveIds := fun v hv =>
    (checkR8UseOp_implies_reach hdom hreg hty horacle ht hinitB hinitI hks
      hinv_prefix hlin hsb hpb hval_dom huse_val (hv ▸ hval)).2
  -- Extract fieldStore typing from `TypingValid`
  have hfs_ty := hty.inst_ty_ok _ blk _ inst hblk hinst
  rw [hop] at hfs_ty
  obtain ⟨_, T_rx, T_slot, hrx_ty, hslot_ty, hval_sub⟩ := hfs_ty
  have hu_valTy : ValHasDynTy TG tr[k_s].heap (.ptr u) (.nominal T_rx) :=
    hrx_ty ▸ evalOperand_ty_live hinv_k (fun r hr => (hrecv_dom r hr).1) hrecv
      (fun _ h => by cases h; exact hu_live) (fun _ h => by cases h)
  obtain ⟨ru, hru, hsub_u⟩ := hu_valTy
  -- Unfold `checkAcyclicWitness`
  unfold checkAcyclicWitness at hwit
  dsimp only at hwit
  -- Extract `r1Ok = true`
  have hr1 : ((w.receiver == recv) && (w.value == val) && (w.effectToken == inst.effectIn) &&
      match fn.opTy recv with | .nominal _ => true | _ => false) = true := by
    by_cases h : ((w.receiver == recv) && (w.value == val) && (w.effectToken == inst.effectIn) &&
        match fn.opTy recv with | .nominal _ => true | _ => false) = true
    · exact h
    · have hf := Bool.eq_false_iff.mpr h
      change (if !((w.receiver == recv) && (w.value == val) && (w.effectToken == inst.effectIn) &&
        match fn.opTy recv with | .nominal _ => true | _ => false) then false else _) = true at hwit
      rw [hf] at hwit; cases hwit
  change (if !((w.receiver == recv) && (w.value == val) && (w.effectToken == inst.effectIn) &&
    match fn.opTy recv with | .nominal _ => true | _ => false) then false else _) = true at hwit
  rw [hr1] at hwit; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hwit
  -- Shared helper proving `MayNotAliasEvidence` from `checkMayNotAlias = true` + `UniqueAt` on `rx`!
  have prove_mayNotAlias : ∀ (rx : RegId) (rxAlloc : Option InstLoc) (nonAlias : MayNotAliasReason),
      rx < fn.numRegs → fn.stripCopyAliases rx = rx →
      (∃ rxRaw, recv = .reg rxRaw ∧ fn.stripCopyAliases rxRaw = rx) →
      UniqueAt TG fn rx u tr[k_s] →
      (∀ d, rxAlloc = some d → ∃ instD, fn.regDef rx = some (.inst d) ∧ fn.getInst? d = some instD ∧
        CoreFunction.isFreshProducerInst instD = true ∧
        fn.strictlyDominates d ⟨tr[k_s].blk, tr[k_s].idx⟩ = true) →
      checkMayNotAlias TG FS fn linCur rx rxAlloc recv val ⟨tr[k_s].blk, tr[k_s].idx⟩ nonAlias = true →
      MayNotAliasEvidence TG tr[k_s].heap u yv.toHeapVal := by
    intro rx rxAlloc nonAlias hrx_lt hrx_can ⟨rxRaw, hrecv_eq, hrx_eq⟩ huniq_u hrx_alloc_spec hna
    unfold checkMayNotAlias at hna
    by_cases hmay : fn.mayCopyAlias recv val = true
    · simp [hmay] at hna
    · have hmayF := Bool.eq_false_iff.mpr hmay
      simp only [hmayF, Bool.false_eq_true, ite_false] at hna
      cases nonAlias with
      | nullOrDisjointTypes =>
        dsimp only at hna
        cases val with
        | constNull =>
          simp [evalOperand] at hval; subst hval
          exact MayNotAliasEvidence.nullOrDisjointTypes (Or.inl rfl)
        | constScalar n =>
          simp [evalOperand] at hval; subst hval
          exact MayNotAliasEvidence.nullOrDisjointTypes (Or.inr (Or.inl rfl))
        | reg vr =>
          rw [hrx_ty] at hna
          cases hvt : fn.opTy (.reg vr) with
          | nullTy =>
            cases yv with
            | null => exact MayNotAliasEvidence.nullOrDisjointTypes (Or.inl rfl)
            | scalar _ => exact MayNotAliasEvidence.nullOrDisjointTypes (Or.inr (Or.inl rfl))
            | weak _ => exact MayNotAliasEvidence.nullOrDisjointTypes (Or.inr (Or.inl rfl))
            | ptr v =>
              have hstr := hinv_k.regs_ptr_strong vr (hval_dom vr rfl).1 v hval
              change (fn.opTy (.reg vr)).isStrongPtr = true at hstr
              rw [hvt] at hstr; cases hstr
          | scalar =>
            cases yv with
            | null => exact MayNotAliasEvidence.nullOrDisjointTypes (Or.inl rfl)
            | scalar _ => exact MayNotAliasEvidence.nullOrDisjointTypes (Or.inr (Or.inl rfl))
            | weak _ => exact MayNotAliasEvidence.nullOrDisjointTypes (Or.inr (Or.inl rfl))
            | ptr v =>
              have hstr := hinv_k.regs_ptr_strong vr (hval_dom vr rfl).1 v hval
              change (fn.opTy (.reg vr)).isStrongPtr = true at hstr
              rw [hvt] at hstr; cases hstr
          | weak _ =>
            cases yv with
            | null => exact MayNotAliasEvidence.nullOrDisjointTypes (Or.inl rfl)
            | scalar _ => exact MayNotAliasEvidence.nullOrDisjointTypes (Or.inr (Or.inl rfl))
            | weak _ => exact MayNotAliasEvidence.nullOrDisjointTypes (Or.inr (Or.inl rfl))
            | ptr v =>
              have hstr := hinv_k.regs_ptr_strong vr (hval_dom vr rfl).1 v hval
              change (fn.opTy (.reg vr)).isStrongPtr = true at hstr
              rw [hvt] at hstr; cases hstr
          | openAny => rw [hvt] at hna; cases hna
          | nominal T_v =>
            rw [hvt] at hna
            unfold classesDisjointBool at hna
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hna
            have hdisj : StaticTypesDisjoint TG T_rx T_v :=
              (single_inheritance_disjoint_iff TG T_rx T_v).mpr
                ⟨(fun hsub => by have := FS.subtype_complete T_rx T_v hsub; rw [this] at hna; cases hna.1),
                 (fun hsub => by have := FS.subtype_complete T_v T_rx hsub; rw [this] at hna; cases hna.2)⟩
            refine MayNotAliasEvidence.nullOrDisjointTypes (Or.inr (Or.inr ⟨T_rx, T_v, ru, hru, hsub_u, ?_, hdisj⟩))
            intro v hv_eq
            have hyv_ptr : yv = .ptr v := by
              cases yv with
              | ptr v' => simp [CoreVal.toHeapVal] at hv_eq; subst hv_eq; rfl
              | _ => simp [CoreVal.toHeapVal] at hv_eq
            subst hyv_ptr
            have hv_ty := evalOperand_ty_live hinv_k (fun r hr => (hval_dom r hr).1) hval
              (fun _ h => by cases h; exact hyv_live v rfl) (fun _ h => by cases h)
            rw [hvt] at hv_ty; exact hv_ty
      | receiverFreshAfterValue =>
        dsimp only at hna
        cases rxAlloc with
        | none => cases hna
        | some allocLoc =>
          simp only [Bool.and_eq_true] at hna
          obtain ⟨_, hbef⟩ := hna
          obtain ⟨instD, hdef_rx, hget_d, hfresh_d, hsdom_d⟩ := hrx_alloc_spec allocLoc rfl
          obtain ⟨blkD, hblkD, hinstD⟩ : ∃ blkD, fn.blocks[allocLoc.block]? = some blkD ∧ blkD.insts[allocLoc.index]? = some instD := by
            unfold CoreFunction.getInst? at hget_d
            cases hb : fn.blocks[allocLoc.block]? with
            | none => rw [hb] at hget_d; cases hget_d
            | some b => rw [hb] at hget_d; exact ⟨b, rfl, hget_d⟩
          have hd_lt : allocLoc.index < blkD.insts.length := by
            cases hc : decide (allocLoc.index < blkD.insts.length) with
            | true => exact of_decide_eq_true hc
            | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hc))] at hinstD; cases hinstD
          have hdst_rx : instD.dst = some rx := by
            obtain ⟨i0, hg0, hd0, _⟩ := hreg.def_inv_inst rx hrx_lt allocLoc hdef_rx
            rw [hget_d] at hg0; cases hg0; exact hd0
          obtain ⟨k_d, hkd_lt, hexec, hmax⟩ :=
            strictlyDominates_last_exec hdom ht hinitB hinitI hblkD hd_lt hsdom_d hks rfl rfl
          have hkd_tr : k_d < tr.length := Nat.lt_trans hkd_lt hks
          have hkd1_lt : k_d + 1 < tr.length := Nat.lt_of_le_of_lt hkd_lt hks
          -- `u` was freshly allocated at `k_d → k_d + 1`, so `u ∉ tr[k_d].heap.liveIds`!
          have hu_at_kd1 : (tr[k_d + 1]'hkd1_lt).regs rx = some (.ptr u) := by
            have hdom_ds : (allocLoc.block = tr[k_s].blk ∧ allocLoc.index < tr[k_s].idx) ∨
                (allocLoc.block ≠ tr[k_s].blk ∧ ChainDom fn allocLoc.block tr[k_s].blk) := by
              unfold CoreFunction.strictlyDominates at hsdom_d
              by_cases hs : allocLoc.block = tr[k_s].blk
              · exact Or.inl ⟨hs, by simpa [hs] using hsdom_d⟩
              · have hbf := beq_eq_false_iff_ne.mpr hs
                simp only [hbf, Bool.false_eq_true, ite_false] at hsdom_d
                exact Or.inr ⟨hs, ChainDom.step (list_contains_iff_mem.mp hsdom_d) (ChainDom.refl _)⟩
            have hsame := (reg_unchanged_after_inst_last_exec hdom hreg ht hinitB hks hkd_lt
              (fun b hb => by rw [hblkD] at hb; cases hb; exact hd_lt) hexec hmax hdom_ds).1 rx hdef_rx
            exact hsame.symm.trans huniq_u.2.2.1
          have hu_not_prev : u ∉ (tr[k_d]'hkd_tr).heap.liveIds := by
            have hinv_d := hinv_prefix k_d (Nat.le_of_lt hkd_lt)
            have hst_d := ht.step_at k_d hkd1_lt
            obtain ⟨_, hkd_b, hkd_i, _, hkd1_i⟩ := hexec
            generalize hs0 : (tr[k_d]'hkd_tr) = s0 at hst_d hinv_d hkd_b hkd_i ⊢
            generalize hs1 : (tr[k_d + 1]'hkd1_lt) = s1 at hst_d hkd1_i hu_at_kd1
            cases hst_d with
            | alloc _ hbk hins _ hdst hfresh =>
              rw [hkd_b, hblkD] at hbk; cases hbk; rw [hkd_i, hinstD] at hins; cases hins
              rw [hdst_rx] at hdst; cases hdst
              simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq, CoreVal.ptr.injEq] at hu_at_kd1
              exact hu_at_kd1 ▸ hfresh
            | call _ hbk hins hop _ _ hor =>
              rw [hkd_b, hblkD] at hbk; cases hbk; rw [hkd_i, hinstD] at hins; cases hins
              unfold CoreFunction.isFreshProducerInst at hfresh_d
              rw [hop] at hfresh_d; dsimp only at hfresh_d
              simp only [Bool.and_eq_true, beq_iff_eq] at hfresh_d
              simp only [stepCallRegs, hdst_rx, setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hu_at_kd1
              subst hu_at_kd1
              exact ((horacle.ret_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv_d.wf hor).2.1 hfresh_d.2 hfresh_d.1 u rfl).1
            | copy _ hbk hins hop _ _ | move _ hbk hins hop _ _ | borrow _ hbk hins hop _ _
            | retain _ hbk hins hop _ | release _ hbk hins hop _ | fieldStorePtr _ hbk hins hop _ _
            | fieldStoreNull _ hbk hins hop _ _ | fieldLoadPtr _ hbk hins hop _ _ _ _
            | fieldLoadNull _ hbk hins hop _ _ | borrowFieldLoadPtr _ hbk hins hop _ _ _ _
            | borrowFieldLoadNull _ hbk hins hop _ _ | clearSlotPtr _ hbk hins hop _
            | clearSlotNull _ hbk hins hop _ | weakDowngradePtr _ hbk hins hop _ _ _ _ _
            | weakUpgrade _ hbk hins hop _ _ | weakRelease _ hbk hins hop _
            | scalarOp _ hbk hins hop _ _ _ | zeroInit _ hbk hins hop _ =>
              rw [hkd_b, hblkD] at hbk; cases hbk; rw [hkd_i, hinstD] at hins; cases hins
              unfold CoreFunction.isFreshProducerInst at hfresh_d
              rw [hop] at hfresh_d; cases hfresh_d
            | jump _ _ _ _ _ _ | condBranch _ _ _ _ _ _ _ | ret _ _ _ _ _ | minorGC _ _ | majorGC _ _ =>
              dsimp only at hkd1_i; omega
          refine MayNotAliasEvidence.receiverFreshAfterValue ⟨(tr[k_d]'hkd_tr).heap, hu_not_prev, fun v hv_eq => ?_⟩
          have hyv_ptr : yv = .ptr v := by
            cases yv with
            | ptr v' => simp [CoreVal.toHeapVal] at hv_eq; subst hv_eq; rfl
            | _ => simp [CoreVal.toHeapVal] at hv_eq
          subst hyv_ptr
          cases val with
          | constNull => simp [evalOperand] at hval
          | constScalar _ => simp [evalOperand] at hval
          | reg vr =>
            have hvr_dom := hval_dom vr rfl
            have ⟨hv_ca, _⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hks fn.numRegs vr hvr_dom
            let vx := fn.stripCopyAliases vr
            have hvx_lt : vx < fn.numRegs := hreg.copy_root_lt vr hvr_dom.1
            have hvx_can : fn.stripCopyAliases vx = vx := hreg.stripCopy_idemp hvr_dom.1
            have hbef_vx : fn.operandDefinedStrictlyBefore (.reg vx) allocLoc = true := by
              unfold CoreFunction.operandDefinedStrictlyBefore at hbef ⊢
              dsimp only at hbef ⊢; rw [hvx_can]; exact hbef
            have hno_redef := defined_strictly_before_no_redef hdom hreg ht hinitB hks hkd_lt
              (fun b hb => by rw [hblkD] at hb; cases hb; exact hd_lt) hexec hmax hsdom_d hvx_can hbef_vx
            have hv_kd : (tr[k_d]'hkd_tr).regs vx = some (.ptr v) :=
              hno_redef.symm.trans (hv_ca.symm.trans hval)
            have hv_lt_nO : v < (tr[k_d]'hkd_tr).nextObj :=
              (hinv_prefix k_d (Nat.le_of_lt hkd_lt)).regs_bounded.1 vx hvx_lt v hv_kd
            exact live_at_later_and_lt_nextObj_implies_live_at_earlier horacle ht hks (Nat.le_of_lt hkd_lt)
              hinv_prefix hv_lt_nO (hyv_live v rfl)
      | valueFreshAfterReceiver =>
        dsimp only at hna
        cases val with
        | constNull | constScalar _ => cases hna
        | reg vxRaw =>
          dsimp only at hna
          let vx := fn.stripCopyAliases vxRaw
          have hvx_dom_raw := hval_dom vxRaw rfl
          have hvx_lt : vx < fn.numRegs := hreg.copy_root_lt vxRaw hvx_dom_raw.1
          have hvx_can : fn.stripCopyAliases vx = vx := hreg.stripCopy_idemp hvx_dom_raw.1
          cases hdef_vx : fn.regDef vx with
          | none => dsimp only [vx] at hdef_vx; rw [hdef_vx] at hna; cases hna
          | some rd =>
            have hdef_vx' : fn.regDef (fn.stripCopyAliases vxRaw) = some rd := hdef_vx
            rw [hdef_vx'] at hna
            cases rd with
            | param _ | zeroInit | blockParam _ _ => cases hna
            | inst valAlloc =>
              dsimp only at hna
              cases hget_v : fn.getInst? valAlloc with
              | none => rw [hget_v] at hna; cases hna
              | some defInst =>
                rw [hget_v] at hna; dsimp only at hna
                simp only [Bool.and_eq_true] at hna
                obtain ⟨⟨⟨hfresh_v, hsdom_v⟩, _⟩, hbef_rx⟩ := hna
                obtain ⟨blkV, hblkV, hinstV⟩ : ∃ blkV, fn.blocks[valAlloc.block]? = some blkV ∧ blkV.insts[valAlloc.index]? = some defInst := by
                  unfold CoreFunction.getInst? at hget_v
                  cases hb : fn.blocks[valAlloc.block]? with
                  | none => rw [hb] at hget_v; cases hget_v
                  | some b => rw [hb] at hget_v; exact ⟨b, rfl, hget_v⟩
                have hv_lt_blk : valAlloc.index < blkV.insts.length := by
                  cases hc : decide (valAlloc.index < blkV.insts.length) with
                  | true => exact of_decide_eq_true hc
                  | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hc))] at hinstV; cases hinstV
                have hdst_vx : defInst.dst = some vx := by
                  obtain ⟨i0, hg0, hd0, _⟩ := hreg.def_inv_inst vx hvx_lt valAlloc hdef_vx
                  rw [hget_v] at hg0; cases hg0; exact hd0
                obtain ⟨k_v, hkv_lt, hexec_v, hmax_v⟩ :=
                  strictlyDominates_last_exec hdom ht hinitB hinitI hblkV hv_lt_blk hsdom_v hks rfl rfl
                have hkv_tr : k_v < tr.length := Nat.lt_trans hkv_lt hks
                have hkv1_lt : k_v + 1 < tr.length := Nat.lt_of_le_of_lt hkv_lt hks
                -- `u` was ALREADY live at `k_v` (because `recv` was defined strictly before `valAlloc`)!
                have hbef_rx' : fn.operandDefinedStrictlyBefore (.reg rx) valAlloc = true := by
                  rw [hrecv_eq] at hbef_rx
                  unfold CoreFunction.operandDefinedStrictlyBefore at hbef_rx ⊢
                  dsimp only at hbef_rx ⊢; rw [hrx_can]; rw [hrx_eq] at hbef_rx; exact hbef_rx
                have hno_redef_rx := defined_strictly_before_no_redef hdom hreg ht hinitB hks hkv_lt
                  (fun b hb => by rw [hblkV] at hb; cases hb; exact hv_lt_blk) hexec_v hmax_v hsdom_v hrx_can hbef_rx'
                have hu_kv : (tr[k_v]'hkv_tr).regs rx = some (.ptr u) :=
                  hno_redef_rx.symm.trans huniq_u.2.2.1
                have hu_lt_nO : u < (tr[k_v]'hkv_tr).nextObj :=
                  (hinv_prefix k_v (Nat.le_of_lt hkv_lt)).regs_bounded.1 rx hrx_lt u hu_kv
                have hu_live_kv : u ∈ (tr[k_v]'hkv_tr).heap.liveIds :=
                  live_at_later_and_lt_nextObj_implies_live_at_earlier horacle ht hks (Nat.le_of_lt hkv_lt)
                    hinv_prefix hu_lt_nO hu_live
                refine MayNotAliasEvidence.valueFreshAfterReceiver ⟨(tr[k_v]'hkv_tr).heap, hu_live_kv, fun v hv_eq => ?_⟩
                have hyv_ptr : yv = .ptr v := by
                  cases yv with
                  | ptr v' => simp [CoreVal.toHeapVal] at hv_eq; subst hv_eq; rfl
                  | _ => simp [CoreVal.toHeapVal] at hv_eq
                subst hyv_ptr
                have ⟨hv_ca, _⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hks fn.numRegs vxRaw hvx_dom_raw
                have hv_at_ks : tr[k_s].regs vx = some (.ptr v) := hv_ca.symm.trans hval
                have hdom_vs : (valAlloc.block = tr[k_s].blk ∧ valAlloc.index < tr[k_s].idx) ∨
                    (valAlloc.block ≠ tr[k_s].blk ∧ ChainDom fn valAlloc.block tr[k_s].blk) := by
                  unfold CoreFunction.strictlyDominates at hsdom_v
                  by_cases hs : valAlloc.block = tr[k_s].blk
                  · exact Or.inl ⟨hs, by simpa [hs] using hsdom_v⟩
                  · have hbf := beq_eq_false_iff_ne.mpr hs
                    simp only [hbf, Bool.false_eq_true, ite_false] at hsdom_v
                    exact Or.inr ⟨hs, ChainDom.step (list_contains_iff_mem.mp hsdom_v) (ChainDom.refl _)⟩
                have hv_at_kv1 : (tr[k_v + 1]'hkv1_lt).regs vx = some (.ptr v) :=
                  ((reg_unchanged_after_inst_last_exec hdom hreg ht hinitB hks hkv_lt
                    (fun b hb => by rw [hblkV] at hb; cases hb; exact hv_lt_blk) hexec_v hmax_v hdom_vs).1 vx hdef_vx).symm.trans hv_at_ks
                have hinv_v := hinv_prefix k_v (Nat.le_of_lt hkv_lt)
                have hst_v := ht.step_at k_v hkv1_lt
                obtain ⟨_, hkv_b, hkv_i, _, hkv1_i⟩ := hexec_v
                generalize hs0 : (tr[k_v]'hkv_tr) = s0 at hst_v hinv_v hkv_b hkv_i ⊢
                generalize hs1 : (tr[k_v + 1]'hkv1_lt) = s1 at hst_v hkv1_i hv_at_kv1
                cases hst_v with
                | alloc _ hbk hins _ hdst hfresh =>
                  rw [hkv_b, hblkV] at hbk; cases hbk; rw [hkv_i, hinstV] at hins; cases hins
                  rw [hdst_vx] at hdst; cases hdst
                  simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq, CoreVal.ptr.injEq] at hv_at_kv1
                  exact hv_at_kv1 ▸ hfresh
                | call _ hbk hins hop _ _ hor =>
                  rw [hkv_b, hblkV] at hbk; cases hbk; rw [hkv_i, hinstV] at hins; cases hins
                  unfold CoreFunction.isFreshProducerInst at hfresh_v
                  rw [hop] at hfresh_v; dsimp only at hfresh_v
                  simp only [Bool.and_eq_true, beq_iff_eq] at hfresh_v
                  simp only [stepCallRegs, hdst_vx, setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hv_at_kv1
                  subst hv_at_kv1
                  exact ((horacle.ret_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv_v.wf hor).2.1 hfresh_v.2 hfresh_v.1 v rfl).1
                | copy _ hbk hins hop _ _ | move _ hbk hins hop _ _ | borrow _ hbk hins hop _ _
                | retain _ hbk hins hop _ | release _ hbk hins hop _ | fieldStorePtr _ hbk hins hop _ _
                | fieldStoreNull _ hbk hins hop _ _ | fieldLoadPtr _ hbk hins hop _ _ _ _
                | fieldLoadNull _ hbk hins hop _ _ | borrowFieldLoadPtr _ hbk hins hop _ _ _ _
                | borrowFieldLoadNull _ hbk hins hop _ _ | clearSlotPtr _ hbk hins hop _
                | clearSlotNull _ hbk hins hop _ | weakDowngradePtr _ hbk hins hop _ _ _ _ _
                | weakUpgrade _ hbk hins hop _ _ | weakRelease _ hbk hins hop _
                | scalarOp _ hbk hins hop _ _ _ | zeroInit _ hbk hins hop _ =>
                  rw [hkv_b, hblkV] at hbk; cases hbk; rw [hkv_i, hinstV] at hins; cases hins
                  unfold CoreFunction.isFreshProducerInst at hfresh_v
                  rw [hop] at hfresh_v; cases hfresh_v
                | jump _ _ _ _ _ _ | condBranch _ _ _ _ _ _ _ | ret _ _ _ _ _ | minorGC _ _ | majorGC _ _ =>
                  dsimp only at hkv1_i; omega
      | uniqueReceiverDistinctOwner =>
        dsimp only at hna
        cases val with
        | constNull | constScalar _ => cases hna
        | reg vxRaw =>
          simp only [Bool.and_eq_true] at hna
          obtain ⟨⟨⟨hdist, _⟩, _⟩, hlive_own⟩ := hna
          let vx := fn.stripCopyAliases vxRaw
          have hvx_dom := hval_dom vxRaw rfl
          have hvx_lt : vx < fn.numRegs := hreg.copy_root_lt vxRaw hvx_dom.1
          have hvx_can : fn.stripCopyAliases vx = vx := hreg.stripCopy_idemp hvx_dom.1
          have hne_rx : rx ≠ vx := Ne.symm (by simpa [vx] using hdist)
          have hmvx_pos : tr[k_s].ownedMult vx ≥ 1 := by
            have hlv := hlin vx hvx_lt hvx_can
            cases hst_vx : linCur vx with
            | owned c =>
              rw [hst_vx] at hlive_own hlv
              dsimp only [LinMultMatch] at hlv
              have hc : c ≥ 1 := of_decide_eq_true hlive_own
              omega
            | uninit | borrowed _ | consumed | severed | maybeConsumed => rw [hst_vx] at hlive_own; cases hlive_own
          refine MayNotAliasEvidence.uniqueReceiverDistinctOwner huniq_u.1 (fun v hv_eq => ?_)
          have hyv_ptr : yv = .ptr v := by
            cases yv with
            | ptr v' => simp [CoreVal.toHeapVal] at hv_eq; subst hv_eq; rfl
            | _ => simp [CoreVal.toHeapVal] at hv_eq
          subst hyv_ptr
          have ⟨hv_ca, _⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hks fn.numRegs vxRaw hvx_dom
          have hv_at_ks : tr[k_s].regs vx = some (.ptr v) := hv_ca.symm.trans hval
          exact regRootCount_distinct_rootSlots hinv_k.wf hinv_k.root_partition
            hrx_lt hvx_lt hne_rx hrx_can hvx_can huniq_u.2.2.1 hv_at_ks
            (by rw [huniq_u.2.2.2.1]; omega) hmvx_pos
  -- Dispatch on the 4 `AcyclicWitnessReason` rules!
  cases hreason : w.reason with
  | leafVal =>
    rw [hreason] at hwit; dsimp only at hwit
    refine AcyclicWitnessEvidence.leafVal (fun v hv_eq => ?_)
    have hyv_ptr : yv = .ptr v := by
      cases yv with
      | ptr v' => simp [CoreVal.toHeapVal] at hv_eq; subst hv_eq; rfl
      | _ => simp [CoreVal.toHeapVal] at hv_eq
    subst hyv_ptr
    cases val with
    | constNull => simp [evalOperand] at hval
    | constScalar _ => simp [evalOperand] at hval
    | reg vr =>
      cases hvt : fn.opTy (.reg vr) with
      | scalar | nullTy | weak _ =>
        have hstr := hinv_k.regs_ptr_strong vr (hval_dom vr rfl).1 v hval
        change (fn.opTy (.reg vr)).isStrongPtr = true at hstr
        rw [hvt] at hstr; cases hstr
      | openAny => rw [hvt] at hwit; cases hwit
      | nominal T_val =>
        rw [hvt] at hwit
        have hv_ty := evalOperand_ty_live hinv_k (fun r hr => (hval_dom r hr).1) hval
          (fun _ h => by cases h; exact hyv_live v rfl) (fun _ h => by cases h)
        rw [hvt] at hv_ty
        obtain ⟨rv, hrv, hsub_v⟩ := hv_ty
        -- Subtype of a leaf type is a leaf type!
        have hleaf_rv : TG.isLeaf rv.ty = true := by
          by_cases hprim : TG.isPrimLeaf rv.ty = true
          · exact TG.prim_implies_leaf rv.ty hprim
          · have hnp_rv := Bool.eq_false_iff.mpr hprim
            have hnp_tv : TG.isPrimLeaf T_val = false := by
              cases h : TG.isPrimLeaf T_val with
              | false => rfl
              | true =>
                have heq := FS.prim_subtype_eq rv.ty T_val h hsub_v
                rw [heq, h] at hnp_rv; cases hnp_rv
            exact TG.leaf_reach_closed T_val rv.ty hwit hnp_tv hnp_rv (TG.subtype_reach hsub_v)
        exact ⟨rv, hrv, Or.inl hleaf_rv⟩
  | diffScc rxScc valScc rxCyc valCyc =>
    rw [hreason] at hwit; dsimp only at hwit
    rw [hrx_ty] at hwit
    cases hvt : fn.opTy val with
    | scalar | nullTy | weak _ | openAny => rw [hvt] at hwit; cases hwit
    | nominal T_val =>
      rw [hvt] at hwit; dsimp only at hwit
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at hwit
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hclosed, hnp_rx, hnp_val⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hval_univ⟩, _⟩, hsub_safe⟩ := hwit
      refine AcyclicWitnessEvidence.diffScc T_rx T_val ru hru hsub_u hnp_val hval_univ ?_ ?_
      · intro v hv_eq
        have hyv_ptr : yv = .ptr v := by
          cases yv with
          | ptr v' => simp [CoreVal.toHeapVal] at hv_eq; subst hv_eq; rfl
          | _ => simp [CoreVal.toHeapVal] at hv_eq
        subst hyv_ptr
        have hv_ty := evalOperand_ty_live hinv_k (fun r hr => (hval_dom r hr).1) hval
          (fun _ h => by cases h; exact hyv_live v rfl) (fun _ h => by cases h)
        rw [hvt] at hv_ty
        obtain ⟨rv, hrv, hsub_v⟩ := hv_ty
        refine ⟨rv, hrv, hsub_v, fun hnp_ru => ?_⟩
        rw [hvt] at hval_sub
        cases hts : T_slot with
        | scalar | nullTy | weak _ => rw [hts] at hval_sub; cases hval_sub
        | nominal T_s =>
          rw [hts] at hval_sub hslot_ty
          have hnp_ts : TG.isPrimLeaf T_s = false := by
            cases h : TG.isPrimLeaf T_s with
            | false => rfl
            | true =>
              have heq := FS.prim_subtype_eq T_val T_s h hval_sub
              rw [heq, h] at hnp_val; cases hnp_val
          have hsl_ru := FS.slotTy_inherit ru.ty T_rx slot (.nominal T_s) hsub_u hslot_ty
          have hadj := FS.nonprim_slot_edge ru.ty slot T_s hnp_ru hsl_ru hnp_ts
          exact (ReachPlus.single hadj).trans_reach (TG.subtype_reach hval_sub)
        | openAny =>
          rw [hts] at hslot_ty
          have hsl_ru := FS.slotTy_inherit ru.ty T_rx slot .openAny hsub_u hslot_ty
          have hadj1 := FS.open_slot_edge ru.ty slot hnp_ru hsl_ru
          have hadj2 := TG.universal_fanout (TG.alpha T_val) (TG.alpha_mem T_val hnp_val)
          exact ReachPlus.step hadj1 (ReachPlus.single hadj2)
      · intro R' hsubR hnpR
        have hR_mem : R' ∈ FS.allNominalTypes :=
          FS.closed_subtypes_mem R' T_rx (list_contains_iff_mem.mp hclosed) hsubR hnpR
        have hok := List.all_eq_true.mp hsub_safe R' hR_mem
        have hsubB := FS.subtype_complete R' T_rx hsubR
        simp only [hsubB, hnpR, Bool.not_false, Bool.and_self, ite_true, Bool.and_eq_true, bne_iff_ne] at hok
        refine ⟨hok.1, fun ⟨h1, h2, h3⟩ => ?_⟩
        have hbad : (TG.isCyclicScc (TG.sccId (TG.alpha R')) &&
            TG.isCyclicScc (TG.sccId (TG.alpha T_val)) &&
            (TG.sccId (TG.alpha R') == TG.sccId (TG.alpha T_val))) = true := by
          simp [h2, h3]
        rw [hbad] at hok; cases hok.2
  | freshDisjoint allocSite nonAlias =>
    rw [hreason] at hwit; dsimp only at hwit
    cases hrecv_c : recv with
    | constNull | constScalar _ => rw [hrecv_c] at hwit; cases hwit
    | reg rxRaw =>
      rw [hrecv_c] at hwit hrecv; dsimp only at hwit
      let rx := fn.stripCopyAliases rxRaw
      have hrx_dom := hrecv_dom rxRaw hrecv_c
      have hrx_lt : rx < fn.numRegs := hreg.copy_root_lt rxRaw hrx_dom.1
      have hrx_can : fn.stripCopyAliases rx = rx := hreg.stripCopy_idemp hrx_dom.1
      have ⟨hca_rx, _⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hks fn.numRegs rxRaw hrx_dom
      have hrx_val : tr[k_s].regs rx = some (.ptr u) := hca_rx.symm.trans hrecv
      cases hdef_rx : fn.regDef rx with
      | none => dsimp only [rx] at hdef_rx; rw [hdef_rx] at hwit; cases hwit
      | some rd =>
        have hdef_rx' : fn.regDef (fn.stripCopyAliases rxRaw) = some rd := hdef_rx
        rw [hdef_rx'] at hwit
        cases rd with
        | param _ | zeroInit | blockParam _ _ => cases hwit
        | inst defLoc =>
          dsimp only at hwit
          by_cases heq_loc : defLoc = allocSite
          · subst heq_loc
            simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at hwit
            cases hget_a : fn.getInst? defLoc with
            | none => rw [hget_a] at hwit; cases hwit
            | some allocInst =>
              rw [hget_a] at hwit; dsimp only at hwit
              simp only [Bool.and_eq_true] at hwit
              obtain ⟨⟨⟨hfresh_a, hsdom_a⟩, hunesc_a⟩, hna⟩ := hwit
              have huniq := uniqueAt_trace_induction hdom hreg hty horacle ht hinit hks hinv_prefix
                (start := some defLoc) (allowWrite := false) hrx_lt hrx_can hrx_val
                ⟨allocInst, hdef_rx, hget_a, hfresh_a, hsdom_a⟩ hunesc_a
              have hmna := prove_mayNotAlias rx (some defLoc) nonAlias hrx_lt hrx_can
                ⟨rxRaw, hrecv_c, rfl⟩ huniq
                (fun d hd => by cases hd; exact ⟨allocInst, hdef_rx, hget_a, hfresh_a, hsdom_a⟩) (hrecv_c.symm ▸ hna)
              exact AcyclicWitnessEvidence.freshDisjoint huniq.1 hmna
          · have hne : (defLoc != allocSite) = true := bne_iff_ne.mpr heq_loc
            simp only [hne, ite_true] at hwit; cases hwit
  | uniqueOwnedDisjoint nonAlias =>
    rw [hreason] at hwit; dsimp only at hwit
    cases hrecv_c : recv with
    | constNull | constScalar _ => rw [hrecv_c] at hwit; cases hwit
    | reg rxRaw =>
      rw [hrecv_c] at hwit hrecv; dsimp only at hwit
      let rx := fn.stripCopyAliases rxRaw
      have hrx_dom := hrecv_dom rxRaw hrecv_c
      have hrx_lt : rx < fn.numRegs := hreg.copy_root_lt rxRaw hrx_dom.1
      have hrx_can : fn.stripCopyAliases rx = rx := hreg.stripCopy_idemp hrx_dom.1
      have ⟨hca_rx, _⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hks fn.numRegs rxRaw hrx_dom
      have hrx_val : tr[k_s].regs rx = some (.ptr u) := hca_rx.symm.trans hrecv
      cases hdef_rx : fn.regDef rx with
      | none => dsimp only [rx] at hdef_rx; rw [hdef_rx] at hwit; cases hwit
      | some rd =>
        have hdef_rx' : fn.regDef (fn.stripCopyAliases rxRaw) = some rd := hdef_rx
        rw [hdef_rx'] at hwit
        cases rd with
        | zeroInit | blockParam _ _ => cases hwit
        | param pidx =>
          dsimp only at hwit
          cases hp : fn.params[pidx]? with
          | none => rw [hp] at hwit; cases hwit
          | some p =>
            rw [hp] at hwit; dsimp only at hwit
            simp only [Bool.and_eq_true, beq_iff_eq] at hwit
            obtain ⟨⟨hown, hunesc⟩, hna⟩ := hwit
            have huniq := uniqueAt_trace_induction hdom hreg hty horacle ht hinit hks hinv_prefix
              (start := none) (allowWrite := true) hrx_lt hrx_can hrx_val
              ⟨pidx, p, hdef_rx, hp, hown⟩ hunesc
            have hmna := prove_mayNotAlias rx none nonAlias hrx_lt hrx_can
              ⟨rxRaw, hrecv_c, rfl⟩ huniq (fun _ h => by cases h) (hrecv_c.symm ▸ hna)
            exact AcyclicWitnessEvidence.uniqueOwnedDisjoint huniq.1 hmna
        | inst defLoc =>
          dsimp only at hwit
          cases hget_d : fn.getInst? defLoc with
          | none => rw [hget_d] at hwit; cases hwit
          | some defInst =>
            rw [hget_d] at hwit; dsimp only at hwit
            simp only [Bool.and_eq_true] at hwit
            obtain ⟨⟨⟨hfresh_d, hsdom_d⟩, hunesc_d⟩, hna⟩ := hwit
            have huniq := uniqueAt_trace_induction hdom hreg hty horacle ht hinit hks hinv_prefix
              (start := some defLoc) (allowWrite := true) hrx_lt hrx_can hrx_val
              ⟨defInst, hdef_rx, hget_d, hfresh_d, hsdom_d⟩ hunesc_d
            have hmna := prove_mayNotAlias rx (some defLoc) nonAlias hrx_lt hrx_can
              ⟨rxRaw, hrecv_c, rfl⟩ huniq
              (fun d hd => by cases hd; exact ⟨defInst, hdef_rx, hget_d, hfresh_d, hsdom_d⟩) (hrecv_c.symm ▸ hna)
            exact AcyclicWitnessEvidence.uniqueOwnedDisjoint huniq.1 hmna

end WitnessAndCallBranchSoundness

/-! ## 8. Layer 3: Main Soundness Theorems (`Theorem 1` & Checked Major-GC Completeness) -/

section Theorem1MainSoundness

/-! ### 8.1 Reusable Per-Step Invariant Preservation Helpers -/

/-- `HeapSlotsTyped` is preserved across any heap transition that preserves surviving object types
    and either keeps each strong slot identical or clears it to `Val.null`. -/
theorem heapSlotsTyped_of_surv {TG : TypeGraph} {FS : FieldSchema TG} {σ σ' : SafeState}
    (hst : HeapSlotsTyped TG FS σ) (hwf' : WF TG σ')
    (hsurv : ∀ o r', σ'.heap o = some r' → ∃ r, σ.heap o = some r ∧ r'.ty = r.ty)
    (hslot_pres : ∀ o r r' s hv, σ.heap o = some r → σ'.heap o = some r' →
      r'.slots s = some hv → hv = Val.null ∨ r.slots s = some hv) :
    HeapSlotsTyped TG FS σ' := by
  intro o r' s hv T_slot ho' hslotT hr's
  obtain ⟨r, ho, hty⟩ := hsurv o r' ho'
  rcases hslot_pres o r r' s hv ho ho' hr's with rfl | hrs
  · exact Or.inl rfl
  · rcases hst o r s hv T_slot ho (hty ▸ hslotT) hrs with rfl | ⟨v, rfl, hty_v⟩
    · exact Or.inl rfl
    · right
      refine ⟨v, rfl, ?_⟩
      have hs_mem : s ∈ TG.strongSlots r'.ty := (FS.slotTy_dom r'.ty s).mp (by simp [hslotT])
      have hv_live' : v ∈ σ'.liveIds := hwf'.i3_heap_closure o r' s v ho' hs_mem hr's
      have hsome' : (σ'.heap v).isSome := (σ'.heap_dom v).mpr hv_live'
      cases hrv' : σ'.heap v with
      | none => simp [hrv'] at hsome'
      | some rv' =>
        obtain ⟨rv, hrv, htyv⟩ := hsurv v rv' hrv'
        cases hts : T_slot with
        | nominal tn =>
          rw [hts] at hty_v
          obtain ⟨rv0, hrv0, hsub0⟩ := hty_v
          rw [hrv] at hrv0; cases hrv0
          exact ⟨rv', hrv', htyv.symm ▸ hsub0⟩
        | openAny => exact ⟨rv', hrv'⟩
        | scalar | nullTy | weak _ => rw [hts] at hty_v; exact hty_v

/-- `weakTys_ok` is preserved across any heap transition keeping `weakTys` unchanged while preserving
    surviving object types and weak-CB target stability. -/
theorem weakTys_ok_of_surv {TG : TypeGraph} {σ σ' : SafeState} {wT : WeakId → Option TypeId}
    (hwk : ∀ cb wr o, σ.weakCB cb = some wr → wr.target = some o →
      ∀ t, wT cb = some t → ∃ r, σ.heap o = some r ∧ TG.IsSubtype r.ty t)
    (hwf' : WF TG σ')
    (hsurv_ty : ∀ o r r', σ.heap o = some r → σ'.heap o = some r' → r'.ty = r.ty)
    (hsurv_wk : ∀ cb wr' o, σ'.weakCB cb = some wr' → wr'.target = some o →
      ∃ wr, σ.weakCB cb = some wr ∧ wr.target = some o) :
    ∀ cb wr' o, σ'.weakCB cb = some wr' → wr'.target = some o →
      ∀ t, wT cb = some t → ∃ r', σ'.heap o = some r' ∧ TG.IsSubtype r'.ty t := by
  intro cb wr' o hcb' htar' t hwt
  obtain ⟨wr, hcb, htar⟩ := hsurv_wk cb wr' o hcb' htar'
  obtain ⟨r, hr, hsub⟩ := hwk cb wr o hcb htar t hwt
  have ho_live' : o ∈ σ'.liveIds := SafeState.isArc_mem_liveIds ((hwf'.i3_weak_closure cb wr' hcb').2 o htar')
  have hsome' : (σ'.heap o).isSome := (σ'.heap_dom o).mpr ho_live'
  cases hr' : σ'.heap o with
  | none => simp [hr'] at hsome'
  | some r' => exact ⟨r', rfl, (hsurv_ty o r r' hr hr').symm ▸ hsub⟩

/-- Evaluating an in-bounds operand preserves `nextObj`/`nextWeak` upper bounds. -/
theorem evalOperand_bounded {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction}
    {st : ExecState} (hinv : FrameInv TG FS fn st) {op : Operand} {v : CoreVal}
    (hop : ∀ r, op = .reg r → r < fn.numRegs) (heval : evalOperand st.regs op = some v) :
    (∀ o, v = .ptr o → o < st.nextObj) ∧ (∀ cb, v = .weak cb → cb < st.nextWeak) := by
  cases op with
  | constNull => simp [evalOperand] at heval; subst heval; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | constScalar _ => simp [evalOperand] at heval; subst heval; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | reg r =>
    exact ⟨fun o ho => hinv.regs_bounded.1 r (hop r rfl) o (ho ▸ heval),
           fun cb hcb => hinv.regs_bounded.2 r (hop r rfl) cb (hcb ▸ heval)⟩

/-- Any register evaluating to a runtime strong pointer `.ptr o` has a tracked canonical root. -/
theorem ptr_eval_implies_trackedRoot {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction}
    (hreg : RegDefsValid fn) {st : ExecState} (hinv : FrameInv TG FS fn st)
    {r : RegId} {o : ObjId} (hr : r < fn.numRegs)
    (hca : st.regs r = st.regs (fn.stripCopyAliases r)) (hval : st.regs r = some (.ptr o)) :
    fn.isTrackedRoot (fn.stripCopyAliases r) = true := by
  have hroot_lt := hreg.copy_root_lt r hr
  have hroot_val : st.regs (fn.stripCopyAliases r) = some (.ptr o) := hca.symm.trans hval
  have hstr := hinv.regs_ptr_strong _ hroot_lt o hroot_val
  have hnz : fn.isZeroInitReg (fn.stripCopyAliases r) = false := by
    cases hz : fn.isZeroInitReg (fn.stripCopyAliases r) with
    | false => rfl
    | true => cases hinv.zeroInit_null _ hroot_lt hz (.ptr o) hroot_val
  simp [CoreFunction.isTrackedRoot, hstr, hnz]

/-- Extract R8 linearity state before/after an instruction at `⟨st.blk, st.idx⟩`, together with
    `stepR8Inst` success, `LinSound`, `SlotBorrowSound`, and `checkR8UseOp = true` on all operands. -/
theorem step_inst_r8_extract {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction}
    (hr8 : R8Valid TG FS fn) {st : ExecState} (hinv : FrameInv TG FS fn st)
    {blk : Block} {inst : Inst} (hblk : fn.blocks[st.blk]? = some blk) (hinst : blk.insts[st.idx]? = some inst) :
    st.idx + 1 ≤ blk.insts.length ∧
    ∃ linCur linNext,
      runR8Prefix TG FS fn st.blk st.idx = some linCur ∧
      runR8Prefix TG FS fn st.blk (st.idx + 1) = some linNext ∧
      LinSound fn st linCur ∧
      SlotBorrowSound fn st linCur ∧
      PhiBorrowSound TG fn st linCur ∧
      stepR8Inst TG FS fn ⟨st.blk, st.idx⟩ inst linCur = some linNext ∧
      (∀ op ∈ CoreFunction.instOperands inst.op, checkR8UseOp fn linCur op = true) := by
  have hilt : st.idx < blk.insts.length := by
    cases hc : decide (st.idx < blk.insts.length) with
    | true => exact of_decide_eq_true hc
    | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hc))] at hinst; cases hinst
  obtain ⟨linCur, hrunCur, hlinCur, hsbCur, hpbCur⟩ := hinv.lin_sound
  obtain ⟨stEnd, hrunEnd, _, _⟩ := hr8.block_end st.blk blk hblk
  obtain ⟨linNext, hrunNext⟩ := runR8Prefix_le_some hrunEnd (st.idx + 1) hilt
  have hstep := runR8Prefix_step_eq hblk hinst hrunCur hrunNext
  have huses : ∀ op ∈ CoreFunction.instOperands inst.op, checkR8UseOp fn linCur op = true := by
    have hall : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := by
      unfold stepR8Inst at hstep
      cases h : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) with
      | true => rfl
      | false => rw [h] at hstep; simp at hstep
    exact List.all_eq_true.mp hall
  exact ⟨hilt, linCur, linNext, hrunCur, hrunNext, hlinCur, hsbCur, hpbCur, hstep, huses⟩

private theorem g_heap_edges_mono_of_surv {TG : TypeGraph} {σ σ' : SafeState}
    (hlive : ∀ x ∈ σ.liveIds, x ∈ σ'.liveIds)
    (hsurv : ∀ u ru, σ.heap u = some ru → ∃ ru', σ'.heap u = some ru' ∧ ru'.ty = ru.ty ∧ ru'.slots = ru.slots) :
    ∀ e ∈ (σ.G_heap TG).edges, e ∈ (σ'.G_heap TG).edges := by
  intro e he
  obtain ⟨ru, hru, hslot, hsl, hdst_live⟩ := SafeState.mem_heapEdges_iff.mp he
  obtain ⟨ru', hru', hty', hsl'⟩ := hsurv e.src ru hru
  exact SafeState.mem_heapEdges_iff.mpr ⟨ru', hru', hty'.symm ▸ hslot, hsl'.symm ▸ hsl, hlive e.dst hdst_live⟩

private theorem phiBorrowSound_of_mono_step {TG : TypeGraph} {fn : CoreFunction}
    {st st' : ExecState} {lin lin' : RegId → LinState}
    (hpb : PhiBorrowSound TG fn st lin)
    (hext : st'.extRoots = st.extRoots)
    (hreg_phi : ∀ r < fn.numRegs, fn.stripCopyAliases r = r → fn.isPhiBorrowDef r = true →
      st'.regs r = st.regs r ∧ (lin' r = .borrowed 0 → lin r = .borrowed 0))
    (hrc_ge : ∀ w, regRootCount fn st.regs st.ownedMult w ≤ regRootCount fn st'.regs st'.ownedMult w)
    (hlive_sub : ∀ x ∈ st.heap.liveIds, x ∈ st'.heap.liveIds)
    (hedge_sub : ∀ e ∈ (st.heap.G_heap TG).edges, e ∈ (st'.heap.G_heap TG).edges) :
    PhiBorrowSound TG fn st' lin' := by
  intro r hr hcan hphi h0 o ho
  obtain ⟨hreq, hl0⟩ := hreg_phi r hr hcan hphi
  obtain ⟨w, hw, hreach, ho_live⟩ := hpb r hr hcan hphi (hl0 h0) o (hreq ▸ ho)
  refine ⟨w, by rw [hext]; have := hrc_ge w; omega, ?_, hlive_sub o ho_live⟩
  exact reach_preserved_of_edges_ne_target hreach (fun e he _ => hedge_sub e he)

private theorem phiBorrowSound_of_setReg_mono {TG : TypeGraph} {fn : CoreFunction}
    (hreg : RegDefsValid fn)
    {st st' : ExecState} {blk : Block} {inst : Inst} {dst : RegId} {v : CoreVal}
    {lin : RegId → LinState} {ls : LinState}
    (hblk : fn.blocks[st.blk]? = some blk) (hinst : blk.insts[st.idx]? = some inst)
    (hdst : inst.dst = some dst)
    (hpb : PhiBorrowSound TG fn st lin)
    (hext : st'.extRoots = st.extRoots)
    (hregs : st'.regs = setReg st.regs dst v)
    (hrc_ge : ∀ w, regRootCount fn st.regs st.ownedMult w ≤ regRootCount fn st'.regs st'.ownedMult w)
    (hlive_sub : ∀ x ∈ st.heap.liveIds, x ∈ st'.heap.liveIds)
    (hedge_sub : ∀ e ∈ (st.heap.G_heap TG).edges, e ∈ (st'.heap.G_heap TG).edges) :
    PhiBorrowSound TG fn st' (setLin (severOnDef fn dst lin) dst ls) :=
  phiBorrowSound_of_mono_step hpb hext
    (fun r _ hcan hphi => by
      have hne := isPhiBorrowDef_ne_inst_dst hreg hblk hinst hdst hcan hphi
      have hbf := beq_eq_false_iff_ne.mpr hne
      have hnsb := isPhiBorrowDef_slotBorrowOf_none hcan hphi
      refine ⟨by rw [hregs]; simp [setReg, hbf], fun h0 => ?_⟩
      simp only [setLin, hbf, Bool.false_eq_true, ite_false] at h0
      unfold severOnDef at h0; rw [hnsb] at h0; exact h0)
    hrc_ge hlive_sub hedge_sub

private theorem reach_preserved_of_multiRoundSoundSpec {TG : TypeGraph} {σ σ' : SafeState}
    (hm : MultiRoundSoundSpec TG σ σ') :
    ∀ {x y : ObjId}, SafeState.Reach_heap TG σ x → Reach (σ.G_heap TG) x y →
      Reach (σ'.G_heap TG) x y ∧ y ∈ σ'.liveIds := by
  intro x y hx hreach
  induction hreach with
  | refl => exact ⟨Reach.refl _, hm.reach_sub_live _ hx⟩
  | @step a b c hadj _ ih =>
    obtain ⟨e, he, rfl, rfl⟩ := hadj
    obtain ⟨ra, hra, hslot, hsl, hb_live⟩ := SafeState.mem_heapEdges_iff.mp he
    have hb_reach : SafeState.Reach_heap TG σ e.dst := by
      obtain ⟨_, r0, hr0, hwalk⟩ := hx
      exact ⟨hb_live, r0, hr0, hwalk.trans (Reach.single ⟨e, he, rfl, rfl⟩)⟩
    have ha_live' : e.src ∈ σ'.liveIds := hm.reach_sub_live e.src hx
    have hb_live' : e.dst ∈ σ'.liveIds := hm.reach_sub_live e.dst hb_reach
    have hsome' : (σ'.heap e.src).isSome := (σ'.heap_dom e.src).mpr ha_live'
    cases hra' : σ'.heap e.src with
    | none => simp [hra'] at hsome'
    | some ra' =>
      obtain ⟨ra0, hra0, hty0, _, hsl0, _⟩ := hm.surv_pres e.src ha_live' ra' hra'
      rw [hra] at hra0; cases hra0
      have he' : e ∈ (σ'.G_heap TG).edges :=
        SafeState.mem_heapEdges_iff.mpr ⟨ra', hra', hty0.symm ▸ hslot, hsl0.symm ▸ hsl, hb_live'⟩
      obtain ⟨hrest, hc_live'⟩ := ih hb_reach
      exact ⟨Reach.step ⟨e, he', rfl, rfl⟩ hrest, hc_live'⟩

private theorem g_heap_edges_mono_of_eq_live {TG : TypeGraph} {σ σ' : SafeState}
    (hlive : σ'.liveIds = σ.liveIds)
    (hsurv : ∀ u ru', σ'.heap u = some ru' → ∃ ru, σ.heap u = some ru ∧ ru'.ty = ru.ty ∧ ru'.slots = ru.slots) :
    ∀ e ∈ (σ.G_heap TG).edges, e ∈ (σ'.G_heap TG).edges :=
  g_heap_edges_mono_of_surv (fun x hx => hlive.symm ▸ hx) (fun u ru hru => by
    have hu' : u ∈ σ'.liveIds := hlive.symm ▸ (σ.heap_dom u).mp (by simp [hru])
    have hsome' : (σ'.heap u).isSome := (σ'.heap_dom u).mpr hu'
    cases hru' : σ'.heap u with
    | none => simp [hru'] at hsome'
    | some ru' =>
      obtain ⟨ru0, hru0, hty0, hsl0⟩ := hsurv u ru' hru'
      rw [hru] at hru0; cases hru0
      exact ⟨ru', rfl, hty0, hsl0⟩)

private theorem severAllPhiBorrows_severOnWrite_comm {TG : TypeGraph} {FS : FieldSchema TG}
    {fn : CoreFunction} {recv : Operand} {slot : SlotId} {lin : RegId → LinState} :
    severAllPhiBorrows fn (severOnWrite TG FS fn recv slot lin) =
    severOnWrite TG FS fn recv slot (severAllPhiBorrows fn lin) := by
  funext r
  unfold severAllPhiBorrows severOnWrite
  by_cases hphi : fn.isPhiBorrowDef r = true
  · have hnsb : fn.slotBorrowOf r = none := by
      simp only [CoreFunction.isPhiBorrowDef] at hphi
      simp only [CoreFunction.slotBorrowOf]
      cases hd : fn.regDef (fn.stripCopyAliases r) with
      | none => simp [hd] at hphi
      | some rd =>
        cases rd with
        | blockParam _ _ => simp
        | param _ | zeroInit | inst _ => simp [hd] at hphi
    simp only [hphi, hnsb, ite_true]
  · have hphiF : fn.isPhiBorrowDef r = false := Bool.eq_false_iff.mpr hphi
    simp only [hphiF, Bool.false_eq_true, ite_false]

/-! ### 8.1b Reusable `SlotBorrowSound` Preservation Combinators -/

private theorem slotBorrowOf_recv_lt {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction}
    (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    {r bRecv : RegId} {bSlot : SlotId} (_hr : r < fn.numRegs)
    (hsb : fn.slotBorrowOf r = some (bRecv, bSlot)) :
    bRecv < fn.numRegs ∧ fn.stripCopyAliases bRecv = bRecv := by
  unfold CoreFunction.slotBorrowOf at hsb
  dsimp only at hsb
  cases hd : fn.regDef (fn.stripCopyAliases r) with
  | none => rw [hd] at hsb; cases hsb
  | some rd =>
    rw [hd] at hsb
    cases rd with
    | param _ | zeroInit | blockParam _ _ => cases hsb
    | inst d =>
      dsimp only at hsb
      cases hget : fn.getInst? d with
      | none => rw [hget] at hsb; cases hsb
      | some instD =>
        rw [hget] at hsb; dsimp only at hsb
        cases hop : instD.op <;> rw [hop] at hsb
        all_goals try cases hsb
        rename_i recvOp _
        cases recvOp with
        | constNull | constScalar _ => cases hsb
        | reg recvR =>
          cases hsb
          have ⟨blkD, hblkD, hinstD⟩ : ∃ blkD, fn.blocks[d.block]? = some blkD ∧ blkD.insts[d.index]? = some instD := by
            unfold CoreFunction.getInst? at hget
            cases hb : fn.blocks[d.block]? with
            | none => rw [hb] at hget; cases hget
            | some b => rw [hb] at hget; exact ⟨b, rfl, hget⟩
          have hdomR : RegDomLoc fn recvR d := operandDominatesInst_to_regDomLoc
            (hty.inst_ops_dom d.block blkD d.index instD hblkD hinstD (.reg recvR) (by rw [hop]; exact List.mem_cons_self ..))
          exact ⟨hreg.copy_root_lt recvR hdomR.1, hreg.stripCopy_idemp hdomR.1⟩

private theorem slotBorrowOf_none_of_inst_ne {fn : CoreFunction}
    {dst : RegId} {loc : InstLoc} {blk : Block} {inst : Inst}
    (hcan : fn.stripCopyAliases dst = dst)
    (hdef : fn.regDef dst = some (.inst loc))
    (hblk : fn.blocks[loc.block]? = some blk)
    (hinst : blk.insts[loc.index]? = some inst)
    (hne : ∀ recv slot, inst.op ≠ .borrowFieldLoad recv slot) :
    fn.slotBorrowOf dst = none := by
  unfold CoreFunction.slotBorrowOf CoreFunction.getInst?
  rw [hcan]; dsimp only; rw [hdef]; dsimp only; rw [hblk]; dsimp only; rw [hinst]; dsimp only
  cases hop : inst.op with
  | borrowFieldLoad recv slot => exact absurd hop (hne recv slot)
  | _ => rfl

private theorem slotBorrowSound_of_same_regs_surv_slots {TG : TypeGraph} {FS : FieldSchema TG}
    {fn : CoreFunction} {st st' : ExecState} {lin lin' : RegId → LinState}
    (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    (hinv : FrameInv TG FS fn st) (hsb : SlotBorrowSound fn st lin)
    (hregs : st'.regs = st.regs)
    (hlin_inv : ∀ r < fn.numRegs, fn.stripCopyAliases r = r → ∀ k, lin' r = .borrowed k → ∃ k', lin r = .borrowed k')
    (hslots : ∀ u ru', u < st.nextObj → st'.heap.heap u = some ru' → ∃ ru, st.heap.heap u = some ru ∧ ru'.slots = ru.slots) :
    SlotBorrowSound fn st' lin' := by
  intro r hr hcan ⟨k, hk⟩ bRecv bSlot hsbR o ho
  obtain ⟨k', hk'⟩ := hlin_inv r hr hcan k hk
  obtain ⟨u, hu, hsu⟩ := hsb r hr hcan ⟨k', hk'⟩ bRecv bSlot hsbR o (hregs ▸ ho)
  have hbRecv_lt := (slotBorrowOf_recv_lt hreg hty hr hsbR).1
  have hu_lt := hinv.regs_bounded.1 bRecv hbRecv_lt u hu
  refine ⟨u, hregs.symm ▸ hu, fun ru' hru' => ?_⟩
  obtain ⟨ru, hru, hsl⟩ := hslots u ru' hu_lt hru'
  rw [hsl]; exact hsu ru hru

private theorem slotBorrowSound_of_setReg_nonSlotBorrow {TG : TypeGraph} {FS : FieldSchema TG}
    {fn : CoreFunction} {st st' : ExecState} {dst : RegId} {v : CoreVal}
    {lin lin1 : RegId → LinState} {newState : LinState}
    (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    (hinv : FrameInv TG FS fn st) (hsb : SlotBorrowSound fn st lin)
    (hnbfl : fn.slotBorrowOf dst = none)
    (hregs : st'.regs = setReg st.regs dst v)
    (hlin1_inv : ∀ r < fn.numRegs, fn.stripCopyAliases r = r → ∀ k, lin1 r = .borrowed k → ∃ k', lin r = .borrowed k')
    (hslots : ∀ u ru', u < st.nextObj → st'.heap.heap u = some ru' → ∃ ru, st.heap.heap u = some ru ∧ ru'.slots = ru.slots) :
    SlotBorrowSound fn st' (setLin (severOnDef fn dst lin1) dst newState) := by
  intro r hr hcan ⟨k, hk⟩ bRecv bSlot hsbR o ho
  by_cases hrd : r = dst
  · subst hrd; rw [hnbfl] at hsbR; cases hsbR
  · have hbf := beq_eq_false_iff_ne.mpr hrd
    rw [hregs] at ho; simp only [setReg, hbf, Bool.false_eq_true, ite_false] at ho
    simp only [setLin, hbf, Bool.false_eq_true, ite_false] at hk
    unfold severOnDef at hk; rw [hsbR] at hk; dsimp only at hk
    by_cases hbd : bRecv = dst
    · subst hbd; simp only [beq_self_eq_true, ite_true] at hk
      exact absurd hk (severSlotState_ne_borrowed _ _)
    · have hbf2 := beq_eq_false_iff_ne.mpr hbd
      simp only [hbf2, Bool.false_eq_true, ite_false] at hk
      obtain ⟨k', hk'⟩ := hlin1_inv r hr hcan k hk
      obtain ⟨u, hu, hsu⟩ := hsb r hr hcan ⟨k', hk'⟩ bRecv bSlot hsbR o ho
      have hbRecv_lt := (slotBorrowOf_recv_lt hreg hty hr hsbR).1
      have hu_lt := hinv.regs_bounded.1 bRecv hbRecv_lt u hu
      refine ⟨u, by rw [hregs]; simp only [setReg, hbf2, Bool.false_eq_true, ite_false]; exact hu, fun ru' hru' => ?_⟩
      obtain ⟨ru, hru, hsl⟩ := hslots u ru' hu_lt hru'
      rw [hsl]; exact hsu ru hru

private theorem slotBorrowSound_of_slotWrite {TG : TypeGraph} {FS : FieldSchema TG}
    {fn : CoreFunction} {st st' : ExecState} {lin lin1 : RegId → LinState}
    {writeRecv : Operand} {writeSlot : SlotId} {u_w : ObjId} {ru_w : ObjRecord} {T_w : TypeId}
    (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    (hinv : FrameInv TG FS fn st) (hsb : SlotBorrowSound fn st lin)
    (hregs : st'.regs = st.regs)
    (hwr_ty : fn.opTy writeRecv = .nominal T_w)
    (hru_w : st.heap.heap u_w = some ru_w)
    (hsub_w : TG.IsSubtype ru_w.ty T_w)
    (hlin1_inv : ∀ r < fn.numRegs, fn.stripCopyAliases r = r → ∀ k, lin1 r = .borrowed k → ∃ k', lin r = .borrowed k')
    (hslots : ∀ u ru', st'.heap.heap u = some ru' →
      ∃ ru, st.heap.heap u = some ru ∧ ∀ s, (u ≠ u_w ∨ s ≠ writeSlot) → ru'.slots s = ru.slots s) :
    SlotBorrowSound fn st' (severOnWrite TG FS fn writeRecv writeSlot lin1) := by
  intro r hr hcan ⟨k, hk⟩ bRecv bSlot hsbR o ho
  unfold severOnWrite at hk; rw [hsbR] at hk; dsimp only at hk
  cases hconf : slotBorrowConflictsWithWrite TG FS fn writeRecv writeSlot bRecv bSlot with
  | true =>
    rw [hconf] at hk; simp only [ite_true] at hk
    exact absurd hk (severSlotState_ne_borrowed _ _)
  | false =>
    rw [hconf] at hk; simp only [Bool.false_eq_true, ite_false] at hk
    obtain ⟨k', hk'⟩ := hlin1_inv r hr hcan k hk
    obtain ⟨u, hu, hsu⟩ := hsb r hr hcan ⟨k', hk'⟩ bRecv bSlot hsbR o (hregs ▸ ho)
    refine ⟨u, hregs.symm ▸ hu, fun ru' hru' => ?_⟩
    obtain ⟨ru, hru, hslot_eq⟩ := hslots u ru' hru'
    unfold slotBorrowConflictsWithWrite at hconf
    by_cases hseq : bSlot = writeSlot
    · subst hseq
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hwr_ty] at hconf
      cases hbt : fn.regTy bRecv with
      | nominal T_b =>
        rw [hbt] at hconf; dsimp only at hconf
        have hdisj_b : classesDisjointBool TG FS T_b T_w = true := by
          cases h : classesDisjointBool TG FS T_b T_w with | true => rfl | false => rw [h] at hconf; cases hconf
        unfold classesDisjointBool at hdisj_b
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdisj_b
        have hdisj : StaticTypesDisjoint TG T_b T_w :=
          (single_inheritance_disjoint_iff TG T_b T_w).mpr
            ⟨(fun hsub => by have := FS.subtype_complete T_b T_w hsub; rw [this] at hdisj_b; cases hdisj_b.1),
             (fun hsub => by have := FS.subtype_complete T_w T_b hsub; rw [this] at hdisj_b; cases hdisj_b.2)⟩
        have hbRecv_lt := (slotBorrowOf_recv_lt hreg hty hr hsbR).1
        have hu_live : u ∈ st.heap.liveIds := (st.heap.heap_dom u).mp (by simp [hru])
        have hu_dyn := hinv.regs_ty_live bRecv hbRecv_lt (.ptr u) hu
          (fun _ h => by cases h; exact hu_live) (fun _ h => by cases h)
        rw [hbt] at hu_dyn
        obtain ⟨ru0, hru0, hsub_b⟩ := hu_dyn
        rw [hru] at hru0; cases hru0
        have hne_u : u ≠ u_w := by
          intro heq; subst heq
          rw [hru_w] at hru; cases hru
          exact hdisj ru_w.ty ru_w.ty hsub_b hsub_w rfl
        rw [hslot_eq bSlot (Or.inl hne_u)]
        exact hsu ru hru
      | scalar | nullTy | openAny | weak _ => rw [hbt] at hconf; cases hconf
    · rw [hslot_eq bSlot (Or.inr hseq)]
      exact hsu ru hru

/-- Index-aligned evaluation extraction from `evalOperands`. -/
theorem evalOperands_nth {regs : RegId → Option CoreVal} :
    ∀ (args : List Operand) (vals : List CoreVal),
      evalOperands regs args = some vals →
      args.length = vals.length ∧
      ∀ (i : Nat) (v : CoreVal), vals[i]? = some v →
        ∃ a, args[i]? = some a ∧ evalOperand regs a = some v := by
  intro args
  induction args with
  | nil =>
    intro vals h; simp only [evalOperands, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ _ hv => by cases hv⟩
  | cons a restA ih =>
    intro vals h
    unfold evalOperands at h
    cases ha : evalOperand regs a with
    | none => rw [ha] at h; cases h
    | some v0 =>
      rw [ha] at h
      cases hr : evalOperands regs restA with
      | none => rw [hr] at h; cases h
      | some restV =>
        rw [hr] at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨hlen, hnth⟩ := ih restV hr
        refine ⟨by simp [hlen], fun i v hv => ?_⟩
        cases i with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv; exact ⟨a, rfl, ha⟩
        | succ i' => exact hnth i' v hv

/-- Helper: any `MinorGC` or `MajorGC` transition satisfying `MultiRoundSoundSpec` preserves `FrameInv`. -/
theorem step_gc_frameInv {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction}
    {st : ExecState} (hinv : FrameInv TG FS fn st) {heap' : SafeState}
    (hm : MultiRoundSoundSpec TG st.heap heap') :
    FrameInv TG FS fn { st with heap := heap' } := by
  have hsurv_ty : ∀ o r r', st.heap.heap o = some r → heap'.heap o = some r' → r'.ty = r.ty := by
    intro o r r' hr hr'
    have ho' : o ∈ heap'.liveIds := (heap'.heap_dom o).mp (by simp [hr'])
    obtain ⟨r0, hr0, hty, _, _, _⟩ := hm.surv_pres o ho' r' hr'
    rw [hr] at hr0; cases hr0; exact hty
  have hsurv_wk : ∀ cb wr' o, heap'.weakCB cb = some wr' → wr'.target = some o →
      ∃ wr, st.heap.weakCB cb = some wr ∧ wr.target = some o := by
    intro cb wr' o hcb' htar'
    rw [hm.weakCB_spec cb] at hcb'
    cases hcb : st.heap.weakCB cb with
    | none => rw [hcb] at hcb'; cases hcb'
    | some wr =>
      rw [hcb] at hcb'; simp only [Option.map_some, Option.some.injEq] at hcb'
      cases htar : wr.target with
      | none => rw [htar] at hcb'; subst hcb'; rw [htar] at htar'; cases htar'
      | some o0 =>
        rw [htar] at hcb'
        by_cases hlive : o0 ∈ heap'.liveIds
        · simp only [hlive, ite_true] at hcb'; subst hcb'; rw [htar] at htar'; cases htar'; exact ⟨wr, rfl, htar⟩
        · simp only [hlive, ite_false] at hcb'; subst hcb'; cases htar'
  refine {
    wf := hm.wf'
    weak_flag := fun cb wr' o r' hcb' htar' hr' => by
      obtain ⟨wr, hcb, htar⟩ := hsurv_wk cb wr' o hcb' htar'
      have ho' : o ∈ heap'.liveIds := (heap'.heap_dom o).mp (by rw [hr']; rfl)
      obtain ⟨r, hr, _, _, _, hhw⟩ := hm.surv_pres o ho' r' hr'
      exact hhw.trans (hinv.weak_flag cb wr o r hcb htar hr)
    heap_slots_typed := heapSlotsTyped_of_surv hinv.heap_slots_typed hm.wf'
      (fun o r' hr' => by
        have ho' : o ∈ heap'.liveIds := (heap'.heap_dom o).mp (by rw [hr']; rfl)
        obtain ⟨r, hr, hty, _, _, _⟩ := hm.surv_pres o ho' r' hr'
        exact ⟨r, hr, hty⟩)
      (fun o r r' s hv hr hr' hrs' => by
        have ho' : o ∈ heap'.liveIds := (heap'.heap_dom o).mp (by rw [hr']; rfl)
        obtain ⟨r0, hr0, _, _, hsl, _⟩ := hm.surv_pres o ho' r' hr'
        rw [hr] at hr0; cases hr0; exact Or.inr (hsl ▸ hrs'))
    pc_valid := hinv.pc_valid
    lin_sound := by
      obtain ⟨linCur, hrun, hlin, hsb, hpb⟩ := hinv.lin_sound
      refine ⟨linCur, hrun, hlin, fun r hr hcan hbor bRecv bSlot hsbR o ho => ?_,
        fun r hr hcan hphi h0 o ho => ?_⟩
      · obtain ⟨u, hu, hsu⟩ := hsb r hr hcan hbor bRecv bSlot hsbR o ho
        refine ⟨u, hu, fun ru' hru' => ?_⟩
        have hu' : u ∈ heap'.liveIds := (heap'.heap_dom u).mp (by rw [hru']; rfl)
        obtain ⟨ru, hru, _, _, hsl, _⟩ := hm.surv_pres u hu' ru' hru'
        rw [hsl]; exact hsu ru hru
      · obtain ⟨w, hw_pos, hreach, _⟩ := hpb r hr hcan hphi h0 o ho
        have hw_root : st.heap.roots w ≥ 1 := by rw [hinv.root_partition w]; exact hw_pos
        have hw_live : w ∈ st.heap.liveIds := hinv.wf.i3_root_closure w hw_root
        have ⟨hreach', ho_live'⟩ := reach_preserved_of_multiRoundSoundSpec hm ⟨hw_live, w, hw_root, Reach.refl w⟩ hreach
        exact ⟨w, hw_pos, hreach', ho_live'⟩
    fresh_bounds := ⟨fun o ho => hinv.fresh_bounds.1 o (hm.sub.1 o ho),
                     fun cb hcb => hinv.fresh_bounds.2 cb (hm.weakIds_eq ▸ hcb)⟩
    regs_bounded := hinv.regs_bounded
    weakTys_ok := weakTys_ok_of_surv hinv.weakTys_ok hm.wf' hsurv_ty hsurv_wk
    root_partition := fun o => (congrFun hm.roots_eq o).trans (hinv.root_partition o)
    zeroInit_null := hinv.zeroInit_null
    extPinned_root := hinv.extPinned_root
    regs_ty_live := regs_ty_live_of_heap_step hinv hm.wf' hsurv_ty
      (fun cb wr' o _ hcb' htar' => hsurv_wk cb wr' o hcb' htar')
      (fun o ho _ => hm.sub.1 o ho)
      (fun cb hcb _ => hm.weakIds_eq ▸ hcb)
    regs_ptr_strong := hinv.regs_ptr_strong
    regs_weak_ty := hinv.regs_weak_ty
    ret_ty_ok := fun rv hrv hp hw => by
      have hpre := hinv.ret_ty_ok rv hrv
        (fun o ho => hm.sub.1 o (hp o ho))
        (fun cb hcb => hm.weakIds_eq ▸ hw cb hcb)
      cases rv with
      | scalar _ => cases hrt : fn.retTy <;> rw [hrt] at hpre <;> exact hpre
      | null => cases hrt : fn.retTy <;> rw [hrt] at hpre <;> exact hpre
      | ptr o =>
        have ho' : o ∈ heap'.liveIds := hp o rfl
        have hsome' : (heap'.heap o).isSome := (heap'.heap_dom o).mpr ho'
        cases hr' : heap'.heap o with
        | none => simp [hr'] at hsome'
        | some r' =>
          cases hrt : fn.retTy with
          | nominal Tid =>
            rw [hrt] at hpre; obtain ⟨r0, hr0, hsub⟩ := hpre
            exact ⟨r', hr', (hsurv_ty o r0 r' hr0 hr').symm ▸ hsub⟩
          | openAny => exact ⟨r', hr'⟩
          | scalar | nullTy | weak _ => rw [hrt] at hpre; exact hpre
      | weak cb =>
        have hcb' : cb ∈ heap'.weakIds := hw cb rfl
        cases hrt : fn.retTy with
        | weak wt =>
          rw [hrt] at hpre
          refine ⟨hcb', fun wr' o hcb_eq htar t hwt => ?_⟩
          obtain ⟨wr, hwr0, htar0⟩ := hsurv_wk cb wr' o hcb_eq htar
          obtain ⟨r0, hr0, hsub0⟩ := hpre.2 wr o hwr0 htar0 t hwt
          have ho_live' : o ∈ heap'.liveIds := SafeState.isArc_mem_liveIds ((hm.wf'.i3_weak_closure cb wr' hcb_eq).2 o htar)
          have hsome' : (heap'.heap o).isSome := (heap'.heap_dom o).mpr ho_live'
          cases hr' : heap'.heap o with
          | none => simp [hr'] at hsome'
          | some r' => exact ⟨r', rfl, (hsurv_ty o r0 r' hr0 hr').symm ▸ hsub0⟩
        | scalar | nullTy | nominal _ | openAny => rw [hrt] at hpre; exact hpre
  }

/-- Helper: `Jump` / `CondBranch` edge transfer preserves full `FrameInv`. -/
theorem step_branch_frameInv {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} (hdom : DomValid fn) (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    (hr8 : R8Valid TG FS fn) (horacle : CallOracleSound TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0) (hinitI : (tr[0]'(ht.nonempty)).idx = 0)
    {k : Nat} (hk : k < tr.length)
    (hinv_prefix : ∀ j (hj : j ≤ k), FrameInv TG FS fn (tr[j]'(Nat.lt_of_le_of_lt hj hk)))
    {blk tblk : Block} {tgt : BlockId} {args : List Operand}
    {regs' : RegId → Option CoreVal} {m' : RegId → Nat}
    (hblk : fn.blocks[tr[k].blk]? = some blk)
    (hend : tr[k].idx = blk.insts.length)
    (hedge : (tgt, args) ∈ CoreFunction.termEdges blk.term)
    (htarget : fn.blocks[tgt]? = some tblk)
    (hargs_dom : ∀ a ∈ args, fn.operandDominatesTerm a tr[k].blk = true)
    (hargs_sub : ∀ (i : Nat) (a : Operand) (bp : BlockParam), args[i]? = some a → tblk.params[i]? = some bp → SubStaticTy TG (fn.opTy a) bp.ty)
    (happly : applyBranchArgs fn tr[k].regs tr[k].ownedMult tblk.params args = some (regs', m')) :
    FrameInv TG FS fn { tr[k] with blk := tgt, idx := 0, regs := regs', ownedMult := m' } := by
  let st := tr[k]
  have hinv_k : FrameInv TG FS fn st := hinv_prefix k (Nat.le_refl k)
  obtain ⟨stEnd, hrunEnd, _, hedgR8⟩ := hr8.block_end st.blk blk hblk
  obtain ⟨linCur, hrunCur, hlinCur, hsbCur, hpbCur⟩ := hinv_k.lin_sound
  rw [hend] at hrunCur
  rw [hrunCur] at hrunEnd; cases hrunEnd
  obtain ⟨stC, stT, hcons, hbind, hleT⟩ := hedgR8 tgt args tblk hedge htarget
  unfold consumeBranchLin at hcons
  cases hcmov : consumeBranchMovesLin fn tblk.params args stEnd with
  | none => rw [hcmov] at hcons; cases hcons
  | some stM =>
    rw [hcmov] at hcons; dsimp only at hcons
    cases hcb : checkBranchBorrowsLin fn stM tblk.params args with
    | false => rw [hcb] at hcons; cases hcons
    | true =>
      rw [hcb] at hcons; simp only [ite_true, Option.some.injEq] at hcons; subst hcons
      unfold applyBranchArgs at happly
      by_cases hlen : (tblk.params.length != args.length) = true
      · simp [hlen] at happly
      · simp only [hlen, Bool.false_eq_true, ite_false] at happly
        have hlen_eq : tblk.params.length = args.length := by
          cases hc : decide (tblk.params.length = args.length) with
          | true => exact of_decide_eq_true hc
          | false =>
            have hne : (tblk.params.length != args.length) = true := bne_iff_ne.mpr (of_decide_eq_false hc)
            exact absurd hne hlen
        cases hev : evalOperands st.regs args with
        | none => rw [hev] at happly; cases happly
        | some vals =>
          rw [hev] at happly; simp only [Option.some.injEq] at happly
          have hregs' : (bindBranchParams tblk.params vals st.regs (consumeBranchMults fn tblk.params args st.ownedMult)).1 = regs' :=
            congrArg Prod.fst happly
          have hm' : (bindBranchParams tblk.params vals st.regs (consumeBranchMults fn tblk.params args st.ownedMult)).2 = m' :=
            congrArg Prod.snd happly
          obtain ⟨hvals_len, hvals_nth⟩ := evalOperands_nth args vals hev
          have hdoms_a : ∀ a ∈ args, ∀ r, a = .reg r → r < fn.numRegs ∧ st.regs r = st.regs (fn.stripCopyAliases r) := by
            intro a ha r hr; subst hr
            have hdl := operandDominatesTerm_to_regDomLoc hreg hblk (hargs_dom (.reg r) ha)
            have hdl' : RegDomLoc fn r ⟨tr[k].blk, tr[k].idx⟩ := by rw [hend]; exact hdl
            have ⟨hca, _⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hk fn.numRegs r hdl'
            exact ⟨hdl.1, hca⟩
          have hconsS := consumeBranchMovesLin_sound hreg hinv_k tblk.params args vals stEnd stM st.ownedMult hev hdoms_a hlinCur hcmov
          have hsbM : SlotBorrowSound fn st stM :=
            fun r hr hcan ⟨j, hj⟩ bRecv bSlot hsbR o ho =>
              hsbCur r hr hcan (hconsS.2.2.2.1 r j hj) bRecv bSlot hsbR o ho
          have hsbC : SlotBorrowSound fn { st with regs := st.regs, ownedMult := consumeBranchMults fn tblk.params args st.ownedMult } stM := hsbM
          have hpbM : PhiBorrowSoundWithMult TG fn st (consumeBranchMults fn tblk.params args st.ownedMult) stM := by
            rcases hconsS.2.2.2.2 with ⟨heq_st, heq_m⟩ | hno_phi
            · rw [heq_st, heq_m]; exact hpbCur
            · intro r _ _ hphi h0 _ _
              exact absurd h0 (hno_phi r hphi 0)
          have hbpOk : ∀ bp ∈ tblk.params, bp.reg < fn.numRegs ∧ fn.stripCopyAliases bp.reg = bp.reg ∧ fn.slotBorrowOf bp.reg = none := by
            intro bp hbp
            obtain ⟨ibp, hibp, hgbp⟩ := List.getElem_of_mem hbp
            have hok := hreg.bparam_ok tgt tblk ibp bp htarget (List.getElem?_eq_getElem hibp ▸ congrArg some hgbp)
            have hsn : fn.stepCopyAlias bp.reg = none := by
              unfold CoreFunction.stepCopyAlias; rw [hok.2.1]
            have hcan := hreg.copy_self_of_none bp.reg hok.1 hsn
            have hnbfl : fn.slotBorrowOf bp.reg = none := by
              unfold CoreFunction.slotBorrowOf; rw [hcan]; dsimp only; rw [hok.2.1]
            exact ⟨hok.1, hcan, hnbfl⟩
          have hbindS := bindBranchParams_sound (st := st) tblk.params vals st.regs
            (consumeBranchMults fn tblk.params args st.ownedMult) stM stT
            (hlen_eq.trans hvals_len) hbpOk hconsS.1 hsbC hbind
          -- Index-aligned typing lookup for any `(bp, v) ∈ tblk.params.zip vals`
          have hzip_info : ∀ bp v, (bp, v) ∈ tblk.params.zip vals →
              ∃ (i : Nat) (a : Operand), tblk.params[i]? = some bp ∧ args[i]? = some a ∧ evalOperand st.regs a = some v ∧
                fn.regTy bp.reg = bp.ty ∧ SubStaticTy TG (fn.opTy a) bp.ty ∧
                (∀ r, a = .reg r → r < fn.numRegs) ∧ fn.isZeroInitReg bp.reg = false := by
            intro bp v hmem
            obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
            simp only [List.length_zip] at hi
            have hi_bp : i < tblk.params.length := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
            have hi_v : i < vals.length := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
            have hpair : tblk.params[i] = bp ∧ vals[i] = v := by simpa [List.getElem_zip] using hget
            have hbp_i : tblk.params[i]? = some bp := by rw [List.getElem?_eq_getElem hi_bp, hpair.1]
            have hv_i : vals[i]? = some v := by rw [List.getElem?_eq_getElem hi_v, hpair.2]
            obtain ⟨a, ha_i, ha_ev⟩ := hvals_nth i v hv_i
            have hok := hreg.bparam_ok tgt tblk i bp htarget hbp_i
            have hsub := hargs_sub i a bp ha_i hbp_i
            have ha_mem : a ∈ args := List.mem_of_getElem? ha_i
            have hnz : fn.isZeroInitReg bp.reg = false := by unfold CoreFunction.isZeroInitReg; rw [hok.2.1]
            exact ⟨i, a, hbp_i, ha_i, ha_ev, hok.2.2.1, hsub, fun r hr => (hdoms_a a ha_mem r hr).1, hnz⟩
          refine {
            wf := hinv_k.wf
            weak_flag := hinv_k.weak_flag
            heap_slots_typed := hinv_k.heap_slots_typed
            pc_valid := ⟨tblk, htarget, Nat.zero_le _⟩
            lin_sound := ⟨fn.linIn tgt, rfl, ?_⟩
            fresh_bounds := hinv_k.fresh_bounds
            regs_bounded := ⟨fun r hr o hro => ?_, fun r hr cb hcb => ?_⟩
            weakTys_ok := hinv_k.weakTys_ok
            root_partition := fun o => ?_
            zeroInit_null := fun r hr hz v hv => ?_
            extPinned_root := fun r hr hcan hpin o ho => ?_
            regs_ty_live := fun r hr v hv hp hw => ?_
            regs_ptr_strong := fun r hr o ho => ?_
            regs_weak_ty := fun r hr cb hcb => ?_
            ret_ty_ok := hinv_k.ret_ty_ok
          }
          · -- `lin_sound` (`LinSound ∧ SlotBorrowSound ∧ PhiBorrowSound`)
            have hlT := hbindS.1
            have hsbT := hbindS.2.2.2
            rw [hregs', hm'] at hlT hsbT
            have hrc_ge : ∀ w, regRootCount fn st.regs (consumeBranchMults fn tblk.params args st.ownedMult) w ≤
                regRootCount fn regs' m' w := by
              intro w
              have hbw := hbindS.2.1 w
              rw [hregs', hm'] at hbw
              omega
            have hpbT : PhiBorrowSound TG fn { tr[k] with blk := tgt, idx := 0, regs := regs', ownedMult := m' } stT := by
              intro r hr hcan hphi h0 o ho
              dsimp only at ho ⊢
              rcases hbindS.2.2.1 r with ⟨bp, v, hmem, hreg_eq, hval_eq⟩ | ⟨hnot_in, hsame⟩
              · rw [hregs'] at hval_eq; rw [ho] at hval_eq; cases hval_eq
                obtain ⟨i, a, hbp_i, ha_i, ha_ev, _, _, _, _⟩ := hzip_info bp (.ptr o) hmem
                have hdef_bp := (hreg.bparam_ok tgt tblk i bp htarget hbp_i).2.1
                rw [hreg_eq] at hdef_bp
                have hphi_u := hphi
                simp only [CoreFunction.isPhiBorrowDef, hcan, hdef_bp, htarget, hbp_i,
                  Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hphi_u
                obtain ⟨hown, hpinF⟩ := hphi_u
                rcases (checkBranchBorrowsLin_nth tblk.params args hcb i bp a hbp_i ha_i hown).2 (hreg_eq.symm ▸ hpinF) with
                  rfl | ⟨ra, rfl, huse_a⟩
                · simp [evalOperand] at ha_ev
                · have ha_dom : ∀ r', Operand.reg ra = .reg r' → RegDomLoc fn r' ⟨tr[k].blk, tr[k].idx⟩ := fun r' hr' => by
                    cases hr'
                    have hdl := operandDominatesTerm_to_regDomLoc hreg hblk (hargs_dom (.reg ra) (List.mem_of_getElem? ha_i))
                    rw [hend]; exact hdl
                  obtain ⟨w, hw_pos, hw_reach, ho_live⟩ := checkR8UseOp_implies_reach_with_mult hdom hreg hty horacle ht
                    hinitB hinitI hk hinv_prefix hconsS.2.2.1 hconsS.1 hsbM hpbM ha_dom huse_a ha_ev
                  have hge := hrc_ge w
                  exact ⟨w, by dsimp only [st] at hw_pos hge; omega, hw_reach, ho_live⟩
              · rw [hregs'] at hsame; rw [hsame] at ho
                have hnsb := isPhiBorrowDef_slotBorrowOf_none hcan hphi
                have hstT_eq := bindBranchParamsLin_not_mem_eq tblk.params stM stT r hbind hnot_in hnsb
                obtain ⟨w, hw_pos, hw_reach, ho_live⟩ := hpbM r hr hcan hphi (hstT_eq ▸ h0) o ho
                have hge := hrc_ge w
                exact ⟨w, by dsimp only [st] at hw_pos hge; omega, hw_reach, ho_live⟩
            exact ⟨linSound_mono hlT hleT, slotBorrowSound_mono hsbT hleT, phiBorrowSound_mono hpbT hleT⟩
          · -- `regs_bounded.1`
            dsimp only at hro
            rcases hbindS.2.2.1 r with ⟨bp, v, hmem, hreg_eq, hval_eq⟩ | ⟨_, hsame⟩
            · rw [hregs'] at hval_eq; rw [hro] at hval_eq; cases hval_eq
              obtain ⟨_, a, _, _, ha_ev, _, _, ha_lt, _⟩ := hzip_info bp (.ptr o) hmem
              exact (evalOperand_bounded hinv_k ha_lt ha_ev).1 o rfl
            · rw [hregs'] at hsame; rw [hsame] at hro
              exact hinv_k.regs_bounded.1 r hr o hro
          · -- `regs_bounded.2`
            dsimp only at hcb
            rcases hbindS.2.2.1 r with ⟨bp, v, hmem, hreg_eq, hval_eq⟩ | ⟨_, hsame⟩
            · rw [hregs'] at hval_eq; rw [hcb] at hval_eq; cases hval_eq
              obtain ⟨_, a, _, _, ha_ev, _, _, ha_lt, _⟩ := hzip_info bp (.weak cb) hmem
              exact (evalOperand_bounded hinv_k ha_lt ha_ev).2 cb rfl
            · rw [hregs'] at hsame; rw [hsame] at hcb
              exact hinv_k.regs_bounded.2 r hr cb hcb
          · -- `root_partition`
            dsimp only
            have hb_o := hbindS.2.1 o
            dsimp only [st] at hb_o
            rw [hregs', hm'] at hb_o
            have hc_o := hconsS.2.1 o
            dsimp only [st] at hc_o
            have hp_o := hinv_k.root_partition o
            dsimp only [st] at hp_o
            omega
          · -- `zeroInit_null`
            dsimp only at hv
            rcases hbindS.2.2.1 r with ⟨bp, v', hmem, hreg_eq, _⟩ | ⟨_, hsame⟩
            · obtain ⟨_, _, _, _, _, _, _, _, hnz⟩ := hzip_info bp v' hmem
              rw [hreg_eq] at hnz; rw [hz] at hnz; cases hnz
            · rw [hregs'] at hsame; rw [hsame] at hv
              exact hinv_k.zeroInit_null r hr hz v hv
          · -- `extPinned_root`
            dsimp only at ho
            rcases hbindS.2.2.1 r with ⟨bp, v, hmem, hreg_eq, hval_eq⟩ | ⟨_, hsame⟩
            · rw [hregs'] at hval_eq; rw [ho] at hval_eq; cases hval_eq
              obtain ⟨i, a, hbp_i, ha_i, ha_ev, _, _, _, _⟩ := hzip_info bp (.ptr o) hmem
              have hdef_bp := (hreg.bparam_ok tgt tblk i bp htarget hbp_i).2.1
              rw [hreg_eq] at hdef_bp
              have hdirF : fn.isDirectExtPinnedDef r = false := by
                unfold CoreFunction.isDirectExtPinnedDef; rw [hdef_bp]
              have hmem_ep : fn.extPinnedBPs.contains r = true := by
                unfold CoreFunction.isExtPinnedBorrowDef at hpin
                rw [hdirF, Bool.false_or] at hpin; exact hpin
              have hvalid_ep := extPinnedBPs_valid hmem_ep
              unfold CoreFunction.extPinnedBPValid at hvalid_ep
              rw [hdef_bp] at hvalid_ep; dsimp only at hvalid_ep
              rw [htarget] at hvalid_ep; dsimp only at hvalid_ep
              rw [hbp_i] at hvalid_ep; dsimp only at hvalid_ep
              simp only [Bool.and_eq_true, beq_iff_eq] at hvalid_ep
              rcases (checkBranchBorrowsLin_nth tblk.params args hcb i bp a hbp_i ha_i hvalid_ep.1).1 (hreg_eq.symm ▸ hpin) with
                rfl | ⟨ra, rfl, hpin_ra⟩
              · simp [evalOperand] at ha_ev
              · have ⟨hra_lt, hra_ca⟩ := hdoms_a (.reg ra) (List.mem_of_getElem? ha_i) ra rfl
                exact hinv_k.extPinned_root (fn.stripCopyAliases ra) (hreg.copy_root_lt ra hra_lt)
                  (hreg.stripCopy_idemp hra_lt) hpin_ra o (hra_ca.symm.trans ha_ev)
            · rw [hregs'] at hsame; rw [hsame] at ho
              exact hinv_k.extPinned_root r hr hcan hpin o ho
          · -- `regs_ty_live`
            dsimp only at hv
            rcases hbindS.2.2.1 r with ⟨bp, v', hmem, hreg_eq, hval_eq⟩ | ⟨_, hsame⟩
            · rw [hregs'] at hval_eq; rw [hv] at hval_eq; cases hval_eq
              obtain ⟨_, a, _, _, ha_ev, hty_bp, hsub, ha_lt, _⟩ := hzip_info bp v hmem
              have hty_a := evalOperand_ty_live hinv_k ha_lt ha_ev hp hw
              rw [← hreg_eq, hty_bp]
              exact valHasDynTy_sub hty_a hsub
            · rw [hregs'] at hsame; rw [hsame] at hv
              exact hinv_k.regs_ty_live r hr v hv hp hw
          · -- `regs_ptr_strong`
            dsimp only at ho
            rcases hbindS.2.2.1 r with ⟨bp, v, hmem, hreg_eq, hval_eq⟩ | ⟨_, hsame⟩
            · rw [hregs'] at hval_eq; rw [ho] at hval_eq; cases hval_eq
              obtain ⟨_, a, _, _, ha_ev, hty_bp, hsub, ha_lt, _⟩ := hzip_info bp (.ptr o) hmem
              cases a with
              | constNull => simp [evalOperand] at ha_ev
              | constScalar _ => simp [evalOperand] at ha_ev
              | reg ra =>
                have hstr_a := hinv_k.regs_ptr_strong ra (ha_lt ra rfl) o ha_ev
                rw [← hreg_eq, hty_bp]
                cases ht1 : fn.regTy ra <;> cases ht2 : bp.ty <;>
                  simp [CoreFunction.opTy, ht1, ht2, StaticTy.isStrongPtr, SubStaticTy] at hstr_a hsub ⊢
            · rw [hregs'] at hsame; rw [hsame] at ho
              exact hinv_k.regs_ptr_strong r hr o ho
          · -- `regs_weak_ty`
            dsimp only at hcb
            rcases hbindS.2.2.1 r with ⟨bp, v, hmem, hreg_eq, hval_eq⟩ | ⟨_, hsame⟩
            · rw [hregs'] at hval_eq; rw [hcb] at hval_eq; cases hval_eq
              obtain ⟨_, a, _, _, ha_ev, hty_bp, hsub, ha_lt, _⟩ := hzip_info bp (.weak cb) hmem
              cases a with
              | constNull => simp [evalOperand] at ha_ev
              | constScalar _ => simp [evalOperand] at ha_ev
              | reg ra =>
                obtain ⟨wt, hwt⟩ := hinv_k.regs_weak_ty ra (ha_lt ra rfl) cb ha_ev
                rw [← hreg_eq, hty_bp]
                cases ht2 : bp.ty with
                | weak wt2 => exact ⟨wt2, rfl⟩
                | scalar | nullTy | nominal _ | openAny =>
                  simp [CoreFunction.opTy, hwt, ht2, SubStaticTy] at hsub
            · rw [hregs'] at hsame; rw [hsame] at hcb
              exact hinv_k.regs_weak_ty r hr cb hcb

/-- Helper: `Call` instruction preserves full `FrameInv`. -/
theorem step_call_frameInv {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} (hdom : DomValid fn) (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    (hr8 : R8Valid TG FS fn)
    (horacle : CallOracleSound TG FS oracle) (horacle_extra : CallOracleExtra TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinitB : (tr[0]'(ht.nonempty)).blk = 0) (hinitI : (tr[0]'(ht.nonempty)).idx = 0)
    {k : Nat} (hk : k < tr.length)
    (hinv_k : FrameInv TG FS fn tr[k])
    {blk : Block} {inst : Inst} {fid : FuncId} {args : List Operand} {abi : CallAbi}
    {argVals : List CoreVal} {heap' : SafeState} {rv : CoreVal}
    {wT' : WeakId → Option TypeId} {nO' : ObjId} {nW' : WeakId}
    (hret : tr[k].returned = none)
    (hblk : fn.blocks[tr[k].blk]? = some blk)
    (hinst : blk.insts[tr[k].idx]? = some inst)
    (hop : inst.op = .call fid args abi)
    (hargsLen : argVals.length = args.length)
    (hargsEval : ∀ i, i < args.length → args[i]?.bind (evalOperand tr[k].regs) = argVals[i]?)
    (hor : oracle fid argVals abi inst.dstTy
      (tr[k].heap, tr[k].extRoots, tr[k].weakTys, tr[k].nextObj, tr[k].nextWeak)
      (heap', rv, wT', nO', nW')) :
    FrameInv TG FS fn
      { tr[k] with
        idx := tr[k].idx + 1
        regs := stepCallRegs tr[k].regs inst.dst rv
        ownedMult := stepCallMult fn tr[k].ownedMult args abi inst.dst inst.dstTy
        weakTys := wT'
        heap := heap'
        nextObj := nO'
        nextWeak := nW' } := by
  let st := tr[k]
  obtain ⟨hilt, linCur, linNext, hrunCur, hrunNext, hlinCur, hsbCur, _, hstepR8, huses⟩ :=
    step_inst_r8_extract hr8 hinv_k hblk hinst
  have hty_c := hty.inst_ty_ok st.blk blk st.idx inst hblk hinst
  rw [hop] at hty_c; dsimp only at hty_c
  obtain ⟨hpo_len, haa_len, hrf_eq, hnone_nonptr, _⟩ := hty_c
  -- Extract `consumeCallArgsLin` from `stepR8Inst`
  have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true :=
    List.all_eq_true.mpr huses
  unfold stepR8Inst at hstepR8
  rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
  rw [hop] at hstepR8; dsimp only at hstepR8
  have hretB_ok : (match abi.returnOwnership with
      | .borrowed (some k) => abi.paramOwnership[k]? == some ParamOwnership.borrowed | _ => true) = true := by
    cases hb : (match abi.returnOwnership with
      | .borrowed (some k) => abi.paramOwnership[k]? == some ParamOwnership.borrowed | _ => true) with
    | true => rfl
    | false =>
      change (if !(match abi.returnOwnership with
        | .borrowed (some k) => abi.paramOwnership[k]? == some ParamOwnership.borrowed | _ => true) then none else _) = some linNext at hstepR8
      rw [hb] at hstepR8; simp at hstepR8
  change (if !(match abi.returnOwnership with
    | .borrowed (some k) => abi.paramOwnership[k]? == some ParamOwnership.borrowed | _ => true) then none else _) = some linNext at hstepR8
  rw [hretB_ok] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
  cases hcons : consumeCallArgsLin fn linCur ⟨st.blk, st.idx⟩ args 0 args abi.paramOwnership linCur with
  | none => rw [hcons] at hstepR8; cases hstepR8
  | some s1 =>
    rw [hcons] at hstepR8; dsimp only at hstepR8
    have hdoms_a : ∀ arg ∈ args, ∀ r, arg = .reg r → r < fn.numRegs ∧ st.regs r = st.regs (fn.stripCopyAliases r) := by
      intro arg ha r hr; subst hr
      have hd := operandDominatesInst_to_regDomLoc
        (hty.inst_ops_dom st.blk blk st.idx inst hblk hinst (.reg r) (by rw [hop]; exact ha))
      have ⟨hca, _⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hk fn.numRegs r hd
      exact ⟨hd.1, hca⟩
    have hconsS := consumeCallArgsLin_sound hreg hinv_k linCur ⟨st.blk, st.idx⟩ args 0 args
      abi.paramOwnership argVals linCur s1 st.ownedMult hargsLen hargsEval hdoms_a hlinCur hcons
    -- Oracle contracts
    have ⟨hwf', hwf_flag'⟩ := horacle.preserves_wf _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hinv_k.wf hinv_k.weak_flag hinv_k.fresh_bounds.1 hinv_k.fresh_bounds.2 hor
    have hfb := horacle.fresh_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hinv_k.wf hinv_k.fresh_bounds.1 hinv_k.fresh_bounds.2 hor
    have hsts := horacle.surviving_type_stable _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv_k.wf hor
    have hrc := horacle.roots_conserved _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv_k.wf hor
    have hretS := horacle.ret_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv_k.wf hor
    have hslots' := horacle_extra.preserves_slots_typed _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv_k.wf hinv_k.heap_slots_typed hor
    have hwk_stab := horacle_extra.weakCB_target_stable _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv_k.wf hor
    have hrv_dyn : ValHasDynTy TG heap' rv inst.dstTy := valHasStaticTy_to_dyn hsts.2.2 hretS.1
    have hno_obj : ∀ o ∈ heap'.liveIds, o < st.nextObj → o ∈ st.heap.liveIds := fun o ho hlt =>
      Classical.byContradiction fun hnot => Nat.not_le.mpr hlt (hfb.2.2.2.2.1 o ho hnot)
    have hno_wk : ∀ cb ∈ heap'.weakIds, cb < st.nextWeak → cb ∈ st.heap.weakIds := fun cb hcb hlt =>
      Classical.byContradiction fun hnot => Nat.not_le.mpr hlt (hfb.2.2.2.2.2 cb hcb hnot)
    have hsurv_ty : ∀ o r r', st.heap.heap o = some r → heap'.heap o = some r' → r'.ty = r.ty :=
      fun o r r' hr hr' => (hsts.1 o r r' hr hr').1
    have hrv_bnd : (∀ o, rv = .ptr o → o < nO') ∧ (∀ cb, rv = .weak cb → cb < nW') := by
      constructor
      · intro o ho; subst ho
        have hlive' : o ∈ heap'.liveIds := by
          cases hdt : inst.dstTy <;> rw [hdt] at hrv_dyn <;> simp [ValHasDynTy] at hrv_dyn
          · obtain ⟨r, hr, _⟩ := hrv_dyn; exact (heap'.heap_dom o).mp (by simp [hr])
          · obtain ⟨r, hr⟩ := hrv_dyn; exact (heap'.heap_dom o).mp (by simp [hr])
        exact hfb.2.2.1 o hlive'
      · intro cb hcb; subst hcb
        have hwl' : cb ∈ heap'.weakIds := by
          cases hdt : inst.dstTy <;> rw [hdt] at hrv_dyn <;> simp [ValHasDynTy] at hrv_dyn
          exact hrv_dyn.1
        exact hfb.2.2.2.1 cb hwl'
    have hreg_old_ty := regs_ty_live_of_heap_step hinv_k hwf' hsurv_ty hwk_stab hno_obj hno_wk
    refine {
      wf := hwf'
      weak_flag := hwf_flag'
      heap_slots_typed := hslots'
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨linNext, hrunNext, ?_⟩
      fresh_bounds := ⟨hfb.2.2.1, hfb.2.2.2.1⟩
      regs_bounded := ⟨fun r hr o hro => ?_, fun r hr cb hcb => ?_⟩
      weakTys_ok := hsts.2.2
      root_partition := fun o => ?_
      zeroInit_null := fun r hr hz v hv => ?_
      extPinned_root := fun r hr hcan hpin o ho => ?_
      regs_ty_live := fun r hr v hv hp hw => ?_
      regs_ptr_strong := fun r hr o ho => ?_
      regs_weak_ty := fun r hr cb hcb => ?_
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
    · -- `lin_sound` (`LinSound ∧ SlotBorrowSound ∧ PhiBorrowSound`)
      let s2 := severAllPhiBorrows fn (if isReadOnlyCallAbi abi = true then s1 else severAllSlotBorrows fn s1)
      have hlin_s2 : LinSound fn { st with ownedMult := consumeCallArgMults fn args abi.paramOwnership st.ownedMult } s2 := by
        unfold s2; apply linSound_severAllPhiBorrows; split
        · exact hconsS.1
        · exact linSound_severAllSlotBorrows hconsS.1
      have hs2_ro_slots : ∀ r < fn.numRegs, fn.stripCopyAliases r = r → ∀ j, s2 r = .borrowed j →
          ∀ bRecv bSlot, fn.slotBorrowOf r = some (bRecv, bSlot) →
          isReadOnlyCallAbi abi = true ∧ ∃ j', linCur r = .borrowed j' := by
        intro r _ _ j hj bRecv bSlot hsbR
        have hj' := severAllPhiBorrows_borrowed_inv hj
        cases hro_abi : isReadOnlyCallAbi abi with
        | false =>
          rw [hro_abi] at hj'; simp only [Bool.false_eq_true, ite_false] at hj'
          unfold severAllSlotBorrows at hj'; rw [hsbR] at hj'
          exact absurd hj' (severSlotState_ne_borrowed _ _)
        | true =>
          rw [hro_abi] at hj'; simp only [ite_true] at hj'
          exact ⟨rfl, consumeCallArgsLin_borrowed_inv linCur ⟨st.blk, st.idx⟩ args 0 args abi.paramOwnership linCur s1 hcons r j hj'⟩
      have hro_surv_slots : isReadOnlyCallAbi abi = true →
          ∀ u ru', u < st.nextObj → heap'.heap u = some ru' → ∃ ru, st.heap.heap u = some ru ∧ ru'.slots = ru.slots := by
        intro hro_abi u ru' hu_lt hru'
        have hu_live' : u ∈ heap'.liveIds := (heap'.heap_dom u).mp (by simp [hru'])
        have hu_live : u ∈ st.heap.liveIds := hno_obj u hu_live' hu_lt
        have hsome : (st.heap.heap u).isSome := (st.heap.heap_dom u).mpr hu_live
        cases hru : st.heap.heap u with
        | none => simp [hru] at hsome
        | some ru =>
          exact ⟨ru, rfl, horacle_extra.readonly_preserves_slots _ _ _ _ _ _ _ _ _ _ _ _ _ _
            hinv_k.wf hinv_k.fresh_bounds.1 hro_abi hor u ru ru' hu_lt hru hru'⟩
      cases hdst : inst.dst with
      | none =>
        rw [hdst] at hstepR8; simp only [Option.some.injEq] at hstepR8; subst hstepR8
        refine ⟨hlin_s2, fun r hr hcan ⟨j, hj⟩ bRecv bSlot hsbR o ho => ?_,
          fun r _ _ hphi h0 _ _ => absurd h0 (severAllPhiBorrows_ne_borrowed hphi 0)⟩
        simp only [stepCallRegs] at ho ⊢
        obtain ⟨hro_abi, hcur_bor⟩ := hs2_ro_slots r hr hcan j hj bRecv bSlot hsbR
        obtain ⟨u, hu, hsu⟩ := hsbCur r hr hcan hcur_bor bRecv bSlot hsbR o ho
        have hbRecv_lt := (slotBorrowOf_recv_lt hreg hty hr hsbR).1
        have hu_lt := hinv_k.regs_bounded.1 bRecv hbRecv_lt u hu
        refine ⟨u, hu, fun ru' hru' => ?_⟩
        obtain ⟨ru, hru, hsl⟩ := hro_surv_slots hro_abi u ru' hu_lt hru'
        rw [hsl]; exact hsu ru hru
      | some dst =>
        rw [hdst] at hstepR8; dsimp only at hstepR8
        have ⟨hdst_lt, hdst_def, _, hdst_can⟩ := dst_canon_of_not_copy hreg hblk hinst hdst (fun s h => by rw [hop] at h; cases h)
        have hdst_nbfl : fn.slotBorrowOf dst = none :=
          slotBorrowOf_none_of_inst_ne hdst_can hdst_def hblk hinst (fun _ _ h => by rw [hop] at h; cases h)
        have hlin_sev := linSound_severOnDef hlin_s2 dst
        have hpb_dst : ∀ ls, PhiBorrowSound TG fn
            { tr[k] with
              idx := tr[k].idx + 1
              regs := stepCallRegs tr[k].regs (some dst) rv
              ownedMult := stepCallMult fn tr[k].ownedMult args abi (some dst) inst.dstTy
              weakTys := wT'
              heap := heap'
              nextObj := nO'
              nextWeak := nW' }
            (setLin (severOnDef fn dst s2) dst ls) := by
          intro ls r _ hcan hphi h0 _ _
          have hne := isPhiBorrowDef_ne_inst_dst hreg hblk hinst hdst hcan hphi
          have hbf := beq_eq_false_iff_ne.mpr hne
          have hnsb := isPhiBorrowDef_slotBorrowOf_none hcan hphi
          simp only [setLin, hbf, Bool.false_eq_true, ite_false] at h0
          unfold severOnDef at h0; rw [hnsb] at h0
          exact absurd h0 (severAllPhiBorrows_ne_borrowed hphi 0)
        have hsb_dst : ∀ ls, SlotBorrowSound fn
            { tr[k] with
              idx := tr[k].idx + 1
              regs := stepCallRegs tr[k].regs (some dst) rv
              ownedMult := stepCallMult fn tr[k].ownedMult args abi (some dst) inst.dstTy
              weakTys := wT'
              heap := heap'
              nextObj := nO'
              nextWeak := nW' }
            (setLin (severOnDef fn dst s2) dst ls) := by
          intro ls r hr hcan ⟨j, hj⟩ bRecv bSlot hsbR o ho
          by_cases hrd : r = dst
          · subst hrd; rw [hdst_nbfl] at hsbR; cases hsbR
          · have hbf := beq_eq_false_iff_ne.mpr hrd
            simp only [stepCallRegs, setReg, hbf, Bool.false_eq_true, ite_false] at ho
            simp only [setLin, hbf, Bool.false_eq_true, ite_false] at hj
            unfold severOnDef at hj; rw [hsbR] at hj; dsimp only at hj
            by_cases hbd : bRecv = dst
            · subst hbd; simp only [beq_self_eq_true, ite_true] at hj
              exact absurd hj (severSlotState_ne_borrowed _ _)
            · have hbf2 := beq_eq_false_iff_ne.mpr hbd
              simp only [hbf2, Bool.false_eq_true, ite_false] at hj
              obtain ⟨hro_abi, hcur_bor⟩ := hs2_ro_slots r hr hcan j hj bRecv bSlot hsbR
              obtain ⟨u, hu, hsu⟩ := hsbCur r hr hcan hcur_bor bRecv bSlot hsbR o ho
              have hbRecv_lt := (slotBorrowOf_recv_lt hreg hty hr hsbR).1
              have hu_lt := hinv_k.regs_bounded.1 bRecv hbRecv_lt u hu
              refine ⟨u, by simp only [stepCallRegs, setReg, hbf2, Bool.false_eq_true, ite_false]; exact hu, fun ru' hru' => ?_⟩
              obtain ⟨ru, hru, hsl⟩ := hro_surv_slots hro_abi u ru' hu_lt hru'
              rw [hsl]; exact hsu ru hru
        by_cases hstr : inst.dstTy.isStrongPtr = true
        · simp only [hstr, Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
          cases hro : abi.returnOwnership with
          | owned | fresh =>
            rw [hro] at hstepR8; dsimp only at hstepR8
            by_cases hcan : canDefineOwned s2 dst = true
            · have hcan' : canDefineOwned (severAllPhiBorrows fn (if isReadOnlyCallAbi abi = true then s1 else severAllSlotBorrows fn s1)) dst = true := hcan
              simp only [hcan', ite_true, Option.some.injEq] at hstepR8; subst hstepR8
              refine ⟨fun r hr hrc => ?_, hsb_dst (.owned 1), hpb_dst (.owned 1)⟩
              by_cases hrd : r = dst
              · subst hrd; simp [stepCallMult, hro, hstr, setMult, setLin, LinMultMatch]
              · have hbf := beq_eq_false_iff_ne.mpr hrd
                simp only [stepCallMult, setMult, setLin, hbf, Bool.false_eq_true, ite_false]
                exact hlin_sev r hr hrc
            · have hcanF : canDefineOwned (severAllPhiBorrows fn (if isReadOnlyCallAbi abi = true then s1 else severAllSlotBorrows fn s1)) dst = false :=
                Bool.eq_false_iff.mpr hcan
              simp only [hcanF, Bool.false_eq_true, ite_false] at hstepR8; cases hstepR8
          | borrowed _ =>
            rw [hro] at hstepR8; dsimp only at hstepR8
            by_cases hcan : canDefineNonOwned s2 dst = true
            · have hcan' : canDefineNonOwned (severAllPhiBorrows fn (if isReadOnlyCallAbi abi = true then s1 else severAllSlotBorrows fn s1)) dst = true := hcan
              simp only [hcan', ite_true, Option.some.injEq] at hstepR8; subst hstepR8
              refine ⟨fun r hr hrc => ?_, hsb_dst (.borrowed 0), hpb_dst (.borrowed 0)⟩
              by_cases hrd : r = dst
              · subst hrd; simp [stepCallMult, hro, setMult, setLin, LinMultMatch]
              · have hbf := beq_eq_false_iff_ne.mpr hrd
                simp only [stepCallMult, setMult, setLin, hbf, Bool.false_eq_true, ite_false]
                exact hlin_sev r hr hrc
            · have hcanF : canDefineNonOwned (severAllPhiBorrows fn (if isReadOnlyCallAbi abi = true then s1 else severAllSlotBorrows fn s1)) dst = false :=
                Bool.eq_false_iff.mpr hcan
              simp only [hcanF, Bool.false_eq_true, ite_false] at hstepR8; cases hstepR8
        · have hstrF := Bool.eq_false_iff.mpr hstr
          simp only [hstrF, Bool.not_false, ite_true] at hstepR8
          by_cases hcan : canDefineNonOwned s2 dst = true
          · have hcan' : canDefineNonOwned (severAllPhiBorrows fn (if isReadOnlyCallAbi abi = true then s1 else severAllSlotBorrows fn s1)) dst = true := hcan
            simp only [hcan', ite_true, Option.some.injEq] at hstepR8; subst hstepR8
            refine ⟨fun r hr hrc => ?_, hsb_dst .uninit, hpb_dst .uninit⟩
            by_cases hrd : r = dst
            · subst hrd; simp [stepCallMult, hstrF, setMult, setLin, LinMultMatch]
            · have hbf := beq_eq_false_iff_ne.mpr hrd
              simp only [stepCallMult, setMult, setLin, hbf, Bool.false_eq_true, ite_false]
              exact hlin_sev r hr hrc
          · have hcanF : canDefineNonOwned (severAllPhiBorrows fn (if isReadOnlyCallAbi abi = true then s1 else severAllSlotBorrows fn s1)) dst = false :=
              Bool.eq_false_iff.mpr hcan
            simp only [hcanF, Bool.false_eq_true, ite_false] at hstepR8; cases hstepR8
    · -- `regs_bounded.1`
      unfold stepCallRegs at hro
      cases hdst : inst.dst with
      | none => rw [hdst] at hro; exact Nat.lt_of_lt_of_le (hinv_k.regs_bounded.1 r hr o hro) hfb.1
      | some dst =>
        rw [hdst] at hro
        by_cases hrd : r = dst
        · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hro
          exact hrv_bnd.1 o hro
        · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hro
          exact Nat.lt_of_lt_of_le (hinv_k.regs_bounded.1 r hr o hro) hfb.1
    · -- `regs_bounded.2`
      unfold stepCallRegs at hcb
      cases hdst : inst.dst with
      | none => rw [hdst] at hcb; exact Nat.lt_of_lt_of_le (hinv_k.regs_bounded.2 r hr cb hcb) hfb.2.1
      | some dst =>
        rw [hdst] at hcb
        by_cases hrd : r = dst
        · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hcb
          exact hrv_bnd.2 cb hcb
        · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
          exact Nat.lt_of_lt_of_le (hinv_k.regs_bounded.2 r hr cb hcb) hfb.2.1
    · -- `root_partition`
      dsimp only
      have hrc_o := hrc o
      dsimp only [st] at hrc_o
      have hcons_o := hconsS.2.1 o
      dsimp only [st] at hcons_o
      have hpart_o := hinv_k.root_partition o
      cases hdst : inst.dst with
      | none =>
        have hstrF := hnone_nonptr hdst
        simp only [stepCallRegs, stepCallMult, hstrF, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false] at hrc_o ⊢
        omega
      | some dst =>
        have ⟨hdst_lt, _, _, hdst_can⟩ := dst_canon_of_not_copy hreg hblk hinst hdst (fun s h => by rw [hop] at h; cases h)
        let s2 := severAllPhiBorrows fn (if isReadOnlyCallAbi abi = true then s1 else severAllSlotBorrows fn s1)
        have hlin_s2 : LinSound fn { st with ownedMult := consumeCallArgMults fn args abi.paramOwnership st.ownedMult } s2 := by
          unfold s2; apply linSound_severAllPhiBorrows; split
          · exact hconsS.1
          · exact linSound_severAllSlotBorrows hconsS.1
        have hm0 : consumeCallArgMults fn args abi.paramOwnership st.ownedMult dst = 0 := by
          rw [hdst] at hstepR8; dsimp only at hstepR8
          by_cases hstr : inst.dstTy.isStrongPtr = true
          · simp only [hstr, Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
            cases hro : abi.returnOwnership with
            | owned | fresh =>
              rw [hro] at hstepR8; dsimp only at hstepR8
              by_cases hcan : canDefineOwned s2 dst = true
              · exact canDefineOwned_mult_zero hlin_s2 hdst_lt hdst_can hcan
              · have hcanF : canDefineOwned (severAllPhiBorrows fn (if isReadOnlyCallAbi abi = true then s1 else severAllSlotBorrows fn s1)) dst = false :=
                  Bool.eq_false_iff.mpr hcan
                simp only [hcanF, Bool.false_eq_true, ite_false] at hstepR8; cases hstepR8
            | borrowed _ =>
              rw [hro] at hstepR8; dsimp only at hstepR8
              by_cases hcan : canDefineNonOwned s2 dst = true
              · exact canDefineNonOwned_mult_zero hlin_s2 hdst_lt hdst_can hcan
              · have hcanF : canDefineNonOwned (severAllPhiBorrows fn (if isReadOnlyCallAbi abi = true then s1 else severAllSlotBorrows fn s1)) dst = false :=
                  Bool.eq_false_iff.mpr hcan
                simp only [hcanF, Bool.false_eq_true, ite_false] at hstepR8; cases hstepR8
          · have hstrF := Bool.eq_false_iff.mpr hstr
            simp only [hstrF, Bool.not_false, ite_true] at hstepR8
            by_cases hcan : canDefineNonOwned s2 dst = true
            · exact canDefineNonOwned_mult_zero hlin_s2 hdst_lt hdst_can hcan
            · have hcanF : canDefineNonOwned (severAllPhiBorrows fn (if isReadOnlyCallAbi abi = true then s1 else severAllSlotBorrows fn s1)) dst = false :=
                Bool.eq_false_iff.mpr hcan
              simp only [hcanF, Bool.false_eq_true, ite_false] at hstepR8; cases hstepR8
        simp only [stepCallRegs, stepCallMult]
        rw [regRootCount_setReg_zeroMult fn tr[k].regs (consumeCallArgMults fn args abi.paramOwnership tr[k].ownedMult)
          hdst_lt hdst_can hm0 rv _ o]
        by_cases hadd : ((abi.returnOwnership == .owned || abi.returnOwnership == .fresh) && inst.dstTy.isStrongPtr) = true
        · by_cases hrv_o : rv = .ptr o
          · subst hrv_o; simp only [hadd, beq_self_eq_true, Bool.and_self, ite_true] at hrc_o ⊢; omega
          · have hbf := beq_eq_false_iff_ne.mpr hrv_o
            simp only [hadd, hbf, Bool.and_false, Bool.false_eq_true, ite_false, hrv_o] at hrc_o ⊢; omega
        · have haddF := Bool.eq_false_iff.mpr hadd
          by_cases hrv_o : rv = .ptr o <;> simp only [haddF, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, hrv_o] at hrc_o ⊢ <;> omega
    · -- `zeroInit_null`
      unfold stepCallRegs at hv
      cases hdst : inst.dst with
      | none => rw [hdst] at hv; exact hinv_k.zeroInit_null r hr hz v hv
      | some dst =>
        rw [hdst] at hv
        by_cases hrd : r = dst
        · subst hrd
          have hdef := (hreg.inst_dst_ok _ blk _ inst r hblk hinst hdst).2.1
          unfold CoreFunction.isZeroInitReg CoreFunction.getInst? at hz
          rw [hdef] at hz; dsimp only at hz; rw [hblk] at hz; dsimp only at hz
          rw [hinst] at hz; dsimp only at hz; rw [hop] at hz; cases hz
        · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv
          exact hinv_k.zeroInit_null r hr hz v hv
    · -- `extPinned_root`
      unfold stepCallRegs at ho
      cases hdst : inst.dst with
      | none => rw [hdst] at ho; exact hinv_k.extPinned_root r hr hcan hpin o ho
      | some dst =>
        rw [hdst] at ho
        by_cases hrd : r = dst
        · subst hrd
          simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at ho
          have hdef := (hreg.inst_dst_ok _ blk _ inst r hblk hinst hdst).2.1
          have hnbp : fn.extPinnedBPs.contains r = false :=
            extPinnedBPs_contains_false_of_not_blockParam (fun _ _ h => by rw [hdef] at h; cases h)
          unfold CoreFunction.isExtPinnedBorrowDef CoreFunction.isDirectExtPinnedDef CoreFunction.getInst? at hpin
          rw [hnbp, hdef] at hpin; simp only [Bool.or_false] at hpin; rw [hblk] at hpin; dsimp only at hpin
          rw [hinst] at hpin; dsimp only at hpin; rw [hop] at hpin; dsimp only at hpin
          exact hretS.2.2.2 (beq_iff_eq.mp hpin) o ho
        · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
          exact hinv_k.extPinned_root r hr hcan hpin o ho
    · -- `regs_ty_live`
      unfold stepCallRegs at hv
      cases hdst : inst.dst with
      | none => rw [hdst] at hv; exact hreg_old_ty r hr v hv hp hw
      | some dst =>
        rw [hdst] at hv
        by_cases hrd : r = dst
        · subst hrd
          simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hv
          subst hv
          rw [(hreg.inst_dst_ok _ blk _ inst r hblk hinst hdst).2.2]
          exact hrv_dyn
        · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv
          exact hreg_old_ty r hr v hv hp hw
    · -- `regs_ptr_strong`
      unfold stepCallRegs at ho
      cases hdst : inst.dst with
      | none => rw [hdst] at ho; exact hinv_k.regs_ptr_strong r hr o ho
      | some dst =>
        rw [hdst] at ho
        by_cases hrd : r = dst
        · subst hrd
          simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at ho
          rw [(hreg.inst_dst_ok _ blk _ inst r hblk hinst hdst).2.2]
          exact valHasDynTy_ptr_strong (ho ▸ hrv_dyn)
        · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
          exact hinv_k.regs_ptr_strong r hr o ho
    · -- `regs_weak_ty`
      unfold stepCallRegs at hcb
      cases hdst : inst.dst with
      | none => rw [hdst] at hcb; exact hinv_k.regs_weak_ty r hr cb hcb
      | some dst =>
        rw [hdst] at hcb
        by_cases hrd : r = dst
        · subst hrd
          simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hcb
          rw [(hreg.inst_dst_ok _ blk _ inst r hblk hinst hdst).2.2]
          have hdyn : ValHasDynTy TG heap' (.weak cb) inst.dstTy := hcb ▸ hrv_dyn
          cases hdt : inst.dstTy with
          | weak wt => exact ⟨wt, rfl⟩
          | scalar | nullTy | nominal _ | openAny => rw [hdt] at hdyn; exact False.elim hdyn
        · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
          exact hinv_k.regs_weak_ty r hr cb hcb

/-- Helper: `FieldStore` on a non-null receiver (`fieldStorePtr`) preserves full `FrameInv`
    under BOTH `elideMode = true` (discharging `checked_witness_implies_acyclicEvidence` ->
    `theorem_2_3_store{Copy,Move}_elide_preserves_wf`) AND `elideMode = false` / `.barrier`
    (discharging `r8_guarantees_E4_receiver_anchor` -> `execStore{Copy,Move}_barrier_preserves_wf`). -/
theorem step_fieldStorePtr_frameInv {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} (hdom : DomValid fn) (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    (hr8 : R8Valid TG FS fn) (hstrong_slots : StrongSlotsTyped TG FS)
    (horacle : CallOracleSound TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinit : InitFrameInv TG FS fn (tr[0]'(ht.nonempty)))
    {k : Nat} (hk : k < tr.length)
    (hinv_prefix : ∀ j (hj : j ≤ k), FrameInv TG FS fn (tr[j]'(Nat.lt_of_le_of_lt hj hk)))
    {blk : Block} {inst : Inst} {recv val : Operand} {slot : SlotId} {mode : StoreMode}
    {ann : StoreAnnotation} {u : ObjId} {yv : CoreVal}
    (hret : tr[k].returned = none)
    (hblk : fn.blocks[tr[k].blk]? = some blk)
    (hinst : blk.insts[tr[k].idx]? = some inst)
    (hop : inst.op = .fieldStore recv slot val mode ann)
    (hrecv : evalOperand tr[k].regs recv = some (.ptr u))
    (hval : evalOperand tr[k].regs val = some yv) :
    FrameInv TG FS fn
      { tr[k] with
        idx := tr[k].idx + 1
        ownedMult := stepFieldStoreMult fn tr[k].ownedMult val mode
        heap := stepFieldStorePtrHeap TG em tr[k].heap u slot yv mode ann } := by
  let st := tr[k]
  have hinv_k : FrameInv TG FS fn st := hinv_prefix k (Nat.le_refl k)
  have hinitB : (tr[0]'(ht.nonempty)).blk = 0 := hinit.pc_entry.1
  have hinitI : (tr[0]'(ht.nonempty)).idx = 0 := hinit.pc_entry.2.1
  obtain ⟨hilt, linCur, linNext, hrunCur, hrunNext, hlinCur, hsbCur, hpbCur, hstepR8, huses⟩ :=
    step_inst_r8_extract hr8 hinv_k hblk hinst
  have huse_recv : checkR8UseOp fn linCur recv = true := huses recv (by rw [hop]; exact List.mem_cons_self ..)
  have huse_val : checkR8UseOp fn linCur val = true := huses val (by rw [hop]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hrecv_dom : ∀ r, recv = .reg r → RegDomLoc fn r ⟨st.blk, st.idx⟩ := fun r hr =>
    operandDominatesInst_to_regDomLoc (hty.inst_ops_dom st.blk blk st.idx inst hblk hinst recv (by rw [hop]; exact List.mem_cons_self ..) |> fun h => hr ▸ h)
  have hval_dom : ∀ r, val = .reg r → RegDomLoc fn r ⟨st.blk, st.idx⟩ := fun r hr =>
    operandDominatesInst_to_regDomLoc (hty.inst_ops_dom st.blk blk st.idx inst hblk hinst val (by rw [hop]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) |> fun h => hr ▸ h)
  have ⟨hu_reach, hu_live⟩ := checkR8UseOp_implies_reach hdom hreg hty horacle ht hinitB hinitI hk hinv_prefix
    hlinCur hsbCur hpbCur hrecv_dom huse_recv hrecv
  have hyv_live : ∀ v, yv = .ptr v → v ∈ st.heap.liveIds := fun v hv =>
    (checkR8UseOp_implies_reach hdom hreg hty horacle ht hinitB hinitI hk hinv_prefix
      hlinCur hsbCur hpbCur hval_dom huse_val (hv ▸ hval)).2
  have hty_fs := hty.inst_ty_ok st.blk blk st.idx inst hblk hinst
  rw [hop] at hty_fs; dsimp only at hty_fs
  obtain ⟨_, T_rx, T_slot, hrx_ty, hslot_ty, hval_sub⟩ := hty_fs
  have hu_dyn : ValHasDynTy TG st.heap (.ptr u) (.nominal T_rx) :=
    hrx_ty ▸ evalOperand_ty_live hinv_k (fun r hr => (hrecv_dom r hr).1) hrecv
      (fun _ h => by cases h; exact hu_live) (fun _ h => by cases h)
  obtain ⟨ru, hru, hsub_u⟩ := hu_dyn
  have hslot_ru : FS.slotTy ru.ty slot = some T_slot := FS.slotTy_inherit ru.ty T_rx slot T_slot hsub_u hslot_ty
  have hslot_mem : slot ∈ TG.strongSlots ru.ty := (FS.slotTy_dom ru.ty slot).mp (by simp [hslot_ru])
  -- Since `T_slot` is `.nominal _` or `.openAny`, `yv` is `.null` or `.ptr v` and dynamically inhabits `T_slot`!
  have hts_strong := hstrong_slots T_rx slot T_slot hslot_ty
  have hyv_not_weak : ∀ cb, yv ≠ .weak cb := by
    intro cb hcb; subst hcb
    cases val with
    | constNull => simp [evalOperand] at hval
    | constScalar _ => simp [evalOperand] at hval
    | reg vr =>
      obtain ⟨wt, hwt⟩ := hinv_k.regs_weak_ty vr (hval_dom vr rfl).1 cb hval
      rcases hts_strong with ⟨tn, htn⟩ | hto
      · rw [htn] at hval_sub; simp [CoreFunction.opTy, hwt, SubStaticTy] at hval_sub
      · rw [hto] at hval_sub; simp [CoreFunction.opTy, hwt, SubStaticTy] at hval_sub
  have hyv_dyn : ValHasDynTy TG st.heap yv (fn.opTy val) :=
    evalOperand_ty_live hinv_k (fun r hr => (hval_dom r hr).1) hval hyv_live (fun cb hcb => absurd hcb (hyv_not_weak cb))
  have hyv_slot_dyn : ValHasDynTy TG st.heap yv T_slot := valHasDynTy_sub hyv_dyn hval_sub
  have hyv_static : ValHasStaticTy TG st.heap st.weakTys yv (fn.opTy val) := by
    cases yv with
    | scalar _ => cases hvt : fn.opTy val <;> rw [hvt] at hyv_dyn <;> exact hyv_dyn
    | null => cases hvt : fn.opTy val <;> rw [hvt] at hyv_dyn <;> exact hyv_dyn
    | ptr o => cases hvt : fn.opTy val <;> rw [hvt] at hyv_dyn <;> exact hyv_dyn
    | weak cb => exact absurd rfl (hyv_not_weak cb)
  have hcompat : StoreTypeCompat TG st.heap u yv.toHeapVal :=
    fieldSchema_storeTypeCompat FS rfl ⟨ru, hru, hsub_u⟩ hslot_ty hyv_static hval_sub
  have hyv_heap_live : ∀ v, yv.toHeapVal = Val.ptr v → v ∈ st.heap.liveIds := by
    intro v hv
    cases yv with
    | ptr v' => simp [CoreVal.toHeapVal] at hv; subst hv; exact hyv_live v' rfl
    | null | scalar _ | weak _ => simp [CoreVal.toHeapVal] at hv
  -- Extract R8 linearity step (`s1`), `severOnWrite`, E4 post-move anchor check, `hy_root`, & `regRootCount` accounting!
  have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
  unfold stepR8Inst at hstepR8
  rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
  rw [hop] at hstepR8; dsimp only at hstepR8
  have hlin_and_roots :
      ∃ s1,
        linNext = severOnWrite TG FS fn recv slot s1 ∧
        LinSound fn { st with ownedMult := stepFieldStoreMult fn st.ownedMult val mode } s1 ∧
        (∀ r < fn.numRegs, fn.stripCopyAliases r = r → ∀ j, s1 r = .borrowed j → ∃ j', linCur r = .borrowed j') ∧
        (∀ x, fn.isPhiBorrowDef x = true → ∀ j, s1 x ≠ .borrowed j) ∧
        (mode = .move → fn.maySameObjAlias recv val = true ∨ checkR8UseOp fn s1 recv = true) ∧
        (mode = .move → ∀ v, yv.toHeapVal = Val.ptr v → st.heap.roots v ≥ 1) ∧
        (∀ o, regRootCount fn st.regs (stepFieldStoreMult fn st.ownedMult val mode) o +
          (if mode = .move ∧ yv.toHeapVal = Val.ptr o then 1 else 0) =
          regRootCount fn st.regs st.ownedMult o) := by
    cases mode with
    | copy =>
      simp only [Option.some.injEq] at hstepR8
      exact ⟨severAllPhiBorrows fn linCur, hstepR8.symm.trans severAllPhiBorrows_severOnWrite_comm,
        linSound_severAllPhiBorrows hlinCur,
        fun _ _ _ j hj => ⟨j, severAllPhiBorrows_borrowed_inv hj⟩,
        fun x hx j => severAllPhiBorrows_ne_borrowed hx j,
        (fun h => by cases h), (fun h => by cases h), fun o => by simp [stepFieldStoreMult]⟩
    | move =>
      let st0 := severAllPhiBorrows fn linCur
      have hlin0 : LinSound fn st st0 := linSound_severAllPhiBorrows hlinCur
      have hfinish_move : ∀ s1,
          (if !(fn.maySameObjAlias recv val || checkR8UseOp fn s1 recv) then none
           else some (severOnWrite TG FS fn recv slot s1)) = some linNext →
          linNext = severOnWrite TG FS fn recv slot s1 ∧
          (fn.maySameObjAlias recv val = true ∨ checkR8UseOp fn s1 recv = true) := by
        intro s1 h
        by_cases hc : (fn.maySameObjAlias recv val || checkR8UseOp fn s1 recv) = true
        · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, Option.some.injEq] at h
          exact ⟨h.symm, Bool.or_eq_true _ _ |>.mp hc⟩
        · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ite_true] at h; cases h
      cases val with
      | constNull =>
        simp only [evalOperand, Option.some.injEq] at hval; subst hval
        obtain ⟨heq, hanc⟩ := hfinish_move st0 hstepR8
        exact ⟨st0, heq, hlin0, fun _ _ _ j hj => ⟨j, severAllPhiBorrows_borrowed_inv hj⟩,
          fun x hx j => severAllPhiBorrows_ne_borrowed hx j, fun _ => hanc,
          (fun _ _ h => by cases h), fun _ => by simp [stepFieldStoreMult, CoreVal.toHeapVal]⟩
      | constScalar _ =>
        simp only [evalOperand, Option.some.injEq] at hval; subst hval
        obtain ⟨heq, hanc⟩ := hfinish_move st0 hstepR8
        exact ⟨st0, heq, hlin0, fun _ _ _ j hj => ⟨j, severAllPhiBorrows_borrowed_inv hj⟩,
          fun x hx j => severAllPhiBorrows_ne_borrowed hx j, fun _ => hanc,
          (fun _ _ h => by cases h), fun _ => by simp [stepFieldStoreMult, CoreVal.toHeapVal]⟩
      | reg r =>
        dsimp only at hstepR8
        have hr_dom := hval_dom r rfl
        have ⟨hca, _⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hk fn.numRegs r hr_dom
        let root := fn.stripCopyAliases r
        have hroot_lt : root < fn.numRegs := hreg.copy_root_lt r hr_dom.1
        have hroot_can : fn.stripCopyAliases root = root := hreg.stripCopy_idemp hr_dom.1
        by_cases htr : fn.isTrackedRoot root = true
        · have htr' : fn.isTrackedRoot (fn.stripCopyAliases r) = true := htr
          simp only [htr', ite_true] at hstepR8
          cases hcl : consumeLinState (st0 root) with
          | none => dsimp only [root, st0] at hcl; rw [hcl] at hstepR8; cases hstepR8
          | some ns =>
            have hcl' : consumeLinState (severAllPhiBorrows fn linCur (fn.stripCopyAliases r)) = some ns := hcl
            rw [hcl'] at hstepR8; dsimp only at hstepR8
            obtain ⟨heq, hanc⟩ := hfinish_move (setLin st0 root ns) hstepR8
            have ⟨hm_pos, hlin1⟩ := consumeLinState_sound hlin0 hroot_lt hroot_can hcl
            have hroot_val : st.regs root = some yv := hca.symm.trans hval
            refine ⟨setLin st0 root ns, heq, by simpa [stepFieldStoreMult, htr'] using hlin1, ?_, ?_, fun _ => hanc, ?_, fun o => ?_⟩
            · intro x _ _ j hj
              change (setLin st0 root ns) x = .borrowed j at hj
              by_cases hxr : x = root
              · subst hxr; simp only [setLin, beq_self_eq_true, ite_true] at hj
                exact ⟨j + 1, severAllPhiBorrows_borrowed_inv (consumeLinState_borrowed_inv (hj ▸ hcl))⟩
              · simp only [setLin, beq_eq_false_iff_ne.mpr hxr, Bool.false_eq_true, ite_false] at hj
                exact ⟨j, severAllPhiBorrows_borrowed_inv hj⟩
            · intro x hx j hj
              change (setLin st0 root ns) x = .borrowed j at hj
              by_cases hxr : x = root
              · subst hxr; simp only [setLin, beq_self_eq_true, ite_true] at hj
                exact severAllPhiBorrows_ne_borrowed hx (j + 1) (consumeLinState_borrowed_inv (hj ▸ hcl))
              · simp only [setLin, beq_eq_false_iff_ne.mpr hxr, Bool.false_eq_true, ite_false] at hj
                exact severAllPhiBorrows_ne_borrowed hx j hj
            · intro _ v hv
              have hyv_p : yv = .ptr v := by
                cases yv with | ptr v' => simp [CoreVal.toHeapVal] at hv; subst hv; rfl | _ => simp [CoreVal.toHeapVal] at hv
              subst hyv_p
              have hge := regRootCount_ge_of_mem fn st.regs st.ownedMult hroot_lt hroot_can hroot_val
              have hpart := hinv_k.root_partition v
              omega
            · simp only [stepFieldStoreMult, htr', ite_true]
              have hdec := regRootCount_decMult fn st.regs st.ownedMult hroot_lt hroot_can hm_pos o
              by_cases hyv_o : yv = .ptr o
              · subst hyv_o; simp [hroot_val, CoreVal.toHeapVal] at hdec ⊢; omega
              · have hne_r : st.regs root ≠ some (.ptr o) := by rw [hroot_val]; intro h; exact hyv_o (Option.some.inj h)
                have hne_hv : yv.toHeapVal ≠ Val.ptr o := by
                  cases yv with | ptr v' => intro h; exact hyv_o (congrArg CoreVal.ptr (Val.ptr.inj h)) | _ => intro h; cases h
                simp [hne_r, hne_hv] at hdec ⊢; omega
        · have htrF : fn.isTrackedRoot (fn.stripCopyAliases r) = false := Bool.eq_false_iff.mpr htr
          simp only [htrF, Bool.false_eq_true, ite_false] at hstepR8
          obtain ⟨heq, hanc⟩ := hfinish_move st0 hstepR8
          have hyv_not_ptr : ∀ o, yv ≠ .ptr o := fun o ho => by
            have htrT := ptr_eval_implies_trackedRoot hreg hinv_k hr_dom.1 hca (ho ▸ hval)
            rw [htrT] at htrF; cases htrF
          have hyv_hv_not_ptr : ∀ o, yv.toHeapVal ≠ Val.ptr o := fun o ho => by
            cases yv with
            | ptr v' => exact hyv_not_ptr v' rfl
            | null | scalar _ | weak _ => simp [CoreVal.toHeapVal] at ho
          refine ⟨st0, heq, by simpa [stepFieldStoreMult, htrF] using hlin0,
                  fun _ _ _ j hj => ⟨j, severAllPhiBorrows_borrowed_inv hj⟩,
                  fun x hx j => severAllPhiBorrows_ne_borrowed hx j,
                  fun _ => hanc,
                  fun _ v hv => absurd hv (hyv_hv_not_ptr v),
                  fun o => by simp [stepFieldStoreMult, htrF, hyv_hv_not_ptr o]⟩
  obtain ⟨s1, hlinNext_eq, hlin_s1, hs1_bor_inv, hs1_nphi, hmove_anchor, hmove_root, hm_roots⟩ := hlin_and_roots
  -- Prove `WF TG heap'` and `WeakFlagFwd heap'` for BOTH `.elide` and `.barrier`!
  let heap' := stepFieldStorePtrHeap TG em st.heap u slot yv mode ann
  have hwf_and_flag : WF TG heap' ∧ WeakFlagFwd heap' := by
    unfold heap' stepFieldStorePtrHeap
    cases hpol : effectiveStorePolicy em ann with
    | elide =>
      -- `em = true` and `ann = .elide w`!
      have hann_elide : ∃ w, ann = .elide w := by
        unfold effectiveStorePolicy at hpol
        cases em <;> cases ann <;> simp at hpol
        rename_i w; exact ⟨w, rfl⟩
      obtain ⟨w, rfl⟩ := hann_elide
      have hwit := hr8.elide_witness_ok st.blk blk st.idx inst linCur recv slot val mode w hblk hinst hrunCur hop
      have hev := checked_witness_implies_acyclicEvidence hdom hreg hty horacle ht hinit hk hinv_prefix
        hlinCur hsbCur hpbCur hblk hinst hop hrecv hval huse_recv huse_val hwit
      cases mode with
      | copy =>
        exact ⟨theorem_2_3_storeCopy_elide_preserves_wf hinv_k.wf hru hslot_mem hyv_heap_live hcompat hev,
               execStoreCopy_weakFlagFwd hinv_k.weak_flag⟩
      | move =>
        exact ⟨theorem_2_3_storeMove_elide_preserves_wf hinv_k.wf hru hslot_mem (hmove_root rfl) hcompat hev,
               execStoreMove_weakFlagFwd hinv_k.weak_flag⟩
    | barrier =>
      cases mode with
      | copy =>
        have hanchor_e4 : SafeState.Reach_heap TG (micro1_copy st.heap yv.toHeapVal) u := by
          obtain ⟨hu_l, w, hw_r, hw_reach⟩ := hu_reach
          have hmc : (micro1_copy st.heap yv.toHeapVal).liveIds = st.heap.liveIds ∧
              (micro1_copy st.heap yv.toHeapVal).roots = st.heap.roots ∧
              ∀ e ∈ (st.heap.G_heap TG).edges, e ∈ ((micro1_copy st.heap yv.toHeapVal).G_heap TG).edges := by
            unfold micro1_copy; cases yv.toHeapVal with
            | null | scalar => exact ⟨rfl, rfl, fun _ h => h⟩
            | ptr v =>
              dsimp only; cases hv : st.heap.heap v with
              | none => exact ⟨rfl, rfl, fun _ h => h⟩
              | some rv =>
                dsimp only; cases rv.immortal with
                | true => exact ⟨rfl, rfl, fun _ h => h⟩
                | false =>
                  exact ⟨rfl, rfl, fun e he => (SafeState.setRc_G_heap_edges TG st.heap v (rv.rc + 1) e).mpr he⟩
          exact ⟨by change u ∈ (micro1_copy st.heap yv.toHeapVal).liveIds; rw [hmc.1]; exact hu_l,
            w, by unfold SafeState.rootSupp; rw [hmc.2.1]; exact hw_r,
            reach_preserved_of_edges_ne_target hw_reach (fun e he _ => hmc.2.2 e he)⟩
        have he4 := r8_guarantees_E4_receiver_anchor_of_reach (mode := .copy) (y := yv.toHeapVal) hru hslot_mem (Or.inr hanchor_e4)
        exact ⟨execStoreCopy_barrier_preserves_wf hinv_k.wf hru hslot_mem hyv_heap_live hcompat he4,
               execStoreCopy_weakFlagFwd hinv_k.weak_flag⟩
      | move =>
        have hanchor_e4 : (StoreMode.move = .move ∧ yv.toHeapVal = Val.ptr u) ∨
            SafeState.Reach_heap TG (micro1_move st.heap yv.toHeapVal) u := by
          rcases hmove_anchor rfl with hsame | huse1
          · left
            have heq := maySameObjAlias_eval_eq hdom hreg hty ht hinitB hinitI hk hrecv_dom hval_dom hsame
            rw [hrecv, hval] at heq; cases heq
            exact ⟨rfl, rfl⟩
          · right
            have hm1_le : ∀ r < fn.numRegs, stepFieldStoreMult fn st.ownedMult val .move r ≤ st.ownedMult r := by
              intro r _
              unfold stepFieldStoreMult; cases val with
              | constNull | constScalar _ => exact Nat.le_refl _
              | reg vr =>
                dsimp only; split
                · unfold decMult; by_cases hrv : r = fn.stripCopyAliases vr
                  · subst hrv; simp
                  · simp [beq_eq_false_iff_ne.mpr hrv]
                · exact Nat.le_refl _
            have hsb_s1 : SlotBorrowSound fn st s1 := fun r hr hcan ⟨j, hj⟩ bRecv bSlot hsbR o ho =>
              hsbCur r hr hcan (hs1_bor_inv r hr hcan j hj) bRecv bSlot hsbR o ho
            have hpb_s1 : PhiBorrowSoundWithMult TG fn st (stepFieldStoreMult fn st.ownedMult val .move) s1 :=
              fun r _ _ hphi h0 _ _ => absurd h0 (hs1_nphi r hphi 0)
            obtain ⟨w, hw_pos, hw_reach, _⟩ := checkR8UseOp_implies_reach_with_mult hdom hreg hty horacle ht hinitB hinitI hk hinv_prefix
              hm1_le hlin_s1 hsb_s1 hpb_s1 hrecv_dom huse1 hrecv
            have hroots1 : (micro1_move st.heap yv.toHeapVal).roots w ≥ 1 := by
              have hmr := hm_roots w
              have hp := hinv_k.root_partition w
              dsimp only [st] at hmr hp hw_pos ⊢
              unfold micro1_move; cases hv : yv.toHeapVal with
              | null | scalar => simp [hv] at hmr ⊢; omega
              | ptr v =>
                dsimp only [SafeState.decRoot]
                by_cases hvw : w = v
                · subst hvw; simp [hv] at hmr ⊢; omega
                · have hne : Val.ptr v ≠ Val.ptr w := fun h => hvw (Val.ptr.inj h).symm
                  simp [hv, hvw, hne] at hmr ⊢; omega
            have hlive1 : u ∈ (micro1_move st.heap yv.toHeapVal).liveIds := by
              unfold micro1_move; cases yv.toHeapVal <;> exact hu_live
            have hg1 : (micro1_move st.heap yv.toHeapVal).G_heap TG = st.heap.G_heap TG := by
              unfold micro1_move; cases yv.toHeapVal <;> rfl
            exact ⟨hlive1, w, hroots1, hg1 ▸ hw_reach⟩
        have he4 := r8_guarantees_E4_receiver_anchor_of_reach (mode := .move) (y := yv.toHeapVal) hru hslot_mem hanchor_e4
        exact ⟨execStoreMove_barrier_preserves_wf hinv_k.wf hru hslot_mem (hmove_root rfl) hcompat he4,
               execStoreMove_weakFlagFwd hinv_k.weak_flag⟩
  -- Unified monotonicity properties of `heap'` via `micro4_5_mono_props`!
  have hheap_props :
      (∀ o ∈ heap'.liveIds, o ∈ st.heap.liveIds) ∧
      (∀ o, heap'.roots o + (if mode = .move ∧ yv.toHeapVal = Val.ptr o then 1 else 0) = st.heap.roots o) ∧
      heap'.weakIds = st.heap.weakIds ∧
      (∀ cb wr' o, heap'.weakCB cb = some wr' → wr'.target = some o →
        ∃ wr, st.heap.weakCB cb = some wr ∧ wr.target = some o) ∧
      (∀ o r', heap'.heap o = some r' →
        ∃ r, st.heap.heap o = some r ∧ r'.ty = r.ty ∧
          (∀ s, (o ≠ u ∨ s ≠ slot) → r'.slots s = r.slots s) ∧
          (∀ s hv, r'.slots s = some hv → (o = u ∧ s = slot ∧ hv = yv.toHeapVal) ∨ r.slots s = some hv)) := by
    have hcore : ∀ (s1 : SafeState),
        s1.liveIds = st.heap.liveIds →
        (∀ o, s1.roots o + (if mode = .move ∧ yv.toHeapVal = Val.ptr o then 1 else 0) = st.heap.roots o) →
        s1.weakIds = st.heap.weakIds →
        s1.weakCB = st.heap.weakCB →
        (∀ o r1, s1.heap o = some r1 → ∃ r, st.heap.heap o = some r ∧ r1.ty = r.ty ∧ r1.slots = r.slots) →
        ∀ zOld pol,
        let sf := micro5_witnessBarrier TG (micro4_releaseOld TG (micro3_overwrite s1 u slot yv.toHeapVal) zOld) u yv.toHeapVal pol
        (∀ o ∈ sf.liveIds, o ∈ st.heap.liveIds) ∧
        (∀ o, sf.roots o + (if mode = .move ∧ yv.toHeapVal = Val.ptr o then 1 else 0) = st.heap.roots o) ∧
        sf.weakIds = st.heap.weakIds ∧
        (∀ cb wr' o, sf.weakCB cb = some wr' → wr'.target = some o →
          ∃ wr, st.heap.weakCB cb = some wr ∧ wr.target = some o) ∧
        (∀ o r', sf.heap o = some r' →
          ∃ r, st.heap.heap o = some r ∧ r'.ty = r.ty ∧
            (∀ s, (o ≠ u ∨ s ≠ slot) → r'.slots s = r.slots s) ∧
            (∀ s hv, r'.slots s = some hv → (o = u ∧ s = slot ∧ hv = yv.toHeapVal) ∨ r.slots s = some hv)) := by
      intro s1 hs1_l hs1_r hs1_wi hs1_wc hs1_h zOld pol
      have h45 := micro4_5_mono_props (TG := TG) (micro3_overwrite s1 u slot yv.toHeapVal) zOld u yv.toHeapVal pol
      refine ⟨fun o ho => hs1_l ▸ h45.1 o ho, fun o => by rw [h45.2.1]; exact hs1_r o,
              h45.2.2.1.trans hs1_wi, fun cb wr' o hcb' htar' => ?_, fun o r' hr' => ?_⟩
      · obtain ⟨wr, hcb, htar⟩ := h45.2.2.2.1 cb wr' hcb' o htar'
        exact ⟨wr, hs1_wc ▸ hcb, htar⟩
      · obtain ⟨r3, hr3, ht3, _, hsl3, _⟩ := h45.2.2.2.2.1 o r' hr'
        unfold micro3_overwrite SafeState.setSlot SafeState.updateObj at hr3
        by_cases hou : o = u
        · subst hou; cases hsu : s1.heap o with
          | none => simp [hsu] at hr3
          | some r1 =>
            simp only [ite_true, hsu, Option.map_some, Option.some.injEq] at hr3; subst hr3
            obtain ⟨r0, hr0, ht1, hsl1⟩ := hs1_h o r1 hsu
            refine ⟨r0, hr0, ht3.trans ht1, fun s hne => ?_, fun s hv hvs => ?_⟩
            · rw [hsl3]; rcases hne with hne | hne
              · exact absurd rfl hne
              · simp only [hne, ite_false]; rw [hsl1]
            · rw [hsl3] at hvs
              by_cases hss : s = slot
              · subst hss; simp only [ite_true, Option.some.injEq] at hvs; exact Or.inl ⟨rfl, rfl, hvs.symm⟩
              · simp only [hss, ite_false] at hvs; exact Or.inr (hsl1 ▸ hvs)
        · simp only [hou, ite_false] at hr3
          obtain ⟨r0, hr0, ht1, hsl1⟩ := hs1_h o r3 hr3
          exact ⟨r0, hr0, ht3.trans ht1, fun s _ => by rw [hsl3, hsl1], fun s hv hvs => Or.inr (hsl1 ▸ hsl3 ▸ hvs)⟩
    unfold heap' stepFieldStorePtrHeap
    cases mode with
    | copy =>
      unfold execStoreCopy; dsimp only
      refine hcore (micro1_copy st.heap yv.toHeapVal) ?_ ?_ ?_ ?_ ?_ _ _
      · unfold micro1_copy; cases hv : yv.toHeapVal with
        | ptr v => dsimp only; cases st.heap.heap v with | none => rfl | some rv => dsimp only; cases rv.immortal <;> rfl
        | null | scalar => rfl
      · intro o; simp only [reduceCtorEq, false_and, ite_false, Nat.add_zero]
        unfold micro1_copy; cases hv : yv.toHeapVal with
        | ptr v => dsimp only; cases st.heap.heap v with | none => rfl | some rv => dsimp only; cases rv.immortal <;> rfl
        | null | scalar => rfl
      · unfold micro1_copy; cases hv : yv.toHeapVal with
        | ptr v => dsimp only; cases st.heap.heap v with | none => rfl | some rv => dsimp only; cases rv.immortal <;> rfl
        | null | scalar => rfl
      · unfold micro1_copy; cases hv : yv.toHeapVal with
        | ptr v => dsimp only; cases st.heap.heap v with | none => rfl | some rv => dsimp only; cases rv.immortal <;> rfl
        | null | scalar => rfl
      · intro o r1 hr1; unfold micro1_copy at hr1
        cases hv : yv.toHeapVal with
        | ptr v =>
          rw [hv] at hr1; dsimp only at hr1; cases hst_v : st.heap.heap v with
          | none => rw [hst_v] at hr1; exact ⟨r1, hr1, rfl, rfl⟩
          | some rv =>
            rw [hst_v] at hr1; dsimp only at hr1
            cases hi : rv.immortal with
            | true => rw [hi] at hr1; simp only [ite_true] at hr1; exact ⟨r1, hr1, rfl, rfl⟩
            | false =>
              rw [hi] at hr1; simp only [Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj] at hr1
              by_cases hov : o = v
              · subst hov; simp only [ite_true, hst_v, Option.map_some, Option.some.injEq] at hr1; subst hr1; exact ⟨rv, hst_v, rfl, rfl⟩
              · simp only [hov, ite_false] at hr1; exact ⟨r1, hr1, rfl, rfl⟩
        | null | scalar => rw [hv] at hr1; exact ⟨r1, hr1, rfl, rfl⟩
    | move =>
      unfold execStoreMove; dsimp only
      refine hcore (micro1_move st.heap yv.toHeapVal) ?_ ?_ ?_ ?_ ?_ _ _
      · unfold micro1_move; cases hv : yv.toHeapVal <;> rfl
      · intro o; unfold micro1_move; cases hv : yv.toHeapVal with
        | null | scalar => simp
        | ptr v =>
          have hpos := hmove_root rfl v hv
          dsimp only [SafeState.decRoot]
          by_cases hov : o = v
          · subst hov; simp; omega
          · simp [hov, Ne.symm hov]
      · unfold micro1_move; cases hv : yv.toHeapVal <;> rfl
      · unfold micro1_move; cases hv : yv.toHeapVal <;> rfl
      · intro o r1 hr1; exact ⟨r1, by unfold micro1_move at hr1; cases hv : yv.toHeapVal <;> rw [hv] at hr1 <;> exact hr1, rfl, rfl⟩
  have hsurv_ty : ∀ o r r', st.heap.heap o = some r → heap'.heap o = some r' → r'.ty = r.ty := by
    intro o r r' hr hr'
    obtain ⟨r0, hr0, hty0, _, _⟩ := hheap_props.2.2.2.2 o r' hr'
    rw [hr] at hr0; cases hr0; exact hty0
  refine {
    wf := hwf_and_flag.1
    weak_flag := hwf_and_flag.2
    heap_slots_typed := fun o r' s hv T_s ho' hslotT hr's => ?_
    pc_valid := ⟨blk, hblk, hilt⟩
    lin_sound := ⟨linNext, hrunNext, hlinNext_eq ▸ linSound_severOnWrite hlin_s1 recv slot,
      hlinNext_eq ▸ slotBorrowSound_of_slotWrite hreg hty hinv_k hsbCur rfl hrx_ty hru hsub_u hs1_bor_inv
        (fun o r' hr' => let ⟨r0, hr0, _, hneq, _⟩ := hheap_props.2.2.2.2 o r' hr'; ⟨r0, hr0, hneq⟩),
      fun r _ hcan hphi h0 _ _ => by
        rw [hlinNext_eq] at h0; unfold severOnWrite at h0
        rw [isPhiBorrowDef_slotBorrowOf_none hcan hphi] at h0
        exact absurd h0 (hs1_nphi r hphi 0)⟩
    fresh_bounds := ⟨fun o ho => hinv_k.fresh_bounds.1 o (hheap_props.1 o ho),
                     fun cb hcb => hinv_k.fresh_bounds.2 cb (hheap_props.2.2.1 ▸ hcb)⟩
    regs_bounded := hinv_k.regs_bounded
    weakTys_ok := weakTys_ok_of_surv hinv_k.weakTys_ok hwf_and_flag.1 hsurv_ty hheap_props.2.2.2.1
    root_partition := fun o => by
      dsimp only
      have h1 := hheap_props.2.1 o
      dsimp only [st, heap'] at h1
      have h2 := hm_roots o
      dsimp only [st] at h2
      have h3 := hinv_k.root_partition o
      dsimp only [st] at h3
      by_cases hm : mode = .move ∧ yv.toHeapVal = Val.ptr o
      · simp only [eq_true hm, ite_true] at h1 h2; omega
      · simp only [eq_false hm, ite_false] at h1 h2; omega
    zeroInit_null := hinv_k.zeroInit_null
    extPinned_root := hinv_k.extPinned_root
    regs_ty_live := regs_ty_live_of_heap_step hinv_k hwf_and_flag.1 hsurv_ty
      (fun cb wr' o _ hcb' htar' => hheap_props.2.2.2.1 cb wr' o hcb' htar')
      (fun o ho _ => hheap_props.1 o ho)
      (fun cb hcb _ => hheap_props.2.2.1 ▸ hcb)
    regs_ptr_strong := hinv_k.regs_ptr_strong
    regs_weak_ty := hinv_k.regs_weak_ty
    ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
  }
  -- Discharge `heap_slots_typed` for `heap'`!
  obtain ⟨r0, hr0, hty0, _, hslots0⟩ := hheap_props.2.2.2.2 o r' ho'
  rcases hslots0 s hv hr's with ⟨rfl, rfl, rfl⟩ | hrs0
  · rw [hru] at hr0; cases hr0
    have hT_eq : T_s = T_slot := Option.some.inj ((hty0 ▸ hslotT).symm.trans hslot_ru)
    subst hT_eq
    cases yv with
    | null => exact Or.inl rfl
    | scalar _ =>
      rcases hts_strong with ⟨tn, htn⟩ | hto
      · rw [htn] at hyv_slot_dyn; exact False.elim hyv_slot_dyn
      · rw [hto] at hyv_slot_dyn; exact False.elim hyv_slot_dyn
    | weak cb => exact absurd rfl (hyv_not_weak cb)
    | ptr v =>
      right
      refine ⟨v, rfl, ?_⟩
      have hs_mem' : s ∈ TG.strongSlots r'.ty := (FS.slotTy_dom r'.ty s).mp (by simp [hslotT])
      have hv_live' : v ∈ heap'.liveIds := hwf_and_flag.1.i3_heap_closure o r' s v ho' hs_mem' hr's
      have hsome' : (heap'.heap v).isSome := (heap'.heap_dom v).mpr hv_live'
      cases hrv' : heap'.heap v with
      | none => simp [hrv'] at hsome'
      | some rv' =>
        rcases hts_strong with ⟨tn, htn⟩ | hto
        · rw [htn] at hyv_slot_dyn ⊢
          obtain ⟨rv0, hrv0, hsub0⟩ := hyv_slot_dyn
          exact ⟨rv', hrv', (hsurv_ty v rv0 rv' hrv0 hrv').symm ▸ hsub0⟩
        · rw [hto]; exact ⟨rv', hrv'⟩
  · rcases hinv_k.heap_slots_typed o r0 s hv T_s hr0 (hty0 ▸ hslotT) hrs0 with rfl | ⟨v, rfl, hty_v⟩
    · exact Or.inl rfl
    · right
      refine ⟨v, rfl, ?_⟩
      have hs_mem' : s ∈ TG.strongSlots r'.ty := (FS.slotTy_dom r'.ty s).mp (by simp [hslotT])
      have hv_live' : v ∈ heap'.liveIds := hwf_and_flag.1.i3_heap_closure o r' s v ho' hs_mem' hr's
      have hsome' : (heap'.heap v).isSome := (heap'.heap_dom v).mpr hv_live'
      cases hrv' : heap'.heap v with
      | none => simp [hrv'] at hsome'
      | some rv' =>
        cases hts : T_s with
        | nominal tn =>
          rw [hts] at hty_v
          obtain ⟨rv0, hrv0, hsub0⟩ := hty_v
          exact ⟨rv', hrv', (hsurv_ty v rv0 rv' hrv0 hrv').symm ▸ hsub0⟩
        | openAny => exact ⟨rv', hrv'⟩
        | scalar | nullTy | weak _ => rw [hts] at hty_v; exact hty_v

/-! ### 8.2 Single-Step Preservation Across All 18 `CoreStep` Constructors (`theorem_1_checker_soundness_step`) -/

/-- Helper: if `l.find? p = some a`, then `p a = true`. -/
private theorem list_find?_some {α : Type _} {p : α → Bool} :
    ∀ {l : List α} {a : α}, l.find? p = some a → p a = true
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    unfold List.find? at h
    cases hx : p x with
    | true => simp [hx] at h; subst h; exact hx
    | false => simp [hx] at h; exact list_find?_some h

/-- Helper: `execAddRoot` preserves surviving object types, slots, weakIds, weakCB, and liveIds. -/
private theorem execAddRoot_mono_props {σ : SafeState} {p : ObjId} :
    (execAddRoot σ p).liveIds = σ.liveIds ∧
    (execAddRoot σ p).weakIds = σ.weakIds ∧
    (execAddRoot σ p).weakCB = σ.weakCB ∧
    (∀ o, (execAddRoot σ p).roots o = σ.roots o + (if o = p then 1 else 0)) ∧
    (∀ o r', (execAddRoot σ p).heap o = some r' →
      ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.slots = r.slots) := by
  unfold execAddRoot
  cases hp : σ.heap p with
  | none =>
    refine ⟨rfl, rfl, rfl, fun o => by by_cases hop : o = p <;> simp [SafeState.incRoot, hop],
            fun o r' hr' => ⟨r', hr', rfl, rfl⟩⟩
  | some rp =>
    dsimp only
    cases hi : rp.immortal with
    | true =>
      simp only [ite_true]
      refine ⟨rfl, rfl, rfl, fun o => by by_cases hop : o = p <;> simp [SafeState.incRoot, hop],
              fun o r' hr' => ⟨r', hr', rfl, rfl⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨rfl, rfl, rfl, fun o => by by_cases hop : o = p <;> simp [SafeState.setRc, SafeState.updateObj, SafeState.incRoot, hop], ?_⟩
      intro o r' hr'
      simp only [SafeState.setRc, SafeState.updateObj, SafeState.incRoot] at hr'
      by_cases hop : o = p
      · subst hop; simp only [ite_true, hp, Option.map_some, Option.some.injEq] at hr'; subst hr'
        exact ⟨rp, hp, rfl, rfl⟩
      · simp only [hop, ite_false] at hr'; exact ⟨r', hr', rfl, rfl⟩

/-- **Single-Step Checker Soundness (`theorem_1_checker_soundness_step`)**:
    For ANY Core-IR function accepted by `checkFunction TG FS fn = true`, EVERY single `CoreStep`
    (under EITHER `elideMode = true` OR `elideMode = false`) preserves the complete `FrameInv`
    invariant (`WF`, `WeakFlagFwd`, `HeapSlotsTyped`, `LinSound`, `root_partition`, `regs_ty_live`,
    `extPinned_root`, `zeroInit_null`, `ret_ty_ok`)! -/
theorem theorem_1_checker_soundness_step {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hchk : checkFunction TG FS fn = true)
    (hstrong_slots : StrongSlotsTyped TG FS)
    (horacle : CallOracleSound TG FS oracle)
    (horacle_extra : CallOracleExtra TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinit : InitFrameInv TG FS fn (tr[0]'(ht.nonempty)))
    {k : Nat} (hk : k + 1 < tr.length)
    (hinv_prefix : ∀ j (hj : j ≤ k), FrameInv TG FS fn (tr[j]'(Nat.lt_of_le_of_lt hj (Nat.lt_of_succ_lt hk)))) :
    FrameInv TG FS fn tr[k + 1] := by
  unfold checkFunction at hchk
  simp only [Bool.and_eq_true] at hchk
  have hdom := checkDominators_sound hchk.1.1.1
  have hreg := checkRegDefs_sound hchk.1.1.2
  have hty := checkTypingAndSSA_valid hchk.1.2
  have hr8 := checkR8AndWitnesses_valid hchk.2
  have hk_lt : k < tr.length := Nat.lt_of_succ_lt hk
  have hinv_k : FrameInv TG FS fn (tr[k]'hk_lt) := hinv_prefix k (Nat.le_refl k)
  have hinitB : (tr[0]'(ht.nonempty)).blk = 0 := hinit.pc_entry.1
  have hinitI : (tr[0]'(ht.nonempty)).idx = 0 := hinit.pc_entry.2.1
  have hstep := ht.step_at k hk
  -- Non-zeroInit / non-extPinned helper for instruction destinations
  have hdst_not_zi : ∀ (blk : Block) (inst : Inst) (dst : RegId),
      fn.blocks[(tr[k]'hk_lt).blk]? = some blk → blk.insts[(tr[k]'hk_lt).idx]? = some inst →
      inst.dst = some dst → inst.op ≠ .zeroInit → fn.isZeroInitReg dst = false := by
    intro blk inst dst hblk hinst hdst hnop
    have hdef := (hreg.inst_dst_ok _ blk _ inst dst hblk hinst hdst).2.1
    unfold CoreFunction.isZeroInitReg CoreFunction.getInst?
    rw [hdef]; dsimp only; rw [hblk]; dsimp only; rw [hinst]; dsimp only
    exact beq_eq_false_iff_ne.mpr hnop
  have hdst_not_pin : ∀ (blk : Block) (inst : Inst) (dst : RegId),
      fn.blocks[(tr[k]'hk_lt).blk]? = some blk → blk.insts[(tr[k]'hk_lt).idx]? = some inst →
      inst.dst = some dst → (∀ fid args abi, inst.op ≠ .call fid args abi) → fn.isExtPinnedBorrowDef dst = false := by
    intro blk inst dst hblk hinst hdst hnc
    have hdef := (hreg.inst_dst_ok _ blk _ inst dst hblk hinst hdst).2.1
    have hnbp : fn.extPinnedBPs.contains dst = false :=
      extPinnedBPs_contains_false_of_not_blockParam (fun _ _ h => by rw [hdef] at h; cases h)
    unfold CoreFunction.isExtPinnedBorrowDef CoreFunction.isDirectExtPinnedDef CoreFunction.getInst?
    rw [hnbp, hdef]; simp only [Bool.or_false]; rw [hblk]; dsimp only; rw [hinst]; dsimp only
    cases hop : inst.op with
    | call fid args abi => exact absurd hop (hnc fid args abi)
    | _ => rfl
  -- Dispatch over all 18 `CoreStep` constructors!
  generalize hnext_eq : tr[k + 1] = stNext at hstep ⊢
  cases hstep with
  | @alloc blk inst dst ty hret hblk hinst hop hdst hfresh =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, hpbCur, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have ⟨hdst_lt, hdst_def, hdst_ty, hdst_can⟩ :=
      dst_canon_of_not_copy hreg hblk hinst hdst (fun s h => by rw [hop] at h; cases h)
    have hdst_nbfl : fn.slotBorrowOf dst = none :=
      slotBorrowOf_none_of_inst_ne hdst_can hdst_def hblk hinst (fun _ _ h => by rw [hop] at h; cases h)
    have hty_a := hty.inst_ty_ok _ blk _ inst hblk hinst
    rw [hop] at hty_a; dsimp only at hty_a
    have hdst_nom : fn.regTy dst = .nominal ty := hdst_ty.trans hty_a.2
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop, hdst] at hstepR8; dsimp only at hstepR8
    have hcanO : canDefineOwned linCur dst = true := by
      cases h : canDefineOwned linCur dst with | true => rfl | false => rw [h] at hstepR8; simp at hstepR8
    simp only [hcanO, ite_true, Option.some.injEq] at hstepR8; subst hstepR8
    have hm0 := canDefineOwned_mult_zero hlinCur hdst_lt hdst_can hcanO
    have ⟨hwf', hflag'⟩ := execAlloc_preserves_wf hinv_k.wf hinv_k.weak_flag hfresh ty
    let heap' := execAlloc TG (tr[k]'hk_lt).heap (tr[k]'hk_lt).nextObj hfresh ty
    have hsurv_ty : ∀ o r r', (tr[k]'hk_lt).heap.heap o = some r → heap'.heap o = some r' → r'.ty = r.ty := by
      intro o r r' hr hr'
      have hne : o ≠ (tr[k]'hk_lt).nextObj := fun h => hfresh (h ▸ ((tr[k]'hk_lt).heap.heap_dom o).mp (by simp [hr]))
      simp only [heap', execAlloc, hne, ite_false] at hr'
      rw [hr] at hr'; cases hr'; rfl
    have hno_obj : ∀ o ∈ heap'.liveIds, o < (tr[k]'hk_lt).nextObj → o ∈ (tr[k]'hk_lt).heap.liveIds := by
      intro o ho hlt
      rcases List.mem_cons.mp ho with h1 | hmem
      · exact absurd h1 (Nat.ne_of_lt hlt)
      · exact hmem
    have hreg_old_ty := regs_ty_live_of_heap_step hinv_k hwf' hsurv_ty
      (fun _ wr' _ _ hcb' htar' => ⟨wr', hcb', htar'⟩) hno_obj (fun _ h _ => h)
    refine {
      wf := hwf'
      weak_flag := hflag'
      heap_slots_typed := fun o r' s hv T_s ho' hslotT hr's => ?_
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨setLin (severOnDef fn dst linCur) dst (.owned 1), hrunNext, fun r hr hrc => ?_,
        slotBorrowSound_of_setReg_nonSlotBorrow hreg hty hinv_k hsbCur hdst_nbfl rfl (fun _ _ _ j hj => ⟨j, hj⟩)
          (fun u ru' hu_lt hru' => by
            have hne : u ≠ (tr[k]'hk_lt).nextObj := Nat.ne_of_lt hu_lt
            simp only [execAlloc, hne, ite_false] at hru'; exact ⟨ru', hru', rfl⟩),
        phiBorrowSound_of_setReg_mono hreg hblk hinst hdst hpbCur rfl rfl
          (fun w => by
            rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 (.ptr (tr[k]'hk_lt).nextObj) 1 w]
            exact Nat.le_add_right _ _)
          (fun x hx => List.mem_cons_of_mem _ hx)
          (g_heap_edges_mono_of_surv (fun x hx => List.mem_cons_of_mem _ hx) (fun u ru hru => by
            have hne : u ≠ (tr[k]'hk_lt).nextObj := fun h => hfresh (h ▸ ((tr[k]'hk_lt).heap.heap_dom u).mp (by simp [hru]))
            exact ⟨ru, by simp [execAlloc, hne, hru], rfl, rfl⟩))⟩
      fresh_bounds := ⟨fun o ho => ?_, hinv_k.fresh_bounds.2⟩
      regs_bounded := ⟨fun r hr o hro => ?_, fun r hr cb hcb => ?_⟩
      weakTys_ok := weakTys_ok_of_surv hinv_k.weakTys_ok hwf' hsurv_ty (fun _ wr' _ h1 h2 => ⟨wr', h1, h2⟩)
      root_partition := fun o => ?_
      zeroInit_null := fun r hr hz v hv => ?_
      extPinned_root := fun r hr hcan hpin o ho => ?_
      regs_ty_live := fun r hr v hv hp hw => ?_
      regs_ptr_strong := fun r hr o ho => ?_
      regs_weak_ty := fun r hr cb hcb => ?_
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
    · -- `heap_slots_typed`
      simp only [execAlloc] at ho'
      by_cases hon : o = (tr[k]'hk_lt).nextObj
      · subst hon; simp only [ite_true, Option.some.injEq] at ho'; subst ho'
        dsimp only at hr's; split at hr's
        · cases hr's; exact Or.inl rfl
        · cases hr's
      · simp only [hon, ite_false] at ho'
        rcases hinv_k.heap_slots_typed o r' s hv T_s ho' hslotT hr's with rfl | ⟨v, rfl, hty_v⟩
        · exact Or.inl rfl
        · right; refine ⟨v, rfl, ?_⟩
          have hvn : v ≠ (tr[k]'hk_lt).nextObj := fun h => by
            have hs_m : s ∈ TG.strongSlots r'.ty := (FS.slotTy_dom r'.ty s).mp (by simp [hslotT])
            exact hfresh (h ▸ hinv_k.wf.i3_heap_closure o r' s v ho' hs_m hr's)
          cases hts : T_s with
          | nominal tn =>
            rw [hts] at hty_v; obtain ⟨rv, hrv, hsub⟩ := hty_v
            exact ⟨rv, by simp [execAlloc, hvn, hrv], hsub⟩
          | openAny =>
            rw [hts] at hty_v; obtain ⟨rv, hrv⟩ := hty_v
            exact ⟨rv, by simp [execAlloc, hvn, hrv]⟩
          | scalar | nullTy | weak _ => rw [hts] at hty_v; exact hty_v
    · -- `lin_sound`
      by_cases hrd : r = dst
      · subst hrd; simp [setMult, setLin, LinMultMatch]
      · simp only [setMult, setLin, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false]
        exact linSound_severOnDef hlinCur dst r hr hrc
    · -- `fresh_bounds.1`
      rcases List.mem_cons.mp ho with rfl | hmem
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hinv_k.fresh_bounds.1 o hmem)
    · -- `regs_bounded.1`
      by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq, CoreVal.ptr.injEq] at hro
        subst hro; exact Nat.lt_succ_self _
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hro
        exact Nat.lt_succ_of_lt (hinv_k.regs_bounded.1 r hr o hro)
    · -- `regs_bounded.2`
      by_cases hrd : r = dst
      · subst hrd; simp [setReg] at hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_bounded.2 r hr cb hcb
    · -- `root_partition`
      rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 (.ptr (tr[k]'hk_lt).nextObj) 1 o]
      have hpart := hinv_k.root_partition o
      simp only [execAlloc]
      by_cases hon : o = (tr[k]'hk_lt).nextObj
      · subst hon; simp only [ite_true]; omega
      · have hne : CoreVal.ptr (tr[k]'hk_lt).nextObj ≠ CoreVal.ptr o := fun h => hon (CoreVal.ptr.inj h).symm
        simp only [hon, hne, ite_false]; omega
    · -- `zeroInit_null`
      by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_zi blk inst r hblk hinst hdst (by rw [hop]; intro h; cases h)] at hz; cases hz
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv
        exact hinv_k.zeroInit_null r hr hz v hv
    · -- `extPinned_root`
      by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_pin blk inst r hblk hinst hdst (fun _ _ _ h => by rw [hop] at h; cases h)] at hpin; cases hpin
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.extPinned_root r hr hcan hpin o ho
    · -- `regs_ty_live`
      by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hv; subst hv
        rw [hdst_nom]
        exact ⟨{ ty := ty, rc := 1, immortal := false,
                 slots := fun s => if s ∈ TG.strongSlots ty then some Val.null else none,
                 hasWeak := false, inWitness := false },
               by simp [execAlloc], TypeGraph.IsSubtype.refl ty⟩
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv
        exact hreg_old_ty r hr v hv hp hw
    · -- `regs_ptr_strong`
      by_cases hrd : r = dst
      · subst hrd; rw [hdst_nom]; rfl
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.regs_ptr_strong r hr o ho
    · -- `regs_weak_ty`
      by_cases hrd : r = dst
      · subst hrd; simp [setReg] at hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_weak_ty r hr cb hcb
  | @copy blk inst dst src v hret hblk hinst hop hdst heval =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, hpbCur, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop] at hstepR8; simp only [Option.some.injEq] at hstepR8; subst hstepR8
    have hty_c := hty.inst_ty_ok _ blk _ inst hblk hinst
    rw [hop] at hty_c; dsimp only at hty_c
    obtain ⟨hdst_lt, hdst_def, hdst_ty⟩ := hreg.inst_dst_ok _ blk _ inst dst hblk hinst hdst
    have hsrc_lt : ∀ r, src = .reg r → r < fn.numRegs := fun r hr =>
      (operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst src (by rw [hop]; exact List.mem_cons_self ..))).1
    have hroot_eq : ∀ o, regRootCount fn (setReg (tr[k]'hk_lt).regs dst v) (tr[k]'hk_lt).ownedMult o =
        regRootCount fn (tr[k]'hk_lt).regs (tr[k]'hk_lt).ownedMult o := by
      intro o
      cases src with
      | reg s =>
        have hstep_c : fn.stepCopyAlias dst = some s := by
          unfold CoreFunction.stepCopyAlias CoreFunction.getInst?
          rw [hdst_def]; dsimp only; rw [hblk]; dsimp only; rw [hinst]; dsimp only; rw [hop]
        have hnc : fn.stripCopyAliases dst ≠ dst := fun heq => by
          have hnone := hreg.copy_root_not_copy dst hdst_lt
          rw [heq, hstep_c] at hnone; cases hnone
        exact regRootCount_setReg_nonCanon fn _ _ hnc v o
      | constNull =>
        unfold regRootCount; congr 1; apply List.map_congr_left; intro x _
        by_cases hxd : x = dst
        · subst hxd
          simp only [evalOperand, Option.some.injEq] at heval; subst heval
          have hst_np : (tr[k]'hk_lt).regs x ≠ some (.ptr o) := fun h => by
            have hstr := hinv_k.regs_ptr_strong x hdst_lt o h
            rw [hdst_ty, hty_c.2] at hstr
            simp [CoreFunction.opTy, StaticTy.isStrongPtr] at hstr
          have h1 : (setReg (tr[k]'hk_lt).regs x .null x == some (.ptr o)) = false := by
            simp [setReg]
          have h2 : ((tr[k]'hk_lt).regs x == some (.ptr o)) = false := beq_eq_false_iff_ne.mpr hst_np
          simp [h1, h2]
        · simp [setReg, hxd]
      | constScalar n =>
        unfold regRootCount; congr 1; apply List.map_congr_left; intro x _
        by_cases hxd : x = dst
        · subst hxd
          simp only [evalOperand, Option.some.injEq] at heval; subst heval
          have hst_np : (tr[k]'hk_lt).regs x ≠ some (.ptr o) := fun h => by
            have hstr := hinv_k.regs_ptr_strong x hdst_lt o h
            rw [hdst_ty, hty_c.2] at hstr
            simp [CoreFunction.opTy, StaticTy.isStrongPtr] at hstr
          have h1 : (setReg (tr[k]'hk_lt).regs x (.scalar n) x == some (.ptr o)) = false := by
            simp [setReg]
          have h2 : ((tr[k]'hk_lt).regs x == some (.ptr o)) = false := beq_eq_false_iff_ne.mpr hst_np
          simp [h1, h2]
        · simp [setReg, hxd]
    refine {
      wf := hinv_k.wf
      weak_flag := hinv_k.weak_flag
      heap_slots_typed := hinv_k.heap_slots_typed
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨linCur, hrunNext, hlinCur, fun r hr hcan hbor bRecv bSlot hsbR o ho => by
        have hbRecv_can := (slotBorrowOf_recv_lt hreg hty hr hsbR).2
        have hne_both : r ≠ dst ∧ bRecv ≠ dst := by
          cases src with
          | reg s =>
            have hstep_c : fn.stepCopyAlias dst = some s := by
              unfold CoreFunction.stepCopyAlias CoreFunction.getInst?
              rw [hdst_def]; dsimp only; rw [hblk]; dsimp only; rw [hinst]; dsimp only; rw [hop]
            have hnc : fn.stripCopyAliases dst ≠ dst := fun heq => by
              have hnone := hreg.copy_root_not_copy dst hdst_lt
              rw [heq, hstep_c] at hnone; cases hnone
            exact ⟨fun h => hnc (h ▸ hcan), fun h => hnc (h ▸ hbRecv_can)⟩
          | constNull =>
            simp only [evalOperand, Option.some.injEq] at heval; subst heval
            have hne_r : r ≠ dst := fun h => by subst h; simp [setReg] at ho
            have hne_b : bRecv ≠ dst := fun h => by
              subst h
              have hbf := beq_eq_false_iff_ne.mpr hne_r
              simp only [setReg, hbf, Bool.false_eq_true, ite_false] at ho
              obtain ⟨u, hu, _⟩ := hsbCur r hr hcan hbor bRecv bSlot hsbR o ho
              have hstr := hinv_k.regs_ptr_strong bRecv hdst_lt u hu
              rw [hdst_ty, hty_c.2] at hstr; simp [CoreFunction.opTy, StaticTy.isStrongPtr] at hstr
            exact ⟨hne_r, hne_b⟩
          | constScalar n =>
            simp only [evalOperand, Option.some.injEq] at heval; subst heval
            have hne_r : r ≠ dst := fun h => by subst h; simp [setReg] at ho
            have hne_b : bRecv ≠ dst := fun h => by
              subst h
              have hbf := beq_eq_false_iff_ne.mpr hne_r
              simp only [setReg, hbf, Bool.false_eq_true, ite_false] at ho
              obtain ⟨u, hu, _⟩ := hsbCur r hr hcan hbor bRecv bSlot hsbR o ho
              have hstr := hinv_k.regs_ptr_strong bRecv hdst_lt u hu
              rw [hdst_ty, hty_c.2] at hstr; simp [CoreFunction.opTy, StaticTy.isStrongPtr] at hstr
            exact ⟨hne_r, hne_b⟩
        have hbf_r := beq_eq_false_iff_ne.mpr hne_both.1
        have hbf_b := beq_eq_false_iff_ne.mpr hne_both.2
        simp only [setReg, hbf_r, Bool.false_eq_true, ite_false] at ho
        obtain ⟨u, hu, hsu⟩ := hsbCur r hr hcan hbor bRecv bSlot hsbR o ho
        exact ⟨u, by simp only [setReg, hbf_b, Bool.false_eq_true, ite_false]; exact hu, hsu⟩,
        phiBorrowSound_of_mono_step hpbCur rfl
          (fun r _ hcan hphi => by
            have hne := isPhiBorrowDef_ne_inst_dst hreg hblk hinst hdst hcan hphi
            exact ⟨by simp [setReg, beq_eq_false_iff_ne.mpr hne], id⟩)
          (fun w => by rw [hroot_eq w]; exact Nat.le_refl _)
          (fun _ h => h) (fun _ h => h)⟩
      fresh_bounds := hinv_k.fresh_bounds
      regs_bounded := ⟨fun r hr o hro => ?_, fun r hr cb hcb => ?_⟩
      weakTys_ok := hinv_k.weakTys_ok
      root_partition := fun o => by rw [hroot_eq o]; exact hinv_k.root_partition o
      zeroInit_null := fun r hr hz v' hv' => ?_
      extPinned_root := fun r hr hcan hpin o ho => ?_
      regs_ty_live := fun r hr v' hv' hp hw => ?_
      regs_ptr_strong := fun r hr o ho => ?_
      regs_weak_ty := fun r hr cb hcb => ?_
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hro
        exact (evalOperand_bounded hinv_k hsrc_lt heval).1 o hro
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hro
        exact hinv_k.regs_bounded.1 r hr o hro
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hcb
        exact (evalOperand_bounded hinv_k hsrc_lt heval).2 cb hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_bounded.2 r hr cb hcb
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_zi blk inst r hblk hinst hdst (by rw [hop]; intro h; cases h)] at hz; cases hz
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.zeroInit_null r hr hz v' hv'
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_pin blk inst r hblk hinst hdst (fun _ _ _ h => by rw [hop] at h; cases h)] at hpin; cases hpin
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.extPinned_root r hr hcan hpin o ho
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hv'; subst hv'
        rw [hdst_ty, hty_c.2]
        exact evalOperand_ty_live hinv_k hsrc_lt heval hp hw
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.regs_ty_live r hr v' hv' hp hw
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at ho
        rw [hdst_ty, hty_c.2]
        cases src with
        | constNull => simp [evalOperand] at heval; rw [← heval] at ho; cases ho
        | constScalar _ => simp [evalOperand] at heval; rw [← heval] at ho; cases ho
        | reg s => exact hinv_k.regs_ptr_strong s (hsrc_lt s rfl) o (heval.trans (congrArg some ho))
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.regs_ptr_strong r hr o ho
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hcb
        rw [hdst_ty, hty_c.2]
        cases src with
        | constNull => simp [evalOperand] at heval; rw [← heval] at hcb; cases hcb
        | constScalar _ => simp [evalOperand] at heval; rw [← heval] at hcb; cases hcb
        | reg s => exact hinv_k.regs_weak_ty s (hsrc_lt s rfl) cb (heval.trans (congrArg some hcb))
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_weak_ty r hr cb hcb
  | @move blk inst dst src v hret hblk hinst hop hdst heval =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, _, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have ⟨hdst_lt, hdst_def, hdst_ty, hdst_can⟩ :=
      dst_canon_of_not_copy hreg hblk hinst hdst (fun s h => by rw [hop] at h; cases h)
    have hdst_nbfl : fn.slotBorrowOf dst = none :=
      slotBorrowOf_none_of_inst_ne hdst_can hdst_def hblk hinst (fun _ _ h => by rw [hop] at h; cases h)
    have hty_m := hty.inst_ty_ok _ blk _ inst hblk hinst
    rw [hop] at hty_m; dsimp only at hty_m
    have hsrc_dom : ∀ r, src = .reg r → RegDomLoc fn r ⟨(tr[k]'hk_lt).blk, (tr[k]'hk_lt).idx⟩ := fun r hr =>
      operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst src (by rw [hop]; exact List.mem_cons_self ..))
    have hsrc_lt : ∀ r, src = .reg r → r < fn.numRegs := fun r hr => (hsrc_dom r hr).1
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop, hdst] at hstepR8; dsimp only at hstepR8
    -- Step 1: Analyze intermediate consumption `st1` & `m1`
    let st0 := severAllPhiBorrows fn linCur
    have hlin0 : LinSound fn (tr[k]'hk_lt) st0 := linSound_severAllPhiBorrows hlinCur
    let m1 := match src with
      | .reg r => let root := fn.stripCopyAliases r; if fn.isTrackedRoot root then decMult (tr[k]'hk_lt).ownedMult root else (tr[k]'hk_lt).ownedMult
      | _ => (tr[k]'hk_lt).ownedMult
    have hst1_sound : ∃ s1,
        (if inst.dstTy.isStrongPtr then if canDefineOwned s1 dst then some (setLin (severOnDef fn dst s1) dst (.owned 1)) else none
         else if canDefineNonOwned s1 dst then some (setLin (severOnDef fn dst s1) dst .uninit) else none) = some linNext ∧
        LinSound fn { tr[k]'hk_lt with ownedMult := m1 } s1 ∧
        (∀ r < fn.numRegs, fn.stripCopyAliases r = r → ∀ j, s1 r = .borrowed j → ∃ j', linCur r = .borrowed j') ∧
        (∀ x, fn.isPhiBorrowDef x = true → ∀ j, s1 x ≠ .borrowed j) ∧
        (∀ o, regRootCount fn (tr[k]'hk_lt).regs m1 o + (if v = .ptr o then 1 else 0) =
          regRootCount fn (tr[k]'hk_lt).regs (tr[k]'hk_lt).ownedMult o) := by
      cases src with
      | constNull =>
        simp only [evalOperand, Option.some.injEq] at heval; subst heval
        exact ⟨st0, hstepR8, hlin0, fun _ _ _ j hj => ⟨j, severAllPhiBorrows_borrowed_inv hj⟩,
          fun x hx j => severAllPhiBorrows_ne_borrowed hx j, fun _ => by simp [m1]⟩
      | constScalar _ =>
        simp only [evalOperand, Option.some.injEq] at heval; subst heval
        exact ⟨st0, hstepR8, hlin0, fun _ _ _ j hj => ⟨j, severAllPhiBorrows_borrowed_inv hj⟩,
          fun x hx j => severAllPhiBorrows_ne_borrowed hx j, fun _ => by simp [m1]⟩
      | reg r =>
        dsimp only at hstepR8
        have hr_dom := hsrc_dom r rfl
        have ⟨hca, _⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hk_lt fn.numRegs r hr_dom
        let root := fn.stripCopyAliases r
        have hroot_lt : root < fn.numRegs := hreg.copy_root_lt r hr_dom.1
        have hroot_can : fn.stripCopyAliases root = root := hreg.stripCopy_idemp hr_dom.1
        by_cases htr : fn.isTrackedRoot root = true
        · have htr' : fn.isTrackedRoot (fn.stripCopyAliases r) = true := htr
          simp only [htr', ite_true] at hstepR8
          cases hcl : consumeLinState (st0 root) with
          | none => dsimp only [root, st0] at hcl; rw [hcl] at hstepR8; cases hstepR8
          | some ns =>
            have hcl' : consumeLinState (severAllPhiBorrows fn linCur (fn.stripCopyAliases r)) = some ns := hcl
            rw [hcl'] at hstepR8; dsimp only at hstepR8
            have ⟨hm_pos, hlin1⟩ := consumeLinState_sound hlin0 hroot_lt hroot_can hcl
            have hroot_val : (tr[k]'hk_lt).regs root = some v := hca.symm.trans heval
            refine ⟨setLin st0 root ns, hstepR8, by simpa [m1, htr'] using hlin1, ?_, ?_, fun o => ?_⟩
            · intro x _ _ j hj
              change (setLin st0 root ns) x = .borrowed j at hj
              by_cases hxr : x = root
              · subst hxr; simp only [setLin, beq_self_eq_true, ite_true] at hj
                exact ⟨j + 1, severAllPhiBorrows_borrowed_inv (consumeLinState_borrowed_inv (hj ▸ hcl))⟩
              · simp only [setLin, beq_eq_false_iff_ne.mpr hxr, Bool.false_eq_true, ite_false] at hj
                exact ⟨j, severAllPhiBorrows_borrowed_inv hj⟩
            · intro x hx j hj
              change (setLin st0 root ns) x = .borrowed j at hj
              by_cases hxr : x = root
              · subst hxr; simp only [setLin, beq_self_eq_true, ite_true] at hj
                exact severAllPhiBorrows_ne_borrowed hx (j + 1) (consumeLinState_borrowed_inv (hj ▸ hcl))
              · simp only [setLin, beq_eq_false_iff_ne.mpr hxr, Bool.false_eq_true, ite_false] at hj
                exact severAllPhiBorrows_ne_borrowed hx j hj
            · have hdec := regRootCount_decMult fn (tr[k]'hk_lt).regs (tr[k]'hk_lt).ownedMult hroot_lt hroot_can hm_pos o
              simp only [m1, htr', ite_true]
              by_cases hvo : v = .ptr o
              · subst hvo; simp [hroot_val] at hdec ⊢; omega
              · have hne : (tr[k]'hk_lt).regs root ≠ some (.ptr o) := by rw [hroot_val]; intro h; exact hvo (Option.some.inj h)
                simp [hne, hvo] at hdec ⊢; omega
        · have htrF : fn.isTrackedRoot (fn.stripCopyAliases r) = false := Bool.eq_false_iff.mpr htr
          simp only [htrF, Bool.false_eq_true, ite_false] at hstepR8
          have hv_np : ∀ o, v ≠ .ptr o := fun o ho => by
            have htrT := ptr_eval_implies_trackedRoot hreg hinv_k hr_dom.1 hca (ho ▸ heval)
            rw [htrT] at htrF; cases htrF
          exact ⟨st0, hstepR8, by simpa [m1, htrF] using hlin0,
            fun _ _ _ j hj => ⟨j, severAllPhiBorrows_borrowed_inv hj⟩,
            fun x hx j => severAllPhiBorrows_ne_borrowed hx j,
            fun o => by simp [m1, htrF, hv_np o]⟩
    obtain ⟨s1, hs1_eq, hlin1, hs1_bor_inv, hs1_nphi, hm1_roots⟩ := hst1_sound
    -- Step 2: Analyze destination binding
    have hdst_str_of_ptr : ∀ o, v = .ptr o → inst.dstTy.isStrongPtr = true := by
      intro o ho; subst ho
      cases src with
      | constNull => simp [evalOperand] at heval
      | constScalar _ => simp [evalOperand] at heval
      | reg r =>
        have hstr := hinv_k.regs_ptr_strong r (hsrc_lt r rfl) o heval
        have hsub := hty_m.2
        cases ht1 : fn.regTy r <;> cases ht2 : inst.dstTy <;>
          simp [CoreFunction.opTy, ht1, ht2, StaticTy.isStrongPtr, SubStaticTy] at hstr hsub ⊢
    have hpb_dst : ∀ (mNext : RegId → Nat) (ls : LinState), PhiBorrowSound TG fn
        { tr[k]'hk_lt with
          idx := (tr[k]'hk_lt).idx + 1
          regs := setReg (tr[k]'hk_lt).regs dst v
          ownedMult := mNext }
        (setLin (severOnDef fn dst s1) dst ls) := by
      intro mNext ls r _ hcan hphi h0 _ _
      have hne := isPhiBorrowDef_ne_inst_dst hreg hblk hinst hdst hcan hphi
      have hbf := beq_eq_false_iff_ne.mpr hne
      have hnsb := isPhiBorrowDef_slotBorrowOf_none hcan hphi
      simp only [setLin, hbf, Bool.false_eq_true, ite_false] at h0
      unfold severOnDef at h0; rw [hnsb] at h0
      exact absurd h0 (hs1_nphi r hphi 0)
    have hstep2 :
        LinSound fn { tr[k]'hk_lt with ownedMult := stepMoveMult fn (tr[k]'hk_lt).ownedMult src dst inst.dstTy } linNext ∧
        SlotBorrowSound fn
          { tr[k]'hk_lt with
            idx := (tr[k]'hk_lt).idx + 1
            regs := setReg (tr[k]'hk_lt).regs dst v
            ownedMult := stepMoveMult fn (tr[k]'hk_lt).ownedMult src dst inst.dstTy } linNext ∧
        PhiBorrowSound TG fn
          { tr[k]'hk_lt with
            idx := (tr[k]'hk_lt).idx + 1
            regs := setReg (tr[k]'hk_lt).regs dst v
            ownedMult := stepMoveMult fn (tr[k]'hk_lt).ownedMult src dst inst.dstTy } linNext ∧
        (∀ o, regRootCount fn (setReg (tr[k]'hk_lt).regs dst v)
            (stepMoveMult fn (tr[k]'hk_lt).ownedMult src dst inst.dstTy) o =
          regRootCount fn (tr[k]'hk_lt).regs (tr[k]'hk_lt).ownedMult o) := by
      unfold stepMoveMult
      have hlin1_sev := linSound_severOnDef hlin1 dst
      by_cases hstr : inst.dstTy.isStrongPtr = true
      · simp only [hstr, ite_true] at hs1_eq ⊢
        by_cases hcan : canDefineOwned s1 dst = true
        · simp only [hcan, ite_true, Option.some.injEq] at hs1_eq; subst hs1_eq
          have hm1_z := canDefineOwned_mult_zero hlin1 hdst_lt hdst_can hcan
          refine ⟨fun r hr hrc => ?_,
            slotBorrowSound_of_setReg_nonSlotBorrow hreg hty hinv_k hsbCur hdst_nbfl rfl hs1_bor_inv (fun _ ru' _ h => ⟨ru', h, rfl⟩),
            hpb_dst _ (.owned 1),
            fun o => ?_⟩
          · by_cases hrd : r = dst
            · subst hrd; simp [setMult, setLin, LinMultMatch]
            · simp only [setMult, setLin, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false]
              exact hlin1_sev r hr hrc
          · change regRootCount fn (setReg (tr[k]'hk_lt).regs dst v) (setMult m1 dst 1) o = _
            rw [regRootCount_setReg_zeroMult fn _ m1 hdst_lt hdst_can hm1_z v 1 o]
            exact hm1_roots o
        · simp only [hcan] at hs1_eq; cases hs1_eq
      · have hstrF := Bool.eq_false_iff.mpr hstr
        simp only [hstrF, Bool.false_eq_true, ite_false] at hs1_eq ⊢
        by_cases hcan : canDefineNonOwned s1 dst = true
        · simp only [hcan, ite_true, Option.some.injEq] at hs1_eq; subst hs1_eq
          have hm1_z := canDefineNonOwned_mult_zero hlin1 hdst_lt hdst_can hcan
          refine ⟨fun r hr hrc => ?_,
            slotBorrowSound_of_setReg_nonSlotBorrow hreg hty hinv_k hsbCur hdst_nbfl rfl hs1_bor_inv (fun _ ru' _ h => ⟨ru', h, rfl⟩),
            hpb_dst _ .uninit,
            fun o => ?_⟩
          · by_cases hrd : r = dst
            · subst hrd; simp [setMult, setLin, LinMultMatch]
            · simp only [setMult, setLin, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false]
              exact hlin1_sev r hr hrc
          · change regRootCount fn (setReg (tr[k]'hk_lt).regs dst v) (setMult m1 dst 0) o = _
            rw [regRootCount_setReg_zeroMult fn _ m1 hdst_lt hdst_can hm1_z v 0 o]
            have hv_np : v ≠ .ptr o := fun h => by rw [hdst_str_of_ptr o h] at hstrF; cases hstrF
            have hm1_o := hm1_roots o
            simp only [hv_np, ite_false] at hm1_o ⊢; omega
        · simp only [hcan] at hs1_eq; cases hs1_eq
    refine {
      wf := hinv_k.wf
      weak_flag := hinv_k.weak_flag
      heap_slots_typed := hinv_k.heap_slots_typed
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨linNext, hrunNext, hstep2.1, hstep2.2.1, hstep2.2.2.1⟩
      fresh_bounds := hinv_k.fresh_bounds
      regs_bounded := ⟨fun r hr o hro => ?_, fun r hr cb hcb => ?_⟩
      weakTys_ok := hinv_k.weakTys_ok
      root_partition := fun o => by rw [hstep2.2.2.2 o]; exact hinv_k.root_partition o
      zeroInit_null := fun r hr hz v' hv' => ?_
      extPinned_root := fun r hr hcan hpin o ho => ?_
      regs_ty_live := fun r hr v' hv' hp hw => ?_
      regs_ptr_strong := fun r hr o ho => ?_
      regs_weak_ty := fun r hr cb hcb => ?_
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hro
        exact (evalOperand_bounded hinv_k hsrc_lt heval).1 o hro
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hro
        exact hinv_k.regs_bounded.1 r hr o hro
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hcb
        exact (evalOperand_bounded hinv_k hsrc_lt heval).2 cb hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_bounded.2 r hr cb hcb
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_zi blk inst r hblk hinst hdst (by rw [hop]; intro h; cases h)] at hz; cases hz
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.zeroInit_null r hr hz v' hv'
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_pin blk inst r hblk hinst hdst (fun _ _ _ h => by rw [hop] at h; cases h)] at hpin; cases hpin
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.extPinned_root r hr hcan hpin o ho
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hv'; subst hv'
        rw [hdst_ty]
        exact valHasDynTy_sub (evalOperand_ty_live hinv_k hsrc_lt heval hp hw) hty_m.2
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.regs_ty_live r hr v' hv' hp hw
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at ho
        rw [hdst_ty]; exact hdst_str_of_ptr o ho
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.regs_ptr_strong r hr o ho
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hcb
        rw [hdst_ty]
        cases src with
        | constNull => simp [evalOperand] at heval; rw [← heval] at hcb; cases hcb
        | constScalar _ => simp [evalOperand] at heval; rw [← heval] at hcb; cases hcb
        | reg s =>
          obtain ⟨wt, hwt⟩ := hinv_k.regs_weak_ty s (hsrc_lt s rfl) cb (heval.trans (congrArg some hcb))
          have hsub := hty_m.2
          cases ht2 : inst.dstTy with
          | weak wt2 => exact ⟨wt2, rfl⟩
          | scalar | nullTy | nominal _ | openAny => simp [CoreFunction.opTy, hwt, ht2, SubStaticTy] at hsub
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_weak_ty r hr cb hcb
  | @borrow blk inst dst src v hret hblk hinst hop hdst heval =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, hpbCur, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have ⟨hdst_lt, hdst_def, hdst_ty, hdst_can⟩ :=
      dst_canon_of_not_copy hreg hblk hinst hdst (fun s h => by rw [hop] at h; cases h)
    have hdst_nbfl : fn.slotBorrowOf dst = none :=
      slotBorrowOf_none_of_inst_ne hdst_can hdst_def hblk hinst (fun _ _ h => by rw [hop] at h; cases h)
    have hty_b := hty.inst_ty_ok _ blk _ inst hblk hinst
    rw [hop] at hty_b; dsimp only at hty_b
    have hsrc_lt : ∀ r, src = .reg r → r < fn.numRegs := fun r hr =>
      (operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst src (by rw [hop]; exact List.mem_cons_self ..))).1
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop, hdst] at hstepR8; dsimp only at hstepR8
    have hcanN : canDefineNonOwned linCur dst = true := by
      cases h : canDefineNonOwned linCur dst with | true => rfl | false => rw [h] at hstepR8; simp at hstepR8
    simp only [hcanN, ite_true, Option.some.injEq] at hstepR8; subst hstepR8
    have hm0 := canDefineNonOwned_mult_zero hlinCur hdst_lt hdst_can hcanN
    refine {
      wf := hinv_k.wf
      weak_flag := hinv_k.weak_flag
      heap_slots_typed := hinv_k.heap_slots_typed
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨setLin (severOnDef fn dst linCur) dst (.borrowed 0), hrunNext, fun r hr hrc => ?_,
        slotBorrowSound_of_setReg_nonSlotBorrow hreg hty hinv_k hsbCur hdst_nbfl rfl (fun _ _ _ j hj => ⟨j, hj⟩)
          (fun _ ru' _ h => ⟨ru', h, rfl⟩),
        phiBorrowSound_of_setReg_mono hreg hblk hinst hdst hpbCur rfl rfl
          (fun w => by
            rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 v 0 w]; simp)
          (fun _ h => h) (fun _ h => h)⟩
      fresh_bounds := hinv_k.fresh_bounds
      regs_bounded := ⟨fun r hr o hro => ?_, fun r hr cb hcb => ?_⟩
      weakTys_ok := hinv_k.weakTys_ok
      root_partition := fun o => by
        rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 v 0 o]
        simp [hinv_k.root_partition o]
      zeroInit_null := fun r hr hz v' hv' => ?_
      extPinned_root := fun r hr hcan hpin o ho => ?_
      regs_ty_live := fun r hr v' hv' hp hw => ?_
      regs_ptr_strong := fun r hr o ho => ?_
      regs_weak_ty := fun r hr cb hcb => ?_
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
    · by_cases hrd : r = dst
      · subst hrd; simp [setMult, setLin, LinMultMatch]
      · simp only [setMult, setLin, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false]
        exact linSound_severOnDef hlinCur dst r hr hrc
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hro
        exact (evalOperand_bounded hinv_k hsrc_lt heval).1 o hro
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hro
        exact hinv_k.regs_bounded.1 r hr o hro
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hcb
        exact (evalOperand_bounded hinv_k hsrc_lt heval).2 cb hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_bounded.2 r hr cb hcb
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_zi blk inst r hblk hinst hdst (by rw [hop]; intro h; cases h)] at hz; cases hz
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.zeroInit_null r hr hz v' hv'
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_pin blk inst r hblk hinst hdst (fun _ _ _ h => by rw [hop] at h; cases h)] at hpin; cases hpin
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.extPinned_root r hr hcan hpin o ho
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hv'; subst hv'
        rw [hdst_ty, hty_b.2.1]; exact evalOperand_ty_live hinv_k hsrc_lt heval hp hw
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.regs_ty_live r hr v' hv' hp hw
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_ty, hty_b.2.1]; exact hty_b.2.2
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.regs_ptr_strong r hr o ho
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hcb
        rw [hdst_ty, hty_b.2.1]
        cases src with
        | constNull => simp [evalOperand] at heval; rw [← heval] at hcb; cases hcb
        | constScalar _ => simp [evalOperand] at heval; rw [← heval] at hcb; cases hcb
        | reg s => exact hinv_k.regs_weak_ty s (hsrc_lt s rfl) cb (heval.trans (congrArg some hcb))
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_weak_ty r hr cb hcb
  | @retain blk inst src v hret hblk hinst hop heval =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, hpbCur, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have huse_s : checkR8UseOp fn linCur src = true := huses src (by rw [hop]; exact List.mem_cons_self ..)
    have hsrc_dom : ∀ r, src = .reg r → RegDomLoc fn r ⟨(tr[k]'hk_lt).blk, (tr[k]'hk_lt).idx⟩ := fun r hr =>
      operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst src (by rw [hop]; exact List.mem_cons_self ..))
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop] at hstepR8; dsimp only at hstepR8
    have hlin_ret :
        LinSound fn { tr[k]'hk_lt with ownedMult := stepRetainMult fn (tr[k]'hk_lt).ownedMult src } linNext ∧
        (∀ r < fn.numRegs, fn.stripCopyAliases r = r → ∀ j, linNext r = .borrowed j → ∃ j', linCur r = .borrowed j') ∧
        (∀ o, regRootCount fn (tr[k]'hk_lt).regs (stepRetainMult fn (tr[k]'hk_lt).ownedMult src) o =
          regRootCount fn (tr[k]'hk_lt).regs (tr[k]'hk_lt).ownedMult o + (if v = .ptr o then 1 else 0)) ∧
        (∀ r < fn.numRegs, fn.stripCopyAliases r = r → linNext r = .borrowed 0 → linCur r = .borrowed 0) := by
      cases src with
      | constNull =>
        simp only [Option.some.injEq] at hstepR8; subst hstepR8
        simp only [evalOperand, Option.some.injEq] at heval; subst heval
        exact ⟨hlinCur, fun _ _ _ j hj => ⟨j, hj⟩, fun _ => by simp [stepRetainMult], fun _ _ _ h => h⟩
      | constScalar _ =>
        simp only [Option.some.injEq] at hstepR8; subst hstepR8
        simp only [evalOperand, Option.some.injEq] at heval; subst heval
        exact ⟨hlinCur, fun _ _ _ j hj => ⟨j, hj⟩, fun _ => by simp [stepRetainMult], fun _ _ _ h => h⟩
      | reg r =>
        dsimp only at hstepR8
        have hr_dom := hsrc_dom r rfl
        have ⟨hca, _⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hk_lt fn.numRegs r hr_dom
        let root := fn.stripCopyAliases r
        have hroot_lt : root < fn.numRegs := hreg.copy_root_lt r hr_dom.1
        have hroot_can : fn.stripCopyAliases root = root := hreg.stripCopy_idemp hr_dom.1
        by_cases htr : fn.isTrackedRoot root = true
        · have htr' : fn.isTrackedRoot (fn.stripCopyAliases r) = true := htr
          simp only [htr', ite_true] at hstepR8
          cases hrl : retainLinState (linCur root) with
          | none => dsimp only [root] at hrl; rw [hrl] at hstepR8; cases hstepR8
          | some ns =>
            have hrl' : retainLinState (linCur (fn.stripCopyAliases r)) = some ns := hrl
            rw [hrl'] at hstepR8; simp only [Option.some.injEq] at hstepR8; subst hstepR8
            have hlin1 := retainLinState_sound hlinCur hroot_lt hroot_can hrl
            have hroot_val : (tr[k]'hk_lt).regs root = some v := hca.symm.trans heval
            refine ⟨by simpa [stepRetainMult, htr'] using hlin1, ?_, fun o => ?_, ?_⟩
            · intro x _ _ j hj
              change (setLin linCur root ns) x = .borrowed j at hj
              by_cases hxr : x = root
              · subst hxr; simp only [setLin, beq_self_eq_true, ite_true] at hj
                exact retainLinState_borrowed_inv (hj ▸ hrl)
              · simp only [setLin, beq_eq_false_iff_ne.mpr hxr, Bool.false_eq_true, ite_false] at hj
                exact ⟨j, hj⟩
            · simp only [stepRetainMult, htr', ite_true]
              rw [regRootCount_incMult fn (tr[k]'hk_lt).regs (tr[k]'hk_lt).ownedMult hroot_lt hroot_can o]
              by_cases hvo : v = .ptr o
              · subst hvo; simp [hroot_val]
              · have hne : (tr[k]'hk_lt).regs root ≠ some (.ptr o) := by rw [hroot_val]; intro h; exact hvo (Option.some.inj h)
                simp [hne, hvo]
            · intro x _ _ h0
              change (setLin linCur root ns) x = .borrowed 0 at h0
              by_cases hxr : x = root
              · subst hxr; simp only [setLin, beq_self_eq_true, ite_true] at h0
                rw [h0] at hrl
                cases hlr : linCur root with
                | owned c => rw [hlr] at hrl; unfold retainLinState at hrl; by_cases hc : c ≥ 1 <;> simp [hc] at hrl
                | borrowed c => rw [hlr] at hrl; simp [retainLinState] at hrl
                | uninit | consumed | severed | maybeConsumed => rw [hlr] at hrl; cases hrl
              · simp only [setLin, beq_eq_false_iff_ne.mpr hxr, Bool.false_eq_true, ite_false] at h0
                exact h0
        · have htrF : fn.isTrackedRoot (fn.stripCopyAliases r) = false := Bool.eq_false_iff.mpr htr
          simp only [htrF, Bool.false_eq_true, ite_false, Option.some.injEq] at hstepR8; subst hstepR8
          have hv_np : ∀ o, v ≠ .ptr o := fun o ho => by
            have htrT := ptr_eval_implies_trackedRoot hreg hinv_k hr_dom.1 hca (ho ▸ heval)
            rw [htrT] at htrF; cases htrF
          exact ⟨by simpa [stepRetainMult, htrF] using hlinCur, fun _ _ _ j hj => ⟨j, hj⟩,
            fun o => by simp [stepRetainMult, htrF, hv_np o], fun _ _ _ h => h⟩
    have hheap_ret :
        WF TG (stepRetainHeap (tr[k]'hk_lt).heap v) ∧
        WeakFlagFwd (stepRetainHeap (tr[k]'hk_lt).heap v) ∧
        (stepRetainHeap (tr[k]'hk_lt).heap v).liveIds = (tr[k]'hk_lt).heap.liveIds ∧
        (stepRetainHeap (tr[k]'hk_lt).heap v).weakIds = (tr[k]'hk_lt).heap.weakIds ∧
        (stepRetainHeap (tr[k]'hk_lt).heap v).weakCB = (tr[k]'hk_lt).heap.weakCB ∧
        (∀ o, (stepRetainHeap (tr[k]'hk_lt).heap v).roots o = (tr[k]'hk_lt).heap.roots o + (if v = .ptr o then 1 else 0)) ∧
        (∀ o r', (stepRetainHeap (tr[k]'hk_lt).heap v).heap o = some r' →
          ∃ r, (tr[k]'hk_lt).heap.heap o = some r ∧ r'.ty = r.ty ∧ r'.slots = r.slots) := by
      unfold stepRetainHeap
      cases v with
      | ptr p =>
        have hp_live := (checkR8UseOp_implies_reach hdom hreg hty horacle ht hinitB hinitI hk_lt hinv_prefix
          hlinCur hsbCur hpbCur hsrc_dom huse_s heval).2
        have ⟨hwf', hfl'⟩ := execAddRoot_preserves_wf hinv_k.wf hinv_k.weak_flag hp_live
        have hm := execAddRoot_mono_props (σ := (tr[k]'hk_lt).heap) (p := p)
        refine ⟨hwf', hfl', hm.1, hm.2.1, hm.2.2.1, fun o => ?_, hm.2.2.2.2⟩
        rw [hm.2.2.2.1 o]; by_cases hop : o = p
        · subst hop; simp
        · simp [hop, Ne.symm hop]
      | null | scalar _ | weak _ =>
        exact ⟨hinv_k.wf, hinv_k.weak_flag, rfl, rfl, rfl, fun _ => by simp, fun _ r' h => ⟨r', h, rfl, rfl⟩⟩
    have hsurv_ty : ∀ o r r', (tr[k]'hk_lt).heap.heap o = some r → (stepRetainHeap (tr[k]'hk_lt).heap v).heap o = some r' → r'.ty = r.ty := by
      intro o r r' hr hr'; obtain ⟨r0, hr0, ht0, _⟩ := hheap_ret.2.2.2.2.2.2 o r' hr'; rw [hr] at hr0; cases hr0; exact ht0
    refine {
      wf := hheap_ret.1
      weak_flag := hheap_ret.2.1
      heap_slots_typed := heapSlotsTyped_of_surv hinv_k.heap_slots_typed hheap_ret.1
        (fun o r' hr' => let ⟨r, hr, ht0, _⟩ := hheap_ret.2.2.2.2.2.2 o r' hr'; ⟨r, hr, ht0⟩)
        (fun o r r' s hv hr hr' hrs' => by
          obtain ⟨r0, hr0, _, hsl0⟩ := hheap_ret.2.2.2.2.2.2 o r' hr'; rw [hr] at hr0; cases hr0; exact Or.inr (hsl0 ▸ hrs'))
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨linNext, hrunNext, hlin_ret.1,
        slotBorrowSound_of_same_regs_surv_slots hreg hty hinv_k hsbCur rfl hlin_ret.2.1
          (fun u ru' _ hru' => let ⟨ru, hru, _, hsl⟩ := hheap_ret.2.2.2.2.2.2 u ru' hru'; ⟨ru, hru, hsl⟩),
        phiBorrowSound_of_mono_step hpbCur rfl
          (fun r hr hcan _ => ⟨rfl, hlin_ret.2.2.2 r hr hcan⟩)
          (fun w => by rw [hlin_ret.2.2.1 w]; exact Nat.le_add_right _ _)
          (fun x hx => hheap_ret.2.2.1.symm ▸ hx)
          (g_heap_edges_mono_of_eq_live hheap_ret.2.2.1 hheap_ret.2.2.2.2.2.2)⟩
      fresh_bounds := ⟨fun o ho => hinv_k.fresh_bounds.1 o (hheap_ret.2.2.1 ▸ ho),
                       fun cb hcb => hinv_k.fresh_bounds.2 cb (hheap_ret.2.2.2.1 ▸ hcb)⟩
      regs_bounded := hinv_k.regs_bounded
      weakTys_ok := weakTys_ok_of_surv hinv_k.weakTys_ok hheap_ret.1 hsurv_ty
        (fun _ wr' _ hcb' htar' => ⟨wr', hheap_ret.2.2.2.2.1 ▸ hcb', htar'⟩)
      root_partition := fun o => by
        dsimp only
        have h1 := hheap_ret.2.2.2.2.2.1 o
        have h2 := hlin_ret.2.2.1 o
        have h3 := hinv_k.root_partition o
        by_cases hvo : v = .ptr o
        · subst hvo; simp only [ite_true] at h1 h2; omega
        · simp only [hvo, ite_false] at h1 h2; omega
      zeroInit_null := hinv_k.zeroInit_null
      extPinned_root := hinv_k.extPinned_root
      regs_ty_live := regs_ty_live_of_heap_step hinv_k hheap_ret.1 hsurv_ty
        (fun _ wr' _ _ hcb' htar' => ⟨wr', hheap_ret.2.2.2.2.1 ▸ hcb', htar'⟩)
        (fun o ho _ => hheap_ret.2.2.1 ▸ ho) (fun cb hcb _ => hheap_ret.2.2.2.1 ▸ hcb)
      regs_ptr_strong := hinv_k.regs_ptr_strong
      regs_weak_ty := hinv_k.regs_weak_ty
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
  | @release blk inst src v hret hblk hinst hop heval =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, _, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have hsrc_dom : ∀ r, src = .reg r → RegDomLoc fn r ⟨(tr[k]'hk_lt).blk, (tr[k]'hk_lt).idx⟩ := fun r hr =>
      operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst src (by rw [hop]; exact List.mem_cons_self ..))
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop] at hstepR8; dsimp only at hstepR8
    let st0 := severAllPhiBorrows fn linCur
    have hlin0 : LinSound fn (tr[k]'hk_lt) st0 := linSound_severAllPhiBorrows hlinCur
    have hlin_rel :
        LinSound fn { tr[k]'hk_lt with ownedMult := stepReleaseMult fn (tr[k]'hk_lt).ownedMult src } linNext ∧
        (∀ r < fn.numRegs, fn.stripCopyAliases r = r → ∀ j, linNext r = .borrowed j → ∃ j', linCur r = .borrowed j') ∧
        (∀ p, v = .ptr p → (tr[k]'hk_lt).heap.roots p ≥ 1) ∧
        (∀ o, regRootCount fn (tr[k]'hk_lt).regs (stepReleaseMult fn (tr[k]'hk_lt).ownedMult src) o +
          (if v = .ptr o then 1 else 0) =
          regRootCount fn (tr[k]'hk_lt).regs (tr[k]'hk_lt).ownedMult o) ∧
        (∀ x, fn.isPhiBorrowDef x = true → ∀ j, linNext x ≠ .borrowed j) := by
      cases src with
      | constNull =>
        simp only [Option.some.injEq] at hstepR8; subst hstepR8
        simp only [evalOperand, Option.some.injEq] at heval; subst heval
        exact ⟨hlin0, fun _ _ _ j hj => ⟨j, severAllPhiBorrows_borrowed_inv hj⟩, (fun _ h => by cases h),
          fun _ => by simp [stepReleaseMult], fun x hx j => severAllPhiBorrows_ne_borrowed hx j⟩
      | constScalar _ =>
        simp only [Option.some.injEq] at hstepR8; subst hstepR8
        simp only [evalOperand, Option.some.injEq] at heval; subst heval
        exact ⟨hlin0, fun _ _ _ j hj => ⟨j, severAllPhiBorrows_borrowed_inv hj⟩, (fun _ h => by cases h),
          fun _ => by simp [stepReleaseMult], fun x hx j => severAllPhiBorrows_ne_borrowed hx j⟩
      | reg r =>
        dsimp only at hstepR8
        have hr_dom := hsrc_dom r rfl
        have ⟨hca, _⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hk_lt fn.numRegs r hr_dom
        let root := fn.stripCopyAliases r
        have hroot_lt : root < fn.numRegs := hreg.copy_root_lt r hr_dom.1
        have hroot_can : fn.stripCopyAliases root = root := hreg.stripCopy_idemp hr_dom.1
        by_cases htr : fn.isTrackedRoot root = true
        · have htr' : fn.isTrackedRoot (fn.stripCopyAliases r) = true := htr
          simp only [htr', ite_true] at hstepR8
          cases hcl : consumeLinState (st0 root) with
          | none => dsimp only [root, st0] at hcl; rw [hcl] at hstepR8; cases hstepR8
          | some ns =>
            have hcl' : consumeLinState (severAllPhiBorrows fn linCur (fn.stripCopyAliases r)) = some ns := hcl
            rw [hcl'] at hstepR8; simp only [Option.some.injEq] at hstepR8; subst hstepR8
            have ⟨hm_pos, hlin1⟩ := consumeLinState_sound hlin0 hroot_lt hroot_can hcl
            have hroot_val : (tr[k]'hk_lt).regs root = some v := hca.symm.trans heval
            refine ⟨by simpa [stepReleaseMult, htr'] using hlin1, ?_, ?_, fun o => ?_, ?_⟩
            · intro x _ _ j hj
              change (setLin st0 root ns) x = .borrowed j at hj
              by_cases hxr : x = root
              · subst hxr; simp only [setLin, beq_self_eq_true, ite_true] at hj
                exact ⟨j + 1, severAllPhiBorrows_borrowed_inv (consumeLinState_borrowed_inv (hj ▸ hcl))⟩
              · simp only [setLin, beq_eq_false_iff_ne.mpr hxr, Bool.false_eq_true, ite_false] at hj
                exact ⟨j, severAllPhiBorrows_borrowed_inv hj⟩
            · intro p hp; subst hp
              have hge := regRootCount_ge_of_mem fn (tr[k]'hk_lt).regs (tr[k]'hk_lt).ownedMult hroot_lt hroot_can hroot_val
              have hpart := hinv_k.root_partition p; omega
            · simp only [stepReleaseMult, htr', ite_true]
              have hdec := regRootCount_decMult fn (tr[k]'hk_lt).regs (tr[k]'hk_lt).ownedMult hroot_lt hroot_can hm_pos o
              by_cases hvo : v = .ptr o
              · subst hvo; simp [hroot_val] at hdec ⊢; omega
              · have hne : (tr[k]'hk_lt).regs root ≠ some (.ptr o) := by rw [hroot_val]; intro h; exact hvo (Option.some.inj h)
                simp [hne, hvo] at hdec ⊢; omega
            · intro x hx j hj
              change (setLin st0 root ns) x = .borrowed j at hj
              by_cases hxr : x = root
              · subst hxr; simp only [setLin, beq_self_eq_true, ite_true] at hj
                exact severAllPhiBorrows_ne_borrowed hx (j + 1) (consumeLinState_borrowed_inv (hj ▸ hcl))
              · simp only [setLin, beq_eq_false_iff_ne.mpr hxr, Bool.false_eq_true, ite_false] at hj
                exact severAllPhiBorrows_ne_borrowed hx j hj
        · have htrF : fn.isTrackedRoot (fn.stripCopyAliases r) = false := Bool.eq_false_iff.mpr htr
          simp only [htrF, Bool.false_eq_true, ite_false, Option.some.injEq] at hstepR8; subst hstepR8
          have hv_np : ∀ o, v ≠ .ptr o := fun o ho => by
            have htrT := ptr_eval_implies_trackedRoot hreg hinv_k hr_dom.1 hca (ho ▸ heval)
            rw [htrT] at htrF; cases htrF
          exact ⟨by simpa [stepReleaseMult, htrF] using hlin0,
                 fun _ _ _ j hj => ⟨j, severAllPhiBorrows_borrowed_inv hj⟩,
                 fun p hp => absurd hp (hv_np p),
                 fun o => by simp [stepReleaseMult, htrF, hv_np o],
                 fun x hx j => severAllPhiBorrows_ne_borrowed hx j⟩
    have hheap_rel :
        WF TG (stepReleaseHeap TG (tr[k]'hk_lt).heap v) ∧
        WeakFlagFwd (stepReleaseHeap TG (tr[k]'hk_lt).heap v) ∧
        (∀ o ∈ (stepReleaseHeap TG (tr[k]'hk_lt).heap v).liveIds, o ∈ (tr[k]'hk_lt).heap.liveIds) ∧
        (stepReleaseHeap TG (tr[k]'hk_lt).heap v).weakIds = (tr[k]'hk_lt).heap.weakIds ∧
        (∀ cb wr' o, (stepReleaseHeap TG (tr[k]'hk_lt).heap v).weakCB cb = some wr' → wr'.target = some o →
          ∃ wr, (tr[k]'hk_lt).heap.weakCB cb = some wr ∧ wr.target = some o) ∧
        (∀ o, (stepReleaseHeap TG (tr[k]'hk_lt).heap v).roots o + (if v = .ptr o then 1 else 0) = (tr[k]'hk_lt).heap.roots o) ∧
        (∀ o r', (stepReleaseHeap TG (tr[k]'hk_lt).heap v).heap o = some r' →
          ∃ r, (tr[k]'hk_lt).heap.heap o = some r ∧ r'.ty = r.ty ∧ r'.slots = r.slots) := by
      unfold stepReleaseHeap
      cases v with
      | ptr p =>
        have hp_root := hlin_rel.2.2.1 p rfl
        have ⟨hwf', hfl'⟩ := execDropRoot_preserves_wf hinv_k.wf hinv_k.weak_flag hp_root
        refine ⟨hwf', hfl', ?_, ?_, ?_, ?_, ?_⟩
        · intro o ho; unfold execDropRoot at ho
          by_cases ha : ((tr[k]'hk_lt).heap.decRoot p).isArc p = true
          · simp only [ha, ite_true] at ho; exact (cascadeRelease_mono_props ((tr[k]'hk_lt).heap.decRoot p) [p]).1 o ho
          · have haF := Bool.eq_false_iff.mpr ha; simp only [haF, Bool.false_eq_true, ite_false] at ho; exact ho
        · unfold execDropRoot
          by_cases ha : ((tr[k]'hk_lt).heap.decRoot p).isArc p = true
          · simp only [ha, ite_true]; exact (cascadeRelease_mono_props ((tr[k]'hk_lt).heap.decRoot p) [p]).2.2.1
          · have haF := Bool.eq_false_iff.mpr ha; simp only [haF, Bool.false_eq_true, ite_false]; rfl
        · intro cb wr' o hcb' htar'; unfold execDropRoot at hcb'
          by_cases ha : ((tr[k]'hk_lt).heap.decRoot p).isArc p = true
          · simp only [ha, ite_true] at hcb'
            exact (cascadeRelease_mono_props ((tr[k]'hk_lt).heap.decRoot p) [p]).2.2.2.1 cb wr' hcb' o htar'
          · have haF := Bool.eq_false_iff.mpr ha; simp only [haF, Bool.false_eq_true, ite_false] at hcb'
            exact ⟨wr', hcb', htar'⟩
        · intro o; unfold execDropRoot
          have hdec_r : ((tr[k]'hk_lt).heap.decRoot p).roots o + (if CoreVal.ptr p = CoreVal.ptr o then 1 else 0) = (tr[k]'hk_lt).heap.roots o := by
            dsimp only [SafeState.decRoot]; by_cases hop : o = p
            · subst hop; simp; omega
            · have hne : CoreVal.ptr p ≠ CoreVal.ptr o := fun h => hop (CoreVal.ptr.inj h).symm
              simp [hop, hne]
          by_cases ha : ((tr[k]'hk_lt).heap.decRoot p).isArc p = true
          · simp only [ha, ite_true]; rw [(cascadeRelease_mono_props ((tr[k]'hk_lt).heap.decRoot p) [p]).2.1]; exact hdec_r
          · have haF := Bool.eq_false_iff.mpr ha; simp only [haF, Bool.false_eq_true, ite_false]; exact hdec_r
        · intro o r' hr'; unfold execDropRoot at hr'
          by_cases ha : ((tr[k]'hk_lt).heap.decRoot p).isArc p = true
          · simp only [ha, ite_true] at hr'
            obtain ⟨r, hr, ht0, _, hsl0, _⟩ := (cascadeRelease_mono_props ((tr[k]'hk_lt).heap.decRoot p) [p]).2.2.2.2.1 o r' hr'
            exact ⟨r, hr, ht0, hsl0⟩
          · have haF := Bool.eq_false_iff.mpr ha; simp only [haF, Bool.false_eq_true, ite_false] at hr'
            exact ⟨r', hr', rfl, rfl⟩
      | null | scalar _ | weak _ =>
        exact ⟨hinv_k.wf, hinv_k.weak_flag, fun _ h => h, rfl, fun _ wr' _ h1 h2 => ⟨wr', h1, h2⟩,
               fun _ => by simp, fun _ r' h => ⟨r', h, rfl, rfl⟩⟩
    have hsurv_ty : ∀ o r r', (tr[k]'hk_lt).heap.heap o = some r → (stepReleaseHeap TG (tr[k]'hk_lt).heap v).heap o = some r' → r'.ty = r.ty := by
      intro o r r' hr hr'; obtain ⟨r0, hr0, ht0, _⟩ := hheap_rel.2.2.2.2.2.2 o r' hr'; rw [hr] at hr0; cases hr0; exact ht0
    refine {
      wf := hheap_rel.1
      weak_flag := hheap_rel.2.1
      heap_slots_typed := heapSlotsTyped_of_surv hinv_k.heap_slots_typed hheap_rel.1
        (fun o r' hr' => let ⟨r, hr, ht0, _⟩ := hheap_rel.2.2.2.2.2.2 o r' hr'; ⟨r, hr, ht0⟩)
        (fun o r r' s hv hr hr' hrs' => by
          obtain ⟨r0, hr0, _, hsl0⟩ := hheap_rel.2.2.2.2.2.2 o r' hr'; rw [hr] at hr0; cases hr0; exact Or.inr (hsl0 ▸ hrs'))
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨linNext, hrunNext, hlin_rel.1,
        slotBorrowSound_of_same_regs_surv_slots hreg hty hinv_k hsbCur rfl hlin_rel.2.1
          (fun u ru' _ hru' => let ⟨ru, hru, _, hsl⟩ := hheap_rel.2.2.2.2.2.2 u ru' hru'; ⟨ru, hru, hsl⟩),
        fun r _ _ hphi h0 _ _ => absurd h0 (hlin_rel.2.2.2.2 r hphi 0)⟩
      fresh_bounds := ⟨fun o ho => hinv_k.fresh_bounds.1 o (hheap_rel.2.2.1 o ho),
                       fun cb hcb => hinv_k.fresh_bounds.2 cb (hheap_rel.2.2.2.1 ▸ hcb)⟩
      regs_bounded := hinv_k.regs_bounded
      weakTys_ok := weakTys_ok_of_surv hinv_k.weakTys_ok hheap_rel.1 hsurv_ty hheap_rel.2.2.2.2.1
      root_partition := fun o => by
        dsimp only
        have h1 := hheap_rel.2.2.2.2.2.1 o; have h2 := hlin_rel.2.2.2.1 o; have h3 := hinv_k.root_partition o
        by_cases hvo : v = .ptr o
        · subst hvo; simp only [ite_true] at h1 h2; omega
        · simp only [hvo, ite_false] at h1 h2; omega
      zeroInit_null := hinv_k.zeroInit_null
      extPinned_root := hinv_k.extPinned_root
      regs_ty_live := regs_ty_live_of_heap_step hinv_k hheap_rel.1 hsurv_ty
        (fun cb wr' o _ hcb' htar' => hheap_rel.2.2.2.2.1 cb wr' o hcb' htar')
        (fun o ho _ => hheap_rel.2.2.1 o ho) (fun cb hcb _ => hheap_rel.2.2.2.1 ▸ hcb)
      regs_ptr_strong := hinv_k.regs_ptr_strong
      regs_weak_ty := hinv_k.regs_weak_ty
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
  | @fieldStorePtr blk inst recv val slot mode ann u yv hret hblk hinst hop hrecv hval =>
    exact step_fieldStorePtr_frameInv hdom hreg hty hr8 hstrong_slots horacle ht hinit hk_lt hinv_prefix
      hret hblk hinst hop hrecv hval
  | @fieldStoreNull blk inst recv val slot mode ann yv hret hblk hinst hop _ hval =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, _, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have hval_dom : ∀ r, val = .reg r → RegDomLoc fn r ⟨(tr[k]'hk_lt).blk, (tr[k]'hk_lt).idx⟩ := fun r hr =>
      operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst val (by rw [hop]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop] at hstepR8; dsimp only at hstepR8
    have hsev_bor_inv : ∀ (s1 : RegId → LinState) (r : RegId) (j : Nat),
        severOnWrite TG FS fn recv slot s1 r = .borrowed j → s1 r = .borrowed j := by
      intro s1 r j hj
      unfold severOnWrite at hj
      cases hsb : fn.slotBorrowOf r with
      | none => rw [hsb] at hj; exact hj
      | some p =>
        rw [hsb] at hj; dsimp only at hj
        split at hj
        · exact absurd hj (severSlotState_ne_borrowed _ _)
        · exact hj
    let st0 := severAllPhiBorrows fn linCur
    have hlin0 : LinSound fn (tr[k]'hk_lt) st0 := linSound_severAllPhiBorrows hlinCur
    have hlin_fsn :
        LinSound fn { tr[k]'hk_lt with ownedMult := stepFieldStoreMult fn (tr[k]'hk_lt).ownedMult val mode } linNext ∧
        (∀ r < fn.numRegs, fn.stripCopyAliases r = r → ∀ j, linNext r = .borrowed j → ∃ j', linCur r = .borrowed j') ∧
        (mode = .move → ∀ v, yv.toHeapVal = Val.ptr v → (tr[k]'hk_lt).heap.roots v ≥ 1) ∧
        (∀ o, regRootCount fn (tr[k]'hk_lt).regs (stepFieldStoreMult fn (tr[k]'hk_lt).ownedMult val mode) o +
          (if mode = .move ∧ yv.toHeapVal = Val.ptr o then 1 else 0) =
          regRootCount fn (tr[k]'hk_lt).regs (tr[k]'hk_lt).ownedMult o) ∧
        (∀ x, fn.stripCopyAliases x = x → fn.isPhiBorrowDef x = true → ∀ j, linNext x ≠ .borrowed j) := by
      cases mode with
      | copy =>
        simp only [Option.some.injEq] at hstepR8; subst hstepR8
        exact ⟨linSound_severAllPhiBorrows (linSound_severOnWrite hlinCur recv slot),
          fun r _ _ j hj => ⟨j, hsev_bor_inv linCur r j (severAllPhiBorrows_borrowed_inv hj)⟩,
          (fun h => by cases h), fun _ => by simp [stepFieldStoreMult],
          fun x _ hx j => severAllPhiBorrows_ne_borrowed hx j⟩
      | move =>
        have hfinish_null : ∀ s1,
            (if !(fn.maySameObjAlias recv val || checkR8UseOp fn s1 recv) then none
             else some (severOnWrite TG FS fn recv slot s1)) = some linNext →
            linNext = severOnWrite TG FS fn recv slot s1 := by
          intro s1 h
          by_cases hc : (fn.maySameObjAlias recv val || checkR8UseOp fn s1 recv) = true
          · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, Option.some.injEq] at h; exact h.symm
          · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ite_true] at h; cases h
        cases val with
        | constNull =>
          have hln := hfinish_null st0 hstepR8; subst hln
          simp only [evalOperand, Option.some.injEq] at hval; subst hval
          exact ⟨linSound_severOnWrite hlin0 recv slot,
            fun r _ _ j hj => ⟨j, severAllPhiBorrows_borrowed_inv (hsev_bor_inv st0 r j hj)⟩,
            (fun _ _ h => by cases h), fun _ => by simp [stepFieldStoreMult, CoreVal.toHeapVal],
            fun x _ hx j hj => severAllPhiBorrows_ne_borrowed hx j (hsev_bor_inv st0 x j hj)⟩
        | constScalar _ =>
          have hln := hfinish_null st0 hstepR8; subst hln
          simp only [evalOperand, Option.some.injEq] at hval; subst hval
          exact ⟨linSound_severOnWrite hlin0 recv slot,
            fun r _ _ j hj => ⟨j, severAllPhiBorrows_borrowed_inv (hsev_bor_inv st0 r j hj)⟩,
            (fun _ _ h => by cases h), fun _ => by simp [stepFieldStoreMult, CoreVal.toHeapVal],
            fun x _ hx j hj => severAllPhiBorrows_ne_borrowed hx j (hsev_bor_inv st0 x j hj)⟩
        | reg r =>
          dsimp only at hstepR8
          have hr_dom := hval_dom r rfl
          have ⟨hca, _⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hk_lt fn.numRegs r hr_dom
          let root := fn.stripCopyAliases r
          have hroot_lt : root < fn.numRegs := hreg.copy_root_lt r hr_dom.1
          have hroot_can : fn.stripCopyAliases root = root := hreg.stripCopy_idemp hr_dom.1
          by_cases htr : fn.isTrackedRoot root = true
          · have htr' : fn.isTrackedRoot (fn.stripCopyAliases r) = true := htr
            simp only [htr', ite_true] at hstepR8
            cases hcl : consumeLinState (st0 root) with
            | none => dsimp only [root, st0] at hcl; rw [hcl] at hstepR8; cases hstepR8
            | some ns =>
              have hcl' : consumeLinState (severAllPhiBorrows fn linCur (fn.stripCopyAliases r)) = some ns := hcl
              rw [hcl'] at hstepR8; dsimp only at hstepR8
              have hln := hfinish_null (setLin st0 root ns) hstepR8; subst hln
              have ⟨hm_pos, hlin1⟩ := consumeLinState_sound hlin0 hroot_lt hroot_can hcl
              have hroot_val : (tr[k]'hk_lt).regs root = some yv := hca.symm.trans hval
              refine ⟨by simpa [stepFieldStoreMult, htr'] using linSound_severOnWrite hlin1 recv slot, ?_, ?_, fun o => ?_, ?_⟩
              · intro x _ _ j hj
                have hj' := hsev_bor_inv (setLin st0 root ns) x j hj
                by_cases hxr : x = root
                · subst hxr; simp only [setLin, beq_self_eq_true, ite_true] at hj'
                  exact ⟨j + 1, severAllPhiBorrows_borrowed_inv (consumeLinState_borrowed_inv (hj' ▸ hcl))⟩
                · simp only [setLin, beq_eq_false_iff_ne.mpr hxr, Bool.false_eq_true, ite_false] at hj'
                  exact ⟨j, severAllPhiBorrows_borrowed_inv hj'⟩
              · intro _ v hv
                have hyv_p : yv = .ptr v := by
                  cases yv with | ptr v' => simp [CoreVal.toHeapVal] at hv; subst hv; rfl | _ => simp [CoreVal.toHeapVal] at hv
                subst hyv_p
                have hge := regRootCount_ge_of_mem fn (tr[k]'hk_lt).regs (tr[k]'hk_lt).ownedMult hroot_lt hroot_can hroot_val
                have hpart := hinv_k.root_partition v; omega
              · simp only [stepFieldStoreMult, htr', ite_true]
                have hdec := regRootCount_decMult fn (tr[k]'hk_lt).regs (tr[k]'hk_lt).ownedMult hroot_lt hroot_can hm_pos o
                by_cases hyv_o : yv = .ptr o
                · subst hyv_o; simp [hroot_val, CoreVal.toHeapVal] at hdec ⊢; omega
                · have hne_r : (tr[k]'hk_lt).regs root ≠ some (.ptr o) := by rw [hroot_val]; intro h; exact hyv_o (Option.some.inj h)
                  have hne_hv : yv.toHeapVal ≠ Val.ptr o := by
                    cases yv with | ptr v' => intro h; exact hyv_o (congrArg CoreVal.ptr (Val.ptr.inj h)) | _ => intro h; cases h
                  simp [hne_r, hne_hv] at hdec ⊢; omega
              · intro x _ hx j hj
                have hj' := hsev_bor_inv (setLin st0 root ns) x j hj
                by_cases hxr : x = root
                · subst hxr; simp only [setLin, beq_self_eq_true, ite_true] at hj'
                  exact severAllPhiBorrows_ne_borrowed hx (j + 1) (consumeLinState_borrowed_inv (hj' ▸ hcl))
                · simp only [setLin, beq_eq_false_iff_ne.mpr hxr, Bool.false_eq_true, ite_false] at hj'
                  exact severAllPhiBorrows_ne_borrowed hx j hj'
          · have htrF : fn.isTrackedRoot (fn.stripCopyAliases r) = false := Bool.eq_false_iff.mpr htr
            simp only [htrF, Bool.false_eq_true, ite_false] at hstepR8
            have hln := hfinish_null st0 hstepR8; subst hln
            have hyv_np : ∀ o, yv.toHeapVal ≠ Val.ptr o := fun o ho => by
              cases yv with
              | ptr v' =>
                have htrT := ptr_eval_implies_trackedRoot hreg hinv_k hr_dom.1 hca hval
                rw [htrT] at htrF; cases htrF
              | null | scalar _ | weak _ => simp [CoreVal.toHeapVal] at ho
            exact ⟨by simpa [stepFieldStoreMult, htrF] using linSound_severOnWrite hlin0 recv slot,
                   fun x _ _ j hj => ⟨j, severAllPhiBorrows_borrowed_inv (hsev_bor_inv st0 x j hj)⟩,
                   fun _ v hv => absurd hv (hyv_np v),
                   fun o => by simp [stepFieldStoreMult, htrF, hyv_np o],
                   fun x _ hx j hj => severAllPhiBorrows_ne_borrowed hx j (hsev_bor_inv st0 x j hj)⟩
    have hheap_fsn :
        WF TG (stepFieldStoreNullHeap TG (tr[k]'hk_lt).heap yv mode) ∧
        WeakFlagFwd (stepFieldStoreNullHeap TG (tr[k]'hk_lt).heap yv mode) ∧
        (∀ o ∈ (stepFieldStoreNullHeap TG (tr[k]'hk_lt).heap yv mode).liveIds, o ∈ (tr[k]'hk_lt).heap.liveIds) ∧
        (stepFieldStoreNullHeap TG (tr[k]'hk_lt).heap yv mode).weakIds = (tr[k]'hk_lt).heap.weakIds ∧
        (∀ cb wr' o, (stepFieldStoreNullHeap TG (tr[k]'hk_lt).heap yv mode).weakCB cb = some wr' → wr'.target = some o →
          ∃ wr, (tr[k]'hk_lt).heap.weakCB cb = some wr ∧ wr.target = some o) ∧
        (∀ o, (stepFieldStoreNullHeap TG (tr[k]'hk_lt).heap yv mode).roots o +
          (if mode = .move ∧ yv.toHeapVal = Val.ptr o then 1 else 0) = (tr[k]'hk_lt).heap.roots o) ∧
        (∀ o r', (stepFieldStoreNullHeap TG (tr[k]'hk_lt).heap yv mode).heap o = some r' →
          ∃ r, (tr[k]'hk_lt).heap.heap o = some r ∧ r'.ty = r.ty ∧ r'.slots = r.slots) := by
      unfold stepFieldStoreNullHeap
      cases mode with
      | copy =>
        exact ⟨hinv_k.wf, hinv_k.weak_flag, fun _ h => h, rfl, fun _ wr' _ h1 h2 => ⟨wr', h1, h2⟩,
               fun _ => by simp, fun _ r' h => ⟨r', h, rfl, rfl⟩⟩
      | move =>
        have ⟨hwf', hfl'⟩ := execStoreMoveNullOrOOB_preserves_wf hinv_k.wf hinv_k.weak_flag (hlin_fsn.2.2.1 rfl)
        refine ⟨hwf', hfl', ?_, ?_, ?_, ?_, ?_⟩
        · intro o ho; unfold execStoreMoveNullOrOOB at ho
          cases hv : yv.toHeapVal with
          | null | scalar => rw [hv] at ho; exact ho
          | ptr p =>
            rw [hv] at ho; dsimp only at ho
            by_cases ha : ((tr[k]'hk_lt).heap.decRoot p).isArc p = true
            · simp only [ha, ite_true] at ho; exact (cascadeRelease_mono_props ((tr[k]'hk_lt).heap.decRoot p) [p]).1 o ho
            · have haF := Bool.eq_false_iff.mpr ha; simp only [haF, Bool.false_eq_true, ite_false] at ho; exact ho
        · unfold execStoreMoveNullOrOOB
          cases hv : yv.toHeapVal with
          | null | scalar => rfl
          | ptr p =>
            dsimp only
            by_cases ha : ((tr[k]'hk_lt).heap.decRoot p).isArc p = true
            · simp only [ha, ite_true]; exact (cascadeRelease_mono_props ((tr[k]'hk_lt).heap.decRoot p) [p]).2.2.1
            · have haF := Bool.eq_false_iff.mpr ha; simp only [haF, Bool.false_eq_true, ite_false]; rfl
        · intro cb wr' o hcb' htar'; unfold execStoreMoveNullOrOOB at hcb'
          cases hv : yv.toHeapVal with
          | null | scalar => rw [hv] at hcb'; exact ⟨wr', hcb', htar'⟩
          | ptr p =>
            rw [hv] at hcb'; dsimp only at hcb'
            by_cases ha : ((tr[k]'hk_lt).heap.decRoot p).isArc p = true
            · simp only [ha, ite_true] at hcb'
              exact (cascadeRelease_mono_props ((tr[k]'hk_lt).heap.decRoot p) [p]).2.2.2.1 cb wr' hcb' o htar'
            · have haF := Bool.eq_false_iff.mpr ha; simp only [haF, Bool.false_eq_true, ite_false] at hcb'
              exact ⟨wr', hcb', htar'⟩
        · intro o; unfold execStoreMoveNullOrOOB
          cases hv : yv.toHeapVal with
          | null | scalar => simp
          | ptr p =>
            have hp_root := hlin_fsn.2.2.1 rfl p hv
            dsimp only
            have hdec_r : ((tr[k]'hk_lt).heap.decRoot p).roots o + (if Val.ptr p = Val.ptr o then 1 else 0) = (tr[k]'hk_lt).heap.roots o := by
              dsimp only [SafeState.decRoot]; by_cases hop : o = p
              · subst hop; simp; omega
              · have hne : Val.ptr p ≠ Val.ptr o := fun h => hop (Val.ptr.inj h).symm
                simp [hop, hne]
            by_cases ha : ((tr[k]'hk_lt).heap.decRoot p).isArc p = true
            · simp only [ha, ite_true]; rw [(cascadeRelease_mono_props ((tr[k]'hk_lt).heap.decRoot p) [p]).2.1]; simpa using hdec_r
            · have haF := Bool.eq_false_iff.mpr ha; simp only [haF, Bool.false_eq_true, ite_false]; simpa using hdec_r
        · intro o r' hr'; unfold execStoreMoveNullOrOOB at hr'
          cases hv : yv.toHeapVal with
          | null | scalar => rw [hv] at hr'; exact ⟨r', hr', rfl, rfl⟩
          | ptr p =>
            rw [hv] at hr'; dsimp only at hr'
            by_cases ha : ((tr[k]'hk_lt).heap.decRoot p).isArc p = true
            · simp only [ha, ite_true] at hr'
              obtain ⟨r, hr, ht0, _, hsl0, _⟩ := (cascadeRelease_mono_props ((tr[k]'hk_lt).heap.decRoot p) [p]).2.2.2.2.1 o r' hr'
              exact ⟨r, hr, ht0, hsl0⟩
            · have haF := Bool.eq_false_iff.mpr ha; simp only [haF, Bool.false_eq_true, ite_false] at hr'
              exact ⟨r', hr', rfl, rfl⟩
    have hsurv_ty : ∀ o r r', (tr[k]'hk_lt).heap.heap o = some r → (stepFieldStoreNullHeap TG (tr[k]'hk_lt).heap yv mode).heap o = some r' → r'.ty = r.ty := by
      intro o r r' hr hr'; obtain ⟨r0, hr0, ht0, _⟩ := hheap_fsn.2.2.2.2.2.2 o r' hr'; rw [hr] at hr0; cases hr0; exact ht0
    refine {
      wf := hheap_fsn.1
      weak_flag := hheap_fsn.2.1
      heap_slots_typed := heapSlotsTyped_of_surv hinv_k.heap_slots_typed hheap_fsn.1
        (fun o r' hr' => let ⟨r, hr, ht0, _⟩ := hheap_fsn.2.2.2.2.2.2 o r' hr'; ⟨r, hr, ht0⟩)
        (fun o r r' s hv hr hr' hrs' => by
          obtain ⟨r0, hr0, _, hsl0⟩ := hheap_fsn.2.2.2.2.2.2 o r' hr'; rw [hr] at hr0; cases hr0; exact Or.inr (hsl0 ▸ hrs'))
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨linNext, hrunNext, hlin_fsn.1,
        slotBorrowSound_of_same_regs_surv_slots hreg hty hinv_k hsbCur rfl hlin_fsn.2.1
          (fun u ru' _ hru' => let ⟨ru, hru, _, hsl⟩ := hheap_fsn.2.2.2.2.2.2 u ru' hru'; ⟨ru, hru, hsl⟩),
        fun r _ hcan hphi h0 _ _ => absurd h0 (hlin_fsn.2.2.2.2 r hcan hphi 0)⟩
      fresh_bounds := ⟨fun o ho => hinv_k.fresh_bounds.1 o (hheap_fsn.2.2.1 o ho),
                       fun cb hcb => hinv_k.fresh_bounds.2 cb (hheap_fsn.2.2.2.1 ▸ hcb)⟩
      regs_bounded := hinv_k.regs_bounded
      weakTys_ok := weakTys_ok_of_surv hinv_k.weakTys_ok hheap_fsn.1 hsurv_ty hheap_fsn.2.2.2.2.1
      root_partition := fun o => by
        dsimp only
        have h1 := hheap_fsn.2.2.2.2.2.1 o; have h2 := hlin_fsn.2.2.2.1 o; have h3 := hinv_k.root_partition o
        by_cases hm : mode = .move ∧ yv.toHeapVal = Val.ptr o
        · simp only [eq_true hm, ite_true] at h1 h2; omega
        · simp only [eq_false hm, ite_false] at h1 h2; omega
      zeroInit_null := hinv_k.zeroInit_null
      extPinned_root := hinv_k.extPinned_root
      regs_ty_live := regs_ty_live_of_heap_step hinv_k hheap_fsn.1 hsurv_ty
        (fun cb wr' o _ hcb' htar' => hheap_fsn.2.2.2.2.1 cb wr' o hcb' htar')
        (fun o ho _ => hheap_fsn.2.2.1 o ho) (fun cb hcb _ => hheap_fsn.2.2.2.1 ▸ hcb)
      regs_ptr_strong := hinv_k.regs_ptr_strong
      regs_weak_ty := hinv_k.regs_weak_ty
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
  | @fieldLoadPtr blk inst dst recv slot u ru hv hret hblk hinst hop hdst hrecv hu hsl =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, hpbCur, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have ⟨hdst_lt, hdst_def, hdst_ty, hdst_can⟩ :=
      dst_canon_of_not_copy hreg hblk hinst hdst (fun s h => by rw [hop] at h; cases h)
    have hdst_nbfl : fn.slotBorrowOf dst = none :=
      slotBorrowOf_none_of_inst_ne hdst_can hdst_def hblk hinst (fun _ _ h => by rw [hop] at h; cases h)
    have hty_fl := hty.inst_ty_ok _ blk _ inst hblk hinst
    rw [hop] at hty_fl; dsimp only at hty_fl
    obtain ⟨_, T_rx, T_slot, hrx_ty, hslot_ty, hdt_eq⟩ := hty_fl
    have hts_strong := hstrong_slots T_rx slot T_slot hslot_ty
    have hstr_dst : inst.dstTy.isStrongPtr = true := by
      rw [hdt_eq]; rcases hts_strong with ⟨tn, rfl⟩ | rfl <;> rfl
    have hrecv_dom : ∀ r, recv = .reg r → RegDomLoc fn r ⟨(tr[k]'hk_lt).blk, (tr[k]'hk_lt).idx⟩ := fun r hr =>
      operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst recv (by rw [hop]; exact List.mem_cons_self ..))
    have hu_live : u ∈ (tr[k]'hk_lt).heap.liveIds := ((tr[k]'hk_lt).heap.heap_dom u).mp (by simp [hu])
    have hu_dyn : ValHasDynTy TG (tr[k]'hk_lt).heap (.ptr u) (.nominal T_rx) :=
      hrx_ty ▸ evalOperand_ty_live hinv_k (fun r hr => (hrecv_dom r hr).1) hrecv
        (fun _ h => by cases h; exact hu_live) (fun _ h => by cases h)
    obtain ⟨ru0, hru0, hsub_u⟩ := hu_dyn
    rw [hu] at hru0; cases hru0
    have hslot_ru : FS.slotTy ru.ty slot = some T_slot := FS.slotTy_inherit ru.ty T_rx slot T_slot hsub_u hslot_ty
    have hslot_mem : slot ∈ TG.strongSlots ru.ty := (FS.slotTy_dom ru.ty slot).mp (by simp [hslot_ru])
    have hhv_typed := hinv_k.heap_slots_typed u ru slot hv T_slot hu hslot_ru hsl
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop, hdst] at hstepR8; dsimp only at hstepR8
    simp only [hstr_dst, ite_true] at hstepR8
    have hcanO : canDefineOwned linCur dst = true := by
      cases h : canDefineOwned linCur dst with | true => rfl | false => rw [h] at hstepR8; simp at hstepR8
    simp only [hcanO, ite_true, Option.some.injEq] at hstepR8; subst hstepR8
    have hm0 := canDefineOwned_mult_zero hlinCur hdst_lt hdst_can hcanO
    have hheap_fl :
        WF TG (stepFieldLoadHeap (tr[k]'hk_lt).heap hv) ∧
        WeakFlagFwd (stepFieldLoadHeap (tr[k]'hk_lt).heap hv) ∧
        (stepFieldLoadHeap (tr[k]'hk_lt).heap hv).liveIds = (tr[k]'hk_lt).heap.liveIds ∧
        (stepFieldLoadHeap (tr[k]'hk_lt).heap hv).weakIds = (tr[k]'hk_lt).heap.weakIds ∧
        (stepFieldLoadHeap (tr[k]'hk_lt).heap hv).weakCB = (tr[k]'hk_lt).heap.weakCB ∧
        (∀ o, (stepFieldLoadHeap (tr[k]'hk_lt).heap hv).roots o = (tr[k]'hk_lt).heap.roots o + (if valToCoreVal hv = .ptr o then 1 else 0)) ∧
        (∀ o r', (stepFieldLoadHeap (tr[k]'hk_lt).heap hv).heap o = some r' →
          ∃ r, (tr[k]'hk_lt).heap.heap o = some r ∧ r'.ty = r.ty ∧ r'.slots = r.slots) := by
      unfold stepFieldLoadHeap
      cases hv with
      | ptr v =>
        have hv_live : v ∈ (tr[k]'hk_lt).heap.liveIds := hinv_k.wf.i3_heap_closure u ru slot v hu hslot_mem hsl
        have ⟨hwf', hfl'⟩ := execAddRoot_preserves_wf hinv_k.wf hinv_k.weak_flag hv_live
        have hm := execAddRoot_mono_props (σ := (tr[k]'hk_lt).heap) (p := v)
        refine ⟨hwf', hfl', hm.1, hm.2.1, hm.2.2.1, fun o => ?_, hm.2.2.2.2⟩
        rw [hm.2.2.2.1 o]; by_cases hov : o = v
        · subst hov; simp [valToCoreVal]
        · simp [valToCoreVal, hov, Ne.symm hov]
      | null | scalar =>
        exact ⟨hinv_k.wf, hinv_k.weak_flag, rfl, rfl, rfl, fun _ => by simp [valToCoreVal], fun _ r' h => ⟨r', h, rfl, rfl⟩⟩
    have hsurv_ty : ∀ o r r', (tr[k]'hk_lt).heap.heap o = some r → (stepFieldLoadHeap (tr[k]'hk_lt).heap hv).heap o = some r' → r'.ty = r.ty := by
      intro o r r' hr hr'; obtain ⟨r0, hr0, ht0, _⟩ := hheap_fl.2.2.2.2.2.2 o r' hr'; rw [hr] at hr0; cases hr0; exact ht0
    have hreg_old_ty := regs_ty_live_of_heap_step hinv_k hheap_fl.1 hsurv_ty
      (fun _ wr' _ _ hcb' htar' => ⟨wr', hheap_fl.2.2.2.2.1 ▸ hcb', htar'⟩)
      (fun o ho _ => hheap_fl.2.2.1 ▸ ho) (fun cb hcb _ => hheap_fl.2.2.2.1 ▸ hcb)
    refine {
      wf := hheap_fl.1
      weak_flag := hheap_fl.2.1
      heap_slots_typed := heapSlotsTyped_of_surv hinv_k.heap_slots_typed hheap_fl.1
        (fun o r' hr' => let ⟨r, hr, ht0, _⟩ := hheap_fl.2.2.2.2.2.2 o r' hr'; ⟨r, hr, ht0⟩)
        (fun o r r' s hv' hr hr' hrs' => by
          obtain ⟨r0, hr0, _, hsl0⟩ := hheap_fl.2.2.2.2.2.2 o r' hr'; rw [hr] at hr0; cases hr0; exact Or.inr (hsl0 ▸ hrs'))
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨setLin (severOnDef fn dst linCur) dst (.owned 1), hrunNext, fun r hr hrc => ?_,
        slotBorrowSound_of_setReg_nonSlotBorrow hreg hty hinv_k hsbCur hdst_nbfl rfl (fun _ _ _ j hj => ⟨j, hj⟩)
          (fun u' ru' _ hru' => let ⟨ru0, hru0, _, hsl0⟩ := hheap_fl.2.2.2.2.2.2 u' ru' hru'; ⟨ru0, hru0, hsl0⟩),
        phiBorrowSound_of_setReg_mono hreg hblk hinst hdst hpbCur rfl rfl
          (fun w => by
            simp only [hstr_dst, ite_true]
            rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 (valToCoreVal hv) 1 w]
            exact Nat.le_add_right _ _)
          (fun x hx => hheap_fl.2.2.1.symm ▸ hx)
          (g_heap_edges_mono_of_eq_live hheap_fl.2.2.1 hheap_fl.2.2.2.2.2.2)⟩
      fresh_bounds := ⟨fun o ho => hinv_k.fresh_bounds.1 o (hheap_fl.2.2.1 ▸ ho),
                       fun cb hcb => hinv_k.fresh_bounds.2 cb (hheap_fl.2.2.2.1 ▸ hcb)⟩
      regs_bounded := ⟨fun r hr o hro => ?_, fun r hr cb hcb => ?_⟩
      weakTys_ok := weakTys_ok_of_surv hinv_k.weakTys_ok hheap_fl.1 hsurv_ty
        (fun _ wr' _ hcb' htar' => ⟨wr', hheap_fl.2.2.2.2.1 ▸ hcb', htar'⟩)
      root_partition := fun o => by
        simp only [hstr_dst, ite_true]
        rw [hheap_fl.2.2.2.2.2.1 o, regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 (valToCoreVal hv) 1 o, hinv_k.root_partition o]
        omega
      zeroInit_null := fun r hr hz v' hv' => ?_
      extPinned_root := fun r hr hcan hpin o ho => ?_
      regs_ty_live := fun r hr v' hv' hp hw => ?_
      regs_ptr_strong := fun r hr o ho => ?_
      regs_weak_ty := fun r hr cb hcb => ?_
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
    · by_cases hrd : r = dst
      · subst hrd; simp [hstr_dst, setMult, setLin, LinMultMatch]
      · simp only [hstr_dst, ite_true, setMult, setLin, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false]
        exact linSound_severOnDef hlinCur dst r hr hrc
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hro
        cases hv with
        | ptr v =>
          simp only [valToCoreVal, CoreVal.ptr.injEq] at hro; subst hro
          exact hinv_k.fresh_bounds.1 v (hinv_k.wf.i3_heap_closure u ru slot v hu hslot_mem hsl)
        | null | scalar => simp [valToCoreVal] at hro
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hro
        exact hinv_k.regs_bounded.1 r hr o hro
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hcb
        cases hv <;> simp [valToCoreVal] at hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_bounded.2 r hr cb hcb
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_zi blk inst r hblk hinst hdst (by rw [hop]; intro h; cases h)] at hz; cases hz
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.zeroInit_null r hr hz v' hv'
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_pin blk inst r hblk hinst hdst (fun _ _ _ h => by rw [hop] at h; cases h)] at hpin; cases hpin
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.extPinned_root r hr hcan hpin o ho
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hv'; subst hv'
        rw [hdst_ty, hdt_eq]
        rcases hhv_typed with rfl | ⟨v, rfl, hty_v⟩
        · rcases hts_strong with ⟨tn, rfl⟩ | rfl <;> trivial
        · have hv_live' : v ∈ (stepFieldLoadHeap (tr[k]'hk_lt).heap (.ptr v)).liveIds := hp v rfl
          have hsome' : ((stepFieldLoadHeap (tr[k]'hk_lt).heap (.ptr v)).heap v).isSome :=
            ((stepFieldLoadHeap (tr[k]'hk_lt).heap (.ptr v)).heap_dom v).mpr hv_live'
          cases hrv' : (stepFieldLoadHeap (tr[k]'hk_lt).heap (.ptr v)).heap v with
          | none => simp [hrv'] at hsome'
          | some rv' =>
            rcases hts_strong with ⟨tn, rfl⟩ | rfl
            · obtain ⟨rv0, hrv0, hsub0⟩ := hty_v
              exact ⟨rv', hrv', (hsurv_ty v rv0 rv' hrv0 hrv').symm ▸ hsub0⟩
            · exact ⟨rv', hrv'⟩
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hreg_old_ty r hr v' hv' hp hw
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_ty]; exact hstr_dst
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.regs_ptr_strong r hr o ho
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hcb
        cases hv <;> simp [valToCoreVal] at hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_weak_ty r hr cb hcb
  | @fieldLoadNull blk inst dst recv slot hret hblk hinst hop hdst _ =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, hpbCur, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have ⟨hdst_lt, hdst_def, hdst_ty, hdst_can⟩ :=
      dst_canon_of_not_copy hreg hblk hinst hdst (fun s h => by rw [hop] at h; cases h)
    have hdst_nbfl : fn.slotBorrowOf dst = none :=
      slotBorrowOf_none_of_inst_ne hdst_can hdst_def hblk hinst (fun _ _ h => by rw [hop] at h; cases h)
    have hty_fl := hty.inst_ty_ok _ blk _ inst hblk hinst
    rw [hop] at hty_fl; dsimp only at hty_fl
    obtain ⟨_, T_rx, T_slot, _, hslot_ty, hdt_eq⟩ := hty_fl
    have hts_strong := hstrong_slots T_rx slot T_slot hslot_ty
    have hstr_dst : inst.dstTy.isStrongPtr = true := by
      rw [hdt_eq]; rcases hts_strong with ⟨tn, rfl⟩ | rfl <;> rfl
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop, hdst] at hstepR8; dsimp only at hstepR8
    simp only [hstr_dst, ite_true] at hstepR8
    have hcanO : canDefineOwned linCur dst = true := by
      cases h : canDefineOwned linCur dst with | true => rfl | false => rw [h] at hstepR8; simp at hstepR8
    simp only [hcanO, ite_true, Option.some.injEq] at hstepR8; subst hstepR8
    have hm0 := canDefineOwned_mult_zero hlinCur hdst_lt hdst_can hcanO
    refine {
      wf := hinv_k.wf
      weak_flag := hinv_k.weak_flag
      heap_slots_typed := hinv_k.heap_slots_typed
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨setLin (severOnDef fn dst linCur) dst (.owned 1), hrunNext, fun r hr hrc => ?_,
        slotBorrowSound_of_setReg_nonSlotBorrow hreg hty hinv_k hsbCur hdst_nbfl rfl (fun _ _ _ j hj => ⟨j, hj⟩)
          (fun _ ru' _ h => ⟨ru', h, rfl⟩),
        phiBorrowSound_of_setReg_mono hreg hblk hinst hdst hpbCur rfl rfl
          (fun w => by
            simp only [hstr_dst, ite_true]
            rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 .null 1 w]; simp)
          (fun _ h => h) (fun _ h => h)⟩
      fresh_bounds := hinv_k.fresh_bounds
      regs_bounded := ⟨fun r hr o hro => ?_, fun r hr cb hcb => ?_⟩
      weakTys_ok := hinv_k.weakTys_ok
      root_partition := fun o => by
        simp only [hstr_dst, ite_true]
        rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 .null 1 o]
        simp [hinv_k.root_partition o]
      zeroInit_null := fun r hr hz v' hv' => ?_
      extPinned_root := fun r hr hcan hpin o ho => ?_
      regs_ty_live := fun r hr v' hv' hp hw => ?_
      regs_ptr_strong := fun r hr o ho => ?_
      regs_weak_ty := fun r hr cb hcb => ?_
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
    · by_cases hrd : r = dst
      · subst hrd; simp [hstr_dst, setMult, setLin, LinMultMatch]
      · simp only [hstr_dst, ite_true, setMult, setLin, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false]
        exact linSound_severOnDef hlinCur dst r hr hrc
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at hro
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hro
        exact hinv_k.regs_bounded.1 r hr o hro
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_bounded.2 r hr cb hcb
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_zi blk inst r hblk hinst hdst (by rw [hop]; intro h; cases h)] at hz; cases hz
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.zeroInit_null r hr hz v' hv'
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_pin blk inst r hblk hinst hdst (fun _ _ _ h => by rw [hop] at h; cases h)] at hpin; cases hpin
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.extPinned_root r hr hcan hpin o ho
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hv'; subst hv'
        rw [hdst_ty, hdt_eq]; rcases hts_strong with ⟨tn, rfl⟩ | rfl <;> trivial
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.regs_ty_live r hr v' hv' hp hw
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_ty]; exact hstr_dst
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.regs_ptr_strong r hr o ho
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_weak_ty r hr cb hcb
  | @borrowFieldLoadPtr blk inst dst recv slot u ru hv hret hblk hinst hop hdst hrecv hu hsl =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, hpbCur, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have ⟨hdst_lt, hdst_def, hdst_ty, hdst_can⟩ :=
      dst_canon_of_not_copy hreg hblk hinst hdst (fun s h => by rw [hop] at h; cases h)
    have hty_fl := hty.inst_ty_ok _ blk _ inst hblk hinst
    rw [hop] at hty_fl; dsimp only at hty_fl
    obtain ⟨_, T_rx, T_slot, hrx_ty, hslot_ty, hdt_eq⟩ := hty_fl
    have hts_strong := hstrong_slots T_rx slot T_slot hslot_ty
    have hstr_dst : inst.dstTy.isStrongPtr = true := by
      rw [hdt_eq]; rcases hts_strong with ⟨tn, rfl⟩ | rfl <;> rfl
    have hrecv_dom : ∀ r, recv = .reg r → RegDomLoc fn r ⟨(tr[k]'hk_lt).blk, (tr[k]'hk_lt).idx⟩ := fun r hr =>
      operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst recv (by rw [hop]; exact List.mem_cons_self ..))
    have hu_live : u ∈ (tr[k]'hk_lt).heap.liveIds := ((tr[k]'hk_lt).heap.heap_dom u).mp (by simp [hu])
    have hu_dyn : ValHasDynTy TG (tr[k]'hk_lt).heap (.ptr u) (.nominal T_rx) :=
      hrx_ty ▸ evalOperand_ty_live hinv_k (fun r hr => (hrecv_dom r hr).1) hrecv
        (fun _ h => by cases h; exact hu_live) (fun _ h => by cases h)
    obtain ⟨ru0, hru0, hsub_u⟩ := hu_dyn
    rw [hu] at hru0; cases hru0
    have hslot_ru : FS.slotTy ru.ty slot = some T_slot := FS.slotTy_inherit ru.ty T_rx slot T_slot hsub_u hslot_ty
    have hslot_mem : slot ∈ TG.strongSlots ru.ty := (FS.slotTy_dom ru.ty slot).mp (by simp [hslot_ru])
    have hhv_typed := hinv_k.heap_slots_typed u ru slot hv T_slot hu hslot_ru hsl
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop, hdst] at hstepR8; dsimp only at hstepR8
    have hcanN : canDefineNonOwned linCur dst = true := by
      cases h : canDefineNonOwned linCur dst with | true => rfl | false => rw [h] at hstepR8; simp at hstepR8
    simp only [hcanN, ite_true, hstr_dst, Option.some.injEq] at hstepR8; subst hstepR8
    have hm0 := canDefineNonOwned_mult_zero hlinCur hdst_lt hdst_can hcanN
    refine {
      wf := hinv_k.wf
      weak_flag := hinv_k.weak_flag
      heap_slots_typed := hinv_k.heap_slots_typed
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨setLin (severOnDef fn dst linCur) dst (.borrowed 0), hrunNext, fun r hr hrc => ?_, ?_,
        phiBorrowSound_of_setReg_mono hreg hblk hinst hdst hpbCur rfl rfl
          (fun w => by
            rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 (valToCoreVal hv) 0 w]; simp)
          (fun _ h => h) (fun _ h => h)⟩
      fresh_bounds := hinv_k.fresh_bounds
      regs_bounded := ⟨fun r hr o hro => ?_, fun r hr cb hcb => ?_⟩
      weakTys_ok := hinv_k.weakTys_ok
      root_partition := fun o => by
        rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 (valToCoreVal hv) 0 o]
        simp [hinv_k.root_partition o]
      zeroInit_null := fun r hr hz v' hv' => ?_
      extPinned_root := fun r hr hcan hpin o ho => ?_
      regs_ty_live := fun r hr v' hv' hp hw => ?_
      regs_ptr_strong := fun r hr o ho => ?_
      regs_weak_ty := fun r hr cb hcb => ?_
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
    · by_cases hrd : r = dst
      · subst hrd; simp [setMult, setLin, LinMultMatch]
      · simp only [setMult, setLin, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false]
        exact linSound_severOnDef hlinCur dst r hr hrc
    · intro r hr hcan ⟨j, hj⟩ bRecv bSlot hsbR o ho
      by_cases hrd : r = dst
      · subst hrd
        simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at ho
        have hhv_ptr : hv = Val.ptr o := by
          cases hv with
          | ptr v => simp only [valToCoreVal, CoreVal.ptr.injEq] at ho; subst ho; rfl
          | null | scalar => simp [valToCoreVal] at ho
        subst hhv_ptr
        cases recv with
        | constNull => simp [evalOperand] at hrecv
        | constScalar _ => simp [evalOperand] at hrecv
        | reg recvR =>
          have hsb_dst : fn.slotBorrowOf r = some (fn.stripCopyAliases recvR, slot) := by
            unfold CoreFunction.slotBorrowOf CoreFunction.getInst?
            rw [hdst_can]; dsimp only; rw [hdst_def]; dsimp only; rw [hblk]; dsimp only; rw [hinst]; dsimp only; rw [hop]
          rw [hsb_dst] at hsbR; cases hsbR
          have ⟨hca, hbdom⟩ := trace_copy_alias_eq hdom hreg hty ht hinitB hinitI hk_lt fn.numRegs recvR (hrecv_dom recvR rfl)
          have hne_bd : fn.stripCopyAliases recvR ≠ r := by
            intro heq
            change RegDomLoc fn (fn.stripCopyAliases recvR) ⟨(tr[k]'hk_lt).blk, (tr[k]'hk_lt).idx⟩ at hbdom
            rw [heq] at hbdom
            have h2 := hbdom.2; rw [hdst_def] at h2; dsimp only at h2
            rcases h2 with ⟨_, hlt⟩ | ⟨hne, _⟩
            · exact Nat.lt_irrefl _ hlt
            · exact hne rfl
          have hbf := beq_eq_false_iff_ne.mpr hne_bd
          refine ⟨u, ?_, fun ru' hru' => by rw [hu] at hru'; cases hru'; exact hsl⟩
          simp only [setReg, hbf, Bool.false_eq_true, ite_false]
          exact hca.symm.trans hrecv
      · have hbf := beq_eq_false_iff_ne.mpr hrd
        simp only [setReg, hbf, Bool.false_eq_true, ite_false] at ho
        simp only [setLin, hbf, Bool.false_eq_true, ite_false] at hj
        unfold severOnDef at hj; rw [hsbR] at hj; dsimp only at hj
        by_cases hbd : bRecv = dst
        · subst hbd; simp only [beq_self_eq_true, ite_true] at hj
          exact absurd hj (severSlotState_ne_borrowed _ _)
        · have hbf2 := beq_eq_false_iff_ne.mpr hbd
          simp only [hbf2, Bool.false_eq_true, ite_false] at hj
          obtain ⟨u', hu', hsu'⟩ := hsbCur r hr hcan ⟨j, hj⟩ bRecv bSlot hsbR o ho
          exact ⟨u', by simp only [setReg, hbf2, Bool.false_eq_true, ite_false]; exact hu', hsu'⟩
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hro
        cases hv with
        | ptr v =>
          simp only [valToCoreVal, CoreVal.ptr.injEq] at hro; subst hro
          exact hinv_k.fresh_bounds.1 v (hinv_k.wf.i3_heap_closure u ru slot v hu hslot_mem hsl)
        | null | scalar => simp [valToCoreVal] at hro
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hro
        exact hinv_k.regs_bounded.1 r hr o hro
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hcb
        cases hv <;> simp [valToCoreVal] at hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_bounded.2 r hr cb hcb
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_zi blk inst r hblk hinst hdst (by rw [hop]; intro h; cases h)] at hz; cases hz
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.zeroInit_null r hr hz v' hv'
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_pin blk inst r hblk hinst hdst (fun _ _ _ h => by rw [hop] at h; cases h)] at hpin; cases hpin
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.extPinned_root r hr hcan hpin o ho
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hv'; subst hv'
        rw [hdst_ty, hdt_eq]
        rcases hhv_typed with rfl | ⟨v, rfl, hty_v⟩
        · rcases hts_strong with ⟨tn, rfl⟩ | rfl <;> trivial
        · exact hty_v
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.regs_ty_live r hr v' hv' hp hw
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_ty]; exact hstr_dst
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.regs_ptr_strong r hr o ho
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hcb
        cases hv <;> simp [valToCoreVal] at hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_weak_ty r hr cb hcb
  | @borrowFieldLoadNull blk inst dst recv slot hret hblk hinst hop hdst _ =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, hpbCur, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have ⟨hdst_lt, _, hdst_ty, hdst_can⟩ :=
      dst_canon_of_not_copy hreg hblk hinst hdst (fun s h => by rw [hop] at h; cases h)
    have hty_fl := hty.inst_ty_ok _ blk _ inst hblk hinst
    rw [hop] at hty_fl; dsimp only at hty_fl
    obtain ⟨_, T_rx, T_slot, _, hslot_ty, hdt_eq⟩ := hty_fl
    have hts_strong := hstrong_slots T_rx slot T_slot hslot_ty
    have hstr_dst : inst.dstTy.isStrongPtr = true := by
      rw [hdt_eq]; rcases hts_strong with ⟨tn, rfl⟩ | rfl <;> rfl
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop, hdst] at hstepR8; dsimp only at hstepR8
    have hcanN : canDefineNonOwned linCur dst = true := by
      cases h : canDefineNonOwned linCur dst with | true => rfl | false => rw [h] at hstepR8; simp at hstepR8
    simp only [hcanN, ite_true, hstr_dst, Option.some.injEq] at hstepR8; subst hstepR8
    have hm0 := canDefineNonOwned_mult_zero hlinCur hdst_lt hdst_can hcanN
    refine {
      wf := hinv_k.wf
      weak_flag := hinv_k.weak_flag
      heap_slots_typed := hinv_k.heap_slots_typed
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨setLin (severOnDef fn dst linCur) dst (.borrowed 0), hrunNext, fun r hr hrc => ?_, ?_,
        phiBorrowSound_of_setReg_mono hreg hblk hinst hdst hpbCur rfl rfl
          (fun w => by
            rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 .null 0 w]; simp)
          (fun _ h => h) (fun _ h => h)⟩
      fresh_bounds := hinv_k.fresh_bounds
      regs_bounded := ⟨fun r hr o hro => ?_, fun r hr cb hcb => ?_⟩
      weakTys_ok := hinv_k.weakTys_ok
      root_partition := fun o => by
        rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 .null 0 o]
        simp [hinv_k.root_partition o]
      zeroInit_null := fun r hr hz v' hv' => ?_
      extPinned_root := fun r hr hcan hpin o ho => ?_
      regs_ty_live := fun r hr v' hv' hp hw => ?_
      regs_ptr_strong := fun r hr o ho => ?_
      regs_weak_ty := fun r hr cb hcb => ?_
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
    · by_cases hrd : r = dst
      · subst hrd; simp [setMult, setLin, LinMultMatch]
      · simp only [setMult, setLin, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false]
        exact linSound_severOnDef hlinCur dst r hr hrc
    · intro r hr hcan ⟨j, hj⟩ bRecv bSlot hsbR o ho
      by_cases hrd : r = dst
      · subst hrd; simp [setReg] at ho
      · have hbf := beq_eq_false_iff_ne.mpr hrd
        simp only [setReg, hbf, Bool.false_eq_true, ite_false] at ho
        simp only [setLin, hbf, Bool.false_eq_true, ite_false] at hj
        unfold severOnDef at hj; rw [hsbR] at hj; dsimp only at hj
        by_cases hbd : bRecv = dst
        · subst hbd; simp only [beq_self_eq_true, ite_true] at hj
          exact absurd hj (severSlotState_ne_borrowed _ _)
        · have hbf2 := beq_eq_false_iff_ne.mpr hbd
          simp only [hbf2, Bool.false_eq_true, ite_false] at hj
          obtain ⟨u', hu', hsu'⟩ := hsbCur r hr hcan ⟨j, hj⟩ bRecv bSlot hsbR o ho
          exact ⟨u', by simp only [setReg, hbf2, Bool.false_eq_true, ite_false]; exact hu', hsu'⟩
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at hro
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hro
        exact hinv_k.regs_bounded.1 r hr o hro
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_bounded.2 r hr cb hcb
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_zi blk inst r hblk hinst hdst (by rw [hop]; intro h; cases h)] at hz; cases hz
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.zeroInit_null r hr hz v' hv'
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_pin blk inst r hblk hinst hdst (fun _ _ _ h => by rw [hop] at h; cases h)] at hpin; cases hpin
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.extPinned_root r hr hcan hpin o ho
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hv'; subst hv'
        rw [hdst_ty, hdt_eq]; rcases hts_strong with ⟨tn, rfl⟩ | rfl <;> trivial
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.regs_ty_live r hr v' hv' hp hw
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_ty]; exact hstr_dst
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.regs_ptr_strong r hr o ho
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_weak_ty r hr cb hcb
  | @clearSlotPtr blk inst recv slot u hret hblk hinst hop hrecv =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, hpbCur, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have huse_recv : checkR8UseOp fn linCur recv = true := huses recv (by rw [hop]; exact List.mem_cons_self ..)
    have hrecv_dom : ∀ r, recv = .reg r → RegDomLoc fn r ⟨(tr[k]'hk_lt).blk, (tr[k]'hk_lt).idx⟩ := fun r hr =>
      operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst recv (by rw [hop]; exact List.mem_cons_self ..))
    have hu_live := (checkR8UseOp_implies_reach hdom hreg hty horacle ht hinitB hinitI hk_lt hinv_prefix
      hlinCur hsbCur hpbCur hrecv_dom huse_recv hrecv).2
    have hty_cs := hty.inst_ty_ok _ blk _ inst hblk hinst
    rw [hop] at hty_cs; dsimp only at hty_cs
    obtain ⟨_, T_rx, T_slot, hrx_ty, hslot_ty⟩ := hty_cs
    have hu_dyn : ValHasDynTy TG (tr[k]'hk_lt).heap (.ptr u) (.nominal T_rx) :=
      hrx_ty ▸ evalOperand_ty_live hinv_k (fun r hr => (hrecv_dom r hr).1) hrecv
        (fun _ h => by cases h; exact hu_live) (fun _ h => by cases h)
    obtain ⟨ru, hru, hsub_u⟩ := hu_dyn
    have hslot_ru : FS.slotTy ru.ty slot = some T_slot := FS.slotTy_inherit ru.ty T_rx slot T_slot hsub_u hslot_ty
    have hslot_mem : slot ∈ TG.strongSlots ru.ty := (FS.slotTy_dom ru.ty slot).mp (by simp [hslot_ru])
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop] at hstepR8; simp only [Option.some.injEq] at hstepR8; subst hstepR8
    have ⟨hwf', hflag'⟩ := execClearSlot_preserves_wf hinv_k.wf hinv_k.weak_flag hru hslot_mem
    have h45 := micro4_5_mono_props (TG := TG) (micro3_overwrite (tr[k]'hk_lt).heap u slot Val.null)
      (micro2_loadOld (tr[k]'hk_lt).heap u slot) u Val.null .elide
    have hcs_eq : execClearSlot TG (tr[k]'hk_lt).heap u slot =
        micro5_witnessBarrier TG (micro4_releaseOld TG (micro3_overwrite (tr[k]'hk_lt).heap u slot Val.null)
          (micro2_loadOld (tr[k]'hk_lt).heap u slot)) u Val.null .elide := rfl
    have hsurv_rec : ∀ o r', (execClearSlot TG (tr[k]'hk_lt).heap u slot).heap o = some r' →
        ∃ r, (tr[k]'hk_lt).heap.heap o = some r ∧ r'.ty = r.ty ∧
          (∀ s, (o ≠ u ∨ s ≠ slot) → r'.slots s = r.slots s) ∧
          (∀ s hv, r'.slots s = some hv → hv = Val.null ∨ r.slots s = some hv) := by
      intro o r' hr'
      rw [hcs_eq] at hr'
      obtain ⟨r3, hr3, ht3, _, hsl3, _⟩ := h45.2.2.2.2.1 o r' hr'
      unfold micro3_overwrite SafeState.setSlot SafeState.updateObj at hr3
      by_cases hou : o = u
      · subst hou; simp only [ite_true, hru, Option.map_some, Option.some.injEq] at hr3; subst hr3
        refine ⟨ru, hru, ht3, fun s hne => ?_, fun s hv hvs => ?_⟩
        · rw [hsl3]; rcases hne with hne | hne
          · exact absurd rfl hne
          · simp only [hne, ite_false]
        · rw [hsl3] at hvs; by_cases hss : s = slot
          · subst hss; simp only [ite_true, Option.some.injEq] at hvs; exact Or.inl hvs.symm
          · simp only [hss, ite_false] at hvs; exact Or.inr hvs
      · simp only [hou, ite_false] at hr3; exact ⟨r3, hr3, ht3, fun s _ => by rw [hsl3], fun s hv hvs => Or.inr (hsl3 ▸ hvs)⟩
    have hsurv_ty : ∀ o r r', (tr[k]'hk_lt).heap.heap o = some r → (execClearSlot TG (tr[k]'hk_lt).heap u slot).heap o = some r' → r'.ty = r.ty := by
      intro o r r' hr hr'; obtain ⟨r0, hr0, ht0, _, _⟩ := hsurv_rec o r' hr'; rw [hr] at hr0; cases hr0; exact ht0
    refine {
      wf := hwf'
      weak_flag := hflag'
      heap_slots_typed := heapSlotsTyped_of_surv hinv_k.heap_slots_typed hwf'
        (fun o r' hr' => let ⟨r, hr, ht0, _, _⟩ := hsurv_rec o r' hr'; ⟨r, hr, ht0⟩)
        (fun o r r' s hv hr hr' hrs' => by
          obtain ⟨r0, hr0, _, _, hs0⟩ := hsurv_rec o r' hr'; rw [hr] at hr0; cases hr0; exact hs0 s hv hrs')
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨severAllPhiBorrows fn (severOnWrite TG FS fn recv slot linCur), hrunNext,
        linSound_severAllPhiBorrows (linSound_severOnWrite hlinCur recv slot),
        severAllPhiBorrows_severOnWrite_comm.symm ▸
          slotBorrowSound_of_slotWrite hreg hty hinv_k hsbCur rfl hrx_ty hru hsub_u
            (fun _ _ _ j hj => ⟨j, severAllPhiBorrows_borrowed_inv hj⟩)
            (fun o r' hr' => let ⟨r, hr, _, hneq, _⟩ := hsurv_rec o r' hr'; ⟨r, hr, hneq⟩),
        fun r _ _ hphi h0 _ _ => absurd h0 (severAllPhiBorrows_ne_borrowed hphi 0)⟩
      fresh_bounds := ⟨fun o ho => hinv_k.fresh_bounds.1 o (h45.1 o (hcs_eq ▸ ho)),
                       fun cb hcb => hinv_k.fresh_bounds.2 cb (h45.2.2.1 ▸ (hcs_eq ▸ hcb))⟩
      regs_bounded := hinv_k.regs_bounded
      weakTys_ok := weakTys_ok_of_surv hinv_k.weakTys_ok hwf' hsurv_ty
        (fun cb wr' o hcb' htar' => h45.2.2.2.1 cb wr' (hcs_eq ▸ hcb') o htar')
      root_partition := fun o => by rw [hcs_eq, h45.2.1]; exact hinv_k.root_partition o
      zeroInit_null := hinv_k.zeroInit_null
      extPinned_root := hinv_k.extPinned_root
      regs_ty_live := regs_ty_live_of_heap_step hinv_k hwf' hsurv_ty
        (fun cb wr' o _ hcb' htar' => h45.2.2.2.1 cb wr' (hcs_eq ▸ hcb') o htar')
        (fun o ho _ => h45.1 o (hcs_eq ▸ ho))
        (fun cb hcb _ => h45.2.2.1 ▸ (hcs_eq ▸ hcb))
      regs_ptr_strong := hinv_k.regs_ptr_strong
      regs_weak_ty := hinv_k.regs_weak_ty
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
  | @clearSlotNull blk inst recv slot hret hblk hinst hop _ =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, _, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop] at hstepR8; simp only [Option.some.injEq] at hstepR8; subst hstepR8
    exact { hinv_k with
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨severAllPhiBorrows fn (severOnWrite TG FS fn recv slot linCur), hrunNext,
        linSound_severAllPhiBorrows (linSound_severOnWrite hlinCur recv slot),
        slotBorrowSound_of_same_regs_surv_slots hreg hty hinv_k hsbCur rfl
          (fun r _ _ j hj => by
            have hj' := severAllPhiBorrows_borrowed_inv hj
            unfold severOnWrite at hj'
            cases hsb : fn.slotBorrowOf r with
            | none => rw [hsb] at hj'; exact ⟨j, hj'⟩
            | some _ =>
              rw [hsb] at hj'; dsimp only at hj'
              split at hj'
              · exact absurd hj' (severSlotState_ne_borrowed _ _)
              · exact ⟨j, hj'⟩)
          (fun _ ru' _ h => ⟨ru', h, rfl⟩),
        fun r _ _ hphi h0 _ _ => absurd h0 (severAllPhiBorrows_ne_borrowed hphi 0)⟩ }
  | @weakDowngradePtr blk inst dst src o wt hret hblk hinst hop hdst hdstTy heval harc hfw =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, hpbCur, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have ⟨hdst_lt, hdst_def, hdst_ty, hdst_can⟩ :=
      dst_canon_of_not_copy hreg hblk hinst hdst (fun s h => by rw [hop] at h; cases h)
    have hdst_nbfl : fn.slotBorrowOf dst = none :=
      slotBorrowOf_none_of_inst_ne hdst_can hdst_def hblk hinst (fun _ _ h => by rw [hop] at h; cases h)
    have hty_wd := hty.inst_ty_ok _ blk _ inst hblk hinst
    rw [hop] at hty_wd; dsimp only at hty_wd
    have hsrc_lt : ∀ r, src = .reg r → r < fn.numRegs := fun r hr =>
      (operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst src (by rw [hop]; exact List.mem_cons_self ..))).1
    have ho_live : o ∈ (tr[k]'hk_lt).heap.liveIds := SafeState.isArc_mem_liveIds harc
    have hsrc_dyn := evalOperand_ty_live hinv_k hsrc_lt heval (fun _ h => by cases h; exact ho_live) (fun _ h => by cases h)
    have ho_sub : ∀ t, wt = some t → ∃ r0, (tr[k]'hk_lt).heap.heap o = some r0 ∧ TG.IsSubtype r0.ty t := by
      intro t hwt; subst hwt
      rcases hty_wd.2 with ⟨T, hsT, hdT⟩ | ⟨_, hdT⟩
      · rw [hdstTy] at hdT; cases hdT
        rw [hsT] at hsrc_dyn; exact hsrc_dyn
      · rw [hdstTy] at hdT; cases hdT
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop, hdst] at hstepR8; dsimp only at hstepR8
    have hcanN : canDefineNonOwned linCur dst = true := by
      cases h : canDefineNonOwned linCur dst with | true => rfl | false => rw [h] at hstepR8; simp at hstepR8
    simp only [hcanN, ite_true, Option.some.injEq] at hstepR8; subst hstepR8
    have hm0 := canDefineNonOwned_mult_zero hlinCur hdst_lt hdst_can hcanN
    let res := execWeakDowngradeCore (tr[k]'hk_lt).heap o (tr[k]'hk_lt).nextWeak hfw wt (tr[k]'hk_lt).weakTys (tr[k]'hk_lt).nextWeak
    have hres_heap : res.1 = execWeakDowngrade (tr[k]'hk_lt).heap o (tr[k]'hk_lt).nextWeak hfw := by
      unfold res execWeakDowngradeCore; split <;> rfl
    have ⟨hwf', hflag'⟩ := execWeakDowngrade_preserves_wf hinv_k.wf hinv_k.weak_flag harc hfw
    rw [← hres_heap] at hwf' hflag'
    have hres_props :
        res.1.liveIds = (tr[k]'hk_lt).heap.liveIds ∧
        res.1.roots = (tr[k]'hk_lt).heap.roots ∧
        (tr[k]'hk_lt).nextWeak ≤ res.2.2.2 ∧
        (∀ cb ∈ res.1.weakIds, cb < res.2.2.2) ∧
        (∀ cb ∈ res.1.weakIds, cb < (tr[k]'hk_lt).nextWeak → cb ∈ (tr[k]'hk_lt).heap.weakIds) ∧
        res.2.1 ∈ res.1.weakIds ∧ res.2.1 < res.2.2.2 ∧
        (∀ wr, res.1.weakCB res.2.1 = some wr → wr.target = some o) ∧
        (∀ cb wr' o', cb ∈ (tr[k]'hk_lt).heap.weakIds → res.1.weakCB cb = some wr' → wr'.target = some o' →
          ∃ wr, (tr[k]'hk_lt).heap.weakCB cb = some wr ∧ wr.target = some o') ∧
        (∀ o' r', res.1.heap o' = some r' → ∃ r, (tr[k]'hk_lt).heap.heap o' = some r ∧ r'.ty = r.ty ∧ r'.slots = r.slots) ∧
        (∀ cb wr' o', res.1.weakCB cb = some wr' → wr'.target = some o' →
          ∀ t, res.2.2.1 cb = some t → ∃ r', res.1.heap o' = some r' ∧ TG.IsSubtype r'.ty t) := by
      unfold res execWeakDowngradeCore
      cases hfind : (tr[k]'hk_lt).heap.weakIds.find?
          (fun cb => match (tr[k]'hk_lt).heap.weakCB cb with | some wr => wr.target == some o | none => false) with
      | some cb0 =>
        have hcb0_mem : cb0 ∈ (tr[k]'hk_lt).heap.weakIds := List.mem_of_find?_eq_some hfind
        have hcb0_pred : (match (tr[k]'hk_lt).heap.weakCB cb0 with | some wr => wr.target == some o | none => false) = true :=
          list_find?_some (p := fun cb => match (tr[k]'hk_lt).heap.weakCB cb with | some wr => wr.target == some o | none => false) hfind
        have hcb0_wr : ∃ wr0, (tr[k]'hk_lt).heap.weakCB cb0 = some wr0 ∧ wr0.target = some o := by
          cases h : (tr[k]'hk_lt).heap.weakCB cb0 with
          | none => rw [h] at hcb0_pred; cases hcb0_pred
          | some wr0 => rw [h] at hcb0_pred; exact ⟨wr0, rfl, beq_iff_eq.mp hcb0_pred⟩
        obtain ⟨wr0, hwr0, htar0⟩ := hcb0_wr
        have hwd_eq : execWeakDowngrade (tr[k]'hk_lt).heap o (tr[k]'hk_lt).nextWeak hfw =
            { (tr[k]'hk_lt).heap with
              weakCB := fun c => if c = cb0 then ((tr[k]'hk_lt).heap.weakCB cb0).map (fun wr => { wr with weakCount := wr.weakCount + 1 })
                                 else (tr[k]'hk_lt).heap.weakCB c
              weakCB_dom := by
                intro c; by_cases hc : c = cb0
                · subst hc; simp [(tr[k]'hk_lt).heap.weakCB_dom c]
                · simp [hc, (tr[k]'hk_lt).heap.weakCB_dom c] } := by
          unfold execWeakDowngrade
          split
          · next cb hcb_f =>
            have heq : some cb = some cb0 := hcb_f.symm.trans hfind
            cases heq; rfl
          · next hnone => exact absurd (hnone.symm.trans hfind) (by simp)
        dsimp only
        refine ⟨by rw [hwd_eq], by rw [hwd_eq], Nat.le_refl _,
          fun cb hcb => hinv_k.fresh_bounds.2 cb (by rw [hwd_eq] at hcb; exact hcb),
          fun cb hcb _ => by rw [hwd_eq] at hcb; exact hcb,
          by rw [hwd_eq]; exact hcb0_mem, hinv_k.fresh_bounds.2 cb0 hcb0_mem,
          fun wr hwr => by rw [hwd_eq] at hwr; simp only [ite_true, hwr0, Option.map_some, Option.some.injEq] at hwr; subst hwr; exact htar0,
          fun cb wr' o' _ hcb' htar' => by
            rw [hwd_eq] at hcb'; dsimp only at hcb'
            by_cases hcc : cb = cb0
            · subst hcc; simp only [ite_true, hwr0, Option.map_some, Option.some.injEq] at hcb'; subst hcb'
              exact ⟨wr0, hwr0, htar'⟩
            · simp only [hcc, ite_false] at hcb'; exact ⟨wr', hcb', htar'⟩,
          fun o' r' hr' => by rw [hwd_eq] at hr'; exact ⟨r', hr', rfl, rfl⟩,
          fun cb wr' o' hcb' htar' t hwt => by
            rw [hwd_eq] at hcb' ⊢; dsimp only at hcb' ⊢
            by_cases hcc : cb = cb0
            · subst hcc; simp only [ite_true, hwr0, Option.map_some, Option.some.injEq] at hcb'; subst hcb'
              exact hinv_k.weakTys_ok cb wr0 o' hwr0 htar' t hwt
            · simp only [hcc, ite_false] at hcb'; exact hinv_k.weakTys_ok cb wr' o' hcb' htar' t hwt⟩
      | none =>
        have hwd_eq : execWeakDowngrade (tr[k]'hk_lt).heap o (tr[k]'hk_lt).nextWeak hfw =
            { (tr[k]'hk_lt).heap.updateObj o (fun r => { r with hasWeak := true }) with
              weakIds := (tr[k]'hk_lt).nextWeak :: (tr[k]'hk_lt).heap.weakIds
              weakIds_nodup := List.nodup_cons.mpr ⟨hfw, (tr[k]'hk_lt).heap.weakIds_nodup⟩
              weakCB := fun c => if c = (tr[k]'hk_lt).nextWeak then some ⟨some o, 1⟩ else (tr[k]'hk_lt).heap.weakCB c
              weakCB_dom := by
                intro c; by_cases hc : c = (tr[k]'hk_lt).nextWeak
                · subst hc; simp
                · simp [hc, (tr[k]'hk_lt).heap.weakCB_dom c] } := by
          unfold execWeakDowngrade
          split
          · next cb hcb_f => exact absurd (hcb_f.symm.trans hfind) (by simp)
          · rfl
        dsimp only
        have hrec_upd : ∀ o' r', ((tr[k]'hk_lt).heap.updateObj o (fun r => { r with hasWeak := true })).heap o' = some r' →
            ∃ r, (tr[k]'hk_lt).heap.heap o' = some r ∧ r'.ty = r.ty ∧ r'.slots = r.slots := by
          intro o' r' hr'; unfold SafeState.updateObj at hr'; dsimp only at hr'
          by_cases hoo : o' = o
          · subst hoo; simp only [ite_true, Option.map_eq_some_iff] at hr'
            obtain ⟨r0, hr0, rfl⟩ := hr'; exact ⟨r0, hr0, rfl, rfl⟩
          · simp only [hoo, ite_false] at hr'; exact ⟨r', hr', rfl, rfl⟩
        refine ⟨by rw [hwd_eq]; rfl, by rw [hwd_eq]; rfl, Nat.le_succ _,
          fun cb hcb => by
            rw [hwd_eq] at hcb; rcases List.mem_cons.mp hcb with rfl | hmem
            · exact Nat.lt_succ_self _
            · exact Nat.lt_succ_of_lt (hinv_k.fresh_bounds.2 cb hmem),
          fun cb hcb hlt => by
            rw [hwd_eq] at hcb; rcases List.mem_cons.mp hcb with h1 | hmem
            · exact absurd h1 (Nat.ne_of_lt hlt)
            · exact hmem,
          by rw [hwd_eq]; exact List.mem_cons_self .., Nat.lt_succ_self _,
          fun wr hwr => by rw [hwd_eq] at hwr; simp only [ite_true, Option.some.injEq] at hwr; subst hwr; rfl,
          fun cb wr' o' hcb0 hcb' htar' => by
            have hne : cb ≠ (tr[k]'hk_lt).nextWeak := fun h => hfw (h ▸ hcb0)
            rw [hwd_eq] at hcb'; simp only [hne, ite_false] at hcb'; exact ⟨wr', hcb', htar'⟩,
          fun o' r' hr' => by rw [hwd_eq] at hr'; exact hrec_upd o' r' hr',
          fun cb wr' o' hcb' htar' t hwt => by
            rw [hwd_eq] at hcb' ⊢; dsimp only at hcb' ⊢
            by_cases hcc : cb = (tr[k]'hk_lt).nextWeak
            · subst hcc
              simp only [ite_true, Option.some.injEq, beq_self_eq_true] at hcb' hwt; subst hcb'
              cases htar'
              obtain ⟨r0, hr0, hsub0⟩ := ho_sub t hwt
              exact ⟨{ r0 with hasWeak := true }, by simp [SafeState.updateObj, hr0], hsub0⟩
            · have hbf := beq_eq_false_iff_ne.mpr hcc
              simp only [hcc, hbf, Bool.false_eq_true, ite_false] at hcb' hwt
              obtain ⟨r0, hr0, hsub0⟩ := hinv_k.weakTys_ok cb wr' o' hcb' htar' t hwt
              by_cases hoo : o' = o
              · subst hoo; exact ⟨{ r0 with hasWeak := true }, by simp [SafeState.updateObj, hr0], hsub0⟩
              · exact ⟨r0, by simp [SafeState.updateObj, hoo, hr0], hsub0⟩⟩
    have hsurv_ty : ∀ o' r r', (tr[k]'hk_lt).heap.heap o' = some r → res.1.heap o' = some r' → r'.ty = r.ty := by
      intro o' r r' hr hr'; obtain ⟨r0, hr0, ht0, _⟩ := hres_props.2.2.2.2.2.2.2.2.2.1 o' r' hr'; rw [hr] at hr0; cases hr0; exact ht0
    have hreg_old_ty := regs_ty_live_of_heap_step hinv_k hwf' hsurv_ty
      hres_props.2.2.2.2.2.2.2.2.1 (fun o' ho' _ => hres_props.1 ▸ ho') hres_props.2.2.2.2.1
    refine {
      wf := hwf'
      weak_flag := hflag'
      heap_slots_typed := heapSlotsTyped_of_surv hinv_k.heap_slots_typed hwf'
        (fun o' r' hr' => let ⟨r, hr, ht0, _⟩ := hres_props.2.2.2.2.2.2.2.2.2.1 o' r' hr'; ⟨r, hr, ht0⟩)
        (fun o' r r' s hv hr hr' hrs' => by
          obtain ⟨r0, hr0, _, hsl0⟩ := hres_props.2.2.2.2.2.2.2.2.2.1 o' r' hr'; rw [hr] at hr0; cases hr0; exact Or.inr (hsl0 ▸ hrs'))
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨setLin (severOnDef fn dst linCur) dst .uninit, hrunNext, fun r hr hrc => ?_,
        slotBorrowSound_of_setReg_nonSlotBorrow hreg hty hinv_k hsbCur hdst_nbfl rfl (fun _ _ _ j hj => ⟨j, hj⟩)
          (fun u' ru' _ hru' => let ⟨ru0, hru0, _, hsl0⟩ := hres_props.2.2.2.2.2.2.2.2.2.1 u' ru' hru'; ⟨ru0, hru0, hsl0⟩),
        phiBorrowSound_of_setReg_mono hreg hblk hinst hdst hpbCur rfl rfl
          (fun w => by
            rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 (.weak res.2.1) 0 w]; simp)
          (fun x hx => hres_props.1.symm ▸ hx)
          (g_heap_edges_mono_of_eq_live hres_props.1 hres_props.2.2.2.2.2.2.2.2.2.1)⟩
      fresh_bounds := ⟨fun o' ho' => hinv_k.fresh_bounds.1 o' (hres_props.1 ▸ ho'), hres_props.2.2.2.1⟩
      regs_bounded := ⟨fun r hr o' hro => ?_, fun r hr cb hcb => ?_⟩
      weakTys_ok := hres_props.2.2.2.2.2.2.2.2.2.2
      root_partition := fun o' => by
        rw [hres_props.2.1, regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 (.weak res.2.1) 0 o']
        simp [hinv_k.root_partition o']
      zeroInit_null := fun r hr hz v' hv' => ?_
      extPinned_root := fun r hr hcan hpin o' ho' => ?_
      regs_ty_live := fun r hr v' hv' hp hw => ?_
      regs_ptr_strong := fun r hr o' ho' => ?_
      regs_weak_ty := fun r hr cb hcb => ?_
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
    · by_cases hrd : r = dst
      · subst hrd; simp [setMult, setLin, LinMultMatch]
      · simp only [setMult, setLin, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false]
        exact linSound_severOnDef hlinCur dst r hr hrc
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at hro
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hro
        exact hinv_k.regs_bounded.1 r hr o' hro
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq, CoreVal.weak.injEq] at hcb
        subst hcb; exact hres_props.2.2.2.2.2.2.1
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact Nat.lt_of_lt_of_le (hinv_k.regs_bounded.2 r hr cb hcb) hres_props.2.2.1
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_zi blk inst r hblk hinst hdst (by rw [hop]; intro h; cases h)] at hz; cases hz
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.zeroInit_null r hr hz v' hv'
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_pin blk inst r hblk hinst hdst (fun _ _ _ h => by rw [hop] at h; cases h)] at hpin; cases hpin
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho'
        exact hinv_k.extPinned_root r hr hcan hpin o' ho'
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hv'; subst hv'
        rw [hdst_ty, hdstTy]
        refine ⟨hres_props.2.2.2.2.2.1, fun wr o' hcb' htar' t hwt => ?_⟩
        have ho_eq : o' = o := Option.some.inj (htar'.symm.trans (hres_props.2.2.2.2.2.2.2.1 wr hcb'))
        subst ho_eq
        obtain ⟨r0, hr0, hsub0⟩ := ho_sub t hwt
        have ho_live' : o' ∈ res.1.liveIds := hres_props.1.symm ▸ ho_live
        have hsome' : (res.1.heap o').isSome := (res.1.heap_dom o').mpr ho_live'
        cases hr' : res.1.heap o' with
        | none => simp [hr'] at hsome'
        | some r' => exact ⟨r', rfl, (hsurv_ty o' r0 r' hr0 hr').symm ▸ hsub0⟩
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hreg_old_ty r hr v' hv' hp hw
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at ho'
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho'
        exact hinv_k.regs_ptr_strong r hr o' ho'
    · by_cases hrd : r = dst
      · subst hrd; exact ⟨wt, hdst_ty.trans hdstTy⟩
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_weak_ty r hr cb hcb
  | @weakUpgrade blk inst dst wh cb hret hblk hinst hop hdst heval =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, hpbCur, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have ⟨hdst_lt, hdst_def, hdst_ty, hdst_can⟩ :=
      dst_canon_of_not_copy hreg hblk hinst hdst (fun s h => by rw [hop] at h; cases h)
    have hdst_nbfl : fn.slotBorrowOf dst = none :=
      slotBorrowOf_none_of_inst_ne hdst_can hdst_def hblk hinst (fun _ _ h => by rw [hop] at h; cases h)
    have hty_wu := hty.inst_ty_ok _ blk _ inst hblk hinst
    rw [hop] at hty_wu; dsimp only at hty_wu
    have hstr_dst : inst.dstTy.isStrongPtr = true := by
      rcases hty_wu.2 with ⟨T, _, hdT⟩ | ⟨_, hdT⟩ <;> rw [hdT] <;> rfl
    have hwh_lt : ∀ r, wh = .reg r → r < fn.numRegs := fun r hr =>
      (operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst wh (by rw [hop]; exact List.mem_cons_self ..))).1
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop, hdst] at hstepR8; dsimp only at hstepR8
    simp only [hstr_dst, ite_true] at hstepR8
    have hcanO : canDefineOwned linCur dst = true := by
      cases h : canDefineOwned linCur dst with | true => rfl | false => rw [h] at hstepR8; simp at hstepR8
    simp only [hcanO, ite_true, Option.some.injEq] at hstepR8; subst hstepR8
    have hm0 := canDefineOwned_mult_zero hlinCur hdst_lt hdst_can hcanO
    have ⟨hwf', hflag'⟩ := execWeakUpgrade_preserves_wf hinv_k.wf hinv_k.weak_flag cb
    have hwu_props :
        (execWeakUpgrade (tr[k]'hk_lt).heap cb).liveIds = (tr[k]'hk_lt).heap.liveIds ∧
        (execWeakUpgrade (tr[k]'hk_lt).heap cb).weakIds = (tr[k]'hk_lt).heap.weakIds ∧
        (execWeakUpgrade (tr[k]'hk_lt).heap cb).weakCB = (tr[k]'hk_lt).heap.weakCB ∧
        (∀ o, (execWeakUpgrade (tr[k]'hk_lt).heap cb).roots o =
          (tr[k]'hk_lt).heap.roots o + (if stepWeakUpgradeVal (tr[k]'hk_lt).heap cb = .ptr o then 1 else 0)) ∧
        (∀ o r', (execWeakUpgrade (tr[k]'hk_lt).heap cb).heap o = some r' →
          ∃ r, (tr[k]'hk_lt).heap.heap o = some r ∧ r'.ty = r.ty ∧ r'.slots = r.slots) ∧
        (∀ o, stepWeakUpgradeVal (tr[k]'hk_lt).heap cb = .ptr o → o ∈ (tr[k]'hk_lt).heap.liveIds) ∧
        ValHasDynTy TG (tr[k]'hk_lt).heap (stepWeakUpgradeVal (tr[k]'hk_lt).heap cb) inst.dstTy := by
      unfold execWeakUpgrade stepWeakUpgradeVal
      cases hcb : (tr[k]'hk_lt).heap.weakCB cb with
      | none =>
        refine ⟨rfl, rfl, rfl, fun _ => by simp, fun _ r' h => ⟨r', h, rfl, rfl⟩, (fun _ h => by cases h), ?_⟩
        rcases hty_wu.2 with ⟨T, _, hdT⟩ | ⟨_, hdT⟩ <;> rw [hdT] <;> trivial
      | some wr =>
        cases wr with
        | mk target wc =>
          cases target with
          | none =>
            refine ⟨rfl, rfl, rfl, fun _ => by simp, fun _ r' h => ⟨r', h, rfl, rfl⟩, (fun _ h => by cases h), ?_⟩
            rcases hty_wu.2 with ⟨T, _, hdT⟩ | ⟨_, hdT⟩ <;> rw [hdT] <;> trivial
          | some p =>
            have hcb_mem : cb ∈ (tr[k]'hk_lt).heap.weakIds := ((tr[k]'hk_lt).heap.weakCB_dom cb).mp (by simp [hcb])
            have hp_live : p ∈ (tr[k]'hk_lt).heap.liveIds :=
              SafeState.isArc_mem_liveIds ((hinv_k.wf.i3_weak_closure cb ⟨some p, wc⟩ hcb).2 p rfl)
            have hm := execAddRoot_mono_props (σ := (tr[k]'hk_lt).heap) (p := p)
            refine ⟨hm.1, hm.2.1, hm.2.2.1, fun o => ?_, hm.2.2.2.2, fun o ho => by cases ho; exact hp_live, ?_⟩
            · rw [hm.2.2.2.1 o]; by_cases hop' : o = p
              · subst hop'; simp
              · simp [hop', Ne.symm hop']
            · have hwh_dyn := evalOperand_ty_live hinv_k hwh_lt heval (fun _ h => by cases h) (fun _ h => by cases h; exact hcb_mem)
              rcases hty_wu.2 with ⟨T, hwhT, hdT⟩ | ⟨hwhT, hdT⟩
              · rw [hwhT] at hwh_dyn; rw [hdT]
                exact hwh_dyn.2 ⟨some p, wc⟩ p hcb rfl T rfl
              · rw [hdT]
                have hsome : ((tr[k]'hk_lt).heap.heap p).isSome := ((tr[k]'hk_lt).heap.heap_dom p).mpr hp_live
                cases hp_h : (tr[k]'hk_lt).heap.heap p with
                | none => simp [hp_h] at hsome
                | some rp => exact ⟨rp, hp_h⟩
    have hsurv_ty : ∀ o r r', (tr[k]'hk_lt).heap.heap o = some r → (execWeakUpgrade (tr[k]'hk_lt).heap cb).heap o = some r' → r'.ty = r.ty := by
      intro o r r' hr hr'; obtain ⟨r0, hr0, ht0, _⟩ := hwu_props.2.2.2.2.1 o r' hr'; rw [hr] at hr0; cases hr0; exact ht0
    have hreg_old_ty := regs_ty_live_of_heap_step hinv_k hwf' hsurv_ty
      (fun _ wr' _ _ hcb' htar' => ⟨wr', hwu_props.2.2.1 ▸ hcb', htar'⟩)
      (fun o ho _ => hwu_props.1 ▸ ho) (fun cb' hcb' _ => hwu_props.2.1 ▸ hcb')
    refine {
      wf := hwf'
      weak_flag := hflag'
      heap_slots_typed := heapSlotsTyped_of_surv hinv_k.heap_slots_typed hwf'
        (fun o r' hr' => let ⟨r, hr, ht0, _⟩ := hwu_props.2.2.2.2.1 o r' hr'; ⟨r, hr, ht0⟩)
        (fun o r r' s hv hr hr' hrs' => by
          obtain ⟨r0, hr0, _, hsl0⟩ := hwu_props.2.2.2.2.1 o r' hr'; rw [hr] at hr0; cases hr0; exact Or.inr (hsl0 ▸ hrs'))
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨setLin (severOnDef fn dst linCur) dst (.owned 1), hrunNext, fun r hr hrc => ?_,
        slotBorrowSound_of_setReg_nonSlotBorrow hreg hty hinv_k hsbCur hdst_nbfl rfl (fun _ _ _ j hj => ⟨j, hj⟩)
          (fun u' ru' _ hru' => let ⟨ru0, hru0, _, hsl0⟩ := hwu_props.2.2.2.2.1 u' ru' hru'; ⟨ru0, hru0, hsl0⟩),
        phiBorrowSound_of_setReg_mono hreg hblk hinst hdst hpbCur rfl rfl
          (fun w => by
            simp only [hstr_dst, ite_true]
            rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 _ 1 w]
            exact Nat.le_add_right _ _)
          (fun x hx => hwu_props.1.symm ▸ hx)
          (g_heap_edges_mono_of_eq_live hwu_props.1 hwu_props.2.2.2.2.1)⟩
      fresh_bounds := ⟨fun o ho => hinv_k.fresh_bounds.1 o (hwu_props.1 ▸ ho),
                       fun cb' hcb' => hinv_k.fresh_bounds.2 cb' (hwu_props.2.1 ▸ hcb')⟩
      regs_bounded := ⟨fun r hr o hro => ?_, fun r hr cb' hcb' => ?_⟩
      weakTys_ok := weakTys_ok_of_surv hinv_k.weakTys_ok hwf' hsurv_ty
        (fun _ wr' _ hcb' htar' => ⟨wr', hwu_props.2.2.1 ▸ hcb', htar'⟩)
      root_partition := fun o => by
        simp only [hstr_dst, ite_true]
        rw [hwu_props.2.2.2.1 o, regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 _ 1 o, hinv_k.root_partition o]
        omega
      zeroInit_null := fun r hr hz v' hv' => ?_
      extPinned_root := fun r hr hcan hpin o ho => ?_
      regs_ty_live := fun r hr v' hv' hp hw => ?_
      regs_ptr_strong := fun r hr o ho => ?_
      regs_weak_ty := fun r hr cb' hcb' => ?_
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
    · by_cases hrd : r = dst
      · subst hrd; simp [hstr_dst, setMult, setLin, LinMultMatch]
      · simp only [hstr_dst, ite_true, setMult, setLin, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false]
        exact linSound_severOnDef hlinCur dst r hr hrc
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hro
        exact hinv_k.fresh_bounds.1 o (hwu_props.2.2.2.2.2.1 o hro)
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hro
        exact hinv_k.regs_bounded.1 r hr o hro
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hcb'
        unfold stepWeakUpgradeVal at hcb'; split at hcb' <;> cases hcb'
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb'
        exact hinv_k.regs_bounded.2 r hr cb' hcb'
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_zi blk inst r hblk hinst hdst (by rw [hop]; intro h; cases h)] at hz; cases hz
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.zeroInit_null r hr hz v' hv'
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_pin blk inst r hblk hinst hdst (fun _ _ _ h => by rw [hop] at h; cases h)] at hpin; cases hpin
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.extPinned_root r hr hcan hpin o ho
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hv'; subst hv'
        rw [hdst_ty]
        have hdyn0 := hwu_props.2.2.2.2.2.2
        cases hval_eq : stepWeakUpgradeVal (tr[k]'hk_lt).heap cb with
        | null => rcases hty_wu.2 with ⟨T, _, hdT⟩ | ⟨_, hdT⟩ <;> rw [hdT] <;> trivial
        | scalar _ | weak _ => unfold stepWeakUpgradeVal at hval_eq; split at hval_eq <;> cases hval_eq
        | ptr p =>
          rw [hval_eq] at hdyn0
          have hp_live' : p ∈ (execWeakUpgrade (tr[k]'hk_lt).heap cb).liveIds := hp p hval_eq
          have hsome' : ((execWeakUpgrade (tr[k]'hk_lt).heap cb).heap p).isSome :=
            ((execWeakUpgrade (tr[k]'hk_lt).heap cb).heap_dom p).mpr hp_live'
          cases hr' : (execWeakUpgrade (tr[k]'hk_lt).heap cb).heap p with
          | none => simp [hr'] at hsome'
          | some r' =>
            rcases hty_wu.2 with ⟨T, _, hdT⟩ | ⟨_, hdT⟩
            · rw [hdT] at hdyn0 ⊢; obtain ⟨r0, hr0, hsub0⟩ := hdyn0
              exact ⟨r', hr', (hsurv_ty p r0 r' hr0 hr').symm ▸ hsub0⟩
            · rw [hdT]; exact ⟨r', hr'⟩
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hreg_old_ty r hr v' hv' hp hw
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_ty]; exact hstr_dst
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.regs_ptr_strong r hr o ho
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hcb'
        unfold stepWeakUpgradeVal at hcb'; split at hcb' <;> cases hcb'
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb'
        exact hinv_k.regs_weak_ty r hr cb' hcb'
  | @weakRelease blk inst wh cb hret hblk hinst hop _ =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, hpbCur, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop] at hstepR8; simp only [Option.some.injEq] at hstepR8; subst hstepR8
    have ⟨hwf', hflag'⟩ := execWeakRelease_preserves_wf hinv_k.wf hinv_k.weak_flag cb
    have hwr_props :
        (execWeakRelease (tr[k]'hk_lt).heap cb).liveIds = (tr[k]'hk_lt).heap.liveIds ∧
        (execWeakRelease (tr[k]'hk_lt).heap cb).roots = (tr[k]'hk_lt).heap.roots ∧
        (∀ cb' ∈ (execWeakRelease (tr[k]'hk_lt).heap cb).weakIds, cb' ∈ (tr[k]'hk_lt).heap.weakIds) ∧
        (∀ cb' wr' o, (execWeakRelease (tr[k]'hk_lt).heap cb).weakCB cb' = some wr' → wr'.target = some o →
          ∃ wr, (tr[k]'hk_lt).heap.weakCB cb' = some wr ∧ wr.target = some o) ∧
        (∀ o r', (execWeakRelease (tr[k]'hk_lt).heap cb).heap o = some r' →
          ∃ r, (tr[k]'hk_lt).heap.heap o = some r ∧ r'.ty = r.ty ∧ r'.slots = r.slots) := by
      suffices ∀ (res : SafeState), res = execWeakRelease (tr[k]'hk_lt).heap cb →
          res.liveIds = (tr[k]'hk_lt).heap.liveIds ∧
          res.roots = (tr[k]'hk_lt).heap.roots ∧
          (∀ cb' ∈ res.weakIds, cb' ∈ (tr[k]'hk_lt).heap.weakIds) ∧
          (∀ cb' wr' o, res.weakCB cb' = some wr' → wr'.target = some o →
            ∃ wr, (tr[k]'hk_lt).heap.weakCB cb' = some wr ∧ wr.target = some o) ∧
          (∀ o r', res.heap o = some r' →
            ∃ r, (tr[k]'hk_lt).heap.heap o = some r ∧ r'.ty = r.ty ∧ r'.slots = r.slots) from
        this _ rfl
      intro res hres
      unfold execWeakRelease at hres
      split at hres
      · subst hres
        exact ⟨rfl, rfl, fun _ h => h, fun _ wr' _ h1 h2 => ⟨wr', h1, h2⟩, fun _ r' h => ⟨r', h, rfl, rfl⟩⟩
      · next wr hwr =>
        by_cases hgt : wr.weakCount > 1
        · simp only [hgt, ite_true] at hres; subst hres
          refine ⟨rfl, rfl, fun _ h => h, fun cb' wr' o hcb' htar' => ?_, fun _ r' h => ⟨r', h, rfl, rfl⟩⟩
          by_cases hcc : cb' = cb
          · subst hcc; simp only [ite_true, Option.some.injEq] at hcb'; subst hcb'; exact ⟨wr, hwr, htar'⟩
          · simp only [hcc, ite_false] at hcb'; exact ⟨wr', hcb', htar'⟩
        · simp only [hgt, ite_false] at hres; subst hres
          refine ⟨by cases wr.target <;> rfl, by cases wr.target <;> rfl,
                  fun cb' hcb' => (List.mem_filter.mp hcb').1, fun cb' wr' o hcb' htar' => ?_, fun o r' hr' => ?_⟩
          · by_cases hcc : cb' = cb
            · simp [hcc] at hcb'
            · simp only [hcc, ite_false] at hcb'; exact ⟨wr', hcb', htar'⟩
          · cases htar : wr.target with
            | none => rw [htar] at hr'; exact ⟨r', hr', rfl, rfl⟩
            | some p =>
              rw [htar] at hr'; simp only [SafeState.updateObj] at hr'
              by_cases hop' : o = p
              · subst hop'; simp only [ite_true, Option.map_eq_some_iff] at hr'
                obtain ⟨r0, hr0, rfl⟩ := hr'; exact ⟨r0, hr0, rfl, rfl⟩
              · simp only [hop', ite_false] at hr'; exact ⟨r', hr', rfl, rfl⟩
    have hsurv_ty : ∀ o r r', (tr[k]'hk_lt).heap.heap o = some r → (execWeakRelease (tr[k]'hk_lt).heap cb).heap o = some r' → r'.ty = r.ty := by
      intro o r r' hr hr'; obtain ⟨r0, hr0, ht0, _⟩ := hwr_props.2.2.2.2 o r' hr'; rw [hr] at hr0; cases hr0; exact ht0
    refine {
      wf := hwf'
      weak_flag := hflag'
      heap_slots_typed := heapSlotsTyped_of_surv hinv_k.heap_slots_typed hwf'
        (fun o r' hr' => let ⟨r, hr, ht0, _⟩ := hwr_props.2.2.2.2 o r' hr'; ⟨r, hr, ht0⟩)
        (fun o r r' s hv hr hr' hrs' => by
          obtain ⟨r0, hr0, _, hsl0⟩ := hwr_props.2.2.2.2 o r' hr'; rw [hr] at hr0; cases hr0; exact Or.inr (hsl0 ▸ hrs'))
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨linCur, hrunNext, hlinCur,
        slotBorrowSound_of_same_regs_surv_slots hreg hty hinv_k hsbCur rfl (fun _ _ _ j hj => ⟨j, hj⟩)
          (fun u' ru' _ hru' => let ⟨ru0, hru0, _, hsl0⟩ := hwr_props.2.2.2.2 u' ru' hru'; ⟨ru0, hru0, hsl0⟩),
        phiBorrowSound_of_mono_step hpbCur rfl (fun _ _ _ _ => ⟨rfl, id⟩)
          (fun _ => Nat.le_refl _)
          (fun x hx => hwr_props.1.symm ▸ hx)
          (g_heap_edges_mono_of_eq_live hwr_props.1 hwr_props.2.2.2.2)⟩
      fresh_bounds := ⟨fun o ho => hinv_k.fresh_bounds.1 o (hwr_props.1 ▸ ho),
                       fun cb' hcb' => hinv_k.fresh_bounds.2 cb' (hwr_props.2.2.1 cb' hcb')⟩
      regs_bounded := hinv_k.regs_bounded
      weakTys_ok := weakTys_ok_of_surv hinv_k.weakTys_ok hwf' hsurv_ty hwr_props.2.2.2.1
      root_partition := fun o => by rw [hwr_props.2.1]; exact hinv_k.root_partition o
      zeroInit_null := hinv_k.zeroInit_null
      extPinned_root := hinv_k.extPinned_root
      regs_ty_live := regs_ty_live_of_heap_step hinv_k hwf' hsurv_ty
        (fun cb' wr' o _ hcb' htar' => hwr_props.2.2.2.1 cb' wr' o hcb' htar')
        (fun o ho _ => hwr_props.1 ▸ ho) (fun cb' hcb' _ => hwr_props.2.2.1 cb' hcb')
      regs_ptr_strong := hinv_k.regs_ptr_strong
      regs_weak_ty := hinv_k.regs_weak_ty
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
  | @scalarOp blk inst dst bop lhs rhs a b hret hblk hinst hop hdst _ _ =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, hpbCur, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have ⟨hdst_lt, hdst_def, hdst_ty, hdst_can⟩ :=
      dst_canon_of_not_copy hreg hblk hinst hdst (fun s h => by rw [hop] at h; cases h)
    have hdst_nbfl : fn.slotBorrowOf dst = none :=
      slotBorrowOf_none_of_inst_ne hdst_can hdst_def hblk hinst (fun _ _ h => by rw [hop] at h; cases h)
    have hty_s := hty.inst_ty_ok _ blk _ inst hblk hinst
    rw [hop] at hty_s; dsimp only at hty_s
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop, hdst] at hstepR8; dsimp only at hstepR8
    have hcanN : canDefineNonOwned linCur dst = true := by
      cases h : canDefineNonOwned linCur dst with | true => rfl | false => rw [h] at hstepR8; simp at hstepR8
    simp only [hcanN, ite_true, Option.some.injEq] at hstepR8; subst hstepR8
    have hm0 := canDefineNonOwned_mult_zero hlinCur hdst_lt hdst_can hcanN
    refine {
      wf := hinv_k.wf
      weak_flag := hinv_k.weak_flag
      heap_slots_typed := hinv_k.heap_slots_typed
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨setLin (severOnDef fn dst linCur) dst .uninit, hrunNext, fun r hr hrc => ?_,
        slotBorrowSound_of_setReg_nonSlotBorrow hreg hty hinv_k hsbCur hdst_nbfl rfl (fun _ _ _ j hj => ⟨j, hj⟩)
          (fun _ ru' _ h => ⟨ru', h, rfl⟩),
        phiBorrowSound_of_setReg_mono hreg hblk hinst hdst hpbCur rfl rfl
          (fun w => by
            rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 (.scalar (bop.eval a b)) 0 w]; simp)
          (fun _ h => h) (fun _ h => h)⟩
      fresh_bounds := hinv_k.fresh_bounds
      regs_bounded := ⟨fun r hr o hro => ?_, fun r hr cb hcb => ?_⟩
      weakTys_ok := hinv_k.weakTys_ok
      root_partition := fun o => by
        rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 (.scalar (bop.eval a b)) 0 o]
        simp [hinv_k.root_partition o]
      zeroInit_null := fun r hr hz v' hv' => ?_
      extPinned_root := fun r hr hcan hpin o ho => ?_
      regs_ty_live := fun r hr v' hv' hp hw => ?_
      regs_ptr_strong := fun r hr o ho => ?_
      regs_weak_ty := fun r hr cb hcb => ?_
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
    · by_cases hrd : r = dst
      · subst hrd; simp [setMult, setLin, LinMultMatch]
      · simp only [setMult, setLin, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false]
        exact linSound_severOnDef hlinCur dst r hr hrc
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at hro
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hro
        exact hinv_k.regs_bounded.1 r hr o hro
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_bounded.2 r hr cb hcb
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_zi blk inst r hblk hinst hdst (by rw [hop]; intro h; cases h)] at hz; cases hz
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.zeroInit_null r hr hz v' hv'
    · by_cases hrd : r = dst
      · subst hrd; rw [hdst_not_pin blk inst r hblk hinst hdst (fun _ _ _ h => by rw [hop] at h; cases h)] at hpin; cases hpin
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.extPinned_root r hr hcan hpin o ho
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hv'; subst hv'
        rw [hdst_ty, hty_s.2.2.2]; trivial
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.regs_ty_live r hr v' hv' hp hw
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at ho
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.regs_ptr_strong r hr o ho
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_weak_ty r hr cb hcb
  | @zeroInit blk inst dst hret hblk hinst hop hdst =>
    obtain ⟨hilt, linCur, linNext, _, hrunNext, hlinCur, hsbCur, hpbCur, hstepR8, huses⟩ :=
      step_inst_r8_extract hr8 hinv_k hblk hinst
    have ⟨hdst_lt, hdst_def, hdst_ty, hdst_can⟩ :=
      dst_canon_of_not_copy hreg hblk hinst hdst (fun s h => by rw [hop] at h; cases h)
    have hdst_nbfl : fn.slotBorrowOf dst = none :=
      slotBorrowOf_none_of_inst_ne hdst_can hdst_def hblk hinst (fun _ _ h => by rw [hop] at h; cases h)
    have hty_z := hty.inst_ty_ok _ blk _ inst hblk hinst
    rw [hop] at hty_z; dsimp only at hty_z
    have hall_u : (CoreFunction.instOperands inst.op).all (checkR8UseOp fn linCur) = true := List.all_eq_true.mpr huses
    unfold stepR8Inst at hstepR8
    rw [hall_u] at hstepR8; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hstepR8
    rw [hop, hdst] at hstepR8; dsimp only at hstepR8
    have hcanN : canDefineNonOwned linCur dst = true := by
      cases h : canDefineNonOwned linCur dst with | true => rfl | false => rw [h] at hstepR8; simp at hstepR8
    simp only [hcanN, ite_true, Option.some.injEq] at hstepR8; subst hstepR8
    have hm0 := canDefineNonOwned_mult_zero hlinCur hdst_lt hdst_can hcanN
    refine {
      wf := hinv_k.wf
      weak_flag := hinv_k.weak_flag
      heap_slots_typed := hinv_k.heap_slots_typed
      pc_valid := ⟨blk, hblk, hilt⟩
      lin_sound := ⟨setLin (severOnDef fn dst linCur) dst .uninit, hrunNext, fun r hr hrc => ?_,
        slotBorrowSound_of_setReg_nonSlotBorrow hreg hty hinv_k hsbCur hdst_nbfl rfl (fun _ _ _ j hj => ⟨j, hj⟩)
          (fun _ ru' _ h => ⟨ru', h, rfl⟩),
        phiBorrowSound_of_setReg_mono hreg hblk hinst hdst hpbCur rfl rfl
          (fun w => by
            rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 .null 0 w]; simp)
          (fun _ h => h) (fun _ h => h)⟩
      fresh_bounds := hinv_k.fresh_bounds
      regs_bounded := ⟨fun r hr o hro => ?_, fun r hr cb hcb => ?_⟩
      weakTys_ok := hinv_k.weakTys_ok
      root_partition := fun o => by
        rw [regRootCount_setReg_zeroMult fn _ _ hdst_lt hdst_can hm0 .null 0 o]
        simp [hinv_k.root_partition o]
      zeroInit_null := fun r hr hz v' hv' => ?_
      extPinned_root := fun r hr hcan hpin o ho => ?_
      regs_ty_live := fun r hr v' hv' hp hw => ?_
      regs_ptr_strong := fun r hr o ho => ?_
      regs_weak_ty := fun r hr cb hcb => ?_
      ret_ty_ok := fun rv0 hrv0 _ _ => by rw [hret] at hrv0; cases hrv0
    }
    · by_cases hrd : r = dst
      · subst hrd; simp [setMult, setLin, LinMultMatch]
      · simp only [setMult, setLin, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false]
        exact linSound_severOnDef hlinCur dst r hr hrc
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at hro
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hro
        exact hinv_k.regs_bounded.1 r hr o hro
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_bounded.2 r hr cb hcb
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hv'; exact hv'.symm
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.zeroInit_null r hr hz v' hv'
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at ho
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.extPinned_root r hr hcan hpin o ho
    · by_cases hrd : r = dst
      · subst hrd; simp only [setReg, beq_self_eq_true, ite_true, Option.some.injEq] at hv'; subst hv'
        rw [hdst_ty]
        rcases hty_z.2 with h1 | ⟨_, h2⟩ | h3 <;> first | (rw [h1]; trivial) | (rw [h2]; trivial) | (rw [h3]; trivial)
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hv'
        exact hinv_k.regs_ty_live r hr v' hv' hp hw
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at ho
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at ho
        exact hinv_k.regs_ptr_strong r hr o ho
    · by_cases hrd : r = dst
      · subst hrd; simp [setReg] at hcb
      · simp only [setReg, beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ite_false] at hcb
        exact hinv_k.regs_weak_ty r hr cb hcb
  | @call blk inst fid args abi argVals heap' rv wT' nO' nW' hret hblk hinst hop hargsLen hargsEval hor =>
    exact step_call_frameInv hdom hreg hty hr8 horacle horacle_extra ht hinitB hinitI hk_lt hinv_k
      hret hblk hinst hop hargsLen hargsEval hor
  | @jump blk targetBlk target args regs' m' hret hblk hend hterm htarget happly =>
    obtain ⟨tblk0, htb0, _, hsub_j⟩ := hty.term_jump_ty _ blk target args hblk hterm
    rw [htarget] at htb0; cases htb0
    exact step_branch_frameInv hdom hreg hty hr8 horacle ht hinitB hinitI hk_lt hinv_prefix hblk hend
      (by rw [hterm]; exact List.mem_cons_self ..) htarget
      (fun a ha => hty.term_ops_dom _ blk hblk a (by rw [hterm]; exact ha))
      hsub_j happly
  | @condBranch blk targetBlk cond n tT fT tA fA regs' m' hret hblk hend hterm _ htarget happly =>
    obtain ⟨_, ⟨tblkT, htbT, _, hsubT⟩, ⟨tblkF, htbF, _, hsubF⟩⟩ :=
      hty.term_cond_ty _ blk cond tT tA fT fA hblk hterm
    by_cases hn : n ≠ 0
    · simp only [eq_true hn, ite_true] at htarget happly ⊢
      rw [htarget] at htbT; cases htbT
      exact step_branch_frameInv hdom hreg hty hr8 horacle ht hinitB hinitI hk_lt hinv_prefix hblk hend
        (by rw [hterm]; exact List.mem_cons_self ..) htarget
        (fun a ha => hty.term_ops_dom _ blk hblk a (by rw [hterm]; exact List.mem_cons_of_mem _ (List.mem_append_left fA ha)))
        hsubT happly
    · simp only [hn, ite_false] at htarget happly ⊢
      rw [htarget] at htbF; cases htbF
      exact step_branch_frameInv hdom hreg hty hr8 horacle ht hinitB hinitI hk_lt hinv_prefix hblk hend
        (by rw [hterm]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) htarget
        (fun a ha => hty.term_ops_dom _ blk hblk a (by rw [hterm]; exact List.mem_cons_of_mem _ (List.mem_append_right tA ha)))
        hsubF happly
  | @ret blk val rv _ hblk _ hterm heval =>
    have hsub := hty.term_ret_ty _ blk val hblk hterm
    have hval_lt : ∀ r, val = .reg r → r < fn.numRegs := fun r hr =>
      (operandDominatesTerm_to_regDomLoc hreg hblk (hr ▸ hty.term_ops_dom _ blk hblk val (by rw [hterm]; exact List.mem_cons_self ..))).1
    exact { hinv_k with
      ret_ty_ok := fun rv' hrv' hp hw => by
        simp only [Option.some.injEq] at hrv'; subst hrv'
        exact valHasDynTy_sub (evalOperand_ty_live hinv_k hval_lt heval hp hw) hsub }
  | minorGC U _ =>
    exact step_gc_frameInv hinv_k (theorem_2_collectRound_sound U hinv_k.wf false (fun _ => False)).toMulti
  | majorGC U _ =>
    exact step_gc_frameInv hinv_k (theorem_2_majorGC_sound U hinv_k.wf)

/-! ### 8.3 Headline Theorem 1 (`theorem_1_checker_soundness_trace`) & Major-GC Completeness Corollaries -/

/-- **Headline Theorem 1 (Static Core-IR Checker Soundness & `WF` Preservation)**:
    For ANY Core-IR function `fn` accepted by `checkFunction TG FS fn = true` (modeling `LowVerifier`
    R1–R8), under the explicit Tier-2 TCB assumptions (`StrongSlotsTyped`, `CallOracleSound`,
    `CallOracleExtra`, `InitFrameInv`), EVERY reachable execution state `tr[k]` — under EITHER
    checked barrier elision (`elideMode = true`) OR conservative forced barriers (`elideMode = false`) —
    preserves the full frame invariant `FrameInv`, global safe-point heap well-formedness `WF TG σ`
    (including `(I1)` ARC accounting, `(I3)` heap/weak closure, `(I4)` witness disjointness, `(I5)`
    conservative DFVS, and `(I6)` closed-world type-graph soundness), and `WeakFlagFwd`. -/
theorem theorem_1_checker_soundness_trace {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hchk : checkFunction TG FS fn = true)
    (hstrong_slots : StrongSlotsTyped TG FS)
    (horacle : CallOracleSound TG FS oracle)
    (horacle_extra : CallOracleExtra TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinit : InitFrameInv TG FS fn (tr[0]'(ht.nonempty))) :
    ∀ k (hk : k < tr.length),
      FrameInv TG FS fn tr[k] ∧ WF TG tr[k].heap ∧ WeakFlagFwd tr[k].heap := by
  have hall : ∀ n m (hm : m ≤ n) (hk : m < tr.length), FrameInv TG FS fn tr[m] := by
    intro n
    induction n with
    | zero =>
      intro m hm hk
      have hm0 : m = 0 := Nat.le_zero.mp hm
      subst hm0
      exact initFrameInv_to_frameInv hchk hinit
    | succ j ih =>
      intro m hm hk
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · exact theorem_1_checker_soundness_step hchk hstrong_slots horacle horacle_extra ht hinit hk
          (fun r hr => ih r hr (Nat.lt_of_le_of_lt hr (Nat.lt_of_succ_lt hk)))
      · exact ih m (Nat.le_of_lt_succ hlt) hk
  intro k hk
  have hi := hall k k (Nat.le_refl k) hk
  exact ⟨hi, hi.wf, hi.weak_flag⟩

/-- **Barrier-Elimination Premise Discharge Corollary (`theorem_1_elide_sites_satisfy_barrier_elimination`)**:
    At EVERY reachable state `tr[k]` of a checked Core-IR function executing an `.elide w` `FieldStore`
    on a non-null receiver `u` and value `yv`, the concrete heap state `tr[k].heap` satisfies
    `BarrierElimination.lean`'s exact semantic precondition `AcyclicWitnessEvidence TG tr[k].heap u slot yv.toHeapVal`
    (covering `LeafVal`, subtype-quantified `DiffScc`, `FreshDisjoint`, `UniqueOwnedDisjoint`, and all 4
    `MayNotAliasEvidence` rules) AND E4 receiver anchoring (`tr[k].heap.roots u ≥ 1`). -/
theorem theorem_1_elide_sites_satisfy_barrier_elimination {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hchk : checkFunction TG FS fn = true)
    (hstrong_slots : StrongSlotsTyped TG FS)
    (horacle : CallOracleSound TG FS oracle)
    (horacle_extra : CallOracleExtra TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinit : InitFrameInv TG FS fn (tr[0]'(ht.nonempty)))
    {k : Nat} (hk : k < tr.length)
    {blk : Block} {inst : Inst} {recv val : Operand} {slot : SlotId} {mode : StoreMode}
    {w : AcyclicStoreWitness} {u : ObjId} {yv : CoreVal}
    (hblk : fn.blocks[tr[k].blk]? = some blk)
    (hinst : blk.insts[tr[k].idx]? = some inst)
    (hop : inst.op = .fieldStore recv slot val mode (.elide w))
    (hrecv : evalOperand tr[k].regs recv = some (.ptr u))
    (hval : evalOperand tr[k].regs val = some yv) :
    AcyclicWitnessEvidence TG tr[k].heap u slot yv.toHeapVal ∧
    SafeState.Reach_heap TG tr[k].heap u := by
  have htrace := theorem_1_checker_soundness_trace hchk hstrong_slots horacle horacle_extra ht hinit
  have hinv_prefix : ∀ j (hj : j ≤ k), FrameInv TG FS fn (tr[j]'(Nat.lt_of_le_of_lt hj hk)) :=
    fun j hj => (htrace j (Nat.lt_of_le_of_lt hj hk)).1
  have hinv_k := hinv_prefix k (Nat.le_refl k)
  unfold checkFunction at hchk
  simp only [Bool.and_eq_true] at hchk
  have hdom := checkDominators_sound hchk.1.1.1
  have hreg := checkRegDefs_sound hchk.1.1.2
  have hty := checkTypingAndSSA_valid hchk.1.2
  have hr8 := checkR8AndWitnesses_valid hchk.2
  obtain ⟨_, linCur, _, hrunCur, _, hlinCur, hsbCur, hpbCur, _, huses⟩ := step_inst_r8_extract hr8 hinv_k hblk hinst
  have huse_recv : checkR8UseOp fn linCur recv = true := huses recv (by rw [hop]; exact List.mem_cons_self ..)
  have huse_val : checkR8UseOp fn linCur val = true := huses val (by rw [hop]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hwit := hr8.elide_witness_ok _ blk _ inst linCur recv slot val mode w hblk hinst hrunCur hop
  have hev := checked_witness_implies_acyclicEvidence hdom hreg hty horacle ht hinit hk hinv_prefix
    hlinCur hsbCur hpbCur hblk hinst hop hrecv hval huse_recv huse_val hwit
  have hrecv_dom : ∀ r, recv = .reg r → RegDomLoc fn r ⟨tr[k].blk, tr[k].idx⟩ := fun r hr =>
    operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst recv (by rw [hop]; exact List.mem_cons_self ..))
  have hreach := (checkR8UseOp_implies_reach hdom hreg hty horacle ht hinit.pc_entry.1 hinit.pc_entry.2.1
    hk hinv_prefix hlinCur hsbCur hpbCur hrecv_dom huse_recv hrecv).1
  exact ⟨hev, hreach⟩

/-- **Headline Corollary — End-to-End Cycle-Collection Completeness on Checked Core-IR Programs
    (`theorem_1_checked_majorGC_complete`)**:
    For ANY reachable safe-point state `tr[k]` of a checked Core-IR function (with checked barrier
    elision `em = true` OR forced barriers `em = false`) and ANY admissible survivor operator
    `U : SurvivorOperator TG` (covering Base SSCC and Major-GC DFS-FVS uniformly):
    1. Naive full-drain `MajorGC_U(σ)` produces `σ*` satisfying `WF TG σ*`, **complete reclamation
       `U(σ*) = ∅`** (`∀ o, ¬ Unreachable TG σ* o`), and exact surviving ARC set
       `V_arc(σ*) = Reach(σ*) ∩ V_arc(σ*)`;
    2. 2-Tier Dirty-Seed CSR `MajorGC_CSR,U(σ)` produces `σ*_csr` satisfying `WF TG σ*_csr`,
       **`U(σ*_csr) = ∅`**, exact live-set equivalence with `σ*`, and `verifyFullRescanGammaCount = 0`! -/
theorem theorem_1_checked_majorGC_complete {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (U : SurvivorOperator TG)
    (hchk : checkFunction TG FS fn = true)
    (hstrong_slots : StrongSlotsTyped TG FS)
    (horacle : CallOracleSound TG FS oracle)
    (horacle_extra : CallOracleExtra TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinit : InitFrameInv TG FS fn (tr[0]'(ht.nonempty)))
    {k : Nat} (hk : k < tr.length) :
    let σ := tr[k].heap
    let σ_star := (majorGC TG U σ).1
    let σ_csr := (dirtySeedMajorGC TG U σ).1
    WF TG σ_star ∧
    (∀ o, ¬ SafeState.Unreachable TG σ_star o) ∧
    (∀ o, σ_star.isArc o = true ↔ SafeState.Reach_heap TG σ_star o ∧ σ_star.isArc o = true) ∧
    WF TG σ_csr ∧
    (∀ o, ¬ SafeState.Unreachable TG σ_csr o) ∧
    (∀ o, o ∈ σ_csr.liveIds ↔ o ∈ σ_star.liveIds) ∧
    verifyFullRescanGammaCount TG σ_csr = 0 := by
  have hwf := (theorem_1_checker_soundness_trace hchk hstrong_slots horacle horacle_extra ht hinit k hk).2.1
  have h3a := theorem_3A_majorGC_complete U hwf
  have h3c := theorem_3C_dirtySeedMajorGC_refinement U hwf
  have hver := theorem_3C_verify_full_rescan_zero U hwf
  exact ⟨h3a.1, h3a.2.1, h3a.2.2, h3c.1, h3c.2.1, h3c.2.2.1, hver⟩

/-- Explicit Uniform Instantiation of `theorem_1_checked_majorGC_complete` for **Base SSCC**. -/
theorem theorem_1_checked_majorGC_base_sscc {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hchk : checkFunction TG FS fn = true)
    (hstrong_slots : StrongSlotsTyped TG FS)
    (horacle : CallOracleSound TG FS oracle)
    (horacle_extra : CallOracleExtra TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinit : InitFrameInv TG FS fn (tr[0]'(ht.nonempty)))
    {k : Nat} (hk : k < tr.length) :
    let U := baseSurvivorOp TG
    WF TG (majorGC TG U tr[k].heap).1 ∧
    (∀ o, ¬ SafeState.Unreachable TG (majorGC TG U tr[k].heap).1 o) ∧
    WF TG (dirtySeedMajorGC TG U tr[k].heap).1 ∧
    (∀ o, ¬ SafeState.Unreachable TG (dirtySeedMajorGC TG U tr[k].heap).1 o) ∧
    verifyFullRescanGammaCount TG (dirtySeedMajorGC TG U tr[k].heap).1 = 0 := by
  have h := theorem_1_checked_majorGC_complete (baseSurvivorOp TG) hchk hstrong_slots horacle horacle_extra ht hinit hk
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Explicit Uniform Instantiation of `theorem_1_checked_majorGC_complete` for **Major-GC DFS-FVS**. -/
theorem theorem_1_checked_majorGC_dfs_fvs {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (dfsOracle : DfsFvsOracle)
    (hchk : checkFunction TG FS fn = true)
    (hstrong_slots : StrongSlotsTyped TG FS)
    (horacle : CallOracleSound TG FS oracle)
    (horacle_extra : CallOracleExtra TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinit : InitFrameInv TG FS fn (tr[0]'(ht.nonempty)))
    {k : Nat} (hk : k < tr.length) :
    let U := dfsFvsSurvivorOp TG dfsOracle
    WF TG (majorGC TG U tr[k].heap).1 ∧
    (∀ o, ¬ SafeState.Unreachable TG (majorGC TG U tr[k].heap).1 o) ∧
    WF TG (dirtySeedMajorGC TG U tr[k].heap).1 ∧
    (∀ o, ¬ SafeState.Unreachable TG (dirtySeedMajorGC TG U tr[k].heap).1 o) ∧
    verifyFullRescanGammaCount TG (dirtySeedMajorGC TG U tr[k].heap).1 = 0 := by
  have h := theorem_1_checked_majorGC_complete (dfsFvsSurvivorOp TG dfsOracle) hchk hstrong_slots horacle horacle_extra ht hinit hk
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

end Theorem1MainSoundness

end SSCC.CoreIR
