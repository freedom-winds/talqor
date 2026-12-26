import SSCC.VerifierSoundness

/-!
# SSCC.FreshSubsumption — `Fresh ⊑ UniqueOwned` Common Safety Lemma & Core-IR Certificate Translation

Addresses Audit P1·06 (p. 12): formally factors the shared DFVS safety proof of `FreshDisjoint`
and `UniqueOwnedDisjoint` through a single common lemma (`deg_heap_zero_and_non_self_preserves_dfvs`)
and lattice monotonicity (`Fresh ⊑ UniqueOwned` via `gammaO_val_mono`), and establishes the exact
executable checker-level certificate translation theorem in `SSCC.CoreIR`.

## Principal Machine-Checked Results (zero `sorry`, zero custom axioms)
1. **Shared Semantic Safety Lemma & Lattice Subsumption (`SSCC`)**:
   - `fresh_le_uniqueOwned` and `gammaO_val_fresh_implies_uniqueOwned`: `Fresh ⊑ UniqueOwned`
     transfers value concretization monotonically via `gammaO_val_mono`.
   - `deg_heap_zero_and_non_self_preserves_dfvs`: any strong store `(u, s, v)` where
     `inDeg (σ.G_heap TG) u = 0` and `u ≠ v` falsifies Theorem 2.1a's `(C2)` and preserves
     `IsDFVS (addEdge (σ.G_heap TG) ⟨u, s, v⟩) σ.witnesses`.
   - `uniqueOwnedDisjoint_from_common_lemma` & `freshDisjoint_from_common_lemma_via_subsumption`:
     both `UniqueOwnedDisjoint` and `FreshDisjoint` derive directly from the common lemma, with
     `FreshDisjoint` reducing to `UniqueOwnedDisjoint` via `gammaO_val_mono`.
2. **Core-IR Executable Checker Certificate Translation (`SSCC.CoreIR`)**:
   - `instMayEscape_antitone_allowWriteInPlace` and `valueUnescapedBetween_mono_allowWriteInPlace`:
     non-escape with `allowWriteInPlace = false` (R4) unconditionally implies non-escape with
     `allowWriteInPlace = true` (R5).
   - `checkAcyclicWitness_fresh_to_uniqueOwned`: in `CoreIR.lean`, whenever `checkAcyclicWitness`
     accepts `.freshDisjoint allocSite nonAlias`, it **unconditionally** accepts
     `.uniqueOwnedDisjoint nonAlias` across all four `MayNotAliasReason` rules
     (`nullOrDisjointTypes`, `receiverFreshAfterValue`, `valueFreshAfterReceiver`,
     `uniqueReceiverDistinctOwner`).
   - `checkFunction_rewriteFreshToUnique`, `coreStep_rewriteFreshToUnique_iff`,
     `coreTrace_rewriteFreshToUnique_iff`, and `theorem_rewriteFreshToUnique_sound_and_complete`:
     rewriting every `.freshDisjoint` witness in a `CoreFunction` to `.uniqueOwnedDisjoint`
     preserves `checkFunction = true`, preserves exact small-step operational traces, and preserves
     full `WF` / `IsDFVS` / `MajorGC` completeness.
3. **Strictness Separation (`UniqueOwnedDisjoint ⊄ FreshDisjoint` in `CoreIR.lean`)**:
   - Concrete `by decide` witnesses proving `.uniqueOwnedDisjoint` strictly generalizes
     `.freshDisjoint` on both (i) in-place-mutated fresh receivers (`allowWriteInPlace = true` vs.
     `false`) and (ii) `MoveUnique` parameters.
   - *(Note on Rust `LowVerifier` vs. `CoreIR.lean` boundary)*: see
     `docs/research/2026-12-23-phase-a-fix-1/p16_fresh_subsumption_and_sites.md` for the exact
     Tier-3 comparison, including Rust `low.rs:3790-3842`'s `is_self_fill` branch on fill-result
     sites where R4 accepts a fill-result receiver that R5 rejects.

Kernel-verified using only standard Lean 4 core logic (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace SSCC

/-! ## 1. Common Safety Lemma (`deg⁻_heap(u) = 0 ∧ u ≠ v`) & `Fresh ⊑ UniqueOwned` Subsumption -/

section SharedSemanticLemma

/-- Lattice ordering `Fresh ⊑ UniqueOwned` in `O_bot`. -/
theorem fresh_le_uniqueOwned : OwnershipState.fresh.le .uniqueOwned := trivial

/-- Monotonicity specialization: `gammaO_val ... .fresh` implies `gammaO_val ... .uniqueOwned`
    directly via `gammaO_val_mono`. -/
theorem gammaO_val_fresh_implies_uniqueOwned {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {v : Val} (hfresh : gammaO_val TG σ v .fresh) :
    gammaO_val TG σ v .uniqueOwned :=
  gammaO_val_mono hwf fresh_le_uniqueOwned hfresh

/-- Usable-state monotonicity specialization: `gammaO ... .fresh` implies `gammaO ... .uniqueOwned`. -/
theorem gammaO_fresh_implies_uniqueOwned {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {v : Val} (hfresh : gammaO TG σ v .fresh) :
    gammaO TG σ v .uniqueOwned :=
  gammaO_mono hwf fresh_le_uniqueOwned (by decide) hfresh

/-- Helper: `deg⁻_heap(u) = 0 ∧ u ≠ v` directly negates necessary condition `(C2)` of
    Theorem 2.1a (`u = v ∨ inDeg (G_heap σ) u ≥ 1`). -/
theorem deg_heap_zero_and_non_self_falsifies_C2 {TG : TypeGraph} {σ : SafeState}
    {u v : ObjId} (hin0 : inDeg (σ.G_heap TG) u = 0) (hne : u ≠ v) :
    ¬ (u = v ∨ inDeg (σ.G_heap TG) u ≥ 1) := by
  rintro (rfl | hpos)
  · exact hne rfl
  · omega

/-- **Extracted Common Safety Lemma (`deg_heap_zero_and_non_self_preserves_dfvs`)**:
    In any well-formed safe-point state `σ` (`WF TG σ`), adding a type-compatible strong heap edge
    `(u, s, v)` from a receiver `u` with zero heap in-degree (`inDeg (σ.G_heap TG) u = 0`) to a
    distinct live target `v` (`u ≠ v`) directly falsifies Theorem 2.1a's necessary condition `(C2)`
    and preserves `IsDFVS (addEdge (σ.G_heap TG) ⟨u, s, v⟩) σ.witnesses` without inserting `u` into
    `σ.witnesses`. -/
theorem deg_heap_zero_and_non_self_preserves_dfvs {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {u v : ObjId} {ru rv : ObjRecord} {s : SlotId}
    (hu : σ.heap u = some ru) (hv : σ.heap v = some rv)
    (hcompat : StoreTypeCompat TG σ u (Val.ptr v))
    (hin0 : inDeg (σ.G_heap TG) u = 0) (hne : u ≠ v) :
    let hu_mem : u ∈ (σ.G_heap TG).verts := (σ.heap_dom u).mp (by simp [hu])
    let hv_mem : v ∈ (σ.G_heap TG).verts := (σ.heap_dom v).mp (by simp [hv])
    ¬ (u = v ∨ inDeg (σ.G_heap TG) u ≥ 1) ∧
    IsDFVS (addEdge (σ.G_heap TG) ⟨u, s, v⟩ hu_mem hv_mem) σ.witnesses := by
  intro hu_mem hv_mem
  have hnotC2 : ¬ (u = v ∨ inDeg (σ.G_heap TG) u ≥ 1) :=
    deg_heap_zero_and_non_self_falsifies_C2 hin0 hne
  refine ⟨hnotC2, ?_⟩
  let tyOf : ObjId → TypeId := fun o => match σ.heap o with | some r => r.ty | none => TG.vTop
  have hsound0 : TypeGraphSound TG (σ.G_heap TG) tyOf := hwf.toTypeGraphSound
  have hsound' : TypeGraphSound TG (addEdge (σ.G_heap TG) ⟨u, s, v⟩ hu_mem hv_mem) tyOf := by
    constructor
    · intro e he hprim
      cases mem_addEdge_edges.mp he with
      | inl heq =>
        subst heq
        simp only [tyOf, hu, hv] at hprim ⊢
        exact (hcompat ru v rv hu rfl hv).1 hprim
      | inr hin => exact hsound0.1 e hin hprim
    · intro e he hnp
      cases mem_addEdge_edges.mp he with
      | inl heq =>
        subst heq
        simp only [tyOf, hu, hv] at hnp ⊢
        exact (hcompat ru v rv hu rfl hv).2 hnp
      | inr hin => exact hsound0.2 e hin hnp
  exact Classical.byContradiction fun hbreak => by
    obtain ⟨_, _, hC2, _⟩ :=
      theorem_2_1a_necessary_conditions hwf.i5_dfvs hu_mem hv_mem hsound' hbreak
    exact hnotC2 hC2

/-- `UniqueOwnedDisjoint` derives directly from the common safety lemma
    `deg_heap_zero_and_non_self_preserves_dfvs` together with Lemma 2.4 (`lemma_2_4_mayNotAlias`). -/
theorem uniqueOwnedDisjoint_from_common_lemma {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {u v : ObjId} {ru rv : ObjRecord} {s : SlotId}
    (hu : σ.heap u = some ru) (hv : σ.heap v = some rv)
    (hcompat : StoreTypeCompat TG σ u (Val.ptr v))
    (huniq : gammaO_val TG σ (Val.ptr u) .uniqueOwned)
    (hna : MayNotAliasEvidence TG σ u (Val.ptr v)) :
    let hu_mem : u ∈ (σ.G_heap TG).verts := (σ.heap_dom u).mp (by simp [hu])
    let hv_mem : v ∈ (σ.G_heap TG).verts := (σ.heap_dom v).mp (by simp [hv])
    ¬ (u = v ∨ inDeg (σ.G_heap TG) u ≥ 1) ∧
    IsDFVS (addEdge (σ.G_heap TG) ⟨u, s, v⟩ hu_mem hv_mem) σ.witnesses := by
  obtain ⟨_, _, _, _, hin0, _, _⟩ := huniq u rfl
  have hne : u ≠ v := lemma_2_4_mayNotAlias hwf hna v rfl
  exact deg_heap_zero_and_non_self_preserves_dfvs hwf hu hv hcompat hin0 hne

/-- `FreshDisjoint` derives from `UniqueOwnedDisjoint` (and hence from the common safety lemma)
    purely via lattice monotonicity `Fresh ⊑ UniqueOwned` (`gammaO_val_mono`). -/
theorem freshDisjoint_from_common_lemma_via_subsumption {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {u v : ObjId} {ru rv : ObjRecord} {s : SlotId}
    (hu : σ.heap u = some ru) (hv : σ.heap v = some rv)
    (hcompat : StoreTypeCompat TG σ u (Val.ptr v))
    (hfresh : gammaO_val TG σ (Val.ptr u) .fresh)
    (hna : MayNotAliasEvidence TG σ u (Val.ptr v)) :
    let hu_mem : u ∈ (σ.G_heap TG).verts := (σ.heap_dom u).mp (by simp [hu])
    let hv_mem : v ∈ (σ.G_heap TG).verts := (σ.heap_dom v).mp (by simp [hv])
    ¬ (u = v ∨ inDeg (σ.G_heap TG) u ≥ 1) ∧
    IsDFVS (addEdge (σ.G_heap TG) ⟨u, s, v⟩ hu_mem hv_mem) σ.witnesses :=
  uniqueOwnedDisjoint_from_common_lemma hwf hu hv hcompat
    (gammaO_val_fresh_implies_uniqueOwned hwf hfresh) hna

/-- Semantic evidence translation: every `FreshDisjoint` premise pair directly constructs
    `AcyclicWitnessEvidence.uniqueOwnedDisjoint` via `gammaO_mono` (`Fresh ⊑ UniqueOwned`),
    preserving full `WF` across both `execStoreCopy` and `execStoreMove` with `.elide`. -/
theorem acyclicWitnessEvidence_fresh_to_uniqueOwned {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {u : ObjId} {s : SlotId} {y : Val}
    (hfresh : gammaO TG σ (Val.ptr u) .fresh)
    (hna : MayNotAliasEvidence TG σ u y) :
    AcyclicWitnessEvidence TG σ u s y :=
  AcyclicWitnessEvidence.uniqueOwnedDisjoint (gammaO_fresh_implies_uniqueOwned hwf hfresh) hna

end SharedSemanticLemma

end SSCC

namespace SSCC.CoreIR

open SSCC

/-! ## 2. Executable Core-IR Checker Certificate Translation (`FreshDisjoint` → `UniqueOwnedDisjoint`) -/

section CheckerCertificateTranslation

/-- `instMayEscape` is antitone in `allowWriteInPlace`: if an instruction does NOT escape `root`
    under the stricter `allowWriteInPlace = false` check (R4), then it also does NOT escape `root`
    under the permissive `allowWriteInPlace = true` check (R5). -/
theorem instMayEscape_antitone_allowWriteInPlace (fn : CoreFunction) (root : RegId) (inst : Inst) :
    fn.instMayEscape root inst false = false →
    fn.instMayEscape root inst true = false := by
  intro hfalse
  unfold CoreFunction.instMayEscape at hfalse ⊢
  cases hop : inst.op with
  | alloc _ | copy _ | fieldLoad _ _ | borrowFieldLoad _ _ | weakUpgrade _ | weakRelease _
  | scalarOp _ _ _ | zeroInit =>
    simp
  | move _ | borrow _ | retain _ | release _ | weakDowngrade _ =>
    simpa [hop] using hfalse
  | fieldStore recv _ val _ _ =>
    simp only [hop, Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_and,
      Bool.or_false, Bool.or_eq_false_iff] at hfalse ⊢
    exact hfalse.1
  | clearSlot recv _ =>
    simp
  | call _ args abi =>
    simp only [hop] at hfalse ⊢
    rw [Bool.eq_false_iff] at hfalse ⊢
    intro htrue
    apply hfalse
    rw [List.any_eq_true] at htrue ⊢
    obtain ⟨i, hi_mem, hi_t⟩ := htrue
    refine ⟨i, hi_mem, ?_⟩
    cases harg : args[i]? with
    | none => simp [harg] at hi_t
    | some arg =>
      simp only [harg] at hi_t ⊢
      by_cases hhit : fn.opInAliases root arg = true
      · simp only [hhit, Bool.not_true, Bool.false_eq_true, ite_false] at hi_t ⊢
        cases hret : abi.returnOwnership with
        | owned | fresh =>
          simp only [hret, Bool.false_eq_true, ite_false] at hi_t ⊢
          cases hpo : abi.paramOwnership[i]? <;> cases haa : abi.argumentAccess[i]? <;>
            simp [hpo, haa] at hi_t ⊢
          all_goals rename_i po aa; cases po <;> cases aa <;> simp at hi_t ⊢
        | borrowed pidx =>
          cases pidx with
          | none => simp
          | some k =>
            by_cases hki : k == i
            · simp [hki]
            · simp only [hret, hki, Bool.false_eq_true, ite_false] at hi_t ⊢
              cases hpo : abi.paramOwnership[i]? <;> cases haa : abi.argumentAccess[i]? <;>
                simp [hpo, haa] at hi_t ⊢
              all_goals rename_i po aa; cases po <;> cases aa <;> simp at hi_t ⊢
      · have hhitF := Bool.eq_false_iff.mpr hhit
        simp [hhitF] at hi_t

/-- Negated form of `instMayEscape_antitone_allowWriteInPlace` for `List.all` proofs. -/
theorem not_instMayEscape_mono_allowWriteInPlace (fn : CoreFunction) (root : RegId) (inst : Inst) :
    (!fn.instMayEscape root inst false) = true →
    (!fn.instMayEscape root inst true) = true := by
  intro h
  simp only [Bool.not_eq_true'] at h ⊢
  exact instMayEscape_antitone_allowWriteInPlace fn root inst h

/-- **Non-Escape Monotonicity (`valueUnescapedBetween_mono_allowWriteInPlace`)**:
    For every function `fn`, canonical root `root`, start site `start` (`some allocLoc` or `none`),
    and end site `endLoc`, passing `valueUnescapedBetween` with `allowWriteInPlace = false` (R4)
    unconditionally implies passing with `allowWriteInPlace = true` (R5). -/
theorem valueUnescapedBetween_mono_allowWriteInPlace (fn : CoreFunction) (root : RegId)
    (start : Option InstLoc) (endLoc : InstLoc) :
    valueUnescapedBetween fn root start endLoc false = true →
    valueUnescapedBetween fn root start endLoc true = true := by
  have haux : ∀ (sb startIdx : Nat),
      (if sb == endLoc.block then
        match fn.blocks[sb]? with
        | none => false
        | some blk =>
          if startIdx ≤ endLoc.index && endLoc.index ≤ blk.insts.length then
            ((List.range (endLoc.index - startIdx)).all fun off =>
              match blk.insts[startIdx + off]? with
              | some inst => !fn.instMayEscape root inst false
              | none => false)
          else false
      else
        let n := fn.blocks.length
        let fwdAdj : BlockId → List BlockId := fun b =>
          (fn.blockSuccs b).filter (fun s => s != sb && s < n)
        let bwdAdj : BlockId → List BlockId := fun b =>
          (List.range n).filter (fun p => p != sb && (fn.blockSuccs p).contains b)
        let initFwd := fwdAdj sb
        let initBwd := bwdAdj endLoc.block
        let forward := iterateClosure fwdAdj n initFwd
        let backward := iterateClosure bwdAdj n initBwd
        let closedOk :=
          initFwd.all (fun x => forward.contains x) &&
          initBwd.all (fun x => backward.contains x) &&
          isClosedUnder fwdAdj forward &&
          isClosedUnder bwdAdj backward
        let between := (List.range n).filter (fun b =>
          b != endLoc.block && forward.contains b && backward.contains b)
        let ebLoops := backward.contains endLoc.block
        let sbTailOk :=
          match fn.blocks[sb]? with
          | none => false
          | some blk =>
            if startIdx ≤ blk.insts.length then
              (List.range (blk.insts.length - startIdx)).all fun off =>
                match blk.insts[startIdx + off]? with
                | some inst => !fn.instMayEscape root inst false
                | none => false
            else false
        let betweenOk := between.all fun b =>
          match fn.blocks[b]? with
          | none => false
          | some blk => blk.insts.all (fun inst => !fn.instMayEscape root inst false)
        let ebHeadOk :=
          match fn.blocks[endLoc.block]? with
          | none => false
          | some blk =>
            let limit := if ebLoops then blk.insts.length else endLoc.index
            if limit ≤ blk.insts.length then
              (List.range limit).all fun i =>
                match blk.insts[i]? with
                | some inst => !fn.instMayEscape root inst false
                | none => false
            else false
        let phiArgsOk :=
          let activePreds := sb :: (between ++ (if ebLoops then [endLoc.block] else []))
          let activeTargets := endLoc.block :: between
          activePreds.all fun pred =>
            (fn.blockEdges pred).all fun (tgt, args) =>
              if activeTargets.contains tgt then
                args.all (fun arg => !fn.opInAliases root arg)
              else true
        closedOk && sbTailOk && betweenOk && ebHeadOk && phiArgsOk) = true →
      (if sb == endLoc.block then
        match fn.blocks[sb]? with
        | none => false
        | some blk =>
          if startIdx ≤ endLoc.index && endLoc.index ≤ blk.insts.length then
            ((List.range (endLoc.index - startIdx)).all fun off =>
              match blk.insts[startIdx + off]? with
              | some inst => !fn.instMayEscape root inst true
              | none => false)
          else false
      else
        let n := fn.blocks.length
        let fwdAdj : BlockId → List BlockId := fun b =>
          (fn.blockSuccs b).filter (fun s => s != sb && s < n)
        let bwdAdj : BlockId → List BlockId := fun b =>
          (List.range n).filter (fun p => p != sb && (fn.blockSuccs p).contains b)
        let initFwd := fwdAdj sb
        let initBwd := bwdAdj endLoc.block
        let forward := iterateClosure fwdAdj n initFwd
        let backward := iterateClosure bwdAdj n initBwd
        let closedOk :=
          initFwd.all (fun x => forward.contains x) &&
          initBwd.all (fun x => backward.contains x) &&
          isClosedUnder fwdAdj forward &&
          isClosedUnder bwdAdj backward
        let between := (List.range n).filter (fun b =>
          b != endLoc.block && forward.contains b && backward.contains b)
        let ebLoops := backward.contains endLoc.block
        let sbTailOk :=
          match fn.blocks[sb]? with
          | none => false
          | some blk =>
            if startIdx ≤ blk.insts.length then
              (List.range (blk.insts.length - startIdx)).all fun off =>
                match blk.insts[startIdx + off]? with
                | some inst => !fn.instMayEscape root inst true
                | none => false
            else false
        let betweenOk := between.all fun b =>
          match fn.blocks[b]? with
          | none => false
          | some blk => blk.insts.all (fun inst => !fn.instMayEscape root inst true)
        let ebHeadOk :=
          match fn.blocks[endLoc.block]? with
          | none => false
          | some blk =>
            let limit := if ebLoops then blk.insts.length else endLoc.index
            if limit ≤ blk.insts.length then
              (List.range limit).all fun i =>
                match blk.insts[i]? with
                | some inst => !fn.instMayEscape root inst true
                | none => false
            else false
        let phiArgsOk :=
          let activePreds := sb :: (between ++ (if ebLoops then [endLoc.block] else []))
          let activeTargets := endLoc.block :: between
          activePreds.all fun pred =>
            (fn.blockEdges pred).all fun (tgt, args) =>
              if activeTargets.contains tgt then
                args.all (fun arg => !fn.opInAliases root arg)
              else true
        closedOk && sbTailOk && betweenOk && ebHeadOk && phiArgsOk) = true := by
    intro sb startIdx h
    by_cases hsb : sb == endLoc.block
    · simp only [hsb, ite_true] at h ⊢
      cases hblk : fn.blocks[sb]? with
      | none => rw [hblk] at h; cases h
      | some blk =>
        rw [hblk] at h
        dsimp only at h ⊢
        by_cases hle : (startIdx ≤ endLoc.index && endLoc.index ≤ blk.insts.length) = true
        · simp only [hle, ite_true] at h ⊢
          rw [List.all_eq_true] at h ⊢
          intro off hoff
          have h1 := h off hoff
          cases hi : blk.insts[startIdx + off]? with
          | none => rw [hi] at h1; cases h1
          | some inst =>
            rw [hi] at h1
            exact not_instMayEscape_mono_allowWriteInPlace fn root inst h1
        · have hleF := Bool.eq_false_iff.mpr hle
          simp only [hleF, Bool.false_eq_true, ite_false] at h
    · simp only [hsb, Bool.false_eq_true, ite_false] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      obtain ⟨⟨⟨⟨hclosed, hsbTail⟩, hbet⟩, hebHead⟩, hphi⟩ := h
      refine ⟨⟨⟨⟨hclosed, ?_⟩, ?_⟩, ?_⟩, hphi⟩
      · cases hblk : fn.blocks[sb]? with
        | none => rw [hblk] at hsbTail; cases hsbTail
        | some blk =>
          rw [hblk] at hsbTail
          dsimp only at hsbTail ⊢
          by_cases hle : startIdx ≤ blk.insts.length
          · simp only [hle, ite_true] at hsbTail ⊢
            rw [List.all_eq_true] at hsbTail ⊢
            intro off hoff
            have h1 := hsbTail off hoff
            cases hi : blk.insts[startIdx + off]? with
            | none => rw [hi] at h1; cases h1
            | some inst =>
              rw [hi] at h1
              exact not_instMayEscape_mono_allowWriteInPlace fn root inst h1
          · simp only [hle, ite_false] at hsbTail; cases hsbTail
      · rw [List.all_eq_true] at hbet ⊢
        intro b hb
        have h1 := hbet b hb
        cases hblk : fn.blocks[b]? with
        | none => rw [hblk] at h1; cases h1
        | some blk =>
          rw [hblk] at h1
          dsimp only at h1 ⊢
          rw [List.all_eq_true] at h1 ⊢
          intro inst hinst
          exact not_instMayEscape_mono_allowWriteInPlace fn root inst (h1 inst hinst)
      · cases hblk : fn.blocks[endLoc.block]? with
        | none => rw [hblk] at hebHead; cases hebHead
        | some blk =>
          rw [hblk] at hebHead
          dsimp only at hebHead ⊢
          by_cases hle :
              (if (iterateClosure
                    (fun b => (List.range fn.blocks.length).filter
                      (fun p => p != sb && (fn.blockSuccs p).contains b))
                    fn.blocks.length
                    ((List.range fn.blocks.length).filter
                      (fun p => p != sb && (fn.blockSuccs p).contains endLoc.block))).contains endLoc.block
               then blk.insts.length else endLoc.index) ≤ blk.insts.length
          · simp only [hle, ite_true] at hebHead ⊢
            rw [List.all_eq_true] at hebHead ⊢
            intro i hi
            have h1 := hebHead i hi
            cases hins : blk.insts[i]? with
            | none => rw [hins] at h1; cases h1
            | some inst =>
              rw [hins] at h1
              exact not_instMayEscape_mono_allowWriteInPlace fn root inst h1
          · simp only [hle, ite_false] at hebHead; cases hebHead
  intro h
  unfold valueUnescapedBetween at h ⊢
  cases start with
  | none => exact haux 0 0 h
  | some loc => exact haux loc.block (loc.index + 1) h

private theorem bne_self_eq_false' {α : Type} [BEq α] [LawfulBEq α] (a : α) : (a != a) = false := by
  simp [bne]

/-- **Exact Core-IR Certificate Translation Theorem (`checkAcyclicWitness_fresh_to_uniqueOwned`)**:
    In `SSCC.CoreIR`, whenever the executable witness checker `checkAcyclicWitness` accepts a
    `FreshDisjoint(allocSite, nonAlias)` certificate `w` (for ANY of the four `MayNotAliasReason`
    variants: `nullOrDisjointTypes`, `receiverFreshAfterValue`, `valueFreshAfterReceiver`,
    `uniqueReceiverDistinctOwner`), replacing `w.reason` with `UniqueOwnedDisjoint(nonAlias)` is
    **unconditionally** accepted by `checkAcyclicWitness`. -/
theorem checkAcyclicWitness_fresh_to_uniqueOwned
    {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction}
    {stAtSite : RegId → LinState} {site : InstLoc} {inst : Inst}
    {recv val : Operand} {w : AcyclicStoreWitness}
    {allocSite : InstLoc} {nonAlias : MayNotAliasReason}
    (hreason : w.reason = .freshDisjoint allocSite nonAlias)
    (hchk : checkAcyclicWitness TG FS fn stAtSite site inst recv val w = true) :
    checkAcyclicWitness TG FS fn stAtSite site inst recv val
      { w with reason := .uniqueOwnedDisjoint nonAlias } = true := by
  unfold checkAcyclicWitness at hchk ⊢
  dsimp only at hchk ⊢
  cases hrx : fn.opTy recv with
  | scalar | nullTy | weak _ | openAny =>
    rw [hrx] at hchk; simp at hchk
  | nominal T_rx =>
    rw [hrx] at hchk
    dsimp only at hchk ⊢
    by_cases hcond : (!(w.receiver == recv && w.value == val && w.effectToken == inst.effectIn && true)) = true
    · simp only [hcond, ite_true] at hchk; cases hchk
    · simp only [hcond] at hchk ⊢
      rw [hreason] at hchk
      cases recv with
      | constNull => cases hchk
      | constScalar _ => cases hchk
      | reg rxRaw =>
        dsimp only at hchk ⊢
        cases hdef : fn.regDef (fn.stripCopyAliases rxRaw) with
        | none => rw [hdef] at hchk; cases hchk
        | some rd =>
          rw [hdef] at hchk
          cases rd with
          | param _ | zeroInit | blockParam _ _ => cases hchk
          | inst defLoc =>
            dsimp only at hchk ⊢
            by_cases hloc : defLoc == allocSite
            · have heq : defLoc = allocSite := beq_iff_eq.mp hloc
              subst heq
              rw [bne_self_eq_false' defLoc] at hchk
              simp only [Bool.false_eq_true, ite_false] at hchk
              cases hget : fn.getInst? defLoc with
              | none => rw [hget] at hchk; cases hchk
              | some allocInst =>
                rw [hget] at hchk
                dsimp only at hchk ⊢
                simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hchk ⊢
                obtain ⟨⟨⟨hfresh, hsdom⟩, hunescF⟩, hmna⟩ := hchk
                exact ⟨⟨⟨hfresh, hsdom⟩,
                  valueUnescapedBetween_mono_allowWriteInPlace fn
                    (fn.stripCopyAliases rxRaw) (some defLoc) site hunescF⟩,
                  hmna⟩
            · have hneT : (defLoc != allocSite) = true := by simp [bne, hloc]
              rw [hneT] at hchk
              cases hchk

/-- **Exact Necessary-and-Sufficient Comparison (R4 vs. R5 in `CoreIR.lean`)**:
    Given a `UniqueOwnedDisjoint(nonAlias)` witness accepted by `checkAcyclicWitness`, it is
    equivalently accepted as `FreshDisjoint(allocSite, nonAlias)` **if and only if** the canonical
    receiver is defined by instruction `allocSite` (rather than a `MoveUnique` parameter) AND
    satisfies the stricter `allowWriteInPlace = false` non-escape check. -/
theorem checkAcyclicWitness_uniqueOwned_to_fresh_iff
    {TG : TypeGraph} {FS : FieldSchema TG} {fn : CoreFunction}
    {stAtSite : RegId → LinState} {site : InstLoc} {inst : Inst}
    {recv val : Operand} {w : AcyclicStoreWitness}
    {allocSite : InstLoc} {nonAlias : MayNotAliasReason}
    (hreason : w.reason = .uniqueOwnedDisjoint nonAlias)
    (hchk : checkAcyclicWitness TG FS fn stAtSite site inst recv val w = true) :
    checkAcyclicWitness TG FS fn stAtSite site inst recv val
      { w with reason := .freshDisjoint allocSite nonAlias } = true ↔
    ∃ rxRaw, recv = .reg rxRaw ∧
      fn.regDef (fn.stripCopyAliases rxRaw) = some (.inst allocSite) ∧
      valueUnescapedBetween fn (fn.stripCopyAliases rxRaw) (some allocSite) site false = true := by
  unfold checkAcyclicWitness at hchk ⊢
  dsimp only at hchk ⊢
  cases hrx : fn.opTy recv with
  | scalar | nullTy | weak _ | openAny =>
    rw [hrx] at hchk; simp at hchk
  | nominal T_rx =>
    rw [hrx] at hchk
    dsimp only at hchk ⊢
    by_cases hcond : (!(w.receiver == recv && w.value == val && w.effectToken == inst.effectIn && true)) = true
    · simp only [hcond, ite_true] at hchk; cases hchk
    · simp only [hcond] at hchk ⊢
      rw [hreason] at hchk
      constructor
      · intro hf
        cases recv with
        | constNull | constScalar _ => cases hf
        | reg rxRaw =>
          dsimp only at hf
          cases hdef : fn.regDef (fn.stripCopyAliases rxRaw) with
          | none => rw [hdef] at hf; cases hf
          | some rd =>
            rw [hdef] at hf
            cases rd with
            | param _ | zeroInit | blockParam _ _ => cases hf
            | inst defLoc =>
              dsimp only at hf
              by_cases hloc : defLoc == allocSite
              · have heq : defLoc = allocSite := beq_iff_eq.mp hloc
                subst heq
                rw [bne_self_eq_false' defLoc] at hf
                simp only [Bool.false_eq_true, ite_false] at hf
                cases hget : fn.getInst? defLoc with
                | none => rw [hget] at hf; cases hf
                | some allocInst =>
                  rw [hget] at hf
                  dsimp only at hf
                  simp only [Bool.and_eq_true] at hf
                  exact ⟨rxRaw, rfl, hdef, hf.1.2⟩
              · have hneT : (defLoc != allocSite) = true := by simp [bne, hloc]
                rw [hneT] at hf; cases hf
      · rintro ⟨rxRaw, rfl, hdef, hunescF⟩
        dsimp only at hchk ⊢
        rw [hdef] at hchk ⊢
        dsimp only at hchk ⊢
        rw [bne_self_eq_false' allocSite]
        simp only [Bool.false_eq_true, ite_false]
        cases hget : fn.getInst? allocSite with
        | none => rw [hget] at hchk; cases hchk
        | some allocInst =>
          rw [hget] at hchk
          dsimp only at hchk ⊢
          simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hchk ⊢
          exact ⟨⟨⟨hchk.1.1.1, hchk.1.1.2⟩, hunescF⟩, hchk.2⟩

end CheckerCertificateTranslation

/-! ## 3. Whole-Function Witness Rewriting & End-to-End Soundness / Operational Identity -/

section WholeFunctionRewriting

/-- Rewrite `.freshDisjoint _ mna` into `.uniqueOwnedDisjoint mna`, preserving all other reasons. -/
def rewriteWitnessReason : AcyclicWitnessReason → AcyclicWitnessReason
  | .freshDisjoint _ mna => .uniqueOwnedDisjoint mna
  | r => r

def rewriteStoreAnn : StoreAnnotation → StoreAnnotation
  | .barrier => .barrier
  | .elide w => .elide { w with reason := rewriteWitnessReason w.reason }

def rewriteCoreOp : CoreOp → CoreOp
  | .fieldStore recv slot val mode ann => .fieldStore recv slot val mode (rewriteStoreAnn ann)
  | op => op

def rewriteInst (inst : Inst) : Inst :=
  { inst with op := rewriteCoreOp inst.op }

def rewriteBlock (blk : Block) : Block :=
  { blk with insts := blk.insts.map rewriteInst }

/-- Whole-function Core-IR certificate translation: replaces every `.freshDisjoint` witness
    certificate across all blocks/instructions with `.uniqueOwnedDisjoint`, leaving CFG structure,
    dominators, SSA registers, types, operands, and R8 linearity certificates unchanged. -/
def rewriteFunctionFreshToUnique (fn : CoreFunction) : CoreFunction :=
  { fn with blocks := fn.blocks.map rewriteBlock }

private theorem list_all_congr_eq {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x, p x = q x) : xs.all p = xs.all q :=
  congrArg (List.all xs) (funext h)

private theorem rewriteBlock_getInst? (fn : CoreFunction) (loc : InstLoc) :
    (rewriteFunctionFreshToUnique fn).getInst? loc = (fn.getInst? loc).map rewriteInst := by
  unfold CoreFunction.getInst? rewriteFunctionFreshToUnique
  simp only [List.getElem?_map]
  cases fn.blocks[loc.block]? with
  | none => rfl
  | some blk =>
    simp only [Option.map_some, rewriteBlock, List.getElem?_map]

private theorem rewriteFn_blockSuccs (fn : CoreFunction) (b : BlockId) :
    (rewriteFunctionFreshToUnique fn).blockSuccs b = fn.blockSuccs b := by
  unfold CoreFunction.blockSuccs rewriteFunctionFreshToUnique
  simp only [List.getElem?_map]
  cases fn.blocks[b]? with
  | none => rfl
  | some blk => rfl

private theorem rewriteFn_blockEdges (fn : CoreFunction) (b : BlockId) :
    (rewriteFunctionFreshToUnique fn).blockEdges b = fn.blockEdges b := by
  unfold CoreFunction.blockEdges rewriteFunctionFreshToUnique
  simp only [List.getElem?_map]
  cases fn.blocks[b]? with
  | none => rfl
  | some blk => rfl

private theorem rewriteFn_stepCopyAlias (fn : CoreFunction) (r : RegId) :
    (rewriteFunctionFreshToUnique fn).stepCopyAlias r = fn.stepCopyAlias r := by
  unfold CoreFunction.stepCopyAlias
  have hdef_eq : (rewriteFunctionFreshToUnique fn).regDef r = fn.regDef r := rfl
  rw [hdef_eq]
  cases fn.regDef r with
  | none => rfl
  | some rd =>
    cases rd with
    | param _ | blockParam _ _ | zeroInit => rfl
    | inst loc =>
      dsimp only
      rw [rewriteBlock_getInst?]
      cases fn.getInst? loc with
      | none => rfl
      | some inst =>
        simp only [Option.map_some, rewriteInst]
        cases inst.op <;> rfl

private theorem rewriteFn_stripCopyFuel (fn : CoreFunction) :
    ∀ fuel r, (rewriteFunctionFreshToUnique fn).stripCopyFuel fuel r = fn.stripCopyFuel fuel r
  | 0, _ => rfl
  | fuel + 1, r => by
    unfold CoreFunction.stripCopyFuel
    rw [rewriteFn_stepCopyAlias]
    cases fn.stepCopyAlias r with
    | none => rfl
    | some src => exact rewriteFn_stripCopyFuel fn fuel src

private theorem rewriteFn_stripCopyAliases (fn : CoreFunction) (r : RegId) :
    (rewriteFunctionFreshToUnique fn).stripCopyAliases r = fn.stripCopyAliases r :=
  rewriteFn_stripCopyFuel fn fn.numRegs r

private theorem rewriteFn_opInAliases (fn : CoreFunction) (root : RegId) (op : Operand) :
    (rewriteFunctionFreshToUnique fn).opInAliases root op = fn.opInAliases root op := by
  cases op with
  | constNull | constScalar _ => rfl
  | reg r =>
    unfold CoreFunction.opInAliases CoreFunction.isCopyAliasOf
    dsimp only
    rw [rewriteFn_stripCopyAliases, rewriteFn_stripCopyAliases]

private theorem rewriteFn_mayCopyAlias (fn : CoreFunction) (a b : Operand) :
    (rewriteFunctionFreshToUnique fn).mayCopyAlias a b = fn.mayCopyAlias a b := by
  unfold CoreFunction.mayCopyAlias
  cases a <;> cases b <;> simp [rewriteFn_stripCopyAliases]

private theorem rewriteFn_borrowAnchorOf (fn : CoreFunction) (r : RegId) :
    (rewriteFunctionFreshToUnique fn).borrowAnchorOf r = fn.borrowAnchorOf r := by
  unfold CoreFunction.borrowAnchorOf
  dsimp only
  rw [rewriteFn_stripCopyAliases]
  have hdef_eq : (rewriteFunctionFreshToUnique fn).regDef (fn.stripCopyAliases r) =
      fn.regDef (fn.stripCopyAliases r) := rfl
  rw [hdef_eq]
  cases fn.regDef (fn.stripCopyAliases r) with
  | none => rfl
  | some rd =>
    cases rd with
    | param _ | blockParam _ _ | zeroInit => rfl
    | inst loc =>
      dsimp only
      rw [rewriteBlock_getInst?]
      cases fn.getInst? loc with
      | none => rfl
      | some inst =>
        simp only [Option.map_some, rewriteInst]
        cases inst.op with
        | borrow src => cases src <;> simp [rewriteCoreOp, rewriteFn_stripCopyAliases]
        | borrowFieldLoad recv _ => cases recv <;> simp [rewriteCoreOp, rewriteFn_stripCopyAliases]
        | call _ args abi =>
          dsimp only [rewriteCoreOp]
          cases abi.returnOwnership with
          | owned | fresh => rfl
          | borrowed pidx =>
            cases pidx with
            | none => rfl
            | some k =>
              dsimp only
              cases args[k]? with
              | none => rfl
              | some a => cases a <;> simp [rewriteFn_stripCopyAliases]
        | _ => rfl

private theorem rewriteFn_opTy (fn : CoreFunction) (op : Operand) :
    (rewriteFunctionFreshToUnique fn).opTy op = fn.opTy op := by
  cases op <;> rfl

private theorem rewriteFn_stepSameObjAlias (fn : CoreFunction) (r : RegId) :
    (rewriteFunctionFreshToUnique fn).stepSameObjAlias r = fn.stepSameObjAlias r := by
  unfold CoreFunction.stepSameObjAlias
  have hdef_eq : (rewriteFunctionFreshToUnique fn).regDef r = fn.regDef r := rfl
  rw [hdef_eq]
  cases fn.regDef r with
  | none => rfl
  | some rd =>
    cases rd with
    | param _ | blockParam _ _ | zeroInit => rfl
    | inst loc =>
      dsimp only
      rw [rewriteBlock_getInst?]
      cases fn.getInst? loc with
      | none => rfl
      | some inst =>
        simp only [Option.map_some, rewriteInst]
        cases inst.op <;> rfl

private theorem rewriteFn_stripSameObjFuel (fn : CoreFunction) :
    ∀ fuel r, (rewriteFunctionFreshToUnique fn).stripSameObjFuel fuel r = fn.stripSameObjFuel fuel r
  | 0, _ => rfl
  | fuel + 1, r => by
    unfold CoreFunction.stripSameObjFuel
    rw [rewriteFn_stepSameObjAlias]
    cases fn.stepSameObjAlias r with
    | none => rfl
    | some src => exact rewriteFn_stripSameObjFuel fn fuel src

private theorem rewriteFn_maySameObjAlias (fn : CoreFunction) (a b : Operand) :
    (rewriteFunctionFreshToUnique fn).maySameObjAlias a b = fn.maySameObjAlias a b := by
  unfold CoreFunction.maySameObjAlias
  have hnr : (rewriteFunctionFreshToUnique fn).numRegs = fn.numRegs := rfl
  cases a <;> cases b <;> simp [hnr, rewriteFn_stripSameObjFuel]

private theorem rewriteFn_slotBorrowOf (fn : CoreFunction) (r : RegId) :
    (rewriteFunctionFreshToUnique fn).slotBorrowOf r = fn.slotBorrowOf r := by
  unfold CoreFunction.slotBorrowOf
  dsimp only
  rw [rewriteFn_stripCopyAliases]
  have hdef_eq : (rewriteFunctionFreshToUnique fn).regDef (fn.stripCopyAliases r) =
      fn.regDef (fn.stripCopyAliases r) := rfl
  rw [hdef_eq]
  cases fn.regDef (fn.stripCopyAliases r) with
  | none => rfl
  | some rd =>
    cases rd with
    | param _ | blockParam _ _ | zeroInit => rfl
    | inst loc =>
      dsimp only
      rw [rewriteBlock_getInst?]
      cases fn.getInst? loc with
      | none => rfl
      | some inst =>
        simp only [Option.map_some, rewriteInst]
        cases inst.op with
        | borrowFieldLoad recv _ => cases recv <;> simp [rewriteCoreOp, rewriteFn_stripCopyAliases]
        | _ => rfl

private theorem rewriteFn_slotBorrowConflictsWithWrite (TG : TypeGraph) (FS : FieldSchema TG)
    (fn : CoreFunction) (writeRecv : Operand) (writeSlot : SlotId) (bRecv : RegId) (bSlot : SlotId) :
    slotBorrowConflictsWithWrite TG FS (rewriteFunctionFreshToUnique fn) writeRecv writeSlot bRecv bSlot =
      slotBorrowConflictsWithWrite TG FS fn writeRecv writeSlot bRecv bSlot := by
  unfold slotBorrowConflictsWithWrite
  have hrt : (rewriteFunctionFreshToUnique fn).regTy bRecv = fn.regTy bRecv := rfl
  rw [hrt, rewriteFn_opTy]

private theorem rewriteFn_severOnWrite (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction)
    (writeRecv : Operand) (writeSlot : SlotId) (st : RegId → LinState) :
    severOnWrite TG FS (rewriteFunctionFreshToUnique fn) writeRecv writeSlot st =
      severOnWrite TG FS fn writeRecv writeSlot st := by
  funext r
  unfold severOnWrite
  rw [rewriteFn_slotBorrowOf]
  cases fn.slotBorrowOf r with
  | none => rfl
  | some p => simp only [rewriteFn_slotBorrowConflictsWithWrite]

private theorem rewriteFn_severAllSlotBorrows (fn : CoreFunction) (st : RegId → LinState) :
    severAllSlotBorrows (rewriteFunctionFreshToUnique fn) st = severAllSlotBorrows fn st := by
  funext r
  unfold severAllSlotBorrows
  rw [rewriteFn_slotBorrowOf]

private theorem rewriteFn_severOnDef (fn : CoreFunction) (dst : RegId) (st : RegId → LinState) :
    severOnDef (rewriteFunctionFreshToUnique fn) dst st = severOnDef fn dst st := by
  funext r
  unfold severOnDef
  rw [rewriteFn_slotBorrowOf]

private theorem rewriteFn_bindBranchParamsLin (fn : CoreFunction) :
    ∀ bps cur,
      bindBranchParamsLin (rewriteFunctionFreshToUnique fn) bps cur =
        bindBranchParamsLin fn bps cur
  | [], _ => rfl
  | bp :: bps, cur => by
    unfold bindBranchParamsLin
    simp only [rewriteFn_severOnDef]
    cases (bp.own == .move && bp.ty.isStrongPtr) <;>
      cases (bp.own == .borrowed && bp.ty.isStrongPtr) <;>
      cases canDefineOwned cur bp.reg <;>
      cases canDefineNonOwned cur bp.reg <;>
      simp only [Bool.false_eq_true, ite_true, ite_false]
    all_goals first | rfl | exact rewriteFn_bindBranchParamsLin fn bps _

private theorem rewriteFn_isDirectExtPinnedDef (fn : CoreFunction) (root : RegId) :
    (rewriteFunctionFreshToUnique fn).isDirectExtPinnedDef root = fn.isDirectExtPinnedDef root := by
  unfold CoreFunction.isDirectExtPinnedDef
  have hdef_eq : (rewriteFunctionFreshToUnique fn).regDef root = fn.regDef root := rfl
  rw [hdef_eq]
  cases fn.regDef root with
  | none => rfl
  | some rd =>
    cases rd with
    | param _ | zeroInit | blockParam _ _ => rfl
    | inst loc =>
      dsimp only
      rw [rewriteBlock_getInst?]
      cases fn.getInst? loc with
      | none => rfl
      | some inst =>
        simp only [Option.map_some, rewriteInst]
        cases inst.op <;> rfl

private theorem rewriteFn_initExtPinnedBPCand (fn : CoreFunction) :
    (rewriteFunctionFreshToUnique fn).initExtPinnedBPCand = fn.initExtPinnedBPCand := by
  unfold CoreFunction.initExtPinnedBPCand rewriteFunctionFreshToUnique
  simp only [List.flatMap_map]
  rfl

private theorem rewriteFn_extPinnedBPValid (fn : CoreFunction) (cand : List RegId) (r : RegId) :
    (rewriteFunctionFreshToUnique fn).extPinnedBPValid cand r = fn.extPinnedBPValid cand r := by
  unfold CoreFunction.extPinnedBPValid
  have hdef_eq : (rewriteFunctionFreshToUnique fn).regDef r = fn.regDef r := rfl
  have hlen : (rewriteFunctionFreshToUnique fn).blocks.length = fn.blocks.length := by
    simp [rewriteFunctionFreshToUnique]
  rw [hdef_eq]
  cases fn.regDef r with
  | none => rfl
  | some rd =>
    cases rd with
    | param _ | zeroInit | inst _ => rfl
    | blockParam blk idx =>
      dsimp only
      have hget : (rewriteFunctionFreshToUnique fn).blocks[blk]? = (fn.blocks[blk]?).map rewriteBlock := by
        simp [rewriteFunctionFreshToUnique]
      rw [hget]
      cases fn.blocks[blk]? with
      | none => rfl
      | some b =>
        simp only [Option.map_some, rewriteBlock]
        cases b.params[idx]? with
        | none => rfl
        | some bp =>
          dsimp only
          rw [hlen]
          congr 1
          apply list_all_congr_eq; intro pred
          rw [rewriteFn_blockEdges]
          apply list_all_congr_eq; intro p
          cases p with
          | mk tgt args =>
            split
            · cases args[idx]? with
              | none => rfl
              | some a =>
                cases a with
                | constNull | constScalar _ => rfl
                | reg ra =>
                  dsimp only
                  rw [rewriteFn_stripCopyAliases, rewriteFn_isDirectExtPinnedDef]
            · rfl

private theorem rewriteFn_stepExtPinnedBPs (fn : CoreFunction) (cand : List RegId) :
    (rewriteFunctionFreshToUnique fn).stepExtPinnedBPs cand = fn.stepExtPinnedBPs cand := by
  unfold CoreFunction.stepExtPinnedBPs
  exact congrArg (List.filter · cand) (funext (rewriteFn_extPinnedBPValid fn cand))

private theorem rewriteFn_iterExtPinnedBPs (fn : CoreFunction) :
    ∀ n cand, (rewriteFunctionFreshToUnique fn).iterExtPinnedBPs n cand = fn.iterExtPinnedBPs n cand
  | 0, _ => rfl
  | n + 1, cand => by
    unfold CoreFunction.iterExtPinnedBPs
    rw [rewriteFn_stepExtPinnedBPs]
    exact rewriteFn_iterExtPinnedBPs fn n _

private theorem rewriteFn_extPinnedBPs (fn : CoreFunction) :
    (rewriteFunctionFreshToUnique fn).extPinnedBPs = fn.extPinnedBPs := by
  unfold CoreFunction.extPinnedBPs
  have hlen : (rewriteFunctionFreshToUnique fn).blocks.length = fn.blocks.length := by
    simp [rewriteFunctionFreshToUnique]
  dsimp only
  rw [hlen, rewriteFn_initExtPinnedBPCand, rewriteFn_iterExtPinnedBPs]
  rw [list_all_congr_eq (rewriteFn_extPinnedBPValid fn _)]

private theorem rewriteFn_isExtPinnedBorrowDef (fn : CoreFunction) (root : RegId) :
    (rewriteFunctionFreshToUnique fn).isExtPinnedBorrowDef root = fn.isExtPinnedBorrowDef root := by
  unfold CoreFunction.isExtPinnedBorrowDef
  rw [rewriteFn_isDirectExtPinnedDef, rewriteFn_extPinnedBPs]

private theorem rewriteFn_isPhiBorrowDef (fn : CoreFunction) (root : RegId) :
    (rewriteFunctionFreshToUnique fn).isPhiBorrowDef root = fn.isPhiBorrowDef root := by
  unfold CoreFunction.isPhiBorrowDef
  dsimp only
  rw [rewriteFn_stripCopyAliases]
  have hdef_eq : (rewriteFunctionFreshToUnique fn).regDef (fn.stripCopyAliases root) =
      fn.regDef (fn.stripCopyAliases root) := rfl
  rw [hdef_eq]
  cases fn.regDef (fn.stripCopyAliases root) with
  | none => rfl
  | some rd =>
    cases rd with
    | param _ | zeroInit | inst _ => rfl
    | blockParam blk idx =>
      dsimp only
      have hget : (rewriteFunctionFreshToUnique fn).blocks[blk]? = (fn.blocks[blk]?).map rewriteBlock := by
        simp [rewriteFunctionFreshToUnique]
      rw [hget]
      cases fn.blocks[blk]? with
      | none => rfl
      | some b =>
        simp only [Option.map_some, rewriteBlock]
        cases b.params[idx]? with
        | none => rfl
        | some bp => simp only [rewriteFn_isExtPinnedBorrowDef]

private theorem rewriteFn_severAllPhiBorrows (fn : CoreFunction) (st : RegId → LinState) :
    severAllPhiBorrows (rewriteFunctionFreshToUnique fn) st = severAllPhiBorrows fn st := by
  funext r
  unfold severAllPhiBorrows
  rw [rewriteFn_isPhiBorrowDef]

private theorem rewriteFn_isZeroInitReg (fn : CoreFunction) (root : RegId) :
    (rewriteFunctionFreshToUnique fn).isZeroInitReg root = fn.isZeroInitReg root := by
  unfold CoreFunction.isZeroInitReg
  have hdef_eq : (rewriteFunctionFreshToUnique fn).regDef root = fn.regDef root := rfl
  rw [hdef_eq]
  cases fn.regDef root with
  | none => rfl
  | some rd =>
    cases rd with
    | param _ | blockParam _ _ | zeroInit => rfl
    | inst loc =>
      dsimp only
      rw [rewriteBlock_getInst?]
      cases fn.getInst? loc with
      | none => rfl
      | some inst =>
        simp only [Option.map_some, rewriteInst]
        cases inst.op <;> rfl

private theorem rewriteFn_isTrackedRoot (fn : CoreFunction) (root : RegId) :
    (rewriteFunctionFreshToUnique fn).isTrackedRoot root = fn.isTrackedRoot root := by
  unfold CoreFunction.isTrackedRoot
  rw [rewriteFn_isZeroInitReg]
  rfl

private theorem rewriteInst_isFreshProducerInst (inst : Inst) :
    CoreFunction.isFreshProducerInst (rewriteInst inst) = CoreFunction.isFreshProducerInst inst := by
  unfold CoreFunction.isFreshProducerInst rewriteInst
  cases inst.op <;> rfl

private theorem rewriteOp_instOperands (op : CoreOp) :
    CoreFunction.instOperands (rewriteCoreOp op) = CoreFunction.instOperands op := by
  cases op <;> rfl

private theorem rewriteFn_strictlyDominates (fn : CoreFunction) (d s : InstLoc) :
    (rewriteFunctionFreshToUnique fn).strictlyDominates d s = fn.strictlyDominates d s := rfl

private theorem rewriteFn_operandDefinedStrictlyBefore (fn : CoreFunction) (op : Operand) (ref : InstLoc) :
    (rewriteFunctionFreshToUnique fn).operandDefinedStrictlyBefore op ref =
      fn.operandDefinedStrictlyBefore op ref := by
  unfold CoreFunction.operandDefinedStrictlyBefore
  cases op with
  | constNull | constScalar _ => rfl
  | reg raw =>
    simp only [rewriteFn_stripCopyAliases]
    rfl

private theorem rewriteFn_instMayEscape (fn : CoreFunction) (root : RegId) (inst : Inst) (aw : Bool) :
    (rewriteFunctionFreshToUnique fn).instMayEscape root (rewriteInst inst) aw =
      fn.instMayEscape root inst aw := by
  unfold CoreFunction.instMayEscape rewriteInst
  cases inst.op with
  | alloc _ | copy _ | fieldLoad _ _ | borrowFieldLoad _ _ | weakUpgrade _ | weakRelease _
  | scalarOp _ _ _ | zeroInit => rfl
  | move src | borrow src | retain src | release src | weakDowngrade src =>
    exact rewriteFn_opInAliases fn root src
  | fieldStore recv _ val _ _ =>
    simp only [rewriteCoreOp, rewriteFn_opInAliases]
  | clearSlot recv _ =>
    simp only [rewriteCoreOp, rewriteFn_opInAliases]
  | call _ args abi =>
    simp only [rewriteCoreOp]
    congr 1; funext i
    cases args[i]? with
    | none => rfl
    | some arg => simp only [rewriteFn_opInAliases]

private theorem rewriteFn_valueUnescapedBetween (fn : CoreFunction) (root : RegId)
    (start : Option InstLoc) (endLoc : InstLoc) (aw : Bool) :
    valueUnescapedBetween (rewriteFunctionFreshToUnique fn) root start endLoc aw =
      valueUnescapedBetween fn root start endLoc aw := by
  have haux : ∀ (sb startIdx : Nat),
      let fn' := rewriteFunctionFreshToUnique fn
      (if sb == endLoc.block then
        match fn'.blocks[sb]? with
        | none => false
        | some blk =>
          if startIdx ≤ endLoc.index && endLoc.index ≤ blk.insts.length then
            ((List.range (endLoc.index - startIdx)).all fun off =>
              match blk.insts[startIdx + off]? with
              | some inst => !fn'.instMayEscape root inst aw
              | none => false)
          else false
      else
        let n := fn'.blocks.length
        let fwdAdj : BlockId → List BlockId := fun b =>
          (fn'.blockSuccs b).filter (fun s => s != sb && s < n)
        let bwdAdj : BlockId → List BlockId := fun b =>
          (List.range n).filter (fun p => p != sb && (fn'.blockSuccs p).contains b)
        let initFwd := fwdAdj sb
        let initBwd := bwdAdj endLoc.block
        let forward := iterateClosure fwdAdj n initFwd
        let backward := iterateClosure bwdAdj n initBwd
        let closedOk :=
          initFwd.all (fun x => forward.contains x) &&
          initBwd.all (fun x => backward.contains x) &&
          isClosedUnder fwdAdj forward &&
          isClosedUnder bwdAdj backward
        let between := (List.range n).filter (fun b =>
          b != endLoc.block && forward.contains b && backward.contains b)
        let ebLoops := backward.contains endLoc.block
        let sbTailOk :=
          match fn'.blocks[sb]? with
          | none => false
          | some blk =>
            if startIdx ≤ blk.insts.length then
              (List.range (blk.insts.length - startIdx)).all fun off =>
                match blk.insts[startIdx + off]? with
                | some inst => !fn'.instMayEscape root inst aw
                | none => false
            else false
        let betweenOk := between.all fun b =>
          match fn'.blocks[b]? with
          | none => false
          | some blk => blk.insts.all (fun inst => !fn'.instMayEscape root inst aw)
        let ebHeadOk :=
          match fn'.blocks[endLoc.block]? with
          | none => false
          | some blk =>
            let limit := if ebLoops then blk.insts.length else endLoc.index
            if limit ≤ blk.insts.length then
              (List.range limit).all fun i =>
                match blk.insts[i]? with
                | some inst => !fn'.instMayEscape root inst aw
                | none => false
            else false
        let phiArgsOk :=
          let activePreds := sb :: (between ++ (if ebLoops then [endLoc.block] else []))
          let activeTargets := endLoc.block :: between
          activePreds.all fun pred =>
            (fn'.blockEdges pred).all fun (tgt, args) =>
              if activeTargets.contains tgt then
                args.all (fun arg => !fn'.opInAliases root arg)
              else true
        closedOk && sbTailOk && betweenOk && ebHeadOk && phiArgsOk) =
      (if sb == endLoc.block then
        match fn.blocks[sb]? with
        | none => false
        | some blk =>
          if startIdx ≤ endLoc.index && endLoc.index ≤ blk.insts.length then
            ((List.range (endLoc.index - startIdx)).all fun off =>
              match blk.insts[startIdx + off]? with
              | some inst => !fn.instMayEscape root inst aw
              | none => false)
          else false
      else
        let n := fn.blocks.length
        let fwdAdj : BlockId → List BlockId := fun b =>
          (fn.blockSuccs b).filter (fun s => s != sb && s < n)
        let bwdAdj : BlockId → List BlockId := fun b =>
          (List.range n).filter (fun p => p != sb && (fn.blockSuccs p).contains b)
        let initFwd := fwdAdj sb
        let initBwd := bwdAdj endLoc.block
        let forward := iterateClosure fwdAdj n initFwd
        let backward := iterateClosure bwdAdj n initBwd
        let closedOk :=
          initFwd.all (fun x => forward.contains x) &&
          initBwd.all (fun x => backward.contains x) &&
          isClosedUnder fwdAdj forward &&
          isClosedUnder bwdAdj backward
        let between := (List.range n).filter (fun b =>
          b != endLoc.block && forward.contains b && backward.contains b)
        let ebLoops := backward.contains endLoc.block
        let sbTailOk :=
          match fn.blocks[sb]? with
          | none => false
          | some blk =>
            if startIdx ≤ blk.insts.length then
              (List.range (blk.insts.length - startIdx)).all fun off =>
                match blk.insts[startIdx + off]? with
                | some inst => !fn.instMayEscape root inst aw
                | none => false
            else false
        let betweenOk := between.all fun b =>
          match fn.blocks[b]? with
          | none => false
          | some blk => blk.insts.all (fun inst => !fn.instMayEscape root inst aw)
        let ebHeadOk :=
          match fn.blocks[endLoc.block]? with
          | none => false
          | some blk =>
            let limit := if ebLoops then blk.insts.length else endLoc.index
            if limit ≤ blk.insts.length then
              (List.range limit).all fun i =>
                match blk.insts[i]? with
                | some inst => !fn.instMayEscape root inst aw
                | none => false
            else false
        let phiArgsOk :=
          let activePreds := sb :: (between ++ (if ebLoops then [endLoc.block] else []))
          let activeTargets := endLoc.block :: between
          activePreds.all fun pred =>
            (fn.blockEdges pred).all fun (tgt, args) =>
              if activeTargets.contains tgt then
                args.all (fun arg => !fn.opInAliases root arg)
              else true
        closedOk && sbTailOk && betweenOk && ebHeadOk && phiArgsOk) := by
    intro sb startIdx
    dsimp only
    have hlen : (rewriteFunctionFreshToUnique fn).blocks.length = fn.blocks.length := by
      simp [rewriteFunctionFreshToUnique]
    have hblk_get : ∀ (b : Nat), (rewriteFunctionFreshToUnique fn).blocks[b]? =
        (fn.blocks[b]?).map rewriteBlock := fun b => by
      simp [rewriteFunctionFreshToUnique]
    by_cases hsb : sb == endLoc.block
    · simp only [hsb, ite_true, hblk_get]
      cases fn.blocks[sb]? with
      | none => rfl
      | some blk =>
        simp only [Option.map_some, rewriteBlock, List.length_map]
        split
        · apply list_all_congr_eq; intro off
          simp only [List.getElem?_map]
          cases blk.insts[startIdx + off]? with
          | none => rfl
          | some inst =>
            simp only [Option.map_some]
            exact congrArg (!·) (rewriteFn_instMayEscape fn root inst aw)
        · rfl
    · simp only [hsb, Bool.false_eq_true, ite_false]
      simp only [hlen, rewriteFn_blockSuccs]
      congr 1
      · congr 1
        · congr 1
          · congr 1
            · rw [hblk_get]
              cases fn.blocks[sb]? with
              | none => rfl
              | some blk =>
                simp only [Option.map_some, rewriteBlock, List.length_map]
                split
                · apply list_all_congr_eq; intro off
                  simp only [List.getElem?_map]
                  cases blk.insts[startIdx + off]? with
                  | none => rfl
                  | some inst =>
                    simp only [Option.map_some]
                    exact congrArg (!·) (rewriteFn_instMayEscape fn root inst aw)
                · rfl
          · apply list_all_congr_eq; intro b
            rw [hblk_get]
            cases fn.blocks[b]? with
            | none => rfl
            | some blk =>
              simp only [Option.map_some, rewriteBlock, List.all_map]
              apply list_all_congr_eq; intro inst
              exact congrArg (!·) (rewriteFn_instMayEscape fn root inst aw)
        · rw [hblk_get]
          cases fn.blocks[endLoc.block]? with
          | none => rfl
          | some blk =>
            simp only [Option.map_some, rewriteBlock, List.length_map]
            split <;> split
            all_goals try rfl
            all_goals
              apply list_all_congr_eq; intro i
              simp only [List.getElem?_map]
              cases blk.insts[i]? with
              | none => rfl
              | some inst =>
                simp only [Option.map_some]
                exact congrArg (!·) (rewriteFn_instMayEscape fn root inst aw)
      · apply list_all_congr_eq; intro pred
        rw [rewriteFn_blockEdges]
        apply list_all_congr_eq; intro p
        cases p with
        | mk tgt args =>
          split
          · apply list_all_congr_eq; intro arg
            exact congrArg (!·) (rewriteFn_opInAliases fn root arg)
          · rfl
  unfold valueUnescapedBetween
  cases start with
  | none => exact haux 0 0
  | some loc => exact haux loc.block (loc.index + 1)

private theorem rewriteFn_checkBorrowAnchoredFuel (fn : CoreFunction) (st : RegId → LinState) :
    ∀ fuel cur, checkBorrowAnchoredFuel (rewriteFunctionFreshToUnique fn) st fuel cur =
      checkBorrowAnchoredFuel fn st fuel cur
  | 0, _ => rfl
  | fuel + 1, cur => by
    unfold checkBorrowAnchoredFuel
    dsimp only
    rw [rewriteFn_stripCopyAliases, rewriteFn_isExtPinnedBorrowDef, rewriteFn_isPhiBorrowDef, rewriteFn_borrowAnchorOf]
    split
    · rfl
    · cases fn.borrowAnchorOf (fn.stripCopyAliases cur) with
      | none => rfl
      | some anc =>
        dsimp only
        cases st anc with
        | borrowed k =>
          dsimp only
          split
          · rfl
          · exact rewriteFn_checkBorrowAnchoredFuel fn st fuel anc
        | _ => rfl

private theorem rewriteFn_checkR8UseOp (fn : CoreFunction) (st : RegId → LinState) (op : Operand) :
    checkR8UseOp (rewriteFunctionFreshToUnique fn) st op = checkR8UseOp fn st op := by
  unfold checkR8UseOp
  cases op with
  | constNull | constScalar _ => rfl
  | reg r =>
    dsimp only
    rw [rewriteFn_stripCopyAliases, rewriteFn_isTrackedRoot]
    split
    · rfl
    · cases st (fn.stripCopyAliases r) with
      | borrowed k =>
        dsimp only
        split
        · rfl
        · exact rewriteFn_checkBorrowAnchoredFuel fn st fn.numRegs (fn.stripCopyAliases r)
      | _ => rfl

private theorem rewriteFn_checkMoveUniqueCallArg (fn : CoreFunction) (stBefore : RegId → LinState)
    (loc : InstLoc) (args : List Operand) (i : Nat) (arg : Operand) :
    checkMoveUniqueCallArg (rewriteFunctionFreshToUnique fn) stBefore loc args i arg =
      checkMoveUniqueCallArg fn stBefore loc args i arg := by
  unfold checkMoveUniqueCallArg
  cases arg with
  | constNull | constScalar _ => rfl
  | reg r =>
    dsimp only
    rw [rewriteFn_stripCopyAliases]
    have hdef_eq : (rewriteFunctionFreshToUnique fn).regDef (fn.stripCopyAliases r) =
        fn.regDef (fn.stripCopyAliases r) := rfl
    have hpar_eq : (rewriteFunctionFreshToUnique fn).params = fn.params := rfl
    simp only [rewriteFn_mayCopyAlias, hdef_eq]
    congr 1
    cases fn.regDef (fn.stripCopyAliases r) with
    | none => rfl
    | some rd =>
      cases rd with
      | zeroInit | blockParam _ _ => rfl
      | param pidx =>
        dsimp only
        rw [hpar_eq]
        cases fn.params[pidx]? with
        | none => rfl
        | some p => dsimp only; rw [rewriteFn_valueUnescapedBetween]
      | inst defLoc =>
        dsimp only
        rw [rewriteBlock_getInst?]
        cases fn.getInst? defLoc with
        | none => rfl
        | some dInst =>
          simp only [Option.map_some, rewriteInst_isFreshProducerInst,
            rewriteFn_strictlyDominates, rewriteFn_valueUnescapedBetween]

private theorem rewriteFn_consumeCallArgsLin (fn : CoreFunction) (stOrig : RegId → LinState)
    (loc : InstLoc) (allArgs : List Operand) :
    ∀ i args owns cur,
      consumeCallArgsLin (rewriteFunctionFreshToUnique fn) stOrig loc allArgs i args owns cur =
      consumeCallArgsLin fn stOrig loc allArgs i args owns cur
  | _, [], _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | i, arg :: restA, own :: restO, cur => by
    unfold consumeCallArgsLin
    cases own with
    | borrowed => exact rewriteFn_consumeCallArgsLin fn stOrig loc allArgs (i + 1) restA restO cur
    | move =>
      cases arg with
      | constNull | constScalar _ =>
        exact rewriteFn_consumeCallArgsLin fn stOrig loc allArgs (i + 1) restA restO cur
      | reg r =>
        dsimp only
        rw [rewriteFn_stripCopyAliases, rewriteFn_isTrackedRoot]
        split
        · cases consumeLinState (cur (fn.stripCopyAliases r)) with
          | none => rfl
          | some ns =>
            exact rewriteFn_consumeCallArgsLin fn stOrig loc allArgs (i + 1) restA restO
              (setLin cur (fn.stripCopyAliases r) ns)
        · exact rewriteFn_consumeCallArgsLin fn stOrig loc allArgs (i + 1) restA restO cur
    | moveUnique =>
      dsimp only
      rw [rewriteFn_checkMoveUniqueCallArg]
      split
      · rfl
      · cases arg with
        | constNull | constScalar _ =>
          exact rewriteFn_consumeCallArgsLin fn stOrig loc allArgs (i + 1) restA restO cur
        | reg r =>
          dsimp only
          rw [rewriteFn_stripCopyAliases, rewriteFn_isTrackedRoot]
          split
          · cases consumeLinState (cur (fn.stripCopyAliases r)) with
            | none => rfl
            | some ns =>
              exact rewriteFn_consumeCallArgsLin fn stOrig loc allArgs (i + 1) restA restO
                (setLin cur (fn.stripCopyAliases r) ns)
          · exact rewriteFn_consumeCallArgsLin fn stOrig loc allArgs (i + 1) restA restO cur

private theorem rewriteFn_stepR8Inst (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction)
    (loc : InstLoc) (inst : Inst) (st : RegId → LinState) :
    stepR8Inst TG FS (rewriteFunctionFreshToUnique fn) loc (rewriteInst inst) st =
      stepR8Inst TG FS fn loc inst st := by
  rcases inst with ⟨dst, dstTy, op, effIn, effOut⟩
  unfold stepR8Inst
  have hops : (CoreFunction.instOperands (rewriteInst ⟨dst, dstTy, op, effIn, effOut⟩).op).all
      (checkR8UseOp (rewriteFunctionFreshToUnique fn) st) =
      (CoreFunction.instOperands op).all (checkR8UseOp fn st) := by
    simp only [rewriteInst, rewriteOp_instOperands]
    exact list_all_congr_eq (rewriteFn_checkR8UseOp fn st)
  rw [hops]
  split
  · rfl
  · simp only [rewriteInst]
    cases op with
    | alloc _ | copy _ | borrow _ | fieldLoad _ _ | weakRelease _
    | weakDowngrade _ | scalarOp _ _ _ | zeroInit | weakUpgrade _ =>
      simp [rewriteCoreOp, rewriteFn_severOnDef]
    | borrowFieldLoad _ _ =>
      cases dst with
      | none => rfl
      | some d => simp only [rewriteCoreOp, rewriteFn_severOnDef]; rfl
    | clearSlot recv wSlot =>
      simp [rewriteCoreOp, rewriteFn_severAllPhiBorrows, rewriteFn_severOnWrite]
    | move src =>
      cases dst with
      | none => rfl
      | some d =>
        cases src with
        | constNull | constScalar _ =>
          simp [rewriteCoreOp, rewriteFn_severAllPhiBorrows, rewriteFn_severOnDef]
        | reg r =>
          simp only [rewriteCoreOp, rewriteFn_stripCopyAliases, rewriteFn_isTrackedRoot, rewriteFn_severAllPhiBorrows]
          cases fn.isTrackedRoot (fn.stripCopyAliases r) with
          | false => simp [rewriteFn_severOnDef]
          | true =>
            simp only [ite_true]
            cases consumeLinState (severAllPhiBorrows fn st (fn.stripCopyAliases r)) with
            | none => rfl
            | some ns => simp [rewriteFn_severOnDef]
    | retain src =>
      cases src with
      | constNull | constScalar _ => rfl
      | reg r => simp only [rewriteCoreOp, rewriteFn_stripCopyAliases, rewriteFn_isTrackedRoot]
    | release src =>
      cases src with
      | constNull | constScalar _ => simp [rewriteCoreOp, rewriteFn_severAllPhiBorrows]
      | reg r => simp only [rewriteCoreOp, rewriteFn_stripCopyAliases, rewriteFn_isTrackedRoot, rewriteFn_severAllPhiBorrows]
    | fieldStore recv wSlot val mode _ =>
      cases mode with
      | copy => simp [rewriteCoreOp, rewriteFn_severAllPhiBorrows, rewriteFn_severOnWrite]
      | move =>
        cases val with
        | constNull | constScalar _ =>
          simp only [rewriteCoreOp, rewriteFn_severAllPhiBorrows, rewriteFn_maySameObjAlias, rewriteFn_checkR8UseOp, rewriteFn_severOnWrite]
        | reg r =>
          simp only [rewriteCoreOp, rewriteFn_stripCopyAliases, rewriteFn_isTrackedRoot, rewriteFn_severAllPhiBorrows]
          cases fn.isTrackedRoot (fn.stripCopyAliases r) with
          | false => simp [rewriteFn_maySameObjAlias, rewriteFn_checkR8UseOp, rewriteFn_severOnWrite]
          | true =>
            simp only [ite_true]
            cases consumeLinState (severAllPhiBorrows fn st (fn.stripCopyAliases r)) with
            | none => rfl
            | some ns =>
              simp only [rewriteFn_maySameObjAlias, rewriteFn_checkR8UseOp, rewriteFn_severOnWrite]
    | call _ args abi =>
      simp only [rewriteCoreOp]
      rw [rewriteFn_consumeCallArgsLin]
      cases consumeCallArgsLin fn st loc args 0 args abi.paramOwnership st <;>
        simp [rewriteFn_severAllPhiBorrows, rewriteFn_severAllSlotBorrows, rewriteFn_severOnDef]

private theorem rewriteFn_runR8Prefix (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction) (b : BlockId) :
    ∀ k, runR8Prefix TG FS (rewriteFunctionFreshToUnique fn) b k = runR8Prefix TG FS fn b k
  | 0 => rfl
  | k + 1 => by
    unfold runR8Prefix
    rw [rewriteFn_runR8Prefix TG FS fn b k]
    cases runR8Prefix TG FS fn b k with
    | none => rfl
    | some st =>
      rw [rewriteBlock_getInst?]
      cases fn.getInst? ⟨b, k⟩ with
      | none => rfl
      | some inst =>
        simp only [Option.map_some]
        exact rewriteFn_stepR8Inst TG FS fn ⟨b, k⟩ inst st

private theorem rewriteFn_consumeBranchMovesLin (fn : CoreFunction) :
    ∀ bps args cur,
      consumeBranchMovesLin (rewriteFunctionFreshToUnique fn) bps args cur =
      consumeBranchMovesLin fn bps args cur
  | [], [], _ => rfl
  | _ :: _, [], _ => rfl
  | [], _ :: _, _ => rfl
  | bp :: bps, a :: restA, cur => by
    unfold consumeBranchMovesLin
    cases bp.own with
    | moveUnique => rfl
    | borrowed => exact rewriteFn_consumeBranchMovesLin fn bps restA cur
    | move =>
      dsimp only
      split
      · cases a with
        | constNull | constScalar _ => exact rewriteFn_consumeBranchMovesLin fn bps restA cur
        | reg r =>
          dsimp only
          rw [rewriteFn_stripCopyAliases, rewriteFn_isTrackedRoot, rewriteFn_severAllPhiBorrows]
          split
          · cases consumeLinState (severAllPhiBorrows fn cur (fn.stripCopyAliases r)) with
            | none => rfl
            | some ns =>
              dsimp only
              exact rewriteFn_consumeBranchMovesLin fn bps restA
                (setLin (severAllPhiBorrows fn cur) (fn.stripCopyAliases r) ns)
          · exact rewriteFn_consumeBranchMovesLin fn bps restA cur
      · exact rewriteFn_consumeBranchMovesLin fn bps restA cur

private theorem rewriteFn_checkBranchBorrowsLin (fn : CoreFunction) (stM : RegId → LinState) :
    ∀ bps args,
      checkBranchBorrowsLin (rewriteFunctionFreshToUnique fn) stM bps args =
      checkBranchBorrowsLin fn stM bps args
  | [], [] => rfl
  | _ :: _, [] => rfl
  | [], _ :: _ => rfl
  | bp :: bps, a :: restA => by
    unfold checkBranchBorrowsLin
    rw [rewriteFn_checkBranchBorrowsLin fn stM bps restA]
    congr 1
    cases bp.own with
    | move | moveUnique => rfl
    | borrowed =>
      dsimp only
      rw [rewriteFn_isExtPinnedBorrowDef]
      split
      · cases a with
        | constNull | constScalar _ => rfl
        | reg r => simp only [rewriteFn_stripCopyAliases, rewriteFn_isExtPinnedBorrowDef]
      · cases a with
        | constNull | constScalar _ => rfl
        | reg r => simp only [rewriteFn_checkR8UseOp]

private theorem rewriteFn_consumeBranchLin (fn : CoreFunction) (bps : List BlockParam)
    (args : List Operand) (cur : RegId → LinState) :
    consumeBranchLin (rewriteFunctionFreshToUnique fn) bps args cur =
    consumeBranchLin fn bps args cur := by
  unfold consumeBranchLin
  rw [rewriteFn_consumeBranchMovesLin]
  cases consumeBranchMovesLin fn bps args cur with
  | none => rfl
  | some stM => simp only [rewriteFn_checkBranchBorrowsLin]

private theorem rewriteFn_checkMayNotAlias (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction)
    (stAtSite : RegId → LinState) (rx : RegId) (rxAlloc : Option InstLoc)
    (recv val : Operand) (site : InstLoc) (reason : MayNotAliasReason) :
    checkMayNotAlias TG FS (rewriteFunctionFreshToUnique fn) stAtSite rx rxAlloc recv val site reason =
      checkMayNotAlias TG FS fn stAtSite rx rxAlloc recv val site reason := by
  unfold checkMayNotAlias
  rw [rewriteFn_mayCopyAlias]
  split
  · rfl
  · cases reason with
    | nullOrDisjointTypes =>
      cases val with
      | constNull | constScalar _ => rfl
      | reg vxRaw =>
        dsimp only
        have h1 : (rewriteFunctionFreshToUnique fn).opTy recv = fn.opTy recv := by
          cases recv <;> rfl
        have h2 : (rewriteFunctionFreshToUnique fn).opTy (.reg vxRaw) = fn.opTy (.reg vxRaw) := rfl
        rw [h1, h2]
    | receiverFreshAfterValue =>
      cases rxAlloc with
      | none => rfl
      | some allocLoc =>
        dsimp only
        rw [rewriteFn_valueUnescapedBetween, rewriteFn_operandDefinedStrictlyBefore]
    | valueFreshAfterReceiver =>
      cases val with
      | constNull | constScalar _ => rfl
      | reg vxRaw =>
        dsimp only
        rw [rewriteFn_stripCopyAliases]
        have hdef_eq : (rewriteFunctionFreshToUnique fn).regDef (fn.stripCopyAliases vxRaw) =
            fn.regDef (fn.stripCopyAliases vxRaw) := rfl
        rw [hdef_eq]
        cases fn.regDef (fn.stripCopyAliases vxRaw) with
        | none => rfl
        | some rd =>
          cases rd with
          | param _ | blockParam _ _ | zeroInit => rfl
          | inst valAlloc =>
            dsimp only
            rw [rewriteBlock_getInst?]
            cases fn.getInst? valAlloc with
            | none => rfl
            | some defInst =>
              simp only [Option.map_some, rewriteInst_isFreshProducerInst,
                rewriteFn_strictlyDominates, rewriteFn_valueUnescapedBetween,
                rewriteFn_operandDefinedStrictlyBefore]
    | uniqueReceiverDistinctOwner =>
      cases val with
      | constNull | constScalar _ => rfl
      | reg vxRaw =>
        dsimp only
        rw [rewriteFn_stripCopyAliases]
        have hdef_eq : (rewriteFunctionFreshToUnique fn).regDef (fn.stripCopyAliases vxRaw) =
            fn.regDef (fn.stripCopyAliases vxRaw) := rfl
        have hty_eq : (rewriteFunctionFreshToUnique fn).regTy (fn.stripCopyAliases vxRaw) =
            fn.regTy (fn.stripCopyAliases vxRaw) := rfl
        have hpar_eq : (rewriteFunctionFreshToUnique fn).params = fn.params := rfl
        rw [hdef_eq, hty_eq]
        congr 1; congr 1
        cases fn.regDef (fn.stripCopyAliases vxRaw) with
        | none => rfl
        | some rd =>
          cases rd with
          | blockParam _ _ | zeroInit => rfl
          | param pidx => dsimp only; rw [hpar_eq]
          | inst defLoc =>
            dsimp only
            rw [rewriteBlock_getInst?]
            cases fn.getInst? defLoc with
            | none => rfl
            | some dInst =>
              simp only [Option.map_some, rewriteInst]
              cases dInst.op <;> rfl

private theorem rewriteFn_checkAcyclicWitness_eq (TG : TypeGraph) (FS : FieldSchema TG)
    (fn : CoreFunction) (stAtSite : RegId → LinState) (site : InstLoc) (inst : Inst)
    (recv val : Operand) (w : AcyclicStoreWitness) :
    checkAcyclicWitness TG FS (rewriteFunctionFreshToUnique fn) stAtSite site (rewriteInst inst)
      recv val w =
    checkAcyclicWitness TG FS fn stAtSite site inst recv val w := by
  have hop_rx : (rewriteFunctionFreshToUnique fn).opTy recv = fn.opTy recv := by
    cases recv <;> rfl
  have hop_val : (rewriteFunctionFreshToUnique fn).opTy val = fn.opTy val := by
    cases val <;> rfl
  unfold checkAcyclicWitness
  dsimp only [rewriteInst]
  rw [hop_rx]
  congr 1
  cases w.reason with
  | leafVal =>
    cases val with
    | constNull | constScalar _ => rfl
    | reg _ => dsimp only; rw [hop_val]
  | diffScc _ _ _ _ =>
    dsimp only
    rw [hop_val]
  | freshDisjoint allocSite nonAlias =>
    cases recv with
    | constNull | constScalar _ => rfl
    | reg rxRaw =>
      dsimp only
      rw [rewriteFn_stripCopyAliases]
      have hdef_eq : (rewriteFunctionFreshToUnique fn).regDef (fn.stripCopyAliases rxRaw) =
          fn.regDef (fn.stripCopyAliases rxRaw) := rfl
      rw [hdef_eq]
      cases fn.regDef (fn.stripCopyAliases rxRaw) with
      | none => rfl
      | some rd =>
        cases rd with
        | param _ | blockParam _ _ | zeroInit => rfl
        | inst defLoc =>
          dsimp only
          split
          · rfl
          · rw [rewriteBlock_getInst?]
            cases fn.getInst? allocSite with
            | none => rfl
            | some allocInst =>
              simp only [Option.map_some, rewriteInst_isFreshProducerInst,
                rewriteFn_strictlyDominates, rewriteFn_valueUnescapedBetween,
                rewriteFn_checkMayNotAlias]
  | uniqueOwnedDisjoint nonAlias =>
    cases recv with
    | constNull | constScalar _ => rfl
    | reg rxRaw =>
      dsimp only
      rw [rewriteFn_stripCopyAliases]
      have hdef_eq : (rewriteFunctionFreshToUnique fn).regDef (fn.stripCopyAliases rxRaw) =
          fn.regDef (fn.stripCopyAliases rxRaw) := rfl
      have hpar_eq : (rewriteFunctionFreshToUnique fn).params = fn.params := rfl
      rw [hdef_eq]
      cases fn.regDef (fn.stripCopyAliases rxRaw) with
      | none => rfl
      | some rd =>
        cases rd with
        | zeroInit | blockParam _ _ => rfl
        | param pidx =>
          dsimp only
          rw [hpar_eq]
          cases fn.params[pidx]? with
          | none => rfl
          | some p =>
            dsimp only
            simp only [rewriteFn_valueUnescapedBetween, rewriteFn_checkMayNotAlias]
        | inst defLoc =>
          dsimp only
          rw [rewriteBlock_getInst?]
          cases fn.getInst? defLoc with
          | none => rfl
          | some defInst =>
            simp only [Option.map_some, rewriteInst_isFreshProducerInst,
              rewriteFn_strictlyDominates, rewriteFn_valueUnescapedBetween,
              rewriteFn_checkMayNotAlias]

private theorem rewriteFn_checkDominators (fn : CoreFunction) :
    checkDominators (rewriteFunctionFreshToUnique fn) = checkDominators fn := by
  unfold checkDominators
  dsimp only
  have hlen : (rewriteFunctionFreshToUnique fn).blocks.length = fn.blocks.length := by
    simp [rewriteFunctionFreshToUnique]
  have hdom_eq : ∀ b, (rewriteFunctionFreshToUnique fn).dom b = fn.dom b := fun _ => rfl
  simp only [hlen, hdom_eq]
  congr 1
  · congr 1
    apply list_all_congr_eq; intro b; rw [rewriteFn_blockSuccs]
  · apply list_all_congr_eq; intro b
    congr 1
    rw [rewriteFn_blockSuccs]

private theorem rewriteFn_checkRegDefs (fn : CoreFunction) :
    checkRegDefs (rewriteFunctionFreshToUnique fn) = checkRegDefs fn := by
  unfold checkRegDefs
  dsimp only
  have hlen : (rewriteFunctionFreshToUnique fn).blocks.length = fn.blocks.length := by
    simp [rewriteFunctionFreshToUnique]
  have hblk_get : ∀ (b : Nat), (rewriteFunctionFreshToUnique fn).blocks[b]? =
      (fn.blocks[b]?).map rewriteBlock := fun b => by
    simp [rewriteFunctionFreshToUnique]
  have hdef_eq : ∀ r, (rewriteFunctionFreshToUnique fn).regDef r = fn.regDef r := fun _ => rfl
  have hty_eq : ∀ r, (rewriteFunctionFreshToUnique fn).regTy r = fn.regTy r := fun _ => rfl
  have hpar_eq : (rewriteFunctionFreshToUnique fn).params = fn.params := rfl
  have hnr_eq : (rewriteFunctionFreshToUnique fn).numRegs = fn.numRegs := rfl
  simp only [hlen, hpar_eq, hnr_eq]
  congr 1
  · congr 1
    · congr 1
      · apply list_all_congr_eq; intro b
        rw [hblk_get]
        cases fn.blocks[b]? with
        | none => rfl
        | some blk =>
          simp only [Option.map_some, rewriteBlock, List.length_map]
          congr 1
          apply list_all_congr_eq; intro i
          simp only [List.getElem?_map]
          cases blk.insts[i]? with
          | none => rfl
          | some inst => rfl
    · apply list_all_congr_eq; intro r
      rw [hdef_eq]
      cases fn.regDef r with
      | none => rfl
      | some rd =>
        cases rd with
        | zeroInit | param _ => rfl
        | blockParam b i =>
          dsimp only
          rw [hblk_get]
          cases fn.blocks[b]? <;> rfl
        | inst loc =>
          dsimp only
          rw [rewriteBlock_getInst?]
          cases fn.getInst? loc <;> rfl
  · apply list_all_congr_eq; intro r
    simp only [rewriteFn_stripCopyAliases, rewriteFn_stepCopyAlias, hty_eq]

private theorem rewriteFn_operandDominatesInst (fn : CoreFunction) (op : Operand) (loc : InstLoc) :
    (rewriteFunctionFreshToUnique fn).operandDominatesInst op loc =
      fn.operandDominatesInst op loc := by
  cases op <;> rfl

private theorem rewriteFn_operandDominatesTerm (fn : CoreFunction) (op : Operand) (b : BlockId) :
    (rewriteFunctionFreshToUnique fn).operandDominatesTerm op b =
      fn.operandDominatesTerm op b := by
  cases op <;> rfl

private theorem rewriteFn_checkTypingAndSSA (TG : TypeGraph) (FS : FieldSchema TG)
    (fn : CoreFunction) :
    checkTypingAndSSA TG FS (rewriteFunctionFreshToUnique fn) = checkTypingAndSSA TG FS fn := by
  unfold checkTypingAndSSA
  have hlen : (rewriteFunctionFreshToUnique fn).blocks.length = fn.blocks.length := by
    simp [rewriteFunctionFreshToUnique]
  have hblk_get : ∀ (b : Nat), (rewriteFunctionFreshToUnique fn).blocks[b]? =
      (fn.blocks[b]?).map rewriteBlock := fun b => by
    simp [rewriteFunctionFreshToUnique]
  rw [hlen]
  apply list_all_congr_eq; intro b
  rw [hblk_get]
  cases fn.blocks[b]? with
  | none => rfl
  | some blk =>
    simp only [Option.map_some, rewriteBlock, List.length_map]
    congr 1
    · congr 1
      apply list_all_congr_eq; intro i
      simp only [List.getElem?_map]
      cases blk.insts[i]? with
      | none => rfl
      | some inst =>
        simp only [Option.map_some, rewriteInst, rewriteOp_instOperands]
        congr 1
        cases inst.op <;> simp [rewriteCoreOp, rewriteFn_opTy]
    · cases blk.term with
      | ret val => simp only [rewriteFn_opTy]; rfl
      | jump tgt args =>
        dsimp only
        rw [hblk_get]
        cases fn.blocks[tgt]? with
        | none => rfl
        | some tblk =>
          simp only [Option.map_some, rewriteBlock, rewriteFn_opTy]
      | condBranch cond tTgt tArgs fTgt fArgs =>
        dsimp only
        simp only [rewriteFn_opTy, hblk_get]
        congr 1
        · congr 1
          cases fn.blocks[tTgt]? with
          | none => rfl
          | some tblk =>
            simp only [Option.map_some, rewriteBlock]
        · cases fn.blocks[fTgt]? with
          | none => rfl
          | some fblk =>
            simp only [Option.map_some, rewriteBlock]

/-- **Whole-Function Checker Preservation Theorem (`checkFunction_rewriteFreshToUnique`)**:
    Translating every `.freshDisjoint` certificate to `.uniqueOwnedDisjoint` in any Core-IR
    function accepted by `checkFunction TG FS` yields a function that is STILL accepted by
    `checkFunction TG FS`. -/
theorem checkFunction_rewriteFreshToUnique {TG : TypeGraph} {FS : FieldSchema TG}
    {fn : CoreFunction} (hchk : checkFunction TG FS fn = true) :
    checkFunction TG FS (rewriteFunctionFreshToUnique fn) = true := by
  unfold checkFunction at hchk ⊢
  simp only [Bool.and_eq_true] at hchk ⊢
  obtain ⟨⟨⟨hdom, hreg⟩, hty⟩, hr8⟩ := hchk
  refine ⟨⟨⟨by rwa [rewriteFn_checkDominators], by rwa [rewriteFn_checkRegDefs]⟩,
    by rwa [rewriteFn_checkTypingAndSSA]⟩, ?_⟩
  unfold checkR8AndWitnesses at hr8 ⊢
  simp only [Bool.and_eq_true] at hr8 ⊢
  refine ⟨hr8.1, ?_⟩
  have hblks := hr8.2
  have hlen : (rewriteFunctionFreshToUnique fn).blocks.length = fn.blocks.length := by
    simp [rewriteFunctionFreshToUnique]
  have hblk_get : ∀ (b : Nat), (rewriteFunctionFreshToUnique fn).blocks[b]? =
      (fn.blocks[b]?).map rewriteBlock := fun b => by
    simp [rewriteFunctionFreshToUnique]
  rw [hlen]
  rw [List.all_eq_true] at hblks ⊢
  intro b hb
  have hb' := hblks b hb
  rw [hblk_get]
  cases hgetB : fn.blocks[b]? with
  | none => rw [hgetB] at hb'; cases hb'
  | some blk =>
    rw [hgetB] at hb'
    dsimp only at hb' ⊢
    simp only [Option.map_some, rewriteBlock, List.length_map]
    rw [rewriteFn_runR8Prefix]
    cases hrunEnd : runR8Prefix TG FS fn b blk.insts.length with
    | none => rw [hrunEnd] at hb'; cases hb'
    | some stEnd =>
      rw [hrunEnd] at hb'
      dsimp only at hb' ⊢
      simp only [Bool.and_eq_true] at hb' ⊢
      obtain ⟨⟨hwits, htermU⟩, htermE⟩ := hb'
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [List.all_eq_true] at hwits ⊢
        intro idx hidx
        have hwi := hwits idx hidx
        rw [rewriteFn_runR8Prefix]
        simp only [List.getElem?_map]
        cases hrunI : runR8Prefix TG FS fn b idx with
        | none => rw [hrunI] at hwi; cases hwi
        | some st =>
          rw [hrunI] at hwi
          cases hinst : blk.insts[idx]? with
          | none => rw [hinst] at hwi; cases hwi
          | some inst =>
            rw [hinst] at hwi
            dsimp only at hwi ⊢
            simp only [Option.map_some]
            have hinst_op : (rewriteInst inst).op = rewriteCoreOp inst.op := rfl
            rw [hinst_op]
            cases hop : inst.op with
            | fieldStore recv slot val mode ann =>
              rw [hop] at hwi
              cases ann with
              | barrier => rfl
              | elide w =>
                simp only [rewriteCoreOp, rewriteStoreAnn]
                rw [rewriteFn_checkAcyclicWitness_eq]
                cases hw : w.reason with
                | freshDisjoint allocSite nonAlias =>
                  simp only [rewriteWitnessReason]
                  exact checkAcyclicWitness_fresh_to_uniqueOwned hw hwi
                | leafVal | diffScc _ _ _ _ | uniqueOwnedDisjoint _ =>
                  have heqw : { w with reason := rewriteWitnessReason w.reason } = w := by
                    cases w; simp only at hw; subst hw; rfl
                  rw [← hw, heqw]; exact hwi
            | alloc _ | copy _ | move _ | borrow _ | retain _ | release _ | fieldLoad _ _
            | borrowFieldLoad _ _ | clearSlot _ _ | weakDowngrade _ | weakUpgrade _ | weakRelease _
            | scalarOp _ _ _ | call _ _ _ | zeroInit => rfl
      · rw [List.all_eq_true] at htermU ⊢
        intro op hop
        rw [rewriteFn_checkR8UseOp]
        exact htermU op hop
      · cases hterm : blk.term with
        | ret val =>
          rw [hterm] at htermE
          dsimp only at htermE ⊢
          simp only [rewriteFn_stripCopyAliases, rewriteFn_isTrackedRoot]
          exact htermE
        | jump tgt args =>
          rw [hterm] at htermE
          dsimp only at htermE ⊢
          rw [List.all_eq_true] at htermE ⊢
          intro p hp
          have hpe := htermE p hp
          cases p with
          | mk t as =>
            dsimp only at hpe ⊢
            rw [hblk_get]
            cases ht : fn.blocks[t]? with
            | none => rw [ht] at hpe; cases hpe
            | some tblk =>
              rw [ht] at hpe
              dsimp only at hpe ⊢
              simp only [Option.map_some, rewriteBlock]
              rw [rewriteFn_consumeBranchLin]
              cases hcb : consumeBranchLin fn tblk.params as stEnd with
              | none => rw [hcb] at hpe; cases hpe
              | some s1 =>
                rw [hcb] at hpe
                dsimp only at hpe ⊢
                rw [rewriteFn_bindBranchParamsLin]
                cases hbb : bindBranchParamsLin fn tblk.params s1 with
                | none => rw [hbb] at hpe; cases hpe
                | some s2 =>
                  rw [hbb] at hpe
                  dsimp only at hpe ⊢
                  rw [List.all_eq_true] at hpe ⊢
                  intro r hr
                  have hr' := hpe r hr
                  have hlin : (rewriteFunctionFreshToUnique fn).linIn t r = fn.linIn t r := rfl
                  simpa [rewriteFn_stripCopyAliases, hlin] using hr'
        | condBranch cond tTgt tArgs fTgt fArgs =>
          rw [hterm] at htermE
          dsimp only at htermE ⊢
          rw [List.all_eq_true] at htermE ⊢
          intro p hp
          have hpe := htermE p hp
          cases p with
          | mk t as =>
            dsimp only at hpe ⊢
            rw [hblk_get]
            cases ht : fn.blocks[t]? with
            | none => rw [ht] at hpe; cases hpe
            | some tblk =>
              rw [ht] at hpe
              dsimp only at hpe ⊢
              simp only [Option.map_some, rewriteBlock]
              rw [rewriteFn_consumeBranchLin]
              cases hcb : consumeBranchLin fn tblk.params as stEnd with
              | none => rw [hcb] at hpe; cases hpe
              | some s1 =>
                rw [hcb] at hpe
                dsimp only at hpe ⊢
                rw [rewriteFn_bindBranchParamsLin]
                cases hbb : bindBranchParamsLin fn tblk.params s1 with
                | none => rw [hbb] at hpe; cases hpe
                | some s2 =>
                  rw [hbb] at hpe
                  dsimp only at hpe ⊢
                  rw [List.all_eq_true] at hpe ⊢
                  intro r hr
                  have hr' := hpe r hr
                  have hlin : (rewriteFunctionFreshToUnique fn).linIn t r = fn.linIn t r := rfl
                  simpa [rewriteFn_stripCopyAliases, hlin] using hr'

private theorem effectiveStorePolicy_rewriteStoreAnn (em : Bool) (ann : StoreAnnotation) :
    effectiveStorePolicy em (rewriteStoreAnn ann) = effectiveStorePolicy em ann := by
  cases em <;> cases ann <;> rfl

private theorem rewriteFn_stepMoveMult (fn : CoreFunction) (m : RegId → Nat) (src : Operand)
    (dst : RegId) (dstTy : StaticTy) :
    stepMoveMult (rewriteFunctionFreshToUnique fn) m src dst dstTy =
      stepMoveMult fn m src dst dstTy := by
  unfold stepMoveMult
  cases src with
  | constNull | constScalar _ => rfl
  | reg r => simp only [rewriteFn_stripCopyAliases, rewriteFn_isTrackedRoot]

private theorem rewriteFn_stepRetainMult (fn : CoreFunction) (m : RegId → Nat) (src : Operand) :
    stepRetainMult (rewriteFunctionFreshToUnique fn) m src = stepRetainMult fn m src := by
  unfold stepRetainMult
  cases src with
  | constNull | constScalar _ => rfl
  | reg r => simp only [rewriteFn_stripCopyAliases, rewriteFn_isTrackedRoot]

private theorem rewriteFn_stepReleaseMult (fn : CoreFunction) (m : RegId → Nat) (src : Operand) :
    stepReleaseMult (rewriteFunctionFreshToUnique fn) m src = stepReleaseMult fn m src := by
  unfold stepReleaseMult
  cases src with
  | constNull | constScalar _ => rfl
  | reg r => simp only [rewriteFn_stripCopyAliases, rewriteFn_isTrackedRoot]

private theorem rewriteFn_stepFieldStoreMult (fn : CoreFunction) (m : RegId → Nat) (val : Operand)
    (mode : StoreMode) :
    stepFieldStoreMult (rewriteFunctionFreshToUnique fn) m val mode =
      stepFieldStoreMult fn m val mode := by
  unfold stepFieldStoreMult
  cases mode <;> cases val <;> simp [rewriteFn_stripCopyAliases, rewriteFn_isTrackedRoot]

private theorem rewriteFn_consumeCallArgMults (fn : CoreFunction) :
    ∀ args owns m,
      consumeCallArgMults (rewriteFunctionFreshToUnique fn) args owns m =
      consumeCallArgMults fn args owns m
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | arg :: restA, own :: restO, m => by
    unfold consumeCallArgMults
    dsimp only
    cases own <;> cases arg
    all_goals try exact rewriteFn_consumeCallArgMults fn restA restO m
    all_goals
      rename_i r
      dsimp only
      rw [rewriteFn_stripCopyAliases, rewriteFn_isTrackedRoot]
      exact rewriteFn_consumeCallArgMults fn restA restO _

private theorem rewriteFn_stepCallMult (fn : CoreFunction) (m : RegId → Nat) (args : List Operand)
    (abi : CallAbi) (dst : Option RegId) (dstTy : StaticTy) :
    stepCallMult (rewriteFunctionFreshToUnique fn) m args abi dst dstTy =
      stepCallMult fn m args abi dst dstTy := by
  unfold stepCallMult
  rw [rewriteFn_consumeCallArgMults]

private theorem rewriteFn_consumeBranchMults (fn : CoreFunction) :
    ∀ bps args m,
      consumeBranchMults (rewriteFunctionFreshToUnique fn) bps args m =
      consumeBranchMults fn bps args m
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | bp :: bps, a :: restA, m => by
    unfold consumeBranchMults
    dsimp only
    cases bp.own <;> cases a
    all_goals try exact rewriteFn_consumeBranchMults fn bps restA m
    rename_i r
    dsimp only
    rw [rewriteFn_stripCopyAliases, rewriteFn_isTrackedRoot]
    exact rewriteFn_consumeBranchMults fn bps restA _

private theorem rewriteFn_applyBranchArgs (fn : CoreFunction) (regs : RegId → Option CoreVal)
    (m : RegId → Nat) (bps : List BlockParam) (args : List Operand) :
    applyBranchArgs (rewriteFunctionFreshToUnique fn) regs m bps args =
      applyBranchArgs fn regs m bps args := by
  unfold applyBranchArgs
  rw [rewriteFn_consumeBranchMults]

private theorem rewriteCoreOp_eq_nonFieldStore {op target : CoreOp}
    (ht : ∀ r s v m a, target ≠ .fieldStore r s v m a)
    (h : rewriteCoreOp op = target) : op = target := by
  cases op with
  | fieldStore r s v m a =>
    exact absurd h.symm (ht r s v m (rewriteStoreAnn a))
  | _ => exact h

private theorem getBlock_rewrite {fn : CoreFunction} {b : BlockId} {blk : Block}
    (h : fn.blocks[b]? = some blk) :
    (rewriteFunctionFreshToUnique fn).blocks[b]? = some (rewriteBlock blk) := by
  simp [rewriteFunctionFreshToUnique, List.getElem?_map, h]

private theorem getInst_rewrite {blk : Block} {i : Nat} {inst : Inst}
    (h : blk.insts[i]? = some inst) :
    (rewriteBlock blk).insts[i]? = some (rewriteInst inst) := by
  simp [rewriteBlock, List.getElem?_map, h]

/-- **Exact Small-Step Operational Identity (`coreStep_rewriteFreshToUnique_iff`)**:
    Because `effectiveStorePolicy` ignores `AcyclicWitnessReason`, `rewriteFunctionFreshToUnique fn`
    has the **exact same** small-step operational transitions `CoreStep` as `fn` under both
    `elideMode = true` and `elideMode = false`. -/
theorem coreStep_rewriteFreshToUnique_iff {TG : TypeGraph} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} {st st' : ExecState} :
    CoreStep TG oracle em fn st st' ↔
      CoreStep TG oracle em (rewriteFunctionFreshToUnique fn) st st' := by
  constructor
  · intro hstep
    cases hstep with
    | alloc hret hblk hinst hop hdst hfresh =>
      exact CoreStep.alloc (blk := rewriteBlock _) (inst := rewriteInst _)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hdst hfresh
    | copy hret hblk hinst hop hdst hev =>
      exact CoreStep.copy (blk := rewriteBlock _) (inst := rewriteInst _)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hdst hev
    | move hret hblk hinst hop hdst hev =>
      rw [← rewriteFn_stepMoveMult fn]
      exact CoreStep.move (blk := rewriteBlock _) (inst := rewriteInst _)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hdst hev
    | borrow hret hblk hinst hop hdst hev =>
      exact CoreStep.borrow (blk := rewriteBlock _) (inst := rewriteInst _)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hdst hev
    | retain hret hblk hinst hop hev =>
      rw [← rewriteFn_stepRetainMult fn]
      exact CoreStep.retain (blk := rewriteBlock _) (inst := rewriteInst _)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hev
    | release hret hblk hinst hop hev =>
      rw [← rewriteFn_stepReleaseMult fn]
      exact CoreStep.release (blk := rewriteBlock _) (inst := rewriteInst _)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hev
    | fieldStorePtr hret hblk hinst hop hrecv hval =>
      rename_i blk inst recv val slot mode ann u yv
      have hheap : stepFieldStorePtrHeap TG em st.heap u slot yv mode (rewriteStoreAnn ann) =
          stepFieldStorePtrHeap TG em st.heap u slot yv mode ann := by
        unfold stepFieldStorePtrHeap
        rw [effectiveStorePolicy_rewriteStoreAnn]
      rw [← rewriteFn_stepFieldStoreMult fn, ← hheap]
      exact CoreStep.fieldStorePtr (blk := rewriteBlock blk) (inst := rewriteInst inst)
        (slot := slot) (ann := rewriteStoreAnn ann)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hrecv hval
    | fieldStoreNull hret hblk hinst hop hrecv hval =>
      rename_i blk inst recv val slot mode ann yv
      rw [← rewriteFn_stepFieldStoreMult fn]
      exact CoreStep.fieldStoreNull (blk := rewriteBlock blk) (inst := rewriteInst inst)
        (slot := slot) (ann := rewriteStoreAnn ann)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hrecv hval
    | fieldLoadPtr hret hblk hinst hop hdst hrecv hu hslot =>
      exact CoreStep.fieldLoadPtr (blk := rewriteBlock _) (inst := rewriteInst _)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hdst hrecv hu hslot
    | fieldLoadNull hret hblk hinst hop hdst hrecv =>
      rename_i blk inst dst recv slot
      exact CoreStep.fieldLoadNull (blk := rewriteBlock blk) (inst := rewriteInst inst)
        (slot := slot) hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hdst hrecv
    | borrowFieldLoadPtr hret hblk hinst hop hdst hrecv hu hslot =>
      exact CoreStep.borrowFieldLoadPtr (blk := rewriteBlock _) (inst := rewriteInst _)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hdst hrecv hu hslot
    | borrowFieldLoadNull hret hblk hinst hop hdst hrecv =>
      rename_i blk inst dst recv slot
      exact CoreStep.borrowFieldLoadNull (blk := rewriteBlock blk) (inst := rewriteInst inst)
        (slot := slot) hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hdst hrecv
    | clearSlotPtr hret hblk hinst hop hrecv =>
      exact CoreStep.clearSlotPtr (blk := rewriteBlock _) (inst := rewriteInst _)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hrecv
    | clearSlotNull hret hblk hinst hop hrecv =>
      rename_i blk inst recv slot
      exact CoreStep.clearSlotNull (blk := rewriteBlock blk) (inst := rewriteInst inst)
        (slot := slot) hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hrecv
    | weakDowngradePtr hret hblk hinst hop hdst hdt hev harc hfw =>
      exact CoreStep.weakDowngradePtr (blk := rewriteBlock _) (inst := rewriteInst _)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hdst hdt hev harc hfw
    | weakUpgrade hret hblk hinst hop hdst hev =>
      exact CoreStep.weakUpgrade (blk := rewriteBlock _) (inst := rewriteInst _)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hdst hev
    | weakRelease hret hblk hinst hop hev =>
      exact CoreStep.weakRelease (blk := rewriteBlock _) (inst := rewriteInst _)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hev
    | scalarOp hret hblk hinst hop hdst hl hr =>
      exact CoreStep.scalarOp (blk := rewriteBlock _) (inst := rewriteInst _)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hdst hl hr
    | zeroInit hret hblk hinst hop hdst =>
      exact CoreStep.zeroInit (blk := rewriteBlock _) (inst := rewriteInst _)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hdst
    | call hret hblk hinst hop hlen hev hor =>
      rw [← rewriteFn_stepCallMult fn]
      exact CoreStep.call (blk := rewriteBlock _) (inst := rewriteInst _)
        hret (getBlock_rewrite hblk) (getInst_rewrite hinst)
        (by simp [rewriteInst, hop, rewriteCoreOp]) hlen hev hor
    | jump hret hblk hend hterm htgt happly =>
      exact CoreStep.jump (blk := rewriteBlock _) (targetBlk := rewriteBlock _)
        hret (getBlock_rewrite hblk)
        (by simpa [rewriteBlock] using hend) hterm (getBlock_rewrite htgt)
        (by rw [rewriteFn_applyBranchArgs]; exact happly)
    | condBranch hret hblk hend hterm hcond htgt happly =>
      exact CoreStep.condBranch (blk := rewriteBlock _) (targetBlk := rewriteBlock _)
        hret (getBlock_rewrite hblk)
        (by simpa [rewriteBlock] using hend) hterm hcond (getBlock_rewrite htgt)
        (by rw [rewriteFn_applyBranchArgs]; exact happly)
    | ret hret hblk hend hterm hev =>
      exact CoreStep.ret (blk := rewriteBlock _)
        hret (getBlock_rewrite hblk)
        (by simpa [rewriteBlock] using hend) hterm hev
    | minorGC U hret => exact CoreStep.minorGC U hret
    | majorGC U hret => exact CoreStep.majorGC U hret
  · intro hstep
    cases hstep with
    | alloc hret hblk hinst hop hdst hfresh =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      exact CoreStep.alloc hret hblk0 hinst0 hop0 hdst hfresh
    | copy hret hblk hinst hop hdst hev =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      exact CoreStep.copy hret hblk0 hinst0 hop0 hdst hev
    | move hret hblk hinst hop hdst hev =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      dsimp only [rewriteInst] at hdst ⊢
      rw [rewriteFn_stepMoveMult]
      exact CoreStep.move (inst := inst0) hret hblk0 hinst0 hop0 hdst hev
    | borrow hret hblk hinst hop hdst hev =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      exact CoreStep.borrow hret hblk0 hinst0 hop0 hdst hev
    | retain hret hblk hinst hop hev =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      rw [rewriteFn_stepRetainMult]
      exact CoreStep.retain hret hblk0 hinst0 hop0 hev
    | release hret hblk hinst hop hev =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      rw [rewriteFn_stepReleaseMult]
      exact CoreStep.release hret hblk0 hinst0 hop0 hev
    | fieldStorePtr hret hblk hinst hop hrecv hval =>
      rename_i blk inst recv val slot mode ann u yv
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      simp only [rewriteInst] at hop
      cases hop0 : inst0.op with
      | fieldStore r0 s0 v0 m0 a0 =>
        rw [hop0] at hop
        simp only [rewriteCoreOp, CoreOp.fieldStore.injEq] at hop
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hop
        have hheap : stepFieldStorePtrHeap TG em st.heap u s0 yv m0 (rewriteStoreAnn a0) =
            stepFieldStorePtrHeap TG em st.heap u s0 yv m0 a0 := by
          unfold stepFieldStorePtrHeap
          rw [effectiveStorePolicy_rewriteStoreAnn]
        rw [rewriteFn_stepFieldStoreMult, hheap]
        exact CoreStep.fieldStorePtr hret hblk0 hinst0 hop0 hrecv hval
      | _ => rw [hop0] at hop; simp only [rewriteCoreOp] at hop; cases hop
    | fieldStoreNull hret hblk hinst hop hrecv hval =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      simp only [rewriteInst] at hop
      cases hop0 : inst0.op with
      | fieldStore r0 s0 v0 m0 a0 =>
        rw [hop0] at hop
        simp only [rewriteCoreOp, CoreOp.fieldStore.injEq] at hop
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hop
        rw [rewriteFn_stepFieldStoreMult]
        exact CoreStep.fieldStoreNull hret hblk0 hinst0 hop0 hrecv hval
      | _ => rw [hop0] at hop; simp only [rewriteCoreOp] at hop; cases hop
    | fieldLoadPtr hret hblk hinst hop hdst hrecv hu hslot =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      dsimp only [rewriteInst] at hdst ⊢
      exact CoreStep.fieldLoadPtr (inst := inst0) hret hblk0 hinst0 hop0 hdst hrecv hu hslot
    | fieldLoadNull hret hblk hinst hop hdst hrecv =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      dsimp only [rewriteInst] at hdst ⊢
      exact CoreStep.fieldLoadNull (inst := inst0) hret hblk0 hinst0 hop0 hdst hrecv
    | borrowFieldLoadPtr hret hblk hinst hop hdst hrecv hu hslot =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      dsimp only [rewriteInst] at hdst ⊢
      exact CoreStep.borrowFieldLoadPtr (inst := inst0) hret hblk0 hinst0 hop0 hdst hrecv hu hslot
    | borrowFieldLoadNull hret hblk hinst hop hdst hrecv =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      dsimp only [rewriteInst] at hdst ⊢
      exact CoreStep.borrowFieldLoadNull (inst := inst0) hret hblk0 hinst0 hop0 hdst hrecv
    | clearSlotPtr hret hblk hinst hop hrecv =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      exact CoreStep.clearSlotPtr hret hblk0 hinst0 hop0 hrecv
    | clearSlotNull hret hblk hinst hop hrecv =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      exact CoreStep.clearSlotNull hret hblk0 hinst0 hop0 hrecv
    | weakDowngradePtr hret hblk hinst hop hdst hdt hev harc hfw =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      exact CoreStep.weakDowngradePtr hret hblk0 hinst0 hop0 hdst hdt hev harc hfw
    | weakUpgrade hret hblk hinst hop hdst hev =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      dsimp only [rewriteInst] at hdst ⊢
      exact CoreStep.weakUpgrade (inst := inst0) hret hblk0 hinst0 hop0 hdst hev
    | weakRelease hret hblk hinst hop hev =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      exact CoreStep.weakRelease hret hblk0 hinst0 hop0 hev
    | scalarOp hret hblk hinst hop hdst hl hr =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      exact CoreStep.scalarOp hret hblk0 hinst0 hop0 hdst hl hr
    | zeroInit hret hblk hinst hop hdst =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      exact CoreStep.zeroInit hret hblk0 hinst0 hop0 hdst
    | call hret hblk hinst hop hlen hev hor =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      simp only [rewriteBlock, List.getElem?_map, Option.map_eq_some_iff] at hinst
      obtain ⟨inst0, hinst0, rfl⟩ := hinst
      have hop0 := rewriteCoreOp_eq_nonFieldStore (fun _ _ _ _ _ h => by cases h) hop
      dsimp only [rewriteInst] at ⊢
      rw [rewriteFn_stepCallMult]
      exact CoreStep.call (inst := inst0) hret hblk0 hinst0 hop0 hlen hev hor
    | jump hret hblk hend hterm htgt happly =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk htgt
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      obtain ⟨tblk0, htblk0, rfl⟩ := htgt
      rw [rewriteFn_applyBranchArgs] at happly
      exact CoreStep.jump hret hblk0 (by simpa [rewriteBlock] using hend) hterm htblk0 happly
    | condBranch hret hblk hend hterm hcond htgt happly =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk htgt
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      obtain ⟨tblk0, htblk0, rfl⟩ := htgt
      rw [rewriteFn_applyBranchArgs] at happly
      exact CoreStep.condBranch hret hblk0 (by simpa [rewriteBlock] using hend) hterm hcond htblk0 happly
    | ret hret hblk hend hterm hev =>
      simp only [rewriteFunctionFreshToUnique, List.getElem?_map, Option.map_eq_some_iff] at hblk
      obtain ⟨blk0, hblk0, rfl⟩ := hblk
      exact CoreStep.ret hret hblk0 (by simpa [rewriteBlock] using hend) hterm hev
    | minorGC U hret => exact CoreStep.minorGC U hret
    | majorGC U hret => exact CoreStep.majorGC U hret

/-- **Trace-Level Operational Identity (`coreTrace_rewriteFreshToUnique_iff`)**:
    `fn` and `rewriteFunctionFreshToUnique fn` admit the exact same set of execution traces. -/
theorem coreTrace_rewriteFreshToUnique_iff {TG : TypeGraph} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} {tr : List ExecState} :
    CoreTrace TG oracle em fn tr ↔
      CoreTrace TG oracle em (rewriteFunctionFreshToUnique fn) tr := by
  constructor
  · intro ht
    induction ht with
    | single st => exact CoreTrace.single st
    | snoc _ hstep ih => exact CoreTrace.snoc ih (coreStep_rewriteFreshToUnique_iff.mp hstep)
  · intro ht
    induction ht with
    | single st => exact CoreTrace.single st
    | snoc _ hstep ih => exact CoreTrace.snoc ih (coreStep_rewriteFreshToUnique_iff.mpr hstep)

private theorem initFrameInv_rewriteFreshToUnique {TG : TypeGraph} {FS : FieldSchema TG}
    {fn : CoreFunction} {st0 : ExecState} (hinit : InitFrameInv TG FS fn st0) :
    InitFrameInv TG FS (rewriteFunctionFreshToUnique fn) st0 :=
  { pc_entry := hinit.pc_entry
    wf := hinit.wf
    weak_flag := hinit.weak_flag
    heap_slots_typed := hinit.heap_slots_typed
    fresh_bounds := hinit.fresh_bounds
    regs_bounded := hinit.regs_bounded
    weakTys_ok := hinit.weakTys_ok
    root_partition := by
      intro o
      have h := hinit.root_partition o
      unfold regRootCount at h ⊢
      have hmap : ((List.range fn.numRegs).map fun r =>
          if (rewriteFunctionFreshToUnique fn).stripCopyAliases r == r &&
            st0.regs r == some (.ptr o) then st0.ownedMult r else 0) =
          ((List.range fn.numRegs).map fun r =>
            if fn.stripCopyAliases r == r && st0.regs r == some (.ptr o) then st0.ownedMult r else 0) := by
        congr 1; funext r; rw [rewriteFn_stripCopyAliases]
      have hnr : (rewriteFunctionFreshToUnique fn).numRegs = fn.numRegs := rfl
      rw [hnr, hmap]
      exact h
    params_init := by
      intro i p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hinit.params_init i p hp
      refine ⟨h1, h2, h3, h4, fun hsp hmu => ?_⟩
      obtain ⟨hm1, huniq⟩ := h5 hsp hmu
      refine ⟨hm1, fun o ho => ?_⟩
      obtain ⟨hg, hext, hnoalias⟩ := huniq o ho
      refine ⟨hg, hext, fun r' hr' hne => ?_⟩
      rw [rewriteFn_stripCopyAliases] at hne
      exact hnoalias r' hr' hne
    zeroInit_init := by
      intro r hr hzi
      rw [rewriteFn_isZeroInitReg] at hzi
      exact hinit.zeroInit_init r hr hzi
    nonparam_init := hinit.nonparam_init }

/-- **End-to-End Core-IR Witness-Rewriting Soundness & Completeness Theorem
    (`theorem_rewriteFreshToUnique_sound_and_complete`)**:
    For ANY Core-IR function `fn` accepted by `checkFunction TG FS`, rewriting every
    `.freshDisjoint` certificate to `.uniqueOwnedDisjoint` yields `fn' = rewriteFunctionFreshToUnique fn`
    such that:
    1. `checkFunction TG FS fn' = true` (checker-accepted with zero `.freshDisjoint` witnesses);
    2. `fn'` and `fn` share the exact same operational traces `CoreTrace`;
    3. Every reachable state along any trace preserves `FrameInv`, `WF` (including `IsDFVS`), and
       full `MajorGC` completeness (`U(σ*) = ∅`, `verifyFullRescanGammaCount = 0`) under any
       admissible `SurvivorOperator U`. -/
theorem theorem_rewriteFreshToUnique_sound_and_complete {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (U : SurvivorOperator TG)
    (hchk : checkFunction TG FS fn = true)
    (hstrong_slots : StrongSlotsTyped TG FS)
    (horacle : CallOracleSound TG FS oracle)
    (horacle_extra : CallOracleExtra TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinit : InitFrameInv TG FS fn (tr[0]'(ht.nonempty))) :
    let fn' := rewriteFunctionFreshToUnique fn
    checkFunction TG FS fn' = true ∧
    CoreTrace TG oracle em fn' tr ∧
    ∀ k (hk : k < tr.length),
      FrameInv TG FS fn' tr[k] ∧ WF TG tr[k].heap ∧
      (∀ o, ¬ SafeState.Unreachable TG (majorGC TG U tr[k].heap).1 o) ∧
      verifyFullRescanGammaCount TG (dirtySeedMajorGC TG U tr[k].heap).1 = 0 := by
  intro fn'
  have hchk' : checkFunction TG FS fn' = true := checkFunction_rewriteFreshToUnique hchk
  have ht' : CoreTrace TG oracle em fn' tr := coreTrace_rewriteFreshToUnique_iff.mp ht
  have hinit' : InitFrameInv TG FS fn' (tr[0]'(ht'.nonempty)) := initFrameInv_rewriteFreshToUnique hinit
  refine ⟨hchk', ht', fun k hk => ?_⟩
  have htr := theorem_1_checker_soundness_trace hchk' hstrong_slots horacle horacle_extra ht' hinit' k hk
  have hgc := theorem_1_checked_majorGC_complete U hchk' hstrong_slots horacle horacle_extra ht' hinit' hk
  exact ⟨htr.1, htr.2.1, hgc.2.1, hgc.2.2.2.2.2.2⟩

end WholeFunctionRewriting

/-! ## 4. Concrete Strictness Separation (`UniqueOwnedDisjoint ⊄ FreshDisjoint` in `CoreIR.lean`) -/

section StrictnessSeparation

/-- Minimal closed-world `FieldSchema` for `ceNodeTG` (`Node = 0`, single cyclic slot `0 : Node`). -/
def subsumptionFS : FieldSchema ceNodeTG where
  allNominalTypes := [0]
  maxSubDepth := 1
  subtype_complete := fun sub base hsub => by
    cases hsub with
    | refl => simp [isSubtypeBool]
    | step hsup _ => simp [ceNodeTG] at hsup
  closed_subtypes_mem := fun R' T_rx hmem hsub _ => by
    cases hsub with
    | refl => exact hmem
    | step hsup _ => simp [ceNodeTG] at hsup
  slotTy := fun t s => if t == 0 && s == 0 then some (.nominal 0) else none
  slotTy_dom := fun t s => by
    by_cases ht : t = 0 <;> by_cases hs : s = 0 <;> simp [ceNodeTG, ht, hs]
  slotTy_inherit := fun sub base s T hsub hslot => by
    cases hsub with
    | refl => exact hslot
    | step hsup _ => simp [ceNodeTG] at hsup
  prim_slot_depth := fun t s _ hprim hslot => by
    by_cases ht : t = 0
    · subst ht; simp [ceNodeTG] at hprim
    · simp [ht] at hslot
  prim_no_open_slot := fun t s _ hopen => by
    by_cases ht : t = 0 <;> by_cases hs : s = 0 <;> simp [ht, hs] at hopen
  nonprim_slot_edge := fun t s T_slot _ hslot _ => by
    by_cases ht : t = 0 <;> by_cases hs : s = 0 <;> simp [ht, hs] at hslot
    subst ht; subst hslot
    exact ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩
  open_slot_edge := fun t s _ hopen => by
    by_cases ht : t = 0 <;> by_cases hs : s = 0 <;> simp [ht, hs] at hopen
  nonprim_slot_src_nonprim := fun t s _ hslot _ => by
    by_cases ht : t = 0 <;> by_cases hs : s = 0 <;> simp [ht, hs] at hslot
    subst ht; decide
  prim_subtype_eq := fun sub base _ hsub => by
    cases hsub with
    | refl => rfl
    | step hsup _ => simp [ceNodeTG] at hsup

/-- Helper constructing the in-place-mutated fresh receiver function parameterized by the
    second store's `AcyclicWitnessReason`:
      `param r0 : Move Node`
      `i0: r1 := Alloc(Node)`
      `i1: FieldStore(r1, slot0, constNull, copy, barrier)`   (in-place write on `r1`!)
      `i2: FieldStore(r1, slot0, r0, copy, elide(reason))`    (second write on `r1`)
      `ret r1`
    Because `i1` writes in-place to `r1`, `allowWriteInPlace = false` (R4) rejects `i2` while
    `allowWriteInPlace = true` (R5) accepts `i2`. -/
def mkInPlaceWriteFn (r2 : AcyclicWitnessReason) : CoreFunction where
  params := [⟨0, .nominal 0, .move⟩]
  retTy := .nominal 0
  retOwn := .owned
  blocks := [{
    params := []
    insts := [
      ⟨some 1, .nominal 0, .alloc 0, 0, 1⟩,
      ⟨none, .scalar, .fieldStore (.reg 1) 0 .constNull .copy .barrier, 1, 2⟩,
      ⟨none, .scalar, .fieldStore (.reg 1) 0 (.reg 0) .copy
        (.elide ⟨.reg 1, .reg 0, 2, r2⟩), 2, 3⟩
    ]
    term := .ret (.reg 1)
  }]
  numRegs := 2
  regTy := fun _ => .nominal 0
  regDef := fun r => if r == 0 then some (.param 0) else if r == 1 then some (.inst ⟨0, 0⟩) else none
  dom := fun _ => [0]
  linIn := fun _ r => if r == 0 then .owned 1 else .uninit

/-- Strictness Separation 1a: in-place-mutated fresh receiver is REJECTED by R4 (`FreshDisjoint`). -/
theorem test_sep_inPlaceWrite_fresh_rejected :
    checkFunction ceNodeTG subsumptionFS
      (mkInPlaceWriteFn (.freshDisjoint ⟨0, 0⟩ .receiverFreshAfterValue)) = false := by
  decide

/-- Strictness Separation 1b: the exact same in-place-mutated fresh receiver is ACCEPTED by R5
    (`UniqueOwnedDisjoint`), proving `FreshDisjoint ⊂ UniqueOwnedDisjoint` on `allowWriteInPlace`. -/
theorem test_sep_inPlaceWrite_unique_accepted :
    checkFunction ceNodeTG subsumptionFS
      (mkInPlaceWriteFn (.uniqueOwnedDisjoint .receiverFreshAfterValue)) = true := by
  decide

/-- Helper constructing a `MoveUnique` parameter receiver function parameterized by the store's
    `AcyclicWitnessReason`:
      `param r0 : MoveUnique Node, r1 : Move Node`
      `i0: FieldStore(r0, slot0, r1, copy, elide(reason))`
      `ret r0` -/
def mkMoveUniqueParamFn (reason : AcyclicWitnessReason) : CoreFunction where
  params := [⟨0, .nominal 0, .moveUnique⟩, ⟨1, .nominal 0, .move⟩]
  retTy := .nominal 0
  retOwn := .owned
  blocks := [{
    params := []
    insts := [
      ⟨none, .scalar, .fieldStore (.reg 0) 0 (.reg 1) .copy
        (.elide ⟨.reg 0, .reg 1, 0, reason⟩), 0, 1⟩
    ]
    term := .ret (.reg 0)
  }]
  numRegs := 2
  regTy := fun _ => .nominal 0
  regDef := fun r => if r == 0 then some (.param 0) else if r == 1 then some (.param 1) else none
  dom := fun _ => [0]
  linIn := fun _ r => if r == 0 || r == 1 then .owned 1 else .uninit

/-- Strictness Separation 2a: `MoveUnique` parameter receiver is REJECTED by R4 (`FreshDisjoint`). -/
theorem test_sep_moveUniqueParam_fresh_rejected :
    checkFunction ceNodeTG subsumptionFS
      (mkMoveUniqueParamFn (.freshDisjoint ⟨0, 0⟩ .uniqueReceiverDistinctOwner)) = false := by
  decide

/-- Strictness Separation 2b: the exact same `MoveUnique` parameter receiver is ACCEPTED by R5
    (`UniqueOwnedDisjoint`), proving `FreshDisjoint ⊂ UniqueOwnedDisjoint` on parameter origin. -/
theorem test_sep_moveUniqueParam_unique_accepted :
    checkFunction ceNodeTG subsumptionFS
      (mkMoveUniqueParamFn (.uniqueOwnedDisjoint .uniqueReceiverDistinctOwner)) = true := by
  decide

end StrictnessSeparation

end SSCC.CoreIR
