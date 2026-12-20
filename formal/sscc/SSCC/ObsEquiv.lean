import SSCC.CoreIR

/-!
# SSCC.ObservationalEquivalence — Theorems 2A & 2B (Lockstep & Async-GC Bisimulation)

Self-contained, kernel-verified Observational Equivalence proofs for Core-IR checked barrier
elimination (`elideMode = true` vs. all-barrier `elideMode = false`), ready to splice into
`SSCC/VerifierSoundness.lean` (or import directly on top of `SSCC.CoreIR`).

Mechanizes:
1. **`HeapWitnessEquiv` Structural Bisimulation**:
   - Full equivalence relation (`refl`, `symm`, `trans`), exact `G_heap` edge/in-degree/reachability
     preservation, `arcChildren` list-equality, and preservation across EVERY mutator operation
     (`execAlloc`, `execAddRoot`, `cascadeRelease`, `execDropRoot`, `execStoreMoveNullOrOOB`,
     `execStoreCopy` / `execStoreMove` under arbitrary policies `π₁, π₂`, `execClearSlot`,
     `execWeakDowngradeCore`, `execWeakUpgrade`, `execWeakRelease`), `CallOracleSound.obs_equiv_full`,
     and synchronized `MajorGC` across arbitrary admissible `SurvivorOperator`s `U₁, U₂`.
2. **Theorem 2A (`theorem_2A_lockstep_step`, `theorem_2A_lockstep_obs_equiv`)**:
   - Lockstep full-heap bisimulation: running with `elideMode = true` vs. `elideMode = false`
     across all mutator steps (including weak references and calls) and synchronized `MajorGC`
     produces identical PCs (`blk`, `idx`), register maps (`regs`), ownership multiplicities,
     return values (`returned`), live heap graphs, reachable subgraphs, and weak control blocks,
     differing ONLY in conservative witness sets (`sNew`, `sOld`, `inWitness`, `allocCtr`).
3. **`ReachObsEquiv` Asynchronous GC-Stuttering Bisimulation**:
   - Full equivalence relation (`refl`, `symm`, `trans`), stuttering invariance under independent
     asynchronous `MinorGC` and `MajorGC` (`minorGC_reachObsEquiv`, `majorGC_reachObsEquiv`),
     `cascadeRelease_reachObsEquiv`, and preservation across all strong mutator operations
     (`execAlloc`, `execAddRoot`, `execDropRoot`, `execStoreCopy`, `execStoreMove`,
     `execStoreMoveNullOrOOB`, `execClearSlot`, `CallOracleSound.obs_equiv_reach`).
4. **Theorem 2B (`theorem_2B_async_gc_stutter_left`, `theorem_2B_async_gc_stutter_right`,
   `theorem_2B_strong_step`, `theorem_2B_async_gc_obs_equiv`)**:
   - Even when `MinorGC` or `MajorGC` executes independently and asynchronously on either side
     (reclaiming different subsets of unreachable garbage `U(σ)`), strong mutator steps and
     asynchronous collections preserve `ExecReachObsEquiv`, identical control flow, identical
     reachable heap graphs, and identical return values / observable scalars.

Kernel-verified using only standard Lean 4 core logic (no holes or extra assumptions).
-/

namespace SSCC.CoreIR

open SSCC

/-! ## 1. `HeapWitnessEquiv` Structural Properties & Mutator / `MajorGC` Preservation -/

section HeapWitnessEquivSection

theorem HeapWitnessEquiv.refl (TG : TypeGraph) (σ : SafeState) :
    HeapWitnessEquiv TG σ σ where
  live_iff := fun _ => Iff.rfl
  roots_eq := rfl
  weakIds_iff := fun _ => Iff.rfl
  weakCB_eq := rfl
  heap_obs := fun _ _ _ h1 h2 => by
    rw [h1] at h2; cases h2
    exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩

theorem HeapWitnessEquiv.symm {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) : HeapWitnessEquiv TG σ₂ σ₁ where
  live_iff := fun o => (h.live_iff o).symm
  roots_eq := h.roots_eq.symm
  weakIds_iff := fun cb => (h.weakIds_iff cb).symm
  weakCB_eq := h.weakCB_eq.symm
  heap_obs := fun o r₂ r₁ h2 h1 => by
    have ⟨hty, himm, hrc, hsl, hhw⟩ := h.heap_obs o r₁ r₂ h1 h2
    exact ⟨hty.symm, himm.symm, fun h2f => (hrc (himm.symm ▸ h2f)).symm, hsl.symm, hhw.symm⟩

theorem HeapWitnessEquiv.trans {TG : TypeGraph} {σ₁ σ₂ σ₃ : SafeState}
    (h12 : HeapWitnessEquiv TG σ₁ σ₂) (h23 : HeapWitnessEquiv TG σ₂ σ₃) :
    HeapWitnessEquiv TG σ₁ σ₃ where
  live_iff := fun o => (h12.live_iff o).trans (h23.live_iff o)
  roots_eq := h12.roots_eq.trans h23.roots_eq
  weakIds_iff := fun cb => (h12.weakIds_iff cb).trans (h23.weakIds_iff cb)
  weakCB_eq := h12.weakCB_eq.trans h23.weakCB_eq
  heap_obs := fun o r₁ r₃ h1 h3 => by
    have hlive1 : o ∈ σ₁.liveIds := (σ₁.heap_dom o).mp (by simp [h1])
    have hsome2 : (σ₂.heap o).isSome := (σ₂.heap_dom o).mpr ((h12.live_iff o).mp hlive1)
    cases h2 : σ₂.heap o with
    | none => simp [h2] at hsome2
    | some r₂ =>
      have ⟨hty1, himm1, hrc1, hsl1, hhw1⟩ := h12.heap_obs o r₁ r₂ h1 h2
      have ⟨hty2, himm2, hrc2, hsl2, hhw2⟩ := h23.heap_obs o r₂ r₃ h2 h3
      exact ⟨hty1.trans hty2, himm1.trans himm2,
        fun hf => (hrc1 hf).trans (hrc2 (himm1 ▸ hf)),
        hsl1.trans hsl2, hhw1.trans hhw2⟩

theorem HeapWitnessEquiv.heap_some_iff {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (o : ObjId) :
    (σ₁.heap o).isSome ↔ (σ₂.heap o).isSome :=
  (σ₁.heap_dom o).trans ((h.live_iff o).trans (σ₂.heap_dom o).symm)

theorem HeapWitnessEquiv.heap_none_iff {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (o : ObjId) :
    σ₁.heap o = none ↔ σ₂.heap o = none := by
  constructor
  · intro h1
    cases h2 : σ₂.heap o with
    | none => rfl
    | some _ =>
      have := (h.heap_some_iff o).mpr (by simp [h2])
      simp [h1] at this
  · intro h2
    cases h1 : σ₁.heap o with
    | none => rfl
    | some _ =>
      have := (h.heap_some_iff o).mp (by simp [h1])
      simp [h2] at this

theorem HeapWitnessEquiv.isArc_eq {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (o : ObjId) :
    σ₁.isArc o = σ₂.isArc o := by
  unfold SafeState.isArc
  cases h1 : σ₁.heap o with
  | none =>
    rw [(h.heap_none_iff o).mp h1]
  | some r₁ =>
    have hsome2 : (σ₂.heap o).isSome := (h.heap_some_iff o).mp (by simp [h1])
    cases h2 : σ₂.heap o with
    | none => simp [h2] at hsome2
    | some r₂ =>
      have ⟨_, himm, _, _, _⟩ := h.heap_obs o r₁ r₂ h1 h2
      simp [himm]

theorem HeapWitnessEquiv.edges_iff {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (e : Edge ObjId SlotId) :
    e ∈ (σ₁.G_heap TG).edges ↔ e ∈ (σ₂.G_heap TG).edges := by
  simp only [SafeState.G_heap, SafeState.mem_heapEdges_iff]
  constructor
  · rintro ⟨r₁, hr₁, hs, hval, hdst⟩
    have hsome2 : (σ₂.heap e.src).isSome := (h.heap_some_iff e.src).mp (by simp [hr₁])
    cases hr₂ : σ₂.heap e.src with
    | none => simp [hr₂] at hsome2
    | some r₂ =>
      have ⟨hty, _, _, hsl, _⟩ := h.heap_obs e.src r₁ r₂ hr₁ hr₂
      exact ⟨r₂, rfl, hty ▸ hs, hsl ▸ hval, (h.live_iff e.dst).mp hdst⟩
  · rintro ⟨r₂, hr₂, hs, hval, hdst⟩
    have hsome1 : (σ₁.heap e.src).isSome := (h.heap_some_iff e.src).mpr (by simp [hr₂])
    cases hr₁ : σ₁.heap e.src with
    | none => simp [hr₁] at hsome1
    | some r₁ =>
      have ⟨hty, _, _, hsl, _⟩ := h.heap_obs e.src r₁ r₂ hr₁ hr₂
      exact ⟨r₁, rfl, hty.symm ▸ hs, hsl.symm ▸ hval, (h.live_iff e.dst).mpr hdst⟩

theorem HeapWitnessEquiv.edges_length_eq {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) :
    (σ₁.G_heap TG).edges.length = (σ₂.G_heap TG).edges.length :=
  list_filter_length_eq_of_perm_mem (σ₁.G_heap TG).edges_nodup (σ₂.G_heap TG).edges_nodup h.edges_iff

theorem HeapWitnessEquiv.inDeg_eq {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (o : ObjId) :
    inDeg (σ₁.G_heap TG) o = inDeg (σ₂.G_heap TG) o := by
  unfold inDeg
  apply list_filter_length_eq_of_perm_mem
    (list_nodup_filter (σ₁.G_heap TG).edges_nodup _)
    (list_nodup_filter (σ₂.G_heap TG).edges_nodup _)
  intro e
  simp only [List.mem_filter, decide_eq_true_eq, h.edges_iff e]

theorem HeapWitnessEquiv.reach_iff {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (o : ObjId) :
    SafeState.Reach_heap TG σ₁ o ↔ SafeState.Reach_heap TG σ₂ o := by
  unfold SafeState.Reach_heap ReachSet SafeState.rootSupp
  have h12 : ∀ e ∈ (σ₁.G_heap TG).edges, e ∈ (σ₂.G_heap TG).edges := fun e he => (h.edges_iff e).mp he
  have h21 : ∀ e ∈ (σ₂.G_heap TG).edges, e ∈ (σ₁.G_heap TG).edges := fun e he => (h.edges_iff e).mpr he
  constructor
  · rintro ⟨hl, r, hr, hpath⟩
    exact ⟨(h.live_iff o).mp hl, r, h.roots_eq ▸ hr, hpath.mono h12⟩
  · rintro ⟨hl, r, hr, hpath⟩
    exact ⟨(h.live_iff o).mpr hl, r, h.roots_eq.symm ▸ hr, hpath.mono h21⟩

theorem HeapWitnessEquiv.toReachObsEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) : ReachObsEquiv TG σ₁ σ₂ where
  roots_eq := h.roots_eq
  reach_iff := h.reach_iff
  reach_obs := fun o _ r₁ r₂ h1 h2 => by
    have ⟨hty, himm, _, hsl, hhw⟩ := h.heap_obs o r₁ r₂ h1 h2
    exact ⟨hty, himm, hsl, hhw⟩

theorem HeapWitnessEquiv.objStrongEdges_eq {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (z : ObjId) :
    SafeState.objStrongEdges TG σ₁ z = SafeState.objStrongEdges TG σ₂ z := by
  unfold SafeState.objStrongEdges
  cases h1 : σ₁.heap z with
  | none =>
    rw [(h.heap_none_iff z).mp h1]
  | some r₁ =>
    have hsome2 : (σ₂.heap z).isSome := (h.heap_some_iff z).mp (by simp [h1])
    cases h2 : σ₂.heap z with
    | none => simp [h2] at hsome2
    | some r₂ =>
      have ⟨hty, _, _, hsl, _⟩ := h.heap_obs z r₁ r₂ h1 h2
      dsimp only
      rw [hty, hsl]
      congr 1
      funext s
      cases r₂.slots s with
      | none => rfl
      | some val =>
        cases val with
        | null => rfl
        | scalar => rfl
        | ptr v =>
          by_cases hv : v ∈ σ₁.liveIds
          · simp [hv, (h.live_iff v).mp hv]
          · have hv2 : v ∉ σ₂.liveIds := fun h2v => hv ((h.live_iff v).mpr h2v)
            simp [hv, hv2]

theorem HeapWitnessEquiv.arcChildren_eq {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (z : ObjId) :
    SafeState.arcChildren TG σ₁ z = SafeState.arcChildren TG σ₂ z := by
  unfold SafeState.arcChildren
  rw [h.objStrongEdges_eq z]
  congr 1
  congr 1
  funext e
  exact h.isArc_eq e.dst

/-- `SafeState.recordWitness` preserves `HeapWitnessEquiv` (witness-only modification). -/
theorem recordWitness_heapWitnessEquiv {TG : TypeGraph} (σ : SafeState) (u : ObjId) :
    HeapWitnessEquiv TG σ (σ.recordWitness u) := by
  unfold SafeState.recordWitness
  split
  · exact HeapWitnessEquiv.refl TG σ
  · refine {
      live_iff := fun _ => Iff.rfl
      roots_eq := rfl
      weakIds_iff := fun _ => Iff.rfl
      weakCB_eq := rfl
      heap_obs := fun o r₁ r₂ h1 h2 => by
        simp only [SafeState.updateObj] at h2
        by_cases hou : o = u
        · subst hou
          simp only [ite_true, h1, Option.map_some, Option.some.injEq] at h2
          subst h2; exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩
        · simp only [hou, ite_false, h1, Option.some.injEq] at h2
          subst h2; exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩
    }

/-- `micro5_witnessBarrier` preserves `HeapWitnessEquiv` for ANY barrier policy `π`. -/
theorem micro5_witnessBarrier_heapWitnessEquiv {TG : TypeGraph} (σ : SafeState)
    (u : ObjId) (y : Val) (π : StoreBarrierPolicy) :
    HeapWitnessEquiv TG σ (micro5_witnessBarrier TG σ u y π) := by
  unfold micro5_witnessBarrier
  cases π with
  | elide => exact HeapWitnessEquiv.refl TG σ
  | barrier =>
    cases y with
    | null | scalar => exact HeapWitnessEquiv.refl TG σ
    | ptr _ =>
      dsimp only
      split
      · exact recordWitness_heapWitnessEquiv σ u
      · exact HeapWitnessEquiv.refl TG σ

theorem execAlloc_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) {o : ObjId}
    (hf1 : o ∉ σ₁.liveIds) (hf2 : o ∉ σ₂.liveIds) (t : TypeId) :
    HeapWitnessEquiv TG (execAlloc TG σ₁ o hf1 t) (execAlloc TG σ₂ o hf2 t) where
  live_iff := fun x => by
    simp only [execAlloc, List.mem_cons, h.live_iff x]
  roots_eq := by
    funext x; simp only [execAlloc, h.roots_eq]
  weakIds_iff := h.weakIds_iff
  weakCB_eq := h.weakCB_eq
  heap_obs := fun x r₁ r₂ h1 h2 => by
    simp only [execAlloc] at h1 h2
    by_cases hxo : x = o
    · subst hxo
      simp only [ite_true, Option.some.injEq] at h1 h2
      subst h1; subst h2
      exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩
    · simp only [hxo, ite_false] at h1 h2
      exact h.heap_obs x r₁ r₂ h1 h2

theorem incRoot_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (o : ObjId) :
    HeapWitnessEquiv TG (σ₁.incRoot o) (σ₂.incRoot o) where
  live_iff := h.live_iff
  roots_eq := by funext x; simp only [SafeState.incRoot, h.roots_eq]
  weakIds_iff := h.weakIds_iff
  weakCB_eq := h.weakCB_eq
  heap_obs := h.heap_obs

theorem decRoot_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (o : ObjId) :
    HeapWitnessEquiv TG (σ₁.decRoot o) (σ₂.decRoot o) where
  live_iff := h.live_iff
  roots_eq := by funext x; simp only [SafeState.decRoot, h.roots_eq]
  weakIds_iff := h.weakIds_iff
  weakCB_eq := h.weakCB_eq
  heap_obs := h.heap_obs

theorem setRc_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (o : ObjId) (k : Nat) :
    HeapWitnessEquiv TG (σ₁.setRc o k) (σ₂.setRc o k) where
  live_iff := h.live_iff
  roots_eq := h.roots_eq
  weakIds_iff := h.weakIds_iff
  weakCB_eq := h.weakCB_eq
  heap_obs := fun x r₁ r₂ h1 h2 => by
    simp only [SafeState.setRc, SafeState.updateObj] at h1 h2
    by_cases hxo : x = o
    · subst hxo
      simp only [ite_true, Option.map_eq_some_iff] at h1 h2
      obtain ⟨r10, hr10, rfl⟩ := h1
      obtain ⟨r20, hr20, rfl⟩ := h2
      have ⟨hty, himm, _, hsl, hhw⟩ := h.heap_obs x r10 r20 hr10 hr20
      exact ⟨hty, himm, fun _ => rfl, hsl, hhw⟩
    · simp only [hxo, ite_false] at h1 h2
      exact h.heap_obs x r₁ r₂ h1 h2

theorem setSlot_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (u : ObjId) (s : SlotId) (y : Val) :
    HeapWitnessEquiv TG (σ₁.setSlot u s y) (σ₂.setSlot u s y) where
  live_iff := h.live_iff
  roots_eq := h.roots_eq
  weakIds_iff := h.weakIds_iff
  weakCB_eq := h.weakCB_eq
  heap_obs := fun x r₁ r₂ h1 h2 => by
    simp only [SafeState.setSlot, SafeState.updateObj] at h1 h2
    by_cases hxu : x = u
    · subst hxu
      simp only [ite_true, Option.map_eq_some_iff] at h1 h2
      obtain ⟨r10, hr10, rfl⟩ := h1
      obtain ⟨r20, hr20, rfl⟩ := h2
      have ⟨hty, himm, hrc, hsl, hhw⟩ := h.heap_obs x r10 r20 hr10 hr20
      refine ⟨hty, himm, hrc, ?_, hhw⟩
      funext s'; simp [hsl]
    · simp only [hxu, ite_false] at h1 h2
      exact h.heap_obs x r₁ r₂ h1 h2

theorem deleteObj_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (z : ObjId) :
    HeapWitnessEquiv TG (σ₁.deleteObj z) (σ₂.deleteObj z) where
  live_iff := fun x => by
    simp only [SafeState.deleteObj, List.mem_filter, decide_eq_true_eq, h.live_iff x]
  roots_eq := h.roots_eq
  weakIds_iff := h.weakIds_iff
  weakCB_eq := by
    funext cb; simp only [SafeState.deleteObj, h.weakCB_eq]
  heap_obs := fun x r₁ r₂ h1 h2 => by
    simp only [SafeState.deleteObj] at h1 h2
    by_cases hxz : x = z
    · simp [hxz] at h1
    · simp only [hxz, ite_false] at h1 h2
      exact h.heap_obs x r₁ r₂ h1 h2

theorem execAddRoot_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (o : ObjId) :
    HeapWitnessEquiv TG (execAddRoot σ₁ o) (execAddRoot σ₂ o) := by
  unfold execAddRoot
  cases h1 : σ₁.heap o with
  | none =>
    rw [(h.heap_none_iff o).mp h1]
    exact incRoot_heapWitnessEquiv h o
  | some r₁ =>
    have hsome2 : (σ₂.heap o).isSome := (h.heap_some_iff o).mp (by simp [h1])
    cases h2 : σ₂.heap o with
    | none => simp [h2] at hsome2
    | some r₂ =>
      have ⟨_, himm, hrc, _, _⟩ := h.heap_obs o r₁ r₂ h1 h2
      dsimp only
      cases hi : r₁.immortal with
      | true =>
        have hi2 : r₂.immortal = true := himm.symm.trans hi
        simp only [hi2, ite_true]
        exact incRoot_heapWitnessEquiv h o
      | false =>
        have hi2 : r₂.immortal = false := himm.symm.trans hi
        simp only [hi2, Bool.false_eq_true, ite_false, hrc hi]
        exact setRc_heapWitnessEquiv (incRoot_heapWitnessEquiv h o) o (r₂.rc + 1)

theorem micro1_copy_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (y : Val) :
    HeapWitnessEquiv TG (micro1_copy σ₁ y) (micro1_copy σ₂ y) := by
  unfold micro1_copy
  cases y with
  | null | scalar => exact h
  | ptr v =>
    dsimp only
    cases h1 : σ₁.heap v with
    | none =>
      rw [(h.heap_none_iff v).mp h1]; exact h
    | some r₁ =>
      have hsome2 : (σ₂.heap v).isSome := (h.heap_some_iff v).mp (by simp [h1])
      cases h2 : σ₂.heap v with
      | none => simp [h2] at hsome2
      | some r₂ =>
        have ⟨_, himm, hrc, _, _⟩ := h.heap_obs v r₁ r₂ h1 h2
        dsimp only
        cases hi : r₁.immortal with
        | true =>
          have hi2 : r₂.immortal = true := himm.symm.trans hi
          simp only [hi2, ite_true]; exact h
        | false =>
          have hi2 : r₂.immortal = false := himm.symm.trans hi
          simp only [hi2, Bool.false_eq_true, ite_false, hrc hi]
          exact setRc_heapWitnessEquiv h v (r₂.rc + 1)

theorem micro1_move_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (y : Val) :
    HeapWitnessEquiv TG (micro1_move σ₁ y) (micro1_move σ₂ y) := by
  unfold micro1_move
  cases y with
  | null | scalar => exact h
  | ptr v => exact decRoot_heapWitnessEquiv h v

theorem micro2_loadOld_eq_of_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (u : ObjId) (s : SlotId) :
    micro2_loadOld σ₁ u s = micro2_loadOld σ₂ u s := by
  unfold micro2_loadOld
  cases h1 : σ₁.heap u with
  | none => rw [(h.heap_none_iff u).mp h1]
  | some r₁ =>
    have hsome2 : (σ₂.heap u).isSome := (h.heap_some_iff u).mp (by simp [h1])
    cases h2 : σ₂.heap u with
    | none => simp [h2] at hsome2
    | some r₂ =>
      have ⟨_, _, _, hsl, _⟩ := h.heap_obs u r₁ r₂ h1 h2
      dsimp only
      rw [hsl]

private theorem cascadeReleaseFuel_heapWitnessEquiv {TG : TypeGraph} :
    ∀ fuel (σ₁ σ₂ : SafeState) (Q : List ObjId) (p1 p2 : List ObjId) (c1 c2 f1 f2 : Nat),
      HeapWitnessEquiv TG σ₁ σ₂ →
      (∀ x ∈ Q, ∀ r, σ₁.heap x = some r → r.immortal = false) →
      HeapWitnessEquiv TG
        (cascadeReleaseFuel TG fuel σ₁ Q p1 c1 f1).1
        (cascadeReleaseFuel TG fuel σ₂ Q p2 c2 f2).1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ h _; exact h
  | succ fuel ih =>
    intro σ₁ σ₂ Q p1 p2 c1 c2 f1 f2 h hQ
    cases Q with
    | nil => exact h
    | cons z rest =>
      dsimp only [cascadeReleaseFuel, cascadeStep]
      by_cases h1n : σ₁.heap z = none
      · have h2n : σ₂.heap z = none := (h.heap_none_iff z).mp h1n
        simp only [h1n, h2n]
        exact ih σ₁ σ₂ rest _ _ _ _ _ _ h (fun x hx => hQ x (List.mem_cons_of_mem z hx))
      · obtain ⟨r₁, h1⟩ := Option.ne_none_iff_exists'.mp h1n
        have hsome2 : (σ₂.heap z).isSome := (h.heap_some_iff z).mp (by simp [h1])
        obtain ⟨r₂, h2⟩ := Option.isSome_iff_exists.mp hsome2
        have himm1 : r₁.immortal = false := hQ z (List.mem_cons_self ..) r₁ h1
        have ⟨_, _, hrc, _, _⟩ := h.heap_obs z r₁ r₂ h1 h2
        have hrc_eq : r₁.rc = r₂.rc := hrc himm1
        simp only [h1, h2]
        rw [hrc_eq]
        by_cases hgt : r₂.rc > 1
        · simp only [hgt, ite_true]
          apply ih _ _ rest _ _ _ _ _ _ (setRc_heapWitnessEquiv h z (r₂.rc - 1))
          intro x hx r hr
          simp only [SafeState.setRc, SafeState.updateObj] at hr
          by_cases hxz : x = z
          · subst hxz
            simp only [ite_true, h1, Option.map_some, Option.some.injEq] at hr
            subst hr; exact himm1
          · simp only [hxz, ite_false] at hr
            exact hQ x (List.mem_cons_of_mem z hx) r hr
        · simp only [hgt, ite_false]
          rw [h.arcChildren_eq z]
          apply ih _ _ (SafeState.arcChildren TG σ₂ z ++ rest) _ _ _ _ _ _
            (deleteObj_heapWitnessEquiv h z)
          intro x hx r hr
          simp only [SafeState.deleteObj] at hr
          by_cases hxz : x = z
          · simp [hxz] at hr
          · simp only [hxz, ite_false] at hr
            cases List.mem_append.mp hx with
            | inl hc =>
              have hc1 : x ∈ SafeState.arcChildren TG σ₁ z := (h.arcChildren_eq z) ▸ hc
              have harc := SafeState.arcChildren_mem_isArc hc1
              unfold SafeState.isArc at harc; rw [hr] at harc
              cases hi : r.immortal <;> simp [hi] at harc ⊢
            | inr hrest =>
              exact hQ x (List.mem_cons_of_mem z hrest) r hr

theorem cascadeRelease_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) {Q : List ObjId}
    (hQ : ∀ x ∈ Q, ∀ r, σ₁.heap x = some r → r.immortal = false) :
    HeapWitnessEquiv TG (cascadeRelease TG σ₁ Q).1 (cascadeRelease TG σ₂ Q).1 := by
  unfold cascadeRelease
  dsimp only
  rw [h.edges_length_eq]
  exact cascadeReleaseFuel_heapWitnessEquiv _ σ₁ σ₂ Q [] [] 0 0 0 0 h hQ

theorem execDropRoot_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (o : ObjId) :
    HeapWitnessEquiv TG (execDropRoot TG σ₁ o) (execDropRoot TG σ₂ o) := by
  unfold execDropRoot
  dsimp only
  have hd := decRoot_heapWitnessEquiv h o
  rw [hd.isArc_eq o]
  by_cases ha : (σ₂.decRoot o).isArc o = true
  · simp only [ha, ite_true]
    apply cascadeRelease_heapWitnessEquiv hd
    intro x hx r hr
    simp only [List.mem_singleton] at hx; subst hx
    have ha1 : (σ₁.decRoot x).isArc x = true := (hd.isArc_eq x).trans ha
    unfold SafeState.isArc at ha1; rw [hr] at ha1
    cases hi : r.immortal <;> simp [hi] at ha1 ⊢
  · simp only [ha, Bool.false_eq_true, ite_false]
    exact hd

theorem execStoreMoveNullOrOOB_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (y : Val) :
    HeapWitnessEquiv TG (execStoreMoveNullOrOOB TG σ₁ y) (execStoreMoveNullOrOOB TG σ₂ y) := by
  unfold execStoreMoveNullOrOOB
  cases y with
  | null | scalar => exact h
  | ptr v => exact execDropRoot_heapWitnessEquiv h v

theorem micro4_releaseOld_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (zOld : Option Val) :
    HeapWitnessEquiv TG (micro4_releaseOld TG σ₁ zOld) (micro4_releaseOld TG σ₂ zOld) := by
  unfold micro4_releaseOld
  cases zOld with
  | none => exact h
  | some val =>
    cases val with
    | null | scalar => exact h
    | ptr z =>
      dsimp only
      rw [h.isArc_eq z]
      by_cases ha : σ₂.isArc z = true
      · simp only [ha, ite_true]
        apply cascadeRelease_heapWitnessEquiv h
        intro x hx r hr
        simp only [List.mem_singleton] at hx; subst hx
        have ha1 : σ₁.isArc x = true := (h.isArc_eq x).trans ha
        unfold SafeState.isArc at ha1; rw [hr] at ha1
        cases hi : r.immortal <;> simp [hi] at ha1 ⊢
      · simp only [ha, Bool.false_eq_true, ite_false]; exact h

/-- `execStoreCopy` preserves `HeapWitnessEquiv` across ANY two barrier policies `π₁, π₂`! -/
theorem execStoreCopy_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (u : ObjId) (s : SlotId) (y : Val)
    (π₁ π₂ : StoreBarrierPolicy) :
    HeapWitnessEquiv TG (execStoreCopy TG σ₁ u s y π₁) (execStoreCopy TG σ₂ u s y π₂) := by
  unfold execStoreCopy
  dsimp only
  have h1 := micro1_copy_heapWitnessEquiv h y
  have hz := micro2_loadOld_eq_of_heapWitnessEquiv h1 u s
  have h3 := setSlot_heapWitnessEquiv h1 u s y
  have h4 : HeapWitnessEquiv TG
      (micro4_releaseOld TG (micro3_overwrite (micro1_copy σ₁ y) u s y) (micro2_loadOld (micro1_copy σ₁ y) u s))
      (micro4_releaseOld TG (micro3_overwrite (micro1_copy σ₂ y) u s y) (micro2_loadOld (micro1_copy σ₂ y) u s)) := by
    rw [← hz]; exact micro4_releaseOld_heapWitnessEquiv h3 _
  exact (micro5_witnessBarrier_heapWitnessEquiv _ u y π₁).symm.trans
    (h4.trans (micro5_witnessBarrier_heapWitnessEquiv _ u y π₂))

/-- `execStoreMove` preserves `HeapWitnessEquiv` across ANY two barrier policies `π₁, π₂`! -/
theorem execStoreMove_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (u : ObjId) (s : SlotId) (y : Val)
    (π₁ π₂ : StoreBarrierPolicy) :
    HeapWitnessEquiv TG (execStoreMove TG σ₁ u s y π₁) (execStoreMove TG σ₂ u s y π₂) := by
  unfold execStoreMove
  dsimp only
  have h1 := micro1_move_heapWitnessEquiv h y
  have hz := micro2_loadOld_eq_of_heapWitnessEquiv h1 u s
  have h3 := setSlot_heapWitnessEquiv h1 u s y
  have h4 : HeapWitnessEquiv TG
      (micro4_releaseOld TG (micro3_overwrite (micro1_move σ₁ y) u s y) (micro2_loadOld (micro1_move σ₁ y) u s))
      (micro4_releaseOld TG (micro3_overwrite (micro1_move σ₂ y) u s y) (micro2_loadOld (micro1_move σ₂ y) u s)) := by
    rw [← hz]; exact micro4_releaseOld_heapWitnessEquiv h3 _
  exact (micro5_witnessBarrier_heapWitnessEquiv _ u y π₁).symm.trans
    (h4.trans (micro5_witnessBarrier_heapWitnessEquiv _ u y π₂))

theorem execClearSlot_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (u : ObjId) (s : SlotId) :
    HeapWitnessEquiv TG (execClearSlot TG σ₁ u s) (execClearSlot TG σ₂ u s) :=
  execStoreCopy_heapWitnessEquiv h u s Val.null .elide .elide

private theorem weakFind_eq_of_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁)
    (h : HeapWitnessEquiv TG σ₁ σ₂) (o : ObjId)
    (hflag₁ : ∀ c wr x r, σ₁.weakCB c = some wr → wr.target = some x → σ₁.heap x = some r → r.hasWeak = true)
    {p₁ p₂ : WeakId → Bool} {res₁ res₂ : Option WeakId}
    (hf1 : σ₁.weakIds.find? p₁ = res₁) (hf2 : σ₂.weakIds.find? p₂ = res₂)
    (hp1_spec : ∀ cb, p₁ cb = true ↔ ∃ wr, σ₁.weakCB cb = some wr ∧ wr.target = some o)
    (hp2_spec : ∀ cb, p₂ cb = true ↔ ∃ wr, σ₂.weakCB cb = some wr ∧ wr.target = some o) :
    res₁ = res₂ := by
  rw [← hf1, ← hf2]
  have hp_eq : p₂ = p₁ := by
    funext cb
    apply Bool.eq_iff_iff.mpr
    rw [hp2_spec cb, hp1_spec cb, h.weakCB_eq]
  rw [hp_eq]
  cases hf1' : σ₁.weakIds.find? p₁ with
  | none =>
    cases hf2' : σ₂.weakIds.find? p₁ with
    | none => rfl
    | some cb₂ =>
      have hmem2 := List.mem_of_find?_eq_some hf2'
      have hp2 := List.find?_some hf2'
      have hmem1 := (h.weakIds_iff cb₂).mpr hmem2
      exact absurd hp2 (List.find?_eq_none.mp hf1' cb₂ hmem1)
  | some cb₁ =>
    have hmem1 := List.mem_of_find?_eq_some hf1'
    have hp1 := List.find?_some hf1'
    cases hf2' : σ₂.weakIds.find? p₁ with
    | none =>
      have hmem2 := (h.weakIds_iff cb₁).mp hmem1
      exact absurd hp1 (List.find?_eq_none.mp hf2' cb₁ hmem2)
    | some cb₂ =>
      have hp2 := List.find?_some hf2'
      obtain ⟨wr1, hc1, ht1⟩ := (hp1_spec cb₁).mp hp1
      obtain ⟨wr2, hc2, ht2⟩ := (hp1_spec cb₂).mp hp2
      have ho_arc := (hwf₁.i3_weak_closure cb₁ wr1 hc1).2 o ht1
      have ho_live := SafeState.isArc_mem_liveIds ho_arc
      have hsome_o : (σ₁.heap o).isSome := (σ₁.heap_dom o).mpr ho_live
      cases hro : σ₁.heap o with
      | none => simp [hro] at hsome_o
      | some ro =>
        have hhw := hflag₁ cb₁ wr1 o ro hc1 ht1 hro
        obtain ⟨c0, wr0, hc0, ht0, huniq⟩ := (hwf₁.i3_weak_unique o ro hro).mp hhw
        have heq1 := huniq cb₁ wr1 hc1 ht1
        have heq2 := huniq cb₂ wr2 hc2 ht2
        exact congrArg some (heq1.trans heq2.symm)

theorem execWeakDowngrade_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁)
    (hflag₁ : ∀ c wr x r, σ₁.weakCB c = some wr → wr.target = some x → σ₁.heap x = some r → r.hasWeak = true)
    (h : HeapWitnessEquiv TG σ₁ σ₂)
    (o : ObjId) (cbFresh : WeakId)
    (hf1 : cbFresh ∉ σ₁.weakIds) (hf2 : cbFresh ∉ σ₂.weakIds) :
    HeapWitnessEquiv TG (execWeakDowngrade σ₁ o cbFresh hf1) (execWeakDowngrade σ₂ o cbFresh hf2) := by
  unfold execWeakDowngrade
  split
  · next cb1 h1a =>
    split
    · next cb2 h2a =>
      have h12 := weakFind_eq_of_heapWitnessEquiv hwf₁ h o hflag₁ h1a h2a
        (fun cb => by cases σ₁.weakCB cb <;> simp [beq_iff_eq])
        (fun cb => by cases σ₂.weakCB cb <;> simp [beq_iff_eq])
      cases h12
      exact {
        live_iff := fun x => h.live_iff x
        roots_eq := h.roots_eq
        weakIds_iff := fun c => h.weakIds_iff c
        weakCB_eq := by funext c; simp [h.weakCB_eq]
        heap_obs := fun x r₁ r₂ ha hb => h.heap_obs x r₁ r₂ ha hb
      }
    · next h2a =>
      have h12 := weakFind_eq_of_heapWitnessEquiv hwf₁ h o hflag₁ h1a h2a
        (fun cb => by cases σ₁.weakCB cb <;> simp [beq_iff_eq])
        (fun cb => by cases σ₂.weakCB cb <;> simp [beq_iff_eq])
      cases h12
  · next h1a =>
    split
    · next cb2 h2a =>
      have h12 := weakFind_eq_of_heapWitnessEquiv hwf₁ h o hflag₁ h1a h2a
        (fun cb => by cases σ₁.weakCB cb <;> simp [beq_iff_eq])
        (fun cb => by cases σ₂.weakCB cb <;> simp [beq_iff_eq])
      cases h12
    · next h2a =>
      exact {
        live_iff := fun x => h.live_iff x
        roots_eq := h.roots_eq
        weakIds_iff := fun c => by simp [List.mem_cons, h.weakIds_iff c]
        weakCB_eq := by funext c; simp [h.weakCB_eq]
        heap_obs := fun x r₁ r₂ ha hb => by
          simp only [SafeState.updateObj] at ha hb
          by_cases hxo : x = o
          · subst hxo
            simp only [ite_true, Option.map_eq_some_iff] at ha hb
            obtain ⟨r10, hr10, rfl⟩ := ha
            obtain ⟨r20, hr20, rfl⟩ := hb
            have ⟨hty, himm, hrc, hsl, _⟩ := h.heap_obs x r10 r20 hr10 hr20
            exact ⟨hty, himm, hrc, hsl, rfl⟩
          · simp only [hxo, ite_false] at ha hb
            exact h.heap_obs x r₁ r₂ ha hb
      }

theorem execWeakDowngradeCore_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁)
    (hflag₁ : ∀ c wr x r, σ₁.weakCB c = some wr → wr.target = some x → σ₁.heap x = some r → r.hasWeak = true)
    (h : HeapWitnessEquiv TG σ₁ σ₂)
    (o : ObjId) (cbFresh : WeakId)
    (hf1 : cbFresh ∉ σ₁.weakIds) (hf2 : cbFresh ∉ σ₂.weakIds)
    (wt : Option TypeId) (weakTys : WeakId → Option TypeId) (nextWeak : WeakId) :
    let res1 := execWeakDowngradeCore σ₁ o cbFresh hf1 wt weakTys nextWeak
    let res2 := execWeakDowngradeCore σ₂ o cbFresh hf2 wt weakTys nextWeak
    HeapWitnessEquiv TG res1.1 res2.1 ∧
    res1.2.1 = res2.2.1 ∧
    res1.2.2.1 = res2.2.2.1 ∧
    res1.2.2.2 = res2.2.2.2 := by
  have hwd := execWeakDowngrade_heapWitnessEquiv hwf₁ hflag₁ h o cbFresh hf1 hf2
  unfold execWeakDowngradeCore
  dsimp only
  split
  · next cb1 h1a =>
    split
    · next cb2 h2a =>
      have h12 := weakFind_eq_of_heapWitnessEquiv hwf₁ h o hflag₁ h1a h2a
        (fun cb => by cases σ₁.weakCB cb <;> simp [beq_iff_eq])
        (fun cb => by cases σ₂.weakCB cb <;> simp [beq_iff_eq])
      cases h12
      exact ⟨hwd, rfl, rfl, rfl⟩
    · next h2a =>
      have h12 := weakFind_eq_of_heapWitnessEquiv hwf₁ h o hflag₁ h1a h2a
        (fun cb => by cases σ₁.weakCB cb <;> simp [beq_iff_eq])
        (fun cb => by cases σ₂.weakCB cb <;> simp [beq_iff_eq])
      cases h12
  · next h1a =>
    split
    · next cb2 h2a =>
      have h12 := weakFind_eq_of_heapWitnessEquiv hwf₁ h o hflag₁ h1a h2a
        (fun cb => by cases σ₁.weakCB cb <;> simp [beq_iff_eq])
        (fun cb => by cases σ₂.weakCB cb <;> simp [beq_iff_eq])
      cases h12
    · next h2a =>
      exact ⟨hwd, rfl, rfl, rfl⟩

theorem execWeakUpgrade_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (cb : WeakId) :
    HeapWitnessEquiv TG (execWeakUpgrade σ₁ cb) (execWeakUpgrade σ₂ cb) ∧
    stepWeakUpgradeVal σ₁ cb = stepWeakUpgradeVal σ₂ cb := by
  unfold execWeakUpgrade stepWeakUpgradeVal
  rw [h.weakCB_eq]
  cases σ₂.weakCB cb with
  | none => exact ⟨h, rfl⟩
  | some wr =>
    cases wr with
    | mk tar cnt =>
      cases tar with
      | none => exact ⟨h, rfl⟩
      | some o => exact ⟨execAddRoot_heapWitnessEquiv h o, rfl⟩

theorem execWeakRelease_heapWitnessEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : HeapWitnessEquiv TG σ₁ σ₂) (cb : WeakId) :
    HeapWitnessEquiv TG (execWeakRelease σ₁ cb) (execWeakRelease σ₂ cb) := by
  unfold execWeakRelease
  split
  · next hcb1 =>
    have hcb2 : σ₂.weakCB cb = none := h.weakCB_eq ▸ hcb1
    split
    · exact h
    · next _ hcb2' => rw [hcb2] at hcb2'; cases hcb2'
  · next wr hcb1 =>
    have hcb2 : σ₂.weakCB cb = some wr := h.weakCB_eq ▸ hcb1
    by_cases hgt : wr.weakCount > 1
    · simp only [hgt, ite_true]
      split
      · next hcb2' => rw [hcb2] at hcb2'; cases hcb2'
      · next wr2 hcb2' =>
        rw [hcb2] at hcb2'; cases hcb2'
        simp only [hgt, ite_true]
        exact {
          live_iff := h.live_iff
          roots_eq := h.roots_eq
          weakIds_iff := h.weakIds_iff
          weakCB_eq := by funext c; simp [h.weakCB_eq]
          heap_obs := h.heap_obs
        }
    · simp only [hgt, ite_false]
      cases htar : wr.target with
      | none =>
        dsimp only
        split
        · next hcb2' => rw [hcb2] at hcb2'; cases hcb2'
        · next wr2 hcb2' =>
          rw [hcb2] at hcb2'; cases hcb2'
          simp only [hgt, ite_false, htar]
          exact {
            live_iff := h.live_iff
            roots_eq := h.roots_eq
            weakIds_iff := fun c => by simp [List.mem_filter, h.weakIds_iff c]
            weakCB_eq := by funext c; simp [h.weakCB_eq]
            heap_obs := h.heap_obs
          }
      | some o =>
        dsimp only
        split
        · next hcb2' => rw [hcb2] at hcb2'; cases hcb2'
        · next wr2 hcb2' =>
          rw [hcb2] at hcb2'; cases hcb2'
          simp only [hgt, ite_false, htar]
          exact {
            live_iff := h.live_iff
            roots_eq := h.roots_eq
            weakIds_iff := fun c => by simp [List.mem_filter, h.weakIds_iff c]
            weakCB_eq := by funext c; simp [h.weakCB_eq]
            heap_obs := fun x r₁ r₂ h1 h2 => by
              simp only [SafeState.updateObj] at h1 h2
              by_cases hxo : x = o
              · subst hxo
                simp only [ite_true, Option.map_eq_some_iff] at h1 h2
                obtain ⟨r10, hr10, rfl⟩ := h1
                obtain ⟨r20, hr20, rfl⟩ := h2
                have ⟨hty, himm, hrc, hsl, _⟩ := h.heap_obs x r10 r20 hr10 hr20
                exact ⟨hty, himm, hrc, hsl, rfl⟩
              · simp only [hxo, ite_false] at h1 h2
                exact h.heap_obs x r₁ r₂ h1 h2
          }

/-- **Synchronized `MajorGC` Preserves `HeapWitnessEquiv`** across ANY two admissible
    `SurvivorOperator`s `U₁, U₂` (e.g., Base SSCC vs. Major-GC DFS-FVS) and differing witness sets:
    Theorem 3A ensures `U(σ₁') = U(σ₂') = ∅`, forcing identical surviving objects, identical edges,
    identical ARC `rc` via `(I1)`, and identical weak control blocks! -/
theorem majorGC_heapWitnessEquiv {TG : TypeGraph} (U₁ U₂ : SurvivorOperator TG)
    {σ₁ σ₂ : SafeState} (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂)
    (h : HeapWitnessEquiv TG σ₁ σ₂) :
    HeapWitnessEquiv TG (majorGC TG U₁ σ₁).1 (majorGC TG U₂ σ₂).1 := by
  have hs1 := theorem_2_majorGC_sound U₁ hwf₁
  have hs2 := theorem_2_majorGC_sound U₂ hwf₂
  have hc1 := theorem_3A_majorGC_complete U₁ hwf₁
  have hc2 := theorem_3A_majorGC_complete U₂ hwf₂
  let σ₁' := (majorGC TG U₁ σ₁).1
  let σ₂' := (majorGC TG U₂ σ₂).1
  have hlive_char1 : ∀ o, o ∈ σ₁'.liveIds ↔
      (o ∈ σ₁.liveIds ∧ σ₁.isArc o = false) ∨ SafeState.Reach_heap TG σ₁ o := by
    intro o
    constructor
    · intro ho'
      by_cases harc : σ₁'.isArc o = true
      · have hreach' : SafeState.Reach_heap TG σ₁' o := ((hc1.2.2 o).mp harc).1
        exact Or.inr ((hs1.reach_iff o).mp hreach')
      · have ho1 := hs1.sub.1 o ho'
        have himm1 : σ₁.isArc o = false := by
          have hsome' : (σ₁'.heap o).isSome := (σ₁'.heap_dom o).mpr ho'
          cases hr' : σ₁'.heap o with
          | none => simp [hr'] at hsome'
          | some r' =>
            obtain ⟨r, hr, _, himm_eq, _, _⟩ := hs1.surv_pres o ho' r' hr'
            simp only [SafeState.isArc, hr'] at harc
            simp only [SafeState.isArc, hr, ← himm_eq]
            exact Bool.eq_false_iff.mpr harc
        exact Or.inl ⟨ho1, himm1⟩
    · rintro (⟨ho1, himm⟩ | hreach)
      · exact hs1.immortal_survives o ho1 himm
      · exact hs1.reach_sub_live o hreach
  have hlive_char2 : ∀ o, o ∈ σ₂'.liveIds ↔
      (o ∈ σ₂.liveIds ∧ σ₂.isArc o = false) ∨ SafeState.Reach_heap TG σ₂ o := by
    intro o
    constructor
    · intro ho'
      by_cases harc : σ₂'.isArc o = true
      · have hreach' : SafeState.Reach_heap TG σ₂' o := ((hc2.2.2 o).mp harc).1
        exact Or.inr ((hs2.reach_iff o).mp hreach')
      · have ho2 := hs2.sub.1 o ho'
        have himm2 : σ₂.isArc o = false := by
          have hsome' : (σ₂'.heap o).isSome := (σ₂'.heap_dom o).mpr ho'
          cases hr' : σ₂'.heap o with
          | none => simp [hr'] at hsome'
          | some r' =>
            obtain ⟨r, hr, _, himm_eq, _, _⟩ := hs2.surv_pres o ho' r' hr'
            simp only [SafeState.isArc, hr'] at harc
            simp only [SafeState.isArc, hr, ← himm_eq]
            exact Bool.eq_false_iff.mpr harc
        exact Or.inl ⟨ho2, himm2⟩
    · rintro (⟨ho2, himm⟩ | hreach)
      · exact hs2.immortal_survives o ho2 himm
      · exact hs2.reach_sub_live o hreach
  have hlive_iff : ∀ o, o ∈ σ₁'.liveIds ↔ o ∈ σ₂'.liveIds := by
    intro o
    rw [hlive_char1 o, hlive_char2 o, h.live_iff o, h.isArc_eq o, h.reach_iff o]
  have hroots_eq : σ₁'.roots = σ₂'.roots := hs1.roots_eq.trans (h.roots_eq.trans hs2.roots_eq.symm)
  have hobs_no_rc : ∀ o r₁' r₂', σ₁'.heap o = some r₁' → σ₂'.heap o = some r₂' →
      r₁'.ty = r₂'.ty ∧ r₁'.immortal = r₂'.immortal ∧ r₁'.slots = r₂'.slots ∧ r₁'.hasWeak = r₂'.hasWeak := by
    intro o r₁' r₂' h1' h2'
    have ho1' : o ∈ σ₁'.liveIds := (σ₁'.heap_dom o).mp (by simp [h1'])
    have ho2' : o ∈ σ₂'.liveIds := (σ₂'.heap_dom o).mp (by simp [h2'])
    obtain ⟨r₁, hr₁, hty1, himm1, hsl1, hhw1⟩ := hs1.surv_pres o ho1' r₁' h1'
    obtain ⟨r₂, hr₂, hty2, himm2, hsl2, hhw2⟩ := hs2.surv_pres o ho2' r₂' h2'
    have ⟨hty, himm, _, hsl, hhw⟩ := h.heap_obs o r₁ r₂ hr₁ hr₂
    exact ⟨hty1.trans (hty.trans hty2.symm), himm1.trans (himm.trans himm2.symm),
      hsl1.trans (hsl.trans hsl2.symm), hhw1.trans (hhw.trans hhw2.symm)⟩
  have hedges_iff : ∀ e, e ∈ (σ₁'.G_heap TG).edges ↔ e ∈ (σ₂'.G_heap TG).edges := by
    intro e
    simp only [SafeState.G_heap, SafeState.mem_heapEdges_iff]
    constructor
    · rintro ⟨r₁', hr₁', hs, hval, hdst⟩
      have hsrc2 : e.src ∈ σ₂'.liveIds := (hlive_iff e.src).mp ((σ₁'.heap_dom e.src).mp (by simp [hr₁']))
      have hsome2 : (σ₂'.heap e.src).isSome := (σ₂'.heap_dom e.src).mpr hsrc2
      cases hr₂' : σ₂'.heap e.src with
      | none => simp [hr₂'] at hsome2
      | some r₂' =>
        have ⟨hty, _, hsl, _⟩ := hobs_no_rc e.src r₁' r₂' hr₁' hr₂'
        exact ⟨r₂', rfl, hty ▸ hs, hsl ▸ hval, (hlive_iff e.dst).mp hdst⟩
    · rintro ⟨r₂', hr₂', hs, hval, hdst⟩
      have hsrc1 : e.src ∈ σ₁'.liveIds := (hlive_iff e.src).mpr ((σ₂'.heap_dom e.src).mp (by simp [hr₂']))
      have hsome1 : (σ₁'.heap e.src).isSome := (σ₁'.heap_dom e.src).mpr hsrc1
      cases hr₁' : σ₁'.heap e.src with
      | none => simp [hr₁'] at hsome1
      | some r₁' =>
        have ⟨hty, _, hsl, _⟩ := hobs_no_rc e.src r₁' r₂' hr₁' hr₂'
        exact ⟨r₁', rfl, hty.symm ▸ hs, hsl.symm ▸ hval, (hlive_iff e.dst).mpr hdst⟩
  have hinDeg_eq : ∀ o, inDeg (σ₁'.G_heap TG) o = inDeg (σ₂'.G_heap TG) o := by
    intro o; unfold inDeg
    apply list_filter_length_eq_of_perm_mem
      (list_nodup_filter (σ₁'.G_heap TG).edges_nodup _)
      (list_nodup_filter (σ₂'.G_heap TG).edges_nodup _)
    intro e; simp only [List.mem_filter, decide_eq_true_eq, hedges_iff e]
  refine {
    live_iff := hlive_iff
    roots_eq := hroots_eq
    weakIds_iff := fun cb => by rw [hs1.weakIds_eq, hs2.weakIds_eq]; exact h.weakIds_iff cb
    weakCB_eq := by
      funext cb
      rw [hs1.weakCB_spec cb, hs2.weakCB_spec cb, h.weakCB_eq]
      cases σ₂.weakCB cb with
      | none => rfl
      | some wr =>
        simp only [Option.map_some, Option.some.injEq]
        cases wr.target with
        | none => rfl
        | some o =>
          change (if o ∈ σ₁'.liveIds then wr else { wr with target := none }) =
            (if o ∈ σ₂'.liveIds then wr else { wr with target := none })
          by_cases ho : o ∈ σ₁'.liveIds
          · simp [ho, (hlive_iff o).mp ho]
          · have ho2 : o ∉ σ₂'.liveIds := fun h2 => ho ((hlive_iff o).mpr h2)
            simp [ho, ho2]
    heap_obs := fun o r₁' r₂' h1' h2' => by
      have ⟨hty, himm, hsl, hhw⟩ := hobs_no_rc o r₁' r₂' h1' h2'
      refine ⟨hty, himm, fun h1f => ?_, hsl, hhw⟩
      have hacc1 := hs1.wf'.i1_arc_accounting o r₁' h1' h1f
      have hacc2 := hs2.wf'.i1_arc_accounting o r₂' h2' (himm.symm.trans h1f)
      rw [hacc1, hacc2, hinDeg_eq o, hroots_eq]
  }

end HeapWitnessEquivSection

/-! ## 2. Theorem 2A — Lockstep Full-Heap Observational Equivalence (`elideMode = true` vs `false`) -/

section Theorem2A

/-- Full-state lockstep bisimulation relation modulo conservative witness sets. -/
structure ExecWitnessEquiv (TG : TypeGraph) (st₁ st₂ : ExecState) : Prop where
  blk_eq : st₁.blk = st₂.blk
  idx_eq : st₁.idx = st₂.idx
  regs_eq : st₁.regs = st₂.regs
  ownedMult_eq : st₁.ownedMult = st₂.ownedMult
  extRoots_eq : st₁.extRoots = st₂.extRoots
  weakTys_eq : st₁.weakTys = st₂.weakTys
  nextObj_eq : st₁.nextObj = st₂.nextObj
  nextWeak_eq : st₁.nextWeak = st₂.nextWeak
  returned_eq : st₁.returned = st₂.returned
  heap_eq : HeapWitnessEquiv TG st₁.heap st₂.heap

theorem ExecWitnessEquiv.refl (TG : TypeGraph) (st : ExecState) : ExecWitnessEquiv TG st st where
  blk_eq := rfl
  idx_eq := rfl
  regs_eq := rfl
  ownedMult_eq := rfl
  extRoots_eq := rfl
  weakTys_eq := rfl
  nextObj_eq := rfl
  nextWeak_eq := rfl
  returned_eq := rfl
  heap_eq := HeapWitnessEquiv.refl TG st.heap

/-- Helper: any non-empty list decomposes into `init ++ [last]`. -/
private theorem list_exists_append_last {α : Type} :
    ∀ (xs : List α), xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ => by
    obtain ⟨init, last, heq⟩ := list_exists_append_last (y :: rest) (List.cons_ne_nil _ _)
    exact ⟨x :: init, last, by simp [heq]⟩

/-- Non-`MinorGC` step relation (`LockstepCoreStep`): all mutator instructions (including
    `FieldStore` with `.elide`, `Weak*`, and `Call`) plus synchronized `MajorGC`. -/
inductive LockstepCoreStep (TG : TypeGraph) (oracle : CallOracle) (elideMode : Bool) (fn : CoreFunction) :
    ExecState → ExecState → Prop where
  | alloc {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId} {ty : TypeId}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .alloc ty)
      (hdst : inst.dst = some dst) (hfresh : st.nextObj ∉ st.heap.liveIds) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst (.ptr st.nextObj)
          ownedMult := setMult st.ownedMult dst 1
          heap := execAlloc TG st.heap st.nextObj hfresh ty
          nextObj := st.nextObj + 1 }
  | copy {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId} {src : Operand} {v : CoreVal}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .copy src)
      (hdst : inst.dst = some dst) (heval : evalOperand st.regs src = some v) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst v }
  | move {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId} {src : Operand} {v : CoreVal}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .move src)
      (hdst : inst.dst = some dst) (heval : evalOperand st.regs src = some v) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst v
          ownedMult := stepMoveMult fn st.ownedMult src dst inst.dstTy }
  | borrow {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId} {src : Operand} {v : CoreVal}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .borrow src)
      (hdst : inst.dst = some dst) (heval : evalOperand st.regs src = some v) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst v
          ownedMult := setMult st.ownedMult dst 0 }
  | retain {st : ExecState} {blk : Block} {inst : Inst} {src : Operand} {v : CoreVal}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .retain src)
      (heval : evalOperand st.regs src = some v) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          ownedMult := stepRetainMult fn st.ownedMult src
          heap := stepRetainHeap st.heap v }
  | release {st : ExecState} {blk : Block} {inst : Inst} {src : Operand} {v : CoreVal}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .release src)
      (heval : evalOperand st.regs src = some v) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          ownedMult := stepReleaseMult fn st.ownedMult src
          heap := stepReleaseHeap TG st.heap v }
  | fieldStorePtr {st : ExecState} {blk : Block} {inst : Inst}
      {recv val : Operand} {slot : SlotId} {mode : StoreMode} {ann : StoreAnnotation}
      {u : ObjId} {yv : CoreVal}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .fieldStore recv slot val mode ann)
      (hrecv : evalOperand st.regs recv = some (.ptr u))
      (hval : evalOperand st.regs val = some yv) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          ownedMult := stepFieldStoreMult fn st.ownedMult val mode
          heap := stepFieldStorePtrHeap TG elideMode st.heap u slot yv mode ann }
  | fieldStoreNull {st : ExecState} {blk : Block} {inst : Inst}
      {recv val : Operand} {slot : SlotId} {mode : StoreMode} {ann : StoreAnnotation}
      {yv : CoreVal}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .fieldStore recv slot val mode ann)
      (hrecv : evalOperand st.regs recv = some .null)
      (hval : evalOperand st.regs val = some yv) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          ownedMult := stepFieldStoreMult fn st.ownedMult val mode
          heap := stepFieldStoreNullHeap TG st.heap yv mode }
  | fieldLoadPtr {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {recv : Operand} {slot : SlotId} {u : ObjId} {ru : ObjRecord} {hv : Val}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .fieldLoad recv slot)
      (hdst : inst.dst = some dst) (hrecv : evalOperand st.regs recv = some (.ptr u))
      (hu : st.heap.heap u = some ru) (hslot : ru.slots slot = some hv) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst (valToCoreVal hv)
          ownedMult := if inst.dstTy.isStrongPtr then setMult st.ownedMult dst 1 else setMult st.ownedMult dst 0
          heap := stepFieldLoadHeap st.heap hv }
  | fieldLoadNull {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {recv : Operand} {slot : SlotId}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .fieldLoad recv slot)
      (hdst : inst.dst = some dst) (hrecv : evalOperand st.regs recv = some .null) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst .null
          ownedMult := if inst.dstTy.isStrongPtr then setMult st.ownedMult dst 1 else setMult st.ownedMult dst 0 }
  | clearSlotPtr {st : ExecState} {blk : Block} {inst : Inst}
      {recv : Operand} {slot : SlotId} {u : ObjId}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .clearSlot recv slot)
      (hrecv : evalOperand st.regs recv = some (.ptr u)) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          heap := execClearSlot TG st.heap u slot }
  | clearSlotNull {st : ExecState} {blk : Block} {inst : Inst}
      {recv : Operand} {slot : SlotId}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .clearSlot recv slot)
      (hrecv : evalOperand st.regs recv = some .null) :
      LockstepCoreStep TG oracle elideMode fn st { st with idx := st.idx + 1 }
  | weakDowngradePtr {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {src : Operand} {o : ObjId} {wt : Option TypeId}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .weakDowngrade src)
      (hdst : inst.dst = some dst) (hdstTy : inst.dstTy = .weak wt)
      (heval : evalOperand st.regs src = some (.ptr o))
      (harc : st.heap.isArc o = true) (hfreshW : st.nextWeak ∉ st.heap.weakIds) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst (.weak (execWeakDowngradeCore st.heap o st.nextWeak hfreshW wt st.weakTys st.nextWeak).2.1)
          ownedMult := setMult st.ownedMult dst 0
          weakTys := (execWeakDowngradeCore st.heap o st.nextWeak hfreshW wt st.weakTys st.nextWeak).2.2.1
          heap := (execWeakDowngradeCore st.heap o st.nextWeak hfreshW wt st.weakTys st.nextWeak).1
          nextWeak := (execWeakDowngradeCore st.heap o st.nextWeak hfreshW wt st.weakTys st.nextWeak).2.2.2 }
  | weakUpgrade {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {wh : Operand} {cb : WeakId}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .weakUpgrade wh)
      (hdst : inst.dst = some dst) (heval : evalOperand st.regs wh = some (.weak cb)) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst (stepWeakUpgradeVal st.heap cb)
          ownedMult := if inst.dstTy.isStrongPtr then setMult st.ownedMult dst 1 else setMult st.ownedMult dst 0
          heap := execWeakUpgrade st.heap cb }
  | weakRelease {st : ExecState} {blk : Block} {inst : Inst} {wh : Operand} {cb : WeakId}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .weakRelease wh)
      (heval : evalOperand st.regs wh = some (.weak cb)) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          heap := execWeakRelease st.heap cb }
  | scalarOp {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {bop : ScalarBinOp} {lhs rhs : Operand} {a b : Int}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .scalarOp bop lhs rhs)
      (hdst : inst.dst = some dst)
      (hl : evalOperand st.regs lhs = some (.scalar a))
      (hr : evalOperand st.regs rhs = some (.scalar b)) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst (.scalar (bop.eval a b))
          ownedMult := setMult st.ownedMult dst 0 }
  | zeroInit {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .zeroInit)
      (hdst : inst.dst = some dst) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst .null
          ownedMult := setMult st.ownedMult dst 0 }
  | call {st : ExecState} {blk : Block} {inst : Inst}
      {fid : FuncId} {args : List Operand} {abi : CallAbi} {argVals : List CoreVal}
      {heap' : SafeState} {rv : CoreVal} {wT' : WeakId → Option TypeId}
      {nO' : ObjId} {nW' : WeakId}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .call fid args abi)
      (hargsLen : argVals.length = args.length)
      (hargsEval : ∀ i, i < args.length → args[i]?.bind (evalOperand st.regs) = argVals[i]?)
      (horacle : oracle fid argVals abi inst.dstTy
        (st.heap, st.extRoots, st.weakTys, st.nextObj, st.nextWeak)
        (heap', rv, wT', nO', nW')) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := stepCallRegs st.regs inst.dst rv
          ownedMult := stepCallMult fn st.ownedMult args abi inst.dst inst.dstTy
          weakTys := wT'
          heap := heap'
          nextObj := nO'
          nextWeak := nW' }
  | jump {st : ExecState} {blk targetBlk : Block} {target : BlockId} {args : List Operand}
      {regs' : RegId → Option CoreVal} {m' : RegId → Nat}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hend : st.idx = blk.insts.length) (hterm : blk.term = .jump target args)
      (htarget : fn.blocks[target]? = some targetBlk)
      (happly : applyBranchArgs fn st.regs st.ownedMult targetBlk.params args = some (regs', m')) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          blk := target
          idx := 0
          regs := regs'
          ownedMult := m' }
  | condBranch {st : ExecState} {blk targetBlk : Block}
      {cond : Operand} {n : Int}
      {tTarget fTarget : BlockId} {tArgs fArgs : List Operand}
      {regs' : RegId → Option CoreVal} {m' : RegId → Nat}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hend : st.idx = blk.insts.length)
      (hterm : blk.term = .condBranch cond tTarget tArgs fTarget fArgs)
      (hcond : evalOperand st.regs cond = some (.scalar n))
      (htarget : fn.blocks[if n ≠ 0 then tTarget else fTarget]? = some targetBlk)
      (happly : applyBranchArgs fn st.regs st.ownedMult targetBlk.params
        (if n ≠ 0 then tArgs else fArgs) = some (regs', m')) :
      LockstepCoreStep TG oracle elideMode fn st
        { st with
          blk := if n ≠ 0 then tTarget else fTarget
          idx := 0
          regs := regs'
          ownedMult := m' }
  | ret {st : ExecState} {blk : Block} {val : Operand} {rv : CoreVal}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hend : st.idx = blk.insts.length) (hterm : blk.term = .ret val)
      (heval : evalOperand st.regs val = some rv) :
      LockstepCoreStep TG oracle elideMode fn st { st with returned := some rv }
  | majorGC {st : ExecState} (U : SurvivorOperator TG) (hret : st.returned = none) :
      LockstepCoreStep TG oracle elideMode fn st { st with heap := (majorGC TG U st.heap).1 }

theorem LockstepCoreStep.toCoreStep {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    {st st' : ExecState} (h : LockstepCoreStep TG oracle em fn st st') :
    CoreStep TG oracle em fn st st' := by
  cases h with
  | alloc h1 h2 h3 h4 h5 h6 => exact CoreStep.alloc h1 h2 h3 h4 h5 h6
  | copy h1 h2 h3 h4 h5 h6 => exact CoreStep.copy h1 h2 h3 h4 h5 h6
  | move h1 h2 h3 h4 h5 h6 => exact CoreStep.move h1 h2 h3 h4 h5 h6
  | borrow h1 h2 h3 h4 h5 h6 => exact CoreStep.borrow h1 h2 h3 h4 h5 h6
  | retain h1 h2 h3 h4 h5 => exact CoreStep.retain h1 h2 h3 h4 h5
  | release h1 h2 h3 h4 h5 => exact CoreStep.release h1 h2 h3 h4 h5
  | fieldStorePtr h1 h2 h3 h4 h5 h6 => exact CoreStep.fieldStorePtr h1 h2 h3 h4 h5 h6
  | fieldStoreNull h1 h2 h3 h4 h5 h6 => exact CoreStep.fieldStoreNull h1 h2 h3 h4 h5 h6
  | fieldLoadPtr h1 h2 h3 h4 h5 h6 h7 h8 => exact CoreStep.fieldLoadPtr h1 h2 h3 h4 h5 h6 h7 h8
  | fieldLoadNull h1 h2 h3 h4 h5 h6 => exact CoreStep.fieldLoadNull h1 h2 h3 h4 h5 h6
  | clearSlotPtr h1 h2 h3 h4 h5 => exact CoreStep.clearSlotPtr h1 h2 h3 h4 h5
  | clearSlotNull h1 h2 h3 h4 h5 => exact CoreStep.clearSlotNull h1 h2 h3 h4 h5
  | weakDowngradePtr h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact CoreStep.weakDowngradePtr h1 h2 h3 h4 h5 h6 h7 h8 h9
  | weakUpgrade h1 h2 h3 h4 h5 h6 => exact CoreStep.weakUpgrade h1 h2 h3 h4 h5 h6
  | weakRelease h1 h2 h3 h4 h5 => exact CoreStep.weakRelease h1 h2 h3 h4 h5
  | scalarOp h1 h2 h3 h4 h5 h6 h7 => exact CoreStep.scalarOp h1 h2 h3 h4 h5 h6 h7
  | zeroInit h1 h2 h3 h4 h5 => exact CoreStep.zeroInit h1 h2 h3 h4 h5
  | call h1 h2 h3 h4 h5 h6 h7 => exact CoreStep.call h1 h2 h3 h4 h5 h6 h7
  | jump h1 h2 h3 h4 h5 h6 => exact CoreStep.jump h1 h2 h3 h4 h5 h6
  | condBranch h1 h2 h3 h4 h5 h6 h7 => exact CoreStep.condBranch h1 h2 h3 h4 h5 h6 h7
  | ret h1 h2 h3 h4 h5 => exact CoreStep.ret h1 h2 h3 h4 h5
  | majorGC U h1 => exact CoreStep.majorGC U h1

/-- **Theorem 2A (Single-Step Lockstep Bisimulation)**:
    For ANY non-`MinorGC` step `st₁ → st₁'` under `elideMode = true` (all mutator instructions
    including `FieldStore` with `.elide`, `Weak*`, `Call`, and `MajorGC`), from any
    `ExecWitnessEquiv` well-formed partner `st₂`, there exists a matching lockstep step
    `st₂ → st₂'` under `elideMode = false` (forcing `.barrier` on all stores) preserving
    `ExecWitnessEquiv` (identical PC, registers, return value, live heap, and weak CBs)! -/
theorem theorem_2A_lockstep_step {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle}
    {fn : CoreFunction} (horacle : CallOracleSound TG FS oracle)
    {st₁ st₁' st₂ : ExecState}
    (hwf₁ : WF TG st₁.heap) (hwf₂ : WF TG st₂.heap)
    (hflag₁ : ∀ c wr x r, st₁.heap.weakCB c = some wr → wr.target = some x →
      st₁.heap.heap x = some r → r.hasWeak = true)
    (heq : ExecWitnessEquiv TG st₁ st₂)
    (hstep : LockstepCoreStep TG oracle true fn st₁ st₁') :
    ∃ st₂', CoreStep TG oracle false fn st₂ st₂' ∧ ExecWitnessEquiv TG st₁' st₂' := by
  cases hstep with
  | alloc hret hblk hinst hop hdst hfresh =>
    have hfresh2 : st₂.nextObj ∉ st₂.heap.liveIds := fun h =>
      hfresh ((heq.heap_eq.live_iff _).mpr (heq.nextObj_eq ▸ h))
    refine ⟨_, CoreStep.alloc (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst) hop hdst hfresh2, ?_⟩
    refine {
      blk_eq := heq.blk_eq
      idx_eq := congrArg Nat.succ heq.idx_eq
      regs_eq := by dsimp only; rw [heq.regs_eq, heq.nextObj_eq]
      ownedMult_eq := by dsimp only; rw [heq.ownedMult_eq]
      extRoots_eq := heq.extRoots_eq
      weakTys_eq := heq.weakTys_eq
      nextObj_eq := congrArg Nat.succ heq.nextObj_eq
      nextWeak_eq := heq.nextWeak_eq
      returned_eq := heq.returned_eq
      heap_eq := ?_
    }
    dsimp only
    have hno := heq.nextObj_eq
    generalize h1 : st₁.nextObj = o1 at hfresh hno ⊢
    generalize h2 : st₂.nextObj = o2 at hfresh2 hno ⊢
    subst hno
    exact execAlloc_heapWitnessEquiv heq.heap_eq hfresh hfresh2 _
  | copy hret hblk hinst hop hdst heval =>
    refine ⟨_, CoreStep.copy (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst) hop hdst (heq.regs_eq ▸ heval), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := by rw [heq.regs_eq], ownedMult_eq := heq.ownedMult_eq,
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_eq := heq.heap_eq }
  | move hret hblk hinst hop hdst heval =>
    refine ⟨_, CoreStep.move (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst) hop hdst (heq.regs_eq ▸ heval), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := by rw [heq.regs_eq], ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_eq := heq.heap_eq }
  | borrow hret hblk hinst hop hdst heval =>
    refine ⟨_, CoreStep.borrow (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst) hop hdst (heq.regs_eq ▸ heval), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := by rw [heq.regs_eq], ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_eq := heq.heap_eq }
  | retain hret hblk hinst hop heval =>
    rename_i _ _ _ v
    refine ⟨_, CoreStep.retain (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst) hop (heq.regs_eq ▸ heval), ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := heq.regs_eq, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_eq := ?_ }
    cases v with
    | ptr o => exact execAddRoot_heapWitnessEquiv heq.heap_eq o
    | null | scalar _ | weak _ => exact heq.heap_eq
  | release hret hblk hinst hop heval =>
    rename_i _ _ _ v
    refine ⟨_, CoreStep.release (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst) hop (heq.regs_eq ▸ heval), ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := heq.regs_eq, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_eq := ?_ }
    cases v with
    | ptr o => exact execDropRoot_heapWitnessEquiv heq.heap_eq o
    | null | scalar _ | weak _ => exact heq.heap_eq
  | fieldStorePtr hret hblk hinst hop hrecv hval =>
    rename_i _ _ _ _ slot mode ann u yv
    refine ⟨_, CoreStep.fieldStorePtr (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst) hop
      (heq.regs_eq ▸ hrecv) (heq.regs_eq ▸ hval), ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := heq.regs_eq, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_eq := ?_ }
    unfold stepFieldStorePtrHeap
    cases mode with
    | copy => exact execStoreCopy_heapWitnessEquiv heq.heap_eq u slot yv.toHeapVal _ _
    | move => exact execStoreMove_heapWitnessEquiv heq.heap_eq u slot yv.toHeapVal _ _
  | fieldStoreNull hret hblk hinst hop hrecv hval =>
    rename_i _ _ _ _ _ mode _ yv
    refine ⟨_, CoreStep.fieldStoreNull (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst) hop
      (heq.regs_eq ▸ hrecv) (heq.regs_eq ▸ hval), ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := heq.regs_eq, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_eq := ?_ }
    unfold stepFieldStoreNullHeap
    cases mode with
    | copy => exact heq.heap_eq
    | move => exact execStoreMoveNullOrOOB_heapWitnessEquiv heq.heap_eq yv.toHeapVal
  | fieldLoadPtr hret hblk hinst hop hdst hrecv hu hslot =>
    rename_i _ _ _ _ slot u ru hv
    have hsome2 : (st₂.heap.heap u).isSome := (heq.heap_eq.heap_some_iff u).mp (by simp [hu])
    cases hu2 : st₂.heap.heap u with
    | none => simp [hu2] at hsome2
    | some ru2 =>
      have ⟨_, _, _, hsl, _⟩ := heq.heap_eq.heap_obs u ru ru2 hu hu2
      have hslot2 : ru2.slots slot = some hv := hsl ▸ hslot
      refine ⟨_, CoreStep.fieldLoadPtr (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
        hop hdst (heq.regs_eq ▸ hrecv) hu2 hslot2, ?_⟩
      refine {
        blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
        regs_eq := by rw [heq.regs_eq], ownedMult_eq := by rw [heq.ownedMult_eq],
        extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
        nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
        returned_eq := heq.returned_eq, heap_eq := ?_ }
      cases hv with
      | ptr v => exact execAddRoot_heapWitnessEquiv heq.heap_eq v
      | null | scalar => exact heq.heap_eq
  | fieldLoadNull hret hblk hinst hop hdst hrecv =>
    refine ⟨_, CoreStep.fieldLoadNull (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst (heq.regs_eq ▸ hrecv), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := by rw [heq.regs_eq], ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_eq := heq.heap_eq }
  | clearSlotPtr hret hblk hinst hop hrecv =>
    rename_i _ _ _ slot u
    refine ⟨_, CoreStep.clearSlotPtr (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop (heq.regs_eq ▸ hrecv), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := heq.regs_eq, ownedMult_eq := heq.ownedMult_eq,
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq,
      heap_eq := execClearSlot_heapWitnessEquiv heq.heap_eq u slot }
  | clearSlotNull hret hblk hinst hop hrecv =>
    refine ⟨_, CoreStep.clearSlotNull (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop (heq.regs_eq ▸ hrecv), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := heq.regs_eq, ownedMult_eq := heq.ownedMult_eq,
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_eq := heq.heap_eq }
  | weakDowngradePtr hret hblk hinst hop hdst hdstTy heval harc hfreshW =>
    rename_i _ _ _ _ o wt
    have harc2 : st₂.heap.isArc o = true := (heq.heap_eq.isArc_eq o).symm.trans harc
    have hfreshW2 : st₂.nextWeak ∉ st₂.heap.weakIds := fun h =>
      hfreshW ((heq.heap_eq.weakIds_iff _).mpr (heq.nextWeak_eq ▸ h))
    refine ⟨_, CoreStep.weakDowngradePtr (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst hdstTy (heq.regs_eq ▸ heval) harc2 hfreshW2, ?_⟩
    have hnwE := heq.nextWeak_eq
    have hwTysE := heq.weakTys_eq
    have hblkE := heq.blk_eq
    have hidxE := heq.idx_eq
    have hregsE := heq.regs_eq
    have hmultE := heq.ownedMult_eq
    have hextE := heq.extRoots_eq
    have hnoE := heq.nextObj_eq
    have hretE := heq.returned_eq
    have hheapE := heq.heap_eq
    generalize hnw1 : st₁.nextWeak = nw1 at hfreshW hnwE ⊢
    generalize hnw2 : st₂.nextWeak = nw2 at hfreshW2 hnwE ⊢
    generalize hwt1 : st₁.weakTys = wT1 at hwTysE ⊢
    generalize hwt2 : st₂.weakTys = wT2 at hwTysE ⊢
    subst hnwE hwTysE
    have hwd := execWeakDowngradeCore_heapWitnessEquiv hwf₁ hflag₁ hheapE o nw1 hfreshW hfreshW2 wt wT1 nw1
    exact {
      blk_eq := hblkE, idx_eq := congrArg Nat.succ hidxE,
      regs_eq := by dsimp only; rw [hregsE, hwd.2.1], ownedMult_eq := by dsimp only; rw [hmultE],
      extRoots_eq := hextE, weakTys_eq := hwd.2.2.1,
      nextObj_eq := hnoE, nextWeak_eq := hwd.2.2.2,
      returned_eq := hretE, heap_eq := hwd.1 }
  | weakUpgrade hret hblk hinst hop hdst heval =>
    rename_i _ _ _ _ cb
    have ⟨hheap', hval'⟩ := execWeakUpgrade_heapWitnessEquiv heq.heap_eq cb
    refine ⟨_, CoreStep.weakUpgrade (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst (heq.regs_eq ▸ heval), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := by rw [heq.regs_eq, hval'], ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_eq := hheap' }
  | weakRelease hret hblk hinst hop heval =>
    rename_i _ _ _ cb
    refine ⟨_, CoreStep.weakRelease (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop (heq.regs_eq ▸ heval), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := heq.regs_eq, ownedMult_eq := heq.ownedMult_eq,
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq,
      heap_eq := execWeakRelease_heapWitnessEquiv heq.heap_eq cb }
  | scalarOp hret hblk hinst hop hdst hl hr =>
    refine ⟨_, CoreStep.scalarOp (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst (heq.regs_eq ▸ hl) (heq.regs_eq ▸ hr), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := by rw [heq.regs_eq], ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_eq := heq.heap_eq }
  | zeroInit hret hblk hinst hop hdst =>
    refine ⟨_, CoreStep.zeroInit (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := by rw [heq.regs_eq], ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_eq := heq.heap_eq }
  | call hret hblk hinst hop hargsLen hargsEval hcall =>
    rename_i _ inst fid _ abi argVals _ rv wT' nO' nW'
    obtain ⟨heap₂', hcall2, hheq'⟩ := horacle.obs_equiv_full _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hwf₁ hwf₂ heq.heap_eq hcall
    have hcall2' : oracle fid argVals abi inst.dstTy
        (st₂.heap, st₂.extRoots, st₂.weakTys, st₂.nextObj, st₂.nextWeak)
        (heap₂', rv, wT', nO', nW') := by
      rw [← heq.extRoots_eq, ← heq.weakTys_eq, ← heq.nextObj_eq, ← heq.nextWeak_eq]; exact hcall2
    refine ⟨_, CoreStep.call (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hargsLen (heq.regs_eq ▸ hargsEval) hcall2', ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := by rw [heq.regs_eq], ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := rfl,
      nextObj_eq := rfl, nextWeak_eq := rfl,
      returned_eq := heq.returned_eq, heap_eq := hheq' }
  | jump hret hblk hend hterm htarget happly =>
    refine ⟨_, CoreStep.jump (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hend)
      hterm htarget (heq.regs_eq ▸ heq.ownedMult_eq ▸ happly), ?_⟩
    exact {
      blk_eq := rfl, idx_eq := rfl, regs_eq := rfl, ownedMult_eq := rfl,
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_eq := heq.heap_eq }
  | condBranch hret hblk hend hterm hcond htarget happly =>
    refine ⟨_, CoreStep.condBranch (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hend)
      hterm (heq.regs_eq ▸ hcond) htarget (heq.regs_eq ▸ heq.ownedMult_eq ▸ happly), ?_⟩
    exact {
      blk_eq := rfl, idx_eq := rfl, regs_eq := rfl, ownedMult_eq := rfl,
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_eq := heq.heap_eq }
  | ret hret hblk hend hterm heval =>
    refine ⟨_, CoreStep.ret (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hend)
      hterm (heq.regs_eq ▸ heval), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_eq := heq.regs_eq,
      ownedMult_eq := heq.ownedMult_eq, extRoots_eq := heq.extRoots_eq,
      weakTys_eq := heq.weakTys_eq, nextObj_eq := heq.nextObj_eq,
      nextWeak_eq := heq.nextWeak_eq, returned_eq := rfl, heap_eq := heq.heap_eq }
  | majorGC U hret =>
    refine ⟨_, CoreStep.majorGC U (heq.returned_eq ▸ hret), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_eq := heq.regs_eq,
      ownedMult_eq := heq.ownedMult_eq, extRoots_eq := heq.extRoots_eq,
      weakTys_eq := heq.weakTys_eq, nextObj_eq := heq.nextObj_eq,
      nextWeak_eq := heq.nextWeak_eq, returned_eq := heq.returned_eq,
      heap_eq := majorGC_heapWitnessEquiv U U hwf₁ hwf₂ heq.heap_eq }

/-- Lockstep trace relation connecting a trace `tr₁` under `elideMode = true` with a partner trace
    `tr₂` under `elideMode = false` across all mutator steps (incl. `Weak*` and `Call`) and
    synchronized `MajorGC` (permitting distinct admissible `SurvivorOperator`s `U₁, U₂`). -/
inductive LockstepTrace (TG : TypeGraph) (oracle : CallOracle) (fn : CoreFunction) :
    List ExecState → List ExecState → Prop where
  | single {st₁ st₂ : ExecState} (heq : ExecWitnessEquiv TG st₁ st₂) :
      LockstepTrace TG oracle fn [st₁] [st₂]
  | step {tr₁ tr₂ : List ExecState} {st₁ st₁' st₂ st₂' : ExecState} :
      LockstepTrace TG oracle fn (tr₁ ++ [st₁]) (tr₂ ++ [st₂]) →
      CoreStep TG oracle true fn st₁ st₁' →
      CoreStep TG oracle false fn st₂ st₂' →
      ExecWitnessEquiv TG st₁' st₂' →
      LockstepTrace TG oracle fn (tr₁ ++ [st₁, st₁']) (tr₂ ++ [st₂, st₂'])

theorem LockstepTrace.same_length {TG : TypeGraph} {oracle : CallOracle} {fn : CoreFunction}
    {tr₁ tr₂ : List ExecState} (h : LockstepTrace TG oracle fn tr₁ tr₂) :
    tr₁.length = tr₂.length := by
  induction h with
  | single => rfl
  | step _ _ _ _ ih => simp at ih ⊢; omega

theorem LockstepTrace.equiv_at {TG : TypeGraph} {oracle : CallOracle} {fn : CoreFunction}
    {tr₁ tr₂ : List ExecState} (h : LockstepTrace TG oracle fn tr₁ tr₂) :
    ∀ i (hi₁ : i < tr₁.length) (hi₂ : i < tr₂.length),
      ExecWitnessEquiv TG tr₁[i] tr₂[i] := by
  induction h with
  | single heq =>
    intro i hi₁ hi₂
    have hi0 : i = 0 := by simp at hi₁; omega
    subst hi0; exact heq
  | @step tr₁ tr₂ st₁ st₁' st₂ st₂' hprev _ _ heq' ih =>
    intro i hi₁ hi₂
    have hlen : tr₁.length = tr₂.length := by
      have := hprev.same_length; simp at this; omega
    have hi₁_lt : i < tr₁.length + 2 := by simpa using hi₁
    have hi₂_lt : i < tr₂.length + 2 := by simpa using hi₂
    by_cases hlast : i = tr₁.length + 1
    · subst hlast
      have h1 : (tr₁ ++ [st₁, st₁'])[tr₁.length + 1]'hi₁ = st₁' := by
        rw [List.getElem_append_right (by omega)]; simp
      have h2 : (tr₂ ++ [st₂, st₂'])[tr₁.length + 1]'hi₂ = st₂' := by
        rw [List.getElem_append_right (by omega)]
        have : tr₁.length + 1 - tr₂.length = 1 := by omega
        simp [this]
      rw [h1, h2]; exact heq'
    · have hi₁' : i < (tr₁ ++ [st₁]).length := by simp; omega
      have hi₂' : i < (tr₂ ++ [st₂]).length := by simp; omega
      have hprev_eq := ih i hi₁' hi₂'
      have h1 : (tr₁ ++ [st₁, st₁'])[i]'hi₁ = (tr₁ ++ [st₁])[i]'hi₁' := by
        by_cases hlt : i < tr₁.length
        · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
        · have he : i = tr₁.length := by omega
          subst he; rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_right (Nat.le_refl _)]; simp
      have h2 : (tr₂ ++ [st₂, st₂'])[i]'hi₂ = (tr₂ ++ [st₂])[i]'hi₂' := by
        by_cases hlt : i < tr₂.length
        · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
        · have he : i = tr₂.length := by omega
          subst he; rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_right (Nat.le_refl _)]; simp
      rw [h1, h2]; exact hprev_eq

/-- **Theorem 2A (Full-Trace Lockstep Observational Equivalence)**:
    Given ANY sound checked trace `tr₁` under `elideMode = true` (where every state satisfies
    `WF` + weak-flag soundness, and every step is a mutator step or synchronized `MajorGC`) and
    any `WF`-preserving `elideMode = false` execution starting from `st₀`, there exists a
    lockstep all-barrier trace `tr₂` of identical length such that AT EVERY SAFE POINT `i`:
    - `tr₁[i].blk = tr₂[i].blk`, `tr₁[i].idx = tr₂[i].idx`, `tr₁[i].regs = tr₂[i].regs`,
      `tr₁[i].returned = tr₂[i].returned`;
    - `HeapWitnessEquiv TG tr₁[i].heap tr₂[i].heap` (identical live heap, roots, slots, `rc`, weak CBs);
    - `ReachObsEquiv TG tr₁[i].heap tr₂[i].heap` (identical reachable heap graphs). -/
theorem theorem_2A_lockstep_obs_equiv {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle}
    {fn : CoreFunction} (horacle : CallOracleSound TG FS oracle)
    (hwf_step2 : ∀ st st', WF TG st.heap → CoreStep TG oracle false fn st st' → WF TG st'.heap)
    {tr₁ : List ExecState}
    (ht₁ : CoreTrace TG oracle true fn tr₁)
    (hwf₁ : ∀ i (hi : i < tr₁.length), WF TG tr₁[i].heap ∧
      (∀ c wr x r, tr₁[i].heap.weakCB c = some wr → wr.target = some x →
        tr₁[i].heap.heap x = some r → r.hasWeak = true))
    (hlock : ∀ i (hi : i + 1 < tr₁.length),
      LockstepCoreStep TG oracle true fn (tr₁[i]'(Nat.lt_of_succ_lt hi)) tr₁[i + 1]) :
    ∃ tr₂, CoreTrace TG oracle false fn tr₂ ∧
      LockstepTrace TG oracle fn tr₁ tr₂ ∧
      tr₂.length = tr₁.length ∧
      (∀ i (hi : i < tr₂.length), WF TG tr₂[i].heap) ∧
      ∀ i (hi₁ : i < tr₁.length) (hi₂ : i < tr₂.length),
        ExecWitnessEquiv TG tr₁[i] tr₂[i] ∧
        ReachObsEquiv TG tr₁[i].heap tr₂[i].heap := by
  induction ht₁ with
  | single st =>
    refine ⟨[st], CoreTrace.single st, LockstepTrace.single (ExecWitnessEquiv.refl TG st), rfl, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact (hwf₁ 0 (by simp)).1
    · intro i hi₁ hi₂
      have hi0 : i = 0 := by simp at hi₁; omega
      subst hi0
      exact ⟨ExecWitnessEquiv.refl TG st, (HeapWitnessEquiv.refl TG st.heap).toReachObsEquiv⟩
  | @snoc tr st st' htr hstep ih =>
    have hwf_prev : ∀ i (hi : i < (tr ++ [st]).length), WF TG (tr ++ [st])[i].heap ∧
        (∀ c wr x r, (tr ++ [st])[i].heap.weakCB c = some wr → wr.target = some x →
          (tr ++ [st])[i].heap.heap x = some r → r.hasWeak = true) := by
      intro i hi
      have hi' : i < (tr ++ [st, st']).length := by simp at hi ⊢; omega
      have hget : (tr ++ [st])[i]'hi = (tr ++ [st, st'])[i]'hi' := by
        by_cases hlt : i < tr.length
        · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
        · have he : i = tr.length := by simp at hi; omega
          subst he
          rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_right (Nat.le_refl _)]
          simp
      rw [hget]; exact hwf₁ i hi'
    have hlock_prev : ∀ i (hi : i + 1 < (tr ++ [st]).length),
        LockstepCoreStep TG oracle true fn ((tr ++ [st])[i]'(Nat.lt_of_succ_lt hi)) (tr ++ [st])[i + 1] := by
      intro i hi
      have hi' : i + 1 < (tr ++ [st, st']).length := by simp at hi ⊢; omega
      have hst := hlock i hi'
      have hget1 : (tr ++ [st])[i]'(Nat.lt_of_succ_lt hi) = (tr ++ [st, st'])[i]'(Nat.lt_of_succ_lt hi') := by
        have hlt : i < tr.length := by simp at hi; omega
        rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
      have hget2 : (tr ++ [st])[i + 1]'hi = (tr ++ [st, st'])[i + 1]'hi' := by
        by_cases hlt : i + 1 < tr.length
        · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
        · have he : i + 1 = tr.length := by simp at hi; omega
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp [he]
      rw [hget1, hget2]; exact hst
    obtain ⟨tr₂, ht₂, hls, hlen2, hwf2_prev, _⟩ := ih hwf_prev hlock_prev
    have hne2 : tr₂ ≠ [] := by
      intro hnil; rw [hnil] at hlen2; simp at hlen2
    obtain ⟨tr₂_init, st₂, rfl⟩ := list_exists_append_last tr₂ hne2
    have hlen_init : tr₂_init.length = tr.length := by simp at hlen2; omega
    have hwf2_last : WF TG st₂.heap := by
      have h := hwf2_prev tr₂_init.length (by simp)
      rw [List.getElem_append_right (Nat.le_refl _)] at h
      simpa using h
    have hwf1_last : WF TG st.heap ∧
        (∀ c wr x r, st.heap.weakCB c = some wr → wr.target = some x →
          st.heap.heap x = some r → r.hasWeak = true) := by
      have h := hwf_prev tr.length (by simp)
      rw [List.getElem_append_right (Nat.le_refl _)] at h
      simpa using h
    have heq_last : ExecWitnessEquiv TG st st₂ := by
      have h := hls.equiv_at tr.length (by simp) (by simp; omega)
      have h1 : (tr ++ [st])[tr.length]'(by simp) = st := by
        rw [List.getElem_append_right (Nat.le_refl _)]; simp
      have h2 : (tr₂_init ++ [st₂])[tr.length]'(by simp; omega) = st₂ := by
        rw [List.getElem_append_right (by omega)]
        have : tr.length - tr₂_init.length = 0 := by omega
        simp [this]
      rw [h1, h2] at h; exact h
    have hst_last : LockstepCoreStep TG oracle true fn st st' := by
      have hi_last : tr.length + 1 < (tr ++ [st, st']).length := by simp
      have hst := hlock tr.length hi_last
      have h1 : (tr ++ [st, st'])[tr.length]'(Nat.lt_of_succ_lt hi_last) = st := by
        rw [List.getElem_append_right (Nat.le_refl _)]; simp
      have h2 : (tr ++ [st, st'])[tr.length + 1]'hi_last = st' := by
        rw [List.getElem_append_right (by omega)]; simp
      rw [h1, h2] at hst; exact hst
    obtain ⟨st₂', hstep2, heq'⟩ :=
      theorem_2A_lockstep_step horacle hwf1_last.1 hwf2_last hwf1_last.2 heq_last hst_last
    have hls' : LockstepTrace TG oracle fn (tr ++ [st, st']) (tr₂_init ++ [st₂, st₂']) :=
      LockstepTrace.step hls hstep hstep2 heq'
    have hwf2_last' : WF TG st₂'.heap := hwf_step2 st₂ st₂' hwf2_last hstep2
    refine ⟨tr₂_init ++ [st₂, st₂'], CoreTrace.snoc ht₂ hstep2, hls', ?_, ?_, ?_⟩
    · simp; omega
    · intro i hi
      by_cases hlast : i = tr₂_init.length + 1
      · subst hlast
        rw [List.getElem_append_right (by omega)]; simpa using hwf2_last'
      · have hi' : i < (tr₂_init ++ [st₂]).length := by simp at hi ⊢; omega
        have hget : (tr₂_init ++ [st₂, st₂'])[i]'hi = (tr₂_init ++ [st₂])[i]'hi' := by
          by_cases hlt : i < tr₂_init.length
          · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
          · have he : i = tr₂_init.length := by simp at hi'; omega
            subst he
            rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_right (Nat.le_refl _)]
            simp
        rw [hget]; exact hwf2_prev i hi'
    · intro i hi₁ hi₂
      have heq_i := hls'.equiv_at i hi₁ hi₂
      exact ⟨heq_i, heq_i.heap_eq.toReachObsEquiv⟩

end Theorem2A

/-! ## 3. Reachable-Heap Equivalence (`ReachObsEquiv`) Algebra & Preservation Lemmas -/

section ReachObsEquivSection

theorem ReachObsEquiv.refl (TG : TypeGraph) (σ : SafeState) : ReachObsEquiv TG σ σ where
  roots_eq := rfl
  reach_iff := fun _ => Iff.rfl
  reach_obs := fun _ _ _ _ h1 h2 => by rw [h1] at h2; cases h2; exact ⟨rfl, rfl, rfl, rfl⟩

theorem ReachObsEquiv.symm {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : ReachObsEquiv TG σ₁ σ₂) : ReachObsEquiv TG σ₂ σ₁ where
  roots_eq := h.roots_eq.symm
  reach_iff := fun o => (h.reach_iff o).symm
  reach_obs := fun o hr2 r₂ r₁ h2 h1 => by
    have ⟨hty, himm, hsl, hhw⟩ := h.reach_obs o ((h.reach_iff o).mpr hr2) r₁ r₂ h1 h2
    exact ⟨hty.symm, himm.symm, hsl.symm, hhw.symm⟩

theorem ReachObsEquiv.trans {TG : TypeGraph} {σ₁ σ₂ σ₃ : SafeState}
    (h12 : ReachObsEquiv TG σ₁ σ₂) (h23 : ReachObsEquiv TG σ₂ σ₃) :
    ReachObsEquiv TG σ₁ σ₃ where
  roots_eq := h12.roots_eq.trans h23.roots_eq
  reach_iff := fun o => (h12.reach_iff o).trans (h23.reach_iff o)
  reach_obs := fun o hr1 r₁ r₃ h1 h3 => by
    have hr2 : SafeState.Reach_heap TG σ₂ o := (h12.reach_iff o).mp hr1
    have hsome2 : (σ₂.heap o).isSome := (σ₂.heap_dom o).mpr hr2.1
    cases h2 : σ₂.heap o with
    | none => simp [h2] at hsome2
    | some r₂ =>
      have ⟨hty1, himm1, hsl1, hhw1⟩ := h12.reach_obs o hr1 r₁ r₂ h1 h2
      have ⟨hty2, himm2, hsl2, hhw2⟩ := h23.reach_obs o hr2 r₂ r₃ h2 h3
      exact ⟨hty1.trans hty2, himm1.trans himm2, hsl1.trans hsl2, hhw1.trans hhw2⟩

theorem ReachObsEquiv.reach_isArc_eq {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : ReachObsEquiv TG σ₁ σ₂) {o : ObjId} (hr : SafeState.Reach_heap TG σ₁ o) :
    σ₁.isArc o = σ₂.isArc o := by
  have hr2 : SafeState.Reach_heap TG σ₂ o := (h.reach_iff o).mp hr
  have hsome1 : (σ₁.heap o).isSome := (σ₁.heap_dom o).mpr hr.1
  have hsome2 : (σ₂.heap o).isSome := (σ₂.heap_dom o).mpr hr2.1
  cases h1 : σ₁.heap o with
  | none => simp [h1] at hsome1
  | some r₁ =>
    cases h2 : σ₂.heap o with
    | none => simp [h2] at hsome2
    | some r₂ =>
      have ⟨_, himm, _, _⟩ := h.reach_obs o hr r₁ r₂ h1 h2
      simp [SafeState.isArc, h1, h2, himm]

theorem ReachObsEquiv.reach_edges_iff {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : ReachObsEquiv TG σ₁ σ₂) {e : Edge ObjId SlotId}
    (hsrc : SafeState.Reach_heap TG σ₁ e.src) :
    e ∈ (σ₁.G_heap TG).edges ↔ e ∈ (σ₂.G_heap TG).edges := by
  have hsrc2 : SafeState.Reach_heap TG σ₂ e.src := (h.reach_iff e.src).mp hsrc
  have hsome1 : (σ₁.heap e.src).isSome := (σ₁.heap_dom e.src).mpr hsrc.1
  have hsome2 : (σ₂.heap e.src).isSome := (σ₂.heap_dom e.src).mpr hsrc2.1
  cases hr1 : σ₁.heap e.src with
  | none => simp [hr1] at hsome1
  | some r₁ =>
    cases hr2 : σ₂.heap e.src with
    | none => simp [hr2] at hsome2
    | some r₂ =>
      have ⟨hty, _, hsl, _⟩ := h.reach_obs e.src hsrc r₁ r₂ hr1 hr2
      constructor
      · intro he1
        have hdst1 : SafeState.Reach_heap TG σ₁ e.dst := by
          obtain ⟨_, r0, hr0, hwalk⟩ := hsrc
          exact ⟨((σ₁.G_heap TG).edges_valid e he1).2, r0, hr0, hwalk.trans (Reach.single ⟨e, he1, rfl, rfl⟩)⟩
        have hdst2_live : e.dst ∈ σ₂.liveIds := ((h.reach_iff e.dst).mp hdst1).1
        obtain ⟨r1', hr1', hs, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he1
        rw [hr1] at hr1'; cases hr1'
        exact SafeState.mem_heapEdges_iff.mpr ⟨r₂, hr2, hty ▸ hs, hsl ▸ hval, hdst2_live⟩
      · intro he2
        have hdst2 : SafeState.Reach_heap TG σ₂ e.dst := by
          obtain ⟨_, r0, hr0, hwalk⟩ := hsrc2
          exact ⟨((σ₂.G_heap TG).edges_valid e he2).2, r0, hr0, hwalk.trans (Reach.single ⟨e, he2, rfl, rfl⟩)⟩
        have hdst1_live : e.dst ∈ σ₁.liveIds := ((h.reach_iff e.dst).mpr hdst2).1
        obtain ⟨r2', hr2', hs, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he2
        rw [hr2] at hr2'; cases hr2'
        exact SafeState.mem_heapEdges_iff.mpr ⟨r₁, hr1, hty.symm ▸ hs, hsl.symm ▸ hval, hdst1_live⟩

/-- Any GC round/multi-round transition satisfying `MultiRoundSoundSpec` preserves `ReachObsEquiv`. -/
theorem multiRoundSoundSpec_reachObsEquiv {TG : TypeGraph} {σ σ' : SafeState}
    (h : MultiRoundSoundSpec TG σ σ') : ReachObsEquiv TG σ σ' where
  roots_eq := h.roots_eq.symm
  reach_iff := fun o => (h.reach_iff o).symm
  reach_obs := fun o hreach r₁ r₂ h1 h2 => by
    have ho' : o ∈ σ'.liveIds := h.reach_sub_live o hreach
    obtain ⟨r0, hr0, hty, himm, hsl, hhw⟩ := h.surv_pres o ho' r₂ h2
    rw [h1] at hr0; cases hr0
    exact ⟨hty.symm, himm.symm, hsl.symm, hhw.symm⟩

/-- `MinorGC` is an observational stutter under `ReachObsEquiv` for ANY admissible `SurvivorOperator U`. -/
theorem minorGC_reachObsEquiv {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) :
    ReachObsEquiv TG σ (minorGC TG U σ).1 := by
  have ⟨_, _, hroots, hreach, hsurv⟩ := theorem_2_minorGC_sound U hwf
  exact {
    roots_eq := hroots.symm
    reach_iff := fun o => (hreach o).symm
    reach_obs := fun o hr1 r₁ r₂ h1 h2 => by
      have ho' : o ∈ (minorGC TG U σ).1.liveIds := ((hreach o).mpr hr1).1
      obtain ⟨r0, hr0, hty, himm, hsl, hhw⟩ := hsurv o ho' r₂ h2
      rw [h1] at hr0; cases hr0
      exact ⟨hty.symm, himm.symm, hsl.symm, hhw.symm⟩
  }

/-- `MajorGC` is an observational stutter under `ReachObsEquiv` for ANY admissible `SurvivorOperator U`. -/
theorem majorGC_reachObsEquiv {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (hwf : WF TG σ) :
    ReachObsEquiv TG σ (majorGC TG U σ).1 :=
  multiRoundSoundSpec_reachObsEquiv (theorem_2_majorGC_sound U hwf)

/-- Auxiliary: `cascadeStep` never alters `hasWeak` on any surviving object. -/
private theorem cascadeStep_hasWeak_pres {TG : TypeGraph} (σ : SafeState) (z : ObjId) (rest : List ObjId) :
    let σ' := (cascadeStep TG σ z rest).1
    ∀ o r', σ'.heap o = some r' → ∃ r, σ.heap o = some r ∧ r'.hasWeak = r.hasWeak := by
  intro σ' o r' hr'
  unfold σ' cascadeStep at hr'
  cases hz : σ.heap z with
  | none =>
    simp only [hz] at hr'
    exact ⟨r', hr', rfl⟩
  | some rz =>
    simp only [hz] at hr'
    by_cases hgt : rz.rc > 1
    · simp only [hgt, ite_true, SafeState.setRc, SafeState.updateObj] at hr'
      by_cases hoz : o = z
      · subst hoz
        simp only [ite_true, hz, Option.map_some, Option.some.injEq] at hr'
        subst hr'; exact ⟨rz, hz, rfl⟩
      · simp only [hoz, ite_false] at hr'
        exact ⟨r', hr', rfl⟩
    · simp only [hgt, ite_false, SafeState.deleteObj] at hr'
      by_cases hoz : o = z
      · simp [hoz] at hr'
      · simp only [hoz, ite_false] at hr'
        exact ⟨r', hr', rfl⟩

/-- Auxiliary: `cascadeReleaseFuel` never alters `hasWeak` on any surviving object. -/
private theorem cascadeReleaseFuel_hasWeak_pres {TG : TypeGraph} :
    ∀ fuel (σ : SafeState) (Q popped : List ObjId) (pops frees : Nat) (o : ObjId) (r' : ObjRecord),
      (cascadeReleaseFuel TG fuel σ Q popped pops frees).1.heap o = some r' →
      ∃ r, σ.heap o = some r ∧ r'.hasWeak = r.hasWeak := by
  intro fuel
  induction fuel with
  | zero => intro σ _ _ _ _ o r' hr'; exact ⟨r', hr', rfl⟩
  | succ fuel ih =>
    intro σ Q popped pops frees o r' hr'
    cases Q with
    | nil => exact ⟨r', hr', rfl⟩
    | cons z rest =>
      dsimp only [cascadeReleaseFuel] at hr'
      obtain ⟨r1, hr1, hhw1⟩ := ih _ _ _ _ _ o r' hr'
      obtain ⟨r0, hr0, hhw0⟩ := cascadeStep_hasWeak_pres σ z rest o r1 hr1
      exact ⟨r0, hr0, hhw1.trans hhw0⟩

/-- **`CascadeRelease` Preserves `ReachObsEquiv`**: under `PreReleaseWF`, `cascadeRelease` only frees
    unreachable zero-rc garbage, leaving `roots`, `Reach_heap`, and all reachable object metadata intact. -/
theorem cascadeRelease_reachObsEquiv {TG : TypeGraph} {σ : SafeState} {Q : List ObjId}
    (hpre : PreReleaseWF TG σ Q) :
    ReachObsEquiv TG σ (cascadeRelease TG σ Q).1 := by
  have hlem := lemma_1_1_cascadeRelease hpre
  let σ' := (cascadeRelease TG σ Q).1
  have hsub : IsSubgraph (σ'.G_heap TG) (σ.G_heap TG) := hlem.2.2.2.2.1
  have hroots : σ'.roots = σ.roots := hlem.2.2.2.2.2.1
  have hslots := hlem.2.2.2.2.2.2.1
  have hreach_live := hlem.2.2.2.2.2.2.2.2.2.1
  have hreach_iff : ∀ o, SafeState.Reach_heap TG σ' o ↔ SafeState.Reach_heap TG σ o :=
    reach_heap_iff_of_surviving_subgraph hsub hroots hreach_live
      (fun o ho r' hr' => let ⟨r, hr, hty, _, hsl⟩ := hslots o ho r' hr'; ⟨r, hr, hty, hsl⟩)
      hpre.i3_root_closure
  exact {
    roots_eq := hroots.symm
    reach_iff := fun o => (hreach_iff o).symm
    reach_obs := fun o hr1 r₁ r₂ h1 h2 => by
      have ho' : o ∈ σ'.liveIds := hreach_live o hr1
      obtain ⟨r0, hr0, hty, himm, hsl⟩ := hslots o ho' r₂ h2
      obtain ⟨r0', hr0', hhw⟩ := cascadeReleaseFuel_hasWeak_pres _ σ Q [] 0 0 o r₂ h2
      rw [h1] at hr0 hr0'; cases hr0; cases hr0'
      exact ⟨hty.symm, himm.symm, hsl.symm, hhw.symm⟩
  }

/-- `execAlloc` at a common fresh ID `o` preserves `ReachObsEquiv`. -/
theorem execAlloc_reachObsEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂)
    (h : ReachObsEquiv TG σ₁ σ₂) {o : ObjId}
    (hf1 : o ∉ σ₁.liveIds) (hf2 : o ∉ σ₂.liveIds) (t : TypeId) :
    ReachObsEquiv TG (execAlloc TG σ₁ o hf1 t) (execAlloc TG σ₂ o hf2 t) := by
  have hE : ∀ (σ : SafeState) (hwf : WF TG σ) (hf : o ∉ σ.liveIds) (e : Edge ObjId SlotId),
      e ∈ ((execAlloc TG σ o hf t).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
    intro σ hwf hf e
    simp only [execAlloc, SafeState.G_heap, SafeState.mem_heapEdges_iff]
    constructor
    · rintro ⟨r, hr, hs_slot, hval, _⟩
      by_cases hsrc : e.src = o
      · subst hsrc; simp only [ite_true, Option.some.injEq] at hr; subst hr
        simp [hs_slot] at hval
      · simp only [hsrc, ite_false] at hr
        exact ⟨r, hr, hs_slot, hval, hwf.i3_heap_closure e.src r e.slot e.dst hr hs_slot hval⟩
    · rintro ⟨r, hr, hs_slot, hval, hdst⟩
      have hsrc : e.src ≠ o := fun heq => hf (heq ▸ (σ.heap_dom e.src).mp (by simp [hr]))
      exact ⟨r, by simp [hsrc, hr], hs_slot, hval, List.mem_cons_of_mem o hdst⟩
  have hreach_char : ∀ (σ : SafeState) (hwf : WF TG σ) (hf : o ∉ σ.liveIds) (x : ObjId),
      SafeState.Reach_heap TG (execAlloc TG σ o hf t) x ↔ x = o ∨ SafeState.Reach_heap TG σ x := by
    intro σ hwf hf x
    constructor
    · rintro ⟨hx_live, r0, hr0, hwalk⟩
      have hwalk0 : Reach (σ.G_heap TG) r0 x := hwalk.mono fun e he => (hE σ hwf hf e).mp he
      by_cases hr0o : r0 = o
      · subst hr0o
        cases hwalk0 with
        | refl => exact Or.inl rfl
        | step hadj _ =>
          exact False.elim (hf hadj.src_mem)
      · have hr0' : σ.rootSupp r0 := by
          unfold SafeState.rootSupp at hr0 ⊢
          simpa [execAlloc, hr0o] using hr0
        have hlast : ∀ {a b c}, Adj (σ.G_heap TG) a b → Reach (σ.G_heap TG) b c → c ∈ σ.liveIds := by
          intro a b c ha hrr
          induction hrr generalizing a with
          | refl => exact ha.dst_mem
          | step ha' _ ih => exact ih ha'
        have hx_live0 : x ∈ σ.liveIds := by
          cases hwalk0 with
          | refl => exact hwf.i3_root_closure x hr0'
          | step hadj hrest => exact hlast hadj hrest
        exact Or.inr ⟨hx_live0, r0, hr0', hwalk0⟩
    · rintro (hx_eq | ⟨hx_live, r0, hr0, hwalk⟩)
      · subst hx_eq
        refine ⟨List.mem_cons_self .., x, ?_, Reach.refl x⟩
        unfold SafeState.rootSupp; simp [execAlloc]
      · refine ⟨List.mem_cons_of_mem o hx_live, r0, ?_, hwalk.mono fun e he => (hE σ hwf hf e).mpr he⟩
        unfold SafeState.rootSupp at hr0 ⊢
        by_cases hr0o : r0 = o
        · subst hr0o; simp [execAlloc]
        · simpa [execAlloc, hr0o] using hr0
  refine {
    roots_eq := by funext x; simp [execAlloc, h.roots_eq]
    reach_iff := fun x => by
      rw [hreach_char σ₁ hwf₁ hf1 x, hreach_char σ₂ hwf₂ hf2 x, h.reach_iff x]
    reach_obs := fun x hx r₁ r₂ h1 h2 => by
      simp only [execAlloc] at h1 h2
      by_cases hxo : x = o
      · subst hxo
        simp only [ite_true, Option.some.injEq] at h1 h2
        subst h1; subst h2; exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [hxo, ite_false] at h1 h2
        rcases (hreach_char σ₁ hwf₁ hf1 x).mp hx with rfl | hx1
        · exact absurd rfl hxo
        · exact h.reach_obs x hx1 r₁ r₂ h1 h2
  }

/-- `execAddRoot` on a reachable object `o` preserves `ReachObsEquiv`. -/
theorem execAddRoot_reachObsEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : ReachObsEquiv TG σ₁ σ₂) {o : ObjId} (ho : SafeState.Reach_heap TG σ₁ o) :
    ReachObsEquiv TG (execAddRoot σ₁ o) (execAddRoot σ₂ o) := by
  have haux : ∀ (σ : SafeState) (ho_r : SafeState.Reach_heap TG σ o),
      (execAddRoot σ o).roots = (σ.incRoot o).roots ∧
      (∀ x, SafeState.Reach_heap TG (execAddRoot σ o) x ↔ SafeState.Reach_heap TG σ x) ∧
      (∀ x r', (execAddRoot σ o).heap x = some r' →
        ∃ r, σ.heap x = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧
          r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak) := by
    intro σ ho_r
    have hE : ∀ e, e ∈ ((execAddRoot σ o).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
      intro e; unfold execAddRoot; dsimp only
      cases σ.heap o with
      | none => exact Iff.rfl
      | some ro =>
        dsimp only
        cases ro.immortal with
        | true => exact Iff.rfl
        | false => exact SafeState.setRc_G_heap_edges TG (σ.incRoot o) o (ro.rc + 1) e
    have hlive : (execAddRoot σ o).liveIds = σ.liveIds := by
      unfold execAddRoot; dsimp only
      cases σ.heap o with
      | none => rfl
      | some ro => dsimp only; cases ro.immortal <;> rfl
    have hrt : (execAddRoot σ o).roots = (σ.incRoot o).roots := by
      unfold execAddRoot; dsimp only
      cases σ.heap o with
      | none => rfl
      | some ro => dsimp only; cases ro.immortal <;> rfl
    refine ⟨hrt, fun x => ?_, fun x r' hr' => ?_⟩
    · constructor
      · rintro ⟨hx, r0, hr0, hwalk⟩
        have hwalk0 : Reach (σ.G_heap TG) r0 x := hwalk.mono fun e he => (hE e).mp he
        have hx' : x ∈ σ.liveIds := hlive ▸ hx
        unfold SafeState.rootSupp at hr0
        rw [hrt] at hr0
        by_cases hro : r0 = o
        · subst hro
          obtain ⟨_, r1, hr1, hwalk1⟩ := ho_r
          exact ⟨hx', r1, hr1, hwalk1.trans hwalk0⟩
        · exact ⟨hx', r0, by simpa [SafeState.rootSupp, SafeState.incRoot, hro] using hr0, hwalk0⟩
      · rintro ⟨hx, r0, hr0, hwalk⟩
        have hx' : x ∈ (execAddRoot σ o).liveIds := hlive.symm ▸ hx
        refine ⟨hx', r0, ?_, hwalk.mono fun e he => (hE e).mpr he⟩
        unfold SafeState.rootSupp at hr0 ⊢
        rw [hrt]
        by_cases hro : r0 = o
        · subst hro; simp [SafeState.incRoot]
        · simpa [SafeState.incRoot, hro] using hr0
    · unfold execAddRoot at hr'; dsimp only at hr'
      cases hro : σ.heap o with
      | none => rw [hro] at hr'; exact ⟨r', hr', rfl, rfl, rfl, rfl⟩
      | some ro =>
        rw [hro] at hr'
        cases himm : ro.immortal with
        | true => simp only [himm, ite_true] at hr'; exact ⟨r', hr', rfl, rfl, rfl, rfl⟩
        | false =>
          simp only [himm, Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj, SafeState.incRoot] at hr'
          by_cases hxo : x = o
          · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr'
            subst hr'; exact ⟨ro, hro, rfl, rfl, rfl, rfl⟩
          · simp only [hxo, ite_false] at hr'; exact ⟨r', hr', rfl, rfl, rfl, rfl⟩
  obtain ⟨hrt1, hreach1, hheap1⟩ := haux σ₁ ho
  obtain ⟨hrt2, hreach2, hheap2⟩ := haux σ₂ ((h.reach_iff o).mp ho)
  refine {
    roots_eq := by rw [hrt1, hrt2]; funext x; simp [SafeState.incRoot, h.roots_eq]
    reach_iff := fun x => by rw [hreach1 x, hreach2 x, h.reach_iff x]
    reach_obs := fun x hx r₁' r₂' h1' h2' => by
      obtain ⟨r₁, hr₁, hty1, himm1, hsl1, hhw1⟩ := hheap1 x r₁' h1'
      obtain ⟨r₂, hr₂, hty2, himm2, hsl2, hhw2⟩ := hheap2 x r₂' h2'
      have ⟨hty, himm, hsl, hhw⟩ := h.reach_obs x ((hreach1 x).mp hx) r₁ r₂ hr₁ hr₂
      exact ⟨hty1.trans (hty.trans hty2.symm), himm1.trans (himm.trans himm2.symm),
        hsl1.trans (hsl.trans hsl2.symm), hhw1.trans (hhw.trans hhw2.symm)⟩
  }

/-- `decRoot o` preserves `ReachObsEquiv`. -/
theorem decRoot_reachObsEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂)
    (h : ReachObsEquiv TG σ₁ σ₂) (o : ObjId) :
    ReachObsEquiv TG (σ₁.decRoot o) (σ₂.decRoot o) := by
  have hwalk_trans : ∀ {σa σb : SafeState}, ReachObsEquiv TG σa σb →
      ∀ a b, SafeState.Reach_heap TG σa a → Reach (σa.G_heap TG) a b →
        Reach (σb.G_heap TG) a b ∧ SafeState.Reach_heap TG σa b := by
    intro σa σb hab a b ha hr
    induction hr with
    | refl => exact ⟨Reach.refl _, ha⟩
    | @step x y w hadj _ ih =>
      obtain ⟨e, he, rfl, rfl⟩ := hadj
      have he_b : e ∈ (σb.G_heap TG).edges := (hab.reach_edges_iff ha).mp he
      have hy_reach : SafeState.Reach_heap TG σa e.dst := by
        obtain ⟨_, r0, hr0, hwa⟩ := ha
        exact ⟨((σa.G_heap TG).edges_valid e he).2, r0, hr0, hwa.trans (Reach.single ⟨e, he, rfl, rfl⟩)⟩
      obtain ⟨hw_b, hwb_reach⟩ := ih hy_reach
      exact ⟨Reach.step ⟨e, he_b, rfl, rfl⟩ hw_b, hwb_reach⟩
  have hdec_root_le : ∀ (σ : SafeState) r0, (σ.decRoot o).rootSupp r0 → σ.rootSupp r0 := by
    intro σ r0 hr0
    unfold SafeState.rootSupp at hr0 ⊢
    unfold SafeState.decRoot at hr0
    by_cases hro : r0 = o
    · subst hro; simp only [ite_true] at hr0; omega
    · simp only [hro, ite_false] at hr0; exact hr0
  have hreach_sub1 : ∀ x, SafeState.Reach_heap TG (σ₁.decRoot o) x → SafeState.Reach_heap TG σ₁ x := by
    intro x ⟨hx, r0, hr0, hwalk⟩
    exact ⟨hx, r0, hdec_root_le σ₁ r0 hr0, hwalk⟩
  have hroots_eq : (σ₁.decRoot o).roots = (σ₂.decRoot o).roots := by
    funext x; simp [SafeState.decRoot, h.roots_eq]
  refine {
    roots_eq := hroots_eq
    reach_iff := fun x => by
      constructor
      · intro ⟨_, r0, hr0, hwalk⟩
        have hr0_1 : σ₁.rootSupp r0 := hdec_root_le σ₁ r0 hr0
        have hr0_reach : SafeState.Reach_heap TG σ₁ r0 := ⟨hwf₁.i3_root_closure r0 hr0_1, r0, hr0_1, Reach.refl r0⟩
        obtain ⟨hwalk2, hx1⟩ := hwalk_trans h r0 x hr0_reach hwalk
        have hx2_live : x ∈ σ₂.liveIds := ((h.reach_iff x).mp hx1).1
        have hr0_2 : (σ₂.decRoot o).rootSupp r0 := by unfold SafeState.rootSupp at hr0 ⊢; rw [← hroots_eq]; exact hr0
        exact ⟨hx2_live, r0, hr0_2, hwalk2⟩
      · intro ⟨_, r0, hr0, hwalk⟩
        have hr0_2 : σ₂.rootSupp r0 := hdec_root_le σ₂ r0 hr0
        have hr0_reach : SafeState.Reach_heap TG σ₂ r0 := ⟨hwf₂.i3_root_closure r0 hr0_2, r0, hr0_2, Reach.refl r0⟩
        obtain ⟨hwalk1, hx2⟩ := hwalk_trans h.symm r0 x hr0_reach hwalk
        have hx1_live : x ∈ σ₁.liveIds := ((h.reach_iff x).mpr hx2).1
        have hr0_1 : (σ₁.decRoot o).rootSupp r0 := by unfold SafeState.rootSupp at hr0 ⊢; rw [hroots_eq]; exact hr0
        exact ⟨hx1_live, r0, hr0_1, hwalk1⟩
    reach_obs := fun x hx r₁ r₂ h1 h2 =>
      h.reach_obs x (hreach_sub1 x hx) r₁ r₂ h1 h2
  }

/-- Auxiliary `PreReleaseWF` certificate for `DropRoot` (when `σ.roots o ≥ 1` and `(σ.decRoot o).isArc o`). -/
private theorem dropRoot_preRelease {TG : TypeGraph} {σ : SafeState}
    (hs : StructuralWF TG σ) {o : ObjId} (hroot : σ.roots o ≥ 1)
    (ho_arc : (σ.decRoot o).isArc o = true) :
    PreReleaseWF TG (σ.decRoot o) [o] where
  slots_dom := hs.slots_dom
  modified_accounting := fun x r hr himm => by
    have hacc := hs.i1_arc_accounting x r hr himm
    have hin : inDeg ((σ.decRoot o).G_heap TG) x = inDeg (σ.G_heap TG) x := rfl
    rw [hin]
    by_cases hxo : x = o
    · subst hxo
      have hcnt : [x].count x = 1 := by simp
      rw [hcnt]; change r.rc = inDeg (σ.G_heap TG) x + (if x = x then σ.roots x - 1 else σ.roots x) + 1
      simp only [ite_true]; omega
    · have hcnt : [o].count x = 0 := List.count_eq_zero.mpr (by simp [hxo])
      rw [hcnt]; simp only [SafeState.decRoot, hxo, ite_false]; omega
  i1_immortal := hs.i1_immortal
  i2_live_pos := hs.i2_live_pos
  i3_root_closure := fun x hx => by
    apply hs.i3_root_closure x
    by_cases hxo : x = o
    · subst hxo; omega
    · simp [SafeState.decRoot, hxo] at hx; exact hx
  i3_heap_closure := hs.i3_heap_closure
  i3_weak_closure := hs.i3_weak_closure
  i3_weak_unique := hs.i3_weak_unique
  i4_disjoint := hs.i4_disjoint
  i4_subset_cyc := hs.i4_subset_cyc
  i4_header_bit := hs.i4_header_bit
  i6_prim_leaf_closure := hs.i6_prim_leaf_closure
  i6_type_graph := hs.i6_type_graph
  worklist_arc := fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz; exact ho_arc

/-- `execDropRoot` on a rooted object `o` preserves `ReachObsEquiv`. -/
theorem execDropRoot_reachObsEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂)
    (h : ReachObsEquiv TG σ₁ σ₂) {o : ObjId} (hroot : σ₁.roots o ≥ 1) :
    ReachObsEquiv TG (execDropRoot TG σ₁ o) (execDropRoot TG σ₂ o) := by
  have hdec := decRoot_reachObsEquiv hwf₁ hwf₂ h o
  have hroot2 : σ₂.roots o ≥ 1 := h.roots_eq ▸ hroot
  have hcas1 : ReachObsEquiv TG (σ₁.decRoot o) (execDropRoot TG σ₁ o) := by
    unfold execDropRoot; dsimp only
    by_cases ha : (σ₁.decRoot o).isArc o = true
    · simp only [ha, ite_true]
      exact cascadeRelease_reachObsEquiv (dropRoot_preRelease hwf₁.toStructural hroot ha)
    · simp only [ha, Bool.false_eq_true, ite_false]
      exact ReachObsEquiv.refl TG _
  have hcas2 : ReachObsEquiv TG (σ₂.decRoot o) (execDropRoot TG σ₂ o) := by
    unfold execDropRoot; dsimp only
    by_cases ha : (σ₂.decRoot o).isArc o = true
    · simp only [ha, ite_true]
      exact cascadeRelease_reachObsEquiv (dropRoot_preRelease hwf₂.toStructural hroot2 ha)
    · simp only [ha, Bool.false_eq_true, ite_false]
      exact ReachObsEquiv.refl TG _
  exact hcas1.symm.trans (hdec.trans hcas2)

/-- `execStoreMoveNullOrOOB` preserves `ReachObsEquiv`. -/
theorem execStoreMoveNullOrOOB_reachObsEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂)
    (h : ReachObsEquiv TG σ₁ σ₂) {y : Val}
    (hy_root : ∀ v, y = Val.ptr v → σ₁.roots v ≥ 1) :
    ReachObsEquiv TG (execStoreMoveNullOrOOB TG σ₁ y) (execStoreMoveNullOrOOB TG σ₂ y) := by
  unfold execStoreMoveNullOrOOB
  cases y with
  | null => exact h
  | scalar => exact h
  | ptr v => exact execDropRoot_reachObsEquiv hwf₁ hwf₂ h (hy_root v rfl)

/-- Transfer of `StoreTypeCompat` across `ReachObsEquiv` for reachable receiver `u` and value `y`. -/
theorem storeTypeCompat_of_reachObsEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : ReachObsEquiv TG σ₁ σ₂) {u : ObjId} (hu : SafeState.Reach_heap TG σ₁ u)
    {y : Val} (hy : ∀ v, y = Val.ptr v → SafeState.Reach_heap TG σ₁ v)
    (hcompat₁ : StoreTypeCompat TG σ₁ u y) :
    StoreTypeCompat TG σ₂ u y := by
  intro ru2 v rv2 hu2 hyv hv2
  have hsome_u1 : (σ₁.heap u).isSome := (σ₁.heap_dom u).mpr hu.1
  cases hu1 : σ₁.heap u with
  | none => simp [hu1] at hsome_u1
  | some ru1 =>
    have hv_reach : SafeState.Reach_heap TG σ₁ v := hy v hyv
    have hsome_v1 : (σ₁.heap v).isSome := (σ₁.heap_dom v).mpr hv_reach.1
    cases hv1 : σ₁.heap v with
    | none => simp [hv1] at hsome_v1
    | some rv1 =>
      have ⟨htyu, _, _, _⟩ := h.reach_obs u hu ru1 ru2 hu1 hu2
      have ⟨htyv, _, _, _⟩ := h.reach_obs v hv_reach rv1 rv2 hv1 hv2
      rw [← htyu, ← htyv]
      exact hcompat₁ ru1 v rv1 hu1 hyv hv1

/-- Unified micro-steps `μ_1 .. μ_3` preservation of `ReachObsEquiv` covering BOTH `StoreCopy`
    (where `σᵢ' = micro1_copy σᵢ y`) and `StoreMove` (where `σᵢ' = micro1_move σᵢ y`). -/
private theorem store_micro13_reachObsEquiv {TG : TypeGraph}
    {σ₁ σ₂ σ₁' σ₂' : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂)
    (h : ReachObsEquiv TG σ₁ σ₂)
    {u : ObjId} {ru₁ : ObjRecord}
    (hu_reach : SafeState.Reach_heap TG σ₁ u)
    (hu1 : σ₁.heap u = some ru₁)
    {s : SlotId} (hslot : s ∈ TG.strongSlots ru₁.ty)
    {y : Val} (hy_reach : ∀ v, y = Val.ptr v → SafeState.Reach_heap TG σ₁ v)
    (h1_live : σ₁'.liveIds = σ₁.liveIds)
    (h2_live : σ₂'.liveIds = σ₂.liveIds)
    (h1_edges : ∀ e, e ∈ (σ₁'.G_heap TG).edges ↔ e ∈ (σ₁.G_heap TG).edges)
    (h2_edges : ∀ e, e ∈ (σ₂'.G_heap TG).edges ↔ e ∈ (σ₂.G_heap TG).edges)
    (h1_heap : ∀ x r', σ₁'.heap x = some r' → ∃ r, σ₁.heap x = some r ∧
      r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak)
    (h2_heap : ∀ x r', σ₂'.heap x = some r' → ∃ r, σ₂.heap x = some r ∧
      r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak)
    (hroots_eq : σ₁'.roots = σ₂'.roots)
    (hroots_le1 : ∀ r0, σ₁'.rootSupp r0 → σ₁.rootSupp r0) :
    ReachObsEquiv TG (σ₁'.setSlot u s y) (σ₂'.setSlot u s y) := by
  have hu_reach2 : SafeState.Reach_heap TG σ₂ u := (h.reach_iff u).mp hu_reach
  have hsome_u1' : (σ₁'.heap u).isSome := (σ₁'.heap_dom u).mpr (h1_live ▸ hu_reach.1)
  have hsome_u2 : (σ₂.heap u).isSome := (σ₂.heap_dom u).mpr hu_reach2.1
  have hsome_u2' : (σ₂'.heap u).isSome := (σ₂'.heap_dom u).mpr (h2_live ▸ hu_reach2.1)
  cases hu1' : σ₁'.heap u with
  | none => simp [hu1'] at hsome_u1'
  | some ru1' =>
    cases hu2 : σ₂.heap u with
    | none => simp [hu2] at hsome_u2
    | some ru2 =>
      cases hu2' : σ₂'.heap u with
      | none => simp [hu2'] at hsome_u2'
      | some ru2' =>
        obtain ⟨ru10, hru10, hty1', _, _, _⟩ := h1_heap u ru1' hu1'
        rw [hu1] at hru10; cases hru10
        obtain ⟨ru20, hru20, hty2', _, _, _⟩ := h2_heap u ru2' hu2'
        rw [hu2] at hru20; cases hru20
        have ⟨htyu, _, _, _⟩ := h.reach_obs u hu_reach ru₁ ru2 hu1 hu2
        have hslot1' : s ∈ TG.strongSlots ru1'.ty := hty1' ▸ hslot
        have hslot2' : s ∈ TG.strongSlots ru2'.ty := hty2' ▸ htyu ▸ hslot
        have hroots_le2 : ∀ r0, σ₂'.rootSupp r0 → σ₂.rootSupp r0 := by
          intro r0 hr0
          unfold SafeState.rootSupp at hr0 ⊢
          rw [← h.roots_eq]
          exact hroots_le1 r0 (by unfold SafeState.rootSupp; rw [hroots_eq]; exact hr0)
        -- Step A: Every edge from a `σ₁`-reachable source agrees between `σ₁'.setSlot` and `σ₂'.setSlot`.
        have hedges_agree : ∀ e, SafeState.Reach_heap TG σ₁ e.src →
            (e ∈ ((σ₁'.setSlot u s y).G_heap TG).edges ↔ e ∈ ((σ₂'.setSlot u s y).G_heap TG).edges) := by
          intro e hsrc1
          rw [SafeState.setSlot_G_heap_edges TG σ₁' hu1' hslot1' y e,
              SafeState.setSlot_G_heap_edges TG σ₂' hu2' hslot2' y e,
              h1_live, h2_live, h1_edges e, h2_edges e, h.reach_edges_iff hsrc1]
          constructor
          · rintro (⟨h1, h2, h3, _⟩ | hrest)
            · exact Or.inl ⟨h1, h2, h3, ((h.reach_iff e.dst).mp (hy_reach e.dst h3)).1⟩
            · exact Or.inr hrest
          · rintro (⟨h1, h2, h3, _⟩ | hrest)
            · exact Or.inl ⟨h1, h2, h3, (hy_reach e.dst h3).1⟩
            · exact Or.inr hrest
        -- Step B: Walk transfer in both directions + containment inside `Reach_heap TG σ₁ / σ₂`.
        have hwalk12 : ∀ a b, SafeState.Reach_heap TG σ₁ a →
            Reach ((σ₁'.setSlot u s y).G_heap TG) a b →
            Reach ((σ₂'.setSlot u s y).G_heap TG) a b ∧ SafeState.Reach_heap TG σ₁ b := by
          intro a b ha hwalk
          induction hwalk with
          | refl => exact ⟨Reach.refl _, ha⟩
          | @step x z w hadj _ ih =>
            obtain ⟨e, he, rfl, rfl⟩ := hadj
            have he2 : e ∈ ((σ₂'.setSlot u s y).G_heap TG).edges := (hedges_agree e ha).mp he
            have hz1 : SafeState.Reach_heap TG σ₁ e.dst := by
              rcases (SafeState.setSlot_G_heap_edges TG σ₁' hu1' hslot1' y e).mp he with
                ⟨_, _, hyv, _⟩ | ⟨he1', _⟩
              · exact hy_reach e.dst hyv
              · have he1 : e ∈ (σ₁.G_heap TG).edges := (h1_edges e).mp he1'
                obtain ⟨_, r0, hr0, hw0⟩ := ha
                exact ⟨((σ₁.G_heap TG).edges_valid e he1).2, r0, hr0, hw0.trans (Reach.single ⟨e, he1, rfl, rfl⟩)⟩
            obtain ⟨hw2, hwb⟩ := ih hz1
            exact ⟨Reach.step ⟨e, he2, rfl, rfl⟩ hw2, hwb⟩
        have hwalk21 : ∀ a b, SafeState.Reach_heap TG σ₂ a →
            Reach ((σ₂'.setSlot u s y).G_heap TG) a b →
            Reach ((σ₁'.setSlot u s y).G_heap TG) a b ∧ SafeState.Reach_heap TG σ₂ b := by
          intro a b ha hwalk
          induction hwalk with
          | refl => exact ⟨Reach.refl _, ha⟩
          | @step x z w hadj _ ih =>
            obtain ⟨e, he, rfl, rfl⟩ := hadj
            have ha1 : SafeState.Reach_heap TG σ₁ e.src := (h.reach_iff e.src).mpr ha
            have he1 : e ∈ ((σ₁'.setSlot u s y).G_heap TG).edges := (hedges_agree e ha1).mpr he
            have hz2 : SafeState.Reach_heap TG σ₂ e.dst := by
              rcases (SafeState.setSlot_G_heap_edges TG σ₂' hu2' hslot2' y e).mp he with
                ⟨_, _, hyv, _⟩ | ⟨he2', _⟩
              · exact (h.reach_iff e.dst).mp (hy_reach e.dst hyv)
              · have he2 : e ∈ (σ₂.G_heap TG).edges := (h2_edges e).mp he2'
                obtain ⟨_, r0, hr0, hw0⟩ := ha
                exact ⟨((σ₂.G_heap TG).edges_valid e he2).2, r0, hr0, hw0.trans (Reach.single ⟨e, he2, rfl, rfl⟩)⟩
            obtain ⟨hw1, hwb⟩ := ih hz2
            exact ⟨Reach.step ⟨e, he1, rfl, rfl⟩ hw1, hwb⟩
        have hreach_sub1 : ∀ x, SafeState.Reach_heap TG (σ₁'.setSlot u s y) x → SafeState.Reach_heap TG σ₁ x := by
          intro x ⟨_, r0, hr0, hwalk⟩
          have hr0_1 : σ₁.rootSupp r0 := hroots_le1 r0 hr0
          have hr0_r : SafeState.Reach_heap TG σ₁ r0 := ⟨hwf₁.i3_root_closure r0 hr0_1, r0, hr0_1, Reach.refl r0⟩
          exact (hwalk12 r0 x hr0_r hwalk).2
        refine {
          roots_eq := hroots_eq
          reach_iff := fun x => by
            constructor
            · intro ⟨_, r0, hr0, hwalk⟩
              have hr0_1 : σ₁.rootSupp r0 := hroots_le1 r0 hr0
              have hr0_r : SafeState.Reach_heap TG σ₁ r0 := ⟨hwf₁.i3_root_closure r0 hr0_1, r0, hr0_1, Reach.refl r0⟩
              obtain ⟨hwalk2, hx1⟩ := hwalk12 r0 x hr0_r hwalk
              have hx2_live : x ∈ (σ₂'.setSlot u s y).liveIds := h2_live ▸ ((h.reach_iff x).mp hx1).1
              have hr0_2 : (σ₂'.setSlot u s y).rootSupp r0 := by
                unfold SafeState.rootSupp at hr0 ⊢
                dsimp only [SafeState.setSlot, SafeState.updateObj] at hr0 ⊢
                rw [← hroots_eq]; exact hr0
              exact ⟨hx2_live, r0, hr0_2, hwalk2⟩
            · intro ⟨_, r0, hr0, hwalk⟩
              have hr0_2 : σ₂.rootSupp r0 := hroots_le2 r0 hr0
              have hr0_r : SafeState.Reach_heap TG σ₂ r0 := ⟨hwf₂.i3_root_closure r0 hr0_2, r0, hr0_2, Reach.refl r0⟩
              obtain ⟨hwalk1, hx2⟩ := hwalk21 r0 x hr0_r hwalk
              have hx1_live : x ∈ (σ₁'.setSlot u s y).liveIds := h1_live ▸ ((h.reach_iff x).mpr hx2).1
              have hr0_1 : (σ₁'.setSlot u s y).rootSupp r0 := by
                unfold SafeState.rootSupp at hr0 ⊢
                dsimp only [SafeState.setSlot, SafeState.updateObj] at hr0 ⊢
                rw [hroots_eq]; exact hr0
              exact ⟨hx1_live, r0, hr0_1, hwalk1⟩
          reach_obs := fun x hx r₁ r₂ h1 h2 => by
            have hx1 : SafeState.Reach_heap TG σ₁ x := hreach_sub1 x hx
            simp only [SafeState.setSlot, SafeState.updateObj] at h1 h2
            by_cases hxu : x = u
            · subst hxu
              simp only [ite_true, Option.map_eq_some_iff] at h1 h2
              obtain ⟨r1', hr1', rfl⟩ := h1
              obtain ⟨r2', hr2', rfl⟩ := h2
              obtain ⟨r10, hr10, hty1, himm1, hsl1, hhw1⟩ := h1_heap x r1' hr1'
              obtain ⟨r20, hr20, hty2, himm2, hsl2, hhw2⟩ := h2_heap x r2' hr2'
              have ⟨hty, himm, hsl, hhw⟩ := h.reach_obs x hx1 r10 r20 hr10 hr20
              refine ⟨hty1.trans (hty.trans hty2.symm), himm1.trans (himm.trans himm2.symm), ?_,
                hhw1.trans (hhw.trans hhw2.symm)⟩
              funext s'; by_cases hs' : s' = s <;> simp [hs', hsl1, hsl, hsl2]
            · simp only [hxu, ite_false] at h1 h2
              obtain ⟨r10, hr10, hty1, himm1, hsl1, hhw1⟩ := h1_heap x r₁ h1
              obtain ⟨r20, hr20, hty2, himm2, hsl2, hhw2⟩ := h2_heap x r₂ h2
              have ⟨hty, himm, hsl, hhw⟩ := h.reach_obs x hx1 r10 r20 hr10 hr20
              exact ⟨hty1.trans (hty.trans hty2.symm), himm1.trans (himm.trans himm2.symm),
                hsl1.trans (hsl.trans hsl2.symm), hhw1.trans (hhw.trans hhw2.symm)⟩
        }

/-- Micro-step `μ_4` (`micro4_releaseOld`) preserves `ReachObsEquiv` whenever `PreReleaseWF` holds. -/
private theorem micro4_releaseOld_reachObsEquiv {TG : TypeGraph} {σ3 : SafeState} {zOld : Option Val}
    (hpre : PreReleaseWF TG σ3 (match zOld with | some (Val.ptr z) => if σ3.isArc z then [z] else [] | _ => [])) :
    ReachObsEquiv TG σ3 (micro4_releaseOld TG σ3 zOld) := by
  unfold micro4_releaseOld
  cases zOld with
  | none => exact ReachObsEquiv.refl TG σ3
  | some v =>
    cases v with
    | null => exact ReachObsEquiv.refl TG σ3
    | scalar => exact ReachObsEquiv.refl TG σ3
    | ptr z =>
      by_cases hz : σ3.isArc z = true
      · simp only [hz, ite_true] at hpre ⊢
        exact cascadeRelease_reachObsEquiv hpre
      · simp only [hz, Bool.false_eq_true, ite_false]
        exact ReachObsEquiv.refl TG σ3

/-- Micro-step `μ_5` (`micro5_witnessBarrier`) is a witness-only no-op under `ReachObsEquiv`. -/
theorem micro5_witnessBarrier_reachObsEquiv {TG : TypeGraph} (σ : SafeState)
    (u : ObjId) (y : Val) (π : StoreBarrierPolicy) :
    ReachObsEquiv TG σ (micro5_witnessBarrier TG σ u y π) :=
  (micro5_witnessBarrier_heapWitnessEquiv σ u y π).toReachObsEquiv

/-- **`execStoreCopy` Preserves `ReachObsEquiv`** across ANY two barrier policies `π₁, π₂`
    (in particular `.elide` vs `.barrier`), for any reachable receiver `u` and reachable value `y`. -/
theorem execStoreCopy_reachObsEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂)
    (h : ReachObsEquiv TG σ₁ σ₂)
    {u : ObjId} {ru₁ : ObjRecord}
    (hu_reach : SafeState.Reach_heap TG σ₁ u)
    (hu1 : σ₁.heap u = some ru₁)
    {s : SlotId} (hslot : s ∈ TG.strongSlots ru₁.ty)
    {y : Val} (hy_reach : ∀ v, y = Val.ptr v → SafeState.Reach_heap TG σ₁ v)
    (hcompat₁ : StoreTypeCompat TG σ₁ u y)
    (π₁ π₂ : StoreBarrierPolicy) :
    ReachObsEquiv TG (execStoreCopy TG σ₁ u s y π₁) (execStoreCopy TG σ₂ u s y π₂) := by
  have hm1_props : ∀ (σ : SafeState),
      (micro1_copy σ y).liveIds = σ.liveIds ∧
      (micro1_copy σ y).roots = σ.roots ∧
      (∀ e, e ∈ ((micro1_copy σ y).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges) ∧
      (∀ x r', (micro1_copy σ y).heap x = some r' → ∃ r, σ.heap x = some r ∧
        r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak) := by
    intro σ
    unfold micro1_copy
    cases y with
    | null => exact ⟨rfl, rfl, fun _ => Iff.rfl, fun _ r' hr' => ⟨r', hr', rfl, rfl, rfl, rfl⟩⟩
    | scalar => exact ⟨rfl, rfl, fun _ => Iff.rfl, fun _ r' hr' => ⟨r', hr', rfl, rfl, rfl, rfl⟩⟩
    | ptr v =>
      dsimp only
      cases hv : σ.heap v with
      | none => exact ⟨rfl, rfl, fun _ => Iff.rfl, fun _ r' hr' => ⟨r', hr', rfl, rfl, rfl, rfl⟩⟩
      | some rv =>
        dsimp only
        cases himm : rv.immortal with
        | true =>
          exact ⟨by simp, by simp, fun _ => by simp,
            fun _ r' hr' => ⟨r', by simpa using hr', rfl, rfl, rfl, rfl⟩⟩
        | false =>
          refine ⟨by simp [SafeState.setRc, SafeState.updateObj],
            by simp [SafeState.setRc, SafeState.updateObj],
            fun e => by
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact SafeState.setRc_G_heap_edges TG σ v (rv.rc + 1) e,
            fun x r' hr' => ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, SafeState.setRc, SafeState.updateObj] at hr'
          by_cases hxv : x = v
          · subst hxv
            simp only [↓reduceIte, hv, Option.map_some, Option.some.injEq] at hr'
            subst hr'; exact ⟨rv, hv, rfl, rfl, rfl, rfl⟩
          · simp only [hxv, ↓reduceIte] at hr'
            exact ⟨r', hr', rfl, rfl, rfl, rfl⟩
  obtain ⟨h1_live, h1_roots, h1_edges, h1_heap⟩ := hm1_props σ₁
  obtain ⟨h2_live, h2_roots, h2_edges, h2_heap⟩ := hm1_props σ₂
  have h3_eq : ReachObsEquiv TG
      (micro3_overwrite (micro1_copy σ₁ y) u s y)
      (micro3_overwrite (micro1_copy σ₂ y) u s y) :=
    store_micro13_reachObsEquiv hwf₁ hwf₂ h hu_reach hu1 hslot hy_reach
      h1_live h2_live h1_edges h2_edges h1_heap h2_heap
      (h1_roots.trans (h.roots_eq.trans h2_roots.symm))
      (fun r0 hr0 => by unfold SafeState.rootSupp at hr0 ⊢; rw [h1_roots] at hr0; exact hr0)
  have hu_reach2 : SafeState.Reach_heap TG σ₂ u := (h.reach_iff u).mp hu_reach
  have hsome_u2 : (σ₂.heap u).isSome := (σ₂.heap_dom u).mpr hu_reach2.1
  cases hu2 : σ₂.heap u with
  | none => simp [hu2] at hsome_u2
  | some ru2 =>
    have ⟨htyu, _, _, _⟩ := h.reach_obs u hu_reach ru₁ ru2 hu1 hu2
    have hcompat₂ := storeTypeCompat_of_reachObsEquiv h hu_reach hy_reach hcompat₁
    have hpre1 := storeCopy_preRelease hwf₁.toStructural hu1 hslot (fun v hv => (hy_reach v hv).1) hcompat₁
    have hpre2 := storeCopy_preRelease hwf₂.toStructural hu2 (htyu ▸ hslot)
      (fun v hv => ((h.reach_iff v).mp (hy_reach v hv)).1) hcompat₂
    unfold execStoreCopy; dsimp only
    have h4_1 := micro4_releaseOld_reachObsEquiv hpre1
    have h4_2 := micro4_releaseOld_reachObsEquiv hpre2
    have h5_1 := micro5_witnessBarrier_reachObsEquiv (TG := TG)
      (micro4_releaseOld TG (micro3_overwrite (micro1_copy σ₁ y) u s y) (micro2_loadOld (micro1_copy σ₁ y) u s)) u y π₁
    have h5_2 := micro5_witnessBarrier_reachObsEquiv (TG := TG)
      (micro4_releaseOld TG (micro3_overwrite (micro1_copy σ₂ y) u s y) (micro2_loadOld (micro1_copy σ₂ y) u s)) u y π₂
    exact h5_1.symm.trans (h4_1.symm.trans (h3_eq.trans (h4_2.trans h5_2)))

/-- **`execStoreMove` Preserves `ReachObsEquiv`** across ANY two barrier policies `π₁, π₂`
    (in particular `.elide` vs `.barrier`), for any reachable receiver `u` and rooted value `y`. -/
theorem execStoreMove_reachObsEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂)
    (h : ReachObsEquiv TG σ₁ σ₂)
    {u : ObjId} {ru₁ : ObjRecord}
    (hu_reach : SafeState.Reach_heap TG σ₁ u)
    (hu1 : σ₁.heap u = some ru₁)
    {s : SlotId} (hslot : s ∈ TG.strongSlots ru₁.ty)
    {y : Val} (hy_root : ∀ v, y = Val.ptr v → σ₁.roots v ≥ 1)
    (hcompat₁ : StoreTypeCompat TG σ₁ u y)
    (π₁ π₂ : StoreBarrierPolicy) :
    ReachObsEquiv TG (execStoreMove TG σ₁ u s y π₁) (execStoreMove TG σ₂ u s y π₂) := by
  have hy_reach : ∀ v, y = Val.ptr v → SafeState.Reach_heap TG σ₁ v := fun v hv =>
    ⟨hwf₁.i3_root_closure v (hy_root v hv), v, hy_root v hv, Reach.refl v⟩
  have h1_live : (micro1_move σ₁ y).liveIds = σ₁.liveIds := by unfold micro1_move; cases y <;> rfl
  have h2_live : (micro1_move σ₂ y).liveIds = σ₂.liveIds := by unfold micro1_move; cases y <;> rfl
  have h1_edges : ∀ e, e ∈ ((micro1_move σ₁ y).G_heap TG).edges ↔ e ∈ (σ₁.G_heap TG).edges := by
    intro e; unfold micro1_move; cases y <;> exact Iff.rfl
  have h2_edges : ∀ e, e ∈ ((micro1_move σ₂ y).G_heap TG).edges ↔ e ∈ (σ₂.G_heap TG).edges := by
    intro e; unfold micro1_move; cases y <;> exact Iff.rfl
  have h1_heap : ∀ x r', (micro1_move σ₁ y).heap x = some r' → ∃ r, σ₁.heap x = some r ∧
      r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak := by
    intro x r' hr'; unfold micro1_move at hr'; cases y <;> exact ⟨r', hr', rfl, rfl, rfl, rfl⟩
  have h2_heap : ∀ x r', (micro1_move σ₂ y).heap x = some r' → ∃ r, σ₂.heap x = some r ∧
      r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak := by
    intro x r' hr'; unfold micro1_move at hr'; cases y <;> exact ⟨r', hr', rfl, rfl, rfl, rfl⟩
  have hroots_eq : (micro1_move σ₁ y).roots = (micro1_move σ₂ y).roots := by
    unfold micro1_move; cases y with
    | null => exact h.roots_eq
    | scalar => exact h.roots_eq
    | ptr v => funext x; simp [SafeState.decRoot, h.roots_eq]
  have hroots_le1 : ∀ r0, (micro1_move σ₁ y).rootSupp r0 → σ₁.rootSupp r0 := by
    intro r0 hr0
    unfold SafeState.rootSupp at hr0 ⊢
    unfold micro1_move at hr0
    cases y with
    | null => exact hr0
    | scalar => exact hr0
    | ptr v =>
      dsimp only [SafeState.decRoot] at hr0
      by_cases hrv : r0 = v
      · subst hrv; simp only [ite_true] at hr0; omega
      · simp only [hrv, ite_false] at hr0; exact hr0
  have h3_eq : ReachObsEquiv TG
      (micro3_overwrite (micro1_move σ₁ y) u s y)
      (micro3_overwrite (micro1_move σ₂ y) u s y) :=
    store_micro13_reachObsEquiv hwf₁ hwf₂ h hu_reach hu1 hslot hy_reach
      h1_live h2_live h1_edges h2_edges h1_heap h2_heap hroots_eq hroots_le1
  have hu_reach2 : SafeState.Reach_heap TG σ₂ u := (h.reach_iff u).mp hu_reach
  have hsome_u2 : (σ₂.heap u).isSome := (σ₂.heap_dom u).mpr hu_reach2.1
  cases hu2 : σ₂.heap u with
  | none => simp [hu2] at hsome_u2
  | some ru2 =>
    have ⟨htyu, _, _, _⟩ := h.reach_obs u hu_reach ru₁ ru2 hu1 hu2
    have hcompat₂ := storeTypeCompat_of_reachObsEquiv h hu_reach hy_reach hcompat₁
    have hpre1 := storeMove_preRelease hwf₁.toStructural hu1 hslot hy_root hcompat₁
    have hpre2 := storeMove_preRelease hwf₂.toStructural hu2 (htyu ▸ hslot)
      (fun v hv => h.roots_eq ▸ hy_root v hv) hcompat₂
    unfold execStoreMove; dsimp only
    have h4_1 := micro4_releaseOld_reachObsEquiv hpre1
    have h4_2 := micro4_releaseOld_reachObsEquiv hpre2
    have h5_1 := micro5_witnessBarrier_reachObsEquiv (TG := TG)
      (micro4_releaseOld TG (micro3_overwrite (micro1_move σ₁ y) u s y) (micro2_loadOld (micro1_move σ₁ y) u s)) u y π₁
    have h5_2 := micro5_witnessBarrier_reachObsEquiv (TG := TG)
      (micro4_releaseOld TG (micro3_overwrite (micro1_move σ₂ y) u s y) (micro2_loadOld (micro1_move σ₂ y) u s)) u y π₂
    exact h5_1.symm.trans (h4_1.symm.trans (h3_eq.trans (h4_2.trans h5_2)))

/-- `execClearSlot` preserves `ReachObsEquiv`. -/
theorem execClearSlot_reachObsEquiv {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂)
    (h : ReachObsEquiv TG σ₁ σ₂)
    {u : ObjId} {ru₁ : ObjRecord}
    (hu_reach : SafeState.Reach_heap TG σ₁ u)
    (hu1 : σ₁.heap u = some ru₁)
    {s : SlotId} (hslot : s ∈ TG.strongSlots ru₁.ty) :
    ReachObsEquiv TG (execClearSlot TG σ₁ u s) (execClearSlot TG σ₂ u s) :=
  execStoreCopy_reachObsEquiv hwf₁ hwf₂ h hu_reach hu1 hslot
    (fun _ hv => by cases hv) (fun _ _ _ _ hv => by cases hv) .elide .elide

end ReachObsEquivSection

/-! ## 4. Theorem 2B — Asynchronous GC-Stuttering Reachable-Heap Bisimulation -/

section Theorem2B

/-- Full-frame observational equivalence modulo unreachable garbage (`ReachObsEquiv`):
    both executions agree on PC `(blk, idx)`, registers `regs`, ownership multiplicities,
    fresh counters, return value `returned`, and the exact reachable heap subgraph. -/
structure ExecReachObsEquiv (TG : TypeGraph) (st₁ st₂ : ExecState) : Prop where
  blk_eq : st₁.blk = st₂.blk
  idx_eq : st₁.idx = st₂.idx
  regs_eq : st₁.regs = st₂.regs
  ownedMult_eq : st₁.ownedMult = st₂.ownedMult
  extRoots_eq : st₁.extRoots = st₂.extRoots
  weakTys_eq : st₁.weakTys = st₂.weakTys
  nextObj_eq : st₁.nextObj = st₂.nextObj
  nextWeak_eq : st₁.nextWeak = st₂.nextWeak
  returned_eq : st₁.returned = st₂.returned
  heap_reach_eq : ReachObsEquiv TG st₁.heap st₂.heap

theorem ExecReachObsEquiv.refl (TG : TypeGraph) (st : ExecState) : ExecReachObsEquiv TG st st where
  blk_eq := rfl
  idx_eq := rfl
  regs_eq := rfl
  ownedMult_eq := rfl
  extRoots_eq := rfl
  weakTys_eq := rfl
  nextObj_eq := rfl
  nextWeak_eq := rfl
  returned_eq := rfl
  heap_reach_eq := ReachObsEquiv.refl TG st.heap

theorem ExecReachObsEquiv.symm {TG : TypeGraph} {st₁ st₂ : ExecState}
    (h : ExecReachObsEquiv TG st₁ st₂) : ExecReachObsEquiv TG st₂ st₁ where
  blk_eq := h.blk_eq.symm
  idx_eq := h.idx_eq.symm
  regs_eq := h.regs_eq.symm
  ownedMult_eq := h.ownedMult_eq.symm
  extRoots_eq := h.extRoots_eq.symm
  weakTys_eq := h.weakTys_eq.symm
  nextObj_eq := h.nextObj_eq.symm
  nextWeak_eq := h.nextWeak_eq.symm
  returned_eq := h.returned_eq.symm
  heap_reach_eq := h.heap_reach_eq.symm

theorem ExecReachObsEquiv.trans {TG : TypeGraph} {st₁ st₂ st₃ : ExecState}
    (h12 : ExecReachObsEquiv TG st₁ st₂) (h23 : ExecReachObsEquiv TG st₂ st₃) :
    ExecReachObsEquiv TG st₁ st₃ where
  blk_eq := h12.blk_eq.trans h23.blk_eq
  idx_eq := h12.idx_eq.trans h23.idx_eq
  regs_eq := h12.regs_eq.trans h23.regs_eq
  ownedMult_eq := h12.ownedMult_eq.trans h23.ownedMult_eq
  extRoots_eq := h12.extRoots_eq.trans h23.extRoots_eq
  weakTys_eq := h12.weakTys_eq.trans h23.weakTys_eq
  nextObj_eq := h12.nextObj_eq.trans h23.nextObj_eq
  nextWeak_eq := h12.nextWeak_eq.trans h23.nextWeak_eq
  returned_eq := h12.returned_eq.trans h23.returned_eq
  heap_reach_eq := h12.heap_reach_eq.trans h23.heap_reach_eq

theorem ExecWitnessEquiv.toExecReachObsEquiv {TG : TypeGraph} {st₁ st₂ : ExecState}
    (h : ExecWitnessEquiv TG st₁ st₂) : ExecReachObsEquiv TG st₁ st₂ where
  blk_eq := h.blk_eq
  idx_eq := h.idx_eq
  regs_eq := h.regs_eq
  ownedMult_eq := h.ownedMult_eq
  extRoots_eq := h.extRoots_eq
  weakTys_eq := h.weakTys_eq
  nextObj_eq := h.nextObj_eq
  nextWeak_eq := h.nextWeak_eq
  returned_eq := h.returned_eq
  heap_reach_eq := h.heap_eq.toReachObsEquiv

/-- Safe-point GC transition relation (`MinorGC U` or `MajorGC U` for any admissible `SurvivorOperator U`). -/
inductive GCStep (TG : TypeGraph) (oracle : CallOracle) (elideMode : Bool) (fn : CoreFunction) :
    ExecState → ExecState → Prop where
  | minorGC {st : ExecState} (U : SurvivorOperator TG) (hret : st.returned = none) :
      GCStep TG oracle elideMode fn st { st with heap := (minorGC TG U st.heap).1 }
  | majorGC {st : ExecState} (U : SurvivorOperator TG) (hret : st.returned = none) :
      GCStep TG oracle elideMode fn st { st with heap := (majorGC TG U st.heap).1 }

theorem GCStep.toCoreStep {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    {st st' : ExecState} (h : GCStep TG oracle em fn st st') :
    CoreStep TG oracle em fn st st' := by
  cases h with
  | minorGC U hret => exact CoreStep.minorGC U hret
  | majorGC U hret => exact CoreStep.majorGC U hret

/-- Strong-fragment mutator & call step relation (all `CoreStep` rules except `Weak*` probing
    unreachable cycles and asynchronous `MinorGC`/`MajorGC`), paired with the exact reachable-operand
    and store-typing safety obligations discharged by a checked Core-IR frame. -/
inductive StrongSafeCoreStep (TG : TypeGraph) (oracle : CallOracle) (elideMode : Bool) (fn : CoreFunction) :
    ExecState → ExecState → Prop where
  | alloc {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId} {ty : TypeId}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .alloc ty)
      (hdst : inst.dst = some dst) (hfresh : st.nextObj ∉ st.heap.liveIds) :
      StrongSafeCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst (.ptr st.nextObj)
          ownedMult := setMult st.ownedMult dst 1
          heap := execAlloc TG st.heap st.nextObj hfresh ty
          nextObj := st.nextObj + 1 }
  | copy {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId} {src : Operand} {v : CoreVal}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .copy src)
      (hdst : inst.dst = some dst) (heval : evalOperand st.regs src = some v) :
      StrongSafeCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst v }
  | move {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId} {src : Operand} {v : CoreVal}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .move src)
      (hdst : inst.dst = some dst) (heval : evalOperand st.regs src = some v) :
      StrongSafeCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst v
          ownedMult := stepMoveMult fn st.ownedMult src dst inst.dstTy }
  | borrow {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId} {src : Operand} {v : CoreVal}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .borrow src)
      (hdst : inst.dst = some dst) (heval : evalOperand st.regs src = some v) :
      StrongSafeCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst v
          ownedMult := setMult st.ownedMult dst 0 }
  | retain {st : ExecState} {blk : Block} {inst : Inst} {src : Operand} {v : CoreVal}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .retain src)
      (heval : evalOperand st.regs src = some v)
      (hreach : ∀ o, v = .ptr o → SafeState.Reach_heap TG st.heap o) :
      StrongSafeCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          ownedMult := stepRetainMult fn st.ownedMult src
          heap := stepRetainHeap st.heap v }
  | release {st : ExecState} {blk : Block} {inst : Inst} {src : Operand} {v : CoreVal}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .release src)
      (heval : evalOperand st.regs src = some v)
      (hroot : ∀ o, v = .ptr o → st.heap.roots o ≥ 1) :
      StrongSafeCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          ownedMult := stepReleaseMult fn st.ownedMult src
          heap := stepReleaseHeap TG st.heap v }
  | fieldStorePtr {st : ExecState} {blk : Block} {inst : Inst}
      {recv val : Operand} {slot : SlotId} {mode : StoreMode} {ann : StoreAnnotation}
      {u : ObjId} {ru : ObjRecord} {yv : CoreVal}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .fieldStore recv slot val mode ann)
      (hrecv : evalOperand st.regs recv = some (.ptr u))
      (hval : evalOperand st.regs val = some yv)
      (hu_reach : SafeState.Reach_heap TG st.heap u)
      (hu : st.heap.heap u = some ru) (hslot : slot ∈ TG.strongSlots ru.ty)
      (hcompat : StoreTypeCompat TG st.heap u yv.toHeapVal)
      (hcopy : mode = .copy → ∀ v, yv.toHeapVal = Val.ptr v → SafeState.Reach_heap TG st.heap v)
      (hmove : mode = .move → ∀ v, yv.toHeapVal = Val.ptr v → st.heap.roots v ≥ 1) :
      StrongSafeCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          ownedMult := stepFieldStoreMult fn st.ownedMult val mode
          heap := stepFieldStorePtrHeap TG elideMode st.heap u slot yv mode ann }
  | fieldStoreNull {st : ExecState} {blk : Block} {inst : Inst}
      {recv val : Operand} {slot : SlotId} {mode : StoreMode} {ann : StoreAnnotation}
      {yv : CoreVal}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .fieldStore recv slot val mode ann)
      (hrecv : evalOperand st.regs recv = some .null)
      (hval : evalOperand st.regs val = some yv)
      (hmove : mode = .move → ∀ v, yv.toHeapVal = Val.ptr v → st.heap.roots v ≥ 1) :
      StrongSafeCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          ownedMult := stepFieldStoreMult fn st.ownedMult val mode
          heap := stepFieldStoreNullHeap TG st.heap yv mode }
  | fieldLoadPtr {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {recv : Operand} {slot : SlotId} {u : ObjId} {ru : ObjRecord} {hv : Val}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .fieldLoad recv slot)
      (hdst : inst.dst = some dst) (hrecv : evalOperand st.regs recv = some (.ptr u))
      (hu : st.heap.heap u = some ru) (hslot : ru.slots slot = some hv)
      (hu_reach : SafeState.Reach_heap TG st.heap u) :
      StrongSafeCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst (valToCoreVal hv)
          ownedMult := if inst.dstTy.isStrongPtr then setMult st.ownedMult dst 1 else setMult st.ownedMult dst 0
          heap := stepFieldLoadHeap st.heap hv }
  | fieldLoadNull {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {recv : Operand} {slot : SlotId}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .fieldLoad recv slot)
      (hdst : inst.dst = some dst) (hrecv : evalOperand st.regs recv = some .null) :
      StrongSafeCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst .null
          ownedMult := if inst.dstTy.isStrongPtr then setMult st.ownedMult dst 1 else setMult st.ownedMult dst 0 }
  | clearSlotPtr {st : ExecState} {blk : Block} {inst : Inst}
      {recv : Operand} {slot : SlotId} {u : ObjId} {ru : ObjRecord}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .clearSlot recv slot)
      (hrecv : evalOperand st.regs recv = some (.ptr u))
      (hu_reach : SafeState.Reach_heap TG st.heap u)
      (hu : st.heap.heap u = some ru) (hslot : slot ∈ TG.strongSlots ru.ty) :
      StrongSafeCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          heap := execClearSlot TG st.heap u slot }
  | clearSlotNull {st : ExecState} {blk : Block} {inst : Inst}
      {recv : Operand} {slot : SlotId}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .clearSlot recv slot)
      (hrecv : evalOperand st.regs recv = some .null) :
      StrongSafeCoreStep TG oracle elideMode fn st { st with idx := st.idx + 1 }
  | scalarOp {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {bop : ScalarBinOp} {lhs rhs : Operand} {a b : Int}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .scalarOp bop lhs rhs)
      (hdst : inst.dst = some dst)
      (hl : evalOperand st.regs lhs = some (.scalar a))
      (hr : evalOperand st.regs rhs = some (.scalar b)) :
      StrongSafeCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst (.scalar (bop.eval a b))
          ownedMult := setMult st.ownedMult dst 0 }
  | zeroInit {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .zeroInit)
      (hdst : inst.dst = some dst) :
      StrongSafeCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst .null
          ownedMult := setMult st.ownedMult dst 0 }
  | call {st : ExecState} {blk : Block} {inst : Inst}
      {fid : FuncId} {args : List Operand} {abi : CallAbi} {argVals : List CoreVal}
      {heap' : SafeState} {rv : CoreVal} {wT' : WeakId → Option TypeId}
      {nO' : ObjId} {nW' : WeakId}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst) (hop : inst.op = .call fid args abi)
      (hargsLen : argVals.length = args.length)
      (hargsEval : ∀ i, i < args.length → args[i]?.bind (evalOperand st.regs) = argVals[i]?)
      (hargsReach : ∀ arg ∈ argVals, ∀ o, arg = .ptr o → SafeState.Reach_heap TG st.heap o)
      (horacle : oracle fid argVals abi inst.dstTy
        (st.heap, st.extRoots, st.weakTys, st.nextObj, st.nextWeak)
        (heap', rv, wT', nO', nW')) :
      StrongSafeCoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := stepCallRegs st.regs inst.dst rv
          ownedMult := stepCallMult fn st.ownedMult args abi inst.dst inst.dstTy
          weakTys := wT'
          heap := heap'
          nextObj := nO'
          nextWeak := nW' }
  | jump {st : ExecState} {blk targetBlk : Block} {target : BlockId} {args : List Operand}
      {regs' : RegId → Option CoreVal} {m' : RegId → Nat}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hend : st.idx = blk.insts.length) (hterm : blk.term = .jump target args)
      (htarget : fn.blocks[target]? = some targetBlk)
      (happly : applyBranchArgs fn st.regs st.ownedMult targetBlk.params args = some (regs', m')) :
      StrongSafeCoreStep TG oracle elideMode fn st
        { st with
          blk := target
          idx := 0
          regs := regs'
          ownedMult := m' }
  | condBranch {st : ExecState} {blk targetBlk : Block}
      {cond : Operand} {n : Int}
      {tTarget fTarget : BlockId} {tArgs fArgs : List Operand}
      {regs' : RegId → Option CoreVal} {m' : RegId → Nat}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hend : st.idx = blk.insts.length)
      (hterm : blk.term = .condBranch cond tTarget tArgs fTarget fArgs)
      (hcond : evalOperand st.regs cond = some (.scalar n))
      (htarget : fn.blocks[if n ≠ 0 then tTarget else fTarget]? = some targetBlk)
      (happly : applyBranchArgs fn st.regs st.ownedMult targetBlk.params
        (if n ≠ 0 then tArgs else fArgs) = some (regs', m')) :
      StrongSafeCoreStep TG oracle elideMode fn st
        { st with
          blk := if n ≠ 0 then tTarget else fTarget
          idx := 0
          regs := regs'
          ownedMult := m' }
  | ret {st : ExecState} {blk : Block} {val : Operand} {rv : CoreVal}
      (hret : st.returned = none) (hblk : fn.blocks[st.blk]? = some blk)
      (hend : st.idx = blk.insts.length) (hterm : blk.term = .ret val)
      (heval : evalOperand st.regs val = some rv) :
      StrongSafeCoreStep TG oracle elideMode fn st { st with returned := some rv }

theorem StrongSafeCoreStep.toCoreStep {TG : TypeGraph} {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    {st st' : ExecState} (h : StrongSafeCoreStep TG oracle em fn st st') :
    CoreStep TG oracle em fn st st' := by
  cases h with
  | alloc h1 h2 h3 h4 h5 h6 => exact CoreStep.alloc h1 h2 h3 h4 h5 h6
  | copy h1 h2 h3 h4 h5 h6 => exact CoreStep.copy h1 h2 h3 h4 h5 h6
  | move h1 h2 h3 h4 h5 h6 => exact CoreStep.move h1 h2 h3 h4 h5 h6
  | borrow h1 h2 h3 h4 h5 h6 => exact CoreStep.borrow h1 h2 h3 h4 h5 h6
  | retain h1 h2 h3 h4 h5 _ => exact CoreStep.retain h1 h2 h3 h4 h5
  | release h1 h2 h3 h4 h5 _ => exact CoreStep.release h1 h2 h3 h4 h5
  | fieldStorePtr h1 h2 h3 h4 h5 h6 _ _ _ _ _ _ => exact CoreStep.fieldStorePtr h1 h2 h3 h4 h5 h6
  | fieldStoreNull h1 h2 h3 h4 h5 h6 _ => exact CoreStep.fieldStoreNull h1 h2 h3 h4 h5 h6
  | fieldLoadPtr h1 h2 h3 h4 h5 h6 h7 h8 _ => exact CoreStep.fieldLoadPtr h1 h2 h3 h4 h5 h6 h7 h8
  | fieldLoadNull h1 h2 h3 h4 h5 h6 => exact CoreStep.fieldLoadNull h1 h2 h3 h4 h5 h6
  | clearSlotPtr h1 h2 h3 h4 h5 _ _ _ => exact CoreStep.clearSlotPtr h1 h2 h3 h4 h5
  | clearSlotNull h1 h2 h3 h4 h5 => exact CoreStep.clearSlotNull h1 h2 h3 h4 h5
  | scalarOp h1 h2 h3 h4 h5 h6 h7 => exact CoreStep.scalarOp h1 h2 h3 h4 h5 h6 h7
  | zeroInit h1 h2 h3 h4 h5 => exact CoreStep.zeroInit h1 h2 h3 h4 h5
  | call h1 h2 h3 h4 h5 h6 _ h7 => exact CoreStep.call h1 h2 h3 h4 h5 h6 h7
  | jump h1 h2 h3 h4 h5 h6 => exact CoreStep.jump h1 h2 h3 h4 h5 h6
  | condBranch h1 h2 h3 h4 h5 h6 h7 => exact CoreStep.condBranch h1 h2 h3 h4 h5 h6 h7
  | ret h1 h2 h3 h4 h5 => exact CoreStep.ret h1 h2 h3 h4 h5

/-- **Theorem 2B (Left Async GC Stutter)**:
    An independent `MinorGC U` or `MajorGC U` step on the left (`elideMode = true`) stutters
    silently modulo `ExecReachObsEquiv` while preserving `WF` and fresh-ID upper bounds. -/
theorem theorem_2B_async_gc_stutter_left {TG : TypeGraph} {oracle : CallOracle} {fn : CoreFunction}
    {st₁ st₁' st₂ : ExecState} (hwf₁ : WF TG st₁.heap)
    (heq : ExecReachObsEquiv TG st₁ st₂)
    (hgc : GCStep TG oracle true fn st₁ st₁') :
    ExecReachObsEquiv TG st₁' st₂ ∧
    WF TG st₁'.heap ∧
    (∀ o ∈ st₁'.heap.liveIds, o ∈ st₁.heap.liveIds) := by
  cases hgc with
  | minorGC U _ =>
    have hsound := theorem_2_minorGC_sound U hwf₁
    refine ⟨{
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_eq := heq.regs_eq,
      ownedMult_eq := heq.ownedMult_eq, extRoots_eq := heq.extRoots_eq,
      weakTys_eq := heq.weakTys_eq, nextObj_eq := heq.nextObj_eq,
      nextWeak_eq := heq.nextWeak_eq, returned_eq := heq.returned_eq,
      heap_reach_eq := (minorGC_reachObsEquiv U hwf₁).symm.trans heq.heap_reach_eq
    }, hsound.1, hsound.2.1.1⟩
  | majorGC U _ =>
    have hsound := theorem_2_majorGC_sound U hwf₁
    refine ⟨{
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_eq := heq.regs_eq,
      ownedMult_eq := heq.ownedMult_eq, extRoots_eq := heq.extRoots_eq,
      weakTys_eq := heq.weakTys_eq, nextObj_eq := heq.nextObj_eq,
      nextWeak_eq := heq.nextWeak_eq, returned_eq := heq.returned_eq,
      heap_reach_eq := (majorGC_reachObsEquiv U hwf₁).symm.trans heq.heap_reach_eq
    }, hsound.wf', hsound.sub.1⟩

/-- **Theorem 2B (Right Async GC Stutter)**:
    An independent `MinorGC U` or `MajorGC U` step on the right (`elideMode = false`) stutters
    silently modulo `ExecReachObsEquiv` while preserving `WF` and fresh-ID upper bounds. -/
theorem theorem_2B_async_gc_stutter_right {TG : TypeGraph} {oracle : CallOracle} {fn : CoreFunction}
    {st₁ st₂ st₂' : ExecState} (hwf₂ : WF TG st₂.heap)
    (heq : ExecReachObsEquiv TG st₁ st₂)
    (hgc : GCStep TG oracle false fn st₂ st₂') :
    ExecReachObsEquiv TG st₁ st₂' ∧
    WF TG st₂'.heap ∧
    (∀ o ∈ st₂'.heap.liveIds, o ∈ st₂.heap.liveIds) := by
  cases hgc with
  | minorGC U _ =>
    have hsound := theorem_2_minorGC_sound U hwf₂
    refine ⟨{
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_eq := heq.regs_eq,
      ownedMult_eq := heq.ownedMult_eq, extRoots_eq := heq.extRoots_eq,
      weakTys_eq := heq.weakTys_eq, nextObj_eq := heq.nextObj_eq,
      nextWeak_eq := heq.nextWeak_eq, returned_eq := heq.returned_eq,
      heap_reach_eq := heq.heap_reach_eq.trans (minorGC_reachObsEquiv U hwf₂)
    }, hsound.1, hsound.2.1.1⟩
  | majorGC U _ =>
    have hsound := theorem_2_majorGC_sound U hwf₂
    refine ⟨{
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_eq := heq.regs_eq,
      ownedMult_eq := heq.ownedMult_eq, extRoots_eq := heq.extRoots_eq,
      weakTys_eq := heq.weakTys_eq, nextObj_eq := heq.nextObj_eq,
      nextWeak_eq := heq.nextWeak_eq, returned_eq := heq.returned_eq,
      heap_reach_eq := heq.heap_reach_eq.trans (majorGC_reachObsEquiv U hwf₂)
    }, hsound.wf', hsound.sub.1⟩

/-- **Theorem 2B (Single-Step Strong-Fragment Bisimulation)**:
    Every strong-fragment mutator or `Call` step `st₁ → st₁'` under `elideMode = true` is matched
    by a corresponding `elideMode = false` step `st₂ → st₂'` preserving `ExecReachObsEquiv`
    (even when `st₁.heap` and `st₂.heap` differ arbitrarily on unreachable garbage due to
    asynchronous `MinorGC`/`MajorGC` timing and differing witness sets)! -/
theorem theorem_2B_strong_step {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle}
    {fn : CoreFunction} (horacle : CallOracleSound TG FS oracle)
    {st₁ st₁' st₂ : ExecState}
    (hwf₁ : WF TG st₁.heap) (hwf₂ : WF TG st₂.heap)
    (hfresh2 : ∀ o ∈ st₂.heap.liveIds, o < st₂.nextObj)
    (heq : ExecReachObsEquiv TG st₁ st₂)
    (hstep : StrongSafeCoreStep TG oracle true fn st₁ st₁') :
    ∃ st₂', CoreStep TG oracle false fn st₂ st₂' ∧ ExecReachObsEquiv TG st₁' st₂' := by
  cases hstep with
  | alloc hret hblk hinst hop hdst hfresh1 =>
    have hfresh2_not : st₂.nextObj ∉ st₂.heap.liveIds := fun hmem =>
      Nat.lt_irrefl _ (hfresh2 st₂.nextObj hmem)
    refine ⟨_, CoreStep.alloc (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst hfresh2_not, ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := by dsimp only; rw [heq.regs_eq, heq.nextObj_eq],
      ownedMult_eq := by dsimp only; rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := congrArg Nat.succ heq.nextObj_eq,
      nextWeak_eq := heq.nextWeak_eq, returned_eq := heq.returned_eq,
      heap_reach_eq := ?_ }
    dsimp only
    have hno := heq.nextObj_eq
    generalize h1 : st₁.nextObj = o1 at hfresh1 hno ⊢
    generalize h2 : st₂.nextObj = o2 at hfresh2_not hno ⊢
    subst hno
    exact execAlloc_reachObsEquiv hwf₁ hwf₂ heq.heap_reach_eq hfresh1 hfresh2_not _
  | copy hret hblk hinst hop hdst heval =>
    refine ⟨_, CoreStep.copy (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst (heq.regs_eq ▸ heval), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := by rw [heq.regs_eq], ownedMult_eq := heq.ownedMult_eq,
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_reach_eq := heq.heap_reach_eq }
  | move hret hblk hinst hop hdst heval =>
    refine ⟨_, CoreStep.move (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst (heq.regs_eq ▸ heval), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := by rw [heq.regs_eq], ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_reach_eq := heq.heap_reach_eq }
  | borrow hret hblk hinst hop hdst heval =>
    refine ⟨_, CoreStep.borrow (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst (heq.regs_eq ▸ heval), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := by rw [heq.regs_eq], ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_reach_eq := heq.heap_reach_eq }
  | retain hret hblk hinst hop heval hreach =>
    rename_i _ _ _ v
    refine ⟨_, CoreStep.retain (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop (heq.regs_eq ▸ heval), ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := heq.regs_eq, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_reach_eq := ?_ }
    cases v with
    | ptr o => exact execAddRoot_reachObsEquiv heq.heap_reach_eq (hreach o rfl)
    | null | scalar _ | weak _ => exact heq.heap_reach_eq
  | release hret hblk hinst hop heval hroot =>
    rename_i _ _ _ v
    refine ⟨_, CoreStep.release (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop (heq.regs_eq ▸ heval), ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := heq.regs_eq, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_reach_eq := ?_ }
    cases v with
    | ptr o => exact execDropRoot_reachObsEquiv hwf₁ hwf₂ heq.heap_reach_eq (hroot o rfl)
    | null | scalar _ | weak _ => exact heq.heap_reach_eq
  | fieldStorePtr hret hblk hinst hop hrecv hval hu_reach hu1 hslot hcompat₁ hcopy_safe hmove_safe =>
    rename_i _ _ _ _ slot mode ann u _ yv
    refine ⟨_, CoreStep.fieldStorePtr (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop (heq.regs_eq ▸ hrecv) (heq.regs_eq ▸ hval), ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := heq.regs_eq, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_reach_eq := ?_ }
    unfold stepFieldStorePtrHeap
    cases mode with
    | copy =>
      exact execStoreCopy_reachObsEquiv hwf₁ hwf₂ heq.heap_reach_eq hu_reach hu1 hslot
        (hcopy_safe rfl) hcompat₁ _ _
    | move =>
      exact execStoreMove_reachObsEquiv hwf₁ hwf₂ heq.heap_reach_eq hu_reach hu1 hslot
        (hmove_safe rfl) hcompat₁ _ _
  | fieldStoreNull hret hblk hinst hop hrecv hval hmove_safe =>
    rename_i _ _ _ _ _ mode _ yv
    refine ⟨_, CoreStep.fieldStoreNull (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop (heq.regs_eq ▸ hrecv) (heq.regs_eq ▸ hval), ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := heq.regs_eq, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_reach_eq := ?_ }
    unfold stepFieldStoreNullHeap
    cases mode with
    | copy => exact heq.heap_reach_eq
    | move => exact execStoreMoveNullOrOOB_reachObsEquiv hwf₁ hwf₂ heq.heap_reach_eq (hmove_safe rfl)
  | fieldLoadPtr hret hblk hinst hop hdst hrecv hu hslot hu_reach =>
    rename_i _ _ _ _ slot u ru hv
    have hu_reach2 : SafeState.Reach_heap TG st₂.heap u := (heq.heap_reach_eq.reach_iff u).mp hu_reach
    have hsome2 : (st₂.heap.heap u).isSome := (st₂.heap.heap_dom u).mpr hu_reach2.1
    cases hu2 : st₂.heap.heap u with
    | none => simp [hu2] at hsome2
    | some ru2 =>
      have ⟨_, _, hsl, _⟩ := heq.heap_reach_eq.reach_obs u hu_reach ru ru2 hu hu2
      have hslot2 : ru2.slots slot = some hv := hsl ▸ hslot
      refine ⟨_, CoreStep.fieldLoadPtr (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
        hop hdst (heq.regs_eq ▸ hrecv) hu2 hslot2, ?_⟩
      refine {
        blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
        regs_eq := by rw [heq.regs_eq], ownedMult_eq := by rw [heq.ownedMult_eq],
        extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
        nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
        returned_eq := heq.returned_eq, heap_reach_eq := ?_ }
      cases hv with
      | null | scalar => exact heq.heap_reach_eq
      | ptr v =>
        have hs_mem : slot ∈ TG.strongSlots ru.ty := (hwf₁.slots_dom u ru hu slot).mp (by simp [hslot])
        have hv_live : v ∈ st₁.heap.liveIds := hwf₁.i3_heap_closure u ru slot v hu hs_mem hslot
        have he_mem : (⟨u, slot, v⟩ : Edge ObjId SlotId) ∈ (st₁.heap.G_heap TG).edges :=
          SafeState.mem_heapEdges_iff.mpr ⟨ru, hu, hs_mem, hslot, hv_live⟩
        have hv_reach : SafeState.Reach_heap TG st₁.heap v := by
          obtain ⟨_, r0, hr0, hwalk⟩ := hu_reach
          exact ⟨hv_live, r0, hr0, hwalk.trans (Reach.single ⟨⟨u, slot, v⟩, he_mem, rfl, rfl⟩)⟩
        exact execAddRoot_reachObsEquiv heq.heap_reach_eq hv_reach
  | fieldLoadNull hret hblk hinst hop hdst hrecv =>
    refine ⟨_, CoreStep.fieldLoadNull (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst (heq.regs_eq ▸ hrecv), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := by rw [heq.regs_eq], ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_reach_eq := heq.heap_reach_eq }
  | clearSlotPtr hret hblk hinst hop hrecv hu_reach hu1 hslot =>
    rename_i _ _ _ slot u _
    refine ⟨_, CoreStep.clearSlotPtr (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop (heq.regs_eq ▸ hrecv), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := heq.regs_eq, ownedMult_eq := heq.ownedMult_eq,
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq,
      heap_reach_eq := execClearSlot_reachObsEquiv hwf₁ hwf₂ heq.heap_reach_eq hu_reach hu1 hslot }
  | clearSlotNull hret hblk hinst hop hrecv =>
    refine ⟨_, CoreStep.clearSlotNull (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop (heq.regs_eq ▸ hrecv), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := heq.regs_eq, ownedMult_eq := heq.ownedMult_eq,
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_reach_eq := heq.heap_reach_eq }
  | scalarOp hret hblk hinst hop hdst hl hr =>
    refine ⟨_, CoreStep.scalarOp (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst (heq.regs_eq ▸ hl) (heq.regs_eq ▸ hr), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := by rw [heq.regs_eq], ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_reach_eq := heq.heap_reach_eq }
  | zeroInit hret hblk hinst hop hdst =>
    refine ⟨_, CoreStep.zeroInit (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := by rw [heq.regs_eq], ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_reach_eq := heq.heap_reach_eq }
  | call hret hblk hinst hop hargsLen hargsEval hargsReach hcall =>
    rename_i _ inst fid _ abi argVals _ rv wT' nO' nW'
    obtain ⟨heap₂', hcall2, hheq'⟩ := horacle.obs_equiv_reach _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hwf₁ hwf₂ heq.heap_reach_eq hargsReach hcall
    have hcall2' : oracle fid argVals abi inst.dstTy
        (st₂.heap, st₂.extRoots, st₂.weakTys, st₂.nextObj, st₂.nextWeak)
        (heap₂', rv, wT', nO', nW') := by
      rw [← heq.extRoots_eq, ← heq.weakTys_eq, ← heq.nextObj_eq, ← heq.nextWeak_eq]; exact hcall2
    refine ⟨_, CoreStep.call (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hargsLen (heq.regs_eq ▸ hargsEval) hcall2', ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_eq := by rw [heq.regs_eq], ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_eq := heq.extRoots_eq, weakTys_eq := rfl,
      nextObj_eq := rfl, nextWeak_eq := rfl,
      returned_eq := heq.returned_eq, heap_reach_eq := hheq' }
  | jump hret hblk hend hterm htarget happly =>
    refine ⟨_, CoreStep.jump (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hend)
      hterm htarget (heq.regs_eq ▸ heq.ownedMult_eq ▸ happly), ?_⟩
    exact {
      blk_eq := rfl, idx_eq := rfl, regs_eq := rfl, ownedMult_eq := rfl,
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_reach_eq := heq.heap_reach_eq }
  | condBranch hret hblk hend hterm hcond htarget happly =>
    refine ⟨_, CoreStep.condBranch (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hend)
      hterm (heq.regs_eq ▸ hcond) htarget (heq.regs_eq ▸ heq.ownedMult_eq ▸ happly), ?_⟩
    exact {
      blk_eq := rfl, idx_eq := rfl, regs_eq := rfl, ownedMult_eq := rfl,
      extRoots_eq := heq.extRoots_eq, weakTys_eq := heq.weakTys_eq,
      nextObj_eq := heq.nextObj_eq, nextWeak_eq := heq.nextWeak_eq,
      returned_eq := heq.returned_eq, heap_reach_eq := heq.heap_reach_eq }
  | ret hret hblk hend hterm heval =>
    refine ⟨_, CoreStep.ret (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hend)
      hterm (heq.regs_eq ▸ heval), ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_eq := heq.regs_eq,
      ownedMult_eq := heq.ownedMult_eq, extRoots_eq := heq.extRoots_eq,
      weakTys_eq := heq.weakTys_eq, nextObj_eq := heq.nextObj_eq,
      nextWeak_eq := heq.nextWeak_eq, returned_eq := rfl, heap_reach_eq := heq.heap_reach_eq }

/-- Asynchronous GC-stuttering bisimulation relation connecting an `elideMode = true` trace `tr₁`
    with an `elideMode = false` trace `tr₂`:
    - strong mutator/`Call` steps lockstep together (`mutatorStep`);
    - independent `MinorGC`/`MajorGC` cycles on either side stutter asynchronously (`gcLeft`/`gcRight`)
      with arbitrary distinct admissible `SurvivorOperator`s! -/
inductive AsyncGCEquivTrace (TG : TypeGraph) (oracle : CallOracle) (fn : CoreFunction) :
    List ExecState → List ExecState → Prop where
  | single {st₁ st₂ : ExecState} (heq : ExecReachObsEquiv TG st₁ st₂) :
      AsyncGCEquivTrace TG oracle fn [st₁] [st₂]
  | mutatorStep {tr₁ tr₂ : List ExecState} {st₁ st₁' st₂ st₂' : ExecState} :
      AsyncGCEquivTrace TG oracle fn (tr₁ ++ [st₁]) (tr₂ ++ [st₂]) →
      CoreStep TG oracle true fn st₁ st₁' →
      CoreStep TG oracle false fn st₂ st₂' →
      ExecReachObsEquiv TG st₁' st₂' →
      AsyncGCEquivTrace TG oracle fn (tr₁ ++ [st₁, st₁']) (tr₂ ++ [st₂, st₂'])
  | gcLeft {tr₁ tr₂ : List ExecState} {st₁ st₁' st₂ : ExecState} :
      AsyncGCEquivTrace TG oracle fn (tr₁ ++ [st₁]) (tr₂ ++ [st₂]) →
      GCStep TG oracle true fn st₁ st₁' →
      ExecReachObsEquiv TG st₁' st₂ →
      AsyncGCEquivTrace TG oracle fn (tr₁ ++ [st₁, st₁']) (tr₂ ++ [st₂])
  | gcRight {tr₁ tr₂ : List ExecState} {st₁ st₂ st₂' : ExecState} :
      AsyncGCEquivTrace TG oracle fn (tr₁ ++ [st₁]) (tr₂ ++ [st₂]) →
      GCStep TG oracle false fn st₂ st₂' →
      ExecReachObsEquiv TG st₁ st₂' →
      AsyncGCEquivTrace TG oracle fn (tr₁ ++ [st₁]) (tr₂ ++ [st₂, st₂'])

theorem AsyncGCEquivTrace.nonempty {TG : TypeGraph} {oracle : CallOracle} {fn : CoreFunction}
    {tr₁ tr₂ : List ExecState} (h : AsyncGCEquivTrace TG oracle fn tr₁ tr₂) :
    tr₁ ≠ [] ∧ tr₂ ≠ [] := by
  cases h with
  | single => exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
  | mutatorStep => exact ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)⟩
  | gcLeft => exact ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)⟩
  | gcRight => exact ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)⟩

/-- The final states of any `AsyncGCEquivTrace` satisfy `ExecReachObsEquiv`
    (identical PC, registers, `returned` value, and reachable heap subgraph). -/
theorem AsyncGCEquivTrace.last_equiv {TG : TypeGraph} {oracle : CallOracle} {fn : CoreFunction}
    {tr₁ tr₂ : List ExecState} (h : AsyncGCEquivTrace TG oracle fn tr₁ tr₂) :
    ExecReachObsEquiv TG (tr₁.getLast h.nonempty.1) (tr₂.getLast h.nonempty.2) := by
  cases h with
  | single heq => simpa using heq
  | mutatorStep _ _ _ heq' =>
    simpa [List.getLast_append_of_ne_nil] using heq'
  | gcLeft _ _ heq' =>
    simpa [List.getLast_append_of_ne_nil] using heq'
  | gcRight _ _ heq' =>
    simpa [List.getLast_append_of_ne_nil] using heq'

/-- **Right-Side Async GC Injection Closure**:
    Given any `AsyncGCEquivTrace` pair `(tr₁, tr₂)`, appending ANY asynchronous `MinorGC U`
    or `MajorGC U` step to the `elideMode = false` trace `tr₂` preserves `CoreTrace`, `WF`,
    fresh-ID bounds, and `AsyncGCEquivTrace`! -/
theorem theorem_2B_async_gc_inject_right {TG : TypeGraph} {oracle : CallOracle} {fn : CoreFunction}
    {tr₁ tr₂ : List ExecState} {st₂ st₂' : ExecState}
    (ht₂ : CoreTrace TG oracle false fn (tr₂ ++ [st₂]))
    (hbisim : AsyncGCEquivTrace TG oracle fn tr₁ (tr₂ ++ [st₂]))
    (hwf₂ : WF TG st₂.heap)
    (hfresh2 : ∀ o ∈ st₂.heap.liveIds, o < st₂.nextObj)
    (hgc : GCStep TG oracle false fn st₂ st₂') :
    CoreTrace TG oracle false fn (tr₂ ++ [st₂, st₂']) ∧
    AsyncGCEquivTrace TG oracle fn tr₁ (tr₂ ++ [st₂, st₂']) ∧
    WF TG st₂'.heap ∧
    (∀ o ∈ st₂'.heap.liveIds, o < st₂'.nextObj) := by
  obtain ⟨tr₁_init, st₁, rfl⟩ := list_exists_append_last tr₁ hbisim.nonempty.1
  have heq_last : ExecReachObsEquiv TG st₁ st₂ := by
    have h := hbisim.last_equiv
    simpa [List.getLast_append_of_ne_nil] using h
  obtain ⟨heq', hwf2', hsub2⟩ := theorem_2B_async_gc_stutter_right hwf₂ heq_last hgc
  have hnext2 : st₂'.nextObj = st₂.nextObj := by
    cases hgc with
    | minorGC _ _ => rfl
    | majorGC _ _ => rfl
  exact ⟨CoreTrace.snoc ht₂ hgc.toCoreStep,
    AsyncGCEquivTrace.gcRight hbisim hgc heq',
    hwf2',
    fun o ho => hnext2 ▸ hfresh2 o (hsub2 o ho)⟩

/-- **Theorem 2B (Full-Trace Asynchronous-GC Stuttering Observational Equivalence)**:
    Given ANY strong-fragment `elideMode = true` trace `tr₁` with arbitrary interleaved
    asynchronous `MinorGC`/`MajorGC` steps (with arbitrary admissible `SurvivorOperator`s),
    there exists an `elideMode = false` trace `tr₂` starting from the same initial state such that:
    1. `CoreTrace TG oracle false fn tr₂`;
    2. `AsyncGCEquivTrace TG oracle fn tr₁ tr₂` (matching every strong mutator/`Call` step and
       stuttering silently over arbitrary independent `MinorGC`/`MajorGC` steps on either side);
    3. Final states satisfy `ExecReachObsEquiv` — identical PC, registers, return value `returned`,
       root counts, reachable object IDs, and reachable heap records (`ty, immortal, slots, hasWeak`)! -/
theorem theorem_2B_async_gc_obs_equiv {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle}
    {fn : CoreFunction} (horacle : CallOracleSound TG FS oracle)
    (hwf_step2 : ∀ st st',
      WF TG st.heap → (∀ o ∈ st.heap.liveIds, o < st.nextObj) →
      CoreStep TG oracle false fn st st' →
      WF TG st'.heap ∧ (∀ o ∈ st'.heap.liveIds, o < st'.nextObj))
    {tr₁ : List ExecState}
    (ht₁ : CoreTrace TG oracle true fn tr₁)
    (hwf₁ : ∀ i (hi : i < tr₁.length), WF TG tr₁[i].heap ∧ (∀ o ∈ tr₁[i].heap.liveIds, o < tr₁[i].nextObj))
    (hsteps₁ : ∀ i (hi : i + 1 < tr₁.length),
      StrongSafeCoreStep TG oracle true fn (tr₁[i]'(Nat.lt_of_succ_lt hi)) tr₁[i + 1] ∨
      GCStep TG oracle true fn (tr₁[i]'(Nat.lt_of_succ_lt hi)) tr₁[i + 1]) :
    ∃ tr₂, CoreTrace TG oracle false fn tr₂ ∧
      AsyncGCEquivTrace TG oracle fn tr₁ tr₂ ∧
      ∃ (hne₁ : tr₁ ≠ []) (hne₂ : tr₂ ≠ []),
        WF TG (tr₂.getLast hne₂).heap ∧
        (∀ o ∈ (tr₂.getLast hne₂).heap.liveIds, o < (tr₂.getLast hne₂).nextObj) ∧
        ExecReachObsEquiv TG (tr₁.getLast hne₁) (tr₂.getLast hne₂) := by
  suffices haux : ∃ tr₂_init st₂,
      CoreTrace TG oracle false fn (tr₂_init ++ [st₂]) ∧
      AsyncGCEquivTrace TG oracle fn tr₁ (tr₂_init ++ [st₂]) ∧
      WF TG st₂.heap ∧
      (∀ o ∈ st₂.heap.liveIds, o < st₂.nextObj) by
    obtain ⟨tr₂_init, st₂, ht₂, hbisim, hwf2, hfresh2⟩ := haux
    refine ⟨tr₂_init ++ [st₂], ht₂, hbisim, hbisim.nonempty.1, hbisim.nonempty.2, ?_, ?_, hbisim.last_equiv⟩
    · simpa [List.getLast_append_of_ne_nil] using hwf2
    · simpa [List.getLast_append_of_ne_nil] using hfresh2
  induction ht₁ with
  | single st =>
    obtain ⟨hwf0, hfr0⟩ := hwf₁ 0 (by simp)
    exact ⟨[], st, CoreTrace.single st, AsyncGCEquivTrace.single (ExecReachObsEquiv.refl TG st), hwf0, hfr0⟩
  | @snoc tr st st' htr _ ih =>
    have hwf_prev : ∀ i (hi : i < (tr ++ [st]).length),
        WF TG (tr ++ [st])[i].heap ∧ (∀ o ∈ (tr ++ [st])[i].heap.liveIds, o < (tr ++ [st])[i].nextObj) := by
      intro i hi
      have hi' : i < (tr ++ [st, st']).length := by simp at hi ⊢; omega
      have hget : (tr ++ [st])[i]'hi = (tr ++ [st, st'])[i]'hi' := by
        by_cases hlt : i < tr.length
        · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
        · have he : i = tr.length := by simp at hi; omega
          subst he
          rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_right (Nat.le_refl _)]
          simp
      rw [hget]; exact hwf₁ i hi'
    have hsteps_prev : ∀ i (hi : i + 1 < (tr ++ [st]).length),
        StrongSafeCoreStep TG oracle true fn ((tr ++ [st])[i]'(Nat.lt_of_succ_lt hi)) (tr ++ [st])[i + 1] ∨
        GCStep TG oracle true fn ((tr ++ [st])[i]'(Nat.lt_of_succ_lt hi)) (tr ++ [st])[i + 1] := by
      intro i hi
      have hi' : i + 1 < (tr ++ [st, st']).length := by simp at hi ⊢; omega
      have hkind := hsteps₁ i hi'
      have hget1 : (tr ++ [st])[i]'(Nat.lt_of_succ_lt hi) = (tr ++ [st, st'])[i]'(Nat.lt_of_succ_lt hi') := by
        have hlt : i < tr.length := by simp at hi; omega
        rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
      have hget2 : (tr ++ [st])[i + 1]'hi = (tr ++ [st, st'])[i + 1]'hi' := by
        by_cases hlt : i + 1 < tr.length
        · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
        · have he : i + 1 = tr.length := by simp at hi; omega
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp [he]
      rw [hget1, hget2]; exact hkind
    obtain ⟨tr₂_init, st₂, ht₂, hbisim, hwf2, hfr2⟩ := ih hwf_prev hsteps_prev
    have hwf1_last : WF TG st.heap := by
      have h := (hwf_prev tr.length (by simp)).1
      rw [List.getElem_append_right (Nat.le_refl _)] at h
      simpa using h
    have heq_last : ExecReachObsEquiv TG st st₂ := by
      have h := hbisim.last_equiv
      simpa [List.getLast_append_of_ne_nil] using h
    have hstep_last : StrongSafeCoreStep TG oracle true fn st st' ∨ GCStep TG oracle true fn st st' := by
      have hi_last : tr.length + 1 < (tr ++ [st, st']).length := by simp
      have hkind := hsteps₁ tr.length hi_last
      have h1 : (tr ++ [st, st'])[tr.length]'(Nat.lt_of_succ_lt hi_last) = st := by
        rw [List.getElem_append_right (Nat.le_refl _)]; simp
      have h2 : (tr ++ [st, st'])[tr.length + 1]'hi_last = st' := by
        rw [List.getElem_append_right (by omega)]; simp
      rw [h1, h2] at hkind; exact hkind
    rcases hstep_last with hstrong | hgc
    · obtain ⟨st₂', hstep2, heq'⟩ :=
        theorem_2B_strong_step horacle hwf1_last hwf2 hfr2 heq_last hstrong
      obtain ⟨hwf2', hfr2'⟩ := hwf_step2 st₂ st₂' hwf2 hfr2 hstep2
      refine ⟨tr₂_init ++ [st₂], st₂', ?_, ?_, hwf2', hfr2'⟩
      · simpa [List.append_assoc] using CoreTrace.snoc ht₂ hstep2
      · simpa [List.append_assoc] using AsyncGCEquivTrace.mutatorStep hbisim hstrong.toCoreStep hstep2 heq'
    · obtain ⟨heq', _, _⟩ := theorem_2B_async_gc_stutter_left hwf1_last heq_last hgc
      exact ⟨tr₂_init, st₂, ht₂, AsyncGCEquivTrace.gcLeft hbisim hgc heq', hwf2, hfr2⟩

end Theorem2B

end SSCC.CoreIR
