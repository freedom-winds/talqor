import SSCC.CoreIR
import SSCC.VerifierSoundness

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
4. **Theorem 2B (`theorem_2B_async_gc_obs_equiv` & `theorem_2B_async_gc_obs_iso`)**:
   - Even when `MinorGC` or `MajorGC` executes independently and asynchronously on either side
     (reclaiming different subsets of unreachable garbage `U(σ)`), strong mutator steps
     (`StrongSafeCoreStep`, excluding `Weak*`, raw address inspection, refcount inspection, and
     GC timing observation) and asynchronous collections preserve `ExecReachObsEquiv` (and
     `ExecReachObsIso` modulo dynamic fresh-object `ObjId` bijections `ObjRenaming`), identical
     control flow, isomorphic reachable heap graphs, and identical observable scalars.
5. **Strengthened `CallOracle` Observational Soundness & Determinism Separation**:
   - Proves that `CallOracleSound` (+ `CallOracleDeterministic`) enforces universal all-runs
     preservation of `ExecReachObsEquiv` and forbids `inWitness` header-bit scalar leaks, while
     `witnessInspectingOracle` proves determinism + ABI soundness alone is strictly insufficient.
6. **Sharpness Counterexample (`theorem_2B_weak_self_loop_gc_vs_nogc_separation`)**:
   - Mechanizes the 5-line weak-reference self-loop (`x = alloc(); x.next = x; w = weak(x);
     drop_root(x); weak_upgrade(w)`) showing `MajorGC` before `WeakUpgrade` yields `null`/`false`
     whereas skipping GC resurrects `x` and yields non-null/`true`, establishing sharpness of
     `StrongSafeCoreStep` and contrasting "no user finalizer resurrection" vs "`WeakUpgrade` resurrection".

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

/-! ## 5. Two-Sided Independent GC Schedules & `StrongSafeCoreStep` Scope Verification -/

section TwoSidedScheduleSection

/-- Inject a finite list of independent `MinorGC`/`MajorGC` rounds on the right (`elideMode = false`)
    at a single safe point while preserving `CoreTrace`, `AsyncGCEquivTrace`, `WF`, and fresh bounds. -/
theorem theorem_2B_async_gc_inject_right_list {TG : TypeGraph} {oracle : CallOracle}
    {fn : CoreFunction} :
    List (Bool × SurvivorOperator TG) →
      ∀ {tr₁ tr₂_init : List ExecState} {st₂ : ExecState},
      CoreTrace TG oracle false fn (tr₂_init ++ [st₂]) →
      AsyncGCEquivTrace TG oracle fn tr₁ (tr₂_init ++ [st₂]) →
      WF TG st₂.heap →
      (∀ o ∈ st₂.heap.liveIds, o < st₂.nextObj) →
      ∃ tr₂_ext st₂',
        CoreTrace TG oracle false fn (tr₂_ext ++ [st₂']) ∧
        AsyncGCEquivTrace TG oracle fn tr₁ (tr₂_ext ++ [st₂']) ∧
        WF TG st₂'.heap ∧
        (∀ o ∈ st₂'.heap.liveIds, o < st₂'.nextObj) ∧
        st₂'.returned = st₂.returned := by
  intro sched
  induction sched with
  | nil =>
    intro tr₁ tr₂_init st₂ ht₂ hbisim hwf₂ hfr₂
    exact ⟨tr₂_init, st₂, ht₂, hbisim, hwf₂, hfr₂, rfl⟩
  | cons item rest ih =>
    intro tr₁ tr₂_init st₂ ht₂ hbisim hwf₂ hfr₂
    by_cases hret : st₂.returned = none
    · let st₂_gc : ExecState :=
        { st₂ with heap := if item.1 then (majorGC TG item.2 st₂.heap).1 else (minorGC TG item.2 st₂.heap).1 }
      have hgc : GCStep TG oracle false fn st₂ st₂_gc := by
        cases hkind : item.1 with
        | true => simpa [st₂_gc, hkind] using GCStep.majorGC (TG := TG) (oracle := oracle) (elideMode := false) (fn := fn) item.2 hret
        | false => simpa [st₂_gc, hkind] using GCStep.minorGC (TG := TG) (oracle := oracle) (elideMode := false) (fn := fn) item.2 hret
      obtain ⟨ht₂', hbisim', hwf₂', hfr₂'⟩ :=
        theorem_2B_async_gc_inject_right ht₂ hbisim hwf₂ hfr₂ hgc
      have ht₂'' : CoreTrace TG oracle false fn ((tr₂_init ++ [st₂]) ++ [st₂_gc]) := by
        simpa [List.append_assoc] using ht₂'
      have hbisim'' : AsyncGCEquivTrace TG oracle fn tr₁ ((tr₂_init ++ [st₂]) ++ [st₂_gc]) := by
        simpa [List.append_assoc] using hbisim'
      obtain ⟨tr₂_ext, st₂', ht_res, hb_res, hwf_res, hfr_res, hret_res⟩ :=
        ih ht₂'' hbisim'' hwf₂' hfr₂'
      exact ⟨tr₂_ext, st₂', ht_res, hb_res, hwf_res, hfr_res, hret_res⟩
    · -- Halted frames take no further GC steps; preserve the current state cleanly.
      exact ⟨tr₂_init, st₂, ht₂, hbisim, hwf₂, hfr₂, rfl⟩

/-- **Theorem 2B (Two-Sided Arbitrary Independent GC Schedules)**:
    Given ANY strong-fragment `elideMode = true` trace `tr₁` with arbitrary left-side `MinorGC`/`MajorGC`
    steps AND an arbitrary independent right-side GC schedule `rightSched : Nat → List (Bool × SurvivorOperator TG)`
    firing at every trace index on the `elideMode = false` side, there exists a matching `elideMode = false`
    trace `tr₂` preserving `AsyncGCEquivTrace` and `ExecReachObsEquiv` (identical PC, registers,
    return values, and reachable heap subgraphs). -/
theorem theorem_2B_async_gc_obs_equiv_two_sided {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} {fn : CoreFunction} (horacle : CallOracleSound TG FS oracle)
    (hwf_step2 : ∀ st st',
      WF TG st.heap → (∀ o ∈ st.heap.liveIds, o < st.nextObj) →
      CoreStep TG oracle false fn st st' →
      WF TG st'.heap ∧ (∀ o ∈ st'.heap.liveIds, o < st'.nextObj))
    (rightSched : Nat → List (Bool × SurvivorOperator TG))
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
    obtain ⟨tr₂_ext, st₂', ht₂', hb', hwf2', hfr2', _⟩ :=
      theorem_2B_async_gc_inject_right_list (tr₂_init := []) (st₂ := st) (rightSched 0)
        (CoreTrace.single st) (AsyncGCEquivTrace.single (ExecReachObsEquiv.refl TG st)) hwf0 hfr0
    exact ⟨tr₂_ext, st₂', ht₂', hb', hwf2', hfr2'⟩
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
      have ht₂' : CoreTrace TG oracle false fn ((tr₂_init ++ [st₂]) ++ [st₂']) := by
        simpa [List.append_assoc] using CoreTrace.snoc ht₂ hstep2
      have hbisim' : AsyncGCEquivTrace TG oracle fn (tr ++ [st, st']) ((tr₂_init ++ [st₂]) ++ [st₂']) := by
        simpa [List.append_assoc] using AsyncGCEquivTrace.mutatorStep hbisim hstrong.toCoreStep hstep2 heq'
      obtain ⟨tr₂_ext, st₂'', ht_res, hb_res, hwf_res, hfr_res, _⟩ :=
        theorem_2B_async_gc_inject_right_list (rightSched (tr.length + 1)) ht₂' hbisim' hwf2' hfr2'
      exact ⟨tr₂_ext, st₂'', ht_res, hb_res, hwf_res, hfr_res⟩
    · obtain ⟨heq', _, _⟩ := theorem_2B_async_gc_stutter_left hwf1_last heq_last hgc
      obtain ⟨tr₂_ext, st₂'', ht_res, hb_res, hwf_res, hfr_res, _⟩ :=
        theorem_2B_async_gc_inject_right_list (rightSched (tr.length + 1))
          ht₂ (AsyncGCEquivTrace.gcLeft hbisim hgc heq') hwf2 hfr2
      exact ⟨tr₂_ext, st₂'', ht_res, hb_res, hwf_res, hfr_res⟩

/-- **Explicit Scope Boundary of `StrongSafeCoreStep`**:
    No `StrongSafeCoreStep` executes `WeakDowngrade`, `WeakUpgrade`, or `WeakRelease`
    (and `CoreOp` contains no raw `ObjId` address, `rc`, `inWitness`, or GC-timing inspection). -/
theorem strongSafeCoreStep_excludes_weak {TG : TypeGraph} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} {st st' : ExecState} {blk : Block} {inst : Inst}
    (hstep : StrongSafeCoreStep TG oracle em fn st st')
    (hblk : fn.blocks[st.blk]? = some blk) (hinst : blk.insts[st.idx]? = some inst) :
    (∀ src, inst.op ≠ .weakDowngrade src) ∧
    (∀ wh, inst.op ≠ .weakUpgrade wh) ∧
    (∀ wh, inst.op ≠ .weakRelease wh) := by
  have hlt : st.idx < blk.insts.length := by
    cases h : decide (st.idx < blk.insts.length) with
    | true => exact of_decide_eq_true h
    | false =>
      rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false h))] at hinst
      cases hinst
  cases hstep with
  | jump _ hblk' hend _ _ _ | condBranch _ hblk' hend _ _ _ _ | ret _ hblk' hend _ _ =>
    rw [hblk] at hblk'; cases hblk'; omega
  | alloc _ hblk' hinst' hop _ _ | copy _ hblk' hinst' hop _ _ | move _ hblk' hinst' hop _ _
  | borrow _ hblk' hinst' hop _ _ | retain _ hblk' hinst' hop _ _ | release _ hblk' hinst' hop _ _
  | fieldStorePtr _ hblk' hinst' hop _ _ _ _ _ _ _ _ | fieldStoreNull _ hblk' hinst' hop _ _ _
  | fieldLoadPtr _ hblk' hinst' hop _ _ _ _ _ | fieldLoadNull _ hblk' hinst' hop _ _
  | clearSlotPtr _ hblk' hinst' hop _ _ _ _ | clearSlotNull _ hblk' hinst' hop _
  | scalarOp _ hblk' hinst' hop _ _ _ | zeroInit _ hblk' hinst' hop _
  | call _ hblk' hinst' hop _ _ _ _ =>
    rw [hblk] at hblk'; cases hblk'
    rw [hinst] at hinst'; cases hinst'
    rw [hop]
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

end TwoSidedScheduleSection

/-! ## 6. Strengthened `CallOracle` Observational Soundness & Witness-Bit Non-Interference -/

section CallOracleObsSoundSection

/-- Functional determinism of a `CallOracle` (output is uniquely determined by raw input state).
    As proven below via `witnessInspectingOracle`, determinism ALONE is insufficient to forbid
    reading `inWitness` header bits or returning divergent scalars across witness-erased runs. -/
def CallOracleDeterministic (oracle : CallOracle) : Prop :=
  ∀ fid args abi retTy inp out₁ out₂,
    oracle fid args abi retTy inp out₁ →
    oracle fid args abi retTy inp out₂ →
    out₁ = out₂

/-- Universal all-runs reachable-heap observational congruence for `CallOracle`:
    EVERY pair of oracle transitions from `ReachObsEquiv` states with reachable pointer arguments
    must return strictly identical values (`rv₁ = rv₂`, hence zero scalar divergence from
    `inWitness`, `sNew`, `sOld`, `allocCtr`, or unreachable garbage) and preserve `ReachObsEquiv`. -/
def CallOracleReachObsCongruent (TG : TypeGraph) (oracle : CallOracle) : Prop :=
  ∀ fid args abi retTy σ₁ σ₂ extR wT nO nW σ₁' rv₁ wT₁' nO₁' nW₁' σ₂' rv₂ wT₂' nO₂' nW₂',
    WF TG σ₁ → WF TG σ₂ → ReachObsEquiv TG σ₁ σ₂ →
    (∀ arg ∈ args, ∀ o, arg = .ptr o → SafeState.Reach_heap TG σ₁ o) →
    oracle fid args abi retTy (σ₁, extR, wT, nO, nW) (σ₁', rv₁, wT₁', nO₁', nW₁') →
    oracle fid args abi retTy (σ₂, extR, wT, nO, nW) (σ₂', rv₂, wT₂', nO₂', nW₂') →
    rv₁ = rv₂ ∧ wT₁' = wT₂' ∧ nO₁' = nO₂' ∧ nW₁' = nW₂' ∧ ReachObsEquiv TG σ₁' σ₂'

/-- `CallOracleSound` combined with `CallOracleDeterministic` implies universal
    `CallOracleReachObsCongruent` (forbidding any `inWitness` or unreachable-heap scalar leak). -/
theorem callOracleSound_det_implies_reachObsCongruent {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} (hsound : CallOracleSound TG FS oracle)
    (hdet : CallOracleDeterministic oracle) :
    CallOracleReachObsCongruent TG oracle := by
  intro fid args abi retTy σ₁ σ₂ extR wT nO nW σ₁' rv₁ wT₁' nO₁' nW₁' σ₂' rv₂ wT₂' nO₂' nW₂'
    hwf₁ hwf₂ hreach hargs h1 h2
  obtain ⟨σ₂'', h2'', hreach'⟩ := hsound.obs_equiv_reach fid args abi retTy σ₁ σ₂ extR wT nO nW
    σ₁' rv₁ wT₁' nO₁' nW₁' hwf₁ hwf₂ hreach hargs h1
  have heq := hdet fid args abi retTy (σ₂, extR, wT, nO, nW)
    (σ₂', rv₂, wT₂', nO₂', nW₂') (σ₂'', rv₁, wT₁', nO₁', nW₁') h2 h2''
  cases heq
  exact ⟨rfl, rfl, rfl, rfl, hreach'⟩

/-- **Existential `Call` Preservation of `ExecReachObsEquiv`**:
    Under `CallOracleSound`, any `StrongSafeCoreStep.call` on `st₁` is matched by a `CoreStep.call`
    on any `ExecReachObsEquiv` partner `st₂` preserving `ExecReachObsEquiv` with identical return value. -/
theorem call_step_preserves_execReachObsEquiv {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} {fn : CoreFunction} {em₂ : Bool}
    (hsound : CallOracleSound TG FS oracle)
    {st₁ st₂ : ExecState} {blk : Block} {inst : Inst}
    {fid : FuncId} {args : List Operand} {abi : CallAbi} {argVals : List CoreVal}
    {heap₁' : SafeState} {rv₁ : CoreVal} {wT₁' : WeakId → Option TypeId}
    {nO₁' : ObjId} {nW₁' : WeakId}
    (hwf₁ : WF TG st₁.heap) (hwf₂ : WF TG st₂.heap)
    (heq : ExecReachObsEquiv TG st₁ st₂)
    (hret : st₁.returned = none) (hblk : fn.blocks[st₁.blk]? = some blk)
    (hinst : blk.insts[st₁.idx]? = some inst) (hop : inst.op = .call fid args abi)
    (hargsLen : argVals.length = args.length)
    (hargsEval : ∀ i, i < args.length → args[i]?.bind (evalOperand st₁.regs) = argVals[i]?)
    (hargsReach : ∀ arg ∈ argVals, ∀ o, arg = .ptr o → SafeState.Reach_heap TG st₁.heap o)
    (horacle₁ : oracle fid argVals abi inst.dstTy
      (st₁.heap, st₁.extRoots, st₁.weakTys, st₁.nextObj, st₁.nextWeak)
      (heap₁', rv₁, wT₁', nO₁', nW₁')) :
    ∃ heap₂',
      CoreStep TG oracle em₂ fn st₂
        { st₂ with
          idx := st₂.idx + 1
          regs := stepCallRegs st₂.regs inst.dst rv₁
          ownedMult := stepCallMult fn st₂.ownedMult args abi inst.dst inst.dstTy
          weakTys := wT₁'
          heap := heap₂'
          nextObj := nO₁'
          nextWeak := nW₁' } ∧
      ExecReachObsEquiv TG
        { st₁ with
          idx := st₁.idx + 1
          regs := stepCallRegs st₁.regs inst.dst rv₁
          ownedMult := stepCallMult fn st₁.ownedMult args abi inst.dst inst.dstTy
          weakTys := wT₁'
          heap := heap₁'
          nextObj := nO₁'
          nextWeak := nW₁' }
        { st₂ with
          idx := st₂.idx + 1
          regs := stepCallRegs st₂.regs inst.dst rv₁
          ownedMult := stepCallMult fn st₂.ownedMult args abi inst.dst inst.dstTy
          weakTys := wT₁'
          heap := heap₂'
          nextObj := nO₁'
          nextWeak := nW₁' } := by
  obtain ⟨heap₂', hcall2, hheq'⟩ := hsound.obs_equiv_reach fid argVals abi inst.dstTy
    st₁.heap st₂.heap st₁.extRoots st₁.weakTys st₁.nextObj st₁.nextWeak
    heap₁' rv₁ wT₁' nO₁' nW₁' hwf₁ hwf₂ heq.heap_reach_eq hargsReach horacle₁
  have hcall2' : oracle fid argVals abi inst.dstTy
      (st₂.heap, st₂.extRoots, st₂.weakTys, st₂.nextObj, st₂.nextWeak)
      (heap₂', rv₁, wT₁', nO₁', nW₁') := by
    rw [← heq.extRoots_eq, ← heq.weakTys_eq, ← heq.nextObj_eq, ← heq.nextWeak_eq]
    exact hcall2
  refine ⟨heap₂',
    CoreStep.call (heq.returned_eq ▸ hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hargsLen (heq.regs_eq ▸ hargsEval) hcall2', ?_⟩
  exact {
    blk_eq := heq.blk_eq
    idx_eq := congrArg Nat.succ heq.idx_eq
    regs_eq := by rw [heq.regs_eq]
    ownedMult_eq := by rw [heq.ownedMult_eq]
    extRoots_eq := heq.extRoots_eq
    weakTys_eq := rfl
    nextObj_eq := rfl
    nextWeak_eq := rfl
    returned_eq := heq.returned_eq
    heap_reach_eq := hheq'
  }

/-- **Universal All-Runs `Call` Non-Interference (`call_step_det_preserves_execReachObsEquiv`)**:
    Under `CallOracleSound` + `CallOracleDeterministic` (hence `CallOracleReachObsCongruent`),
    ANY pair of `Call` outcomes from `ExecReachObsEquiv` states — even when `inWitness`, `sNew`,
    `sOld`, `allocCtr`, or unreachable garbage differ arbitrarily — MUST produce identical return
    values (`rv₁ = rv₂`, ruling out divergent scalars!) and `ExecReachObsEquiv` post-states. -/
theorem call_step_det_preserves_execReachObsEquiv {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} {fn : CoreFunction}
    (hsound : CallOracleSound TG FS oracle)
    (hdet : CallOracleDeterministic oracle)
    {st₁ st₂ : ExecState} {inst : Inst}
    {fid : FuncId} {args : List Operand} {abi : CallAbi} {argVals : List CoreVal}
    {heap₁' heap₂' : SafeState} {rv₁ rv₂ : CoreVal}
    {wT₁' wT₂' : WeakId → Option TypeId} {nO₁' nO₂' : ObjId} {nW₁' nW₂' : WeakId}
    (hwf₁ : WF TG st₁.heap) (hwf₂ : WF TG st₂.heap)
    (heq : ExecReachObsEquiv TG st₁ st₂)
    (hargsReach : ∀ arg ∈ argVals, ∀ o, arg = .ptr o → SafeState.Reach_heap TG st₁.heap o)
    (horacle₁ : oracle fid argVals abi inst.dstTy
      (st₁.heap, st₁.extRoots, st₁.weakTys, st₁.nextObj, st₁.nextWeak)
      (heap₁', rv₁, wT₁', nO₁', nW₁'))
    (horacle₂ : oracle fid argVals abi inst.dstTy
      (st₂.heap, st₂.extRoots, st₂.weakTys, st₂.nextObj, st₂.nextWeak)
      (heap₂', rv₂, wT₂', nO₂', nW₂')) :
    rv₁ = rv₂ ∧
    ExecReachObsEquiv TG
      { st₁ with
        idx := st₁.idx + 1
        regs := stepCallRegs st₁.regs inst.dst rv₁
        ownedMult := stepCallMult fn st₁.ownedMult args abi inst.dst inst.dstTy
        weakTys := wT₁'
        heap := heap₁'
        nextObj := nO₁'
        nextWeak := nW₁' }
      { st₂ with
        idx := st₂.idx + 1
        regs := stepCallRegs st₂.regs inst.dst rv₂
        ownedMult := stepCallMult fn st₂.ownedMult args abi inst.dst inst.dstTy
        weakTys := wT₂'
        heap := heap₂'
        nextObj := nO₂'
        nextWeak := nW₂' } := by
  have horacle₂' : oracle fid argVals abi inst.dstTy
      (st₂.heap, st₁.extRoots, st₁.weakTys, st₁.nextObj, st₁.nextWeak)
      (heap₂', rv₂, wT₂', nO₂', nW₂') := by
    rw [heq.extRoots_eq, heq.weakTys_eq, heq.nextObj_eq, heq.nextWeak_eq]
    exact horacle₂
  obtain ⟨hrv, hwT, hnO, hnW, hreach'⟩ :=
    callOracleSound_det_implies_reachObsCongruent hsound hdet
      fid argVals abi inst.dstTy st₁.heap st₂.heap st₁.extRoots st₁.weakTys st₁.nextObj st₁.nextWeak
      heap₁' rv₁ wT₁' nO₁' nW₁' heap₂' rv₂ wT₂' nO₂' nW₂'
      hwf₁ hwf₂ heq.heap_reach_eq hargsReach horacle₁ horacle₂'
  refine ⟨hrv, {
    blk_eq := heq.blk_eq
    idx_eq := congrArg Nat.succ heq.idx_eq
    regs_eq := by rw [heq.regs_eq, hrv]
    ownedMult_eq := by rw [heq.ownedMult_eq]
    extRoots_eq := heq.extRoots_eq
    weakTys_eq := hwT
    nextObj_eq := hnO
    nextWeak_eq := hnW
    returned_eq := heq.returned_eq
    heap_reach_eq := hreach'
  }⟩

/-! ### 6.1 Minimal Closed-World Cyclic `TypeGraph` (`weakLoopTG`, `weakLoopFS`) & Witness-Inspecting Oracle Counterexample -/

/-- Minimal 2-vertex cyclic type graph (`vTop = 0`, `Node = 1` with single cyclic self-slot `0`).
    Shared by both the witness-inspecting `CallOracle` counterexample (§6.1) and the 5-line
    weak-reference self-loop separation counterexample (§8). -/
def weakLoopGraph : MultiGraph TypeId Unit where
  verts := [0, 1]
  edges := [⟨0, (), 0⟩, ⟨0, (), 1⟩, ⟨1, (), 1⟩]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

private theorem weakLoopGraph_reach_one : ∀ w, Reach weakLoopGraph 1 w → w = 1 := by
  have haux : ∀ a w, Reach weakLoopGraph a w → a = 1 → w = 1 := by
    intro a w hr
    induction hr with
    | refl => exact id
    | step hadj _ ih =>
      intro ha; subst ha
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      simp only [weakLoopGraph, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simp at hsrc
      · simp at hsrc
      · exact ih hdst.symm
  intro w hr; exact haux 1 w hr rfl

/-- Closed-world `TypeGraph` with universal `vTop = 0` (`SCC_ID_UNIVERSAL`) and cyclic `Node = 1`. -/
def weakLoopTG : TypeGraph where
  graph := weakLoopGraph
  vTop := 0
  vTop_mem := by decide
  universal_fanout := by
    intro v hv
    simp only [weakLoopGraph, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩
    · exact ⟨⟨0, (), 1⟩, by decide, rfl, rfl⟩
  isPrimLeaf := fun _ => false
  primDepth := fun _ => 0
  isLeaf := fun _ => false
  strongSlots := fun t => if t == 1 then [0] else []
  strongSlots_nodup := fun t => by cases (t == 1) <;> simp
  prim_zero_no_slots := fun _ h _ => by cases h
  alpha := fun t => if t == 1 then 1 else 0
  alpha_mem := fun t _ => by cases (t == 1) <;> simp [weakLoopGraph]
  alpha_vTop := by decide
  superClass := fun _ => none
  superClass_non_prim := fun _ _ h => by cases h
  subtype_edge := fun _ _ h => by cases h
  sccId := fun v => if v == 1 then 1 else 0
  isCyclicScc := fun _ => true
  scc_universal := by decide
  isCyclic_universal := rfl
  scc_spec := by
    intro u hu v hv
    simp only [weakLoopGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
    · simp only [show ((0 : TypeId) == 1) = false by decide,
        show ((1 : TypeId) == 1) = true by decide, ite_true]
      exact ⟨(fun h => by cases h), (fun ⟨_, h10⟩ => by cases weakLoopGraph_reach_one 0 h10)⟩
    · simp only [show ((0 : TypeId) == 1) = false by decide,
        show ((1 : TypeId) == 1) = true by decide, ite_true]
      exact ⟨(fun h => by cases h), (fun ⟨h10, _⟩ => by cases weakLoopGraph_reach_one 0 h10)⟩
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
  isCyclic_spec := by
    intro u hu
    simp only [weakLoopGraph, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · simp only [true_iff]; exact ReachPlus.single ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩
    · simp only [true_iff]; exact ReachPlus.single ⟨⟨1, (), 1⟩, by decide, rfl, rfl⟩
  prim_implies_leaf := fun _ h => h
  leaf_no_cyclic_reach := fun _ h => by cases h
  leaf_reach_closed := fun _ _ h => by cases h

private theorem weakLoopTG_isSubtype_eq {sub base : TypeId} (h : weakLoopTG.IsSubtype sub base) :
    sub = base := by
  cases h with
  | refl => rfl
  | step hsup _ => simp [weakLoopTG] at hsup

/-- Closed-world `FieldSchema weakLoopTG` declaring `Node = 1` with single strong slot `0 : Node`. -/
def weakLoopFS : FieldSchema weakLoopTG where
  allNominalTypes := [1]
  maxSubDepth := 1
  subtype_complete := fun sub base h => by
    have heq := weakLoopTG_isSubtype_eq h
    subst heq; simp [isSubtypeBool]
  closed_subtypes_mem := fun R' T_rx hmem hsub _ => by
    rw [weakLoopTG_isSubtype_eq hsub]; exact hmem
  slotTy := fun t s => if t == 1 && s == 0 then some (.nominal 1) else none
  slotTy_dom := fun t s => by
    by_cases ht : t = 1
    · subst ht
      by_cases hs : s = 0 <;> simp [weakLoopTG, hs]
    · simp [weakLoopTG, ht]
  slotTy_inherit := fun sub base s T hsub hsl => by
    rw [weakLoopTG_isSubtype_eq hsub]; exact hsl
  prim_slot_depth := fun _ _ _ h => by simp [weakLoopTG] at h
  prim_no_open_slot := fun _ _ h => by simp [weakLoopTG] at h
  nonprim_slot_edge := fun t s T_slot _ hsl _ => by
    by_cases ht : t = 1
    · subst ht
      by_cases hs : s = 0
      · subst hs
        simp only [beq_self_eq_true, Bool.and_self, ite_true, Option.some.injEq, StaticTy.nominal.injEq] at hsl
        subst hsl
        exact ⟨⟨1, (), 1⟩, by decide, rfl, rfl⟩
      · simp [hs] at hsl
    · simp [ht] at hsl
  open_slot_edge := fun t s _ hsl => by
    by_cases ht : t = 1
    · subst ht
      by_cases hs : s = 0 <;> simp [hs] at hsl
    · simp [ht] at hsl
  nonprim_slot_src_nonprim := fun _ _ _ _ _ => rfl
  prim_subtype_eq := fun _ _ h => by simp [weakLoopTG] at h

/-- Pure read-only scalar `CallAbi` used by `witnessInspectingOracle`. -/
def witnessInspectAbi : CallAbi where
  paramOwnership := [.borrowed]
  returnOwnership := .owned
  argumentAccess := [.read]
  returnsFresh := false

/-- **Adversarial Deterministic Witness-Inspecting Oracle**:
    A strictly deterministic, heap-preserving, ABI-sound `CallOracle` that reads `H(o).inWitness`
    on its single borrowed pointer argument `o` and returns `.scalar 1` if `inWitness = true`
    else `.scalar 0`. Demonstrates that determinism + structural/ABI soundness ALONE does NOT
    prevent divergent scalar outputs across witness-erased runs; `CallOracleSound`'s
    `obs_equiv_full` / `obs_equiv_reach` obligations are genuinely necessary! -/
def witnessInspectingOracle : CallOracle :=
  fun _fid args abi retTy inp out =>
    let (σ, _extR, wT, nO, nW) := inp
    abi = witnessInspectAbi ∧
    retTy = .scalar ∧
    ∃ o, args = [.ptr o] ∧
      let bit : Int := match σ.heap o with
        | some r => if r.inWitness then 1 else 0
        | none => 0
      out = (σ, .scalar bit, wT, nO, nW)

/-- `witnessInspectingOracle` is 100% functionally deterministic. -/
theorem witnessInspectingOracle_deterministic :
    CallOracleDeterministic witnessInspectingOracle := by
  intro fid args abi retTy inp out₁ out₂ h1 h2
  rcases inp with ⟨σ, extR, wT, nO, nW⟩
  rcases h1 with ⟨_, _, o₁, hargs₁, hout₁⟩
  rcases h2 with ⟨_, _, o₂, hargs₂, hout₂⟩
  rw [hargs₁] at hargs₂
  cases hargs₂
  exact hout₁.trans hout₂.symm

/-- `witnessInspectingOracle` satisfies ALL 6 non-observational TCB properties of `CallOracleSound`
    (`preserves_wf`, `fresh_bounds`, `surviving_type_stable`, `roots_conserved`, `ret_spec`,
    `non_escape_unique`), isolating the observational-equivalence requirement cleanly. -/
theorem witnessInspectingOracle_abi_sound (TG : TypeGraph) :
    (∀ fid args abi retTy σ extR wT nO nW σ' rv wT' nO' nW',
      WF TG σ →
      (∀ c wr o r, σ.weakCB c = some wr → wr.target = some o → σ.heap o = some r → r.hasWeak = true) →
      witnessInspectingOracle fid args abi retTy (σ, extR, wT, nO, nW) (σ', rv, wT', nO', nW') →
      WF TG σ' ∧
      (∀ c wr o r, σ'.weakCB c = some wr → wr.target = some o → σ'.heap o = some r → r.hasWeak = true)) ∧
    (∀ fid args abi retTy σ extR wT nO nW σ' rv wT' nO' nW',
      (∀ o ∈ σ.liveIds, o < nO) → (∀ cb ∈ σ.weakIds, cb < nW) →
      witnessInspectingOracle fid args abi retTy (σ, extR, wT, nO, nW) (σ', rv, wT', nO', nW') →
      nO ≤ nO' ∧ nW ≤ nW' ∧
      (∀ o ∈ σ'.liveIds, o < nO') ∧ (∀ cb ∈ σ'.weakIds, cb < nW') ∧
      (∀ o ∈ σ'.liveIds, o ∉ σ.liveIds → nO ≤ o) ∧
      (∀ cb ∈ σ'.weakIds, cb ∉ σ.weakIds → nW ≤ cb)) ∧
    (∀ fid args abi retTy σ extR wT nO nW σ' rv wT' nO' nW',
      witnessInspectingOracle fid args abi retTy (σ, extR, wT, nO, nW) (σ', rv, wT', nO', nW') →
      ∀ o,
        let movedCnt := ((args.zip abi.paramOwnership).filter fun p =>
          (p.2 == .move || p.2 == .moveUnique) && (p.1 == .ptr o)).length
        let retAdd := if (abi.returnOwnership == .owned || abi.returnOwnership == .fresh) &&
                         retTy.isStrongPtr && (rv == .ptr o) then 1 else 0
        σ'.roots o + movedCnt = σ.roots o + retAdd) ∧
    (∀ fid args abi retTy σ extR wT nO nW σ' rv wT' nO' nW',
      witnessInspectingOracle fid args abi retTy (σ, extR, wT, nO, nW) (σ', rv, wT', nO', nW') →
      ValHasStaticTy TG σ' wT' rv retTy ∧
      (∀ o, gammaO TG σ (.ptr o) .uniqueOwned → gammaO TG σ' (.ptr o) .uniqueOwned ∧ rv ≠ .ptr o)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwf hfl ⟨_, _, _, _, hout⟩
    cases hout; exact ⟨hwf, hfl⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlo hlw ⟨_, _, _, _, hout⟩
    cases hout
    exact ⟨Nat.le_refl _, Nat.le_refl _, hlo, hlw, fun _ h1 h2 => absurd h1 h2, fun _ h1 h2 => absurd h1 h2⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨habi, hret, _, hargs, hout⟩ o
    subst habi; subst hret; subst hargs; cases hout
    simp [witnessInspectAbi, StaticTy.isStrongPtr]
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, hret, _, _, hout⟩
    subst hret; cases hout
    exact ⟨trivial, fun _ hg => ⟨hg, fun h => by cases h⟩⟩

/-- Concrete well-formed state with a single rooted `Node` `0` having `inWitness = wBit`. -/
def witObsState (wBit : Bool) : SafeState where
  liveIds := [0]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨1, 1, false, fun s => if s = 0 then some Val.null else none, false, wBit⟩
    else none
  heap_dom := fun o => by by_cases h : o = 0 <;> simp [h]
  roots := fun o => if o = 0 then 1 else 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := if wBit then [0] else []
  sNew_nodup := by cases wBit <;> decide
  sOld := []
  sOld_nodup := by decide
  allocCtr := 0

private theorem witObsState_edges (wBit : Bool) :
    ((witObsState wBit).G_heap weakLoopTG).edges = [] := by
  cases wBit <;> decide

theorem witObsState_wf (wBit : Bool) : WF weakLoopTG (witObsState wBit) where
  slots_dom := fun o r hr s => by
    by_cases h0 : o = 0
    · subst h0; simp only [witObsState, ite_true, Option.some.injEq] at hr; subst hr
      by_cases hs : s = 0 <;> simp [weakLoopTG, hs]
    · simp [witObsState, h0] at hr
  i1_arc_accounting := fun o r hr _ => by
    by_cases h0 : o = 0
    · subst h0; simp only [witObsState, ite_true, Option.some.injEq] at hr; subst hr
      unfold inDeg; rw [witObsState_edges wBit]; simp [witObsState]
    · simp [witObsState, h0] at hr
  i1_immortal := fun o r hr himm => by
    by_cases h0 : o = 0
    · subst h0; simp only [witObsState, ite_true, Option.some.injEq] at hr; subst hr; cases himm
    · simp [witObsState, h0] at hr
  i2_live_pos := fun o r hr => by
    by_cases h0 : o = 0
    · subst h0; simp only [witObsState, ite_true, Option.some.injEq] at hr; subst hr; exact Nat.le_refl 1
    · simp [witObsState, h0] at hr
  i3_root_closure := fun o ho => by
    by_cases h0 : o = 0
    · subst h0; simp [witObsState]
    · simp [witObsState, h0] at ho
  i3_heap_closure := fun o r s v hr _ hval => by
    by_cases h0 : o = 0
    · subst h0; simp only [witObsState, ite_true, Option.some.injEq] at hr; subst hr
      by_cases hs : s = 0 <;> simp [hs] at hval
    · simp [witObsState, h0] at hr
  i3_weak_closure := fun _ _ h => by simp [witObsState] at h
  i3_weak_unique := fun o r hr => by
    by_cases h0 : o = 0
    · subst h0; simp only [witObsState, ite_true, Option.some.injEq] at hr; subst hr
      simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
    · simp [witObsState, h0] at hr
  i4_disjoint := fun _ ⟨_, h⟩ => by cases h
  i4_subset_cyc := fun o hw => by
    rcases hw with h | h
    · cases wBit with
      | false => simp [witObsState] at h
      | true =>
        simp only [witObsState, ite_true, List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; decide
    · cases h
  i4_header_bit := fun o r hr => by
    by_cases h0 : o = 0
    · subst h0; simp only [witObsState, ite_true, Option.some.injEq] at hr; subst hr
      cases wBit <;> simp [SafeState.witnesses, witObsState]
    · simp [witObsState, h0] at hr
  i5_dfvs := fun v hcyc => by
    cases hcyc with
    | single hadj =>
      obtain ⟨e, he, _, _⟩ := hadj
      have he0 := (mem_inducedSubgraph_edges.mp he).1
      rw [witObsState_edges wBit] at he0; cases he0
    | step hadj _ =>
      obtain ⟨e, he, _, _⟩ := hadj
      have he0 := (mem_inducedSubgraph_edges.mp he).1
      rw [witObsState_edges wBit] at he0; cases he0
  i6_prim_leaf_closure := fun e he => by rw [witObsState_edges wBit] at he; cases he
  i6_type_graph := fun e he => by rw [witObsState_edges wBit] at he; cases he

theorem witObsState_heapWitnessEquiv :
    HeapWitnessEquiv weakLoopTG (witObsState true) (witObsState false) where
  live_iff := fun _ => Iff.rfl
  roots_eq := rfl
  weakIds_iff := fun _ => Iff.rfl
  weakCB_eq := rfl
  heap_obs := fun o r₁ r₂ h1 h2 => by
    by_cases h0 : o = 0
    · subst h0
      simp only [witObsState, ite_true, Option.some.injEq] at h1 h2
      subst h1; subst h2
      exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩
    · simp [witObsState, h0] at h1

/-- **Mechanized Counterexample to "Determinism Alone" (`witnessInspectingOracle_not_sound`)**:
    `witObsState true` and `witObsState false` are `WF`, `HeapWitnessEquiv`, and `ReachObsEquiv`,
    differing ONLY in `inWitness`/`sNew`. The strictly deterministic, ABI-sound
    `witnessInspectingOracle` returns `.scalar 1` on `witObsState true` and `.scalar 0` on
    `witObsState false` (`1 ≠ 0`), proving `¬ CallOracleSound weakLoopTG weakLoopFS witnessInspectingOracle`! -/
theorem witnessInspectingOracle_not_sound :
    let σ₁ := witObsState true
    let σ₂ := witObsState false
    let wT0 : WeakId → Option TypeId := fun _ => none
    let extR0 : ObjId → Nat := fun _ => 0
    HeapWitnessEquiv weakLoopTG σ₁ σ₂ ∧
    ReachObsEquiv weakLoopTG σ₁ σ₂ ∧
    witnessInspectingOracle 0 [.ptr 0] witnessInspectAbi .scalar
      (σ₁, extR0, wT0, 1, 0) (σ₁, .scalar 1, wT0, 1, 0) ∧
    witnessInspectingOracle 0 [.ptr 0] witnessInspectAbi .scalar
      (σ₂, extR0, wT0, 1, 0) (σ₂, .scalar 0, wT0, 1, 0) ∧
    ¬ CallOracleSound weakLoopTG weakLoopFS witnessInspectingOracle := by
  intro σ₁ σ₂ wT0 extR0
  have hheq : HeapWitnessEquiv weakLoopTG σ₁ σ₂ := witObsState_heapWitnessEquiv
  have h1 : witnessInspectingOracle 0 [.ptr 0] witnessInspectAbi .scalar
      (σ₁, extR0, wT0, 1, 0) (σ₁, .scalar 1, wT0, 1, 0) :=
    ⟨rfl, rfl, 0, rfl, rfl⟩
  have h2 : witnessInspectingOracle 0 [.ptr 0] witnessInspectAbi .scalar
      (σ₂, extR0, wT0, 1, 0) (σ₂, .scalar 0, wT0, 1, 0) :=
    ⟨rfl, rfl, 0, rfl, rfl⟩
  refine ⟨hheq, hheq.toReachObsEquiv, h1, h2, fun hsound => ?_⟩
  obtain ⟨σ₂', h2', _⟩ := hsound.obs_equiv_full 0 [.ptr 0] witnessInspectAbi .scalar
    σ₁ σ₂ extR0 wT0 1 0 σ₁ (.scalar 1) wT0 1 0
    (witObsState_wf true) (witObsState_wf false) hheq h1
  have hsame := witnessInspectingOracle_deterministic 0 [.ptr 0] witnessInspectAbi .scalar
    (σ₂, extR0, wT0, 1, 0) (σ₂', .scalar 1, wT0, 1, 0) (σ₂, .scalar 0, wT0, 1, 0) h2' h2
  cases hsame

end CallOracleObsSoundSection

/-! ## 7. Fresh-Object Identity Renaming (`ObjRenaming`) & Theorem 2B Modulo Isomorphism -/

section ObjRenamingIsoSection

/-- Bijection (permutation) on `ObjId` witnessing fresh-object identity renaming across
    independent executions (e.g., differing allocator bases, internal callee allocations, or
    address reuse after asynchronous GC reclamation). -/
structure ObjRenaming where
  fwd : ObjId → ObjId
  bwd : ObjId → ObjId
  left_inv : ∀ x, bwd (fwd x) = x
  right_inv : ∀ y, fwd (bwd y) = y

def ObjRenaming.id : ObjRenaming where
  fwd := fun x => x
  bwd := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def ObjRenaming.symm (ρ : ObjRenaming) : ObjRenaming where
  fwd := ρ.bwd
  bwd := ρ.fwd
  left_inv := ρ.right_inv
  right_inv := ρ.left_inv

def ObjRenaming.comp (ρ₂ ρ₁ : ObjRenaming) : ObjRenaming where
  fwd := fun x => ρ₂.fwd (ρ₁.fwd x)
  bwd := fun y => ρ₁.bwd (ρ₂.bwd y)
  left_inv := fun x => by simp [ρ₂.left_inv, ρ₁.left_inv]
  right_inv := fun y => by simp [ρ₁.right_inv, ρ₂.right_inv]

theorem ObjRenaming.fwd_injective (ρ : ObjRenaming) {x₁ x₂ : ObjId}
    (h : ρ.fwd x₁ = ρ.fwd x₂) : x₁ = x₂ := by
  have := congrArg ρ.bwd h
  simpa [ρ.left_inv] using this

theorem ObjRenaming.bwd_injective (ρ : ObjRenaming) {y₁ y₂ : ObjId}
    (h : ρ.bwd y₁ = ρ.bwd y₂) : y₁ = y₂ := by
  have := congrArg ρ.fwd h
  simpa [ρ.right_inv] using this

theorem ObjRenaming.fwd_eq_iff (ρ : ObjRenaming) (x y : ObjId) :
    ρ.fwd x = y ↔ x = ρ.bwd y :=
  ⟨fun h => by rw [← h, ρ.left_inv], fun h => by rw [h, ρ.right_inv]⟩

/-- Involution swapping two `ObjId`s `a` and `b` while fixing all other `ObjId`s. -/
def ObjRenaming.swap (a b : ObjId) : ObjRenaming where
  fwd := fun x => if x = a then b else if x = b then a else x
  bwd := fun x => if x = a then b else if x = b then a else x
  left_inv := fun x => by
    by_cases hxa : x = a
    · rw [hxa]; by_cases hab : b = a <;> simp [hab]
    · by_cases hxb : x = b
      · have hba : b ≠ a := hxb ▸ hxa
        rw [hxb]; simp [hba]
      · simp [hxa, hxb]
  right_inv := fun x => by
    by_cases hxa : x = a
    · rw [hxa]; by_cases hab : b = a <;> simp [hab]
    · by_cases hxb : x = b
      · have hba : b ≠ a := hxb ▸ hxa
        rw [hxb]; simp [hba]
      · simp [hxa, hxb]

/-- Extend/update an `ObjRenaming` `ρ` so that fresh `o₁` maps to fresh `o₂` while preserving
    `ρ.fwd x` on every `x` with `x ≠ o₁` and `ρ.fwd x ≠ o₂`. -/
def ObjRenaming.extendFresh (ρ : ObjRenaming) (o₁ o₂ : ObjId) : ObjRenaming :=
  (ObjRenaming.swap (ρ.fwd o₁) o₂).comp ρ

theorem ObjRenaming.extendFresh_apply_fresh (ρ : ObjRenaming) (o₁ o₂ : ObjId) :
    (ρ.extendFresh o₁ o₂).fwd o₁ = o₂ := by
  simp [ObjRenaming.extendFresh, ObjRenaming.comp, ObjRenaming.swap]

theorem ObjRenaming.extendFresh_bwd_fresh (ρ : ObjRenaming) (o₁ o₂ : ObjId) :
    (ρ.extendFresh o₁ o₂).bwd o₂ = o₁ :=
  ((ρ.extendFresh o₁ o₂).fwd_eq_iff o₁ o₂).mp (ρ.extendFresh_apply_fresh o₁ o₂) |>.symm

theorem ObjRenaming.extendFresh_apply_other (ρ : ObjRenaming) {o₁ o₂ x : ObjId}
    (hx : x ≠ o₁) (hy : ρ.fwd x ≠ o₂) :
    (ρ.extendFresh o₁ o₂).fwd x = ρ.fwd x := by
  have hne : ρ.fwd x ≠ ρ.fwd o₁ := fun heq => hx (ρ.fwd_injective heq)
  simp [ObjRenaming.extendFresh, ObjRenaming.comp, ObjRenaming.swap, hne, hy]

/-- Apply an `ObjRenaming` to a `Heap.Val` (`null` and `scalar` fixed identically). -/
def renameVal (ρ : ObjRenaming) : Val → Val
  | .null => .null
  | .ptr o => .ptr (ρ.fwd o)
  | .scalar => .scalar

/-- Apply an `ObjRenaming` to a `CoreVal` (concrete `Int` scalars fixed strictly identically!). -/
def CoreVal.rename (ρ : ObjRenaming) : CoreVal → CoreVal
  | .null => .null
  | .ptr o => .ptr (ρ.fwd o)
  | .scalar n => .scalar n
  | .weak cb => .weak cb

/-- Apply an `ObjRenaming` to a strong heap edge `(src, slot, dst)`. -/
def renameEdge (ρ : ObjRenaming) (e : Edge ObjId SlotId) : Edge ObjId SlotId :=
  ⟨ρ.fwd e.src, e.slot, ρ.fwd e.dst⟩

theorem renameVal_id (v : Val) : renameVal ObjRenaming.id v = v := by
  cases v <;> rfl

theorem renameVal_comp (ρ₂ ρ₁ : ObjRenaming) (v : Val) :
    renameVal ρ₂ (renameVal ρ₁ v) = renameVal (ρ₂.comp ρ₁) v := by
  cases v <;> rfl

theorem renameVal_symm_cancel (ρ : ObjRenaming) (v : Val) :
    renameVal ρ.symm (renameVal ρ v) = v := by
  cases v with
  | null | scalar => rfl
  | ptr o => simp [renameVal, ObjRenaming.symm, ρ.left_inv]

theorem renameVal_symm_cancel' (ρ : ObjRenaming) (v : Val) :
    renameVal ρ (renameVal ρ.symm v) = v := by
  cases v with
  | null | scalar => rfl
  | ptr o => simp [renameVal, ObjRenaming.symm, ρ.right_inv]

theorem CoreVal.rename_id (v : CoreVal) : v.rename ObjRenaming.id = v := by
  cases v <;> rfl

theorem CoreVal.rename_comp (ρ₂ ρ₁ : ObjRenaming) (v : CoreVal) :
    (v.rename ρ₁).rename ρ₂ = v.rename (ρ₂.comp ρ₁) := by
  cases v <;> rfl

theorem CoreVal.rename_symm_cancel (ρ : ObjRenaming) (v : CoreVal) :
    (v.rename ρ).rename ρ.symm = v := by
  cases v with
  | null | scalar _ | weak _ => rfl
  | ptr o => simp [CoreVal.rename, ObjRenaming.symm, ρ.left_inv]

theorem CoreVal.rename_scalar (ρ : ObjRenaming) (n : Int) :
    (CoreVal.scalar n).rename ρ = CoreVal.scalar n :=
  rfl

theorem CoreVal.toHeapVal_rename (ρ : ObjRenaming) (v : CoreVal) :
    (v.rename ρ).toHeapVal = renameVal ρ v.toHeapVal := by
  cases v <;> rfl

theorem valToCoreVal_rename (ρ : ObjRenaming) (hv : Val) :
    valToCoreVal (renameVal ρ hv) = (valToCoreVal hv).rename ρ := by
  cases hv <;> rfl

theorem evalOperand_rename {ρ : ObjRenaming} {regs₁ regs₂ : RegId → Option CoreVal}
    (hregs : ∀ r, (regs₁ r).map (CoreVal.rename ρ) = regs₂ r) (op : Operand) :
    (evalOperand regs₁ op).map (CoreVal.rename ρ) = evalOperand regs₂ op := by
  cases op with
  | reg r => exact hregs r
  | constNull | constScalar _ => rfl

theorem evalOperands_rename {ρ : ObjRenaming} {regs₁ regs₂ : RegId → Option CoreVal}
    (hregs : ∀ r, (regs₁ r).map (CoreVal.rename ρ) = regs₂ r) :
    ∀ args, (evalOperands regs₁ args).map (List.map (CoreVal.rename ρ)) = evalOperands regs₂ args
  | [] => rfl
  | a :: rest => by
    unfold evalOperands
    rw [← evalOperand_rename hregs a, ← evalOperands_rename hregs rest]
    cases evalOperand regs₁ a <;> cases evalOperands regs₁ rest <;> rfl

theorem setReg_rename {ρ : ObjRenaming} {regs₁ regs₂ : RegId → Option CoreVal}
    (hregs : ∀ r, (regs₁ r).map (CoreVal.rename ρ) = regs₂ r) (d : RegId) (v : CoreVal) :
    ∀ r, (setReg regs₁ d v r).map (CoreVal.rename ρ) = setReg regs₂ d (v.rename ρ) r := by
  intro r
  unfold setReg
  by_cases hrd : r = d
  · subst hrd; simp
  · simp [hrd, hregs r]

private theorem bindBranchParams_rename (ρ : ObjRenaming) :
    ∀ (bps : List BlockParam) (vals : List CoreVal)
      (regs₁ regs₂ : RegId → Option CoreVal) (m : RegId → Nat),
      (∀ r, (regs₁ r).map (CoreVal.rename ρ) = regs₂ r) →
      (bindBranchParams bps vals regs₁ m).2 =
        (bindBranchParams bps (vals.map (CoreVal.rename ρ)) regs₂ m).2 ∧
      ∀ r, ((bindBranchParams bps vals regs₁ m).1 r).map (CoreVal.rename ρ) =
        (bindBranchParams bps (vals.map (CoreVal.rename ρ)) regs₂ m).1 r
  | [], _, _, _, _, hregs => ⟨rfl, hregs⟩
  | _ :: _, [], _, _, _, hregs => ⟨rfl, hregs⟩
  | bp :: bps, v :: vs, regs₁, regs₂, m, hregs => by
    unfold bindBranchParams
    exact bindBranchParams_rename ρ bps vs (setReg regs₁ bp.reg v) (setReg regs₂ bp.reg (v.rename ρ))
      _ (setReg_rename hregs bp.reg v)

theorem applyBranchArgs_rename {ρ : ObjRenaming} {fn : CoreFunction}
    {regs₁ regs₂ : RegId → Option CoreVal} {m : RegId → Nat}
    {bps : List BlockParam} {args : List Operand} {regs₁' : RegId → Option CoreVal} {m' : RegId → Nat}
    (hregs : ∀ r, (regs₁ r).map (CoreVal.rename ρ) = regs₂ r)
    (happly : applyBranchArgs fn regs₁ m bps args = some (regs₁', m')) :
    ∃ regs₂',
      applyBranchArgs fn regs₂ m bps args = some (regs₂', m') ∧
      ∀ r, (regs₁' r).map (CoreVal.rename ρ) = regs₂' r := by
  unfold applyBranchArgs at happly ⊢
  by_cases hlen : bps.length != args.length
  · simp [hlen] at happly
  · simp only [hlen, Bool.false_eq_true, ite_false] at happly ⊢
    cases hev : evalOperands regs₁ args with
    | none => simp [hev] at happly
    | some vals =>
      simp only [hev, Option.some.injEq] at happly
      have hev2 : evalOperands regs₂ args = some (vals.map (CoreVal.rename ρ)) := by
        rw [← evalOperands_rename hregs args, hev]; rfl
      rw [hev2]
      have ⟨hm, hr⟩ := bindBranchParams_rename ρ bps vals regs₁ regs₂
        (consumeBranchMults fn bps args m) hregs
      have hfst : (bindBranchParams bps vals regs₁ (consumeBranchMults fn bps args m)).1 = regs₁' :=
        congrArg Prod.fst happly
      have hsnd : (bindBranchParams bps vals regs₁ (consumeBranchMults fn bps args m)).2 = m' :=
        congrArg Prod.snd happly
      refine ⟨(bindBranchParams bps (vals.map (CoreVal.rename ρ)) regs₂
        (consumeBranchMults fn bps args m)).1, ?_, fun r => hfst ▸ hr r⟩
      exact congrArg some (Prod.ext rfl (hm.symm.trans hsnd))

/-- Reachable-heap observational isomorphism modulo `ObjRenaming` `ρ` (generalizing `ReachObsEquiv`,
    which is recovered exactly at `ρ = ObjRenaming.id`). -/
structure ReachObsIso (TG : TypeGraph) (ρ : ObjRenaming) (σ₁ σ₂ : SafeState) : Prop where
  roots_iso : ∀ o, σ₁.roots o = σ₂.roots (ρ.fwd o)
  reach_iso : ∀ o, SafeState.Reach_heap TG σ₁ o ↔ SafeState.Reach_heap TG σ₂ (ρ.fwd o)
  reach_obs_iso : ∀ o, SafeState.Reach_heap TG σ₁ o →
    ∀ r₁ r₂, σ₁.heap o = some r₁ → σ₂.heap (ρ.fwd o) = some r₂ →
      r₁.ty = r₂.ty ∧ r₁.immortal = r₂.immortal ∧
      (∀ s, (r₁.slots s).map (renameVal ρ) = r₂.slots s) ∧
      r₁.hasWeak = r₂.hasWeak

theorem ReachObsIso.refl (TG : TypeGraph) (σ : SafeState) :
    ReachObsIso TG ObjRenaming.id σ σ where
  roots_iso := fun _ => rfl
  reach_iso := fun _ => Iff.rfl
  reach_obs_iso := fun _ _ r₁ r₂ h1 h2 => by
    dsimp only [ObjRenaming.id] at h2
    rw [h1] at h2; cases h2
    refine ⟨rfl, rfl, fun s => ?_, rfl⟩
    cases r₁.slots s with
    | none => rfl
    | some v => simp [renameVal_id]

theorem ReachObsIso.symm {TG : TypeGraph} {ρ : ObjRenaming} {σ₁ σ₂ : SafeState}
    (h : ReachObsIso TG ρ σ₁ σ₂) : ReachObsIso TG ρ.symm σ₂ σ₁ where
  roots_iso := fun o₂ => by
    have := h.roots_iso (ρ.bwd o₂)
    simpa [ObjRenaming.symm, ρ.right_inv] using this.symm
  reach_iso := fun o₂ => by
    have := h.reach_iso (ρ.bwd o₂)
    simpa [ObjRenaming.symm, ρ.right_inv] using this.symm
  reach_obs_iso := fun o₂ hr₂ r₂ r₁ h2 h1 => by
    have hr₁ : SafeState.Reach_heap TG σ₁ (ρ.bwd o₂) :=
      (h.reach_iso (ρ.bwd o₂)).mpr (by simpa [ρ.right_inv] using hr₂)
    have h2' : σ₂.heap (ρ.fwd (ρ.bwd o₂)) = some r₂ := by simpa [ρ.right_inv] using h2
    have ⟨hty, himm, hsl, hhw⟩ := h.reach_obs_iso (ρ.bwd o₂) hr₁ r₁ r₂ h1 h2'
    refine ⟨hty.symm, himm.symm, fun s => ?_, hhw.symm⟩
    rw [← hsl s]
    cases r₁.slots s with
    | none => rfl
    | some v => simp [renameVal_symm_cancel]

theorem ReachObsIso.trans {TG : TypeGraph} {ρ₁ ρ₂ : ObjRenaming} {σ₁ σ₂ σ₃ : SafeState}
    (h12 : ReachObsIso TG ρ₁ σ₁ σ₂) (h23 : ReachObsIso TG ρ₂ σ₂ σ₃) :
    ReachObsIso TG (ρ₂.comp ρ₁) σ₁ σ₃ where
  roots_iso := fun o => (h12.roots_iso o).trans (h23.roots_iso (ρ₁.fwd o))
  reach_iso := fun o => (h12.reach_iso o).trans (h23.reach_iso (ρ₁.fwd o))
  reach_obs_iso := fun o hr₁ r₁ r₃ h1 h3 => by
    have hr₂ : SafeState.Reach_heap TG σ₂ (ρ₁.fwd o) := (h12.reach_iso o).mp hr₁
    have hsome₂ : (σ₂.heap (ρ₁.fwd o)).isSome := (σ₂.heap_dom _).mpr hr₂.1
    cases h2 : σ₂.heap (ρ₁.fwd o) with
    | none => simp [h2] at hsome₂
    | some r₂ =>
      have ⟨hty1, himm1, hsl1, hhw1⟩ := h12.reach_obs_iso o hr₁ r₁ r₂ h1 h2
      have ⟨hty2, himm2, hsl2, hhw2⟩ := h23.reach_obs_iso (ρ₁.fwd o) hr₂ r₂ r₃ h2 h3
      refine ⟨hty1.trans hty2, himm1.trans himm2, fun s => ?_, hhw1.trans hhw2⟩
      rw [← hsl2 s, ← hsl1 s]
      cases r₁.slots s with
      | none => rfl
      | some v => simp [renameVal_comp]

theorem ReachObsEquiv.toReachObsIso {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : ReachObsEquiv TG σ₁ σ₂) : ReachObsIso TG ObjRenaming.id σ₁ σ₂ where
  roots_iso := fun o => by simp [ObjRenaming.id, h.roots_eq]
  reach_iso := fun o => h.reach_iff o
  reach_obs_iso := fun o hr r₁ r₂ h1 h2 => by
    have ⟨hty, himm, hsl, hhw⟩ := h.reach_obs o hr r₁ r₂ h1 h2
    refine ⟨hty, himm, fun s => ?_, hhw⟩
    rw [hsl]
    cases r₂.slots s with
    | none => rfl
    | some v => simp [renameVal_id]

theorem ReachObsIso.toReachObsEquiv_of_id {TG : TypeGraph} {σ₁ σ₂ : SafeState}
    (h : ReachObsIso TG ObjRenaming.id σ₁ σ₂) : ReachObsEquiv TG σ₁ σ₂ where
  roots_eq := funext h.roots_iso
  reach_iff := h.reach_iso
  reach_obs := fun o hr r₁ r₂ h1 h2 => by
    have ⟨hty, himm, hsl, hhw⟩ := h.reach_obs_iso o hr r₁ r₂ h1 h2
    refine ⟨hty, himm, ?_, hhw⟩
    funext s
    have hs := hsl s
    cases hvs : r₁.slots s with
    | none => rw [hvs] at hs; exact hs
    | some v => rw [hvs] at hs; simpa [renameVal_id] using hs

/-- Equivalence characterization: `ReachObsIso` at `ObjRenaming.id` is identical to `ReachObsEquiv`. -/
theorem reachObsIso_id_iff {TG : TypeGraph} {σ₁ σ₂ : SafeState} :
    ReachObsIso TG ObjRenaming.id σ₁ σ₂ ↔ ReachObsEquiv TG σ₁ σ₂ :=
  ⟨ReachObsIso.toReachObsEquiv_of_id, ReachObsEquiv.toReachObsIso⟩

/-- Left-composition of `ReachObsIso` with a same-ID `ReachObsEquiv` (keeps exact renaming `ρ`). -/
theorem ReachObsIso.of_left_equiv {TG : TypeGraph} {ρ : ObjRenaming} {σ₀ σ₁ σ₂ : SafeState}
    (h01 : ReachObsEquiv TG σ₀ σ₁) (h12 : ReachObsIso TG ρ σ₁ σ₂) :
    ReachObsIso TG ρ σ₀ σ₂ where
  roots_iso := fun o => by rw [h01.roots_eq]; exact h12.roots_iso o
  reach_iso := fun o => (h01.reach_iff o).trans (h12.reach_iso o)
  reach_obs_iso := fun o hr0 r₀ r₂ h0 h2 => by
    have hr1 := (h01.reach_iff o).mp hr0
    have hsome1 : (σ₁.heap o).isSome := (σ₁.heap_dom o).mpr hr1.1
    cases h1 : σ₁.heap o with
    | none => simp [h1] at hsome1
    | some r₁ =>
      have ⟨hty0, himm0, hsl0, hhw0⟩ := h01.reach_obs o hr0 r₀ r₁ h0 h1
      have ⟨hty1, himm1, hsl1, hhw1⟩ := h12.reach_obs_iso o hr1 r₁ r₂ h1 h2
      exact ⟨hty0.trans hty1, himm0.trans himm1, fun s => hsl0 ▸ hsl1 s, hhw0.trans hhw1⟩

/-- Right-composition of `ReachObsIso` with a same-ID `ReachObsEquiv` (keeps exact renaming `ρ`). -/
theorem ReachObsIso.of_right_equiv {TG : TypeGraph} {ρ : ObjRenaming} {σ₁ σ₂ σ₃ : SafeState}
    (h12 : ReachObsIso TG ρ σ₁ σ₂) (h23 : ReachObsEquiv TG σ₂ σ₃) :
    ReachObsIso TG ρ σ₁ σ₃ where
  roots_iso := fun o => by rw [h12.roots_iso o, h23.roots_eq]
  reach_iso := fun o => (h12.reach_iso o).trans (h23.reach_iff (ρ.fwd o))
  reach_obs_iso := fun o hr1 r₁ r₃ h1 h3 => by
    have hr2 := (h12.reach_iso o).mp hr1
    have hsome2 : (σ₂.heap (ρ.fwd o)).isSome := (σ₂.heap_dom _).mpr hr2.1
    cases h2 : σ₂.heap (ρ.fwd o) with
    | none => simp [h2] at hsome2
    | some r₂ =>
      have ⟨hty1, himm1, hsl1, hhw1⟩ := h12.reach_obs_iso o hr1 r₁ r₂ h1 h2
      have ⟨hty2, himm2, hsl2, hhw2⟩ := h23.reach_obs (ρ.fwd o) hr2 r₂ r₃ h2 h3
      exact ⟨hty1.trans hty2, himm1.trans himm2, fun s => (hsl1 s).trans (congrFun hsl2 s), hhw1.trans hhw2⟩

/-- `MinorGC` and `MajorGC` stutter silently on either side under `ReachObsIso` (keeping `ρ`). -/
theorem minorGC_reachObsIso_left {TG : TypeGraph} (U : SurvivorOperator TG) {ρ : ObjRenaming}
    {σ₁ σ₂ : SafeState} (hwf₁ : WF TG σ₁) (h : ReachObsIso TG ρ σ₁ σ₂) :
    ReachObsIso TG ρ (minorGC TG U σ₁).1 σ₂ :=
  ReachObsIso.of_left_equiv (minorGC_reachObsEquiv U hwf₁).symm h

theorem minorGC_reachObsIso_right {TG : TypeGraph} (U : SurvivorOperator TG) {ρ : ObjRenaming}
    {σ₁ σ₂ : SafeState} (hwf₂ : WF TG σ₂) (h : ReachObsIso TG ρ σ₁ σ₂) :
    ReachObsIso TG ρ σ₁ (minorGC TG U σ₂).1 :=
  ReachObsIso.of_right_equiv h (minorGC_reachObsEquiv U hwf₂)

theorem majorGC_reachObsIso_left {TG : TypeGraph} (U : SurvivorOperator TG) {ρ : ObjRenaming}
    {σ₁ σ₂ : SafeState} (hwf₁ : WF TG σ₁) (h : ReachObsIso TG ρ σ₁ σ₂) :
    ReachObsIso TG ρ (majorGC TG U σ₁).1 σ₂ :=
  ReachObsIso.of_left_equiv (majorGC_reachObsEquiv U hwf₁).symm h

theorem majorGC_reachObsIso_right {TG : TypeGraph} (U : SurvivorOperator TG) {ρ : ObjRenaming}
    {σ₁ σ₂ : SafeState} (hwf₂ : WF TG σ₂) (h : ReachObsIso TG ρ σ₁ σ₂) :
    ReachObsIso TG ρ σ₁ (majorGC TG U σ₂).1 :=
  ReachObsIso.of_right_equiv h (majorGC_reachObsEquiv U hwf₂)

/-- Reachable outgoing edges correspond bijectively under `renameEdge ρ`. -/
theorem ReachObsIso.reach_edges_iff {TG : TypeGraph} {ρ : ObjRenaming} {σ₁ σ₂ : SafeState}
    (h : ReachObsIso TG ρ σ₁ σ₂) {e : Edge ObjId SlotId}
    (hsrc : SafeState.Reach_heap TG σ₁ e.src) :
    e ∈ (σ₁.G_heap TG).edges ↔ renameEdge ρ e ∈ (σ₂.G_heap TG).edges := by
  have hsrc2 : SafeState.Reach_heap TG σ₂ (ρ.fwd e.src) := (h.reach_iso e.src).mp hsrc
  have hsome1 : (σ₁.heap e.src).isSome := (σ₁.heap_dom e.src).mpr hsrc.1
  have hsome2 : (σ₂.heap (ρ.fwd e.src)).isSome := (σ₂.heap_dom _).mpr hsrc2.1
  cases hr1 : σ₁.heap e.src with
  | none => simp [hr1] at hsome1
  | some r₁ =>
    cases hr2 : σ₂.heap (ρ.fwd e.src) with
    | none => simp [hr2] at hsome2
    | some r₂ =>
      have ⟨hty, _, hsl, _⟩ := h.reach_obs_iso e.src hsrc r₁ r₂ hr1 hr2
      constructor
      · intro he1
        have hdst1 : SafeState.Reach_heap TG σ₁ e.dst := by
          obtain ⟨_, r0, hr0, hwalk⟩ := hsrc
          exact ⟨((σ₁.G_heap TG).edges_valid e he1).2, r0, hr0, hwalk.trans (Reach.single ⟨e, he1, rfl, rfl⟩)⟩
        have hdst2_live : ρ.fwd e.dst ∈ σ₂.liveIds := ((h.reach_iso e.dst).mp hdst1).1
        obtain ⟨r1', hr1', hs, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he1
        rw [hr1] at hr1'; cases hr1'
        have hval2 : r₂.slots e.slot = some (.ptr (ρ.fwd e.dst)) := by
          rw [← hsl e.slot, hval]; rfl
        exact SafeState.mem_heapEdges_iff.mpr ⟨r₂, hr2, hty ▸ hs, hval2, hdst2_live⟩
      · intro he2
        have hdst2 : SafeState.Reach_heap TG σ₂ (ρ.fwd e.dst) := by
          obtain ⟨_, r0, hr0, hwalk⟩ := hsrc2
          exact ⟨((σ₂.G_heap TG).edges_valid _ he2).2, r0, hr0, hwalk.trans (Reach.single ⟨renameEdge ρ e, he2, rfl, rfl⟩)⟩
        have hdst1_live : e.dst ∈ σ₁.liveIds := ((h.reach_iso e.dst).mpr hdst2).1
        obtain ⟨r2', hr2', hs, hval2, _⟩ := SafeState.mem_heapEdges_iff.mp he2
        simp only [renameEdge] at hr2' hs hval2
        rw [hr2] at hr2'; cases hr2'
        have hval1 : r₁.slots e.slot = some (.ptr e.dst) := by
          have hs_eq := hsl e.slot
          rw [hval2] at hs_eq
          cases h1s : r₁.slots e.slot with
          | none => simp [h1s] at hs_eq
          | some v1 =>
            rw [h1s] at hs_eq
            cases v1 with
            | null | scalar => simp [renameVal] at hs_eq
            | ptr v1o =>
              simp only [Option.map_some, renameVal, Option.some.injEq, Val.ptr.injEq] at hs_eq
              have heqo : v1o = e.dst := ρ.fwd_injective hs_eq
              subst heqo; rfl
        exact SafeState.mem_heapEdges_iff.mpr ⟨r₁, hr1, hty.symm ▸ hs, hval1, hdst1_live⟩

/-- Extending `ρ` on any pair of fresh (non-live) IDs `(o₁, o₂)` preserves `ReachObsIso` on
    existing states `(σ₁, σ₂)` before allocation! -/
theorem ReachObsIso.extendFresh_of_fresh {TG : TypeGraph} {ρ : ObjRenaming} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂) (h : ReachObsIso TG ρ σ₁ σ₂)
    {o₁ o₂ : ObjId} (hf1 : o₁ ∉ σ₁.liveIds) (hf2 : o₂ ∉ σ₂.liveIds) :
    ReachObsIso TG (ρ.extendFresh o₁ o₂) σ₁ σ₂ := by
  have hroot0_1 : σ₁.roots o₁ = 0 := by
    cases hr : σ₁.roots o₁ with
    | zero => rfl
    | succ k => exact False.elim (hf1 (hwf₁.i3_root_closure o₁ (by omega)))
  have hroot0_2 : σ₂.roots o₂ = 0 := by
    cases hr : σ₂.roots o₂ with
    | zero => rfl
    | succ k => exact False.elim (hf2 (hwf₂.i3_root_closure o₂ (by omega)))
  have hfix_reach : ∀ x, SafeState.Reach_heap TG σ₁ x → (ρ.extendFresh o₁ o₂).fwd x = ρ.fwd x := by
    intro x hx
    apply ρ.extendFresh_apply_other
    · intro heq; subst heq; exact hf1 hx.1
    · intro heq; exact hf2 (heq ▸ ((h.reach_iso x).mp hx).1)
  refine {
    roots_iso := fun x => by
      by_cases hx1 : x = o₁
      · subst hx1; rw [ρ.extendFresh_apply_fresh, hroot0_1, hroot0_2]
      · by_cases hx2 : ρ.fwd x = o₂
        · have h1 : σ₁.roots x = 0 := by rw [h.roots_iso x, hx2, hroot0_2]
          have h2 : (ρ.extendFresh o₁ o₂).fwd x = ρ.fwd o₁ := by
            simp [ObjRenaming.extendFresh, ObjRenaming.comp, ObjRenaming.swap, hx2]
          rw [h1, h2, ← h.roots_iso o₁, hroot0_1]
        · rw [ρ.extendFresh_apply_other hx1 hx2]; exact h.roots_iso x
    reach_iso := fun x => by
      by_cases hx1 : x = o₁
      · subst hx1; rw [ρ.extendFresh_apply_fresh]
        exact ⟨fun hr => False.elim (hf1 hr.1), fun hr => False.elim (hf2 hr.1)⟩
      · by_cases hx2 : ρ.fwd x = o₂
        · have h2 : (ρ.extendFresh o₁ o₂).fwd x = ρ.fwd o₁ := by
            simp [ObjRenaming.extendFresh, ObjRenaming.comp, ObjRenaming.swap, hx2]
          rw [h2]
          constructor
          · intro hrx; exact False.elim (hf2 (hx2 ▸ ((h.reach_iso x).mp hrx).1))
          · intro hro; exact False.elim (hf1 (((h.reach_iso o₁).mpr hro).1))
        · rw [ρ.extendFresh_apply_other hx1 hx2]; exact h.reach_iso x
    reach_obs_iso := fun x hx r₁ r₂ h1 h2 => by
      have hfx := hfix_reach x hx
      rw [hfx] at h2
      have ⟨hty, himm, hsl, hhw⟩ := h.reach_obs_iso x hx r₁ r₂ h1 h2
      refine ⟨hty, himm, fun s => ?_, hhw⟩
      rw [← hsl s]
      cases hvs : r₁.slots s with
      | none => rfl
      | some v =>
        cases v with
        | null | scalar => rfl
        | ptr w =>
          have hs_mem : s ∈ TG.strongSlots r₁.ty := (hwf₁.slots_dom x r₁ h1 s).mp (by simp [hvs])
          have hw_live : w ∈ σ₁.liveIds := hwf₁.i3_heap_closure x r₁ s w h1 hs_mem hvs
          have he_mem : (⟨x, s, w⟩ : Edge ObjId SlotId) ∈ (σ₁.G_heap TG).edges :=
            SafeState.mem_heapEdges_iff.mpr ⟨r₁, h1, hs_mem, hvs, hw_live⟩
          have hw_reach : SafeState.Reach_heap TG σ₁ w := by
            obtain ⟨_, r0, hr0, hwalk⟩ := hx
            exact ⟨hw_live, r0, hr0, hwalk.trans (Reach.single ⟨⟨x, s, w⟩, he_mem, rfl, rfl⟩)⟩
          simp [renameVal, hfix_reach w hw_reach]
  }

/-- **`execAlloc` Under Arbitrary Fresh-Object Identity Renaming (`o₁ ≠ o₂` Permitted!)**:
    Allocating ANY fresh `o₁ ∉ σ₁.liveIds` on the left and ANY fresh `o₂ ∉ σ₂.liveIds` on the
    right (including when asynchronous GC freed `o₂` and the allocator immediately reuses `o₂`!)
    preserves `ReachObsIso` under the extended bijection `ρ.extendFresh o₁ o₂`! -/
theorem execAlloc_reachObsIso {TG : TypeGraph} {ρ : ObjRenaming} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂) (h : ReachObsIso TG ρ σ₁ σ₂)
    {o₁ o₂ : ObjId} (hf1 : o₁ ∉ σ₁.liveIds) (hf2 : o₂ ∉ σ₂.liveIds) (t : TypeId) :
    ReachObsIso TG (ρ.extendFresh o₁ o₂)
      (execAlloc TG σ₁ o₁ hf1 t) (execAlloc TG σ₂ o₂ hf2 t) := by
  have h' := h.extendFresh_of_fresh hwf₁ hwf₂ hf1 hf2
  have hmap : (ρ.extendFresh o₁ o₂).fwd o₁ = o₂ := ρ.extendFresh_apply_fresh o₁ o₂
  have hE : ∀ (σ : SafeState) (hwf : WF TG σ) {o : ObjId} (hf : o ∉ σ.liveIds) (e : Edge ObjId SlotId),
      e ∈ ((execAlloc TG σ o hf t).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
    intro σ hwf o hf e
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
  have hreach_char : ∀ (σ : SafeState) (hwf : WF TG σ) {o : ObjId} (hf : o ∉ σ.liveIds) (x : ObjId),
      SafeState.Reach_heap TG (execAlloc TG σ o hf t) x ↔ x = o ∨ SafeState.Reach_heap TG σ x := by
    intro σ hwf o hf x
    constructor
    · rintro ⟨_, r0, hr0, hwalk⟩
      have hwalk0 : Reach (σ.G_heap TG) r0 x := hwalk.mono fun e he => (hE σ hwf hf e).mp he
      by_cases hr0o : r0 = o
      · subst hr0o
        cases hwalk0 with
        | refl => exact Or.inl rfl
        | step hadj _ => exact False.elim (hf hadj.src_mem)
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
    · rintro (rfl | ⟨hx_live, r0, hr0, hwalk⟩)
      · refine ⟨List.mem_cons_self .., x, ?_, Reach.refl x⟩
        unfold SafeState.rootSupp; simp [execAlloc]
      · refine ⟨List.mem_cons_of_mem o hx_live, r0, ?_, hwalk.mono fun e he => (hE σ hwf hf e).mpr he⟩
        unfold SafeState.rootSupp at hr0 ⊢
        by_cases hr0o : r0 = o
        · subst hr0o; simp [execAlloc]
        · simpa [execAlloc, hr0o] using hr0
  refine {
    roots_iso := fun x => by
      simp only [execAlloc]
      by_cases hx : x = o₁
      · subst hx
        simp only [ite_true, hmap]
        have hr := h'.roots_iso x
        rw [hmap] at hr
        exact congrArg Nat.succ hr
      · have hx2 : (ρ.extendFresh o₁ o₂).fwd x ≠ o₂ := fun heq =>
          hx ((ρ.extendFresh o₁ o₂).fwd_injective (heq.trans hmap.symm))
        simp only [hx, hx2, ite_false]
        exact h'.roots_iso x
    reach_iso := fun x => by
      rw [hreach_char σ₁ hwf₁ hf1 x, hreach_char σ₂ hwf₂ hf2 ((ρ.extendFresh o₁ o₂).fwd x), h'.reach_iso x]
      constructor
      · rintro (rfl | hr)
        · exact Or.inl hmap
        · exact Or.inr hr
      · rintro (heq | hr)
        · exact Or.inl ((ρ.extendFresh o₁ o₂).fwd_injective (heq.trans hmap.symm))
        · exact Or.inr hr
    reach_obs_iso := fun x hx r₁ r₂ h1 h2 => by
      simp only [execAlloc] at h1 h2
      by_cases hxo : x = o₁
      · subst hxo
        simp only [ite_true, hmap] at h1 h2
        cases h1; cases h2
        refine ⟨rfl, rfl, fun s => ?_, rfl⟩
        by_cases hs : s ∈ TG.strongSlots t <;> simp [hs, renameVal]
      · have hxo2 : (ρ.extendFresh o₁ o₂).fwd x ≠ o₂ := fun heq =>
          hxo ((ρ.extendFresh o₁ o₂).fwd_injective (heq.trans hmap.symm))
        simp only [hxo, hxo2, ite_false] at h1 h2
        rcases (hreach_char σ₁ hwf₁ hf1 x).mp hx with rfl | hx1
        · exact absurd rfl hxo
        · exact h'.reach_obs_iso x hx1 r₁ r₂ h1 h2
  }

/-- `execAddRoot` on `o` / `ρ.fwd o` preserves `ReachObsIso`. -/
theorem execAddRoot_reachObsIso {TG : TypeGraph} {ρ : ObjRenaming} {σ₁ σ₂ : SafeState}
    (h : ReachObsIso TG ρ σ₁ σ₂) {o : ObjId} (ho : SafeState.Reach_heap TG σ₁ o) :
    ReachObsIso TG ρ (execAddRoot σ₁ o) (execAddRoot σ₂ (ρ.fwd o)) := by
  have haux : ∀ (σ : SafeState) (x0 : ObjId) (hx0 : SafeState.Reach_heap TG σ x0),
      (execAddRoot σ x0).roots = (σ.incRoot x0).roots ∧
      (∀ x, SafeState.Reach_heap TG (execAddRoot σ x0) x ↔ SafeState.Reach_heap TG σ x) ∧
      (∀ x r', (execAddRoot σ x0).heap x = some r' →
        ∃ r, σ.heap x = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧
          r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak) := by
    intro σ x0 hx0
    have hE : ∀ e, e ∈ ((execAddRoot σ x0).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
      intro e; unfold execAddRoot; dsimp only
      cases σ.heap x0 with
      | none => exact Iff.rfl
      | some ro =>
        dsimp only; cases ro.immortal with
        | true => exact Iff.rfl
        | false => exact SafeState.setRc_G_heap_edges TG (σ.incRoot x0) x0 (ro.rc + 1) e
    have hlive : (execAddRoot σ x0).liveIds = σ.liveIds := by
      unfold execAddRoot; dsimp only
      cases σ.heap x0 with
      | none => rfl
      | some ro => dsimp only; cases ro.immortal <;> rfl
    have hrt : (execAddRoot σ x0).roots = (σ.incRoot x0).roots := by
      unfold execAddRoot; dsimp only
      cases σ.heap x0 with
      | none => rfl
      | some ro => dsimp only; cases ro.immortal <;> rfl
    refine ⟨hrt, fun x => ?_, fun x r' hr' => ?_⟩
    · constructor
      · rintro ⟨hx, r0, hr0, hwalk⟩
        have hwalk0 : Reach (σ.G_heap TG) r0 x := hwalk.mono fun e he => (hE e).mp he
        have hx' : x ∈ σ.liveIds := hlive ▸ hx
        unfold SafeState.rootSupp at hr0; rw [hrt] at hr0
        by_cases hro : r0 = x0
        · subst hro
          obtain ⟨_, r1, hr1, hwalk1⟩ := hx0
          exact ⟨hx', r1, hr1, hwalk1.trans hwalk0⟩
        · exact ⟨hx', r0, by simpa [SafeState.rootSupp, SafeState.incRoot, hro] using hr0, hwalk0⟩
      · rintro ⟨hx, r0, hr0, hwalk⟩
        have hx' : x ∈ (execAddRoot σ x0).liveIds := hlive.symm ▸ hx
        refine ⟨hx', r0, ?_, hwalk.mono fun e he => (hE e).mpr he⟩
        unfold SafeState.rootSupp at hr0 ⊢; rw [hrt]
        by_cases hro : r0 = x0
        · subst hro; simp [SafeState.incRoot]
        · simpa [SafeState.incRoot, hro] using hr0
    · unfold execAddRoot at hr'; dsimp only at hr'
      cases hro : σ.heap x0 with
      | none => rw [hro] at hr'; exact ⟨r', hr', rfl, rfl, rfl, rfl⟩
      | some ro =>
        rw [hro] at hr'
        cases himm : ro.immortal with
        | true => simp only [himm, ite_true] at hr'; exact ⟨r', hr', rfl, rfl, rfl, rfl⟩
        | false =>
          simp only [himm, Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj, SafeState.incRoot] at hr'
          by_cases hxx : x = x0
          · subst hxx; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr'
            subst hr'; exact ⟨ro, hro, rfl, rfl, rfl, rfl⟩
          · simp only [hxx, ite_false] at hr'; exact ⟨r', hr', rfl, rfl, rfl, rfl⟩
  obtain ⟨hrt1, hreach1, hheap1⟩ := haux σ₁ o ho
  obtain ⟨hrt2, hreach2, hheap2⟩ := haux σ₂ (ρ.fwd o) ((h.reach_iso o).mp ho)
  refine {
    roots_iso := fun x => by
      rw [hrt1, hrt2]; simp only [SafeState.incRoot]
      by_cases hxo : x = o
      · subst hxo; simp [h.roots_iso x]
      · have hxo2 : ρ.fwd x ≠ ρ.fwd o := fun heq => hxo (ρ.fwd_injective heq)
        simp [hxo, hxo2, h.roots_iso x]
    reach_iso := fun x => by rw [hreach1 x, hreach2 (ρ.fwd x), h.reach_iso x]
    reach_obs_iso := fun x hx r₁' r₂' h1' h2' => by
      obtain ⟨r₁, hr₁, hty1, himm1, hsl1, hhw1⟩ := hheap1 x r₁' h1'
      obtain ⟨r₂, hr₂, hty2, himm2, hsl2, hhw2⟩ := hheap2 (ρ.fwd x) r₂' h2'
      have ⟨hty, himm, hsl, hhw⟩ := h.reach_obs_iso x ((hreach1 x).mp hx) r₁ r₂ hr₁ hr₂
      exact ⟨hty1.trans (hty.trans hty2.symm), himm1.trans (himm.trans himm2.symm),
        fun s => by rw [hsl1, hsl2]; exact hsl s, hhw1.trans (hhw.trans hhw2.symm)⟩
  }

/-- `decRoot` on `o` / `ρ.fwd o` preserves `ReachObsIso`. -/
theorem decRoot_reachObsIso {TG : TypeGraph} {ρ : ObjRenaming} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂) (h : ReachObsIso TG ρ σ₁ σ₂) (o : ObjId) :
    ReachObsIso TG ρ (σ₁.decRoot o) (σ₂.decRoot (ρ.fwd o)) := by
  have hwalk_trans : ∀ {σa σb : SafeState} {ρ0 : ObjRenaming}, ReachObsIso TG ρ0 σa σb →
      ∀ a b, SafeState.Reach_heap TG σa a → Reach (σa.G_heap TG) a b →
        Reach (σb.G_heap TG) (ρ0.fwd a) (ρ0.fwd b) ∧ SafeState.Reach_heap TG σa b := by
    intro σa σb ρ0 hab a b ha hr
    induction hr with
    | refl => exact ⟨Reach.refl _, ha⟩
    | @step x y w hadj _ ih =>
      obtain ⟨e, he, rfl, rfl⟩ := hadj
      have he_b : renameEdge ρ0 e ∈ (σb.G_heap TG).edges := (hab.reach_edges_iff ha).mp he
      have hy_reach : SafeState.Reach_heap TG σa e.dst := by
        obtain ⟨_, r0, hr0, hwa⟩ := ha
        exact ⟨((σa.G_heap TG).edges_valid e he).2, r0, hr0, hwa.trans (Reach.single ⟨e, he, rfl, rfl⟩)⟩
      obtain ⟨hw_b, hwb_reach⟩ := ih hy_reach
      exact ⟨Reach.step ⟨renameEdge ρ0 e, he_b, rfl, rfl⟩ hw_b, hwb_reach⟩
  have hdec_le : ∀ (σ : SafeState) x0 r0, (σ.decRoot x0).rootSupp r0 → σ.rootSupp r0 := by
    intro σ x0 r0 hr0
    unfold SafeState.rootSupp at hr0 ⊢
    unfold SafeState.decRoot at hr0
    by_cases hrx : r0 = x0
    · subst hrx; simp only [ite_true] at hr0; omega
    · simp only [hrx, ite_false] at hr0; exact hr0
  have hroots_iso : ∀ x, (σ₁.decRoot o).roots x = (σ₂.decRoot (ρ.fwd o)).roots (ρ.fwd x) := by
    intro x; simp only [SafeState.decRoot]
    by_cases hxo : x = o
    · subst hxo; simp [h.roots_iso x]
    · have hxo2 : ρ.fwd x ≠ ρ.fwd o := fun heq => hxo (ρ.fwd_injective heq)
      simp [hxo, hxo2, h.roots_iso x]
  refine {
    roots_iso := hroots_iso
    reach_iso := fun x => by
      constructor
      · intro ⟨_, r0, hr0, hwalk⟩
        have hr0_1 : σ₁.rootSupp r0 := hdec_le σ₁ o r0 hr0
        have hr0_r : SafeState.Reach_heap TG σ₁ r0 := ⟨hwf₁.i3_root_closure r0 hr0_1, r0, hr0_1, Reach.refl r0⟩
        obtain ⟨hwalk2, hx1⟩ := hwalk_trans h r0 x hr0_r hwalk
        have hx2_live : ρ.fwd x ∈ σ₂.liveIds := ((h.reach_iso x).mp hx1).1
        have hr0_2 : (σ₂.decRoot (ρ.fwd o)).rootSupp (ρ.fwd r0) := by
          unfold SafeState.rootSupp at hr0 ⊢; rw [← hroots_iso r0]; exact hr0
        exact ⟨hx2_live, ρ.fwd r0, hr0_2, hwalk2⟩
      · intro ⟨_, r0, hr0, hwalk⟩
        have hr0_2 : σ₂.rootSupp r0 := hdec_le σ₂ (ρ.fwd o) r0 hr0
        have hr0_r : SafeState.Reach_heap TG σ₂ r0 := ⟨hwf₂.i3_root_closure r0 hr0_2, r0, hr0_2, Reach.refl r0⟩
        obtain ⟨hwalk1, hx2⟩ := hwalk_trans h.symm r0 (ρ.fwd x) hr0_r hwalk
        have hx2' : SafeState.Reach_heap TG σ₁ x := by
          have := (h.reach_iso x).mpr hx2; exact this
        have hr0_1 : (σ₁.decRoot o).rootSupp (ρ.bwd r0) := by
          unfold SafeState.rootSupp at hr0 ⊢
          have heq := hroots_iso (ρ.bwd r0)
          simp only [ρ.right_inv] at heq; rw [heq]; exact hr0
        have hwalk1' : Reach (σ₁.G_heap TG) (ρ.bwd r0) x := by
          simpa [ObjRenaming.symm, ρ.left_inv] using hwalk1
        exact ⟨hx2'.1, ρ.bwd r0, hr0_1, hwalk1'⟩
    reach_obs_iso := fun x ⟨hx, r0, hr0, hwalk⟩ r₁ r₂ h1 h2 =>
      h.reach_obs_iso x ⟨hx, r0, hdec_le σ₁ o r0 hr0, hwalk⟩ r₁ r₂ h1 h2
  }

/-- `execDropRoot` on `o` / `ρ.fwd o` preserves `ReachObsIso`. -/
theorem execDropRoot_reachObsIso {TG : TypeGraph} {ρ : ObjRenaming} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂) (h : ReachObsIso TG ρ σ₁ σ₂)
    {o : ObjId} (hroot : σ₁.roots o ≥ 1) :
    ReachObsIso TG ρ (execDropRoot TG σ₁ o) (execDropRoot TG σ₂ (ρ.fwd o)) := by
  have hdec := decRoot_reachObsIso hwf₁ hwf₂ h o
  have hroot2 : σ₂.roots (ρ.fwd o) ≥ 1 := h.roots_iso o ▸ hroot
  have hcas1 : ReachObsEquiv TG (σ₁.decRoot o) (execDropRoot TG σ₁ o) := by
    unfold execDropRoot; dsimp only
    by_cases ha : (σ₁.decRoot o).isArc o = true
    · simp only [ha, ite_true]
      exact cascadeRelease_reachObsEquiv (dropRoot_preRelease hwf₁.toStructural hroot ha)
    · simp only [ha, Bool.false_eq_true, ite_false]; exact ReachObsEquiv.refl TG _
  have hcas2 : ReachObsEquiv TG (σ₂.decRoot (ρ.fwd o)) (execDropRoot TG σ₂ (ρ.fwd o)) := by
    unfold execDropRoot; dsimp only
    by_cases ha : (σ₂.decRoot (ρ.fwd o)).isArc (ρ.fwd o) = true
    · simp only [ha, ite_true]
      exact cascadeRelease_reachObsEquiv (dropRoot_preRelease hwf₂.toStructural hroot2 ha)
    · simp only [ha, Bool.false_eq_true, ite_false]; exact ReachObsEquiv.refl TG _
  exact ReachObsIso.of_right_equiv (ReachObsIso.of_left_equiv hcas1.symm hdec) hcas2

/-- `execStoreMoveNullOrOOB` preserves `ReachObsIso`. -/
theorem execStoreMoveNullOrOOB_reachObsIso {TG : TypeGraph} {ρ : ObjRenaming} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂) (h : ReachObsIso TG ρ σ₁ σ₂)
    {y : Val} (hy_root : ∀ v, y = Val.ptr v → σ₁.roots v ≥ 1) :
    ReachObsIso TG ρ (execStoreMoveNullOrOOB TG σ₁ y) (execStoreMoveNullOrOOB TG σ₂ (renameVal ρ y)) := by
  unfold execStoreMoveNullOrOOB
  cases y with
  | null | scalar => exact h
  | ptr v => exact execDropRoot_reachObsIso hwf₁ hwf₂ h (hy_root v rfl)

/-- Transfer of `StoreTypeCompat` across `ReachObsIso`. -/
theorem storeTypeCompat_of_reachObsIso {TG : TypeGraph} {ρ : ObjRenaming} {σ₁ σ₂ : SafeState}
    (h : ReachObsIso TG ρ σ₁ σ₂) {u : ObjId} (hu : SafeState.Reach_heap TG σ₁ u)
    {y : Val} (hy : ∀ v, y = Val.ptr v → SafeState.Reach_heap TG σ₁ v)
    (hcompat₁ : StoreTypeCompat TG σ₁ u y) :
    StoreTypeCompat TG σ₂ (ρ.fwd u) (renameVal ρ y) := by
  intro ru2 v2 rv2 hu2 hyv hv2
  have hsome_u1 : (σ₁.heap u).isSome := (σ₁.heap_dom u).mpr hu.1
  cases hu1 : σ₁.heap u with
  | none => simp [hu1] at hsome_u1
  | some ru1 =>
    cases y with
    | null | scalar => simp [renameVal] at hyv
    | ptr v1 =>
      simp only [renameVal, Val.ptr.injEq] at hyv
      subst hyv
      have hv_reach : SafeState.Reach_heap TG σ₁ v1 := hy v1 rfl
      have hsome_v1 : (σ₁.heap v1).isSome := (σ₁.heap_dom v1).mpr hv_reach.1
      cases hv1 : σ₁.heap v1 with
      | none => simp [hv1] at hsome_v1
      | some rv1 =>
        have ⟨htyu, _, _, _⟩ := h.reach_obs_iso u hu ru1 ru2 hu1 hu2
        have ⟨htyv, _, _, _⟩ := h.reach_obs_iso v1 hv_reach rv1 rv2 hv1 hv2
        rw [← htyu, ← htyv]
        exact hcompat₁ ru1 v1 rv1 hu1 rfl hv1

/-- Unified micro-steps `μ_1 .. μ_3` preservation of `ReachObsIso` covering both `StoreCopy` and `StoreMove`. -/
private theorem store_micro13_reachObsIso {TG : TypeGraph} {ρ : ObjRenaming}
    {σ₁ σ₂ σ₁' σ₂' : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂) (h : ReachObsIso TG ρ σ₁ σ₂)
    {u : ObjId} {ru₁ : ObjRecord}
    (hu_reach : SafeState.Reach_heap TG σ₁ u) (hu1 : σ₁.heap u = some ru₁)
    {s : SlotId} (hslot : s ∈ TG.strongSlots ru₁.ty)
    {y : Val} (hy_reach : ∀ v, y = Val.ptr v → SafeState.Reach_heap TG σ₁ v)
    (h1_live : σ₁'.liveIds = σ₁.liveIds) (h2_live : σ₂'.liveIds = σ₂.liveIds)
    (h1_edges : ∀ e, e ∈ (σ₁'.G_heap TG).edges ↔ e ∈ (σ₁.G_heap TG).edges)
    (h2_edges : ∀ e, e ∈ (σ₂'.G_heap TG).edges ↔ e ∈ (σ₂.G_heap TG).edges)
    (h1_heap : ∀ x r', σ₁'.heap x = some r' → ∃ r, σ₁.heap x = some r ∧
      r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak)
    (h2_heap : ∀ x r', σ₂'.heap x = some r' → ∃ r, σ₂.heap x = some r ∧
      r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak)
    (hroots_iso : ∀ x, σ₁'.roots x = σ₂'.roots (ρ.fwd x))
    (hroots_le1 : ∀ r0, σ₁'.rootSupp r0 → σ₁.rootSupp r0) :
    ReachObsIso TG ρ (σ₁'.setSlot u s y) (σ₂'.setSlot (ρ.fwd u) s (renameVal ρ y)) := by
  have hu_reach2 : SafeState.Reach_heap TG σ₂ (ρ.fwd u) := (h.reach_iso u).mp hu_reach
  have hsome_u1' : (σ₁'.heap u).isSome := (σ₁'.heap_dom u).mpr (h1_live ▸ hu_reach.1)
  have hsome_u2 : (σ₂.heap (ρ.fwd u)).isSome := (σ₂.heap_dom _).mpr hu_reach2.1
  have hsome_u2' : (σ₂'.heap (ρ.fwd u)).isSome := (σ₂'.heap_dom _).mpr (h2_live ▸ hu_reach2.1)
  cases hu1' : σ₁'.heap u with
  | none => simp [hu1'] at hsome_u1'
  | some ru1' =>
    cases hu2 : σ₂.heap (ρ.fwd u) with
    | none => simp [hu2] at hsome_u2
    | some ru2 =>
      cases hu2' : σ₂'.heap (ρ.fwd u) with
      | none => simp [hu2'] at hsome_u2'
      | some ru2' =>
        obtain ⟨ru10, hru10, hty1', _, _, _⟩ := h1_heap u ru1' hu1'
        rw [hu1] at hru10; cases hru10
        obtain ⟨ru20, hru20, hty2', _, _, _⟩ := h2_heap (ρ.fwd u) ru2' hu2'
        rw [hu2] at hru20; cases hru20
        have ⟨htyu, _, _, _⟩ := h.reach_obs_iso u hu_reach ru₁ ru2 hu1 hu2
        have hslot1' : s ∈ TG.strongSlots ru1'.ty := hty1' ▸ hslot
        have hslot2' : s ∈ TG.strongSlots ru2'.ty := hty2' ▸ htyu ▸ hslot
        have hroots_le2 : ∀ r0, σ₂'.rootSupp r0 → σ₂.rootSupp r0 := by
          intro r0 hr0
          unfold SafeState.rootSupp at hr0 ⊢
          have h1 := hroots_le1 (ρ.bwd r0) (by unfold SafeState.rootSupp; rw [hroots_iso, ρ.right_inv]; exact hr0)
          unfold SafeState.rootSupp at h1
          have := h.roots_iso (ρ.bwd r0); simp only [ρ.right_inv] at this; omega
        have hedges_agree : ∀ e, SafeState.Reach_heap TG σ₁ e.src →
            (e ∈ ((σ₁'.setSlot u s y).G_heap TG).edges ↔
              renameEdge ρ e ∈ ((σ₂'.setSlot (ρ.fwd u) s (renameVal ρ y)).G_heap TG).edges) := by
          intro e hsrc1
          rw [SafeState.setSlot_G_heap_edges TG σ₁' hu1' hslot1' y e,
              SafeState.setSlot_G_heap_edges TG σ₂' hu2' hslot2' (renameVal ρ y) (renameEdge ρ e),
              h1_live, h2_live, h1_edges e, h2_edges (renameEdge ρ e), h.reach_edges_iff hsrc1]
          simp only [renameEdge]
          have hsrc_iff : ρ.fwd e.src = ρ.fwd u ↔ e.src = u := ⟨ρ.fwd_injective, congrArg ρ.fwd⟩
          have hy_iff : renameVal ρ y = Val.ptr (ρ.fwd e.dst) ↔ y = Val.ptr e.dst := by
            cases y with
            | null | scalar => simp [renameVal]
            | ptr v => simp [renameVal]; exact ⟨ρ.fwd_injective, congrArg ρ.fwd⟩
          rw [hsrc_iff, hy_iff]
          constructor
          · rintro (⟨h1, h2, h3, _⟩ | hrest)
            · exact Or.inl ⟨h1, h2, h3, ((h.reach_iso e.dst).mp (hy_reach e.dst h3)).1⟩
            · exact Or.inr hrest
          · rintro (⟨h1, h2, h3, _⟩ | hrest)
            · exact Or.inl ⟨h1, h2, h3, (hy_reach e.dst h3).1⟩
            · exact Or.inr hrest
        have hwalk12 : ∀ a b, SafeState.Reach_heap TG σ₁ a →
            Reach ((σ₁'.setSlot u s y).G_heap TG) a b →
            Reach ((σ₂'.setSlot (ρ.fwd u) s (renameVal ρ y)).G_heap TG) (ρ.fwd a) (ρ.fwd b) ∧
            SafeState.Reach_heap TG σ₁ b := by
          intro a b ha hwalk
          induction hwalk with
          | refl => exact ⟨Reach.refl _, ha⟩
          | @step x z w hadj _ ih =>
            obtain ⟨e, he, rfl, rfl⟩ := hadj
            have he2 := (hedges_agree e ha).mp he
            have hz1 : SafeState.Reach_heap TG σ₁ e.dst := by
              rcases (SafeState.setSlot_G_heap_edges TG σ₁' hu1' hslot1' y e).mp he with
                ⟨_, _, hyv, _⟩ | ⟨he1', _⟩
              · exact hy_reach e.dst hyv
              · have he1 := (h1_edges e).mp he1'
                obtain ⟨_, r0, hr0, hw0⟩ := ha
                exact ⟨((σ₁.G_heap TG).edges_valid e he1).2, r0, hr0, hw0.trans (Reach.single ⟨e, he1, rfl, rfl⟩)⟩
            obtain ⟨hw2, hwb⟩ := ih hz1
            exact ⟨Reach.step ⟨renameEdge ρ e, he2, rfl, rfl⟩ hw2, hwb⟩
        have hwalk21 : ∀ a b, SafeState.Reach_heap TG σ₂ a →
            Reach ((σ₂'.setSlot (ρ.fwd u) s (renameVal ρ y)).G_heap TG) a b →
            Reach ((σ₁'.setSlot u s y).G_heap TG) (ρ.bwd a) (ρ.bwd b) ∧
            SafeState.Reach_heap TG σ₂ b := by
          intro a b ha hwalk
          induction hwalk with
          | refl => exact ⟨Reach.refl _, ha⟩
          | @step x z w hadj _ ih =>
            obtain ⟨e2, he2, rfl, rfl⟩ := hadj
            have ha1 : SafeState.Reach_heap TG σ₁ (ρ.bwd e2.src) :=
              (h.reach_iso (ρ.bwd e2.src)).mpr (by simpa [ρ.right_inv] using ha)
            have he_rw : renameEdge ρ (renameEdge ρ.symm e2) = e2 := by
              cases e2; simp [renameEdge, ObjRenaming.symm, ρ.right_inv]
            have he1 : renameEdge ρ.symm e2 ∈ ((σ₁'.setSlot u s y).G_heap TG).edges :=
              (hedges_agree (renameEdge ρ.symm e2) ha1).mpr (he_rw.symm ▸ he2)
            have hz2 : SafeState.Reach_heap TG σ₂ e2.dst := by
              rcases (SafeState.setSlot_G_heap_edges TG σ₂' hu2' hslot2' (renameVal ρ y) e2).mp he2 with
                ⟨_, _, hyv, _⟩ | ⟨he2', _⟩
              · cases y with
                | null | scalar => simp [renameVal] at hyv
                | ptr v1 =>
                  simp only [renameVal, Val.ptr.injEq] at hyv
                  exact hyv ▸ (h.reach_iso v1).mp (hy_reach v1 rfl)
              · have he2o := (h2_edges e2).mp he2'
                obtain ⟨_, r0, hr0, hw0⟩ := ha
                exact ⟨((σ₂.G_heap TG).edges_valid e2 he2o).2, r0, hr0, hw0.trans (Reach.single ⟨e2, he2o, rfl, rfl⟩)⟩
            obtain ⟨hw1, hwb⟩ := ih hz2
            exact ⟨Reach.step ⟨renameEdge ρ.symm e2, he1, rfl, rfl⟩ hw1, hwb⟩
        have hreach_sub1 : ∀ x, SafeState.Reach_heap TG (σ₁'.setSlot u s y) x → SafeState.Reach_heap TG σ₁ x := by
          intro x ⟨_, r0, hr0, hwalk⟩
          have hr0_1 := hroots_le1 r0 hr0
          exact (hwalk12 r0 x ⟨hwf₁.i3_root_closure r0 hr0_1, r0, hr0_1, Reach.refl r0⟩ hwalk).2
        refine {
          roots_iso := hroots_iso
          reach_iso := fun x => by
            constructor
            · intro ⟨_, r0, hr0, hwalk⟩
              have hr0_1 := hroots_le1 r0 hr0
              obtain ⟨hwalk2, hx1⟩ := hwalk12 r0 x ⟨hwf₁.i3_root_closure r0 hr0_1, r0, hr0_1, Reach.refl r0⟩ hwalk
              have hx2_live : ρ.fwd x ∈ (σ₂'.setSlot (ρ.fwd u) s (renameVal ρ y)).liveIds :=
                h2_live ▸ ((h.reach_iso x).mp hx1).1
              have hr0_2 : (σ₂'.setSlot (ρ.fwd u) s (renameVal ρ y)).rootSupp (ρ.fwd r0) := by
                unfold SafeState.rootSupp at hr0 ⊢
                dsimp only [SafeState.setSlot, SafeState.updateObj] at hr0 ⊢
                rw [← hroots_iso r0]; exact hr0
              exact ⟨hx2_live, ρ.fwd r0, hr0_2, hwalk2⟩
            · intro ⟨_, r0, hr0, hwalk⟩
              have hr0_2 := hroots_le2 r0 hr0
              obtain ⟨hwalk1, hx2⟩ := hwalk21 r0 (ρ.fwd x) ⟨hwf₂.i3_root_closure r0 hr0_2, r0, hr0_2, Reach.refl r0⟩ hwalk
              have hx1_live : x ∈ (σ₁'.setSlot u s y).liveIds := h1_live ▸ ((h.reach_iso x).mpr hx2).1
              have hr0_1 : (σ₁'.setSlot u s y).rootSupp (ρ.bwd r0) := by
                unfold SafeState.rootSupp at hr0 ⊢
                dsimp only [SafeState.setSlot, SafeState.updateObj] at hr0 ⊢
                have heq := hroots_iso (ρ.bwd r0); simp only [ρ.right_inv] at heq
                rw [heq]; exact hr0
              exact ⟨hx1_live, ρ.bwd r0, hr0_1, by simpa [ρ.left_inv] using hwalk1⟩
          reach_obs_iso := fun x hx r₁ r₂ h1 h2 => by
            have hx1 := hreach_sub1 x hx
            simp only [SafeState.setSlot, SafeState.updateObj] at h1 h2
            by_cases hxu : x = u
            · subst hxu
              simp only [ite_true, Option.map_eq_some_iff] at h1 h2
              obtain ⟨r1', hr1', rfl⟩ := h1
              obtain ⟨r2', hr2', rfl⟩ := h2
              obtain ⟨r10, hr10, hty1, himm1, hsl1, hhw1⟩ := h1_heap x r1' hr1'
              obtain ⟨r20, hr20, hty2, himm2, hsl2, hhw2⟩ := h2_heap (ρ.fwd x) r2' hr2'
              have ⟨hty, himm, hsl, hhw⟩ := h.reach_obs_iso x hx1 r10 r20 hr10 hr20
              refine ⟨hty1.trans (hty.trans hty2.symm), himm1.trans (himm.trans himm2.symm),
                fun s' => ?_, hhw1.trans (hhw.trans hhw2.symm)⟩
              by_cases hs' : s' = s
              · subst hs'; simp
              · simp only [hs', ite_false]; rw [hsl1, hsl2]; exact hsl s'
            · have hxu2 : ρ.fwd x ≠ ρ.fwd u := fun heq => hxu (ρ.fwd_injective heq)
              simp only [hxu, hxu2, ite_false] at h1 h2
              obtain ⟨r10, hr10, hty1, himm1, hsl1, hhw1⟩ := h1_heap x r₁ h1
              obtain ⟨r20, hr20, hty2, himm2, hsl2, hhw2⟩ := h2_heap (ρ.fwd x) r₂ h2
              have ⟨hty, himm, hsl, hhw⟩ := h.reach_obs_iso x hx1 r10 r20 hr10 hr20
              exact ⟨hty1.trans (hty.trans hty2.symm), himm1.trans (himm.trans himm2.symm),
                fun s' => by rw [hsl1, hsl2]; exact hsl s', hhw1.trans (hhw.trans hhw2.symm)⟩
        }

/-- `execStoreCopy` preserves `ReachObsIso` across ANY two barrier policies `π₁, π₂`. -/
theorem execStoreCopy_reachObsIso {TG : TypeGraph} {ρ : ObjRenaming} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂) (h : ReachObsIso TG ρ σ₁ σ₂)
    {u : ObjId} {ru₁ : ObjRecord} (hu_reach : SafeState.Reach_heap TG σ₁ u)
    (hu1 : σ₁.heap u = some ru₁) {s : SlotId} (hslot : s ∈ TG.strongSlots ru₁.ty)
    {y : Val} (hy_reach : ∀ v, y = Val.ptr v → SafeState.Reach_heap TG σ₁ v)
    (hcompat₁ : StoreTypeCompat TG σ₁ u y) (π₁ π₂ : StoreBarrierPolicy) :
    ReachObsIso TG ρ
      (execStoreCopy TG σ₁ u s y π₁) (execStoreCopy TG σ₂ (ρ.fwd u) s (renameVal ρ y) π₂) := by
  have hm1_props : ∀ (σ : SafeState) (yv : Val),
      (micro1_copy σ yv).liveIds = σ.liveIds ∧
      (micro1_copy σ yv).roots = σ.roots ∧
      (∀ e, e ∈ ((micro1_copy σ yv).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges) ∧
      (∀ x r', (micro1_copy σ yv).heap x = some r' → ∃ r, σ.heap x = some r ∧
        r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak) := by
    intro σ yv; unfold micro1_copy
    cases yv with
    | null | scalar => exact ⟨rfl, rfl, fun _ => Iff.rfl, fun _ r' hr' => ⟨r', hr', rfl, rfl, rfl, rfl⟩⟩
    | ptr v =>
      dsimp only
      cases hv : σ.heap v with
      | none => exact ⟨rfl, rfl, fun _ => Iff.rfl, fun _ r' hr' => ⟨r', hr', rfl, rfl, rfl, rfl⟩⟩
      | some rv =>
        dsimp only
        cases himm : rv.immortal with
        | true => exact ⟨rfl, rfl, fun _ => Iff.rfl, fun _ r' hr' => ⟨r', hr', rfl, rfl, rfl, rfl⟩⟩
        | false =>
          refine ⟨rfl, rfl, SafeState.setRc_G_heap_edges TG σ v (rv.rc + 1), fun x r' hr' => ?_⟩
          simp only [Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj] at hr'
          by_cases hxv : x = v
          · subst hxv; simp only [ite_true, hv, Option.map_some, Option.some.injEq] at hr'
            subst hr'; exact ⟨rv, hv, rfl, rfl, rfl, rfl⟩
          · simp only [hxv, ite_false] at hr'; exact ⟨r', hr', rfl, rfl, rfl, rfl⟩
  obtain ⟨h1_live, h1_roots, h1_edges, h1_heap⟩ := hm1_props σ₁ y
  obtain ⟨h2_live, h2_roots, h2_edges, h2_heap⟩ := hm1_props σ₂ (renameVal ρ y)
  have h3_iso := store_micro13_reachObsIso hwf₁ hwf₂ h hu_reach hu1 hslot hy_reach
    h1_live h2_live h1_edges h2_edges h1_heap h2_heap
    (fun x => by rw [h1_roots, h2_roots]; exact h.roots_iso x)
    (fun r0 hr0 => by unfold SafeState.rootSupp at hr0 ⊢; rw [h1_roots] at hr0; exact hr0)
  have hu_reach2 := (h.reach_iso u).mp hu_reach
  have hsome_u2 : (σ₂.heap (ρ.fwd u)).isSome := (σ₂.heap_dom _).mpr hu_reach2.1
  cases hu2 : σ₂.heap (ρ.fwd u) with
  | none => simp [hu2] at hsome_u2
  | some ru2 =>
    have ⟨htyu, _, _, _⟩ := h.reach_obs_iso u hu_reach ru₁ ru2 hu1 hu2
    have hcompat₂ := storeTypeCompat_of_reachObsIso h hu_reach hy_reach hcompat₁
    have hpre1 := storeCopy_preRelease hwf₁.toStructural hu1 hslot (fun v hv => (hy_reach v hv).1) hcompat₁
    have hy2_live : ∀ v2, renameVal ρ y = Val.ptr v2 → v2 ∈ σ₂.liveIds := by
      intro v2 hv2
      cases y with
      | null | scalar => simp [renameVal] at hv2
      | ptr v1 =>
        simp only [renameVal, Val.ptr.injEq] at hv2; subst hv2
        exact ((h.reach_iso v1).mp (hy_reach v1 rfl)).1
    have hpre2 := storeCopy_preRelease hwf₂.toStructural hu2 (htyu ▸ hslot) hy2_live hcompat₂
    unfold execStoreCopy; dsimp only
    have h4_1 := micro4_releaseOld_reachObsEquiv hpre1
    have h4_2 := micro4_releaseOld_reachObsEquiv hpre2
    have h5_1 := micro5_witnessBarrier_reachObsEquiv (TG := TG)
      (micro4_releaseOld TG (micro3_overwrite (micro1_copy σ₁ y) u s y) (micro2_loadOld (micro1_copy σ₁ y) u s)) u y π₁
    have h5_2 := micro5_witnessBarrier_reachObsEquiv (TG := TG)
      (micro4_releaseOld TG (micro3_overwrite (micro1_copy σ₂ (renameVal ρ y)) (ρ.fwd u) s (renameVal ρ y))
        (micro2_loadOld (micro1_copy σ₂ (renameVal ρ y)) (ρ.fwd u) s)) (ρ.fwd u) (renameVal ρ y) π₂
    exact ReachObsIso.of_right_equiv (ReachObsIso.of_left_equiv (h4_1.trans h5_1).symm h3_iso) (h4_2.trans h5_2)

/-- `execStoreMove` preserves `ReachObsIso` across ANY two barrier policies `π₁, π₂`. -/
theorem execStoreMove_reachObsIso {TG : TypeGraph} {ρ : ObjRenaming} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂) (h : ReachObsIso TG ρ σ₁ σ₂)
    {u : ObjId} {ru₁ : ObjRecord} (hu_reach : SafeState.Reach_heap TG σ₁ u)
    (hu1 : σ₁.heap u = some ru₁) {s : SlotId} (hslot : s ∈ TG.strongSlots ru₁.ty)
    {y : Val} (hy_root : ∀ v, y = Val.ptr v → σ₁.roots v ≥ 1)
    (hcompat₁ : StoreTypeCompat TG σ₁ u y) (π₁ π₂ : StoreBarrierPolicy) :
    ReachObsIso TG ρ
      (execStoreMove TG σ₁ u s y π₁) (execStoreMove TG σ₂ (ρ.fwd u) s (renameVal ρ y) π₂) := by
  have hy_reach : ∀ v, y = Val.ptr v → SafeState.Reach_heap TG σ₁ v := fun v hv =>
    ⟨hwf₁.i3_root_closure v (hy_root v hv), v, hy_root v hv, Reach.refl v⟩
  have h1_live : (micro1_move σ₁ y).liveIds = σ₁.liveIds := by unfold micro1_move; cases y <;> rfl
  have h2_live : (micro1_move σ₂ (renameVal ρ y)).liveIds = σ₂.liveIds := by unfold micro1_move; cases y <;> rfl
  have h1_edges : ∀ e, e ∈ ((micro1_move σ₁ y).G_heap TG).edges ↔ e ∈ (σ₁.G_heap TG).edges := by
    intro e; unfold micro1_move; cases y <;> exact Iff.rfl
  have h2_edges : ∀ e, e ∈ ((micro1_move σ₂ (renameVal ρ y)).G_heap TG).edges ↔ e ∈ (σ₂.G_heap TG).edges := by
    intro e; unfold micro1_move; cases y <;> exact Iff.rfl
  have h1_heap : ∀ x r', (micro1_move σ₁ y).heap x = some r' → ∃ r, σ₁.heap x = some r ∧
      r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak := by
    intro x r' hr'; unfold micro1_move at hr'; cases y <;> exact ⟨r', hr', rfl, rfl, rfl, rfl⟩
  have h2_heap : ∀ x r', (micro1_move σ₂ (renameVal ρ y)).heap x = some r' → ∃ r, σ₂.heap x = some r ∧
      r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots ∧ r'.hasWeak = r.hasWeak := by
    intro x r' hr'; unfold micro1_move at hr'; cases y <;> exact ⟨r', hr', rfl, rfl, rfl, rfl⟩
  have hroots_iso : ∀ x, (micro1_move σ₁ y).roots x = (micro1_move σ₂ (renameVal ρ y)).roots (ρ.fwd x) := by
    intro x; unfold micro1_move
    cases y with
    | null | scalar => exact h.roots_iso x
    | ptr v =>
      simp only [renameVal, SafeState.decRoot]
      by_cases hxv : x = v
      · subst hxv; simp [h.roots_iso x]
      · have hxv2 : ρ.fwd x ≠ ρ.fwd v := fun heq => hxv (ρ.fwd_injective heq)
        simp [hxv, hxv2, h.roots_iso x]
  have hroots_le1 : ∀ r0, (micro1_move σ₁ y).rootSupp r0 → σ₁.rootSupp r0 := by
    intro r0 hr0
    unfold SafeState.rootSupp at hr0 ⊢
    unfold micro1_move at hr0
    cases y with
    | null | scalar => exact hr0
    | ptr v =>
      dsimp only [SafeState.decRoot] at hr0
      by_cases hrv : r0 = v
      · subst hrv; simp only [ite_true] at hr0; omega
      · simp only [hrv, ite_false] at hr0; exact hr0
  have h3_iso := store_micro13_reachObsIso hwf₁ hwf₂ h hu_reach hu1 hslot hy_reach
    h1_live h2_live h1_edges h2_edges h1_heap h2_heap hroots_iso hroots_le1
  have hu_reach2 := (h.reach_iso u).mp hu_reach
  have hsome_u2 : (σ₂.heap (ρ.fwd u)).isSome := (σ₂.heap_dom _).mpr hu_reach2.1
  cases hu2 : σ₂.heap (ρ.fwd u) with
  | none => simp [hu2] at hsome_u2
  | some ru2 =>
    have ⟨htyu, _, _, _⟩ := h.reach_obs_iso u hu_reach ru₁ ru2 hu1 hu2
    have hcompat₂ := storeTypeCompat_of_reachObsIso h hu_reach hy_reach hcompat₁
    have hpre1 := storeMove_preRelease hwf₁.toStructural hu1 hslot hy_root hcompat₁
    have hy2_root : ∀ v2, renameVal ρ y = Val.ptr v2 → σ₂.roots v2 ≥ 1 := by
      intro v2 hv2
      cases y with
      | null | scalar => simp [renameVal] at hv2
      | ptr v1 =>
        simp only [renameVal, Val.ptr.injEq] at hv2; subst hv2
        exact h.roots_iso v1 ▸ hy_root v1 rfl
    have hpre2 := storeMove_preRelease hwf₂.toStructural hu2 (htyu ▸ hslot) hy2_root hcompat₂
    unfold execStoreMove; dsimp only
    have h4_1 := micro4_releaseOld_reachObsEquiv hpre1
    have h4_2 := micro4_releaseOld_reachObsEquiv hpre2
    have h5_1 := micro5_witnessBarrier_reachObsEquiv (TG := TG)
      (micro4_releaseOld TG (micro3_overwrite (micro1_move σ₁ y) u s y) (micro2_loadOld (micro1_move σ₁ y) u s)) u y π₁
    have h5_2 := micro5_witnessBarrier_reachObsEquiv (TG := TG)
      (micro4_releaseOld TG (micro3_overwrite (micro1_move σ₂ (renameVal ρ y)) (ρ.fwd u) s (renameVal ρ y))
        (micro2_loadOld (micro1_move σ₂ (renameVal ρ y)) (ρ.fwd u) s)) (ρ.fwd u) (renameVal ρ y) π₂
    exact ReachObsIso.of_right_equiv (ReachObsIso.of_left_equiv (h4_1.trans h5_1).symm h3_iso) (h4_2.trans h5_2)

/-- `execClearSlot` preserves `ReachObsIso`. -/
theorem execClearSlot_reachObsIso {TG : TypeGraph} {ρ : ObjRenaming} {σ₁ σ₂ : SafeState}
    (hwf₁ : WF TG σ₁) (hwf₂ : WF TG σ₂) (h : ReachObsIso TG ρ σ₁ σ₂)
    {u : ObjId} {ru₁ : ObjRecord} (hu_reach : SafeState.Reach_heap TG σ₁ u)
    (hu1 : σ₁.heap u = some ru₁) {s : SlotId} (hslot : s ∈ TG.strongSlots ru₁.ty) :
    ReachObsIso TG ρ (execClearSlot TG σ₁ u s) (execClearSlot TG σ₂ (ρ.fwd u) s) :=
  execStoreCopy_reachObsIso hwf₁ hwf₂ h hu_reach hu1 hslot
    (fun _ hv => by cases hv) (fun _ _ _ _ hv => by cases hv) .elide .elide

/-- Full-frame observational isomorphism modulo `ObjRenaming` `ρ` and unreachable garbage:
    permits differing `nextObj`, `nextWeak`, `weakTys`, `inWitness`, `sNew`, `sOld`, `allocCtr`,
    and concrete `ObjId` addresses while enforcing identical PC, `ownedMult`, isomorphic registers,
    isomorphic reachable heap graphs, and strictly identical concrete scalar return values! -/
structure ExecReachObsIso (TG : TypeGraph) (ρ : ObjRenaming) (st₁ st₂ : ExecState) : Prop where
  blk_eq : st₁.blk = st₂.blk
  idx_eq : st₁.idx = st₂.idx
  regs_iso : ∀ r, (st₁.regs r).map (CoreVal.rename ρ) = st₂.regs r
  ownedMult_eq : st₁.ownedMult = st₂.ownedMult
  extRoots_iso : ∀ o, st₁.extRoots o = st₂.extRoots (ρ.fwd o)
  returned_iso : st₁.returned.map (CoreVal.rename ρ) = st₂.returned
  heap_reach_iso : ReachObsIso TG ρ st₁.heap st₂.heap

theorem ExecReachObsIso.refl (TG : TypeGraph) (st : ExecState) :
    ExecReachObsIso TG ObjRenaming.id st st where
  blk_eq := rfl
  idx_eq := rfl
  regs_iso := fun r => by cases st.regs r with | none => rfl | some v => simp [CoreVal.rename_id]
  ownedMult_eq := rfl
  extRoots_iso := fun _ => rfl
  returned_iso := by cases st.returned with | none => rfl | some v => simp [CoreVal.rename_id]
  heap_reach_iso := ReachObsIso.refl TG st.heap

theorem ExecReachObsIso.of_equiv {TG : TypeGraph} {st₁ st₂ : ExecState}
    (h : ExecReachObsEquiv TG st₁ st₂) : ExecReachObsIso TG ObjRenaming.id st₁ st₂ where
  blk_eq := h.blk_eq
  idx_eq := h.idx_eq
  regs_iso := fun r => by rw [h.regs_eq]; cases st₂.regs r with | none => rfl | some v => simp [CoreVal.rename_id]
  ownedMult_eq := h.ownedMult_eq
  extRoots_iso := fun o => by simp [ObjRenaming.id, h.extRoots_eq]
  returned_iso := by rw [h.returned_eq]; cases st₂.returned with | none => rfl | some v => simp [CoreVal.rename_id]
  heap_reach_iso := h.heap_reach_eq.toReachObsIso

/-- Concrete scalar outputs are strictly identical under ANY `ObjRenaming` `ρ`! -/
theorem ExecReachObsIso.returned_scalar_iff {TG : TypeGraph} {ρ : ObjRenaming}
    {st₁ st₂ : ExecState} (h : ExecReachObsIso TG ρ st₁ st₂) (n : Int) :
    st₁.returned = some (.scalar n) ↔ st₂.returned = some (.scalar n) := by
  rw [← h.returned_iso]
  cases st₁.returned with
  | none => simp
  | some v =>
    cases v <;> simp [CoreVal.rename]

/-- Null return status is strictly identical under ANY `ObjRenaming` `ρ`! -/
theorem ExecReachObsIso.returned_null_iff {TG : TypeGraph} {ρ : ObjRenaming}
    {st₁ st₂ : ExecState} (h : ExecReachObsIso TG ρ st₁ st₂) :
    st₁.returned = some .null ↔ st₂.returned = some .null := by
  rw [← h.returned_iso]
  cases st₁.returned with
  | none => simp
  | some v =>
    cases v <;> simp [CoreVal.rename]

/-- Frame fresh-ID upper-bound invariant (`liveIds`, register pointers, and `extRoots` `< nextObj`). -/
def ExecObjBounded (st : ExecState) : Prop :=
  (∀ o ∈ st.heap.liveIds, o < st.nextObj) ∧
  (∀ r o, st.regs r = some (.ptr o) → o < st.nextObj) ∧
  (∀ o, st.extRoots o > 0 → o < st.nextObj)

/-- Renaming-aware observational soundness for `CallOracle`:
    a callee respects `ReachObsIso` modulo an extending fresh-object bijection `ρ'` agreeing with
    `ρ` on all pre-existing IDs (`< nO₁`) — forbidding BOTH `inWitness`/witness-set inspection
    AND raw numerical `ObjId` address inspection! -/
structure CallOracleIsoSound (TG : TypeGraph) (oracle : CallOracle) : Prop where
  obs_iso_reach :
    ∀ fid args₁ abi retTy σ₁ σ₂ extR₁ extR₂ wT₁ wT₂ nO₁ nO₂ nW₁ nW₂
      σ₁' rv₁ wT₁' nO₁' nW₁' (ρ : ObjRenaming),
      WF TG σ₁ → WF TG σ₂ →
      ReachObsIso TG ρ σ₁ σ₂ →
      (∀ o, extR₁ o = extR₂ (ρ.fwd o)) →
      (∀ arg ∈ args₁, ∀ o, arg = .ptr o → SafeState.Reach_heap TG σ₁ o) →
      oracle fid args₁ abi retTy (σ₁, extR₁, wT₁, nO₁, nW₁) (σ₁', rv₁, wT₁', nO₁', nW₁') →
      ∃ σ₂' wT₂' nO₂' nW₂' ρ',
        oracle fid (args₁.map (CoreVal.rename ρ)) abi retTy
          (σ₂, extR₂, wT₂, nO₂, nW₂) (σ₂', rv₁.rename ρ', wT₂', nO₂', nW₂') ∧
        ReachObsIso TG ρ' σ₁' σ₂' ∧
        (∀ o, extR₁ o = extR₂ (ρ'.fwd o)) ∧
        (∀ o, o < nO₁ → ρ'.fwd o = ρ.fwd o)

theorem theorem_2B_async_gc_iso_stutter_left {TG : TypeGraph} {oracle : CallOracle} {fn : CoreFunction}
    {ρ : ObjRenaming} {st₁ st₁' st₂ : ExecState} (hwf₁ : WF TG st₁.heap)
    (heq : ExecReachObsIso TG ρ st₁ st₂) (hgc : GCStep TG oracle true fn st₁ st₁') :
    ExecReachObsIso TG ρ st₁' st₂ ∧
    WF TG st₁'.heap ∧
    (ExecObjBounded st₁ → ExecObjBounded st₁') := by
  cases hgc with
  | minorGC U _ =>
    have hs := theorem_2_minorGC_sound U hwf₁
    refine ⟨{
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_iso := heq.regs_iso,
      ownedMult_eq := heq.ownedMult_eq, extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso,
      heap_reach_iso := minorGC_reachObsIso_left U hwf₁ heq.heap_reach_iso
    }, hs.1, fun hb => ⟨fun o ho => hb.1 o (hs.2.1.1 o ho), hb.2.1, hb.2.2⟩⟩
  | majorGC U _ =>
    have hs := theorem_2_majorGC_sound U hwf₁
    refine ⟨{
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_iso := heq.regs_iso,
      ownedMult_eq := heq.ownedMult_eq, extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso,
      heap_reach_iso := majorGC_reachObsIso_left U hwf₁ heq.heap_reach_iso
    }, hs.wf', fun hb => ⟨fun o ho => hb.1 o (hs.sub.1 o ho), hb.2.1, hb.2.2⟩⟩

theorem theorem_2B_async_gc_iso_stutter_right {TG : TypeGraph} {oracle : CallOracle} {fn : CoreFunction}
    {ρ : ObjRenaming} {st₁ st₂ st₂' : ExecState} (hwf₂ : WF TG st₂.heap)
    (heq : ExecReachObsIso TG ρ st₁ st₂) (hgc : GCStep TG oracle false fn st₂ st₂') :
    ExecReachObsIso TG ρ st₁ st₂' ∧
    WF TG st₂'.heap ∧
    (ExecObjBounded st₂ → ExecObjBounded st₂') := by
  cases hgc with
  | minorGC U _ =>
    have hs := theorem_2_minorGC_sound U hwf₂
    refine ⟨{
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_iso := heq.regs_iso,
      ownedMult_eq := heq.ownedMult_eq, extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso,
      heap_reach_iso := minorGC_reachObsIso_right U hwf₂ heq.heap_reach_iso
    }, hs.1, fun hb => ⟨fun o ho => hb.1 o (hs.2.1.1 o ho), hb.2.1, hb.2.2⟩⟩
  | majorGC U _ =>
    have hs := theorem_2_majorGC_sound U hwf₂
    refine ⟨{
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_iso := heq.regs_iso,
      ownedMult_eq := heq.ownedMult_eq, extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso,
      heap_reach_iso := majorGC_reachObsIso_right U hwf₂ heq.heap_reach_iso
    }, hs.wf', fun hb => ⟨fun o ho => hb.1 o (hs.sub.1 o ho), hb.2.1, hb.2.2⟩⟩

/-- **Single-Step Strong-Fragment Bisimulation Modulo Fresh-Object Identity Renaming (`ObjRenaming`)**:
    Matches every `StrongSafeCoreStep` under `elideMode = true` with a `CoreStep` under
    `elideMode = false` even when `st₁.nextObj ≠ st₂.nextObj` (different fresh `ObjId`s on the two
    sides!), dynamically updating the bijection `ρ` via `ρ.extendFresh st₁.nextObj st₂.nextObj` on
    `Alloc` and via `CallOracleIsoSound` on `Call`. -/
theorem theorem_2B_strong_iso_step {TG : TypeGraph} {oracle : CallOracle} {fn : CoreFunction}
    (horacle : CallOracleIsoSound TG oracle)
    {ρ : ObjRenaming} {st₁ st₁' st₂ : ExecState}
    (hwf₁ : WF TG st₁.heap) (hwf₂ : WF TG st₂.heap)
    (hb₁ : ExecObjBounded st₁) (hb₂ : ExecObjBounded st₂)
    (heq : ExecReachObsIso TG ρ st₁ st₂)
    (hstep : StrongSafeCoreStep TG oracle true fn st₁ st₁') :
    ∃ st₂' ρ', CoreStep TG oracle false fn st₂ st₂' ∧ ExecReachObsIso TG ρ' st₁' st₂' := by
  have hret_none : st₁.returned = none → st₂.returned = none := fun h => by
    rw [← heq.returned_iso, h]; rfl
  cases hstep with
  | alloc hret hblk hinst hop hdst hfresh1 =>
    rename_i blk inst dst ty
    have hfresh2 : st₂.nextObj ∉ st₂.heap.liveIds := fun hm =>
      Nat.lt_irrefl _ (hb₂.1 st₂.nextObj hm)
    let ρ' := ρ.extendFresh st₁.nextObj st₂.nextObj
    have hmap : ρ'.fwd st₁.nextObj = st₂.nextObj := ρ.extendFresh_apply_fresh st₁.nextObj st₂.nextObj
    have hregs_old : ∀ r, (st₁.regs r).map (CoreVal.rename ρ') = st₂.regs r := by
      intro r
      rw [← heq.regs_iso r]
      cases hrv : st₁.regs r with
      | none => rfl
      | some v =>
        cases v with
        | null | scalar _ | weak _ => rfl
        | ptr x =>
          have hx1 : x ≠ st₁.nextObj := Nat.ne_of_lt (hb₁.2.1 r x hrv)
          have hst2_r : st₂.regs r = some (.ptr (ρ.fwd x)) := by
            rw [← heq.regs_iso r, hrv]; rfl
          have hx2 : ρ.fwd x ≠ st₂.nextObj := Nat.ne_of_lt (hb₂.2.1 r (ρ.fwd x) hst2_r)
          simp [CoreVal.rename, ρ', ρ.extendFresh_apply_other hx1 hx2]
    have hext0_1 : st₁.extRoots st₁.nextObj = 0 := by
      cases h : st₁.extRoots st₁.nextObj with
      | zero => rfl
      | succ k => exact False.elim (Nat.lt_irrefl _ (hb₁.2.2 st₁.nextObj (by omega)))
    have hext0_2 : st₂.extRoots st₂.nextObj = 0 := by
      cases h : st₂.extRoots st₂.nextObj with
      | zero => rfl
      | succ k => exact False.elim (Nat.lt_irrefl _ (hb₂.2.2 st₂.nextObj (by omega)))
    have hext_iso' : ∀ x, st₁.extRoots x = st₂.extRoots (ρ'.fwd x) := by
      intro x
      by_cases hx1 : x = st₁.nextObj
      · subst hx1; rw [hmap, hext0_1, hext0_2]
      · by_cases hx2 : ρ.fwd x = st₂.nextObj
        · have h1 : st₁.extRoots x = 0 := by rw [heq.extRoots_iso x, hx2, hext0_2]
          have h2 : ρ'.fwd x = ρ.fwd st₁.nextObj := by
            simp [ρ', ObjRenaming.extendFresh, ObjRenaming.comp, ObjRenaming.swap, hx2]
          rw [h1, h2, ← heq.extRoots_iso st₁.nextObj, hext0_1]
        · rw [ρ.extendFresh_apply_other hx1 hx2]; exact heq.extRoots_iso x
    refine ⟨_, ρ', CoreStep.alloc (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst) hop hdst hfresh2, ?_⟩
    refine {
      blk_eq := heq.blk_eq
      idx_eq := congrArg Nat.succ heq.idx_eq
      regs_iso := fun r => by
        have := setReg_rename hregs_old dst (.ptr st₁.nextObj) r
        simpa [CoreVal.rename, hmap] using this
      ownedMult_eq := by rw [heq.ownedMult_eq]
      extRoots_iso := hext_iso'
      returned_iso := by rw [hret, hret_none hret]; rfl
      heap_reach_iso := execAlloc_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso hfresh1 hfresh2 ty
    }
  | copy hret hblk hinst hop hdst heval =>
    rename_i _ _ dst src v
    have heval2 : evalOperand st₂.regs src = some (v.rename ρ) := by
      rw [← evalOperand_rename heq.regs_iso src, heval]; rfl
    refine ⟨_, ρ, CoreStep.copy (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst) hop hdst heval2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename heq.regs_iso dst v,
      ownedMult_eq := heq.ownedMult_eq, extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | move hret hblk hinst hop hdst heval =>
    rename_i _ _ dst src v
    have heval2 : evalOperand st₂.regs src = some (v.rename ρ) := by
      rw [← evalOperand_rename heq.regs_iso src, heval]; rfl
    refine ⟨_, ρ, CoreStep.move (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst) hop hdst heval2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename heq.regs_iso dst v,
      ownedMult_eq := by rw [heq.ownedMult_eq], extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | borrow hret hblk hinst hop hdst heval =>
    rename_i _ _ dst src v
    have heval2 : evalOperand st₂.regs src = some (v.rename ρ) := by
      rw [← evalOperand_rename heq.regs_iso src, heval]; rfl
    refine ⟨_, ρ, CoreStep.borrow (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst) hop hdst heval2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename heq.regs_iso dst v,
      ownedMult_eq := by rw [heq.ownedMult_eq], extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | retain hret hblk hinst hop heval hreach =>
    rename_i _ _ src v
    have heval2 : evalOperand st₂.regs src = some (v.rename ρ) := by
      rw [← evalOperand_rename heq.regs_iso src, heval]; rfl
    refine ⟨_, ρ, CoreStep.retain (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst) hop heval2, ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := heq.regs_iso, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso, heap_reach_iso := ?_ }
    cases v with
    | ptr o => exact execAddRoot_reachObsIso heq.heap_reach_iso (hreach o rfl)
    | null | scalar _ | weak _ => exact heq.heap_reach_iso
  | release hret hblk hinst hop heval hroot =>
    rename_i _ _ src v
    have heval2 : evalOperand st₂.regs src = some (v.rename ρ) := by
      rw [← evalOperand_rename heq.regs_iso src, heval]; rfl
    refine ⟨_, ρ, CoreStep.release (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst) hop heval2, ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := heq.regs_iso, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso, heap_reach_iso := ?_ }
    cases v with
    | ptr o => exact execDropRoot_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso (hroot o rfl)
    | null | scalar _ | weak _ => exact heq.heap_reach_iso
  | fieldStorePtr hret hblk hinst hop hrecv hval hu_reach hu1 hslot hcompat₁ hcopy_safe hmove_safe =>
    rename_i _ _ recv val slot mode ann u _ yv
    have hrecv2 : evalOperand st₂.regs recv = some (.ptr (ρ.fwd u)) := by
      rw [← evalOperand_rename heq.regs_iso recv, hrecv]; rfl
    have hval2 : evalOperand st₂.regs val = some (yv.rename ρ) := by
      rw [← evalOperand_rename heq.regs_iso val, hval]; rfl
    refine ⟨_, ρ, CoreStep.fieldStorePtr (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hrecv2 hval2, ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := heq.regs_iso, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso, heap_reach_iso := ?_ }
    unfold stepFieldStorePtrHeap
    rw [CoreVal.toHeapVal_rename]
    cases mode with
    | copy =>
      exact execStoreCopy_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso hu_reach hu1 hslot
        (hcopy_safe rfl) hcompat₁ _ _
    | move =>
      exact execStoreMove_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso hu_reach hu1 hslot
        (hmove_safe rfl) hcompat₁ _ _
  | fieldStoreNull hret hblk hinst hop hrecv hval hmove_safe =>
    rename_i _ _ recv val _ mode _ yv
    have hrecv2 : evalOperand st₂.regs recv = some .null := by
      rw [← evalOperand_rename heq.regs_iso recv, hrecv]; rfl
    have hval2 : evalOperand st₂.regs val = some (yv.rename ρ) := by
      rw [← evalOperand_rename heq.regs_iso val, hval]; rfl
    refine ⟨_, ρ, CoreStep.fieldStoreNull (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hrecv2 hval2, ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := heq.regs_iso, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso, heap_reach_iso := ?_ }
    unfold stepFieldStoreNullHeap
    rw [CoreVal.toHeapVal_rename]
    cases mode with
    | copy => exact heq.heap_reach_iso
    | move => exact execStoreMoveNullOrOOB_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso (hmove_safe rfl)
  | fieldLoadPtr hret hblk hinst hop hdst hrecv hu hslot hu_reach =>
    rename_i _ _ dst recv slot u ru hv
    have hrecv2 : evalOperand st₂.regs recv = some (.ptr (ρ.fwd u)) := by
      rw [← evalOperand_rename heq.regs_iso recv, hrecv]; rfl
    have hu_reach2 := (heq.heap_reach_iso.reach_iso u).mp hu_reach
    have hsome2 : (st₂.heap.heap (ρ.fwd u)).isSome := (st₂.heap.heap_dom _).mpr hu_reach2.1
    cases hu2 : st₂.heap.heap (ρ.fwd u) with
    | none => simp [hu2] at hsome2
    | some ru2 =>
      have ⟨_, _, hsl, _⟩ := heq.heap_reach_iso.reach_obs_iso u hu_reach ru ru2 hu hu2
      have hslot2 : ru2.slots slot = some (renameVal ρ hv) := by
        rw [← hsl slot, hslot]; rfl
      refine ⟨_, ρ, CoreStep.fieldLoadPtr (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
        hop hdst hrecv2 hu2 hslot2, ?_⟩
      refine {
        blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
        regs_iso := fun r => by
          rw [valToCoreVal_rename]
          exact setReg_rename heq.regs_iso dst (valToCoreVal hv) r
        ownedMult_eq := by rw [heq.ownedMult_eq],
        extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso, heap_reach_iso := ?_ }
      cases hv with
      | null | scalar => exact heq.heap_reach_iso
      | ptr v =>
        have hs_mem : slot ∈ TG.strongSlots ru.ty := (hwf₁.slots_dom u ru hu slot).mp (by simp [hslot])
        have hv_live : v ∈ st₁.heap.liveIds := hwf₁.i3_heap_closure u ru slot v hu hs_mem hslot
        have he_mem : (⟨u, slot, v⟩ : Edge ObjId SlotId) ∈ (st₁.heap.G_heap TG).edges :=
          SafeState.mem_heapEdges_iff.mpr ⟨ru, hu, hs_mem, hslot, hv_live⟩
        have hv_reach : SafeState.Reach_heap TG st₁.heap v := by
          obtain ⟨_, r0, hr0, hwalk⟩ := hu_reach
          exact ⟨hv_live, r0, hr0, hwalk.trans (Reach.single ⟨⟨u, slot, v⟩, he_mem, rfl, rfl⟩)⟩
        exact execAddRoot_reachObsIso heq.heap_reach_iso hv_reach
  | fieldLoadNull hret hblk hinst hop hdst hrecv =>
    rename_i _ _ dst recv _
    have hrecv2 : evalOperand st₂.regs recv = some .null := by
      rw [← evalOperand_rename heq.regs_iso recv, hrecv]; rfl
    refine ⟨_, ρ, CoreStep.fieldLoadNull (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst hrecv2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename heq.regs_iso dst .null,
      ownedMult_eq := by rw [heq.ownedMult_eq], extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | clearSlotPtr hret hblk hinst hop hrecv hu_reach hu1 hslot =>
    rename_i _ _ recv slot u _
    have hrecv2 : evalOperand st₂.regs recv = some (.ptr (ρ.fwd u)) := by
      rw [← evalOperand_rename heq.regs_iso recv, hrecv]; rfl
    refine ⟨_, ρ, CoreStep.clearSlotPtr (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hrecv2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := heq.regs_iso, ownedMult_eq := heq.ownedMult_eq,
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso,
      heap_reach_iso := execClearSlot_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso hu_reach hu1 hslot }
  | clearSlotNull hret hblk hinst hop hrecv =>
    rename_i _ _ recv _
    have hrecv2 : evalOperand st₂.regs recv = some .null := by
      rw [← evalOperand_rename heq.regs_iso recv, hrecv]; rfl
    refine ⟨_, ρ, CoreStep.clearSlotNull (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hrecv2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := heq.regs_iso, ownedMult_eq := heq.ownedMult_eq,
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso,
      heap_reach_iso := heq.heap_reach_iso }
  | scalarOp hret hblk hinst hop hdst hl hr =>
    rename_i _ _ dst bop lhs rhs a b
    have hl2 : evalOperand st₂.regs lhs = some (.scalar a) := by
      rw [← evalOperand_rename heq.regs_iso lhs, hl]; rfl
    have hr2 : evalOperand st₂.regs rhs = some (.scalar b) := by
      rw [← evalOperand_rename heq.regs_iso rhs, hr]; rfl
    refine ⟨_, ρ, CoreStep.scalarOp (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst hl2 hr2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename heq.regs_iso dst (.scalar (bop.eval a b)),
      ownedMult_eq := by rw [heq.ownedMult_eq], extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | zeroInit hret hblk hinst hop hdst =>
    rename_i _ _ dst
    refine ⟨_, ρ, CoreStep.zeroInit (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst) hop hdst, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename heq.regs_iso dst .null,
      ownedMult_eq := by rw [heq.ownedMult_eq], extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | call hret hblk hinst hop hargsLen hargsEval hargsReach hcall =>
    rename_i _ inst fid args abi argVals heap₁' rv₁ wT₁' nO₁' nW₁'
    obtain ⟨heap₂', wT₂', nO₂', nW₂', ρ', hcall2, hheq', hext', hfix⟩ :=
      horacle.obs_iso_reach fid argVals abi inst.dstTy
        st₁.heap st₂.heap st₁.extRoots st₂.extRoots st₁.weakTys st₂.weakTys
        st₁.nextObj st₂.nextObj st₁.nextWeak st₂.nextWeak
        heap₁' rv₁ wT₁' nO₁' nW₁' ρ
        hwf₁ hwf₂ heq.heap_reach_iso heq.extRoots_iso hargsReach hcall
    have hargsEval2 : ∀ i, i < args.length →
        args[i]?.bind (evalOperand st₂.regs) = (argVals.map (CoreVal.rename ρ))[i]? := by
      intro i hi
      have h1 := hargsEval i hi
      rw [List.getElem?_map, ← h1]
      cases harg : args[i]? with
      | none => rfl
      | some op => exact (evalOperand_rename heq.regs_iso op).symm
    have hregs_old' : ∀ r, (st₁.regs r).map (CoreVal.rename ρ') = st₂.regs r := by
      intro r
      rw [← heq.regs_iso r]
      cases hrv : st₁.regs r with
      | none => rfl
      | some v =>
        cases v with
        | null | scalar _ | weak _ => rfl
        | ptr x => simp [CoreVal.rename, hfix x (hb₁.2.1 r x hrv)]
    refine ⟨_, ρ', CoreStep.call (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop (by simp [hargsLen]) hargsEval2 hcall2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := fun r => by
        unfold stepCallRegs
        cases inst.dst with
        | none => exact hregs_old' r
        | some d => exact setReg_rename hregs_old' d rv₁ r
      ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_iso := hext',
      returned_iso := by rw [hret, hret_none hret]; rfl,
      heap_reach_iso := hheq' }
  | jump hret hblk hend hterm htarget happly =>
    obtain ⟨regs₂', happly2, hregs'⟩ := applyBranchArgs_rename heq.regs_iso happly
    refine ⟨_, ρ, CoreStep.jump (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hend)
      hterm htarget (heq.ownedMult_eq ▸ happly2), ?_⟩
    exact {
      blk_eq := rfl, idx_eq := rfl, regs_iso := hregs', ownedMult_eq := rfl,
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso,
      heap_reach_iso := heq.heap_reach_iso }
  | condBranch hret hblk hend hterm hcond htarget happly =>
    rename_i _ _ cond n _ _ _ _ _ _
    have hcond2 : evalOperand st₂.regs cond = some (.scalar n) := by
      rw [← evalOperand_rename heq.regs_iso cond, hcond]; rfl
    obtain ⟨regs₂', happly2, hregs'⟩ := applyBranchArgs_rename heq.regs_iso happly
    refine ⟨_, ρ, CoreStep.condBranch (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hend)
      hterm hcond2 htarget (heq.ownedMult_eq ▸ happly2), ?_⟩
    exact {
      blk_eq := rfl, idx_eq := rfl, regs_iso := hregs', ownedMult_eq := rfl,
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso,
      heap_reach_iso := heq.heap_reach_iso }
  | ret hret hblk hend hterm heval =>
    rename_i _ val rv
    have heval2 : evalOperand st₂.regs val = some (rv.rename ρ) := by
      rw [← evalOperand_rename heq.regs_iso val, heval]; rfl
    refine ⟨_, ρ, CoreStep.ret (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hend)
      hterm heval2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_iso := heq.regs_iso,
      ownedMult_eq := heq.ownedMult_eq, extRoots_iso := heq.extRoots_iso,
      returned_iso := rfl, heap_reach_iso := heq.heap_reach_iso }

/-- Asynchronous GC-stuttering bisimulation trace modulo dynamic fresh-object `ObjRenaming` `ρ`. -/
inductive AsyncGCIsoTrace (TG : TypeGraph) (oracle : CallOracle) (fn : CoreFunction) :
    List ExecState → List ExecState → ObjRenaming → Prop where
  | single {st₁ st₂ : ExecState} {ρ : ObjRenaming} (heq : ExecReachObsIso TG ρ st₁ st₂) :
      AsyncGCIsoTrace TG oracle fn [st₁] [st₂] ρ
  | mutatorStep {tr₁ tr₂ : List ExecState} {st₁ st₁' st₂ st₂' : ExecState} {ρ ρ' : ObjRenaming} :
      AsyncGCIsoTrace TG oracle fn (tr₁ ++ [st₁]) (tr₂ ++ [st₂]) ρ →
      CoreStep TG oracle true fn st₁ st₁' →
      CoreStep TG oracle false fn st₂ st₂' →
      ExecReachObsIso TG ρ' st₁' st₂' →
      AsyncGCIsoTrace TG oracle fn (tr₁ ++ [st₁, st₁']) (tr₂ ++ [st₂, st₂']) ρ'
  | gcLeft {tr₁ tr₂ : List ExecState} {st₁ st₁' st₂ : ExecState} {ρ : ObjRenaming} :
      AsyncGCIsoTrace TG oracle fn (tr₁ ++ [st₁]) (tr₂ ++ [st₂]) ρ →
      GCStep TG oracle true fn st₁ st₁' →
      ExecReachObsIso TG ρ st₁' st₂ →
      AsyncGCIsoTrace TG oracle fn (tr₁ ++ [st₁, st₁']) (tr₂ ++ [st₂]) ρ
  | gcRight {tr₁ tr₂ : List ExecState} {st₁ st₂ st₂' : ExecState} {ρ : ObjRenaming} :
      AsyncGCIsoTrace TG oracle fn (tr₁ ++ [st₁]) (tr₂ ++ [st₂]) ρ →
      GCStep TG oracle false fn st₂ st₂' →
      ExecReachObsIso TG ρ st₁ st₂' →
      AsyncGCIsoTrace TG oracle fn (tr₁ ++ [st₁]) (tr₂ ++ [st₂, st₂']) ρ

theorem AsyncGCIsoTrace.nonempty {TG : TypeGraph} {oracle : CallOracle} {fn : CoreFunction}
    {tr₁ tr₂ : List ExecState} {ρ : ObjRenaming} (h : AsyncGCIsoTrace TG oracle fn tr₁ tr₂ ρ) :
    tr₁ ≠ [] ∧ tr₂ ≠ [] := by
  cases h with
  | single => exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
  | mutatorStep | gcLeft | gcRight =>
    exact ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
           List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)⟩

theorem AsyncGCIsoTrace.last_iso {TG : TypeGraph} {oracle : CallOracle} {fn : CoreFunction}
    {tr₁ tr₂ : List ExecState} {ρ : ObjRenaming} (h : AsyncGCIsoTrace TG oracle fn tr₁ tr₂ ρ) :
    ExecReachObsIso TG ρ (tr₁.getLast h.nonempty.1) (tr₂.getLast h.nonempty.2) := by
  cases h with
  | single heq => simpa using heq
  | mutatorStep _ _ _ heq' | gcLeft _ _ heq' | gcRight _ _ heq' =>
    simpa [List.getLast_append_of_ne_nil] using heq'

private theorem theorem_2B_async_gc_iso_inject_right_list {TG : TypeGraph} {oracle : CallOracle}
    {fn : CoreFunction} :
    List (Bool × SurvivorOperator TG) →
      ∀ {tr₁ tr₂_init : List ExecState} {st₂ : ExecState} {ρ : ObjRenaming},
      CoreTrace TG oracle false fn (tr₂_init ++ [st₂]) →
      AsyncGCIsoTrace TG oracle fn tr₁ (tr₂_init ++ [st₂]) ρ →
      WF TG st₂.heap →
      ExecObjBounded st₂ →
      ∃ tr₂_ext st₂',
        CoreTrace TG oracle false fn (tr₂_ext ++ [st₂']) ∧
        AsyncGCIsoTrace TG oracle fn tr₁ (tr₂_ext ++ [st₂']) ρ ∧
        WF TG st₂'.heap ∧
        ExecObjBounded st₂' := by
  intro sched
  induction sched with
  | nil =>
    intro tr₁ tr₂_init st₂ ρ ht₂ hbisim hwf₂ hb₂
    exact ⟨tr₂_init, st₂, ht₂, hbisim, hwf₂, hb₂⟩
  | cons item rest ih =>
    intro tr₁ tr₂_init st₂ ρ ht₂ hbisim hwf₂ hb₂
    by_cases hret : st₂.returned = none
    · obtain ⟨tr₁_init, st₁, htr1_eq⟩ := list_exists_append_last tr₁ hbisim.nonempty.1
      have hbisim1 : AsyncGCIsoTrace TG oracle fn (tr₁_init ++ [st₁]) (tr₂_init ++ [st₂]) ρ :=
        htr1_eq ▸ hbisim
      have heq_last : ExecReachObsIso TG ρ st₁ st₂ := by
        have h := hbisim1.last_iso
        simpa [List.getLast_append_of_ne_nil] using h
      let st₂_gc : ExecState :=
        { st₂ with heap := if item.1 then (majorGC TG item.2 st₂.heap).1 else (minorGC TG item.2 st₂.heap).1 }
      let hgc : GCStep TG oracle false fn st₂ st₂_gc := by
        cases hkind : item.1 with
        | true => simpa [st₂_gc, hkind] using GCStep.majorGC (TG := TG) (oracle := oracle) (elideMode := false) (fn := fn) item.2 hret
        | false => simpa [st₂_gc, hkind] using GCStep.minorGC (TG := TG) (oracle := oracle) (elideMode := false) (fn := fn) item.2 hret
      obtain ⟨heq', hwf₂', hb₂_fn⟩ := theorem_2B_async_gc_iso_stutter_right hwf₂ heq_last hgc
      have ht₂' : CoreTrace TG oracle false fn ((tr₂_init ++ [st₂]) ++ [st₂_gc]) := by
        simpa [List.append_assoc] using CoreTrace.snoc ht₂ hgc.toCoreStep
      have hbisim' : AsyncGCIsoTrace TG oracle fn tr₁ ((tr₂_init ++ [st₂]) ++ [st₂_gc]) ρ := by
        rw [htr1_eq]
        simpa [List.append_assoc] using AsyncGCIsoTrace.gcRight hbisim1 hgc heq'
      exact ih ht₂' hbisim' hwf₂' (hb₂_fn hb₂)
    · exact ⟨tr₂_init, st₂, ht₂, hbisim, hwf₂, hb₂⟩

/-- **Theorem 2B Modulo Fresh-Object Identity Renaming (`theorem_2B_async_gc_obs_iso`)**:
    Starting from ANY two `ExecReachObsIso TG ρ₀ st₁₀ st₂₀` states (even with `st₁₀.nextObj ≠ st₂₀.nextObj`
    and distinct initial allocator bases!), for ANY strong-fragment `elideMode = true` trace `tr₁`
    with arbitrary left-side `MinorGC`/`MajorGC` steps and ANY independent right-side GC schedule
    `rightSched`, under `CallOracleIsoSound`, there exist a matching `elideMode = false` trace `tr₂`
    and final fresh-object bijection `ρ_final : ObjRenaming` such that:
    1. `CoreTrace TG oracle false fn tr₂`;
    2. `AsyncGCIsoTrace TG oracle fn tr₁ tr₂ ρ_final`;
    3. Final states satisfy `ExecReachObsIso TG ρ_final last₁ last₂` — identical PC, isomorphic
       reachable heap graphs, AND strictly identical concrete scalar outputs (`∀ n, last₁.returned = some (.scalar n) ↔ last₂.returned = some (.scalar n)`)! -/
theorem theorem_2B_async_gc_obs_iso {TG : TypeGraph} {oracle : CallOracle} {fn : CoreFunction}
    (horacle : CallOracleIsoSound TG oracle)
    (hwf_step2 : ∀ st st',
      WF TG st.heap → ExecObjBounded st → CoreStep TG oracle false fn st st' →
      WF TG st'.heap ∧ ExecObjBounded st')
    (rightSched : Nat → List (Bool × SurvivorOperator TG))
    {tr₁ : List ExecState} {st₂₀ : ExecState} {ρ₀ : ObjRenaming}
    (ht₁ : CoreTrace TG oracle true fn tr₁)
    (hwf₁ : ∀ i (hi : i < tr₁.length), WF TG tr₁[i].heap ∧ ExecObjBounded tr₁[i])
    (hinit_wf2 : WF TG st₂₀.heap ∧ ExecObjBounded st₂₀)
    (hinit_iso : ExecReachObsIso TG ρ₀ (tr₁[0]'(by cases ht₁ <;> simp)) st₂₀)
    (hsteps₁ : ∀ i (hi : i + 1 < tr₁.length),
      StrongSafeCoreStep TG oracle true fn (tr₁[i]'(Nat.lt_of_succ_lt hi)) tr₁[i + 1] ∨
      GCStep TG oracle true fn (tr₁[i]'(Nat.lt_of_succ_lt hi)) tr₁[i + 1]) :
    ∃ tr₂ ρ_final, CoreTrace TG oracle false fn tr₂ ∧
      AsyncGCIsoTrace TG oracle fn tr₁ tr₂ ρ_final ∧
      ∃ (hne₁ : tr₁ ≠ []) (hne₂ : tr₂ ≠ []),
        ExecReachObsIso TG ρ_final (tr₁.getLast hne₁) (tr₂.getLast hne₂) ∧
        (∀ n : Int, (tr₁.getLast hne₁).returned = some (.scalar n) ↔
          (tr₂.getLast hne₂).returned = some (.scalar n)) := by
  suffices haux : ∃ tr₂_init st₂ ρ,
      CoreTrace TG oracle false fn (tr₂_init ++ [st₂]) ∧
      AsyncGCIsoTrace TG oracle fn tr₁ (tr₂_init ++ [st₂]) ρ ∧
      WF TG st₂.heap ∧ ExecObjBounded st₂ by
    obtain ⟨tr₂_init, st₂, ρ, ht₂, hbisim, _, _⟩ := haux
    have hlast := hbisim.last_iso
    exact ⟨tr₂_init ++ [st₂], ρ, ht₂, hbisim, hbisim.nonempty.1, hbisim.nonempty.2,
      hlast, fun n => hlast.returned_scalar_iff n⟩
  induction ht₁ with
  | single st =>
    obtain ⟨tr₂_ext, st₂', ht₂', hb', hwf2', hbd2'⟩ :=
      theorem_2B_async_gc_iso_inject_right_list (tr₂_init := []) (st₂ := st₂₀) (rightSched 0)
        (CoreTrace.single st₂₀) (AsyncGCIsoTrace.single hinit_iso) hinit_wf2.1 hinit_wf2.2
    exact ⟨tr₂_ext, st₂', ρ₀, ht₂', hb', hwf2', hbd2'⟩
  | @snoc tr st st' htr _ ih =>
    have hwf_prev : ∀ i (hi : i < (tr ++ [st]).length),
        WF TG (tr ++ [st])[i].heap ∧ ExecObjBounded (tr ++ [st])[i] := by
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
    have hinit_prev : ExecReachObsIso TG ρ₀ ((tr ++ [st])[0]'(by simp)) st₂₀ := by
      have hget : (tr ++ [st])[0]'(by simp) = (tr ++ [st, st'])[0]'(by simp) := by
        cases tr with
        | nil => rfl
        | cons _ _ => rfl
      rw [hget]; exact hinit_iso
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
    obtain ⟨tr₂_init, st₂, ρ, ht₂, hbisim, hwf2, hb2⟩ := ih hwf_prev hinit_prev hsteps_prev
    have h1_last : WF TG st.heap ∧ ExecObjBounded st := by
      have h := hwf_prev tr.length (by simp)
      rw [List.getElem_append_right (Nat.le_refl _)] at h
      simpa using h
    have heq_last : ExecReachObsIso TG ρ st st₂ := by
      have h := hbisim.last_iso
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
    · obtain ⟨st₂', ρ', hstep2, heq'⟩ :=
        theorem_2B_strong_iso_step horacle h1_last.1 hwf2 h1_last.2 hb2 heq_last hstrong
      obtain ⟨hwf2', hb2'⟩ := hwf_step2 st₂ st₂' hwf2 hb2 hstep2
      have ht₂' : CoreTrace TG oracle false fn ((tr₂_init ++ [st₂]) ++ [st₂']) := by
        simpa [List.append_assoc] using CoreTrace.snoc ht₂ hstep2
      have hbisim' : AsyncGCIsoTrace TG oracle fn (tr ++ [st, st']) ((tr₂_init ++ [st₂]) ++ [st₂']) ρ' := by
        simpa [List.append_assoc] using AsyncGCIsoTrace.mutatorStep hbisim hstrong.toCoreStep hstep2 heq'
      obtain ⟨tr₂_ext, st₂'', ht_res, hb_res, hwf_res, hb_res2⟩ :=
        theorem_2B_async_gc_iso_inject_right_list (rightSched (tr.length + 1)) ht₂' hbisim' hwf2' hb2'
      exact ⟨tr₂_ext, st₂'', ρ', ht_res, hb_res, hwf_res, hb_res2⟩
    · obtain ⟨heq', _, _⟩ := theorem_2B_async_gc_iso_stutter_left h1_last.1 heq_last hgc
      obtain ⟨tr₂_ext, st₂'', ht_res, hb_res, hwf_res, hb_res2⟩ :=
        theorem_2B_async_gc_iso_inject_right_list (rightSched (tr.length + 1))
          ht₂ (AsyncGCIsoTrace.gcLeft hbisim hgc heq') hwf2 hb2
      exact ⟨tr₂_ext, st₂'', ρ, ht_res, hb_res, hwf_res, hb_res2⟩

end ObjRenamingIsoSection

/-! ## 8. Mechanized 5-Line Weak-Reference Self-Loop Separation Counterexample -/

section WeakSelfLoopSeparationSection

/-- **5-Line Weak-Reference Self-Loop Core-IR Function (`weakSelfLoopFn`)**:
    ```
    0: r0 = alloc(Node)               -- x = alloc()
    1: r0.slot0 = r0 [barrier, copy]  -- x.next = x  (normal barrier, ZERO elided barriers!)
    2: r1 = weak_downgrade(r0)        -- w = weak(x)
    3: release(r0)                    -- drop_root(x)
    4: r2 = weak_upgrade(r1)          -- y = weak_upgrade(w)
    T: ret r2                         -- return y (null/false vs non-null/true!)
    ``` -/
def weakSelfLoopFn : CoreFunction where
  params := []
  retTy := .nominal 1
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 0, .nominal 1, .alloc 1, 0, 1⟩,
        ⟨none, .scalar, .fieldStore (.reg 0) 0 (.reg 0) .copy .barrier, 1, 2⟩,
        ⟨some 1, .weak (some 1), .weakDowngrade (.reg 0), 2, 3⟩,
        ⟨none, .scalar, .release (.reg 0), 3, 4⟩,
        ⟨some 2, .nominal 1, .weakUpgrade (.reg 1), 4, 5⟩
      ]
      term := .ret (.reg 2) }
  ]
  numRegs := 3
  regTy := fun r => if r == 1 then .weak (some 1) else .nominal 1
  regDef := fun r =>
    if r == 0 then some (.inst ⟨0, 0⟩)
    else if r == 1 then some (.inst ⟨0, 2⟩)
    else if r == 2 then some (.inst ⟨0, 4⟩)
    else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ _ => .uninit

/-- `weakSelfLoopFn` passes the full Core-IR static checker `checkFunction` (R1–R8) with ZERO elided barriers. -/
theorem weakSelfLoopFn_checked :
    checkFunction weakLoopTG weakLoopFS weakSelfLoopFn = true := by
  decide

/-- Initial empty execution state for `weakSelfLoopFn`. -/
def weakLoopInitExec : ExecState where
  blk := 0
  idx := 0
  regs := fun _ => none
  ownedMult := fun _ => 0
  extRoots := fun _ => 0
  weakTys := fun _ => none
  heap := initState
  nextObj := 0
  nextWeak := 0
  returned := none

/-- Step 0 (`x = alloc()`): allocates cyclic `Node` `0`. -/
def weakLoopExec1 : ExecState :=
  { weakLoopInitExec with
    idx := 1
    regs := setReg weakLoopInitExec.regs 0 (.ptr 0)
    ownedMult := setMult weakLoopInitExec.ownedMult 0 1
    heap := execAlloc weakLoopTG initState 0 (by simp [initState]) 1
    nextObj := 1 }

/-- Step 1 (`x.next = x` with normal `.barrier`, identical under both `elideMode = true` and `false`). -/
def weakLoopExec2 : ExecState :=
  { weakLoopExec1 with
    idx := 2
    ownedMult := stepFieldStoreMult weakSelfLoopFn weakLoopExec1.ownedMult (.reg 0) .copy
    heap := execStoreCopy weakLoopTG weakLoopExec1.heap 0 0 (Val.ptr 0) .barrier }

private theorem weakLoopExec2_isArc0 : weakLoopExec2.heap.isArc 0 = true := by decide
private theorem weakLoopExec2_freshW0 : (0 : WeakId) ∉ weakLoopExec2.heap.weakIds := by decide

/-- Step 2 (`w = weak(x)`): creates weak control block `0` targeting `some 0`. -/
def weakLoopExec3 : ExecState :=
  let res := execWeakDowngradeCore weakLoopExec2.heap 0 0 weakLoopExec2_freshW0 (some 1)
    weakLoopExec2.weakTys 0
  { weakLoopExec2 with
    idx := 3
    regs := setReg weakLoopExec2.regs 1 (.weak res.2.1)
    ownedMult := setMult weakLoopExec2.ownedMult 1 0
    weakTys := res.2.2.1
    heap := res.1
    nextWeak := res.2.2.2 }

/-- Step 3 (`drop_root(x)`): drops the last strong root on `0`; `0` survives with `rc = 1` via `0 -> 0`
    and `weakCB 0 = some ⟨some 0, 1⟩`, reaching the exact safe-point fork before `weak_upgrade(w)`. -/
def weakLoopForkExec : ExecState :=
  { weakLoopExec3 with
    idx := 4
    ownedMult := stepReleaseMult weakSelfLoopFn weakLoopExec3.ownedMult (.reg 0)
    heap := stepReleaseHeap weakLoopTG weakLoopExec3.heap (.ptr 0) }

private theorem weakLoopFork_liveIds : weakLoopForkExec.heap.liveIds = [0] := by decide
private theorem weakLoopFork_weakIds : weakLoopForkExec.heap.weakIds = [0] := by decide
private theorem weakLoopFork_sNew : weakLoopForkExec.heap.sNew = [0] := by decide
private theorem weakLoopFork_sOld : weakLoopForkExec.heap.sOld = [] := by decide
private theorem weakLoopFork_edges : (weakLoopForkExec.heap.G_heap weakLoopTG).edges = [⟨0, 0, 0⟩] := by decide
private theorem weakLoopFork_inDeg0 : inDeg (weakLoopForkExec.heap.G_heap weakLoopTG) 0 = 1 := by decide
private theorem weakLoopFork_roots0 : weakLoopForkExec.heap.roots 0 = 0 := by decide
private theorem weakLoopFork_weakCB0 : weakLoopForkExec.heap.weakCB 0 = some ⟨some 0, 1⟩ := by decide
private theorem weakLoopFork_isArc0 : weakLoopForkExec.heap.isArc 0 = true := by decide

private theorem weakLoopExec2_zOld :
    micro2_loadOld (micro1_copy weakLoopExec1.heap (Val.ptr 0)) 0 0 = some Val.null := by decide
private theorem weakLoopExec3_decRoot_isArc0 : (weakLoopExec3.heap.decRoot 0).isArc 0 = true := by decide
private theorem weakLoopExec3_decRoot_edges_len :
    ((weakLoopExec3.heap.decRoot 0).G_heap weakLoopTG).edges.length = 1 := by decide

private theorem weakLoopFork_heap_eq_setRc :
    weakLoopForkExec.heap = (weakLoopExec3.heap.decRoot 0).setRc 0 1 := by
  change execDropRoot weakLoopTG weakLoopExec3.heap 0 = _
  unfold execDropRoot; dsimp only
  simp only [weakLoopExec3_decRoot_isArc0, ite_true]
  unfold cascadeRelease; dsimp only
  rw [weakLoopExec3_decRoot_edges_len]
  change (cascadeReleaseFuel weakLoopTG 2 (weakLoopExec3.heap.decRoot 0) [0] [] 0 0).1 = _
  unfold cascadeReleaseFuel cascadeStep
  have h0_some : ((weakLoopExec3.heap.decRoot 0).heap 0).isSome = true := by decide
  cases hr : (weakLoopExec3.heap.decRoot 0).heap 0 with
  | none => simp [hr] at h0_some
  | some r =>
    have hrc : r.rc = 2 := by
      have : ((weakLoopExec3.heap.decRoot 0).heap 0).map ObjRecord.rc = some 2 := by decide
      rw [hr] at this; exact Option.some.inj this
    simp [hrc, cascadeReleaseFuel]

private theorem recordWitness_roots (σ : SafeState) (u : ObjId) : (σ.recordWitness u).roots = σ.roots := by
  unfold SafeState.recordWitness; split <;> rfl

private theorem recordWitness_slot_bind (σ : SafeState) (u : ObjId) (s : SlotId) :
    ((σ.recordWitness u).heap u).bind (fun r => r.slots s) = (σ.heap u).bind (fun r => r.slots s) := by
  unfold SafeState.recordWitness
  split
  · rfl
  · simp only [SafeState.updateObj, ite_true]
    cases σ.heap u <;> rfl

private theorem execWeakDowngrade_roots (σ : SafeState) (o : ObjId) (cbFresh : WeakId)
    (hfresh : cbFresh ∉ σ.weakIds) : (execWeakDowngrade σ o cbFresh hfresh).roots = σ.roots := by
  unfold execWeakDowngrade; split <;> rfl

private theorem execWeakDowngrade_slot_bind (σ : SafeState) (o : ObjId) (cbFresh : WeakId)
    (hfresh : cbFresh ∉ σ.weakIds) (s : SlotId) :
    ((execWeakDowngrade σ o cbFresh hfresh).heap o).bind (fun r => r.slots s) =
    (σ.heap o).bind (fun r => r.slots s) := by
  unfold execWeakDowngrade
  split
  · rfl
  · simp only [SafeState.updateObj, ite_true]
    cases σ.heap o <;> rfl

private theorem weakLoopFork_roots_zero (o : ObjId) : weakLoopForkExec.heap.roots o = 0 := by
  by_cases h0 : o = 0
  · subst h0; exact weakLoopFork_roots0
  · rw [weakLoopFork_heap_eq_setRc]
    change (weakLoopExec3.heap.decRoot 0).roots o = 0
    simp only [SafeState.decRoot, h0, ite_false]
    have h3 : weakLoopExec3.heap.roots = weakLoopExec2.heap.roots := by
      unfold weakLoopExec3 execWeakDowngradeCore; dsimp only
      split <;> exact execWeakDowngrade_roots ..
    have h2 : weakLoopExec2.heap.roots = weakLoopExec1.heap.roots := by
      unfold weakLoopExec2 execStoreCopy; dsimp only
      rw [weakLoopExec2_zOld]
      unfold micro4_releaseOld micro5_witnessBarrier; dsimp only
      split
      · rw [recordWitness_roots]
        unfold micro3_overwrite SafeState.setSlot SafeState.updateObj micro1_copy; dsimp only
        cases weakLoopExec1.heap.heap 0 with
        | none => rfl
        | some r => dsimp only; cases r.immortal <;> rfl
      · unfold micro3_overwrite SafeState.setSlot SafeState.updateObj micro1_copy; dsimp only
        cases weakLoopExec1.heap.heap 0 with
        | none => rfl
        | some r => dsimp only; cases r.immortal <;> rfl
    rw [h3, h2]
    simp [weakLoopExec1, weakLoopInitExec, execAlloc, initState, h0]

private theorem weakLoopFork_heap_none {o : ObjId} (hne : o ≠ 0) : weakLoopForkExec.heap.heap o = none := by
  cases h : weakLoopForkExec.heap.heap o with
  | none => rfl
  | some r =>
    have hmem : o ∈ weakLoopForkExec.heap.liveIds := (weakLoopForkExec.heap.heap_dom o).mp (by simp [h])
    rw [weakLoopFork_liveIds] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    exact absurd hmem hne

private theorem weakLoopFork_weakCB_none {cb : WeakId} (hne : cb ≠ 0) : weakLoopForkExec.heap.weakCB cb = none := by
  cases h : weakLoopForkExec.heap.weakCB cb with
  | none => rfl
  | some wr =>
    have hmem : cb ∈ weakLoopForkExec.heap.weakIds := (weakLoopForkExec.heap.weakCB_dom cb).mp (by simp [h])
    rw [weakLoopFork_weakIds] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    exact absurd hmem hne

private theorem weakLoopFork_heap0 :
    ∃ r0, weakLoopForkExec.heap.heap 0 = some r0 ∧
      r0.ty = 1 ∧ r0.rc = 1 ∧ r0.immortal = false ∧
      r0.hasWeak = true ∧ r0.inWitness = true ∧
      (∀ s, r0.slots s = if s = 0 then some (Val.ptr 0) else none) := by
  cases h : weakLoopForkExec.heap.heap 0 with
  | none =>
    have hm : (0 : ObjId) ∈ weakLoopForkExec.heap.liveIds := by rw [weakLoopFork_liveIds]; simp
    have hs := (weakLoopForkExec.heap.heap_dom 0).mpr hm
    simp [h] at hs
  | some r0 =>
    have hty : r0.ty = 1 := by
      have : (weakLoopForkExec.heap.heap 0).map ObjRecord.ty = some 1 := by decide
      rw [h] at this; exact Option.some.inj this
    have hrc : r0.rc = 1 := by
      have : (weakLoopForkExec.heap.heap 0).map ObjRecord.rc = some 1 := by decide
      rw [h] at this; exact Option.some.inj this
    have himm : r0.immortal = false := by
      have : (weakLoopForkExec.heap.heap 0).map ObjRecord.immortal = some false := by decide
      rw [h] at this; exact Option.some.inj this
    have hhw : r0.hasWeak = true := by
      have : (weakLoopForkExec.heap.heap 0).map ObjRecord.hasWeak = some true := by decide
      rw [h] at this; exact Option.some.inj this
    have hiw : r0.inWitness = true := by
      have : (weakLoopForkExec.heap.heap 0).map ObjRecord.inWitness = some true := by decide
      rw [h] at this; exact Option.some.inj this
    have hsl0 : r0.slots 0 = some (Val.ptr 0) := by
      have : (weakLoopForkExec.heap.heap 0).bind (fun r => r.slots 0) = some (Val.ptr 0) := by decide
      rw [h] at this; exact this
    have hsl : ∀ s, r0.slots s = if s = 0 then some (Val.ptr 0) else none := by
      intro s
      by_cases hs : s = 0
      · subst hs; simp [hsl0]
      · simp only [hs, ite_false]
        have hdom_all : ∀ s', s' ≠ 0 → (weakLoopForkExec.heap.heap 0).bind (fun r => r.slots s') = none := by
          intro s' hs'
          rw [weakLoopFork_heap_eq_setRc]
          have h4 : (((weakLoopExec3.heap.decRoot 0).setRc 0 1).heap 0).bind (fun r => r.slots s') =
              (weakLoopExec3.heap.heap 0).bind (fun r => r.slots s') := by
            simp only [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, ite_true]
            cases weakLoopExec3.heap.heap 0 <;> rfl
          have h3 : (weakLoopExec3.heap.heap 0).bind (fun r => r.slots s') =
              (weakLoopExec2.heap.heap 0).bind (fun r => r.slots s') := by
            unfold weakLoopExec3 execWeakDowngradeCore; dsimp only
            split <;> (dsimp only; exact execWeakDowngrade_slot_bind ..)
          have h2 : (weakLoopExec2.heap.heap 0).bind (fun r => r.slots s') =
              (weakLoopExec1.heap.heap 0).bind (fun r => r.slots s') := by
            unfold weakLoopExec2 execStoreCopy; dsimp only
            rw [weakLoopExec2_zOld]
            unfold micro4_releaseOld micro5_witnessBarrier; dsimp only
            have hmw : ∀ σ4 : SafeState,
                ((if σ4.isCycObj weakLoopTG 0 then σ4.recordWitness 0 else σ4).heap 0).bind (fun r => r.slots s') =
                (σ4.heap 0).bind (fun r => r.slots s') := by
              intro σ4; split
              · exact recordWitness_slot_bind σ4 0 s'
              · rfl
            rw [hmw]
            unfold micro3_overwrite SafeState.setSlot SafeState.updateObj; dsimp only
            simp only [ite_true]
            cases hm1 : (micro1_copy weakLoopExec1.heap (Val.ptr 0)).heap 0 with
            | none =>
              unfold micro1_copy at hm1; dsimp only at hm1
              cases h1 : weakLoopExec1.heap.heap 0 with
              | none => rfl
              | some r =>
                rw [h1] at hm1; dsimp only at hm1
                cases himm : r.immortal <;> simp [himm, SafeState.setRc, SafeState.updateObj, h1] at hm1
            | some rm =>
              simp only [Option.map_some, Option.bind_some, hs', ite_false]
              unfold micro1_copy at hm1; dsimp only at hm1
              cases h1 : weakLoopExec1.heap.heap 0 with
              | none => rw [h1] at hm1; dsimp only at hm1; rw [h1] at hm1; cases hm1
              | some r =>
                rw [h1] at hm1; dsimp only at hm1
                cases himm : r.immortal with
                | true => simp only [himm, ite_true] at hm1; rw [h1] at hm1; cases hm1; rfl
                | false =>
                  simp only [himm, Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj,
                    ite_true, h1, Option.map_some, Option.some.injEq] at hm1
                  subst hm1; rfl
          rw [h4, h3, h2]
          simp [weakLoopExec1, weakLoopInitExec, execAlloc, weakLoopTG, hs']
        have := hdom_all s hs
        rw [h] at this; exact this
    exact ⟨r0, rfl, hty, hrc, himm, hhw, hiw, hsl⟩

/-- The fork state `weakLoopForkExec.heap` satisfies full `WF weakLoopTG` (I1–I6),
    with zero roots (`roots = 0`), self-loop `inDeg 0 = 1`, and `SafeState.Unreachable weakLoopTG ... 0`! -/
theorem weakLoopFork_wf_and_unreachable :
    WF weakLoopTG weakLoopForkExec.heap ∧
    SafeState.Unreachable weakLoopTG weakLoopForkExec.heap 0 ∧
    (∀ o, ¬ SafeState.Reach_heap weakLoopTG weakLoopForkExec.heap o) := by
  obtain ⟨r0, hr0, hty0, hrc0, himm0, hhw0, hiw0, hsl0⟩ := weakLoopFork_heap0
  have hwf : WF weakLoopTG weakLoopForkExec.heap := {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; rw [hr0] at hr; cases hr
        rw [hsl0 s, hty0]
        by_cases hs : s = 0 <;> simp [weakLoopTG, hs]
      · rw [weakLoopFork_heap_none h0] at hr; cases hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; rw [hr0] at hr; cases hr
        rw [hrc0, weakLoopFork_inDeg0, weakLoopFork_roots0]
      · rw [weakLoopFork_heap_none h0] at hr; cases hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; rw [hr0] at hr; cases hr; rw [himm0] at himm; cases himm
      · rw [weakLoopFork_heap_none h0] at hr; cases hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; rw [hr0] at hr; cases hr; rw [hrc0]; exact Nat.le_refl 1
      · rw [weakLoopFork_heap_none h0] at hr; cases hr
    i3_root_closure := fun o ho => by
      rw [weakLoopFork_roots_zero o] at ho; omega
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; rw [hr0] at hr; cases hr
        rw [hsl0 s] at hval
        by_cases hs : s = 0
        · subst hs; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval
          subst hval; rw [weakLoopFork_liveIds]; simp
        · simp [hs] at hval
      · rw [weakLoopFork_heap_none h0] at hr; cases hr
    i3_weak_closure := fun cb wr hcb => by
      by_cases hc0 : cb = 0
      · subst hc0; rw [weakLoopFork_weakCB0] at hcb; cases hcb
        refine ⟨Nat.le_refl 1, fun o ho => ?_⟩
        simp only [Option.some.injEq] at ho; subst ho; exact weakLoopFork_isArc0
      · rw [weakLoopFork_weakCB_none hc0] at hcb; cases hcb
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; rw [hr0] at hr; cases hr
        rw [hhw0]; simp only [true_iff]
        refine ⟨0, ⟨some 0, 1⟩, weakLoopFork_weakCB0, rfl, fun cb' wr' hcb' _ => ?_⟩
        by_cases hc0 : cb' = 0
        · exact hc0
        · rw [weakLoopFork_weakCB_none hc0] at hcb'; cases hcb'
      · rw [weakLoopFork_heap_none h0] at hr; cases hr
    i4_disjoint := fun _ ⟨_, h2⟩ => by rw [weakLoopFork_sOld] at h2; cases h2
    i4_subset_cyc := fun o hw => by
      rcases hw with h1 | h2
      · rw [weakLoopFork_sNew] at h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; subst h1
        unfold SafeState.isCycObj; rw [hr0]; dsimp only; rw [hty0]; decide
      · rw [weakLoopFork_sOld] at h2; cases h2
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; rw [hr0] at hr; cases hr
        rw [hiw0]; simp [SafeState.witnesses, weakLoopFork_sNew, weakLoopFork_sOld]
      · rw [weakLoopFork_heap_none h0] at hr; cases hr
    i5_dfvs := fun v hcyc => by
      have hno_edge : ∀ e ∈ (inducedSubgraph (weakLoopForkExec.heap.G_heap weakLoopTG)
          (fun x => ¬ weakLoopForkExec.heap.witnesses x)).edges, False := by
        intro e he
        obtain ⟨he0, hns, _⟩ := mem_inducedSubgraph_edges.mp he
        rw [weakLoopFork_edges] at he0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he0; subst he0
        exact hns (Or.inl (by rw [weakLoopFork_sNew]; simp))
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; exact hno_edge e he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; exact hno_edge e he
    i6_prim_leaf_closure := fun _ _ _ _ _ _ hprim => by simp [weakLoopTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      rw [weakLoopFork_edges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      rw [hr0] at hru hrv; cases hru; cases hrv
      rw [hty0]
      exact ⟨rfl, 1, by decide, ⟨⟨1, (), 1⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }
  have hno_reach : ∀ o, ¬ SafeState.Reach_heap weakLoopTG weakLoopForkExec.heap o := by
    intro o ⟨_, r, hr, _⟩
    unfold SafeState.rootSupp at hr
    rw [weakLoopFork_roots_zero r] at hr; omega
  exact ⟨hwf, ⟨weakLoopFork_isArc0, hno_reach 0⟩, hno_reach⟩

/-- Common 4-step prefix trace (`alloc`, `fieldStore(.barrier)`, `weakDowngrade`, `release`) valid
    for ANY `oracle` and ANY `elideMode : Bool` (no barrier is even elided!). -/
theorem weakLoopFork_prefix_trace (oracle : CallOracle) (em : Bool) :
    CoreTrace weakLoopTG oracle em weakSelfLoopFn
      [weakLoopInitExec, weakLoopExec1, weakLoopExec2, weakLoopExec3, weakLoopForkExec] := by
  have ht0 : CoreTrace weakLoopTG oracle em weakSelfLoopFn [weakLoopInitExec] :=
    CoreTrace.single weakLoopInitExec
  have hs0 : CoreStep weakLoopTG oracle em weakSelfLoopFn weakLoopInitExec weakLoopExec1 :=
    CoreStep.alloc rfl rfl rfl rfl rfl (by simp [weakLoopInitExec, initState])
  have ht1 : CoreTrace weakLoopTG oracle em weakSelfLoopFn [weakLoopInitExec, weakLoopExec1] :=
    CoreTrace.snoc (tr := []) ht0 hs0
  have hpol : stepFieldStorePtrHeap weakLoopTG em weakLoopExec1.heap 0 0 (.ptr 0) .copy .barrier =
      execStoreCopy weakLoopTG weakLoopExec1.heap 0 0 (Val.ptr 0) .barrier := by
    unfold stepFieldStorePtrHeap effectiveStorePolicy
    cases em <;> rfl
  have hs1 : CoreStep weakLoopTG oracle em weakSelfLoopFn weakLoopExec1 weakLoopExec2 := by
    have h := CoreStep.fieldStorePtr (TG := weakLoopTG) (oracle := oracle) (elideMode := em)
      (fn := weakSelfLoopFn) (st := weakLoopExec1) rfl rfl rfl rfl rfl rfl
    have hidx : weakLoopExec1.idx + 1 = 2 := rfl
    simpa [weakLoopExec2, hpol, hidx] using h
  have ht2 : CoreTrace weakLoopTG oracle em weakSelfLoopFn [weakLoopInitExec, weakLoopExec1, weakLoopExec2] :=
    CoreTrace.snoc (tr := [weakLoopInitExec]) ht1 hs1
  have hs2 : CoreStep weakLoopTG oracle em weakSelfLoopFn weakLoopExec2 weakLoopExec3 :=
    CoreStep.weakDowngradePtr rfl rfl rfl rfl rfl rfl rfl weakLoopExec2_isArc0 weakLoopExec2_freshW0
  have ht3 : CoreTrace weakLoopTG oracle em weakSelfLoopFn
      [weakLoopInitExec, weakLoopExec1, weakLoopExec2, weakLoopExec3] :=
    CoreTrace.snoc (tr := [weakLoopInitExec, weakLoopExec1]) ht2 hs2
  have hs3 : CoreStep weakLoopTG oracle em weakSelfLoopFn weakLoopExec3 weakLoopForkExec :=
    CoreStep.release rfl rfl rfl rfl rfl
  exact CoreTrace.snoc (tr := [weakLoopInitExec, weakLoopExec1, weakLoopExec2]) ht3 hs3

/-- **5-Line Weak-Reference Self-Loop Separation Counterexample (`theorem_2B_weak_self_loop_gc_vs_nogc_separation`)**:
    For `weakSelfLoopFn` (accepted by `checkFunction`, zero elided barriers), ANY admissible
    `SurvivorOperator U` (covering Base SSCC and Major-GC DFS-FVS uniformly), ANY `oracle`, and
    ANY `em₁ em₂ : Bool`:
    1. Both executions share the exact 4-step prefix to `weakLoopForkExec` (`roots = 0`, `inDeg 0 = 1`,
       `Unreachable 0`, `weakCB 0 = some ⟨some 0, 1⟩`);
    2. **Left branch (runs `MajorGC U` before `WeakUpgrade`)**: `MajorGC U` reclaims `0` and
       invalidates `weakCB 0` to `target = none`; prior to `WeakUpgrade`, `ExecReachObsEquiv`
       STILL holds between `st4_gc` and `weakLoopForkExec`; then `WeakUpgrade` returns `.null` and
       `Ret` halts with `returned = some .null` (`(returned != some .null) = false`) and `Reach = ∅`;
    3. **Right branch (skips GC before `WeakUpgrade`)**: `WeakUpgrade` sees `target = some 0`,
       **resurrects `0` into `Reach_heap`** (`roots 0 = 1`), and `Ret` halts with
       `returned = some (.ptr 0)` (`(returned != some .null) = true`);
    4. Therefore `st_gc_final.returned ≠ st_nogc_final.returned`,
       `¬ ExecReachObsEquiv weakLoopTG st_gc_final st_nogc_final`, AND even modulo ANY
       fresh-object identity renaming, `∀ ρ : ObjRenaming, ¬ ExecReachObsIso weakLoopTG ρ st_gc_final st_nogc_final`! -/
theorem theorem_2B_weak_self_loop_gc_vs_nogc_separation
    (U : SurvivorOperator weakLoopTG) (oracle : CallOracle) (em₁ em₂ : Bool) :
    ∃ (tr_gc tr_nogc : List ExecState) (st4_gc st_gc_final st_nogc_final : ExecState),
      CoreTrace weakLoopTG oracle em₁ weakSelfLoopFn tr_gc ∧
      CoreTrace weakLoopTG oracle em₂ weakSelfLoopFn tr_nogc ∧
      tr_gc.getLast? = some st_gc_final ∧
      tr_nogc.getLast? = some st_nogc_final ∧
      -- Immediately before `WeakUpgrade`, both sides have identical empty reachable heap!
      ExecReachObsEquiv weakLoopTG st4_gc weakLoopForkExec ∧
      -- Left (with `MajorGC U`): self-loop reclaimed, `weakCB 0` invalidated, returns `null` (`false`)
      0 ∉ st4_gc.heap.liveIds ∧
      st4_gc.heap.weakCB 0 = some ⟨none, 1⟩ ∧
      st_gc_final.returned = some .null ∧
      (st_gc_final.returned != some .null) = false ∧
      (∀ o, ¬ SafeState.Reach_heap weakLoopTG st_gc_final.heap o) ∧
      -- Right (without GC): self-loop alive, `WeakUpgrade` resurrects `0`, returns `ptr 0` (`true`)
      0 ∈ weakLoopForkExec.heap.liveIds ∧
      st_nogc_final.returned = some (.ptr 0) ∧
      (st_nogc_final.returned != some .null) = true ∧
      SafeState.Reach_heap weakLoopTG st_nogc_final.heap 0 ∧
      -- Irreconcilable observational divergence (even modulo arbitrary `ObjRenaming`!)
      st_gc_final.returned ≠ st_nogc_final.returned ∧
      ¬ ExecReachObsEquiv weakLoopTG st_gc_final st_nogc_final ∧
      (∀ ρ : ObjRenaming, ¬ ExecReachObsIso weakLoopTG ρ st_gc_final st_nogc_final) := by
  obtain ⟨hwf4, _, hno_reach4⟩ := weakLoopFork_wf_and_unreachable
  have hsound := theorem_2_majorGC_sound U hwf4
  have hcomp := theorem_3A_majorGC_complete U hwf4
  let σ_gc := (majorGC weakLoopTG U weakLoopForkExec.heap).1
  let st4_gc : ExecState := { weakLoopForkExec with heap := σ_gc }
  -- Prove `0 ∉ σ_gc.liveIds` via Theorem 3A completeness (`U(σ_gc) = ∅`).
  have h0_dead : 0 ∉ σ_gc.liveIds := by
    intro hmem
    have hsome : (σ_gc.heap 0).isSome := (σ_gc.heap_dom 0).mpr hmem
    cases hr : σ_gc.heap 0 with
    | none => simp [hr] at hsome
    | some r =>
      obtain ⟨r_old, hr_old, _, himm_eq, _, _⟩ := hsound.surv_pres 0 hmem r hr
      obtain ⟨r0, hr0, _, _, himm0, _, _, _⟩ := weakLoopFork_heap0
      rw [hr0] at hr_old; cases hr_old
      have harc : σ_gc.isArc 0 = true := by simp [SafeState.isArc, hr, himm_eq, himm0]
      have hreach_gc : SafeState.Reach_heap weakLoopTG σ_gc 0 := ((hcomp.2.2 0).mp harc).1
      exact hno_reach4 0 ((hsound.reach_iff 0).mp hreach_gc)
  have hcb_none : σ_gc.weakCB 0 = some ⟨none, 1⟩ := by
    rw [hsound.weakCB_spec 0, weakLoopFork_weakCB0]
    have hdead' : 0 ∉ (majorGC weakLoopTG U weakLoopForkExec.heap).1.liveIds := h0_dead
    simp [hdead']
  have hupg_gc_val : stepWeakUpgradeVal σ_gc 0 = .null := by
    simp [stepWeakUpgradeVal, hcb_none]
  have hupg_gc_heap : execWeakUpgrade σ_gc 0 = σ_gc := by
    simp [execWeakUpgrade, hcb_none]
  have hcb_reg : evalOperand st4_gc.regs (.reg 1) = some (.weak 0) := by
    change evalOperand weakLoopForkExec.regs (.reg 1) = some (.weak 0)
    decide
  -- Left trace: prefix -> MajorGC U -> WeakUpgrade (yields `.null`) -> Ret (`.null`).
  have hpre1 := weakLoopFork_prefix_trace oracle em₁
  have hstep_gc : CoreStep weakLoopTG oracle em₁ weakSelfLoopFn weakLoopForkExec st4_gc :=
    CoreStep.majorGC U rfl
  let st5_gc : ExecState :=
    { st4_gc with
      idx := 5
      regs := setReg st4_gc.regs 2 (stepWeakUpgradeVal σ_gc 0)
      ownedMult := setMult st4_gc.ownedMult 2 1
      heap := execWeakUpgrade σ_gc 0 }
  have hstep_upg_gc : CoreStep weakLoopTG oracle em₁ weakSelfLoopFn st4_gc st5_gc := by
    have h := CoreStep.weakUpgrade (TG := weakLoopTG) (oracle := oracle) (elideMode := em₁)
      (fn := weakSelfLoopFn) (st := st4_gc) rfl rfl rfl rfl rfl hcb_reg
    have hidx : st4_gc.idx + 1 = 5 := rfl
    have hty : (StaticTy.nominal 1).isStrongPtr = true := rfl
    simpa [st5_gc, hidx, hty] using h
  let st_gc_final : ExecState := { st5_gc with returned := some .null }
  have hstep_ret_gc : CoreStep weakLoopTG oracle em₁ weakSelfLoopFn st5_gc st_gc_final :=
    CoreStep.ret rfl rfl rfl rfl (by simp [st5_gc, evalOperand, setReg, hupg_gc_val])
  let tr_gc := [weakLoopInitExec, weakLoopExec1, weakLoopExec2, weakLoopExec3, weakLoopForkExec,
    st4_gc, st5_gc, st_gc_final]
  have ht_gc : CoreTrace weakLoopTG oracle em₁ weakSelfLoopFn tr_gc :=
    CoreTrace.snoc (tr := [weakLoopInitExec, weakLoopExec1, weakLoopExec2, weakLoopExec3, weakLoopForkExec, st4_gc])
      (CoreTrace.snoc (tr := [weakLoopInitExec, weakLoopExec1, weakLoopExec2, weakLoopExec3, weakLoopForkExec])
        (CoreTrace.snoc (tr := [weakLoopInitExec, weakLoopExec1, weakLoopExec2, weakLoopExec3]) hpre1 hstep_gc)
        hstep_upg_gc)
      hstep_ret_gc
  -- Right trace: prefix -> WeakUpgrade (yields `.ptr 0`, resurrects `0`!) -> Ret (`.ptr 0`).
  have hpre2 := weakLoopFork_prefix_trace oracle em₂
  have hupg_nogc_val : stepWeakUpgradeVal weakLoopForkExec.heap 0 = .ptr 0 := by
    simp [stepWeakUpgradeVal, weakLoopFork_weakCB0]
  let st5_nogc : ExecState :=
    { weakLoopForkExec with
      idx := 5
      regs := setReg weakLoopForkExec.regs 2 (stepWeakUpgradeVal weakLoopForkExec.heap 0)
      ownedMult := setMult weakLoopForkExec.ownedMult 2 1
      heap := execWeakUpgrade weakLoopForkExec.heap 0 }
  have hstep_upg_nogc : CoreStep weakLoopTG oracle em₂ weakSelfLoopFn weakLoopForkExec st5_nogc := by
    have h := CoreStep.weakUpgrade (TG := weakLoopTG) (oracle := oracle) (elideMode := em₂)
      (fn := weakSelfLoopFn) (st := weakLoopForkExec) rfl rfl rfl rfl rfl hcb_reg
    have hidx : weakLoopForkExec.idx + 1 = 5 := rfl
    have hty : (StaticTy.nominal 1).isStrongPtr = true := rfl
    simpa [st5_nogc, hidx, hty] using h
  let st_nogc_final : ExecState := { st5_nogc with returned := some (.ptr 0) }
  have hstep_ret_nogc : CoreStep weakLoopTG oracle em₂ weakSelfLoopFn st5_nogc st_nogc_final :=
    CoreStep.ret rfl rfl rfl rfl (by simp [st5_nogc, evalOperand, setReg, hupg_nogc_val])
  let tr_nogc := [weakLoopInitExec, weakLoopExec1, weakLoopExec2, weakLoopExec3, weakLoopForkExec,
    st5_nogc, st_nogc_final]
  have ht_nogc : CoreTrace weakLoopTG oracle em₂ weakSelfLoopFn tr_nogc :=
    CoreTrace.snoc (tr := [weakLoopInitExec, weakLoopExec1, weakLoopExec2, weakLoopExec3, weakLoopForkExec])
      (CoreTrace.snoc (tr := [weakLoopInitExec, weakLoopExec1, weakLoopExec2, weakLoopExec3]) hpre2 hstep_upg_nogc)
      hstep_ret_nogc
  -- Observational equivalence immediately before `WeakUpgrade`:
  have heq_before : ExecReachObsEquiv weakLoopTG st4_gc weakLoopForkExec := {
    blk_eq := rfl, idx_eq := rfl, regs_eq := rfl, ownedMult_eq := rfl, extRoots_eq := rfl,
    weakTys_eq := rfl, nextObj_eq := rfl, nextWeak_eq := rfl, returned_eq := rfl,
    heap_reach_eq := (majorGC_reachObsEquiv U hwf4).symm
  }
  -- Left final heap has empty `Reach_heap`:
  have hno_reach_gc : ∀ o, ¬ SafeState.Reach_heap weakLoopTG st_gc_final.heap o := by
    intro o ho
    change SafeState.Reach_heap weakLoopTG (execWeakUpgrade σ_gc 0) o at ho
    rw [hupg_gc_heap] at ho
    exact hno_reach4 o ((hsound.reach_iff o).mp ho)
  -- Right final heap resurrected `0` into `Reach_heap`:
  have hreach_nogc : SafeState.Reach_heap weakLoopTG st_nogc_final.heap 0 := by
    change SafeState.Reach_heap weakLoopTG (execWeakUpgrade weakLoopForkExec.heap 0) 0
    have hadd : execWeakUpgrade weakLoopForkExec.heap 0 = execAddRoot weakLoopForkExec.heap 0 := by
      simp [execWeakUpgrade, weakLoopFork_weakCB0]
    rw [hadd]
    obtain ⟨r0, hr0, _, _, himm0, _, _, _⟩ := weakLoopFork_heap0
    have hlive_add : (0 : ObjId) ∈ (execAddRoot weakLoopForkExec.heap 0).liveIds := by
      unfold execAddRoot; rw [hr0]; dsimp only; rw [himm0]
      simp [SafeState.setRc, SafeState.updateObj, SafeState.incRoot, weakLoopFork_liveIds]
    have hroot_add : (execAddRoot weakLoopForkExec.heap 0).rootSupp 0 := by
      unfold SafeState.rootSupp execAddRoot; rw [hr0]; dsimp only; rw [himm0]
      simp [SafeState.setRc, SafeState.updateObj, SafeState.incRoot]
    exact ⟨hlive_add, 0, hroot_add, Reach.refl 0⟩
  refine ⟨tr_gc, tr_nogc, st4_gc, st_gc_final, st_nogc_final,
    ht_gc, ht_nogc, rfl, rfl, heq_before, h0_dead, hcb_none, rfl, rfl, hno_reach_gc,
    (by rw [weakLoopFork_liveIds]; simp), rfl, rfl, hreach_nogc,
    (fun h => by cases h),
    (fun heq => by have := heq.returned_eq; cases this),
    (fun ρ hiso => by
      have := (hiso.returned_null_iff).mp rfl
      cases this)⟩

/-- **Irrecoverability After `MajorGC` Invalidation (`theorem_weak_self_loop_no_gc_recovery`)**:
    Once `MajorGC` has invalidated `weakCB 0` (`target = none`), NO subsequent sequence of
    asynchronous `MinorGC`/`MajorGC` steps can ever restore `weakCB 0.target` — proving that even
    allowing arbitrary GC stuttering cannot recover bisimulation once `WeakUpgrade` is included! -/
theorem theorem_weak_self_loop_no_gc_recovery :
    ∀ (gcs : List (Bool × SurvivorOperator weakLoopTG)) {σ : SafeState},
      WF weakLoopTG σ →
      σ.weakCB 0 = some ⟨none, 1⟩ →
      let σ' := gcs.foldl (fun s p => if p.1 then (majorGC weakLoopTG p.2 s).1 else (minorGC weakLoopTG p.2 s).1) σ
      WF weakLoopTG σ' ∧ σ'.weakCB 0 = some ⟨none, 1⟩ ∧ stepWeakUpgradeVal σ' 0 = .null := by
  intro gcs
  induction gcs with
  | nil =>
    intro σ hwf hcb
    exact ⟨hwf, hcb, by simp [stepWeakUpgradeVal, hcb]⟩
  | cons p rest ih =>
    intro σ hwf hcb
    dsimp only [List.foldl]
    cases hp : p.1 with
    | true =>
      have hs := theorem_2_majorGC_sound p.2 hwf
      have hcb' : (majorGC weakLoopTG p.2 σ).1.weakCB 0 = some ⟨none, 1⟩ := by
        rw [hs.weakCB_spec 0, hcb]; rfl
      exact ih hs.wf' hcb'
    | false =>
      have hs := theorem_2_minorGC_sound p.2 hwf
      have hsr := (theorem_2_collectRound_sound p.2 hwf false (fun _ => False)).toMulti
      have hcb' : (minorGC weakLoopTG p.2 σ).1.weakCB 0 = some ⟨none, 1⟩ := by
        change (collectRound weakLoopTG p.2 σ false (fun _ => False)).1.weakCB 0 = some ⟨none, 1⟩
        rw [hsr.weakCB_spec 0, hcb]; rfl
      exact ih hs.1 hcb'

/-- **Explicit Distinction: No User-Finalizer Resurrection vs. `WeakUpgrade` Resurrection**:
    1. *(No User-Finalizer Resurrection during GC)*: For EVERY well-formed heap `σ` and EVERY
       admissible `SurvivorOperator U`, neither `minorGC` nor `majorGC` ever modifies roots or
       makes any `Unreachable` object `Reach_heap` (`Reach` is strictly invariant across GC!).
    2. *(`WeakUpgrade` Resurrection before GC)*: On the well-formed state `weakLoopForkExec.heap`,
       object `0` is `SafeState.Unreachable`, yet executing `execWeakUpgrade` resurrects `0` into
       `SafeState.Reach_heap`!
    This directly reconciles the informal "no user-finalizer resurrection" property with weak-ref
    upgrade resurrection, proving sharpness of excluding `WeakUpgrade` from `StrongSafeCoreStep`. -/
theorem theorem_gc_no_finalizer_resurrection_vs_weak_upgrade_resurrection :
    (∀ (TG : TypeGraph) (U : SurvivorOperator TG) (σ : SafeState), WF TG σ →
      let σ_min := (minorGC TG U σ).1
      let σ_maj := (majorGC TG U σ).1
      σ_min.roots = σ.roots ∧
      σ_maj.roots = σ.roots ∧
      (∀ o, SafeState.Unreachable TG σ o → ¬ SafeState.Reach_heap TG σ_min o) ∧
      (∀ o, SafeState.Unreachable TG σ o → ¬ SafeState.Reach_heap TG σ_maj o)) ∧
    (SafeState.Unreachable weakLoopTG weakLoopForkExec.heap 0 ∧
      SafeState.Reach_heap weakLoopTG (execWeakUpgrade weakLoopForkExec.heap 0) 0) := by
  refine ⟨?_, ?_⟩
  · intro TG U σ hwf
    have hmin := minorGC_reachObsEquiv U hwf
    have hmaj := majorGC_reachObsEquiv U hwf
    refine ⟨hmin.roots_eq.symm, hmaj.roots_eq.symm,
      fun o hu hr => hu.2 ((hmin.reach_iff o).mpr hr),
      fun o hu hr => hu.2 ((hmaj.reach_iff o).mpr hr)⟩
  · obtain ⟨_, hu0, _⟩ := weakLoopFork_wf_and_unreachable
    refine ⟨hu0, ?_⟩
    have hadd : execWeakUpgrade weakLoopForkExec.heap 0 = execAddRoot weakLoopForkExec.heap 0 := by
      simp [execWeakUpgrade, weakLoopFork_weakCB0]
    rw [hadd]
    obtain ⟨r0, hr0, _, _, himm0, _, _, _⟩ := weakLoopFork_heap0
    have hlive_add : (0 : ObjId) ∈ (execAddRoot weakLoopForkExec.heap 0).liveIds := by
      unfold execAddRoot; rw [hr0]; dsimp only; rw [himm0]
      simp [SafeState.setRc, SafeState.updateObj, SafeState.incRoot, weakLoopFork_liveIds]
    have hroot_add : (execAddRoot weakLoopForkExec.heap 0).rootSupp 0 := by
      unfold SafeState.rootSupp execAddRoot; rw [hr0]; dsimp only; rw [himm0]
      simp [SafeState.setRc, SafeState.updateObj, SafeState.incRoot]
    exact ⟨hlive_add, 0, hroot_add, Reach.refl 0⟩

end WeakSelfLoopSeparationSection

/-! ## 9. Explicit `allocCtr = 0 vs 1` Divergence Regression Counterexample (Theorem 2A) -/

section AllocCtrDivergenceRegressionSection

/-- Helper: concrete evaluation of `collectRound` when `Seeds` is non-empty and `Gamma` is empty. -/
private theorem obs_collectRound_eval_zero {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (fullDrain : Bool) (P_extra : ObjId → Prop)
    (S_old2' : ObjId → Prop) [dS2' : DecidablePred S_old2']
    (hseed_ne : ∃ v ∈ σ.liveIds, roundSeeds TG σ fullDrain P_extra v)
    (hG_emp : letI : DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) := decPred _
              ∀ v ∈ σ.liveIds, ¬ whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v)
    (hS2_iff :
      letI : DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) := decPred _
      ∀ v, ((roundSOld1 σ fullDrain v ∧
              ¬ rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v) ∨
            U.select σ (roundW0 σ fullDrain)
              (rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)))
              (roundSOld1 σ fullDrain) v) ↔ S_old2' v) :
    collectRound TG U σ fullDrain P_extra = (phase2bState σ fullDrain S_old2', 0, []) := by
  unfold collectRound
  dsimp only
  split
  · next hempty =>
    obtain ⟨v, hv, hs⟩ := hseed_ne
    exact absurd hs (hempty v hv)
  · next _ =>
    let M := markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)
    letI dM : DecidablePred M := decPred M
    let Gamma := whiteGamma TG σ M
    letI dG : DecidablePred Gamma := decPred Gamma
    have hgc0 : @card ObjId SlotId _ _ (σ.G_heap TG) Gamma (decPred _) = 0 :=
      cardIn_eq_zero_iff.mpr fun v hv hg => hG_emp v hv hg
    split
    · next _ =>
      have hS2_eq :
          (fun v => (roundSOld1 σ fullDrain v ∧ ¬ rescueD TG σ M v) ∨
            U.select σ (roundW0 σ fullDrain) (rescueD TG σ M) (roundSOld1 σ fullDrain) v) = S_old2' :=
        funext fun v => propext (hS2_iff v)
      have hcong : ∀ (p q : ObjId → Prop) (dp : DecidablePred p) (dq : DecidablePred q), p = q →
          @phase2bState σ fullDrain p dp = @phase2bState σ fullDrain q dq := by
        intro p q dp dq hpq
        subst hpq
        have hdeq : dp = dq := Subsingleton.elim _ _
        subst hdeq
        rfl
      exact Prod.ext (hcong _ _ _ dS2' hS2_eq) rfl
    · next hne =>
      exact absurd hgc0 hne

/-- Helper: `weakLoopTG` store-type compatibility for two `Node` (`ty = 1`) objects. -/
private theorem weakLoopTG_storeTypeCompat {σ : SafeState} {u : ObjId} {y : Val}
    (hu_ty : (σ.heap u).map ObjRecord.ty = some 1)
    (hy_ty : ∀ v, y = Val.ptr v → (σ.heap v).map ObjRecord.ty = some 1) :
    StoreTypeCompat weakLoopTG σ u y := by
  intro ru v rv hru hv hrv
  have htu : ru.ty = 1 := by rw [hru] at hu_ty; exact Option.some.inj hu_ty
  have htv : rv.ty = 1 := by have h := hy_ty v hv; rw [hrv] at h; exact Option.some.inj h
  rw [htu, htv]
  exact ⟨fun hp => by simp [weakLoopTG] at hp,
    fun _ => ⟨rfl, 1, by decide, ⟨⟨1, (), 1⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩⟩

/-- Helper: `initState` satisfies full `WF weakLoopTG initState`. -/
private theorem initState_wf_weakLoopTG : WF weakLoopTG initState where
  slots_dom := fun _ _ h => by cases h
  i1_arc_accounting := fun _ _ h => by cases h
  i1_immortal := fun _ _ h => by cases h
  i2_live_pos := fun _ _ h => by cases h
  i3_root_closure := fun _ h => by simp [initState] at h
  i3_heap_closure := fun _ _ _ _ h => by cases h
  i3_weak_closure := fun _ _ h => by cases h
  i3_weak_unique := fun _ _ h => by cases h
  i4_disjoint := fun _ ⟨h, _⟩ => by cases h
  i4_subset_cyc := fun _ h => by rcases h with h | h <;> cases h
  i4_header_bit := fun _ _ h => by cases h
  i5_dfvs := fun _ hcyc => by
    cases hcyc with
    | single hadj => obtain ⟨e, he, _, _⟩ := hadj; have : (initState.G_heap weakLoopTG).edges = [] := by decide
                     have h0 := (mem_inducedSubgraph_edges.mp he).1; rw [this] at h0; cases h0
    | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; have : (initState.G_heap weakLoopTG).edges = [] := by decide
                     have h0 := (mem_inducedSubgraph_edges.mp he).1; rw [this] at h0; cases h0
  i6_prim_leaf_closure := fun _ _ _ _ h => by cases h
  i6_type_graph := fun _ _ _ _ h => by cases h

/-- Helper: `execAlloc` preserves full `WF` (adds zero heap edges and keeps `witnesses` fixed). -/
private theorem obs_execAlloc_preserves_wf {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {o : ObjId} (hfresh : o ∉ σ.liveIds) (t : TypeId) :
    WF TG (execAlloc TG σ o hfresh t) := by
  have hsw := theorem_1_arc_preservation hwf.toStructural (MutatorStep.alloc hfresh t)
  apply hsw.toWF
  intro v hcyc
  have hE_sub : ∀ e ∈ (inducedSubgraph ((execAlloc TG σ o hfresh t).G_heap TG)
        (fun x => ¬ (execAlloc TG σ o hfresh t).witnesses x)).edges,
      e ∈ (inducedSubgraph (σ.G_heap TG) (fun x => ¬ σ.witnesses x)).edges := by
    intro e he
    obtain ⟨he', hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
    obtain ⟨r, hr, hs_slot, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he'
    simp only [execAlloc] at hr
    by_cases hsrc : e.src = o
    · subst hsrc; simp only [ite_true, Option.some.injEq] at hr; subst hr
      simp [hs_slot] at hval
    · simp only [hsrc, ite_false] at hr
      have hdst_live : e.dst ∈ σ.liveIds := hwf.i3_heap_closure e.src r e.slot e.dst hr hs_slot hval
      have he0 : e ∈ (σ.G_heap TG).edges := SafeState.mem_heapEdges_iff.mpr ⟨r, hr, hs_slot, hval, hdst_live⟩
      exact mem_inducedSubgraph_edges.mpr ⟨he0, hns, hnd⟩
  exact hwf.i5_dfvs v (hcyc.mono hE_sub)

/-- **A1.2 Regression Counterexample (`theorem_2A_allocCtr_divergence_regression`)**:
    Mechanizes the exact 6-step audit trace separating `allocCtr` across lockstep elided vs.
    all-barrier executions while preserving `WF` and `HeapWitnessEquiv`:
    1. Allocate cycle-capable `a = 0`, `b = 1` (`roots 0 = 1`, `roots 1 = 1`, `allocCtr = 0`);
    2. Store `a.0 ← ptr b`: Side 1 elides (`sNew₁ = []`), Side 2 forces barrier (`sNew₂ = [0]`);
    3. Store `b.0 ← ptr a` with `.barrier` on both (`sNew₁ = [1]`, `sNew₂ = [1, 0]`);
    4. Run synchronized Base `MajorGC` (`baseSurvivorOp`): `sOld₁ = [1]` (`0 ∉ sOld₁`) vs.
       `sOld₂ = [1, 0]` (`0 ∈ sOld₂ ∧ 1 ∈ sOld₂`), `allocCtr = 0` on both;
    5. `execClearSlot` on `(0, 0)` and `execDropRoot` on `1` (freeing `1` and filtering `1` from
       `sOld`): `sOld₁ = []` vs. `sOld₂ = [0]`, both `allocCtr = 0`;
    6. Allocate cycle-capable `c = 2`: both sides satisfy `WF` and `HeapWitnessEquiv`, yet
       `σ₁'.sOld = []`, `σ₂'.sOld = [0]`, and **`σ₁'.allocCtr = 0 ∧ σ₂'.allocCtr = 1`**
       (`σ₁'.allocCtr ≠ σ₂'.allocCtr`)! -/
theorem theorem_2A_allocCtr_divergence_regression :
    let σ0 := execAlloc weakLoopTG initState 0 (by decide) 1
    let σ1 := execAlloc weakLoopTG σ0 1 (by decide) 1
    -- Step 2: Store `0.0 <- ptr 1` (Side 1 elides, Side 2 forces barrier)
    let σ2_1 := execStoreCopy weakLoopTG σ1 0 0 (Val.ptr 1) .elide
    let σ2_2 := execStoreCopy weakLoopTG σ1 0 0 (Val.ptr 1) .barrier
    -- Step 3: Store `1.0 <- ptr 0` with `.barrier` on both
    let σ3_1 := execStoreCopy weakLoopTG σ2_1 1 0 (Val.ptr 0) .barrier
    let σ3_2 := execStoreCopy weakLoopTG σ2_2 1 0 (Val.ptr 0) .barrier
    -- Step 4: Synchronized Base `MajorGC`
    let σ4_1 := (majorGC weakLoopTG (baseSurvivorOp weakLoopTG) σ3_1).1
    let σ4_2 := (majorGC weakLoopTG (baseSurvivorOp weakLoopTG) σ3_2).1
    -- Step 5: Clear `0.0` and drop root `1` (freeing `1`)
    let σ5_1 := execDropRoot weakLoopTG (execClearSlot weakLoopTG σ4_1 0 0) 1
    let σ5_2 := execDropRoot weakLoopTG (execClearSlot weakLoopTG σ4_2 0 0) 1
    -- Step 6: Allocate cycle-capable `2`
    ∃ (hf1 : (2 : ObjId) ∉ σ5_1.liveIds) (hf2 : (2 : ObjId) ∉ σ5_2.liveIds),
      let σ6_1 := execAlloc weakLoopTG σ5_1 2 hf1 1
      let σ6_2 := execAlloc weakLoopTG σ5_2 2 hf2 1
      -- Intermediate Step 2–5 observations
      σ2_1.sNew = [] ∧
      σ2_2.sNew = [0] ∧
      σ3_1.sNew = [1] ∧
      σ3_2.sNew = [1, 0] ∧
      σ4_1.sOld = [1] ∧
      0 ∉ σ4_1.sOld ∧
      0 ∈ σ4_2.sOld ∧
      1 ∈ σ4_2.sOld ∧
      σ4_1.allocCtr = 0 ∧
      σ4_2.allocCtr = 0 ∧
      σ5_1.sOld = [] ∧
      σ5_2.sOld = [0] ∧
      σ5_1.allocCtr = 0 ∧
      σ5_2.allocCtr = 0 ∧
      -- Final Step 6 conclusions: `WF`, `HeapWitnessEquiv`, and `allocCtr = 0 vs 1`!
      WF weakLoopTG σ6_1 ∧
      WF weakLoopTG σ6_2 ∧
      HeapWitnessEquiv weakLoopTG σ6_1 σ6_2 ∧
      σ6_1.sOld = [] ∧
      σ6_2.sOld = [0] ∧
      σ6_1.allocCtr = 0 ∧
      σ6_2.allocCtr = 1 ∧
      σ6_1.allocCtr ≠ σ6_2.allocCtr := by
  intro σ0 σ1 σ2_1 σ2_2 σ3_1 σ3_2 σ4_1 σ4_2 σ5_1 σ5_2
  -- Step 1 `WF`
  have hwf0 : WF weakLoopTG σ0 := obs_execAlloc_preserves_wf initState_wf_weakLoopTG (by decide) 1
  have hwf1 : WF weakLoopTG σ1 := obs_execAlloc_preserves_wf hwf0 (by decide) 1
  -- Step 2 `WF`
  have ⟨r1_0, hr1_0⟩ : ∃ r, σ1.heap 0 = some r := by
    have hs := (σ1.heap_dom 0).mpr (by decide)
    cases h : σ1.heap 0 with
    | none => simp [h] at hs
    | some r => exact ⟨r, rfl⟩
  have hr1_0_ty : r1_0.ty = 1 := by
    have h : (σ1.heap 0).map ObjRecord.ty = some 1 := by decide
    rw [hr1_0] at h; exact Option.some.inj h
  have hwf2_1 : WF weakLoopTG σ2_1 := by
    have hsw := (theorem_1_storeCopy_preservation hwf1.toStructural .elide (u := 0) (s := 0) (y := Val.ptr 1)
      hr1_0 (by rw [hr1_0_ty]; decide) (fun v hv => by cases hv; decide)
      (weakLoopTG_storeTypeCompat (by decide) (fun v hv => by cases hv; decide))
      (receiverExternalRootAnchor_of_direct_root (by decide) (by decide))).1
    apply hsw.toWF
    have hE : (σ2_1.G_heap weakLoopTG).edges = [⟨0, 0, 1⟩] := by decide
    intro v hcyc
    have hstep : ∀ a b, ReachPlus (σ2_1.G_heap weakLoopTG) a b → a = 0 ∧ b = 1 := by
      intro a b hp
      cases hp with
      | single hadj =>
        obtain ⟨e, he, hs, hd⟩ := hadj; rw [hE] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
        exact ⟨hs.symm, hd.symm⟩
      | step hadj hp2 =>
        obtain ⟨e1, he1, _, hd1⟩ := hadj; rw [hE] at he1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he1; subst he1
        cases hp2 with
        | single hadj2 =>
          obtain ⟨e2, he2, hs2, _⟩ := hadj2; rw [hE] at he2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he2; subst he2
          have : (0 : ObjId) = 1 := hs2.trans hd1.symm; cases this
        | step hadj2 _ =>
          obtain ⟨e2, he2, hs2, _⟩ := hadj2; rw [hE] at he2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he2; subst he2
          have : (0 : ObjId) = 1 := hs2.trans hd1.symm; cases this
    have hcyc_full : ReachPlus (σ2_1.G_heap weakLoopTG) v v :=
      hcyc.mono fun e he => (mem_inducedSubgraph_edges.mp he).1
    have ⟨h0, h1⟩ := hstep v v hcyc_full
    rw [h0] at h1; cases h1
  have hwf2_2 : WF weakLoopTG σ2_2 :=
    (storeCopy_barrier_preserves_wf hwf1 (u := 0) (s := 0) (y := Val.ptr 1)
      hr1_0 (by rw [hr1_0_ty]; decide) (fun v hv => by cases hv; decide)
      (weakLoopTG_storeTypeCompat (by decide) (fun v hv => by cases hv; decide))
      (receiverExternalRootAnchor_of_direct_root (by decide) (by decide))
      (fun _ _ => by decide)).1
  -- Step 3 `WF`
  have ⟨r2_1_1, hr2_1_1⟩ : ∃ r, σ2_1.heap 1 = some r := by
    have hs := (σ2_1.heap_dom 1).mpr (by decide)
    cases h : σ2_1.heap 1 with
    | none => simp [h] at hs
    | some r => exact ⟨r, rfl⟩
  have hr2_1_1_ty : r2_1_1.ty = 1 := by
    have h : (σ2_1.heap 1).map ObjRecord.ty = some 1 := by decide
    rw [hr2_1_1] at h; exact Option.some.inj h
  have hwf3_1 : WF weakLoopTG σ3_1 :=
    (storeCopy_barrier_preserves_wf hwf2_1 (u := 1) (s := 0) (y := Val.ptr 0)
      hr2_1_1 (by rw [hr2_1_1_ty]; decide) (fun v hv => by cases hv; decide)
      (weakLoopTG_storeTypeCompat (by decide) (fun v hv => by cases hv; decide))
      (receiverExternalRootAnchor_of_direct_root (by decide) (by decide))
      (fun _ _ => by decide)).1
  have ⟨r2_2_1, hr2_2_1⟩ : ∃ r, σ2_2.heap 1 = some r := by
    have hs := (σ2_2.heap_dom 1).mpr (by decide)
    cases h : σ2_2.heap 1 with
    | none => simp [h] at hs
    | some r => exact ⟨r, rfl⟩
  have hr2_2_1_ty : r2_2_1.ty = 1 := by
    have h : (σ2_2.heap 1).map ObjRecord.ty = some 1 := by decide
    rw [hr2_2_1] at h; exact Option.some.inj h
  have hwf3_2 : WF weakLoopTG σ3_2 :=
    (storeCopy_barrier_preserves_wf hwf2_2 (u := 1) (s := 0) (y := Val.ptr 0)
      hr2_2_1 (by rw [hr2_2_1_ty]; decide) (fun v hv => by cases hv; decide)
      (weakLoopTG_storeTypeCompat (by decide) (fun v hv => by cases hv; decide))
      (receiverExternalRootAnchor_of_direct_root (by decide) (by decide))
      (fun _ _ => by decide)).1
  -- Step 2 & 3 `HeapWitnessEquiv`
  have heq2 : HeapWitnessEquiv weakLoopTG σ2_1 σ2_2 :=
    execStoreCopy_heapWitnessEquiv (HeapWitnessEquiv.refl weakLoopTG σ1) 0 0 (Val.ptr 1) .elide .barrier
  have heq3 : HeapWitnessEquiv weakLoopTG σ3_1 σ3_2 :=
    execStoreCopy_heapWitnessEquiv heq2 1 0 (Val.ptr 0) .barrier .barrier
  -- Step 4: Explicitly evaluate Base `majorGC` on `σ3_1` and `σ3_2` via `obs_collectRound_eval_zero`!
  have h3_1_Gcyc : (σ3_1.G_cyc weakLoopTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩] := by decide
  have h3_2_Gcyc : (σ3_2.G_cyc weakLoopTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩] := by decide
  have h3_1_sNew : σ3_1.sNew = [1] := by decide
  have h3_1_sOld : σ3_1.sOld = [] := by decide
  have h3_2_sNew : σ3_2.sNew = [1, 0] := by decide
  have h3_2_sOld : σ3_2.sOld = [] := by decide
  -- Side 1 Base MajorGC evaluation: `σ4_1 = phase2bState σ3_1 true (fun v => v = 1)`
  have hM3_1 : ∀ v, markGrayM weakLoopTG σ3_1 (roundSeeds weakLoopTG σ3_1 true (fun _ => False)) v ↔
      (v = 0 ∨ v = 1) := by
    intro v
    constructor
    · rintro ⟨s, hs, _, hreach⟩
      have hs1 : s = 1 := by
        rcases hs with (hsn | hso) | ⟨hF, _⟩
        · rw [h3_1_sNew] at hsn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsn; exact hsn
        · rw [h3_1_sOld] at hso; cases hso
        · cases hF
      have hwalk : ∀ a b, Reach (σ3_1.G_cyc weakLoopTG) a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
        intro a b hr
        induction hr with
        | refl => exact id
        | step hadj _ ih =>
          intro _; obtain ⟨e, he, _, hd⟩ := hadj; rw [h3_1_Gcyc] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> apply ih <;> simp [hd.symm]
      exact hwalk s v hreach (Or.inr hs1)
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inl (Or.inl (by rw [h3_1_sNew]; decide)), by decide,
          Reach.single ⟨⟨1, 0, 0⟩, by rw [h3_1_Gcyc]; decide, rfl, rfl⟩⟩
      · exact ⟨1, Or.inl (Or.inl (by rw [h3_1_sNew]; decide)), by decide, Reach.refl 1⟩
  letI dM3_1 : DecidablePred (markGrayM weakLoopTG σ3_1 (roundSeeds weakLoopTG σ3_1 true (fun _ => False))) := decPred _
  have hD3_1 : ∀ v, rescueD weakLoopTG σ3_1 (markGrayM weakLoopTG σ3_1 (roundSeeds weakLoopTG σ3_1 true (fun _ => False))) v ↔
      (v = 0 ∨ v = 1) := by
    intro v
    constructor
    · intro hD; exact (hM3_1 v).mp (rescueD_subset_M hD)
    · rintro (rfl | rfl)
      · have htr : trialRc weakLoopTG σ3_1 (markGrayM weakLoopTG σ3_1 (roundSeeds weakLoopTG σ3_1 true (fun _ => False))) 0 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_1 ((hM3_1 0).mpr (Or.inl rfl))]
          have : σ3_1.roots 0 = 1 := by decide
          omega
        exact rescueD0_subset_rescueD ⟨(hM3_1 0).mpr (Or.inl rfl), htr⟩
      · have htr : trialRc weakLoopTG σ3_1 (markGrayM weakLoopTG σ3_1 (roundSeeds weakLoopTG σ3_1 true (fun _ => False))) 1 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_1 ((hM3_1 1).mpr (Or.inr rfl))]
          have : σ3_1.roots 1 = 1 := by decide
          omega
        exact rescueD0_subset_rescueD ⟨(hM3_1 1).mpr (Or.inr rfl), htr⟩
  have hG3_1_emp : ∀ v ∈ σ3_1.liveIds, ¬ whiteGamma weakLoopTG σ3_1
      (markGrayM weakLoopTG σ3_1 (roundSeeds weakLoopTG σ3_1 true (fun _ => False))) v :=
    fun v _ ⟨hM, hnotD⟩ => hnotD ((hD3_1 v).mpr ((hM3_1 v).mp hM))
  have hS3_1_iff : ∀ v,
      ((roundSOld1 σ3_1 true v ∧ ¬ rescueD weakLoopTG σ3_1 (markGrayM weakLoopTG σ3_1 (roundSeeds weakLoopTG σ3_1 true (fun _ => False))) v) ∨
        (baseSurvivorOp weakLoopTG).select σ3_1 (roundW0 σ3_1 true)
          (rescueD weakLoopTG σ3_1 (markGrayM weakLoopTG σ3_1 (roundSeeds weakLoopTG σ3_1 true (fun _ => False))))
          (roundSOld1 σ3_1 true) v) ↔ v = 1 := by
    intro v
    simp only [roundSOld1, ite_true, false_and, false_or, baseSurvivorOp, baseSurvivorSelect, roundW0,
      SafeState.witnesses, h3_1_sNew, h3_1_sOld, List.not_mem_nil, or_false, List.mem_cons]
    constructor
    · rintro ⟨rfl, _, _⟩; rfl
    · rintro rfl
      refine ⟨rfl, (hD3_1 1).mpr (Or.inr rfl), ?_⟩
      letI : DecidablePred (rescueD weakLoopTG σ3_1 (markGrayM weakLoopTG σ3_1 (roundSeeds weakLoopTG σ3_1 true (fun _ => False)))) := decPred _
      have he10 : ⟨1, 0, 0⟩ ∈ (inducedSubgraph (σ3_1.G_cyc weakLoopTG)
          (rescueD weakLoopTG σ3_1 (markGrayM weakLoopTG σ3_1 (roundSeeds weakLoopTG σ3_1 true (fun _ => False))))).edges :=
        mem_inducedSubgraph_edges.mpr ⟨by rw [h3_1_Gcyc]; decide, (hD3_1 1).mpr (Or.inr rfl), (hD3_1 0).mpr (Or.inl rfl)⟩
      have he01 : ⟨0, 0, 1⟩ ∈ (inducedSubgraph (σ3_1.G_cyc weakLoopTG)
          (rescueD weakLoopTG σ3_1 (markGrayM weakLoopTG σ3_1 (roundSeeds weakLoopTG σ3_1 true (fun _ => False))))).edges :=
        mem_inducedSubgraph_edges.mpr ⟨by rw [h3_1_Gcyc]; decide, (hD3_1 0).mpr (Or.inl rfl), (hD3_1 1).mpr (Or.inr rfl)⟩
      exact ReachPlus.step ⟨⟨1, 0, 0⟩, he10, rfl, rfl⟩ (ReachPlus.single ⟨⟨0, 0, 1⟩, he01, rfl, rfl⟩)
  have hr4_1 : collectRound weakLoopTG (baseSurvivorOp weakLoopTG) σ3_1 true (fun _ => False) =
      (phase2bState σ3_1 true (fun v => v = 1), 0, []) :=
    obs_collectRound_eval_zero (baseSurvivorOp weakLoopTG) true (fun _ => False) (fun v => v = 1)
      ⟨1, by decide, Or.inl (Or.inl (by rw [h3_1_sNew]; decide))⟩ hG3_1_emp hS3_1_iff
  have hσ4_1_eq : σ4_1 = phase2bState σ3_1 true (fun v => v = 1) := by
    have hlen : σ3_1.liveIds.length + 1 = 3 := by decide
    change (majorGCFuel weakLoopTG (baseSurvivorOp weakLoopTG) (σ3_1.liveIds.length + 1) σ3_1).1 = _
    rw [hlen]
    unfold majorGCFuel
    simp only [show ¬ (σ3_1.sNew = [] ∧ σ3_1.sOld = []) by simp [h3_1_sNew], ite_false, hr4_1, ite_true]
  -- Side 2 Base MajorGC evaluation: `σ4_2 = phase2bState σ3_2 true (fun v => v = 0 ∨ v = 1)`
  have hM3_2 : ∀ v, markGrayM weakLoopTG σ3_2 (roundSeeds weakLoopTG σ3_2 true (fun _ => False)) v ↔
      (v = 0 ∨ v = 1) := by
    intro v
    constructor
    · rintro ⟨s, hs, _, hreach⟩
      have hs01 : s = 0 ∨ s = 1 := by
        rcases hs with (hsn | hso) | ⟨hF, _⟩
        · rw [h3_2_sNew] at hsn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsn
          exact hsn.elim Or.inr Or.inl
        · rw [h3_2_sOld] at hso; cases hso
        · cases hF
      have hwalk : ∀ a b, Reach (σ3_2.G_cyc weakLoopTG) a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
        intro a b hr
        induction hr with
        | refl => exact id
        | step hadj _ ih =>
          intro _; obtain ⟨e, he, _, hd⟩ := hadj; rw [h3_2_Gcyc] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> apply ih <;> simp [hd.symm]
      exact hwalk s v hreach hs01
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl (Or.inl (by rw [h3_2_sNew]; decide)), by decide, Reach.refl 0⟩
      · exact ⟨1, Or.inl (Or.inl (by rw [h3_2_sNew]; decide)), by decide, Reach.refl 1⟩
  letI dM3_2 : DecidablePred (markGrayM weakLoopTG σ3_2 (roundSeeds weakLoopTG σ3_2 true (fun _ => False))) := decPred _
  have hD3_2 : ∀ v, rescueD weakLoopTG σ3_2 (markGrayM weakLoopTG σ3_2 (roundSeeds weakLoopTG σ3_2 true (fun _ => False))) v ↔
      (v = 0 ∨ v = 1) := by
    intro v
    constructor
    · intro hD; exact (hM3_2 v).mp (rescueD_subset_M hD)
    · rintro (rfl | rfl)
      · have htr : trialRc weakLoopTG σ3_2 (markGrayM weakLoopTG σ3_2 (roundSeeds weakLoopTG σ3_2 true (fun _ => False))) 0 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_2 ((hM3_2 0).mpr (Or.inl rfl))]
          have : σ3_2.roots 0 = 1 := by decide
          omega
        exact rescueD0_subset_rescueD ⟨(hM3_2 0).mpr (Or.inl rfl), htr⟩
      · have htr : trialRc weakLoopTG σ3_2 (markGrayM weakLoopTG σ3_2 (roundSeeds weakLoopTG σ3_2 true (fun _ => False))) 1 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_2 ((hM3_2 1).mpr (Or.inr rfl))]
          have : σ3_2.roots 1 = 1 := by decide
          omega
        exact rescueD0_subset_rescueD ⟨(hM3_2 1).mpr (Or.inr rfl), htr⟩
  have hG3_2_emp : ∀ v ∈ σ3_2.liveIds, ¬ whiteGamma weakLoopTG σ3_2
      (markGrayM weakLoopTG σ3_2 (roundSeeds weakLoopTG σ3_2 true (fun _ => False))) v :=
    fun v _ ⟨hM, hnotD⟩ => hnotD ((hD3_2 v).mpr ((hM3_2 v).mp hM))
  have hS3_2_iff : ∀ v,
      ((roundSOld1 σ3_2 true v ∧ ¬ rescueD weakLoopTG σ3_2 (markGrayM weakLoopTG σ3_2 (roundSeeds weakLoopTG σ3_2 true (fun _ => False))) v) ∨
        (baseSurvivorOp weakLoopTG).select σ3_2 (roundW0 σ3_2 true)
          (rescueD weakLoopTG σ3_2 (markGrayM weakLoopTG σ3_2 (roundSeeds weakLoopTG σ3_2 true (fun _ => False))))
          (roundSOld1 σ3_2 true) v) ↔ (v = 0 ∨ v = 1) := by
    intro v
    simp only [roundSOld1, ite_true, false_and, false_or, baseSurvivorOp, baseSurvivorSelect, roundW0,
      SafeState.witnesses, h3_2_sNew, h3_2_sOld, List.not_mem_nil, or_false, List.mem_cons]
    letI : DecidablePred (rescueD weakLoopTG σ3_2 (markGrayM weakLoopTG σ3_2 (roundSeeds weakLoopTG σ3_2 true (fun _ => False)))) := decPred _
    have he10 : ⟨1, 0, 0⟩ ∈ (inducedSubgraph (σ3_2.G_cyc weakLoopTG)
        (rescueD weakLoopTG σ3_2 (markGrayM weakLoopTG σ3_2 (roundSeeds weakLoopTG σ3_2 true (fun _ => False))))).edges :=
      mem_inducedSubgraph_edges.mpr ⟨by rw [h3_2_Gcyc]; decide, (hD3_2 1).mpr (Or.inr rfl), (hD3_2 0).mpr (Or.inl rfl)⟩
    have he01 : ⟨0, 0, 1⟩ ∈ (inducedSubgraph (σ3_2.G_cyc weakLoopTG)
        (rescueD weakLoopTG σ3_2 (markGrayM weakLoopTG σ3_2 (roundSeeds weakLoopTG σ3_2 true (fun _ => False))))).edges :=
      mem_inducedSubgraph_edges.mpr ⟨by rw [h3_2_Gcyc]; decide, (hD3_2 0).mpr (Or.inl rfl), (hD3_2 1).mpr (Or.inr rfl)⟩
    constructor
    · rintro ⟨h10, _, _⟩; exact h10.elim Or.inr Or.inl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr rfl, (hD3_2 0).mpr (Or.inl rfl),
          ReachPlus.step ⟨⟨0, 0, 1⟩, he01, rfl, rfl⟩ (ReachPlus.single ⟨⟨1, 0, 0⟩, he10, rfl, rfl⟩)⟩
      · exact ⟨Or.inl rfl, (hD3_2 1).mpr (Or.inr rfl),
          ReachPlus.step ⟨⟨1, 0, 0⟩, he10, rfl, rfl⟩ (ReachPlus.single ⟨⟨0, 0, 1⟩, he01, rfl, rfl⟩)⟩
  have hr4_2 : collectRound weakLoopTG (baseSurvivorOp weakLoopTG) σ3_2 true (fun _ => False) =
      (phase2bState σ3_2 true (fun v => v = 0 ∨ v = 1), 0, []) :=
    obs_collectRound_eval_zero (baseSurvivorOp weakLoopTG) true (fun _ => False) (fun v => v = 0 ∨ v = 1)
      ⟨1, by decide, Or.inl (Or.inl (by rw [h3_2_sNew]; decide))⟩ hG3_2_emp hS3_2_iff
  have hσ4_2_eq : σ4_2 = phase2bState σ3_2 true (fun v => v = 0 ∨ v = 1) := by
    have hlen : σ3_2.liveIds.length + 1 = 3 := by decide
    change (majorGCFuel weakLoopTG (baseSurvivorOp weakLoopTG) (σ3_2.liveIds.length + 1) σ3_2).1 = _
    rw [hlen]
    unfold majorGCFuel
    simp only [show ¬ (σ3_2.sNew = [] ∧ σ3_2.sOld = []) by simp [h3_2_sNew], ite_false, hr4_2, ite_true]
  -- Step 4 `WF` & `HeapWitnessEquiv`
  have hwf4_1 : WF weakLoopTG σ4_1 := (theorem_2_majorGC_sound (baseSurvivorOp weakLoopTG) hwf3_1).wf'
  have hwf4_2 : WF weakLoopTG σ4_2 := (theorem_2_majorGC_sound (baseSurvivorOp weakLoopTG) hwf3_2).wf'
  have heq4 : HeapWitnessEquiv weakLoopTG σ4_1 σ4_2 :=
    majorGC_heapWitnessEquiv (baseSurvivorOp weakLoopTG) (baseSurvivorOp weakLoopTG) hwf3_1 hwf3_2 heq3
  -- Concrete Step 4 & Step 5 states using `hσ4_1_eq` and `hσ4_2_eq`!
  let c4_1 := phase2bState σ3_1 true (fun v => v = 1)
  let c4_2 := phase2bState σ3_2 true (fun v => v = 0 ∨ v = 1)
  let c5_1 := execDropRoot weakLoopTG (execClearSlot weakLoopTG c4_1 0 0) 1
  let c5_2 := execDropRoot weakLoopTG (execClearSlot weakLoopTG c4_2 0 0) 1
  have hσ5_1_eq : σ5_1 = c5_1 := by simp only [σ5_1, c5_1, c4_1, hσ4_1_eq]
  have hσ5_2_eq : σ5_2 = c5_2 := by simp only [σ5_2, c5_2, c4_2, hσ4_2_eq]
  have hf1 : (2 : ObjId) ∉ σ5_1.liveIds := by rw [hσ5_1_eq]; decide
  have hf2 : (2 : ObjId) ∉ σ5_2.liveIds := by rw [hσ5_2_eq]; decide
  -- Step 5 `WF` & `HeapWitnessEquiv`
  have hwf5_1 : WF weakLoopTG σ5_1 := by
    have ⟨r4, hr4⟩ : ∃ r, σ4_1.heap 0 = some r := by
      have hs := (σ4_1.heap_dom 0).mpr (by rw [hσ4_1_eq]; decide)
      cases h : σ4_1.heap 0 with
      | none => simp [h] at hs
      | some r => exact ⟨r, rfl⟩
    have hr4_ty : r4.ty = 1 := by
      have h : (σ4_1.heap 0).map ObjRecord.ty = some 1 := by rw [hσ4_1_eq]; decide
      rw [hr4] at h; exact Option.some.inj h
    have hsw5a := (theorem_1_clearSlot_preservation hwf4_1.toStructural (u := 0) (s := 0) hr4
      (by rw [hr4_ty]; decide)
      (receiverExternalRootAnchor_of_direct_root (by rw [hσ4_1_eq]; decide) (by rw [hσ4_1_eq]; decide))).1
    have hsw5 := theorem_1_arc_preservation hsw5a
      (MutatorStep.dropRoot (o := 1) (by rw [hσ4_1_eq]; decide))
    apply hsw5.toWF
    have hE0 : (σ5_1.G_heap weakLoopTG).edges = [] := by rw [hσ5_1_eq]; decide
    intro v hcyc
    cases hcyc with
    | single hadj => obtain ⟨e, he, _, _⟩ := hadj; have h0 := (mem_inducedSubgraph_edges.mp he).1; rw [hE0] at h0; cases h0
    | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; have h0 := (mem_inducedSubgraph_edges.mp he).1; rw [hE0] at h0; cases h0
  have hwf5_2 : WF weakLoopTG σ5_2 := by
    have ⟨r4, hr4⟩ : ∃ r, σ4_2.heap 0 = some r := by
      have hs := (σ4_2.heap_dom 0).mpr (by rw [hσ4_2_eq]; decide)
      cases h : σ4_2.heap 0 with
      | none => simp [h] at hs
      | some r => exact ⟨r, rfl⟩
    have hr4_ty : r4.ty = 1 := by
      have h : (σ4_2.heap 0).map ObjRecord.ty = some 1 := by rw [hσ4_2_eq]; decide
      rw [hr4] at h; exact Option.some.inj h
    have hsw5a := (theorem_1_clearSlot_preservation hwf4_2.toStructural (u := 0) (s := 0) hr4
      (by rw [hr4_ty]; decide)
      (receiverExternalRootAnchor_of_direct_root (by rw [hσ4_2_eq]; decide) (by rw [hσ4_2_eq]; decide))).1
    have hsw5 := theorem_1_arc_preservation hsw5a
      (MutatorStep.dropRoot (o := 1) (by rw [hσ4_2_eq]; decide))
    apply hsw5.toWF
    have hE0 : (σ5_2.G_heap weakLoopTG).edges = [] := by rw [hσ5_2_eq]; decide
    intro v hcyc
    cases hcyc with
    | single hadj => obtain ⟨e, he, _, _⟩ := hadj; have h0 := (mem_inducedSubgraph_edges.mp he).1; rw [hE0] at h0; cases h0
    | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; have h0 := (mem_inducedSubgraph_edges.mp he).1; rw [hE0] at h0; cases h0
  have heq5 : HeapWitnessEquiv weakLoopTG σ5_1 σ5_2 :=
    execDropRoot_heapWitnessEquiv (execClearSlot_heapWitnessEquiv heq4 0 0) 1
  -- Step 6 `WF`, `HeapWitnessEquiv`, and `allocCtr = 0 vs 1`!
  have hwf6_1 : WF weakLoopTG (execAlloc weakLoopTG σ5_1 2 hf1 1) :=
    obs_execAlloc_preserves_wf hwf5_1 hf1 1
  have hwf6_2 : WF weakLoopTG (execAlloc weakLoopTG σ5_2 2 hf2 1) :=
    obs_execAlloc_preserves_wf hwf5_2 hf2 1
  have heq6 : HeapWitnessEquiv weakLoopTG
      (execAlloc weakLoopTG σ5_1 2 hf1 1) (execAlloc weakLoopTG σ5_2 2 hf2 1) :=
    execAlloc_heapWitnessEquiv heq5 hf1 hf2 1
  have hsOld5_1 : σ5_1.sOld = [] := by rw [hσ5_1_eq]; decide
  have hsOld5_2 : σ5_2.sOld = [0] := by rw [hσ5_2_eq]; decide
  have hctr5_1 : σ5_1.allocCtr = 0 := by rw [hσ5_1_eq]; decide
  have hctr5_2 : σ5_2.allocCtr = 0 := by rw [hσ5_2_eq]; decide
  have hmay1 : weakLoopTG.MayCycle 1 = true := by decide
  have hctr6_1 : (execAlloc weakLoopTG σ5_1 2 hf1 1).allocCtr = 0 := by
    simp [execAlloc, hsOld5_1, hctr5_1]
  have hctr6_2 : (execAlloc weakLoopTG σ5_2 2 hf2 1).allocCtr = 1 := by
    simp [execAlloc, hmay1, hsOld5_2, hctr5_2]
  refine ⟨hf1, hf2,
    by decide, by decide, h3_1_sNew, h3_2_sNew,
    by rw [hσ4_1_eq]; decide, by rw [hσ4_1_eq]; decide,
    by rw [hσ4_2_eq]; decide, by rw [hσ4_2_eq]; decide,
    by rw [hσ4_1_eq]; decide, by rw [hσ4_2_eq]; decide,
    hsOld5_1, hsOld5_2, hctr5_1, hctr5_2,
    hwf6_1, hwf6_2, heq6,
    by simp [execAlloc, hsOld5_1], by simp [execAlloc, hsOld5_2],
    hctr6_1, hctr6_2, by omega⟩

end AllocCtrDivergenceRegressionSection

/-! ## 10. Two-Object Synchronized `MinorGC` Weak-Upgrade Regression & Automatic-Threshold Padding Variant -/

section TwoObjSyncMinorWeakRegressionSection

/-! ### 10.1 Two-Slot Cyclic `TypeGraph` & `FieldSchema` (`twoSlotTG`, `twoSlotFS`) -/

/-- Closed-world `TypeGraph` with universal `vTop = 0` (`SCC_ID_UNIVERSAL`) and cyclic `Node = 1`
    having two distinct strong slots `f = 0` and `g = 1` (enabling parallel edges `a.f = b`, `a.g = b`). -/
def twoSlotTG : TypeGraph where
  graph := weakLoopGraph
  vTop := 0
  vTop_mem := by decide
  universal_fanout := weakLoopTG.universal_fanout
  isPrimLeaf := fun _ => false
  primDepth := fun _ => 0
  isLeaf := fun _ => false
  strongSlots := fun t => if t == 1 then [0, 1] else []
  strongSlots_nodup := fun t => by cases (t == 1) <;> decide
  prim_zero_no_slots := fun _ h _ => by cases h
  alpha := fun t => if t == 1 then 1 else 0
  alpha_mem := fun t _ => by cases (t == 1) <;> simp [weakLoopGraph]
  alpha_vTop := by decide
  superClass := fun _ => none
  superClass_non_prim := fun _ _ h => by cases h
  subtype_edge := fun _ _ h => by cases h
  sccId := fun v => if v == 1 then 1 else 0
  isCyclicScc := fun _ => true
  scc_universal := by decide
  isCyclic_universal := rfl
  scc_spec := weakLoopTG.scc_spec
  isCyclic_spec := weakLoopTG.isCyclic_spec
  prim_implies_leaf := fun _ h => h
  leaf_no_cyclic_reach := fun _ h => by cases h
  leaf_reach_closed := fun _ _ h => by cases h

private theorem twoSlotTG_isSubtype_eq {sub base : TypeId} (h : twoSlotTG.IsSubtype sub base) :
    sub = base := by
  cases h with
  | refl => rfl
  | step hsup _ => simp [twoSlotTG] at hsup

/-- Closed-world `FieldSchema twoSlotTG` declaring `Node = 1` with two strong slots `0, 1 : Node`. -/
def twoSlotFS : FieldSchema twoSlotTG where
  allNominalTypes := [1]
  maxSubDepth := 1
  subtype_complete := fun sub base h => by
    have heq := twoSlotTG_isSubtype_eq h
    subst heq; simp [isSubtypeBool]
  closed_subtypes_mem := fun R' T_rx hmem hsub _ => by
    rw [twoSlotTG_isSubtype_eq hsub]; exact hmem
  slotTy := fun t s => if t == 1 && (s == 0 || s == 1) then some (.nominal 1) else none
  slotTy_dom := fun t s => by
    by_cases ht : t = 1
    · subst ht
      by_cases hs0 : s = 0
      · subst hs0; simp [twoSlotTG]
      · by_cases hs1 : s = 1
        · subst hs1; simp [twoSlotTG]
        · simp [twoSlotTG, hs0, hs1]
    · simp [twoSlotTG, ht]
  slotTy_inherit := fun sub base s T hsub hsl => by
    rw [twoSlotTG_isSubtype_eq hsub]; exact hsl
  prim_slot_depth := fun _ _ _ h => by simp [twoSlotTG] at h
  prim_no_open_slot := fun _ _ h => by simp [twoSlotTG] at h
  nonprim_slot_edge := fun t s T_slot _ hsl _ => by
    by_cases ht : t = 1
    · subst ht
      by_cases hs : s == 0 || s == 1
      · simp only [beq_self_eq_true, hs, Bool.and_self, ite_true, Option.some.injEq, StaticTy.nominal.injEq] at hsl
        subst hsl
        exact ⟨⟨1, (), 1⟩, by decide, rfl, rfl⟩
      · simp [hs] at hsl
    · simp [ht] at hsl
  open_slot_edge := fun t s _ hsl => by
    by_cases ht : t = 1
    · subst ht
      by_cases hs : s == 0 || s == 1 <;> simp [hs] at hsl
    · simp [ht] at hsl
  nonprim_slot_src_nonprim := fun _ _ _ _ _ => rfl
  prim_subtype_eq := fun _ _ h => by simp [twoSlotTG] at h

private theorem twoSlotTG_storeTypeCompat {σ : SafeState} {u : ObjId} {y : Val}
    (hu_ty : (σ.heap u).map ObjRecord.ty = some 1)
    (hy_ty : ∀ v, y = Val.ptr v → (σ.heap v).map ObjRecord.ty = some 1) :
    StoreTypeCompat twoSlotTG σ u y := by
  intro ru v rv hru hv hrv
  have htu : ru.ty = 1 := by rw [hru] at hu_ty; exact Option.some.inj hu_ty
  have htv : rv.ty = 1 := by have h := hy_ty v hv; rw [hrv] at h; exact Option.some.inj h
  rw [htu, htv]
  exact ⟨fun hp => by simp [twoSlotTG] at hp,
    fun _ => ⟨rfl, 1, by decide, ⟨⟨1, (), 1⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩⟩

private theorem initState_wf_twoSlotTG : WF twoSlotTG initState where
  slots_dom := fun _ _ h => by cases h
  i1_arc_accounting := fun _ _ h => by cases h
  i1_immortal := fun _ _ h => by cases h
  i2_live_pos := fun _ _ h => by cases h
  i3_root_closure := fun _ h => by simp [initState] at h
  i3_heap_closure := fun _ _ _ _ h => by cases h
  i3_weak_closure := fun _ _ h => by cases h
  i3_weak_unique := fun _ _ h => by cases h
  i4_disjoint := fun _ ⟨h, _⟩ => by cases h
  i4_subset_cyc := fun _ h => by rcases h with h | h <;> cases h
  i4_header_bit := fun _ _ h => by cases h
  i5_dfvs := fun _ hcyc => by
    cases hcyc with
    | single hadj => obtain ⟨e, he, _, _⟩ := hadj; have : (initState.G_heap twoSlotTG).edges = [] := by decide
                     have h0 := (mem_inducedSubgraph_edges.mp he).1; rw [this] at h0; cases h0
    | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; have : (initState.G_heap twoSlotTG).edges = [] := by decide
                     have h0 := (mem_inducedSubgraph_edges.mp he).1; rw [this] at h0; cases h0
  i6_prim_leaf_closure := fun _ _ _ _ h => by cases h
  i6_type_graph := fun _ _ _ _ h => by cases h

/-! ### 10.2 Generic `collectRound` Evaluation Helpers (Empty Seeds & Positive-White Closed Subgraph) -/

private theorem obs_collectRound_eval_empty {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (fullDrain : Bool) (P_extra : ObjId → Prop)
    (hseed_empty : ∀ v ∈ σ.liveIds, ¬ roundSeeds TG σ fullDrain P_extra v) :
    collectRound TG U σ fullDrain P_extra =
      ({ σ with allocCtr := if fullDrain then 0 else σ.allocCtr }, 0, []) := by
  unfold collectRound
  dsimp only
  split
  · rfl
  · next hne => exact absurd hseed_empty hne

private theorem cascadeRelease_nil (TG : TypeGraph) (σ : SafeState) :
    cascadeRelease TG σ [] = (σ, [], 0, 0) := by
  unfold cascadeRelease
  dsimp only
  cases h : 0 + (σ.G_heap TG).edges.length <;> simp [cascadeReleaseFuel]

private theorem obs_collectRound_eval_pos_no_ext {TG : TypeGraph} (U : SurvivorOperator TG)
    {σ : SafeState} (fullDrain : Bool) (P_extra : ObjId → Prop)
    (Gamma' S_old3' : ObjId → Prop) [dG' : DecidablePred Gamma'] [dS3' : DecidablePred S_old3']
    (hseed_ne : ∃ v ∈ σ.liveIds, roundSeeds TG σ fullDrain P_extra v)
    (hG_iff : letI : DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) := decPred _
              ∀ v, whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v ↔ Gamma' v)
    (hG_ne : ∃ v ∈ σ.liveIds, Gamma' v)
    (hS3_iff :
      letI : DecidablePred (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) := decPred _
      ∀ v, (((roundSOld1 σ fullDrain v ∧
                ¬ rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v) ∨
              U.select σ (roundW0 σ fullDrain)
                (rescueD TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)))
                (roundSOld1 σ fullDrain) v) ∧
            ¬ whiteGamma TG σ (markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)) v) ↔ S_old3' v)
    (hQext_empty : ∀ e ∈ (σ.G_heap TG).edges, Gamma' e.src → Gamma' e.dst) :
    collectRound TG U σ fullDrain P_extra =
      (phase3WhiteState σ fullDrain S_old3' Gamma', card (σ.G_heap TG) Gamma', []) := by
  unfold collectRound
  dsimp only
  split
  · next hempty =>
    obtain ⟨v, hv, hs⟩ := hseed_ne
    exact absurd hs (hempty v hv)
  · next _ =>
    let M := markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)
    letI dM : DecidablePred M := decPred M
    let Gamma := whiteGamma TG σ M
    letI dG : DecidablePred Gamma := decPred Gamma
    have hG_eq : Gamma = Gamma' := funext fun v => propext (hG_iff v)
    have hcard_eq : @card ObjId SlotId _ _ (σ.G_heap TG) Gamma dG = @card ObjId SlotId _ _ (σ.G_heap TG) Gamma' dG' := by
      have hcong : ∀ (p q : ObjId → Prop) (dp : DecidablePred p) (dq : DecidablePred q), p = q →
          @card ObjId SlotId _ _ (σ.G_heap TG) p dp = @card ObjId SlotId _ _ (σ.G_heap TG) q dq := by
        intro p q dp dq hpq; subst hpq; rw [Subsingleton.elim dp dq]
      exact hcong Gamma Gamma' dG dG' hG_eq
    have hcard_ne0 : @card ObjId SlotId _ _ (σ.G_heap TG) Gamma dG ≠ 0 := by
      rw [hcard_eq]
      obtain ⟨v, hv, hgv⟩ := hG_ne
      unfold card cardIn
      intro hlen
      have hnil := List.eq_nil_of_length_eq_zero hlen
      have hmem : v ∈ (σ.G_heap TG).verts.filter (fun x => decide (Gamma' x)) :=
        List.mem_filter.mpr ⟨hv, decide_eq_true_eq.mpr hgv⟩
      rw [hnil] at hmem; cases hmem
    split
    · next h0 => exact absurd h0 hcard_ne0
    · next _ =>
      let S_old2 := fun v => (roundSOld1 σ fullDrain v ∧ ¬ rescueD TG σ M v) ∨
        U.select σ (roundW0 σ fullDrain) (rescueD TG σ M) (roundSOld1 σ fullDrain) v
      let S_old3 := fun v => S_old2 v ∧ ¬ Gamma v
      letI dS3 : DecidablePred S_old3 := decPred S_old3
      have hS3_eq : S_old3 = S_old3' := funext fun v => propext (hS3_iff v)
      have hq_nil : @phase3QExt TG σ Gamma dG = [] := by
        unfold phase3QExt
        apply List.map_eq_nil_iff.mpr
        apply List.filter_eq_nil_iff.mpr
        intro e he
        simp only [decide_eq_true_eq, not_and]
        intro hsrc hnotdst _
        exact hnotdst ((hG_iff e.dst).mpr (hQext_empty e he ((hG_iff e.src).mp hsrc)))
      rw [hq_nil, cascadeRelease_nil]
      have hstate_eq : @phase3WhiteState σ fullDrain S_old3 Gamma dS3 dG =
          @phase3WhiteState σ fullDrain S_old3' Gamma' dS3' dG' := by
        have hcong : ∀ (s1 s2 g1 g2 : ObjId → Prop)
            (ds1 : DecidablePred s1) (ds2 : DecidablePred s2)
            (dg1 : DecidablePred g1) (dg2 : DecidablePred g2),
            s1 = s2 → g1 = g2 →
            @phase3WhiteState σ fullDrain s1 g1 ds1 dg1 =
            @phase3WhiteState σ fullDrain s2 g2 ds2 dg2 := by
          intro s1 s2 g1 g2 ds1 ds2 dg1 dg2 hs hg
          subst hs; subst hg
          rw [Subsingleton.elim ds1 ds2, Subsingleton.elim dg1 dg2]
        exact hcong S_old3 S_old3' Gamma Gamma' dS3 dS3' dG dG' hS3_eq hG_eq
      exact Prod.ext hstate_eq (Prod.ext hcard_eq rfl)

/-! ### 10.3 Two-Object Synchronized `MinorGC` Weak-Upgrade Core-IR Regression -/

/-- **Two-Object Synchronized `MinorGC` Weak-Upgrade Core-IR Function (`twoObjWeakMinorFn`)**:
    ```
    0: r0 = alloc(Node)                                                -- a = alloc()
    1: r1 = alloc(Node)                                                -- b = alloc()
    2: r0.0 = r1 [copy, elide (freshDisjoint ⟨0,0⟩ valueFreshAfterReceiver)]  -- ① a.f = b (CHECKED ELISION!)
    3: r1.0 = r0 [copy, barrier]                                       -- ① b.f = a (barrier on both)
       -- ② Synchronized Base MajorGC at idx = 4 (while rooted) --
    4: r2 = weak_downgrade(r0)                                         -- ② w = weak(a)
    5: r0.1 = r1 [copy, barrier]                                       -- ③ unelided parallel write a.g = b
    6: release(r0)                                                     -- ③ drop external root a
    7: release(r1)                                                     -- ③ drop external root b
       -- ④ Synchronized Base MinorGC at idx = 8 (seeding S_new only) --
    8: r3 = weak_upgrade(r2)                                           -- ⑤ weak_upgrade(w)
    T: ret r3                                                          -- ⑤ null (false) vs ptr 0 (true)
    ``` -/
def twoObjWeakMinorFn : CoreFunction where
  params := []
  retTy := .nominal 1
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 0, .nominal 1, .alloc 1, 0, 1⟩,
        ⟨some 1, .nominal 1, .alloc 1, 1, 2⟩,
        ⟨none, .scalar, .fieldStore (.reg 0) 0 (.reg 1) .copy
          (.elide ⟨.reg 0, .reg 1, 2, .freshDisjoint ⟨0, 0⟩ .valueFreshAfterReceiver⟩), 2, 3⟩,
        ⟨none, .scalar, .fieldStore (.reg 1) 0 (.reg 0) .copy .barrier, 3, 4⟩,
        ⟨some 2, .weak (some 1), .weakDowngrade (.reg 0), 4, 5⟩,
        ⟨none, .scalar, .fieldStore (.reg 0) 1 (.reg 1) .copy .barrier, 5, 6⟩,
        ⟨none, .scalar, .release (.reg 0), 6, 7⟩,
        ⟨none, .scalar, .release (.reg 1), 7, 8⟩,
        ⟨some 3, .nominal 1, .weakUpgrade (.reg 2), 8, 9⟩
      ]
      term := .ret (.reg 3) }
  ]
  numRegs := 4
  regTy := fun r => if r == 2 then .weak (some 1) else .nominal 1
  regDef := fun r =>
    if r == 0 then some (.inst ⟨0, 0⟩)
    else if r == 1 then some (.inst ⟨0, 1⟩)
    else if r == 2 then some (.inst ⟨0, 4⟩)
    else if r == 3 then some (.inst ⟨0, 8⟩)
    else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ _ => .uninit

/-- `twoObjWeakMinorFn` passes the full Core-IR static checker `checkFunction` (R1–R8),
    certifying that barrier elimination on ① `a.f = b` (`FreshDisjoint`) is 100% valid! -/
theorem twoObjWeakMinorFn_checked :
    checkFunction twoSlotTG twoSlotFS twoObjWeakMinorFn = true := by
  decide

/-- Concrete states for the 2-object synchronized `MinorGC` weak-upgrade trace. -/
private def twoObjInitExec : ExecState where
  blk := 0
  idx := 0
  regs := fun _ => none
  ownedMult := fun _ => 0
  extRoots := fun _ => 0
  weakTys := fun _ => none
  heap := initState
  nextObj := 0
  nextWeak := 0
  returned := none

private def twoObjHeap0 : SafeState := execAlloc twoSlotTG initState 0 (by decide) 1
private def twoObjHeap1 : SafeState := execAlloc twoSlotTG twoObjHeap0 1 (by decide) 1
-- Step ①: `a.f = b` (elided on checked vs barrier on forced), then `b.f = a` (barrier on both).
private def twoObjHeap2_chk : SafeState := execStoreCopy twoSlotTG twoObjHeap1 0 0 (Val.ptr 1) .elide
private def twoObjHeap2_frc : SafeState := execStoreCopy twoSlotTG twoObjHeap1 0 0 (Val.ptr 1) .barrier
private def twoObjHeap3_chk : SafeState := execStoreCopy twoSlotTG twoObjHeap2_chk 1 0 (Val.ptr 0) .barrier
private def twoObjHeap3_frc : SafeState := execStoreCopy twoSlotTG twoObjHeap2_frc 1 0 (Val.ptr 0) .barrier
-- Step ② (concrete post-MajorGC heaps): `S_old = {b}` vs `{a, b}`, `S_new = ∅`.
private def twoObjHeap4_chk : SafeState := phase2bState twoObjHeap3_chk true (fun v => v = 1)
private def twoObjHeap4_frc : SafeState := phase2bState twoObjHeap3_frc true (fun v => v = 0 ∨ v = 1)

private theorem twoObjHeap4_chk_isArc0 : twoObjHeap4_chk.isArc 0 = true := by decide
private theorem twoObjHeap4_frc_isArc0 : twoObjHeap4_frc.isArc 0 = true := by decide
private theorem twoObjHeap4_chk_freshW0 : (0 : WeakId) ∉ twoObjHeap4_chk.weakIds := by decide
private theorem twoObjHeap4_frc_freshW0 : (0 : WeakId) ∉ twoObjHeap4_frc.weakIds := by decide

-- Step ②b: `w = weak(a)`.
private def twoObjHeap5_chk : SafeState :=
  (execWeakDowngradeCore twoObjHeap4_chk 0 0 twoObjHeap4_chk_freshW0 (some 1) (fun _ => none) 0).1
private def twoObjHeap5_frc : SafeState :=
  (execWeakDowngradeCore twoObjHeap4_frc 0 0 twoObjHeap4_frc_freshW0 (some 1) (fun _ => none) 0).1
-- Step ③: unelided parallel write `a.g = b`, then drop external roots of `a` and `b`.
private def twoObjHeap6_chk : SafeState := execStoreCopy twoSlotTG twoObjHeap5_chk 0 1 (Val.ptr 1) .barrier
private def twoObjHeap6_frc : SafeState := execStoreCopy twoSlotTG twoObjHeap5_frc 0 1 (Val.ptr 1) .barrier
private def twoObjHeap7_chk : SafeState := execDropRoot twoSlotTG twoObjHeap6_chk 0
private def twoObjHeap7_frc : SafeState := execDropRoot twoSlotTG twoObjHeap6_frc 0
private def twoObjHeap8_chk : SafeState := execDropRoot twoSlotTG twoObjHeap7_chk 1
private def twoObjHeap8_frc : SafeState := execDropRoot twoSlotTG twoObjHeap7_frc 1
-- Step ④ (concrete post-MinorGC heap for checked): `{a, b}` reclaimed, `w` invalidated.
private def twoObjHeap9_chk : SafeState :=
  phase3WhiteState twoObjHeap8_chk false (fun _ => False) (fun v => v = 0 ∨ v = 1)

private theorem twoObjHeap3_wf_and_majorGC :
    WF twoSlotTG twoObjHeap3_chk ∧
    WF twoSlotTG twoObjHeap3_frc ∧
    (majorGC twoSlotTG (baseSurvivorOp twoSlotTG) twoObjHeap3_chk).1 = twoObjHeap4_chk ∧
    (majorGC twoSlotTG (baseSurvivorOp twoSlotTG) twoObjHeap3_frc).1 = twoObjHeap4_frc := by
  have hwf0 : WF twoSlotTG twoObjHeap0 := obs_execAlloc_preserves_wf initState_wf_twoSlotTG (by decide) 1
  have hwf1 : WF twoSlotTG twoObjHeap1 := obs_execAlloc_preserves_wf hwf0 (by decide) 1
  have ⟨r1_0, hr1_0⟩ : ∃ r, twoObjHeap1.heap 0 = some r := by
    have hs := (twoObjHeap1.heap_dom 0).mpr (by decide)
    cases h : twoObjHeap1.heap 0 with
    | none => simp [h] at hs
    | some r => exact ⟨r, rfl⟩
  have hr1_0_ty : r1_0.ty = 1 := by
    have h : (twoObjHeap1.heap 0).map ObjRecord.ty = some 1 := by decide
    rw [hr1_0] at h; exact Option.some.inj h
  have hwf2_chk : WF twoSlotTG twoObjHeap2_chk := by
    have hsw := (theorem_1_storeCopy_preservation hwf1.toStructural .elide (u := 0) (s := 0) (y := Val.ptr 1)
      hr1_0 (by rw [hr1_0_ty]; decide) (fun v hv => by cases hv; decide)
      (twoSlotTG_storeTypeCompat (by decide) (fun v hv => by cases hv; decide))
      (receiverExternalRootAnchor_of_direct_root (by decide) (by decide))).1
    apply hsw.toWF
    have hE : (twoObjHeap2_chk.G_heap twoSlotTG).edges = [⟨0, 0, 1⟩] := by decide
    intro v hcyc
    have hstep : ∀ a b, ReachPlus (twoObjHeap2_chk.G_heap twoSlotTG) a b → a = 0 ∧ b = 1 := by
      intro a b hp
      cases hp with
      | single hadj =>
        obtain ⟨e, he, hs, hd⟩ := hadj; rw [hE] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
        exact ⟨hs.symm, hd.symm⟩
      | step hadj hp2 =>
        obtain ⟨e1, he1, _, hd1⟩ := hadj; rw [hE] at he1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he1; subst he1
        cases hp2 with
        | single hadj2 =>
          obtain ⟨e2, he2, hs2, _⟩ := hadj2; rw [hE] at he2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he2; subst he2
          have : (0 : ObjId) = 1 := hs2.trans hd1.symm; cases this
        | step hadj2 _ =>
          obtain ⟨e2, he2, hs2, _⟩ := hadj2; rw [hE] at he2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he2; subst he2
          have : (0 : ObjId) = 1 := hs2.trans hd1.symm; cases this
    have ⟨h0, h1⟩ := hstep v v (hcyc.mono fun e he => (mem_inducedSubgraph_edges.mp he).1)
    rw [h0] at h1; cases h1
  have hwf2_frc : WF twoSlotTG twoObjHeap2_frc :=
    (storeCopy_barrier_preserves_wf hwf1 (u := 0) (s := 0) (y := Val.ptr 1)
      hr1_0 (by rw [hr1_0_ty]; decide) (fun v hv => by cases hv; decide)
      (twoSlotTG_storeTypeCompat (by decide) (fun v hv => by cases hv; decide))
      (receiverExternalRootAnchor_of_direct_root (by decide) (by decide))
      (fun _ _ => by decide)).1
  have ⟨r2_chk_1, hr2_chk_1⟩ : ∃ r, twoObjHeap2_chk.heap 1 = some r := by
    have hs := (twoObjHeap2_chk.heap_dom 1).mpr (by decide)
    cases h : twoObjHeap2_chk.heap 1 with
    | none => simp [h] at hs
    | some r => exact ⟨r, rfl⟩
  have hr2_chk_1_ty : r2_chk_1.ty = 1 := by
    have h : (twoObjHeap2_chk.heap 1).map ObjRecord.ty = some 1 := by decide
    rw [hr2_chk_1] at h; exact Option.some.inj h
  have hwf3_chk : WF twoSlotTG twoObjHeap3_chk :=
    (storeCopy_barrier_preserves_wf hwf2_chk (u := 1) (s := 0) (y := Val.ptr 0)
      hr2_chk_1 (by rw [hr2_chk_1_ty]; decide) (fun v hv => by cases hv; decide)
      (twoSlotTG_storeTypeCompat (by decide) (fun v hv => by cases hv; decide))
      (receiverExternalRootAnchor_of_direct_root (by decide) (by decide))
      (fun _ _ => by decide)).1
  have ⟨r2_frc_1, hr2_frc_1⟩ : ∃ r, twoObjHeap2_frc.heap 1 = some r := by
    have hs := (twoObjHeap2_frc.heap_dom 1).mpr (by decide)
    cases h : twoObjHeap2_frc.heap 1 with
    | none => simp [h] at hs
    | some r => exact ⟨r, rfl⟩
  have hr2_frc_1_ty : r2_frc_1.ty = 1 := by
    have h : (twoObjHeap2_frc.heap 1).map ObjRecord.ty = some 1 := by decide
    rw [hr2_frc_1] at h; exact Option.some.inj h
  have hwf3_frc : WF twoSlotTG twoObjHeap3_frc :=
    (storeCopy_barrier_preserves_wf hwf2_frc (u := 1) (s := 0) (y := Val.ptr 0)
      hr2_frc_1 (by rw [hr2_frc_1_ty]; decide) (fun v hv => by cases hv; decide)
      (twoSlotTG_storeTypeCompat (by decide) (fun v hv => by cases hv; decide))
      (receiverExternalRootAnchor_of_direct_root (by decide) (by decide))
      (fun _ _ => by decide)).1
  have h3_chk_Gcyc : (twoObjHeap3_chk.G_cyc twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩] := by decide
  have h3_frc_Gcyc : (twoObjHeap3_frc.G_cyc twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩] := by decide
  have h3_chk_sNew : twoObjHeap3_chk.sNew = [1] := by decide
  have h3_chk_sOld : twoObjHeap3_chk.sOld = [] := by decide
  have h3_frc_sNew : twoObjHeap3_frc.sNew = [1, 0] := by decide
  have h3_frc_sOld : twoObjHeap3_frc.sOld = [] := by decide
  -- Evaluate checked MajorGC -> `twoObjHeap4_chk` (`sOld = [1]`, `sNew = []`).
  have hM_chk : ∀ v, markGrayM twoSlotTG twoObjHeap3_chk
      (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False)) v ↔ (v = 0 ∨ v = 1) := by
    intro v
    constructor
    · rintro ⟨s, hs, _, hreach⟩
      have hs1 : s = 1 := by
        rcases hs with (hsn | hso) | ⟨hF, _⟩
        · rw [h3_chk_sNew] at hsn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsn; exact hsn
        · rw [h3_chk_sOld] at hso; cases hso
        · cases hF
      have hwalk : ∀ a b, Reach (twoObjHeap3_chk.G_cyc twoSlotTG) a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
        intro a b hr
        induction hr with
        | refl => exact id
        | step hadj _ ih =>
          intro _; obtain ⟨e, he, _, hd⟩ := hadj; rw [h3_chk_Gcyc] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> apply ih <;> simp [hd.symm]
      exact hwalk s v hreach (Or.inr hs1)
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inl (Or.inl (by rw [h3_chk_sNew]; decide)), by decide,
          Reach.single ⟨⟨1, 0, 0⟩, by rw [h3_chk_Gcyc]; decide, rfl, rfl⟩⟩
      · exact ⟨1, Or.inl (Or.inl (by rw [h3_chk_sNew]; decide)), by decide, Reach.refl 1⟩
  letI dM_chk : DecidablePred (markGrayM twoSlotTG twoObjHeap3_chk
      (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))) := decPred _
  have hD_chk : ∀ v, rescueD twoSlotTG twoObjHeap3_chk
      (markGrayM twoSlotTG twoObjHeap3_chk (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))) v ↔
      (v = 0 ∨ v = 1) := by
    intro v
    constructor
    · intro hD; exact (hM_chk v).mp (rescueD_subset_M hD)
    · rintro (rfl | rfl)
      · have htr : trialRc twoSlotTG twoObjHeap3_chk
            (markGrayM twoSlotTG twoObjHeap3_chk (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))) 0 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_chk ((hM_chk 0).mpr (Or.inl rfl))]
          have : twoObjHeap3_chk.roots 0 = 1 := by decide
          omega
        exact rescueD0_subset_rescueD ⟨(hM_chk 0).mpr (Or.inl rfl), htr⟩
      · have htr : trialRc twoSlotTG twoObjHeap3_chk
            (markGrayM twoSlotTG twoObjHeap3_chk (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))) 1 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_chk ((hM_chk 1).mpr (Or.inr rfl))]
          have : twoObjHeap3_chk.roots 1 = 1 := by decide
          omega
        exact rescueD0_subset_rescueD ⟨(hM_chk 1).mpr (Or.inr rfl), htr⟩
  have hG_chk_emp : ∀ v ∈ twoObjHeap3_chk.liveIds, ¬ whiteGamma twoSlotTG twoObjHeap3_chk
      (markGrayM twoSlotTG twoObjHeap3_chk (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))) v :=
    fun v _ ⟨hM, hnotD⟩ => hnotD ((hD_chk v).mpr ((hM_chk v).mp hM))
  have hS_chk_iff : ∀ v,
      ((roundSOld1 twoObjHeap3_chk true v ∧ ¬ rescueD twoSlotTG twoObjHeap3_chk
          (markGrayM twoSlotTG twoObjHeap3_chk (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))) v) ∨
        (baseSurvivorOp twoSlotTG).select twoObjHeap3_chk (roundW0 twoObjHeap3_chk true)
          (rescueD twoSlotTG twoObjHeap3_chk (markGrayM twoSlotTG twoObjHeap3_chk
            (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))))
          (roundSOld1 twoObjHeap3_chk true) v) ↔ v = 1 := by
    intro v
    simp only [roundSOld1, ite_true, false_and, false_or, baseSurvivorOp, baseSurvivorSelect, roundW0,
      SafeState.witnesses, h3_chk_sNew, h3_chk_sOld, List.not_mem_nil, or_false, List.mem_cons]
    constructor
    · rintro ⟨rfl, _, _⟩; rfl
    · rintro rfl
      refine ⟨rfl, (hD_chk 1).mpr (Or.inr rfl), ?_⟩
      letI : DecidablePred (rescueD twoSlotTG twoObjHeap3_chk
          (markGrayM twoSlotTG twoObjHeap3_chk (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False)))) := decPred _
      have he10 : ⟨1, 0, 0⟩ ∈ (inducedSubgraph (twoObjHeap3_chk.G_cyc twoSlotTG)
          (rescueD twoSlotTG twoObjHeap3_chk (markGrayM twoSlotTG twoObjHeap3_chk
            (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))))).edges :=
        mem_inducedSubgraph_edges.mpr ⟨by rw [h3_chk_Gcyc]; decide, (hD_chk 1).mpr (Or.inr rfl), (hD_chk 0).mpr (Or.inl rfl)⟩
      have he01 : ⟨0, 0, 1⟩ ∈ (inducedSubgraph (twoObjHeap3_chk.G_cyc twoSlotTG)
          (rescueD twoSlotTG twoObjHeap3_chk (markGrayM twoSlotTG twoObjHeap3_chk
            (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))))).edges :=
        mem_inducedSubgraph_edges.mpr ⟨by rw [h3_chk_Gcyc]; decide, (hD_chk 0).mpr (Or.inl rfl), (hD_chk 1).mpr (Or.inr rfl)⟩
      exact ReachPlus.step ⟨⟨1, 0, 0⟩, he10, rfl, rfl⟩ (ReachPlus.single ⟨⟨0, 0, 1⟩, he01, rfl, rfl⟩)
  have hr4_chk : collectRound twoSlotTG (baseSurvivorOp twoSlotTG) twoObjHeap3_chk true (fun _ => False) =
      (twoObjHeap4_chk, 0, []) :=
    obs_collectRound_eval_zero (baseSurvivorOp twoSlotTG) true (fun _ => False) (fun v => v = 1)
      ⟨1, by decide, Or.inl (Or.inl (by rw [h3_chk_sNew]; decide))⟩ hG_chk_emp hS_chk_iff
  have hmaj_chk : (majorGC twoSlotTG (baseSurvivorOp twoSlotTG) twoObjHeap3_chk).1 = twoObjHeap4_chk := by
    have hlen : twoObjHeap3_chk.liveIds.length + 1 = 3 := by decide
    change (majorGCFuel twoSlotTG (baseSurvivorOp twoSlotTG) (twoObjHeap3_chk.liveIds.length + 1) twoObjHeap3_chk).1 = _
    rw [hlen]; unfold majorGCFuel
    simp only [show ¬ (twoObjHeap3_chk.sNew = [] ∧ twoObjHeap3_chk.sOld = []) by simp [h3_chk_sNew],
      ite_false, hr4_chk, ite_true]
  -- Evaluate forced MajorGC -> `twoObjHeap4_frc` (`sOld = [1, 0]`, `sNew = []`).
  have hM_frc : ∀ v, markGrayM twoSlotTG twoObjHeap3_frc
      (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False)) v ↔ (v = 0 ∨ v = 1) := by
    intro v
    constructor
    · rintro ⟨s, hs, _, hreach⟩
      have hs01 : s = 0 ∨ s = 1 := by
        rcases hs with (hsn | hso) | ⟨hF, _⟩
        · rw [h3_frc_sNew] at hsn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsn
          exact hsn.elim Or.inr Or.inl
        · rw [h3_frc_sOld] at hso; cases hso
        · cases hF
      have hwalk : ∀ a b, Reach (twoObjHeap3_frc.G_cyc twoSlotTG) a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
        intro a b hr
        induction hr with
        | refl => exact id
        | step hadj _ ih =>
          intro _; obtain ⟨e, he, _, hd⟩ := hadj; rw [h3_frc_Gcyc] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> apply ih <;> simp [hd.symm]
      exact hwalk s v hreach hs01
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl (Or.inl (by rw [h3_frc_sNew]; decide)), by decide, Reach.refl 0⟩
      · exact ⟨1, Or.inl (Or.inl (by rw [h3_frc_sNew]; decide)), by decide, Reach.refl 1⟩
  letI dM_frc : DecidablePred (markGrayM twoSlotTG twoObjHeap3_frc
      (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))) := decPred _
  have hD_frc : ∀ v, rescueD twoSlotTG twoObjHeap3_frc
      (markGrayM twoSlotTG twoObjHeap3_frc (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))) v ↔
      (v = 0 ∨ v = 1) := by
    intro v
    constructor
    · intro hD; exact (hM_frc v).mp (rescueD_subset_M hD)
    · rintro (rfl | rfl)
      · have htr : trialRc twoSlotTG twoObjHeap3_frc
            (markGrayM twoSlotTG twoObjHeap3_frc (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))) 0 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_frc ((hM_frc 0).mpr (Or.inl rfl))]
          have : twoObjHeap3_frc.roots 0 = 1 := by decide
          omega
        exact rescueD0_subset_rescueD ⟨(hM_frc 0).mpr (Or.inl rfl), htr⟩
      · have htr : trialRc twoSlotTG twoObjHeap3_frc
            (markGrayM twoSlotTG twoObjHeap3_frc (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))) 1 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_frc ((hM_frc 1).mpr (Or.inr rfl))]
          have : twoObjHeap3_frc.roots 1 = 1 := by decide
          omega
        exact rescueD0_subset_rescueD ⟨(hM_frc 1).mpr (Or.inr rfl), htr⟩
  have hG_frc_emp : ∀ v ∈ twoObjHeap3_frc.liveIds, ¬ whiteGamma twoSlotTG twoObjHeap3_frc
      (markGrayM twoSlotTG twoObjHeap3_frc (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))) v :=
    fun v _ ⟨hM, hnotD⟩ => hnotD ((hD_frc v).mpr ((hM_frc v).mp hM))
  have hS_frc_iff : ∀ v,
      ((roundSOld1 twoObjHeap3_frc true v ∧ ¬ rescueD twoSlotTG twoObjHeap3_frc
          (markGrayM twoSlotTG twoObjHeap3_frc (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))) v) ∨
        (baseSurvivorOp twoSlotTG).select twoObjHeap3_frc (roundW0 twoObjHeap3_frc true)
          (rescueD twoSlotTG twoObjHeap3_frc (markGrayM twoSlotTG twoObjHeap3_frc
            (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))))
          (roundSOld1 twoObjHeap3_frc true) v) ↔ (v = 0 ∨ v = 1) := by
    intro v
    simp only [roundSOld1, ite_true, false_and, false_or, baseSurvivorOp, baseSurvivorSelect, roundW0,
      SafeState.witnesses, h3_frc_sNew, h3_frc_sOld, List.not_mem_nil, or_false, List.mem_cons]
    letI : DecidablePred (rescueD twoSlotTG twoObjHeap3_frc
        (markGrayM twoSlotTG twoObjHeap3_frc (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False)))) := decPred _
    have he10 : ⟨1, 0, 0⟩ ∈ (inducedSubgraph (twoObjHeap3_frc.G_cyc twoSlotTG)
        (rescueD twoSlotTG twoObjHeap3_frc (markGrayM twoSlotTG twoObjHeap3_frc
          (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))))).edges :=
      mem_inducedSubgraph_edges.mpr ⟨by rw [h3_frc_Gcyc]; decide, (hD_frc 1).mpr (Or.inr rfl), (hD_frc 0).mpr (Or.inl rfl)⟩
    have he01 : ⟨0, 0, 1⟩ ∈ (inducedSubgraph (twoObjHeap3_frc.G_cyc twoSlotTG)
        (rescueD twoSlotTG twoObjHeap3_frc (markGrayM twoSlotTG twoObjHeap3_frc
          (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))))).edges :=
      mem_inducedSubgraph_edges.mpr ⟨by rw [h3_frc_Gcyc]; decide, (hD_frc 0).mpr (Or.inl rfl), (hD_frc 1).mpr (Or.inr rfl)⟩
    constructor
    · rintro ⟨h10, _, _⟩; exact h10.elim Or.inr Or.inl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr rfl, (hD_frc 0).mpr (Or.inl rfl),
          ReachPlus.step ⟨⟨0, 0, 1⟩, he01, rfl, rfl⟩ (ReachPlus.single ⟨⟨1, 0, 0⟩, he10, rfl, rfl⟩)⟩
      · exact ⟨Or.inl rfl, (hD_frc 1).mpr (Or.inr rfl),
          ReachPlus.step ⟨⟨1, 0, 0⟩, he10, rfl, rfl⟩ (ReachPlus.single ⟨⟨0, 0, 1⟩, he01, rfl, rfl⟩)⟩
  have hr4_frc : collectRound twoSlotTG (baseSurvivorOp twoSlotTG) twoObjHeap3_frc true (fun _ => False) =
      (twoObjHeap4_frc, 0, []) :=
    obs_collectRound_eval_zero (baseSurvivorOp twoSlotTG) true (fun _ => False) (fun v => v = 0 ∨ v = 1)
      ⟨1, by decide, Or.inl (Or.inl (by rw [h3_frc_sNew]; decide))⟩ hG_frc_emp hS_frc_iff
  have hmaj_frc : (majorGC twoSlotTG (baseSurvivorOp twoSlotTG) twoObjHeap3_frc).1 = twoObjHeap4_frc := by
    have hlen : twoObjHeap3_frc.liveIds.length + 1 = 3 := by decide
    change (majorGCFuel twoSlotTG (baseSurvivorOp twoSlotTG) (twoObjHeap3_frc.liveIds.length + 1) twoObjHeap3_frc).1 = _
    rw [hlen]; unfold majorGCFuel
    simp only [show ¬ (twoObjHeap3_frc.sNew = [] ∧ twoObjHeap3_frc.sOld = []) by simp [h3_frc_sNew],
      ite_false, hr4_frc, ite_true]
  exact ⟨hwf3_chk, hwf3_frc, hmaj_chk, hmaj_frc⟩

private theorem twoObjHeap8_wf_and_minorGC :
    WF twoSlotTG twoObjHeap8_chk ∧
    WF twoSlotTG twoObjHeap8_frc ∧
    (minorGC twoSlotTG (baseSurvivorOp twoSlotTG) twoObjHeap8_chk).1 = twoObjHeap9_chk ∧
    (minorGC twoSlotTG (baseSurvivorOp twoSlotTG) twoObjHeap8_frc).1 = twoObjHeap8_frc := by
  obtain ⟨hwf3_chk, hwf3_frc, hmaj_chk, hmaj_frc⟩ := twoObjHeap3_wf_and_majorGC
  have hwf4_chk : WF twoSlotTG twoObjHeap4_chk := by
    rw [← hmaj_chk]; exact (theorem_2_majorGC_sound (baseSurvivorOp twoSlotTG) hwf3_chk).wf'
  have hwf4_frc : WF twoSlotTG twoObjHeap4_frc := by
    rw [← hmaj_frc]; exact (theorem_2_majorGC_sound (baseSurvivorOp twoSlotTG) hwf3_frc).wf'
  -- Step ②b `WF` via `execWeakDowngrade`
  have hwf5_chk : WF twoSlotTG twoObjHeap5_chk := by
    have hsw := theorem_1_arc_preservation hwf4_chk.toStructural
      (MutatorStep.weakDowngrade (o := 0) (cbFresh := 0) twoObjHeap4_chk_isArc0 twoObjHeap4_chk_freshW0)
    have h5eq : twoObjHeap5_chk = execWeakDowngrade twoObjHeap4_chk 0 0 twoObjHeap4_chk_freshW0 := by
      unfold twoObjHeap5_chk execWeakDowngradeCore; split <;> rfl
    rw [h5eq]
    apply hsw.toWF
    intro v hcyc
    have hsub : ∀ e ∈ (inducedSubgraph ((execWeakDowngrade twoObjHeap4_chk 0 0 twoObjHeap4_chk_freshW0).G_heap twoSlotTG)
          (fun x => ¬ (execWeakDowngrade twoObjHeap4_chk 0 0 twoObjHeap4_chk_freshW0).witnesses x)).edges,
        e ∈ (inducedSubgraph (twoObjHeap4_chk.G_heap twoSlotTG) (fun x => ¬ twoObjHeap4_chk.witnesses x)).edges := by
      intro e he
      have hE : ((execWeakDowngrade twoObjHeap4_chk 0 0 twoObjHeap4_chk_freshW0).G_heap twoSlotTG).edges =
          (twoObjHeap4_chk.G_heap twoSlotTG).edges := by decide
      have hW : ∀ x, (execWeakDowngrade twoObjHeap4_chk 0 0 twoObjHeap4_chk_freshW0).witnesses x ↔
          twoObjHeap4_chk.witnesses x := by
        intro x; unfold SafeState.witnesses
        have hsn1 : (execWeakDowngrade twoObjHeap4_chk 0 0 twoObjHeap4_chk_freshW0).sNew = [] := by decide
        have hsn2 : twoObjHeap4_chk.sNew = [] := by decide
        have hso1 : (execWeakDowngrade twoObjHeap4_chk 0 0 twoObjHeap4_chk_freshW0).sOld = [1] := by decide
        have hso2 : twoObjHeap4_chk.sOld = [1] := by decide
        rw [hsn1, hsn2, hso1, hso2]
      obtain ⟨he0, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
      rw [hE] at he0
      exact mem_inducedSubgraph_edges.mpr ⟨he0, fun h => hns ((hW _).mpr h), fun h => hnd ((hW _).mpr h)⟩
    exact hwf4_chk.i5_dfvs v (hcyc.mono hsub)
  have hwf5_frc : WF twoSlotTG twoObjHeap5_frc := by
    have hsw := theorem_1_arc_preservation hwf4_frc.toStructural
      (MutatorStep.weakDowngrade (o := 0) (cbFresh := 0) twoObjHeap4_frc_isArc0 twoObjHeap4_frc_freshW0)
    have h5eq : twoObjHeap5_frc = execWeakDowngrade twoObjHeap4_frc 0 0 twoObjHeap4_frc_freshW0 := by
      unfold twoObjHeap5_frc execWeakDowngradeCore; split <;> rfl
    rw [h5eq]
    apply hsw.toWF
    intro v hcyc
    have hE0 : (inducedSubgraph ((execWeakDowngrade twoObjHeap4_frc 0 0 twoObjHeap4_frc_freshW0).G_heap twoSlotTG)
        (fun x => ¬ (execWeakDowngrade twoObjHeap4_frc 0 0 twoObjHeap4_frc_freshW0).witnesses x)).edges = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      have hall : ((execWeakDowngrade twoObjHeap4_frc 0 0 twoObjHeap4_frc_freshW0).G_heap twoSlotTG).edges =
          [⟨1, 0, 0⟩, ⟨0, 0, 1⟩] := by decide
      rw [hall] at he
      have hso : (execWeakDowngrade twoObjHeap4_frc 0 0 twoObjHeap4_frc_freshW0).sOld = [1, 0] := by decide
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;>
        simp [SafeState.witnesses, hso]
    cases hcyc with
    | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hE0] at he; cases he
    | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hE0] at he; cases he
  -- Step ③a: parallel write `a.g = b` (slot 1, `.barrier` on both) preserves `WF`.
  have ⟨r5_chk_0, hr5_chk_0⟩ : ∃ r, twoObjHeap5_chk.heap 0 = some r := by
    have hs := (twoObjHeap5_chk.heap_dom 0).mpr (by decide)
    cases h : twoObjHeap5_chk.heap 0 with | none => simp [h] at hs | some r => exact ⟨r, rfl⟩
  have hr5_chk_0_ty : r5_chk_0.ty = 1 := by
    have h : (twoObjHeap5_chk.heap 0).map ObjRecord.ty = some 1 := by decide
    rw [hr5_chk_0] at h; exact Option.some.inj h
  have hwf6_chk : WF twoSlotTG twoObjHeap6_chk :=
    (storeCopy_barrier_preserves_wf hwf5_chk (u := 0) (s := 1) (y := Val.ptr 1)
      hr5_chk_0 (by rw [hr5_chk_0_ty]; decide) (fun v hv => by cases hv; decide)
      (twoSlotTG_storeTypeCompat (by decide) (fun v hv => by cases hv; decide))
      (receiverExternalRootAnchor_of_direct_root (by decide) (by decide))
      (fun _ _ => by decide)).1
  have ⟨r5_frc_0, hr5_frc_0⟩ : ∃ r, twoObjHeap5_frc.heap 0 = some r := by
    have hs := (twoObjHeap5_frc.heap_dom 0).mpr (by decide)
    cases h : twoObjHeap5_frc.heap 0 with | none => simp [h] at hs | some r => exact ⟨r, rfl⟩
  have hr5_frc_0_ty : r5_frc_0.ty = 1 := by
    have h : (twoObjHeap5_frc.heap 0).map ObjRecord.ty = some 1 := by decide
    rw [hr5_frc_0] at h; exact Option.some.inj h
  have hwf6_frc : WF twoSlotTG twoObjHeap6_frc :=
    (storeCopy_barrier_preserves_wf hwf5_frc (u := 0) (s := 1) (y := Val.ptr 1)
      hr5_frc_0 (by rw [hr5_frc_0_ty]; decide) (fun v hv => by cases hv; decide)
      (twoSlotTG_storeTypeCompat (by decide) (fun v hv => by cases hv; decide))
      (receiverExternalRootAnchor_of_direct_root (by decide) (by decide))
      (fun _ _ => by decide)).1
  -- Step ③b: `dropRoot 0`, `dropRoot 1` preserve `WF` (since `witnesses` covers both `0` and `1` on both sides!).
  have hdrop_wf : ∀ (σ : SafeState) (o : ObjId), WF twoSlotTG σ → σ.roots o ≥ 1 →
      (∀ e ∈ (execDropRoot twoSlotTG σ o).G_heap twoSlotTG |>.edges,
        (execDropRoot twoSlotTG σ o).witnesses e.src) →
      WF twoSlotTG (execDropRoot twoSlotTG σ o) := by
    intro σ o hwf hroot hcov
    have hsw := theorem_1_arc_preservation hwf.toStructural (MutatorStep.dropRoot hroot)
    apply hsw.toWF
    intro v hcyc
    cases hcyc with
    | single hadj =>
      obtain ⟨e, he, _, _⟩ := hadj
      obtain ⟨he0, hns, _⟩ := mem_inducedSubgraph_edges.mp he
      exact hns (hcov e he0)
    | step hadj _ =>
      obtain ⟨e, he, _, _⟩ := hadj
      obtain ⟨he0, hns, _⟩ := mem_inducedSubgraph_edges.mp he
      exact hns (hcov e he0)
  have hwf7_chk : WF twoSlotTG twoObjHeap7_chk :=
    hdrop_wf twoObjHeap6_chk 0 hwf6_chk (by decide) (by
      have hE : (twoObjHeap7_chk.G_heap twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩] := by decide
      have hsn : twoObjHeap7_chk.sNew = [0] := by decide
      have hso : twoObjHeap7_chk.sOld = [1] := by decide
      intro e he
      change e ∈ (twoObjHeap7_chk.G_heap twoSlotTG).edges at he
      change twoObjHeap7_chk.witnesses e.src
      rw [hE] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [SafeState.witnesses, hsn, hso])
  have hwf8_chk : WF twoSlotTG twoObjHeap8_chk :=
    hdrop_wf twoObjHeap7_chk 1 hwf7_chk (by decide) (by
      have hE : (twoObjHeap8_chk.G_heap twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩] := by decide
      have hsn : twoObjHeap8_chk.sNew = [0] := by decide
      have hso : twoObjHeap8_chk.sOld = [1] := by decide
      intro e he
      change e ∈ (twoObjHeap8_chk.G_heap twoSlotTG).edges at he
      change twoObjHeap8_chk.witnesses e.src
      rw [hE] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [SafeState.witnesses, hsn, hso])
  have hwf7_frc : WF twoSlotTG twoObjHeap7_frc :=
    hdrop_wf twoObjHeap6_frc 0 hwf6_frc (by decide) (by
      have hE : (twoObjHeap7_frc.G_heap twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩] := by decide
      have hsn : twoObjHeap7_frc.sNew = [] := by decide
      have hso : twoObjHeap7_frc.sOld = [1, 0] := by decide
      intro e he
      change e ∈ (twoObjHeap7_frc.G_heap twoSlotTG).edges at he
      change twoObjHeap7_frc.witnesses e.src
      rw [hE] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [SafeState.witnesses, hsn, hso])
  have hwf8_frc : WF twoSlotTG twoObjHeap8_frc :=
    hdrop_wf twoObjHeap7_frc 1 hwf7_frc (by decide) (by
      have hE : (twoObjHeap8_frc.G_heap twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩] := by decide
      have hsn : twoObjHeap8_frc.sNew = [] := by decide
      have hso : twoObjHeap8_frc.sOld = [1, 0] := by decide
      intro e he
      change e ∈ (twoObjHeap8_frc.G_heap twoSlotTG).edges at he
      change twoObjHeap8_frc.witnesses e.src
      rw [hE] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [SafeState.witnesses, hsn, hso])
  -- Step ④: Evaluate checked `minorGC` -> `twoObjHeap9_chk` (reclaims BOTH `0` and `1`!).
  have h8_chk_sNew : twoObjHeap8_chk.sNew = [0] := by decide
  have h8_chk_Gheap : (twoObjHeap8_chk.G_heap twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩] := by decide
  have h8_chk_Gcyc : (twoObjHeap8_chk.G_cyc twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩] := by decide
  have hM8_chk : ∀ v, markGrayM twoSlotTG twoObjHeap8_chk
      (roundSeeds twoSlotTG twoObjHeap8_chk false (fun _ => False)) v ↔ (v = 0 ∨ v = 1) := by
    intro v
    constructor
    · rintro ⟨s, hs, _, hreach⟩
      have hs0 : s = 0 := by
        rcases hs with hsn | ⟨hF, _⟩
        · simp only [roundW0, Bool.false_eq_true, ite_false, h8_chk_sNew, List.mem_cons, List.not_mem_nil,
            or_false] at hsn; exact hsn
        · cases hF
      have hwalk : ∀ a b, Reach (twoObjHeap8_chk.G_cyc twoSlotTG) a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
        intro a b hr
        induction hr with
        | refl => exact id
        | step hadj _ ih =>
          intro _; obtain ⟨e, he, _, hd⟩ := hadj; rw [h8_chk_Gcyc] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> apply ih <;> simp [hd.symm]
      exact hwalk s v hreach (Or.inl hs0)
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl (by simp [roundW0, h8_chk_sNew]), by decide, Reach.refl 0⟩
      · exact ⟨0, Or.inl (by simp [roundW0, h8_chk_sNew]), by decide,
          Reach.single ⟨⟨0, 0, 1⟩, by rw [h8_chk_Gcyc]; decide, rfl, rfl⟩⟩
  letI dM8_chk : DecidablePred (markGrayM twoSlotTG twoObjHeap8_chk
      (roundSeeds twoSlotTG twoObjHeap8_chk false (fun _ => False))) := decPred _
  have hD8_chk_emp : ∀ v, ¬ rescueD twoSlotTG twoObjHeap8_chk
      (markGrayM twoSlotTG twoObjHeap8_chk (roundSeeds twoSlotTG twoObjHeap8_chk false (fun _ => False))) v := by
    intro v ⟨d, ⟨hdM, hd_tr⟩, _⟩
    rw [lemma_2_5_trialRc_exact hwf8_chk hdM] at hd_tr
    have hno_ext : inDegIn (twoObjHeap8_chk.G_heap twoSlotTG)
        (fun u => ¬ markGrayM twoSlotTG twoObjHeap8_chk
          (roundSeeds twoSlotTG twoObjHeap8_chk false (fun _ => False)) u) d = 0 := by
      unfold inDegIn
      have hnil : (twoObjHeap8_chk.G_heap twoSlotTG).edges.filter (fun e => decide
          (¬ markGrayM twoSlotTG twoObjHeap8_chk
            (roundSeeds twoSlotTG twoObjHeap8_chk false (fun _ => False)) e.src ∧ e.dst = d)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he; rw [h8_chk_Gheap] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        simp only [decide_eq_true_eq, not_and]
        intro hnotM _
        rcases he with rfl | rfl | rfl
        · exact hnotM ((hM8_chk 1).mpr (Or.inr rfl))
        · exact hnotM ((hM8_chk 0).mpr (Or.inl rfl))
        · exact hnotM ((hM8_chk 0).mpr (Or.inl rfl))
      rw [hnil]; rfl
    have hrt0 : twoObjHeap8_chk.roots d = 0 := by
      rcases (hM8_chk d).mp hdM with rfl | rfl <;> decide
    omega
  have hG8_chk_iff : ∀ v, whiteGamma twoSlotTG twoObjHeap8_chk
      (markGrayM twoSlotTG twoObjHeap8_chk (roundSeeds twoSlotTG twoObjHeap8_chk false (fun _ => False))) v ↔
      (v = 0 ∨ v = 1) := by
    intro v; constructor
    · intro ⟨hM, _⟩; exact (hM8_chk v).mp hM
    · intro hv; exact ⟨(hM8_chk v).mpr hv, hD8_chk_emp v⟩
  have hS3_8_chk_iff : ∀ v,
      (((roundSOld1 twoObjHeap8_chk false v ∧ ¬ rescueD twoSlotTG twoObjHeap8_chk
            (markGrayM twoSlotTG twoObjHeap8_chk (roundSeeds twoSlotTG twoObjHeap8_chk false (fun _ => False))) v) ∨
          (baseSurvivorOp twoSlotTG).select twoObjHeap8_chk (roundW0 twoObjHeap8_chk false)
            (rescueD twoSlotTG twoObjHeap8_chk (markGrayM twoSlotTG twoObjHeap8_chk
              (roundSeeds twoSlotTG twoObjHeap8_chk false (fun _ => False))))
            (roundSOld1 twoObjHeap8_chk false) v) ∧
        ¬ whiteGamma twoSlotTG twoObjHeap8_chk
            (markGrayM twoSlotTG twoObjHeap8_chk (roundSeeds twoSlotTG twoObjHeap8_chk false (fun _ => False))) v) ↔
      False := by
    intro v; constructor
    · rintro ⟨h1 | h2, hnotG⟩
      · have hv1 : v = 1 := by
          have hso : twoObjHeap8_chk.sOld = [1] := by decide
          have := h1.1
          simp only [roundSOld1, Bool.false_eq_true, ite_false, hso, List.mem_cons, List.not_mem_nil,
            or_false] at this
          exact this
        exact hnotG ((hG8_chk_iff v).mpr (Or.inr hv1))
      · exact hD8_chk_emp v ((baseSurvivorOp twoSlotTG).subset_D _ _ _ _ hwf8_chk
          (fun x hx => markGrayM_subset_cyc (rescueD_subset_M hx)) v h2)
    · intro h; cases h
  have hQext_8 : ∀ e ∈ (twoObjHeap8_chk.G_heap twoSlotTG).edges, (e.src = 0 ∨ e.src = 1) → (e.dst = 0 ∨ e.dst = 1) := by
    intro e he _
    rw [h8_chk_Gheap] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp
  have hmin_chk : (minorGC twoSlotTG (baseSurvivorOp twoSlotTG) twoObjHeap8_chk).1 = twoObjHeap9_chk := by
    unfold minorGC
    have h := obs_collectRound_eval_pos_no_ext (baseSurvivorOp twoSlotTG) false (fun _ => False)
      (fun v => v = 0 ∨ v = 1) (fun _ => False)
      ⟨0, by decide, Or.inl (by simp [roundW0, h8_chk_sNew])⟩
      hG8_chk_iff ⟨0, by decide, Or.inl rfl⟩ hS3_8_chk_iff hQext_8
    exact congrArg Prod.fst h
  -- Step ④: Evaluate forced `minorGC` -> empty seeds (`sNew = []`), heap completely unchanged!
  have h8_frc_sNew : twoObjHeap8_frc.sNew = [] := by decide
  have hmin_frc : (minorGC twoSlotTG (baseSurvivorOp twoSlotTG) twoObjHeap8_frc).1 = twoObjHeap8_frc := by
    unfold minorGC
    have hemp : ∀ v ∈ twoObjHeap8_frc.liveIds, ¬ roundSeeds twoSlotTG twoObjHeap8_frc false (fun _ => False) v := by
      intro v _ hs
      rcases hs with hsn | ⟨hF, _⟩
      · simp [roundW0, h8_frc_sNew] at hsn
      · cases hF
    rw [obs_collectRound_eval_empty (baseSurvivorOp twoSlotTG) false (fun _ => False) hemp]
    rfl
  exact ⟨hwf8_chk, hwf8_frc, hmin_chk, hmin_frc⟩

/-- **Theorem — Two-Object Synchronized `MinorGC` Weak-Upgrade Regression**:
    For `twoObjWeakMinorFn` (accepted by `checkFunction twoSlotTG twoSlotFS = true` with a single
    valid checked `FreshDisjoint` barrier elision on ① `a.f = b`), running **Base SSCC**
    (`baseSurvivorOp twoSlotTG`) under `elideMode = true` (checked) vs. `elideMode = false` (forced)
    with the **EXACT SAME explicit GC schedule** (`MajorGC` at `idx = 4`, `MinorGC` at `idx = 8`):
    1. Step ① (`a.f = b` elided vs. barrier; `b.f = a` barrier): `sNew = [1]` vs. `[1, 0]`;
    2. Step ② (synchronized `MajorGC` while rooted, then `w = weak(a)`): `sOld = [1]` vs. `[1, 0]`,
       `sNew = []` on both, `weakCB 0 = some ⟨some 0, 1⟩`;
    3. Step ③ (unelided parallel write `a.g = b`, drop roots `a, b`): `sNew = [0]` vs. `[]`,
       `sOld = [1]` vs. `[1, 0]`, parallel edges `rc(1) = 2`, `rc(0) = 1`, `roots = 0`, while
       `ExecWitnessEquiv` STILL holds immediately before Step ④;
    4. Step ④ (synchronized `MinorGC` seeding from `S_new` only):
       - Checked scans `{a, b}`, computes `trial_rc(a) = 0, trial_rc(b) = 0`, reclaims BOTH
         (`liveIds = []`), and invalidates `weakCB 0 = some ⟨none, 1⟩`;
       - Forced has empty seeds (`S_new = ∅`), leaving `{a, b}` allocated (`0 ∈ liveIds ∧ 1 ∈ liveIds`)
         and `weakCB 0 = some ⟨some 0, 1⟩`;
    5. Step ⑤ (`weak_upgrade(w) != null` / `Ret`):
       - Checked returns `some .null` (`(returned != some .null) = false`, `Reach = ∅`);
       - Forced resurrects `a = 0` and returns `some (.ptr 0)` (`(returned != some .null) = true`,
         `Reach_heap 0 ∧ Reach_heap 1`);
       - Irreconcilable observational divergence (`returned` unequal, `¬ ExecWitnessEquiv`,
         `¬ ExecReachObsEquiv`, and `∀ ρ : ObjRenaming, ¬ ExecReachObsIso`), proving Theorem 2A
         cannot be extended from synchronized `MajorGC` to synchronized `MinorGC` under `weak`! -/
theorem theorem_2A_twoObj_sync_minorGC_weak_divergence (oracle : CallOracle) :
    checkFunction twoSlotTG twoSlotFS twoObjWeakMinorFn = true ∧
    ∃ (tr_chk tr_frc : List ExecState)
      (st_preMin_chk st_preMin_frc st_postMin_chk st_postMin_frc st_chk_final st_frc_final : ExecState),
      CoreTrace twoSlotTG oracle true twoObjWeakMinorFn tr_chk ∧
      CoreTrace twoSlotTG oracle false twoObjWeakMinorFn tr_frc ∧
      tr_chk.length = tr_frc.length ∧
      tr_chk.getLast? = some st_chk_final ∧
      tr_frc.getLast? = some st_frc_final ∧
      -- Exact Step ③ pre-MinorGC witness sets & equivalence
      st_preMin_chk.heap.sNew = [0] ∧
      st_preMin_chk.heap.sOld = [1] ∧
      st_preMin_frc.heap.sNew = [] ∧
      st_preMin_frc.heap.sOld = [1, 0] ∧
      (st_preMin_chk.heap.heap 0).map ObjRecord.rc = some 1 ∧
      (st_preMin_chk.heap.heap 1).map ObjRecord.rc = some 2 ∧
      ExecWitnessEquiv twoSlotTG st_preMin_chk st_preMin_frc ∧
      -- Exact Step ④ post-MinorGC separation
      st_postMin_chk.heap.liveIds = [] ∧
      st_postMin_chk.heap.weakCB 0 = some ⟨none, 1⟩ ∧
      0 ∈ st_postMin_frc.heap.liveIds ∧
      1 ∈ st_postMin_frc.heap.liveIds ∧
      st_postMin_frc.heap.weakCB 0 = some ⟨some 0, 1⟩ ∧
      -- Exact Step ⑤ `weak_upgrade(w) != null`: `false` (checked) vs `true` (forced)!
      st_chk_final.returned = some .null ∧
      (st_chk_final.returned != some .null) = false ∧
      (∀ o, ¬ SafeState.Reach_heap twoSlotTG st_chk_final.heap o) ∧
      st_frc_final.returned = some (.ptr 0) ∧
      (st_frc_final.returned != some .null) = true ∧
      SafeState.Reach_heap twoSlotTG st_frc_final.heap 0 ∧
      SafeState.Reach_heap twoSlotTG st_frc_final.heap 1 ∧
      -- Irreconcilable observational divergence
      st_chk_final.returned ≠ st_frc_final.returned ∧
      ¬ ExecWitnessEquiv twoSlotTG st_chk_final st_frc_final ∧
      ¬ ExecReachObsEquiv twoSlotTG st_chk_final st_frc_final ∧
      (∀ ρ : ObjRenaming, ¬ ExecReachObsIso twoSlotTG ρ st_chk_final st_frc_final) := by
  refine ⟨twoObjWeakMinorFn_checked, ?_⟩
  obtain ⟨hwf3_chk, hwf3_frc, hmaj_chk, hmaj_frc⟩ := twoObjHeap3_wf_and_majorGC
  obtain ⟨hwf8_chk, hwf8_frc, hmin_chk, hmin_frc⟩ := twoObjHeap8_wf_and_minorGC
  -- Construct exact execution states along both traces (`em = true` vs `em = false`).
  let st0 := twoObjInitExec
  let st1 : ExecState :=
    { st0 with
      idx := 1, regs := setReg st0.regs 0 (.ptr 0), ownedMult := setMult st0.ownedMult 0 1,
      heap := twoObjHeap0, nextObj := 1 }
  let st2 : ExecState :=
    { st1 with
      idx := 2, regs := setReg st1.regs 1 (.ptr 1), ownedMult := setMult st1.ownedMult 1 1,
      heap := twoObjHeap1, nextObj := 2 }
  let st3_chk : ExecState :=
    { st2 with
      idx := 3, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st2.ownedMult (.reg 1) .copy,
      heap := twoObjHeap2_chk }
  let st3_frc : ExecState :=
    { st2 with
      idx := 3, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st2.ownedMult (.reg 1) .copy,
      heap := twoObjHeap2_frc }
  let st4_chk : ExecState :=
    { st3_chk with
      idx := 4, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st3_chk.ownedMult (.reg 0) .copy,
      heap := twoObjHeap3_chk }
  let st4_frc : ExecState :=
    { st3_frc with
      idx := 4, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st3_frc.ownedMult (.reg 0) .copy,
      heap := twoObjHeap3_frc }
  -- Step ②: Synchronized Base MajorGC
  let st4m_chk : ExecState := { st4_chk with heap := twoObjHeap4_chk }
  let st4m_frc : ExecState := { st4_frc with heap := twoObjHeap4_frc }
  -- Step ②b: `w = weak_downgrade(a)`
  let wd_chk := execWeakDowngradeCore twoObjHeap4_chk 0 0 twoObjHeap4_chk_freshW0 (some 1) st4m_chk.weakTys 0
  let wd_frc := execWeakDowngradeCore twoObjHeap4_frc 0 0 twoObjHeap4_frc_freshW0 (some 1) st4m_frc.weakTys 0
  have hwd_chk_meta : wd_chk.2.1 = 0 ∧ wd_chk.2.2.2 = 1 := by decide
  have hwd_frc_meta : wd_frc.2.1 = 0 ∧ wd_frc.2.2.2 = 1 := by decide
  have hwd_wt_eq : wd_chk.2.2.1 = wd_frc.2.2.1 := by
    funext c
    have h1 : wd_chk.2.2.1 c = if (c == 0) then some 1 else none := by
      unfold wd_chk execWeakDowngradeCore
      have hw : twoObjHeap4_chk.weakIds = [] := by decide
      simp [hw, st4m_chk, st4_chk, st3_chk, st2, st1, st0, twoObjInitExec]
    have h2 : wd_frc.2.2.1 c = if (c == 0) then some 1 else none := by
      unfold wd_frc execWeakDowngradeCore
      have hw : twoObjHeap4_frc.weakIds = [] := by decide
      simp [hw, st4m_frc, st4_frc, st3_frc, st2, st1, st0, twoObjInitExec]
    rw [h1, h2]
  let st5_chk : ExecState :=
    { st4m_chk with
      idx := 5, regs := setReg st4m_chk.regs 2 (.weak wd_chk.2.1),
      ownedMult := setMult st4m_chk.ownedMult 2 0, weakTys := wd_chk.2.2.1,
      heap := twoObjHeap5_chk, nextWeak := wd_chk.2.2.2 }
  let st5_frc : ExecState :=
    { st4m_frc with
      idx := 5, regs := setReg st4m_frc.regs 2 (.weak wd_frc.2.1),
      ownedMult := setMult st4m_frc.ownedMult 2 0, weakTys := wd_frc.2.2.1,
      heap := twoObjHeap5_frc, nextWeak := wd_frc.2.2.2 }
  -- Step ③: parallel write `a.g = b`, release `a`, release `b`
  let st6_chk : ExecState :=
    { st5_chk with
      idx := 6, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st5_chk.ownedMult (.reg 1) .copy,
      heap := twoObjHeap6_chk }
  let st6_frc : ExecState :=
    { st5_frc with
      idx := 6, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st5_frc.ownedMult (.reg 1) .copy,
      heap := twoObjHeap6_frc }
  let st7_chk : ExecState :=
    { st6_chk with
      idx := 7, ownedMult := stepReleaseMult twoObjWeakMinorFn st6_chk.ownedMult (.reg 0),
      heap := twoObjHeap7_chk }
  let st7_frc : ExecState :=
    { st6_frc with
      idx := 7, ownedMult := stepReleaseMult twoObjWeakMinorFn st6_frc.ownedMult (.reg 0),
      heap := twoObjHeap7_frc }
  let st8_chk : ExecState :=
    { st7_chk with
      idx := 8, ownedMult := stepReleaseMult twoObjWeakMinorFn st7_chk.ownedMult (.reg 1),
      heap := twoObjHeap8_chk }
  let st8_frc : ExecState :=
    { st7_frc with
      idx := 8, ownedMult := stepReleaseMult twoObjWeakMinorFn st7_frc.ownedMult (.reg 1),
      heap := twoObjHeap8_frc }
  -- Step ④: Synchronized Base MinorGC
  let st8m_chk : ExecState := { st8_chk with heap := twoObjHeap9_chk }
  let st8m_frc : ExecState := { st8_frc with heap := twoObjHeap8_frc }
  -- Step ⑤: `weak_upgrade(w)` then `ret`
  let st9_chk : ExecState :=
    { st8m_chk with
      idx := 9, regs := setReg st8m_chk.regs 3 (stepWeakUpgradeVal twoObjHeap9_chk 0),
      ownedMult := setMult st8m_chk.ownedMult 3 1, heap := execWeakUpgrade twoObjHeap9_chk 0 }
  let st9_frc : ExecState :=
    { st8m_frc with
      idx := 9, regs := setReg st8m_frc.regs 3 (stepWeakUpgradeVal twoObjHeap8_frc 0),
      ownedMult := setMult st8m_frc.ownedMult 3 1, heap := execWeakUpgrade twoObjHeap8_frc 0 }
  let st10_chk : ExecState := { st9_chk with returned := some .null }
  let st10_frc : ExecState := { st9_frc with returned := some (.ptr 0) }
  -- Verify every `CoreStep` on the checked trace (`elideMode = true`).
  have hs0_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st0 st1 :=
    CoreStep.alloc rfl rfl rfl rfl rfl (by decide)
  have hs1_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st1 st2 :=
    CoreStep.alloc rfl rfl rfl rfl rfl (by decide)
  have hs2_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st2 st3_chk :=
    CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := true) (fn := twoObjWeakMinorFn) (st := st2) rfl rfl rfl rfl rfl rfl
  have hs3_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st3_chk st4_chk :=
    CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := true) (fn := twoObjWeakMinorFn) (st := st3_chk) rfl rfl rfl rfl rfl rfl
  have hs4_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st4_chk st4m_chk := by
    have h := CoreStep.majorGC (TG := twoSlotTG) (oracle := oracle) (elideMode := true)
      (fn := twoObjWeakMinorFn) (st := st4_chk) (baseSurvivorOp twoSlotTG) rfl
    have hheap : st4_chk.heap = twoObjHeap3_chk := rfl
    rw [hheap, hmaj_chk] at h
    exact h
  have hs5_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st4m_chk st5_chk :=
    CoreStep.weakDowngradePtr rfl rfl rfl rfl rfl rfl (by decide) twoObjHeap4_chk_isArc0 twoObjHeap4_chk_freshW0
  have hsf : ∀ em σ u s v,
      stepFieldStorePtrHeap twoSlotTG em σ u s (.ptr v) .copy .barrier =
        execStoreCopy twoSlotTG σ u s (.ptr v) .barrier := by
    intro em _ _ _ _; cases em <;> rfl
  have hsr : ∀ σ o,
      stepReleaseHeap twoSlotTG σ (.ptr o) = execDropRoot twoSlotTG σ o := fun _ _ => rfl
  have hreg0_chk : evalOperand st5_chk.regs (.reg 0) = some (.ptr 0) := by
    simp [st5_chk, st4m_chk, st4_chk, st3_chk, st2, st1, evalOperand, setReg]
  have hreg1_chk : evalOperand st5_chk.regs (.reg 1) = some (.ptr 1) := by
    simp [st5_chk, st4m_chk, st4_chk, st3_chk, st2, evalOperand, setReg]
  have hs6_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st5_chk st6_chk := by
    have h := CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := true)
      (fn := twoObjWeakMinorFn) (st := st5_chk) rfl rfl rfl rfl hreg0_chk hreg1_chk
    rw [hsf] at h
    exact h
  have hs7_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st6_chk st7_chk := by
    have h := CoreStep.release (TG := twoSlotTG) (oracle := oracle) (elideMode := true)
      (fn := twoObjWeakMinorFn) (st := st6_chk) rfl rfl rfl rfl hreg0_chk
    rw [hsr] at h
    exact h
  have hs8_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st7_chk st8_chk := by
    have h := CoreStep.release (TG := twoSlotTG) (oracle := oracle) (elideMode := true)
      (fn := twoObjWeakMinorFn) (st := st7_chk) rfl rfl rfl rfl hreg1_chk
    rw [hsr] at h
    exact h
  have hs9_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st8_chk st8m_chk := by
    have h := CoreStep.minorGC (TG := twoSlotTG) (oracle := oracle) (elideMode := true)
      (fn := twoObjWeakMinorFn) (st := st8_chk) (baseSurvivorOp twoSlotTG) rfl
    have hheap : st8_chk.heap = twoObjHeap8_chk := rfl
    rw [hheap, hmin_chk] at h
    exact h
  have hcb_chk : evalOperand st8m_chk.regs (.reg 2) = some (.weak 0) := by
    simp [st8m_chk, st8_chk, st7_chk, st6_chk, st5_chk, evalOperand, setReg, hwd_chk_meta.1]
  have hs10_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st8m_chk st9_chk := by
    have h := CoreStep.weakUpgrade (TG := twoSlotTG) (oracle := oracle) (elideMode := true)
      (fn := twoObjWeakMinorFn) (st := st8m_chk) rfl rfl rfl rfl rfl hcb_chk
    have hty : (StaticTy.nominal 1).isStrongPtr = true := rfl
    simpa [st9_chk, hty] using h
  have hupg_chk_val : stepWeakUpgradeVal twoObjHeap9_chk 0 = .null := by decide
  have hs11_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st9_chk st10_chk :=
    CoreStep.ret rfl rfl rfl rfl (by simp [st9_chk, evalOperand, setReg, hupg_chk_val])
  let tr_chk := [st0, st1, st2, st3_chk, st4_chk, st4m_chk, st5_chk, st6_chk, st7_chk, st8_chk,
    st8m_chk, st9_chk, st10_chk]
  have ht_chk : CoreTrace twoSlotTG oracle true twoObjWeakMinorFn tr_chk :=
    CoreTrace.snoc (tr := [st0, st1, st2, st3_chk, st4_chk, st4m_chk, st5_chk, st6_chk, st7_chk, st8_chk, st8m_chk])
      (CoreTrace.snoc (tr := [st0, st1, st2, st3_chk, st4_chk, st4m_chk, st5_chk, st6_chk, st7_chk, st8_chk])
        (CoreTrace.snoc (tr := [st0, st1, st2, st3_chk, st4_chk, st4m_chk, st5_chk, st6_chk, st7_chk])
          (CoreTrace.snoc (tr := [st0, st1, st2, st3_chk, st4_chk, st4m_chk, st5_chk, st6_chk])
            (CoreTrace.snoc (tr := [st0, st1, st2, st3_chk, st4_chk, st4m_chk, st5_chk])
              (CoreTrace.snoc (tr := [st0, st1, st2, st3_chk, st4_chk, st4m_chk])
                (CoreTrace.snoc (tr := [st0, st1, st2, st3_chk, st4_chk])
                  (CoreTrace.snoc (tr := [st0, st1, st2, st3_chk])
                    (CoreTrace.snoc (tr := [st0, st1, st2])
                      (CoreTrace.snoc (tr := [st0, st1])
                        (CoreTrace.snoc (tr := [st0])
                          (CoreTrace.snoc (tr := []) (CoreTrace.single st0) hs0_chk)
                          hs1_chk) hs2_chk) hs3_chk) hs4_chk) hs5_chk) hs6_chk) hs7_chk) hs8_chk) hs9_chk) hs10_chk) hs11_chk
  -- Verify every `CoreStep` on the forced trace (`elideMode = false`).
  have hs0_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st0 st1 :=
    CoreStep.alloc rfl rfl rfl rfl rfl (by decide)
  have hs1_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st1 st2 :=
    CoreStep.alloc rfl rfl rfl rfl rfl (by decide)
  have hs2_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st2 st3_frc :=
    CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := false) (fn := twoObjWeakMinorFn) (st := st2) rfl rfl rfl rfl rfl rfl
  have hs3_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st3_frc st4_frc :=
    CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := false) (fn := twoObjWeakMinorFn) (st := st3_frc) rfl rfl rfl rfl rfl rfl
  have hs4_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st4_frc st4m_frc := by
    have h := CoreStep.majorGC (TG := twoSlotTG) (oracle := oracle) (elideMode := false)
      (fn := twoObjWeakMinorFn) (st := st4_frc) (baseSurvivorOp twoSlotTG) rfl
    have hheap : st4_frc.heap = twoObjHeap3_frc := rfl
    rw [hheap, hmaj_frc] at h
    exact h
  have hs5_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st4m_frc st5_frc :=
    CoreStep.weakDowngradePtr rfl rfl rfl rfl rfl rfl (by decide) twoObjHeap4_frc_isArc0 twoObjHeap4_frc_freshW0
  have hreg0_frc : evalOperand st5_frc.regs (.reg 0) = some (.ptr 0) := by
    simp [st5_frc, st4m_frc, st4_frc, st3_frc, st2, st1, evalOperand, setReg]
  have hreg1_frc : evalOperand st5_frc.regs (.reg 1) = some (.ptr 1) := by
    simp [st5_frc, st4m_frc, st4_frc, st3_frc, st2, evalOperand, setReg]
  have hs6_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st5_frc st6_frc := by
    have h := CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := false)
      (fn := twoObjWeakMinorFn) (st := st5_frc) rfl rfl rfl rfl hreg0_frc hreg1_frc
    rw [hsf] at h
    exact h
  have hs7_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st6_frc st7_frc := by
    have h := CoreStep.release (TG := twoSlotTG) (oracle := oracle) (elideMode := false)
      (fn := twoObjWeakMinorFn) (st := st6_frc) rfl rfl rfl rfl hreg0_frc
    rw [hsr] at h
    exact h
  have hs8_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st7_frc st8_frc := by
    have h := CoreStep.release (TG := twoSlotTG) (oracle := oracle) (elideMode := false)
      (fn := twoObjWeakMinorFn) (st := st7_frc) rfl rfl rfl rfl hreg1_frc
    rw [hsr] at h
    exact h
  have hs9_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st8_frc st8m_frc := by
    have h := CoreStep.minorGC (TG := twoSlotTG) (oracle := oracle) (elideMode := false)
      (fn := twoObjWeakMinorFn) (st := st8_frc) (baseSurvivorOp twoSlotTG) rfl
    have hheap : st8_frc.heap = twoObjHeap8_frc := rfl
    rw [hheap, hmin_frc] at h
    exact h
  have hcb_frc : evalOperand st8m_frc.regs (.reg 2) = some (.weak 0) := by
    simp [st8m_frc, st8_frc, st7_frc, st6_frc, st5_frc, evalOperand, setReg, hwd_frc_meta.1]
  have hs10_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st8m_frc st9_frc := by
    have h := CoreStep.weakUpgrade (TG := twoSlotTG) (oracle := oracle) (elideMode := false)
      (fn := twoObjWeakMinorFn) (st := st8m_frc) rfl rfl rfl rfl rfl hcb_frc
    have hty : (StaticTy.nominal 1).isStrongPtr = true := rfl
    simpa [st9_frc, hty] using h
  have hupg_frc_val : stepWeakUpgradeVal twoObjHeap8_frc 0 = .ptr 0 := by decide
  have hs11_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st9_frc st10_frc :=
    CoreStep.ret rfl rfl rfl rfl (by simp [st9_frc, evalOperand, setReg, hupg_frc_val])
  let tr_frc := [st0, st1, st2, st3_frc, st4_frc, st4m_frc, st5_frc, st6_frc, st7_frc, st8_frc,
    st8m_frc, st9_frc, st10_frc]
  have ht_frc : CoreTrace twoSlotTG oracle false twoObjWeakMinorFn tr_frc :=
    CoreTrace.snoc (tr := [st0, st1, st2, st3_frc, st4_frc, st4m_frc, st5_frc, st6_frc, st7_frc, st8_frc, st8m_frc])
      (CoreTrace.snoc (tr := [st0, st1, st2, st3_frc, st4_frc, st4m_frc, st5_frc, st6_frc, st7_frc, st8_frc])
        (CoreTrace.snoc (tr := [st0, st1, st2, st3_frc, st4_frc, st4m_frc, st5_frc, st6_frc, st7_frc])
          (CoreTrace.snoc (tr := [st0, st1, st2, st3_frc, st4_frc, st4m_frc, st5_frc, st6_frc])
            (CoreTrace.snoc (tr := [st0, st1, st2, st3_frc, st4_frc, st4m_frc, st5_frc])
              (CoreTrace.snoc (tr := [st0, st1, st2, st3_frc, st4_frc, st4m_frc])
                (CoreTrace.snoc (tr := [st0, st1, st2, st3_frc, st4_frc])
                  (CoreTrace.snoc (tr := [st0, st1, st2, st3_frc])
                    (CoreTrace.snoc (tr := [st0, st1, st2])
                      (CoreTrace.snoc (tr := [st0, st1])
                        (CoreTrace.snoc (tr := [st0])
                          (CoreTrace.snoc (tr := []) (CoreTrace.single st0) hs0_frc)
                          hs1_frc) hs2_frc) hs3_frc) hs4_frc) hs5_frc) hs6_frc) hs7_frc) hs8_frc) hs9_frc) hs10_frc) hs11_frc
  -- Establish `ExecWitnessEquiv` immediately before Step ④ `MinorGC`!
  have heq2 : HeapWitnessEquiv twoSlotTG twoObjHeap2_chk twoObjHeap2_frc :=
    execStoreCopy_heapWitnessEquiv (HeapWitnessEquiv.refl twoSlotTG twoObjHeap1) 0 0 (Val.ptr 1) .elide .barrier
  have heq3 : HeapWitnessEquiv twoSlotTG twoObjHeap3_chk twoObjHeap3_frc :=
    execStoreCopy_heapWitnessEquiv heq2 1 0 (Val.ptr 0) .barrier .barrier
  have heq4 : HeapWitnessEquiv twoSlotTG twoObjHeap4_chk twoObjHeap4_frc := by
    rw [← hmaj_chk, ← hmaj_frc]
    exact majorGC_heapWitnessEquiv (baseSurvivorOp twoSlotTG) (baseSurvivorOp twoSlotTG) hwf3_chk hwf3_frc heq3
  have hwf4_chk : WF twoSlotTG twoObjHeap4_chk := by
    rw [← hmaj_chk]; exact (theorem_2_majorGC_sound (baseSurvivorOp twoSlotTG) hwf3_chk).wf'
  have hflag4_chk : ∀ c wr x r, twoObjHeap4_chk.weakCB c = some wr → wr.target = some x →
      twoObjHeap4_chk.heap x = some r → r.hasWeak = true := by
    intro c wr x r hcb _ _
    have hc : c ∈ twoObjHeap4_chk.weakIds := (twoObjHeap4_chk.weakCB_dom c).mp (by simp [hcb])
    have hw0 : twoObjHeap4_chk.weakIds = [] := by decide
    rw [hw0] at hc; cases hc
  have heq5 : HeapWitnessEquiv twoSlotTG twoObjHeap5_chk twoObjHeap5_frc :=
    (execWeakDowngradeCore_heapWitnessEquiv hwf4_chk hflag4_chk heq4 0 0
      twoObjHeap4_chk_freshW0 twoObjHeap4_frc_freshW0 (some 1) (fun _ => none) 0).1
  have heq6 : HeapWitnessEquiv twoSlotTG twoObjHeap6_chk twoObjHeap6_frc :=
    execStoreCopy_heapWitnessEquiv heq5 0 1 (Val.ptr 1) .barrier .barrier
  have heq7 : HeapWitnessEquiv twoSlotTG twoObjHeap7_chk twoObjHeap7_frc :=
    execDropRoot_heapWitnessEquiv heq6 0
  have heq8 : HeapWitnessEquiv twoSlotTG twoObjHeap8_chk twoObjHeap8_frc :=
    execDropRoot_heapWitnessEquiv heq7 1
  have hpre_eq : ExecWitnessEquiv twoSlotTG st8_chk st8_frc := {
    blk_eq := rfl
    idx_eq := rfl
    regs_eq := by
      simp [st8_chk, st7_chk, st6_chk, st5_chk, st4m_chk, st4_chk, st3_chk,
        st8_frc, st7_frc, st6_frc, st5_frc, st4m_frc, st4_frc, st3_frc,
        hwd_chk_meta.1, hwd_frc_meta.1]
    ownedMult_eq := rfl
    extRoots_eq := rfl
    weakTys_eq := hwd_wt_eq
    nextObj_eq := rfl
    nextWeak_eq := hwd_chk_meta.2.trans hwd_frc_meta.2.symm
    returned_eq := rfl
    heap_eq := heq8
  }
  -- Final reachability properties on checked (empty) vs forced (`0` and `1` both resurrected!).
  have hno_reach_chk : ∀ o, ¬ SafeState.Reach_heap twoSlotTG st10_chk.heap o := by
    intro o ho
    have hlive_emp : st10_chk.heap.liveIds = [] := by decide
    have hmem : o ∈ st10_chk.heap.liveIds := ho.1
    rw [hlive_emp] at hmem; cases hmem
  have hreach_frc_0 : SafeState.Reach_heap twoSlotTG st10_frc.heap 0 :=
    ⟨by decide, 0, by unfold SafeState.rootSupp; decide, Reach.refl 0⟩
  have hreach_frc_1 : SafeState.Reach_heap twoSlotTG st10_frc.heap 1 :=
    ⟨by decide, 0, by unfold SafeState.rootSupp; decide,
      Reach.single ⟨⟨0, 0, 1⟩, by decide, rfl, rfl⟩⟩
  refine ⟨tr_chk, tr_frc, st8_chk, st8_frc, st8m_chk, st8m_frc, st10_chk, st10_frc,
    ht_chk, ht_frc, rfl, rfl, rfl,
    by decide, by decide, by decide, by decide, by decide, by decide, hpre_eq,
    by decide, by decide, by decide, by decide, by decide,
    rfl, rfl, hno_reach_chk, rfl, rfl, hreach_frc_0, hreach_frc_1,
    (fun h => by cases h),
    (fun h => by have := h.returned_eq; cases this),
    (fun h => by have := h.returned_eq; cases this),
    (fun ρ h => by have := (h.returned_null_iff).mp rfl; cases this)⟩

/-! ### 10.4 Automatic-Threshold Padding Variant (`N - 1` Unelided Stores After Step ③) -/

private theorem twoSlotTG_mayCycle1 : twoSlotTG.MayCycle 1 = true := by decide

private theorem obs_rw_of_not_mem {σ : SafeState} {u : ObjId}
    (hw : ¬ (u ∈ σ.sNew ∨ u ∈ σ.sOld)) :
    σ.recordWitness u =
      { σ.updateObj u (fun r => { r with inWitness := true }) with
        sNew := u :: σ.sNew
        sNew_nodup := List.nodup_cons.mpr ⟨fun h => hw (Or.inl h), σ.sNew_nodup⟩ } := by
  unfold SafeState.recordWitness
  simp [hw]

private theorem obs_rw_liveIds (σ : SafeState) (u : ObjId) :
    (σ.recordWitness u).liveIds = σ.liveIds := by
  unfold SafeState.recordWitness; split <;> rfl

private theorem obs_rw_roots (σ : SafeState) (u : ObjId) :
    (σ.recordWitness u).roots = σ.roots := by
  unfold SafeState.recordWitness; split <;> rfl

private theorem obs_rw_weakIds (σ : SafeState) (u : ObjId) :
    (σ.recordWitness u).weakIds = σ.weakIds := by
  unfold SafeState.recordWitness; split <;> rfl

private theorem obs_rw_weakCB (σ : SafeState) (u : ObjId) :
    (σ.recordWitness u).weakCB = σ.weakCB := by
  unfold SafeState.recordWitness; split <;> rfl

private theorem obs_rw_sOld (σ : SafeState) (u : ObjId) :
    (σ.recordWitness u).sOld = σ.sOld := by
  unfold SafeState.recordWitness; split <;> rfl

private theorem obs_rw_heap_ne (σ : SafeState) (u o : ObjId) (hne : o ≠ u) :
    (σ.recordWitness u).heap o = σ.heap o := by
  unfold SafeState.recordWitness; split
  · rfl
  · simp [SafeState.updateObj, hne]

private theorem execWeakDowngrade_of_nil {σ : SafeState} {o : ObjId} {cb : WeakId}
    (hnil : σ.weakIds = []) (hfresh : cb ∉ σ.weakIds) :
    execWeakDowngrade σ o cb hfresh =
      { σ.updateObj o (fun r => { r with hasWeak := true }) with
        weakIds := [cb]
        weakIds_nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
        weakCB := fun c => if c = cb then some ⟨some o, 1⟩ else σ.weakCB c
        weakCB_dom := by
          intro c; by_cases hc : c = cb
          · subst hc; simp
          · have hnone : (σ.weakCB c).isSome = false := by
              cases h : (σ.weakCB c).isSome with
              | false => rfl
              | true => have := (σ.weakCB_dom c).mp h; rw [hnil] at this; cases this
            simp [hc, hnone] } := by
  cases σ with
  | mk liveIds liveIds_nodup heap heap_dom roots weakIds weakIds_nodup weakCB weakCB_dom sNew sNew_nodup sOld sOld_nodup allocCtr =>
    dsimp only at hnil
    subst hnil
    unfold execWeakDowngrade
    rfl

/-- Pre-allocates `k` fresh rooted cycle-capable `Node` padding objects with IDs
    `start, start + 1, ..., start + k - 1` (given `∀ o : Nat, o ∈ σ.liveIds → o < start`). -/
def allocPadObjs (TG : TypeGraph) : (start k : Nat) → (σ : SafeState) →
    (∀ (o : Nat), o ∈ σ.liveIds → o < start) → SafeState
  | _, 0, σ, _ => σ
  | start, k + 1, σ, hlt =>
    have hfresh : start ∉ σ.liveIds := fun hm => Nat.lt_irrefl start (hlt start hm)
    let σ1 := execAlloc TG σ start hfresh 1
    have hlt1 : ∀ (o : Nat), o ∈ σ1.liveIds → o < start + 1 := by
      intro o ho
      have ho' : o = start ∨ o ∈ σ.liveIds := List.mem_cons.mp ho
      rcases ho' with rfl | hm
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hlt o hm) (Nat.lt_succ_self start)
    allocPadObjs TG (start + 1) k σ1 hlt1

/-- Executes `k` unelided distinct-receiver stores `p_i.f = target` (`p_i = start + i`) with
    `.barrier`, with ZERO allocations. -/
def padBarrierStores (TG : TypeGraph) (target : ObjId) : (start k : Nat) → SafeState → SafeState
  | _, 0, σ => σ
  | start, k + 1, σ =>
    padBarrierStores TG target (start + 1) k (execStoreCopy TG σ start 0 (Val.ptr target) .barrier)

/-- Helper: `execDropRoot` on a live non-immortal object with `r.rc > 1` simplifies to
    decrementing `roots o` and `rc` by 1 without deleting anything. -/
private theorem execDropRoot_rc_gt_one {TG : TypeGraph} {σ : SafeState} {o : ObjId} {r : ObjRecord}
    (hr : σ.heap o = some r) (himm : r.immortal = false) (hrc : r.rc > 1) :
    execDropRoot TG σ o = (σ.decRoot o).setRc o (r.rc - 1) := by
  unfold execDropRoot
  have harc : (σ.decRoot o).isArc o = true := by
    simp [SafeState.isArc, SafeState.decRoot, hr, himm]
  simp only [harc, ite_true]
  unfold cascadeRelease
  dsimp only
  simp only [List.length_cons, List.length_nil, Nat.zero_add]
  have hfuel : 1 + ((σ.decRoot o).G_heap TG).edges.length =
      ((σ.decRoot o).G_heap TG).edges.length + 1 := Nat.add_comm 1 _
  rw [hfuel]
  unfold cascadeReleaseFuel cascadeStep
  have hr' : (σ.decRoot o).heap o = some r := hr
  simp only [hr', hrc, ite_true]
  cases ((σ.decRoot o).G_heap TG).edges.length <;> rfl

/-- Helper: `execStoreCopy` overwriting a `.null` slot simplifies cleanly without `cascadeRelease`. -/
private theorem execStoreCopy_null_slot {TG : TypeGraph} {σ : SafeState}
    {u v : ObjId} {s : SlotId} {ru rv : ObjRecord} {π : StoreBarrierPolicy}
    (hru : σ.heap u = some ru) (hrv : σ.heap v = some rv) (himm : rv.immortal = false)
    (hnull : ru.slots s = some .null) :
    execStoreCopy TG σ u s (Val.ptr v) π =
      micro5_witnessBarrier TG ((σ.setRc v (rv.rc + 1)).setSlot u s (Val.ptr v)) u (Val.ptr v) π := by
  unfold execStoreCopy micro1_copy micro3_overwrite
  simp only [hrv, himm, Bool.false_eq_true, ite_false]
  have hz : micro2_loadOld (σ.setRc v (rv.rc + 1)) u s = some .null := by
    unfold micro2_loadOld SafeState.setRc SafeState.updateObj
    dsimp only
    by_cases huv : u = v
    · subst huv; simp [hru, hnull]
    · simp [huv, hru, hnull]
  rw [hz]
  rfl

/-- Structural invariant of `allocPadObjs` allocating `k` fresh rooted `Node`s `start .. start + k - 1`. -/
private theorem allocPadObjs_spec :
    ∀ (k start : Nat) (σ : SafeState) (hlt : ∀ (o : Nat), o ∈ σ.liveIds → o < start),
      WF twoSlotTG σ →
      let σ' := allocPadObjs twoSlotTG start k σ hlt
      WF twoSlotTG σ' ∧
      σ'.liveIds.length = σ.liveIds.length + k ∧
      (∀ (o : Nat), o ∈ σ'.liveIds ↔ o ∈ σ.liveIds ∨ (start ≤ o ∧ o < start + k)) ∧
      σ'.sNew = σ.sNew ∧ σ'.sOld = σ.sOld ∧
      σ'.weakIds = σ.weakIds ∧ σ'.weakCB = σ.weakCB ∧
      (∀ (o : Nat), o < start → σ'.heap o = σ.heap o ∧ σ'.roots o = σ.roots o) ∧
      (∀ (o : Nat), start ≤ o → o < start + k →
        σ'.roots o = 1 ∧
        σ'.heap o = some ⟨1, 1, false, fun s => if s ∈ twoSlotTG.strongSlots 1 then some .null else none, false, false⟩) ∧
      (∀ (o : Nat), start + k ≤ o → σ'.heap o = none ∧ σ'.roots o = 0) := by
  intro k
  induction k with
  | zero =>
    intro start σ hlt hwf
    refine ⟨hwf, by simp [allocPadObjs], ?_,
      rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun o h1 h2 => by omega, ?_⟩
    · intro o
      change o ∈ σ.liveIds ↔ o ∈ σ.liveIds ∨ (start ≤ o ∧ o < start + 0)
      constructor
      · exact Or.inl
      · rintro (h | ⟨h1, h2⟩)
        · exact h
        · omega
    · intro o hge
      have hnot : o ∉ σ.liveIds := fun hm => by have := hlt o hm; omega
      have hnone : σ.heap o = none := by
        cases hh : σ.heap o with
        | none => rfl
        | some r => exact absurd ((σ.heap_dom o).mp (by simp [hh])) hnot
      have hrt0 : σ.roots o = 0 := by
        by_cases hpos : σ.roots o ≥ 1
        · exact absurd (hwf.i3_root_closure o hpos) hnot
        · omega
      exact ⟨hnone, hrt0⟩
  | succ k ih =>
    intro start σ hlt hwf
    have hfresh : start ∉ σ.liveIds := fun hm => Nat.lt_irrefl start (hlt start hm)
    let σ1 := execAlloc twoSlotTG σ start hfresh 1
    have hlt1 : ∀ (o : Nat), o ∈ σ1.liveIds → o < start + 1 := by
      intro o ho
      have ho' : o = start ∨ o ∈ σ.liveIds := List.mem_cons.mp ho
      rcases ho' with rfl | hm
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hlt o hm) (Nat.lt_succ_self start)
    have hwf1 : WF twoSlotTG σ1 := obs_execAlloc_preserves_wf hwf hfresh 1
    have hrec := ih (start + 1) σ1 hlt1 hwf1
    obtain ⟨hwf', hlen', hlive', hsN', hsO', hwI', hwC', hbelow', hmid', habove'⟩ := hrec
    have hrt_start : σ.roots start = 0 := by
      by_cases hpos : σ.roots start ≥ 1
      · exact absurd (hwf.i3_root_closure start hpos) hfresh
      · omega
    refine ⟨hwf', ?_, ?_, hsN', hsO', hwI', hwC', ?_, ?_, ?_⟩
    · change (allocPadObjs twoSlotTG (start + 1) k σ1 hlt1).liveIds.length = σ.liveIds.length + (k + 1)
      rw [hlen']
      change (start :: σ.liveIds).length + k = σ.liveIds.length + (k + 1)
      simp only [List.length_cons]
      omega
    · intro o
      change o ∈ (allocPadObjs twoSlotTG (start + 1) k σ1 hlt1).liveIds ↔ _
      rw [hlive' o]
      have hσ1_mem : o ∈ σ1.liveIds ↔ o = start ∨ o ∈ σ.liveIds := List.mem_cons
      rw [hσ1_mem]
      constructor
      · rintro ((rfl | hm) | ⟨h1, h2⟩)
        · exact Or.inr ⟨Nat.le_refl _, by omega⟩
        · exact Or.inl hm
        · exact Or.inr ⟨by omega, by omega⟩
      · rintro (hm | ⟨h1, h2⟩)
        · exact Or.inl (Or.inr hm)
        · by_cases heq : o = start
          · exact Or.inl (Or.inl heq)
          · exact Or.inr ⟨by omega, by omega⟩
    · intro o ho
      have ⟨hh, hr⟩ := hbelow' o (Nat.lt_trans ho (Nat.lt_succ_self start))
      have hne : o ≠ start := Nat.ne_of_lt ho
      have h1_heap : σ1.heap o = σ.heap o := by simp [σ1, execAlloc, hne]
      have h1_root : σ1.roots o = σ.roots o := by simp [σ1, execAlloc, hne]
      exact ⟨hh.trans h1_heap, hr.trans h1_root⟩
    · intro o h1 h2
      by_cases heq : o = start
      · subst heq
        have ⟨hh, hr⟩ := hbelow' o (Nat.lt_succ_self o)
        have h1_heap : σ1.heap o =
            some ⟨1, 1, false, fun s => if s ∈ twoSlotTG.strongSlots 1 then some .null else none, false, false⟩ := by
          simp [σ1, execAlloc]
        have h1_root : σ1.roots o = 1 := by simp [σ1, execAlloc, hrt_start]
        exact ⟨hr.trans h1_root, hh.trans h1_heap⟩
      · exact hmid' o (by omega) (by omega)
    · intro o hge
      exact habove' o (by omega)

/-- Inductive invariant of `padBarrierStores twoSlotTG 2 start k`: executes `k` distinct-receiver
    unelided stores `(start + i).0 = ptr 2` (`0 ≤ i < k`) with ZERO allocations, preserving `WF`,
    `HeapWitnessEquiv`-relevant fields on `{0, 1}` and `weakCB`, and growing `sNew.length` by `+k`! -/
private theorem padBarrierStores_spec :
    ∀ (k start : Nat) (σ : SafeState),
      3 ≤ start →
      WF twoSlotTG σ →
      (∀ (o : Nat), o ∈ σ.liveIds → o < start + k →
        ∃ r, σ.heap o = some r ∧ r.ty = 1 ∧ r.immortal = false) →
      2 ∈ σ.liveIds →
      (∀ (o : Nat), start ≤ o → o < start + k →
        σ.roots o = 1 ∧
        σ.heap o = some ⟨1, 1, false, fun s => if s ∈ twoSlotTG.strongSlots 1 then some .null else none, false, false⟩) →
      (∀ (o : Nat), start ≤ o → o < start + k → o ∉ σ.sNew ∧ o ∉ σ.sOld) →
      (∀ (o : Nat), o < 2 → σ.roots o = 0) →
      (∀ (o : Nat), o ≥ 2 → o ∈ σ.liveIds → σ.roots o = 1) →
      (∀ e ∈ (σ.G_heap twoSlotTG).edges, (e.dst : Nat) < 2 → (e.src : Nat) < 2) →
      let σ' := padBarrierStores twoSlotTG 2 start k σ
      WF twoSlotTG σ' ∧
      σ'.liveIds = σ.liveIds ∧
      σ'.roots = σ.roots ∧
      σ'.weakIds = σ.weakIds ∧
      σ'.weakCB = σ.weakCB ∧
      σ'.sOld = σ.sOld ∧
      σ'.sNew.length = σ.sNew.length + k ∧
      (∀ (o : Nat), o ∈ σ.sNew → o ∈ σ'.sNew) ∧
      (∀ (o : Nat), o < 2 → σ'.heap o = σ.heap o) ∧
      (∀ e ∈ (σ'.G_heap twoSlotTG).edges, (e.dst : Nat) < 2 → (e.src : Nat) < 2) ∧
      (∀ e ∈ (σ.G_heap twoSlotTG).edges, (e.src : Nat) < 2 → e ∈ (σ'.G_heap twoSlotTG).edges) := by
  intro k
  induction k with
  | zero =>
    intro start σ _ hwf _ _ _ _ _ _ hedge
    exact ⟨hwf, rfl, rfl, rfl, rfl, rfl, by simp [padBarrierStores], fun _ h => h,
      fun _ _ => rfl, hedge, fun _ h _ => h⟩
  | succ k ih =>
    intro start σ hge3 hwf hall_ty h2_mem hpad hnotW hrt01 hrtge2 hedge
    -- Analyze the single store `start.0 = ptr 2` with `.barrier`.
    have ⟨hrt_st, hh_st⟩ := hpad start (Nat.le_refl _) (by omega)
    obtain ⟨r2, hr2, hr2_ty, hr2_imm⟩ := hall_ty 2 h2_mem (by omega)
    have hst_mem : start ∈ σ.liveIds := (σ.heap_dom start).mp (by simp [hh_st])
    have hwf1 : WF twoSlotTG (execStoreCopy twoSlotTG σ start 0 (Val.ptr 2) .barrier) := by
      refine (storeCopy_barrier_preserves_wf hwf (u := start) (s := 0) (y := Val.ptr 2)
        hh_st (by decide) (fun v hv => by cases hv; exact h2_mem) ?_ ?_
        (fun _ _ => by simp [SafeState.isCycObj, hh_st, twoSlotTG_mayCycle1])).1
      · exact twoSlotTG_storeTypeCompat (by simp [hh_st]) (fun v hv => by cases hv; simp [hr2, hr2_ty])
      · exact receiverExternalRootAnchor_of_direct_root hst_mem (by omega)
    have hnull_st : (⟨1, 1, false, fun s => if s ∈ twoSlotTG.strongSlots 1 then some .null else none, false, false⟩ : ObjRecord).slots 0 = some .null := by
      decide
    let σ_mid := (σ.setRc 2 (r2.rc + 1)).setSlot start 0 (Val.ptr 2)
    have hstep_eq : execStoreCopy twoSlotTG σ start 0 (Val.ptr 2) .barrier = σ_mid.recordWitness start := by
      rw [execStoreCopy_null_slot hh_st hr2 hr2_imm hnull_st]
      unfold micro5_witnessBarrier
      have hne : start ≠ 2 := by omega
      have hcyc : σ_mid.isCycObj twoSlotTG start = true := by
        simp [σ_mid, SafeState.isCycObj, SafeState.setSlot, SafeState.setRc, SafeState.updateObj,
          hne, hh_st, twoSlotTG_mayCycle1]
      exact ite_eq_left_iff.mpr fun h => absurd hcyc h
    have hnot_inW : ¬ (start ∈ σ_mid.sNew ∨ start ∈ σ_mid.sOld) := by
      have ⟨hn1, hn2⟩ := hnotW start (Nat.le_refl _) (by omega)
      exact fun h => h.elim hn1 hn2
    have hrec_eq : σ_mid.recordWitness start =
        { σ_mid.updateObj start (fun r => { r with inWitness := true }) with
          sNew := start :: σ_mid.sNew
          sNew_nodup := List.nodup_cons.mpr ⟨fun hm => hnot_inW (Or.inl hm), σ_mid.sNew_nodup⟩ } :=
      obs_rw_of_not_mem hnot_inW
    let σ1 := execStoreCopy twoSlotTG σ start 0 (Val.ptr 2) .barrier
    have hσ1_live : σ1.liveIds = σ.liveIds := by
      change (execStoreCopy twoSlotTG σ start 0 (Val.ptr 2) .barrier).liveIds = _
      rw [hstep_eq, obs_rw_liveIds]; rfl
    have hσ1_roots : σ1.roots = σ.roots := by
      change (execStoreCopy twoSlotTG σ start 0 (Val.ptr 2) .barrier).roots = _
      rw [hstep_eq, obs_rw_roots]; rfl
    have hσ1_weakIds : σ1.weakIds = σ.weakIds := by
      change (execStoreCopy twoSlotTG σ start 0 (Val.ptr 2) .barrier).weakIds = _
      rw [hstep_eq, obs_rw_weakIds]; rfl
    have hσ1_weakCB : σ1.weakCB = σ.weakCB := by
      change (execStoreCopy twoSlotTG σ start 0 (Val.ptr 2) .barrier).weakCB = _
      rw [hstep_eq, obs_rw_weakCB]; rfl
    have hσ1_sOld : σ1.sOld = σ.sOld := by
      change (execStoreCopy twoSlotTG σ start 0 (Val.ptr 2) .barrier).sOld = _
      rw [hstep_eq, obs_rw_sOld]; rfl
    have hσ1_sNew : σ1.sNew = start :: σ.sNew := by
      change (execStoreCopy twoSlotTG σ start 0 (Val.ptr 2) .barrier).sNew = _
      rw [hstep_eq, hrec_eq]; rfl
    have hσ1_heap_other : ∀ (o : Nat), o ≠ start → o ≠ 2 → σ1.heap o = σ.heap o := by
      intro o hns hn2
      change (execStoreCopy twoSlotTG σ start 0 (Val.ptr 2) .barrier).heap o = _
      rw [hstep_eq, obs_rw_heap_ne _ _ _ hns]
      simp [σ_mid, SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hns, hn2]
    have hσ1_heap_start : σ1.heap start =
        some ⟨1, 1, false,
          fun s => if s = 0 then some (Val.ptr 2) else if s ∈ twoSlotTG.strongSlots 1 then some .null else none,
          false, true⟩ := by
      change (execStoreCopy twoSlotTG σ start 0 (Val.ptr 2) .barrier).heap start = _
      rw [hstep_eq, hrec_eq]
      have hne : start ≠ 2 := by omega
      simp [σ_mid, SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hne, hh_st]
    have hσ1_heap_2 : σ1.heap 2 = some { r2 with rc := r2.rc + 1 } := by
      change (execStoreCopy twoSlotTG σ start 0 (Val.ptr 2) .barrier).heap 2 = _
      have hne : (2 : Nat) ≠ start := by omega
      rw [hstep_eq, obs_rw_heap_ne _ _ _ hne]
      simp [σ_mid, SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hne, hr2]
    have hσ1_edge_dst2 : ∀ e ∈ (σ1.G_heap twoSlotTG).edges, (e.dst : Nat) < 2 → (e.src : Nat) < 2 := by
      intro e he hdst
      cases e with | mk src slot dst =>
      dsimp only at hdst ⊢
      obtain ⟨r, hr, hs_slot, hval, hdl⟩ := SafeState.mem_heapEdges_iff.mp he
      dsimp only at hr hs_slot hval hdl
      by_cases hsrc_st : src = start
      · subst hsrc_st
        rw [hσ1_heap_start] at hr; cases hr
        by_cases hs0 : slot = 0
        · subst hs0; simp at hval; subst hval; exact absurd hdst (by decide)
        · simp [hs0] at hval
      · by_cases hsrc2 : src = 2
        · subst hsrc2
          rw [hσ1_heap_2] at hr; cases hr
          have he0 : ⟨2, slot, dst⟩ ∈ (σ.G_heap twoSlotTG).edges :=
            SafeState.mem_heapEdges_iff.mpr ⟨r2, hr2, hs_slot, hval, hσ1_live ▸ hdl⟩
          exact hedge ⟨2, slot, dst⟩ he0 hdst
        · rw [hσ1_heap_other src hsrc_st hsrc2] at hr
          have he0 : ⟨src, slot, dst⟩ ∈ (σ.G_heap twoSlotTG).edges :=
            SafeState.mem_heapEdges_iff.mpr ⟨r, hr, hs_slot, hval, hσ1_live ▸ hdl⟩
          exact hedge ⟨src, slot, dst⟩ he0 hdst
    have hσ1_edge_lt2 : ∀ e ∈ (σ.G_heap twoSlotTG).edges, (e.src : Nat) < 2 → e ∈ (σ1.G_heap twoSlotTG).edges := by
      intro e he hsrc
      obtain ⟨r, hr, hs_slot, hval, hdl⟩ := SafeState.mem_heapEdges_iff.mp he
      have hne_st : (e.src : Nat) ≠ start := Nat.ne_of_lt (Nat.lt_of_lt_of_le hsrc (Nat.le_trans (by decide : 2 ≤ 3) hge3))
      have hne_2 : (e.src : Nat) ≠ 2 := Nat.ne_of_lt hsrc
      have hr1 : σ1.heap e.src = some r := by
        rw [hσ1_heap_other e.src hne_st hne_2]; exact hr
      exact SafeState.mem_heapEdges_iff.mpr ⟨r, hr1, hs_slot, hval, hσ1_live.symm ▸ hdl⟩
    have hrec := ih (start + 1) σ1 (by omega) hwf1
      (fun o ho hlt => by
        rw [hσ1_live] at ho
        obtain ⟨r, hr, hty, himm⟩ := hall_ty o ho (by omega)
        by_cases hst : o = start
        · subst hst; exact ⟨_, hσ1_heap_start, rfl, rfl⟩
        · by_cases ho2 : o = 2
          · subst ho2; exact ⟨_, hσ1_heap_2, hr2_ty, hr2_imm⟩
          · exact ⟨r, (hσ1_heap_other o hst ho2).trans hr, hty, himm⟩)
      (hσ1_live.symm ▸ h2_mem)
      (fun o h1 h2 => by
        have ⟨hrt, hh⟩ := hpad o (by omega) (by omega)
        exact ⟨hσ1_roots ▸ hrt, (hσ1_heap_other o (by omega) (by omega)).trans hh⟩)
      (fun o h1 h2 => by
        have ⟨hn1, hn2⟩ := hnotW o (by omega) (by omega)
        rw [hσ1_sNew, hσ1_sOld]
        exact ⟨by simp [hn1, show o ≠ start by omega], hn2⟩)
      (fun o ho => hσ1_roots ▸ hrt01 o ho)
      (fun o ho hmem => hσ1_roots ▸ hrtge2 o ho (hσ1_live ▸ hmem))
      hσ1_edge_dst2
    obtain ⟨hwf', hlive', hroots', hwI', hwC', hsO', hsNlen', hsNsub', hlt2', hedst', hel2'⟩ := hrec
    refine ⟨hwf', hlive'.trans hσ1_live, hroots'.trans hσ1_roots, hwI'.trans hσ1_weakIds,
      hwC'.trans hσ1_weakCB, hsO'.trans hσ1_sOld, ?_, ?_, ?_, hedst', ?_⟩
    · change (padBarrierStores twoSlotTG 2 (start + 1) k σ1).sNew.length = σ.sNew.length + (k + 1)
      rw [hsNlen', hσ1_sNew, List.length_cons]; omega
    · intro o ho; exact hsNsub' o (by rw [hσ1_sNew]; exact List.mem_cons_of_mem _ ho)
    · intro o ho; exact (hlt2' o ho).trans (hσ1_heap_other o (by omega) (by omega))
    · intro e he hsrc; exact hel2' e (hσ1_edge_lt2 e he hsrc) hsrc

/-- Runtime Minor GC threshold formula (`runtime_sscc.rs:91`, `SSCC_MIN_THRESHOLD = 4096`):
    `ssccMinorThreshold L := max 4096 (L / 2)`. -/
def ssccMinorThreshold (L : Nat) : Nat := max 4096 (L / 2)

/-- **Theorem — Automatic-Threshold Padding Variant (General `N ≥ 1`)**:
    Pre-allocates `a = 0`, `b = 1`, rooted target `t = 2`, and `N - 1` distinct rooted padding
    objects `p_0 = 3, ..., p_{N-2} = N + 1` (total live `L = N + 2`), then executes:
    - ① `a.f = b` (elided vs. barrier), `b.f = a` (barrier on both);
    - ② Synchronized Base `MajorGC` (`baseSurvivorOp`) while rooted, then `w = weak(a)`;
    - ③ Unelided parallel write `a.g = b`, drop external roots `a, b`;
    - ③b `N - 1` unelided distinct-receiver stores `p_i.f = t` (ZERO further allocations!).
    Proves for EVERY `N ≥ 1` and ANY admissible `U : SurvivorOperator twoSlotTG` at Step ④:
    1. Both sides satisfy `WF twoSlotTG` and `HeapWitnessEquiv twoSlotTG` with `L = N + 2` live
       cycle-capable objects and `weakCB 0 = some ⟨some 0, 1⟩`;
    2. **Checked (`elideMode = true`)**: `|S_new| = N ≥ N` — crosses threshold `N`, so automatic
       `MinorGC_U` triggers, reclaims `{a, b}` (`0 ∉ liveIds' ∧ 1 ∉ liveIds'`), invalidates
       `weakCB 0 = some ⟨none, 1⟩`, and **`(weak_upgrade(w) != null) = false`**;
    3. **Forced (`elideMode = false`)**: `|S_new| = N - 1 < N` — stays strictly below threshold `N`,
       so automatic `MinorGC` does NOT trigger, `{a, b}` remain live (`0 ∈ liveIds ∧ 1 ∈ liveIds`),
       `weakCB 0 = some ⟨some 0, 1⟩`, and **`(weak_upgrade(w) != null) = true`**! -/
theorem theorem_2A_twoObj_auto_minor_padding_divergence (N : Nat) (hN : N ≥ 1)
    (U : SurvivorOperator twoSlotTG) :
    let k := N - 1
    let σ_pre := allocPadObjs twoSlotTG 2 N twoObjHeap1 (by
      intro o ho; have h : twoObjHeap1.liveIds = [1, 0] := by decide
      rw [h] at ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> decide)
    -- Step ①: `a.f = b` (elided vs barrier), `b.f = a` (barrier on both)
    let σ2_chk := execStoreCopy twoSlotTG σ_pre 0 0 (Val.ptr 1) .elide
    let σ2_frc := execStoreCopy twoSlotTG σ_pre 0 0 (Val.ptr 1) .barrier
    let σ3_chk := execStoreCopy twoSlotTG σ2_chk 1 0 (Val.ptr 0) .barrier
    let σ3_frc := execStoreCopy twoSlotTG σ2_frc 1 0 (Val.ptr 0) .barrier
    -- Step ②: Synchronized Base `MajorGC` while rooted, then `w = weak(a)`
    let σ4_chk := (majorGC twoSlotTG (baseSurvivorOp twoSlotTG) σ3_chk).1
    let σ4_frc := (majorGC twoSlotTG (baseSurvivorOp twoSlotTG) σ3_frc).1
    ∃ (hfW_chk : (0 : WeakId) ∉ σ4_chk.weakIds) (hfW_frc : (0 : WeakId) ∉ σ4_frc.weakIds),
      let σ5_chk := execWeakDowngrade σ4_chk 0 0 hfW_chk
      let σ5_frc := execWeakDowngrade σ4_frc 0 0 hfW_frc
      -- Step ③: Unelided parallel write `a.g = b`, drop external roots `a, b`
      let σ6_chk := execStoreCopy twoSlotTG σ5_chk 0 1 (Val.ptr 1) .barrier
      let σ6_frc := execStoreCopy twoSlotTG σ5_frc 0 1 (Val.ptr 1) .barrier
      let σ8_chk := execDropRoot twoSlotTG (execDropRoot twoSlotTG σ6_chk 0) 1
      let σ8_frc := execDropRoot twoSlotTG (execDropRoot twoSlotTG σ6_frc 0) 1
      -- Step ③b: `N - 1` distinct-receiver unelided stores `p_i.f = t` (ZERO further allocations!)
      let σ_pad_chk := padBarrierStores twoSlotTG 2 3 k σ8_chk
      let σ_pad_frc := padBarrierStores twoSlotTG 2 3 k σ8_frc
      -- Step ④: Automatic threshold check (`|S_new| ≥ N`) fires `MinorGC_U` ONLY on checked!
      let σ_auto_chk := if σ_pad_chk.sNew.length ≥ N then (minorGC twoSlotTG U σ_pad_chk).1 else σ_pad_chk
      let σ_auto_frc := if σ_pad_frc.sNew.length ≥ N then (minorGC twoSlotTG U σ_pad_frc).1 else σ_pad_frc
      WF twoSlotTG σ_pad_chk ∧ WF twoSlotTG σ_pad_frc ∧
      HeapWitnessEquiv twoSlotTG σ_pad_chk σ_pad_frc ∧
      σ_pad_chk.liveIds.length = N + 2 ∧
      σ_pad_frc.liveIds.length = N + 2 ∧
      -- Threshold separation: Checked reaches `N`, Forced reaches `N - 1`!
      σ_pad_chk.sNew.length = N ∧
      σ_pad_frc.sNew.length = N - 1 ∧
      σ_pad_chk.sNew.length ≥ N ∧
      ¬ (σ_pad_frc.sNew.length ≥ N) ∧
      -- Post-automatic-GC weak-upgrade divergence: `false` (checked) vs `true` (forced)!
      0 ∉ σ_auto_chk.liveIds ∧
      1 ∉ σ_auto_chk.liveIds ∧
      σ_auto_chk.weakCB 0 = some ⟨none, 1⟩ ∧
      stepWeakUpgradeVal σ_auto_chk 0 = .null ∧
      (stepWeakUpgradeVal σ_auto_chk 0 != .null) = false ∧
      0 ∈ σ_auto_frc.liveIds ∧
      1 ∈ σ_auto_frc.liveIds ∧
      σ_auto_frc.weakCB 0 = some ⟨some 0, 1⟩ ∧
      stepWeakUpgradeVal σ_auto_frc 0 = .ptr 0 ∧
      (stepWeakUpgradeVal σ_auto_frc 0 != .null) = true := by
  intro k σ_pre σ2_chk σ2_frc σ3_chk σ3_frc σ4_chk σ4_frc
  have hwf0 : WF twoSlotTG twoObjHeap0 := obs_execAlloc_preserves_wf initState_wf_twoSlotTG (by decide) 1
  have hwf1 : WF twoSlotTG twoObjHeap1 := obs_execAlloc_preserves_wf hwf0 (by decide) 1
  have hlt_init : ∀ (o : Nat), o ∈ twoObjHeap1.liveIds → o < 2 := by
    intro o ho; have h : twoObjHeap1.liveIds = [1, 0] := by decide
    rw [h] at ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> decide
  obtain ⟨hwf_pre, hlen_pre, hlive_pre, hsN_pre, hsO_pre, hwI_pre, hwC_pre, hbelow_pre, hmid_pre, habove_pre⟩ :=
    allocPadObjs_spec N 2 twoObjHeap1 hlt_init hwf1
  have hpre_live_iff : ∀ (o : Nat), o ∈ σ_pre.liveIds ↔ o < N + 2 := by
    intro o; rw [hlive_pre o]
    have h : twoObjHeap1.liveIds = [1, 0] := by decide
    rw [h]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((rfl | rfl) | ⟨h1, h2⟩) <;> omega
    · intro ho
      by_cases h0 : o = 0
      · exact Or.inl (Or.inr h0)
      · by_cases h1 : o = 1
        · exact Or.inl (Or.inl h1)
        · exact Or.inr ⟨by omega, by omega⟩
  have hpre_len : σ_pre.liveIds.length = N + 2 := by
    have h2 : twoObjHeap1.liveIds.length = 2 := by decide
    rw [hlen_pre, h2]; omega
  have hpre_sNew : σ_pre.sNew = [] := hsN_pre.trans (by decide)
  have hpre_sOld : σ_pre.sOld = [] := hsO_pre.trans (by decide)
  have hpre_wIds : σ_pre.weakIds = [] := hwI_pre.trans (by decide)
  have hpre_wCB : ∀ cb, σ_pre.weakCB cb = none := fun cb => by rw [hwC_pre]; rfl
  let emptyRec : ObjRecord := ⟨1, 1, false, fun s => if s ∈ twoSlotTG.strongSlots 1 then some .null else none, false, false⟩
  have hpre_heap_lt : ∀ (o : Nat), o < N + 2 → σ_pre.heap o = some emptyRec ∧ σ_pre.roots o = 1 := by
    intro o ho
    by_cases h01 : o < 2
    · have ⟨hh, hr⟩ := hbelow_pre o h01
      have h0_or_1 : o = 0 ∨ o = 1 := by omega
      rcases h0_or_1 with rfl | rfl
      · refine ⟨hh.trans ?_, hr.trans (by decide)⟩
        simp [twoObjHeap1, twoObjHeap0, execAlloc, initState, emptyRec]
      · refine ⟨hh.trans ?_, hr.trans (by decide)⟩
        simp [twoObjHeap1, twoObjHeap0, execAlloc, initState, emptyRec]
    · have ⟨hr, hh⟩ := hmid_pre o (by omega) (by omega)
      exact ⟨hh, hr⟩
  have hnull_empty : emptyRec.slots 0 = some .null := by decide
  have hnull_empty1 : emptyRec.slots 1 = some .null := by decide
  -- Step ①: Evaluate `σ2_chk`, `σ2_frc`, `σ3_chk`, `σ3_frc` algebraically via `execStoreCopy_null_slot`.
  have hσ2_chk_eq : σ2_chk = (σ_pre.setRc 1 2).setSlot 0 0 (Val.ptr 1) := by
    change execStoreCopy twoSlotTG σ_pre 0 0 (Val.ptr 1) .elide = _
    rw [execStoreCopy_null_slot (hpre_heap_lt 0 (by omega)).1 (hpre_heap_lt 1 (by omega)).1 rfl hnull_empty]
    rfl
  have hσ2_frc_eq : σ2_frc = ((σ_pre.setRc 1 2).setSlot 0 0 (Val.ptr 1)).recordWitness 0 := by
    change execStoreCopy twoSlotTG σ_pre 0 0 (Val.ptr 1) .barrier = _
    rw [execStoreCopy_null_slot (hpre_heap_lt 0 (by omega)).1 (hpre_heap_lt 1 (by omega)).1 rfl hnull_empty]
    unfold micro5_witnessBarrier
    have hcyc0 : ((σ_pre.setRc 1 2).setSlot 0 0 (Val.ptr 1)).isCycObj twoSlotTG 0 = true := by
      simp [SafeState.isCycObj, SafeState.setSlot, SafeState.setRc, SafeState.updateObj,
        (hpre_heap_lt 0 (by omega)).1, emptyRec, twoSlotTG_mayCycle1]
    exact ite_eq_left_iff.mpr fun h => absurd hcyc0 h
  have hσ2_chk_live : σ2_chk.liveIds = σ_pre.liveIds := by rw [hσ2_chk_eq]; rfl
  have hσ2_frc_live : σ2_frc.liveIds = σ_pre.liveIds := by rw [hσ2_frc_eq, obs_rw_liveIds]; rfl
  have hσ2_chk_roots : σ2_chk.roots = σ_pre.roots := by rw [hσ2_chk_eq]; rfl
  have hσ2_frc_roots : σ2_frc.roots = σ_pre.roots := by rw [hσ2_frc_eq, obs_rw_roots]; rfl
  have hσ2_chk_wIds : σ2_chk.weakIds = [] := (congrArg SafeState.weakIds hσ2_chk_eq).trans hpre_wIds
  have hσ2_frc_wIds : σ2_frc.weakIds = [] := ((congrArg SafeState.weakIds hσ2_frc_eq).trans (obs_rw_weakIds _ _)).trans hpre_wIds
  have hσ2_chk_sNew : σ2_chk.sNew = [] := (congrArg SafeState.sNew hσ2_chk_eq).trans hpre_sNew
  have hσ2_chk_sOld : σ2_chk.sOld = [] := (congrArg SafeState.sOld hσ2_chk_eq).trans hpre_sOld
  have hσ2_frc_notW0 : ¬ (0 ∈ ((σ_pre.setRc 1 2).setSlot 0 0 (Val.ptr 1)).sNew ∨
      0 ∈ ((σ_pre.setRc 1 2).setSlot 0 0 (Val.ptr 1)).sOld) := by
    change ¬ (0 ∈ σ_pre.sNew ∨ 0 ∈ σ_pre.sOld); simp [hpre_sNew, hpre_sOld]
  have hσ2_frc_sNew : σ2_frc.sNew = [0] := by
    rw [hσ2_frc_eq, obs_rw_of_not_mem hσ2_frc_notW0]; change 0 :: σ_pre.sNew = [0]; rw [hpre_sNew]
  have hσ2_frc_sOld : σ2_frc.sOld = [] := ((congrArg SafeState.sOld hσ2_frc_eq).trans (obs_rw_sOld _ _)).trans hpre_sOld
  -- `WF` for `σ2_chk` and `σ2_frc`
  have hσ2_chk_edges : ∀ e ∈ (σ2_chk.G_heap twoSlotTG).edges, e = ⟨0, 0, 1⟩ := by
    intro e he
    cases e with | mk src slot dst =>
    obtain ⟨r, hr, hs_slot, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he
    dsimp only at hr hs_slot hval ⊢
    rw [hσ2_chk_eq] at hr
    by_cases h0 : src = 0
    · subst h0
      simp only [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, ite_true,
        show (0 : Nat) ≠ 1 by decide, ite_false, (hpre_heap_lt 0 (by omega)).1, Option.map_some, Option.some.injEq] at hr
      subst hr
      by_cases hs0 : slot = 0
      · subst hs0; simp at hval; subst hval; rfl
      · simp [hs0, emptyRec] at hval
    · by_cases h1 : src = 1
      · subst h1
        simp only [SafeState.setSlot, SafeState.setRc, SafeState.updateObj,
          show (1 : Nat) ≠ 0 by decide, ite_false, ite_true, (hpre_heap_lt 1 (by omega)).1, Option.map_some, Option.some.injEq] at hr
        subst hr; simp [emptyRec] at hval
      · have hlt : (src : Nat) < N + 2 := (hpre_live_iff src).mp (hσ2_chk_live ▸ (σ2_chk.heap_dom src).mp (by rw [hσ2_chk_eq]; simp [hr]))
        simp only [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, h0, h1, ite_false,
          (hpre_heap_lt src hlt).1, Option.some.injEq] at hr
        subst hr; simp [emptyRec] at hval
  have hwf2_chk : WF twoSlotTG σ2_chk := by
    have hsw := (theorem_1_storeCopy_preservation hwf_pre.toStructural .elide (u := 0) (s := 0) (y := Val.ptr 1)
      (hpre_heap_lt 0 (by omega)).1 (by decide) (fun v hv => by cases hv; exact (hpre_live_iff 1).mpr (by omega))
      (twoSlotTG_storeTypeCompat (by rw [(hpre_heap_lt 0 (by omega)).1]; rfl)
        (fun v hv => by cases hv; rw [(hpre_heap_lt 1 (by omega)).1]; rfl))
      (receiverExternalRootAnchor_of_direct_root ((hpre_live_iff 0).mpr (by omega))
        (by rw [(hpre_heap_lt 0 (by omega)).2]; exact Nat.le_refl 1))).1
    apply hsw.toWF
    intro v hcyc
    have hstep : ∀ a b, ReachPlus (σ2_chk.G_heap twoSlotTG) a b → a = 0 ∧ b = 1 := by
      intro a b hp
      cases hp with
      | single hadj =>
        obtain ⟨e, he, hs, hd⟩ := hadj; have := hσ2_chk_edges e he; subst this; exact ⟨hs.symm, hd.symm⟩
      | step hadj hp2 =>
        obtain ⟨e1, he1, _, hd1⟩ := hadj; have := hσ2_chk_edges e1 he1; subst this
        cases hp2 with
        | single hadj2 =>
          obtain ⟨e2, he2, hs2, _⟩ := hadj2; have := hσ2_chk_edges e2 he2; subst this
          have : (0 : ObjId) = 1 := hs2.trans hd1.symm; cases this
        | step hadj2 _ =>
          obtain ⟨e2, he2, hs2, _⟩ := hadj2; have := hσ2_chk_edges e2 he2; subst this
          have : (0 : ObjId) = 1 := hs2.trans hd1.symm; cases this
    have ⟨h0, h1⟩ := hstep v v (hcyc.mono fun e he => (mem_inducedSubgraph_edges.mp he).1)
    rw [h0] at h1; cases h1
  have hwf2_frc : WF twoSlotTG σ2_frc :=
    (storeCopy_barrier_preserves_wf hwf_pre (u := 0) (s := 0) (y := Val.ptr 1)
      (hpre_heap_lt 0 (by omega)).1 (by decide) (fun v hv => by cases hv; exact (hpre_live_iff 1).mpr (by omega))
      (twoSlotTG_storeTypeCompat (by rw [(hpre_heap_lt 0 (by omega)).1]; rfl)
        (fun v hv => by cases hv; rw [(hpre_heap_lt 1 (by omega)).1]; rfl))
      (receiverExternalRootAnchor_of_direct_root ((hpre_live_iff 0).mpr (by omega))
        (by rw [(hpre_heap_lt 0 (by omega)).2]; exact Nat.le_refl 1))
      (fun _ _ => by unfold SafeState.isCycObj; rw [(hpre_heap_lt 0 (by omega)).1]; exact twoSlotTG_mayCycle1)).1
  -- Step ①b: `b.f = a` (`.barrier` on both)
  have hσ2_chk_h1 : σ2_chk.heap 1 = some { emptyRec with rc := 2 } := by
    rw [hσ2_chk_eq]
    simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, (hpre_heap_lt 1 (by omega)).1]
  have hσ2_chk_h0 : σ2_chk.heap 0 = some { emptyRec with slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s } := by
    rw [hσ2_chk_eq]
    simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, (hpre_heap_lt 0 (by omega)).1]
  have hσ2_frc_h1 : σ2_frc.heap 1 = some { emptyRec with rc := 2 } := by
    rw [hσ2_frc_eq, obs_rw_heap_ne _ _ _ (by decide)]
    simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, (hpre_heap_lt 1 (by omega)).1]
  have hσ2_frc_h0 : σ2_frc.heap 0 =
      some { emptyRec with slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s, inWitness := true } := by
    rw [hσ2_frc_eq, obs_rw_of_not_mem hσ2_frc_notW0]
    simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, (hpre_heap_lt 0 (by omega)).1]
  have hwf3_chk : WF twoSlotTG σ3_chk :=
    (storeCopy_barrier_preserves_wf hwf2_chk (u := 1) (s := 0) (y := Val.ptr 0)
      hσ2_chk_h1 (by decide) (fun v hv => by cases hv; rw [hσ2_chk_live]; exact (hpre_live_iff 0).mpr (by omega))
      (twoSlotTG_storeTypeCompat (by rw [hσ2_chk_h1]; rfl)
        (fun v hv => by cases hv; rw [hσ2_chk_h0]; rfl))
      (receiverExternalRootAnchor_of_direct_root (hσ2_chk_live.symm ▸ (hpre_live_iff 1).mpr (by omega))
        (by rw [hσ2_chk_roots, (hpre_heap_lt 1 (by omega)).2]; exact Nat.le_refl 1))
      (fun _ _ => by unfold SafeState.isCycObj; rw [hσ2_chk_h1]; exact twoSlotTG_mayCycle1)).1
  have hwf3_frc : WF twoSlotTG σ3_frc :=
    (storeCopy_barrier_preserves_wf hwf2_frc (u := 1) (s := 0) (y := Val.ptr 0)
      hσ2_frc_h1 (by decide) (fun v hv => by cases hv; rw [hσ2_frc_live]; exact (hpre_live_iff 0).mpr (by omega))
      (twoSlotTG_storeTypeCompat (by rw [hσ2_frc_h1]; rfl)
        (fun v hv => by cases hv; rw [hσ2_frc_h0]; rfl))
      (receiverExternalRootAnchor_of_direct_root (hσ2_frc_live.symm ▸ (hpre_live_iff 1).mpr (by omega))
        (by rw [hσ2_frc_roots, (hpre_heap_lt 1 (by omega)).2]; exact Nat.le_refl 1))
      (fun _ _ => by unfold SafeState.isCycObj; rw [hσ2_frc_h1]; exact twoSlotTG_mayCycle1)).1
  have hσ3_chk_eq : σ3_chk = ((σ2_chk.setRc 0 2).setSlot 1 0 (Val.ptr 0)).recordWitness 1 := by
    change execStoreCopy twoSlotTG σ2_chk 1 0 (Val.ptr 0) .barrier = _
    rw [execStoreCopy_null_slot hσ2_chk_h1 hσ2_chk_h0 rfl hnull_empty]
    unfold micro5_witnessBarrier
    have hcyc1 : ((σ2_chk.setRc 0 2).setSlot 1 0 (Val.ptr 0)).isCycObj twoSlotTG 1 = true := by
      simp [SafeState.isCycObj, SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ2_chk_h1, emptyRec, twoSlotTG_mayCycle1]
    exact ite_eq_left_iff.mpr fun h => absurd hcyc1 h
  have hσ3_frc_eq : σ3_frc = ((σ2_frc.setRc 0 2).setSlot 1 0 (Val.ptr 0)).recordWitness 1 := by
    change execStoreCopy twoSlotTG σ2_frc 1 0 (Val.ptr 0) .barrier = _
    rw [execStoreCopy_null_slot hσ2_frc_h1 hσ2_frc_h0 rfl hnull_empty]
    unfold micro5_witnessBarrier
    have hcyc1 : ((σ2_frc.setRc 0 2).setSlot 1 0 (Val.ptr 0)).isCycObj twoSlotTG 1 = true := by
      simp [SafeState.isCycObj, SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ2_frc_h1, emptyRec, twoSlotTG_mayCycle1]
    exact ite_eq_left_iff.mpr fun h => absurd hcyc1 h
  have hσ3_chk_notW1 : ¬ (1 ∈ ((σ2_chk.setRc 0 2).setSlot 1 0 (Val.ptr 0)).sNew ∨
      1 ∈ ((σ2_chk.setRc 0 2).setSlot 1 0 (Val.ptr 0)).sOld) := by
    change ¬ (1 ∈ σ2_chk.sNew ∨ 1 ∈ σ2_chk.sOld); simp [hσ2_chk_sNew, hσ2_chk_sOld]
  have hσ3_frc_notW1 : ¬ (1 ∈ ((σ2_frc.setRc 0 2).setSlot 1 0 (Val.ptr 0)).sNew ∨
      1 ∈ ((σ2_frc.setRc 0 2).setSlot 1 0 (Val.ptr 0)).sOld) := by
    change ¬ (1 ∈ σ2_frc.sNew ∨ 1 ∈ σ2_frc.sOld); simp [hσ2_frc_sNew, hσ2_frc_sOld]
  have hσ3_chk_sNew : σ3_chk.sNew = [1] := by
    rw [hσ3_chk_eq, obs_rw_of_not_mem hσ3_chk_notW1]; change 1 :: σ2_chk.sNew = [1]; rw [hσ2_chk_sNew]
  have hσ3_chk_sOld : σ3_chk.sOld = [] := ((congrArg SafeState.sOld hσ3_chk_eq).trans (obs_rw_sOld _ _)).trans hσ2_chk_sOld
  have hσ3_frc_sNew : σ3_frc.sNew = [1, 0] := by
    rw [hσ3_frc_eq, obs_rw_of_not_mem hσ3_frc_notW1]; change 1 :: σ2_frc.sNew = [1, 0]; rw [hσ2_frc_sNew]
  have hσ3_frc_sOld : σ3_frc.sOld = [] := ((congrArg SafeState.sOld hσ3_frc_eq).trans (obs_rw_sOld _ _)).trans hσ2_frc_sOld
  have hσ3_chk_live : σ3_chk.liveIds = σ_pre.liveIds := ((congrArg SafeState.liveIds hσ3_chk_eq).trans (obs_rw_liveIds _ _)).trans hσ2_chk_live
  have hσ3_frc_live : σ3_frc.liveIds = σ_pre.liveIds := ((congrArg SafeState.liveIds hσ3_frc_eq).trans (obs_rw_liveIds _ _)).trans hσ2_frc_live
  have hσ3_chk_roots : σ3_chk.roots = σ_pre.roots := ((congrArg SafeState.roots hσ3_chk_eq).trans (obs_rw_roots _ _)).trans hσ2_chk_roots
  have hσ3_frc_roots : σ3_frc.roots = σ_pre.roots := ((congrArg SafeState.roots hσ3_frc_eq).trans (obs_rw_roots _ _)).trans hσ2_frc_roots
  have hσ3_chk_wIds : σ3_chk.weakIds = [] := ((congrArg SafeState.weakIds hσ3_chk_eq).trans (obs_rw_weakIds _ _)).trans hσ2_chk_wIds
  have hσ3_frc_wIds : σ3_frc.weakIds = [] := ((congrArg SafeState.weakIds hσ3_frc_eq).trans (obs_rw_weakIds _ _)).trans hσ2_frc_wIds
  -- Exact heap descriptions at Step ①b (`σ3_chk` and `σ3_frc`)
  have hσ3_chk_hge2 : ∀ (o : Nat), 2 ≤ o → o < N + 2 → σ3_chk.heap o = some emptyRec := by
    intro o h1 h2
    have hne1 : o ≠ 1 := by omega
    have hne0 : o ≠ 0 := by omega
    rw [hσ3_chk_eq, obs_rw_heap_ne _ _ _ hne1]
    have h2o : σ2_chk.heap o = some emptyRec := by
      rw [hσ2_chk_eq]
      simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hne0, hne1, (hpre_heap_lt o h2).1]
    simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hne1, hne0, h2o]
  have hσ3_frc_hge2 : ∀ (o : Nat), 2 ≤ o → o < N + 2 → σ3_frc.heap o = some emptyRec := by
    intro o h1 h2
    have hne1 : o ≠ 1 := by omega
    have hne0 : o ≠ 0 := by omega
    rw [hσ3_frc_eq, obs_rw_heap_ne _ _ _ hne1]
    have h2o : σ2_frc.heap o = some emptyRec := by
      rw [hσ2_frc_eq, obs_rw_heap_ne _ _ _ hne0]
      simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hne0, hne1, (hpre_heap_lt o h2).1]
    simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hne1, hne0, h2o]
  have hσ3_chk_h0 : σ3_chk.heap 0 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s } := by
    rw [hσ3_chk_eq, obs_rw_heap_ne _ _ _ (by decide)]
    simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ2_chk_h0]
  have hσ3_chk_h1 : σ3_chk.heap 1 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ3_chk_eq, obs_rw_of_not_mem hσ3_chk_notW1]
    simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ2_chk_h1]
  have hσ3_frc_h0 : σ3_frc.heap 0 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s, inWitness := true } := by
    rw [hσ3_frc_eq, obs_rw_heap_ne _ _ _ (by decide)]
    simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ2_frc_h0]
  have hσ3_frc_h1 : σ3_frc.heap 1 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ3_frc_eq, obs_rw_of_not_mem hσ3_frc_notW1]
    simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ2_frc_h1]
  -- Exact `G_cyc` edges of `σ3_chk` and `σ3_frc`: ONLY `⟨0, 0, 1⟩` and `⟨1, 0, 0⟩`!
  have hslot0_mem : (0 : SlotId) ∈ twoSlotTG.strongSlots 1 := by decide
  have hσ3_edges_char : ∀ (σ : SafeState),
      σ.liveIds = σ_pre.liveIds →
      (∃ iw0, σ.heap 0 = some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s, inWitness := iw0 }) →
      (∃ iw1, σ.heap 1 = some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := iw1 }) →
      (∀ (o : Nat), 2 ≤ o → o < N + 2 → σ.heap o = some emptyRec) →
      ∀ e, e ∈ (σ.G_cyc twoSlotTG).edges ↔ (e = ⟨0, 0, 1⟩ ∨ e = ⟨1, 0, 0⟩) := by
    intro σ hlive ⟨iw0, hh0⟩ ⟨iw1, hh1⟩ hge2 e
    rw [mem_G_cyc_edges_iff]
    change e ∈ σ.heapEdges twoSlotTG ∧ _ ↔ _
    rw [SafeState.mem_heapEdges_iff]
    constructor
    · cases e with | mk src slot dst =>
      rintro ⟨⟨r, hr, hs_slot, hval, _⟩, _, _⟩
      dsimp only at hr hs_slot hval ⊢
      by_cases h0 : src = 0
      · subst h0; rw [hh0] at hr; cases hr
        by_cases hs0 : slot = 0
        · subst hs0; simp at hval; subst hval; exact Or.inl rfl
        · simp [hs0, emptyRec] at hval
      · by_cases h1 : src = 1
        · subst h1; rw [hh1] at hr; cases hr
          by_cases hs0 : slot = 0
          · subst hs0; simp at hval; subst hval; exact Or.inr rfl
          · simp [hs0, emptyRec] at hval
        · have hlt : (src : Nat) < N + 2 := (hpre_live_iff src).mp (hlive ▸ (σ.heap_dom src).mp (by simp [hr]))
          have hge2' : 2 ≤ (src : Nat) := by
            cases hsrc : src with
            | zero => exact absurd hsrc h0
            | succ n =>
              cases n with
              | zero => exact absurd hsrc h1
              | succ m => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))
          rw [hge2 src hge2' hlt] at hr; cases hr
          simp [emptyRec] at hval
    · rintro (rfl | rfl)
      · refine ⟨⟨_, hh0, hslot0_mem, by simp, hlive.symm ▸ (hpre_live_iff 1).mpr (by omega)⟩,
          by simp [SafeState.isCycObj, hh0, emptyRec, twoSlotTG_mayCycle1],
          by simp [SafeState.isCycObj, hh1, emptyRec, twoSlotTG_mayCycle1]⟩
      · refine ⟨⟨_, hh1, hslot0_mem, by simp, hlive.symm ▸ (hpre_live_iff 0).mpr (by omega)⟩,
          by simp [SafeState.isCycObj, hh1, emptyRec, twoSlotTG_mayCycle1],
          by simp [SafeState.isCycObj, hh0, emptyRec, twoSlotTG_mayCycle1]⟩
  have h3_chk_Gcyc := hσ3_edges_char σ3_chk hσ3_chk_live ⟨false, hσ3_chk_h0⟩ ⟨true, hσ3_chk_h1⟩ hσ3_chk_hge2
  have h3_frc_Gcyc := hσ3_edges_char σ3_frc hσ3_frc_live ⟨true, hσ3_frc_h0⟩ ⟨true, hσ3_frc_h1⟩ hσ3_frc_hge2
  -- Step ②: Evaluate synchronized Base `MajorGC` on `σ3_chk` and `σ3_frc`!
  have hM3_chk : ∀ v, markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False)) v ↔
      (v = 0 ∨ v = 1) := by
    intro v; constructor
    · rintro ⟨s, hs, _, hreach⟩
      have hs1 : s = 1 := by
        rcases hs with (hsn | hso) | ⟨hF, _⟩
        · rw [hσ3_chk_sNew] at hsn; simp at hsn; exact hsn
        · rw [hσ3_chk_sOld] at hso; cases hso
        · cases hF
      have hwalk : ∀ a b, Reach (σ3_chk.G_cyc twoSlotTG) a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
        intro a b hr; induction hr with
        | refl => exact id
        | step hadj _ ih =>
          intro _; obtain ⟨e, he, _, hd⟩ := hadj
          rcases (h3_chk_Gcyc e).mp he with rfl | rfl <;> apply ih <;> simp [hd.symm]
      exact hwalk s v hreach (Or.inr hs1)
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inl (Or.inl (by rw [hσ3_chk_sNew]; decide)),
          by simp [SafeState.isCycObj, hσ3_chk_h1, emptyRec, twoSlotTG_mayCycle1],
          Reach.single ⟨⟨1, 0, 0⟩, (h3_chk_Gcyc _).mpr (Or.inr rfl), rfl, rfl⟩⟩
      · exact ⟨1, Or.inl (Or.inl (by rw [hσ3_chk_sNew]; decide)),
          by simp [SafeState.isCycObj, hσ3_chk_h1, emptyRec, twoSlotTG_mayCycle1], Reach.refl 1⟩
  letI dM3_chk : DecidablePred (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False))) := decPred _
  have hD3_chk : ∀ v, rescueD twoSlotTG σ3_chk
      (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False))) v ↔ (v = 0 ∨ v = 1) := by
    intro v; constructor
    · intro hD; exact (hM3_chk v).mp (rescueD_subset_M hD)
    · rintro (rfl | rfl)
      · have htr : trialRc twoSlotTG σ3_chk (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False))) 0 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_chk ((hM3_chk 0).mpr (Or.inl rfl)), hσ3_chk_roots, (hpre_heap_lt 0 (by omega)).2]; omega
        exact rescueD0_subset_rescueD ⟨(hM3_chk 0).mpr (Or.inl rfl), htr⟩
      · have htr : trialRc twoSlotTG σ3_chk (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False))) 1 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_chk ((hM3_chk 1).mpr (Or.inr rfl)), hσ3_chk_roots, (hpre_heap_lt 1 (by omega)).2]; omega
        exact rescueD0_subset_rescueD ⟨(hM3_chk 1).mpr (Or.inr rfl), htr⟩
  have hG3_chk_emp : ∀ v ∈ σ3_chk.liveIds, ¬ whiteGamma twoSlotTG σ3_chk
      (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False))) v :=
    fun v _ ⟨hM, hnotD⟩ => hnotD ((hD3_chk v).mpr ((hM3_chk v).mp hM))
  have hS3_chk_iff : ∀ v,
      ((roundSOld1 σ3_chk true v ∧ ¬ rescueD twoSlotTG σ3_chk (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False))) v) ∨
        (baseSurvivorOp twoSlotTG).select σ3_chk (roundW0 σ3_chk true)
          (rescueD twoSlotTG σ3_chk (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False))))
          (roundSOld1 σ3_chk true) v) ↔ v = 1 := by
    intro v
    simp only [roundSOld1, ite_true, false_and, false_or, baseSurvivorOp, baseSurvivorSelect, roundW0,
      SafeState.witnesses, hσ3_chk_sNew, hσ3_chk_sOld, List.not_mem_nil, or_false, List.mem_cons]
    constructor
    · rintro ⟨rfl, _, _⟩; rfl
    · rintro rfl
      refine ⟨rfl, (hD3_chk 1).mpr (Or.inr rfl), ?_⟩
      letI : DecidablePred (rescueD twoSlotTG σ3_chk (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False)))) := decPred _
      have he10 : ⟨1, 0, 0⟩ ∈ (inducedSubgraph (σ3_chk.G_cyc twoSlotTG)
          (rescueD twoSlotTG σ3_chk (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False))))).edges :=
        mem_inducedSubgraph_edges.mpr ⟨(h3_chk_Gcyc _).mpr (Or.inr rfl), (hD3_chk 1).mpr (Or.inr rfl), (hD3_chk 0).mpr (Or.inl rfl)⟩
      have he01 : ⟨0, 0, 1⟩ ∈ (inducedSubgraph (σ3_chk.G_cyc twoSlotTG)
          (rescueD twoSlotTG σ3_chk (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False))))).edges :=
        mem_inducedSubgraph_edges.mpr ⟨(h3_chk_Gcyc _).mpr (Or.inl rfl), (hD3_chk 0).mpr (Or.inl rfl), (hD3_chk 1).mpr (Or.inr rfl)⟩
      exact ReachPlus.step ⟨⟨1, 0, 0⟩, he10, rfl, rfl⟩ (ReachPlus.single ⟨⟨0, 0, 1⟩, he01, rfl, rfl⟩)
  have hσ4_chk_eq : σ4_chk = phase2bState σ3_chk true (fun v => v = 1) := by
    have hr := obs_collectRound_eval_zero (baseSurvivorOp twoSlotTG) true (fun _ => False) (fun v => v = 1)
      ⟨1, hσ3_chk_live.symm ▸ (hpre_live_iff 1).mpr (by omega), Or.inl (Or.inl (by rw [hσ3_chk_sNew]; decide))⟩
      hG3_chk_emp hS3_chk_iff
    change (majorGCFuel twoSlotTG (baseSurvivorOp twoSlotTG) (σ3_chk.liveIds.length + 1) σ3_chk).1 = _
    unfold majorGCFuel
    simp only [show ¬ (σ3_chk.sNew = [] ∧ σ3_chk.sOld = []) by simp [hσ3_chk_sNew], ite_false, hr, ite_true]
  -- Forced MajorGC
  have hM3_frc : ∀ v, markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False)) v ↔
      (v = 0 ∨ v = 1) := by
    intro v; constructor
    · rintro ⟨s, hs, _, hreach⟩
      have hs01 : s = 0 ∨ s = 1 := by
        rcases hs with (hsn | hso) | ⟨hF, _⟩
        · rw [hσ3_frc_sNew] at hsn; simp at hsn; exact hsn.elim Or.inr Or.inl
        · rw [hσ3_frc_sOld] at hso; cases hso
        · cases hF
      have hwalk : ∀ a b, Reach (σ3_frc.G_cyc twoSlotTG) a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
        intro a b hr; induction hr with
        | refl => exact id
        | step hadj _ ih =>
          intro _; obtain ⟨e, he, _, hd⟩ := hadj
          rcases (h3_frc_Gcyc e).mp he with rfl | rfl <;> apply ih <;> simp [hd.symm]
      exact hwalk s v hreach hs01
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl (Or.inl (by rw [hσ3_frc_sNew]; decide)),
          by simp [SafeState.isCycObj, hσ3_frc_h0, emptyRec, twoSlotTG_mayCycle1], Reach.refl 0⟩
      · exact ⟨1, Or.inl (Or.inl (by rw [hσ3_frc_sNew]; decide)),
          by simp [SafeState.isCycObj, hσ3_frc_h1, emptyRec, twoSlotTG_mayCycle1], Reach.refl 1⟩
  letI dM3_frc : DecidablePred (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False))) := decPred _
  have hD3_frc : ∀ v, rescueD twoSlotTG σ3_frc
      (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False))) v ↔ (v = 0 ∨ v = 1) := by
    intro v; constructor
    · intro hD; exact (hM3_frc v).mp (rescueD_subset_M hD)
    · rintro (rfl | rfl)
      · have htr : trialRc twoSlotTG σ3_frc (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False))) 0 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_frc ((hM3_frc 0).mpr (Or.inl rfl)), hσ3_frc_roots, (hpre_heap_lt 0 (by omega)).2]; omega
        exact rescueD0_subset_rescueD ⟨(hM3_frc 0).mpr (Or.inl rfl), htr⟩
      · have htr : trialRc twoSlotTG σ3_frc (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False))) 1 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_frc ((hM3_frc 1).mpr (Or.inr rfl)), hσ3_frc_roots, (hpre_heap_lt 1 (by omega)).2]; omega
        exact rescueD0_subset_rescueD ⟨(hM3_frc 1).mpr (Or.inr rfl), htr⟩
  have hG3_frc_emp : ∀ v ∈ σ3_frc.liveIds, ¬ whiteGamma twoSlotTG σ3_frc
      (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False))) v :=
    fun v _ ⟨hM, hnotD⟩ => hnotD ((hD3_frc v).mpr ((hM3_frc v).mp hM))
  have hS3_frc_iff : ∀ v,
      ((roundSOld1 σ3_frc true v ∧ ¬ rescueD twoSlotTG σ3_frc (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False))) v) ∨
        (baseSurvivorOp twoSlotTG).select σ3_frc (roundW0 σ3_frc true)
          (rescueD twoSlotTG σ3_frc (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False))))
          (roundSOld1 σ3_frc true) v) ↔ (v = 0 ∨ v = 1) := by
    intro v
    simp only [roundSOld1, ite_true, false_and, false_or, baseSurvivorOp, baseSurvivorSelect, roundW0,
      SafeState.witnesses, hσ3_frc_sNew, hσ3_frc_sOld, List.not_mem_nil, or_false, List.mem_cons]
    letI : DecidablePred (rescueD twoSlotTG σ3_frc (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False)))) := decPred _
    have he10 : ⟨1, 0, 0⟩ ∈ (inducedSubgraph (σ3_frc.G_cyc twoSlotTG)
        (rescueD twoSlotTG σ3_frc (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False))))).edges :=
      mem_inducedSubgraph_edges.mpr ⟨(h3_frc_Gcyc _).mpr (Or.inr rfl), (hD3_frc 1).mpr (Or.inr rfl), (hD3_frc 0).mpr (Or.inl rfl)⟩
    have he01 : ⟨0, 0, 1⟩ ∈ (inducedSubgraph (σ3_frc.G_cyc twoSlotTG)
        (rescueD twoSlotTG σ3_frc (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False))))).edges :=
      mem_inducedSubgraph_edges.mpr ⟨(h3_frc_Gcyc _).mpr (Or.inl rfl), (hD3_frc 0).mpr (Or.inl rfl), (hD3_frc 1).mpr (Or.inr rfl)⟩
    constructor
    · rintro ⟨h10, _, _⟩; exact h10.elim Or.inr Or.inl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr rfl, (hD3_frc 0).mpr (Or.inl rfl),
          ReachPlus.step ⟨⟨0, 0, 1⟩, he01, rfl, rfl⟩ (ReachPlus.single ⟨⟨1, 0, 0⟩, he10, rfl, rfl⟩)⟩
      · exact ⟨Or.inl rfl, (hD3_frc 1).mpr (Or.inr rfl),
          ReachPlus.step ⟨⟨1, 0, 0⟩, he10, rfl, rfl⟩ (ReachPlus.single ⟨⟨0, 0, 1⟩, he01, rfl, rfl⟩)⟩
  have hσ4_frc_eq : σ4_frc = phase2bState σ3_frc true (fun v => v = 0 ∨ v = 1) := by
    have hr := obs_collectRound_eval_zero (baseSurvivorOp twoSlotTG) true (fun _ => False) (fun v => v = 0 ∨ v = 1)
      ⟨1, hσ3_frc_live.symm ▸ (hpre_live_iff 1).mpr (by omega), Or.inl (Or.inl (by rw [hσ3_frc_sNew]; decide))⟩
      hG3_frc_emp hS3_frc_iff
    change (majorGCFuel twoSlotTG (baseSurvivorOp twoSlotTG) (σ3_frc.liveIds.length + 1) σ3_frc).1 = _
    unfold majorGCFuel
    simp only [show ¬ (σ3_frc.sNew = [] ∧ σ3_frc.sOld = []) by simp [hσ3_frc_sNew], ite_false, hr, ite_true]
  -- `WF` and `HeapWitnessEquiv` at Step ②
  have hwf4_chk : WF twoSlotTG σ4_chk := (theorem_2_majorGC_sound (baseSurvivorOp twoSlotTG) hwf3_chk).wf'
  have hwf4_frc : WF twoSlotTG σ4_frc := (theorem_2_majorGC_sound (baseSurvivorOp twoSlotTG) hwf3_frc).wf'
  have heq3 : HeapWitnessEquiv twoSlotTG σ3_chk σ3_frc :=
    execStoreCopy_heapWitnessEquiv
      (execStoreCopy_heapWitnessEquiv (HeapWitnessEquiv.refl twoSlotTG σ_pre) 0 0 (Val.ptr 1) .elide .barrier)
      1 0 (Val.ptr 0) .barrier .barrier
  have heq4 : HeapWitnessEquiv twoSlotTG σ4_chk σ4_frc :=
    majorGC_heapWitnessEquiv (baseSurvivorOp twoSlotTG) (baseSurvivorOp twoSlotTG) hwf3_chk hwf3_frc heq3
  have hσ4_chk_wIds : σ4_chk.weakIds = [] := (congrArg SafeState.weakIds hσ4_chk_eq).trans hσ3_chk_wIds
  have hσ4_frc_wIds : σ4_frc.weakIds = [] := (congrArg SafeState.weakIds hσ4_frc_eq).trans hσ3_frc_wIds
  have hfW_chk : (0 : WeakId) ∉ σ4_chk.weakIds := by rw [hσ4_chk_wIds]; simp
  have hfW_frc : (0 : WeakId) ∉ σ4_frc.weakIds := by rw [hσ4_frc_wIds]; simp
  refine ⟨hfW_chk, hfW_frc, ?_⟩
  -- Introduce Steps ②b, ③, ③b, ④
  let σ5_chk := execWeakDowngrade σ4_chk 0 0 hfW_chk
  let σ5_frc := execWeakDowngrade σ4_frc 0 0 hfW_frc
  let σ6_chk := execStoreCopy twoSlotTG σ5_chk 0 1 (Val.ptr 1) .barrier
  let σ6_frc := execStoreCopy twoSlotTG σ5_frc 0 1 (Val.ptr 1) .barrier
  let σ7_chk := execDropRoot twoSlotTG σ6_chk 0
  let σ7_frc := execDropRoot twoSlotTG σ6_frc 0
  let σ8_chk := execDropRoot twoSlotTG σ7_chk 1
  let σ8_frc := execDropRoot twoSlotTG σ7_frc 1
  let σ_pad_chk := padBarrierStores twoSlotTG 2 3 k σ8_chk
  let σ_pad_frc := padBarrierStores twoSlotTG 2 3 k σ8_frc
  let σ_auto_chk := if σ_pad_chk.sNew.length ≥ N then (minorGC twoSlotTG U σ_pad_chk).1 else σ_pad_chk
  let σ_auto_frc := if σ_pad_frc.sNew.length ≥ N then (minorGC twoSlotTG U σ_pad_frc).1 else σ_pad_frc
  -- Establish exact properties at Step ② (`σ4_chk`, `σ4_frc`)
  have hσ4_chk_sNew : σ4_chk.sNew = [] := congrArg SafeState.sNew hσ4_chk_eq
  have hσ4_frc_sNew : σ4_frc.sNew = [] := congrArg SafeState.sNew hσ4_frc_eq
  have hσ4_chk_sOld_iff : ∀ (o : Nat), o ∈ σ4_chk.sOld ↔ o = 1 := by
    intro o; rw [hσ4_chk_eq]; simp only [phase2bState, List.mem_filter, decide_eq_true_eq, hσ3_chk_live, hpre_live_iff]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hσ4_frc_sOld_iff : ∀ (o : Nat), o ∈ σ4_frc.sOld ↔ (o = 0 ∨ o = 1) := by
    intro o; rw [hσ4_frc_eq]; simp only [phase2bState, List.mem_filter, decide_eq_true_eq, hσ3_frc_live, hpre_live_iff]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hσ4_chk_live : σ4_chk.liveIds = σ_pre.liveIds := (congrArg SafeState.liveIds hσ4_chk_eq).trans hσ3_chk_live
  have hσ4_frc_live : σ4_frc.liveIds = σ_pre.liveIds := (congrArg SafeState.liveIds hσ4_frc_eq).trans hσ3_frc_live
  have hσ4_chk_roots : σ4_chk.roots = σ_pre.roots := (congrArg SafeState.roots hσ4_chk_eq).trans hσ3_chk_roots
  have hσ4_frc_roots : σ4_frc.roots = σ_pre.roots := (congrArg SafeState.roots hσ4_frc_eq).trans hσ3_frc_roots
  have hσ4_chk_h0 : σ4_chk.heap 0 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s, inWitness := false } := by
    rw [hσ4_chk_eq]; simp [phase2bState, hσ3_chk_h0]
  have hσ4_chk_h1 : σ4_chk.heap 1 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ4_chk_eq]; simp [phase2bState, hσ3_chk_h1]
  have hσ4_frc_h0 : σ4_frc.heap 0 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s, inWitness := true } := by
    rw [hσ4_frc_eq]; simp [phase2bState, hσ3_frc_h0]
  have hσ4_frc_h1 : σ4_frc.heap 1 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ4_frc_eq]; simp [phase2bState, hσ3_frc_h1]
  have hσ4_chk_hge2 : ∀ (o : Nat), 2 ≤ o → o < N + 2 → σ4_chk.heap o = some emptyRec := by
    intro o h1 h2; rw [hσ4_chk_eq]; simp [phase2bState, hσ3_chk_hge2 o h1 h2, show o ≠ 1 by omega, emptyRec]
  have hσ4_frc_hge2 : ∀ (o : Nat), 2 ≤ o → o < N + 2 → σ4_frc.heap o = some emptyRec := by
    intro o h1 h2; rw [hσ4_frc_eq]; simp [phase2bState, hσ3_frc_hge2 o h1 h2, show o ≠ 0 by omega, show o ≠ 1 by omega, emptyRec]
  -- Step ②b (`execWeakDowngrade`) simplifies via `execWeakDowngrade_of_nil`!
  have hσ5_chk_eq := execWeakDowngrade_of_nil (o := 0) (cb := 0) hσ4_chk_wIds hfW_chk
  have hσ5_frc_eq := execWeakDowngrade_of_nil (o := 0) (cb := 0) hσ4_frc_wIds hfW_frc
  have hwf5_chk : WF twoSlotTG σ5_chk := by
    have hsw := theorem_1_arc_preservation hwf4_chk.toStructural
      (MutatorStep.weakDowngrade (o := 0) (cbFresh := 0)
        (by simp [SafeState.isArc, hσ4_chk_h0, emptyRec]) hfW_chk)
    apply hsw.toWF
    intro v hcyc
    have hsub : ∀ e ∈ (inducedSubgraph (σ5_chk.G_heap twoSlotTG) (fun x => ¬ σ5_chk.witnesses x)).edges,
        e ∈ (inducedSubgraph (σ4_chk.G_heap twoSlotTG) (fun x => ¬ σ4_chk.witnesses x)).edges := by
      intro e he
      cases e with | mk src slot dst =>
      obtain ⟨he0, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
      obtain ⟨r, hr, hs_slot, hval, hdl⟩ := SafeState.mem_heapEdges_iff.mp he0
      dsimp only at hr hs_slot hval hdl hns hnd ⊢
      change (execWeakDowngrade σ4_chk 0 0 hfW_chk).heap src = some r at hr
      change dst ∈ (execWeakDowngrade σ4_chk 0 0 hfW_chk).liveIds at hdl
      change ¬ (execWeakDowngrade σ4_chk 0 0 hfW_chk).witnesses src at hns
      change ¬ (execWeakDowngrade σ4_chk 0 0 hfW_chk).witnesses dst at hnd
      rw [hσ5_chk_eq] at hr hdl hns hnd
      have he4 : ⟨src, slot, dst⟩ ∈ (σ4_chk.G_heap twoSlotTG).edges := by
        simp only [SafeState.updateObj] at hr
        by_cases h0 : src = 0
        · subst h0; simp only [ite_true, Option.map_eq_some_iff] at hr
          obtain ⟨r0, hr0, rfl⟩ := hr
          exact SafeState.mem_heapEdges_iff.mpr ⟨r0, hr0, hs_slot, hval, hdl⟩
        · simp only [h0, ite_false] at hr
          exact SafeState.mem_heapEdges_iff.mpr ⟨r, hr, hs_slot, hval, hdl⟩
      exact mem_inducedSubgraph_edges.mpr ⟨he4, hns, hnd⟩
    exact hwf4_chk.i5_dfvs v (hcyc.mono hsub)
  have hwf5_frc : WF twoSlotTG σ5_frc := by
    have hsw := theorem_1_arc_preservation hwf4_frc.toStructural
      (MutatorStep.weakDowngrade (o := 0) (cbFresh := 0)
        (by simp [SafeState.isArc, hσ4_frc_h0, emptyRec]) hfW_frc)
    apply hsw.toWF
    intro v hcyc
    have hsub : ∀ e ∈ (inducedSubgraph (σ5_frc.G_heap twoSlotTG) (fun x => ¬ σ5_frc.witnesses x)).edges,
        e ∈ (inducedSubgraph (σ4_frc.G_heap twoSlotTG) (fun x => ¬ σ4_frc.witnesses x)).edges := by
      intro e he
      cases e with | mk src slot dst =>
      obtain ⟨he0, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
      obtain ⟨r, hr, hs_slot, hval, hdl⟩ := SafeState.mem_heapEdges_iff.mp he0
      dsimp only at hr hs_slot hval hdl hns hnd ⊢
      change (execWeakDowngrade σ4_frc 0 0 hfW_frc).heap src = some r at hr
      change dst ∈ (execWeakDowngrade σ4_frc 0 0 hfW_frc).liveIds at hdl
      change ¬ (execWeakDowngrade σ4_frc 0 0 hfW_frc).witnesses src at hns
      change ¬ (execWeakDowngrade σ4_frc 0 0 hfW_frc).witnesses dst at hnd
      rw [hσ5_frc_eq] at hr hdl hns hnd
      have he4 : ⟨src, slot, dst⟩ ∈ (σ4_frc.G_heap twoSlotTG).edges := by
        simp only [SafeState.updateObj] at hr
        by_cases h0 : src = 0
        · subst h0; simp only [ite_true, Option.map_eq_some_iff] at hr
          obtain ⟨r0, hr0, rfl⟩ := hr
          exact SafeState.mem_heapEdges_iff.mpr ⟨r0, hr0, hs_slot, hval, hdl⟩
        · simp only [h0, ite_false] at hr
          exact SafeState.mem_heapEdges_iff.mpr ⟨r, hr, hs_slot, hval, hdl⟩
      exact mem_inducedSubgraph_edges.mpr ⟨he4, hns, hnd⟩
    exact hwf4_frc.i5_dfvs v (hcyc.mono hsub)
  have hflag4_chk : ∀ c wr x r, σ4_chk.weakCB c = some wr → wr.target = some x →
      σ4_chk.heap x = some r → r.hasWeak = true := by
    intro c wr x r hcb _ _
    have hc := (σ4_chk.weakCB_dom c).mp (by simp [hcb])
    rw [hσ4_chk_wIds] at hc; cases hc
  have heq5 : HeapWitnessEquiv twoSlotTG σ5_chk σ5_frc :=
    execWeakDowngrade_heapWitnessEquiv hwf4_chk hflag4_chk heq4 0 0 hfW_chk hfW_frc
  -- Step ③a: parallel write `a.g = b` (`0.1 = ptr 1`, `.barrier` on both)
  have hσ5_chk_live : σ5_chk.liveIds = σ_pre.liveIds := (congrArg SafeState.liveIds hσ5_chk_eq).trans hσ4_chk_live
  have hσ5_frc_live : σ5_frc.liveIds = σ_pre.liveIds := (congrArg SafeState.liveIds hσ5_frc_eq).trans hσ4_frc_live
  have hσ5_chk_roots : σ5_chk.roots = σ_pre.roots := (congrArg SafeState.roots hσ5_chk_eq).trans hσ4_chk_roots
  have hσ5_frc_roots : σ5_frc.roots = σ_pre.roots := (congrArg SafeState.roots hσ5_frc_eq).trans hσ4_frc_roots
  have hσ5_chk_sNew : σ5_chk.sNew = [] := (congrArg SafeState.sNew hσ5_chk_eq).trans hσ4_chk_sNew
  have hσ5_frc_sNew : σ5_frc.sNew = [] := (congrArg SafeState.sNew hσ5_frc_eq).trans hσ4_frc_sNew
  have hσ5_chk_sOld : σ5_chk.sOld = σ4_chk.sOld := by
    change (execWeakDowngrade σ4_chk 0 0 hfW_chk).sOld = _; rw [hσ5_chk_eq]; rfl
  have hσ5_frc_sOld : σ5_frc.sOld = σ4_frc.sOld := by
    change (execWeakDowngrade σ4_frc 0 0 hfW_frc).sOld = _; rw [hσ5_frc_eq]; rfl
  have hσ5_chk_wCB0 : σ5_chk.weakCB 0 = some ⟨some 0, 1⟩ := by
    change (execWeakDowngrade σ4_chk 0 0 hfW_chk).weakCB 0 = _; rw [hσ5_chk_eq]; simp
  have hσ5_frc_wCB0 : σ5_frc.weakCB 0 = some ⟨some 0, 1⟩ := by
    change (execWeakDowngrade σ4_frc 0 0 hfW_frc).weakCB 0 = _; rw [hσ5_frc_eq]; simp
  have hσ5_chk_h0 : σ5_chk.heap 0 =
      some { emptyRec with
        rc := 2, slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s,
        hasWeak := true, inWitness := false } := by
    change (execWeakDowngrade σ4_chk 0 0 hfW_chk).heap 0 = _; rw [hσ5_chk_eq]; simp [SafeState.updateObj, hσ4_chk_h0]
  have hσ5_chk_h1 : σ5_chk.heap 1 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    change (execWeakDowngrade σ4_chk 0 0 hfW_chk).heap 1 = _; rw [hσ5_chk_eq]; simp [SafeState.updateObj, hσ4_chk_h1]
  have hσ5_frc_h0 : σ5_frc.heap 0 =
      some { emptyRec with
        rc := 2, slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s,
        hasWeak := true, inWitness := true } := by
    change (execWeakDowngrade σ4_frc 0 0 hfW_frc).heap 0 = _; rw [hσ5_frc_eq]; simp [SafeState.updateObj, hσ4_frc_h0]
  have hσ5_frc_h1 : σ5_frc.heap 1 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    change (execWeakDowngrade σ4_frc 0 0 hfW_frc).heap 1 = _; rw [hσ5_frc_eq]; simp [SafeState.updateObj, hσ4_frc_h1]
  have hwf6_chk : WF twoSlotTG σ6_chk :=
    (storeCopy_barrier_preserves_wf hwf5_chk (u := 0) (s := 1) (y := Val.ptr 1)
      hσ5_chk_h0 (by decide) (fun v hv => by cases hv; rw [hσ5_chk_live]; exact (hpre_live_iff 1).mpr (by omega))
      (twoSlotTG_storeTypeCompat (by rw [hσ5_chk_h0]; rfl)
        (fun v hv => by cases hv; rw [hσ5_chk_h1]; rfl))
      (receiverExternalRootAnchor_of_direct_root (hσ5_chk_live.symm ▸ (hpre_live_iff 0).mpr (by omega))
        (by rw [hσ5_chk_roots, (hpre_heap_lt 0 (by omega)).2]; exact Nat.le_refl 1))
      (fun _ _ => by unfold SafeState.isCycObj; rw [hσ5_chk_h0]; exact twoSlotTG_mayCycle1)).1
  have hwf6_frc : WF twoSlotTG σ6_frc :=
    (storeCopy_barrier_preserves_wf hwf5_frc (u := 0) (s := 1) (y := Val.ptr 1)
      hσ5_frc_h0 (by decide) (fun v hv => by cases hv; rw [hσ5_frc_live]; exact (hpre_live_iff 1).mpr (by omega))
      (twoSlotTG_storeTypeCompat (by rw [hσ5_frc_h0]; rfl)
        (fun v hv => by cases hv; rw [hσ5_frc_h1]; rfl))
      (receiverExternalRootAnchor_of_direct_root (hσ5_frc_live.symm ▸ (hpre_live_iff 0).mpr (by omega))
        (by rw [hσ5_frc_roots, (hpre_heap_lt 0 (by omega)).2]; exact Nat.le_refl 1))
      (fun _ _ => by unfold SafeState.isCycObj; rw [hσ5_frc_h0]; exact twoSlotTG_mayCycle1)).1
  have hσ6_chk_eq : σ6_chk = ((σ5_chk.setRc 1 3).setSlot 0 1 (Val.ptr 1)).recordWitness 0 := by
    change execStoreCopy twoSlotTG σ5_chk 0 1 (Val.ptr 1) .barrier = _
    rw [execStoreCopy_null_slot hσ5_chk_h0 hσ5_chk_h1 rfl (by simp [hnull_empty1])]
    unfold micro5_witnessBarrier
    have hcyc0 : ((σ5_chk.setRc 1 3).setSlot 0 1 (Val.ptr 1)).isCycObj twoSlotTG 0 = true := by
      simp [SafeState.isCycObj, SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ5_chk_h0, emptyRec, twoSlotTG_mayCycle1]
    simp only [hcyc0, ite_true]
  have hσ6_frc_eq : σ6_frc = (σ5_frc.setRc 1 3).setSlot 0 1 (Val.ptr 1) := by
    change execStoreCopy twoSlotTG σ5_frc 0 1 (Val.ptr 1) .barrier = _
    rw [execStoreCopy_null_slot hσ5_frc_h0 hσ5_frc_h1 rfl (by simp [hnull_empty1])]
    unfold micro5_witnessBarrier
    have hcyc0 : ((σ5_frc.setRc 1 3).setSlot 0 1 (Val.ptr 1)).isCycObj twoSlotTG 0 = true := by
      simp [SafeState.isCycObj, SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ5_frc_h0, emptyRec, twoSlotTG_mayCycle1]
    simp only [hcyc0, ite_true]
    unfold SafeState.recordWitness
    have hin : 0 ∈ ((σ5_frc.setRc 1 3).setSlot 0 1 (Val.ptr 1)).sOld := by
      change 0 ∈ σ5_frc.sOld; rw [hσ5_frc_sOld]; exact (hσ4_frc_sOld_iff 0).mpr (Or.inl rfl)
    simp [hin]
  have hσ6_chk_notW0 : ¬ (0 ∈ ((σ5_chk.setRc 1 3).setSlot 0 1 (Val.ptr 1)).sNew ∨
      0 ∈ ((σ5_chk.setRc 1 3).setSlot 0 1 (Val.ptr 1)).sOld) := by
    change ¬ (0 ∈ σ5_chk.sNew ∨ 0 ∈ σ5_chk.sOld)
    rw [hσ5_chk_sNew, hσ5_chk_sOld]
    rintro (h1 | h2)
    · cases h1
    · have := (hσ4_chk_sOld_iff 0).mp h2; cases this
  have hσ6_chk_sNew : σ6_chk.sNew = [0] := by
    rw [hσ6_chk_eq, obs_rw_of_not_mem hσ6_chk_notW0]
    change 0 :: σ5_chk.sNew = [0]; rw [hσ5_chk_sNew]
  have hσ6_chk_sOld : σ6_chk.sOld = σ4_chk.sOld :=
    ((congrArg SafeState.sOld hσ6_chk_eq).trans (obs_rw_sOld _ _)).trans hσ5_chk_sOld
  have hσ6_frc_sNew : σ6_frc.sNew = [] := (congrArg SafeState.sNew hσ6_frc_eq).trans hσ5_frc_sNew
  have hσ6_frc_sOld : σ6_frc.sOld = σ4_frc.sOld := (congrArg SafeState.sOld hσ6_frc_eq).trans hσ5_frc_sOld
  have hσ6_chk_live : σ6_chk.liveIds = σ_pre.liveIds :=
    ((congrArg SafeState.liveIds hσ6_chk_eq).trans (obs_rw_liveIds _ _)).trans hσ5_chk_live
  have hσ6_frc_live : σ6_frc.liveIds = σ_pre.liveIds :=
    (congrArg SafeState.liveIds hσ6_frc_eq).trans hσ5_frc_live
  have hσ6_chk_wCB0 : σ6_chk.weakCB 0 = some ⟨some 0, 1⟩ :=
    ((congrArg (fun s => s.weakCB 0) hσ6_chk_eq).trans (congrFun (obs_rw_weakCB _ _) 0)).trans hσ5_chk_wCB0
  have hσ6_frc_wCB0 : σ6_frc.weakCB 0 = some ⟨some 0, 1⟩ :=
    (congrArg (fun s => s.weakCB 0) hσ6_frc_eq).trans hσ5_frc_wCB0
  -- Step ③b: `dropRoot 0` and `dropRoot 1` evaluate via `execDropRoot_rc_gt_one`!
  have hσ6_chk_h0 : σ6_chk.heap 0 =
      some { emptyRec with
        rc := 2,
        slots := fun s => if s = 1 then some (Val.ptr 1) else if s = 0 then some (Val.ptr 1) else emptyRec.slots s,
        hasWeak := true, inWitness := true } := by
    rw [hσ6_chk_eq, obs_rw_of_not_mem hσ6_chk_notW0]
    simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ5_chk_h0]
  have hσ6_chk_h1 : σ6_chk.heap 1 =
      some { emptyRec with rc := 3, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ6_chk_eq, obs_rw_heap_ne _ _ _ (by decide)]
    simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ5_chk_h1]
  have hσ6_frc_h0 : σ6_frc.heap 0 =
      some { emptyRec with
        rc := 2,
        slots := fun s => if s = 1 then some (Val.ptr 1) else if s = 0 then some (Val.ptr 1) else emptyRec.slots s,
        hasWeak := true, inWitness := true } := by
    rw [hσ6_frc_eq]; simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ5_frc_h0]
  have hσ6_frc_h1 : σ6_frc.heap 1 =
      some { emptyRec with rc := 3, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ6_frc_eq]; simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ5_frc_h1]
  have hσ7_chk_eq : σ7_chk = (σ6_chk.decRoot 0).setRc 0 1 := execDropRoot_rc_gt_one hσ6_chk_h0 rfl (by decide)
  have hσ7_frc_eq : σ7_frc = (σ6_frc.decRoot 0).setRc 0 1 := execDropRoot_rc_gt_one hσ6_frc_h0 rfl (by decide)
  have hσ7_chk_h1 : σ7_chk.heap 1 =
      some { emptyRec with rc := 3, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ7_chk_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hσ6_chk_h1]
  have hσ7_frc_h1 : σ7_frc.heap 1 =
      some { emptyRec with rc := 3, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ7_frc_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hσ6_frc_h1]
  have hσ8_chk_eq : σ8_chk = (σ7_chk.decRoot 1).setRc 1 2 := execDropRoot_rc_gt_one hσ7_chk_h1 rfl (by decide)
  have hσ8_frc_eq : σ8_frc = (σ7_frc.decRoot 1).setRc 1 2 := execDropRoot_rc_gt_one hσ7_frc_h1 rfl (by decide)
  -- `WF` for `σ8_chk` and `σ8_frc` (dropping roots leaves all slots and witness sets unchanged!)
  have hdrop_pres_wf : ∀ (σ : SafeState) (o : ObjId) (r : ObjRecord),
      WF twoSlotTG σ → σ.roots o ≥ 1 → σ.heap o = some r → r.immortal = false → r.rc > 1 →
      WF twoSlotTG (execDropRoot twoSlotTG σ o) := by
    intro σ o r hwf hrt hr himm hrc
    have hsw := theorem_1_arc_preservation hwf.toStructural (MutatorStep.dropRoot hrt)
    apply hsw.toWF
    have heq := execDropRoot_rc_gt_one (TG := twoSlotTG) hr himm hrc
    rw [heq]
    intro v hcyc
    have hsub : ∀ e ∈ (inducedSubgraph (((σ.decRoot o).setRc o (r.rc - 1)).G_heap twoSlotTG)
          (fun x => ¬ ((σ.decRoot o).setRc o (r.rc - 1)).witnesses x)).edges,
        e ∈ (inducedSubgraph (σ.G_heap twoSlotTG) (fun x => ¬ σ.witnesses x)).edges := by
      intro e he
      cases e with | mk src slot dst =>
      obtain ⟨he0, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
      obtain ⟨rs, hrs, hs_slot, hval, hdl⟩ := SafeState.mem_heapEdges_iff.mp he0
      dsimp only at hrs hs_slot hval hdl hns hnd ⊢
      simp only [SafeState.setRc, SafeState.updateObj, SafeState.decRoot] at hrs hdl
      have he_orig : ⟨src, slot, dst⟩ ∈ (σ.G_heap twoSlotTG).edges := by
        by_cases hso : src = o
        · subst hso; simp only [ite_true, Option.map_eq_some_iff] at hrs
          obtain ⟨r0, hr0, rfl⟩ := hrs
          exact SafeState.mem_heapEdges_iff.mpr ⟨r0, hr0, hs_slot, hval, hdl⟩
        · simp only [hso, ite_false] at hrs
          exact SafeState.mem_heapEdges_iff.mpr ⟨rs, hrs, hs_slot, hval, hdl⟩
      exact mem_inducedSubgraph_edges.mpr ⟨he_orig, hns, hnd⟩
    exact hwf.i5_dfvs v (hcyc.mono hsub)
  have hσ6_chk_rt : σ6_chk.roots = σ_pre.roots :=
    ((congrArg SafeState.roots hσ6_chk_eq).trans (obs_rw_roots _ _)).trans hσ5_chk_roots
  have hσ6_frc_rt : σ6_frc.roots = σ_pre.roots :=
    (congrArg SafeState.roots hσ6_frc_eq).trans hσ5_frc_roots
  have hσ7_chk_rt1 : σ7_chk.roots 1 = 1 := by
    have h1 := congrArg (fun s => s.roots 1) hσ7_chk_eq
    change σ7_chk.roots 1 = (σ6_chk.decRoot 0).roots 1 at h1
    rw [h1]; simp only [SafeState.decRoot, show (1 : Nat) ≠ 0 by decide, ite_false, hσ6_chk_rt]
    exact (hpre_heap_lt 1 (by omega)).2
  have hσ7_frc_rt1 : σ7_frc.roots 1 = 1 := by
    have h1 := congrArg (fun s => s.roots 1) hσ7_frc_eq
    change σ7_frc.roots 1 = (σ6_frc.decRoot 0).roots 1 at h1
    rw [h1]; simp only [SafeState.decRoot, show (1 : Nat) ≠ 0 by decide, ite_false, hσ6_frc_rt]
    exact (hpre_heap_lt 1 (by omega)).2
  have hwf7_chk : WF twoSlotTG σ7_chk :=
    hdrop_pres_wf σ6_chk 0 _ hwf6_chk (by rw [hσ6_chk_rt, (hpre_heap_lt 0 (by omega)).2]; exact Nat.le_refl 1) hσ6_chk_h0 rfl (by decide)
  have hwf8_chk : WF twoSlotTG σ8_chk :=
    hdrop_pres_wf σ7_chk 1 _ hwf7_chk (by rw [hσ7_chk_rt1]; exact Nat.le_refl 1) hσ7_chk_h1 rfl (by decide)
  have hwf7_frc : WF twoSlotTG σ7_frc :=
    hdrop_pres_wf σ6_frc 0 _ hwf6_frc (by rw [hσ6_frc_rt, (hpre_heap_lt 0 (by omega)).2]; exact Nat.le_refl 1) hσ6_frc_h0 rfl (by decide)
  have hwf8_frc : WF twoSlotTG σ8_frc :=
    hdrop_pres_wf σ7_frc 1 _ hwf7_frc (by rw [hσ7_frc_rt1]; exact Nat.le_refl 1) hσ7_frc_h1 rfl (by decide)
  have heq8 : HeapWitnessEquiv twoSlotTG σ8_chk σ8_frc :=
    execDropRoot_heapWitnessEquiv
      (execDropRoot_heapWitnessEquiv
        (execStoreCopy_heapWitnessEquiv heq5 0 1 (Val.ptr 1) .barrier .barrier) 0) 1
  -- Exact structural facts at `σ8_chk` and `σ8_frc` for `padBarrierStores_spec` (via fast `congrArg` chains!)
  have hσ8_chk_live : σ8_chk.liveIds = σ_pre.liveIds :=
    (congrArg SafeState.liveIds hσ8_chk_eq).trans ((congrArg SafeState.liveIds hσ7_chk_eq).trans hσ6_chk_live)
  have hσ8_frc_live : σ8_frc.liveIds = σ_pre.liveIds :=
    (congrArg SafeState.liveIds hσ8_frc_eq).trans ((congrArg SafeState.liveIds hσ7_frc_eq).trans hσ6_frc_live)
  have hσ8_chk_sNew : σ8_chk.sNew = [0] :=
    (congrArg SafeState.sNew hσ8_chk_eq).trans ((congrArg SafeState.sNew hσ7_chk_eq).trans hσ6_chk_sNew)
  have hσ8_frc_sNew : σ8_frc.sNew = [] :=
    (congrArg SafeState.sNew hσ8_frc_eq).trans ((congrArg SafeState.sNew hσ7_frc_eq).trans hσ6_frc_sNew)
  have hσ8_chk_sOld : σ8_chk.sOld = σ4_chk.sOld :=
    (congrArg SafeState.sOld hσ8_chk_eq).trans ((congrArg SafeState.sOld hσ7_chk_eq).trans hσ6_chk_sOld)
  have hσ8_frc_sOld : σ8_frc.sOld = σ4_frc.sOld :=
    (congrArg SafeState.sOld hσ8_frc_eq).trans ((congrArg SafeState.sOld hσ7_frc_eq).trans hσ6_frc_sOld)
  have hσ8_chk_sOld_iff : ∀ (o : Nat), o ∈ σ8_chk.sOld ↔ o = 1 := fun o => hσ8_chk_sOld ▸ hσ4_chk_sOld_iff o
  have hσ8_frc_sOld_iff : ∀ (o : Nat), o ∈ σ8_frc.sOld ↔ (o = 0 ∨ o = 1) := fun o => hσ8_frc_sOld ▸ hσ4_frc_sOld_iff o
  have hσ8_chk_wCB0 : σ8_chk.weakCB 0 = some ⟨some 0, 1⟩ :=
    (congrArg (fun s => s.weakCB 0) hσ8_chk_eq).trans ((congrArg (fun s => s.weakCB 0) hσ7_chk_eq).trans hσ6_chk_wCB0)
  have hσ8_frc_wCB0 : σ8_frc.weakCB 0 = some ⟨some 0, 1⟩ :=
    (congrArg (fun s => s.weakCB 0) hσ8_frc_eq).trans ((congrArg (fun s => s.weakCB 0) hσ7_frc_eq).trans hσ6_frc_wCB0)
  have hσ8_chk_rt : ∀ (o : Nat), σ8_chk.roots o = if o < 2 then 0 else σ_pre.roots o := by
    intro o
    have h8 := congrArg (fun s => s.roots o) hσ8_chk_eq
    have h7 := congrArg (fun s => s.roots o) hσ7_chk_eq
    change σ8_chk.roots o = (σ7_chk.decRoot 1).roots o at h8
    change σ7_chk.roots o = (σ6_chk.decRoot 0).roots o at h7
    rw [h8]; unfold SafeState.decRoot; dsimp only
    by_cases h1 : o = 1
    · subst h1; simp [hσ7_chk_rt1]
    · simp only [h1, ite_false]; rw [h7]; unfold SafeState.decRoot; dsimp only; rw [hσ6_chk_rt]
      by_cases h0 : o = 0
      · subst h0; simp [(hpre_heap_lt 0 (by omega)).2]
      · simp [h0, show ¬ (o < 2) by omega]
  have hσ8_frc_rt : ∀ (o : Nat), σ8_frc.roots o = if o < 2 then 0 else σ_pre.roots o := by
    intro o
    have h8 := congrArg (fun s => s.roots o) hσ8_frc_eq
    have h7 := congrArg (fun s => s.roots o) hσ7_frc_eq
    change σ8_frc.roots o = (σ7_frc.decRoot 1).roots o at h8
    change σ7_frc.roots o = (σ6_frc.decRoot 0).roots o at h7
    rw [h8]; unfold SafeState.decRoot; dsimp only
    by_cases h1 : o = 1
    · subst h1; simp [hσ7_frc_rt1]
    · simp only [h1, ite_false]; rw [h7]; unfold SafeState.decRoot; dsimp only; rw [hσ6_frc_rt]
      by_cases h0 : o = 0
      · subst h0; simp [(hpre_heap_lt 0 (by omega)).2]
      · simp [h0, show ¬ (o < 2) by omega]
  have hσ8_chk_hge2 : ∀ (o : Nat), 2 ≤ o → o < N + 2 → σ8_chk.heap o = some emptyRec := by
    intro o h1 h2
    have hne0 : o ≠ 0 := by omega
    have hne1 : o ≠ 1 := by omega
    have h5o : σ5_chk.heap o = some emptyRec := by
      change (execWeakDowngrade σ4_chk 0 0 hfW_chk).heap o = _
      rw [hσ5_chk_eq]; simp [SafeState.updateObj, hne0, hσ4_chk_hge2 o h1 h2]
    have h6o : σ6_chk.heap o = some emptyRec := by
      rw [hσ6_chk_eq, obs_rw_heap_ne _ _ _ hne0]
      simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hne0, hne1, h5o]
    have h7o : σ7_chk.heap o = some emptyRec := by
      rw [hσ7_chk_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hne0, h6o]
    rw [hσ8_chk_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hne1, h7o]
  have hσ8_frc_hge2 : ∀ (o : Nat), 2 ≤ o → o < N + 2 → σ8_frc.heap o = some emptyRec := by
    intro o h1 h2
    have hne0 : o ≠ 0 := by omega
    have hne1 : o ≠ 1 := by omega
    have h5o : σ5_frc.heap o = some emptyRec := by
      change (execWeakDowngrade σ4_frc 0 0 hfW_frc).heap o = _
      rw [hσ5_frc_eq]; simp [SafeState.updateObj, hne0, hσ4_frc_hge2 o h1 h2]
    have h6o : σ6_frc.heap o = some emptyRec := by
      rw [hσ6_frc_eq]; simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hne0, hne1, h5o]
    have h7o : σ7_frc.heap o = some emptyRec := by
      rw [hσ7_frc_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hne0, h6o]
    rw [hσ8_frc_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hne1, h7o]
  have hσ8_chk_h0 : σ8_chk.heap 0 =
      some { emptyRec with
        rc := 1,
        slots := fun s => if s = 1 then some (Val.ptr 1) else if s = 0 then some (Val.ptr 1) else emptyRec.slots s,
        hasWeak := true, inWitness := true } := by
    rw [hσ8_chk_eq, hσ7_chk_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hσ6_chk_h0]
  have hσ8_chk_h1 : σ8_chk.heap 1 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ8_chk_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hσ7_chk_h1]
  have hσ8_frc_h0 : σ8_frc.heap 0 =
      some { emptyRec with
        rc := 1,
        slots := fun s => if s = 1 then some (Val.ptr 1) else if s = 0 then some (Val.ptr 1) else emptyRec.slots s,
        hasWeak := true, inWitness := true } := by
    rw [hσ8_frc_eq, hσ7_frc_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hσ6_frc_h0]
  have hσ8_frc_h1 : σ8_frc.heap 1 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ8_frc_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hσ7_frc_h1]
  have hσ8_edges_dst2 : ∀ (σ : SafeState),
      σ.liveIds = σ_pre.liveIds →
      (∀ (o : Nat), 2 ≤ o → o < N + 2 → σ.heap o = some emptyRec) →
      ∀ e ∈ (σ.G_heap twoSlotTG).edges, (e.dst : Nat) < 2 → (e.src : Nat) < 2 := by
    intro σ hlive hge2 e he _
    by_cases hlt2 : (e.src : Nat) < 2
    · exact hlt2
    · obtain ⟨r, hr, _, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he
      have hlt : (e.src : Nat) < N + 2 := (hpre_live_iff e.src).mp (hlive ▸ (σ.heap_dom e.src).mp (by simp [hr]))
      rw [hge2 e.src (Nat.le_of_not_lt hlt2) hlt] at hr; cases hr
      simp [emptyRec] at hval
  -- Step ③b: Apply `padBarrierStores_spec` to BOTH checked and forced (`k = N - 1`, `start = 3`)!
  have hpad_chk := padBarrierStores_spec k 3 σ8_chk (by omega) hwf8_chk
    (fun o ho _ => by
      have hlt := (hpre_live_iff o).mp (hσ8_chk_live ▸ ho)
      by_cases h0 : o = 0
      · subst h0; exact ⟨_, hσ8_chk_h0, rfl, rfl⟩
      · by_cases h1 : o = 1
        · subst h1; exact ⟨_, hσ8_chk_h1, rfl, rfl⟩
        · exact ⟨emptyRec, hσ8_chk_hge2 o (by omega) hlt, rfl, rfl⟩)
    (hσ8_chk_live.symm ▸ (hpre_live_iff 2).mpr (by omega))
    (fun o h1 h2 => ⟨by rw [hσ8_chk_rt o]; simp [show ¬ (o < 2) by omega, (hpre_heap_lt o (by omega)).2],
      hσ8_chk_hge2 o (by omega) (by omega)⟩)
    (fun o h1 _ => ⟨by rw [hσ8_chk_sNew]; simp; omega, fun hm => by have := (hσ8_chk_sOld_iff o).mp hm; omega⟩)
    (fun o ho => by rw [hσ8_chk_rt o]; simp [ho])
    (fun o ho hmem => by
      rw [hσ8_chk_rt o]; simp [show ¬ (o < 2) by omega]
      exact (hpre_heap_lt o ((hpre_live_iff o).mp (hσ8_chk_live ▸ hmem))).2)
    (hσ8_edges_dst2 σ8_chk hσ8_chk_live hσ8_chk_hge2)
  have hpad_frc := padBarrierStores_spec k 3 σ8_frc (by omega) hwf8_frc
    (fun o ho _ => by
      have hlt := (hpre_live_iff o).mp (hσ8_frc_live ▸ ho)
      by_cases h0 : o = 0
      · subst h0; exact ⟨_, hσ8_frc_h0, rfl, rfl⟩
      · by_cases h1 : o = 1
        · subst h1; exact ⟨_, hσ8_frc_h1, rfl, rfl⟩
        · exact ⟨emptyRec, hσ8_frc_hge2 o (by omega) hlt, rfl, rfl⟩)
    (hσ8_frc_live.symm ▸ (hpre_live_iff 2).mpr (by omega))
    (fun o h1 h2 => ⟨by rw [hσ8_frc_rt o]; simp [show ¬ (o < 2) by omega, (hpre_heap_lt o (by omega)).2],
      hσ8_frc_hge2 o (by omega) (by omega)⟩)
    (fun o h1 _ => ⟨by rw [hσ8_frc_sNew]; simp, fun hm => by rcases (hσ8_frc_sOld_iff o).mp hm with rfl | rfl <;> omega⟩)
    (fun o ho => by rw [hσ8_frc_rt o]; simp [ho])
    (fun o ho hmem => by
      rw [hσ8_frc_rt o]; simp [show ¬ (o < 2) by omega]
      exact (hpre_heap_lt o ((hpre_live_iff o).mp (hσ8_frc_live ▸ hmem))).2)
    (hσ8_edges_dst2 σ8_frc hσ8_frc_live hσ8_frc_hge2)
  obtain ⟨hwf_pc, hlive_pc, hrt_pc, _, hwC_pc, _, hsNlen_pc, hsNsub_pc, hlt2_pc, hedst_pc, hel2_pc⟩ := hpad_chk
  obtain ⟨hwf_pf, hlive_pf, hrt_pf, _, hwC_pf, _, hsNlen_pf, _, _, _, _⟩ := hpad_frc
  -- `HeapWitnessEquiv` across `padBarrierStores` (identical sequence of barrier stores on both sides!)
  have hpad_heq : ∀ (m s : Nat) {sa sb : SafeState}, HeapWitnessEquiv twoSlotTG sa sb →
      HeapWitnessEquiv twoSlotTG (padBarrierStores twoSlotTG 2 s m sa) (padBarrierStores twoSlotTG 2 s m sb) := by
    intro m; induction m with
    | zero => intro _ _ _ h; exact h
    | succ m ih =>
      intro s sa sb h
      exact ih (s + 1) (execStoreCopy_heapWitnessEquiv h s 0 (Val.ptr 2) .barrier .barrier)
  have heq_pad : HeapWitnessEquiv twoSlotTG σ_pad_chk σ_pad_frc := hpad_heq k 3 heq8
  have hsN_chk_N : σ_pad_chk.sNew.length = N := by
    rw [hsNlen_pc, hσ8_chk_sNew]; simp [k]; omega
  have hsN_frc_Nm1 : σ_pad_frc.sNew.length = N - 1 := by
    rw [hsNlen_pf, hσ8_frc_sNew]; simp [k]
  have htrig_chk : σ_pad_chk.sNew.length ≥ N := by omega
  have htrig_frc : ¬ (σ_pad_frc.sNew.length ≥ N) := by omega
  -- Step ④ on Checked (`MinorGC_U` triggers, reclaiming `0` and `1` and invalidating `weakCB 0`!):
  have hauto_chk_eq : σ_auto_chk = (minorGC twoSlotTG U σ_pad_chk).1 := by simp [σ_auto_chk, htrig_chk]
  have hauto_frc_eq : σ_auto_frc = σ_pad_frc := by simp [σ_auto_frc, htrig_frc]
  have hround_chk := theorem_2_collectRound_sound U hwf_pc false (fun _ => False)
  have h0_in_sNew : (0 : ObjId) ∈ σ_pad_chk.sNew := hsNsub_pc 0 (by rw [hσ8_chk_sNew]; simp)
  have h0_cyc : σ_pad_chk.isCycObj twoSlotTG 0 = true := by
    unfold SafeState.isCycObj; rw [hlt2_pc 0 (by decide), hσ8_chk_h0]; exact twoSlotTG_mayCycle1
  have h1_cyc : σ_pad_chk.isCycObj twoSlotTG 1 = true := by
    unfold SafeState.isCycObj; rw [hlt2_pc 1 (by decide), hσ8_chk_h1]; exact twoSlotTG_mayCycle1
  have h0_M : markGrayM twoSlotTG σ_pad_chk (roundSeeds twoSlotTG σ_pad_chk false (fun _ => False)) 0 :=
    ⟨0, Or.inl h0_in_sNew, h0_cyc, Reach.refl 0⟩
  have he01_pad : ⟨0, 0, 1⟩ ∈ (σ_pad_chk.G_heap twoSlotTG).edges :=
    hel2_pc ⟨0, 0, 1⟩
      (SafeState.mem_heapEdges_iff.mpr ⟨_, hσ8_chk_h0, hslot0_mem, by simp, hσ8_chk_live.symm ▸ (hpre_live_iff 1).mpr (by omega)⟩)
      (by decide)
  have h1_M : markGrayM twoSlotTG σ_pad_chk (roundSeeds twoSlotTG σ_pad_chk false (fun _ => False)) 1 :=
    lemma_2_5_M_out_closed h0_M ⟨⟨0, 0, 1⟩, he01_pad, rfl, rfl⟩ h1_cyc
  letI dM_pc : DecidablePred (markGrayM twoSlotTG σ_pad_chk (roundSeeds twoSlotTG σ_pad_chk false (fun _ => False))) := decPred _
  have hno_D_lt2 : ∀ (v : Nat), v < 2 → ¬ rescueD twoSlotTG σ_pad_chk
      (markGrayM twoSlotTG σ_pad_chk (roundSeeds twoSlotTG σ_pad_chk false (fun _ => False))) v := by
    intro v hv ⟨d, ⟨hdM, hd_tr⟩, hreach⟩
    -- Walk backwards along `hreach`: every edge into `< 2` has source `< 2`, so `d < 2`!
    have hback : ∀ (a b : Nat), Reach (inducedSubgraph (σ_pad_chk.G_cyc twoSlotTG)
        (markGrayM twoSlotTG σ_pad_chk (roundSeeds twoSlotTG σ_pad_chk false (fun _ => False)))) a b →
        b < 2 → a < 2 := by
      intro a b hr
      induction hr with
      | refl => exact id
      | step hadj _ ih =>
        intro hb
        have hmid := ih hb
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        have he_heap : e ∈ (σ_pad_chk.G_heap twoSlotTG).edges :=
          (mem_G_cyc_edges_iff.mp (mem_inducedSubgraph_edges.mp he).1).1
        rw [← hsrc]; exact hedst_pc e he_heap (hdst ▸ hmid)
    have hd_lt2 : (d : Nat) < 2 := hback d v hreach hv
    rw [lemma_2_5_trialRc_exact hwf_pc hdM] at hd_tr
    have hrt_d0 : σ_pad_chk.roots d = 0 := by rw [hrt_pc, hσ8_chk_rt d]; simp [hd_lt2]
    have hno_ext : inDegIn (σ_pad_chk.G_heap twoSlotTG)
        (fun u => ¬ markGrayM twoSlotTG σ_pad_chk (roundSeeds twoSlotTG σ_pad_chk false (fun _ => False)) u) d = 0 := by
      unfold inDegIn
      have hnil : (σ_pad_chk.G_heap twoSlotTG).edges.filter (fun e => decide
          (¬ markGrayM twoSlotTG σ_pad_chk (roundSeeds twoSlotTG σ_pad_chk false (fun _ => False)) e.src ∧ e.dst = d)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        simp only [decide_eq_true_eq, not_and]
        intro hnotM hdst
        have hsrc_lt2 : (e.src : Nat) < 2 := hedst_pc e he (hdst ▸ hd_lt2)
        cases hs : e.src with
        | zero => exact hnotM (hs ▸ h0_M)
        | succ n =>
          cases n with
          | zero => exact hnotM (hs ▸ h1_M)
          | succ m =>
            rw [hs] at hsrc_lt2
            exact Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))) hsrc_lt2
      rw [hnil]; rfl
    rw [hrt_d0, hno_ext] at hd_tr
    exact Nat.lt_irrefl 0 hd_tr
  have h0_dead : 0 ∉ σ_auto_chk.liveIds := by
    rw [hauto_chk_eq]
    exact hround_chk.gamma_freed 0 ⟨h0_M, hno_D_lt2 0 (by decide)⟩
  have h1_dead : 1 ∉ σ_auto_chk.liveIds := by
    rw [hauto_chk_eq]
    exact hround_chk.gamma_freed 1 ⟨h1_M, hno_D_lt2 1 (by decide)⟩
  have hcb_chk_none : σ_auto_chk.weakCB 0 = some ⟨none, 1⟩ := by
    rw [hauto_chk_eq]
    change (collectRound twoSlotTG U σ_pad_chk false (fun _ => False)).1.weakCB 0 = _
    rw [hround_chk.weakCB_spec 0, hwC_pc, hσ8_chk_wCB0]
    have h0d : 0 ∉ (collectRound twoSlotTG U σ_pad_chk false (fun _ => False)).1.liveIds :=
      hround_chk.gamma_freed 0 ⟨h0_M, hno_D_lt2 0 (by decide)⟩
    change some (if 0 ∈ (collectRound twoSlotTG U σ_pad_chk false (fun _ => False)).1.liveIds then _ else _) = _
    exact congrArg some (ite_eq_right_iff.mpr fun hm => absurd hm h0d)
  have hcb_frc_some : σ_auto_frc.weakCB 0 = some ⟨some 0, 1⟩ := by
    rw [hauto_frc_eq, hwC_pf, hσ8_frc_wCB0]
  have hupg_chk : stepWeakUpgradeVal σ_auto_chk 0 = .null := by simp [stepWeakUpgradeVal, hcb_chk_none]
  have hupg_frc : stepWeakUpgradeVal σ_auto_frc 0 = .ptr 0 := by simp [stepWeakUpgradeVal, hcb_frc_some]
  refine ⟨hwf_pc, hwf_pf, heq_pad,
    by rw [hlive_pc, hσ8_chk_live, hpre_len],
    by rw [hlive_pf, hσ8_frc_live, hpre_len],
    hsN_chk_N, hsN_frc_Nm1,
    htrig_chk, htrig_frc,
    h0_dead, h1_dead, hcb_chk_none, hupg_chk, by rw [hupg_chk]; rfl,
    by change 0 ∈ σ_auto_frc.liveIds; rw [hauto_frc_eq, hlive_pf, hσ8_frc_live]; exact (hpre_live_iff 0).mpr (by omega),
    by change 1 ∈ σ_auto_frc.liveIds; rw [hauto_frc_eq, hlive_pf, hσ8_frc_live]; exact (hpre_live_iff 1).mpr (by omega),
    hcb_frc_some, hupg_frc, by rw [hupg_frc]; rfl⟩

/-- **Exact Talqor Runtime Threshold Specialization (`N = 4096 = SSCC_MIN_THRESHOLD`, `L = 4098`)**:
    Instantiates `theorem_2A_twoObj_auto_minor_padding_divergence` at `N = 4096`, proving that with
    `4095` distinct-receiver padding writes after Step ③ (zero further allocations, `L = 4098` live
    cycle-capable objects), Talqor's exact automatic `MinorGC` threshold
    `ssccMinorThreshold 4098 = max 4096 (4098 / 2) = 4096` triggers ONLY on the checked run
    (`|S_new| = 4096 ≥ 4096`, `weak_upgrade(w) != null` returns **`false`**) and NOT on the forced
    run (`|S_new| = 4095 < 4096`, `weak_upgrade(w) != null` returns **`true`**)! -/
theorem theorem_2A_twoObj_auto_minor_padding_4096 (U : SurvivorOperator twoSlotTG) :
    ssccMinorThreshold 4098 = 4096 ∧
    4096 ≥ ssccMinorThreshold 4098 ∧
    ¬ (4095 ≥ ssccMinorThreshold 4098) ∧
    (∃ (σ_pad_chk σ_pad_frc σ_auto_chk σ_auto_frc : SafeState),
      WF twoSlotTG σ_pad_chk ∧ WF twoSlotTG σ_pad_frc ∧
      HeapWitnessEquiv twoSlotTG σ_pad_chk σ_pad_frc ∧
      σ_pad_chk.liveIds.length = 4098 ∧
      σ_pad_frc.liveIds.length = 4098 ∧
      σ_pad_chk.sNew.length = 4096 ∧
      σ_pad_frc.sNew.length = 4095 ∧
      σ_auto_chk = (if σ_pad_chk.sNew.length ≥ ssccMinorThreshold σ_pad_chk.liveIds.length
        then (minorGC twoSlotTG U σ_pad_chk).1 else σ_pad_chk) ∧
      σ_auto_frc = (if σ_pad_frc.sNew.length ≥ ssccMinorThreshold σ_pad_frc.liveIds.length
        then (minorGC twoSlotTG U σ_pad_frc).1 else σ_pad_frc) ∧
      (stepWeakUpgradeVal σ_auto_chk 0 != .null) = false ∧
      (stepWeakUpgradeVal σ_auto_frc 0 != .null) = true) := by
  have hthr : ssccMinorThreshold 4098 = 4096 := by decide
  refine ⟨hthr, by omega, by omega, ?_⟩
  obtain ⟨hfW_chk, hfW_frc, hmain⟩ := theorem_2A_twoObj_auto_minor_padding_divergence 4096 (by omega) U
  obtain ⟨hwf_pc, hwf_pf, heq_pad, hL_c, hL_f, hN_c, hN_f, _, _, _, _, _, _, hfalse, _, _, _, _, htrue⟩ := hmain
  refine ⟨_, _, _, _, hwf_pc, hwf_pf, heq_pad, hL_c, hL_f, hN_c, hN_f, ?_, ?_, hfalse, htrue⟩
  · simp [hL_c, hthr]
  · simp [hL_f, hthr]

/-! ### 10.5 `allSurvivorOp` (`U_all`) & Tightness Regression Theorems -/

/-- All-survivor witness operator `U_all`: retains every vertex in the rescued black set `D`.
    Admissible (`SurvivorOperator`) because removing all of `D` from `G_heap[D]` leaves an
    induced subgraph with zero edges, which is trivially acyclic (`IsDFVS`). -/
def allSurvivorOp (TG : TypeGraph) : SurvivorOperator TG where
  select := fun _ _ D _ v => D v
  subset_D := fun _ _ _ _ _ _ _ h => h
  dfvs_D := by
    intro σ W0 D S_old1 dD dSel _ _ _ v hcyc
    cases hcyc with
    | single hadj =>
      obtain ⟨e, he, _, _⟩ := hadj
      obtain ⟨he0, hns, _⟩ := mem_inducedSubgraph_edges.mp he
      exact hns ((@mem_inducedSubgraph_edges _ _ _ _ (σ.G_heap TG) D dD e).mp he0).2.1
    | step hadj _ =>
      obtain ⟨e, he, _, _⟩ := hadj
      obtain ⟨he0, hns, _⟩ := mem_inducedSubgraph_edges.mp he
      exact hns ((@mem_inducedSubgraph_edges _ _ _ _ (σ.G_heap TG) D dD e).mp he0).2.1

private def twoObjHeap4_all_chk : SafeState :=
  phase2bState twoObjHeap3_chk true (fun v => v = 0 ∨ v = 1)

private theorem twoObjHeap4_all_chk_isArc0 : twoObjHeap4_all_chk.isArc 0 = true := by decide
private theorem twoObjHeap4_all_chk_freshW0 : (0 : WeakId) ∉ twoObjHeap4_all_chk.weakIds := by decide

private def twoObjHeap5_all_chk : SafeState :=
  (execWeakDowngradeCore twoObjHeap4_all_chk 0 0 twoObjHeap4_all_chk_freshW0 (some 1) (fun _ => none) 0).1
private def twoObjHeap6_all_chk : SafeState := execStoreCopy twoSlotTG twoObjHeap5_all_chk 0 1 (Val.ptr 1) .barrier
private def twoObjHeap7_all_chk : SafeState := execDropRoot twoSlotTG twoObjHeap6_all_chk 0
private def twoObjHeap8_all_chk : SafeState := execDropRoot twoSlotTG twoObjHeap7_all_chk 1

private theorem twoObjHeap3_allSurvivorOp_majorGC :
    (majorGC twoSlotTG (allSurvivorOp twoSlotTG) twoObjHeap3_chk).1 = twoObjHeap4_all_chk ∧
    (majorGC twoSlotTG (allSurvivorOp twoSlotTG) twoObjHeap3_frc).1 = twoObjHeap4_frc := by
  obtain ⟨hwf3_chk, hwf3_frc, _, _⟩ := twoObjHeap3_wf_and_majorGC
  have h3_chk_Gcyc : (twoObjHeap3_chk.G_cyc twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩] := by decide
  have h3_frc_Gcyc : (twoObjHeap3_frc.G_cyc twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩] := by decide
  have h3_chk_sNew : twoObjHeap3_chk.sNew = [1] := by decide
  have h3_chk_sOld : twoObjHeap3_chk.sOld = [] := by decide
  have h3_frc_sNew : twoObjHeap3_frc.sNew = [1, 0] := by decide
  have h3_frc_sOld : twoObjHeap3_frc.sOld = [] := by decide
  -- Checked side under `allSurvivorOp`
  have hM_chk : ∀ v, markGrayM twoSlotTG twoObjHeap3_chk
      (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False)) v ↔ (v = 0 ∨ v = 1) := by
    intro v; constructor
    · rintro ⟨s, hs, _, hreach⟩
      have hs1 : s = 1 := by
        rcases hs with (hsn | hso) | ⟨hF, _⟩
        · rw [h3_chk_sNew] at hsn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsn; exact hsn
        · rw [h3_chk_sOld] at hso; cases hso
        · cases hF
      have hwalk : ∀ a b, Reach (twoObjHeap3_chk.G_cyc twoSlotTG) a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
        intro a b hr; induction hr with
        | refl => exact id
        | step hadj _ ih =>
          intro _; obtain ⟨e, he, _, hd⟩ := hadj; rw [h3_chk_Gcyc] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> apply ih <;> simp [hd.symm]
      exact hwalk s v hreach (Or.inr hs1)
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inl (Or.inl (by rw [h3_chk_sNew]; decide)), by decide,
          Reach.single ⟨⟨1, 0, 0⟩, by rw [h3_chk_Gcyc]; decide, rfl, rfl⟩⟩
      · exact ⟨1, Or.inl (Or.inl (by rw [h3_chk_sNew]; decide)), by decide, Reach.refl 1⟩
  letI dM_chk : DecidablePred (markGrayM twoSlotTG twoObjHeap3_chk
      (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))) := decPred _
  have hD_chk : ∀ v, rescueD twoSlotTG twoObjHeap3_chk
      (markGrayM twoSlotTG twoObjHeap3_chk (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))) v ↔
      (v = 0 ∨ v = 1) := by
    intro v; constructor
    · intro hD; exact (hM_chk v).mp (rescueD_subset_M hD)
    · rintro (rfl | rfl)
      · have htr : trialRc twoSlotTG twoObjHeap3_chk
            (markGrayM twoSlotTG twoObjHeap3_chk (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))) 0 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_chk ((hM_chk 0).mpr (Or.inl rfl))]
          have : twoObjHeap3_chk.roots 0 = 1 := by decide
          omega
        exact rescueD0_subset_rescueD ⟨(hM_chk 0).mpr (Or.inl rfl), htr⟩
      · have htr : trialRc twoSlotTG twoObjHeap3_chk
            (markGrayM twoSlotTG twoObjHeap3_chk (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))) 1 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_chk ((hM_chk 1).mpr (Or.inr rfl))]
          have : twoObjHeap3_chk.roots 1 = 1 := by decide
          omega
        exact rescueD0_subset_rescueD ⟨(hM_chk 1).mpr (Or.inr rfl), htr⟩
  have hG_chk_emp : ∀ v ∈ twoObjHeap3_chk.liveIds, ¬ whiteGamma twoSlotTG twoObjHeap3_chk
      (markGrayM twoSlotTG twoObjHeap3_chk (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))) v :=
    fun v _ ⟨hM, hnotD⟩ => hnotD ((hD_chk v).mpr ((hM_chk v).mp hM))
  have hS_chk_iff : ∀ v,
      ((roundSOld1 twoObjHeap3_chk true v ∧ ¬ rescueD twoSlotTG twoObjHeap3_chk
          (markGrayM twoSlotTG twoObjHeap3_chk (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))) v) ∨
        (allSurvivorOp twoSlotTG).select twoObjHeap3_chk (roundW0 twoObjHeap3_chk true)
          (rescueD twoSlotTG twoObjHeap3_chk (markGrayM twoSlotTG twoObjHeap3_chk
            (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))))
          (roundSOld1 twoObjHeap3_chk true) v) ↔ (v = 0 ∨ v = 1) := by
    intro v
    simp only [roundSOld1, ite_true, false_and, false_or, allSurvivorOp]
    exact hD_chk v
  have hr4_chk : collectRound twoSlotTG (allSurvivorOp twoSlotTG) twoObjHeap3_chk true (fun _ => False) =
      (twoObjHeap4_all_chk, 0, []) :=
    obs_collectRound_eval_zero (allSurvivorOp twoSlotTG) true (fun _ => False) (fun v => v = 0 ∨ v = 1)
      ⟨1, by decide, Or.inl (Or.inl (by rw [h3_chk_sNew]; decide))⟩ hG_chk_emp hS_chk_iff
  have hmaj_chk : (majorGC twoSlotTG (allSurvivorOp twoSlotTG) twoObjHeap3_chk).1 = twoObjHeap4_all_chk := by
    have hlen : twoObjHeap3_chk.liveIds.length + 1 = 3 := by decide
    change (majorGCFuel twoSlotTG (allSurvivorOp twoSlotTG) (twoObjHeap3_chk.liveIds.length + 1) twoObjHeap3_chk).1 = _
    rw [hlen]; unfold majorGCFuel
    simp only [show ¬ (twoObjHeap3_chk.sNew = [] ∧ twoObjHeap3_chk.sOld = []) by simp [h3_chk_sNew],
      ite_false, hr4_chk, ite_true]
  -- Forced side under `allSurvivorOp`
  have hM_frc : ∀ v, markGrayM twoSlotTG twoObjHeap3_frc
      (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False)) v ↔ (v = 0 ∨ v = 1) := by
    intro v; constructor
    · rintro ⟨s, hs, _, hreach⟩
      have hs01 : s = 0 ∨ s = 1 := by
        rcases hs with (hsn | hso) | ⟨hF, _⟩
        · rw [h3_frc_sNew] at hsn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsn
          exact hsn.elim Or.inr Or.inl
        · rw [h3_frc_sOld] at hso; cases hso
        · cases hF
      have hwalk : ∀ a b, Reach (twoObjHeap3_frc.G_cyc twoSlotTG) a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
        intro a b hr; induction hr with
        | refl => exact id
        | step hadj _ ih =>
          intro _; obtain ⟨e, he, _, hd⟩ := hadj; rw [h3_frc_Gcyc] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> apply ih <;> simp [hd.symm]
      exact hwalk s v hreach hs01
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl (Or.inl (by rw [h3_frc_sNew]; decide)), by decide, Reach.refl 0⟩
      · exact ⟨1, Or.inl (Or.inl (by rw [h3_frc_sNew]; decide)), by decide, Reach.refl 1⟩
  letI dM_frc : DecidablePred (markGrayM twoSlotTG twoObjHeap3_frc
      (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))) := decPred _
  have hD_frc : ∀ v, rescueD twoSlotTG twoObjHeap3_frc
      (markGrayM twoSlotTG twoObjHeap3_frc (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))) v ↔
      (v = 0 ∨ v = 1) := by
    intro v; constructor
    · intro hD; exact (hM_frc v).mp (rescueD_subset_M hD)
    · rintro (rfl | rfl)
      · have htr : trialRc twoSlotTG twoObjHeap3_frc
            (markGrayM twoSlotTG twoObjHeap3_frc (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))) 0 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_frc ((hM_frc 0).mpr (Or.inl rfl))]
          have : twoObjHeap3_frc.roots 0 = 1 := by decide
          omega
        exact rescueD0_subset_rescueD ⟨(hM_frc 0).mpr (Or.inl rfl), htr⟩
      · have htr : trialRc twoSlotTG twoObjHeap3_frc
            (markGrayM twoSlotTG twoObjHeap3_frc (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))) 1 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_frc ((hM_frc 1).mpr (Or.inr rfl))]
          have : twoObjHeap3_frc.roots 1 = 1 := by decide
          omega
        exact rescueD0_subset_rescueD ⟨(hM_frc 1).mpr (Or.inr rfl), htr⟩
  have hG_frc_emp : ∀ v ∈ twoObjHeap3_frc.liveIds, ¬ whiteGamma twoSlotTG twoObjHeap3_frc
      (markGrayM twoSlotTG twoObjHeap3_frc (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))) v :=
    fun v _ ⟨hM, hnotD⟩ => hnotD ((hD_frc v).mpr ((hM_frc v).mp hM))
  have hS_frc_iff : ∀ v,
      ((roundSOld1 twoObjHeap3_frc true v ∧ ¬ rescueD twoSlotTG twoObjHeap3_frc
          (markGrayM twoSlotTG twoObjHeap3_frc (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))) v) ∨
        (allSurvivorOp twoSlotTG).select twoObjHeap3_frc (roundW0 twoObjHeap3_frc true)
          (rescueD twoSlotTG twoObjHeap3_frc (markGrayM twoSlotTG twoObjHeap3_frc
            (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))))
          (roundSOld1 twoObjHeap3_frc true) v) ↔ (v = 0 ∨ v = 1) := by
    intro v
    simp only [roundSOld1, ite_true, false_and, false_or, allSurvivorOp]
    exact hD_frc v
  have hr4_frc : collectRound twoSlotTG (allSurvivorOp twoSlotTG) twoObjHeap3_frc true (fun _ => False) =
      (twoObjHeap4_frc, 0, []) :=
    obs_collectRound_eval_zero (allSurvivorOp twoSlotTG) true (fun _ => False) (fun v => v = 0 ∨ v = 1)
      ⟨1, by decide, Or.inl (Or.inl (by rw [h3_frc_sNew]; decide))⟩ hG_frc_emp hS_frc_iff
  have hmaj_frc : (majorGC twoSlotTG (allSurvivorOp twoSlotTG) twoObjHeap3_frc).1 = twoObjHeap4_frc := by
    have hlen : twoObjHeap3_frc.liveIds.length + 1 = 3 := by decide
    change (majorGCFuel twoSlotTG (allSurvivorOp twoSlotTG) (twoObjHeap3_frc.liveIds.length + 1) twoObjHeap3_frc).1 = _
    rw [hlen]; unfold majorGCFuel
    simp only [show ¬ (twoObjHeap3_frc.sNew = [] ∧ twoObjHeap3_frc.sOld = []) by simp [h3_frc_sNew],
      ite_false, hr4_frc, ite_true]
  exact ⟨hmaj_chk, hmaj_frc⟩

/-- **Tightness Regression — Synchronized `MinorGC` under `allSurvivorOp` at First `MajorGC`**:
    Replaces `baseSurvivorOp` by the equally admissible `allSurvivorOp` (`U_all`, returning all of `D`)
    at Step ② (the first synchronized `MajorGC` while `a = 0` and `b = 1` are rooted).
    Then BOTH `elideMode = true` (checked) and `elideMode = false` (forced) retain `sOld = [1, 0]`
    (`0 ∈ sOld ∧ 1 ∈ sOld`, `sNew = []`). Consequently, at Step ③ (`a.g = b` barrier + drop roots `0, 1`),
    `0 ∈ sOld` on BOTH sides leaves `sNew = []` on BOTH sides; at Step ④, synchronized `MinorGC`
    under **ANY** admissible `U : SurvivorOperator twoSlotTG` scans nothing on BOTH sides; and at Step ⑤,
    `twoObjWeakMinorFn` returns `some (.ptr 0)` (`(returned != some .null) = true`) on BOTH checked
    and forced traces! This proves that fixing Step ②'s `MajorGC` to `baseSurvivorOp` (or an operator
    producing distinct `sOld` `{b}` vs. `{a, b}`) is strictly necessary while quantifying `∀ U` at the
    subsequent `MinorGC`. -/
theorem theorem_2A_twoObj_sync_minorGC_allSurvivorOp_both_true (oracle : CallOracle)
    (U : SurvivorOperator twoSlotTG) :
    checkFunction twoSlotTG twoSlotFS twoObjWeakMinorFn = true ∧
    ∃ (tr_chk tr_frc : List ExecState)
      (st_postMaj_chk st_postMaj_frc st_preMin_chk st_preMin_frc
        st_postMin_chk st_postMin_frc st_chk_final st_frc_final : ExecState),
      CoreTrace twoSlotTG oracle true twoObjWeakMinorFn tr_chk ∧
      CoreTrace twoSlotTG oracle false twoObjWeakMinorFn tr_frc ∧
      tr_chk.head? = some twoObjInitExec ∧
      tr_frc.head? = some twoObjInitExec ∧
      tr_chk.length = tr_frc.length ∧
      tr_chk.getLast? = some st_chk_final ∧
      tr_frc.getLast? = some st_frc_final ∧
      -- Step ② (`allSurvivorOp` MajorGC): BOTH retain `sOld = {0, 1}`, `sNew = []`
      0 ∈ st_postMaj_chk.heap.sOld ∧ 1 ∈ st_postMaj_chk.heap.sOld ∧ st_postMaj_chk.heap.sNew = [] ∧
      0 ∈ st_postMaj_frc.heap.sOld ∧ 1 ∈ st_postMaj_frc.heap.sOld ∧ st_postMaj_frc.heap.sNew = [] ∧
      -- Step ③ (parallel write `a.g = b` + drop roots): BOTH have `sNew = []`, `sOld = [1, 0]`
      st_preMin_chk.heap.sNew = [] ∧ st_preMin_chk.heap.sOld = [1, 0] ∧
      st_preMin_frc.heap.sNew = [] ∧ st_preMin_frc.heap.sOld = [1, 0] ∧
      -- Step ④ (synchronized `MinorGC` under ANY admissible `U`): BOTH scan nothing
      st_postMin_chk.heap = st_preMin_chk.heap ∧
      st_postMin_frc.heap = st_preMin_frc.heap ∧
      0 ∈ st_postMin_chk.heap.liveIds ∧ 1 ∈ st_postMin_chk.heap.liveIds ∧
      st_postMin_chk.heap.weakCB 0 = some ⟨some 0, 1⟩ ∧
      0 ∈ st_postMin_frc.heap.liveIds ∧ 1 ∈ st_postMin_frc.heap.liveIds ∧
      st_postMin_frc.heap.weakCB 0 = some ⟨some 0, 1⟩ ∧
      -- Step ⑤ (`weak_upgrade(w) != null`): BOTH return `some (.ptr 0)` (`true`)!
      st_chk_final.returned = some (.ptr 0) ∧
      (st_chk_final.returned != some .null) = true ∧
      st_frc_final.returned = some (.ptr 0) ∧
      (st_frc_final.returned != some .null) = true ∧
      st_chk_final.returned = st_frc_final.returned := by
  refine ⟨twoObjWeakMinorFn_checked, ?_⟩
  obtain ⟨hmaj_chk, hmaj_frc⟩ := twoObjHeap3_allSurvivorOp_majorGC
  -- Step ④: empty seeds (`sNew = []`) on BOTH sides for ANY admissible `U`!
  have h8_all_chk_sNew : twoObjHeap8_all_chk.sNew = [] := by decide
  have h8_frc_sNew : twoObjHeap8_frc.sNew = [] := by decide
  have hmin_chk : (minorGC twoSlotTG U twoObjHeap8_all_chk).1 = twoObjHeap8_all_chk := by
    unfold minorGC
    have hemp : ∀ v ∈ twoObjHeap8_all_chk.liveIds, ¬ roundSeeds twoSlotTG twoObjHeap8_all_chk false (fun _ => False) v := by
      intro v _ hs
      rcases hs with hsn | ⟨hF, _⟩
      · simp [roundW0, h8_all_chk_sNew] at hsn
      · cases hF
    rw [obs_collectRound_eval_empty U false (fun _ => False) hemp]; rfl
  have hmin_frc : (minorGC twoSlotTG U twoObjHeap8_frc).1 = twoObjHeap8_frc := by
    unfold minorGC
    have hemp : ∀ v ∈ twoObjHeap8_frc.liveIds, ¬ roundSeeds twoSlotTG twoObjHeap8_frc false (fun _ => False) v := by
      intro v _ hs
      rcases hs with hsn | ⟨hF, _⟩
      · simp [roundW0, h8_frc_sNew] at hsn
      · cases hF
    rw [obs_collectRound_eval_empty U false (fun _ => False) hemp]; rfl
  let st0 := twoObjInitExec
  let st1 : ExecState :=
    { st0 with
      idx := 1, regs := setReg st0.regs 0 (.ptr 0), ownedMult := setMult st0.ownedMult 0 1,
      heap := twoObjHeap0, nextObj := 1 }
  let st2 : ExecState :=
    { st1 with
      idx := 2, regs := setReg st1.regs 1 (.ptr 1), ownedMult := setMult st1.ownedMult 1 1,
      heap := twoObjHeap1, nextObj := 2 }
  let st3_chk : ExecState :=
    { st2 with
      idx := 3, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st2.ownedMult (.reg 1) .copy,
      heap := twoObjHeap2_chk }
  let st3_frc : ExecState :=
    { st2 with
      idx := 3, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st2.ownedMult (.reg 1) .copy,
      heap := twoObjHeap2_frc }
  let st4_chk : ExecState :=
    { st3_chk with
      idx := 4, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st3_chk.ownedMult (.reg 0) .copy,
      heap := twoObjHeap3_chk }
  let st4_frc : ExecState :=
    { st3_frc with
      idx := 4, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st3_frc.ownedMult (.reg 0) .copy,
      heap := twoObjHeap3_frc }
  let st4m_chk : ExecState := { st4_chk with heap := twoObjHeap4_all_chk }
  let st4m_frc : ExecState := { st4_frc with heap := twoObjHeap4_frc }
  let wd_chk := execWeakDowngradeCore twoObjHeap4_all_chk 0 0 twoObjHeap4_all_chk_freshW0 (some 1) st4m_chk.weakTys 0
  let wd_frc := execWeakDowngradeCore twoObjHeap4_frc 0 0 twoObjHeap4_frc_freshW0 (some 1) st4m_frc.weakTys 0
  have hwd_chk_meta : wd_chk.2.1 = 0 ∧ wd_chk.2.2.2 = 1 := by decide
  have hwd_frc_meta : wd_frc.2.1 = 0 ∧ wd_frc.2.2.2 = 1 := by decide
  let st5_chk : ExecState :=
    { st4m_chk with
      idx := 5, regs := setReg st4m_chk.regs 2 (.weak wd_chk.2.1),
      ownedMult := setMult st4m_chk.ownedMult 2 0, weakTys := wd_chk.2.2.1,
      heap := twoObjHeap5_all_chk, nextWeak := wd_chk.2.2.2 }
  let st5_frc : ExecState :=
    { st4m_frc with
      idx := 5, regs := setReg st4m_frc.regs 2 (.weak wd_frc.2.1),
      ownedMult := setMult st4m_frc.ownedMult 2 0, weakTys := wd_frc.2.2.1,
      heap := twoObjHeap5_frc, nextWeak := wd_frc.2.2.2 }
  let st6_chk : ExecState :=
    { st5_chk with
      idx := 6, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st5_chk.ownedMult (.reg 1) .copy,
      heap := twoObjHeap6_all_chk }
  let st6_frc : ExecState :=
    { st5_frc with
      idx := 6, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st5_frc.ownedMult (.reg 1) .copy,
      heap := twoObjHeap6_frc }
  let st7_chk : ExecState :=
    { st6_chk with
      idx := 7, ownedMult := stepReleaseMult twoObjWeakMinorFn st6_chk.ownedMult (.reg 0),
      heap := twoObjHeap7_all_chk }
  let st7_frc : ExecState :=
    { st6_frc with
      idx := 7, ownedMult := stepReleaseMult twoObjWeakMinorFn st6_frc.ownedMult (.reg 0),
      heap := twoObjHeap7_frc }
  let st8_chk : ExecState :=
    { st7_chk with
      idx := 8, ownedMult := stepReleaseMult twoObjWeakMinorFn st7_chk.ownedMult (.reg 1),
      heap := twoObjHeap8_all_chk }
  let st8_frc : ExecState :=
    { st7_frc with
      idx := 8, ownedMult := stepReleaseMult twoObjWeakMinorFn st7_frc.ownedMult (.reg 1),
      heap := twoObjHeap8_frc }
  let st8m_chk : ExecState := { st8_chk with heap := twoObjHeap8_all_chk }
  let st8m_frc : ExecState := { st8_frc with heap := twoObjHeap8_frc }
  let st9_chk : ExecState :=
    { st8m_chk with
      idx := 9, regs := setReg st8m_chk.regs 3 (stepWeakUpgradeVal twoObjHeap8_all_chk 0),
      ownedMult := setMult st8m_chk.ownedMult 3 1, heap := execWeakUpgrade twoObjHeap8_all_chk 0 }
  let st9_frc : ExecState :=
    { st8m_frc with
      idx := 9, regs := setReg st8m_frc.regs 3 (stepWeakUpgradeVal twoObjHeap8_frc 0),
      ownedMult := setMult st8m_frc.ownedMult 3 1, heap := execWeakUpgrade twoObjHeap8_frc 0 }
  let st10_chk : ExecState := { st9_chk with returned := some (.ptr 0) }
  let st10_frc : ExecState := { st9_frc with returned := some (.ptr 0) }
  have hsf : ∀ em σ u s v,
      stepFieldStorePtrHeap twoSlotTG em σ u s (.ptr v) .copy .barrier =
        execStoreCopy twoSlotTG σ u s (.ptr v) .barrier := by
    intro em _ _ _ _; cases em <;> rfl
  have hsr : ∀ σ o,
      stepReleaseHeap twoSlotTG σ (.ptr o) = execDropRoot twoSlotTG σ o := fun _ _ => rfl
  -- Checked trace steps
  have hs0_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st0 st1 := CoreStep.alloc rfl rfl rfl rfl rfl (by decide)
  have hs1_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st1 st2 := CoreStep.alloc rfl rfl rfl rfl rfl (by decide)
  have hs2_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st2 st3_chk :=
    CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := true) (fn := twoObjWeakMinorFn) (st := st2) rfl rfl rfl rfl rfl rfl
  have hs3_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st3_chk st4_chk :=
    CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := true) (fn := twoObjWeakMinorFn) (st := st3_chk) rfl rfl rfl rfl rfl rfl
  have hs4_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st4_chk st4m_chk := by
    have h := CoreStep.majorGC (TG := twoSlotTG) (oracle := oracle) (elideMode := true)
      (fn := twoObjWeakMinorFn) (st := st4_chk) (allSurvivorOp twoSlotTG) rfl
    have hheap : st4_chk.heap = twoObjHeap3_chk := rfl
    rw [hheap, hmaj_chk] at h; exact h
  have hs5_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st4m_chk st5_chk :=
    CoreStep.weakDowngradePtr rfl rfl rfl rfl rfl rfl (by decide) twoObjHeap4_all_chk_isArc0 twoObjHeap4_all_chk_freshW0
  have hreg0_chk : evalOperand st5_chk.regs (.reg 0) = some (.ptr 0) := by
    simp [st5_chk, st4m_chk, st4_chk, st3_chk, st2, st1, evalOperand, setReg]
  have hreg1_chk : evalOperand st5_chk.regs (.reg 1) = some (.ptr 1) := by
    simp [st5_chk, st4m_chk, st4_chk, st3_chk, st2, evalOperand, setReg]
  have hs6_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st5_chk st6_chk := by
    have h := CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := true)
      (fn := twoObjWeakMinorFn) (st := st5_chk) rfl rfl rfl rfl hreg0_chk hreg1_chk
    rw [hsf] at h; exact h
  have hs7_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st6_chk st7_chk := by
    have h := CoreStep.release (TG := twoSlotTG) (oracle := oracle) (elideMode := true)
      (fn := twoObjWeakMinorFn) (st := st6_chk) rfl rfl rfl rfl hreg0_chk
    rw [hsr] at h; exact h
  have hs8_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st7_chk st8_chk := by
    have h := CoreStep.release (TG := twoSlotTG) (oracle := oracle) (elideMode := true)
      (fn := twoObjWeakMinorFn) (st := st7_chk) rfl rfl rfl rfl hreg1_chk
    rw [hsr] at h; exact h
  have hs9_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st8_chk st8m_chk := by
    have h := CoreStep.minorGC (TG := twoSlotTG) (oracle := oracle) (elideMode := true)
      (fn := twoObjWeakMinorFn) (st := st8_chk) U rfl
    have hheap : st8_chk.heap = twoObjHeap8_all_chk := rfl
    rw [hheap, hmin_chk] at h; exact h
  have hcb_chk : evalOperand st8m_chk.regs (.reg 2) = some (.weak 0) := by
    simp [st8m_chk, st8_chk, st7_chk, st6_chk, st5_chk, evalOperand, setReg, hwd_chk_meta.1]
  have hs10_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st8m_chk st9_chk := by
    have h := CoreStep.weakUpgrade (TG := twoSlotTG) (oracle := oracle) (elideMode := true)
      (fn := twoObjWeakMinorFn) (st := st8m_chk) rfl rfl rfl rfl rfl hcb_chk
    have hty : (StaticTy.nominal 1).isStrongPtr = true := rfl
    simpa [st9_chk, hty] using h
  have hupg_chk_val : stepWeakUpgradeVal twoObjHeap8_all_chk 0 = .ptr 0 := by decide
  have hs11_chk : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st9_chk st10_chk :=
    CoreStep.ret rfl rfl rfl rfl (by simp [st9_chk, evalOperand, setReg, hupg_chk_val])
  let tr_chk := [st0, st1, st2, st3_chk, st4_chk, st4m_chk, st5_chk, st6_chk, st7_chk, st8_chk,
    st8m_chk, st9_chk, st10_chk]
  have ht_chk : CoreTrace twoSlotTG oracle true twoObjWeakMinorFn tr_chk :=
    CoreTrace.snoc (tr := [st0, st1, st2, st3_chk, st4_chk, st4m_chk, st5_chk, st6_chk, st7_chk, st8_chk, st8m_chk])
      (CoreTrace.snoc (tr := [st0, st1, st2, st3_chk, st4_chk, st4m_chk, st5_chk, st6_chk, st7_chk, st8_chk])
        (CoreTrace.snoc (tr := [st0, st1, st2, st3_chk, st4_chk, st4m_chk, st5_chk, st6_chk, st7_chk])
          (CoreTrace.snoc (tr := [st0, st1, st2, st3_chk, st4_chk, st4m_chk, st5_chk, st6_chk])
            (CoreTrace.snoc (tr := [st0, st1, st2, st3_chk, st4_chk, st4m_chk, st5_chk])
              (CoreTrace.snoc (tr := [st0, st1, st2, st3_chk, st4_chk, st4m_chk])
                (CoreTrace.snoc (tr := [st0, st1, st2, st3_chk, st4_chk])
                  (CoreTrace.snoc (tr := [st0, st1, st2, st3_chk])
                    (CoreTrace.snoc (tr := [st0, st1, st2])
                      (CoreTrace.snoc (tr := [st0, st1])
                        (CoreTrace.snoc (tr := [st0])
                          (CoreTrace.snoc (tr := []) (CoreTrace.single st0) hs0_chk)
                          hs1_chk) hs2_chk) hs3_chk) hs4_chk) hs5_chk) hs6_chk) hs7_chk) hs8_chk) hs9_chk) hs10_chk) hs11_chk
  -- Forced trace steps
  have hs0_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st0 st1 := CoreStep.alloc rfl rfl rfl rfl rfl (by decide)
  have hs1_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st1 st2 := CoreStep.alloc rfl rfl rfl rfl rfl (by decide)
  have hs2_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st2 st3_frc :=
    CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := false) (fn := twoObjWeakMinorFn) (st := st2) rfl rfl rfl rfl rfl rfl
  have hs3_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st3_frc st4_frc :=
    CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := false) (fn := twoObjWeakMinorFn) (st := st3_frc) rfl rfl rfl rfl rfl rfl
  have hs4_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st4_frc st4m_frc := by
    have h := CoreStep.majorGC (TG := twoSlotTG) (oracle := oracle) (elideMode := false)
      (fn := twoObjWeakMinorFn) (st := st4_frc) (allSurvivorOp twoSlotTG) rfl
    have hheap : st4_frc.heap = twoObjHeap3_frc := rfl
    rw [hheap, hmaj_frc] at h; exact h
  have hs5_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st4m_frc st5_frc :=
    CoreStep.weakDowngradePtr rfl rfl rfl rfl rfl rfl (by decide) twoObjHeap4_frc_isArc0 twoObjHeap4_frc_freshW0
  have hreg0_frc : evalOperand st5_frc.regs (.reg 0) = some (.ptr 0) := by
    simp [st5_frc, st4m_frc, st4_frc, st3_frc, st2, st1, evalOperand, setReg]
  have hreg1_frc : evalOperand st5_frc.regs (.reg 1) = some (.ptr 1) := by
    simp [st5_frc, st4m_frc, st4_frc, st3_frc, st2, evalOperand, setReg]
  have hs6_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st5_frc st6_frc := by
    have h := CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := false)
      (fn := twoObjWeakMinorFn) (st := st5_frc) rfl rfl rfl rfl hreg0_frc hreg1_frc
    rw [hsf] at h; exact h
  have hs7_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st6_frc st7_frc := by
    have h := CoreStep.release (TG := twoSlotTG) (oracle := oracle) (elideMode := false)
      (fn := twoObjWeakMinorFn) (st := st6_frc) rfl rfl rfl rfl hreg0_frc
    rw [hsr] at h; exact h
  have hs8_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st7_frc st8_frc := by
    have h := CoreStep.release (TG := twoSlotTG) (oracle := oracle) (elideMode := false)
      (fn := twoObjWeakMinorFn) (st := st7_frc) rfl rfl rfl rfl hreg1_frc
    rw [hsr] at h; exact h
  have hs9_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st8_frc st8m_frc := by
    have h := CoreStep.minorGC (TG := twoSlotTG) (oracle := oracle) (elideMode := false)
      (fn := twoObjWeakMinorFn) (st := st8_frc) U rfl
    have hheap : st8_frc.heap = twoObjHeap8_frc := rfl
    rw [hheap, hmin_frc] at h; exact h
  have hcb_frc : evalOperand st8m_frc.regs (.reg 2) = some (.weak 0) := by
    simp [st8m_frc, st8_frc, st7_frc, st6_frc, st5_frc, evalOperand, setReg, hwd_frc_meta.1]
  have hs10_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st8m_frc st9_frc := by
    have h := CoreStep.weakUpgrade (TG := twoSlotTG) (oracle := oracle) (elideMode := false)
      (fn := twoObjWeakMinorFn) (st := st8m_frc) rfl rfl rfl rfl rfl hcb_frc
    have hty : (StaticTy.nominal 1).isStrongPtr = true := rfl
    simpa [st9_frc, hty] using h
  have hupg_frc_val : stepWeakUpgradeVal twoObjHeap8_frc 0 = .ptr 0 := by decide
  have hs11_frc : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st9_frc st10_frc :=
    CoreStep.ret rfl rfl rfl rfl (by simp [st9_frc, evalOperand, setReg, hupg_frc_val])
  let tr_frc := [st0, st1, st2, st3_frc, st4_frc, st4m_frc, st5_frc, st6_frc, st7_frc, st8_frc,
    st8m_frc, st9_frc, st10_frc]
  have ht_frc : CoreTrace twoSlotTG oracle false twoObjWeakMinorFn tr_frc :=
    CoreTrace.snoc (tr := [st0, st1, st2, st3_frc, st4_frc, st4m_frc, st5_frc, st6_frc, st7_frc, st8_frc, st8m_frc])
      (CoreTrace.snoc (tr := [st0, st1, st2, st3_frc, st4_frc, st4m_frc, st5_frc, st6_frc, st7_frc, st8_frc])
        (CoreTrace.snoc (tr := [st0, st1, st2, st3_frc, st4_frc, st4m_frc, st5_frc, st6_frc, st7_frc])
          (CoreTrace.snoc (tr := [st0, st1, st2, st3_frc, st4_frc, st4m_frc, st5_frc, st6_frc])
            (CoreTrace.snoc (tr := [st0, st1, st2, st3_frc, st4_frc, st4m_frc, st5_frc])
              (CoreTrace.snoc (tr := [st0, st1, st2, st3_frc, st4_frc, st4m_frc])
                (CoreTrace.snoc (tr := [st0, st1, st2, st3_frc, st4_frc])
                  (CoreTrace.snoc (tr := [st0, st1, st2, st3_frc])
                    (CoreTrace.snoc (tr := [st0, st1, st2])
                      (CoreTrace.snoc (tr := [st0, st1])
                        (CoreTrace.snoc (tr := [st0])
                          (CoreTrace.snoc (tr := []) (CoreTrace.single st0) hs0_frc)
                          hs1_frc) hs2_frc) hs3_frc) hs4_frc) hs5_frc) hs6_frc) hs7_frc) hs8_frc) hs9_frc) hs10_frc) hs11_frc
  exact ⟨tr_chk, tr_frc, st4m_chk, st4m_frc, st8_chk, st8_frc, st8m_chk, st8m_frc, st10_chk, st10_frc,
    ht_chk, ht_frc, rfl, rfl, rfl, rfl, rfl,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    rfl, rfl, rfl, rfl, rfl⟩

/-- **Tightness Regression — Automatic-Threshold Padding under `allSurvivorOp` at First `MajorGC` (General `N ≥ 1`)**:
    On the EXACT same `N + 2`-object setup (`a = 0`, `b = 1`, rooted target `t = 2`, and `N - 1` distinct
    rooted padding receivers `pad_0 = 3 .. pad_{N-2} = N + 1`; after Step ③: `roots 0 = 0`, `roots 1 = 0`,
    and `roots o = 1` for `2 ≤ o < N + 2`), replacing `baseSurvivorOp` by `allSurvivorOp` at Step ②
    causes BOTH checked and forced to retain `0 ∈ sOld ∧ 1 ∈ sOld` (`sNew = []`), so Step ③'s barrier
    `a.g = b` inserts nothing into `sNew` on either side, and after the `N - 1` unelided stores `pad_i.f = t`
    BOTH reach `|S_new| = N - 1 < N`. Hence automatic `MinorGC_U` triggers on NEITHER side and
    `(stepWeakUpgradeVal _ 0 != .null) = true` on BOTH sides! -/
theorem theorem_2A_twoObj_auto_minor_padding_allSurvivorOp_both_true (N : Nat) (hN : N ≥ 1)
    (U : SurvivorOperator twoSlotTG) :
    let k := N - 1
    let σ_pre := allocPadObjs twoSlotTG 2 N twoObjHeap1 (by
      intro o ho; have h : twoObjHeap1.liveIds = [1, 0] := by decide
      rw [h] at ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> decide)
    let σ2_chk := execStoreCopy twoSlotTG σ_pre 0 0 (Val.ptr 1) .elide
    let σ2_frc := execStoreCopy twoSlotTG σ_pre 0 0 (Val.ptr 1) .barrier
    let σ3_chk := execStoreCopy twoSlotTG σ2_chk 1 0 (Val.ptr 0) .barrier
    let σ3_frc := execStoreCopy twoSlotTG σ2_frc 1 0 (Val.ptr 0) .barrier
    -- Step ②: Synchronized `allSurvivorOp` (`U_all`) `MajorGC` while rooted, then `w = weak(a)`
    let σ4_chk := (majorGC twoSlotTG (allSurvivorOp twoSlotTG) σ3_chk).1
    let σ4_frc := (majorGC twoSlotTG (allSurvivorOp twoSlotTG) σ3_frc).1
    ∃ (hfW_chk : (0 : WeakId) ∉ σ4_chk.weakIds) (hfW_frc : (0 : WeakId) ∉ σ4_frc.weakIds),
      let σ5_chk := execWeakDowngrade σ4_chk 0 0 hfW_chk
      let σ5_frc := execWeakDowngrade σ4_frc 0 0 hfW_frc
      let σ6_chk := execStoreCopy twoSlotTG σ5_chk 0 1 (Val.ptr 1) .barrier
      let σ6_frc := execStoreCopy twoSlotTG σ5_frc 0 1 (Val.ptr 1) .barrier
      let σ8_chk := execDropRoot twoSlotTG (execDropRoot twoSlotTG σ6_chk 0) 1
      let σ8_frc := execDropRoot twoSlotTG (execDropRoot twoSlotTG σ6_frc 0) 1
      let σ_pad_chk := padBarrierStores twoSlotTG 2 3 k σ8_chk
      let σ_pad_frc := padBarrierStores twoSlotTG 2 3 k σ8_frc
      let σ_auto_chk := if σ_pad_chk.sNew.length ≥ N then (minorGC twoSlotTG U σ_pad_chk).1 else σ_pad_chk
      let σ_auto_frc := if σ_pad_frc.sNew.length ≥ N then (minorGC twoSlotTG U σ_pad_frc).1 else σ_pad_frc
      WF twoSlotTG σ_pad_chk ∧ WF twoSlotTG σ_pad_frc ∧
      HeapWitnessEquiv twoSlotTG σ_pad_chk σ_pad_frc ∧
      σ_pad_chk.liveIds.length = N + 2 ∧
      σ_pad_frc.liveIds.length = N + 2 ∧
      -- Step ② convergence under `allSurvivorOp`
      0 ∈ σ4_chk.sOld ∧ 1 ∈ σ4_chk.sOld ∧ σ4_chk.sNew = [] ∧
      0 ∈ σ4_frc.sOld ∧ 1 ∈ σ4_frc.sOld ∧ σ4_frc.sNew = [] ∧
      -- Exact root inventory after Step ③ (`a=0, b=1` unrooted; `t=2, pad_0..pad_{N-2}` rooted)
      (∀ (o : Nat), o < 2 → σ_pad_chk.roots o = 0 ∧ σ_pad_frc.roots o = 0) ∧
      (∀ (o : Nat), 2 ≤ o → o < N + 2 → σ_pad_chk.roots o = 1 ∧ σ_pad_frc.roots o = 1) ∧
      -- Threshold non-trigger on BOTH sides: `|S_new| = N - 1 < N`
      σ_pad_chk.sNew.length = N - 1 ∧
      σ_pad_frc.sNew.length = N - 1 ∧
      ¬ (σ_pad_chk.sNew.length ≥ N) ∧
      ¬ (σ_pad_frc.sNew.length ≥ N) ∧
      -- Post-automatic-check: NEITHER collects, BOTH return `true`!
      0 ∈ σ_auto_chk.liveIds ∧ 1 ∈ σ_auto_chk.liveIds ∧
      σ_auto_chk.weakCB 0 = some ⟨some 0, 1⟩ ∧
      stepWeakUpgradeVal σ_auto_chk 0 = .ptr 0 ∧
      (stepWeakUpgradeVal σ_auto_chk 0 != .null) = true ∧
      0 ∈ σ_auto_frc.liveIds ∧ 1 ∈ σ_auto_frc.liveIds ∧
      σ_auto_frc.weakCB 0 = some ⟨some 0, 1⟩ ∧
      stepWeakUpgradeVal σ_auto_frc 0 = .ptr 0 ∧
      (stepWeakUpgradeVal σ_auto_frc 0 != .null) = true := by
  intro k σ_pre σ2_chk σ2_frc σ3_chk σ3_frc σ4_chk σ4_frc
  have hwf0 : WF twoSlotTG twoObjHeap0 := obs_execAlloc_preserves_wf initState_wf_twoSlotTG (by decide) 1
  have hwf1 : WF twoSlotTG twoObjHeap1 := obs_execAlloc_preserves_wf hwf0 (by decide) 1
  have hlt_init : ∀ (o : Nat), o ∈ twoObjHeap1.liveIds → o < 2 := by
    intro o ho; have h : twoObjHeap1.liveIds = [1, 0] := by decide
    rw [h] at ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> decide
  obtain ⟨hwf_pre, hlen_pre, hlive_pre, hsN_pre, hsO_pre, hwI_pre, hwC_pre, hbelow_pre, hmid_pre, _⟩ :=
    allocPadObjs_spec N 2 twoObjHeap1 hlt_init hwf1
  have hpre_live_iff : ∀ (o : Nat), o ∈ σ_pre.liveIds ↔ o < N + 2 := by
    intro o; rw [hlive_pre o]
    have h : twoObjHeap1.liveIds = [1, 0] := by decide
    rw [h]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((rfl | rfl) | ⟨h1, h2⟩) <;> omega
    · intro ho
      by_cases h0 : o = 0
      · exact Or.inl (Or.inr h0)
      · by_cases h1 : o = 1
        · exact Or.inl (Or.inl h1)
        · exact Or.inr ⟨by omega, by omega⟩
  have hpre_len : σ_pre.liveIds.length = N + 2 := by
    have h2 : twoObjHeap1.liveIds.length = 2 := by decide
    rw [hlen_pre, h2]; omega
  have hpre_sNew : σ_pre.sNew = [] := hsN_pre.trans (by decide)
  have hpre_sOld : σ_pre.sOld = [] := hsO_pre.trans (by decide)
  have hpre_wIds : σ_pre.weakIds = [] := hwI_pre.trans (by decide)
  let emptyRec : ObjRecord := ⟨1, 1, false, fun s => if s ∈ twoSlotTG.strongSlots 1 then some .null else none, false, false⟩
  have hpre_heap_lt : ∀ (o : Nat), o < N + 2 → σ_pre.heap o = some emptyRec ∧ σ_pre.roots o = 1 := by
    intro o ho
    by_cases h01 : o < 2
    · have ⟨hh, hr⟩ := hbelow_pre o h01
      have h0_or_1 : o = 0 ∨ o = 1 := by omega
      rcases h0_or_1 with rfl | rfl
      · refine ⟨hh.trans ?_, hr.trans (by decide)⟩
        simp [twoObjHeap1, twoObjHeap0, execAlloc, initState, emptyRec]
      · refine ⟨hh.trans ?_, hr.trans (by decide)⟩
        simp [twoObjHeap1, twoObjHeap0, execAlloc, initState, emptyRec]
    · have ⟨hr, hh⟩ := hmid_pre o (by omega) (by omega)
      exact ⟨hh, hr⟩
  have hnull_empty : emptyRec.slots 0 = some .null := by decide
  have hnull_empty1 : emptyRec.slots 1 = some .null := by decide
  have hσ2_chk_eq : σ2_chk = (σ_pre.setRc 1 2).setSlot 0 0 (Val.ptr 1) := by
    change execStoreCopy twoSlotTG σ_pre 0 0 (Val.ptr 1) .elide = _
    rw [execStoreCopy_null_slot (hpre_heap_lt 0 (by omega)).1 (hpre_heap_lt 1 (by omega)).1 rfl hnull_empty]
    rfl
  have hσ2_frc_eq : σ2_frc = ((σ_pre.setRc 1 2).setSlot 0 0 (Val.ptr 1)).recordWitness 0 := by
    change execStoreCopy twoSlotTG σ_pre 0 0 (Val.ptr 1) .barrier = _
    rw [execStoreCopy_null_slot (hpre_heap_lt 0 (by omega)).1 (hpre_heap_lt 1 (by omega)).1 rfl hnull_empty]
    unfold micro5_witnessBarrier
    have hcyc0 : ((σ_pre.setRc 1 2).setSlot 0 0 (Val.ptr 1)).isCycObj twoSlotTG 0 = true := by
      simp [SafeState.isCycObj, SafeState.setSlot, SafeState.setRc, SafeState.updateObj,
        (hpre_heap_lt 0 (by omega)).1, emptyRec, twoSlotTG_mayCycle1]
    exact ite_eq_left_iff.mpr fun h => absurd hcyc0 h
  have hσ2_chk_live : σ2_chk.liveIds = σ_pre.liveIds := by rw [hσ2_chk_eq]; rfl
  have hσ2_frc_live : σ2_frc.liveIds = σ_pre.liveIds := by rw [hσ2_frc_eq, obs_rw_liveIds]; rfl
  have hσ2_chk_roots : σ2_chk.roots = σ_pre.roots := by rw [hσ2_chk_eq]; rfl
  have hσ2_frc_roots : σ2_frc.roots = σ_pre.roots := by rw [hσ2_frc_eq, obs_rw_roots]; rfl
  have hσ2_chk_wIds : σ2_chk.weakIds = [] := (congrArg SafeState.weakIds hσ2_chk_eq).trans hpre_wIds
  have hσ2_frc_wIds : σ2_frc.weakIds = [] := ((congrArg SafeState.weakIds hσ2_frc_eq).trans (obs_rw_weakIds _ _)).trans hpre_wIds
  have hσ2_chk_sNew : σ2_chk.sNew = [] := (congrArg SafeState.sNew hσ2_chk_eq).trans hpre_sNew
  have hσ2_chk_sOld : σ2_chk.sOld = [] := (congrArg SafeState.sOld hσ2_chk_eq).trans hpre_sOld
  have hσ2_frc_notW0 : ¬ (0 ∈ ((σ_pre.setRc 1 2).setSlot 0 0 (Val.ptr 1)).sNew ∨
      0 ∈ ((σ_pre.setRc 1 2).setSlot 0 0 (Val.ptr 1)).sOld) := by
    change ¬ (0 ∈ σ_pre.sNew ∨ 0 ∈ σ_pre.sOld); simp [hpre_sNew, hpre_sOld]
  have hσ2_frc_sNew : σ2_frc.sNew = [0] := by
    rw [hσ2_frc_eq, obs_rw_of_not_mem hσ2_frc_notW0]; change 0 :: σ_pre.sNew = [0]; rw [hpre_sNew]
  have hσ2_frc_sOld : σ2_frc.sOld = [] := ((congrArg SafeState.sOld hσ2_frc_eq).trans (obs_rw_sOld _ _)).trans hpre_sOld
  have hσ2_chk_edges : ∀ e ∈ (σ2_chk.G_heap twoSlotTG).edges, e = ⟨0, 0, 1⟩ := by
    intro e he
    cases e with | mk src slot dst =>
    obtain ⟨r, hr, hs_slot, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he
    dsimp only at hr hs_slot hval ⊢
    rw [hσ2_chk_eq] at hr
    by_cases h0 : src = 0
    · subst h0
      simp only [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, ite_true,
        show (0 : Nat) ≠ 1 by decide, ite_false, (hpre_heap_lt 0 (by omega)).1, Option.map_some, Option.some.injEq] at hr
      subst hr
      by_cases hs0 : slot = 0
      · subst hs0; simp at hval; subst hval; rfl
      · simp [hs0, emptyRec] at hval
    · by_cases h1 : src = 1
      · subst h1
        simp only [SafeState.setSlot, SafeState.setRc, SafeState.updateObj,
          show (1 : Nat) ≠ 0 by decide, ite_false, ite_true, (hpre_heap_lt 1 (by omega)).1, Option.map_some, Option.some.injEq] at hr
        subst hr; simp [emptyRec] at hval
      · have hlt : (src : Nat) < N + 2 := (hpre_live_iff src).mp (hσ2_chk_live ▸ (σ2_chk.heap_dom src).mp (by rw [hσ2_chk_eq]; simp [hr]))
        simp only [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, h0, h1, ite_false,
          (hpre_heap_lt src hlt).1, Option.some.injEq] at hr
        subst hr; simp [emptyRec] at hval
  have hwf2_chk : WF twoSlotTG σ2_chk := by
    have hsw := (theorem_1_storeCopy_preservation hwf_pre.toStructural .elide (u := 0) (s := 0) (y := Val.ptr 1)
      (hpre_heap_lt 0 (by omega)).1 (by decide) (fun v hv => by cases hv; exact (hpre_live_iff 1).mpr (by omega))
      (twoSlotTG_storeTypeCompat (by rw [(hpre_heap_lt 0 (by omega)).1]; rfl)
        (fun v hv => by cases hv; rw [(hpre_heap_lt 1 (by omega)).1]; rfl))
      (receiverExternalRootAnchor_of_direct_root ((hpre_live_iff 0).mpr (by omega))
        (by rw [(hpre_heap_lt 0 (by omega)).2]; exact Nat.le_refl 1))).1
    apply hsw.toWF
    intro v hcyc
    have hstep : ∀ a b, ReachPlus (σ2_chk.G_heap twoSlotTG) a b → a = 0 ∧ b = 1 := by
      intro a b hp
      cases hp with
      | single hadj =>
        obtain ⟨e, he, hs, hd⟩ := hadj; have := hσ2_chk_edges e he; subst this; exact ⟨hs.symm, hd.symm⟩
      | step hadj hp2 =>
        obtain ⟨e1, he1, _, hd1⟩ := hadj; have := hσ2_chk_edges e1 he1; subst this
        cases hp2 with
        | single hadj2 =>
          obtain ⟨e2, he2, hs2, _⟩ := hadj2; have := hσ2_chk_edges e2 he2; subst this
          have : (0 : ObjId) = 1 := hs2.trans hd1.symm; cases this
        | step hadj2 _ =>
          obtain ⟨e2, he2, hs2, _⟩ := hadj2; have := hσ2_chk_edges e2 he2; subst this
          have : (0 : ObjId) = 1 := hs2.trans hd1.symm; cases this
    have ⟨h0, h1⟩ := hstep v v (hcyc.mono fun e he => (mem_inducedSubgraph_edges.mp he).1)
    rw [h0] at h1; cases h1
  have hwf2_frc : WF twoSlotTG σ2_frc :=
    (storeCopy_barrier_preserves_wf hwf_pre (u := 0) (s := 0) (y := Val.ptr 1)
      (hpre_heap_lt 0 (by omega)).1 (by decide) (fun v hv => by cases hv; exact (hpre_live_iff 1).mpr (by omega))
      (twoSlotTG_storeTypeCompat (by rw [(hpre_heap_lt 0 (by omega)).1]; rfl)
        (fun v hv => by cases hv; rw [(hpre_heap_lt 1 (by omega)).1]; rfl))
      (receiverExternalRootAnchor_of_direct_root ((hpre_live_iff 0).mpr (by omega))
        (by rw [(hpre_heap_lt 0 (by omega)).2]; exact Nat.le_refl 1))
      (fun _ _ => by unfold SafeState.isCycObj; rw [(hpre_heap_lt 0 (by omega)).1]; exact twoSlotTG_mayCycle1)).1
  have hσ2_chk_h1 : σ2_chk.heap 1 = some { emptyRec with rc := 2 } := by
    rw [hσ2_chk_eq]; simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, (hpre_heap_lt 1 (by omega)).1]
  have hσ2_chk_h0 : σ2_chk.heap 0 = some { emptyRec with slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s } := by
    rw [hσ2_chk_eq]; simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, (hpre_heap_lt 0 (by omega)).1]
  have hσ2_frc_h1 : σ2_frc.heap 1 = some { emptyRec with rc := 2 } := by
    rw [hσ2_frc_eq, obs_rw_heap_ne _ _ _ (by decide)]
    simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, (hpre_heap_lt 1 (by omega)).1]
  have hσ2_frc_h0 : σ2_frc.heap 0 =
      some { emptyRec with slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s, inWitness := true } := by
    rw [hσ2_frc_eq, obs_rw_of_not_mem hσ2_frc_notW0]
    simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, (hpre_heap_lt 0 (by omega)).1]
  have hwf3_chk : WF twoSlotTG σ3_chk :=
    (storeCopy_barrier_preserves_wf hwf2_chk (u := 1) (s := 0) (y := Val.ptr 0)
      hσ2_chk_h1 (by decide) (fun v hv => by cases hv; rw [hσ2_chk_live]; exact (hpre_live_iff 0).mpr (by omega))
      (twoSlotTG_storeTypeCompat (by rw [hσ2_chk_h1]; rfl) (fun v hv => by cases hv; rw [hσ2_chk_h0]; rfl))
      (receiverExternalRootAnchor_of_direct_root (hσ2_chk_live.symm ▸ (hpre_live_iff 1).mpr (by omega))
        (by rw [hσ2_chk_roots, (hpre_heap_lt 1 (by omega)).2]; exact Nat.le_refl 1))
      (fun _ _ => by unfold SafeState.isCycObj; rw [hσ2_chk_h1]; exact twoSlotTG_mayCycle1)).1
  have hwf3_frc : WF twoSlotTG σ3_frc :=
    (storeCopy_barrier_preserves_wf hwf2_frc (u := 1) (s := 0) (y := Val.ptr 0)
      hσ2_frc_h1 (by decide) (fun v hv => by cases hv; rw [hσ2_frc_live]; exact (hpre_live_iff 0).mpr (by omega))
      (twoSlotTG_storeTypeCompat (by rw [hσ2_frc_h1]; rfl) (fun v hv => by cases hv; rw [hσ2_frc_h0]; rfl))
      (receiverExternalRootAnchor_of_direct_root (hσ2_frc_live.symm ▸ (hpre_live_iff 1).mpr (by omega))
        (by rw [hσ2_frc_roots, (hpre_heap_lt 1 (by omega)).2]; exact Nat.le_refl 1))
      (fun _ _ => by unfold SafeState.isCycObj; rw [hσ2_frc_h1]; exact twoSlotTG_mayCycle1)).1
  have hσ3_chk_eq : σ3_chk = ((σ2_chk.setRc 0 2).setSlot 1 0 (Val.ptr 0)).recordWitness 1 := by
    change execStoreCopy twoSlotTG σ2_chk 1 0 (Val.ptr 0) .barrier = _
    rw [execStoreCopy_null_slot hσ2_chk_h1 hσ2_chk_h0 rfl hnull_empty]
    unfold micro5_witnessBarrier
    have hcyc1 : ((σ2_chk.setRc 0 2).setSlot 1 0 (Val.ptr 0)).isCycObj twoSlotTG 1 = true := by
      simp [SafeState.isCycObj, SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ2_chk_h1, emptyRec, twoSlotTG_mayCycle1]
    exact ite_eq_left_iff.mpr fun h => absurd hcyc1 h
  have hσ3_frc_eq : σ3_frc = ((σ2_frc.setRc 0 2).setSlot 1 0 (Val.ptr 0)).recordWitness 1 := by
    change execStoreCopy twoSlotTG σ2_frc 1 0 (Val.ptr 0) .barrier = _
    rw [execStoreCopy_null_slot hσ2_frc_h1 hσ2_frc_h0 rfl hnull_empty]
    unfold micro5_witnessBarrier
    have hcyc1 : ((σ2_frc.setRc 0 2).setSlot 1 0 (Val.ptr 0)).isCycObj twoSlotTG 1 = true := by
      simp [SafeState.isCycObj, SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ2_frc_h1, emptyRec, twoSlotTG_mayCycle1]
    exact ite_eq_left_iff.mpr fun h => absurd hcyc1 h
  have hσ3_chk_notW1 : ¬ (1 ∈ ((σ2_chk.setRc 0 2).setSlot 1 0 (Val.ptr 0)).sNew ∨
      1 ∈ ((σ2_chk.setRc 0 2).setSlot 1 0 (Val.ptr 0)).sOld) := by
    change ¬ (1 ∈ σ2_chk.sNew ∨ 1 ∈ σ2_chk.sOld); simp [hσ2_chk_sNew, hσ2_chk_sOld]
  have hσ3_frc_notW1 : ¬ (1 ∈ ((σ2_frc.setRc 0 2).setSlot 1 0 (Val.ptr 0)).sNew ∨
      1 ∈ ((σ2_frc.setRc 0 2).setSlot 1 0 (Val.ptr 0)).sOld) := by
    change ¬ (1 ∈ σ2_frc.sNew ∨ 1 ∈ σ2_frc.sOld); simp [hσ2_frc_sNew, hσ2_frc_sOld]
  have hσ3_chk_sNew : σ3_chk.sNew = [1] := by
    rw [hσ3_chk_eq, obs_rw_of_not_mem hσ3_chk_notW1]; change 1 :: σ2_chk.sNew = [1]; rw [hσ2_chk_sNew]
  have hσ3_chk_sOld : σ3_chk.sOld = [] := ((congrArg SafeState.sOld hσ3_chk_eq).trans (obs_rw_sOld _ _)).trans hσ2_chk_sOld
  have hσ3_frc_sNew : σ3_frc.sNew = [1, 0] := by
    rw [hσ3_frc_eq, obs_rw_of_not_mem hσ3_frc_notW1]; change 1 :: σ2_frc.sNew = [1, 0]; rw [hσ2_frc_sNew]
  have hσ3_frc_sOld : σ3_frc.sOld = [] := ((congrArg SafeState.sOld hσ3_frc_eq).trans (obs_rw_sOld _ _)).trans hσ2_frc_sOld
  have hσ3_chk_live : σ3_chk.liveIds = σ_pre.liveIds := ((congrArg SafeState.liveIds hσ3_chk_eq).trans (obs_rw_liveIds _ _)).trans hσ2_chk_live
  have hσ3_frc_live : σ3_frc.liveIds = σ_pre.liveIds := ((congrArg SafeState.liveIds hσ3_frc_eq).trans (obs_rw_liveIds _ _)).trans hσ2_frc_live
  have hσ3_chk_roots : σ3_chk.roots = σ_pre.roots := ((congrArg SafeState.roots hσ3_chk_eq).trans (obs_rw_roots _ _)).trans hσ2_chk_roots
  have hσ3_frc_roots : σ3_frc.roots = σ_pre.roots := ((congrArg SafeState.roots hσ3_frc_eq).trans (obs_rw_roots _ _)).trans hσ2_frc_roots
  have hσ3_chk_wIds : σ3_chk.weakIds = [] := ((congrArg SafeState.weakIds hσ3_chk_eq).trans (obs_rw_weakIds _ _)).trans hσ2_chk_wIds
  have hσ3_frc_wIds : σ3_frc.weakIds = [] := ((congrArg SafeState.weakIds hσ3_frc_eq).trans (obs_rw_weakIds _ _)).trans hσ2_frc_wIds
  have hσ3_chk_hge2 : ∀ (o : Nat), 2 ≤ o → o < N + 2 → σ3_chk.heap o = some emptyRec := by
    intro o h1 h2
    have hne1 : o ≠ 1 := by omega
    have hne0 : o ≠ 0 := by omega
    rw [hσ3_chk_eq, obs_rw_heap_ne _ _ _ hne1]
    have h2o : σ2_chk.heap o = some emptyRec := by
      rw [hσ2_chk_eq]; simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hne0, hne1, (hpre_heap_lt o h2).1]
    simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hne1, hne0, h2o]
  have hσ3_frc_hge2 : ∀ (o : Nat), 2 ≤ o → o < N + 2 → σ3_frc.heap o = some emptyRec := by
    intro o h1 h2
    have hne1 : o ≠ 1 := by omega
    have hne0 : o ≠ 0 := by omega
    rw [hσ3_frc_eq, obs_rw_heap_ne _ _ _ hne1]
    have h2o : σ2_frc.heap o = some emptyRec := by
      rw [hσ2_frc_eq, obs_rw_heap_ne _ _ _ hne0]
      simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hne0, hne1, (hpre_heap_lt o h2).1]
    simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hne1, hne0, h2o]
  have hσ3_chk_h0 : σ3_chk.heap 0 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s } := by
    rw [hσ3_chk_eq, obs_rw_heap_ne _ _ _ (by decide)]; simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ2_chk_h0]
  have hσ3_chk_h1 : σ3_chk.heap 1 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ3_chk_eq, obs_rw_of_not_mem hσ3_chk_notW1]; simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ2_chk_h1]
  have hσ3_frc_h0 : σ3_frc.heap 0 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s, inWitness := true } := by
    rw [hσ3_frc_eq, obs_rw_heap_ne _ _ _ (by decide)]; simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ2_frc_h0]
  have hσ3_frc_h1 : σ3_frc.heap 1 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ3_frc_eq, obs_rw_of_not_mem hσ3_frc_notW1]; simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ2_frc_h1]
  have hslot0_mem : (0 : SlotId) ∈ twoSlotTG.strongSlots 1 := by decide
  have hσ3_edges_char : ∀ (σ : SafeState),
      σ.liveIds = σ_pre.liveIds →
      (∃ iw0, σ.heap 0 = some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s, inWitness := iw0 }) →
      (∃ iw1, σ.heap 1 = some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := iw1 }) →
      (∀ (o : Nat), 2 ≤ o → o < N + 2 → σ.heap o = some emptyRec) →
      ∀ e, e ∈ (σ.G_cyc twoSlotTG).edges ↔ (e = ⟨0, 0, 1⟩ ∨ e = ⟨1, 0, 0⟩) := by
    intro σ hlive ⟨iw0, hh0⟩ ⟨iw1, hh1⟩ hge2 e
    rw [mem_G_cyc_edges_iff]; change e ∈ σ.heapEdges twoSlotTG ∧ _ ↔ _; rw [SafeState.mem_heapEdges_iff]
    constructor
    · cases e with | mk src slot dst =>
      rintro ⟨⟨r, hr, hs_slot, hval, _⟩, _, _⟩
      dsimp only at hr hs_slot hval ⊢
      by_cases h0 : src = 0
      · subst h0; rw [hh0] at hr; cases hr
        by_cases hs0 : slot = 0
        · subst hs0; simp at hval; subst hval; exact Or.inl rfl
        · simp [hs0, emptyRec] at hval
      · by_cases h1 : src = 1
        · subst h1; rw [hh1] at hr; cases hr
          by_cases hs0 : slot = 0
          · subst hs0; simp at hval; subst hval; exact Or.inr rfl
          · simp [hs0, emptyRec] at hval
        · have hlt : (src : Nat) < N + 2 := (hpre_live_iff src).mp (hlive ▸ (σ.heap_dom src).mp (by simp [hr]))
          have hge2' : 2 ≤ (src : Nat) := by
            cases hsrc : src with
            | zero => exact absurd hsrc h0
            | succ n =>
              cases n with
              | zero => exact absurd hsrc h1
              | succ m => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))
          rw [hge2 src hge2' hlt] at hr; cases hr; simp [emptyRec] at hval
    · rintro (rfl | rfl)
      · refine ⟨⟨_, hh0, hslot0_mem, by simp, hlive.symm ▸ (hpre_live_iff 1).mpr (by omega)⟩,
          by simp [SafeState.isCycObj, hh0, emptyRec, twoSlotTG_mayCycle1],
          by simp [SafeState.isCycObj, hh1, emptyRec, twoSlotTG_mayCycle1]⟩
      · refine ⟨⟨_, hh1, hslot0_mem, by simp, hlive.symm ▸ (hpre_live_iff 0).mpr (by omega)⟩,
          by simp [SafeState.isCycObj, hh1, emptyRec, twoSlotTG_mayCycle1],
          by simp [SafeState.isCycObj, hh0, emptyRec, twoSlotTG_mayCycle1]⟩
  have h3_chk_Gcyc := hσ3_edges_char σ3_chk hσ3_chk_live ⟨false, hσ3_chk_h0⟩ ⟨true, hσ3_chk_h1⟩ hσ3_chk_hge2
  have h3_frc_Gcyc := hσ3_edges_char σ3_frc hσ3_frc_live ⟨true, hσ3_frc_h0⟩ ⟨true, hσ3_frc_h1⟩ hσ3_frc_hge2
  -- Step ②: Evaluate synchronized `allSurvivorOp` `MajorGC` on BOTH sides -> BOTH retain `sOld = {0, 1}`!
  have hM3_chk : ∀ v, markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False)) v ↔ (v = 0 ∨ v = 1) := by
    intro v; constructor
    · rintro ⟨s, hs, _, hreach⟩
      have hs1 : s = 1 := by
        rcases hs with (hsn | hso) | ⟨hF, _⟩
        · rw [hσ3_chk_sNew] at hsn; simp at hsn; exact hsn
        · rw [hσ3_chk_sOld] at hso; cases hso
        · cases hF
      have hwalk : ∀ a b, Reach (σ3_chk.G_cyc twoSlotTG) a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
        intro a b hr; induction hr with
        | refl => exact id
        | step hadj _ ih =>
          intro _; obtain ⟨e, he, _, hd⟩ := hadj
          rcases (h3_chk_Gcyc e).mp he with rfl | rfl <;> apply ih <;> simp [hd.symm]
      exact hwalk s v hreach (Or.inr hs1)
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inl (Or.inl (by rw [hσ3_chk_sNew]; decide)),
          by simp [SafeState.isCycObj, hσ3_chk_h1, emptyRec, twoSlotTG_mayCycle1],
          Reach.single ⟨⟨1, 0, 0⟩, (h3_chk_Gcyc _).mpr (Or.inr rfl), rfl, rfl⟩⟩
      · exact ⟨1, Or.inl (Or.inl (by rw [hσ3_chk_sNew]; decide)),
          by simp [SafeState.isCycObj, hσ3_chk_h1, emptyRec, twoSlotTG_mayCycle1], Reach.refl 1⟩
  letI dM3_chk : DecidablePred (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False))) := decPred _
  have hD3_chk : ∀ v, rescueD twoSlotTG σ3_chk
      (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False))) v ↔ (v = 0 ∨ v = 1) := by
    intro v; constructor
    · intro hD; exact (hM3_chk v).mp (rescueD_subset_M hD)
    · rintro (rfl | rfl)
      · have htr : trialRc twoSlotTG σ3_chk (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False))) 0 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_chk ((hM3_chk 0).mpr (Or.inl rfl)), hσ3_chk_roots, (hpre_heap_lt 0 (by omega)).2]; omega
        exact rescueD0_subset_rescueD ⟨(hM3_chk 0).mpr (Or.inl rfl), htr⟩
      · have htr : trialRc twoSlotTG σ3_chk (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False))) 1 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_chk ((hM3_chk 1).mpr (Or.inr rfl)), hσ3_chk_roots, (hpre_heap_lt 1 (by omega)).2]; omega
        exact rescueD0_subset_rescueD ⟨(hM3_chk 1).mpr (Or.inr rfl), htr⟩
  have hG3_chk_emp : ∀ v ∈ σ3_chk.liveIds, ¬ whiteGamma twoSlotTG σ3_chk
      (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False))) v :=
    fun v _ ⟨hM, hnotD⟩ => hnotD ((hD3_chk v).mpr ((hM3_chk v).mp hM))
  have hS3_chk_iff : ∀ v,
      ((roundSOld1 σ3_chk true v ∧ ¬ rescueD twoSlotTG σ3_chk (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False))) v) ∨
        (allSurvivorOp twoSlotTG).select σ3_chk (roundW0 σ3_chk true)
          (rescueD twoSlotTG σ3_chk (markGrayM twoSlotTG σ3_chk (roundSeeds twoSlotTG σ3_chk true (fun _ => False))))
          (roundSOld1 σ3_chk true) v) ↔ (v = 0 ∨ v = 1) := by
    intro v; simp only [roundSOld1, ite_true, false_and, false_or, allSurvivorOp]; exact hD3_chk v
  have hσ4_chk_eq : σ4_chk = phase2bState σ3_chk true (fun v => v = 0 ∨ v = 1) := by
    have hr := obs_collectRound_eval_zero (allSurvivorOp twoSlotTG) true (fun _ => False) (fun v => v = 0 ∨ v = 1)
      ⟨1, hσ3_chk_live.symm ▸ (hpre_live_iff 1).mpr (by omega), Or.inl (Or.inl (by rw [hσ3_chk_sNew]; decide))⟩
      hG3_chk_emp hS3_chk_iff
    change (majorGCFuel twoSlotTG (allSurvivorOp twoSlotTG) (σ3_chk.liveIds.length + 1) σ3_chk).1 = _
    unfold majorGCFuel
    simp only [show ¬ (σ3_chk.sNew = [] ∧ σ3_chk.sOld = []) by simp [hσ3_chk_sNew], ite_false, hr, ite_true]
  have hM3_frc : ∀ v, markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False)) v ↔ (v = 0 ∨ v = 1) := by
    intro v; constructor
    · rintro ⟨s, hs, _, hreach⟩
      have hs01 : s = 0 ∨ s = 1 := by
        rcases hs with (hsn | hso) | ⟨hF, _⟩
        · rw [hσ3_frc_sNew] at hsn; simp at hsn; exact hsn.elim Or.inr Or.inl
        · rw [hσ3_frc_sOld] at hso; cases hso
        · cases hF
      have hwalk : ∀ a b, Reach (σ3_frc.G_cyc twoSlotTG) a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
        intro a b hr; induction hr with
        | refl => exact id
        | step hadj _ ih =>
          intro _; obtain ⟨e, he, _, hd⟩ := hadj
          rcases (h3_frc_Gcyc e).mp he with rfl | rfl <;> apply ih <;> simp [hd.symm]
      exact hwalk s v hreach hs01
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl (Or.inl (by rw [hσ3_frc_sNew]; decide)),
          by simp [SafeState.isCycObj, hσ3_frc_h0, emptyRec, twoSlotTG_mayCycle1], Reach.refl 0⟩
      · exact ⟨1, Or.inl (Or.inl (by rw [hσ3_frc_sNew]; decide)),
          by simp [SafeState.isCycObj, hσ3_frc_h1, emptyRec, twoSlotTG_mayCycle1], Reach.refl 1⟩
  letI dM3_frc : DecidablePred (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False))) := decPred _
  have hD3_frc : ∀ v, rescueD twoSlotTG σ3_frc
      (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False))) v ↔ (v = 0 ∨ v = 1) := by
    intro v; constructor
    · intro hD; exact (hM3_frc v).mp (rescueD_subset_M hD)
    · rintro (rfl | rfl)
      · have htr : trialRc twoSlotTG σ3_frc (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False))) 0 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_frc ((hM3_frc 0).mpr (Or.inl rfl)), hσ3_frc_roots, (hpre_heap_lt 0 (by omega)).2]; omega
        exact rescueD0_subset_rescueD ⟨(hM3_frc 0).mpr (Or.inl rfl), htr⟩
      · have htr : trialRc twoSlotTG σ3_frc (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False))) 1 > 0 := by
          rw [lemma_2_5_trialRc_exact hwf3_frc ((hM3_frc 1).mpr (Or.inr rfl)), hσ3_frc_roots, (hpre_heap_lt 1 (by omega)).2]; omega
        exact rescueD0_subset_rescueD ⟨(hM3_frc 1).mpr (Or.inr rfl), htr⟩
  have hG3_frc_emp : ∀ v ∈ σ3_frc.liveIds, ¬ whiteGamma twoSlotTG σ3_frc
      (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False))) v :=
    fun v _ ⟨hM, hnotD⟩ => hnotD ((hD3_frc v).mpr ((hM3_frc v).mp hM))
  have hS3_frc_iff : ∀ v,
      ((roundSOld1 σ3_frc true v ∧ ¬ rescueD twoSlotTG σ3_frc (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False))) v) ∨
        (allSurvivorOp twoSlotTG).select σ3_frc (roundW0 σ3_frc true)
          (rescueD twoSlotTG σ3_frc (markGrayM twoSlotTG σ3_frc (roundSeeds twoSlotTG σ3_frc true (fun _ => False))))
          (roundSOld1 σ3_frc true) v) ↔ (v = 0 ∨ v = 1) := by
    intro v; simp only [roundSOld1, ite_true, false_and, false_or, allSurvivorOp]; exact hD3_frc v
  have hσ4_frc_eq : σ4_frc = phase2bState σ3_frc true (fun v => v = 0 ∨ v = 1) := by
    have hr := obs_collectRound_eval_zero (allSurvivorOp twoSlotTG) true (fun _ => False) (fun v => v = 0 ∨ v = 1)
      ⟨1, hσ3_frc_live.symm ▸ (hpre_live_iff 1).mpr (by omega), Or.inl (Or.inl (by rw [hσ3_frc_sNew]; decide))⟩
      hG3_frc_emp hS3_frc_iff
    change (majorGCFuel twoSlotTG (allSurvivorOp twoSlotTG) (σ3_frc.liveIds.length + 1) σ3_frc).1 = _
    unfold majorGCFuel
    simp only [show ¬ (σ3_frc.sNew = [] ∧ σ3_frc.sOld = []) by simp [hσ3_frc_sNew], ite_false, hr, ite_true]
  -- `WF` and `HeapWitnessEquiv` at Step ②
  have hwf4_chk : WF twoSlotTG σ4_chk := (theorem_2_majorGC_sound (allSurvivorOp twoSlotTG) hwf3_chk).wf'
  have hwf4_frc : WF twoSlotTG σ4_frc := (theorem_2_majorGC_sound (allSurvivorOp twoSlotTG) hwf3_frc).wf'
  have heq3 : HeapWitnessEquiv twoSlotTG σ3_chk σ3_frc :=
    execStoreCopy_heapWitnessEquiv
      (execStoreCopy_heapWitnessEquiv (HeapWitnessEquiv.refl twoSlotTG σ_pre) 0 0 (Val.ptr 1) .elide .barrier)
      1 0 (Val.ptr 0) .barrier .barrier
  have heq4 : HeapWitnessEquiv twoSlotTG σ4_chk σ4_frc :=
    majorGC_heapWitnessEquiv (allSurvivorOp twoSlotTG) (allSurvivorOp twoSlotTG) hwf3_chk hwf3_frc heq3
  have hσ4_chk_wIds : σ4_chk.weakIds = [] := (congrArg SafeState.weakIds hσ4_chk_eq).trans hσ3_chk_wIds
  have hσ4_frc_wIds : σ4_frc.weakIds = [] := (congrArg SafeState.weakIds hσ4_frc_eq).trans hσ3_frc_wIds
  have hfW_chk : (0 : WeakId) ∉ σ4_chk.weakIds := by rw [hσ4_chk_wIds]; simp
  have hfW_frc : (0 : WeakId) ∉ σ4_frc.weakIds := by rw [hσ4_frc_wIds]; simp
  refine ⟨hfW_chk, hfW_frc, ?_⟩
  let σ5_chk := execWeakDowngrade σ4_chk 0 0 hfW_chk
  let σ5_frc := execWeakDowngrade σ4_frc 0 0 hfW_frc
  let σ6_chk := execStoreCopy twoSlotTG σ5_chk 0 1 (Val.ptr 1) .barrier
  let σ6_frc := execStoreCopy twoSlotTG σ5_frc 0 1 (Val.ptr 1) .barrier
  let σ7_chk := execDropRoot twoSlotTG σ6_chk 0
  let σ7_frc := execDropRoot twoSlotTG σ6_frc 0
  let σ8_chk := execDropRoot twoSlotTG σ7_chk 1
  let σ8_frc := execDropRoot twoSlotTG σ7_frc 1
  let σ_pad_chk := padBarrierStores twoSlotTG 2 3 k σ8_chk
  let σ_pad_frc := padBarrierStores twoSlotTG 2 3 k σ8_frc
  let σ_auto_chk := if σ_pad_chk.sNew.length ≥ N then (minorGC twoSlotTG U σ_pad_chk).1 else σ_pad_chk
  let σ_auto_frc := if σ_pad_frc.sNew.length ≥ N then (minorGC twoSlotTG U σ_pad_frc).1 else σ_pad_frc
  have hσ4_chk_sNew : σ4_chk.sNew = [] := congrArg SafeState.sNew hσ4_chk_eq
  have hσ4_frc_sNew : σ4_frc.sNew = [] := congrArg SafeState.sNew hσ4_frc_eq
  have hσ4_chk_sOld_iff : ∀ (o : Nat), o ∈ σ4_chk.sOld ↔ (o = 0 ∨ o = 1) := by
    intro o; rw [hσ4_chk_eq]; simp only [phase2bState, List.mem_filter, decide_eq_true_eq, hσ3_chk_live, hpre_live_iff]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hσ4_frc_sOld_iff : ∀ (o : Nat), o ∈ σ4_frc.sOld ↔ (o = 0 ∨ o = 1) := by
    intro o; rw [hσ4_frc_eq]; simp only [phase2bState, List.mem_filter, decide_eq_true_eq, hσ3_frc_live, hpre_live_iff]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hσ4_chk_live : σ4_chk.liveIds = σ_pre.liveIds := (congrArg SafeState.liveIds hσ4_chk_eq).trans hσ3_chk_live
  have hσ4_frc_live : σ4_frc.liveIds = σ_pre.liveIds := (congrArg SafeState.liveIds hσ4_frc_eq).trans hσ3_frc_live
  have hσ4_chk_roots : σ4_chk.roots = σ_pre.roots := (congrArg SafeState.roots hσ4_chk_eq).trans hσ3_chk_roots
  have hσ4_frc_roots : σ4_frc.roots = σ_pre.roots := (congrArg SafeState.roots hσ4_frc_eq).trans hσ3_frc_roots
  have hσ4_chk_h0 : σ4_chk.heap 0 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s, inWitness := true } := by
    rw [hσ4_chk_eq]; simp [phase2bState, hσ3_chk_h0]
  have hσ4_chk_h1 : σ4_chk.heap 1 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ4_chk_eq]; simp [phase2bState, hσ3_chk_h1]
  have hσ4_frc_h0 : σ4_frc.heap 0 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s, inWitness := true } := by
    rw [hσ4_frc_eq]; simp [phase2bState, hσ3_frc_h0]
  have hσ4_frc_h1 : σ4_frc.heap 1 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ4_frc_eq]; simp [phase2bState, hσ3_frc_h1]
  have hσ4_chk_hge2 : ∀ (o : Nat), 2 ≤ o → o < N + 2 → σ4_chk.heap o = some emptyRec := by
    intro o h1 h2; rw [hσ4_chk_eq]; simp [phase2bState, hσ3_chk_hge2 o h1 h2, show o ≠ 0 by omega, show o ≠ 1 by omega, emptyRec]
  have hσ4_frc_hge2 : ∀ (o : Nat), 2 ≤ o → o < N + 2 → σ4_frc.heap o = some emptyRec := by
    intro o h1 h2; rw [hσ4_frc_eq]; simp [phase2bState, hσ3_frc_hge2 o h1 h2, show o ≠ 0 by omega, show o ≠ 1 by omega, emptyRec]
  -- Step ②b: `execWeakDowngrade`
  have hσ5_chk_eq := execWeakDowngrade_of_nil (o := 0) (cb := 0) hσ4_chk_wIds hfW_chk
  have hσ5_frc_eq := execWeakDowngrade_of_nil (o := 0) (cb := 0) hσ4_frc_wIds hfW_frc
  have hwf5_chk : WF twoSlotTG σ5_chk := by
    have hsw := theorem_1_arc_preservation hwf4_chk.toStructural
      (MutatorStep.weakDowngrade (o := 0) (cbFresh := 0) (by simp [SafeState.isArc, hσ4_chk_h0, emptyRec]) hfW_chk)
    apply hsw.toWF; intro v hcyc
    have hsub : ∀ e ∈ (inducedSubgraph (σ5_chk.G_heap twoSlotTG) (fun x => ¬ σ5_chk.witnesses x)).edges,
        e ∈ (inducedSubgraph (σ4_chk.G_heap twoSlotTG) (fun x => ¬ σ4_chk.witnesses x)).edges := by
      intro e he; cases e with | mk src slot dst =>
      obtain ⟨he0, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
      obtain ⟨r, hr, hs_slot, hval, hdl⟩ := SafeState.mem_heapEdges_iff.mp he0
      dsimp only at hr hs_slot hval hdl hns hnd ⊢
      change (execWeakDowngrade σ4_chk 0 0 hfW_chk).heap src = some r at hr
      change dst ∈ (execWeakDowngrade σ4_chk 0 0 hfW_chk).liveIds at hdl
      change ¬ (execWeakDowngrade σ4_chk 0 0 hfW_chk).witnesses src at hns
      change ¬ (execWeakDowngrade σ4_chk 0 0 hfW_chk).witnesses dst at hnd
      rw [hσ5_chk_eq] at hr hdl hns hnd
      have he4 : ⟨src, slot, dst⟩ ∈ (σ4_chk.G_heap twoSlotTG).edges := by
        simp only [SafeState.updateObj] at hr
        by_cases h0 : src = 0
        · subst h0; simp only [ite_true, Option.map_eq_some_iff] at hr
          obtain ⟨r0, hr0, rfl⟩ := hr; exact SafeState.mem_heapEdges_iff.mpr ⟨r0, hr0, hs_slot, hval, hdl⟩
        · simp only [h0, ite_false] at hr; exact SafeState.mem_heapEdges_iff.mpr ⟨r, hr, hs_slot, hval, hdl⟩
      exact mem_inducedSubgraph_edges.mpr ⟨he4, hns, hnd⟩
    exact hwf4_chk.i5_dfvs v (hcyc.mono hsub)
  have hwf5_frc : WF twoSlotTG σ5_frc := by
    have hsw := theorem_1_arc_preservation hwf4_frc.toStructural
      (MutatorStep.weakDowngrade (o := 0) (cbFresh := 0) (by simp [SafeState.isArc, hσ4_frc_h0, emptyRec]) hfW_frc)
    apply hsw.toWF; intro v hcyc
    have hsub : ∀ e ∈ (inducedSubgraph (σ5_frc.G_heap twoSlotTG) (fun x => ¬ σ5_frc.witnesses x)).edges,
        e ∈ (inducedSubgraph (σ4_frc.G_heap twoSlotTG) (fun x => ¬ σ4_frc.witnesses x)).edges := by
      intro e he; cases e with | mk src slot dst =>
      obtain ⟨he0, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
      obtain ⟨r, hr, hs_slot, hval, hdl⟩ := SafeState.mem_heapEdges_iff.mp he0
      dsimp only at hr hs_slot hval hdl hns hnd ⊢
      change (execWeakDowngrade σ4_frc 0 0 hfW_frc).heap src = some r at hr
      change dst ∈ (execWeakDowngrade σ4_frc 0 0 hfW_frc).liveIds at hdl
      change ¬ (execWeakDowngrade σ4_frc 0 0 hfW_frc).witnesses src at hns
      change ¬ (execWeakDowngrade σ4_frc 0 0 hfW_frc).witnesses dst at hnd
      rw [hσ5_frc_eq] at hr hdl hns hnd
      have he4 : ⟨src, slot, dst⟩ ∈ (σ4_frc.G_heap twoSlotTG).edges := by
        simp only [SafeState.updateObj] at hr
        by_cases h0 : src = 0
        · subst h0; simp only [ite_true, Option.map_eq_some_iff] at hr
          obtain ⟨r0, hr0, rfl⟩ := hr; exact SafeState.mem_heapEdges_iff.mpr ⟨r0, hr0, hs_slot, hval, hdl⟩
        · simp only [h0, ite_false] at hr; exact SafeState.mem_heapEdges_iff.mpr ⟨r, hr, hs_slot, hval, hdl⟩
      exact mem_inducedSubgraph_edges.mpr ⟨he4, hns, hnd⟩
    exact hwf4_frc.i5_dfvs v (hcyc.mono hsub)
  have hflag4_chk : ∀ c wr x r, σ4_chk.weakCB c = some wr → wr.target = some x →
      σ4_chk.heap x = some r → r.hasWeak = true := by
    intro c wr x r hcb _ _; have hc := (σ4_chk.weakCB_dom c).mp (by simp [hcb]); rw [hσ4_chk_wIds] at hc; cases hc
  have heq5 : HeapWitnessEquiv twoSlotTG σ5_chk σ5_frc :=
    execWeakDowngrade_heapWitnessEquiv hwf4_chk hflag4_chk heq4 0 0 hfW_chk hfW_frc
  -- Step ③a: `a.g = b` (`0.1 = ptr 1`, `.barrier` on both) — `0 ∈ sOld` on BOTH sides!
  have hσ5_chk_live : σ5_chk.liveIds = σ_pre.liveIds := (congrArg SafeState.liveIds hσ5_chk_eq).trans hσ4_chk_live
  have hσ5_frc_live : σ5_frc.liveIds = σ_pre.liveIds := (congrArg SafeState.liveIds hσ5_frc_eq).trans hσ4_frc_live
  have hσ5_chk_roots : σ5_chk.roots = σ_pre.roots := (congrArg SafeState.roots hσ5_chk_eq).trans hσ4_chk_roots
  have hσ5_frc_roots : σ5_frc.roots = σ_pre.roots := (congrArg SafeState.roots hσ5_frc_eq).trans hσ4_frc_roots
  have hσ5_chk_sNew : σ5_chk.sNew = [] := (congrArg SafeState.sNew hσ5_chk_eq).trans hσ4_chk_sNew
  have hσ5_frc_sNew : σ5_frc.sNew = [] := (congrArg SafeState.sNew hσ5_frc_eq).trans hσ4_frc_sNew
  have hσ5_chk_sOld : σ5_chk.sOld = σ4_chk.sOld := by
    change (execWeakDowngrade σ4_chk 0 0 hfW_chk).sOld = _; rw [hσ5_chk_eq]; rfl
  have hσ5_frc_sOld : σ5_frc.sOld = σ4_frc.sOld := by
    change (execWeakDowngrade σ4_frc 0 0 hfW_frc).sOld = _; rw [hσ5_frc_eq]; rfl
  have hσ5_chk_wCB0 : σ5_chk.weakCB 0 = some ⟨some 0, 1⟩ := by
    change (execWeakDowngrade σ4_chk 0 0 hfW_chk).weakCB 0 = _; rw [hσ5_chk_eq]; simp
  have hσ5_frc_wCB0 : σ5_frc.weakCB 0 = some ⟨some 0, 1⟩ := by
    change (execWeakDowngrade σ4_frc 0 0 hfW_frc).weakCB 0 = _; rw [hσ5_frc_eq]; simp
  have hσ5_chk_h0 : σ5_chk.heap 0 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s, hasWeak := true, inWitness := true } := by
    change (execWeakDowngrade σ4_chk 0 0 hfW_chk).heap 0 = _; rw [hσ5_chk_eq]; simp [SafeState.updateObj, hσ4_chk_h0]
  have hσ5_chk_h1 : σ5_chk.heap 1 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    change (execWeakDowngrade σ4_chk 0 0 hfW_chk).heap 1 = _; rw [hσ5_chk_eq]; simp [SafeState.updateObj, hσ4_chk_h1]
  have hσ5_frc_h0 : σ5_frc.heap 0 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 1) else emptyRec.slots s, hasWeak := true, inWitness := true } := by
    change (execWeakDowngrade σ4_frc 0 0 hfW_frc).heap 0 = _; rw [hσ5_frc_eq]; simp [SafeState.updateObj, hσ4_frc_h0]
  have hσ5_frc_h1 : σ5_frc.heap 1 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    change (execWeakDowngrade σ4_frc 0 0 hfW_frc).heap 1 = _; rw [hσ5_frc_eq]; simp [SafeState.updateObj, hσ4_frc_h1]
  have hwf6_chk : WF twoSlotTG σ6_chk :=
    (storeCopy_barrier_preserves_wf hwf5_chk (u := 0) (s := 1) (y := Val.ptr 1)
      hσ5_chk_h0 (by decide) (fun v hv => by cases hv; rw [hσ5_chk_live]; exact (hpre_live_iff 1).mpr (by omega))
      (twoSlotTG_storeTypeCompat (by rw [hσ5_chk_h0]; rfl) (fun v hv => by cases hv; rw [hσ5_chk_h1]; rfl))
      (receiverExternalRootAnchor_of_direct_root (hσ5_chk_live.symm ▸ (hpre_live_iff 0).mpr (by omega))
        (by rw [hσ5_chk_roots, (hpre_heap_lt 0 (by omega)).2]; exact Nat.le_refl 1))
      (fun _ _ => by unfold SafeState.isCycObj; rw [hσ5_chk_h0]; exact twoSlotTG_mayCycle1)).1
  have hwf6_frc : WF twoSlotTG σ6_frc :=
    (storeCopy_barrier_preserves_wf hwf5_frc (u := 0) (s := 1) (y := Val.ptr 1)
      hσ5_frc_h0 (by decide) (fun v hv => by cases hv; rw [hσ5_frc_live]; exact (hpre_live_iff 1).mpr (by omega))
      (twoSlotTG_storeTypeCompat (by rw [hσ5_frc_h0]; rfl) (fun v hv => by cases hv; rw [hσ5_frc_h1]; rfl))
      (receiverExternalRootAnchor_of_direct_root (hσ5_frc_live.symm ▸ (hpre_live_iff 0).mpr (by omega))
        (by rw [hσ5_frc_roots, (hpre_heap_lt 0 (by omega)).2]; exact Nat.le_refl 1))
      (fun _ _ => by unfold SafeState.isCycObj; rw [hσ5_frc_h0]; exact twoSlotTG_mayCycle1)).1
  have hσ6_chk_eq : σ6_chk = (σ5_chk.setRc 1 3).setSlot 0 1 (Val.ptr 1) := by
    change execStoreCopy twoSlotTG σ5_chk 0 1 (Val.ptr 1) .barrier = _
    rw [execStoreCopy_null_slot hσ5_chk_h0 hσ5_chk_h1 rfl (by simp [hnull_empty1])]
    unfold micro5_witnessBarrier
    have hcyc0 : ((σ5_chk.setRc 1 3).setSlot 0 1 (Val.ptr 1)).isCycObj twoSlotTG 0 = true := by
      simp [SafeState.isCycObj, SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ5_chk_h0, emptyRec, twoSlotTG_mayCycle1]
    simp only [hcyc0, ite_true]
    unfold SafeState.recordWitness
    have hin : 0 ∈ ((σ5_chk.setRc 1 3).setSlot 0 1 (Val.ptr 1)).sOld := by
      change 0 ∈ σ5_chk.sOld; rw [hσ5_chk_sOld]; exact (hσ4_chk_sOld_iff 0).mpr (Or.inl rfl)
    simp [hin]
  have hσ6_frc_eq : σ6_frc = (σ5_frc.setRc 1 3).setSlot 0 1 (Val.ptr 1) := by
    change execStoreCopy twoSlotTG σ5_frc 0 1 (Val.ptr 1) .barrier = _
    rw [execStoreCopy_null_slot hσ5_frc_h0 hσ5_frc_h1 rfl (by simp [hnull_empty1])]
    unfold micro5_witnessBarrier
    have hcyc0 : ((σ5_frc.setRc 1 3).setSlot 0 1 (Val.ptr 1)).isCycObj twoSlotTG 0 = true := by
      simp [SafeState.isCycObj, SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ5_frc_h0, emptyRec, twoSlotTG_mayCycle1]
    simp only [hcyc0, ite_true]
    unfold SafeState.recordWitness
    have hin : 0 ∈ ((σ5_frc.setRc 1 3).setSlot 0 1 (Val.ptr 1)).sOld := by
      change 0 ∈ σ5_frc.sOld; rw [hσ5_frc_sOld]; exact (hσ4_frc_sOld_iff 0).mpr (Or.inl rfl)
    simp [hin]
  have hσ6_chk_sNew : σ6_chk.sNew = [] := (congrArg SafeState.sNew hσ6_chk_eq).trans hσ5_chk_sNew
  have hσ6_chk_sOld : σ6_chk.sOld = σ4_chk.sOld := (congrArg SafeState.sOld hσ6_chk_eq).trans hσ5_chk_sOld
  have hσ6_frc_sNew : σ6_frc.sNew = [] := (congrArg SafeState.sNew hσ6_frc_eq).trans hσ5_frc_sNew
  have hσ6_frc_sOld : σ6_frc.sOld = σ4_frc.sOld := (congrArg SafeState.sOld hσ6_frc_eq).trans hσ5_frc_sOld
  have hσ6_chk_live : σ6_chk.liveIds = σ_pre.liveIds := (congrArg SafeState.liveIds hσ6_chk_eq).trans hσ5_chk_live
  have hσ6_frc_live : σ6_frc.liveIds = σ_pre.liveIds := (congrArg SafeState.liveIds hσ6_frc_eq).trans hσ5_frc_live
  have hσ6_chk_wCB0 : σ6_chk.weakCB 0 = some ⟨some 0, 1⟩ := (congrArg (fun s => s.weakCB 0) hσ6_chk_eq).trans hσ5_chk_wCB0
  have hσ6_frc_wCB0 : σ6_frc.weakCB 0 = some ⟨some 0, 1⟩ := (congrArg (fun s => s.weakCB 0) hσ6_frc_eq).trans hσ5_frc_wCB0
  have hσ6_chk_h0 : σ6_chk.heap 0 =
      some { emptyRec with rc := 2, slots := fun s => if s = 1 then some (Val.ptr 1) else if s = 0 then some (Val.ptr 1) else emptyRec.slots s, hasWeak := true, inWitness := true } := by
    rw [hσ6_chk_eq]; simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ5_chk_h0]
  have hσ6_chk_h1 : σ6_chk.heap 1 =
      some { emptyRec with rc := 3, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ6_chk_eq]; simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ5_chk_h1]
  have hσ6_frc_h0 : σ6_frc.heap 0 =
      some { emptyRec with rc := 2, slots := fun s => if s = 1 then some (Val.ptr 1) else if s = 0 then some (Val.ptr 1) else emptyRec.slots s, hasWeak := true, inWitness := true } := by
    rw [hσ6_frc_eq]; simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ5_frc_h0]
  have hσ6_frc_h1 : σ6_frc.heap 1 =
      some { emptyRec with rc := 3, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ6_frc_eq]; simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hσ5_frc_h1]
  -- Step ③b: `dropRoot 0`, `dropRoot 1`
  have hσ7_chk_eq : σ7_chk = (σ6_chk.decRoot 0).setRc 0 1 := execDropRoot_rc_gt_one hσ6_chk_h0 rfl (by decide)
  have hσ7_frc_eq : σ7_frc = (σ6_frc.decRoot 0).setRc 0 1 := execDropRoot_rc_gt_one hσ6_frc_h0 rfl (by decide)
  have hσ7_chk_h1 : σ7_chk.heap 1 =
      some { emptyRec with rc := 3, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ7_chk_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hσ6_chk_h1]
  have hσ7_frc_h1 : σ7_frc.heap 1 =
      some { emptyRec with rc := 3, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ7_frc_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hσ6_frc_h1]
  have hσ8_chk_eq : σ8_chk = (σ7_chk.decRoot 1).setRc 1 2 := execDropRoot_rc_gt_one hσ7_chk_h1 rfl (by decide)
  have hσ8_frc_eq : σ8_frc = (σ7_frc.decRoot 1).setRc 1 2 := execDropRoot_rc_gt_one hσ7_frc_h1 rfl (by decide)
  have hdrop_pres_wf : ∀ (σ : SafeState) (o : ObjId) (r : ObjRecord),
      WF twoSlotTG σ → σ.roots o ≥ 1 → σ.heap o = some r → r.immortal = false → r.rc > 1 →
      WF twoSlotTG (execDropRoot twoSlotTG σ o) := by
    intro σ o r hwf hrt hr himm hrc
    have hsw := theorem_1_arc_preservation hwf.toStructural (MutatorStep.dropRoot hrt)
    apply hsw.toWF; have heq := execDropRoot_rc_gt_one (TG := twoSlotTG) hr himm hrc; rw [heq]; intro v hcyc
    have hsub : ∀ e ∈ (inducedSubgraph (((σ.decRoot o).setRc o (r.rc - 1)).G_heap twoSlotTG)
          (fun x => ¬ ((σ.decRoot o).setRc o (r.rc - 1)).witnesses x)).edges,
        e ∈ (inducedSubgraph (σ.G_heap twoSlotTG) (fun x => ¬ σ.witnesses x)).edges := by
      intro e he; cases e with | mk src slot dst =>
      obtain ⟨he0, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
      obtain ⟨rs, hrs, hs_slot, hval, hdl⟩ := SafeState.mem_heapEdges_iff.mp he0
      dsimp only at hrs hs_slot hval hdl hns hnd ⊢
      simp only [SafeState.setRc, SafeState.updateObj, SafeState.decRoot] at hrs hdl
      have he_orig : ⟨src, slot, dst⟩ ∈ (σ.G_heap twoSlotTG).edges := by
        by_cases hso : src = o
        · subst hso; simp only [ite_true, Option.map_eq_some_iff] at hrs
          obtain ⟨r0, hr0, rfl⟩ := hrs; exact SafeState.mem_heapEdges_iff.mpr ⟨r0, hr0, hs_slot, hval, hdl⟩
        · simp only [hso, ite_false] at hrs; exact SafeState.mem_heapEdges_iff.mpr ⟨rs, hrs, hs_slot, hval, hdl⟩
      exact mem_inducedSubgraph_edges.mpr ⟨he_orig, hns, hnd⟩
    exact hwf.i5_dfvs v (hcyc.mono hsub)
  have hσ6_chk_rt : σ6_chk.roots = σ_pre.roots := (congrArg SafeState.roots hσ6_chk_eq).trans hσ5_chk_roots
  have hσ6_frc_rt : σ6_frc.roots = σ_pre.roots := (congrArg SafeState.roots hσ6_frc_eq).trans hσ5_frc_roots
  have hσ7_chk_rt1 : σ7_chk.roots 1 = 1 := by
    have h1 := congrArg (fun s => s.roots 1) hσ7_chk_eq
    change σ7_chk.roots 1 = (σ6_chk.decRoot 0).roots 1 at h1
    rw [h1]; simp only [SafeState.decRoot, show (1 : Nat) ≠ 0 by decide, ite_false, hσ6_chk_rt]
    exact (hpre_heap_lt 1 (by omega)).2
  have hσ7_frc_rt1 : σ7_frc.roots 1 = 1 := by
    have h1 := congrArg (fun s => s.roots 1) hσ7_frc_eq
    change σ7_frc.roots 1 = (σ6_frc.decRoot 0).roots 1 at h1
    rw [h1]; simp only [SafeState.decRoot, show (1 : Nat) ≠ 0 by decide, ite_false, hσ6_frc_rt]
    exact (hpre_heap_lt 1 (by omega)).2
  have hwf7_chk : WF twoSlotTG σ7_chk :=
    hdrop_pres_wf σ6_chk 0 _ hwf6_chk (by rw [hσ6_chk_rt, (hpre_heap_lt 0 (by omega)).2]; exact Nat.le_refl 1) hσ6_chk_h0 rfl (by decide)
  have hwf8_chk : WF twoSlotTG σ8_chk :=
    hdrop_pres_wf σ7_chk 1 _ hwf7_chk (by rw [hσ7_chk_rt1]; exact Nat.le_refl 1) hσ7_chk_h1 rfl (by decide)
  have hwf7_frc : WF twoSlotTG σ7_frc :=
    hdrop_pres_wf σ6_frc 0 _ hwf6_frc (by rw [hσ6_frc_rt, (hpre_heap_lt 0 (by omega)).2]; exact Nat.le_refl 1) hσ6_frc_h0 rfl (by decide)
  have hwf8_frc : WF twoSlotTG σ8_frc :=
    hdrop_pres_wf σ7_frc 1 _ hwf7_frc (by rw [hσ7_frc_rt1]; exact Nat.le_refl 1) hσ7_frc_h1 rfl (by decide)
  have heq8 : HeapWitnessEquiv twoSlotTG σ8_chk σ8_frc :=
    execDropRoot_heapWitnessEquiv
      (execDropRoot_heapWitnessEquiv
        (execStoreCopy_heapWitnessEquiv heq5 0 1 (Val.ptr 1) .barrier .barrier) 0) 1
  have hσ8_chk_live : σ8_chk.liveIds = σ_pre.liveIds :=
    (congrArg SafeState.liveIds hσ8_chk_eq).trans ((congrArg SafeState.liveIds hσ7_chk_eq).trans hσ6_chk_live)
  have hσ8_frc_live : σ8_frc.liveIds = σ_pre.liveIds :=
    (congrArg SafeState.liveIds hσ8_frc_eq).trans ((congrArg SafeState.liveIds hσ7_frc_eq).trans hσ6_frc_live)
  have hσ8_chk_sNew : σ8_chk.sNew = [] :=
    (congrArg SafeState.sNew hσ8_chk_eq).trans ((congrArg SafeState.sNew hσ7_chk_eq).trans hσ6_chk_sNew)
  have hσ8_frc_sNew : σ8_frc.sNew = [] :=
    (congrArg SafeState.sNew hσ8_frc_eq).trans ((congrArg SafeState.sNew hσ7_frc_eq).trans hσ6_frc_sNew)
  have hσ8_chk_sOld : σ8_chk.sOld = σ4_chk.sOld :=
    (congrArg SafeState.sOld hσ8_chk_eq).trans ((congrArg SafeState.sOld hσ7_chk_eq).trans hσ6_chk_sOld)
  have hσ8_frc_sOld : σ8_frc.sOld = σ4_frc.sOld :=
    (congrArg SafeState.sOld hσ8_frc_eq).trans ((congrArg SafeState.sOld hσ7_frc_eq).trans hσ6_frc_sOld)
  have hσ8_chk_sOld_iff : ∀ (o : Nat), o ∈ σ8_chk.sOld ↔ (o = 0 ∨ o = 1) := fun o => hσ8_chk_sOld ▸ hσ4_chk_sOld_iff o
  have hσ8_frc_sOld_iff : ∀ (o : Nat), o ∈ σ8_frc.sOld ↔ (o = 0 ∨ o = 1) := fun o => hσ8_frc_sOld ▸ hσ4_frc_sOld_iff o
  have hσ8_chk_wCB0 : σ8_chk.weakCB 0 = some ⟨some 0, 1⟩ :=
    (congrArg (fun s => s.weakCB 0) hσ8_chk_eq).trans ((congrArg (fun s => s.weakCB 0) hσ7_chk_eq).trans hσ6_chk_wCB0)
  have hσ8_frc_wCB0 : σ8_frc.weakCB 0 = some ⟨some 0, 1⟩ :=
    (congrArg (fun s => s.weakCB 0) hσ8_frc_eq).trans ((congrArg (fun s => s.weakCB 0) hσ7_frc_eq).trans hσ6_frc_wCB0)
  have hσ8_chk_rt : ∀ (o : Nat), σ8_chk.roots o = if o < 2 then 0 else σ_pre.roots o := by
    intro o
    have h8 := congrArg (fun s => s.roots o) hσ8_chk_eq
    have h7 := congrArg (fun s => s.roots o) hσ7_chk_eq
    change σ8_chk.roots o = (σ7_chk.decRoot 1).roots o at h8
    change σ7_chk.roots o = (σ6_chk.decRoot 0).roots o at h7
    rw [h8]; unfold SafeState.decRoot; dsimp only
    by_cases h1 : o = 1
    · subst h1; simp [hσ7_chk_rt1]
    · simp only [h1, ite_false]; rw [h7]; unfold SafeState.decRoot; dsimp only; rw [hσ6_chk_rt]
      by_cases h0 : o = 0
      · subst h0; simp [(hpre_heap_lt 0 (by omega)).2]
      · simp [h0, show ¬ (o < 2) by omega]
  have hσ8_frc_rt : ∀ (o : Nat), σ8_frc.roots o = if o < 2 then 0 else σ_pre.roots o := by
    intro o
    have h8 := congrArg (fun s => s.roots o) hσ8_frc_eq
    have h7 := congrArg (fun s => s.roots o) hσ7_frc_eq
    change σ8_frc.roots o = (σ7_frc.decRoot 1).roots o at h8
    change σ7_frc.roots o = (σ6_frc.decRoot 0).roots o at h7
    rw [h8]; unfold SafeState.decRoot; dsimp only
    by_cases h1 : o = 1
    · subst h1; simp [hσ7_frc_rt1]
    · simp only [h1, ite_false]; rw [h7]; unfold SafeState.decRoot; dsimp only; rw [hσ6_frc_rt]
      by_cases h0 : o = 0
      · subst h0; simp [(hpre_heap_lt 0 (by omega)).2]
      · simp [h0, show ¬ (o < 2) by omega]
  have hσ8_chk_hge2 : ∀ (o : Nat), 2 ≤ o → o < N + 2 → σ8_chk.heap o = some emptyRec := by
    intro o h1 h2
    have hne0 : o ≠ 0 := by omega
    have hne1 : o ≠ 1 := by omega
    have h5o : σ5_chk.heap o = some emptyRec := by
      change (execWeakDowngrade σ4_chk 0 0 hfW_chk).heap o = _
      rw [hσ5_chk_eq]; simp [SafeState.updateObj, hne0, hσ4_chk_hge2 o h1 h2]
    have h6o : σ6_chk.heap o = some emptyRec := by
      rw [hσ6_chk_eq]; simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hne0, hne1, h5o]
    have h7o : σ7_chk.heap o = some emptyRec := by
      rw [hσ7_chk_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hne0, h6o]
    rw [hσ8_chk_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hne1, h7o]
  have hσ8_frc_hge2 : ∀ (o : Nat), 2 ≤ o → o < N + 2 → σ8_frc.heap o = some emptyRec := by
    intro o h1 h2
    have hne0 : o ≠ 0 := by omega
    have hne1 : o ≠ 1 := by omega
    have h5o : σ5_frc.heap o = some emptyRec := by
      change (execWeakDowngrade σ4_frc 0 0 hfW_frc).heap o = _
      rw [hσ5_frc_eq]; simp [SafeState.updateObj, hne0, hσ4_frc_hge2 o h1 h2]
    have h6o : σ6_frc.heap o = some emptyRec := by
      rw [hσ6_frc_eq]; simp [SafeState.setSlot, SafeState.setRc, SafeState.updateObj, hne0, hne1, h5o]
    have h7o : σ7_frc.heap o = some emptyRec := by
      rw [hσ7_frc_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hne0, h6o]
    rw [hσ8_frc_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hne1, h7o]
  have hσ8_chk_h0 : σ8_chk.heap 0 =
      some { emptyRec with rc := 1, slots := fun s => if s = 1 then some (Val.ptr 1) else if s = 0 then some (Val.ptr 1) else emptyRec.slots s, hasWeak := true, inWitness := true } := by
    rw [hσ8_chk_eq, hσ7_chk_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hσ6_chk_h0]
  have hσ8_chk_h1 : σ8_chk.heap 1 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ8_chk_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hσ7_chk_h1]
  have hσ8_frc_h0 : σ8_frc.heap 0 =
      some { emptyRec with rc := 1, slots := fun s => if s = 1 then some (Val.ptr 1) else if s = 0 then some (Val.ptr 1) else emptyRec.slots s, hasWeak := true, inWitness := true } := by
    rw [hσ8_frc_eq, hσ7_frc_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hσ6_frc_h0]
  have hσ8_frc_h1 : σ8_frc.heap 1 =
      some { emptyRec with rc := 2, slots := fun s => if s = 0 then some (Val.ptr 0) else emptyRec.slots s, inWitness := true } := by
    rw [hσ8_frc_eq]; simp [SafeState.setRc, SafeState.updateObj, SafeState.decRoot, hσ7_frc_h1]
  have hσ8_edges_dst2 : ∀ (σ : SafeState),
      σ.liveIds = σ_pre.liveIds →
      (∀ (o : Nat), 2 ≤ o → o < N + 2 → σ.heap o = some emptyRec) →
      ∀ e ∈ (σ.G_heap twoSlotTG).edges, (e.dst : Nat) < 2 → (e.src : Nat) < 2 := by
    intro σ hlive hge2 e he _
    by_cases hlt2 : (e.src : Nat) < 2
    · exact hlt2
    · obtain ⟨r, hr, _, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he
      have hlt : (e.src : Nat) < N + 2 := (hpre_live_iff e.src).mp (hlive ▸ (σ.heap_dom e.src).mp (by simp [hr]))
      rw [hge2 e.src (Nat.le_of_not_lt hlt2) hlt] at hr; cases hr; simp [emptyRec] at hval
  have hpad_chk := padBarrierStores_spec k 3 σ8_chk (by omega) hwf8_chk
    (fun o ho _ => by
      have hlt := (hpre_live_iff o).mp (hσ8_chk_live ▸ ho)
      by_cases h0 : o = 0
      · subst h0; exact ⟨_, hσ8_chk_h0, rfl, rfl⟩
      · by_cases h1 : o = 1
        · subst h1; exact ⟨_, hσ8_chk_h1, rfl, rfl⟩
        · exact ⟨emptyRec, hσ8_chk_hge2 o (by omega) hlt, rfl, rfl⟩)
    (hσ8_chk_live.symm ▸ (hpre_live_iff 2).mpr (by omega))
    (fun o h1 h2 => ⟨by rw [hσ8_chk_rt o]; simp [show ¬ (o < 2) by omega, (hpre_heap_lt o (by omega)).2],
      hσ8_chk_hge2 o (by omega) (by omega)⟩)
    (fun o h1 _ => ⟨by rw [hσ8_chk_sNew]; simp, fun hm => by rcases (hσ8_chk_sOld_iff o).mp hm with rfl | rfl <;> omega⟩)
    (fun o ho => by rw [hσ8_chk_rt o]; simp [ho])
    (fun o ho hmem => by
      rw [hσ8_chk_rt o]; simp [show ¬ (o < 2) by omega]
      exact (hpre_heap_lt o ((hpre_live_iff o).mp (hσ8_chk_live ▸ hmem))).2)
    (hσ8_edges_dst2 σ8_chk hσ8_chk_live hσ8_chk_hge2)
  have hpad_frc := padBarrierStores_spec k 3 σ8_frc (by omega) hwf8_frc
    (fun o ho _ => by
      have hlt := (hpre_live_iff o).mp (hσ8_frc_live ▸ ho)
      by_cases h0 : o = 0
      · subst h0; exact ⟨_, hσ8_frc_h0, rfl, rfl⟩
      · by_cases h1 : o = 1
        · subst h1; exact ⟨_, hσ8_frc_h1, rfl, rfl⟩
        · exact ⟨emptyRec, hσ8_frc_hge2 o (by omega) hlt, rfl, rfl⟩)
    (hσ8_frc_live.symm ▸ (hpre_live_iff 2).mpr (by omega))
    (fun o h1 h2 => ⟨by rw [hσ8_frc_rt o]; simp [show ¬ (o < 2) by omega, (hpre_heap_lt o (by omega)).2],
      hσ8_frc_hge2 o (by omega) (by omega)⟩)
    (fun o h1 _ => ⟨by rw [hσ8_frc_sNew]; simp, fun hm => by rcases (hσ8_frc_sOld_iff o).mp hm with rfl | rfl <;> omega⟩)
    (fun o ho => by rw [hσ8_frc_rt o]; simp [ho])
    (fun o ho hmem => by
      rw [hσ8_frc_rt o]; simp [show ¬ (o < 2) by omega]
      exact (hpre_heap_lt o ((hpre_live_iff o).mp (hσ8_frc_live ▸ hmem))).2)
    (hσ8_edges_dst2 σ8_frc hσ8_frc_live hσ8_frc_hge2)
  obtain ⟨hwf_pc, hlive_pc, hrt_pc, _, hwC_pc, _, hsNlen_pc, _, _, _, _⟩ := hpad_chk
  obtain ⟨hwf_pf, hlive_pf, hrt_pf, _, hwC_pf, _, hsNlen_pf, _, _, _, _⟩ := hpad_frc
  have hpad_heq : ∀ (m s : Nat) {sa sb : SafeState}, HeapWitnessEquiv twoSlotTG sa sb →
      HeapWitnessEquiv twoSlotTG (padBarrierStores twoSlotTG 2 s m sa) (padBarrierStores twoSlotTG 2 s m sb) := by
    intro m; induction m with
    | zero => intro _ _ _ h; exact h
    | succ m ih => intro s sa sb h; exact ih (s + 1) (execStoreCopy_heapWitnessEquiv h s 0 (Val.ptr 2) .barrier .barrier)
  have heq_pad : HeapWitnessEquiv twoSlotTG σ_pad_chk σ_pad_frc := hpad_heq k 3 heq8
  have hsN_chk_Nm1 : σ_pad_chk.sNew.length = N - 1 := by rw [hsNlen_pc, hσ8_chk_sNew]; simp [k]
  have hsN_frc_Nm1 : σ_pad_frc.sNew.length = N - 1 := by rw [hsNlen_pf, hσ8_frc_sNew]; simp [k]
  have hntrig_chk : ¬ (σ_pad_chk.sNew.length ≥ N) := by omega
  have hntrig_frc : ¬ (σ_pad_frc.sNew.length ≥ N) := by omega
  have hauto_chk_eq : σ_auto_chk = σ_pad_chk := by simp [σ_auto_chk, hntrig_chk]
  have hauto_frc_eq : σ_auto_frc = σ_pad_frc := by simp [σ_auto_frc, hntrig_frc]
  have hcb_chk_some : σ_auto_chk.weakCB 0 = some ⟨some 0, 1⟩ := by rw [hauto_chk_eq, hwC_pc, hσ8_chk_wCB0]
  have hcb_frc_some : σ_auto_frc.weakCB 0 = some ⟨some 0, 1⟩ := by rw [hauto_frc_eq, hwC_pf, hσ8_frc_wCB0]
  have hupg_chk : stepWeakUpgradeVal σ_auto_chk 0 = .ptr 0 := by simp [stepWeakUpgradeVal, hcb_chk_some]
  have hupg_frc : stepWeakUpgradeVal σ_auto_frc 0 = .ptr 0 := by simp [stepWeakUpgradeVal, hcb_frc_some]
  refine ⟨hwf_pc, hwf_pf, heq_pad,
    by rw [hlive_pc, hσ8_chk_live, hpre_len],
    by rw [hlive_pf, hσ8_frc_live, hpre_len],
    (hσ4_chk_sOld_iff 0).mpr (Or.inl rfl), (hσ4_chk_sOld_iff 1).mpr (Or.inr rfl), hσ4_chk_sNew,
    (hσ4_frc_sOld_iff 0).mpr (Or.inl rfl), (hσ4_frc_sOld_iff 1).mpr (Or.inr rfl), hσ4_frc_sNew,
    (fun o ho => ⟨by rw [hrt_pc, hσ8_chk_rt o]; simp [ho], by rw [hrt_pf, hσ8_frc_rt o]; simp [ho]⟩),
    (fun o h1 h2 => ⟨by rw [hrt_pc, hσ8_chk_rt o]; simp [show ¬ (o < 2) by omega, (hpre_heap_lt o h2).2],
      by rw [hrt_pf, hσ8_frc_rt o]; simp [show ¬ (o < 2) by omega, (hpre_heap_lt o h2).2]⟩),
    hsN_chk_Nm1, hsN_frc_Nm1, hntrig_chk, hntrig_frc,
    by change 0 ∈ σ_auto_chk.liveIds; rw [hauto_chk_eq, hlive_pc, hσ8_chk_live]; exact (hpre_live_iff 0).mpr (by omega),
    by change 1 ∈ σ_auto_chk.liveIds; rw [hauto_chk_eq, hlive_pc, hσ8_chk_live]; exact (hpre_live_iff 1).mpr (by omega),
    hcb_chk_some, hupg_chk, by rw [hupg_chk]; rfl,
    by change 0 ∈ σ_auto_frc.liveIds; rw [hauto_frc_eq, hlive_pf, hσ8_frc_live]; exact (hpre_live_iff 0).mpr (by omega),
    by change 1 ∈ σ_auto_frc.liveIds; rw [hauto_frc_eq, hlive_pf, hσ8_frc_live]; exact (hpre_live_iff 1).mpr (by omega),
    hcb_frc_some, hupg_frc, by rw [hupg_frc]; rfl⟩

/-- **Exact Runtime Threshold Tightness Specialization (`N = 4096`, `L = 4098`, `allSurvivorOp` at Step ②)**:
    Instantiates `theorem_2A_twoObj_auto_minor_padding_allSurvivorOp_both_true` at `N = 4096`, proving
    that on the exact 4,098-object setup (`a = 0, b = 1, t = 2, pad_0 = 3 .. pad_4094 = 4097`,
    threshold `ssccMinorThreshold 4098 = 4096`), replacing `baseSurvivorOp` by `allSurvivorOp` at Step ②
    causes BOTH checked and forced to reach `|S_new| = 4095 < 4096` after the `4,095` unelided stores,
    so automatic `MinorGC_U` triggers on NEITHER side and `(stepWeakUpgradeVal _ 0 != .null) = true`
    on BOTH sides! -/
theorem theorem_2A_twoObj_auto_minor_padding_4096_allSurvivorOp_both_true (U : SurvivorOperator twoSlotTG) :
    ssccMinorThreshold 4098 = 4096 ∧
    ¬ (4095 ≥ ssccMinorThreshold 4098) ∧
    (∃ (σ_pad_chk σ_pad_frc σ_auto_chk σ_auto_frc : SafeState),
      WF twoSlotTG σ_pad_chk ∧ WF twoSlotTG σ_pad_frc ∧
      HeapWitnessEquiv twoSlotTG σ_pad_chk σ_pad_frc ∧
      σ_pad_chk.liveIds.length = 4098 ∧
      σ_pad_frc.liveIds.length = 4098 ∧
      (∀ (o : Nat), o < 2 → σ_pad_chk.roots o = 0 ∧ σ_pad_frc.roots o = 0) ∧
      (∀ (o : Nat), 2 ≤ o → o < 4098 → σ_pad_chk.roots o = 1 ∧ σ_pad_frc.roots o = 1) ∧
      σ_pad_chk.sNew.length = 4095 ∧
      σ_pad_frc.sNew.length = 4095 ∧
      σ_auto_chk = (if σ_pad_chk.sNew.length ≥ ssccMinorThreshold σ_pad_chk.liveIds.length
        then (minorGC twoSlotTG U σ_pad_chk).1 else σ_pad_chk) ∧
      σ_auto_frc = (if σ_pad_frc.sNew.length ≥ ssccMinorThreshold σ_pad_frc.liveIds.length
        then (minorGC twoSlotTG U σ_pad_frc).1 else σ_pad_frc) ∧
      (stepWeakUpgradeVal σ_auto_chk 0 != .null) = true ∧
      (stepWeakUpgradeVal σ_auto_frc 0 != .null) = true) := by
  have hthr : ssccMinorThreshold 4098 = 4096 := by decide
  refine ⟨hthr, by omega, ?_⟩
  obtain ⟨hfW_chk, hfW_frc, hmain⟩ := theorem_2A_twoObj_auto_minor_padding_allSurvivorOp_both_true 4096 (by omega) U
  obtain ⟨hwf_pc, hwf_pf, heq_pad, hL_c, hL_f, _, _, _, _, _, _, hrt01, hrtge2,
    hN_c, hN_f, _, _, _, _, _, _, htrue_c, _, _, _, _, htrue_f⟩ := hmain
  refine ⟨_, _, _, _, hwf_pc, hwf_pf, heq_pad, hL_c, hL_f, hrt01, hrtge2, hN_c, hN_f, ?_, ?_, htrue_c, htrue_f⟩
  · simp [hL_c, hthr]
  · simp [hL_f, hthr]

/-! ### 10.6 Pointwise Schedule Divergence vs. Varied-Schedule Observation-Set Equality -/

/-- Set of observable return values reachable from initial state `st0` over ALL legal `CoreTrace`
    executions (quantifying over arbitrary safe-point `MinorGC`/`MajorGC` schedules and arbitrary
    admissible `SurvivorOperator`s). -/
def variedScheduleReturnObs (TG : TypeGraph) (oracle : CallOracle) (elideMode : Bool)
    (fn : CoreFunction) (st0 : ExecState) (rv : CoreVal) : Prop :=
  ∃ tr st_f,
    CoreTrace TG oracle elideMode fn tr ∧
    tr.head? = some st0 ∧
    tr.getLast? = some st_f ∧
    st_f.returned = some rv

private theorem cascadeReleaseFuel_weakIds_and_cb0 {TG : TypeGraph} :
    ∀ fuel (σ : SafeState) (Q popped : List ObjId) (pops frees : Nat),
      (cascadeReleaseFuel TG fuel σ Q popped pops frees).1.weakIds = σ.weakIds ∧
      ((σ.weakCB 0 = some ⟨some 0, 1⟩ ∨ σ.weakCB 0 = some ⟨none, 1⟩) →
        (cascadeReleaseFuel TG fuel σ Q popped pops frees).1.weakCB 0 = some ⟨some 0, 1⟩ ∨
        (cascadeReleaseFuel TG fuel σ Q popped pops frees).1.weakCB 0 = some ⟨none, 1⟩) := by
  intro fuel
  induction fuel with
  | zero => intro σ _ _ _ _; exact ⟨rfl, id⟩
  | succ fuel ih =>
    intro σ Q popped pops frees
    cases Q with
    | nil => exact ⟨rfl, id⟩
    | cons z rest =>
      unfold cascadeReleaseFuel cascadeStep
      dsimp only
      split
      · exact ih σ rest _ _ _
      · next rz _ =>
        by_cases hgt : rz.rc > 1
        · simp only [hgt, ite_true]
          exact ih (σ.setRc z (rz.rc - 1)) rest _ _ _
        · simp only [hgt, ite_false]
          have hdel := ih (σ.deleteObj z) (SafeState.arcChildren TG σ z ++ rest) (z :: popped) (pops + 1) (frees + 1)
          refine ⟨hdel.1, fun hcb => hdel.2 ?_⟩
          simp only [SafeState.deleteObj]
          rcases hcb with h1 | h2
          · rw [h1]; by_cases h0z : (0 : ObjId) = z <;> simp [h0z]
          · rw [h2]; exact Or.inr rfl

private theorem collectRound_weakIds_and_cb0 {TG : TypeGraph} (U : SurvivorOperator TG)
    (σ : SafeState) (fullDrain : Bool) (P_extra : ObjId → Prop) :
    (collectRound TG U σ fullDrain P_extra).1.weakIds = σ.weakIds ∧
    ((σ.weakCB 0 = some ⟨some 0, 1⟩ ∨ σ.weakCB 0 = some ⟨none, 1⟩) →
      (collectRound TG U σ fullDrain P_extra).1.weakCB 0 = some ⟨some 0, 1⟩ ∨
      (collectRound TG U σ fullDrain P_extra).1.weakCB 0 = some ⟨none, 1⟩) := by
  unfold collectRound
  dsimp only
  split
  · exact ⟨rfl, id⟩
  · split
    · exact ⟨rfl, id⟩
    · let M := markGrayM TG σ (roundSeeds TG σ fullDrain P_extra)
      letI : DecidablePred M := decPred M
      let Gamma := whiteGamma TG σ M
      letI : DecidablePred Gamma := decPred Gamma
      let S_old2 := fun v => (roundSOld1 σ fullDrain v ∧ ¬ rescueD TG σ M v) ∨
        U.select σ (roundW0 σ fullDrain) (rescueD TG σ M) (roundSOld1 σ fullDrain) v
      let S_old3 := fun v => S_old2 v ∧ ¬ Gamma v
      letI : DecidablePred S_old3 := decPred S_old3
      have hcas := cascadeReleaseFuel_weakIds_and_cb0 (TG := TG)
        ((phase3QExt TG σ Gamma).length + ((phase3WhiteState σ fullDrain S_old3 Gamma).G_heap TG).edges.length)
        (phase3WhiteState σ fullDrain S_old3 Gamma) (phase3QExt TG σ Gamma) [] 0 0
      refine ⟨hcas.1, fun hcb => hcas.2 ?_⟩
      simp only [phase3WhiteState]
      rcases hcb with h1 | h2
      · rw [h1]
        simp only [Option.map_some]
        by_cases hG : Gamma 0 <;> simp [hG]
      · rw [h2]; exact Or.inr rfl

private theorem majorGCFuel_weakIds_and_cb0 {TG : TypeGraph} (U : SurvivorOperator TG) :
    ∀ fuel (σ : SafeState),
      (majorGCFuel TG U fuel σ).1.weakIds = σ.weakIds ∧
      ((σ.weakCB 0 = some ⟨some 0, 1⟩ ∨ σ.weakCB 0 = some ⟨none, 1⟩) →
        (majorGCFuel TG U fuel σ).1.weakCB 0 = some ⟨some 0, 1⟩ ∨
        (majorGCFuel TG U fuel σ).1.weakCB 0 = some ⟨none, 1⟩) := by
  intro fuel
  induction fuel with
  | zero => intro σ; exact ⟨rfl, id⟩
  | succ fuel ih =>
    intro σ
    unfold majorGCFuel
    split
    · exact ⟨rfl, id⟩
    · have hstep := collectRound_weakIds_and_cb0 U σ true (fun _ => False)
      dsimp only
      split
      · exact hstep
      · have hrec := ih (collectRound TG U σ true (fun _ => False)).1
        exact ⟨hrec.1.trans hstep.1, fun hcb => hrec.2 (hstep.2 hcb)⟩

private theorem execStoreCopy_weakIds_and_cb0 (TG : TypeGraph) (σ : SafeState)
    (u : ObjId) (s : SlotId) (y : Val) (π : StoreBarrierPolicy) :
    (execStoreCopy TG σ u s y π).weakIds = σ.weakIds ∧
    ((σ.weakCB 0 = some ⟨some 0, 1⟩ ∨ σ.weakCB 0 = some ⟨none, 1⟩) →
      (execStoreCopy TG σ u s y π).weakCB 0 = some ⟨some 0, 1⟩ ∨
      (execStoreCopy TG σ u s y π).weakCB 0 = some ⟨none, 1⟩) := by
  have hmw : ∀ (σ4 : SafeState),
      (micro5_witnessBarrier TG σ4 u y π).weakIds = σ4.weakIds ∧
      (micro5_witnessBarrier TG σ4 u y π).weakCB = σ4.weakCB := by
    intro σ4; unfold micro5_witnessBarrier
    cases π <;> cases y <;> try exact ⟨rfl, rfl⟩
    dsimp only; split
    · exact ⟨obs_rw_weakIds _ _, obs_rw_weakCB _ _⟩
    · exact ⟨rfl, rfl⟩
  have h1w : (micro3_overwrite (micro1_copy σ y) u s y).weakIds = σ.weakIds ∧
      (micro3_overwrite (micro1_copy σ y) u s y).weakCB = σ.weakCB := by
    unfold micro3_overwrite micro1_copy
    cases y with
    | null | scalar => exact ⟨rfl, rfl⟩
    | ptr v =>
      dsimp only
      split
      · next rv _ => by_cases h : rv.immortal <;> simp [h, SafeState.setSlot, SafeState.setRc, SafeState.updateObj]
      · exact ⟨rfl, rfl⟩
  unfold execStoreCopy
  dsimp only
  have hmw_cur := hmw (micro4_releaseOld TG (micro3_overwrite (micro1_copy σ y) u s y) (micro2_loadOld (micro1_copy σ y) u s))
  rw [hmw_cur.1, hmw_cur.2]
  unfold micro4_releaseOld
  cases micro2_loadOld (micro1_copy σ y) u s with
  | none => exact ⟨h1w.1, fun h => h1w.2 ▸ h⟩
  | some v =>
    cases v with
    | null | scalar => exact ⟨h1w.1, fun h => h1w.2 ▸ h⟩
    | ptr z =>
      dsimp only
      split
      · have hcas := cascadeReleaseFuel_weakIds_and_cb0 (TG := TG)
          (1 + ((micro3_overwrite (micro1_copy σ y) u s y).G_heap TG).edges.length)
          (micro3_overwrite (micro1_copy σ y) u s y) [z] [] 0 0
        exact ⟨hcas.1.trans h1w.1, fun h => hcas.2 (h1w.2 ▸ h)⟩
      · exact ⟨h1w.1, fun h => h1w.2 ▸ h⟩

private theorem execDropRoot_weakIds_and_cb0 (TG : TypeGraph) (σ : SafeState) (o : ObjId) :
    (execDropRoot TG σ o).weakIds = σ.weakIds ∧
    ((σ.weakCB 0 = some ⟨some 0, 1⟩ ∨ σ.weakCB 0 = some ⟨none, 1⟩) →
      (execDropRoot TG σ o).weakCB 0 = some ⟨some 0, 1⟩ ∨
      (execDropRoot TG σ o).weakCB 0 = some ⟨none, 1⟩) := by
  unfold execDropRoot
  dsimp only
  split
  · have hcas := cascadeReleaseFuel_weakIds_and_cb0 (TG := TG)
      (1 + ((σ.decRoot o).G_heap TG).edges.length) (σ.decRoot o) [o] [] 0 0
    exact hcas
  · exact ⟨rfl, id⟩

private def TwoObjTraceInv (st : ExecState) : Prop :=
  st.blk = 0 ∧
  st.idx ≤ 9 ∧
  (st.idx = 0 → st.nextObj = 0) ∧
  (st.idx = 1 → st.nextObj = 1) ∧
  (st.idx ≥ 1 → st.regs 0 = some (.ptr 0)) ∧
  (st.idx ≥ 2 → st.regs 1 = some (.ptr 1)) ∧
  (st.idx < 5 → st.heap.weakIds = [] ∧ st.nextWeak = 0) ∧
  (st.idx ≥ 5 → st.regs 2 = some (.weak 0) ∧
    (st.heap.weakCB 0 = some ⟨some 0, 1⟩ ∨ st.heap.weakCB 0 = some ⟨none, 1⟩)) ∧
  (st.idx ≥ 9 → st.regs 3 = some .null ∨ st.regs 3 = some (.ptr 0)) ∧
  (∀ rv, st.returned = some rv → rv = .null ∨ rv = .ptr 0)

private theorem twoObjTraceInv_init : TwoObjTraceInv twoObjInitExec := by
  refine ⟨rfl, by decide, fun _ => rfl, fun h => (by cases h), fun h => (by dsimp [twoObjInitExec] at h; omega),
    fun h => (by dsimp [twoObjInitExec] at h; omega), fun _ => ⟨rfl, rfl⟩,
    fun h => (by dsimp [twoObjInitExec] at h; omega), fun h => (by dsimp [twoObjInitExec] at h; omega),
    fun _ h => (by cases h)⟩

private theorem twoObjTraceInv_step {oracle : CallOracle} {em : Bool} {st st' : ExecState}
    (hinv : TwoObjTraceInv st)
    (hstep : CoreStep twoSlotTG oracle em twoObjWeakMinorFn st st') :
    TwoObjTraceInv st' := by
  obtain ⟨hblk0, hidx9, hn0, hn1, hr0, hr1, hw_lt5, hw_ge5, hr3, hret_inv⟩ := hinv
  have hstep_inst_case : ∀ {blk : Block} {inst : Inst},
      twoObjWeakMinorFn.blocks[st.blk]? = some blk → blk.insts[st.idx]? = some inst →
      (st.idx = 0 ∧ inst.op = .alloc 1 ∧ inst.dst = some 0) ∨
      (st.idx = 1 ∧ inst.op = .alloc 1 ∧ inst.dst = some 1) ∨
      (st.idx = 2 ∧ inst.op = .fieldStore (.reg 0) 0 (.reg 1) .copy
        (.elide ⟨.reg 0, .reg 1, 2, .freshDisjoint ⟨0, 0⟩ .valueFreshAfterReceiver⟩)) ∨
      (st.idx = 3 ∧ inst.op = .fieldStore (.reg 1) 0 (.reg 0) .copy .barrier) ∨
      (st.idx = 4 ∧ inst.op = .weakDowngrade (.reg 0) ∧ inst.dst = some 2) ∨
      (st.idx = 5 ∧ inst.op = .fieldStore (.reg 0) 1 (.reg 1) .copy .barrier) ∨
      (st.idx = 6 ∧ inst.op = .release (.reg 0)) ∨
      (st.idx = 7 ∧ inst.op = .release (.reg 1)) ∨
      (st.idx = 8 ∧ inst.op = .weakUpgrade (.reg 2) ∧ inst.dst = some 3) := by
    intro blk inst hblk hinst
    rw [hblk0] at hblk; simp [twoObjWeakMinorFn] at hblk; subst hblk
    rcases (show st.idx = 0 ∨ st.idx = 1 ∨ st.idx = 2 ∨ st.idx = 3 ∨ st.idx = 4 ∨
      st.idx = 5 ∨ st.idx = 6 ∨ st.idx = 7 ∨ st.idx = 8 ∨ st.idx = 9 by omega) with
      h | h | h | h | h | h | h | h | h | h <;> rw [h] at hinst <;> simp at hinst
    · subst hinst; exact Or.inl ⟨h, rfl, rfl⟩
    · subst hinst; exact Or.inr (Or.inl ⟨h, rfl, rfl⟩)
    · subst hinst; exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
    · subst hinst; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))
    · subst hinst; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl, rfl⟩))))
    · subst hinst; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))))
    · subst hinst; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))))
    · subst hinst; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))))))
    · subst hinst; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl, rfl⟩)))))))
  have hno_op : ∀ {blk : Block} {inst : Inst} {op : CoreOp},
      twoObjWeakMinorFn.blocks[st.blk]? = some blk → blk.insts[st.idx]? = some inst →
      inst.op = op →
      (∀ t, op ≠ .alloc t) →
      (∀ r s v m a, op ≠ .fieldStore r s v m a) →
      (∀ s, op ≠ .weakDowngrade s) →
      (∀ s, op ≠ .release s) →
      (∀ w, op ≠ .weakUpgrade w) →
      False := by
    intro blk inst op hblk hinst hop ha hf hwd hrel hwu
    rcases hstep_inst_case hblk hinst with
      ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ <;>
      rw [hop] at ho
    · exact ha _ ho
    · exact ha _ ho
    · exact hf _ _ _ _ _ ho
    · exact hf _ _ _ _ _ ho
    · exact hwd _ ho
    · exact hf _ _ _ _ _ ho
    · exact hrel _ ho
    · exact hrel _ ho
    · exact hwu _ ho
  cases hstep with
  | alloc hret hblk hinst hop hdst _ =>
    rcases hstep_inst_case hblk hinst with
      ⟨hi, ho, hd⟩ | ⟨hi, ho, hd⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ <;>
      try (rw [hop] at ho; contradiction)
    · rw [hd] at hdst; cases hdst
      refine ⟨hblk0, by dsimp only; omega, fun h => by dsimp only at h; omega, fun _ => by dsimp only; rw [hn0 hi],
        fun _ => by dsimp only; simp [setReg, hn0 hi], fun h => by dsimp only at h; omega,
        fun _ => hw_lt5 (by omega), fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
        fun _ h => by dsimp only at h; rw [hret] at h; cases h⟩
    · rw [hd] at hdst; cases hdst
      refine ⟨hblk0, by dsimp only; omega, fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
        fun _ => by dsimp only; simp [setReg, hr0 (by omega)], fun _ => by dsimp only; simp [setReg, hn1 hi],
        fun _ => hw_lt5 (by omega), fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
        fun _ h => by dsimp only at h; rw [hret] at h; cases h⟩
  | @fieldStorePtr _ _ recv val slot mode ann u yv hret hblk hinst hop hrecv hval =>
    rcases hstep_inst_case hblk hinst with
      ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨hi, ho⟩ | ⟨hi, ho⟩ | ⟨_, ho, _⟩ | ⟨hi, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ <;>
      try (rw [hop] at ho; contradiction)
    · rw [hop] at ho; cases ho
      have hsc := execStoreCopy_weakIds_and_cb0 twoSlotTG st.heap u 0 yv.toHeapVal
        (effectiveStorePolicy em (.elide ⟨.reg 0, .reg 1, 2, .freshDisjoint ⟨0, 0⟩ .valueFreshAfterReceiver⟩))
      refine ⟨hblk0, by dsimp only; omega, fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
        fun _ => hr0 (by omega), fun _ => hr1 (by omega),
        fun _ => ⟨by change (execStoreCopy _ _ _ _ _ _).weakIds = []; rw [hsc.1, (hw_lt5 (by omega)).1], (hw_lt5 (by omega)).2⟩,
        fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
        fun _ h => by dsimp only at h; rw [hret] at h; cases h⟩
    · rw [hop] at ho; cases ho
      have hsc := execStoreCopy_weakIds_and_cb0 twoSlotTG st.heap u 0 yv.toHeapVal (effectiveStorePolicy em .barrier)
      refine ⟨hblk0, by dsimp only; omega, fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
        fun _ => hr0 (by omega), fun _ => hr1 (by omega),
        fun _ => ⟨by change (execStoreCopy _ _ _ _ _ _).weakIds = []; rw [hsc.1, (hw_lt5 (by omega)).1], (hw_lt5 (by omega)).2⟩,
        fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
        fun _ h => by dsimp only at h; rw [hret] at h; cases h⟩
    · rw [hop] at ho; cases ho
      have hsc := execStoreCopy_weakIds_and_cb0 twoSlotTG st.heap u 1 yv.toHeapVal (effectiveStorePolicy em .barrier)
      have ⟨hr2, hcb0⟩ := hw_ge5 (by omega)
      refine ⟨hblk0, by dsimp only; omega, fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
        fun _ => hr0 (by omega), fun _ => hr1 (by omega),
        fun h => by dsimp only at h; omega,
        fun _ => ⟨hr2, by
          change (execStoreCopy _ _ _ _ _ _).weakCB 0 = _ ∨ (execStoreCopy _ _ _ _ _ _).weakCB 0 = _
          exact hsc.2 hcb0⟩,
        fun h => by dsimp only at h; omega, fun _ h => by dsimp only at h; rw [hret] at h; cases h⟩
  | fieldStoreNull hret hblk hinst hop hrecv _ =>
    rcases hstep_inst_case hblk hinst with
      ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨hi, ho⟩ | ⟨hi, ho⟩ | ⟨_, ho, _⟩ | ⟨hi, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ <;>
      try (rw [hop] at ho; contradiction)
    · rw [hop] at ho; cases ho; simp [evalOperand, hr0 (by omega)] at hrecv
    · rw [hop] at ho; cases ho; simp [evalOperand, hr1 (by omega)] at hrecv
    · rw [hop] at ho; cases ho; simp [evalOperand, hr0 (by omega)] at hrecv
  | @weakDowngradePtr _ _ _ _ o wt hret hblk hinst hop hdst _ heval _ hfreshW =>
    rcases hstep_inst_case hblk hinst with
      ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨hi, ho, hd⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ <;>
      try (rw [hop] at ho; contradiction)
    rw [hop] at ho; cases ho; rw [hd] at hdst; cases hdst
    have ho0 : some (CoreVal.ptr o) = some (CoreVal.ptr 0) := by simpa [evalOperand, hr0 (by omega)] using heval.symm
    cases ho0
    have ⟨hwi, hnw⟩ := hw_lt5 (by omega)
    have hwd_id : (execWeakDowngradeCore st.heap 0 st.nextWeak hfreshW wt st.weakTys st.nextWeak).2.1 = 0 := by
      unfold execWeakDowngradeCore; simp [hwi, hnw]
    have hwd_cb : (execWeakDowngradeCore st.heap 0 st.nextWeak hfreshW wt st.weakTys st.nextWeak).1.weakCB 0 = some ⟨some 0, 1⟩ := by
      unfold execWeakDowngradeCore execWeakDowngrade; simp [hwi, hnw]
    refine ⟨hblk0, by dsimp only; omega, fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
      fun _ => by dsimp only; simp [setReg, hr0 (by omega)], fun _ => by dsimp only; simp [setReg, hr1 (by omega)],
      fun h => by dsimp only at h; omega,
      fun _ => ⟨by dsimp only; simp [setReg, hwd_id], Or.inl hwd_cb⟩,
      fun h => by dsimp only at h; omega, fun _ h => by dsimp only at h; rw [hret] at h; cases h⟩
  | release hret hblk hinst hop heval =>
    rename_i v
    rcases hstep_inst_case hblk hinst with
      ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨hi, ho⟩ | ⟨hi, ho⟩ | ⟨_, ho, _⟩ <;>
      try (rw [hop] at ho; contradiction)
    · rw [hop] at ho; cases ho
      have ⟨hr2, hcb0⟩ := hw_ge5 (by omega)
      have hv : some v = some (CoreVal.ptr 0) := by simpa [evalOperand, hr0 (by omega)] using heval.symm
      cases hv
      have hdr := execDropRoot_weakIds_and_cb0 twoSlotTG st.heap 0
      refine ⟨hblk0, by dsimp only; omega, fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
        fun _ => hr0 (by omega), fun _ => hr1 (by omega), fun h => by dsimp only at h; omega,
        fun _ => ⟨hr2, hdr.2 hcb0⟩, fun h => by dsimp only at h; omega,
        fun _ h => by dsimp only at h; rw [hret] at h; cases h⟩
    · rw [hop] at ho; cases ho
      have ⟨hr2, hcb0⟩ := hw_ge5 (by omega)
      have hv : some v = some (CoreVal.ptr 1) := by simpa [evalOperand, hr1 (by omega)] using heval.symm
      cases hv
      have hdr := execDropRoot_weakIds_and_cb0 twoSlotTG st.heap 1
      refine ⟨hblk0, by dsimp only; omega, fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
        fun _ => hr0 (by omega), fun _ => hr1 (by omega), fun h => by dsimp only at h; omega,
        fun _ => ⟨hr2, hdr.2 hcb0⟩, fun h => by dsimp only at h; omega,
        fun _ h => by dsimp only at h; rw [hret] at h; cases h⟩
  | weakUpgrade hret hblk hinst hop hdst heval =>
    rename_i cb
    rcases hstep_inst_case hblk hinst with
      ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨hi, ho, hd⟩ <;>
      try (rw [hop] at ho; contradiction)
    rw [hop] at ho; cases ho; rw [hd] at hdst; cases hdst
    have ⟨hr2, hcb0⟩ := hw_ge5 (by omega)
    have hcb : some (CoreVal.weak cb) = some (CoreVal.weak 0) := by simpa [evalOperand, hr2] using heval.symm
    cases hcb
    have hval0 : stepWeakUpgradeVal st.heap 0 = .null ∨ stepWeakUpgradeVal st.heap 0 = .ptr 0 := by
      rcases hcb0 with h1 | h2
      · exact Or.inr (by simp [stepWeakUpgradeVal, h1])
      · exact Or.inl (by simp [stepWeakUpgradeVal, h2])
    have hcb_after : (execWeakUpgrade st.heap 0).weakCB 0 = st.heap.weakCB 0 := by
      unfold execWeakUpgrade
      rcases hcb0 with h1 | h2
      · simp only [h1]; unfold execAddRoot; cases st.heap.heap 0 with
        | none => exact h1
        | some r => by_cases hi' : r.immortal <;> simp [hi', SafeState.setRc, SafeState.updateObj, SafeState.incRoot, h1]
      · simp [h2]
    refine ⟨hblk0, by dsimp only; omega, fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
      fun _ => by dsimp only; simp [setReg, hr0 (by omega)], fun _ => by dsimp only; simp [setReg, hr1 (by omega)],
      fun h => by dsimp only at h; omega,
      fun _ => ⟨by dsimp only; simp [setReg, hr2], hcb_after ▸ hcb0⟩,
      fun _ => by dsimp only; rcases hval0 with h | h <;> simp [setReg, h],
      fun _ h => by dsimp only at h; rw [hret] at h; cases h⟩
  | ret hret hblk hend hterm heval =>
    rename_i rv0
    rw [hblk0] at hblk; simp [twoObjWeakMinorFn] at hblk; subst hblk
    simp at hend hterm; subst hterm
    have h3 := hr3 (by omega)
    have hrv : some rv0 = some CoreVal.null ∨ some rv0 = some (CoreVal.ptr 0) := by
      rcases h3 with h3n | h3p
      · exact Or.inl (by simpa [evalOperand, h3n] using heval.symm)
      · exact Or.inr (by simpa [evalOperand, h3p] using heval.symm)
    refine ⟨hblk0, hidx9, hn0, hn1, hr0, hr1, hw_lt5, hw_ge5, hr3, fun rv hrveq => ?_⟩
    cases hrveq
    rcases hrv with h | h
    · cases h; exact Or.inl rfl
    · cases h; exact Or.inr rfl
  | minorGC U hret =>
    have hmc := collectRound_weakIds_and_cb0 U st.heap false (fun _ => False)
    exact ⟨hblk0, hidx9, hn0, hn1, hr0, hr1,
      fun h => ⟨hmc.1.trans (hw_lt5 h).1, (hw_lt5 h).2⟩,
      fun h => ⟨(hw_ge5 h).1, hmc.2 (hw_ge5 h).2⟩, hr3, hret_inv⟩
  | majorGC U hret =>
    have hmc := majorGCFuel_weakIds_and_cb0 U (st.heap.liveIds.length + 1) st.heap
    exact ⟨hblk0, hidx9, hn0, hn1, hr0, hr1,
      fun h => ⟨hmc.1.trans (hw_lt5 h).1, (hw_lt5 h).2⟩,
      fun h => ⟨(hw_ge5 h).1, hmc.2 (hw_ge5 h).2⟩, hr3, hret_inv⟩
  | copy _ hblk hinst hop _ _ => exact absurd (hno_op hblk hinst hop (by intro _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)) id
  | move _ hblk hinst hop _ _ => exact absurd (hno_op hblk hinst hop (by intro _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)) id
  | borrow _ hblk hinst hop _ _ => exact absurd (hno_op hblk hinst hop (by intro _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)) id
  | retain _ hblk hinst hop _ => exact absurd (hno_op hblk hinst hop (by intro _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)) id
  | fieldLoadPtr _ hblk hinst hop _ _ _ _ => exact absurd (hno_op hblk hinst hop (by intro _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)) id
  | fieldLoadNull _ hblk hinst hop _ _ => exact absurd (hno_op hblk hinst hop (by intro _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)) id
  | clearSlotPtr _ hblk hinst hop _ => exact absurd (hno_op hblk hinst hop (by intro _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)) id
  | clearSlotNull _ hblk hinst hop _ => exact absurd (hno_op hblk hinst hop (by intro _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)) id
  | weakRelease _ hblk hinst hop _ => exact absurd (hno_op hblk hinst hop (by intro _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)) id
  | scalarOp _ hblk hinst hop _ _ _ => exact absurd (hno_op hblk hinst hop (by intro _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)) id
  | zeroInit _ hblk hinst hop _ => exact absurd (hno_op hblk hinst hop (by intro _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)) id
  | call _ hblk hinst hop _ _ _ => exact absurd (hno_op hblk hinst hop (by intro _ h; cases h) (by intro _ _ _ _ _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)) id
  | jump _ hblk _ hterm _ _ => rw [hblk0] at hblk; simp [twoObjWeakMinorFn] at hblk; subst hblk; cases hterm
  | condBranch _ hblk _ hterm _ _ _ => rw [hblk0] at hblk; simp [twoObjWeakMinorFn] at hblk; subst hblk; cases hterm

private theorem twoObjTraceInv_trace {oracle : CallOracle} {em : Bool} {tr : List ExecState}
    (ht : CoreTrace twoSlotTG oracle em twoObjWeakMinorFn tr)
    (hhead : tr.head? = some twoObjInitExec) :
    ∀ st, tr.getLast? = some st → TwoObjTraceInv st := by
  induction ht with
  | single st =>
    simp at hhead; subst hhead
    intro s hs; simp at hs; subst hs; exact twoObjTraceInv_init
  | @snoc tr st st' htr hstep ih =>
    have hhead' : (tr ++ [st]).head? = some twoObjInitExec := by
      cases tr with
      | nil => simpa using hhead
      | cons a t => simpa using hhead
    have hinv_st : TwoObjTraceInv st := ih hhead' st (by simp)
    intro s hs; simp at hs; subst hs
    exact twoObjTraceInv_step hinv_st hstep

/-- **Separation Theorem — Fixed-Schedule Divergence vs. Varied-Schedule Observation-Set Equality**:
    On `twoObjWeakMinorFn` starting from `twoObjInitExec`:
    1. BOTH `elideMode = true` (checked) and `elideMode = false` (forced) can legally return `.null`
       (e.g., running `MajorGC` after dropping roots `a, b` and before `weak_upgrade`) AND can legally
       return `.ptr 0` (e.g., via `allSurvivorOp` + `MinorGC`, or no GC after dropping roots);
    2. EVERY legal return value over ALL schedules and admissible survivor operators on EITHER side
       is either `.null` or `.ptr 0`;
    3. Hence on `twoObjWeakMinorFn`, the **varied-schedule observation sets are EQUAL**
       (`{CoreVal.null, CoreVal.ptr 0}` on both sides), sharply separating **fixed-schedule pointwise
       divergence** (`theorem_2A_twoObj_sync_minorGC_weak_divergence`) from **varied-schedule
       observation-set inequality**! -/
theorem theorem_2A_twoObjWeakMinorFn_varied_schedule_obs_set_eq (oracle : CallOracle) :
    (∀ rv, variedScheduleReturnObs twoSlotTG oracle true twoObjWeakMinorFn twoObjInitExec rv ↔
      (rv = .null ∨ rv = .ptr 0)) ∧
    (∀ rv, variedScheduleReturnObs twoSlotTG oracle false twoObjWeakMinorFn twoObjInitExec rv ↔
      (rv = .null ∨ rv = .ptr 0)) ∧
    (∀ rv, variedScheduleReturnObs twoSlotTG oracle true twoObjWeakMinorFn twoObjInitExec rv ↔
      variedScheduleReturnObs twoSlotTG oracle false twoObjWeakMinorFn twoObjInitExec rv) := by
  -- Realizability of `.ptr 0` on BOTH `em = true` and `em = false`
  have ⟨_, tr_c_p, tr_f_p, _, _, _, _, _, _, st_cf_p, st_ff_p,
      ht_cp, ht_fp, hhd_cp, hhd_fp, _, hlast_cp, hlast_fp,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hret_cp, _, hret_fp, _, _⟩ :=
    theorem_2A_twoObj_sync_minorGC_allSurvivorOp_both_true oracle (allSurvivorOp twoSlotTG)
  have hptr_chk : variedScheduleReturnObs twoSlotTG oracle true twoObjWeakMinorFn twoObjInitExec (.ptr 0) :=
    ⟨tr_c_p, st_cf_p, ht_cp, hhd_cp, hlast_cp, hret_cp⟩
  have hptr_frc : variedScheduleReturnObs twoSlotTG oracle false twoObjWeakMinorFn twoObjInitExec (.ptr 0) :=
    ⟨tr_f_p, st_ff_p, ht_fp, hhd_fp, hlast_fp, hret_fp⟩
  have hsf_bar : ∀ em σ u s v,
      stepFieldStorePtrHeap twoSlotTG em σ u s (.ptr v) .copy .barrier =
        execStoreCopy twoSlotTG σ u s (.ptr v) .barrier := by
    intro em _ _ _ _; cases em <;> rfl
  have hsr_ptr : ∀ σ o,
      stepReleaseHeap twoSlotTG σ (.ptr o) = execDropRoot twoSlotTG σ o := fun _ _ => rfl
  -- Realizability of `.null` on `em = true` (insert legal `MajorGC` after Step ③ before `weak_upgrade`)
  have hnull_chk : variedScheduleReturnObs twoSlotTG oracle true twoObjWeakMinorFn twoObjInitExec .null := by
    obtain ⟨_, _, hmaj_chk, _⟩ := twoObjHeap3_wf_and_majorGC
    obtain ⟨hwf8_chk, _, _, _⟩ := twoObjHeap8_wf_and_minorGC
    let σ_gc := (majorGC twoSlotTG (baseSurvivorOp twoSlotTG) twoObjHeap8_chk).1
    have hsound := theorem_2_majorGC_sound (baseSurvivorOp twoSlotTG) hwf8_chk
    have hcomp := theorem_3A_majorGC_complete (baseSurvivorOp twoSlotTG) hwf8_chk
    have h0_unreach : SafeState.Unreachable twoSlotTG twoObjHeap8_chk 0 := by
      refine ⟨by decide, fun ⟨_, r, hr, _⟩ => ?_⟩
      have hlive : r ∈ twoObjHeap8_chk.liveIds := hwf8_chk.i3_root_closure r hr
      have h10 : twoObjHeap8_chk.liveIds = [1, 0] := by decide
      rw [h10] at hlive; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlive
      rcases hlive with rfl | rfl
      · have hrt1 : twoObjHeap8_chk.roots 1 = 0 := by decide
        unfold SafeState.rootSupp at hr; omega
      · have hrt0 : twoObjHeap8_chk.roots 0 = 0 := by decide
        unfold SafeState.rootSupp at hr; omega
    have h0_dead : 0 ∉ (majorGC twoSlotTG (baseSurvivorOp twoSlotTG) twoObjHeap8_chk).1.liveIds := fun hmem =>
      hcomp.2.1 0 ((hsound.unreach_iff 0).mpr ⟨h0_unreach, hmem⟩)
    have hcb0 : σ_gc.weakCB 0 = some ⟨none, 1⟩ := by
      change (majorGC twoSlotTG (baseSurvivorOp twoSlotTG) twoObjHeap8_chk).1.weakCB 0 = _
      rw [hsound.weakCB_spec 0]
      have hw8 : twoObjHeap8_chk.weakCB 0 = some ⟨some 0, 1⟩ := by decide
      rw [hw8]; simp [h0_dead]
    have hupg_null : stepWeakUpgradeVal σ_gc 0 = .null := by simp [stepWeakUpgradeVal, hcb0]
    let st0 := twoObjInitExec
    let st1 : ExecState := { st0 with idx := 1, regs := setReg st0.regs 0 (.ptr 0), ownedMult := setMult st0.ownedMult 0 1, heap := twoObjHeap0, nextObj := 1 }
    let st2 : ExecState := { st1 with idx := 2, regs := setReg st1.regs 1 (.ptr 1), ownedMult := setMult st1.ownedMult 1 1, heap := twoObjHeap1, nextObj := 2 }
    let st3 : ExecState := { st2 with idx := 3, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st2.ownedMult (.reg 1) .copy, heap := twoObjHeap2_chk }
    let st4 : ExecState := { st3 with idx := 4, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st3.ownedMult (.reg 0) .copy, heap := twoObjHeap3_chk }
    let st4m : ExecState := { st4 with heap := twoObjHeap4_chk }
    let wd := execWeakDowngradeCore twoObjHeap4_chk 0 0 twoObjHeap4_chk_freshW0 (some 1) st4m.weakTys 0
    have hwd : wd.2.1 = 0 ∧ wd.2.2.2 = 1 := by decide
    let st5 : ExecState := { st4m with idx := 5, regs := setReg st4m.regs 2 (.weak wd.2.1), ownedMult := setMult st4m.ownedMult 2 0, weakTys := wd.2.2.1, heap := twoObjHeap5_chk, nextWeak := wd.2.2.2 }
    let st6 : ExecState := { st5 with idx := 6, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st5.ownedMult (.reg 1) .copy, heap := twoObjHeap6_chk }
    let st7 : ExecState := { st6 with idx := 7, ownedMult := stepReleaseMult twoObjWeakMinorFn st6.ownedMult (.reg 0), heap := twoObjHeap7_chk }
    let st8 : ExecState := { st7 with idx := 8, ownedMult := stepReleaseMult twoObjWeakMinorFn st7.ownedMult (.reg 1), heap := twoObjHeap8_chk }
    let st8m : ExecState := { st8 with heap := σ_gc }
    let st9 : ExecState := { st8m with idx := 9, regs := setReg st8m.regs 3 (stepWeakUpgradeVal σ_gc 0), ownedMult := setMult st8m.ownedMult 3 1, heap := execWeakUpgrade σ_gc 0 }
    let st10 : ExecState := { st9 with returned := some .null }
    have hreg0 : evalOperand st5.regs (.reg 0) = some (.ptr 0) := by simp [st5, st4m, st4, st3, st2, st1, evalOperand, setReg]
    have hreg1 : evalOperand st5.regs (.reg 1) = some (.ptr 1) := by simp [st5, st4m, st4, st3, st2, evalOperand, setReg]
    have hcb : evalOperand st8m.regs (.reg 2) = some (.weak 0) := by simp [st8m, st8, st7, st6, st5, evalOperand, setReg, hwd.1]
    have hs4 : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st4 st4m := by
      have h := CoreStep.majorGC (TG := twoSlotTG) (oracle := oracle) (elideMode := true) (fn := twoObjWeakMinorFn) (st := st4) (baseSurvivorOp twoSlotTG) rfl
      have hheap : st4.heap = twoObjHeap3_chk := rfl; rw [hheap, hmaj_chk] at h; exact h
    have hs6 : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st5 st6 := by
      have h := CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := true) (fn := twoObjWeakMinorFn) (st := st5) rfl rfl rfl rfl hreg0 hreg1
      rw [hsf_bar] at h; exact h
    have hs7 : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st6 st7 := by
      have h := CoreStep.release (TG := twoSlotTG) (oracle := oracle) (elideMode := true) (fn := twoObjWeakMinorFn) (st := st6) rfl rfl rfl rfl hreg0
      rw [hsr_ptr] at h; exact h
    have hs8 : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st7 st8 := by
      have h := CoreStep.release (TG := twoSlotTG) (oracle := oracle) (elideMode := true) (fn := twoObjWeakMinorFn) (st := st7) rfl rfl rfl rfl hreg1
      rw [hsr_ptr] at h; exact h
    have hs9 : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st8 st8m :=
      CoreStep.majorGC (TG := twoSlotTG) (oracle := oracle) (elideMode := true) (fn := twoObjWeakMinorFn) (st := st8) (baseSurvivorOp twoSlotTG) rfl
    have hs10 : CoreStep twoSlotTG oracle true twoObjWeakMinorFn st8m st9 := by
      have h := CoreStep.weakUpgrade (TG := twoSlotTG) (oracle := oracle) (elideMode := true) (fn := twoObjWeakMinorFn) (st := st8m) rfl rfl rfl rfl rfl hcb
      have hty : (StaticTy.nominal 1).isStrongPtr = true := rfl; simpa [st9, hty] using h
    refine ⟨[st0, st1, st2, st3, st4, st4m, st5, st6, st7, st8, st8m, st9, st10], st10, ?_, rfl, rfl, rfl⟩
    exact CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m, st5, st6, st7, st8, st8m])
      (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m, st5, st6, st7, st8])
        (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m, st5, st6, st7])
          (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m, st5, st6])
            (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m, st5])
              (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m])
                (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4])
                  (CoreTrace.snoc (tr := [st0, st1, st2, st3])
                    (CoreTrace.snoc (tr := [st0, st1, st2])
                      (CoreTrace.snoc (tr := [st0, st1])
                        (CoreTrace.snoc (tr := [st0])
                          (CoreTrace.snoc (tr := []) (CoreTrace.single st0) (CoreStep.alloc rfl rfl rfl rfl rfl (by decide)))
                          (CoreStep.alloc rfl rfl rfl rfl rfl (by decide)))
                        (CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := true) (fn := twoObjWeakMinorFn) (st := st2) rfl rfl rfl rfl rfl rfl))
                      (CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := true) (fn := twoObjWeakMinorFn) (st := st3) rfl rfl rfl rfl rfl rfl))
                    hs4)
                  (CoreStep.weakDowngradePtr rfl rfl rfl rfl rfl rfl (by decide) twoObjHeap4_chk_isArc0 twoObjHeap4_chk_freshW0))
                hs6) hs7) hs8) hs9) hs10)
      (CoreStep.ret rfl rfl rfl rfl (by simp [st9, evalOperand, setReg, hupg_null]))
  -- Realizability of `.null` on `em = false` (insert legal `MajorGC` after Step ③ before `weak_upgrade`)
  have hnull_frc : variedScheduleReturnObs twoSlotTG oracle false twoObjWeakMinorFn twoObjInitExec .null := by
    obtain ⟨_, _, _, hmaj_frc⟩ := twoObjHeap3_wf_and_majorGC
    obtain ⟨_, hwf8_frc, _, _⟩ := twoObjHeap8_wf_and_minorGC
    let σ_gc := (majorGC twoSlotTG (baseSurvivorOp twoSlotTG) twoObjHeap8_frc).1
    have hsound := theorem_2_majorGC_sound (baseSurvivorOp twoSlotTG) hwf8_frc
    have hcomp := theorem_3A_majorGC_complete (baseSurvivorOp twoSlotTG) hwf8_frc
    have h0_unreach : SafeState.Unreachable twoSlotTG twoObjHeap8_frc 0 := by
      refine ⟨by decide, fun ⟨_, r, hr, _⟩ => ?_⟩
      have hlive : r ∈ twoObjHeap8_frc.liveIds := hwf8_frc.i3_root_closure r hr
      have h10 : twoObjHeap8_frc.liveIds = [1, 0] := by decide
      rw [h10] at hlive; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlive
      rcases hlive with rfl | rfl
      · have hrt1 : twoObjHeap8_frc.roots 1 = 0 := by decide
        unfold SafeState.rootSupp at hr; omega
      · have hrt0 : twoObjHeap8_frc.roots 0 = 0 := by decide
        unfold SafeState.rootSupp at hr; omega
    have h0_dead : 0 ∉ (majorGC twoSlotTG (baseSurvivorOp twoSlotTG) twoObjHeap8_frc).1.liveIds := fun hmem =>
      hcomp.2.1 0 ((hsound.unreach_iff 0).mpr ⟨h0_unreach, hmem⟩)
    have hcb0 : σ_gc.weakCB 0 = some ⟨none, 1⟩ := by
      change (majorGC twoSlotTG (baseSurvivorOp twoSlotTG) twoObjHeap8_frc).1.weakCB 0 = _
      rw [hsound.weakCB_spec 0]
      have hw8 : twoObjHeap8_frc.weakCB 0 = some ⟨some 0, 1⟩ := by decide
      rw [hw8]; simp [h0_dead]
    have hupg_null : stepWeakUpgradeVal σ_gc 0 = .null := by simp [stepWeakUpgradeVal, hcb0]
    let st0 := twoObjInitExec
    let st1 : ExecState := { st0 with idx := 1, regs := setReg st0.regs 0 (.ptr 0), ownedMult := setMult st0.ownedMult 0 1, heap := twoObjHeap0, nextObj := 1 }
    let st2 : ExecState := { st1 with idx := 2, regs := setReg st1.regs 1 (.ptr 1), ownedMult := setMult st1.ownedMult 1 1, heap := twoObjHeap1, nextObj := 2 }
    let st3 : ExecState := { st2 with idx := 3, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st2.ownedMult (.reg 1) .copy, heap := twoObjHeap2_frc }
    let st4 : ExecState := { st3 with idx := 4, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st3.ownedMult (.reg 0) .copy, heap := twoObjHeap3_frc }
    let st4m : ExecState := { st4 with heap := twoObjHeap4_frc }
    let wd := execWeakDowngradeCore twoObjHeap4_frc 0 0 twoObjHeap4_frc_freshW0 (some 1) st4m.weakTys 0
    have hwd : wd.2.1 = 0 ∧ wd.2.2.2 = 1 := by decide
    let st5 : ExecState := { st4m with idx := 5, regs := setReg st4m.regs 2 (.weak wd.2.1), ownedMult := setMult st4m.ownedMult 2 0, weakTys := wd.2.2.1, heap := twoObjHeap5_frc, nextWeak := wd.2.2.2 }
    let st6 : ExecState := { st5 with idx := 6, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st5.ownedMult (.reg 1) .copy, heap := twoObjHeap6_frc }
    let st7 : ExecState := { st6 with idx := 7, ownedMult := stepReleaseMult twoObjWeakMinorFn st6.ownedMult (.reg 0), heap := twoObjHeap7_frc }
    let st8 : ExecState := { st7 with idx := 8, ownedMult := stepReleaseMult twoObjWeakMinorFn st7.ownedMult (.reg 1), heap := twoObjHeap8_frc }
    let st8m : ExecState := { st8 with heap := σ_gc }
    let st9 : ExecState := { st8m with idx := 9, regs := setReg st8m.regs 3 (stepWeakUpgradeVal σ_gc 0), ownedMult := setMult st8m.ownedMult 3 1, heap := execWeakUpgrade σ_gc 0 }
    let st10 : ExecState := { st9 with returned := some .null }
    have hreg0 : evalOperand st5.regs (.reg 0) = some (.ptr 0) := by simp [st5, st4m, st4, st3, st2, st1, evalOperand, setReg]
    have hreg1 : evalOperand st5.regs (.reg 1) = some (.ptr 1) := by simp [st5, st4m, st4, st3, st2, evalOperand, setReg]
    have hcb : evalOperand st8m.regs (.reg 2) = some (.weak 0) := by simp [st8m, st8, st7, st6, st5, evalOperand, setReg, hwd.1]
    have hs4 : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st4 st4m := by
      have h := CoreStep.majorGC (TG := twoSlotTG) (oracle := oracle) (elideMode := false) (fn := twoObjWeakMinorFn) (st := st4) (baseSurvivorOp twoSlotTG) rfl
      have hheap : st4.heap = twoObjHeap3_frc := rfl; rw [hheap, hmaj_frc] at h; exact h
    have hs6 : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st5 st6 := by
      have h := CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := false) (fn := twoObjWeakMinorFn) (st := st5) rfl rfl rfl rfl hreg0 hreg1
      rw [hsf_bar] at h; exact h
    have hs7 : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st6 st7 := by
      have h := CoreStep.release (TG := twoSlotTG) (oracle := oracle) (elideMode := false) (fn := twoObjWeakMinorFn) (st := st6) rfl rfl rfl rfl hreg0
      rw [hsr_ptr] at h; exact h
    have hs8 : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st7 st8 := by
      have h := CoreStep.release (TG := twoSlotTG) (oracle := oracle) (elideMode := false) (fn := twoObjWeakMinorFn) (st := st7) rfl rfl rfl rfl hreg1
      rw [hsr_ptr] at h; exact h
    have hs9 : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st8 st8m :=
      CoreStep.majorGC (TG := twoSlotTG) (oracle := oracle) (elideMode := false) (fn := twoObjWeakMinorFn) (st := st8) (baseSurvivorOp twoSlotTG) rfl
    have hs10 : CoreStep twoSlotTG oracle false twoObjWeakMinorFn st8m st9 := by
      have h := CoreStep.weakUpgrade (TG := twoSlotTG) (oracle := oracle) (elideMode := false) (fn := twoObjWeakMinorFn) (st := st8m) rfl rfl rfl rfl rfl hcb
      have hty : (StaticTy.nominal 1).isStrongPtr = true := rfl; simpa [st9, hty] using h
    refine ⟨[st0, st1, st2, st3, st4, st4m, st5, st6, st7, st8, st8m, st9, st10], st10, ?_, rfl, rfl, rfl⟩
    exact CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m, st5, st6, st7, st8, st8m])
      (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m, st5, st6, st7, st8])
        (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m, st5, st6, st7])
          (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m, st5, st6])
            (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m, st5])
              (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m])
                (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4])
                  (CoreTrace.snoc (tr := [st0, st1, st2, st3])
                    (CoreTrace.snoc (tr := [st0, st1, st2])
                      (CoreTrace.snoc (tr := [st0, st1])
                        (CoreTrace.snoc (tr := [st0])
                          (CoreTrace.snoc (tr := []) (CoreTrace.single st0) (CoreStep.alloc rfl rfl rfl rfl rfl (by decide)))
                          (CoreStep.alloc rfl rfl rfl rfl rfl (by decide)))
                        (CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := false) (fn := twoObjWeakMinorFn) (st := st2) rfl rfl rfl rfl rfl rfl))
                      (CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := false) (fn := twoObjWeakMinorFn) (st := st3) rfl rfl rfl rfl rfl rfl))
                    hs4)
                  (CoreStep.weakDowngradePtr rfl rfl rfl rfl rfl rfl (by decide) twoObjHeap4_frc_isArc0 twoObjHeap4_frc_freshW0))
                hs6) hs7) hs8) hs9) hs10)
      (CoreStep.ret rfl rfl rfl rfl (by simp [st9, evalOperand, setReg, hupg_null]))
  have hchk_iff : ∀ rv, variedScheduleReturnObs twoSlotTG oracle true twoObjWeakMinorFn twoObjInitExec rv ↔
      (rv = .null ∨ rv = .ptr 0) := by
    intro rv; constructor
    · rintro ⟨tr, st_f, ht, hhd, hlast, hret⟩
      exact (twoObjTraceInv_trace ht hhd st_f hlast).2.2.2.2.2.2.2.2.2 rv hret
    · rintro (rfl | rfl); exact hnull_chk; exact hptr_chk
  have hfrc_iff : ∀ rv, variedScheduleReturnObs twoSlotTG oracle false twoObjWeakMinorFn twoObjInitExec rv ↔
      (rv = .null ∨ rv = .ptr 0) := by
    intro rv; constructor
    · rintro ⟨tr, st_f, ht, hhd, hlast, hret⟩
      exact (twoObjTraceInv_trace ht hhd st_f hlast).2.2.2.2.2.2.2.2.2 rv hret
    · rintro (rfl | rfl); exact hnull_frc; exact hptr_frc
  exact ⟨hchk_iff, hfrc_iff, fun rv => (hchk_iff rv).trans (hfrc_iff rv).symm⟩

end TwoObjSyncMinorWeakRegressionSection

/-! ## 11. WF-Independent Source-Level Weak-Reference Reachability Observation Specification `O_spec^src(P)` -/

section SourceWeakSpecSection

/-! ### 11.1 Standalone Source-Level Heap, Reachability, and Nondeterministic Reclamation Specification -/

/-- Source-level heap state containing ONLY source-language concepts: live object domain,
    ARC-managedness, static nominal type, strong pointer slots, owning root multiplicity
    (derived purely from program root bindings, with ZERO `rc` header counter), and weak
    control-block state (`none` = unallocated, `some (some o)` = live targeting `o`,
    `some none` = invalidated). Completely independent of `WF`, `rc`, `inWitness`, `sNew`,
    `sOld`, `allocCtr`, `IsDFVS`, and `SurvivorOperator`. -/
structure SourceHeapState where
  liveObjs : ObjId → Bool
  isArcObj : ObjId → Bool
  objTy : ObjId → TypeId
  slots : ObjId → SlotId → Option Val
  roots : ObjId → Nat
  weakCB : WeakId → Option (Option ObjId)

/-- Direct strong pointer edge `u --s--> v` inside `sh.liveObjs`. -/
def SourceEdge (sh : SourceHeapState) (u : ObjId) (s : SlotId) (v : ObjId) : Prop :=
  sh.liveObjs u = true ∧ sh.slots u s = some (Val.ptr v) ∧ sh.liveObjs v = true

/-- Directed strong pointer path inside `SourceHeapState` (pure source-level graph traversal). -/
inductive SourcePath (sh : SourceHeapState) : ObjId → ObjId → Prop where
  | refl (o : ObjId) : SourcePath sh o o
  | step {u v w : ObjId} {s : SlotId} :
      SourceEdge sh u s v → SourcePath sh v w → SourcePath sh u w

theorem SourcePath.single {sh : SourceHeapState} {u v : ObjId} {s : SlotId}
    (he : SourceEdge sh u s v) : SourcePath sh u v :=
  SourcePath.step he (SourcePath.refl v)

theorem SourcePath.trans {sh : SourceHeapState} {a b c : ObjId}
    (p1 : SourcePath sh a b) (p2 : SourcePath sh b c) : SourcePath sh a c := by
  induction p1 with
  | refl => exact p2
  | step he _ ih => exact SourcePath.step he (ih p2)

/-- Pure source-level strong reachability `SourceReach sh o`: `o` is live and reachable from
    some owning program root (`sh.roots r ≥ 1`) along strong pointer slots inside `sh.liveObjs`. -/
def SourceReach (sh : SourceHeapState) (o : ObjId) : Prop :=
  sh.liveObjs o = true ∧ ∃ r, sh.roots r ≥ 1 ∧ SourcePath sh r o

/-- Allowed non-deterministic source-level reclamation step `SourceReclaimClosedUnreach sh X sh'`:
    at any safe point, the runtime may reclaim ANY incoming-edge-closed subset `X` of strongly
    unreachable ARC-managed objects, removing `X` from `liveObjs` and invalidating every allocated
    weak control block targeting `X` (`some (some o) ↦ some none` for `o ∈ X`) while leaving all
    other objects, owning roots, surviving slots, and weak control blocks intact. -/
structure SourceReclaimClosedUnreach (sh : SourceHeapState) (X : ObjId → Prop)
    (sh' : SourceHeapState) : Prop where
  reclaim_live : ∀ o, X o → sh.liveObjs o = true
  reclaim_arc : ∀ o, X o → sh.isArcObj o = true
  reclaim_unreach : ∀ o, X o → ¬ SourceReach sh o
  incoming_closed : ∀ u s v, sh.liveObjs u = true → sh.slots u s = some (Val.ptr v) → X v → X u
  liveObjs_spec : ∀ o, sh'.liveObjs o = true ↔ sh.liveObjs o = true ∧ ¬ X o
  isArc_surv : ∀ o, sh'.liveObjs o = true → sh'.isArcObj o = sh.isArcObj o
  objTy_surv : ∀ o, sh'.liveObjs o = true → sh'.objTy o = sh.objTy o
  slots_surv : ∀ o, sh'.liveObjs o = true → sh'.slots o = sh.slots o
  dead_cleared : ∀ o, X o → sh'.isArcObj o = false ∧ sh'.objTy o = 0 ∧ sh'.slots o = fun _ => none
  roots_eq : sh'.roots = sh.roots
  weakCB_none : ∀ cb, sh.weakCB cb = none → sh'.weakCB cb = none
  weakCB_inv : ∀ cb, sh.weakCB cb = some none → sh'.weakCB cb = some none
  weakCB_live : ∀ cb o, sh.weakCB cb = some (some o) →
    (X o → sh'.weakCB cb = some none) ∧ (¬ X o → sh'.weakCB cb = some (some o))

theorem SourceReclaimClosedUnreach.refl (sh : SourceHeapState) :
    SourceReclaimClosedUnreach sh (fun _ => False) sh where
  reclaim_live := fun _ h => False.elim h
  reclaim_arc := fun _ h => False.elim h
  reclaim_unreach := fun _ h => False.elim h
  incoming_closed := fun _ _ _ _ _ h => False.elim h
  liveObjs_spec := fun _ => by simp
  isArc_surv := fun _ _ => rfl
  objTy_surv := fun _ _ => rfl
  slots_surv := fun _ _ => rfl
  dead_cleared := fun _ h => False.elim h
  roots_eq := rfl
  weakCB_none := fun _ h => h
  weakCB_inv := fun _ h => h
  weakCB_live := fun _ _ h => ⟨fun hF => False.elim hF, fun _ => h⟩

/-- Pure source-level heap mutator primitives (ZERO mention of `rc`, `inWitness`, `sNew`, `sOld`, `allocCtr`). -/
def SourceHeapState.alloc (strongSlots : TypeId → List SlotId) (sh : SourceHeapState)
    (o : ObjId) (t : TypeId) : SourceHeapState where
  liveObjs := fun x => if x = o then true else sh.liveObjs x
  isArcObj := fun x => if x = o then true else sh.isArcObj x
  objTy := fun x => if x = o then t else sh.objTy x
  slots := fun x s => if x = o then (if s ∈ strongSlots t then some Val.null else none) else sh.slots x s
  roots := fun x => if x = o then sh.roots o + 1 else sh.roots x
  weakCB := sh.weakCB

def SourceHeapState.incRoot (sh : SourceHeapState) (o : ObjId) : SourceHeapState :=
  { sh with roots := fun x => if x = o then sh.roots o + 1 else sh.roots x }

def SourceHeapState.decRoot (sh : SourceHeapState) (o : ObjId) : SourceHeapState :=
  { sh with roots := fun x => if x = o then sh.roots o - 1 else sh.roots x }

def SourceHeapState.incRootVal (sh : SourceHeapState) : Val → SourceHeapState
  | .ptr o => sh.incRoot o
  | _ => sh

def SourceHeapState.incRootCoreVal (sh : SourceHeapState) : CoreVal → SourceHeapState
  | .ptr o => sh.incRoot o
  | _ => sh

def SourceHeapState.decRootVal (sh : SourceHeapState) : Val → SourceHeapState
  | .ptr o => sh.decRoot o
  | _ => sh

def SourceHeapState.decRootCoreVal (sh : SourceHeapState) : CoreVal → SourceHeapState
  | .ptr o => sh.decRoot o
  | _ => sh

def SourceHeapState.setSlot (sh : SourceHeapState) (u : ObjId) (s : SlotId) (y : Val) : SourceHeapState :=
  if sh.liveObjs u && (sh.slots u s).isSome then
    { sh with slots := fun x s' => if x = u ∧ s' = s then some y else sh.slots x s' }
  else sh

def SourceHeapState.weakDowngradeFresh (sh : SourceHeapState) (o : ObjId) (cbFresh : WeakId) : SourceHeapState :=
  { sh with weakCB := fun c => if c = cbFresh then some (some o) else sh.weakCB c }

def SourceHeapState.weakUpgradeVal (sh : SourceHeapState) (cb : WeakId) : CoreVal :=
  match sh.weakCB cb with
  | some (some o) => .ptr o
  | _ => .null

def SourceHeapState.weakUpgrade (sh : SourceHeapState) (cb : WeakId) : SourceHeapState :=
  match sh.weakCB cb with
  | some (some o) => sh.incRoot o
  | _ => sh

def SourceHeapState.weakReleaseFree (sh : SourceHeapState) (cb : WeakId) : SourceHeapState :=
  { sh with weakCB := fun c => if c = cb then none else sh.weakCB c }

/-! ### 11.2 Source-Level Execution Semantics (`SourceCoreStep`, `SourceCoreTrace`) & Observables (`SourceExecObs`) -/

/-- Source-level execution state (completely free of `SafeState`, `rc`, witness sets, and `allocCtr`). -/
structure SourceExecState where
  blk : BlockId
  idx : Nat
  regs : RegId → Option CoreVal
  ownedMult : RegId → Nat
  extRoots : ObjId → Nat
  weakTys : WeakId → Option TypeId
  heap : SourceHeapState
  nextObj : ObjId
  nextWeak : WeakId
  returned : Option CoreVal

/-- Source-level interprocedural call relation operating purely on `SourceHeapState`. -/
abbrev SourceCallOracle :=
  FuncId → List CoreVal → CallAbi → StaticTy →
  (SourceHeapState × (ObjId → Nat) × (WeakId → Option TypeId) × ObjId × WeakId) →
  (SourceHeapState × CoreVal × (WeakId → Option TypeId) × ObjId × WeakId) → Prop

/-- Standalone, `WF`-independent source-level operational semantics `SourceCoreStep`:
    barrier annotations (`ann`) and `elideMode` are completely erased, and reclamation is specified
    solely via `SourceReclaimClosedUnreach` on strongly unreachable incoming-closed ARC subsets. -/
inductive SourceCoreStep (strongSlots : TypeId → List SlotId) (srcOracle : SourceCallOracle)
    (fn : CoreFunction) : SourceExecState → SourceExecState → Prop where
  | alloc {sst : SourceExecState} {blk : Block} {inst : Inst} {dst : RegId} {ty : TypeId}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .alloc ty)
      (hdst : inst.dst = some dst) (hfresh : sst.heap.liveObjs sst.nextObj = false) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with
          idx := sst.idx + 1
          regs := setReg sst.regs dst (.ptr sst.nextObj)
          ownedMult := setMult sst.ownedMult dst 1
          heap := sst.heap.alloc strongSlots sst.nextObj ty
          nextObj := sst.nextObj + 1 }
  | copy {sst : SourceExecState} {blk : Block} {inst : Inst} {dst : RegId} {src : Operand} {v : CoreVal}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .copy src)
      (hdst : inst.dst = some dst) (heval : evalOperand sst.regs src = some v) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with idx := sst.idx + 1, regs := setReg sst.regs dst v }
  | move {sst : SourceExecState} {blk : Block} {inst : Inst} {dst : RegId} {src : Operand} {v : CoreVal}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .move src)
      (hdst : inst.dst = some dst) (heval : evalOperand sst.regs src = some v) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with
          idx := sst.idx + 1
          regs := setReg sst.regs dst v
          ownedMult := stepMoveMult fn sst.ownedMult src dst inst.dstTy }
  | borrow {sst : SourceExecState} {blk : Block} {inst : Inst} {dst : RegId} {src : Operand} {v : CoreVal}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .borrow src)
      (hdst : inst.dst = some dst) (heval : evalOperand sst.regs src = some v) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with
          idx := sst.idx + 1
          regs := setReg sst.regs dst v
          ownedMult := setMult sst.ownedMult dst 0 }
  | retain {sst : SourceExecState} {blk : Block} {inst : Inst} {src : Operand} {v : CoreVal}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .retain src)
      (heval : evalOperand sst.regs src = some v) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with
          idx := sst.idx + 1
          ownedMult := stepRetainMult fn sst.ownedMult src
          heap := sst.heap.incRootCoreVal v }
  | release {sst : SourceExecState} {blk : Block} {inst : Inst} {src : Operand} {v : CoreVal}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .release src)
      (heval : evalOperand sst.regs src = some v) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with
          idx := sst.idx + 1
          ownedMult := stepReleaseMult fn sst.ownedMult src
          heap := sst.heap.decRootCoreVal v }
  | fieldStorePtr {sst : SourceExecState} {blk : Block} {inst : Inst}
      {recv val : Operand} {slot : SlotId} {mode : StoreMode} {ann : StoreAnnotation}
      {u : ObjId} {yv : CoreVal}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .fieldStore recv slot val mode ann)
      (hrecv : evalOperand sst.regs recv = some (.ptr u))
      (hval : evalOperand sst.regs val = some yv) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with
          idx := sst.idx + 1
          ownedMult := stepFieldStoreMult fn sst.ownedMult val mode
          heap :=
            let sh1 := match mode with
              | .copy => sst.heap
              | .move => sst.heap.decRootVal yv.toHeapVal
            sh1.setSlot u slot yv.toHeapVal }
  | fieldStoreNull {sst : SourceExecState} {blk : Block} {inst : Inst}
      {recv val : Operand} {slot : SlotId} {mode : StoreMode} {ann : StoreAnnotation}
      {yv : CoreVal}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .fieldStore recv slot val mode ann)
      (hrecv : evalOperand sst.regs recv = some .null)
      (hval : evalOperand sst.regs val = some yv) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with
          idx := sst.idx + 1
          ownedMult := stepFieldStoreMult fn sst.ownedMult val mode
          heap := match mode with
            | .copy => sst.heap
            | .move => sst.heap.decRootVal yv.toHeapVal }
  | fieldLoadPtr {sst : SourceExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {recv : Operand} {slot : SlotId} {u : ObjId} {hv : Val}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .fieldLoad recv slot)
      (hdst : inst.dst = some dst) (hrecv : evalOperand sst.regs recv = some (.ptr u))
      (hlive : sst.heap.liveObjs u = true) (hslot : sst.heap.slots u slot = some hv) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with
          idx := sst.idx + 1
          regs := setReg sst.regs dst (valToCoreVal hv)
          ownedMult := if inst.dstTy.isStrongPtr then setMult sst.ownedMult dst 1 else setMult sst.ownedMult dst 0
          heap := sst.heap.incRootVal hv }
  | fieldLoadNull {sst : SourceExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {recv : Operand} {slot : SlotId}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .fieldLoad recv slot)
      (hdst : inst.dst = some dst) (hrecv : evalOperand sst.regs recv = some .null) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with
          idx := sst.idx + 1
          regs := setReg sst.regs dst .null
          ownedMult := if inst.dstTy.isStrongPtr then setMult sst.ownedMult dst 1 else setMult sst.ownedMult dst 0 }
  | clearSlotPtr {sst : SourceExecState} {blk : Block} {inst : Inst}
      {recv : Operand} {slot : SlotId} {u : ObjId}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .clearSlot recv slot)
      (hrecv : evalOperand sst.regs recv = some (.ptr u)) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with
          idx := sst.idx + 1
          heap := sst.heap.setSlot u slot .null }
  | clearSlotNull {sst : SourceExecState} {blk : Block} {inst : Inst}
      {recv : Operand} {slot : SlotId}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .clearSlot recv slot)
      (hrecv : evalOperand sst.regs recv = some .null) :
      SourceCoreStep strongSlots srcOracle fn sst { sst with idx := sst.idx + 1 }
  | weakDowngradeReuse {sst : SourceExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {src : Operand} {o : ObjId} {wt : Option TypeId} {cb : WeakId}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .weakDowngrade src)
      (hdst : inst.dst = some dst) (hdstTy : inst.dstTy = .weak wt)
      (heval : evalOperand sst.regs src = some (.ptr o))
      (harc : sst.heap.isArcObj o = true)
      (hex : sst.heap.weakCB cb = some (some o)) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with
          idx := sst.idx + 1
          regs := setReg sst.regs dst (.weak cb)
          ownedMult := setMult sst.ownedMult dst 0 }
  | weakDowngradeFresh {sst : SourceExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {src : Operand} {o : ObjId} {wt : Option TypeId}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .weakDowngrade src)
      (hdst : inst.dst = some dst) (hdstTy : inst.dstTy = .weak wt)
      (heval : evalOperand sst.regs src = some (.ptr o))
      (harc : sst.heap.isArcObj o = true)
      (hnone : ∀ c, sst.heap.weakCB c ≠ some (some o))
      (hfreshW : sst.heap.weakCB sst.nextWeak = none) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with
          idx := sst.idx + 1
          regs := setReg sst.regs dst (.weak sst.nextWeak)
          ownedMult := setMult sst.ownedMult dst 0
          weakTys := fun c => if c == sst.nextWeak then wt else sst.weakTys c
          heap := sst.heap.weakDowngradeFresh o sst.nextWeak
          nextWeak := sst.nextWeak + 1 }
  | weakUpgrade {sst : SourceExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {wh : Operand} {cb : WeakId}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .weakUpgrade wh)
      (hdst : inst.dst = some dst) (heval : evalOperand sst.regs wh = some (.weak cb)) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with
          idx := sst.idx + 1
          regs := setReg sst.regs dst (sst.heap.weakUpgradeVal cb)
          ownedMult := if inst.dstTy.isStrongPtr then setMult sst.ownedMult dst 1 else setMult sst.ownedMult dst 0
          heap := sst.heap.weakUpgrade cb }
  | weakReleaseKeep {sst : SourceExecState} {blk : Block} {inst : Inst} {wh : Operand} {cb : WeakId}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .weakRelease wh)
      (heval : evalOperand sst.regs wh = some (.weak cb)) :
      SourceCoreStep strongSlots srcOracle fn sst { sst with idx := sst.idx + 1 }
  | weakReleaseFree {sst : SourceExecState} {blk : Block} {inst : Inst} {wh : Operand} {cb : WeakId}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .weakRelease wh)
      (heval : evalOperand sst.regs wh = some (.weak cb)) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with idx := sst.idx + 1, heap := sst.heap.weakReleaseFree cb }
  | scalarOp {sst : SourceExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {bop : ScalarBinOp} {lhs rhs : Operand} {a b : Int}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .scalarOp bop lhs rhs)
      (hdst : inst.dst = some dst)
      (hl : evalOperand sst.regs lhs = some (.scalar a))
      (hr : evalOperand sst.regs rhs = some (.scalar b)) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with
          idx := sst.idx + 1
          regs := setReg sst.regs dst (.scalar (bop.eval a b))
          ownedMult := setMult sst.ownedMult dst 0 }
  | zeroInit {sst : SourceExecState} {blk : Block} {inst : Inst} {dst : RegId}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .zeroInit)
      (hdst : inst.dst = some dst) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with
          idx := sst.idx + 1
          regs := setReg sst.regs dst .null
          ownedMult := setMult sst.ownedMult dst 0 }
  | call {sst : SourceExecState} {blk : Block} {inst : Inst}
      {fid : FuncId} {args : List Operand} {abi : CallAbi} {argVals : List CoreVal}
      {sh' : SourceHeapState} {rv : CoreVal} {wT' : WeakId → Option TypeId}
      {nO' : ObjId} {nW' : WeakId}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hinst : blk.insts[sst.idx]? = some inst) (hop : inst.op = .call fid args abi)
      (hargsLen : argVals.length = args.length)
      (hargsEval : ∀ i, i < args.length → args[i]?.bind (evalOperand sst.regs) = argVals[i]?)
      (horacle : srcOracle fid argVals abi inst.dstTy
        (sst.heap, sst.extRoots, sst.weakTys, sst.nextObj, sst.nextWeak)
        (sh', rv, wT', nO', nW')) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with
          idx := sst.idx + 1
          regs := stepCallRegs sst.regs inst.dst rv
          ownedMult := stepCallMult fn sst.ownedMult args abi inst.dst inst.dstTy
          weakTys := wT'
          heap := sh'
          nextObj := nO'
          nextWeak := nW' }
  | jump {sst : SourceExecState} {blk targetBlk : Block} {target : BlockId} {args : List Operand}
      {regs' : RegId → Option CoreVal} {m' : RegId → Nat}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hend : sst.idx = blk.insts.length) (hterm : blk.term = .jump target args)
      (htarget : fn.blocks[target]? = some targetBlk)
      (happly : applyBranchArgs fn sst.regs sst.ownedMult targetBlk.params args = some (regs', m')) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with blk := target, idx := 0, regs := regs', ownedMult := m' }
  | condBranch {sst : SourceExecState} {blk targetBlk : Block}
      {cond : Operand} {n : Int}
      {tTarget fTarget : BlockId} {tArgs fArgs : List Operand}
      {regs' : RegId → Option CoreVal} {m' : RegId → Nat}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hend : sst.idx = blk.insts.length)
      (hterm : blk.term = .condBranch cond tTarget tArgs fTarget fArgs)
      (hcond : evalOperand sst.regs cond = some (.scalar n))
      (htarget : fn.blocks[if n ≠ 0 then tTarget else fTarget]? = some targetBlk)
      (happly : applyBranchArgs fn sst.regs sst.ownedMult targetBlk.params
        (if n ≠ 0 then tArgs else fArgs) = some (regs', m')) :
      SourceCoreStep strongSlots srcOracle fn sst
        { sst with blk := if n ≠ 0 then tTarget else fTarget, idx := 0, regs := regs', ownedMult := m' }
  | ret {sst : SourceExecState} {blk : Block} {val : Operand} {rv : CoreVal}
      (hret : sst.returned = none) (hblk : fn.blocks[sst.blk]? = some blk)
      (hend : sst.idx = blk.insts.length) (hterm : blk.term = .ret val)
      (heval : evalOperand sst.regs val = some rv) :
      SourceCoreStep strongSlots srcOracle fn sst { sst with returned := some rv }
  | reclaim {sst : SourceExecState} (X : ObjId → Prop) {sh' : SourceHeapState}
      (hret : sst.returned = none)
      (hrec : SourceReclaimClosedUnreach sst.heap X sh') :
      SourceCoreStep strongSlots srcOracle fn sst { sst with heap := sh' }

/-- Source-level execution trace (`SourceCoreTrace`), completely independent of `WF` and GC internals. -/
inductive SourceCoreTrace (strongSlots : TypeId → List SlotId) (srcOracle : SourceCallOracle)
    (fn : CoreFunction) : List SourceExecState → Prop where
  | single (sst : SourceExecState) : SourceCoreTrace strongSlots srcOracle fn [sst]
  | snoc {tr : List SourceExecState} {sst sst' : SourceExecState} :
      SourceCoreTrace strongSlots srcOracle fn (tr ++ [sst]) →
      SourceCoreStep strongSlots srcOracle fn sst sst' →
      SourceCoreTrace strongSlots srcOracle fn (tr ++ [sst, sst'])

/-- Source-level return value observable (`CoreVal`: concrete `scalar n`, `null`, abstract `ptr`, `weak`). -/
abbrev SourceReturnObs := Option CoreVal

/-- Full source-level observable outcome `SourceExecObs` capturing:
    (i) scalar and null return values (`retVal`),
    (ii) reachable object graph (`reachLive`, `reachObjTy`, `reachSlots`), and
    (iii) weak-control-block upgrade outcomes (`weakUpgradeOutcome cb = some o` iff live CB
          targeting `o`, `none` iff invalidated or unallocated). -/
structure SourceExecObs where
  retVal : SourceReturnObs
  reachLive : ObjId → Prop
  reachObjTy : ObjId → Option TypeId
  reachSlots : ObjId → SlotId → Option Val
  weakUpgradeOutcome : WeakId → Option ObjId

/-- Extract the source-level observable outcome from a `SourceExecState`. -/
def SourceExecState.toObs (sst : SourceExecState) : SourceExecObs where
  retVal := sst.returned
  reachLive := SourceReach sst.heap
  reachObjTy := fun o => if sst.heap.liveObjs o then some (sst.heap.objTy o) else none
  reachSlots := sst.heap.slots
  weakUpgradeOutcome := fun cb =>
    match sst.heap.weakCB cb with
    | some (some o) => some o
    | _ => none

/-- Source-level observable equivalence modulo abstract object-identity bijection `ρ : ObjRenaming`:
    strictly equates concrete scalars (`CoreVal.scalar n`) and `CoreVal.null`, equates object
    identities only modulo `ρ` (forbidding raw numeric address inspection), and equates
    weak-control-block upgrade outcomes modulo `ρ`. -/
structure SourceExecObsIso (ρ : ObjRenaming) (obs₁ obs₂ : SourceExecObs) : Prop where
  retVal_iso : obs₁.retVal.map (CoreVal.rename ρ) = obs₂.retVal
  reachLive_iff : ∀ o, obs₁.reachLive o ↔ obs₂.reachLive (ρ.fwd o)
  reachObjTy_eq : ∀ o, obs₁.reachLive o → obs₁.reachObjTy o = obs₂.reachObjTy (ρ.fwd o)
  reachSlots_iso : ∀ o s, obs₁.reachLive o →
    (obs₁.reachSlots o s).map (renameVal ρ) = obs₂.reachSlots (ρ.fwd o) s
  weakUpgrade_iso : ∀ cb, (obs₁.weakUpgradeOutcome cb).map ρ.fwd = obs₂.weakUpgradeOutcome cb

theorem SourceExecObsIso.refl (obs : SourceExecObs) : SourceExecObsIso ObjRenaming.id obs obs where
  retVal_iso := by cases obs.retVal with | none => rfl | some v => simp [CoreVal.rename_id]
  reachLive_iff := fun _ => Iff.rfl
  reachObjTy_eq := fun _ _ => rfl
  reachSlots_iso := fun o s _ => by
    change (obs.reachSlots o s).map (renameVal ObjRenaming.id) = obs.reachSlots o s
    cases obs.reachSlots o s with
    | none => rfl
    | some v => simp [renameVal_id]
  weakUpgrade_iso := fun cb => by cases h : obs.weakUpgradeOutcome cb <;> rfl

theorem SourceExecObsIso.scalar_iff {ρ : ObjRenaming} {obs₁ obs₂ : SourceExecObs}
    (h : SourceExecObsIso ρ obs₁ obs₂) (n : Int) :
    obs₁.retVal = some (.scalar n) ↔ obs₂.retVal = some (.scalar n) := by
  have hr := h.retVal_iso
  constructor
  · intro h1; rw [h1] at hr; simpa [CoreVal.rename] using hr.symm
  · intro h2; rw [h2] at hr
    cases h1 : obs₁.retVal with
    | none => simp [h1] at hr
    | some v =>
      rw [h1] at hr; simp only [Option.map_some, Option.some.injEq] at hr
      cases v <;> simp [CoreVal.rename] at hr
      subst hr; rfl

theorem SourceExecObsIso.null_iff {ρ : ObjRenaming} {obs₁ obs₂ : SourceExecObs}
    (h : SourceExecObsIso ρ obs₁ obs₂) :
    obs₁.retVal = some .null ↔ obs₂.retVal = some .null := by
  have hr := h.retVal_iso
  constructor
  · intro h1; rw [h1] at hr; simpa [CoreVal.rename] using hr.symm
  · intro h2; rw [h2] at hr
    cases h1 : obs₁.retVal with
    | none => simp [h1] at hr
    | some v =>
      rw [h1] at hr; simp only [Option.map_some, Option.some.injEq] at hr
      cases v <;> simp [CoreVal.rename] at hr
      rfl

theorem SourceExecObsIso.weakUpgrade_isSome_iff {ρ : ObjRenaming} {obs₁ obs₂ : SourceExecObs}
    (h : SourceExecObsIso ρ obs₁ obs₂) (cb : WeakId) :
    (obs₁.weakUpgradeOutcome cb).isSome ↔ (obs₂.weakUpgradeOutcome cb).isSome := by
  rw [← h.weakUpgrade_iso cb]; simp

/-- `WF`-independent source-level weak-reference observation specification `O_spec^src(fn, sst0)`:
    an observable outcome `obs` is permitted iff some legal `SourceCoreTrace` starting at `sst0`
    halts with an observation isomorphic to `obs` modulo an abstract object bijection `ρ`. -/
def SourceSpecObsSet (strongSlots : TypeId → List SlotId) (srcOracle : SourceCallOracle)
    (fn : CoreFunction) (sst0 : SourceExecState) (obs : SourceExecObs) : Prop :=
  ∃ str sst_f ρ,
    SourceCoreTrace strongSlots srcOracle fn str ∧
    str.head? = some sst0 ∧
    str.getLast? = some sst_f ∧
    sst_f.returned.isSome = true ∧
    SourceExecObsIso ρ (SourceExecState.toObs sst_f) obs

/-! ### 11.3 Projection `projectToSourceHeap` & Reachability Equivalence -/

/-- Erasure projection from runtime `SafeState` to `SourceHeapState`, erasing `rc`, `inWitness`,
    `sNew`, `sOld`, and `allocCtr` (retaining only live domain, ARC bit, static type, strong
    pointer slots, program roots, and weak CB targets). -/
def projectToSourceHeap (TG : TypeGraph) (σ : SafeState) : SourceHeapState where
  liveObjs := fun o => decide (o ∈ σ.liveIds)
  isArcObj := fun o => σ.isArc o
  objTy := fun o => match σ.heap o with | some r => r.ty | none => 0
  slots := fun o s => match σ.heap o with
    | some r => if s ∈ TG.strongSlots r.ty then r.slots s else none
    | none => none
  roots := σ.roots
  weakCB := fun cb => (σ.weakCB cb).map WeakRecord.target

/-- Erasure projection from runtime `ExecState` to `SourceExecState`. -/
def projectToSourceExec (TG : TypeGraph) (st : ExecState) : SourceExecState where
  blk := st.blk
  idx := st.idx
  regs := st.regs
  ownedMult := st.ownedMult
  extRoots := st.extRoots
  weakTys := st.weakTys
  heap := projectToSourceHeap TG st.heap
  nextObj := st.nextObj
  nextWeak := st.nextWeak
  returned := st.returned

/-- Projected source-level call oracle corresponding to a runtime `CallOracle`. -/
def projectCallOracle (TG : TypeGraph) (oracle : CallOracle) : SourceCallOracle :=
  fun fid args abi retTy pre post =>
    ∃ σ σ',
      projectToSourceHeap TG σ = pre.1 ∧
      projectToSourceHeap TG σ' = post.1 ∧
      oracle fid args abi retTy (σ, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2)
        (σ', post.2.1, post.2.2.1, post.2.2.2.1, post.2.2.2.2)

/-- Checked runtime observation set `O_checked(fn, st0)` projected to `SourceExecObs`. -/
def CheckedObsSet (TG : TypeGraph) (oracle : CallOracle) (fn : CoreFunction)
    (st0 : ExecState) (obs : SourceExecObs) : Prop :=
  ∃ tr st_f,
    CoreTrace TG oracle true fn tr ∧
    tr.head? = some st0 ∧
    tr.getLast? = some st_f ∧
    st_f.returned.isSome = true ∧
    obs = SourceExecState.toObs (projectToSourceExec TG st_f)

private theorem sourceEdge_project_iff (TG : TypeGraph) (σ : SafeState) (u : ObjId) (s : SlotId) (v : ObjId) :
    SourceEdge (projectToSourceHeap TG σ) u s v ↔ ⟨u, s, v⟩ ∈ (σ.G_heap TG).edges := by
  unfold SourceEdge projectToSourceHeap
  simp only [decide_eq_true_eq]
  change (u ∈ σ.liveIds ∧ _ ∧ v ∈ σ.liveIds) ↔ ⟨u, s, v⟩ ∈ σ.heapEdges TG
  rw [SafeState.mem_heapEdges_iff]
  constructor
  · rintro ⟨hu, hslot, hv⟩
    cases hru : σ.heap u with
    | none => rw [hru] at hslot; cases hslot
    | some r =>
      rw [hru] at hslot; dsimp only at hslot
      by_cases hs : s ∈ TG.strongSlots r.ty
      · simp only [hs, ite_true] at hslot
        exact ⟨r, rfl, hs, hslot, hv⟩
      · simp [hs] at hslot
  · rintro ⟨r, hru, hs, hval, hv⟩
    exact ⟨(σ.heap_dom u).mp (by simp [hru]), by simp [hru, hs, hval], hv⟩

/-- **Reachability Projection Equivalence (`wf_reach_iff_sourceReach`)**:
    Under `WF TG σ`, runtime heap reachability `SafeState.Reach_heap TG σ o` coincides
    exactly with pure source-level strong reachability `SourceReach (projectToSourceHeap TG σ) o`. -/
theorem wf_reach_iff_sourceReach {TG : TypeGraph} {σ : SafeState} (_hwf : WF TG σ) (o : ObjId) :
    SafeState.Reach_heap TG σ o ↔ SourceReach (projectToSourceHeap TG σ) o := by
  have hpath_mp : ∀ a b, Reach (σ.G_heap TG) a b → SourcePath (projectToSourceHeap TG σ) a b := by
    intro a b hr
    induction hr with
    | refl => exact SourcePath.refl _
    | step hadj _ ih =>
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      cases e with | mk src slot dst =>
      dsimp only at hsrc hdst; subst hsrc; subst hdst
      exact SourcePath.step ((sourceEdge_project_iff TG σ src slot dst).mpr he) ih
  have hpath_mpr : ∀ a b, SourcePath (projectToSourceHeap TG σ) a b → Reach (σ.G_heap TG) a b := by
    intro a b hp
    induction hp with
    | refl => exact Reach.refl _
    | @step u v w s he _ ih =>
      have he' := (sourceEdge_project_iff TG σ u s v).mp he
      exact Reach.step ⟨⟨u, s, v⟩, he', rfl, rfl⟩ ih
  unfold SafeState.Reach_heap ReachSet SafeState.rootSupp SourceReach
  change (o ∈ σ.liveIds ∧ ∃ r, σ.roots r ≥ 1 ∧ Reach (σ.G_heap TG) r o) ↔
    (decide (o ∈ σ.liveIds) = true ∧ ∃ r, σ.roots r ≥ 1 ∧ SourcePath (projectToSourceHeap TG σ) r o)
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hl, r, hr, hp⟩; exact ⟨hl, r, hr, hpath_mp r o hp⟩
  · rintro ⟨hl, r, hr, hp⟩; exact ⟨hl, r, hr, hpath_mpr r o hp⟩

/-! ### 11.4 Projection of Mutator & Collector Steps to `SourceCoreStep` and `SourceReclaimClosedUnreach` -/

private theorem projectToSourceHeap_incRoot (TG : TypeGraph) (σ : SafeState) (o : ObjId) :
    projectToSourceHeap TG (σ.incRoot o) = (projectToSourceHeap TG σ).incRoot o :=
  rfl

private theorem projectToSourceHeap_decRoot (TG : TypeGraph) (σ : SafeState) (o : ObjId) :
    projectToSourceHeap TG (σ.decRoot o) = (projectToSourceHeap TG σ).decRoot o :=
  rfl

private theorem projectToSourceHeap_setRc (TG : TypeGraph) (σ : SafeState) (o : ObjId) (k : Nat) :
    projectToSourceHeap TG (σ.setRc o k) = projectToSourceHeap TG σ := by
  unfold projectToSourceHeap SafeState.setRc SafeState.updateObj
  dsimp only
  congr 1
  · funext x; unfold SafeState.isArc
    by_cases h : x = o
    · subst h; simp only [ite_true]; cases σ.heap x <;> rfl
    · simp [h]
  · funext x
    by_cases h : x = o
    · subst h; simp only [ite_true]; cases σ.heap x <;> rfl
    · simp [h]
  · funext x s
    by_cases h : x = o
    · subst h; simp only [ite_true]; cases σ.heap x <;> rfl
    · simp [h]

private theorem projectToSourceHeap_recordWitness (TG : TypeGraph) (σ : SafeState) (u : ObjId) :
    projectToSourceHeap TG (σ.recordWitness u) = projectToSourceHeap TG σ := by
  unfold SafeState.recordWitness
  split
  · rfl
  · unfold projectToSourceHeap SafeState.updateObj
    dsimp only
    congr 1
    · funext x; unfold SafeState.isArc
      by_cases h : x = u
      · subst h; simp only [ite_true]; cases σ.heap x <;> rfl
      · simp [h]
    · funext x
      by_cases h : x = u
      · subst h; simp only [ite_true]; cases σ.heap x <;> rfl
      · simp [h]
    · funext x s
      by_cases h : x = u
      · subst h; simp only [ite_true]; cases σ.heap x <;> rfl
      · simp [h]

private theorem projectToSourceHeap_micro5 (TG : TypeGraph) (σ : SafeState) (u : ObjId) (y : Val)
    (π : StoreBarrierPolicy) :
    projectToSourceHeap TG (micro5_witnessBarrier TG σ u y π) = projectToSourceHeap TG σ := by
  unfold micro5_witnessBarrier
  cases π with
  | elide => rfl
  | barrier =>
    cases y with
    | null | scalar => rfl
    | ptr _ =>
      dsimp only
      split
      · exact projectToSourceHeap_recordWitness TG σ u
      · rfl

private theorem projectToSourceHeap_micro1_copy (TG : TypeGraph) (σ : SafeState) (y : Val) :
    projectToSourceHeap TG (micro1_copy σ y) = projectToSourceHeap TG σ := by
  unfold micro1_copy
  cases y with
  | null | scalar => rfl
  | ptr v =>
    dsimp only
    split
    · next rv _ =>
      by_cases hi : rv.immortal
      · simp [hi]
      · simp only [hi, Bool.false_eq_true, ite_false]
        exact projectToSourceHeap_setRc TG σ v (rv.rc + 1)
    · rfl

private theorem projectToSourceHeap_execAddRoot (TG : TypeGraph) (σ : SafeState) (o : ObjId) :
    projectToSourceHeap TG (execAddRoot σ o) = (projectToSourceHeap TG σ).incRoot o := by
  unfold execAddRoot
  dsimp only
  split
  · next ro _ =>
    by_cases hi : ro.immortal
    · simp [hi]; rfl
    · simp only [hi, Bool.false_eq_true, ite_false]
      exact projectToSourceHeap_setRc TG (σ.incRoot o) o (ro.rc + 1)
  · rfl

private theorem projectToSourceHeap_setSlot {TG : TypeGraph} {σ : SafeState}
    (hdom : ∀ o r, σ.heap o = some r → ∀ s, (r.slots s).isSome ↔ s ∈ TG.strongSlots r.ty)
    (u : ObjId) (slot : SlotId) (y : Val) :
    projectToSourceHeap TG (σ.setSlot u slot y) = (projectToSourceHeap TG σ).setSlot u slot y := by
  have hlive_eq : (projectToSourceHeap TG (σ.setSlot u slot y)).liveObjs =
      ((projectToSourceHeap TG σ).setSlot u slot y).liveObjs := by
    unfold SourceHeapState.setSlot; split <;> rfl
  have harc_eq : (projectToSourceHeap TG (σ.setSlot u slot y)).isArcObj =
      ((projectToSourceHeap TG σ).setSlot u slot y).isArcObj := by
    funext x
    have h1 : (projectToSourceHeap TG (σ.setSlot u slot y)).isArcObj x = (projectToSourceHeap TG σ).isArcObj x := by
      unfold projectToSourceHeap SafeState.isArc SafeState.setSlot SafeState.updateObj; dsimp only
      by_cases hx : x = u
      · subst hx; simp only [ite_true]; cases σ.heap x <;> rfl
      · simp [hx]
    have h2 : ((projectToSourceHeap TG σ).setSlot u slot y).isArcObj x = (projectToSourceHeap TG σ).isArcObj x := by
      unfold SourceHeapState.setSlot; split <;> rfl
    exact h1.trans h2.symm
  have hty_eq : (projectToSourceHeap TG (σ.setSlot u slot y)).objTy =
      ((projectToSourceHeap TG σ).setSlot u slot y).objTy := by
    funext x
    have h1 : (projectToSourceHeap TG (σ.setSlot u slot y)).objTy x = (projectToSourceHeap TG σ).objTy x := by
      unfold projectToSourceHeap SafeState.setSlot SafeState.updateObj; dsimp only
      by_cases hx : x = u
      · subst hx; simp only [ite_true]; cases σ.heap x <;> rfl
      · simp [hx]
    have h2 : ((projectToSourceHeap TG σ).setSlot u slot y).objTy x = (projectToSourceHeap TG σ).objTy x := by
      unfold SourceHeapState.setSlot; split <;> rfl
    exact h1.trans h2.symm
  have hrt_eq : (projectToSourceHeap TG (σ.setSlot u slot y)).roots =
      ((projectToSourceHeap TG σ).setSlot u slot y).roots := by
    unfold SourceHeapState.setSlot; split <;> rfl
  have hwb_eq : (projectToSourceHeap TG (σ.setSlot u slot y)).weakCB =
      ((projectToSourceHeap TG σ).setSlot u slot y).weakCB := by
    unfold SourceHeapState.setSlot; split <;> rfl
  have hsl_eq : (projectToSourceHeap TG (σ.setSlot u slot y)).slots =
      ((projectToSourceHeap TG σ).setSlot u slot y).slots := by
    funext x s
    unfold SourceHeapState.setSlot projectToSourceHeap SafeState.setSlot SafeState.updateObj
    dsimp only
    by_cases hnone : σ.heap u = none
    · have hnot : u ∉ σ.liveIds := fun hm => by have := (σ.heap_dom u).mpr hm; simp [hnone] at this
      simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
      by_cases hx : x = u
      · subst hx; simp [hnone]
      · simp [hx]
    · obtain ⟨ru, hu⟩ := Option.ne_none_iff_exists'.mp hnone
      have hmem : u ∈ σ.liveIds := (σ.heap_dom u).mp (by simp [hu])
      by_cases hs : slot ∈ TG.strongSlots ru.ty
      · have hsome : (ru.slots slot).isSome = true := (hdom u ru hu slot).mpr hs
        simp only [hmem, decide_true, Bool.true_and, hu, hs, ite_true, hsome]
        by_cases hx : x = u
        · subst hx
          by_cases hss : s = slot
          · subst hss; simp [hs]
          · simp [hu, hss]
        · simp [hx]
      · simp only [hmem, decide_true, Bool.true_and, hu, hs, ite_false, Option.isSome_none, Bool.false_eq_true]
        by_cases hx : x = u
        · subst hx
          by_cases hss : s = slot
          · subst hss; simp [hu, hs]
          · simp [hu, hss]
        · simp [hx]
  cases hL : projectToSourceHeap TG (σ.setSlot u slot y)
  cases hR : (projectToSourceHeap TG σ).setSlot u slot y
  rw [hL, hR] at hlive_eq harc_eq hty_eq hsl_eq hrt_eq hwb_eq
  dsimp only at hlive_eq harc_eq hty_eq hsl_eq hrt_eq hwb_eq
  subst hlive_eq; subst harc_eq; subst hty_eq; subst hsl_eq; subst hrt_eq; subst hwb_eq
  rfl

private theorem projectToSourceHeap_execAlloc (TG : TypeGraph) (σ : SafeState)
    (o : ObjId) (hfresh : o ∉ σ.liveIds) (t : TypeId) :
    projectToSourceHeap TG (execAlloc TG σ o hfresh t) =
      (projectToSourceHeap TG σ).alloc TG.strongSlots o t := by
  unfold projectToSourceHeap execAlloc SourceHeapState.alloc
  dsimp only
  congr 1
  · funext x
    by_cases h : x = o
    · subst h; simp
    · simp [h]
  · funext x; unfold SafeState.isArc
    by_cases h : x = o
    · subst h; simp
    · simp [h]
  · funext x
    by_cases h : x = o
    · subst h; simp
    · simp [h]
  · funext x s
    by_cases h : x = o
    · subst h
      by_cases hs : s ∈ TG.strongSlots t <;> simp [hs]
    · simp [h]

/-- Clean projection properties for `cascadeReleaseFuel` (requires only `q ∈ liveIds → isArc q = true`,
    handling self-looping `z ∈ arcChildren TG σ z` cleanly without `PreReleaseWF`!). -/
private theorem cascadeReleaseFuel_proj_props {TG : TypeGraph} :
    ∀ fuel (σ : SafeState) (Q popped : List ObjId) (pops frees : Nat),
      (∀ q ∈ Q, q ∈ σ.liveIds → σ.isArc q = true) →
      let σ' := (cascadeReleaseFuel TG fuel σ Q popped pops frees).1
      (∀ o, o ∈ σ'.liveIds → o ∈ σ.liveIds) ∧
      (∀ o, o ∈ σ.liveIds → o ∉ σ'.liveIds → σ.isArc o = true) ∧
      (∀ o, o ∈ σ'.liveIds → ∀ r', σ'.heap o = some r' →
        ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots) ∧
      σ'.roots = σ.roots ∧
      (∀ cb, σ.weakCB cb = none → σ'.weakCB cb = none) ∧
      (∀ cb wr, σ.weakCB cb = some wr → wr.target = none → σ'.weakCB cb = some wr) ∧
      (∀ cb wr o, σ.weakCB cb = some wr → wr.target = some o →
        ((o ∈ σ.liveIds ∧ o ∉ σ'.liveIds) → σ'.weakCB cb = some { wr with target := none }) ∧
        (¬ (o ∈ σ.liveIds ∧ o ∉ σ'.liveIds) → σ'.weakCB cb = some wr)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro σ _ _ _ _ _
    exact ⟨fun _ h => h, fun _ h1 h2 => absurd h1 h2,
      fun _ _ r' hr' => ⟨r', hr', rfl, rfl, rfl⟩, rfl,
      fun _ h => h, fun _ _ h _ => h,
      fun _ _ _ h _ => ⟨fun ⟨h1, h2⟩ => absurd h1 h2, fun _ => h⟩⟩
  | succ fuel ih =>
    intro σ Q popped pops frees hQ
    cases Q with
    | nil =>
      exact ⟨fun _ h => h, fun _ h1 h2 => absurd h1 h2,
        fun _ _ r' hr' => ⟨r', hr', rfl, rfl, rfl⟩, rfl,
        fun _ h => h, fun _ _ h _ => h,
        fun _ _ _ h _ => ⟨fun ⟨h1, h2⟩ => absurd h1 h2, fun _ => h⟩⟩
    | cons z rest =>
      unfold cascadeReleaseFuel cascadeStep
      dsimp only
      have hQ_rest : ∀ q ∈ rest, q ∈ σ.liveIds → σ.isArc q = true :=
        fun q hq hl => hQ q (List.mem_cons_of_mem z hq) hl
      split
      · exact ih σ rest (z :: popped) (pops + 1) frees hQ_rest
      · next rz hrz =>
        have hz_live : z ∈ σ.liveIds := (σ.heap_dom z).mp (by simp [hrz])
        by_cases hgt : rz.rc > 1
        · simp only [hgt, ite_true]
          have hset_isArc : ∀ q, (σ.setRc z (rz.rc - 1)).isArc q = σ.isArc q := by
            intro q; unfold SafeState.isArc SafeState.setRc SafeState.updateObj; dsimp only
            by_cases hqz : q = z
            · subst hqz; simp only [ite_true]; cases σ.heap q <;> rfl
            · simp [hqz]
          have hQ1 : ∀ q ∈ rest, q ∈ (σ.setRc z (rz.rc - 1)).liveIds → (σ.setRc z (rz.rc - 1)).isArc q = true := by
            intro q hq hl; rw [hset_isArc]; exact hQ_rest q hq hl
          have ⟨hsub, harc, hsurv, hrt, hwn, hwi, hwl⟩ := ih (σ.setRc z (rz.rc - 1)) rest (z :: popped) (pops + 1) frees hQ1
          refine ⟨hsub, fun o ho hno => by have := harc o ho hno; rwa [hset_isArc] at this,
            fun o ho r' hr' => by
              obtain ⟨r1, hr1, hty, himm, hsl⟩ := hsurv o ho r' hr'
              simp only [SafeState.setRc, SafeState.updateObj] at hr1
              by_cases hoz : o = z
              · subst hoz; simp only [ite_true, hrz, Option.map_some, Option.some.injEq] at hr1
                subst hr1; exact ⟨rz, hrz, hty, himm, hsl⟩
              · simp only [hoz, ite_false] at hr1; exact ⟨r1, hr1, hty, himm, hsl⟩,
            hrt, hwn, hwi, hwl⟩
        · simp only [hgt, ite_false]
          have hz_arc : σ.isArc z = true := hQ z (List.mem_cons_self ..) hz_live
          have hQ1 : ∀ q ∈ SafeState.arcChildren TG σ z ++ rest,
              q ∈ (σ.deleteObj z).liveIds → (σ.deleteObj z).isArc q = true := by
            intro q hq hl
            simp only [SafeState.deleteObj, List.mem_filter, decide_eq_true_eq] at hl
            have hq_arc : σ.isArc q = true := by
              rcases List.mem_append.mp hq with hc | hr
              · exact SafeState.arcChildren_mem_isArc hc
              · exact hQ_rest q hr hl.1
            unfold SafeState.isArc SafeState.deleteObj
            dsimp only
            simp only [hl.2, ite_false]
            exact hq_arc
          have ⟨hsub, harc, hsurv, hrt, hwn, hwi, hwl⟩ :=
            ih (σ.deleteObj z) (SafeState.arcChildren TG σ z ++ rest) (z :: popped) (pops + 1) (frees + 1) hQ1
          have hsub' : ∀ o, o ∈ (cascadeReleaseFuel TG fuel (σ.deleteObj z)
              (SafeState.arcChildren TG σ z ++ rest) (z :: popped) (pops + 1) (frees + 1)).1.liveIds →
              o ∈ σ.liveIds := fun o ho =>
            (List.mem_filter.mp (hsub o ho)).1
          have hz_dead : z ∉ (cascadeReleaseFuel TG fuel (σ.deleteObj z)
              (SafeState.arcChildren TG σ z ++ rest) (z :: popped) (pops + 1) (frees + 1)).1.liveIds := fun hm =>
            (decide_eq_true_eq.mp (List.mem_filter.mp (hsub z hm)).2) rfl
          refine ⟨hsub', ?_, ?_, hrt, ?_, ?_, ?_⟩
          · intro o ho hno
            by_cases hoz : o = z
            · subst hoz; exact hz_arc
            · have ho1 : o ∈ (σ.deleteObj z).liveIds :=
                List.mem_filter.mpr ⟨ho, decide_eq_true_eq.mpr hoz⟩
              have ha1 := harc o ho1 hno
              unfold SafeState.isArc SafeState.deleteObj at ha1
              dsimp only at ha1
              simp only [hoz, ite_false] at ha1
              exact ha1
          · intro o ho r' hr'
            have ho1 := hsub o ho
            obtain ⟨r1, hr1, hty, himm, hsl⟩ := hsurv o ho r' hr'
            have hoz : o ≠ z := decide_eq_true_eq.mp (List.mem_filter.mp ho1).2
            simp only [SafeState.deleteObj, hoz, ite_false] at hr1
            exact ⟨r1, hr1, hty, himm, hsl⟩
          · intro cb hcb
            apply hwn cb
            simp [SafeState.deleteObj, hcb]
          · intro cb wr hcb htar
            apply hwi cb wr
            · simp [SafeState.deleteObj, hcb, htar]
            · exact htar
          · intro cb wr o hcb htar
            by_cases hoz : o = z
            · subst hoz
              have hdel_cb : (σ.deleteObj o).weakCB cb = some { wr with target := none } := by
                simp [SafeState.deleteObj, hcb, htar]
              have hfin := hwi cb { wr with target := none } hdel_cb rfl
              exact ⟨fun _ => hfin, fun hnot => absurd ⟨hz_live, hz_dead⟩ hnot⟩
            · have hdel_cb : (σ.deleteObj z).weakCB cb = some wr := by
                simp [SafeState.deleteObj, hcb, htar, hoz]
              have ⟨h1, h2⟩ := hwl cb wr o hdel_cb htar
              refine ⟨fun ⟨ho_l, ho_nl⟩ => h1 ⟨List.mem_filter.mpr ⟨ho_l, decide_eq_true_eq.mpr hoz⟩, ho_nl⟩,
                fun hnot => h2 (fun ⟨ho1, ho_nl⟩ => hnot ⟨(List.mem_filter.mp ho1).1, ho_nl⟩)⟩

/-- Core projection theorem for `cascadeRelease`: given ONLY `WF TG σ'` (or `slots_dom`,
    `i3_root_closure`, `i3_heap_closure` on `σ'`) and `∀ q ∈ Q, q ∈ σ.liveIds → σ.isArc q = true`,
    `cascadeRelease TG σ Q` projects to `SourceReclaimClosedUnreach` on its freed set `X`! -/
private theorem cascadeRelease_projects_to_reclaim {TG : TypeGraph} {σ : SafeState} {Q : List ObjId}
    (hQ : ∀ q ∈ Q, q ∈ σ.liveIds → σ.isArc q = true)
    (hroot' : ∀ o, (cascadeRelease TG σ Q).1.roots o ≥ 1 → o ∈ (cascadeRelease TG σ Q).1.liveIds)
    (hheap' : ∀ o r s v, (cascadeRelease TG σ Q).1.heap o = some r → s ∈ TG.strongSlots r.ty →
      r.slots s = some (Val.ptr v) → v ∈ (cascadeRelease TG σ Q).1.liveIds) :
    let σ' := (cascadeRelease TG σ Q).1
    SourceReclaimClosedUnreach (projectToSourceHeap TG σ)
      (fun o => o ∈ σ.liveIds ∧ o ∉ σ'.liveIds) (projectToSourceHeap TG σ') := by
  intro σ'
  obtain ⟨hsub, harc, hsurv, hrt, hwn, hwi, hwl⟩ :=
    cascadeReleaseFuel_proj_props (Q.length + (σ.G_heap TG).edges.length) σ Q [] 0 0 hQ
  have hinc : ∀ u s v, (projectToSourceHeap TG σ).liveObjs u = true →
      (projectToSourceHeap TG σ).slots u s = some (Val.ptr v) →
      (v ∈ σ.liveIds ∧ v ∉ σ'.liveIds) → (u ∈ σ.liveIds ∧ u ∉ σ'.liveIds) := by
    intro u s v hu hsl ⟨_, hv_dead⟩
    have hu_live : u ∈ σ.liveIds := decide_eq_true_eq.mp hu
    refine ⟨hu_live, fun hu' => hv_dead ?_⟩
    have hsome' : (σ'.heap u).isSome := (σ'.heap_dom u).mpr hu'
    cases hru' : σ'.heap u with
    | none => simp [hru'] at hsome'
    | some ru' =>
      obtain ⟨ru, hru, hty, _, hslots⟩ := hsurv u hu' ru' hru'
      unfold projectToSourceHeap at hsl; dsimp only at hsl; rw [hru] at hsl
      by_cases hs : s ∈ TG.strongSlots ru.ty
      · simp only [hs, ite_true] at hsl
        exact hheap' u ru' s v hru' (hty ▸ hs) (hslots ▸ hsl)
      · simp [hs] at hsl
  have hreach_surv : ∀ o, SourceReach (projectToSourceHeap TG σ) o → o ∈ σ'.liveIds := by
    rintro o ⟨_, r, hr, hp⟩
    have hwalk : ∀ a b, SourcePath (projectToSourceHeap TG σ) a b → a ∈ σ'.liveIds → b ∈ σ'.liveIds := by
      intro a b p
      induction p with
      | refl => exact id
      | @step u v w s he _ ih =>
        intro hu'
        have hv' : v ∈ σ'.liveIds := by
          by_cases hvm : v ∈ σ'.liveIds
          · exact hvm
          · exact absurd hu' (hinc u s v he.1 he.2.1 ⟨decide_eq_true_eq.mp he.2.2, hvm⟩).2
        exact ih hv'
    exact hwalk r o hp (hroot' r (hrt ▸ hr))
  refine {
    reclaim_live := fun o ⟨hl, _⟩ => decide_eq_true_eq.mpr hl
    reclaim_arc := fun o ⟨hl, hnl⟩ => harc o hl hnl
    reclaim_unreach := fun o ⟨_, hnl⟩ hreach => hnl (hreach_surv o hreach)
    incoming_closed := hinc
    liveObjs_spec := fun o => by
      unfold projectToSourceHeap; dsimp only; simp only [decide_eq_true_eq]
      exact ⟨fun hm => ⟨hsub o hm, fun ⟨_, hnl⟩ => hnl hm⟩,
        fun ⟨hl, hnot⟩ => Classical.byContradiction fun hnl => hnot ⟨hl, hnl⟩⟩
    isArc_surv := fun o ho' => by
      have hm' : o ∈ σ'.liveIds := decide_eq_true_eq.mp ho'
      have hsome' := (σ'.heap_dom o).mpr hm'
      cases hr' : σ'.heap o with
      | none => simp [hr'] at hsome'
      | some r' =>
        obtain ⟨r, hr, _, himm, _⟩ := hsurv o hm' r' hr'
        simp [projectToSourceHeap, SafeState.isArc, hr', hr, himm]
    objTy_surv := fun o ho' => by
      have hm' : o ∈ σ'.liveIds := decide_eq_true_eq.mp ho'
      have hsome' := (σ'.heap_dom o).mpr hm'
      cases hr' : σ'.heap o with
      | none => simp [hr'] at hsome'
      | some r' =>
        obtain ⟨r, hr, hty, _, _⟩ := hsurv o hm' r' hr'
        simp [projectToSourceHeap, hr', hr, hty]
    slots_surv := fun o ho' => by
      have hm' : o ∈ σ'.liveIds := decide_eq_true_eq.mp ho'
      have hsome' := (σ'.heap_dom o).mpr hm'
      cases hr' : σ'.heap o with
      | none => simp [hr'] at hsome'
      | some r' =>
        obtain ⟨r, hr, hty, _, hsl⟩ := hsurv o hm' r' hr'
        funext s; simp [projectToSourceHeap, hr', hr, hty, hsl]
    dead_cleared := fun o ⟨_, hnl⟩ => by
      have hnone : σ'.heap o = none := by
        cases hh : σ'.heap o with
        | none => rfl
        | some _ => exact absurd ((σ'.heap_dom o).mp (by simp [hh])) hnl
      refine ⟨by simp [projectToSourceHeap, SafeState.isArc, hnone],
        by simp [projectToSourceHeap, hnone],
        by funext s; simp [projectToSourceHeap, hnone]⟩
    roots_eq := hrt
    weakCB_none := fun cb hcb => by
      unfold projectToSourceHeap at hcb ⊢; dsimp only at hcb ⊢
      cases hc : σ.weakCB cb with
      | none =>
        have h1 : σ'.weakCB cb = none := hwn cb hc
        rw [h1]; rfl
      | some wr => simp [hc] at hcb
    weakCB_inv := fun cb hcb => by
      unfold projectToSourceHeap at hcb ⊢; dsimp only at hcb ⊢
      cases hc : σ.weakCB cb with
      | none => simp [hc] at hcb
      | some wr =>
        simp only [hc, Option.map_some, Option.some.injEq] at hcb
        have h1 : σ'.weakCB cb = some wr := hwi cb wr hc hcb
        rw [h1]; simp [hcb]
    weakCB_live := fun cb o hcb => by
      unfold projectToSourceHeap at hcb ⊢; dsimp only at hcb ⊢
      cases hc : σ.weakCB cb with
      | none => simp [hc] at hcb
      | some wr =>
        simp only [hc, Option.map_some, Option.some.injEq] at hcb
        have ⟨h1, h2⟩ := hwl cb wr o hc hcb
        refine ⟨fun hx => ?_, fun hnx => ?_⟩
        · have h1' : σ'.weakCB cb = some { wr with target := none } := h1 hx
          rw [h1']; rfl
        · have h2' : σ'.weakCB cb = some wr := h2 hnx
          rw [h2']; simp [hcb]
  }

/-- **Collector Projection Theorem (`multiRoundSoundSpec_projects_to_reclaim`)**:
    Every collector transition satisfying `MultiRoundSoundSpec` (covering BOTH `minorGC TG U` and
    `majorGC TG U` for ANY admissible `U : SurvivorOperator TG`) projects directly to an allowed
    `SourceReclaimClosedUnreach` step on its freed unreachable ARC subset `X`! -/
theorem multiRoundSoundSpec_projects_to_reclaim {TG : TypeGraph} {σ σ' : SafeState}
    (hwf : WF TG σ) (hspec : MultiRoundSoundSpec TG σ σ') :
    SourceReclaimClosedUnreach (projectToSourceHeap TG σ)
      (fun o => o ∈ σ.liveIds ∧ o ∉ σ'.liveIds) (projectToSourceHeap TG σ') := by
  have hinc : ∀ u s v, (projectToSourceHeap TG σ).liveObjs u = true →
      (projectToSourceHeap TG σ).slots u s = some (Val.ptr v) →
      (v ∈ σ.liveIds ∧ v ∉ σ'.liveIds) → (u ∈ σ.liveIds ∧ u ∉ σ'.liveIds) := by
    intro u s v hu hsl ⟨_, hv_dead⟩
    refine ⟨decide_eq_true_eq.mp hu, fun hu' => hv_dead ?_⟩
    have hsome' := (σ'.heap_dom u).mpr hu'
    cases hru' : σ'.heap u with
    | none => simp [hru'] at hsome'
    | some ru' =>
      obtain ⟨ru, hru, hty, _, hslots, _⟩ := hspec.surv_pres u hu' ru' hru'
      unfold projectToSourceHeap at hsl; dsimp only at hsl; rw [hru] at hsl
      by_cases hs : s ∈ TG.strongSlots ru.ty
      · simp only [hs, ite_true] at hsl
        exact hspec.wf'.i3_heap_closure u ru' s v hru' (hty ▸ hs) (hslots ▸ hsl)
      · simp [hs] at hsl
  refine {
    reclaim_live := fun o ⟨hl, _⟩ => decide_eq_true_eq.mpr hl
    reclaim_arc := fun o ⟨hl, hnl⟩ => by
      cases ha : σ.isArc o with
      | true => exact ha
      | false => exact absurd (hspec.immortal_survives o hl ha) hnl
    reclaim_unreach := fun o ⟨_, hnl⟩ hreach =>
      hnl (hspec.reach_sub_live o ((wf_reach_iff_sourceReach hwf o).mpr hreach))
    incoming_closed := hinc
    liveObjs_spec := fun o => by
      unfold projectToSourceHeap; dsimp only; simp only [decide_eq_true_eq]
      exact ⟨fun hm => ⟨hspec.sub.1 o hm, fun ⟨_, hnl⟩ => hnl hm⟩,
        fun ⟨hl, hnot⟩ => Classical.byContradiction fun hnl => hnot ⟨hl, hnl⟩⟩
    isArc_surv := fun o ho' => by
      have hm' := decide_eq_true_eq.mp ho'
      have hsome' := (σ'.heap_dom o).mpr hm'
      cases hr' : σ'.heap o with
      | none => simp [hr'] at hsome'
      | some r' =>
        obtain ⟨r, hr, _, himm, _, _⟩ := hspec.surv_pres o hm' r' hr'
        simp [projectToSourceHeap, SafeState.isArc, hr', hr, himm]
    objTy_surv := fun o ho' => by
      have hm' := decide_eq_true_eq.mp ho'
      have hsome' := (σ'.heap_dom o).mpr hm'
      cases hr' : σ'.heap o with
      | none => simp [hr'] at hsome'
      | some r' =>
        obtain ⟨r, hr, hty, _, _, _⟩ := hspec.surv_pres o hm' r' hr'
        simp [projectToSourceHeap, hr', hr, hty]
    slots_surv := fun o ho' => by
      have hm' := decide_eq_true_eq.mp ho'
      have hsome' := (σ'.heap_dom o).mpr hm'
      cases hr' : σ'.heap o with
      | none => simp [hr'] at hsome'
      | some r' =>
        obtain ⟨r, hr, hty, _, hsl, _⟩ := hspec.surv_pres o hm' r' hr'
        funext s; simp [projectToSourceHeap, hr', hr, hty, hsl]
    dead_cleared := fun o ⟨_, hnl⟩ => by
      have hnone : σ'.heap o = none := by
        cases hh : σ'.heap o with
        | none => rfl
        | some _ => exact absurd ((σ'.heap_dom o).mp (by simp [hh])) hnl
      refine ⟨by simp [projectToSourceHeap, SafeState.isArc, hnone],
        by simp [projectToSourceHeap, hnone],
        by funext s; simp [projectToSourceHeap, hnone]⟩
    roots_eq := hspec.roots_eq
    weakCB_none := fun cb hcb => by
      unfold projectToSourceHeap at hcb ⊢; dsimp only at hcb ⊢
      cases hc : σ.weakCB cb with
      | none => rw [hspec.weakCB_spec cb, hc]; rfl
      | some wr => simp [hc] at hcb
    weakCB_inv := fun cb hcb => by
      unfold projectToSourceHeap at hcb ⊢; dsimp only at hcb ⊢
      cases hc : σ.weakCB cb with
      | none => simp [hc] at hcb
      | some wr =>
        simp only [hc, Option.map_some, Option.some.injEq] at hcb
        rw [hspec.weakCB_spec cb, hc]; simp [hcb]
    weakCB_live := fun cb o hcb => by
      unfold projectToSourceHeap at hcb ⊢; dsimp only at hcb ⊢
      cases hc : σ.weakCB cb with
      | none => simp [hc] at hcb
      | some wr =>
        simp only [hc, Option.map_some, Option.some.injEq] at hcb
        have ho_live : o ∈ σ.liveIds := SafeState.isArc_mem_liveIds ((hwf.i3_weak_closure cb wr hc).2 o hcb)
        rw [hspec.weakCB_spec cb, hc]; simp only [Option.map_some, hcb]
        exact ⟨fun ⟨_, hnl⟩ => by simp [hnl],
          fun hnot => by
            have hl' : o ∈ σ'.liveIds := Classical.byContradiction fun hnl => hnot ⟨ho_live, hnl⟩
            simp [hl', hcb]⟩
  }

/-- Helper: `micro5_witnessBarrier` preserves `slots_dom`, `i3_root_closure`, and `i3_heap_closure`. -/
private theorem wf_of_micro5_pre {TG : TypeGraph} {σ4 : SafeState} {u : ObjId} {y : Val}
    {π : StoreBarrierPolicy} (hwf' : WF TG (micro5_witnessBarrier TG σ4 u y π)) :
    (∀ o r, σ4.heap o = some r → ∀ s, (r.slots s).isSome ↔ s ∈ TG.strongSlots r.ty) ∧
    (∀ o, σ4.roots o ≥ 1 → o ∈ σ4.liveIds) ∧
    (∀ o r s v, σ4.heap o = some r → s ∈ TG.strongSlots r.ty → r.slots s = some (Val.ptr v) → v ∈ σ4.liveIds) := by
  have heq : HeapWitnessEquiv TG σ4 (micro5_witnessBarrier TG σ4 u y π) :=
    micro5_witnessBarrier_heapWitnessEquiv σ4 u y π
  refine ⟨?_, ?_, ?_⟩
  · intro o r hr s
    have hsome' := (heq.heap_some_iff o).mp (by simp [hr])
    cases hr' : (micro5_witnessBarrier TG σ4 u y π).heap o with
    | none => simp [hr'] at hsome'
    | some r' =>
      have ⟨hty, _, _, hsl, _⟩ := heq.heap_obs o r r' hr hr'
      rw [hsl, hty]; exact hwf'.slots_dom o r' hr' s
  · intro o hrt
    exact (heq.live_iff o).mpr (hwf'.i3_root_closure o (heq.roots_eq ▸ hrt))
  · intro o r s v hr hs hval
    have hsome' := (heq.heap_some_iff o).mp (by simp [hr])
    cases hr' : (micro5_witnessBarrier TG σ4 u y π).heap o with
    | none => simp [hr'] at hsome'
    | some r' =>
      have ⟨hty, _, _, hsl, _⟩ := heq.heap_obs o r r' hr hr'
      exact (heq.live_iff v).mpr (hwf'.i3_heap_closure o r' s v hr' (hty ▸ hs) (hsl ▸ hval))

/-- **Step Simulation Theorem (`coreStep_simulates_sourceCoreSteps`)**:
    Every runtime `CoreStep` (mutator or collector, checked `elideMode = true` OR forced `elideMode = false`)
    between `WF` states projects to 1 or 2 valid `WF`-independent `SourceCoreStep`s (a pure source
    mutator step optionally followed by `SourceCoreStep.reclaim` on the cascade-freed subset, or a
    single `SourceCoreStep.reclaim` for `minorGC`/`majorGC`). -/
theorem coreStep_simulates_sourceCoreSteps {TG : TypeGraph} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} {st st' : ExecState}
    (hwf : WF TG st.heap) (hwf' : WF TG st'.heap)
    (hstep : CoreStep TG oracle em fn st st') :
    SourceCoreStep TG.strongSlots (projectCallOracle TG oracle) fn
      (projectToSourceExec TG st) (projectToSourceExec TG st') ∨
    ∃ sst_mid,
      SourceCoreStep TG.strongSlots (projectCallOracle TG oracle) fn
        (projectToSourceExec TG st) sst_mid ∧
      SourceCoreStep TG.strongSlots (projectCallOracle TG oracle) fn
        sst_mid (projectToSourceExec TG st') := by
  cases hstep with
  | alloc hret hblk hinst hop hdst hfresh =>
    left
    have hf : (projectToSourceExec TG st).heap.liveObjs st.nextObj = false := by
      simp [projectToSourceExec, projectToSourceHeap, hfresh]
    have h := SourceCoreStep.alloc (strongSlots := TG.strongSlots) (srcOracle := projectCallOracle TG oracle)
      (fn := fn) (sst := projectToSourceExec TG st) hret hblk hinst hop hdst hf
    simpa [projectToSourceExec, projectToSourceHeap_execAlloc] using h
  | copy hret hblk hinst hop hdst heval =>
    left; exact SourceCoreStep.copy hret hblk hinst hop hdst heval
  | move hret hblk hinst hop hdst heval =>
    left; exact SourceCoreStep.move hret hblk hinst hop hdst heval
  | borrow hret hblk hinst hop hdst heval =>
    left; exact SourceCoreStep.borrow hret hblk hinst hop hdst heval
  | retain hret hblk hinst hop heval =>
    left
    rename_i v
    have h := SourceCoreStep.retain (strongSlots := TG.strongSlots) (srcOracle := projectCallOracle TG oracle)
      (fn := fn) (sst := projectToSourceExec TG st) hret hblk hinst hop heval
    have hhp : projectToSourceHeap TG (stepRetainHeap st.heap v) = (projectToSourceHeap TG st.heap).incRootCoreVal v := by
      cases v with
      | ptr o => exact projectToSourceHeap_execAddRoot TG st.heap o
      | null | scalar _ | weak _ => rfl
    simpa [projectToSourceExec, hhp] using h
  | @release _ _ src v hret hblk hinst hop heval =>
    cases v with
    | null | scalar _ | weak _ =>
      left
      exact SourceCoreStep.release (strongSlots := TG.strongSlots) (srcOracle := projectCallOracle TG oracle)
        (fn := fn) (sst := projectToSourceExec TG st) hret hblk hinst hop heval
    | ptr o =>
      right
      let sst_mid : SourceExecState :=
        { projectToSourceExec TG st with
          idx := st.idx + 1
          ownedMult := stepReleaseMult fn st.ownedMult src
          heap := (projectToSourceHeap TG st.heap).decRoot o }
      refine ⟨sst_mid,
        SourceCoreStep.release (strongSlots := TG.strongSlots) (srcOracle := projectCallOracle TG oracle)
          (fn := fn) (sst := projectToSourceExec TG st) hret hblk hinst hop heval, ?_⟩
      change SourceCoreStep _ _ _ sst_mid { sst_mid with heap := projectToSourceHeap TG (execDropRoot TG st.heap o) }
      unfold execDropRoot
      dsimp only
      by_cases harc : (st.heap.decRoot o).isArc o = true
      · simp only [harc, ite_true]
        have hrec := cascadeRelease_projects_to_reclaim (TG := TG) (σ := st.heap.decRoot o) (Q := [o])
          (fun q hq _ => by simp at hq; subst hq; exact harc)
          (by dsimp only [stepReleaseHeap, execDropRoot] at hwf'; simp only [harc, ite_true] at hwf'; exact hwf'.i3_root_closure)
          (by dsimp only [stepReleaseHeap, execDropRoot] at hwf'; simp only [harc, ite_true] at hwf'; exact hwf'.i3_heap_closure)
        exact SourceCoreStep.reclaim _ hret hrec
      · simp only [harc]
        exact SourceCoreStep.reclaim (fun _ => False) hret (SourceReclaimClosedUnreach.refl _)
  | @fieldStorePtr _ _ recv val slot mode ann u yv hret hblk hinst hop hrecv hval =>
    right
    let sh1 := match mode with
      | .copy => projectToSourceHeap TG st.heap
      | .move => (projectToSourceHeap TG st.heap).decRootVal yv.toHeapVal
    let sst_mid : SourceExecState :=
      { projectToSourceExec TG st with
        idx := st.idx + 1
        ownedMult := stepFieldStoreMult fn st.ownedMult val mode
        heap := sh1.setSlot u slot yv.toHeapVal }
    refine ⟨sst_mid, SourceCoreStep.fieldStorePtr hret hblk hinst hop hrecv hval, ?_⟩
    change SourceCoreStep _ _ _ sst_mid
      { sst_mid with heap := projectToSourceHeap TG (stepFieldStorePtrHeap TG em st.heap u slot yv mode ann) }
    have hstore_rec : ∀ (σ1 : SafeState) (π : StoreBarrierPolicy),
        projectToSourceHeap TG σ1 = sh1 →
        (∀ o r, σ1.heap o = some r → ∀ s, (r.slots s).isSome ↔ s ∈ TG.strongSlots r.ty) →
        WF TG (micro5_witnessBarrier TG (micro4_releaseOld TG (micro3_overwrite σ1 u slot yv.toHeapVal) (micro2_loadOld σ1 u slot)) u yv.toHeapVal π) →
        ∃ X, SourceReclaimClosedUnreach (sh1.setSlot u slot yv.toHeapVal) X
          (projectToSourceHeap TG (micro5_witnessBarrier TG (micro4_releaseOld TG (micro3_overwrite σ1 u slot yv.toHeapVal) (micro2_loadOld σ1 u slot)) u yv.toHeapVal π)) := by
      intro σ1 π hproj1 hdom1 hwf_fin
      rw [projectToSourceHeap_micro5]
      have ⟨_, hrt4, hhp4⟩ := wf_of_micro5_pre hwf_fin
      have hproj3 : projectToSourceHeap TG (micro3_overwrite σ1 u slot yv.toHeapVal) = sh1.setSlot u slot yv.toHeapVal := by
        rw [← hproj1]; exact projectToSourceHeap_setSlot hdom1 u slot yv.toHeapVal
      unfold micro4_releaseOld at hrt4 hhp4 ⊢
      cases hz : micro2_loadOld σ1 u slot with
      | none => rw [hproj3]; exact ⟨fun _ => False, SourceReclaimClosedUnreach.refl _⟩
      | some zv =>
        cases zv with
        | null | scalar => rw [hproj3]; exact ⟨fun _ => False, SourceReclaimClosedUnreach.refl _⟩
        | ptr z =>
          dsimp only at hrt4 hhp4 ⊢
          by_cases harc : (micro3_overwrite σ1 u slot yv.toHeapVal).isArc z = true
          · simp only [hz, harc, ite_true] at hrt4 hhp4 ⊢
            rw [← hproj3]
            exact ⟨_, cascadeRelease_projects_to_reclaim (fun q hq _ => by simp at hq; subst hq; exact harc) hrt4 hhp4⟩
          · simp only [harc, Bool.false_eq_true, ite_false]; rw [hproj3]; exact ⟨fun _ => False, SourceReclaimClosedUnreach.refl _⟩
    cases mode with
    | copy =>
      have hdom1 : ∀ o r, (micro1_copy st.heap yv.toHeapVal).heap o = some r → ∀ s, (r.slots s).isSome ↔ s ∈ TG.strongSlots r.ty := by
        intro o r hr s
        unfold micro1_copy at hr
        cases hy : yv.toHeapVal with
        | null | scalar => rw [hy] at hr; exact hwf.slots_dom o r hr s
        | ptr v =>
          rw [hy] at hr; dsimp only at hr
          cases hv : st.heap.heap v with
          | none => rw [hv] at hr; exact hwf.slots_dom o r hr s
          | some rv =>
            rw [hv] at hr; dsimp only at hr
            by_cases hi : rv.immortal
            · simp only [hi, ite_true] at hr; exact hwf.slots_dom o r hr s
            · simp only [hi, Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj] at hr
              by_cases hov : o = v
              · subst hov; simp only [ite_true, hv, Option.map_some, Option.some.injEq] at hr; subst hr
                exact hwf.slots_dom o rv hv s
              · simp only [hov, ite_false] at hr; exact hwf.slots_dom o r hr s
      obtain ⟨X, hrec⟩ := hstore_rec (micro1_copy st.heap yv.toHeapVal) (effectiveStorePolicy em ann)
        (projectToSourceHeap_micro1_copy TG st.heap yv.toHeapVal) hdom1 hwf'
      exact SourceCoreStep.reclaim X hret hrec
    | move =>
      have hproj1 : projectToSourceHeap TG (micro1_move st.heap yv.toHeapVal) = sh1 := by
        dsimp only [sh1]; cases yv.toHeapVal <;> rfl
      have hdom1 : ∀ o r, (micro1_move st.heap yv.toHeapVal).heap o = some r → ∀ s, (r.slots s).isSome ↔ s ∈ TG.strongSlots r.ty := by
        cases yv.toHeapVal <;> exact hwf.slots_dom
      obtain ⟨X, hrec⟩ := hstore_rec (micro1_move st.heap yv.toHeapVal) (effectiveStorePolicy em ann)
        hproj1 hdom1 hwf'
      exact SourceCoreStep.reclaim X hret hrec
  | @fieldStoreNull _ _ recv val slot mode ann yv hret hblk hinst hop hrecv hval =>
    cases mode with
    | copy =>
      left; exact SourceCoreStep.fieldStoreNull hret hblk hinst hop hrecv hval
    | move =>
      cases hy : yv.toHeapVal with
      | null | scalar =>
        left
        have h := SourceCoreStep.fieldStoreNull (strongSlots := TG.strongSlots) (srcOracle := projectCallOracle TG oracle)
          (fn := fn) (sst := projectToSourceExec TG st) hret hblk hinst hop hrecv hval
        simpa [projectToSourceExec, stepFieldStoreNullHeap, execStoreMoveNullOrOOB, hy, SourceHeapState.decRootVal] using h
      | ptr v =>
        right
        let sst_mid : SourceExecState :=
          { projectToSourceExec TG st with
            idx := st.idx + 1
            ownedMult := stepFieldStoreMult fn st.ownedMult val .move
            heap := (projectToSourceHeap TG st.heap).decRootVal yv.toHeapVal }
        refine ⟨sst_mid, SourceCoreStep.fieldStoreNull hret hblk hinst hop hrecv hval, ?_⟩
        change SourceCoreStep _ _ _ sst_mid { sst_mid with heap := projectToSourceHeap TG (execStoreMoveNullOrOOB TG st.heap yv.toHeapVal) }
        have hmid_hp : sst_mid.heap = projectToSourceHeap TG (st.heap.decRoot v) := by
          simp [sst_mid, hy, SourceHeapState.decRootVal, projectToSourceHeap_decRoot]
        dsimp only [stepFieldStoreNullHeap, execStoreMoveNullOrOOB] at hwf' ⊢
        simp only [hy] at hwf' ⊢
        by_cases harc : (st.heap.decRoot v).isArc v = true
        · simp only [harc, ite_true] at hwf' ⊢
          have hrec := cascadeRelease_projects_to_reclaim (TG := TG) (σ := st.heap.decRoot v) (Q := [v])
            (fun q hq _ => by simp at hq; subst hq; exact harc)
            hwf'.i3_root_closure hwf'.i3_heap_closure
          exact SourceCoreStep.reclaim _ hret (hmid_hp.symm ▸ hrec)
        · simp only [harc]
          exact SourceCoreStep.reclaim (fun _ => False) hret (hmid_hp.symm ▸ SourceReclaimClosedUnreach.refl _)
  | fieldLoadPtr hret hblk hinst hop hdst hrecv hu hslot =>
    left
    rename_i dst recv slot u ru hv
    have hu_live : (projectToSourceExec TG st).heap.liveObjs u = true :=
      decide_eq_true_eq.mpr ((st.heap.heap_dom u).mp (by simp [hu]))
    have hs_mem : slot ∈ TG.strongSlots ru.ty := (hwf.slots_dom u ru hu slot).mp (by simp [hslot])
    have hslot_src : (projectToSourceExec TG st).heap.slots u slot = some hv := by
      simp [projectToSourceExec, projectToSourceHeap, hu, hs_mem, hslot]
    have h := SourceCoreStep.fieldLoadPtr (strongSlots := TG.strongSlots) (srcOracle := projectCallOracle TG oracle)
      (fn := fn) (sst := projectToSourceExec TG st) hret hblk hinst hop hdst hrecv hu_live hslot_src
    have hhp : projectToSourceHeap TG (stepFieldLoadHeap st.heap hv) = (projectToSourceHeap TG st.heap).incRootVal hv := by
      cases hv with
      | ptr v => exact projectToSourceHeap_execAddRoot TG st.heap v
      | null | scalar => rfl
    simpa [projectToSourceExec, hhp] using h
  | fieldLoadNull hret hblk hinst hop hdst hrecv =>
    left; exact SourceCoreStep.fieldLoadNull hret hblk hinst hop hdst hrecv
  | @clearSlotPtr _ _ recv slot u hret hblk hinst hop hrecv =>
    right
    let sst_mid : SourceExecState :=
      { projectToSourceExec TG st with
        idx := st.idx + 1
        heap := (projectToSourceHeap TG st.heap).setSlot u slot .null }
    refine ⟨sst_mid, SourceCoreStep.clearSlotPtr hret hblk hinst hop hrecv, ?_⟩
    change SourceCoreStep _ _ _ sst_mid { sst_mid with heap := projectToSourceHeap TG (execClearSlot TG st.heap u slot) }
    unfold execClearSlot execStoreCopy micro1_copy micro5_witnessBarrier at hwf' ⊢
    dsimp only at hwf' ⊢
    have hproj3 : projectToSourceHeap TG (micro3_overwrite st.heap u slot .null) =
        (projectToSourceHeap TG st.heap).setSlot u slot .null :=
      projectToSourceHeap_setSlot hwf.slots_dom u slot .null
    unfold micro4_releaseOld at hwf' ⊢
    cases hz : micro2_loadOld st.heap u slot with
    | none => rw [hproj3]; exact SourceCoreStep.reclaim (fun _ => False) hret (SourceReclaimClosedUnreach.refl _)
    | some zv =>
      cases zv with
      | null | scalar => rw [hproj3]; exact SourceCoreStep.reclaim (fun _ => False) hret (SourceReclaimClosedUnreach.refl _)
      | ptr z =>
        dsimp only at hwf' ⊢
        by_cases harc : (micro3_overwrite st.heap u slot .null).isArc z = true
        · simp only [hz, harc, ite_true] at hwf' ⊢
          have hrec := cascadeRelease_projects_to_reclaim (TG := TG) (σ := micro3_overwrite st.heap u slot .null) (Q := [z])
            (fun q hq _ => by simp at hq; subst hq; exact harc)
            hwf'.i3_root_closure hwf'.i3_heap_closure
          exact SourceCoreStep.reclaim _ hret (hproj3 ▸ hrec)
        · simp only [harc, Bool.false_eq_true, ite_false]; rw [hproj3]
          exact SourceCoreStep.reclaim (fun _ => False) hret (SourceReclaimClosedUnreach.refl _)
  | clearSlotNull hret hblk hinst hop hrecv =>
    left; exact SourceCoreStep.clearSlotNull hret hblk hinst hop hrecv
  | @weakDowngradePtr _ _ dst src o wt hret hblk hinst hop hdst hdstTy heval harc hfreshW =>
    left
    unfold execWeakDowngradeCore
    cases hfind : st.heap.weakIds.find? (fun cb => match st.heap.weakCB cb with | some wr => wr.target == some o | none => false) with
    | some cb =>
      have hpred := List.find?_some hfind
      have hex : (projectToSourceHeap TG st.heap).weakCB cb = some (some o) := by
        unfold projectToSourceHeap; dsimp only
        cases hcb : st.heap.weakCB cb with
        | none => simp [hcb] at hpred
        | some wr => simp [hcb] at hpred; simp [hpred]
      have hhp : projectToSourceHeap TG (execWeakDowngrade st.heap o st.nextWeak hfreshW) = projectToSourceHeap TG st.heap := by
        unfold execWeakDowngrade; split
        · next cb' h' =>
          have hcb_eq : some cb' = some cb := h'.symm.trans hfind
          cases hcb_eq
          unfold projectToSourceHeap; dsimp only; congr 1; funext c
          by_cases hc : c = cb
          · subst hc; cases st.heap.weakCB c <;> simp
          · simp [hc]
        · next h' =>
          have hne : (none : Option WeakId) = some cb := h'.symm.trans hfind
          cases hne
      have h := SourceCoreStep.weakDowngradeReuse (strongSlots := TG.strongSlots) (srcOracle := projectCallOracle TG oracle)
        (fn := fn) (sst := projectToSourceExec TG st) hret hblk hinst hop hdst hdstTy heval harc hex
      simpa [projectToSourceExec, hhp] using h
    | none =>
      have hnone : ∀ c, (projectToSourceHeap TG st.heap).weakCB c ≠ some (some o) := by
        intro c hc
        unfold projectToSourceHeap at hc; dsimp only at hc
        cases hcb : st.heap.weakCB c with
        | none => simp [hcb] at hc
        | some wr =>
          simp only [hcb, Option.map_some, Option.some.injEq] at hc
          have hmem : c ∈ st.heap.weakIds := (st.heap.weakCB_dom c).mp (by simp [hcb])
          have hfa := List.find?_eq_none.mp hfind c hmem
          simp [hcb, hc] at hfa
      have hfw : (projectToSourceHeap TG st.heap).weakCB st.nextWeak = none := by
        unfold projectToSourceHeap; dsimp only
        cases hcb : st.heap.weakCB st.nextWeak with
        | none => rfl
        | some _ => exact absurd ((st.heap.weakCB_dom st.nextWeak).mp (by simp [hcb])) hfreshW
      have hhp : projectToSourceHeap TG (execWeakDowngrade st.heap o st.nextWeak hfreshW) =
          (projectToSourceHeap TG st.heap).weakDowngradeFresh o st.nextWeak := by
        unfold execWeakDowngrade; split
        · next cb' h' =>
          have hne : some cb' = (none : Option WeakId) := h'.symm.trans hfind
          cases hne
        · unfold projectToSourceHeap SourceHeapState.weakDowngradeFresh SafeState.updateObj; dsimp only
          congr 1
          · funext x; unfold SafeState.isArc; by_cases h : x = o
            · subst h; simp only [ite_true]; cases st.heap.heap x <;> rfl
            · simp [h]
          · funext x; by_cases h : x = o
            · subst h; simp only [ite_true]; cases st.heap.heap x <;> rfl
            · simp [h]
          · funext x s; by_cases h : x = o
            · subst h; simp only [ite_true]; cases st.heap.heap x <;> rfl
            · simp [h]
          · funext c; by_cases hc : c = st.nextWeak
            · subst hc; simp
            · simp [hc]
      have h := SourceCoreStep.weakDowngradeFresh (strongSlots := TG.strongSlots) (srcOracle := projectCallOracle TG oracle)
        (fn := fn) (sst := projectToSourceExec TG st) hret hblk hinst hop hdst hdstTy heval harc hnone hfw
      simpa [projectToSourceExec, hhp] using h
  | @weakUpgrade _ _ dst wh cb hret hblk hinst hop hdst heval =>
    left
    have hval_eq : stepWeakUpgradeVal st.heap cb = (projectToSourceHeap TG st.heap).weakUpgradeVal cb := by
      unfold stepWeakUpgradeVal SourceHeapState.weakUpgradeVal projectToSourceHeap; dsimp only
      cases st.heap.weakCB cb with
      | none => rfl
      | some wr => cases wr with | mk tgt wc => cases tgt <;> rfl
    have hhp : projectToSourceHeap TG (execWeakUpgrade st.heap cb) = (projectToSourceHeap TG st.heap).weakUpgrade cb := by
      cases hcb : st.heap.weakCB cb with
      | none =>
        unfold execWeakUpgrade SourceHeapState.weakUpgrade projectToSourceHeap; simp [hcb]
      | some wr =>
        cases wr with | mk tgt wc =>
        cases tgt with
        | none =>
          unfold execWeakUpgrade SourceHeapState.weakUpgrade projectToSourceHeap; simp [hcb]
        | some o =>
          have h1 : execWeakUpgrade st.heap cb = execAddRoot st.heap o := by simp [execWeakUpgrade, hcb]
          have h2 : (projectToSourceHeap TG st.heap).weakUpgrade cb = (projectToSourceHeap TG st.heap).incRoot o := by
            simp [SourceHeapState.weakUpgrade, projectToSourceHeap, hcb]
          rw [h1, h2]; exact projectToSourceHeap_execAddRoot TG st.heap o
    have h := SourceCoreStep.weakUpgrade (strongSlots := TG.strongSlots) (srcOracle := projectCallOracle TG oracle)
      (fn := fn) (sst := projectToSourceExec TG st) hret hblk hinst hop hdst heval
    simpa [projectToSourceExec, hval_eq, hhp] using h
  | @weakRelease _ _ wh cb hret hblk hinst hop heval =>
    left
    cases hcb : st.heap.weakCB cb with
    | none =>
      have hhp : execWeakRelease st.heap cb = st.heap := by
        unfold execWeakRelease; split
        · rfl
        · next _ h' => rw [hcb] at h'; cases h'
      simpa [projectToSourceExec, hhp] using
        SourceCoreStep.weakReleaseKeep (strongSlots := TG.strongSlots) (srcOracle := projectCallOracle TG oracle)
          (fn := fn) (sst := projectToSourceExec TG st) hret hblk hinst hop heval
    | some wr =>
      by_cases hgt : wr.weakCount > 1
      · have hhp : projectToSourceHeap TG (execWeakRelease st.heap cb) = projectToSourceHeap TG st.heap := by
          unfold execWeakRelease; split
          · rfl
          · next wr' hwr' =>
            rw [hcb] at hwr'; cases hwr'
            simp only [hgt, ite_true]
            unfold projectToSourceHeap; dsimp only; congr 1; funext c
            by_cases hc : c = cb
            · subst hc; simp [hcb]
            · simp [hc]
        simpa [projectToSourceExec, hhp] using
          SourceCoreStep.weakReleaseKeep (strongSlots := TG.strongSlots) (srcOracle := projectCallOracle TG oracle)
            (fn := fn) (sst := projectToSourceExec TG st) hret hblk hinst hop heval
      · have hhp : projectToSourceHeap TG (execWeakRelease st.heap cb) =
            (projectToSourceHeap TG st.heap).weakReleaseFree cb := by
          unfold execWeakRelease; split
          · next hnone => rw [hcb] at hnone; cases hnone
          · next wr' hwr' =>
            rw [hcb] at hwr'; cases hwr'
            simp only [hgt, ite_false]
            cases wr with | mk tgt wc =>
            cases tgt with
            | none =>
              unfold projectToSourceHeap SourceHeapState.weakReleaseFree; dsimp only
              congr 1; funext c; by_cases hc : c = cb
              · subst hc; simp
              · simp [hc]
            | some o =>
              unfold projectToSourceHeap SourceHeapState.weakReleaseFree SafeState.updateObj; dsimp only
              congr 1
              · funext x; unfold SafeState.isArc; by_cases h : x = o
                · subst h; simp only [ite_true]; cases st.heap.heap x <;> rfl
                · simp [h]
              · funext x; by_cases h : x = o
                · subst h; simp only [ite_true]; cases st.heap.heap x <;> rfl
                · simp [h]
              · funext x s; by_cases h : x = o
                · subst h; simp only [ite_true]; cases st.heap.heap x <;> rfl
                · simp [h]
              · funext c; by_cases hc : c = cb
                · subst hc; simp
                · simp [hc]
        simpa [projectToSourceExec, hhp] using
          SourceCoreStep.weakReleaseFree (strongSlots := TG.strongSlots) (srcOracle := projectCallOracle TG oracle)
            (fn := fn) (sst := projectToSourceExec TG st) hret hblk hinst hop heval
  | scalarOp hret hblk hinst hop hdst hl hr =>
    left; exact SourceCoreStep.scalarOp hret hblk hinst hop hdst hl hr
  | zeroInit hret hblk hinst hop hdst =>
    left; exact SourceCoreStep.zeroInit hret hblk hinst hop hdst
  | call hret hblk hinst hop hargsLen hargsEval horacle =>
    left
    exact SourceCoreStep.call hret hblk hinst hop hargsLen hargsEval ⟨st.heap, _, rfl, rfl, horacle⟩
  | jump hret hblk hend hterm htarget happly =>
    left; exact SourceCoreStep.jump hret hblk hend hterm htarget happly
  | condBranch hret hblk hend hterm hcond htarget happly =>
    left; exact SourceCoreStep.condBranch hret hblk hend hterm hcond htarget happly
  | ret hret hblk hend hterm heval =>
    left; exact SourceCoreStep.ret hret hblk hend hterm heval
  | minorGC U hret =>
    left
    have hrec := multiRoundSoundSpec_projects_to_reclaim hwf
      (theorem_2_collectRound_sound U hwf false (fun _ => False)).toMulti
    exact SourceCoreStep.reclaim _ hret hrec
  | majorGC U hret =>
    left
    have hrec := multiRoundSoundSpec_projects_to_reclaim hwf (theorem_2_majorGC_sound U hwf)
    exact SourceCoreStep.reclaim _ hret hrec

/-- General trace-level simulation: any `WF`-preserving `CoreTrace` projects to a `SourceCoreTrace`
    with matching projected start and end states. -/
theorem coreTrace_simulates_sourceCoreTrace {TG : TypeGraph} {oracle : CallOracle} {em : Bool}
    {fn : CoreFunction} {tr : List ExecState}
    (ht : CoreTrace TG oracle em fn tr)
    (hwf_all : ∀ k (hk : k < tr.length), WF TG tr[k].heap) :
    ∃ str : List SourceExecState,
      SourceCoreTrace TG.strongSlots (projectCallOracle TG oracle) fn str ∧
      str.head? = tr.head?.map (projectToSourceExec TG) ∧
      str.getLast? = tr.getLast?.map (projectToSourceExec TG) := by
  induction ht with
  | single st =>
    exact ⟨[projectToSourceExec TG st], SourceCoreTrace.single _, rfl, rfl⟩
  | @snoc tr st st' htr hstep ih =>
    have hwf_prev : ∀ k (hk : k < (tr ++ [st]).length), WF TG (tr ++ [st])[k].heap := by
      intro k hk
      have hk' : k < (tr ++ [st, st']).length := by simp at hk ⊢; omega
      have hget : (tr ++ [st])[k]'hk = (tr ++ [st, st'])[k]'hk' := by
        by_cases hlt : k < tr.length
        · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
        · have he : k = tr.length := by simp at hk; omega
          subst he; rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_right (Nat.le_refl _)]; simp
      rw [hget]; exact hwf_all k hk'
    have hwf_st : WF TG st.heap := by
      have h := hwf_prev tr.length (by simp)
      rw [List.getElem_append_right (Nat.le_refl _)] at h; simpa using h
    have hwf_st' : WF TG st'.heap := by
      have h := hwf_all (tr.length + 1) (by simp)
      rw [List.getElem_append_right (by omega)] at h; simpa using h
    obtain ⟨str, hstr, hhd, hlast⟩ := ih hwf_prev
    have hstr_ne : str ≠ [] := by cases hstr <;> simp
    obtain ⟨sinit, slast, hstr_eq⟩ := list_exists_append_last str hstr_ne
    have hslast_eq : slast = projectToSourceExec TG st := by
      rw [hstr_eq] at hlast; simp at hlast; exact hlast
    subst hslast_eq
    have hhd_tr : (tr ++ [st, st']).head? = (tr ++ [st]).head? := by cases tr <;> rfl
    rcases coreStep_simulates_sourceCoreSteps hwf_st hwf_st' hstep with h1 | ⟨sst_mid, h1, h2⟩
    · refine ⟨sinit ++ [projectToSourceExec TG st, projectToSourceExec TG st'],
        SourceCoreTrace.snoc (hstr_eq ▸ hstr) h1, ?_, by simp⟩
      rw [hhd_tr, ← hhd, hstr_eq]; cases sinit <;> rfl
    · have hstr1 : SourceCoreTrace TG.strongSlots (projectCallOracle TG oracle) fn
          ((sinit ++ [projectToSourceExec TG st]) ++ [sst_mid]) := by
        simpa [List.append_assoc] using SourceCoreTrace.snoc (hstr_eq ▸ hstr) h1
      refine ⟨(sinit ++ [projectToSourceExec TG st]) ++ [sst_mid, projectToSourceExec TG st'],
        SourceCoreTrace.snoc hstr1 h2, ?_, by simp⟩
      rw [hhd_tr, ← hhd, hstr_eq]; cases sinit <;> rfl

/-- **Theorem 2C (Weak-Reference Refinement Against `WF`-Independent Source Specification `O_spec^src`)**:
    For ANY Core-IR function `fn` accepted by `checkFunction TG FS fn = true` (under `StrongSlotsTyped`,
    `CallOracleSound`, `CallOracleExtra`, `InitFrameInv`):
    1. Every execution trace `CoreTrace TG oracle em fn tr` (for BOTH checked `em = true` and forced
       `em = false`) is simulated by a valid `WF`-independent `SourceCoreTrace` starting at
       `projectToSourceExec TG st0` and ending at `projectToSourceExec TG st_f`;
    2. Consequently, checked execution refines the `WF`-independent source-level weak-reference
       specification: `O_checked(fn, st0) ⊆ O_spec^src(fn, projectToSourceExec TG st0)`! -/
theorem theorem_2C_checked_refines_source_weak_spec {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} {fn : CoreFunction} {st0 : ExecState}
    (hchk : checkFunction TG FS fn = true)
    (hstrong_slots : StrongSlotsTyped TG FS)
    (horacle : CallOracleSound TG FS oracle)
    (horacle_extra : CallOracleExtra TG FS oracle)
    (hinit : InitFrameInv TG FS fn st0) :
    (∀ (em : Bool) (tr : List ExecState),
      CoreTrace TG oracle em fn tr →
      tr.head? = some st0 →
      ∃ str : List SourceExecState,
        SourceCoreTrace TG.strongSlots (projectCallOracle TG oracle) fn str ∧
        str.head? = some (projectToSourceExec TG st0) ∧
        str.getLast? = tr.getLast?.map (projectToSourceExec TG)) ∧
    (∀ obs : SourceExecObs,
      CheckedObsSet TG oracle fn st0 obs →
      SourceSpecObsSet TG.strongSlots (projectCallOracle TG oracle) fn
        (projectToSourceExec TG st0) obs) := by
  have htrace_sim : ∀ (em : Bool) (tr : List ExecState),
      CoreTrace TG oracle em fn tr →
      tr.head? = some st0 →
      ∃ str : List SourceExecState,
        SourceCoreTrace TG.strongSlots (projectCallOracle TG oracle) fn str ∧
        str.head? = some (projectToSourceExec TG st0) ∧
        str.getLast? = tr.getLast?.map (projectToSourceExec TG) := by
    intro em tr ht hhd
    have htr0 : tr[0]'(ht.nonempty) = st0 := by
      have hne := ht.nonempty
      cases tr with
      | nil => simp at hne
      | cons a t => simp at hhd; exact hhd
    have hwf_all : ∀ k (hk : k < tr.length), WF TG tr[k].heap := fun k hk =>
      (theorem_1_checker_soundness_trace hchk hstrong_slots horacle horacle_extra ht (htr0.symm ▸ hinit) k hk).2.1
    obtain ⟨str, hstr, hstr_hd, hstr_last⟩ := coreTrace_simulates_sourceCoreTrace ht hwf_all
    rw [hhd] at hstr_hd
    exact ⟨str, hstr, hstr_hd, hstr_last⟩
  refine ⟨htrace_sim, ?_⟩
  rintro obs ⟨tr, st_f, ht, hhd, hlast, hret_some, rfl⟩
  obtain ⟨str, hstr, hstr_hd, hstr_last⟩ := htrace_sim true tr ht hhd
  rw [hlast] at hstr_last
  exact ⟨str, projectToSourceExec TG st_f, ObjRenaming.id, hstr, hstr_hd, hstr_last, hret_some,
    SourceExecObsIso.refl _⟩

/-! ### 11.5 Explicit Schedule Realizability of Weak-Upgrade Outcomes -/

/-- Execute an arbitrary finite collector schedule (each entry `(true, U)` runs `MajorGC_U`;
    `(false, U)` runs `MinorGC_U`). -/
noncomputable def runGCSchedule (TG : TypeGraph) : List (Bool × SurvivorOperator TG) → SafeState → SafeState
  | [], σ => σ
  | (true, U) :: rest, σ => runGCSchedule TG rest (majorGC TG U σ).1
  | (false, U) :: rest, σ => runGCSchedule TG rest (minorGC TG U σ).1

theorem runGCSchedule_sound {TG : TypeGraph} :
    ∀ (sched : List (Bool × SurvivorOperator TG)) {σ : SafeState},
      WF TG σ → MultiRoundSoundSpec TG σ (runGCSchedule TG sched σ) := by
  intro sched
  induction sched with
  | nil => intro σ hwf; exact MultiRoundSoundSpec.refl hwf
  | cons entry rest ih =>
    intro σ hwf
    rcases entry with ⟨isMajor, U⟩
    cases isMajor with
    | true =>
      have h1 := theorem_2_majorGC_sound U hwf
      exact MultiRoundSoundSpec.trans h1 (ih h1.wf')
    | false =>
      have h1 := (theorem_2_collectRound_sound U hwf false (fun _ => False)).toMulti
      exact MultiRoundSoundSpec.trans h1 (ih h1.wf')

/-- **Schedule Realizability of Weak-Upgrade Outcomes (`source_weak_upgrade_both_outcomes_realizable`)**:
    At ANY safe-point state `σ` satisfying `WF TG σ` with a live weak control block `cb` targeting `o`:
    1. **Strongly reachable target (`o ∈ Reach(σ)`)**:
       - EVERY finite collector schedule `sched` (`MinorGC`/`MajorGC` under arbitrary admissible `U`s)
         preserves `WF`, `weakCB cb = some wr`, `(projectToSourceHeap TG σ').weakCB cb = some (some o)`,
         and `weak_upgrade(cb) = .ptr o`;
       - EVERY source-level `SourceReclaimClosedUnreach` preserves `weakCB cb = some (some o)` and
         `weakUpgradeVal cb = .ptr o`.
    2. **Strongly unreachable ARC target (`o ∈ U(σ)`)**:
       - **Zero-GC schedule (`[]`)**: `weak_upgrade(cb)` legally returns `.ptr o`, preserves `WF`,
         resurrects `o` into `Reach(σ_up)` (`SourceReach`), and matches `SourceHeapState.weakUpgrade`;
       - **`MajorGC_U` schedule (for ANY admissible `U : SurvivorOperator TG`)**: reclaims `o`
         (`o ∉ σ_gc.liveIds`), invalidates `weakCB cb` to `some none`, projects to a valid
         `SourceReclaimClosedUnreach`, yields `weak_upgrade(cb) = .null`, and leaves `σ_gc` (and roots)
         unchanged (`execWeakUpgrade σ_gc cb = σ_gc`). -/
theorem source_weak_upgrade_both_outcomes_realizable {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {cb : WeakId} {wr : WeakRecord} {o : ObjId}
    (hcb : σ.weakCB cb = some wr) (htar : wr.target = some o) :
    (SafeState.Reach_heap TG σ o →
      (∀ sched : List (Bool × SurvivorOperator TG),
        let σ' := runGCSchedule TG sched σ
        WF TG σ' ∧
        σ'.weakCB cb = some wr ∧
        (projectToSourceHeap TG σ').weakCB cb = some (some o) ∧
        stepWeakUpgradeVal σ' cb = .ptr o ∧
        (projectToSourceHeap TG σ').weakUpgradeVal cb = .ptr o) ∧
      (∀ X sh', SourceReclaimClosedUnreach (projectToSourceHeap TG σ) X sh' →
        sh'.weakCB cb = some (some o) ∧ sh'.weakUpgradeVal cb = .ptr o)) ∧
    (SafeState.Unreachable TG σ o →
      (stepWeakUpgradeVal σ cb = .ptr o ∧
       WF TG (execWeakUpgrade σ cb) ∧
       SafeState.Reach_heap TG (execWeakUpgrade σ cb) o ∧
       SourceReach (projectToSourceHeap TG (execWeakUpgrade σ cb)) o ∧
       projectToSourceHeap TG (execWeakUpgrade σ cb) = (projectToSourceHeap TG σ).weakUpgrade cb) ∧
      (∀ U : SurvivorOperator TG,
        let σ_gc := (majorGC TG U σ).1
        WF TG σ_gc ∧
        o ∉ σ_gc.liveIds ∧
        σ_gc.weakCB cb = some { wr with target := none } ∧
        (projectToSourceHeap TG σ_gc).weakCB cb = some none ∧
        SourceReclaimClosedUnreach (projectToSourceHeap TG σ)
          (fun x => x ∈ σ.liveIds ∧ x ∉ σ_gc.liveIds) (projectToSourceHeap TG σ_gc) ∧
        stepWeakUpgradeVal σ_gc cb = .null ∧
        (projectToSourceHeap TG σ_gc).weakUpgradeVal cb = .null ∧
        execWeakUpgrade σ_gc cb = σ_gc)) := by
  have hsh_cb : (projectToSourceHeap TG σ).weakCB cb = some (some o) := by
    simp [projectToSourceHeap, hcb, htar]
  constructor
  · -- Part 1: `o ∈ Reach(σ)`
    intro hreach
    constructor
    · intro sched
      have hspec := runGCSchedule_sound sched hwf
      have ho' : o ∈ (runGCSchedule TG sched σ).liveIds := hspec.reach_sub_live o hreach
      have hcb' : (runGCSchedule TG sched σ).weakCB cb = some wr := by
        rw [hspec.weakCB_spec cb, hcb]; simp [htar, ho']
      have hsh' : (projectToSourceHeap TG (runGCSchedule TG sched σ)).weakCB cb = some (some o) := by
        simp [projectToSourceHeap, hcb', htar]
      refine ⟨hspec.wf', hcb', hsh', ?_, ?_⟩
      · cases wr with | mk tgt wc => simp at htar; subst htar; simp [stepWeakUpgradeVal, hcb']
      · simp [SourceHeapState.weakUpgradeVal, hsh']
    · intro X sh' hrec
      have hnotX : ¬ X o := fun hx => hrec.reclaim_unreach o hx ((wf_reach_iff_sourceReach hwf o).mp hreach)
      have hcb' : sh'.weakCB cb = some (some o) := (hrec.weakCB_live cb o hsh_cb).2 hnotX
      exact ⟨hcb', by simp [SourceHeapState.weakUpgradeVal, hcb']⟩
  · -- Part 2: `o ∈ U(σ)`
    intro hunreach
    constructor
    · -- Empty-GC schedule: upgrade succeeds and resurrects `o` into `Reach`!
      have hupg_val : stepWeakUpgradeVal σ cb = .ptr o := by
        cases wr with | mk tgt wc => simp at htar; subst htar; simp [stepWeakUpgradeVal, hcb]
      have hupg_eq : execWeakUpgrade σ cb = execAddRoot σ o := by
        cases wr with | mk tgt wc => simp at htar; subst htar; simp [execWeakUpgrade, hcb]
      have hwf_up : WF TG (execWeakUpgrade σ cb) := (theorem_1_weakUpgrade_preservation hwf cb).1
      have ho_live : o ∈ σ.liveIds := SafeState.isArc_mem_liveIds hunreach.1
      have hreach_up : SafeState.Reach_heap TG (execWeakUpgrade σ cb) o := by
        rw [hupg_eq]
        have hlive_add : o ∈ (execAddRoot σ o).liveIds := by
          unfold execAddRoot; cases σ.heap o with
          | none => exact ho_live
          | some ro => by_cases hi : ro.immortal <;> simp [hi, SafeState.incRoot, SafeState.setRc, SafeState.updateObj, ho_live]
        have hrt_add : (execAddRoot σ o).roots o ≥ 1 := by
          unfold execAddRoot; cases σ.heap o with
          | none => simp [SafeState.incRoot]
          | some ro => by_cases hi : ro.immortal <;> simp [hi, SafeState.incRoot, SafeState.setRc, SafeState.updateObj]
        exact ⟨hlive_add, o, hrt_add, Reach.refl o⟩
      have hproj_up : projectToSourceHeap TG (execWeakUpgrade σ cb) = (projectToSourceHeap TG σ).weakUpgrade cb := by
        rw [hupg_eq, projectToSourceHeap_execAddRoot]
        simp [SourceHeapState.weakUpgrade, hsh_cb]
      exact ⟨hupg_val, hwf_up, hreach_up, (wf_reach_iff_sourceReach hwf_up o).mp hreach_up, hproj_up⟩
    · -- `MajorGC_U` schedule: reclaims `o` and invalidates `cb` to `some none`!
      intro U
      have hsound := theorem_2_majorGC_sound U hwf
      have hcomp := theorem_3A_majorGC_complete U hwf
      have ho_dead : o ∉ (majorGC TG U σ).1.liveIds := fun hmem =>
        hcomp.2.1 o ((hsound.unreach_iff o).mpr ⟨hunreach, hmem⟩)
      have hcb_gc : (majorGC TG U σ).1.weakCB cb = some { wr with target := none } := by
        rw [hsound.weakCB_spec cb, hcb]; simp [htar, ho_dead]
      have hsh_gc : (projectToSourceHeap TG (majorGC TG U σ).1).weakCB cb = some none := by
        simp [projectToSourceHeap, hcb_gc]
      refine ⟨hsound.wf', ho_dead, hcb_gc, hsh_gc,
        multiRoundSoundSpec_projects_to_reclaim hwf hsound,
        by simp [stepWeakUpgradeVal, hcb_gc],
        by simp [SourceHeapState.weakUpgradeVal, hsh_gc],
        by simp [execWeakUpgrade, hcb_gc]⟩

end SourceWeakSpecSection

/-! ## 12. Schedule-Bound Bidirectional Strong-Fragment Async GC Bisimulation,
         Zero-`hwf_step2` Checked Top-Level Wrapper, and Non-Empty Program Instantiation -/

section Fix3AScheduleBidirectionalSection

/-! ### 12.1 Symmetry of `ExecReachObsIso`, Function-Scoped Renaming/Bounds, and `FrameInv` Bridge -/

theorem ExecReachObsIso.symm {TG : TypeGraph} {ρ : ObjRenaming} {st₁ st₂ : ExecState}
    (h : ExecReachObsIso TG ρ st₁ st₂) : ExecReachObsIso TG ρ.symm st₂ st₁ where
  blk_eq := h.blk_eq.symm
  idx_eq := h.idx_eq.symm
  regs_iso := fun r => by
    rw [← h.regs_iso r]
    cases st₁.regs r with
    | none => rfl
    | some v => simp [CoreVal.rename_symm_cancel]
  ownedMult_eq := h.ownedMult_eq.symm
  extRoots_iso := fun o => by
    have he := h.extRoots_iso (ρ.bwd o)
    simpa [ObjRenaming.symm, ρ.right_inv] using he.symm
  returned_iso := by
    rw [← h.returned_iso]
    cases st₁.returned with
    | none => rfl
    | some v => simp [CoreVal.rename_symm_cancel]
  heap_reach_iso := h.heap_reach_iso.symm

/-- Function-scoped full-frame observational isomorphism modulo `ObjRenaming` `ρ`:
    equates PC, in-scope registers (`r < fn.numRegs`), `ownedMult`, external roots, return values,
    and reachable heap graphs modulo `ρ`, matching `InitFrameInv` / `FrameInv` register bounds
    without imposing unconstrained assumptions on out-of-range unused register indices `r ≥ fn.numRegs`. -/
structure ExecReachObsIsoFn (TG : TypeGraph) (fn : CoreFunction) (ρ : ObjRenaming)
    (st₁ st₂ : ExecState) : Prop where
  blk_eq : st₁.blk = st₂.blk
  idx_eq : st₁.idx = st₂.idx
  regs_iso : ∀ r < fn.numRegs, (st₁.regs r).map (CoreVal.rename ρ) = st₂.regs r
  ownedMult_eq : st₁.ownedMult = st₂.ownedMult
  extRoots_iso : ∀ o, st₁.extRoots o = st₂.extRoots (ρ.fwd o)
  returned_iso : st₁.returned.map (CoreVal.rename ρ) = st₂.returned
  heap_reach_iso : ReachObsIso TG ρ st₁.heap st₂.heap

theorem ExecReachObsIso.toFn {TG : TypeGraph} {ρ : ObjRenaming} {st₁ st₂ : ExecState}
    (fn : CoreFunction) (h : ExecReachObsIso TG ρ st₁ st₂) :
    ExecReachObsIsoFn TG fn ρ st₁ st₂ where
  blk_eq := h.blk_eq
  idx_eq := h.idx_eq
  regs_iso := fun r _ => h.regs_iso r
  ownedMult_eq := h.ownedMult_eq
  extRoots_iso := h.extRoots_iso
  returned_iso := h.returned_iso
  heap_reach_iso := h.heap_reach_iso

theorem ExecReachObsIsoFn.refl (TG : TypeGraph) (fn : CoreFunction) (st : ExecState) :
    ExecReachObsIsoFn TG fn ObjRenaming.id st st :=
  (ExecReachObsIso.refl TG st).toFn fn

theorem ExecReachObsIsoFn.symm {TG : TypeGraph} {fn : CoreFunction} {ρ : ObjRenaming}
    {st₁ st₂ : ExecState} (h : ExecReachObsIsoFn TG fn ρ st₁ st₂) :
    ExecReachObsIsoFn TG fn ρ.symm st₂ st₁ where
  blk_eq := h.blk_eq.symm
  idx_eq := h.idx_eq.symm
  regs_iso := fun r hr => by
    rw [← h.regs_iso r hr]
    cases st₁.regs r with
    | none => rfl
    | some v => simp [CoreVal.rename_symm_cancel]
  ownedMult_eq := h.ownedMult_eq.symm
  extRoots_iso := fun o => by
    have he := h.extRoots_iso (ρ.bwd o)
    simpa [ObjRenaming.symm, ρ.right_inv] using he.symm
  returned_iso := by
    rw [← h.returned_iso]
    cases st₁.returned with
    | none => rfl
    | some v => simp [CoreVal.rename_symm_cancel]
  heap_reach_iso := h.heap_reach_iso.symm

theorem ExecReachObsIsoFn.returned_scalar_iff {TG : TypeGraph} {fn : CoreFunction}
    {ρ : ObjRenaming} {st₁ st₂ : ExecState} (h : ExecReachObsIsoFn TG fn ρ st₁ st₂) (n : Int) :
    st₁.returned = some (.scalar n) ↔ st₂.returned = some (.scalar n) := by
  rw [← h.returned_iso]
  cases st₁.returned with
  | none => simp
  | some v => cases v <;> simp [CoreVal.rename]

theorem ExecReachObsIsoFn.returned_null_iff {TG : TypeGraph} {fn : CoreFunction}
    {ρ : ObjRenaming} {st₁ st₂ : ExecState} (h : ExecReachObsIsoFn TG fn ρ st₁ st₂) :
    st₁.returned = some .null ↔ st₂.returned = some .null := by
  rw [← h.returned_iso]
  cases st₁.returned with
  | none => simp
  | some v => cases v <;> simp [CoreVal.rename]

/-- Function-scoped fresh-ID upper-bound invariant matching `FrameInv` directly:
    all live heap IDs, in-scope register pointers (`r < fn.numRegs`), and external roots are `< nextObj`. -/
def ExecObjBoundedFn (fn : CoreFunction) (st : ExecState) : Prop :=
  (∀ o ∈ st.heap.liveIds, o < st.nextObj) ∧
  (∀ r < fn.numRegs, ∀ o, st.regs r = some (.ptr o) → o < st.nextObj) ∧
  (∀ o, st.extRoots o > 0 → o < st.nextObj)

theorem ExecObjBounded.toFn {fn : CoreFunction} {st : ExecState} (h : ExecObjBounded st) :
    ExecObjBoundedFn fn st :=
  ⟨h.1, fun r _ o hr => h.2.1 r o hr, h.2.2⟩

/-- Every `FrameInv` state automatically satisfies `ExecObjBoundedFn` with zero extra hypotheses. -/
theorem frameInv_implies_execObjBoundedFn {TG : TypeGraph} {FS : FieldSchema TG}
    {fn : CoreFunction} {st : ExecState} (hinv : FrameInv TG FS fn st) :
    ExecObjBoundedFn fn st := by
  refine ⟨hinv.fresh_bounds.1, hinv.regs_bounded.1, fun o ho => ?_⟩
  have hroot : st.heap.roots o ≥ 1 := by
    have hp := hinv.root_partition o
    omega
  exact hinv.fresh_bounds.1 o (hinv.wf.i3_root_closure o hroot)

private theorem evalOperand_rename_lt {ρ : ObjRenaming} {n : Nat}
    {regs₁ regs₂ : RegId → Option CoreVal}
    (hregs : ∀ r < n, (regs₁ r).map (CoreVal.rename ρ) = regs₂ r)
    {op : Operand} (hop : ∀ r, op = .reg r → r < n) :
    (evalOperand regs₁ op).map (CoreVal.rename ρ) = evalOperand regs₂ op := by
  cases op with
  | reg r => exact hregs r (hop r rfl)
  | constNull | constScalar _ => rfl

private theorem evalOperands_rename_lt {ρ : ObjRenaming} {n : Nat}
    {regs₁ regs₂ : RegId → Option CoreVal}
    (hregs : ∀ r < n, (regs₁ r).map (CoreVal.rename ρ) = regs₂ r) :
    ∀ args, (∀ a ∈ args, ∀ r, a = .reg r → r < n) →
      (evalOperands regs₁ args).map (List.map (CoreVal.rename ρ)) = evalOperands regs₂ args
  | [], _ => rfl
  | a :: rest, hlt => by
    unfold evalOperands
    rw [← evalOperand_rename_lt hregs (hlt a (List.mem_cons_self ..)),
        ← evalOperands_rename_lt hregs rest (fun b hb => hlt b (List.mem_cons_of_mem _ hb))]
    cases evalOperand regs₁ a <;> cases evalOperands regs₁ rest <;> rfl

private theorem setReg_rename_lt {ρ : ObjRenaming} {n : Nat}
    {regs₁ regs₂ : RegId → Option CoreVal}
    (hregs : ∀ r < n, (regs₁ r).map (CoreVal.rename ρ) = regs₂ r) (d : RegId) (v : CoreVal) :
    ∀ r < n, (setReg regs₁ d v r).map (CoreVal.rename ρ) = setReg regs₂ d (v.rename ρ) r := by
  intro r hr
  unfold setReg
  by_cases hrd : r = d
  · subst hrd; simp
  · simp [hrd, hregs r hr]

private theorem bindBranchParams_rename_lt (ρ : ObjRenaming) (n : Nat) :
    ∀ (bps : List BlockParam) (vals : List CoreVal)
      (regs₁ regs₂ : RegId → Option CoreVal) (m : RegId → Nat),
      (∀ r < n, (regs₁ r).map (CoreVal.rename ρ) = regs₂ r) →
      (bindBranchParams bps vals regs₁ m).2 =
        (bindBranchParams bps (vals.map (CoreVal.rename ρ)) regs₂ m).2 ∧
      ∀ r < n, ((bindBranchParams bps vals regs₁ m).1 r).map (CoreVal.rename ρ) =
        (bindBranchParams bps (vals.map (CoreVal.rename ρ)) regs₂ m).1 r
  | [], _, _, _, _, hregs => ⟨rfl, hregs⟩
  | _ :: _, [], _, _, _, hregs => ⟨rfl, hregs⟩
  | bp :: bps, v :: vs, regs₁, regs₂, m, hregs => by
    unfold bindBranchParams
    exact bindBranchParams_rename_lt ρ n bps vs (setReg regs₁ bp.reg v) (setReg regs₂ bp.reg (v.rename ρ))
      _ (setReg_rename_lt hregs bp.reg v)

private theorem applyBranchArgs_rename_lt {ρ : ObjRenaming} {fn : CoreFunction}
    {regs₁ regs₂ : RegId → Option CoreVal} {m : RegId → Nat}
    {bps : List BlockParam} {args : List Operand} {regs₁' : RegId → Option CoreVal} {m' : RegId → Nat}
    (hregs : ∀ r < fn.numRegs, (regs₁ r).map (CoreVal.rename ρ) = regs₂ r)
    (hargs_lt : ∀ a ∈ args, ∀ r, a = .reg r → r < fn.numRegs)
    (happly : applyBranchArgs fn regs₁ m bps args = some (regs₁', m')) :
    ∃ regs₂',
      applyBranchArgs fn regs₂ m bps args = some (regs₂', m') ∧
      ∀ r < fn.numRegs, (regs₁' r).map (CoreVal.rename ρ) = regs₂' r := by
  unfold applyBranchArgs at happly ⊢
  by_cases hlen : bps.length != args.length
  · simp [hlen] at happly
  · simp only [hlen, Bool.false_eq_true, ite_false] at happly ⊢
    cases hev : evalOperands regs₁ args with
    | none => simp [hev] at happly
    | some vals =>
      simp only [hev, Option.some.injEq] at happly
      have hev2 : evalOperands regs₂ args = some (vals.map (CoreVal.rename ρ)) := by
        rw [← evalOperands_rename_lt hregs args hargs_lt, hev]; rfl
      rw [hev2]
      have ⟨hm, hr⟩ := bindBranchParams_rename_lt ρ fn.numRegs bps vals regs₁ regs₂
        (consumeBranchMults fn bps args m) hregs
      have hfst : (bindBranchParams bps vals regs₁ (consumeBranchMults fn bps args m)).1 = regs₁' :=
        congrArg Prod.fst happly
      have hsnd : (bindBranchParams bps vals regs₁ (consumeBranchMults fn bps args m)).2 = m' :=
        congrArg Prod.snd happly
      refine ⟨(bindBranchParams bps (vals.map (CoreVal.rename ρ)) regs₂
        (consumeBranchMults fn bps args m)).1, ?_, fun r hrl => hfst ▸ hr r hrl⟩
      exact congrArg some (Prod.ext rfl (hm.symm.trans hsnd))

/-! ### 12.2 Bidirectional Strong-Fragment Single-Step & GC-Stutter Simulation (`em₁ em₂ : Bool`) -/

theorem theorem_2B_async_gc_iso_stutter_left_bi {TG : TypeGraph} {oracle : CallOracle}
    {em₁ : Bool} {fn : CoreFunction} {ρ : ObjRenaming} {st₁ st₁' st₂ : ExecState}
    (hwf₁ : WF TG st₁.heap) (heq : ExecReachObsIsoFn TG fn ρ st₁ st₂)
    (hgc : GCStep TG oracle em₁ fn st₁ st₁') :
    ExecReachObsIsoFn TG fn ρ st₁' st₂ ∧
    WF TG st₁'.heap ∧
    (ExecObjBoundedFn fn st₁ → ExecObjBoundedFn fn st₁') := by
  cases hgc with
  | minorGC U _ =>
    have hs := theorem_2_minorGC_sound U hwf₁
    refine ⟨{
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_iso := heq.regs_iso,
      ownedMult_eq := heq.ownedMult_eq, extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso,
      heap_reach_iso := minorGC_reachObsIso_left U hwf₁ heq.heap_reach_iso
    }, hs.1, fun hb => ⟨fun o ho => hb.1 o (hs.2.1.1 o ho), hb.2.1, hb.2.2⟩⟩
  | majorGC U _ =>
    have hs := theorem_2_majorGC_sound U hwf₁
    refine ⟨{
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_iso := heq.regs_iso,
      ownedMult_eq := heq.ownedMult_eq, extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso,
      heap_reach_iso := majorGC_reachObsIso_left U hwf₁ heq.heap_reach_iso
    }, hs.wf', fun hb => ⟨fun o ho => hb.1 o (hs.sub.1 o ho), hb.2.1, hb.2.2⟩⟩

theorem theorem_2B_async_gc_iso_stutter_right_bi {TG : TypeGraph} {oracle : CallOracle}
    {em₂ : Bool} {fn : CoreFunction} {ρ : ObjRenaming} {st₁ st₂ st₂' : ExecState}
    (hwf₂ : WF TG st₂.heap) (heq : ExecReachObsIsoFn TG fn ρ st₁ st₂)
    (hgc : GCStep TG oracle em₂ fn st₂ st₂') :
    ExecReachObsIsoFn TG fn ρ st₁ st₂' ∧
    WF TG st₂'.heap ∧
    (ExecObjBoundedFn fn st₂ → ExecObjBoundedFn fn st₂') := by
  cases hgc with
  | minorGC U _ =>
    have hs := theorem_2_minorGC_sound U hwf₂
    refine ⟨{
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_iso := heq.regs_iso,
      ownedMult_eq := heq.ownedMult_eq, extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso,
      heap_reach_iso := minorGC_reachObsIso_right U hwf₂ heq.heap_reach_iso
    }, hs.1, fun hb => ⟨fun o ho => hb.1 o (hs.2.1.1 o ho), hb.2.1, hb.2.2⟩⟩
  | majorGC U _ =>
    have hs := theorem_2_majorGC_sound U hwf₂
    refine ⟨{
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_iso := heq.regs_iso,
      ownedMult_eq := heq.ownedMult_eq, extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso,
      heap_reach_iso := majorGC_reachObsIso_right U hwf₂ heq.heap_reach_iso
    }, hs.wf', fun hb => ⟨fun o ho => hb.1 o (hs.sub.1 o ho), hb.2.1, hb.2.2⟩⟩

/-- **Bidirectional Strong-Fragment Single-Step Bisimulation (`theorem_2B_strong_iso_step_bi`)**:
    Generalizes `theorem_2B_strong_iso_step` to ARBITRARY `em₁ em₂ : Bool` (covering BOTH
    `checked (true) → forced (false)` AND `forced (false) → checked (true)`), and proves that
    the matched right step is itself a `StrongSafeCoreStep TG oracle em₂ fn st₂ st₂'`! -/
theorem theorem_2B_strong_iso_step_bi {TG : TypeGraph} {oracle : CallOracle}
    {em₁ em₂ : Bool} {fn : CoreFunction}
    (horacle : CallOracleIsoSound TG oracle)
    {ρ : ObjRenaming} {st₁ st₁' st₂ : ExecState}
    (hwf₁ : WF TG st₁.heap) (hwf₂ : WF TG st₂.heap)
    (hb₁ : ExecObjBounded st₁) (hb₂ : ExecObjBounded st₂)
    (heq : ExecReachObsIso TG ρ st₁ st₂)
    (hstep : StrongSafeCoreStep TG oracle em₁ fn st₁ st₁') :
    ∃ st₂' ρ', StrongSafeCoreStep TG oracle em₂ fn st₂ st₂' ∧ ExecReachObsIso TG ρ' st₁' st₂' := by
  have hret_none : st₁.returned = none → st₂.returned = none := fun h => by
    rw [← heq.returned_iso, h]; rfl
  cases hstep with
  | alloc hret hblk hinst hop hdst hfresh1 =>
    rename_i blk inst dst ty
    have hfresh2 : st₂.nextObj ∉ st₂.heap.liveIds := fun hm =>
      Nat.lt_irrefl _ (hb₂.1 st₂.nextObj hm)
    let ρ' := ρ.extendFresh st₁.nextObj st₂.nextObj
    have hmap : ρ'.fwd st₁.nextObj = st₂.nextObj := ρ.extendFresh_apply_fresh st₁.nextObj st₂.nextObj
    have hregs_old : ∀ r, (st₁.regs r).map (CoreVal.rename ρ') = st₂.regs r := by
      intro r
      rw [← heq.regs_iso r]
      cases hrv : st₁.regs r with
      | none => rfl
      | some v =>
        cases v with
        | null | scalar _ | weak _ => rfl
        | ptr x =>
          have hx1 : x ≠ st₁.nextObj := Nat.ne_of_lt (hb₁.2.1 r x hrv)
          have hst2_r : st₂.regs r = some (.ptr (ρ.fwd x)) := by
            rw [← heq.regs_iso r, hrv]; rfl
          have hx2 : ρ.fwd x ≠ st₂.nextObj := Nat.ne_of_lt (hb₂.2.1 r (ρ.fwd x) hst2_r)
          simp [CoreVal.rename, ρ', ρ.extendFresh_apply_other hx1 hx2]
    have hext0_1 : st₁.extRoots st₁.nextObj = 0 := by
      cases h : st₁.extRoots st₁.nextObj with
      | zero => rfl
      | succ k => exact False.elim (Nat.lt_irrefl _ (hb₁.2.2 st₁.nextObj (by omega)))
    have hext0_2 : st₂.extRoots st₂.nextObj = 0 := by
      cases h : st₂.extRoots st₂.nextObj with
      | zero => rfl
      | succ k => exact False.elim (Nat.lt_irrefl _ (hb₂.2.2 st₂.nextObj (by omega)))
    have hext_iso' : ∀ x, st₁.extRoots x = st₂.extRoots (ρ'.fwd x) := by
      intro x
      by_cases hx1 : x = st₁.nextObj
      · subst hx1; rw [hmap, hext0_1, hext0_2]
      · by_cases hx2 : ρ.fwd x = st₂.nextObj
        · have h1 : st₁.extRoots x = 0 := by rw [heq.extRoots_iso x, hx2, hext0_2]
          have h2 : ρ'.fwd x = ρ.fwd st₁.nextObj := by
            simp [ρ', ObjRenaming.extendFresh, ObjRenaming.comp, ObjRenaming.swap, hx2]
          rw [h1, h2, ← heq.extRoots_iso st₁.nextObj, hext0_1]
        · rw [ρ.extendFresh_apply_other hx1 hx2]; exact heq.extRoots_iso x
    refine ⟨_, ρ', StrongSafeCoreStep.alloc (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst hfresh2, ?_⟩
    refine {
      blk_eq := heq.blk_eq
      idx_eq := congrArg Nat.succ heq.idx_eq
      regs_iso := fun r => by
        have := setReg_rename hregs_old dst (.ptr st₁.nextObj) r
        simpa [CoreVal.rename, hmap] using this
      ownedMult_eq := by rw [heq.ownedMult_eq]
      extRoots_iso := hext_iso'
      returned_iso := by rw [hret, hret_none hret]; rfl
      heap_reach_iso := execAlloc_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso hfresh1 hfresh2 ty
    }
  | copy hret hblk hinst hop hdst heval =>
    rename_i _ _ dst src v
    have heval2 : evalOperand st₂.regs src = some (v.rename ρ) := by
      rw [← evalOperand_rename heq.regs_iso src, heval]; rfl
    refine ⟨_, ρ, StrongSafeCoreStep.copy (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst heval2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename heq.regs_iso dst v,
      ownedMult_eq := heq.ownedMult_eq, extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | move hret hblk hinst hop hdst heval =>
    rename_i _ _ dst src v
    have heval2 : evalOperand st₂.regs src = some (v.rename ρ) := by
      rw [← evalOperand_rename heq.regs_iso src, heval]; rfl
    refine ⟨_, ρ, StrongSafeCoreStep.move (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst heval2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename heq.regs_iso dst v,
      ownedMult_eq := by rw [heq.ownedMult_eq], extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | borrow hret hblk hinst hop hdst heval =>
    rename_i _ _ dst src v
    have heval2 : evalOperand st₂.regs src = some (v.rename ρ) := by
      rw [← evalOperand_rename heq.regs_iso src, heval]; rfl
    refine ⟨_, ρ, StrongSafeCoreStep.borrow (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst heval2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename heq.regs_iso dst v,
      ownedMult_eq := by rw [heq.ownedMult_eq], extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | retain hret hblk hinst hop heval hreach =>
    rename_i _ _ src v
    have heval2 : evalOperand st₂.regs src = some (v.rename ρ) := by
      rw [← evalOperand_rename heq.regs_iso src, heval]; rfl
    have hreach2 : ∀ o₂, v.rename ρ = .ptr o₂ → SafeState.Reach_heap TG st₂.heap o₂ := by
      intro o₂ ho₂
      cases v with
      | ptr o₁ =>
        simp only [CoreVal.rename, CoreVal.ptr.injEq] at ho₂; subst ho₂
        exact (heq.heap_reach_iso.reach_iso o₁).mp (hreach o₁ rfl)
      | null | scalar _ | weak _ => simp [CoreVal.rename] at ho₂
    refine ⟨_, ρ, StrongSafeCoreStep.retain (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop heval2 hreach2, ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := heq.regs_iso, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso, heap_reach_iso := ?_ }
    cases v with
    | ptr o => exact execAddRoot_reachObsIso heq.heap_reach_iso (hreach o rfl)
    | null | scalar _ | weak _ => exact heq.heap_reach_iso
  | release hret hblk hinst hop heval hroot =>
    rename_i _ _ src v
    have heval2 : evalOperand st₂.regs src = some (v.rename ρ) := by
      rw [← evalOperand_rename heq.regs_iso src, heval]; rfl
    have hroot2 : ∀ o₂, v.rename ρ = .ptr o₂ → st₂.heap.roots o₂ ≥ 1 := by
      intro o₂ ho₂
      cases v with
      | ptr o₁ =>
        simp only [CoreVal.rename, CoreVal.ptr.injEq] at ho₂; subst ho₂
        exact heq.heap_reach_iso.roots_iso o₁ ▸ hroot o₁ rfl
      | null | scalar _ | weak _ => simp [CoreVal.rename] at ho₂
    refine ⟨_, ρ, StrongSafeCoreStep.release (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop heval2 hroot2, ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := heq.regs_iso, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso, heap_reach_iso := ?_ }
    cases v with
    | ptr o => exact execDropRoot_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso (hroot o rfl)
    | null | scalar _ | weak _ => exact heq.heap_reach_iso
  | fieldStorePtr hret hblk hinst hop hrecv hval hu_reach hu1 hslot hcompat₁ hcopy_safe hmove_safe =>
    rename_i _ _ recv val slot mode ann u ru₁ yv
    have hrecv2 : evalOperand st₂.regs recv = some (.ptr (ρ.fwd u)) := by
      rw [← evalOperand_rename heq.regs_iso recv, hrecv]; rfl
    have hval2 : evalOperand st₂.regs val = some (yv.rename ρ) := by
      rw [← evalOperand_rename heq.regs_iso val, hval]; rfl
    have hu_reach2 : SafeState.Reach_heap TG st₂.heap (ρ.fwd u) :=
      (heq.heap_reach_iso.reach_iso u).mp hu_reach
    have hsome2 : (st₂.heap.heap (ρ.fwd u)).isSome := (st₂.heap.heap_dom _).mpr hu_reach2.1
    cases hu2 : st₂.heap.heap (ρ.fwd u) with
    | none => simp [hu2] at hsome2
    | some ru2 =>
      have ⟨htyu, _, _, _⟩ := heq.heap_reach_iso.reach_obs_iso u hu_reach ru₁ ru2 hu1 hu2
      have hslot2 : slot ∈ TG.strongSlots ru2.ty := htyu ▸ hslot
      have hy_reach1 : ∀ v, yv.toHeapVal = Val.ptr v → SafeState.Reach_heap TG st₁.heap v := by
        intro v hv
        cases mode with
        | copy => exact hcopy_safe rfl v hv
        | move =>
          have hr := hmove_safe rfl v hv
          exact ⟨hwf₁.i3_root_closure v hr, v, hr, Reach.refl v⟩
      have hcompat2 : StoreTypeCompat TG st₂.heap (ρ.fwd u) (yv.rename ρ).toHeapVal := by
        rw [CoreVal.toHeapVal_rename]
        exact storeTypeCompat_of_reachObsIso heq.heap_reach_iso hu_reach hy_reach1 hcompat₁
      have hcopy2 : mode = .copy → ∀ v₂, (yv.rename ρ).toHeapVal = Val.ptr v₂ →
          SafeState.Reach_heap TG st₂.heap v₂ := by
        intro hm v₂ hv₂
        cases yv with
        | ptr v₁ =>
          simp only [CoreVal.rename, CoreVal.toHeapVal, Val.ptr.injEq] at hv₂; subst hv₂
          exact (heq.heap_reach_iso.reach_iso v₁).mp (hcopy_safe hm v₁ rfl)
        | null | scalar _ | weak _ => simp [CoreVal.rename, CoreVal.toHeapVal] at hv₂
      have hmove2 : mode = .move → ∀ v₂, (yv.rename ρ).toHeapVal = Val.ptr v₂ →
          st₂.heap.roots v₂ ≥ 1 := by
        intro hm v₂ hv₂
        cases yv with
        | ptr v₁ =>
          simp only [CoreVal.rename, CoreVal.toHeapVal, Val.ptr.injEq] at hv₂; subst hv₂
          exact heq.heap_reach_iso.roots_iso v₁ ▸ hmove_safe hm v₁ rfl
        | null | scalar _ | weak _ => simp [CoreVal.rename, CoreVal.toHeapVal] at hv₂
      refine ⟨_, ρ, StrongSafeCoreStep.fieldStorePtr (hret_none hret) (heq.blk_eq ▸ hblk)
        (heq.idx_eq ▸ hinst) hop hrecv2 hval2 hu_reach2 hu2 hslot2 hcompat2 hcopy2 hmove2, ?_⟩
      refine {
        blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
        regs_iso := heq.regs_iso, ownedMult_eq := by rw [heq.ownedMult_eq],
        extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso, heap_reach_iso := ?_ }
      unfold stepFieldStorePtrHeap
      rw [CoreVal.toHeapVal_rename]
      cases mode with
      | copy =>
        exact execStoreCopy_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso hu_reach hu1 hslot
          (hcopy_safe rfl) hcompat₁ _ _
      | move =>
        exact execStoreMove_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso hu_reach hu1 hslot
          (hmove_safe rfl) hcompat₁ _ _
  | fieldStoreNull hret hblk hinst hop hrecv hval hmove_safe =>
    rename_i _ _ recv val _ mode _ yv
    have hrecv2 : evalOperand st₂.regs recv = some .null := by
      rw [← evalOperand_rename heq.regs_iso recv, hrecv]; rfl
    have hval2 : evalOperand st₂.regs val = some (yv.rename ρ) := by
      rw [← evalOperand_rename heq.regs_iso val, hval]; rfl
    have hmove2 : mode = .move → ∀ v₂, (yv.rename ρ).toHeapVal = Val.ptr v₂ →
        st₂.heap.roots v₂ ≥ 1 := by
      intro hm v₂ hv₂
      cases yv with
      | ptr v₁ =>
        simp only [CoreVal.rename, CoreVal.toHeapVal, Val.ptr.injEq] at hv₂; subst hv₂
        exact heq.heap_reach_iso.roots_iso v₁ ▸ hmove_safe hm v₁ rfl
      | null | scalar _ | weak _ => simp [CoreVal.rename, CoreVal.toHeapVal] at hv₂
    refine ⟨_, ρ, StrongSafeCoreStep.fieldStoreNull (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hinst) hop hrecv2 hval2 hmove2, ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := heq.regs_iso, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso, heap_reach_iso := ?_ }
    unfold stepFieldStoreNullHeap
    rw [CoreVal.toHeapVal_rename]
    cases mode with
    | copy => exact heq.heap_reach_iso
    | move => exact execStoreMoveNullOrOOB_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso (hmove_safe rfl)
  | fieldLoadPtr hret hblk hinst hop hdst hrecv hu hslot hu_reach =>
    rename_i _ _ dst recv slot u ru hv
    have hrecv2 : evalOperand st₂.regs recv = some (.ptr (ρ.fwd u)) := by
      rw [← evalOperand_rename heq.regs_iso recv, hrecv]; rfl
    have hu_reach2 := (heq.heap_reach_iso.reach_iso u).mp hu_reach
    have hsome2 : (st₂.heap.heap (ρ.fwd u)).isSome := (st₂.heap.heap_dom _).mpr hu_reach2.1
    cases hu2 : st₂.heap.heap (ρ.fwd u) with
    | none => simp [hu2] at hsome2
    | some ru2 =>
      have ⟨_, _, hsl, _⟩ := heq.heap_reach_iso.reach_obs_iso u hu_reach ru ru2 hu hu2
      have hslot2 : ru2.slots slot = some (renameVal ρ hv) := by
        rw [← hsl slot, hslot]; rfl
      refine ⟨_, ρ, StrongSafeCoreStep.fieldLoadPtr (hret_none hret) (heq.blk_eq ▸ hblk)
        (heq.idx_eq ▸ hinst) hop hdst hrecv2 hu2 hslot2 hu_reach2, ?_⟩
      refine {
        blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
        regs_iso := fun r => by
          rw [valToCoreVal_rename]
          exact setReg_rename heq.regs_iso dst (valToCoreVal hv) r
        ownedMult_eq := by rw [heq.ownedMult_eq],
        extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso, heap_reach_iso := ?_ }
      cases hv with
      | null | scalar => exact heq.heap_reach_iso
      | ptr v =>
        have hs_mem : slot ∈ TG.strongSlots ru.ty := (hwf₁.slots_dom u ru hu slot).mp (by simp [hslot])
        have hv_live : v ∈ st₁.heap.liveIds := hwf₁.i3_heap_closure u ru slot v hu hs_mem hslot
        have he_mem : (⟨u, slot, v⟩ : Edge ObjId SlotId) ∈ (st₁.heap.G_heap TG).edges :=
          SafeState.mem_heapEdges_iff.mpr ⟨ru, hu, hs_mem, hslot, hv_live⟩
        have hv_reach : SafeState.Reach_heap TG st₁.heap v := by
          obtain ⟨_, r0, hr0, hwalk⟩ := hu_reach
          exact ⟨hv_live, r0, hr0, hwalk.trans (Reach.single ⟨⟨u, slot, v⟩, he_mem, rfl, rfl⟩)⟩
        exact execAddRoot_reachObsIso heq.heap_reach_iso hv_reach
  | fieldLoadNull hret hblk hinst hop hdst hrecv =>
    rename_i _ _ dst recv _
    have hrecv2 : evalOperand st₂.regs recv = some .null := by
      rw [← evalOperand_rename heq.regs_iso recv, hrecv]; rfl
    refine ⟨_, ρ, StrongSafeCoreStep.fieldLoadNull (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hinst) hop hdst hrecv2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename heq.regs_iso dst .null,
      ownedMult_eq := by rw [heq.ownedMult_eq], extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | clearSlotPtr hret hblk hinst hop hrecv hu_reach hu1 hslot =>
    rename_i _ _ recv slot u ru₁
    have hrecv2 : evalOperand st₂.regs recv = some (.ptr (ρ.fwd u)) := by
      rw [← evalOperand_rename heq.regs_iso recv, hrecv]; rfl
    have hu_reach2 := (heq.heap_reach_iso.reach_iso u).mp hu_reach
    have hsome2 : (st₂.heap.heap (ρ.fwd u)).isSome := (st₂.heap.heap_dom _).mpr hu_reach2.1
    cases hu2 : st₂.heap.heap (ρ.fwd u) with
    | none => simp [hu2] at hsome2
    | some ru2 =>
      have ⟨htyu, _, _, _⟩ := heq.heap_reach_iso.reach_obs_iso u hu_reach ru₁ ru2 hu1 hu2
      refine ⟨_, ρ, StrongSafeCoreStep.clearSlotPtr (hret_none hret) (heq.blk_eq ▸ hblk)
        (heq.idx_eq ▸ hinst) hop hrecv2 hu_reach2 hu2 (htyu ▸ hslot), ?_⟩
      exact {
        blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
        regs_iso := heq.regs_iso, ownedMult_eq := heq.ownedMult_eq,
        extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso,
        heap_reach_iso := execClearSlot_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso hu_reach hu1 hslot }
  | clearSlotNull hret hblk hinst hop hrecv =>
    rename_i _ _ recv _
    have hrecv2 : evalOperand st₂.regs recv = some .null := by
      rw [← evalOperand_rename heq.regs_iso recv, hrecv]; rfl
    refine ⟨_, ρ, StrongSafeCoreStep.clearSlotNull (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hinst) hop hrecv2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := heq.regs_iso, ownedMult_eq := heq.ownedMult_eq,
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso,
      heap_reach_iso := heq.heap_reach_iso }
  | scalarOp hret hblk hinst hop hdst hl hr =>
    rename_i _ _ dst bop lhs rhs a b
    have hl2 : evalOperand st₂.regs lhs = some (.scalar a) := by
      rw [← evalOperand_rename heq.regs_iso lhs, hl]; rfl
    have hr2 : evalOperand st₂.regs rhs = some (.scalar b) := by
      rw [← evalOperand_rename heq.regs_iso rhs, hr]; rfl
    refine ⟨_, ρ, StrongSafeCoreStep.scalarOp (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hinst) hop hdst hl2 hr2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename heq.regs_iso dst (.scalar (bop.eval a b)),
      ownedMult_eq := by rw [heq.ownedMult_eq], extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | zeroInit hret hblk hinst hop hdst =>
    rename_i _ _ dst
    refine ⟨_, ρ, StrongSafeCoreStep.zeroInit (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hinst) hop hdst, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename heq.regs_iso dst .null,
      ownedMult_eq := by rw [heq.ownedMult_eq], extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | call hret hblk hinst hop hargsLen hargsEval hargsReach hcall =>
    rename_i _ inst fid args abi argVals heap₁' rv₁ wT₁' nO₁' nW₁'
    obtain ⟨heap₂', wT₂', nO₂', nW₂', ρ', hcall2, hheq', hext', hfix⟩ :=
      horacle.obs_iso_reach fid argVals abi inst.dstTy
        st₁.heap st₂.heap st₁.extRoots st₂.extRoots st₁.weakTys st₂.weakTys
        st₁.nextObj st₂.nextObj st₁.nextWeak st₂.nextWeak
        heap₁' rv₁ wT₁' nO₁' nW₁' ρ
        hwf₁ hwf₂ heq.heap_reach_iso heq.extRoots_iso hargsReach hcall
    have hargsEval2 : ∀ i, i < args.length →
        args[i]?.bind (evalOperand st₂.regs) = (argVals.map (CoreVal.rename ρ))[i]? := by
      intro i hi
      have h1 := hargsEval i hi
      rw [List.getElem?_map, ← h1]
      cases harg : args[i]? with
      | none => rfl
      | some op => exact (evalOperand_rename heq.regs_iso op).symm
    have hargsReach2 : ∀ arg ∈ argVals.map (CoreVal.rename ρ), ∀ o₂, arg = .ptr o₂ →
        SafeState.Reach_heap TG st₂.heap o₂ := by
      intro arg hmem o₂ ho₂
      obtain ⟨arg₁, hmem₁, rfl⟩ := List.mem_map.mp hmem
      cases arg₁ with
      | ptr o₁ =>
        simp only [CoreVal.rename, CoreVal.ptr.injEq] at ho₂; subst ho₂
        exact (heq.heap_reach_iso.reach_iso o₁).mp (hargsReach (.ptr o₁) hmem₁ o₁ rfl)
      | null | scalar _ | weak _ => simp [CoreVal.rename] at ho₂
    have hregs_old' : ∀ r, (st₁.regs r).map (CoreVal.rename ρ') = st₂.regs r := by
      intro r
      rw [← heq.regs_iso r]
      cases hrv : st₁.regs r with
      | none => rfl
      | some v =>
        cases v with
        | null | scalar _ | weak _ => rfl
        | ptr x => simp [CoreVal.rename, hfix x (hb₁.2.1 r x hrv)]
    refine ⟨_, ρ', StrongSafeCoreStep.call (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hinst) hop (by simp [hargsLen]) hargsEval2 hargsReach2 hcall2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := fun r => by
        unfold stepCallRegs
        cases inst.dst with
        | none => exact hregs_old' r
        | some d => exact setReg_rename hregs_old' d rv₁ r
      ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_iso := hext',
      returned_iso := by rw [hret, hret_none hret]; rfl,
      heap_reach_iso := hheq' }
  | jump hret hblk hend hterm htarget happly =>
    obtain ⟨regs₂', happly2, hregs'⟩ := applyBranchArgs_rename heq.regs_iso happly
    refine ⟨_, ρ, StrongSafeCoreStep.jump (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hend) hterm htarget (heq.ownedMult_eq ▸ happly2), ?_⟩
    exact {
      blk_eq := rfl, idx_eq := rfl, regs_iso := hregs', ownedMult_eq := rfl,
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso,
      heap_reach_iso := heq.heap_reach_iso }
  | condBranch hret hblk hend hterm hcond htarget happly =>
    rename_i _ _ cond n _ _ _ _ _ _
    have hcond2 : evalOperand st₂.regs cond = some (.scalar n) := by
      rw [← evalOperand_rename heq.regs_iso cond, hcond]; rfl
    obtain ⟨regs₂', happly2, hregs'⟩ := applyBranchArgs_rename heq.regs_iso happly
    refine ⟨_, ρ, StrongSafeCoreStep.condBranch (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hend) hterm hcond2 htarget (heq.ownedMult_eq ▸ happly2), ?_⟩
    exact {
      blk_eq := rfl, idx_eq := rfl, regs_iso := hregs', ownedMult_eq := rfl,
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso,
      heap_reach_iso := heq.heap_reach_iso }
  | ret hret hblk hend hterm heval =>
    rename_i _ val rv
    have heval2 : evalOperand st₂.regs val = some (rv.rename ρ) := by
      rw [← evalOperand_rename heq.regs_iso val, heval]; rfl
    refine ⟨_, ρ, StrongSafeCoreStep.ret (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hend) hterm heval2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_iso := heq.regs_iso,
      ownedMult_eq := heq.ownedMult_eq, extRoots_iso := heq.extRoots_iso,
      returned_iso := rfl, heap_reach_iso := heq.heap_reach_iso }

/-- Explicit named specialization of `theorem_2B_strong_iso_step_bi`: **checked (`true`) → forced (`false`)**. -/
theorem theorem_2B_strong_iso_step_checked_to_forced {TG : TypeGraph} {oracle : CallOracle}
    {fn : CoreFunction} (horacle : CallOracleIsoSound TG oracle)
    {ρ : ObjRenaming} {st₁ st₁' st₂ : ExecState}
    (hwf₁ : WF TG st₁.heap) (hwf₂ : WF TG st₂.heap)
    (hb₁ : ExecObjBounded st₁) (hb₂ : ExecObjBounded st₂)
    (heq : ExecReachObsIso TG ρ st₁ st₂)
    (hstep : StrongSafeCoreStep TG oracle true fn st₁ st₁') :
    ∃ st₂' ρ', StrongSafeCoreStep TG oracle false fn st₂ st₂' ∧ ExecReachObsIso TG ρ' st₁' st₂' :=
  theorem_2B_strong_iso_step_bi horacle hwf₁ hwf₂ hb₁ hb₂ heq hstep

/-- Explicit named specialization of `theorem_2B_strong_iso_step_bi`: **forced (`false`) → checked (`true`)**. -/
theorem theorem_2B_strong_iso_step_forced_to_checked {TG : TypeGraph} {oracle : CallOracle}
    {fn : CoreFunction} (horacle : CallOracleIsoSound TG oracle)
    {ρ : ObjRenaming} {st₁ st₁' st₂ : ExecState}
    (hwf₁ : WF TG st₁.heap) (hwf₂ : WF TG st₂.heap)
    (hb₁ : ExecObjBounded st₁) (hb₂ : ExecObjBounded st₂)
    (heq : ExecReachObsIso TG ρ st₁ st₂)
    (hstep : StrongSafeCoreStep TG oracle false fn st₁ st₁') :
    ∃ st₂' ρ', StrongSafeCoreStep TG oracle true fn st₂ st₂' ∧ ExecReachObsIso TG ρ' st₁' st₂' :=
  theorem_2B_strong_iso_step_bi horacle hwf₁ hwf₂ hb₁ hb₂ heq hstep

/-- Function-scoped bidirectional single-step simulation (`ExecReachObsIsoFn` + `ExecObjBoundedFn`):
    uses ONLY in-scope register bounds (`r < fn.numRegs`) guaranteed by `TypingValid` and `FrameInv`. -/
theorem theorem_2B_strong_iso_step_fn_bi {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} {em₁ em₂ : Bool} {fn : CoreFunction}
    (hreg : RegDefsValid fn) (hty : TypingValid TG FS fn)
    (horacle : CallOracleIsoSound TG oracle)
    {ρ : ObjRenaming} {st₁ st₁' st₂ : ExecState}
    (hwf₁ : WF TG st₁.heap) (hwf₂ : WF TG st₂.heap)
    (hb₁ : ExecObjBoundedFn fn st₁) (hb₂ : ExecObjBoundedFn fn st₂)
    (heq : ExecReachObsIsoFn TG fn ρ st₁ st₂)
    (hstep : StrongSafeCoreStep TG oracle em₁ fn st₁ st₁') :
    ∃ st₂' ρ', StrongSafeCoreStep TG oracle em₂ fn st₂ st₂' ∧ ExecReachObsIsoFn TG fn ρ' st₁' st₂' := by
  have hret_none : st₁.returned = none → st₂.returned = none := fun h => by
    rw [← heq.returned_iso, h]; rfl
  have hinst_op_lt : ∀ {blk : Block} {inst : Inst} {op : Operand},
      fn.blocks[st₁.blk]? = some blk → blk.insts[st₁.idx]? = some inst →
      op ∈ CoreFunction.instOperands inst.op → ∀ r, op = .reg r → r < fn.numRegs := by
    intro blk inst op hblk hinst hmem r hr
    exact (operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom st₁.blk blk st₁.idx inst hblk hinst op hmem)).1
  have hterm_op_lt : ∀ {blk : Block} {op : Operand},
      fn.blocks[st₁.blk]? = some blk → op ∈ CoreFunction.termOperands blk.term →
      ∀ r, op = .reg r → r < fn.numRegs := by
    intro blk op hblk hmem r hr
    exact (operandDominatesTerm_to_regDomLoc hreg hblk (hr ▸ hty.term_ops_dom st₁.blk blk hblk op hmem)).1
  cases hstep with
  | alloc hret hblk hinst hop hdst hfresh1 =>
    rename_i blk inst dst ty
    have hfresh2 : st₂.nextObj ∉ st₂.heap.liveIds := fun hm =>
      Nat.lt_irrefl _ (hb₂.1 st₂.nextObj hm)
    let ρ' := ρ.extendFresh st₁.nextObj st₂.nextObj
    have hmap : ρ'.fwd st₁.nextObj = st₂.nextObj := ρ.extendFresh_apply_fresh st₁.nextObj st₂.nextObj
    have hregs_old : ∀ r < fn.numRegs, (st₁.regs r).map (CoreVal.rename ρ') = st₂.regs r := by
      intro r hr
      rw [← heq.regs_iso r hr]
      cases hrv : st₁.regs r with
      | none => rfl
      | some v =>
        cases v with
        | null | scalar _ | weak _ => rfl
        | ptr x =>
          have hx1 : x ≠ st₁.nextObj := Nat.ne_of_lt (hb₁.2.1 r hr x hrv)
          have hst2_r : st₂.regs r = some (.ptr (ρ.fwd x)) := by
            rw [← heq.regs_iso r hr, hrv]; rfl
          have hx2 : ρ.fwd x ≠ st₂.nextObj := Nat.ne_of_lt (hb₂.2.1 r hr (ρ.fwd x) hst2_r)
          simp [CoreVal.rename, ρ', ρ.extendFresh_apply_other hx1 hx2]
    have hext0_1 : st₁.extRoots st₁.nextObj = 0 := by
      cases h : st₁.extRoots st₁.nextObj with
      | zero => rfl
      | succ k => exact False.elim (Nat.lt_irrefl _ (hb₁.2.2 st₁.nextObj (by omega)))
    have hext0_2 : st₂.extRoots st₂.nextObj = 0 := by
      cases h : st₂.extRoots st₂.nextObj with
      | zero => rfl
      | succ k => exact False.elim (Nat.lt_irrefl _ (hb₂.2.2 st₂.nextObj (by omega)))
    have hext_iso' : ∀ x, st₁.extRoots x = st₂.extRoots (ρ'.fwd x) := by
      intro x
      by_cases hx1 : x = st₁.nextObj
      · subst hx1; rw [hmap, hext0_1, hext0_2]
      · by_cases hx2 : ρ.fwd x = st₂.nextObj
        · have h1 : st₁.extRoots x = 0 := by rw [heq.extRoots_iso x, hx2, hext0_2]
          have h2 : ρ'.fwd x = ρ.fwd st₁.nextObj := by
            simp [ρ', ObjRenaming.extendFresh, ObjRenaming.comp, ObjRenaming.swap, hx2]
          rw [h1, h2, ← heq.extRoots_iso st₁.nextObj, hext0_1]
        · rw [ρ.extendFresh_apply_other hx1 hx2]; exact heq.extRoots_iso x
    refine ⟨_, ρ', StrongSafeCoreStep.alloc (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst hfresh2, ?_⟩
    refine {
      blk_eq := heq.blk_eq
      idx_eq := congrArg Nat.succ heq.idx_eq
      regs_iso := fun r hr => by
        have := setReg_rename_lt hregs_old dst (.ptr st₁.nextObj) r hr
        simpa [CoreVal.rename, hmap] using this
      ownedMult_eq := by rw [heq.ownedMult_eq]
      extRoots_iso := hext_iso'
      returned_iso := by rw [hret, hret_none hret]; rfl
      heap_reach_iso := execAlloc_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso hfresh1 hfresh2 ty
    }
  | copy hret hblk hinst hop hdst heval =>
    rename_i _ _ dst src v
    have heval2 : evalOperand st₂.regs src = some (v.rename ρ) := by
      rw [← evalOperand_rename_lt heq.regs_iso (hinst_op_lt hblk hinst (by rw [hop]; exact List.mem_cons_self ..)), heval]; rfl
    refine ⟨_, ρ, StrongSafeCoreStep.copy (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst heval2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename_lt heq.regs_iso dst v,
      ownedMult_eq := heq.ownedMult_eq, extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | move hret hblk hinst hop hdst heval =>
    rename_i _ _ dst src v
    have heval2 : evalOperand st₂.regs src = some (v.rename ρ) := by
      rw [← evalOperand_rename_lt heq.regs_iso (hinst_op_lt hblk hinst (by rw [hop]; exact List.mem_cons_self ..)), heval]; rfl
    refine ⟨_, ρ, StrongSafeCoreStep.move (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst heval2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename_lt heq.regs_iso dst v,
      ownedMult_eq := by rw [heq.ownedMult_eq], extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | borrow hret hblk hinst hop hdst heval =>
    rename_i _ _ dst src v
    have heval2 : evalOperand st₂.regs src = some (v.rename ρ) := by
      rw [← evalOperand_rename_lt heq.regs_iso (hinst_op_lt hblk hinst (by rw [hop]; exact List.mem_cons_self ..)), heval]; rfl
    refine ⟨_, ρ, StrongSafeCoreStep.borrow (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop hdst heval2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename_lt heq.regs_iso dst v,
      ownedMult_eq := by rw [heq.ownedMult_eq], extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | retain hret hblk hinst hop heval hreach =>
    rename_i _ _ src v
    have heval2 : evalOperand st₂.regs src = some (v.rename ρ) := by
      rw [← evalOperand_rename_lt heq.regs_iso (hinst_op_lt hblk hinst (by rw [hop]; exact List.mem_cons_self ..)), heval]; rfl
    have hreach2 : ∀ o₂, v.rename ρ = .ptr o₂ → SafeState.Reach_heap TG st₂.heap o₂ := by
      intro o₂ ho₂
      cases v with
      | ptr o₁ =>
        simp only [CoreVal.rename, CoreVal.ptr.injEq] at ho₂; subst ho₂
        exact (heq.heap_reach_iso.reach_iso o₁).mp (hreach o₁ rfl)
      | null | scalar _ | weak _ => simp [CoreVal.rename] at ho₂
    refine ⟨_, ρ, StrongSafeCoreStep.retain (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop heval2 hreach2, ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := heq.regs_iso, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso, heap_reach_iso := ?_ }
    cases v with
    | ptr o => exact execAddRoot_reachObsIso heq.heap_reach_iso (hreach o rfl)
    | null | scalar _ | weak _ => exact heq.heap_reach_iso
  | release hret hblk hinst hop heval hroot =>
    rename_i _ _ src v
    have heval2 : evalOperand st₂.regs src = some (v.rename ρ) := by
      rw [← evalOperand_rename_lt heq.regs_iso (hinst_op_lt hblk hinst (by rw [hop]; exact List.mem_cons_self ..)), heval]; rfl
    have hroot2 : ∀ o₂, v.rename ρ = .ptr o₂ → st₂.heap.roots o₂ ≥ 1 := by
      intro o₂ ho₂
      cases v with
      | ptr o₁ =>
        simp only [CoreVal.rename, CoreVal.ptr.injEq] at ho₂; subst ho₂
        exact heq.heap_reach_iso.roots_iso o₁ ▸ hroot o₁ rfl
      | null | scalar _ | weak _ => simp [CoreVal.rename] at ho₂
    refine ⟨_, ρ, StrongSafeCoreStep.release (hret_none hret) (heq.blk_eq ▸ hblk) (heq.idx_eq ▸ hinst)
      hop heval2 hroot2, ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := heq.regs_iso, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso, heap_reach_iso := ?_ }
    cases v with
    | ptr o => exact execDropRoot_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso (hroot o rfl)
    | null | scalar _ | weak _ => exact heq.heap_reach_iso
  | fieldStorePtr hret hblk hinst hop hrecv hval hu_reach hu1 hslot hcompat₁ hcopy_safe hmove_safe =>
    rename_i _ _ recv val slot mode ann u ru₁ yv
    have hrecv2 : evalOperand st₂.regs recv = some (.ptr (ρ.fwd u)) := by
      rw [← evalOperand_rename_lt heq.regs_iso (hinst_op_lt hblk hinst (by rw [hop]; exact List.mem_cons_self ..)), hrecv]; rfl
    have hval2 : evalOperand st₂.regs val = some (yv.rename ρ) := by
      rw [← evalOperand_rename_lt heq.regs_iso (hinst_op_lt hblk hinst (by rw [hop]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))), hval]; rfl
    have hu_reach2 : SafeState.Reach_heap TG st₂.heap (ρ.fwd u) :=
      (heq.heap_reach_iso.reach_iso u).mp hu_reach
    have hsome2 : (st₂.heap.heap (ρ.fwd u)).isSome := (st₂.heap.heap_dom _).mpr hu_reach2.1
    cases hu2 : st₂.heap.heap (ρ.fwd u) with
    | none => simp [hu2] at hsome2
    | some ru2 =>
      have ⟨htyu, _, _, _⟩ := heq.heap_reach_iso.reach_obs_iso u hu_reach ru₁ ru2 hu1 hu2
      have hslot2 : slot ∈ TG.strongSlots ru2.ty := htyu ▸ hslot
      have hy_reach1 : ∀ v, yv.toHeapVal = Val.ptr v → SafeState.Reach_heap TG st₁.heap v := by
        intro v hv
        cases mode with
        | copy => exact hcopy_safe rfl v hv
        | move =>
          have hr := hmove_safe rfl v hv
          exact ⟨hwf₁.i3_root_closure v hr, v, hr, Reach.refl v⟩
      have hcompat2 : StoreTypeCompat TG st₂.heap (ρ.fwd u) (yv.rename ρ).toHeapVal := by
        rw [CoreVal.toHeapVal_rename]
        exact storeTypeCompat_of_reachObsIso heq.heap_reach_iso hu_reach hy_reach1 hcompat₁
      have hcopy2 : mode = .copy → ∀ v₂, (yv.rename ρ).toHeapVal = Val.ptr v₂ →
          SafeState.Reach_heap TG st₂.heap v₂ := by
        intro hm v₂ hv₂
        cases yv with
        | ptr v₁ =>
          simp only [CoreVal.rename, CoreVal.toHeapVal, Val.ptr.injEq] at hv₂; subst hv₂
          exact (heq.heap_reach_iso.reach_iso v₁).mp (hcopy_safe hm v₁ rfl)
        | null | scalar _ | weak _ => simp [CoreVal.rename, CoreVal.toHeapVal] at hv₂
      have hmove2 : mode = .move → ∀ v₂, (yv.rename ρ).toHeapVal = Val.ptr v₂ →
          st₂.heap.roots v₂ ≥ 1 := by
        intro hm v₂ hv₂
        cases yv with
        | ptr v₁ =>
          simp only [CoreVal.rename, CoreVal.toHeapVal, Val.ptr.injEq] at hv₂; subst hv₂
          exact heq.heap_reach_iso.roots_iso v₁ ▸ hmove_safe hm v₁ rfl
        | null | scalar _ | weak _ => simp [CoreVal.rename, CoreVal.toHeapVal] at hv₂
      refine ⟨_, ρ, StrongSafeCoreStep.fieldStorePtr (hret_none hret) (heq.blk_eq ▸ hblk)
        (heq.idx_eq ▸ hinst) hop hrecv2 hval2 hu_reach2 hu2 hslot2 hcompat2 hcopy2 hmove2, ?_⟩
      refine {
        blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
        regs_iso := heq.regs_iso, ownedMult_eq := by rw [heq.ownedMult_eq],
        extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso, heap_reach_iso := ?_ }
      unfold stepFieldStorePtrHeap
      rw [CoreVal.toHeapVal_rename]
      cases mode with
      | copy =>
        exact execStoreCopy_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso hu_reach hu1 hslot
          (hcopy_safe rfl) hcompat₁ _ _
      | move =>
        exact execStoreMove_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso hu_reach hu1 hslot
          (hmove_safe rfl) hcompat₁ _ _
  | fieldStoreNull hret hblk hinst hop hrecv hval hmove_safe =>
    rename_i _ _ recv val _ mode _ yv
    have hrecv2 : evalOperand st₂.regs recv = some .null := by
      rw [← evalOperand_rename_lt heq.regs_iso (hinst_op_lt hblk hinst (by rw [hop]; exact List.mem_cons_self ..)), hrecv]; rfl
    have hval2 : evalOperand st₂.regs val = some (yv.rename ρ) := by
      rw [← evalOperand_rename_lt heq.regs_iso (hinst_op_lt hblk hinst (by rw [hop]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))), hval]; rfl
    have hmove2 : mode = .move → ∀ v₂, (yv.rename ρ).toHeapVal = Val.ptr v₂ →
        st₂.heap.roots v₂ ≥ 1 := by
      intro hm v₂ hv₂
      cases yv with
      | ptr v₁ =>
        simp only [CoreVal.rename, CoreVal.toHeapVal, Val.ptr.injEq] at hv₂; subst hv₂
        exact heq.heap_reach_iso.roots_iso v₁ ▸ hmove_safe hm v₁ rfl
      | null | scalar _ | weak _ => simp [CoreVal.rename, CoreVal.toHeapVal] at hv₂
    refine ⟨_, ρ, StrongSafeCoreStep.fieldStoreNull (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hinst) hop hrecv2 hval2 hmove2, ?_⟩
    refine {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := heq.regs_iso, ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso, heap_reach_iso := ?_ }
    unfold stepFieldStoreNullHeap
    rw [CoreVal.toHeapVal_rename]
    cases mode with
    | copy => exact heq.heap_reach_iso
    | move => exact execStoreMoveNullOrOOB_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso (hmove_safe rfl)
  | fieldLoadPtr hret hblk hinst hop hdst hrecv hu hslot hu_reach =>
    rename_i _ _ dst recv slot u ru hv
    have hrecv2 : evalOperand st₂.regs recv = some (.ptr (ρ.fwd u)) := by
      rw [← evalOperand_rename_lt heq.regs_iso (hinst_op_lt hblk hinst (by rw [hop]; exact List.mem_cons_self ..)), hrecv]; rfl
    have hu_reach2 := (heq.heap_reach_iso.reach_iso u).mp hu_reach
    have hsome2 : (st₂.heap.heap (ρ.fwd u)).isSome := (st₂.heap.heap_dom _).mpr hu_reach2.1
    cases hu2 : st₂.heap.heap (ρ.fwd u) with
    | none => simp [hu2] at hsome2
    | some ru2 =>
      have ⟨_, _, hsl, _⟩ := heq.heap_reach_iso.reach_obs_iso u hu_reach ru ru2 hu hu2
      have hslot2 : ru2.slots slot = some (renameVal ρ hv) := by
        rw [← hsl slot, hslot]; rfl
      refine ⟨_, ρ, StrongSafeCoreStep.fieldLoadPtr (hret_none hret) (heq.blk_eq ▸ hblk)
        (heq.idx_eq ▸ hinst) hop hdst hrecv2 hu2 hslot2 hu_reach2, ?_⟩
      refine {
        blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
        regs_iso := fun r hr => by
          rw [valToCoreVal_rename]
          exact setReg_rename_lt heq.regs_iso dst (valToCoreVal hv) r hr
        ownedMult_eq := by rw [heq.ownedMult_eq],
        extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso, heap_reach_iso := ?_ }
      cases hv with
      | null | scalar => exact heq.heap_reach_iso
      | ptr v =>
        have hs_mem : slot ∈ TG.strongSlots ru.ty := (hwf₁.slots_dom u ru hu slot).mp (by simp [hslot])
        have hv_live : v ∈ st₁.heap.liveIds := hwf₁.i3_heap_closure u ru slot v hu hs_mem hslot
        have he_mem : (⟨u, slot, v⟩ : Edge ObjId SlotId) ∈ (st₁.heap.G_heap TG).edges :=
          SafeState.mem_heapEdges_iff.mpr ⟨ru, hu, hs_mem, hslot, hv_live⟩
        have hv_reach : SafeState.Reach_heap TG st₁.heap v := by
          obtain ⟨_, r0, hr0, hwalk⟩ := hu_reach
          exact ⟨hv_live, r0, hr0, hwalk.trans (Reach.single ⟨⟨u, slot, v⟩, he_mem, rfl, rfl⟩)⟩
        exact execAddRoot_reachObsIso heq.heap_reach_iso hv_reach
  | fieldLoadNull hret hblk hinst hop hdst hrecv =>
    rename_i _ _ dst recv _
    have hrecv2 : evalOperand st₂.regs recv = some .null := by
      rw [← evalOperand_rename_lt heq.regs_iso (hinst_op_lt hblk hinst (by rw [hop]; exact List.mem_cons_self ..)), hrecv]; rfl
    refine ⟨_, ρ, StrongSafeCoreStep.fieldLoadNull (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hinst) hop hdst hrecv2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename_lt heq.regs_iso dst .null,
      ownedMult_eq := by rw [heq.ownedMult_eq], extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | clearSlotPtr hret hblk hinst hop hrecv hu_reach hu1 hslot =>
    rename_i _ _ recv slot u ru₁
    have hrecv2 : evalOperand st₂.regs recv = some (.ptr (ρ.fwd u)) := by
      rw [← evalOperand_rename_lt heq.regs_iso (hinst_op_lt hblk hinst (by rw [hop]; exact List.mem_cons_self ..)), hrecv]; rfl
    have hu_reach2 := (heq.heap_reach_iso.reach_iso u).mp hu_reach
    have hsome2 : (st₂.heap.heap (ρ.fwd u)).isSome := (st₂.heap.heap_dom _).mpr hu_reach2.1
    cases hu2 : st₂.heap.heap (ρ.fwd u) with
    | none => simp [hu2] at hsome2
    | some ru2 =>
      have ⟨htyu, _, _, _⟩ := heq.heap_reach_iso.reach_obs_iso u hu_reach ru₁ ru2 hu1 hu2
      refine ⟨_, ρ, StrongSafeCoreStep.clearSlotPtr (hret_none hret) (heq.blk_eq ▸ hblk)
        (heq.idx_eq ▸ hinst) hop hrecv2 hu_reach2 hu2 (htyu ▸ hslot), ?_⟩
      exact {
        blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
        regs_iso := heq.regs_iso, ownedMult_eq := heq.ownedMult_eq,
        extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso,
        heap_reach_iso := execClearSlot_reachObsIso hwf₁ hwf₂ heq.heap_reach_iso hu_reach hu1 hslot }
  | clearSlotNull hret hblk hinst hop hrecv =>
    rename_i _ _ recv _
    have hrecv2 : evalOperand st₂.regs recv = some .null := by
      rw [← evalOperand_rename_lt heq.regs_iso (hinst_op_lt hblk hinst (by rw [hop]; exact List.mem_cons_self ..)), hrecv]; rfl
    refine ⟨_, ρ, StrongSafeCoreStep.clearSlotNull (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hinst) hop hrecv2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := heq.regs_iso, ownedMult_eq := heq.ownedMult_eq,
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso,
      heap_reach_iso := heq.heap_reach_iso }
  | scalarOp hret hblk hinst hop hdst hl hr =>
    rename_i _ _ dst bop lhs rhs a b
    have hl2 : evalOperand st₂.regs lhs = some (.scalar a) := by
      rw [← evalOperand_rename_lt heq.regs_iso (hinst_op_lt hblk hinst (by rw [hop]; exact List.mem_cons_self ..)), hl]; rfl
    have hr2 : evalOperand st₂.regs rhs = some (.scalar b) := by
      rw [← evalOperand_rename_lt heq.regs_iso (hinst_op_lt hblk hinst (by rw [hop]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))), hr]; rfl
    refine ⟨_, ρ, StrongSafeCoreStep.scalarOp (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hinst) hop hdst hl2 hr2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename_lt heq.regs_iso dst (.scalar (bop.eval a b)),
      ownedMult_eq := by rw [heq.ownedMult_eq], extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | zeroInit hret hblk hinst hop hdst =>
    rename_i _ _ dst
    refine ⟨_, ρ, StrongSafeCoreStep.zeroInit (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hinst) hop hdst, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := setReg_rename_lt heq.regs_iso dst .null,
      ownedMult_eq := by rw [heq.ownedMult_eq], extRoots_iso := heq.extRoots_iso,
      returned_iso := heq.returned_iso, heap_reach_iso := heq.heap_reach_iso }
  | call hret hblk hinst hop hargsLen hargsEval hargsReach hcall =>
    rename_i _ inst fid args abi argVals heap₁' rv₁ wT₁' nO₁' nW₁'
    obtain ⟨heap₂', wT₂', nO₂', nW₂', ρ', hcall2, hheq', hext', hfix⟩ :=
      horacle.obs_iso_reach fid argVals abi inst.dstTy
        st₁.heap st₂.heap st₁.extRoots st₂.extRoots st₁.weakTys st₂.weakTys
        st₁.nextObj st₂.nextObj st₁.nextWeak st₂.nextWeak
        heap₁' rv₁ wT₁' nO₁' nW₁' ρ
        hwf₁ hwf₂ heq.heap_reach_iso heq.extRoots_iso hargsReach hcall
    have hargsEval2 : ∀ i, i < args.length →
        args[i]?.bind (evalOperand st₂.regs) = (argVals.map (CoreVal.rename ρ))[i]? := by
      intro i hi
      have h1 := hargsEval i hi
      rw [List.getElem?_map, ← h1]
      cases harg : args[i]? with
      | none => rfl
      | some op =>
        have hop_mem : op ∈ CoreFunction.instOperands inst.op := by
          rw [hop]; exact List.mem_of_getElem? harg
        exact (evalOperand_rename_lt heq.regs_iso (hinst_op_lt hblk hinst hop_mem)).symm
    have hargsReach2 : ∀ arg ∈ argVals.map (CoreVal.rename ρ), ∀ o₂, arg = .ptr o₂ →
        SafeState.Reach_heap TG st₂.heap o₂ := by
      intro arg hmem o₂ ho₂
      obtain ⟨arg₁, hmem₁, rfl⟩ := List.mem_map.mp hmem
      cases arg₁ with
      | ptr o₁ =>
        simp only [CoreVal.rename, CoreVal.ptr.injEq] at ho₂; subst ho₂
        exact (heq.heap_reach_iso.reach_iso o₁).mp (hargsReach (.ptr o₁) hmem₁ o₁ rfl)
      | null | scalar _ | weak _ => simp [CoreVal.rename] at ho₂
    have hregs_old' : ∀ r < fn.numRegs, (st₁.regs r).map (CoreVal.rename ρ') = st₂.regs r := by
      intro r hr
      rw [← heq.regs_iso r hr]
      cases hrv : st₁.regs r with
      | none => rfl
      | some v =>
        cases v with
        | null | scalar _ | weak _ => rfl
        | ptr x => simp [CoreVal.rename, hfix x (hb₁.2.1 r hr x hrv)]
    refine ⟨_, ρ', StrongSafeCoreStep.call (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hinst) hop (by simp [hargsLen]) hargsEval2 hargsReach2 hcall2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := congrArg Nat.succ heq.idx_eq,
      regs_iso := fun r hr => by
        unfold stepCallRegs
        cases inst.dst with
        | none => exact hregs_old' r hr
        | some d => exact setReg_rename_lt hregs_old' d rv₁ r hr
      ownedMult_eq := by rw [heq.ownedMult_eq],
      extRoots_iso := hext',
      returned_iso := by rw [hret, hret_none hret]; rfl,
      heap_reach_iso := hheq' }
  | jump hret hblk hend hterm htarget happly =>
    rename_i _ _ _ args _ _
    have hargs_lt : ∀ a ∈ args, ∀ r, a = .reg r → r < fn.numRegs := fun a ha =>
      hterm_op_lt hblk (by rw [hterm]; exact ha)
    obtain ⟨regs₂', happly2, hregs'⟩ := applyBranchArgs_rename_lt heq.regs_iso hargs_lt happly
    refine ⟨_, ρ, StrongSafeCoreStep.jump (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hend) hterm htarget (heq.ownedMult_eq ▸ happly2), ?_⟩
    exact {
      blk_eq := rfl, idx_eq := rfl, regs_iso := hregs', ownedMult_eq := rfl,
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso,
      heap_reach_iso := heq.heap_reach_iso }
  | condBranch hret hblk hend hterm hcond htarget happly =>
    rename_i _ _ cond n tT fT tArgs fArgs _ _
    have hcond2 : evalOperand st₂.regs cond = some (.scalar n) := by
      rw [← evalOperand_rename_lt heq.regs_iso (hterm_op_lt hblk (by rw [hterm]; exact List.mem_cons_self ..)), hcond]; rfl
    have hargs_lt : ∀ a ∈ (if n ≠ 0 then tArgs else fArgs), ∀ r, a = .reg r → r < fn.numRegs := by
      intro a ha
      by_cases hn : n ≠ 0
      · simp only [eq_true hn, ite_true] at ha
        exact hterm_op_lt hblk (by rw [hterm]; exact List.mem_cons_of_mem _ (List.mem_append_left fArgs ha))
      · simp only [eq_false hn, ite_false] at ha
        exact hterm_op_lt hblk (by rw [hterm]; exact List.mem_cons_of_mem _ (List.mem_append_right tArgs ha))
    obtain ⟨regs₂', happly2, hregs'⟩ := applyBranchArgs_rename_lt heq.regs_iso hargs_lt happly
    refine ⟨_, ρ, StrongSafeCoreStep.condBranch (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hend) hterm hcond2 htarget (heq.ownedMult_eq ▸ happly2), ?_⟩
    exact {
      blk_eq := rfl, idx_eq := rfl, regs_iso := hregs', ownedMult_eq := rfl,
      extRoots_iso := heq.extRoots_iso, returned_iso := heq.returned_iso,
      heap_reach_iso := heq.heap_reach_iso }
  | ret hret hblk hend hterm heval =>
    rename_i _ val rv
    have heval2 : evalOperand st₂.regs val = some (rv.rename ρ) := by
      rw [← evalOperand_rename_lt heq.regs_iso (hterm_op_lt hblk (by rw [hterm]; exact List.mem_cons_self ..)), heval]; rfl
    refine ⟨_, ρ, StrongSafeCoreStep.ret (hret_none hret) (heq.blk_eq ▸ hblk)
      (heq.idx_eq ▸ hend) hterm heval2, ?_⟩
    exact {
      blk_eq := heq.blk_eq, idx_eq := heq.idx_eq, regs_iso := heq.regs_iso,
      ownedMult_eq := heq.ownedMult_eq, extRoots_iso := heq.extRoots_iso,
      returned_iso := rfl, heap_reach_iso := heq.heap_reach_iso }

/-! ### 12.3 Explicit Schedule-Following Relations (`RightGCBlock`, `AsyncGCIsoTraceFollowsSched`, `FollowsRightSchedule`) -/

/-- Exact right-side GC-burst relation `RightGCBlock TG oracle em₂ fn st₂ sched seg st₂_end`:
    starting from `st₂`, executes every entry of `sched : List (Bool × SurvivorOperator TG)` in
    order (`(true, U) ↦ MajorGC_U`, `(false, U) ↦ MinorGC_U`), recording each post-GC state in
    `seg` (`seg = []` for `[]`, consecutive entries yield consecutive `GCStep`s), and stopping
    cleanly (`seg = []`, `st₂_end = st₂`) once `st₂.returned ≠ none`. -/
inductive RightGCBlock (TG : TypeGraph) (oracle : CallOracle) (em₂ : Bool) (fn : CoreFunction) :
    ExecState → List (Bool × SurvivorOperator TG) → List ExecState → ExecState → Prop where
  | nil (st₂ : ExecState) :
      RightGCBlock TG oracle em₂ fn st₂ [] [] st₂
  | halted {st₂ : ExecState} {item : Bool × SurvivorOperator TG}
      {rest : List (Bool × SurvivorOperator TG)}
      (hhalted : st₂.returned ≠ none) :
      RightGCBlock TG oracle em₂ fn st₂ (item :: rest) [] st₂
  | step {st₂ st₂_mid st₂_end : ExecState} {isMajor : Bool} {U : SurvivorOperator TG}
      {rest : List (Bool × SurvivorOperator TG)} {seg : List ExecState}
      (hret : st₂.returned = none)
      (hst_mid : st₂_mid = { st₂ with heap :=
        if isMajor then (majorGC TG U st₂.heap).1 else (minorGC TG U st₂.heap).1 })
      (hrest : RightGCBlock TG oracle em₂ fn st₂_mid rest seg st₂_end) :
      RightGCBlock TG oracle em₂ fn st₂ ((isMajor, U) :: rest) (st₂_mid :: seg) st₂_end

theorem RightGCBlock.append_last {TG : TypeGraph} {oracle : CallOracle} {em₂ : Bool}
    {fn : CoreFunction} {st₂ st₂_end : ExecState}
    {sched : List (Bool × SurvivorOperator TG)} {seg : List ExecState}
    (hb : RightGCBlock TG oracle em₂ fn st₂ sched seg st₂_end) :
    ∃ pref, st₂ :: seg = pref ++ [st₂_end] := by
  induction hb with
  | nil st₂ => exact ⟨[], rfl⟩
  | halted _ => exact ⟨[], rfl⟩
  | @step st₂ st₂_mid st₂_end _ _ _ seg _ _ _ ih =>
    obtain ⟨pref, hpref⟩ := ih
    exact ⟨st₂ :: pref, by simp [hpref]⟩

/-- Non-vacuity length guarantee: whenever `st₂` is unhalted (`st₂.returned = none`), `RightGCBlock`
    executes ALL `sched.length` consecutive GC entries without skipping any entry, leaving
    `st₂_end.returned = none`. -/
theorem RightGCBlock.length_of_unhalted {TG : TypeGraph} {oracle : CallOracle} {em₂ : Bool}
    {fn : CoreFunction} {st₂ st₂_end : ExecState}
    {sched : List (Bool × SurvivorOperator TG)} {seg : List ExecState}
    (hb : RightGCBlock TG oracle em₂ fn st₂ sched seg st₂_end)
    (hret : st₂.returned = none) :
    seg.length = sched.length ∧ st₂_end.returned = none := by
  induction hb with
  | nil st₂ => exact ⟨rfl, hret⟩
  | halted hhalted => exact absurd hret hhalted
  | @step st₂ st₂_mid st₂_end isMajor U rest seg _ hmid _ ih =>
    have hret_mid : st₂_mid.returned = none := by rw [hmid]; exact hret
    obtain ⟨hlen, hrend⟩ := ih hret_mid
    exact ⟨by simp [hlen], hrend⟩

/-- Bidirectional asynchronous GC-stuttering bisimulation trace for arbitrary `em₁ em₂ : Bool`. -/
inductive AsyncGCIsoTraceBi (TG : TypeGraph) (oracle : CallOracle) (em₁ em₂ : Bool)
    (fn : CoreFunction) : List ExecState → List ExecState → ObjRenaming → Prop where
  | single {st₁ st₂ : ExecState} {ρ : ObjRenaming} (heq : ExecReachObsIsoFn TG fn ρ st₁ st₂) :
      AsyncGCIsoTraceBi TG oracle em₁ em₂ fn [st₁] [st₂] ρ
  | mutatorStep {tr₁ tr₂ : List ExecState} {st₁ st₁' st₂ st₂' : ExecState} {ρ ρ' : ObjRenaming} :
      AsyncGCIsoTraceBi TG oracle em₁ em₂ fn (tr₁ ++ [st₁]) (tr₂ ++ [st₂]) ρ →
      StrongSafeCoreStep TG oracle em₁ fn st₁ st₁' →
      StrongSafeCoreStep TG oracle em₂ fn st₂ st₂' →
      ExecReachObsIsoFn TG fn ρ' st₁' st₂' →
      AsyncGCIsoTraceBi TG oracle em₁ em₂ fn (tr₁ ++ [st₁, st₁']) (tr₂ ++ [st₂, st₂']) ρ'
  | gcLeft {tr₁ tr₂ : List ExecState} {st₁ st₁' st₂ : ExecState} {ρ : ObjRenaming} :
      AsyncGCIsoTraceBi TG oracle em₁ em₂ fn (tr₁ ++ [st₁]) (tr₂ ++ [st₂]) ρ →
      GCStep TG oracle em₁ fn st₁ st₁' →
      ExecReachObsIsoFn TG fn ρ st₁' st₂ →
      AsyncGCIsoTraceBi TG oracle em₁ em₂ fn (tr₁ ++ [st₁, st₁']) (tr₂ ++ [st₂]) ρ
  | gcRight {tr₁ tr₂ : List ExecState} {st₁ st₂ st₂' : ExecState} {ρ : ObjRenaming} :
      AsyncGCIsoTraceBi TG oracle em₁ em₂ fn (tr₁ ++ [st₁]) (tr₂ ++ [st₂]) ρ →
      GCStep TG oracle em₂ fn st₂ st₂' →
      ExecReachObsIsoFn TG fn ρ st₁ st₂' →
      AsyncGCIsoTraceBi TG oracle em₁ em₂ fn (tr₁ ++ [st₁]) (tr₂ ++ [st₂, st₂']) ρ

/-- **Schedule-Bound Bidirectional Async GC Bisimulation (`AsyncGCIsoTraceFollowsSched`)**:
    Explicitly binds `rightSched : Nat → List (Bool × SurvivorOperator TG)` into the bisimulation
    derivation connecting `tr₁` (`em₁`) and `tr₂` (`em₂`):
    - `rightSched 0` runs immediately at initial state `st₂₀` before left step `0`;
    - after left step `i` (`tr₁[i] → tr₁[i+1]`, covering BOTH left mutator steps and left GC steps,
      where `i = pref₁.length`), `rightSched (i + 1)` executes via `RightGCBlock` on the right side
      starting at `st₂'` (after a matched `StrongSafeCoreStep`) or `st₂` (after a left `GCStep`);
    - empty lists `[]` emit 0 right GC steps, multi-element lists emit consecutive `MinorGC`/`MajorGC`
      steps in exact order, and halted frames (`returned ≠ none`) stop cleanly. -/
inductive AsyncGCIsoTraceFollowsSched (TG : TypeGraph) (oracle : CallOracle)
    (em₁ em₂ : Bool) (fn : CoreFunction)
    (rightSched : Nat → List (Bool × SurvivorOperator TG)) :
    List ExecState → List ExecState → ObjRenaming → Prop where
  | init {st₁₀ st₂₀ st₂_end : ExecState} {seg : List ExecState} {ρ : ObjRenaming}
      (hinit_iso : ExecReachObsIsoFn TG fn ρ st₁₀ st₂₀)
      (hblock : RightGCBlock TG oracle em₂ fn st₂₀ (rightSched 0) seg st₂_end)
      (hend_iso : ExecReachObsIsoFn TG fn ρ st₁₀ st₂_end) :
      AsyncGCIsoTraceFollowsSched TG oracle em₁ em₂ fn rightSched [st₁₀] (st₂₀ :: seg) ρ
  | mutatorStep {pref₁ pref₂ seg : List ExecState} {st₁ st₁' st₂ st₂' st₂_end : ExecState}
      {ρ ρ' : ObjRenaming}
      (hprev : AsyncGCIsoTraceFollowsSched TG oracle em₁ em₂ fn rightSched
        (pref₁ ++ [st₁]) (pref₂ ++ [st₂]) ρ)
      (hstep₁ : StrongSafeCoreStep TG oracle em₁ fn st₁ st₁')
      (hstep₂ : StrongSafeCoreStep TG oracle em₂ fn st₂ st₂')
      (hmid_iso : ExecReachObsIsoFn TG fn ρ' st₁' st₂')
      (hblock : RightGCBlock TG oracle em₂ fn st₂' (rightSched (pref₁.length + 1)) seg st₂_end)
      (hend_iso : ExecReachObsIsoFn TG fn ρ' st₁' st₂_end) :
      AsyncGCIsoTraceFollowsSched TG oracle em₁ em₂ fn rightSched
        (pref₁ ++ [st₁, st₁']) (pref₂ ++ [st₂, st₂'] ++ seg) ρ'
  | gcLeft {pref₁ pref₂ seg : List ExecState} {st₁ st₁' st₂ st₂_end : ExecState}
      {ρ : ObjRenaming}
      (hprev : AsyncGCIsoTraceFollowsSched TG oracle em₁ em₂ fn rightSched
        (pref₁ ++ [st₁]) (pref₂ ++ [st₂]) ρ)
      (hgc₁ : GCStep TG oracle em₁ fn st₁ st₁')
      (hmid_iso : ExecReachObsIsoFn TG fn ρ st₁' st₂)
      (hblock : RightGCBlock TG oracle em₂ fn st₂ (rightSched (pref₁.length + 1)) seg st₂_end)
      (hend_iso : ExecReachObsIsoFn TG fn ρ st₁' st₂_end) :
      AsyncGCIsoTraceFollowsSched TG oracle em₁ em₂ fn rightSched
        (pref₁ ++ [st₁, st₁']) (pref₂ ++ [st₂] ++ seg) ρ

/-- Existential schedule-following projection `FollowsRightSchedule` binding `tr₂` directly to `rightSched`. -/
def FollowsRightSchedule (TG : TypeGraph) (oracle : CallOracle) (em₁ em₂ : Bool)
    (fn : CoreFunction) (rightSched : Nat → List (Bool × SurvivorOperator TG))
    (tr₁ tr₂ : List ExecState) : Prop :=
  ∃ ρ, AsyncGCIsoTraceFollowsSched TG oracle em₁ em₂ fn rightSched tr₁ tr₂ ρ

theorem AsyncGCIsoTraceFollowsSched.nonempty {TG : TypeGraph} {oracle : CallOracle}
    {em₁ em₂ : Bool} {fn : CoreFunction}
    {rightSched : Nat → List (Bool × SurvivorOperator TG)}
    {tr₁ tr₂ : List ExecState} {ρ : ObjRenaming}
    (h : AsyncGCIsoTraceFollowsSched TG oracle em₁ em₂ fn rightSched tr₁ tr₂ ρ) :
    tr₁ ≠ [] ∧ tr₂ ≠ [] := by
  cases h with
  | init => exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
  | mutatorStep =>
    refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩
    exact List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) _
  | gcLeft =>
    refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩
    exact List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) _

private theorem list_getLast_of_eq_append {α : Type _} {l p : List α} {x : α}
    (hl : l ≠ []) (h : l = p ++ [x]) : l.getLast hl = x := by
  subst h; simp [List.getLast_append_of_ne_nil]

theorem AsyncGCIsoTraceFollowsSched.last_iso {TG : TypeGraph} {oracle : CallOracle}
    {em₁ em₂ : Bool} {fn : CoreFunction}
    {rightSched : Nat → List (Bool × SurvivorOperator TG)}
    {tr₁ tr₂ : List ExecState} {ρ : ObjRenaming}
    (h : AsyncGCIsoTraceFollowsSched TG oracle em₁ em₂ fn rightSched tr₁ tr₂ ρ) :
    ExecReachObsIsoFn TG fn ρ (tr₁.getLast h.nonempty.1) (tr₂.getLast h.nonempty.2) := by
  cases h with
  | @init st₁₀ st₂₀ st₂_end seg _ _ hblock hend_iso =>
    obtain ⟨pref, hpref⟩ := hblock.append_last
    have hlast2 : (st₂₀ :: seg).getLast (List.cons_ne_nil _ _) = st₂_end :=
      list_getLast_of_eq_append (List.cons_ne_nil _ _) hpref
    change ExecReachObsIsoFn TG fn ρ st₁₀ ((st₂₀ :: seg).getLast (List.cons_ne_nil _ _))
    rw [hlast2]; exact hend_iso
  | @mutatorStep pref₁ pref₂ seg st₁ st₁' st₂ st₂' st₂_end _ _ _ _ _ _ hblock hend_iso =>
    obtain ⟨pref, hpref⟩ := hblock.append_last
    have hrew : pref₂ ++ [st₂, st₂'] ++ seg = (pref₂ ++ [st₂] ++ pref) ++ [st₂_end] := by
      have : [st₂, st₂'] ++ seg = st₂ :: (st₂' :: seg) := rfl
      rw [List.append_assoc, this, hpref]
      simp [List.append_assoc]
    have hne1 : pref₁ ++ [st₁, st₁'] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hne2 : pref₂ ++ [st₂, st₂'] ++ seg ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) _
    have hlast1 : (pref₁ ++ [st₁, st₁']).getLast hne1 = st₁' := by
      simp [List.getLast_append_of_ne_nil]
    have hlast2 : (pref₂ ++ [st₂, st₂'] ++ seg).getLast hne2 = st₂_end :=
      list_getLast_of_eq_append hne2 hrew
    change ExecReachObsIsoFn TG fn ρ ((pref₁ ++ [st₁, st₁']).getLast hne1) ((pref₂ ++ [st₂, st₂'] ++ seg).getLast hne2)
    rw [hlast1, hlast2]; exact hend_iso
  | @gcLeft pref₁ pref₂ seg st₁ st₁' st₂ st₂_end _ _ _ _ hblock hend_iso =>
    obtain ⟨pref, hpref⟩ := hblock.append_last
    have hrew : pref₂ ++ [st₂] ++ seg = (pref₂ ++ pref) ++ [st₂_end] := by
      have : [st₂] ++ seg = st₂ :: seg := rfl
      rw [List.append_assoc, this, hpref, List.append_assoc]
    have hne1 : pref₁ ++ [st₁, st₁'] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hne2 : pref₂ ++ [st₂] ++ seg ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) _
    have hlast1 : (pref₁ ++ [st₁, st₁']).getLast hne1 = st₁' := by
      simp [List.getLast_append_of_ne_nil]
    have hlast2 : (pref₂ ++ [st₂] ++ seg).getLast hne2 = st₂_end :=
      list_getLast_of_eq_append hne2 hrew
    change ExecReachObsIsoFn TG fn ρ ((pref₁ ++ [st₁, st₁']).getLast hne1) ((pref₂ ++ [st₂] ++ seg).getLast hne2)
    rw [hlast1, hlast2]; exact hend_iso

private theorem rightGCBlock_to_asyncGCIsoTraceBi {TG : TypeGraph} {oracle : CallOracle}
    {em₁ em₂ : Bool} {fn : CoreFunction} :
    ∀ {st₂ st₂_end : ExecState} {sched : List (Bool × SurvivorOperator TG)} {seg : List ExecState}
      {pref₁ pref₂ : List ExecState} {st₁ : ExecState} {ρ : ObjRenaming},
      RightGCBlock TG oracle em₂ fn st₂ sched seg st₂_end →
      WF TG st₂.heap →
      ExecReachObsIsoFn TG fn ρ st₁ st₂ →
      AsyncGCIsoTraceBi TG oracle em₁ em₂ fn (pref₁ ++ [st₁]) (pref₂ ++ [st₂]) ρ →
      AsyncGCIsoTraceBi TG oracle em₁ em₂ fn (pref₁ ++ [st₁]) (pref₂ ++ [st₂] ++ seg) ρ := by
  intro st₂ st₂_end sched seg pref₁ pref₂ st₁ ρ hblock
  induction hblock generalizing pref₂ with
  | nil st₂ => intro _ _ hb; simpa using hb
  | halted _ => intro _ _ hb; simpa using hb
  | @step st₂ st₂_mid st₂_end isMajor U rest seg hret hmid hrest ih =>
    intro hwf₂ hiso hb
    let hgc : GCStep TG oracle em₂ fn st₂ st₂_mid := by
      cases isMajor with
      | true => simpa [hmid] using GCStep.majorGC (TG := TG) (oracle := oracle) (elideMode := em₂) (fn := fn) U hret
      | false => simpa [hmid] using GCStep.minorGC (TG := TG) (oracle := oracle) (elideMode := em₂) (fn := fn) U hret
    obtain ⟨hiso', hwf₂', _⟩ := theorem_2B_async_gc_iso_stutter_right_bi hwf₂ hiso hgc
    have hb1 : AsyncGCIsoTraceBi TG oracle em₁ em₂ fn (pref₁ ++ [st₁]) ((pref₂ ++ [st₂]) ++ [st₂_mid]) ρ := by
      simpa [List.append_assoc] using AsyncGCIsoTraceBi.gcRight hb hgc hiso'
    have hres := ih hwf₂' hiso' hb1
    simpa [List.append_assoc] using hres

/-- Constructive execution of `RightGCBlock`: extends `CoreTrace` and preserves `WF`, `ExecObjBoundedFn`,
    `ExecReachObsIsoFn`, and `head?` while producing an explicit `RightGCBlock` proof witness! -/
private theorem exec_rightGCBlock_fn {TG : TypeGraph} {oracle : CallOracle} {em₂ : Bool}
    {fn : CoreFunction} :
    ∀ (sched : List (Bool × SurvivorOperator TG))
      {pref₂ : List ExecState} {st₁ st₂ : ExecState} {ρ : ObjRenaming},
      CoreTrace TG oracle em₂ fn (pref₂ ++ [st₂]) →
      WF TG st₂.heap →
      ExecObjBoundedFn fn st₂ →
      ExecReachObsIsoFn TG fn ρ st₁ st₂ →
      ∃ seg st₂_end pref_ext,
        st₂ :: seg = pref_ext ++ [st₂_end] ∧
        RightGCBlock TG oracle em₂ fn st₂ sched seg st₂_end ∧
        CoreTrace TG oracle em₂ fn ((pref₂ ++ pref_ext) ++ [st₂_end]) ∧
        WF TG st₂_end.heap ∧
        ExecObjBoundedFn fn st₂_end ∧
        ExecReachObsIsoFn TG fn ρ st₁ st₂_end := by
  intro sched
  induction sched with
  | nil =>
    intro pref₂ st₁ st₂ ρ ht₂ hwf₂ hb₂ hiso
    exact ⟨[], st₂, [], rfl, RightGCBlock.nil st₂, by simpa using ht₂, hwf₂, hb₂, hiso⟩
  | cons item rest ih =>
    intro pref₂ st₁ st₂ ρ ht₂ hwf₂ hb₂ hiso
    rcases item with ⟨isMajor, U⟩
    by_cases hret : st₂.returned = none
    · let st₂_mid : ExecState :=
        { st₂ with heap := if isMajor then (majorGC TG U st₂.heap).1 else (minorGC TG U st₂.heap).1 }
      let hgc : GCStep TG oracle em₂ fn st₂ st₂_mid := by
        cases isMajor with
        | true => simpa [st₂_mid] using GCStep.majorGC (TG := TG) (oracle := oracle) (elideMode := em₂) (fn := fn) U hret
        | false => simpa [st₂_mid] using GCStep.minorGC (TG := TG) (oracle := oracle) (elideMode := em₂) (fn := fn) U hret
      obtain ⟨hiso_mid, hwf_mid, hb_mid_fn⟩ := theorem_2B_async_gc_iso_stutter_right_bi hwf₂ hiso hgc
      have ht₂_mid : CoreTrace TG oracle em₂ fn ((pref₂ ++ [st₂]) ++ [st₂_mid]) := by
        simpa [List.append_assoc] using CoreTrace.snoc ht₂ hgc.toCoreStep
      obtain ⟨seg_rest, st₂_end, pref_rest, hshape, hblk_rest, ht_end, hwf_end, hb_end, hiso_end⟩ :=
        ih ht₂_mid hwf_mid (hb_mid_fn hb₂) hiso_mid
      refine ⟨st₂_mid :: seg_rest, st₂_end, st₂ :: pref_rest, by simp [hshape],
        RightGCBlock.step hret rfl hblk_rest, ?_, hwf_end, hb_end, hiso_end⟩
      simpa [List.append_assoc] using ht_end
    · exact ⟨[], st₂, [], rfl, RightGCBlock.halted hret, by simpa using ht₂, hwf₂, hb₂, hiso⟩

/-- **Mutator-Step-Indexed Schedule-Following Relation (`AsyncGCIsoTraceFollowsMutatorSched`)**:
    Alternative schedule indexing by left **mutator** step count `m`:
    - `mutSched 0` executes before left mutator step `0`;
    - after the `m`-th left mutator step (incrementing `m ↦ m + 1`), `mutSched (m + 1)` executes
      via `RightGCBlock` on the right;
    - left GC steps leave `m` unchanged and execute no extra right GC steps (`[]`). -/
inductive AsyncGCIsoTraceFollowsMutatorSched (TG : TypeGraph) (oracle : CallOracle)
    (em₁ em₂ : Bool) (fn : CoreFunction)
    (mutSched : Nat → List (Bool × SurvivorOperator TG)) :
    List ExecState → List ExecState → Nat → ObjRenaming → Prop where
  | init {st₁₀ st₂₀ st₂_end : ExecState} {seg : List ExecState} {ρ : ObjRenaming}
      (hinit_iso : ExecReachObsIsoFn TG fn ρ st₁₀ st₂₀)
      (hblock : RightGCBlock TG oracle em₂ fn st₂₀ (mutSched 0) seg st₂_end)
      (hend_iso : ExecReachObsIsoFn TG fn ρ st₁₀ st₂_end) :
      AsyncGCIsoTraceFollowsMutatorSched TG oracle em₁ em₂ fn mutSched [st₁₀] (st₂₀ :: seg) 0 ρ
  | mutatorStep {pref₁ pref₂ seg : List ExecState} {st₁ st₁' st₂ st₂' st₂_end : ExecState}
      {m : Nat} {ρ ρ' : ObjRenaming}
      (hprev : AsyncGCIsoTraceFollowsMutatorSched TG oracle em₁ em₂ fn mutSched
        (pref₁ ++ [st₁]) (pref₂ ++ [st₂]) m ρ)
      (hstep₁ : StrongSafeCoreStep TG oracle em₁ fn st₁ st₁')
      (hstep₂ : StrongSafeCoreStep TG oracle em₂ fn st₂ st₂')
      (hmid_iso : ExecReachObsIsoFn TG fn ρ' st₁' st₂')
      (hblock : RightGCBlock TG oracle em₂ fn st₂' (mutSched (m + 1)) seg st₂_end)
      (hend_iso : ExecReachObsIsoFn TG fn ρ' st₁' st₂_end) :
      AsyncGCIsoTraceFollowsMutatorSched TG oracle em₁ em₂ fn mutSched
        (pref₁ ++ [st₁, st₁']) (pref₂ ++ [st₂, st₂'] ++ seg) (m + 1) ρ'
  | gcLeft {pref₁ pref₂ : List ExecState} {st₁ st₁' st₂ : ExecState} {m : Nat} {ρ : ObjRenaming}
      (hprev : AsyncGCIsoTraceFollowsMutatorSched TG oracle em₁ em₂ fn mutSched
        (pref₁ ++ [st₁]) (pref₂ ++ [st₂]) m ρ)
      (hgc₁ : GCStep TG oracle em₁ fn st₁ st₁')
      (hend_iso : ExecReachObsIsoFn TG fn ρ st₁' st₂) :
      AsyncGCIsoTraceFollowsMutatorSched TG oracle em₁ em₂ fn mutSched
        (pref₁ ++ [st₁, st₁']) (pref₂ ++ [st₂]) m ρ

theorem AsyncGCIsoTraceFollowsMutatorSched.nonempty {TG : TypeGraph} {oracle : CallOracle}
    {em₁ em₂ : Bool} {fn : CoreFunction}
    {mutSched : Nat → List (Bool × SurvivorOperator TG)}
    {tr₁ tr₂ : List ExecState} {m : Nat} {ρ : ObjRenaming}
    (h : AsyncGCIsoTraceFollowsMutatorSched TG oracle em₁ em₂ fn mutSched tr₁ tr₂ m ρ) :
    tr₁ ≠ [] ∧ tr₂ ≠ [] := by
  cases h with
  | init => exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
  | mutatorStep =>
    refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩
    exact List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) _
  | gcLeft =>
    exact ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
           List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)⟩

theorem AsyncGCIsoTraceFollowsMutatorSched.last_iso {TG : TypeGraph} {oracle : CallOracle}
    {em₁ em₂ : Bool} {fn : CoreFunction}
    {mutSched : Nat → List (Bool × SurvivorOperator TG)}
    {tr₁ tr₂ : List ExecState} {m : Nat} {ρ : ObjRenaming}
    (h : AsyncGCIsoTraceFollowsMutatorSched TG oracle em₁ em₂ fn mutSched tr₁ tr₂ m ρ) :
    ExecReachObsIsoFn TG fn ρ (tr₁.getLast h.nonempty.1) (tr₂.getLast h.nonempty.2) := by
  cases h with
  | @init st₁₀ st₂₀ st₂_end seg _ _ hblock hend_iso =>
    obtain ⟨pref, hpref⟩ := hblock.append_last
    have hlast2 : (st₂₀ :: seg).getLast (List.cons_ne_nil _ _) = st₂_end :=
      list_getLast_of_eq_append (List.cons_ne_nil _ _) hpref
    change ExecReachObsIsoFn TG fn ρ st₁₀ ((st₂₀ :: seg).getLast (List.cons_ne_nil _ _))
    rw [hlast2]; exact hend_iso
  | @mutatorStep pref₁ pref₂ seg st₁ st₁' st₂ st₂' st₂_end _ _ _ _ _ _ _ hblock hend_iso =>
    obtain ⟨pref, hpref⟩ := hblock.append_last
    have hrew : pref₂ ++ [st₂, st₂'] ++ seg = (pref₂ ++ [st₂] ++ pref) ++ [st₂_end] := by
      have : [st₂, st₂'] ++ seg = st₂ :: (st₂' :: seg) := rfl
      rw [List.append_assoc, this, hpref]
      simp [List.append_assoc]
    have hne1 : pref₁ ++ [st₁, st₁'] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hne2 : pref₂ ++ [st₂, st₂'] ++ seg ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) _
    have hlast1 : (pref₁ ++ [st₁, st₁']).getLast hne1 = st₁' := by
      simp [List.getLast_append_of_ne_nil]
    have hlast2 : (pref₂ ++ [st₂, st₂'] ++ seg).getLast hne2 = st₂_end :=
      list_getLast_of_eq_append hne2 hrew
    change ExecReachObsIsoFn TG fn ρ ((pref₁ ++ [st₁, st₁']).getLast hne1) ((pref₂ ++ [st₂, st₂'] ++ seg).getLast hne2)
    rw [hlast1, hlast2]; exact hend_iso
  | gcLeft _ _ hend_iso =>
    simpa [List.getLast_append_of_ne_nil] using hend_iso

/-! ### 12.4 Syntactic Strong-Fragment Predicate & Checked-Trace Lifting (`CoreStep` → `StrongSafeCoreStep ∨ GCStep`) -/

/-- Decidable syntactic check that an instruction contains no weak-reference operations. -/
def CoreOp.isStrongFragment : CoreOp → Bool
  | .weakDowngrade _ | .weakUpgrade _ | .weakRelease _ => false
  | _ => true

/-- Decidable syntactic check that a `CoreFunction` lies in the strong fragment (zero `Weak*` ops). -/
def IsStrongFragmentFn (fn : CoreFunction) : Bool :=
  fn.blocks.all fun blk => blk.insts.all fun inst => inst.op.isStrongFragment

private theorem isStrongFragmentFn_inst {fn : CoreFunction} (h : IsStrongFragmentFn fn = true)
    {b : BlockId} {blk : Block} {i : Nat} {inst : Inst}
    (hblk : fn.blocks[b]? = some blk) (hinst : blk.insts[i]? = some inst) :
    inst.op.isStrongFragment = true := by
  unfold IsStrongFragmentFn at h
  have hblk_mem : blk ∈ fn.blocks := List.mem_of_getElem? hblk
  have hinst_mem : inst ∈ blk.insts := List.mem_of_getElem? hinst
  exact (List.all_eq_true.mp (List.all_eq_true.mp h blk hblk_mem)) inst hinst_mem

/-- Every step of a `CoreTrace` executing a checked strong-fragment function (`checkFunction = true`
    and `IsStrongFragmentFn = true`) is AUTOMATICALLY either a `StrongSafeCoreStep` or a `GCStep`! -/
theorem checked_strong_coreStep_to_strongSafe_or_gc {TG : TypeGraph} {FS : FieldSchema TG}
    {oracle : CallOracle} {em : Bool} {fn : CoreFunction}
    (hchk : checkFunction TG FS fn = true)
    (hstrong_fn : IsStrongFragmentFn fn = true)
    (hstrong_slots : StrongSlotsTyped TG FS)
    (horacle : CallOracleSound TG FS oracle)
    (horacle_extra : CallOracleExtra TG FS oracle)
    {tr : List ExecState} (ht : CoreTrace TG oracle em fn tr)
    (hinit : InitFrameInv TG FS fn (tr[0]'(ht.nonempty)))
    {k : Nat} (hk : k + 1 < tr.length) :
    StrongSafeCoreStep TG oracle em fn (tr[k]'(Nat.lt_of_succ_lt hk)) tr[k + 1] ∨
    GCStep TG oracle em fn (tr[k]'(Nat.lt_of_succ_lt hk)) tr[k + 1] := by
  have hk_lt : k < tr.length := Nat.lt_of_succ_lt hk
  have htrace := theorem_1_checker_soundness_trace hchk hstrong_slots horacle horacle_extra ht hinit
  have hinv_prefix : ∀ j (hj : j ≤ k), FrameInv TG FS fn (tr[j]'(Nat.lt_of_le_of_lt hj hk_lt)) :=
    fun j hj => (htrace j (Nat.lt_of_le_of_lt hj hk_lt)).1
  have hinv_k := hinv_prefix k (Nat.le_refl k)
  have hinitB : (tr[0]'(ht.nonempty)).blk = 0 := hinit.pc_entry.1
  have hinitI : (tr[0]'(ht.nonempty)).idx = 0 := hinit.pc_entry.2.1
  have hchk' := hchk
  unfold checkFunction at hchk'
  simp only [Bool.and_eq_true] at hchk'
  have hdom := checkDominators_sound hchk'.1.1.1
  have hreg := checkRegDefs_sound hchk'.1.1.2
  have hty := checkTypingAndSSA_valid hchk'.1.2
  have hr8 := checkR8AndWitnesses_valid hchk'.2
  have hstep := ht.step_at k hk
  generalize tr[k + 1]'hk = st_next at hstep ⊢
  cases hstep with
  | alloc h1 h2 h3 h4 h5 h6 => exact Or.inl (StrongSafeCoreStep.alloc h1 h2 h3 h4 h5 h6)
  | copy h1 h2 h3 h4 h5 h6 => exact Or.inl (StrongSafeCoreStep.copy h1 h2 h3 h4 h5 h6)
  | move h1 h2 h3 h4 h5 h6 => exact Or.inl (StrongSafeCoreStep.move h1 h2 h3 h4 h5 h6)
  | borrow h1 h2 h3 h4 h5 h6 => exact Or.inl (StrongSafeCoreStep.borrow h1 h2 h3 h4 h5 h6)
  | @retain blk inst src v hret hblk hinst hop heval =>
    left
    obtain ⟨_, linCur, _, _, _, hlinCur, _, huses⟩ := step_inst_r8_extract hr8 hinv_k hblk hinst
    have huse : checkR8UseOp fn linCur src = true := huses src (by rw [hop]; exact List.mem_cons_self ..)
    have hdom_op : ∀ r, src = .reg r → RegDomLoc fn r ⟨(tr[k]'hk_lt).blk, (tr[k]'hk_lt).idx⟩ := fun r hr =>
      operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst src (by rw [hop]; exact List.mem_cons_self ..))
    refine StrongSafeCoreStep.retain hret hblk hinst hop heval (fun o ho => ?_)
    have ⟨hroot, hlive⟩ := checkR8UseOp_implies_root_pos hdom hreg hty horacle ht hinitB hinitI hk_lt
      hinv_prefix hlinCur hdom_op huse (ho ▸ heval)
    exact ⟨hlive, o, hroot, Reach.refl o⟩
  | @release blk inst src v hret hblk hinst hop heval =>
    left
    obtain ⟨_, linCur, _, _, _, hlinCur, _, huses⟩ := step_inst_r8_extract hr8 hinv_k hblk hinst
    have huse : checkR8UseOp fn linCur src = true := huses src (by rw [hop]; exact List.mem_cons_self ..)
    have hdom_op : ∀ r, src = .reg r → RegDomLoc fn r ⟨(tr[k]'hk_lt).blk, (tr[k]'hk_lt).idx⟩ := fun r hr =>
      operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst src (by rw [hop]; exact List.mem_cons_self ..))
    refine StrongSafeCoreStep.release hret hblk hinst hop heval (fun o ho => ?_)
    exact (checkR8UseOp_implies_root_pos hdom hreg hty horacle ht hinitB hinitI hk_lt
      hinv_prefix hlinCur hdom_op huse (ho ▸ heval)).1
  | @fieldStorePtr blk inst recv val slot mode ann u yv hret hblk hinst hop hrecv hval =>
    left
    obtain ⟨_, linCur, _, _, _, hlinCur, _, huses⟩ := step_inst_r8_extract hr8 hinv_k hblk hinst
    have huse_recv : checkR8UseOp fn linCur recv = true := huses recv (by rw [hop]; exact List.mem_cons_self ..)
    have huse_val : checkR8UseOp fn linCur val = true := huses val (by rw [hop]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hrecv_dom : ∀ r, recv = .reg r → RegDomLoc fn r ⟨(tr[k]'hk_lt).blk, (tr[k]'hk_lt).idx⟩ := fun r hr =>
      operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst recv (by rw [hop]; exact List.mem_cons_self ..))
    have hval_dom : ∀ r, val = .reg r → RegDomLoc fn r ⟨(tr[k]'hk_lt).blk, (tr[k]'hk_lt).idx⟩ := fun r hr =>
      operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst val (by rw [hop]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ⟨hu_root, hu_live⟩ := checkR8UseOp_implies_root_pos hdom hreg hty horacle ht hinitB hinitI hk_lt
      hinv_prefix hlinCur hrecv_dom huse_recv hrecv
    have hu_reach : SafeState.Reach_heap TG (tr[k]'hk_lt).heap u := ⟨hu_live, u, hu_root, Reach.refl u⟩
    have hyv_root_live : ∀ v, yv = .ptr v → (tr[k]'hk_lt).heap.roots v ≥ 1 ∧ v ∈ (tr[k]'hk_lt).heap.liveIds := fun v hv =>
      checkR8UseOp_implies_root_pos hdom hreg hty horacle ht hinitB hinitI hk_lt
        hinv_prefix hlinCur hval_dom huse_val (hv ▸ hval)
    have hty_fs := hty.inst_ty_ok _ blk _ inst hblk hinst
    rw [hop] at hty_fs; dsimp only at hty_fs
    obtain ⟨_, T_rx, T_slot, hrx_ty, hslot_ty, hval_sub⟩ := hty_fs
    have hu_dyn : ValHasDynTy TG (tr[k]'hk_lt).heap (.ptr u) (.nominal T_rx) :=
      hrx_ty ▸ evalOperand_ty_live hinv_k (fun r hr => (hrecv_dom r hr).1) hrecv
        (fun _ h => by cases h; exact hu_live) (fun _ h => by cases h)
    obtain ⟨ru, hru, hsub_u⟩ := hu_dyn
    have hslot_ru : FS.slotTy ru.ty slot = some T_slot := FS.slotTy_inherit ru.ty T_rx slot T_slot hsub_u hslot_ty
    have hslot_mem : slot ∈ TG.strongSlots ru.ty := (FS.slotTy_dom ru.ty slot).mp (by simp [hslot_ru])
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
    have hyv_dyn : ValHasDynTy TG (tr[k]'hk_lt).heap yv (fn.opTy val) :=
      evalOperand_ty_live hinv_k (fun r hr => (hval_dom r hr).1) hval
        (fun v hv => (hyv_root_live v hv).2) (fun cb hcb => absurd hcb (hyv_not_weak cb))
    have hyv_static : ValHasStaticTy TG (tr[k]'hk_lt).heap (tr[k]'hk_lt).weakTys yv (fn.opTy val) := by
      cases yv with
      | scalar _ => cases hvt : fn.opTy val <;> rw [hvt] at hyv_dyn <;> exact hyv_dyn
      | null => cases hvt : fn.opTy val <;> rw [hvt] at hyv_dyn <;> exact hyv_dyn
      | ptr o => cases hvt : fn.opTy val <;> rw [hvt] at hyv_dyn <;> exact hyv_dyn
      | weak cb => exact absurd rfl (hyv_not_weak cb)
    have hcompat : StoreTypeCompat TG (tr[k]'hk_lt).heap u yv.toHeapVal :=
      fieldSchema_storeTypeCompat FS rfl ⟨ru, hru, hsub_u⟩ hslot_ty hyv_static hval_sub
    have hcopy_safe : mode = .copy → ∀ v, yv.toHeapVal = Val.ptr v → SafeState.Reach_heap TG (tr[k]'hk_lt).heap v := by
      intro _ v hv
      cases yv with
      | ptr v' =>
        simp only [CoreVal.toHeapVal, Val.ptr.injEq] at hv; subst hv
        have ⟨hrv, hlv⟩ := hyv_root_live v' rfl
        exact ⟨hlv, v', hrv, Reach.refl v'⟩
      | null | scalar _ | weak _ => simp [CoreVal.toHeapVal] at hv
    have hmove_safe : mode = .move → ∀ v, yv.toHeapVal = Val.ptr v → (tr[k]'hk_lt).heap.roots v ≥ 1 := by
      intro _ v hv
      cases yv with
      | ptr v' =>
        simp only [CoreVal.toHeapVal, Val.ptr.injEq] at hv; subst hv
        exact (hyv_root_live v' rfl).1
      | null | scalar _ | weak _ => simp [CoreVal.toHeapVal] at hv
    exact StrongSafeCoreStep.fieldStorePtr hret hblk hinst hop hrecv hval hu_reach hru hslot_mem hcompat hcopy_safe hmove_safe
  | @fieldStoreNull blk inst recv val slot mode ann yv hret hblk hinst hop hrecv hval =>
    left
    obtain ⟨_, linCur, _, _, _, hlinCur, _, huses⟩ := step_inst_r8_extract hr8 hinv_k hblk hinst
    have huse_val : checkR8UseOp fn linCur val = true := huses val (by rw [hop]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hval_dom : ∀ r, val = .reg r → RegDomLoc fn r ⟨(tr[k]'hk_lt).blk, (tr[k]'hk_lt).idx⟩ := fun r hr =>
      operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst val (by rw [hop]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    refine StrongSafeCoreStep.fieldStoreNull hret hblk hinst hop hrecv hval (fun _ v hv => ?_)
    cases yv with
    | ptr v' =>
      simp only [CoreVal.toHeapVal, Val.ptr.injEq] at hv; subst hv
      exact (checkR8UseOp_implies_root_pos hdom hreg hty horacle ht hinitB hinitI hk_lt
        hinv_prefix hlinCur hval_dom huse_val hval).1
    | null | scalar _ | weak _ => simp [CoreVal.toHeapVal] at hv
  | @fieldLoadPtr blk inst dst recv slot u ru hv hret hblk hinst hop hdst hrecv hu hsl =>
    left
    obtain ⟨_, linCur, _, _, _, hlinCur, _, huses⟩ := step_inst_r8_extract hr8 hinv_k hblk hinst
    have huse_recv : checkR8UseOp fn linCur recv = true := huses recv (by rw [hop]; exact List.mem_cons_self ..)
    have hrecv_dom : ∀ r, recv = .reg r → RegDomLoc fn r ⟨(tr[k]'hk_lt).blk, (tr[k]'hk_lt).idx⟩ := fun r hr =>
      operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst recv (by rw [hop]; exact List.mem_cons_self ..))
    have ⟨hu_root, hu_live⟩ := checkR8UseOp_implies_root_pos hdom hreg hty horacle ht hinitB hinitI hk_lt
      hinv_prefix hlinCur hrecv_dom huse_recv hrecv
    exact StrongSafeCoreStep.fieldLoadPtr hret hblk hinst hop hdst hrecv hu hsl ⟨hu_live, u, hu_root, Reach.refl u⟩
  | fieldLoadNull h1 h2 h3 h4 h5 h6 => exact Or.inl (StrongSafeCoreStep.fieldLoadNull h1 h2 h3 h4 h5 h6)
  | @clearSlotPtr blk inst recv slot u hret hblk hinst hop hrecv =>
    left
    obtain ⟨_, linCur, _, _, _, hlinCur, _, huses⟩ := step_inst_r8_extract hr8 hinv_k hblk hinst
    have huse_recv : checkR8UseOp fn linCur recv = true := huses recv (by rw [hop]; exact List.mem_cons_self ..)
    have hrecv_dom : ∀ r, recv = .reg r → RegDomLoc fn r ⟨(tr[k]'hk_lt).blk, (tr[k]'hk_lt).idx⟩ := fun r hr =>
      operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst recv (by rw [hop]; exact List.mem_cons_self ..))
    have ⟨hu_root, hu_live⟩ := checkR8UseOp_implies_root_pos hdom hreg hty horacle ht hinitB hinitI hk_lt
      hinv_prefix hlinCur hrecv_dom huse_recv hrecv
    have hty_cs := hty.inst_ty_ok _ blk _ inst hblk hinst
    rw [hop] at hty_cs; dsimp only at hty_cs
    obtain ⟨_, T_rx, T_slot, hrx_ty, hslot_ty⟩ := hty_cs
    have hu_dyn : ValHasDynTy TG (tr[k]'hk_lt).heap (.ptr u) (.nominal T_rx) :=
      hrx_ty ▸ evalOperand_ty_live hinv_k (fun r hr => (hrecv_dom r hr).1) hrecv
        (fun _ h => by cases h; exact hu_live) (fun _ h => by cases h)
    obtain ⟨ru, hru, hsub_u⟩ := hu_dyn
    have hslot_ru : FS.slotTy ru.ty slot = some T_slot := FS.slotTy_inherit ru.ty T_rx slot T_slot hsub_u hslot_ty
    have hslot_mem : slot ∈ TG.strongSlots ru.ty := (FS.slotTy_dom ru.ty slot).mp (by simp [hslot_ru])
    exact StrongSafeCoreStep.clearSlotPtr hret hblk hinst hop hrecv ⟨hu_live, u, hu_root, Reach.refl u⟩ hru hslot_mem
  | clearSlotNull h1 h2 h3 h4 h5 => exact Or.inl (StrongSafeCoreStep.clearSlotNull h1 h2 h3 h4 h5)
  | weakDowngradePtr _ hblk hinst hop _ _ _ _ _ =>
    have hs := isStrongFragmentFn_inst hstrong_fn hblk hinst
    rw [hop] at hs; simp [CoreOp.isStrongFragment] at hs
  | weakUpgrade _ hblk hinst hop _ _ =>
    have hs := isStrongFragmentFn_inst hstrong_fn hblk hinst
    rw [hop] at hs; simp [CoreOp.isStrongFragment] at hs
  | weakRelease _ hblk hinst hop _ =>
    have hs := isStrongFragmentFn_inst hstrong_fn hblk hinst
    rw [hop] at hs; simp [CoreOp.isStrongFragment] at hs
  | scalarOp h1 h2 h3 h4 h5 h6 h7 => exact Or.inl (StrongSafeCoreStep.scalarOp h1 h2 h3 h4 h5 h6 h7)
  | zeroInit h1 h2 h3 h4 h5 => exact Or.inl (StrongSafeCoreStep.zeroInit h1 h2 h3 h4 h5)
  | @call blk inst fid args abi argVals heap' rv wT' nO' nW' hret hblk hinst hop hargsLen hargsEval hcall =>
    left
    obtain ⟨_, linCur, _, _, _, hlinCur, _, huses⟩ := step_inst_r8_extract hr8 hinv_k hblk hinst
    have hargsReach : ∀ arg ∈ argVals, ∀ o, arg = .ptr o → SafeState.Reach_heap TG (tr[k]'hk_lt).heap o := by
      intro arg hmem o ho; subst ho
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
      have hi_args : i < args.length := hargsLen ▸ hi
      have hev := hargsEval i hi_args
      rw [List.getElem?_eq_getElem hi, hget] at hev
      cases ha : args[i]? with
      | none => rw [ha] at hev; cases hev
      | some a =>
        rw [ha] at hev; simp only [Option.bind_some] at hev
        have ha_mem : a ∈ CoreFunction.instOperands inst.op := by rw [hop]; exact List.mem_of_getElem? ha
        have huse_a : checkR8UseOp fn linCur a = true := huses a ha_mem
        have ha_dom : ∀ r, a = .reg r → RegDomLoc fn r ⟨(tr[k]'hk_lt).blk, (tr[k]'hk_lt).idx⟩ := fun r hr =>
          operandDominatesInst_to_regDomLoc (hr ▸ hty.inst_ops_dom _ blk _ inst hblk hinst a ha_mem)
        have ⟨hroot, hlive⟩ := checkR8UseOp_implies_root_pos hdom hreg hty horacle ht hinitB hinitI hk_lt
          hinv_prefix hlinCur ha_dom huse_a hev
        exact ⟨hlive, o, hroot, Reach.refl o⟩
    exact StrongSafeCoreStep.call hret hblk hinst hop hargsLen hargsEval hargsReach hcall
  | jump h1 h2 h3 h4 h5 h6 => exact Or.inl (StrongSafeCoreStep.jump h1 h2 h3 h4 h5 h6)
  | condBranch h1 h2 h3 h4 h5 h6 h7 => exact Or.inl (StrongSafeCoreStep.condBranch h1 h2 h3 h4 h5 h6 h7)
  | ret h1 h2 h3 h4 h5 => exact Or.inl (StrongSafeCoreStep.ret h1 h2 h3 h4 h5)
  | minorGC U hret => exact Or.inr (GCStep.minorGC U hret)
  | majorGC U hret => exact Or.inr (GCStep.majorGC U hret)

/-! ### 12.5 Top-Level `hwf_step2`-Free Bidirectional Schedule-Following Theorems (Theorem 11 Closure!) -/

/-- **Headline Theorem 11 (Zero-`hwf_step2`, Schedule-Bound, Bidirectional Strong-Fragment Async GC Bisimulation)**:
    For ANY Core-IR function `fn` accepted by `checkFunction TG FS fn = true` in the strong fragment
    (`IsStrongFragmentFn fn = true`), under `StrongSlotsTyped`, `CallOracleSound`, `CallOracleExtra`,
    `CallOracleIsoSound`, and entry-state `InitFrameInv` on both `st₁₀` and `st₂₀` with
    `ExecReachObsIsoFn TG fn ρ₀ st₁₀ st₂₀`, for **ANY** `em₁ em₂ : Bool` (covering BOTH
    `checked → forced` AND `forced → checked`), **ANY** left trace `tr₁` with arbitrary left-side
    `MinorGC`/`MajorGC` steps, and **ANY** independent right-side schedule
    `rightSched : Nat → List (Bool × SurvivorOperator TG)`:
    1. There exist a right `CoreTrace TG oracle em₂ fn tr₂` starting at `st₂₀` and final bijection `ρ_final`;
    2. `tr₂` **explicitly follows `rightSched`** (`AsyncGCIsoTraceFollowsSched ... rightSched tr₁ tr₂ ρ_final`,
       and therefore `FollowsRightSchedule ... rightSched tr₁ tr₂` and `AsyncGCIsoTraceBi ... tr₁ tr₂ ρ_final`);
    3. EVERY state `tr₂[k]` satisfies full `FrameInv TG FS fn tr₂[k]`, `WF TG tr₂[k].heap`, and
       `ExecObjBoundedFn fn tr₂[k]` (discharged via `theorem_1_checker_soundness_trace` — ZERO `hwf_step2`!);
    4. Final states satisfy `ExecReachObsIsoFn TG fn ρ_final last₁ last₂` and identical concrete scalar
       and null return outcomes! -/
theorem theorem_2B_checked_async_gc_obs_iso_sched_bi
    {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle}
    {em₁ em₂ : Bool} {fn : CoreFunction}
    (hchk : checkFunction TG FS fn = true)
    (hstrong_fn : IsStrongFragmentFn fn = true)
    (hstrong_slots : StrongSlotsTyped TG FS)
    (horacle : CallOracleSound TG FS oracle)
    (horacle_extra : CallOracleExtra TG FS oracle)
    (horacle_iso : CallOracleIsoSound TG oracle)
    {tr₁ : List ExecState} {st₂₀ : ExecState} {ρ₀ : ObjRenaming}
    (ht₁ : CoreTrace TG oracle em₁ fn tr₁)
    (hinit₁ : InitFrameInv TG FS fn (tr₁[0]'(ht₁.nonempty)))
    (hinit₂ : InitFrameInv TG FS fn st₂₀)
    (hinit_iso : ExecReachObsIsoFn TG fn ρ₀ (tr₁[0]'(ht₁.nonempty)) st₂₀) :
    ∀ (rightSched : Nat → List (Bool × SurvivorOperator TG)),
      ∃ tr₂ ρ_final,
        CoreTrace TG oracle em₂ fn tr₂ ∧
        tr₂.head? = some st₂₀ ∧
        AsyncGCIsoTraceFollowsSched TG oracle em₁ em₂ fn rightSched tr₁ tr₂ ρ_final ∧
        FollowsRightSchedule TG oracle em₁ em₂ fn rightSched tr₁ tr₂ ∧
        AsyncGCIsoTraceBi TG oracle em₁ em₂ fn tr₁ tr₂ ρ_final ∧
        (∀ k (hk : k < tr₂.length),
          FrameInv TG FS fn tr₂[k] ∧ WF TG tr₂[k].heap ∧ ExecObjBoundedFn fn tr₂[k]) ∧
        ∃ (hne₁ : tr₁ ≠ []) (hne₂ : tr₂ ≠ []),
          ExecReachObsIsoFn TG fn ρ_final (tr₁.getLast hne₁) (tr₂.getLast hne₂) ∧
          (∀ n : Int, (tr₁.getLast hne₁).returned = some (.scalar n) ↔
            (tr₂.getLast hne₂).returned = some (.scalar n)) ∧
          ((tr₁.getLast hne₁).returned = some .null ↔
            (tr₂.getLast hne₂).returned = some .null) := by
  intro rightSched
  have hchk' := hchk
  unfold checkFunction at hchk'
  simp only [Bool.and_eq_true] at hchk'
  have hreg := checkRegDefs_sound hchk'.1.1.2
  have hty := checkTypingAndSSA_valid hchk'.1.2
  have htr2_inv : ∀ {tr₂ : List ExecState} (ht₂ : CoreTrace TG oracle em₂ fn tr₂),
      tr₂.head? = some st₂₀ →
      ∀ k (hk : k < tr₂.length), FrameInv TG FS fn tr₂[k] ∧ WF TG tr₂[k].heap ∧ ExecObjBoundedFn fn tr₂[k] := by
    intro tr₂ ht₂ hhd₂ k hk
    have htr2_0 : tr₂[0]'(ht₂.nonempty) = st₂₀ := by
      have hne := ht₂.nonempty
      cases tr₂ with
      | nil => simp at hne
      | cons a t => simp at hhd₂; exact hhd₂
    have hfi := (theorem_1_checker_soundness_trace hchk hstrong_slots horacle horacle_extra ht₂
      (htr2_0.symm ▸ hinit₂) k hk).1
    exact ⟨hfi, hfi.wf, frameInv_implies_execObjBoundedFn hfi⟩
  suffices haux : ∃ pref₂ st₂ ρ,
      CoreTrace TG oracle em₂ fn (pref₂ ++ [st₂]) ∧
      (pref₂ ++ [st₂]).head? = some st₂₀ ∧
      AsyncGCIsoTraceFollowsSched TG oracle em₁ em₂ fn rightSched tr₁ (pref₂ ++ [st₂]) ρ ∧
      AsyncGCIsoTraceBi TG oracle em₁ em₂ fn tr₁ (pref₂ ++ [st₂]) ρ by
    obtain ⟨pref₂, st₂, ρ, ht₂, hhd₂, hsched, hbi⟩ := haux
    have hlast := hsched.last_iso
    exact ⟨pref₂ ++ [st₂], ρ, ht₂, hhd₂, hsched, ⟨ρ, hsched⟩, hbi, htr2_inv ht₂ hhd₂,
      hsched.nonempty.1, hsched.nonempty.2, hlast,
      fun n => hlast.returned_scalar_iff n, hlast.returned_null_iff⟩
  induction ht₁ with
  | single st₁₀ =>
    have hinv2_0 : FrameInv TG FS fn st₂₀ := initFrameInv_to_frameInv hchk hinit₂
    obtain ⟨seg, st₂_end, pref_ext, hshape, hblk, ht₂', _, _, hiso_end⟩ :=
      exec_rightGCBlock_fn (pref₂ := []) (rightSched 0)
        (CoreTrace.single st₂₀) hinv2_0.wf (frameInv_implies_execObjBoundedFn hinv2_0) hinit_iso
    have hhd : (pref_ext ++ [st₂_end]).head? = some st₂₀ := by rw [← hshape]; rfl
    have hsched : AsyncGCIsoTraceFollowsSched TG oracle em₁ em₂ fn rightSched [st₁₀] (pref_ext ++ [st₂_end]) ρ₀ := by
      rw [← hshape]; exact AsyncGCIsoTraceFollowsSched.init hinit_iso hblk hiso_end
    have hbi : AsyncGCIsoTraceBi TG oracle em₁ em₂ fn [st₁₀] (pref_ext ++ [st₂_end]) ρ₀ := by
      rw [← hshape]
      simpa using rightGCBlock_to_asyncGCIsoTraceBi (pref₁ := []) (pref₂ := []) hblk hinv2_0.wf
        hinit_iso (AsyncGCIsoTraceBi.single hinit_iso)
    exact ⟨pref_ext, st₂_end, ρ₀, by simpa using ht₂', hhd, hsched, hbi⟩
  | @snoc pref₁ st₁ st₁' htr₁ hstep₁_raw ih =>
    have htr1_0_eq : (pref₁ ++ [st₁])[0]'(by simp) = (pref₁ ++ [st₁, st₁'])[0]'(by simp) := by
      cases pref₁ <;> rfl
    have hinit₁_prev : InitFrameInv TG FS fn ((pref₁ ++ [st₁])[0]'(htr₁.nonempty)) := htr1_0_eq.symm ▸ hinit₁
    have hinit_iso_prev : ExecReachObsIsoFn TG fn ρ₀ ((pref₁ ++ [st₁])[0]'(htr₁.nonempty)) st₂₀ :=
      htr1_0_eq.symm ▸ hinit_iso
    obtain ⟨pref₂, st₂, ρ, ht₂, hhd₂, hsched_prev, hbi_prev⟩ := ih hinit₁_prev hinit_iso_prev
    -- Extract `FrameInv`, `WF`, `ExecObjBoundedFn` at `st₁` (from `htr₁`) and `st₂` (from `ht₂`)!
    have hinv1_st : FrameInv TG FS fn st₁ := by
      have h := (theorem_1_checker_soundness_trace hchk hstrong_slots horacle horacle_extra htr₁ hinit₁_prev
        pref₁.length (by simp)).1
      simpa [List.getElem_append_right (Nat.le_refl _)] using h
    have hwf1_st : WF TG st₁.heap := hinv1_st.wf
    have hb1_st : ExecObjBoundedFn fn st₁ := frameInv_implies_execObjBoundedFn hinv1_st
    have h2_last := htr2_inv ht₂ hhd₂ pref₂.length (by simp)
    have hwf2_st : WF TG st₂.heap := by simpa [List.getElem_append_right (Nat.le_refl _)] using h2_last.2.1
    have hb2_st : ExecObjBoundedFn fn st₂ := by simpa [List.getElem_append_right (Nat.le_refl _)] using h2_last.2.2
    have heq_last : ExecReachObsIsoFn TG fn ρ st₁ st₂ := by
      have h := hsched_prev.last_iso
      simpa [List.getLast_append_of_ne_nil] using h
    -- Lift the final left step `st₁ → st₁'` via `checked_strong_coreStep_to_strongSafe_or_gc`!
    have hstep_kind : StrongSafeCoreStep TG oracle em₁ fn st₁ st₁' ∨ GCStep TG oracle em₁ fn st₁ st₁' := by
      have hk : pref₁.length + 1 < (pref₁ ++ [st₁, st₁']).length := by simp
      have h := checked_strong_coreStep_to_strongSafe_or_gc hchk hstrong_fn hstrong_slots horacle horacle_extra
        (CoreTrace.snoc htr₁ hstep₁_raw) hinit₁ hk
      have h1 : (pref₁ ++ [st₁, st₁'])[pref₁.length]'(Nat.lt_of_succ_lt hk) = st₁ := by
        rw [List.getElem_append_right (Nat.le_refl _)]; simp
      have h2 : (pref₁ ++ [st₁, st₁'])[pref₁.length + 1]'hk = st₁' := by
        rw [List.getElem_append_right (by omega)]; simp
      rw [h1, h2] at h; exact h
    rcases hstep_kind with hstrong₁ | hgc₁
    · obtain ⟨st₂', ρ', hstrong₂, hiso_mid⟩ :=
        theorem_2B_strong_iso_step_fn_bi hreg hty horacle_iso hwf1_st hwf2_st hb1_st hb2_st heq_last hstrong₁
      have ht₂' : CoreTrace TG oracle em₂ fn ((pref₂ ++ [st₂]) ++ [st₂']) := by
        simpa [List.append_assoc] using CoreTrace.snoc ht₂ hstrong₂.toCoreStep
      have hhd₂' : ((pref₂ ++ [st₂]) ++ [st₂']).head? = some st₂₀ := by
        rw [List.append_assoc]
        cases pref₂ with
        | nil => simpa using hhd₂
        | cons a t => simpa using hhd₂
      -- Discharge `WF` and `ExecObjBoundedFn` at `st₂'` directly via `theorem_1_checker_soundness_trace` (NO `hwf_step2`!)
      have h2_mid := htr2_inv ht₂' hhd₂' (pref₂ ++ [st₂]).length (by simp)
      have hwf2' : WF TG st₂'.heap := by simpa [List.getElem_append_right (Nat.le_refl _)] using h2_mid.2.1
      have hb2' : ExecObjBoundedFn fn st₂' := by simpa [List.getElem_append_right (Nat.le_refl _)] using h2_mid.2.2
      obtain ⟨seg, st₂_end, pref_ext, hshape, hblk, ht₂_end, _, _, hiso_end⟩ :=
        exec_rightGCBlock_fn (rightSched (pref₁.length + 1)) ht₂' hwf2' hb2' hiso_mid
      have hrew : pref₂ ++ [st₂, st₂'] ++ seg = ((pref₂ ++ [st₂]) ++ pref_ext) ++ [st₂_end] := by
        have : [st₂, st₂'] ++ seg = st₂ :: (st₂' :: seg) := rfl
        rw [List.append_assoc, this, hshape]; simp [List.append_assoc]
      have hhd_end : (((pref₂ ++ [st₂]) ++ pref_ext) ++ [st₂_end]).head? = some st₂₀ := by
        rw [← hrew, List.append_assoc]
        cases pref₂ with
        | nil => simpa using hhd₂
        | cons a t => simpa using hhd₂
      have hsched_new : AsyncGCIsoTraceFollowsSched TG oracle em₁ em₂ fn rightSched
          (pref₁ ++ [st₁, st₁']) (((pref₂ ++ [st₂]) ++ pref_ext) ++ [st₂_end]) ρ' := by
        rw [← hrew]
        exact AsyncGCIsoTraceFollowsSched.mutatorStep hsched_prev hstrong₁ hstrong₂ hiso_mid hblk hiso_end
      have hbi_mid : AsyncGCIsoTraceBi TG oracle em₁ em₂ fn ((pref₁ ++ [st₁]) ++ [st₁']) ((pref₂ ++ [st₂]) ++ [st₂']) ρ' := by
        simpa [List.append_assoc] using AsyncGCIsoTraceBi.mutatorStep hbi_prev hstrong₁ hstrong₂ hiso_mid
      have hbi_new : AsyncGCIsoTraceBi TG oracle em₁ em₂ fn
          (pref₁ ++ [st₁, st₁']) (((pref₂ ++ [st₂]) ++ pref_ext) ++ [st₂_end]) ρ' := by
        rw [← hrew]
        simpa [List.append_assoc] using rightGCBlock_to_asyncGCIsoTraceBi hblk hwf2' hiso_mid hbi_mid
      exact ⟨(pref₂ ++ [st₂]) ++ pref_ext, st₂_end, ρ', ht₂_end, hhd_end, hsched_new, hbi_new⟩
    · obtain ⟨hiso_mid, _, _⟩ := theorem_2B_async_gc_iso_stutter_left_bi hwf1_st heq_last hgc₁
      obtain ⟨seg, st₂_end, pref_ext, hshape, hblk, ht₂_end, _, _, hiso_end⟩ :=
        exec_rightGCBlock_fn (rightSched (pref₁.length + 1)) ht₂ hwf2_st hb2_st hiso_mid
      have hrew : pref₂ ++ [st₂] ++ seg = (pref₂ ++ pref_ext) ++ [st₂_end] := by
        have : [st₂] ++ seg = st₂ :: seg := rfl
        rw [List.append_assoc, this, hshape, List.append_assoc]
      have hhd_end : ((pref₂ ++ pref_ext) ++ [st₂_end]).head? = some st₂₀ := by
        rw [← hrew, List.append_assoc]
        cases pref₂ with
        | nil => simpa using hhd₂
        | cons a t => simpa using hhd₂
      have hsched_new : AsyncGCIsoTraceFollowsSched TG oracle em₁ em₂ fn rightSched
          (pref₁ ++ [st₁, st₁']) ((pref₂ ++ pref_ext) ++ [st₂_end]) ρ := by
        rw [← hrew]
        exact AsyncGCIsoTraceFollowsSched.gcLeft hsched_prev hgc₁ hiso_mid hblk hiso_end
      have hbi_mid : AsyncGCIsoTraceBi TG oracle em₁ em₂ fn ((pref₁ ++ [st₁]) ++ [st₁']) (pref₂ ++ [st₂]) ρ := by
        simpa [List.append_assoc] using AsyncGCIsoTraceBi.gcLeft hbi_prev hgc₁ hiso_mid
      have hbi_new : AsyncGCIsoTraceBi TG oracle em₁ em₂ fn
          (pref₁ ++ [st₁, st₁']) ((pref₂ ++ pref_ext) ++ [st₂_end]) ρ := by
        rw [← hrew]
        simpa [List.append_assoc] using rightGCBlock_to_asyncGCIsoTraceBi hblk hwf2_st hiso_mid hbi_mid
      exact ⟨pref₂ ++ pref_ext, st₂_end, ρ, ht₂_end, hhd_end, hsched_new, hbi_new⟩

/-- **Named Specialization (Checked → Forced)**: Zero-`hwf_step2` schedule-bound Theorem 11
    from `elideMode = true` (checked barrier elision) to `elideMode = false` (forced barriers). -/
theorem theorem_2B_checked_async_gc_obs_iso_sched_checked_to_forced
    {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {fn : CoreFunction}
    (hchk : checkFunction TG FS fn = true)
    (hstrong_fn : IsStrongFragmentFn fn = true)
    (hstrong_slots : StrongSlotsTyped TG FS)
    (horacle : CallOracleSound TG FS oracle)
    (horacle_extra : CallOracleExtra TG FS oracle)
    (horacle_iso : CallOracleIsoSound TG oracle)
    {tr₁ : List ExecState} {st₂₀ : ExecState} {ρ₀ : ObjRenaming}
    (ht₁ : CoreTrace TG oracle true fn tr₁)
    (hinit₁ : InitFrameInv TG FS fn (tr₁[0]'(ht₁.nonempty)))
    (hinit₂ : InitFrameInv TG FS fn st₂₀)
    (hinit_iso : ExecReachObsIsoFn TG fn ρ₀ (tr₁[0]'(ht₁.nonempty)) st₂₀) :
    ∀ (rightSched : Nat → List (Bool × SurvivorOperator TG)),
      ∃ tr₂ ρ_final,
        CoreTrace TG oracle false fn tr₂ ∧
        tr₂.head? = some st₂₀ ∧
        AsyncGCIsoTraceFollowsSched TG oracle true false fn rightSched tr₁ tr₂ ρ_final ∧
        FollowsRightSchedule TG oracle true false fn rightSched tr₁ tr₂ ∧
        AsyncGCIsoTraceBi TG oracle true false fn tr₁ tr₂ ρ_final ∧
        (∀ k (hk : k < tr₂.length),
          FrameInv TG FS fn tr₂[k] ∧ WF TG tr₂[k].heap ∧ ExecObjBoundedFn fn tr₂[k]) ∧
        ∃ (hne₁ : tr₁ ≠ []) (hne₂ : tr₂ ≠ []),
          ExecReachObsIsoFn TG fn ρ_final (tr₁.getLast hne₁) (tr₂.getLast hne₂) ∧
          (∀ n : Int, (tr₁.getLast hne₁).returned = some (.scalar n) ↔
            (tr₂.getLast hne₂).returned = some (.scalar n)) ∧
          ((tr₁.getLast hne₁).returned = some .null ↔
            (tr₂.getLast hne₂).returned = some .null) :=
  theorem_2B_checked_async_gc_obs_iso_sched_bi hchk hstrong_fn hstrong_slots horacle horacle_extra
    horacle_iso ht₁ hinit₁ hinit₂ hinit_iso

/-- **Named Specialization (Forced → Checked)**: Zero-`hwf_step2` schedule-bound Theorem 11
    from `elideMode = false` (forced barriers) to `elideMode = true` (checked barrier elision),
    certifying that the reverse construction preserves `StrongSafeCoreStep`, `FrameInv`, and `WF`! -/
theorem theorem_2B_checked_async_gc_obs_iso_sched_forced_to_checked
    {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {fn : CoreFunction}
    (hchk : checkFunction TG FS fn = true)
    (hstrong_fn : IsStrongFragmentFn fn = true)
    (hstrong_slots : StrongSlotsTyped TG FS)
    (horacle : CallOracleSound TG FS oracle)
    (horacle_extra : CallOracleExtra TG FS oracle)
    (horacle_iso : CallOracleIsoSound TG oracle)
    {tr₁ : List ExecState} {st₂₀ : ExecState} {ρ₀ : ObjRenaming}
    (ht₁ : CoreTrace TG oracle false fn tr₁)
    (hinit₁ : InitFrameInv TG FS fn (tr₁[0]'(ht₁.nonempty)))
    (hinit₂ : InitFrameInv TG FS fn st₂₀)
    (hinit_iso : ExecReachObsIsoFn TG fn ρ₀ (tr₁[0]'(ht₁.nonempty)) st₂₀) :
    ∀ (rightSched : Nat → List (Bool × SurvivorOperator TG)),
      ∃ tr₂ ρ_final,
        CoreTrace TG oracle true fn tr₂ ∧
        tr₂.head? = some st₂₀ ∧
        AsyncGCIsoTraceFollowsSched TG oracle false true fn rightSched tr₁ tr₂ ρ_final ∧
        FollowsRightSchedule TG oracle false true fn rightSched tr₁ tr₂ ∧
        AsyncGCIsoTraceBi TG oracle false true fn tr₁ tr₂ ρ_final ∧
        (∀ k (hk : k < tr₂.length),
          FrameInv TG FS fn tr₂[k] ∧ WF TG tr₂[k].heap ∧ ExecObjBoundedFn fn tr₂[k]) ∧
        ∃ (hne₁ : tr₁ ≠ []) (hne₂ : tr₂ ≠ []),
          ExecReachObsIsoFn TG fn ρ_final (tr₁.getLast hne₁) (tr₂.getLast hne₂) ∧
          (∀ n : Int, (tr₁.getLast hne₁).returned = some (.scalar n) ↔
            (tr₂.getLast hne₂).returned = some (.scalar n)) ∧
          ((tr₁.getLast hne₁).returned = some .null ↔
            (tr₂.getLast hne₂).returned = some .null) :=
  theorem_2B_checked_async_gc_obs_iso_sched_bi hchk hstrong_fn hstrong_slots horacle horacle_extra
    horacle_iso ht₁ hinit₁ hinit₂ hinit_iso

/-- **Mutator-Step-Indexed Schedule Corollary (`theorem_2B_checked_async_gc_obs_iso_mutator_sched_bi`)**:
    Zero-`hwf_step2` bidirectional async GC bisimulation where `mutSched : Nat → List (Bool × SurvivorOperator TG)`
    is indexed purely by left mutator step count (`mutSched 0` before mutator step 0, `mutSched (m + 1)`
    after the `m`-th left mutator step, and zero right GCs on left GC stutter steps). -/
theorem theorem_2B_checked_async_gc_obs_iso_mutator_sched_bi
    {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle}
    {em₁ em₂ : Bool} {fn : CoreFunction}
    (hchk : checkFunction TG FS fn = true)
    (hstrong_fn : IsStrongFragmentFn fn = true)
    (hstrong_slots : StrongSlotsTyped TG FS)
    (horacle : CallOracleSound TG FS oracle)
    (horacle_extra : CallOracleExtra TG FS oracle)
    (horacle_iso : CallOracleIsoSound TG oracle)
    {tr₁ : List ExecState} {st₂₀ : ExecState} {ρ₀ : ObjRenaming}
    (ht₁ : CoreTrace TG oracle em₁ fn tr₁)
    (hinit₁ : InitFrameInv TG FS fn (tr₁[0]'(ht₁.nonempty)))
    (hinit₂ : InitFrameInv TG FS fn st₂₀)
    (hinit_iso : ExecReachObsIsoFn TG fn ρ₀ (tr₁[0]'(ht₁.nonempty)) st₂₀) :
    ∀ (mutSched : Nat → List (Bool × SurvivorOperator TG)),
      ∃ tr₂ m_final ρ_final,
        CoreTrace TG oracle em₂ fn tr₂ ∧
        tr₂.head? = some st₂₀ ∧
        AsyncGCIsoTraceFollowsMutatorSched TG oracle em₁ em₂ fn mutSched tr₁ tr₂ m_final ρ_final ∧
        (∀ k (hk : k < tr₂.length),
          FrameInv TG FS fn tr₂[k] ∧ WF TG tr₂[k].heap ∧ ExecObjBoundedFn fn tr₂[k]) ∧
        ∃ (hne₁ : tr₁ ≠ []) (hne₂ : tr₂ ≠ []),
          ExecReachObsIsoFn TG fn ρ_final (tr₁.getLast hne₁) (tr₂.getLast hne₂) := by
  intro mutSched
  have hchk' := hchk
  unfold checkFunction at hchk'
  simp only [Bool.and_eq_true] at hchk'
  have hreg := checkRegDefs_sound hchk'.1.1.2
  have hty := checkTypingAndSSA_valid hchk'.1.2
  have htr2_inv : ∀ {tr₂ : List ExecState} (ht₂ : CoreTrace TG oracle em₂ fn tr₂),
      tr₂.head? = some st₂₀ →
      ∀ k (hk : k < tr₂.length), FrameInv TG FS fn tr₂[k] ∧ WF TG tr₂[k].heap ∧ ExecObjBoundedFn fn tr₂[k] := by
    intro tr₂ ht₂ hhd₂ k hk
    have htr2_0 : tr₂[0]'(ht₂.nonempty) = st₂₀ := by
      have hne := ht₂.nonempty
      cases tr₂ with | nil => simp at hne | cons a t => simp at hhd₂; exact hhd₂
    have hfi := (theorem_1_checker_soundness_trace hchk hstrong_slots horacle horacle_extra ht₂
      (htr2_0.symm ▸ hinit₂) k hk).1
    exact ⟨hfi, hfi.wf, frameInv_implies_execObjBoundedFn hfi⟩
  suffices haux : ∃ pref₂ st₂ m ρ,
      CoreTrace TG oracle em₂ fn (pref₂ ++ [st₂]) ∧
      (pref₂ ++ [st₂]).head? = some st₂₀ ∧
      AsyncGCIsoTraceFollowsMutatorSched TG oracle em₁ em₂ fn mutSched tr₁ (pref₂ ++ [st₂]) m ρ by
    obtain ⟨pref₂, st₂, m, ρ, ht₂, hhd₂, hms⟩ := haux
    exact ⟨pref₂ ++ [st₂], m, ρ, ht₂, hhd₂, hms, htr2_inv ht₂ hhd₂,
      hms.nonempty.1, hms.nonempty.2, hms.last_iso⟩
  induction ht₁ with
  | single st₁₀ =>
    have hinv2_0 : FrameInv TG FS fn st₂₀ := initFrameInv_to_frameInv hchk hinit₂
    obtain ⟨seg, st₂_end, pref_ext, hshape, hblk, ht₂', _, _, hiso_end⟩ :=
      exec_rightGCBlock_fn (pref₂ := []) (mutSched 0)
        (CoreTrace.single st₂₀) hinv2_0.wf (frameInv_implies_execObjBoundedFn hinv2_0) hinit_iso
    have hhd : (pref_ext ++ [st₂_end]).head? = some st₂₀ := by rw [← hshape]; rfl
    have hms : AsyncGCIsoTraceFollowsMutatorSched TG oracle em₁ em₂ fn mutSched [st₁₀] (pref_ext ++ [st₂_end]) 0 ρ₀ := by
      rw [← hshape]; exact AsyncGCIsoTraceFollowsMutatorSched.init hinit_iso hblk hiso_end
    exact ⟨pref_ext, st₂_end, 0, ρ₀, by simpa using ht₂', hhd, hms⟩
  | @snoc pref₁ st₁ st₁' htr₁ hstep₁_raw ih =>
    have htr1_0_eq : (pref₁ ++ [st₁])[0]'(by simp) = (pref₁ ++ [st₁, st₁'])[0]'(by simp) := by
      cases pref₁ <;> rfl
    have hinit₁_prev : InitFrameInv TG FS fn ((pref₁ ++ [st₁])[0]'(htr₁.nonempty)) := htr1_0_eq.symm ▸ hinit₁
    have hinit_iso_prev : ExecReachObsIsoFn TG fn ρ₀ ((pref₁ ++ [st₁])[0]'(htr₁.nonempty)) st₂₀ :=
      htr1_0_eq.symm ▸ hinit_iso
    obtain ⟨pref₂, st₂, m, ρ, ht₂, hhd₂, hms_prev⟩ := ih hinit₁_prev hinit_iso_prev
    have hinv1_st : FrameInv TG FS fn st₁ := by
      have h := (theorem_1_checker_soundness_trace hchk hstrong_slots horacle horacle_extra htr₁ hinit₁_prev
        pref₁.length (by simp)).1
      simpa [List.getElem_append_right (Nat.le_refl _)] using h
    have hwf1_st : WF TG st₁.heap := hinv1_st.wf
    have hb1_st : ExecObjBoundedFn fn st₁ := frameInv_implies_execObjBoundedFn hinv1_st
    have h2_last := htr2_inv ht₂ hhd₂ pref₂.length (by simp)
    have hwf2_st : WF TG st₂.heap := by simpa [List.getElem_append_right (Nat.le_refl _)] using h2_last.2.1
    have hb2_st : ExecObjBoundedFn fn st₂ := by simpa [List.getElem_append_right (Nat.le_refl _)] using h2_last.2.2
    have heq_last : ExecReachObsIsoFn TG fn ρ st₁ st₂ := by
      have h := hms_prev.last_iso
      simpa [List.getLast_append_of_ne_nil] using h
    have hstep_kind : StrongSafeCoreStep TG oracle em₁ fn st₁ st₁' ∨ GCStep TG oracle em₁ fn st₁ st₁' := by
      have hk : pref₁.length + 1 < (pref₁ ++ [st₁, st₁']).length := by simp
      have h := checked_strong_coreStep_to_strongSafe_or_gc hchk hstrong_fn hstrong_slots horacle horacle_extra
        (CoreTrace.snoc htr₁ hstep₁_raw) hinit₁ hk
      have h1 : (pref₁ ++ [st₁, st₁'])[pref₁.length]'(Nat.lt_of_succ_lt hk) = st₁ := by
        rw [List.getElem_append_right (Nat.le_refl _)]; simp
      have h2 : (pref₁ ++ [st₁, st₁'])[pref₁.length + 1]'hk = st₁' := by
        rw [List.getElem_append_right (by omega)]; simp
      rw [h1, h2] at h; exact h
    rcases hstep_kind with hstrong₁ | hgc₁
    · obtain ⟨st₂', ρ', hstrong₂, hiso_mid⟩ :=
        theorem_2B_strong_iso_step_fn_bi hreg hty horacle_iso hwf1_st hwf2_st hb1_st hb2_st heq_last hstrong₁
      have ht₂' : CoreTrace TG oracle em₂ fn ((pref₂ ++ [st₂]) ++ [st₂']) := by
        simpa [List.append_assoc] using CoreTrace.snoc ht₂ hstrong₂.toCoreStep
      have hhd₂' : ((pref₂ ++ [st₂]) ++ [st₂']).head? = some st₂₀ := by
        rw [List.append_assoc]; cases pref₂ <;> simpa using hhd₂
      have h2_mid := htr2_inv ht₂' hhd₂' (pref₂ ++ [st₂]).length (by simp)
      have hwf2' : WF TG st₂'.heap := by simpa [List.getElem_append_right (Nat.le_refl _)] using h2_mid.2.1
      have hb2' : ExecObjBoundedFn fn st₂' := by simpa [List.getElem_append_right (Nat.le_refl _)] using h2_mid.2.2
      obtain ⟨seg, st₂_end, pref_ext, hshape, hblk, ht₂_end, _, _, hiso_end⟩ :=
        exec_rightGCBlock_fn (mutSched (m + 1)) ht₂' hwf2' hb2' hiso_mid
      have hrew : pref₂ ++ [st₂, st₂'] ++ seg = ((pref₂ ++ [st₂]) ++ pref_ext) ++ [st₂_end] := by
        have : [st₂, st₂'] ++ seg = st₂ :: (st₂' :: seg) := rfl
        rw [List.append_assoc, this, hshape]; simp [List.append_assoc]
      have hhd_end : (((pref₂ ++ [st₂]) ++ pref_ext) ++ [st₂_end]).head? = some st₂₀ := by
        rw [← hrew, List.append_assoc]; cases pref₂ <;> simpa using hhd₂
      have hms_new : AsyncGCIsoTraceFollowsMutatorSched TG oracle em₁ em₂ fn mutSched
          (pref₁ ++ [st₁, st₁']) (((pref₂ ++ [st₂]) ++ pref_ext) ++ [st₂_end]) (m + 1) ρ' := by
        rw [← hrew]
        exact AsyncGCIsoTraceFollowsMutatorSched.mutatorStep hms_prev hstrong₁ hstrong₂ hiso_mid hblk hiso_end
      exact ⟨(pref₂ ++ [st₂]) ++ pref_ext, st₂_end, m + 1, ρ', ht₂_end, hhd_end, hms_new⟩
    · obtain ⟨hiso_mid, _, _⟩ := theorem_2B_async_gc_iso_stutter_left_bi hwf1_st heq_last hgc₁
      exact ⟨pref₂, st₂, m, ρ, ht₂, hhd₂, AsyncGCIsoTraceFollowsMutatorSched.gcLeft hms_prev hgc₁ hiso_mid⟩

/-! ### 12.6 Strong-Fragment Varied-Schedule Observation-Set Equality (`StrongAsyncObsSet`) -/

/-- Strong-fragment terminal observable outcome: return value, owning roots, reachable object set,
    reachable runtime types, and reachable strong pointer slots (independent of witness sets, `rc`,
    weak control blocks, and unreachable garbage). -/
structure StrongExecObs where
  retVal : Option CoreVal
  roots : ObjId → Nat
  reachLive : ObjId → Prop
  reachObjTy : ObjId → Option TypeId
  reachSlots : ObjId → SlotId → Option Val

def ExecState.toStrongObs (TG : TypeGraph) (st : ExecState) : StrongExecObs where
  retVal := st.returned
  roots := st.heap.roots
  reachLive := SafeState.Reach_heap TG st.heap
  reachObjTy := fun o => (st.heap.heap o).map ObjRecord.ty
  reachSlots := fun o s => (st.heap.heap o).bind (fun r => r.slots s)

/-- Isomorphism of `StrongExecObs` modulo object-identity bijection `ρ : ObjRenaming`. -/
structure StrongExecObsIso (ρ : ObjRenaming) (obs₁ obs₂ : StrongExecObs) : Prop where
  retVal_iso : obs₁.retVal.map (CoreVal.rename ρ) = obs₂.retVal
  roots_iso : ∀ o, obs₁.roots o = obs₂.roots (ρ.fwd o)
  reachLive_iff : ∀ o, obs₁.reachLive o ↔ obs₂.reachLive (ρ.fwd o)
  reachObjTy_eq : ∀ o, obs₁.reachLive o → obs₁.reachObjTy o = obs₂.reachObjTy (ρ.fwd o)
  reachSlots_iso : ∀ o s, obs₁.reachLive o →
    (obs₁.reachSlots o s).map (renameVal ρ) = obs₂.reachSlots (ρ.fwd o) s

theorem StrongExecObsIso.refl (obs : StrongExecObs) : StrongExecObsIso ObjRenaming.id obs obs where
  retVal_iso := by cases obs.retVal with | none => rfl | some v => simp [CoreVal.rename_id]
  roots_iso := fun _ => rfl
  reachLive_iff := fun _ => Iff.rfl
  reachObjTy_eq := fun _ _ => rfl
  reachSlots_iso := fun o s _ => by
    change (obs.reachSlots o s).map (renameVal ObjRenaming.id) = obs.reachSlots o s
    cases obs.reachSlots o s with | none => rfl | some v => simp [renameVal_id]

theorem StrongExecObsIso.symm {ρ : ObjRenaming} {obs₁ obs₂ : StrongExecObs}
    (h : StrongExecObsIso ρ obs₁ obs₂) : StrongExecObsIso ρ.symm obs₂ obs₁ where
  retVal_iso := by
    rw [← h.retVal_iso]
    cases obs₁.retVal with | none => rfl | some v => simp [CoreVal.rename_symm_cancel]
  roots_iso := fun o => by
    have := h.roots_iso (ρ.bwd o)
    simpa [ObjRenaming.symm, ρ.right_inv] using this.symm
  reachLive_iff := fun o => by
    have := h.reachLive_iff (ρ.bwd o)
    simpa [ObjRenaming.symm, ρ.right_inv] using this.symm
  reachObjTy_eq := fun o ho => by
    have ho₁ : obs₁.reachLive (ρ.bwd o) := (h.reachLive_iff (ρ.bwd o)).mpr (by simpa [ρ.right_inv] using ho)
    have := h.reachObjTy_eq (ρ.bwd o) ho₁
    simpa [ObjRenaming.symm, ρ.right_inv] using this.symm
  reachSlots_iso := fun o s ho => by
    have ho₁ : obs₁.reachLive (ρ.bwd o) := (h.reachLive_iff (ρ.bwd o)).mpr (by simpa [ρ.right_inv] using ho)
    have hs := h.reachSlots_iso (ρ.bwd o) s ho₁
    simp only [ρ.right_inv] at hs
    change (obs₂.reachSlots o s).map (renameVal ρ.symm) = obs₁.reachSlots (ρ.bwd o) s
    rw [← hs]
    cases obs₁.reachSlots (ρ.bwd o) s with | none => rfl | some v => simp [renameVal_symm_cancel]

theorem StrongExecObsIso.trans {ρ₁ ρ₂ : ObjRenaming} {obs₁ obs₂ obs₃ : StrongExecObs}
    (h12 : StrongExecObsIso ρ₁ obs₁ obs₂) (h23 : StrongExecObsIso ρ₂ obs₂ obs₃) :
    StrongExecObsIso (ρ₂.comp ρ₁) obs₁ obs₃ where
  retVal_iso := by
    rw [← h23.retVal_iso, ← h12.retVal_iso]
    cases obs₁.retVal with | none => rfl | some v => simp [CoreVal.rename_comp]
  roots_iso := fun o => (h12.roots_iso o).trans (h23.roots_iso (ρ₁.fwd o))
  reachLive_iff := fun o => (h12.reachLive_iff o).trans (h23.reachLive_iff (ρ₁.fwd o))
  reachObjTy_eq := fun o ho =>
    (h12.reachObjTy_eq o ho).trans (h23.reachObjTy_eq (ρ₁.fwd o) ((h12.reachLive_iff o).mp ho))
  reachSlots_iso := fun o s ho => by
    have hs1 := h12.reachSlots_iso o s ho
    have hs2 := h23.reachSlots_iso (ρ₁.fwd o) s ((h12.reachLive_iff o).mp ho)
    change (obs₁.reachSlots o s).map (renameVal (ρ₂.comp ρ₁)) = obs₃.reachSlots (ρ₂.fwd (ρ₁.fwd o)) s
    rw [← hs2, ← hs1]
    cases obs₁.reachSlots o s with | none => rfl | some v => simp [renameVal_comp]

theorem ExecReachObsIsoFn.toStrongExecObsIso {TG : TypeGraph} {fn : CoreFunction}
    {ρ : ObjRenaming} {st₁ st₂ : ExecState} (h : ExecReachObsIsoFn TG fn ρ st₁ st₂) :
    StrongExecObsIso ρ (st₁.toStrongObs TG) (st₂.toStrongObs TG) where
  retVal_iso := h.returned_iso
  roots_iso := h.heap_reach_iso.roots_iso
  reachLive_iff := h.heap_reach_iso.reach_iso
  reachObjTy_eq := fun o ho => by
    dsimp [ExecState.toStrongObs]
    have hsome1 : (st₁.heap.heap o).isSome := (st₁.heap.heap_dom o).mpr ho.1
    have hsome2 : (st₂.heap.heap (ρ.fwd o)).isSome := (st₂.heap.heap_dom _).mpr ((h.heap_reach_iso.reach_iso o).mp ho).1
    cases h1 : st₁.heap.heap o with
    | none => simp [h1] at hsome1
    | some r₁ =>
      cases h2 : st₂.heap.heap (ρ.fwd o) with
      | none => simp [h2] at hsome2
      | some r₂ =>
        have ⟨hty, _, _, _⟩ := h.heap_reach_iso.reach_obs_iso o ho r₁ r₂ h1 h2
        simp [hty]
  reachSlots_iso := fun o s ho => by
    dsimp [ExecState.toStrongObs]
    have hsome1 : (st₁.heap.heap o).isSome := (st₁.heap.heap_dom o).mpr ho.1
    have hsome2 : (st₂.heap.heap (ρ.fwd o)).isSome := (st₂.heap.heap_dom _).mpr ((h.heap_reach_iso.reach_iso o).mp ho).1
    cases h1 : st₁.heap.heap o with
    | none => simp [h1] at hsome1
    | some r₁ =>
      cases h2 : st₂.heap.heap (ρ.fwd o) with
      | none => simp [h2] at hsome2
      | some r₂ =>
        have ⟨_, _, hsl, _⟩ := h.heap_reach_iso.reach_obs_iso o ho r₁ r₂ h1 h2
        simpa using hsl s

/-- Strong-fragment varied-schedule observation set `StrongAsyncObsSet TG oracle em fn st₀ obs`:
    all terminal strong-fragment observations reachable modulo `ObjRenaming` over arbitrary
    safe-point `MinorGC`/`MajorGC` schedules and admissible `SurvivorOperator`s. -/
def StrongAsyncObsSet (TG : TypeGraph) (oracle : CallOracle) (em : Bool)
    (fn : CoreFunction) (st₀ : ExecState) (obs : StrongExecObs) : Prop :=
  ∃ tr st_f ρ,
    CoreTrace TG oracle em fn tr ∧
    tr.head? = some st₀ ∧
    tr.getLast? = some st_f ∧
    st_f.returned.isSome = true ∧
    StrongExecObsIso ρ (st_f.toStrongObs TG) obs

/-- **Exact Bidirectional Strong-Fragment Observation-Set Equality (`theorem_2B_checked_strong_async_obs_set_eq`)**:
    Under `checkFunction = true`, `IsStrongFragmentFn = true`, `StrongSlotsTyped`, `CallOracleSound`,
    `CallOracleExtra`, `CallOracleIsoSound`, and `InitFrameInv` on `ExecReachObsIsoFn`-related entry
    states `st₁₀, st₂₀`, the checked (`em = true`) and forced (`em = false`) varied-schedule
    strong-fragment observation sets are **strictly equal** (`O_checked^strong = O_forced^strong`)
    — with ZERO `hwf_step2` assumption! -/
theorem theorem_2B_checked_strong_async_obs_set_eq
    {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {fn : CoreFunction}
    {st₁₀ st₂₀ : ExecState} {ρ₀ : ObjRenaming}
    (hchk : checkFunction TG FS fn = true)
    (hstrong_fn : IsStrongFragmentFn fn = true)
    (hstrong_slots : StrongSlotsTyped TG FS)
    (horacle : CallOracleSound TG FS oracle)
    (horacle_extra : CallOracleExtra TG FS oracle)
    (horacle_iso : CallOracleIsoSound TG oracle)
    (hinit₁ : InitFrameInv TG FS fn st₁₀)
    (hinit₂ : InitFrameInv TG FS fn st₂₀)
    (hinit_iso : ExecReachObsIsoFn TG fn ρ₀ st₁₀ st₂₀) :
    ∀ obs : StrongExecObs,
      StrongAsyncObsSet TG oracle true fn st₁₀ obs ↔
      StrongAsyncObsSet TG oracle false fn st₂₀ obs := by
  have hdir : ∀ (em₁ em₂ : Bool) (sa sb : ExecState) (ρ_ab : ObjRenaming),
      InitFrameInv TG FS fn sa → InitFrameInv TG FS fn sb →
      ExecReachObsIsoFn TG fn ρ_ab sa sb →
      ∀ obs, StrongAsyncObsSet TG oracle em₁ fn sa obs → StrongAsyncObsSet TG oracle em₂ fn sb obs := by
    intro em₁ em₂ sa sb ρ_ab hia hib hab obs ⟨tr₁, st₁_f, ρ_obs, ht₁, hhd₁, hlast₁, hret₁, hiso_obs⟩
    have htr1_0 : tr₁[0]'(ht₁.nonempty) = sa := by
      have hne := ht₁.nonempty
      cases tr₁ with | nil => simp at hne | cons a t => simp at hhd₁; exact hhd₁
    obtain ⟨tr₂, ρ_final, ht₂, hhd₂, _, _, _, _, hne₁, hne₂, hlast_iso, _, _⟩ :=
      theorem_2B_checked_async_gc_obs_iso_sched_bi (em₁ := em₁) (em₂ := em₂)
        hchk hstrong_fn hstrong_slots horacle horacle_extra horacle_iso
        ht₁ (htr1_0.symm ▸ hia) hib (htr1_0.symm ▸ hab) (fun _ => [])
    have hst1_eq : tr₁.getLast hne₁ = st₁_f := by
      rw [List.getLast?_eq_some_getLast hne₁] at hlast₁
      exact Option.some.inj hlast₁
    let st₂_f := tr₂.getLast hne₂
    have hlast_iso' : ExecReachObsIsoFn TG fn ρ_final st₁_f st₂_f := hst1_eq ▸ hlast_iso
    have hret₂ : st₂_f.returned.isSome = true := by
      rw [← hlast_iso'.returned_iso]
      cases h : st₁_f.returned with
      | none => simp [h] at hret₁
      | some v => simp
    exact ⟨tr₂, st₂_f, ρ_obs.comp ρ_final.symm, ht₂, hhd₂, List.getLast?_eq_some_getLast hne₂,
      hret₂, (hlast_iso'.toStrongExecObsIso.symm).trans hiso_obs⟩
  intro obs
  exact ⟨hdir true false st₁₀ st₂₀ ρ₀ hinit₁ hinit₂ hinit_iso obs,
         hdir false true st₂₀ st₁₀ ρ₀.symm hinit₂ hinit₁ hinit_iso.symm obs⟩

/-- Corollary: exact bidirectional concrete scalar return equality under arbitrary independent GC schedules. -/
theorem theorem_2B_checked_strong_async_scalar_obs_eq
    {TG : TypeGraph} {FS : FieldSchema TG} {oracle : CallOracle} {fn : CoreFunction}
    {st₁₀ st₂₀ : ExecState} {ρ₀ : ObjRenaming}
    (hchk : checkFunction TG FS fn = true)
    (hstrong_fn : IsStrongFragmentFn fn = true)
    (hstrong_slots : StrongSlotsTyped TG FS)
    (horacle : CallOracleSound TG FS oracle)
    (horacle_extra : CallOracleExtra TG FS oracle)
    (horacle_iso : CallOracleIsoSound TG oracle)
    (hinit₁ : InitFrameInv TG FS fn st₁₀)
    (hinit₂ : InitFrameInv TG FS fn st₂₀)
    (hinit_iso : ExecReachObsIsoFn TG fn ρ₀ st₁₀ st₂₀) :
    ∀ n : Int,
      variedScheduleReturnObs TG oracle true fn st₁₀ (.scalar n) ↔
      variedScheduleReturnObs TG oracle false fn st₂₀ (.scalar n) := by
  intro n
  have hdir : ∀ (em₁ em₂ : Bool) (sa sb : ExecState) (ρ_ab : ObjRenaming),
      InitFrameInv TG FS fn sa → InitFrameInv TG FS fn sb →
      ExecReachObsIsoFn TG fn ρ_ab sa sb →
      variedScheduleReturnObs TG oracle em₁ fn sa (.scalar n) →
      variedScheduleReturnObs TG oracle em₂ fn sb (.scalar n) := by
    intro em₁ em₂ sa sb ρ_ab hia hib hab ⟨tr₁, st₁_f, ht₁, hhd₁, hlast₁, hret₁⟩
    have htr1_0 : tr₁[0]'(ht₁.nonempty) = sa := by
      have hne := ht₁.nonempty
      cases tr₁ with | nil => simp at hne | cons a t => simp at hhd₁; exact hhd₁
    obtain ⟨tr₂, _, ht₂, hhd₂, _, _, _, _, hne₁, hne₂, _, hsc_iff, _⟩ :=
      theorem_2B_checked_async_gc_obs_iso_sched_bi (em₁ := em₁) (em₂ := em₂)
        hchk hstrong_fn hstrong_slots horacle horacle_extra horacle_iso
        ht₁ (htr1_0.symm ▸ hia) hib (htr1_0.symm ▸ hab) (fun _ => [])
    have hst1_eq : tr₁.getLast hne₁ = st₁_f := by
      rw [List.getLast?_eq_some_getLast hne₁] at hlast₁; exact Option.some.inj hlast₁
    exact ⟨tr₂, tr₂.getLast hne₂, ht₂, hhd₂, List.getLast?_eq_some_getLast hne₂,
      (hsc_iff n).mp (hst1_eq.symm ▸ hret₁)⟩
  exact ⟨hdir true false st₁₀ st₂₀ ρ₀ hinit₁ hinit₂ hinit_iso,
         hdir false true st₂₀ st₁₀ ρ₀.symm hinit₂ hinit₁ hinit_iso.symm⟩

/-! ### 12.7 Concrete Non-Empty Strong-Fragment Program Instantiation -/

/-- **Concrete Non-Empty Strong-Fragment Core-IR Function (`fix3aNonEmptyStrongFn`)**:
    Simultaneously executes `Alloc`, an elided `FieldStore` (`.elide` via `FreshDisjoint`),
    `Retain`, `Release`, and `Ret` — directly refuting the prior `hwf_step2` obstacle (which failed
    on any function containing `Retain`)!
    ```
    0: r0 = alloc(Node)                                                -- Alloc
    1: r1 = alloc(Node)                                                -- Alloc
    2: r0.0 = r1 [copy, elide (freshDisjoint ⟨0,0⟩ valueFreshAfterReceiver)]  -- Elided FieldStore
    3: retain(r0)                                                      -- Retain
    4: release(r0)                                                     -- Release
    5: release(r1)                                                     -- Release
    T: ret r0                                                          -- Ret
    ``` -/
def fix3aNonEmptyStrongFn : CoreFunction where
  params := []
  retTy := .nominal 1
  retOwn := .owned
  blocks := [
    { params := []
      insts := [
        ⟨some 0, .nominal 1, .alloc 1, 0, 1⟩,
        ⟨some 1, .nominal 1, .alloc 1, 1, 2⟩,
        ⟨none, .scalar, .fieldStore (.reg 0) 0 (.reg 1) .copy
          (.elide ⟨.reg 0, .reg 1, 2, .freshDisjoint ⟨0, 0⟩ .valueFreshAfterReceiver⟩), 2, 3⟩,
        ⟨none, .scalar, .retain (.reg 0), 3, 4⟩,
        ⟨none, .scalar, .release (.reg 0), 4, 5⟩,
        ⟨none, .scalar, .release (.reg 1), 5, 6⟩
      ]
      term := .ret (.reg 0) }
  ]
  numRegs := 2
  regTy := fun _ => .nominal 1
  regDef := fun r =>
    if r == 0 then some (.inst ⟨0, 0⟩)
    else if r == 1 then some (.inst ⟨0, 1⟩)
    else none
  dom := fun b => if b == 0 then [0] else []
  linIn := fun _ _ => .uninit

/-- `fix3aNonEmptyStrongFn` passes the full static checker `checkFunction` (R1–R8). -/
theorem fix3aNonEmptyStrongFn_checked :
    checkFunction twoSlotTG twoSlotFS fix3aNonEmptyStrongFn = true := by
  decide

/-- `fix3aNonEmptyStrongFn` lies syntactically in the strong fragment (zero `Weak*` operations). -/
theorem fix3aNonEmptyStrongFn_strong :
    IsStrongFragmentFn fix3aNonEmptyStrongFn = true := by
  decide

/-- `twoSlotFS` satisfies `StrongSlotsTyped`. -/
theorem twoSlotFS_strongSlotsTyped : StrongSlotsTyped twoSlotTG twoSlotFS := by
  intro t s T hslot
  unfold twoSlotFS at hslot; dsimp only at hslot
  by_cases h : (t == 1 && (s == 0 || s == 1)) = true
  · simp only [h, ite_true, Option.some.injEq] at hslot; exact Or.inl ⟨1, hslot.symm⟩
  · simp [h] at hslot

/-- Empty call oracle for call-free functions (vacuously satisfies `CallOracleSound`,
    `CallOracleExtra`, and `CallOracleIsoSound`). -/
def emptyCallOracle : CallOracle :=
  fun _ _ _ _ _ _ => False

theorem emptyCallOracle_sound : CallOracleSound twoSlotTG twoSlotFS emptyCallOracle where
  preserves_wf := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
  fresh_bounds := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
  surviving_type_stable := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
  roots_conserved := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
  ret_spec := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
  non_escape_unique := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
  obs_equiv_full := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
  obs_equiv_reach := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h

theorem emptyCallOracle_extra : CallOracleExtra twoSlotTG twoSlotFS emptyCallOracle where
  preserves_slots_typed := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
  weakCB_target_stable := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h

theorem emptyCallOracle_isoSound : CallOracleIsoSound twoSlotTG emptyCallOracle where
  obs_iso_reach := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h

/-- Clean entry execution state for `fix3aNonEmptyStrongFn`. -/
def fix3aInitExec : ExecState where
  blk := 0
  idx := 0
  regs := fun _ => none
  ownedMult := fun _ => 0
  extRoots := fun _ => 0
  weakTys := fun _ => none
  heap := initState
  nextObj := 0
  nextWeak := 0
  returned := none

/-- `fix3aInitExec` satisfies full `InitFrameInv` for `fix3aNonEmptyStrongFn`. -/
theorem fix3aInitExec_initFrameInv :
    InitFrameInv twoSlotTG twoSlotFS fix3aNonEmptyStrongFn fix3aInitExec where
  pc_entry := ⟨rfl, rfl, rfl⟩
  wf := initState_wf_twoSlotTG
  weak_flag := fun _ _ _ _ h => by simp [fix3aInitExec, initState] at h
  heap_slots_typed := fun _ _ _ _ _ h => by simp [fix3aInitExec, initState] at h
  fresh_bounds := ⟨(fun _ h => by simp [fix3aInitExec, initState] at h),
                   (fun _ h => by simp [fix3aInitExec, initState] at h)⟩
  regs_bounded := ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  weakTys_ok := fun _ _ _ h => by simp [fix3aInitExec, initState] at h
  root_partition := fun o => by
    change initState.roots o = 0 + regRootCount fix3aNonEmptyStrongFn (fun _ => none) (fun _ => 0) o
    simp [initState, regRootCount, fix3aNonEmptyStrongFn]
    decide
  params_init := fun _ _ hp => by simp [fix3aNonEmptyStrongFn] at hp
  zeroInit_init := fun r hr hz => by
    unfold CoreFunction.isZeroInitReg at hz
    have : r = 0 ∨ r = 1 := by dsimp [fix3aNonEmptyStrongFn] at hr; omega
    rcases this with rfl | rfl <;> simp [fix3aNonEmptyStrongFn, CoreFunction.getInst?] at hz
  nonparam_init := fun r hr _ => by
    refine ⟨rfl, fun hz => ?_, fun _ => rfl⟩
    have : r = 0 ∨ r = 1 := by dsimp [fix3aNonEmptyStrongFn] at hr; omega
    rcases this with rfl | rfl <;> simp [fix3aNonEmptyStrongFn] at hz

/-- **Concrete End-to-End Instantiation of Theorem 11 on `fix3aNonEmptyStrongFn`**:
    Directly instantiates our zero-`hwf_step2` bidirectional schedule-following theorems AND exact
    observation-set equality on `fix3aNonEmptyStrongFn` (which executes `Alloc`, elided `FieldStore`,
    `Retain`, `Release`, and `Ret`) with ZERO extra hypotheses! -/
theorem fix3aNonEmptyStrongFn_theorem11_instantiation :
    -- (1) Checked → Forced for EVERY trace `tr₁` and EVERY right schedule `rightSched`:
    (∀ (tr₁ : List ExecState),
      CoreTrace twoSlotTG emptyCallOracle true fix3aNonEmptyStrongFn tr₁ →
      tr₁.head? = some fix3aInitExec →
      ∀ (rightSched : Nat → List (Bool × SurvivorOperator twoSlotTG)),
      ∃ tr₂ ρ_final,
        CoreTrace twoSlotTG emptyCallOracle false fix3aNonEmptyStrongFn tr₂ ∧
        tr₂.head? = some fix3aInitExec ∧
        AsyncGCIsoTraceFollowsSched twoSlotTG emptyCallOracle true false fix3aNonEmptyStrongFn
          rightSched tr₁ tr₂ ρ_final ∧
        (∀ k (hk : k < tr₂.length),
          FrameInv twoSlotTG twoSlotFS fix3aNonEmptyStrongFn tr₂[k] ∧
          WF twoSlotTG tr₂[k].heap ∧ ExecObjBoundedFn fix3aNonEmptyStrongFn tr₂[k])) ∧
    -- (2) Forced → Checked for EVERY trace `tr₁` and EVERY right schedule `rightSched`:
    (∀ (tr₁ : List ExecState),
      CoreTrace twoSlotTG emptyCallOracle false fix3aNonEmptyStrongFn tr₁ →
      tr₁.head? = some fix3aInitExec →
      ∀ (rightSched : Nat → List (Bool × SurvivorOperator twoSlotTG)),
      ∃ tr₂ ρ_final,
        CoreTrace twoSlotTG emptyCallOracle true fix3aNonEmptyStrongFn tr₂ ∧
        tr₂.head? = some fix3aInitExec ∧
        AsyncGCIsoTraceFollowsSched twoSlotTG emptyCallOracle false true fix3aNonEmptyStrongFn
          rightSched tr₁ tr₂ ρ_final ∧
        (∀ k (hk : k < tr₂.length),
          FrameInv twoSlotTG twoSlotFS fix3aNonEmptyStrongFn tr₂[k] ∧
          WF twoSlotTG tr₂[k].heap ∧ ExecObjBoundedFn fix3aNonEmptyStrongFn tr₂[k])) ∧
    -- (3) Exact bidirectional observation-set equality `O_checked^strong = O_forced^strong`:
    (∀ obs : StrongExecObs,
      StrongAsyncObsSet twoSlotTG emptyCallOracle true fix3aNonEmptyStrongFn fix3aInitExec obs ↔
      StrongAsyncObsSet twoSlotTG emptyCallOracle false fix3aNonEmptyStrongFn fix3aInitExec obs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro tr₁ ht₁ hhd₁ rightSched
    have htr0 : tr₁[0]'(ht₁.nonempty) = fix3aInitExec := by
      have hne := ht₁.nonempty
      cases tr₁ with | nil => simp at hne | cons a t => simp at hhd₁; exact hhd₁
    have hiso0 : ExecReachObsIsoFn twoSlotTG fix3aNonEmptyStrongFn ObjRenaming.id
        (tr₁[0]'(ht₁.nonempty)) fix3aInitExec := by
      rw [htr0]; exact ExecReachObsIsoFn.refl twoSlotTG fix3aNonEmptyStrongFn fix3aInitExec
    obtain ⟨tr₂, ρ_final, ht₂, hhd₂, hsched, _, _, hinv₂, _⟩ :=
      theorem_2B_checked_async_gc_obs_iso_sched_checked_to_forced
        fix3aNonEmptyStrongFn_checked fix3aNonEmptyStrongFn_strong twoSlotFS_strongSlotsTyped
        emptyCallOracle_sound emptyCallOracle_extra emptyCallOracle_isoSound
        ht₁ (htr0.symm ▸ fix3aInitExec_initFrameInv) fix3aInitExec_initFrameInv hiso0 rightSched
    exact ⟨tr₂, ρ_final, ht₂, hhd₂, hsched, hinv₂⟩
  · intro tr₁ ht₁ hhd₁ rightSched
    have htr0 : tr₁[0]'(ht₁.nonempty) = fix3aInitExec := by
      have hne := ht₁.nonempty
      cases tr₁ with | nil => simp at hne | cons a t => simp at hhd₁; exact hhd₁
    have hiso0 : ExecReachObsIsoFn twoSlotTG fix3aNonEmptyStrongFn ObjRenaming.id
        (tr₁[0]'(ht₁.nonempty)) fix3aInitExec := by
      rw [htr0]; exact ExecReachObsIsoFn.refl twoSlotTG fix3aNonEmptyStrongFn fix3aInitExec
    obtain ⟨tr₂, ρ_final, ht₂, hhd₂, hsched, _, _, hinv₂, _⟩ :=
      theorem_2B_checked_async_gc_obs_iso_sched_forced_to_checked
        fix3aNonEmptyStrongFn_checked fix3aNonEmptyStrongFn_strong twoSlotFS_strongSlotsTyped
        emptyCallOracle_sound emptyCallOracle_extra emptyCallOracle_isoSound
        ht₁ (htr0.symm ▸ fix3aInitExec_initFrameInv) fix3aInitExec_initFrameInv hiso0 rightSched
    exact ⟨tr₂, ρ_final, ht₂, hhd₂, hsched, hinv₂⟩
  · exact theorem_2B_checked_strong_async_obs_set_eq
      fix3aNonEmptyStrongFn_checked fix3aNonEmptyStrongFn_strong twoSlotFS_strongSlotsTyped
      emptyCallOracle_sound emptyCallOracle_extra emptyCallOracle_isoSound
      fix3aInitExec_initFrameInv fix3aInitExec_initFrameInv
      (ExecReachObsIsoFn.refl twoSlotTG fix3aNonEmptyStrongFn fix3aInitExec)

/-- **Non-Vacuous Concrete Execution Witness on `fix3aNonEmptyStrongFn`**:
    Constructs an explicit terminating 8-state checked execution of `fix3aNonEmptyStrongFn`
    (`Alloc` → `Alloc` → elided `FieldStore` → `Retain` → `Release` → `Release` → `Ret`) and
    instantiates Theorem 11 with a non-empty consecutive right GC schedule
    (`[MinorGC, MajorGC]` immediately after the elided `FieldStore`), producing a matched
    terminating forced trace that follows that exact schedule! -/
theorem fix3aNonEmptyStrongFn_concrete_trace_witness :
    let rightSched : Nat → List (Bool × SurvivorOperator twoSlotTG) :=
      fun k => if k == 3 then [(false, baseSurvivorOp twoSlotTG), (true, baseSurvivorOp twoSlotTG)] else []
    ∃ (tr₁ tr₂ : List ExecState) (ρ_final : ObjRenaming),
      CoreTrace twoSlotTG emptyCallOracle true fix3aNonEmptyStrongFn tr₁ ∧
      CoreTrace twoSlotTG emptyCallOracle false fix3aNonEmptyStrongFn tr₂ ∧
      tr₁.head? = some fix3aInitExec ∧
      tr₂.head? = some fix3aInitExec ∧
      tr₁.length = 8 ∧
      AsyncGCIsoTraceFollowsSched twoSlotTG emptyCallOracle true false fix3aNonEmptyStrongFn
        rightSched tr₁ tr₂ ρ_final ∧
      ∃ (hne₁ : tr₁ ≠ []) (hne₂ : tr₂ ≠ []),
        (tr₁.getLast hne₁).returned = some (.ptr 0) ∧
        (tr₂.getLast hne₂).returned = some (.ptr (ρ_final.fwd 0)) := by
  intro rightSched
  let st0 := fix3aInitExec
  let st1 : ExecState :=
    { st0 with
      idx := 1, regs := setReg st0.regs 0 (.ptr 0), ownedMult := setMult st0.ownedMult 0 1,
      heap := twoObjHeap0, nextObj := 1 }
  let st2 : ExecState :=
    { st1 with
      idx := 2, regs := setReg st1.regs 1 (.ptr 1), ownedMult := setMult st1.ownedMult 1 1,
      heap := twoObjHeap1, nextObj := 2 }
  let st3 : ExecState :=
    { st2 with
      idx := 3, ownedMult := stepFieldStoreMult fix3aNonEmptyStrongFn st2.ownedMult (.reg 1) .copy,
      heap := stepFieldStorePtrHeap twoSlotTG true st2.heap 0 0 (.ptr 1) .copy
        (.elide ⟨.reg 0, .reg 1, 2, .freshDisjoint ⟨0, 0⟩ .valueFreshAfterReceiver⟩) }
  let st4 : ExecState :=
    { st3 with
      idx := 4, ownedMult := stepRetainMult fix3aNonEmptyStrongFn st3.ownedMult (.reg 0),
      heap := stepRetainHeap st3.heap (.ptr 0) }
  let st5 : ExecState :=
    { st4 with
      idx := 5, ownedMult := stepReleaseMult fix3aNonEmptyStrongFn st4.ownedMult (.reg 0),
      heap := stepReleaseHeap twoSlotTG st4.heap (.ptr 0) }
  let st6 : ExecState :=
    { st5 with
      idx := 6, ownedMult := stepReleaseMult fix3aNonEmptyStrongFn st5.ownedMult (.reg 1),
      heap := stepReleaseHeap twoSlotTG st5.heap (.ptr 1) }
  let st7 : ExecState := { st6 with returned := some (.ptr 0) }
  have hs0 : CoreStep twoSlotTG emptyCallOracle true fix3aNonEmptyStrongFn st0 st1 :=
    CoreStep.alloc rfl rfl rfl rfl rfl (by decide)
  have hs1 : CoreStep twoSlotTG emptyCallOracle true fix3aNonEmptyStrongFn st1 st2 :=
    CoreStep.alloc rfl rfl rfl rfl rfl (by decide)
  have hs2 : CoreStep twoSlotTG emptyCallOracle true fix3aNonEmptyStrongFn st2 st3 :=
    CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := emptyCallOracle) (elideMode := true)
      (fn := fix3aNonEmptyStrongFn) (st := st2) rfl rfl rfl rfl rfl rfl
  have hs3 : CoreStep twoSlotTG emptyCallOracle true fix3aNonEmptyStrongFn st3 st4 :=
    CoreStep.retain (TG := twoSlotTG) (oracle := emptyCallOracle) (elideMode := true)
      (fn := fix3aNonEmptyStrongFn) (st := st3) rfl rfl rfl rfl rfl
  have hs4 : CoreStep twoSlotTG emptyCallOracle true fix3aNonEmptyStrongFn st4 st5 :=
    CoreStep.release (TG := twoSlotTG) (oracle := emptyCallOracle) (elideMode := true)
      (fn := fix3aNonEmptyStrongFn) (st := st4) rfl rfl rfl rfl rfl
  have hs5 : CoreStep twoSlotTG emptyCallOracle true fix3aNonEmptyStrongFn st5 st6 :=
    CoreStep.release (TG := twoSlotTG) (oracle := emptyCallOracle) (elideMode := true)
      (fn := fix3aNonEmptyStrongFn) (st := st5) rfl rfl rfl rfl rfl
  have hs6 : CoreStep twoSlotTG emptyCallOracle true fix3aNonEmptyStrongFn st6 st7 :=
    CoreStep.ret rfl rfl rfl rfl rfl
  let tr₁ := [st0, st1, st2, st3, st4, st5, st6, st7]
  have ht₁ : CoreTrace twoSlotTG emptyCallOracle true fix3aNonEmptyStrongFn tr₁ :=
    CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st5])
      (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4])
        (CoreTrace.snoc (tr := [st0, st1, st2, st3])
          (CoreTrace.snoc (tr := [st0, st1, st2])
            (CoreTrace.snoc (tr := [st0, st1])
              (CoreTrace.snoc (tr := [st0])
                (CoreTrace.snoc (tr := []) (CoreTrace.single st0) hs0)
                hs1) hs2) hs3) hs4) hs5) hs6
  obtain ⟨tr₂, ρ_final, ht₂, hhd₂, hsched, _, _, _, hne₁, hne₂, hlast_iso, _, _⟩ :=
    theorem_2B_checked_async_gc_obs_iso_sched_checked_to_forced
      fix3aNonEmptyStrongFn_checked fix3aNonEmptyStrongFn_strong twoSlotFS_strongSlotsTyped
      emptyCallOracle_sound emptyCallOracle_extra emptyCallOracle_isoSound
      ht₁ fix3aInitExec_initFrameInv fix3aInitExec_initFrameInv
      (ExecReachObsIsoFn.refl twoSlotTG fix3aNonEmptyStrongFn fix3aInitExec)
      rightSched
  have hret1 : (tr₁.getLast hne₁).returned = some (.ptr 0) := rfl
  have hret2 : (tr₂.getLast hne₂).returned = some (.ptr (ρ_final.fwd 0)) := by
    rw [← hlast_iso.returned_iso, hret1]; rfl
  exact ⟨tr₁, tr₂, ρ_final, ht₁, ht₂, rfl, hhd₂, rfl, hsched, hne₁, hne₂, hret1, hret2⟩

end Fix3AScheduleBidirectionalSection

/-! ## 13. Third Admissible Strategy `keepAIfDrainedOp` and
         9-Pair `a ∈ S_old` Exact Membership Iff Characterization -/

section Fix3AWeakNinePairsSection

/-! ### 13.1 Admissible Survivor Operators on the 2-Object Cycle (`keepAIfDrainedOp`, `keepAOnlyOp`, `keepBOnlyOp`) -/

/-- Pure 2-object cycle shape predicate on `{0, 1}`: `D = {0, 1}` and every edge of `G_heap[D]`
    goes strictly between `0` and `1` (no self-loops). -/
def isTwoObjPureCycle (σ : SafeState) (D : ObjId → Prop) : Prop :=
  (∀ v, D v ↔ v = 0 ∨ v = 1) ∧
  (∀ e ∈ (σ.G_heap twoSlotTG).edges, D e.src → D e.dst →
    (e.src = 0 ∧ e.dst = 1) ∨ (e.src = 1 ∧ e.dst = 0))

private theorem isDFVS_congr {V E : Type _} [DecidableEq V] [DecidableEq E]
    (G : MultiGraph V E) {P Q : V → Prop} [dP : DecidablePred P] [dQ : DecidablePred Q]
    (heq : P = Q) (h : @IsDFVS V E _ _ G P dP) : @IsDFVS V E _ _ G Q dQ := by
  subst heq
  rw [Subsingleton.elim dQ dP]
  exact h

/-- Third admissible survivor strategy `keepAIfDrainedOp`:
    on the pure 2-object cycle `0 <-> 1`, retains `{0}` when `0 ∈ W₀` and `{1}` otherwise
    (never retaining both `{0, 1}`!); falls back to `baseSurvivorOp twoSlotTG` on all other graphs. -/
noncomputable def keepAIfDrainedSelect (σ : SafeState)
    (W0 D S_old1 : ObjId → Prop) (v : ObjId) : Prop :=
  letI : Decidable (isTwoObjPureCycle σ D) := Classical.propDecidable _
  letI : Decidable (W0 0) := Classical.propDecidable _
  if isTwoObjPureCycle σ D then
    (if W0 0 then v = 0 else v = 1)
  else
    baseSurvivorSelect twoSlotTG σ W0 D S_old1 v

/-- `keepAIfDrainedOp` is a fully admissible `SurvivorOperator twoSlotTG` (`subset_D` + `IsDFVS`). -/
noncomputable def keepAIfDrainedOp : SurvivorOperator twoSlotTG where
  select := keepAIfDrainedSelect
  subset_D := by
    intro σ W0 D S_old1 hwf hD_cyc v hv
    unfold keepAIfDrainedSelect at hv
    by_cases h2 : isTwoObjPureCycle σ D
    · simp only [h2, ite_true] at hv
      by_cases hw0 : W0 0
      · simp only [hw0, ite_true] at hv; subst hv; exact (h2.1 0).mpr (Or.inl rfl)
      · simp only [hw0, ite_false] at hv; subst hv; exact (h2.1 1).mpr (Or.inr rfl)
    · simp only [h2, ite_false] at hv
      exact (baseSurvivorOp twoSlotTG).subset_D σ W0 D S_old1 hwf hD_cyc v hv
  dfvs_D := by
    intro σ W0 D S_old1 dD dSel hwf hpart hD_cyc
    by_cases h2 : isTwoObjPureCycle σ D
    · intro v hcyc
      have hbad : ∀ e, e ∈ (inducedSubgraph (inducedSubgraph (σ.G_heap twoSlotTG) D)
          (fun x => ¬ keepAIfDrainedSelect σ W0 D S_old1 x)).edges → False := by
        intro e he
        obtain ⟨he0, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
        obtain ⟨he_heap, hDs, hDd⟩ := (@mem_inducedSubgraph_edges _ _ _ _ (σ.G_heap twoSlotTG) D dD e).mp he0
        rcases h2.2 e he_heap hDs hDd with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · by_cases hw0 : W0 0
          · exact hns (by unfold keepAIfDrainedSelect; simp [h2, hw0, hs])
          · exact hnd (by unfold keepAIfDrainedSelect; simp [h2, hw0, hd])
        · by_cases hw0 : W0 0
          · exact hnd (by unfold keepAIfDrainedSelect; simp [h2, hw0, hd])
          · exact hns (by unfold keepAIfDrainedSelect; simp [h2, hw0, hs])
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; exact hbad e he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; exact hbad e he
    · have hbase := @SurvivorOperator.dfvs_D twoSlotTG (baseSurvivorOp twoSlotTG)
        σ W0 D S_old1 dD (decPred _) hwf hpart hD_cyc
      have hpeq : baseSurvivorSelect twoSlotTG σ W0 D S_old1 = keepAIfDrainedSelect σ W0 D S_old1 := by
        funext x; unfold keepAIfDrainedSelect; simp [h2]
      exact @isDFVS_congr _ _ _ _ (inducedSubgraph (σ.G_heap twoSlotTG) D) _ _ (decPred _) dSel hpeq hbase

/-- Helper constructor for minimal singleton DFVS survivor operators on the pure 2-object cycle `{0, 1}`. -/
noncomputable def twoObjSingletonOp (pick : ObjId) (hpick : pick = 0 ∨ pick = 1) :
    SurvivorOperator twoSlotTG where
  select := fun σ W0 D S_old1 v =>
    letI : Decidable (isTwoObjPureCycle σ D) := Classical.propDecidable _
    if isTwoObjPureCycle σ D then v = pick else baseSurvivorSelect twoSlotTG σ W0 D S_old1 v
  subset_D := by
    intro σ W0 D S_old1 hwf hD_cyc v hv
    by_cases h2 : isTwoObjPureCycle σ D
    · simp only [h2, ite_true] at hv; rw [hv]; exact (h2.1 pick).mpr hpick
    · simp only [h2, ite_false] at hv
      exact (baseSurvivorOp twoSlotTG).subset_D σ W0 D S_old1 hwf hD_cyc v hv
  dfvs_D := by
    intro σ W0 D S_old1 dD dSel hwf hpart hD_cyc
    by_cases h2 : isTwoObjPureCycle σ D
    · intro v hcyc
      have hbad : ∀ e, e ∈ (inducedSubgraph (inducedSubgraph (σ.G_heap twoSlotTG) D)
          (fun x => ¬ (letI : Decidable (isTwoObjPureCycle σ D) := Classical.propDecidable _
            if isTwoObjPureCycle σ D then x = pick else baseSurvivorSelect twoSlotTG σ W0 D S_old1 x))).edges → False := by
        intro e he
        obtain ⟨he0, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
        obtain ⟨he_heap, hDs, hDd⟩ := (@mem_inducedSubgraph_edges _ _ _ _ (σ.G_heap twoSlotTG) D dD e).mp he0
        rcases h2.2 e he_heap hDs hDd with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hpick with rfl | rfl
        · exact hns (by simp [h2, hs])
        · exact hnd (by simp [h2, hd])
        · exact hnd (by simp [h2, hd])
        · exact hns (by simp [h2, hs])
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; exact hbad e he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; exact hbad e he
    · have hbase := @SurvivorOperator.dfvs_D twoSlotTG (baseSurvivorOp twoSlotTG)
        σ W0 D S_old1 dD (decPred _) hwf hpart hD_cyc
      have hpeq : baseSurvivorSelect twoSlotTG σ W0 D S_old1 =
          (fun x => letI : Decidable (isTwoObjPureCycle σ D) := Classical.propDecidable _
            if isTwoObjPureCycle σ D then x = pick else baseSurvivorSelect twoSlotTG σ W0 D S_old1 x) := by
        funext x; simp [h2]
      exact @isDFVS_congr _ _ _ _ (inducedSubgraph (σ.G_heap twoSlotTG) D) _ _ (decPred _) dSel hpeq hbase

/-- Admissible survivor operator retaining `{0}` (`a` only) on the pure 2-object cycle `{0, 1}`. -/
noncomputable def keepAOnlyOp : SurvivorOperator twoSlotTG := twoObjSingletonOp 0 (Or.inl rfl)

/-- Admissible survivor operator retaining `{1}` (`b` only) on the pure 2-object cycle `{0, 1}`. -/
noncomputable def keepBOnlyOp : SurvivorOperator twoSlotTG := twoObjSingletonOp 1 (Or.inr rfl)

/-! ### 13.2 Exhaustive 3-Choice Classification of Admissible Round-1 Operators on `twoObjHeap3_{chk,frc}` -/

/-- The three non-empty admissible DFVS survivor subsets of `{0, 1}` on the 2-object cycle `0 <-> 1`. -/
inductive TwoObjSurvivorChoice where
  | onlyA   -- `{0}` (`sOld = [0]`, `0 ∈ sOld`)
  | onlyB   -- `{1}` (`sOld = [1]`, `0 ∉ sOld`)
  | bothAB  -- `{0, 1}` (`sOld = [1, 0]`, `0 ∈ sOld`)
  deriving DecidableEq, Repr

def TwoObjSurvivorChoice.pred : TwoObjSurvivorChoice → ObjId → Prop
  | .onlyA, v => v = 0
  | .onlyB, v => v = 1
  | .bothAB, v => v = 0 ∨ v = 1

instance (c : TwoObjSurvivorChoice) : DecidablePred c.pred := by
  intro v; cases c <;> unfold TwoObjSurvivorChoice.pred <;> infer_instance

/-- Membership of `a = 0` in the post-Round-1 old witness set `S_old`. -/
def TwoObjSurvivorChoice.containsA : TwoObjSurvivorChoice → Bool
  | .onlyA => true
  | .onlyB => false
  | .bothAB => true

/-- Concrete admissible `SurvivorOperator twoSlotTG` realizing each of the 3 choices on `{0, 1}`. -/
noncomputable def TwoObjSurvivorChoice.toOp : TwoObjSurvivorChoice → SurvivorOperator twoSlotTG
  | .onlyA => keepAOnlyOp
  | .onlyB => keepBOnlyOp
  | .bothAB => allSurvivorOp twoSlotTG

/-- All 9 ordered combinations `{ [0], [1], [0, 1] } × { [0], [1], [0, 1] }`. -/
def allTwoObjSurvivorPairs : List (TwoObjSurvivorChoice × TwoObjSurvivorChoice) :=
  [ (.onlyA, .onlyA), (.onlyA, .onlyB), (.onlyA, .bothAB),
    (.onlyB, .onlyA), (.onlyB, .onlyB), (.onlyB, .bothAB),
    (.bothAB, .onlyA), (.bothAB, .onlyB), (.bothAB, .bothAB) ]

private theorem twoObjHeap3_MD_char (em : Bool) :
    let σ3 := if em then twoObjHeap3_chk else twoObjHeap3_frc
    WF twoSlotTG σ3 ∧
    (σ3.G_heap twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩] ∧
    (σ3.G_cyc twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩] ∧
    (∀ v, markGrayM twoSlotTG σ3 (roundSeeds twoSlotTG σ3 true (fun _ => False)) v ↔ (v = 0 ∨ v = 1)) ∧
    (letI : DecidablePred (markGrayM twoSlotTG σ3 (roundSeeds twoSlotTG σ3 true (fun _ => False))) := decPred _
     ∀ v, rescueD twoSlotTG σ3 (markGrayM twoSlotTG σ3 (roundSeeds twoSlotTG σ3 true (fun _ => False))) v ↔ (v = 0 ∨ v = 1)) := by
  obtain ⟨hwf_c, hwf_f, _, _⟩ := twoObjHeap3_wf_and_majorGC
  cases em with
  | true =>
    dsimp only [ite_true]
    have hE : (twoObjHeap3_chk.G_heap twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩] := by decide
    have hEc : (twoObjHeap3_chk.G_cyc twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩] := by decide
    have hsn : twoObjHeap3_chk.sNew = [1] := by decide
    have hso : twoObjHeap3_chk.sOld = [] := by decide
    have hM : ∀ v, markGrayM twoSlotTG twoObjHeap3_chk
        (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False)) v ↔ (v = 0 ∨ v = 1) := by
      intro v; constructor
      · rintro ⟨s, hs, _, hreach⟩
        have hs1 : s = 1 := by
          rcases hs with (h1 | h2) | ⟨hF, _⟩
          · rw [hsn] at h1; simp at h1; exact h1
          · rw [hso] at h2; cases h2
          · cases hF
        have hwalk : ∀ a b, Reach (twoObjHeap3_chk.G_cyc twoSlotTG) a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
          intro a b hr; induction hr with
          | refl => exact id
          | step hadj _ ih =>
            intro _; obtain ⟨e, he, _, hd⟩ := hadj; rw [hEc] at he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> apply ih <;> simp [hd.symm]
        exact hwalk s v hreach (Or.inr hs1)
      · rintro (rfl | rfl)
        · exact ⟨1, Or.inl (Or.inl (by rw [hsn]; decide)), by decide,
            Reach.single ⟨⟨1, 0, 0⟩, by rw [hEc]; decide, rfl, rfl⟩⟩
        · exact ⟨1, Or.inl (Or.inl (by rw [hsn]; decide)), by decide, Reach.refl 1⟩
    letI : DecidablePred (markGrayM twoSlotTG twoObjHeap3_chk
        (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))) := decPred _
    have hD : ∀ v, rescueD twoSlotTG twoObjHeap3_chk
        (markGrayM twoSlotTG twoObjHeap3_chk (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))) v ↔
        (v = 0 ∨ v = 1) := by
      intro v; constructor
      · intro h; exact (hM v).mp (rescueD_subset_M h)
      · rintro (rfl | rfl)
        · have htr : trialRc twoSlotTG twoObjHeap3_chk
              (markGrayM twoSlotTG twoObjHeap3_chk (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))) 0 > 0 := by
            rw [lemma_2_5_trialRc_exact hwf_c ((hM 0).mpr (Or.inl rfl))]
            have : twoObjHeap3_chk.roots 0 = 1 := by decide
            omega
          exact rescueD0_subset_rescueD ⟨(hM 0).mpr (Or.inl rfl), htr⟩
        · have htr : trialRc twoSlotTG twoObjHeap3_chk
              (markGrayM twoSlotTG twoObjHeap3_chk (roundSeeds twoSlotTG twoObjHeap3_chk true (fun _ => False))) 1 > 0 := by
            rw [lemma_2_5_trialRc_exact hwf_c ((hM 1).mpr (Or.inr rfl))]
            have : twoObjHeap3_chk.roots 1 = 1 := by decide
            omega
          exact rescueD0_subset_rescueD ⟨(hM 1).mpr (Or.inr rfl), htr⟩
    exact ⟨hwf_c, hE, hEc, hM, hD⟩
  | false =>
    dsimp only [Bool.false_eq_true, ite_false]
    have hE : (twoObjHeap3_frc.G_heap twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩] := by decide
    have hEc : (twoObjHeap3_frc.G_cyc twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩] := by decide
    have hsn : twoObjHeap3_frc.sNew = [1, 0] := by decide
    have hso : twoObjHeap3_frc.sOld = [] := by decide
    have hM : ∀ v, markGrayM twoSlotTG twoObjHeap3_frc
        (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False)) v ↔ (v = 0 ∨ v = 1) := by
      intro v; constructor
      · rintro ⟨s, hs, _, hreach⟩
        have hs01 : s = 0 ∨ s = 1 := by
          rcases hs with (h1 | h2) | ⟨hF, _⟩
          · rw [hsn] at h1; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            exact h1.elim Or.inr Or.inl
          · rw [hso] at h2; cases h2
          · cases hF
        have hwalk : ∀ a b, Reach (twoObjHeap3_frc.G_cyc twoSlotTG) a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
          intro a b hr; induction hr with
          | refl => exact id
          | step hadj _ ih =>
            intro _; obtain ⟨e, he, _, hd⟩ := hadj; rw [hEc] at he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> apply ih <;> simp [hd.symm]
        exact hwalk s v hreach hs01
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl (Or.inl (by rw [hsn]; decide)), by decide, Reach.refl 0⟩
        · exact ⟨1, Or.inl (Or.inl (by rw [hsn]; decide)), by decide, Reach.refl 1⟩
    letI : DecidablePred (markGrayM twoSlotTG twoObjHeap3_frc
        (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))) := decPred _
    have hD : ∀ v, rescueD twoSlotTG twoObjHeap3_frc
        (markGrayM twoSlotTG twoObjHeap3_frc (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))) v ↔
        (v = 0 ∨ v = 1) := by
      intro v; constructor
      · intro h; exact (hM v).mp (rescueD_subset_M h)
      · rintro (rfl | rfl)
        · have htr : trialRc twoSlotTG twoObjHeap3_frc
              (markGrayM twoSlotTG twoObjHeap3_frc (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))) 0 > 0 := by
            rw [lemma_2_5_trialRc_exact hwf_f ((hM 0).mpr (Or.inl rfl))]
            have : twoObjHeap3_frc.roots 0 = 1 := by decide
            omega
          exact rescueD0_subset_rescueD ⟨(hM 0).mpr (Or.inl rfl), htr⟩
        · have htr : trialRc twoSlotTG twoObjHeap3_frc
              (markGrayM twoSlotTG twoObjHeap3_frc (roundSeeds twoSlotTG twoObjHeap3_frc true (fun _ => False))) 1 > 0 := by
            rw [lemma_2_5_trialRc_exact hwf_f ((hM 1).mpr (Or.inr rfl))]
            have : twoObjHeap3_frc.roots 1 = 1 := by decide
            omega
          exact rescueD0_subset_rescueD ⟨(hM 1).mpr (Or.inr rfl), htr⟩
    exact ⟨hwf_f, hE, hEc, hM, hD⟩

/-- **Universal Round-1 Classification**: EVERY admissible `U : SurvivorOperator twoSlotTG` run at
    Step ② (`MajorGC`) on `twoObjHeap3_chk` (`em = true`) or `twoObjHeap3_frc` (`em = false`)
    produces `phase2bState σ3 true c.pred` for one of the exact 3 non-empty choices
    `c ∈ {onlyA, onlyB, bothAB}` (`sOld ∈ {[0], [1], [1, 0]}`). -/
theorem twoObjHeap3_any_admissible_majorGC (em : Bool) (U : SurvivorOperator twoSlotTG) :
    let σ3 := if em then twoObjHeap3_chk else twoObjHeap3_frc
    ∃ c : TwoObjSurvivorChoice,
      (majorGC twoSlotTG U σ3).1 = phase2bState σ3 true c.pred ∧
      (0 ∈ (majorGC twoSlotTG U σ3).1.sOld ↔ c.containsA = true) := by
  intro σ3
  obtain ⟨hwf3, hE, _, hM, hD⟩ := twoObjHeap3_MD_char em
  let M := markGrayM twoSlotTG σ3 (roundSeeds twoSlotTG σ3 true (fun _ => False))
  letI dM : DecidablePred M := decPred M
  let D := rescueD twoSlotTG σ3 M
  letI dD : DecidablePred D := decPred D
  let sel := U.select σ3 (roundW0 σ3 true) D (roundSOld1 σ3 true)
  letI dSel : DecidablePred sel := decPred sel
  have hD_cyc : ∀ v, D v → σ3.isCycObj twoSlotTG v = true := fun v hv =>
    markGrayM_subset_cyc (rescueD_subset_M hv)
  have hsub : ∀ v, sel v → v = 0 ∨ v = 1 := fun v hv =>
    (hD v).mp (U.subset_D σ3 (roundW0 σ3 true) D (roundSOld1 σ3 true) hwf3 hD_cyc v hv)
  have hne : sel 0 ∨ sel 1 :=
    Classical.byContradiction fun hnone => by
      have hns0 : ¬ sel 0 := fun h => hnone (Or.inl h)
      have hns1 : ¬ sel 1 := fun h => hnone (Or.inr h)
      have hdfvs := @SurvivorOperator.dfvs_D twoSlotTG U σ3 (roundW0 σ3 true) D (roundSOld1 σ3 true)
        dD dSel hwf3 (fun v => by simp [roundW0, roundSOld1]) hD_cyc
      have he01 : ⟨0, 0, 1⟩ ∈ (inducedSubgraph (inducedSubgraph (σ3.G_heap twoSlotTG) D) (fun x => ¬ sel x)).edges := by
        refine mem_inducedSubgraph_edges.mpr ⟨?_, hns0, hns1⟩
        exact (@mem_inducedSubgraph_edges _ _ _ _ (σ3.G_heap twoSlotTG) D dD ⟨0, 0, 1⟩).mpr
          ⟨by rw [hE]; decide, (hD 0).mpr (Or.inl rfl), (hD 1).mpr (Or.inr rfl)⟩
      have he10 : ⟨1, 0, 0⟩ ∈ (inducedSubgraph (inducedSubgraph (σ3.G_heap twoSlotTG) D) (fun x => ¬ sel x)).edges := by
        refine mem_inducedSubgraph_edges.mpr ⟨?_, hns1, hns0⟩
        exact (@mem_inducedSubgraph_edges _ _ _ _ (σ3.G_heap twoSlotTG) D dD ⟨1, 0, 0⟩).mpr
          ⟨by rw [hE]; decide, (hD 1).mpr (Or.inr rfl), (hD 0).mpr (Or.inl rfl)⟩
      exact hdfvs 0 (ReachPlus.step ⟨⟨0, 0, 1⟩, he01, rfl, rfl⟩ (ReachPlus.single ⟨⟨1, 0, 0⟩, he10, rfl, rfl⟩))
  have hchoice : ∃ c : TwoObjSurvivorChoice, ∀ v, sel v ↔ c.pred v := by
    by_cases h0 : sel 0
    · by_cases h1 : sel 1
      · refine ⟨.bothAB, fun v => ⟨hsub v, ?_⟩⟩
        rintro (rfl | rfl); exact h0; exact h1
      · refine ⟨.onlyA, fun v => ⟨fun hv => (hsub v hv).resolve_right (fun h => h1 (h ▸ hv)), ?_⟩⟩
        rintro rfl; exact h0
    · have h1 : sel 1 := hne.resolve_left h0
      refine ⟨.onlyB, fun v => ⟨fun hv => (hsub v hv).resolve_left (fun h => h0 (h ▸ hv)), ?_⟩⟩
      rintro rfl; exact h1
  obtain ⟨c, hc⟩ := hchoice
  have hG_emp : ∀ v ∈ σ3.liveIds, ¬ whiteGamma twoSlotTG σ3 M v :=
    fun v _ ⟨hm, hnd⟩ => hnd ((hD v).mpr ((hM v).mp hm))
  have hS_iff : ∀ v, ((roundSOld1 σ3 true v ∧ ¬ D v) ∨ sel v) ↔ c.pred v := by
    intro v; simp only [roundSOld1, ite_true, false_and, false_or]; exact hc v
  have hseed_ne : ∃ v ∈ σ3.liveIds, roundSeeds twoSlotTG σ3 true (fun _ => False) v := by
    cases em with
    | true => exact ⟨1, by decide, Or.inl (Or.inl (by decide))⟩
    | false => exact ⟨1, by decide, Or.inl (Or.inl (by decide))⟩
  have hr : collectRound twoSlotTG U σ3 true (fun _ => False) = (phase2bState σ3 true c.pred, 0, []) :=
    obs_collectRound_eval_zero U true (fun _ => False) c.pred hseed_ne hG_emp hS_iff
  have hmaj : (majorGC twoSlotTG U σ3).1 = phase2bState σ3 true c.pred := by
    have hlen : σ3.liveIds.length + 1 = 3 := by cases em <;> decide
    have hne_s : ¬ (σ3.sNew = [] ∧ σ3.sOld = []) := by cases em <;> decide
    change (majorGCFuel twoSlotTG U (σ3.liveIds.length + 1) σ3).1 = _
    rw [hlen]; unfold majorGCFuel
    simp only [hne_s, ite_false, hr, ite_true]
  refine ⟨c, hmaj, ?_⟩
  rw [hmaj]
  cases em <;> cases c <;> decide

/-- Exact evaluation of `keepAIfDrainedOp` at Step ②: retains `{1}` (`0 ∉ sOld`) on checked
    and `{0}` (`0 ∈ sOld`) on forced! -/
theorem keepAIfDrainedOp_majorGC_eval :
    (majorGC twoSlotTG keepAIfDrainedOp twoObjHeap3_chk).1 =
      phase2bState twoObjHeap3_chk true TwoObjSurvivorChoice.onlyB.pred ∧
    (majorGC twoSlotTG keepAIfDrainedOp twoObjHeap3_frc).1 =
      phase2bState twoObjHeap3_frc true TwoObjSurvivorChoice.onlyA.pred := by
  have heval : ∀ (em : Bool) (c : TwoObjSurvivorChoice),
      (em = true → c = .onlyB) → (em = false → c = .onlyA) →
      (majorGC twoSlotTG keepAIfDrainedOp (if em then twoObjHeap3_chk else twoObjHeap3_frc)).1 =
        phase2bState (if em then twoObjHeap3_chk else twoObjHeap3_frc) true c.pred := by
    intro em c hcT hcF
    let σ3 := if em then twoObjHeap3_chk else twoObjHeap3_frc
    obtain ⟨_, hE, _, hM, hD⟩ := twoObjHeap3_MD_char em
    let M := markGrayM twoSlotTG σ3 (roundSeeds twoSlotTG σ3 true (fun _ => False))
    letI dM : DecidablePred M := decPred M
    let D := rescueD twoSlotTG σ3 M
    have hpure : isTwoObjPureCycle σ3 D := by
      refine ⟨hD, fun e he _ _ => ?_⟩
      rw [hE] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp
    have hG_emp : ∀ v ∈ σ3.liveIds, ¬ whiteGamma twoSlotTG σ3 M v :=
      fun v _ ⟨hm, hnd⟩ => hnd ((hD v).mpr ((hM v).mp hm))
    have hS_iff : ∀ v, ((roundSOld1 σ3 true v ∧ ¬ D v) ∨
        keepAIfDrainedOp.select σ3 (roundW0 σ3 true) D (roundSOld1 σ3 true) v) ↔ c.pred v := by
      intro v
      simp only [roundSOld1, ite_true, false_and, false_or, keepAIfDrainedOp, keepAIfDrainedSelect, hpure, ite_true]
      cases em with
      | true =>
        have hcb := hcT rfl; subst hcb
        have hnot0 : ¬ roundW0 twoObjHeap3_chk true 0 := by
          unfold roundW0 SafeState.witnesses; decide
        simp [σ3, hnot0, TwoObjSurvivorChoice.pred]
      | false =>
        have hca := hcF rfl; subst hca
        have hhas0 : roundW0 twoObjHeap3_frc true 0 := by
          unfold roundW0 SafeState.witnesses; decide
        simp [σ3, hhas0, TwoObjSurvivorChoice.pred]
    have hseed_ne : ∃ v ∈ σ3.liveIds, roundSeeds twoSlotTG σ3 true (fun _ => False) v := by
      cases em <;> exact ⟨1, by decide, Or.inl (Or.inl (by decide))⟩
    have hr : collectRound twoSlotTG keepAIfDrainedOp σ3 true (fun _ => False) =
        (phase2bState σ3 true c.pred, 0, []) :=
      obs_collectRound_eval_zero keepAIfDrainedOp true (fun _ => False) c.pred hseed_ne hG_emp hS_iff
    have hlen : σ3.liveIds.length + 1 = 3 := by cases em <;> decide
    have hne_s : ¬ (σ3.sNew = [] ∧ σ3.sOld = []) := by cases em <;> decide
    change (majorGCFuel twoSlotTG keepAIfDrainedOp (σ3.liveIds.length + 1) σ3).1 = _
    rw [hlen]; unfold majorGCFuel
    simp only [hne_s, ite_false, hr, ite_true]
    rfl
  exact ⟨heval true .onlyB (fun _ => rfl) (fun h => by cases h),
         heval false .onlyA (fun h => by cases h) (fun _ => rfl)⟩

/-- Exact evaluation of `c.toOp` at Step ②: each `c ∈ {onlyA, onlyB, bothAB}` is realized on BOTH
    `twoObjHeap3_chk` and `twoObjHeap3_frc`. -/
theorem twoObjChoice_toOp_majorGC_eval (em : Bool) (c : TwoObjSurvivorChoice) :
    let σ3 := if em then twoObjHeap3_chk else twoObjHeap3_frc
    (majorGC twoSlotTG c.toOp σ3).1 = phase2bState σ3 true c.pred := by
  intro σ3
  obtain ⟨_, hE, _, hM, hD⟩ := twoObjHeap3_MD_char em
  let M := markGrayM twoSlotTG σ3 (roundSeeds twoSlotTG σ3 true (fun _ => False))
  letI dM : DecidablePred M := decPred M
  let D := rescueD twoSlotTG σ3 M
  have hpure : isTwoObjPureCycle σ3 D := by
    refine ⟨hD, fun e he _ _ => ?_⟩
    rw [hE] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp
  have hG_emp : ∀ v ∈ σ3.liveIds, ¬ whiteGamma twoSlotTG σ3 M v :=
    fun v _ ⟨hm, hnd⟩ => hnd ((hD v).mpr ((hM v).mp hm))
  have hS_iff : ∀ v, ((roundSOld1 σ3 true v ∧ ¬ D v) ∨
      c.toOp.select σ3 (roundW0 σ3 true) D (roundSOld1 σ3 true) v) ↔ c.pred v := by
    intro v
    cases c with
    | onlyA =>
      simp [roundSOld1, TwoObjSurvivorChoice.toOp, keepAOnlyOp, twoObjSingletonOp, hpure, TwoObjSurvivorChoice.pred]
    | onlyB =>
      simp [roundSOld1, TwoObjSurvivorChoice.toOp, keepBOnlyOp, twoObjSingletonOp, hpure, TwoObjSurvivorChoice.pred]
    | bothAB =>
      simp only [roundSOld1, ite_true, false_and, false_or, TwoObjSurvivorChoice.toOp, allSurvivorOp, TwoObjSurvivorChoice.pred]
      exact hD v
  have hseed_ne : ∃ v ∈ σ3.liveIds, roundSeeds twoSlotTG σ3 true (fun _ => False) v := by
    cases em <;> exact ⟨1, by decide, Or.inl (Or.inl (by decide))⟩
  have hr : collectRound twoSlotTG c.toOp σ3 true (fun _ => False) = (phase2bState σ3 true c.pred, 0, []) :=
    obs_collectRound_eval_zero c.toOp true (fun _ => False) c.pred hseed_ne hG_emp hS_iff
  have hlen : σ3.liveIds.length + 1 = 3 := by cases em <;> decide
  have hne_s : ¬ (σ3.sNew = [] ∧ σ3.sOld = []) := by cases em <;> decide
  change (majorGCFuel twoSlotTG c.toOp (σ3.liveIds.length + 1) σ3).1 = _
  rw [hlen]; unfold majorGCFuel
  simp only [hne_s, ite_false, hr, ite_true]

/-! ### 13.3 Uniform Post-MajorGC Trace Evaluation for All 6 `(em, choice)` Branches and ALL Admissible `U₂` -/

private def twoObjPostMajHeap (em : Bool) (c : TwoObjSurvivorChoice) : SafeState :=
  phase2bState (if em then twoObjHeap3_chk else twoObjHeap3_frc) true c.pred

private theorem twoObjPostMajHeap_freshW0 (em : Bool) (c : TwoObjSurvivorChoice) :
    (0 : WeakId) ∉ (twoObjPostMajHeap em c).weakIds := by
  cases em <;> cases c <;> decide

private theorem twoObjPostMajHeap_isArc0 (em : Bool) (c : TwoObjSurvivorChoice) :
    (twoObjPostMajHeap em c).isArc 0 = true := by
  cases em <;> cases c <;> decide

private theorem twoObj_postMaj_minorGC_eval (em : Bool) (c : TwoObjSurvivorChoice)
    (U₁ U₂ : SurvivorOperator twoSlotTG)
    (hmaj : (majorGC twoSlotTG U₁ (if em then twoObjHeap3_chk else twoObjHeap3_frc)).1 =
      twoObjPostMajHeap em c) :
    let σ4 := twoObjPostMajHeap em c
    let σ5 := (execWeakDowngradeCore σ4 0 0 (twoObjPostMajHeap_freshW0 em c) (some 1) (fun _ => none) 0).1
    let σ6 := execStoreCopy twoSlotTG σ5 0 1 (Val.ptr 1) .barrier
    let σ7 := execDropRoot twoSlotTG σ6 0
    let σ8 := execDropRoot twoSlotTG σ7 1
    let σ9 := (minorGC twoSlotTG U₂ σ8).1
    stepWeakUpgradeVal σ9 0 = (if c.containsA then .ptr 0 else .null) ∧
    (σ4.sOld = [0] ∨ σ4.sOld = [1] ∨ σ4.sOld = [1, 0]) ∧
    (0 ∈ σ4.sOld ↔ c.containsA = true) := by
  have hsOld_cases : (twoObjPostMajHeap em c).sOld = [0] ∨
      (twoObjPostMajHeap em c).sOld = [1] ∨ (twoObjPostMajHeap em c).sOld = [1, 0] := by
    cases em <;> cases c <;> decide
  have hmemA : 0 ∈ (twoObjPostMajHeap em c).sOld ↔ c.containsA = true := by
    cases em <;> cases c <;> decide
  refine ⟨?_, hsOld_cases, hmemA⟩
  cases c with
  | onlyA =>
    let σ4 := twoObjPostMajHeap em .onlyA
    let σ5 := (execWeakDowngradeCore σ4 0 0 (twoObjPostMajHeap_freshW0 em .onlyA) (some 1) (fun _ => none) 0).1
    let σ6 := execStoreCopy twoSlotTG σ5 0 1 (Val.ptr 1) .barrier
    let σ7 := execDropRoot twoSlotTG σ6 0
    let σ8 := execDropRoot twoSlotTG σ7 1
    have hsN : σ8.sNew = [] := by cases em <;> decide
    have hmin : (minorGC twoSlotTG U₂ σ8).1 = σ8 := by
      unfold minorGC
      have hemp : ∀ v ∈ σ8.liveIds, ¬ roundSeeds twoSlotTG σ8 false (fun _ => False) v := by
        intro v _ hs; rcases hs with hsn | ⟨hF, _⟩
        · simp [roundW0, hsN] at hsn
        · cases hF
      rw [obs_collectRound_eval_empty U₂ false (fun _ => False) hemp]; rfl
    change stepWeakUpgradeVal (minorGC twoSlotTG U₂ σ8).1 0 = _
    rw [hmin]; cases em <;> decide
  | bothAB =>
    let σ4 := twoObjPostMajHeap em .bothAB
    let σ5 := (execWeakDowngradeCore σ4 0 0 (twoObjPostMajHeap_freshW0 em .bothAB) (some 1) (fun _ => none) 0).1
    let σ6 := execStoreCopy twoSlotTG σ5 0 1 (Val.ptr 1) .barrier
    let σ7 := execDropRoot twoSlotTG σ6 0
    let σ8 := execDropRoot twoSlotTG σ7 1
    have hsN : σ8.sNew = [] := by cases em <;> decide
    have hmin : (minorGC twoSlotTG U₂ σ8).1 = σ8 := by
      unfold minorGC
      have hemp : ∀ v ∈ σ8.liveIds, ¬ roundSeeds twoSlotTG σ8 false (fun _ => False) v := by
        intro v _ hs; rcases hs with hsn | ⟨hF, _⟩
        · simp [roundW0, hsN] at hsn
        · cases hF
      rw [obs_collectRound_eval_empty U₂ false (fun _ => False) hemp]; rfl
    change stepWeakUpgradeVal (minorGC twoSlotTG U₂ σ8).1 0 = _
    rw [hmin]; cases em <;> decide
  | onlyB =>
    -- Here `0 ∉ σ4.sOld` (`sOld = [1]`), so `a.g = b` inserts `0 ∈ σ8.sNew`, and ANY admissible `U₂` reclaims `{0, 1}`!
    let σ4 := twoObjPostMajHeap em .onlyB
    let σ5 := (execWeakDowngradeCore σ4 0 0 (twoObjPostMajHeap_freshW0 em .onlyB) (some 1) (fun _ => none) 0).1
    let σ6 := execStoreCopy twoSlotTG σ5 0 1 (Val.ptr 1) .barrier
    let σ7 := execDropRoot twoSlotTG σ6 0
    let σ8 := execDropRoot twoSlotTG σ7 1
    have hwf3 : WF twoSlotTG (if em then twoObjHeap3_chk else twoObjHeap3_frc) := (twoObjHeap3_MD_char em).1
    have hwf4 : WF twoSlotTG σ4 := by
      change WF twoSlotTG (twoObjPostMajHeap em .onlyB)
      rw [← hmaj]; exact (theorem_2_majorGC_sound U₁ hwf3).wf'
    have hwf5 : WF twoSlotTG σ5 := by
      have hsw := theorem_1_arc_preservation hwf4.toStructural
        (MutatorStep.weakDowngrade (o := 0) (cbFresh := 0)
          (twoObjPostMajHeap_isArc0 em .onlyB) (twoObjPostMajHeap_freshW0 em .onlyB))
      have h5eq : σ5 = execWeakDowngrade σ4 0 0 (twoObjPostMajHeap_freshW0 em .onlyB) := by
        unfold σ5 execWeakDowngradeCore; split <;> rfl
      rw [h5eq]; apply hsw.toWF; intro v hcyc
      have hsub : ∀ e ∈ (inducedSubgraph ((execWeakDowngrade σ4 0 0 (twoObjPostMajHeap_freshW0 em .onlyB)).G_heap twoSlotTG)
            (fun x => ¬ (execWeakDowngrade σ4 0 0 (twoObjPostMajHeap_freshW0 em .onlyB)).witnesses x)).edges,
          e ∈ (inducedSubgraph (σ4.G_heap twoSlotTG) (fun x => ¬ σ4.witnesses x)).edges := by
        intro e he
        have hE : ((execWeakDowngrade σ4 0 0 (twoObjPostMajHeap_freshW0 em .onlyB)).G_heap twoSlotTG).edges =
            (σ4.G_heap twoSlotTG).edges := by cases em <;> decide
        have hsn1 : (execWeakDowngrade σ4 0 0 (twoObjPostMajHeap_freshW0 em .onlyB)).sNew = [] := by cases em <;> decide
        have hsn2 : σ4.sNew = [] := by cases em <;> decide
        have hso1 : (execWeakDowngrade σ4 0 0 (twoObjPostMajHeap_freshW0 em .onlyB)).sOld = [1] := by cases em <;> decide
        have hso2 : σ4.sOld = [1] := by cases em <;> decide
        obtain ⟨he0, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
        rw [hE] at he0
        refine mem_inducedSubgraph_edges.mpr ⟨he0, fun h => hns ?_, fun h => hnd ?_⟩
        · simpa [SafeState.witnesses, hsn1, hsn2, hso1, hso2] using h
        · simpa [SafeState.witnesses, hsn1, hsn2, hso1, hso2] using h
      exact hwf4.i5_dfvs v (hcyc.mono hsub)
    have ⟨r5_0, hr5_0⟩ : ∃ r, σ5.heap 0 = some r := by
      have hs := (σ5.heap_dom 0).mpr (by cases em <;> decide)
      cases h : σ5.heap 0 with | none => simp [h] at hs | some r => exact ⟨r, rfl⟩
    have hr5_0_ty : r5_0.ty = 1 := by
      have h : (σ5.heap 0).map ObjRecord.ty = some 1 := by cases em <;> decide
      rw [hr5_0] at h; exact Option.some.inj h
    have hwf6 : WF twoSlotTG σ6 :=
      (storeCopy_barrier_preserves_wf hwf5 (u := 0) (s := 1) (y := Val.ptr 1)
        hr5_0 (by rw [hr5_0_ty]; decide) (fun v hv => by cases hv; cases em <;> decide)
        (twoSlotTG_storeTypeCompat (by cases em <;> decide) (fun v hv => by cases hv; cases em <;> decide))
        (receiverExternalRootAnchor_of_direct_root (by cases em <;> decide) (by cases em <;> decide))
        (fun _ _ => by cases em <;> decide)).1
    have hdrop_wf : ∀ (σ : SafeState) (o : ObjId), WF twoSlotTG σ → σ.roots o ≥ 1 →
        (∀ e ∈ (execDropRoot twoSlotTG σ o).G_heap twoSlotTG |>.edges,
          (execDropRoot twoSlotTG σ o).witnesses e.src) →
        WF twoSlotTG (execDropRoot twoSlotTG σ o) := by
      intro σ o hwf hroot hcov
      have hsw := theorem_1_arc_preservation hwf.toStructural (MutatorStep.dropRoot hroot)
      apply hsw.toWF; intro v hcyc
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; obtain ⟨he0, hns, _⟩ := mem_inducedSubgraph_edges.mp he; exact hns (hcov e he0)
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; obtain ⟨he0, hns, _⟩ := mem_inducedSubgraph_edges.mp he; exact hns (hcov e he0)
    have hwf7 : WF twoSlotTG σ7 := hdrop_wf σ6 0 hwf6 (by cases em <;> decide) (by
      have hE : (σ7.G_heap twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩] := by cases em <;> decide
      have hsn : σ7.sNew = [0] := by cases em <;> decide
      have hso : σ7.sOld = [1] := by cases em <;> decide
      intro e he; change e ∈ (σ7.G_heap twoSlotTG).edges at he; change σ7.witnesses e.src
      rw [hE] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [SafeState.witnesses, hsn, hso])
    have hwf8 : WF twoSlotTG σ8 := hdrop_wf σ7 1 hwf7 (by cases em <;> decide) (by
      have hE : (σ8.G_heap twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩] := by cases em <;> decide
      have hsn : σ8.sNew = [0] := by cases em <;> decide
      have hso : σ8.sOld = [1] := by cases em <;> decide
      intro e he; change e ∈ (σ8.G_heap twoSlotTG).edges at he; change σ8.witnesses e.src
      rw [hE] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [SafeState.witnesses, hsn, hso])
    have h8_sNew : σ8.sNew = [0] := by cases em <;> decide
    have h8_Gheap : (σ8.G_heap twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩] := by cases em <;> decide
    have h8_Gcyc : (σ8.G_cyc twoSlotTG).edges = [⟨1, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩] := by cases em <;> decide
    have hM8 : ∀ v, markGrayM twoSlotTG σ8 (roundSeeds twoSlotTG σ8 false (fun _ => False)) v ↔ (v = 0 ∨ v = 1) := by
      intro v; constructor
      · rintro ⟨s, hs, _, hreach⟩
        have hs0 : s = 0 := by
          rcases hs with hsn | ⟨hF, _⟩
          · simp only [roundW0, Bool.false_eq_true, ite_false, h8_sNew, List.mem_cons, List.not_mem_nil, or_false] at hsn
            exact hsn
          · cases hF
        have hwalk : ∀ a b, Reach (σ8.G_cyc twoSlotTG) a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
          intro a b hr; induction hr with
          | refl => exact id
          | step hadj _ ih =>
            intro _; obtain ⟨e, he, _, hd⟩ := hadj; rw [h8_Gcyc] at he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl <;> apply ih <;> simp [hd.symm]
        exact hwalk s v hreach (Or.inl hs0)
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl (by simp [roundW0, h8_sNew]), by cases em <;> decide, Reach.refl 0⟩
        · exact ⟨0, Or.inl (by simp [roundW0, h8_sNew]), by cases em <;> decide,
            Reach.single ⟨⟨0, 0, 1⟩, by rw [h8_Gcyc]; decide, rfl, rfl⟩⟩
    letI dM8 : DecidablePred (markGrayM twoSlotTG σ8 (roundSeeds twoSlotTG σ8 false (fun _ => False))) := decPred _
    have hD8_emp : ∀ v, ¬ rescueD twoSlotTG σ8
        (markGrayM twoSlotTG σ8 (roundSeeds twoSlotTG σ8 false (fun _ => False))) v := by
      intro v ⟨d, ⟨hdM, hd_tr⟩, _⟩
      rw [lemma_2_5_trialRc_exact hwf8 hdM] at hd_tr
      have hno_ext : inDegIn (σ8.G_heap twoSlotTG)
          (fun u => ¬ markGrayM twoSlotTG σ8 (roundSeeds twoSlotTG σ8 false (fun _ => False)) u) d = 0 := by
        unfold inDegIn
        have hnil : (σ8.G_heap twoSlotTG).edges.filter (fun e => decide
            (¬ markGrayM twoSlotTG σ8 (roundSeeds twoSlotTG σ8 false (fun _ => False)) e.src ∧ e.dst = d)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro e he; rw [h8_Gheap] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq, not_and] at he ⊢
          intro hnotM _
          rcases he with rfl | rfl | rfl
          · exact hnotM ((hM8 1).mpr (Or.inr rfl))
          · exact hnotM ((hM8 0).mpr (Or.inl rfl))
          · exact hnotM ((hM8 0).mpr (Or.inl rfl))
        rw [hnil]; rfl
      have hrt0 : σ8.roots d = 0 := by rcases (hM8 d).mp hdM with rfl | rfl <;> cases em <;> decide
      omega
    have hG8_iff : ∀ v, whiteGamma twoSlotTG σ8
        (markGrayM twoSlotTG σ8 (roundSeeds twoSlotTG σ8 false (fun _ => False))) v ↔ (v = 0 ∨ v = 1) := by
      intro v; exact ⟨fun ⟨hm, _⟩ => (hM8 v).mp hm, fun hv => ⟨(hM8 v).mpr hv, hD8_emp v⟩⟩
    have hS3_iff : ∀ v,
        (((roundSOld1 σ8 false v ∧ ¬ rescueD twoSlotTG σ8
              (markGrayM twoSlotTG σ8 (roundSeeds twoSlotTG σ8 false (fun _ => False))) v) ∨
            U₂.select σ8 (roundW0 σ8 false)
              (rescueD twoSlotTG σ8 (markGrayM twoSlotTG σ8 (roundSeeds twoSlotTG σ8 false (fun _ => False))))
              (roundSOld1 σ8 false) v) ∧
          ¬ whiteGamma twoSlotTG σ8
              (markGrayM twoSlotTG σ8 (roundSeeds twoSlotTG σ8 false (fun _ => False))) v) ↔ False := by
      intro v; constructor
      · rintro ⟨h1 | h2, hnotG⟩
        · have hso : σ8.sOld = [1] := by cases em <;> decide
          have hv1 : v = 1 := by
            have := h1.1
            simp only [roundSOld1, Bool.false_eq_true, ite_false, hso, List.mem_cons, List.not_mem_nil, or_false] at this
            exact this
          exact hnotG ((hG8_iff v).mpr (Or.inr hv1))
        · exact hD8_emp v (U₂.subset_D _ _ _ _ hwf8 (fun x hx => markGrayM_subset_cyc (rescueD_subset_M hx)) v h2)
      · intro h; cases h
    have hQext : ∀ e ∈ (σ8.G_heap twoSlotTG).edges, (e.src = 0 ∨ e.src = 1) → (e.dst = 0 ∨ e.dst = 1) := by
      intro e he _; rw [h8_Gheap] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp
    have hmin : (minorGC twoSlotTG U₂ σ8).1 = phase3WhiteState σ8 false (fun _ => False) (fun v => v = 0 ∨ v = 1) := by
      unfold minorGC
      exact congrArg Prod.fst (obs_collectRound_eval_pos_no_ext U₂ false (fun _ => False)
        (fun v => v = 0 ∨ v = 1) (fun _ => False)
        ⟨0, by cases em <;> decide, Or.inl (by simp [roundW0, h8_sNew])⟩
        hG8_iff ⟨0, by cases em <;> decide, Or.inl rfl⟩ hS3_iff hQext)
    change stepWeakUpgradeVal (minorGC twoSlotTG U₂ σ8).1 0 = _
    rw [hmin]; cases em <;> decide

/-- Build the exact length-13 `CoreTrace` on `twoObjWeakMinorFn` for ANY `em : Bool` and ANY
    admissible `U₁, U₂ : SurvivorOperator twoSlotTG` (Step ② `MajorGC U₁`, Step ④ `MinorGC U₂`). -/
private theorem twoObj_single_side_trace (oracle : CallOracle) (em : Bool)
    (U₁ U₂ : SurvivorOperator twoSlotTG) :
    ∃ (tr : List ExecState) (st_postMaj st_final : ExecState) (c : TwoObjSurvivorChoice),
      CoreTrace twoSlotTG oracle em twoObjWeakMinorFn tr ∧
      tr.head? = some twoObjInitExec ∧
      tr.length = 13 ∧
      tr.getLast? = some st_final ∧
      st_postMaj.heap = (majorGC twoSlotTG U₁ (if em then twoObjHeap3_chk else twoObjHeap3_frc)).1 ∧
      st_postMaj.heap = phase2bState (if em then twoObjHeap3_chk else twoObjHeap3_frc) true c.pred ∧
      (st_postMaj.heap.sOld = [0] ∨ st_postMaj.heap.sOld = [1] ∨ st_postMaj.heap.sOld = [1, 0]) ∧
      (0 ∈ st_postMaj.heap.sOld ↔ c.containsA = true) ∧
      st_final.returned = some (if c.containsA then .ptr 0 else .null) := by
  obtain ⟨c, hmaj, _⟩ := twoObjHeap3_any_admissible_majorGC em U₁
  obtain ⟨hupg, hsOld_cases, hmemA'⟩ := twoObj_postMaj_minorGC_eval em c U₁ U₂ hmaj
  let σ2 := if em then twoObjHeap2_chk else twoObjHeap2_frc
  let σ3 := if em then twoObjHeap3_chk else twoObjHeap3_frc
  let σ4 := twoObjPostMajHeap em c
  let st0 := twoObjInitExec
  let st1 : ExecState :=
    { st0 with
      idx := 1, regs := setReg st0.regs 0 (.ptr 0), ownedMult := setMult st0.ownedMult 0 1,
      heap := twoObjHeap0, nextObj := 1 }
  let st2 : ExecState :=
    { st1 with
      idx := 2, regs := setReg st1.regs 1 (.ptr 1), ownedMult := setMult st1.ownedMult 1 1,
      heap := twoObjHeap1, nextObj := 2 }
  let st3 : ExecState :=
    { st2 with
      idx := 3, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st2.ownedMult (.reg 1) .copy,
      heap := σ2 }
  let st4 : ExecState :=
    { st3 with
      idx := 4, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st3.ownedMult (.reg 0) .copy,
      heap := σ3 }
  let st4m : ExecState := { st4 with heap := σ4 }
  let wd := execWeakDowngradeCore σ4 0 0 (twoObjPostMajHeap_freshW0 em c) (some 1) st4m.weakTys 0
  have hwd_id : wd.2.1 = 0 := by cases em <;> cases c <;> decide
  let st5 : ExecState :=
    { st4m with
      idx := 5, regs := setReg st4m.regs 2 (.weak wd.2.1),
      ownedMult := setMult st4m.ownedMult 2 0, weakTys := wd.2.2.1,
      heap := wd.1, nextWeak := wd.2.2.2 }
  let st6 : ExecState :=
    { st5 with
      idx := 6, ownedMult := stepFieldStoreMult twoObjWeakMinorFn st5.ownedMult (.reg 1) .copy,
      heap := execStoreCopy twoSlotTG wd.1 0 1 (Val.ptr 1) .barrier }
  let st7 : ExecState :=
    { st6 with
      idx := 7, ownedMult := stepReleaseMult twoObjWeakMinorFn st6.ownedMult (.reg 0),
      heap := execDropRoot twoSlotTG st6.heap 0 }
  let st8 : ExecState :=
    { st7 with
      idx := 8, ownedMult := stepReleaseMult twoObjWeakMinorFn st7.ownedMult (.reg 1),
      heap := execDropRoot twoSlotTG st7.heap 1 }
  let st8m : ExecState := { st8 with heap := (minorGC twoSlotTG U₂ st8.heap).1 }
  let st9 : ExecState :=
    { st8m with
      idx := 9, regs := setReg st8m.regs 3 (stepWeakUpgradeVal st8m.heap 0),
      ownedMult := setMult st8m.ownedMult 3 1, heap := execWeakUpgrade st8m.heap 0 }
  let st10 : ExecState := { st9 with returned := some (if c.containsA then .ptr 0 else .null) }
  have hsf_bar : ∀ σ u s v,
      stepFieldStorePtrHeap twoSlotTG em σ u s (.ptr v) .copy .barrier =
        execStoreCopy twoSlotTG σ u s (.ptr v) .barrier := by
    intro _ _ _ _; cases em <;> rfl
  have hsr : ∀ σ o, stepReleaseHeap twoSlotTG σ (.ptr o) = execDropRoot twoSlotTG σ o := fun _ _ => rfl
  have hs0 : CoreStep twoSlotTG oracle em twoObjWeakMinorFn st0 st1 := CoreStep.alloc rfl rfl rfl rfl rfl (by decide)
  have hs1 : CoreStep twoSlotTG oracle em twoObjWeakMinorFn st1 st2 := CoreStep.alloc rfl rfl rfl rfl rfl (by decide)
  have hs2 : CoreStep twoSlotTG oracle em twoObjWeakMinorFn st2 st3 := by
    have h := CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := em)
      (fn := twoObjWeakMinorFn) (st := st2) rfl rfl rfl rfl rfl rfl
    cases em <;> exact h
  have hs3 : CoreStep twoSlotTG oracle em twoObjWeakMinorFn st3 st4 := by
    have h := CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := em)
      (fn := twoObjWeakMinorFn) (st := st3) rfl rfl rfl rfl rfl rfl
    cases em <;> exact h
  have hs4 : CoreStep twoSlotTG oracle em twoObjWeakMinorFn st4 st4m := by
    have h := CoreStep.majorGC (TG := twoSlotTG) (oracle := oracle) (elideMode := em)
      (fn := twoObjWeakMinorFn) (st := st4) U₁ rfl
    have hheap : st4.heap = σ3 := rfl
    rw [hheap, hmaj] at h; exact h
  have hreg0_4m : evalOperand st4m.regs (.reg 0) = some (.ptr 0) := by
    simp [st4m, st4, st3, st2, st1, evalOperand, setReg]
  have hs5 : CoreStep twoSlotTG oracle em twoObjWeakMinorFn st4m st5 :=
    CoreStep.weakDowngradePtr rfl rfl rfl rfl rfl rfl hreg0_4m
      (twoObjPostMajHeap_isArc0 em c) (twoObjPostMajHeap_freshW0 em c)
  have hreg0 : evalOperand st5.regs (.reg 0) = some (.ptr 0) := by
    simp [st5, st4m, st4, st3, st2, st1, evalOperand, setReg]
  have hreg1 : evalOperand st5.regs (.reg 1) = some (.ptr 1) := by
    simp [st5, st4m, st4, st3, st2, evalOperand, setReg]
  have hs6 : CoreStep twoSlotTG oracle em twoObjWeakMinorFn st5 st6 := by
    have h := CoreStep.fieldStorePtr (TG := twoSlotTG) (oracle := oracle) (elideMode := em)
      (fn := twoObjWeakMinorFn) (st := st5) rfl rfl rfl rfl hreg0 hreg1
    rw [hsf_bar] at h; exact h
  have hs7 : CoreStep twoSlotTG oracle em twoObjWeakMinorFn st6 st7 := by
    have h := CoreStep.release (TG := twoSlotTG) (oracle := oracle) (elideMode := em)
      (fn := twoObjWeakMinorFn) (st := st6) rfl rfl rfl rfl hreg0
    rw [hsr] at h; exact h
  have hs8 : CoreStep twoSlotTG oracle em twoObjWeakMinorFn st7 st8 := by
    have h := CoreStep.release (TG := twoSlotTG) (oracle := oracle) (elideMode := em)
      (fn := twoObjWeakMinorFn) (st := st7) rfl rfl rfl rfl hreg1
    rw [hsr] at h; exact h
  have hs9 : CoreStep twoSlotTG oracle em twoObjWeakMinorFn st8 st8m :=
    CoreStep.minorGC (TG := twoSlotTG) (oracle := oracle) (elideMode := em)
      (fn := twoObjWeakMinorFn) (st := st8) U₂ rfl
  have hcb : evalOperand st8m.regs (.reg 2) = some (.weak 0) := by
    simp [st8m, st8, st7, st6, st5, evalOperand, setReg, hwd_id]
  have hs10 : CoreStep twoSlotTG oracle em twoObjWeakMinorFn st8m st9 := by
    have h := CoreStep.weakUpgrade (TG := twoSlotTG) (oracle := oracle) (elideMode := em)
      (fn := twoObjWeakMinorFn) (st := st8m) rfl rfl rfl rfl rfl hcb
    have hty : (StaticTy.nominal 1).isStrongPtr = true := rfl
    simpa [st9, hty] using h
  have hupg' : stepWeakUpgradeVal st8m.heap 0 = (if c.containsA then .ptr 0 else .null) := hupg
  have hs11 : CoreStep twoSlotTG oracle em twoObjWeakMinorFn st9 st10 :=
    CoreStep.ret rfl rfl rfl rfl (by simp [st9, evalOperand, setReg, hupg'])
  let tr := [st0, st1, st2, st3, st4, st4m, st5, st6, st7, st8, st8m, st9, st10]
  have ht : CoreTrace twoSlotTG oracle em twoObjWeakMinorFn tr :=
    CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m, st5, st6, st7, st8, st8m])
      (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m, st5, st6, st7, st8])
        (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m, st5, st6, st7])
          (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m, st5, st6])
            (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m, st5])
              (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4, st4m])
                (CoreTrace.snoc (tr := [st0, st1, st2, st3, st4])
                  (CoreTrace.snoc (tr := [st0, st1, st2, st3])
                    (CoreTrace.snoc (tr := [st0, st1, st2])
                      (CoreTrace.snoc (tr := [st0, st1])
                        (CoreTrace.snoc (tr := [st0])
                          (CoreTrace.snoc (tr := []) (CoreTrace.single st0) hs0)
                          hs1) hs2) hs3) hs4) hs5) hs6) hs7) hs8) hs9) hs10) hs11
  exact ⟨tr, st4m, st10, c, ht, rfl, rfl, rfl, hmaj.symm, rfl, hsOld_cases, hmemA', rfl⟩

/-! ### 13.4 Headline Theorems: `keepAIfDrainedOp` Divergence & General/9-Pair `a ∈ S_old` Iff Characterization -/

/-- **Theorem 1 — Third Admissible Strategy `keepAIfDrainedOp` Produces the Exact Same Divergence**:
    Running `twoObjWeakMinorFn` with synchronized Round-1 `MajorGC` under `keepAIfDrainedOp`
    (which retains `{1}` on checked and `{0}` on forced — NEVER retaining `{0, 1}`!) and Round-2
    `MinorGC` under **ANY** admissible `U₂ : SurvivorOperator twoSlotTG` still produces `some .null`
    (`false`) on checked vs. `some (.ptr 0)` (`true`) on forced! -/
theorem theorem_2A_twoObj_sync_minorGC_keepAIfDrainedOp_diverges (oracle : CallOracle)
    (U₂ : SurvivorOperator twoSlotTG) :
    checkFunction twoSlotTG twoSlotFS twoObjWeakMinorFn = true ∧
    ∃ (tr_chk tr_frc : List ExecState)
      (st_postMaj_chk st_postMaj_frc st_chk_final st_frc_final : ExecState),
      CoreTrace twoSlotTG oracle true twoObjWeakMinorFn tr_chk ∧
      CoreTrace twoSlotTG oracle false twoObjWeakMinorFn tr_frc ∧
      tr_chk.head? = some twoObjInitExec ∧
      tr_frc.head? = some twoObjInitExec ∧
      tr_chk.length = tr_frc.length ∧
      tr_chk.getLast? = some st_chk_final ∧
      tr_frc.getLast? = some st_frc_final ∧
      st_postMaj_chk.heap = (majorGC twoSlotTG keepAIfDrainedOp twoObjHeap3_chk).1 ∧
      st_postMaj_frc.heap = (majorGC twoSlotTG keepAIfDrainedOp twoObjHeap3_frc).1 ∧
      st_postMaj_chk.heap.sOld = [1] ∧
      0 ∉ st_postMaj_chk.heap.sOld ∧
      st_postMaj_frc.heap.sOld = [0] ∧
      0 ∈ st_postMaj_frc.heap.sOld ∧
      st_chk_final.returned = some .null ∧
      (st_chk_final.returned != some .null) = false ∧
      st_frc_final.returned = some (.ptr 0) ∧
      (st_frc_final.returned != some .null) = true ∧
      st_chk_final.returned ≠ st_frc_final.returned := by
  refine ⟨twoObjWeakMinorFn_checked, ?_⟩
  obtain ⟨hmaj_c, hmaj_f⟩ := keepAIfDrainedOp_majorGC_eval
  obtain ⟨tr_c, stM_c, stF_c, c_c, ht_c, hhd_c, hlen_c, hlast_c, hMp_c, _, _, hmem_c, hret_c⟩ :=
    twoObj_single_side_trace oracle true keepAIfDrainedOp U₂
  obtain ⟨tr_f, stM_f, stF_f, c_f, ht_f, hhd_f, hlen_f, hlast_f, hMp_f, _, _, hmem_f, hret_f⟩ :=
    twoObj_single_side_trace oracle false keepAIfDrainedOp U₂
  simp only [ite_true] at hMp_c
  simp only [Bool.false_eq_true, ite_false] at hMp_f
  have hsO_c : stM_c.heap.sOld = [1] := by rw [hMp_c, hmaj_c]; decide
  have hsO_f : stM_f.heap.sOld = [0] := by rw [hMp_f, hmaj_f]; decide
  have hnot0_c : 0 ∉ stM_c.heap.sOld := by rw [hsO_c]; decide
  have hhas0_f : 0 ∈ stM_f.heap.sOld := by rw [hsO_f]; decide
  have hcc : c_c.containsA = false := by
    cases h : c_c.containsA with
    | false => rfl
    | true => exact absurd (hmem_c.mpr h) hnot0_c
  have hcf : c_f.containsA = true := hmem_f.mp hhas0_f
  rw [hcc] at hret_c; rw [hcf] at hret_f
  refine ⟨tr_c, tr_f, stM_c, stM_f, stF_c, stF_f, ht_c, ht_f, hhd_c, hhd_f,
    hlen_c.trans hlen_f.symm, hlast_c, hlast_f, hMp_c, hMp_f, hsO_c, hnot0_c, hsO_f, hhas0_f,
    hret_c, by rw [hret_c]; rfl, hret_f, by rw [hret_f]; rfl, by rw [hret_c, hret_f]; decide⟩

/-- **Theorem 2 — General Exact Iff Characterization Across ALL Admissible Round-1 & Round-2 Operators**:
    On `twoObjWeakMinorFn`'s synchronized `MinorGC` trace, for ANY admissible Round-1 `MajorGC`
    operators `U₁_chk, U₁_frc` and ANY admissible Round-2 `MinorGC` operators `U₂_chk, U₂_frc`:
    the checked and forced weak-upgrade return outcomes differ **iff** the first `MajorGC` leaves
    `a = 0` in `sOld` on **one side only** (`(0 ∈ sOld_chk) ≠ (0 ∈ sOld_frc)`)! -/
theorem theorem_2A_twoObj_sync_minorGC_divergence_iff (oracle : CallOracle)
    (U₁_chk U₁_frc U₂_chk U₂_frc : SurvivorOperator twoSlotTG) :
    ∃ (tr_chk tr_frc : List ExecState)
      (st_postMaj_chk st_postMaj_frc st_chk_final st_frc_final : ExecState),
      CoreTrace twoSlotTG oracle true twoObjWeakMinorFn tr_chk ∧
      CoreTrace twoSlotTG oracle false twoObjWeakMinorFn tr_frc ∧
      tr_chk.head? = some twoObjInitExec ∧
      tr_frc.head? = some twoObjInitExec ∧
      tr_chk.length = tr_frc.length ∧
      tr_chk.getLast? = some st_chk_final ∧
      tr_frc.getLast? = some st_frc_final ∧
      st_postMaj_chk.heap = (majorGC twoSlotTG U₁_chk twoObjHeap3_chk).1 ∧
      st_postMaj_frc.heap = (majorGC twoSlotTG U₁_frc twoObjHeap3_frc).1 ∧
      (st_postMaj_chk.heap.sOld = [0] ∨ st_postMaj_chk.heap.sOld = [1] ∨ st_postMaj_chk.heap.sOld = [1, 0]) ∧
      (st_postMaj_frc.heap.sOld = [0] ∨ st_postMaj_frc.heap.sOld = [1] ∨ st_postMaj_frc.heap.sOld = [1, 0]) ∧
      st_chk_final.returned = some (if decide (0 ∈ st_postMaj_chk.heap.sOld) then .ptr 0 else .null) ∧
      st_frc_final.returned = some (if decide (0 ∈ st_postMaj_frc.heap.sOld) then .ptr 0 else .null) ∧
      (st_chk_final.returned ≠ st_frc_final.returned ↔
        decide (0 ∈ st_postMaj_chk.heap.sOld) ≠ decide (0 ∈ st_postMaj_frc.heap.sOld)) ∧
      (st_chk_final.returned ≠ st_frc_final.returned ↔
        (0 ∈ st_postMaj_chk.heap.sOld ↔ 0 ∉ st_postMaj_frc.heap.sOld)) := by
  obtain ⟨tr_c, stM_c, stF_c, c_c, ht_c, hhd_c, hlen_c, hlast_c, hMp_c, _, hsO_c, hmem_c, hret_c⟩ :=
    twoObj_single_side_trace oracle true U₁_chk U₂_chk
  obtain ⟨tr_f, stM_f, stF_f, c_f, ht_f, hhd_f, hlen_f, hlast_f, hMp_f, _, hsO_f, hmem_f, hret_f⟩ :=
    twoObj_single_side_trace oracle false U₁_frc U₂_frc
  have hdec_c : decide (0 ∈ stM_c.heap.sOld) = c_c.containsA := by
    cases h : c_c.containsA with
    | true => exact decide_eq_true (hmem_c.mpr h)
    | false => exact decide_eq_false (fun hm => by have := hmem_c.mp hm; rw [h] at this; cases this)
  have hdec_f : decide (0 ∈ stM_f.heap.sOld) = c_f.containsA := by
    cases h : c_f.containsA with
    | true => exact decide_eq_true (hmem_f.mpr h)
    | false => exact decide_eq_false (fun hm => by have := hmem_f.mp hm; rw [h] at this; cases this)
  have hret_c' : stF_c.returned = some (if decide (0 ∈ stM_c.heap.sOld) then .ptr 0 else .null) := by
    rw [hdec_c]; exact hret_c
  have hret_f' : stF_f.returned = some (if decide (0 ∈ stM_f.heap.sOld) then .ptr 0 else .null) := by
    rw [hdec_f]; exact hret_f
  have hiff1 : stF_c.returned ≠ stF_f.returned ↔
      decide (0 ∈ stM_c.heap.sOld) ≠ decide (0 ∈ stM_f.heap.sOld) := by
    rw [hret_c, hret_f, hdec_c, hdec_f]
    cases c_c.containsA <;> cases c_f.containsA <;> decide
  have hiff2 : stF_c.returned ≠ stF_f.returned ↔ (0 ∈ stM_c.heap.sOld ↔ 0 ∉ stM_f.heap.sOld) := by
    rw [hiff1, hdec_c, hdec_f, hmem_c, hmem_f]
    cases c_c.containsA <;> cases c_f.containsA <;> simp
  exact ⟨tr_c, tr_f, stM_c, stM_f, stF_c, stF_f, ht_c, ht_f, hhd_c, hhd_f,
    hlen_c.trans hlen_f.symm, hlast_c, hlast_f, hMp_c, hMp_f, hsO_c, hsO_f, hret_c', hret_f', hiff1, hiff2⟩

/-- **Theorem 3 — Exhaustive 9-Pair Realization & `4` Diverge / `5` Agree Exact Census**:
    Accounts for ALL `3 × 3 = 9` combinations `(c_chk, c_frc) ∈ { [0], [1], [0, 1] }²`:
    1. Every pair `(c_chk, c_frc)` is realized by explicit admissible Round-1 operators
       `(c_chk.toOp, c_frc.toOp)` on `twoObjWeakMinorFn` for ALL admissible Round-2 `MinorGC`
       operators `U₂_chk, U₂_frc`, diverging iff `c_chk.containsA ≠ c_frc.containsA`;
    2. Exact census over `allTwoObjSurvivorPairs`: total = `9`, diverging (`(0 ∈ sOld_chk) ≠ (0 ∈ sOld_frc)`) = `4`,
       agreeing (`(0 ∈ sOld_chk) = (0 ∈ sOld_frc)`) = `5`! -/
theorem theorem_2A_twoObj_nine_survivor_pairs_iff (oracle : CallOracle)
    (U₂_chk U₂_frc : SurvivorOperator twoSlotTG) :
    allTwoObjSurvivorPairs.length = 9 ∧
    (allTwoObjSurvivorPairs.filter fun p => p.1.containsA != p.2.containsA).length = 4 ∧
    (allTwoObjSurvivorPairs.filter fun p => p.1.containsA == p.2.containsA).length = 5 ∧
    (∀ p : TwoObjSurvivorChoice × TwoObjSurvivorChoice, p ∈ allTwoObjSurvivorPairs) ∧
    (∀ (c_chk c_frc : TwoObjSurvivorChoice),
      ∃ (tr_chk tr_frc : List ExecState)
        (st_postMaj_chk st_postMaj_frc st_chk_final st_frc_final : ExecState),
        CoreTrace twoSlotTG oracle true twoObjWeakMinorFn tr_chk ∧
        CoreTrace twoSlotTG oracle false twoObjWeakMinorFn tr_frc ∧
        tr_chk.head? = some twoObjInitExec ∧
        tr_frc.head? = some twoObjInitExec ∧
        tr_chk.length = tr_frc.length ∧
        tr_chk.getLast? = some st_chk_final ∧
        tr_frc.getLast? = some st_frc_final ∧
        st_postMaj_chk.heap = (majorGC twoSlotTG c_chk.toOp twoObjHeap3_chk).1 ∧
        st_postMaj_frc.heap = (majorGC twoSlotTG c_frc.toOp twoObjHeap3_frc).1 ∧
        (0 ∈ st_postMaj_chk.heap.sOld ↔ c_chk.containsA = true) ∧
        (0 ∈ st_postMaj_frc.heap.sOld ↔ c_frc.containsA = true) ∧
        (st_chk_final.returned ≠ st_frc_final.returned ↔ c_chk.containsA ≠ c_frc.containsA)) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rintro ⟨a, b⟩; cases a <;> cases b <;> decide
  · intro c_chk c_frc
    obtain ⟨tr_c, tr_f, stM_c, stM_f, stF_c, stF_f, ht_c, ht_f, hhd_c, hhd_f, hlen, hlast_c, hlast_f,
      hMp_c, hMp_f, _, _, _, _, hiff1, _⟩ :=
      theorem_2A_twoObj_sync_minorGC_divergence_iff oracle c_chk.toOp c_frc.toOp U₂_chk U₂_frc
    have hmc := twoObjChoice_toOp_majorGC_eval true c_chk
    simp only [ite_true] at hmc
    have hmf := twoObjChoice_toOp_majorGC_eval false c_frc
    simp only [Bool.false_eq_true, ite_false] at hmf
    have hmem_c : 0 ∈ stM_c.heap.sOld ↔ c_chk.containsA = true := by
      rw [hMp_c, hmc]; cases c_chk <;> decide
    have hmem_f : 0 ∈ stM_f.heap.sOld ↔ c_frc.containsA = true := by
      rw [hMp_f, hmf]; cases c_frc <;> decide
    have hdec_c : decide (0 ∈ stM_c.heap.sOld) = c_chk.containsA := by
      cases h : c_chk.containsA with
      | true => exact decide_eq_true (hmem_c.mpr h)
      | false => exact decide_eq_false (fun hm => by have := hmem_c.mp hm; rw [h] at this; cases this)
    have hdec_f : decide (0 ∈ stM_f.heap.sOld) = c_frc.containsA := by
      cases h : c_frc.containsA with
      | true => exact decide_eq_true (hmem_f.mpr h)
      | false => exact decide_eq_false (fun hm => by have := hmem_f.mp hm; rw [h] at this; cases this)
    rw [hdec_c, hdec_f] at hiff1
    exact ⟨tr_c, tr_f, stM_c, stM_f, stF_c, stF_f, ht_c, ht_f, hhd_c, hhd_f, hlen, hlast_c, hlast_f,
      hMp_c, hMp_f, hmem_c, hmem_f, hiff1⟩

end Fix3AWeakNinePairsSection

end SSCC.CoreIR
