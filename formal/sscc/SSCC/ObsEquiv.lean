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

end SSCC.CoreIR
