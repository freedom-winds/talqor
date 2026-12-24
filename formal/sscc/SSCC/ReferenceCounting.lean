import SSCC.Heap

/-!
# SSCC.ReferenceCounting — Atomic Micro-Steps, Safe-Point Deferral Gate (A1),
  Pure Acyclic `CascadeRelease`, and ARC Conservation (`Theorem 1`)

Mechanizes `formal/sscc/SPEC.md` §2:
- Macro-step deferred GC gate (`GC_DEFER_DEPTH + PENDING_GC_KIND`) enforcing Rule A1,
- Pure acyclic iterative `CascadeRelease` worklist with instrumented dirty-seed tracking
  (for Theorem 3C) and **Lemma 1.1(1)–(4)** (termination in `≤ |Q| + |E_heap|` pops and
  `≤ |V|` deallocations, structural preservation without I5 precondition, survival of
  `Reach(σ)` and self-loops, parametric DFVS preservation),
- Explicit five-micro-step decomposition (`μ_1 .. μ_5`) of `StoreCopy` and `StoreMove`,
- Complete safe-point mutator transition rules (`Alloc`, `AddRoot`, `DropRoot`, `StoreCopy`,
  `StoreMove`, `StoreMoveNullOrOOB`, `ClearSlot`, `WeakDowngrade`, `WeakUpgrade`, `WeakRelease`),
- **Theorem 1** (conservation of ARC accounting and structural invariants I1–I4, I6 across all
  aliasing configurations of `StoreCopy` and `StoreMove`, with explicit machine-checked
  external-root receiver anchoring preconditions proving `u ∈ V(σ_4)` and `u ∈ V(σ')` across `μ_4`,
  plus a concrete necessity counterexample `e4_unanchored_receiver_freed_in_micro4` and full `WF`
  restoration on `Barrier` stores).

Kernel-verified using only standard Lean 4 core logic (no holes or extra assumptions).
-/

namespace SSCC

/-! ## 2.1 Rule A1 Macro-Step Deferred GC Gate (`SPEC.md` §2.1) -/

/-- Pending deferred collection kind (`None < Minor < Major`). -/
inductive PendingGcKind where
  | none : PendingGcKind
  | minor : PendingGcKind
  | major : PendingGcKind
  deriving DecidableEq, Repr

/-- Monotone lattice join: `Major` always dominates `Minor`. -/
def PendingGcKind.merge : PendingGcKind → PendingGcKind → PendingGcKind
  | .major, _ => .major
  | _, .major => .major
  | .minor, _ => .minor
  | _, .minor => .minor
  | .none, .none => .none

/-- Thread-local Rule A1 deferred GC gate (`GC_DEFER_DEPTH + PENDING_GC_KIND`). -/
structure DeferGate where
  gcDeferDepth : Nat
  arcReleaseDepth : Nat
  inGc : Bool
  pending : PendingGcKind
  deriving DecidableEq, Repr

/-- A collection may fire strictly at an outermost safe point (`depth = 0`, not in release/GC). -/
def DeferGate.canFlush (g : DeferGate) : Bool :=
  (g.gcDeferDepth == 0) && (g.arcReleaseDepth == 0) && (!g.inGc)

def DeferGate.requestGc (g : DeferGate) (k : PendingGcKind) : DeferGate × PendingGcKind :=
  if g.canFlush then
    ({ g with pending := .none }, g.pending.merge k)
  else
    ({ g with pending := g.pending.merge k }, .none)

def DeferGate.enterMacro (g : DeferGate) : DeferGate :=
  { g with gcDeferDepth := g.gcDeferDepth + 1 }

def DeferGate.exitMacro (g : DeferGate) : DeferGate × PendingGcKind :=
  let g' := { g with gcDeferDepth := g.gcDeferDepth - 1 }
  if g'.canFlush then
    ({ g' with pending := .none }, g'.pending)
  else
    (g', .none)

theorem deferGate_blocks_nested (g : DeferGate) (k : PendingGcKind)
    (hnested : g.gcDeferDepth > 0 ∨ g.arcReleaseDepth > 0 ∨ g.inGc = true) :
    (g.requestGc k).2 = .none ∧ (g.requestGc k).1.pending = g.pending.merge k := by
  have hcf : g.canFlush = false := by
    unfold DeferGate.canFlush
    rcases hnested with h1 | h2 | h3
    · have : (g.gcDeferDepth == 0) = false := by
        cases hd : g.gcDeferDepth with
        | zero => omega
        | succ _ => rfl
      simp [this]
    · have : (g.arcReleaseDepth == 0) = false := by
        cases hd : g.arcReleaseDepth with
        | zero => omega
        | succ _ => rfl
      simp [this]
    · simp [h3]
  simp [DeferGate.requestGc, hcf]

theorem deferGate_major_dominates (k : PendingGcKind) :
    PendingGcKind.major.merge k = .major ∧ k.merge .major = .major := by
  cases k <;> exact ⟨rfl, rfl⟩

theorem deferGate_outermost_flushes (g : DeferGate)
    (h1 : g.gcDeferDepth = 1) (h2 : g.arcReleaseDepth = 0) (h3 : g.inGc = false) :
    (g.exitMacro).2 = g.pending ∧ (g.exitMacro).1.pending = .none ∧ (g.exitMacro).1.canFlush = true := by
  simp [DeferGate.exitMacro, DeferGate.canFlush, h1, h2, h3]

/-! ## 2.2 Structural Safe-Point Invariants & Pre-Release Accounting Invariant -/

/-- All global invariants of `WF` EXCEPT `(I5)` (DFVS), used for Theorem 1 (`SPEC.md` §2.4). -/
structure StructuralWF (TG : TypeGraph) (σ : SafeState) : Prop where
  slots_dom :
    ∀ o r, σ.heap o = some r → ∀ s, (r.slots s).isSome ↔ s ∈ TG.strongSlots r.ty
  i1_arc_accounting :
    ∀ o r, σ.heap o = some r → r.immortal = false →
      r.rc = inDeg (σ.G_heap TG) o + σ.roots o
  i1_immortal :
    ∀ o r, σ.heap o = some r → r.immortal = true →
      TG.isLeaf r.ty = true ∧ TG.strongSlots r.ty = [] ∧ r.hasWeak = false
  i2_live_pos :
    ∀ o r, σ.heap o = some r → r.rc ≥ 1
  i3_root_closure :
    ∀ o, σ.roots o ≥ 1 → o ∈ σ.liveIds
  i3_heap_closure :
    ∀ o r s v, σ.heap o = some r → s ∈ TG.strongSlots r.ty →
      r.slots s = some (Val.ptr v) → v ∈ σ.liveIds
  i3_weak_closure :
    ∀ cb wr, σ.weakCB cb = some wr →
      wr.weakCount ≥ 1 ∧ (∀ o, wr.target = some o → σ.isArc o = true)
  i3_weak_unique :
    ∀ o r, σ.heap o = some r →
      (r.hasWeak = true ↔
        ∃ cb wr, σ.weakCB cb = some wr ∧ wr.target = some o ∧
          ∀ cb' wr', σ.weakCB cb' = some wr' → wr'.target = some o → cb' = cb)
  i4_disjoint :
    ∀ o, ¬ (o ∈ σ.sNew ∧ o ∈ σ.sOld)
  i4_subset_cyc :
    ∀ o, σ.witnesses o → σ.isCycObj TG o = true
  i4_header_bit :
    ∀ o r, σ.heap o = some r → (r.inWitness = true ↔ σ.witnesses o)
  i6_prim_leaf_closure :
    ∀ e ∈ (σ.G_heap TG).edges, ∀ ru rv,
      σ.heap e.src = some ru → σ.heap e.dst = some rv →
      TG.isPrimLeaf ru.ty = true →
      TG.isPrimLeaf rv.ty = true ∧ TG.primDepth rv.ty < TG.primDepth ru.ty
  i6_type_graph :
    ∀ e ∈ (σ.G_heap TG).edges, ∀ ru rv,
      σ.heap e.src = some ru → σ.heap e.dst = some rv →
      TG.isPrimLeaf rv.ty = false →
      TG.isPrimLeaf ru.ty = false ∧
      ∃ b_s ∈ TG.graph.verts,
        Adj TG.graph (TG.alpha ru.ty) b_s ∧
        TG.SimulatedBy (TG.alpha rv.ty) b_s

theorem WF.toStructural {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ) :
    StructuralWF TG σ where
  slots_dom := hwf.slots_dom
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
  i6_prim_leaf_closure := hwf.i6_prim_leaf_closure
  i6_type_graph := hwf.i6_type_graph

theorem StructuralWF.toWF {TG : TypeGraph} {σ : SafeState}
    (hs : StructuralWF TG σ) (hdfvs : IsDFVS (σ.G_heap TG) σ.witnesses) : WF TG σ where
  slots_dom := hs.slots_dom
  i1_arc_accounting := hs.i1_arc_accounting
  i1_immortal := hs.i1_immortal
  i2_live_pos := hs.i2_live_pos
  i3_root_closure := hs.i3_root_closure
  i3_heap_closure := hs.i3_heap_closure
  i3_weak_closure := hs.i3_weak_closure
  i3_weak_unique := hs.i3_weak_unique
  i4_disjoint := hs.i4_disjoint
  i4_subset_cyc := hs.i4_subset_cyc
  i4_header_bit := hs.i4_header_bit
  i5_dfvs := hdfvs
  i6_prim_leaf_closure := hs.i6_prim_leaf_closure
  i6_type_graph := hs.i6_type_graph

/-- Pre-release invariant for `CascadeRelease(Q)` (`SPEC.md` Lemma 1.1):
    same as `StructuralWF`, except ARC accounting includes pending worklist multiplicity `Q.count o`
    and every entry in `Q` is a live ARC-managed object. Crucially, **(I5)** is NOT required! -/
structure PreReleaseWF (TG : TypeGraph) (σ : SafeState) (Q : List ObjId) : Prop where
  slots_dom :
    ∀ o r, σ.heap o = some r → ∀ s, (r.slots s).isSome ↔ s ∈ TG.strongSlots r.ty
  modified_accounting :
    ∀ o r, σ.heap o = some r → r.immortal = false →
      r.rc = inDeg (σ.G_heap TG) o + σ.roots o + Q.count o
  i1_immortal :
    ∀ o r, σ.heap o = some r → r.immortal = true →
      TG.isLeaf r.ty = true ∧ TG.strongSlots r.ty = [] ∧ r.hasWeak = false
  i2_live_pos :
    ∀ o r, σ.heap o = some r → r.rc ≥ 1
  i3_root_closure :
    ∀ o, σ.roots o ≥ 1 → o ∈ σ.liveIds
  i3_heap_closure :
    ∀ o r s v, σ.heap o = some r → s ∈ TG.strongSlots r.ty →
      r.slots s = some (Val.ptr v) → v ∈ σ.liveIds
  i3_weak_closure :
    ∀ cb wr, σ.weakCB cb = some wr →
      wr.weakCount ≥ 1 ∧ (∀ o, wr.target = some o → σ.isArc o = true)
  i3_weak_unique :
    ∀ o r, σ.heap o = some r →
      (r.hasWeak = true ↔
        ∃ cb wr, σ.weakCB cb = some wr ∧ wr.target = some o ∧
          ∀ cb' wr', σ.weakCB cb' = some wr' → wr'.target = some o → cb' = cb)
  i4_disjoint :
    ∀ o, ¬ (o ∈ σ.sNew ∧ o ∈ σ.sOld)
  i4_subset_cyc :
    ∀ o, σ.witnesses o → σ.isCycObj TG o = true
  i4_header_bit :
    ∀ o r, σ.heap o = some r → (r.inWitness = true ↔ σ.witnesses o)
  i6_prim_leaf_closure :
    ∀ e ∈ (σ.G_heap TG).edges, ∀ ru rv,
      σ.heap e.src = some ru → σ.heap e.dst = some rv →
      TG.isPrimLeaf ru.ty = true →
      TG.isPrimLeaf rv.ty = true ∧ TG.primDepth rv.ty < TG.primDepth ru.ty
  i6_type_graph :
    ∀ e ∈ (σ.G_heap TG).edges, ∀ ru rv,
      σ.heap e.src = some ru → σ.heap e.dst = some rv →
      TG.isPrimLeaf rv.ty = false →
      TG.isPrimLeaf ru.ty = false ∧
      ∃ b_s ∈ TG.graph.verts,
        Adj TG.graph (TG.alpha ru.ty) b_s ∧
        TG.SimulatedBy (TG.alpha rv.ty) b_s
  worklist_arc :
    ∀ z ∈ Q, σ.isArc z = true

theorem PreReleaseWF.toStructural {TG : TypeGraph} {σ : SafeState}
    (h : PreReleaseWF TG σ []) : StructuralWF TG σ where
  slots_dom := h.slots_dom
  i1_arc_accounting := fun o r hr himm => by
    have hacc := h.modified_accounting o r hr himm
    simpa using hacc
  i1_immortal := h.i1_immortal
  i2_live_pos := h.i2_live_pos
  i3_root_closure := h.i3_root_closure
  i3_heap_closure := h.i3_heap_closure
  i3_weak_closure := h.i3_weak_closure
  i3_weak_unique := h.i3_weak_unique
  i4_disjoint := h.i4_disjoint
  i4_subset_cyc := h.i4_subset_cyc
  i4_header_bit := h.i4_header_bit
  i6_prim_leaf_closure := h.i6_prim_leaf_closure
  i6_type_graph := h.i6_type_graph

/-! ## 2.3 List & Edge-Count Utilities for State Transformations -/

section ListHelpers

theorem list_filter_length_eq_of_perm_mem {α : Type} [DecidableEq α]
    {xs ys : List α} (hnd1 : xs.Nodup) (hnd2 : ys.Nodup)
    (hiff : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b t =>
      have : b ∈ ([] : List α) := (hiff b).mpr (List.mem_cons_self ..)
      cases this
  | cons a t ih =>
    rw [List.nodup_cons] at hnd1
    have ha_y : a ∈ ys := (hiff a).mp (List.mem_cons_self ..)
    let ys' := ys.filter (fun x => decide (x ≠ a))
    have hnd_y' : ys'.Nodup := list_nodup_filter hnd2 _
    have hlen_y : ys'.length + 1 = ys.length := by
      have hcomp := cardIn_add_compl ys (fun x => x = a)
      have hsing := cardIn_singleton hnd2 ha_y
      have hcong : cardIn ys (fun x => ¬ (x = a)) = ys'.length := rfl
      omega
    have hiff' : ∀ x, x ∈ t ↔ x ∈ ys' := by
      intro x
      simp only [ys', List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hxt
        have hne : x ≠ a := fun hxa => hnd1.1 (hxa ▸ hxt)
        exact ⟨(hiff x).mp (List.mem_cons_of_mem a hxt), hne⟩
      · rintro ⟨hxy, hne⟩
        cases List.mem_cons.mp ((hiff x).mpr hxy) with
        | inl hxa => exact absurd hxa hne
        | inr hxt => exact hxt
    have hrec := ih hnd1.2 hnd_y' hiff'
    simp only [List.length_cons]
    omega

theorem inDeg_eq_of_same_edges {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {G₁ G₂ : MultiGraph α ι} (hiff : ∀ e, e ∈ G₁.edges ↔ e ∈ G₂.edges) (o : α) :
    inDeg G₁ o = inDeg G₂ o := by
  unfold inDeg
  apply list_filter_length_eq_of_perm_mem
    (list_nodup_filter G₁.edges_nodup _)
    (list_nodup_filter G₂.edges_nodup _)
  intro e
  simp only [List.mem_filter, decide_eq_true_eq]
  rw [hiff e]

theorem filter_erase_length_succ {α : Type} [DecidableEq α]
    {xs : List α} (hnd : xs.Nodup) {a : α} (ha : a ∈ xs) :
    (xs.filter (fun x => decide (x ≠ a))).length + 1 = xs.length := by
  have hcomp := cardIn_add_compl xs (fun x => x = a)
  have hsing := cardIn_singleton hnd ha
  have hcong : cardIn xs (fun x => ¬ (x = a)) = (xs.filter (fun x => decide (x ≠ a))).length := rfl
  omega

theorem list_count_map_eq_filter_length {α β : Type} [DecidableEq α] [DecidableEq β]
    (xs : List α) (f : α → β) (b : β) :
    (xs.map f).count b = (xs.filter (fun x => decide (f x = b))).length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.count_cons, List.filter_cons]
    by_cases h : f a = b
    · have hbeq : (f a == b) = true := beq_iff_eq.mpr h
      have hdec : decide (f a = b) = true := decide_eq_true_eq.mpr h
      rw [hbeq, hdec]
      simp only [ite_true, List.length_cons]
      omega
    · have hbeq : (f a == b) = false := beq_eq_false_iff_ne.mpr h
      have hdec : decide (f a = b) = false := decide_eq_false_iff_not.mpr h
      rw [hbeq, hdec]
      simp only [Bool.false_eq_true, ite_false]
      omega

theorem list_count_eq_zero_of_not_mem {α : Type} [DecidableEq α]
    {xs : List α} {a : α} (h : a ∉ xs) : xs.count a = 0 := by
  induction xs with
  | nil => rfl
  | cons b t ih =>
    have hne : b ≠ a := fun hba => h (hba ▸ List.mem_cons_self ..)
    have ht : a ∉ t := fun hat => h (List.mem_cons_of_mem b hat)
    simp only [List.count_cons, beq_eq_false_iff_ne.mpr hne, ite_false, Bool.false_eq_true]
    exact ih ht

theorem list_count_pos_of_mem {α : Type} [DecidableEq α]
    {xs : List α} {a : α} (h : a ∈ xs) : 1 ≤ xs.count a := by
  induction xs with
  | nil => cases h
  | cons b t ih =>
    simp only [List.count_cons]
    cases List.mem_cons.mp h with
    | inl hba =>
      subst hba
      simp only [beq_self_eq_true, ite_true]
      omega
    | inr hat =>
      have hrec := ih hat
      by_cases hba : b = a
      · simp [hba]
      · simp [beq_eq_false_iff_ne.mpr hba]; omega

theorem list_mem_of_count_pos {α : Type} [DecidableEq α]
    {xs : List α} {a : α} (h : 0 < xs.count a) : a ∈ xs :=
  Classical.byContradiction fun hnot => by
    have := list_count_eq_zero_of_not_mem hnot
    omega

end ListHelpers

/-! ## 2.4 State Transformation Primitives & Exact `inDeg` / `G_heap` Lemmas -/

namespace SafeState

/-- Update a single live object's record (leaving `liveIds`, `roots`, `weakCB`, `sNew`, `sOld` fixed). -/
def updateObj (σ : SafeState) (o : ObjId) (f : ObjRecord → ObjRecord) : SafeState where
  liveIds := σ.liveIds
  liveIds_nodup := σ.liveIds_nodup
  heap := fun x => if x = o then (σ.heap o).map f else σ.heap x
  heap_dom := by
    intro x
    by_cases hx : x = o
    · subst hx
      simp [σ.heap_dom x]
    · simp [hx, σ.heap_dom x]
  roots := σ.roots
  weakIds := σ.weakIds
  weakIds_nodup := σ.weakIds_nodup
  weakCB := σ.weakCB
  weakCB_dom := σ.weakCB_dom
  sNew := σ.sNew
  sNew_nodup := σ.sNew_nodup
  sOld := σ.sOld
  sOld_nodup := σ.sOld_nodup
  allocCtr := σ.allocCtr

/-- Modify only `rc` of object `o` (leaves `G_heap`, `isArc`, `isCycObj` unchanged). -/
def setRc (σ : SafeState) (o : ObjId) (rc' : Nat) : SafeState :=
  σ.updateObj o (fun r => { r with rc := rc' })

theorem setRc_G_heap_edges (TG : TypeGraph) (σ : SafeState) (o : ObjId) (rc' : Nat)
    (e : Edge ObjId SlotId) :
    e ∈ ((σ.setRc o rc').G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
  simp only [G_heap, mem_heapEdges_iff, setRc, updateObj]
  by_cases hsrc : e.src = o
  · subst hsrc
    simp only [ite_true]
    cases ho : σ.heap e.src with
    | none => simp
    | some r => simp
  · simp [hsrc]

theorem setRc_inDeg (TG : TypeGraph) (σ : SafeState) (o : ObjId) (rc' : Nat) (x : ObjId) :
    inDeg ((σ.setRc o rc').G_heap TG) x = inDeg (σ.G_heap TG) x :=
  inDeg_eq_of_same_edges (setRc_G_heap_edges TG σ o rc') x

theorem setRc_isArc (σ : SafeState) (o : ObjId) (rc' : Nat) (x : ObjId) :
    (σ.setRc o rc').isArc x = σ.isArc x := by
  unfold isArc setRc updateObj
  dsimp only
  by_cases hx : x = o
  · subst hx; simp only [ite_true]; cases σ.heap x <;> rfl
  · simp [hx]

theorem setRc_isCycObj (TG : TypeGraph) (σ : SafeState) (o : ObjId) (rc' : Nat) (x : ObjId) :
    (σ.setRc o rc').isCycObj TG x = σ.isCycObj TG x := by
  unfold isCycObj setRc updateObj
  dsimp only
  by_cases hx : x = o
  · subst hx; simp only [ite_true]; cases σ.heap x <;> rfl
  · simp [hx]

/-- Strong ARC children of `z` pushed onto worklist `Q` when `z` is deallocated. -/
def arcChildren (TG : TypeGraph) (σ : SafeState) (z : ObjId) : List ObjId :=
  ((objStrongEdges TG σ z).filter (fun e => σ.isArc e.dst)).map Edge.dst

theorem arcChildren_mem_isArc {TG : TypeGraph} {σ : SafeState} {z c : ObjId}
    (hc : c ∈ arcChildren TG σ z) : σ.isArc c = true := by
  unfold arcChildren at hc
  rw [List.mem_map] at hc
  obtain ⟨e, he, rfl⟩ := hc
  exact (List.mem_filter.mp he).2

theorem arcChildren_mem_edge {TG : TypeGraph} {σ : SafeState} {z c : ObjId}
    (_hz : z ∈ σ.liveIds) (hc : c ∈ arcChildren TG σ z) :
    ∃ e ∈ (σ.G_heap TG).edges, e.src = z ∧ e.dst = c := by
  unfold arcChildren at hc
  rw [List.mem_map] at hc
  obtain ⟨e, he, rfl⟩ := hc
  have he' := (List.mem_filter.mp he).1
  obtain ⟨hsrc, r, hr, hs, hval, hdst⟩ := mem_objStrongEdges_iff.mp he'
  exact ⟨e, mem_heapEdges_iff.mpr ⟨r, hsrc ▸ hr, hs, hval, hdst⟩, hsrc, rfl⟩

theorem arcChildren_length_le_outDeg (TG : TypeGraph) (σ : SafeState) {z : ObjId}
    (hz : z ∈ σ.liveIds) :
    (arcChildren TG σ z).length ≤ outDeg (σ.G_heap TG) z := by
  unfold arcChildren outDeg
  rw [List.length_map]
  have hle1 : ((objStrongEdges TG σ z).filter (fun e => σ.isArc e.dst)).length ≤
              (objStrongEdges TG σ z).length := List.length_filter_le _ _
  have heq : (objStrongEdges TG σ z).length =
             ((σ.G_heap TG).edges.filter (fun e => decide (e.src = z))).length := by
    apply list_filter_length_eq_of_perm_mem (nodup_objStrongEdges TG σ z)
      (list_nodup_filter (σ.G_heap TG).edges_nodup _)
    intro e
    rw [mem_objStrongEdges_iff, List.mem_filter, decide_eq_true_eq]
    simp only [G_heap, mem_heapEdges_iff]
    constructor
    · rintro ⟨rfl, r, hr, hs, hval, hdst⟩
      exact ⟨⟨r, hr, hs, hval, hdst⟩, rfl⟩
    · rintro ⟨⟨r, hr, hs, hval, hdst⟩, rfl⟩
      exact ⟨rfl, r, hr, hs, hval, hdst⟩
  omega

/-- Delete a zero-rc object `z` from `σ`: unbuffer witness, invalidate weak CB, remove from heap. -/
def deleteObj (σ : SafeState) (z : ObjId) : SafeState where
  liveIds := σ.liveIds.filter (fun x => decide (x ≠ z))
  liveIds_nodup := list_nodup_filter σ.liveIds_nodup _
  heap := fun x => if x = z then none else σ.heap x
  heap_dom := by
    intro x
    rw [List.mem_filter, decide_eq_true_eq]
    by_cases hx : x = z
    · simp [hx]
    · simp [hx, σ.heap_dom x]
  roots := σ.roots
  weakIds := σ.weakIds
  weakIds_nodup := σ.weakIds_nodup
  weakCB := fun cb => (σ.weakCB cb).map fun wr =>
    if wr.target = some z then { wr with target := none } else wr
  weakCB_dom := by
    intro cb
    simp [σ.weakCB_dom cb]
  sNew := σ.sNew.filter (fun x => decide (x ≠ z))
  sNew_nodup := list_nodup_filter σ.sNew_nodup _
  sOld := σ.sOld.filter (fun x => decide (x ≠ z))
  sOld_nodup := list_nodup_filter σ.sOld_nodup _
  allocCtr := if (σ.sOld.filter (fun x => decide (x ≠ z))).isEmpty then 0 else σ.allocCtr

theorem deleteObj_liveIds_lt {σ : SafeState} {z : ObjId} (hz : z ∈ σ.liveIds) :
    (σ.deleteObj z).liveIds.length + 1 = σ.liveIds.length :=
  filter_erase_length_succ σ.liveIds_nodup hz

theorem deleteObj_G_heap_edges (TG : TypeGraph) (σ : SafeState) (z : ObjId)
    (e : Edge ObjId SlotId) :
    e ∈ ((σ.deleteObj z).G_heap TG).edges ↔
      e ∈ (σ.G_heap TG).edges ∧ e.src ≠ z ∧ e.dst ≠ z := by
  simp only [G_heap, mem_heapEdges_iff, deleteObj, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, hs, hval, hdst_live, hdst_ne⟩
    by_cases hsrc : e.src = z
    · simp [hsrc] at hr
    · simp only [hsrc, ite_false] at hr
      exact ⟨⟨r, hr, hs, hval, hdst_live⟩, hsrc, hdst_ne⟩
  · rintro ⟨⟨r, hr, hs, hval, hdst_live⟩, hsrc_ne, hdst_ne⟩
    exact ⟨r, by simp [hsrc_ne, hr], hs, hval, hdst_live, hdst_ne⟩

theorem deleteObj_isSubgraph (TG : TypeGraph) (σ : SafeState) (z : ObjId) :
    IsSubgraph ((σ.deleteObj z).G_heap TG) (σ.G_heap TG) := by
  constructor
  · intro v hv
    exact (List.mem_filter.mp hv).1
  · intro e he
    exact ((deleteObj_G_heap_edges TG σ z e).mp he).1

theorem deleteObj_edges_length (TG : TypeGraph) (σ : SafeState) {z : ObjId}
    (hin0 : inDeg (σ.G_heap TG) z = 0) :
    ((σ.deleteObj z).G_heap TG).edges.length + outDeg (σ.G_heap TG) z =
      (σ.G_heap TG).edges.length := by
  have hno_in : ∀ e ∈ (σ.G_heap TG).edges, e.dst ≠ z := by
    intro e he hdst
    have hpos : 0 < inDeg (σ.G_heap TG) z := (inDeg_pos_iff _ _).mpr ⟨e, he, hdst⟩
    omega
  have hlen :
      ((σ.deleteObj z).G_heap TG).edges.length =
        ((σ.G_heap TG).edges.filter (fun e => decide (e.src ≠ z))).length := by
    apply list_filter_length_eq_of_perm_mem ((σ.deleteObj z).G_heap TG).edges_nodup
      (list_nodup_filter (σ.G_heap TG).edges_nodup _)
    intro e
    rw [deleteObj_G_heap_edges, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨he, hsrc, _⟩; exact ⟨he, hsrc⟩
    · rintro ⟨he, hsrc⟩; exact ⟨he, hsrc, hno_in e he⟩
  have hcomp := cardIn_add_compl (σ.G_heap TG).edges (fun e => e.src = z)
  unfold outDeg
  have h1 : cardIn (σ.G_heap TG).edges (fun e => e.src = z) =
            ((σ.G_heap TG).edges.filter (fun e => decide (e.src = z))).length := rfl
  have h2 : cardIn (σ.G_heap TG).edges (fun e => ¬ (e.src = z)) =
            ((σ.G_heap TG).edges.filter (fun e => decide (e.src ≠ z))).length := rfl
  omega

/-- Exact in-degree conservation when deleting a zero-in-degree object `z`:
    for every surviving ARC object `o ≠ z`, `inDeg(G', o) + arcChildren(z).count(o) = inDeg(G, o)`. -/
theorem deleteObj_inDeg_conservation (TG : TypeGraph) (σ : SafeState) {z o : ObjId}
    (hz : z ∈ σ.liveIds) (ho_ne : o ≠ z) (ho_arc : σ.isArc o = true) :
    inDeg ((σ.deleteObj z).G_heap TG) o + (arcChildren TG σ z).count o =
      inDeg (σ.G_heap TG) o := by
  have hsplit := inDeg_split (σ.G_heap TG) (fun v => v = z) o
  have hrem : inDeg ((σ.deleteObj z).G_heap TG) o = inDegIn (σ.G_heap TG) (fun v => ¬ (v = z)) o := by
    unfold inDeg inDegIn
    apply list_filter_length_eq_of_perm_mem
      (list_nodup_filter ((σ.deleteObj z).G_heap TG).edges_nodup _)
      (list_nodup_filter (σ.G_heap TG).edges_nodup _)
    intro e
    simp only [List.mem_filter, decide_eq_true_eq, deleteObj_G_heap_edges]
    constructor
    · rintro ⟨⟨he, hsrc, _⟩, rfl⟩; exact ⟨he, hsrc, rfl⟩
    · rintro ⟨he, hsrc, rfl⟩; exact ⟨⟨he, hsrc, ho_ne⟩, rfl⟩
  have hchild : (arcChildren TG σ z).count o = inDegIn (σ.G_heap TG) (fun v => v = z) o := by
    unfold arcChildren inDegIn
    rw [list_count_map_eq_filter_length]
    apply list_filter_length_eq_of_perm_mem
      (list_nodup_filter (list_nodup_filter (nodup_objStrongEdges TG σ z) _) _)
      (list_nodup_filter (σ.G_heap TG).edges_nodup _)
    intro e
    simp only [List.mem_filter, decide_eq_true_eq, mem_objStrongEdges_iff, G_heap, mem_heapEdges_iff]
    constructor
    · rintro ⟨⟨⟨rfl, r, hr, hs, hval, hdst⟩, _⟩, rfl⟩
      exact ⟨⟨r, hr, hs, hval, hdst⟩, rfl, rfl⟩
    · rintro ⟨⟨r, hr, hs, hval, hdst⟩, rfl, rfl⟩
      exact ⟨⟨⟨rfl, r, hr, hs, hval, hdst⟩, ho_arc⟩, rfl⟩
  omega

/-- Overwrite slot `s` of object `u` with value `y` (micro-step `μ_3`). -/
def setSlot (σ : SafeState) (u : ObjId) (s : SlotId) (y : Val) : SafeState :=
  σ.updateObj u (fun r => { r with slots := fun s' => if s' = s then some y else r.slots s' })

/-- Exact edge characterization of `setSlot`. -/
theorem setSlot_G_heap_edges (TG : TypeGraph) (σ : SafeState)
    {u : ObjId} {ru : ObjRecord} (hu : σ.heap u = some ru)
    {s : SlotId} (hs : s ∈ TG.strongSlots ru.ty) (y : Val)
    (e : Edge ObjId SlotId) :
    e ∈ ((σ.setSlot u s y).G_heap TG).edges ↔
      (e.src = u ∧ e.slot = s ∧ y = Val.ptr e.dst ∧ e.dst ∈ σ.liveIds) ∨
      (e ∈ (σ.G_heap TG).edges ∧ ¬ (e.src = u ∧ e.slot = s)) := by
  simp only [G_heap, mem_heapEdges_iff, setSlot, updateObj]
  by_cases hsrc : e.src = u
  · subst hsrc
    simp only [ite_true, hu, Option.map_some]
    by_cases hslot : e.slot = s
    · subst hslot
      simp only [Option.some.injEq, and_true, true_and, not_true_eq_false, and_false, or_false]
      constructor
      · rintro ⟨r', hr', _, hval, hdst⟩
        cases hr'
        simp only [ite_true, Option.some.injEq] at hval
        exact ⟨hval, hdst⟩
      · rintro ⟨rfl, hdst⟩
        exact ⟨_, rfl, hs, by simp, hdst⟩
    · simp only [hslot, and_false, false_and, not_false_eq_true, and_true, false_or]
      constructor
      · rintro ⟨r', hr', hs', hval, hdst⟩
        cases hr'
        simp only [hslot, ite_false] at hval
        exact ⟨ru, rfl, hs', hval, hdst⟩
      · rintro ⟨r', hr', hs', hval, hdst⟩
        cases hr'
        exact ⟨_, rfl, hs', by simp [hslot, hval], hdst⟩
  · simp only [hsrc, ite_false, false_and, not_false_eq_true, and_true, false_or]

/-- Exact in-degree conservation equation for `setSlot` (`μ_3`) covering ALL aliasing cases
    (A1/A2/A3/B1/B2/B3 including self-overwrite `y = z_old` and self-cycles `u = v`)! -/
theorem setSlot_inDeg_delta (TG : TypeGraph) (σ : SafeState)
    {u : ObjId} {ru : ObjRecord} (hu : σ.heap u = some ru)
    {s : SlotId} (hs : s ∈ TG.strongSlots ru.ty) (y : Val) (o : ObjId) :
    inDeg ((σ.setSlot u s y).G_heap TG) o +
      (if ru.slots s = some (Val.ptr o) ∧ o ∈ σ.liveIds then 1 else 0) =
    inDeg (σ.G_heap TG) o +
      (if y = Val.ptr o ∧ o ∈ σ.liveIds then 1 else 0) := by
  let eO : Edge ObjId SlotId := ⟨u, s, o⟩
  have h1 :
      inDeg ((σ.setSlot u s y).G_heap TG) o =
        cardIn ((σ.setSlot u s y).G_heap TG).edges (fun e => e.dst = o ∧ ¬ (e.src = u ∧ e.slot = s)) +
        (if y = Val.ptr o ∧ o ∈ σ.liveIds then 1 else 0) := by
    have hsplit :
        cardIn ((σ.setSlot u s y).G_heap TG).edges (fun e => e.dst = o) =
          cardIn ((σ.setSlot u s y).G_heap TG).edges (fun e => e.dst = o ∧ ¬ (e.src = u ∧ e.slot = s)) +
          cardIn ((σ.setSlot u s y).G_heap TG).edges (fun e => e.dst = o ∧ (e.src = u ∧ e.slot = s)) := by
      have hcong :
          cardIn ((σ.setSlot u s y).G_heap TG).edges (fun e => e.dst = o) =
          cardIn ((σ.setSlot u s y).G_heap TG).edges
            (fun e => (e.dst = o ∧ ¬ (e.src = u ∧ e.slot = s)) ∨
                      (e.dst = o ∧ (e.src = u ∧ e.slot = s))) :=
        cardIn_congr fun e _ => by by_cases h : e.src = u ∧ e.slot = s <;> simp [h]
      rw [hcong]
      exact cardIn_union_disjoint fun e _ ⟨hA, hB⟩ => hA.2 hB.2
    have hslot_eq :
        cardIn ((σ.setSlot u s y).G_heap TG).edges (fun e => e.dst = o ∧ (e.src = u ∧ e.slot = s)) =
          if y = Val.ptr o ∧ o ∈ σ.liveIds then 1 else 0 := by
      have hcong :
          cardIn ((σ.setSlot u s y).G_heap TG).edges (fun e => e.dst = o ∧ (e.src = u ∧ e.slot = s)) =
          cardIn ((σ.setSlot u s y).G_heap TG).edges (fun e => e = eO) :=
        cardIn_congr fun e _ => by
          cases e with | mk src sl dst =>
          simp only [eO, Edge.mk.injEq]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ => ⟨h1, h2, h3⟩⟩
      rw [hcong]
      split
      · next hy =>
        have hmem : eO ∈ ((σ.setSlot u s y).G_heap TG).edges :=
          (setSlot_G_heap_edges TG σ hu hs y eO).mpr (Or.inl ⟨rfl, rfl, hy.1, hy.2⟩)
        exact cardIn_singleton ((σ.setSlot u s y).G_heap TG).edges_nodup hmem
      · next hy =>
        exact cardIn_eq_zero_iff.mpr fun e he heq => by
          subst heq
          rcases (setSlot_G_heap_edges TG σ hu hs y eO).mp he with ⟨_, _, h1, h2⟩ | ⟨_, hnot⟩
          · exact hy ⟨h1, h2⟩
          · exact hnot ⟨rfl, rfl⟩
    change cardIn ((σ.setSlot u s y).G_heap TG).edges (fun e => e.dst = o) = _
    omega
  have h2 :
      inDeg (σ.G_heap TG) o =
        cardIn (σ.G_heap TG).edges (fun e => e.dst = o ∧ ¬ (e.src = u ∧ e.slot = s)) +
        (if ru.slots s = some (Val.ptr o) ∧ o ∈ σ.liveIds then 1 else 0) := by
    have hsplit :
        cardIn (σ.G_heap TG).edges (fun e => e.dst = o) =
          cardIn (σ.G_heap TG).edges (fun e => e.dst = o ∧ ¬ (e.src = u ∧ e.slot = s)) +
          cardIn (σ.G_heap TG).edges (fun e => e.dst = o ∧ (e.src = u ∧ e.slot = s)) := by
      have hcong :
          cardIn (σ.G_heap TG).edges (fun e => e.dst = o) =
          cardIn (σ.G_heap TG).edges
            (fun e => (e.dst = o ∧ ¬ (e.src = u ∧ e.slot = s)) ∨
                      (e.dst = o ∧ (e.src = u ∧ e.slot = s))) :=
        cardIn_congr fun e _ => by by_cases h : e.src = u ∧ e.slot = s <;> simp [h]
      rw [hcong]
      exact cardIn_union_disjoint fun e _ ⟨hA, hB⟩ => hA.2 hB.2
    have hslot_eq :
        cardIn (σ.G_heap TG).edges (fun e => e.dst = o ∧ (e.src = u ∧ e.slot = s)) =
          if ru.slots s = some (Val.ptr o) ∧ o ∈ σ.liveIds then 1 else 0 := by
      have hcong :
          cardIn (σ.G_heap TG).edges (fun e => e.dst = o ∧ (e.src = u ∧ e.slot = s)) =
          cardIn (σ.G_heap TG).edges (fun e => e = eO) :=
        cardIn_congr fun e _ => by
          cases e with | mk src sl dst =>
          simp only [eO, Edge.mk.injEq]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ => ⟨h1, h2, h3⟩⟩
      rw [hcong]
      split
      · next hold =>
        have hmem : eO ∈ (σ.G_heap TG).edges :=
          mem_heapEdges_iff.mpr ⟨ru, hu, hs, hold.1, hold.2⟩
        exact cardIn_singleton (σ.G_heap TG).edges_nodup hmem
      · next hold =>
        exact cardIn_eq_zero_iff.mpr fun e he heq => by
          subst heq
          obtain ⟨r', hr', _, hval, hdst⟩ := mem_heapEdges_iff.mp he
          rw [hu] at hr'; cases hr'
          exact hold ⟨hval, hdst⟩
    change cardIn (σ.G_heap TG).edges (fun e => e.dst = o) = _
    omega
  have hrest :
      cardIn ((σ.setSlot u s y).G_heap TG).edges (fun e => e.dst = o ∧ ¬ (e.src = u ∧ e.slot = s)) =
      cardIn (σ.G_heap TG).edges (fun e => e.dst = o ∧ ¬ (e.src = u ∧ e.slot = s)) := by
    unfold cardIn
    apply list_filter_length_eq_of_perm_mem
      (list_nodup_filter ((σ.setSlot u s y).G_heap TG).edges_nodup _)
      (list_nodup_filter (σ.G_heap TG).edges_nodup _)
    intro e
    simp only [List.mem_filter, decide_eq_true_eq, setSlot_G_heap_edges TG σ hu hs y]
    constructor
    · rintro ⟨⟨h1, h2, _, _⟩ | ⟨he, _⟩, hdst, hnot⟩
      · exact absurd ⟨h1, h2⟩ hnot
      · exact ⟨he, hdst, hnot⟩
    · rintro ⟨he, hdst, hnot⟩
      exact ⟨Or.inr ⟨he, hnot⟩, hdst, hnot⟩
  omega

/-- Root-multiset increment (`R ⊎ {o}`). -/
def incRoot (σ : SafeState) (o : ObjId) : SafeState :=
  { σ with roots := fun x => if x = o then σ.roots o + 1 else σ.roots x }

/-- Root-multiset decrement (`R \ {o}`). -/
def decRoot (σ : SafeState) (o : ObjId) : SafeState :=
  { σ with roots := fun x => if x = o then σ.roots o - 1 else σ.roots x }

/-- Witness barrier (`μ_5`): record `u ∈ S_new` and set `inWitness = true` if not yet a witness. -/
def recordWitness (σ : SafeState) (u : ObjId) : SafeState :=
  if hw : u ∈ σ.sNew ∨ u ∈ σ.sOld then σ
  else
    let σ1 := σ.updateObj u (fun r => { r with inWitness := true })
    { σ1 with
      sNew := u :: σ.sNew
      sNew_nodup := List.nodup_cons.mpr ⟨fun h => hw (Or.inl h), σ.sNew_nodup⟩ }

end SafeState

/-! ## 2.5 Pure Acyclic `CascadeRelease` Worklist & Lemma 1.1 (`SPEC.md` §2.2) -/

section CascadeReleaseSection

/-- Single pop step of iterative `CascadeRelease(Q)` (returning next state, next worklist,
    and whether an object was deallocated). -/
def cascadeStep (TG : TypeGraph) (σ : SafeState) (z : ObjId) (rest : List ObjId) :
    SafeState × List ObjId × Bool :=
  match σ.heap z with
  | none => (σ, rest, false)
  | some r =>
    if r.rc > 1 then
      (σ.setRc z (r.rc - 1), rest, false)
    else
      let children := SafeState.arcChildren TG σ z
      (σ.deleteObj z, children ++ rest, true)

/-- Fuel-bounded execution of `CascadeRelease`, recording all popped objects `popped`
    (used for Dirty-Seed CSR tracking in Theorem 3C) and total pop/deallocation counts. -/
def cascadeReleaseFuel (TG : TypeGraph) :
    Nat → SafeState → List ObjId → List ObjId → Nat → Nat →
      (SafeState × List ObjId × List ObjId × Nat × Nat)
  | 0, σ, Q, popped, pops, frees => (σ, Q, popped, pops, frees)
  | _ + 1, σ, [], popped, pops, frees => (σ, [], popped, pops, frees)
  | fuel + 1, σ, z :: rest, popped, pops, frees =>
    let (σ', Q', freed) := cascadeStep TG σ z rest
    cascadeReleaseFuel TG fuel σ' Q' (z :: popped) (pops + 1) (if freed then frees + 1 else frees)

/-- Full terminating `CascadeRelease(Q)` with exact fuel budget `|Q| + |E_heap(σ)|`. -/
def cascadeRelease (TG : TypeGraph) (σ : SafeState) (Q : List ObjId) :
    SafeState × List ObjId × Nat × Nat :=
  let fuel := Q.length + (σ.G_heap TG).edges.length
  let (σ', _, popped, pops, frees) := cascadeReleaseFuel TG fuel σ Q [] 0 0
  let dirty := popped.filter (fun u => σ'.isCycObj TG u)
  (σ', dirty, pops, frees)

/-- Single-step preservation of `PreReleaseWF`, strict potential decrease, subgraph inclusion,
    and survival of `Reach(σ)` & self-looping vertices! -/
theorem cascadeStep_preserves {TG : TypeGraph} {σ : SafeState} {z : ObjId} {rest : List ObjId}
    (hpre : PreReleaseWF TG σ (z :: rest)) :
    let res := cascadeStep TG σ z rest
    let σ' := res.1
    let Q' := res.2.1
    let freed := res.2.2
    PreReleaseWF TG σ' Q' ∧
    (Q'.length + (σ'.G_heap TG).edges.length < (z :: rest).length + (σ.G_heap TG).edges.length) ∧
    (if freed then σ'.liveIds.length + 1 = σ.liveIds.length else σ'.liveIds.length = σ.liveIds.length) ∧
    IsSubgraph (σ'.G_heap TG) (σ.G_heap TG) ∧
    σ'.roots = σ.roots ∧
    (∀ o, o ∈ σ'.liveIds → ∀ r', σ'.heap o = some r' →
      ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots) ∧
    (∀ o, o ∈ σ'.sNew ↔ o ∈ σ.sNew ∧ o ∈ σ'.liveIds) ∧
    (∀ o, o ∈ σ'.sOld ↔ o ∈ σ.sOld ∧ o ∈ σ'.liveIds) ∧
    (∀ o, SafeState.Reach_heap TG σ o → o ∈ σ'.liveIds) ∧
    (∀ u, Adj (σ.G_heap TG) u u → u ∈ σ'.liveIds) ∧
    (∀ u, u ∈ rest → u ∈ Q') ∧
    (∀ u, u ∈ σ'.liveIds → σ.isArc u = true →
      (∃ e ∈ (σ.G_heap TG).edges, e.src ∉ σ'.liveIds ∧ e.dst = u) → u ∈ Q') := by
  have hz_arc : σ.isArc z = true := hpre.worklist_arc z (List.mem_cons_self ..)
  have hz_live : z ∈ σ.liveIds := SafeState.isArc_mem_liveIds hz_arc
  have hsome_z : (σ.heap z).isSome := (σ.heap_dom z).mpr hz_live
  cases hz_heap : σ.heap z with
  | none => simp [hz_heap] at hsome_z
  | some rz =>
    have hz_nonimm : rz.immortal = false := by
      unfold SafeState.isArc at hz_arc
      rw [hz_heap] at hz_arc
      cases himm : rz.immortal with
      | false => rfl
      | true => simp [himm] at hz_arc
    have hz_acc := hpre.modified_accounting z rz hz_heap hz_nonimm
    have hz_pos := hpre.i2_live_pos z rz hz_heap
    have hcount_z : (z :: rest).count z = rest.count z + 1 := by
      simp
    by_cases hgt : rz.rc > 1
    · -- Branch 1: `rz.rc > 1`, pure acyclic `decref`, no deallocation!
      simp only [cascadeStep, hz_heap, hgt, ite_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- `PreReleaseWF TG (σ.setRc z (rz.rc - 1)) rest`
        refine {
          slots_dom := fun o r hr => by
            unfold SafeState.setRc SafeState.updateObj at hr
            by_cases ho : o = z
            · subst ho
              simp only [ite_true, hz_heap, Option.map_some, Option.some.injEq] at hr
              subst hr; exact hpre.slots_dom o rz hz_heap
            · simp only [ho, ite_false] at hr; exact hpre.slots_dom o r hr
          modified_accounting := fun o r hr himm => by
            rw [SafeState.setRc_inDeg]
            unfold SafeState.setRc SafeState.updateObj at hr
            by_cases ho : o = z
            · subst ho
              simp only [ite_true, hz_heap, Option.map_some, Option.some.injEq] at hr
              subst hr
              change rz.rc - 1 = inDeg (σ.G_heap TG) o + σ.roots o + rest.count o
              omega
            · simp only [ho, ite_false] at hr
              have hacc := hpre.modified_accounting o r hr himm
              have hcnt : (z :: rest).count o = rest.count o := by
                simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm ho)]
              change r.rc = inDeg (σ.G_heap TG) o + σ.roots o + rest.count o
              omega
          i1_immortal := fun o r hr himm => by
            unfold SafeState.setRc SafeState.updateObj at hr
            by_cases ho : o = z
            · subst ho
              simp only [ite_true, hz_heap, Option.map_some, Option.some.injEq] at hr
              subst hr; exact hpre.i1_immortal o rz hz_heap himm
            · simp only [ho, ite_false] at hr; exact hpre.i1_immortal o r hr himm
          i2_live_pos := fun o r hr => by
            unfold SafeState.setRc SafeState.updateObj at hr
            by_cases ho : o = z
            · subst ho
              simp only [ite_true, hz_heap, Option.map_some, Option.some.injEq] at hr
              subst hr; dsimp only; omega
            · simp only [ho, ite_false] at hr; exact hpre.i2_live_pos o r hr
          i3_root_closure := hpre.i3_root_closure
          i3_heap_closure := fun o r s v hr hs hval => by
            unfold SafeState.setRc SafeState.updateObj at hr
            by_cases ho : o = z
            · subst ho
              simp only [ite_true, hz_heap, Option.map_some, Option.some.injEq] at hr
              subst hr; exact hpre.i3_heap_closure o rz s v hz_heap hs hval
            · simp only [ho, ite_false] at hr; exact hpre.i3_heap_closure o r s v hr hs hval
          i3_weak_closure := fun cb wr hcb => by
            have ⟨hc, ht⟩ := hpre.i3_weak_closure cb wr hcb
            exact ⟨hc, fun o ho => by rw [SafeState.setRc_isArc]; exact ht o ho⟩
          i3_weak_unique := fun o r hr => by
            unfold SafeState.setRc SafeState.updateObj at hr
            by_cases ho : o = z
            · subst ho
              simp only [ite_true, hz_heap, Option.map_some, Option.some.injEq] at hr
              subst hr; exact hpre.i3_weak_unique o rz hz_heap
            · simp only [ho, ite_false] at hr; exact hpre.i3_weak_unique o r hr
          i4_disjoint := hpre.i4_disjoint
          i4_subset_cyc := fun o hw => by
            rw [SafeState.setRc_isCycObj]; exact hpre.i4_subset_cyc o hw
          i4_header_bit := fun o r hr => by
            unfold SafeState.setRc SafeState.updateObj at hr
            by_cases ho : o = z
            · subst ho
              simp only [ite_true, hz_heap, Option.map_some, Option.some.injEq] at hr
              subst hr; exact hpre.i4_header_bit o rz hz_heap
            · simp only [ho, ite_false] at hr; exact hpre.i4_header_bit o r hr
          i6_prim_leaf_closure := fun e he ru rv hru hrv hprim => by
            have he0 := (SafeState.setRc_G_heap_edges TG σ z (rz.rc - 1) e).mp he
            have hru' : ∃ ru0, σ.heap e.src = some ru0 ∧ ru.ty = ru0.ty := by
              unfold SafeState.setRc SafeState.updateObj at hru
              by_cases h : e.src = z
              · subst h; simp only [ite_true, hz_heap, Option.map_some, Option.some.injEq] at hru
                subst hru; exact ⟨rz, hz_heap, rfl⟩
              · simp only [h, ite_false] at hru; exact ⟨ru, hru, rfl⟩
            have hrv' : ∃ rv0, σ.heap e.dst = some rv0 ∧ rv.ty = rv0.ty := by
              unfold SafeState.setRc SafeState.updateObj at hrv
              by_cases h : e.dst = z
              · subst h; simp only [ite_true, hz_heap, Option.map_some, Option.some.injEq] at hrv
                subst hrv; exact ⟨rz, hz_heap, rfl⟩
              · simp only [h, ite_false] at hrv; exact ⟨rv, hrv, rfl⟩
            obtain ⟨ru0, hru0, htyu⟩ := hru'
            obtain ⟨rv0, hrv0, htyv⟩ := hrv'
            rw [htyu] at hprim
            rw [htyu, htyv]
            exact hpre.i6_prim_leaf_closure e he0 ru0 rv0 hru0 hrv0 hprim
          i6_type_graph := fun e he ru rv hru hrv hnp => by
            have he0 := (SafeState.setRc_G_heap_edges TG σ z (rz.rc - 1) e).mp he
            have hru' : ∃ ru0, σ.heap e.src = some ru0 ∧ ru.ty = ru0.ty := by
              unfold SafeState.setRc SafeState.updateObj at hru
              by_cases h : e.src = z
              · subst h; simp only [ite_true, hz_heap, Option.map_some, Option.some.injEq] at hru
                subst hru; exact ⟨rz, hz_heap, rfl⟩
              · simp only [h, ite_false] at hru; exact ⟨ru, hru, rfl⟩
            have hrv' : ∃ rv0, σ.heap e.dst = some rv0 ∧ rv.ty = rv0.ty := by
              unfold SafeState.setRc SafeState.updateObj at hrv
              by_cases h : e.dst = z
              · subst h; simp only [ite_true, hz_heap, Option.map_some, Option.some.injEq] at hrv
                subst hrv; exact ⟨rz, hz_heap, rfl⟩
              · simp only [h, ite_false] at hrv; exact ⟨rv, hrv, rfl⟩
            obtain ⟨ru0, hru0, htyu⟩ := hru'
            obtain ⟨rv0, hrv0, htyv⟩ := hrv'
            rw [htyv] at hnp
            rw [htyu, htyv]
            exact hpre.i6_type_graph e he0 ru0 rv0 hru0 hrv0 hnp
          worklist_arc := fun u hu => by
            rw [SafeState.setRc_isArc]; exact hpre.worklist_arc u (List.mem_cons_of_mem z hu)
        }
      · -- Potential strictly decreases (`|E|` unchanged, `|Q|` - 1)
        have hE_eq : ((σ.setRc z (rz.rc - 1)).G_heap TG).edges.length = (σ.G_heap TG).edges.length :=
          list_filter_length_eq_of_perm_mem ((σ.setRc z (rz.rc - 1)).G_heap TG).edges_nodup
            (σ.G_heap TG).edges_nodup (SafeState.setRc_G_heap_edges TG σ z (rz.rc - 1))
        simp only [List.length_cons]
        omega
      · simp [SafeState.setRc, SafeState.updateObj]
      · exact ⟨fun v hv => hv, fun e he => (SafeState.setRc_G_heap_edges TG σ z (rz.rc - 1) e).mp he⟩
      · rfl
      · intro o _ r' hr'
        unfold SafeState.setRc SafeState.updateObj at hr'
        by_cases ho : o = z
        · subst ho; simp only [ite_true, hz_heap, Option.map_some, Option.some.injEq] at hr'
          subst hr'; exact ⟨rz, hz_heap, rfl, rfl, rfl⟩
        · simp only [ho, ite_false] at hr'; exact ⟨r', hr', rfl, rfl, rfl⟩
      · intro o
        dsimp only [SafeState.setRc, SafeState.updateObj]
        constructor
        · intro h; exact ⟨h, SafeState.isCycObj_mem_liveIds (hpre.i4_subset_cyc o (Or.inl h))⟩
        · exact fun h => h.1
      · intro o
        dsimp only [SafeState.setRc, SafeState.updateObj]
        constructor
        · intro h; exact ⟨h, SafeState.isCycObj_mem_liveIds (hpre.i4_subset_cyc o (Or.inr h))⟩
        · exact fun h => h.1
      · intro o ho; exact ho.1
      · intro u hu; exact hu.src_mem
      · intro u hu; exact hu
      · intro u _ _ ⟨e, he, hsrc_not, _⟩
        exact absurd ((σ.G_heap TG).edges_valid e he).1 hsrc_not
    · -- Branch 2: `rz.rc = 1` -> `0`, deallocate `z` and enqueue `arcChildren TG σ z`!
      have hrc1 : rz.rc = 1 := by omega
      have hin0 : inDeg (σ.G_heap TG) z = 0 := by omega
      have hroot0 : σ.roots z = 0 := by omega
      have hrest0 : rest.count z = 0 := by omega
      have hz_notin_rest : z ∉ rest := fun hmem => by
        have := list_count_pos_of_mem hmem; omega
      have hno_edge_to_z : ∀ e ∈ (σ.G_heap TG).edges, e.dst ≠ z := fun e he hdst => by
        have := (inDeg_pos_iff (σ.G_heap TG) z).mpr ⟨e, he, hdst⟩; omega
      have hz_notin_children : z ∉ SafeState.arcChildren TG σ z := fun hmem => by
        obtain ⟨e, he, _, hdst⟩ := SafeState.arcChildren_mem_edge hz_live hmem
        exact hno_edge_to_z e he hdst
      simp only [cascadeStep, hz_heap, hgt, ite_false]
      let σ' := σ.deleteObj z
      let Q' := SafeState.arcChildren TG σ z ++ rest
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- `PreReleaseWF TG σ' Q'`
        refine {
          slots_dom := fun o r hr => by
            unfold SafeState.deleteObj at hr
            by_cases ho : o = z
            · simp [ho] at hr
            · simp only [ho, ite_false] at hr; exact hpre.slots_dom o r hr
          modified_accounting := fun o r hr himm => by
            unfold SafeState.deleteObj at hr
            by_cases ho : o = z
            · simp [ho] at hr
            · simp only [ho, ite_false] at hr
              have ho_arc : σ.isArc o = true := by simp [SafeState.isArc, hr, himm]
              have hacc := hpre.modified_accounting o r hr himm
              have hcons := SafeState.deleteObj_inDeg_conservation TG σ hz_live ho ho_arc
              have hcnt_old : (z :: rest).count o = rest.count o := by
                simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm ho)]
              have hcnt_new : Q'.count o = (SafeState.arcChildren TG σ z).count o + rest.count o :=
                List.count_append
              change r.rc = inDeg ((σ.deleteObj z).G_heap TG) o + σ.roots o + Q'.count o
              omega
          i1_immortal := fun o r hr himm => by
            unfold SafeState.deleteObj at hr
            by_cases ho : o = z
            · simp [ho] at hr
            · simp only [ho, ite_false] at hr; exact hpre.i1_immortal o r hr himm
          i2_live_pos := fun o r hr => by
            unfold SafeState.deleteObj at hr
            by_cases ho : o = z
            · simp [ho] at hr
            · simp only [ho, ite_false] at hr; exact hpre.i2_live_pos o r hr
          i3_root_closure := fun o ho => by
            change σ.roots o ≥ 1 at ho
            have hne : o ≠ z := fun h => by subst h; omega
            exact List.mem_filter.mpr ⟨hpre.i3_root_closure o ho, decide_eq_true_eq.mpr hne⟩
          i3_heap_closure := fun o r s v hr hs hval => by
            unfold SafeState.deleteObj at hr
            by_cases ho : o = z
            · simp [ho] at hr
            · simp only [ho, ite_false] at hr
              have hv_live := hpre.i3_heap_closure o r s v hr hs hval
              have hv_ne : v ≠ z := hno_edge_to_z ⟨o, s, v⟩
                (SafeState.mem_heapEdges_iff.mpr ⟨r, hr, hs, hval, hv_live⟩)
              exact List.mem_filter.mpr ⟨hv_live, decide_eq_true_eq.mpr hv_ne⟩
          i3_weak_closure := fun cb wr hcb => by
            simp only [SafeState.deleteObj, Option.map_eq_some_iff] at hcb
            obtain ⟨wr0, hcb0, hwr⟩ := hcb
            have ⟨hc0, ht0⟩ := hpre.i3_weak_closure cb wr0 hcb0
            by_cases htz : wr0.target = some z
            · simp only [htz, ite_true] at hwr
              subst hwr
              exact ⟨hc0, fun _ h => by cases h⟩
            · simp only [htz, ite_false] at hwr
              subst hwr
              refine ⟨hc0, fun o ho => ?_⟩
              have ho_ne : o ≠ z := fun h => htz (h ▸ ho)
              have ho_arc := ht0 o ho
              unfold SafeState.isArc SafeState.deleteObj
              simp only [ho_ne, ite_false]
              exact ho_arc
          i3_weak_unique := fun o r hr => by
            unfold SafeState.deleteObj at hr
            by_cases ho : o = z
            · simp [ho] at hr
            · simp only [ho, ite_false] at hr
              rw [hpre.i3_weak_unique o r hr]
              constructor
              · rintro ⟨cb, wr0, hcb0, ht0, huniq⟩
                have hne_z : wr0.target ≠ some z := by rw [ht0]; intro h; cases h; exact ho rfl
                refine ⟨cb, wr0, ?_, ht0, ?_⟩
                · simp only [SafeState.deleteObj, hcb0, Option.map_some, hne_z, ite_false]
                · intro cb' wr' hcb' ht'
                  simp only [SafeState.deleteObj, Option.map_eq_some_iff] at hcb'
                  obtain ⟨wr0', hcb0', hwr'⟩ := hcb'
                  by_cases htz' : wr0'.target = some z
                  · simp only [htz', ite_true] at hwr'; subst hwr'; simp at ht'
                  · simp only [htz', ite_false] at hwr'; subst hwr'
                    exact huniq cb' wr0' hcb0' ht'
              · rintro ⟨cb, wr, hcb, ht, huniq⟩
                simp only [SafeState.deleteObj, Option.map_eq_some_iff] at hcb
                obtain ⟨wr0, hcb0, hwr⟩ := hcb
                by_cases htz : wr0.target = some z
                · simp only [htz, ite_true] at hwr; subst hwr; simp at ht
                · simp only [htz, ite_false] at hwr; subst hwr
                  refine ⟨cb, wr0, hcb0, ht, fun cb' wr0' hcb0' ht0' => ?_⟩
                  have hne_z' : wr0'.target ≠ some z := by rw [ht0']; intro h; cases h; exact ho rfl
                  exact huniq cb' wr0' (by simp [SafeState.deleteObj, hcb0', hne_z']) ht0'
          i4_disjoint := fun o ⟨h1, h2⟩ =>
            hpre.i4_disjoint o ⟨(List.mem_filter.mp h1).1, (List.mem_filter.mp h2).1⟩
          i4_subset_cyc := fun o hw => by
            have ⟨ho_w, ho_ne⟩ : σ.witnesses o ∧ o ≠ z := by
              rcases hw with h | h
              · exact ⟨Or.inl (List.mem_filter.mp h).1, of_decide_eq_true (List.mem_filter.mp h).2⟩
              · exact ⟨Or.inr (List.mem_filter.mp h).1, of_decide_eq_true (List.mem_filter.mp h).2⟩
            unfold SafeState.isCycObj SafeState.deleteObj
            simp only [ho_ne, ite_false]
            exact hpre.i4_subset_cyc o ho_w
          i4_header_bit := fun o r hr => by
            unfold SafeState.deleteObj at hr
            by_cases ho : o = z
            · simp [ho] at hr
            · simp only [ho, ite_false] at hr
              rw [hpre.i4_header_bit o r hr]
              simp [SafeState.witnesses, SafeState.deleteObj, ho]
          i6_prim_leaf_closure := fun e he ru rv hru hrv hprim => by
            have ⟨he0, hsrc_ne, hdst_ne⟩ := (SafeState.deleteObj_G_heap_edges TG σ z e).mp he
            simp only [SafeState.deleteObj, hsrc_ne, hdst_ne, ite_false] at hru hrv
            exact hpre.i6_prim_leaf_closure e he0 ru rv hru hrv hprim
          i6_type_graph := fun e he ru rv hru hrv hnp => by
            have ⟨he0, hsrc_ne, hdst_ne⟩ := (SafeState.deleteObj_G_heap_edges TG σ z e).mp he
            simp only [SafeState.deleteObj, hsrc_ne, hdst_ne, ite_false] at hru hrv
            exact hpre.i6_type_graph e he0 ru rv hru hrv hnp
          worklist_arc := fun u hu => by
            have hu_ne : u ≠ z := by
              intro h; subst h
              cases List.mem_append.mp hu with
              | inl hc => exact hz_notin_children hc
              | inr hr => exact hz_notin_rest hr
            unfold SafeState.isArc SafeState.deleteObj
            simp only [hu_ne, ite_false]
            cases List.mem_append.mp hu with
            | inl hc => exact SafeState.arcChildren_mem_isArc hc
            | inr hr => exact hpre.worklist_arc u (List.mem_cons_of_mem z hr)
        }
      · -- Potential strictly decreases: `|Q'| + |E'| ≤ |Q| + |E| - 1`!
        have hch_le := SafeState.arcChildren_length_le_outDeg TG σ hz_live
        have hE_eq := SafeState.deleteObj_edges_length TG σ hin0
        simp only [List.length_append, List.length_cons]
        omega
      · simp only [ite_true]
        exact SafeState.deleteObj_liveIds_lt hz_live
      · exact SafeState.deleteObj_isSubgraph TG σ z
      · rfl
      · intro o ho r' hr'
        have ho_ne : o ≠ z := of_decide_eq_true (List.mem_filter.mp ho).2
        simp only [SafeState.deleteObj, ho_ne, ite_false] at hr'
        exact ⟨r', hr', rfl, rfl, rfl⟩
      · intro o
        simp only [SafeState.deleteObj, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, SafeState.isCycObj_mem_liveIds (hpre.i4_subset_cyc o (Or.inl h1)), h2⟩
        · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · intro o
        simp only [SafeState.deleteObj, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, SafeState.isCycObj_mem_liveIds (hpre.i4_subset_cyc o (Or.inr h1)), h2⟩
        · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · -- Survival of `Reach_heap TG σ`: `z` has `roots z = 0` and `inDeg z = 0`, so `z ∉ Reach(σ)`!
        intro o ⟨ho_live, r0, hr0, hreach⟩
        have hne_z : o ≠ z := by
          cases hreach with
          | refl =>
            intro h; subst h; unfold SafeState.rootSupp at hr0; omega
          | step hadj hr' =>
            have hp : ReachPlus (σ.G_heap TG) r0 o := ReachPlus.of_adj_reach hadj hr'
            have hin_pos : ∀ a b, ReachPlus (σ.G_heap TG) a b → 0 < inDeg (σ.G_heap TG) b := by
              intro a b hrp
              induction hrp with
              | single ha => obtain ⟨e, he, _, rfl⟩ := ha; exact (inDeg_pos_iff _ _).mpr ⟨e, he, rfl⟩
              | step _ _ ih => exact ih
            have hpos_o := hin_pos r0 o hp
            intro h; subst h; omega
        exact List.mem_filter.mpr ⟨ho_live, decide_eq_true_eq.mpr hne_z⟩
      · -- Survival of self-looping vertices: `Adj u u → inDeg u ≥ 1`, so `u ≠ z`!
        intro u hadj
        have hu_live : u ∈ σ.liveIds := hadj.src_mem
        have hin_pos : 0 < inDeg (σ.G_heap TG) u := by
          obtain ⟨e, he, _, hdst⟩ := hadj
          exact (inDeg_pos_iff _ _).mpr ⟨e, he, hdst⟩
        have hne : u ≠ z := fun h => by subst h; omega
        exact List.mem_filter.mpr ⟨hu_live, decide_eq_true_eq.mpr hne⟩
      · intro u hu; exact List.mem_append_right _ hu
      · -- Dirty-seed tracking: any surviving ARC target `u` of freed `z` is enqueued into `Q'`!
        intro u hu_live hu_arc ⟨e, he, hsrc_not, hdst⟩
        have hsrc_live := ((σ.G_heap TG).edges_valid e he).1
        have hsrc_eq_z : e.src = z := Classical.byContradiction fun hne =>
          hsrc_not (List.mem_filter.mpr ⟨hsrc_live, decide_eq_true_eq.mpr hne⟩)
        apply List.mem_append_left
        unfold SafeState.arcChildren
        rw [List.mem_map]
        refine ⟨e, List.mem_filter.mpr ⟨?_, hdst ▸ hu_arc⟩, hdst⟩
        obtain ⟨r, hr, hs, hval, hdst_live⟩ := SafeState.mem_heapEdges_iff.mp he
        exact SafeState.mem_objStrongEdges_iff.mpr ⟨hsrc_eq_z, r, hsrc_eq_z ▸ hr, hs, hval, hdst_live⟩

/-- Helper induction for `cascadeReleaseFuel` establishing Lemma 1.1(1)–(3) plus dirty-seed coverage. -/
private theorem cascadeReleaseFuel_spec {TG : TypeGraph} :
    ∀ fuel (σ : SafeState) (Q popped : List ObjId) (pops frees : Nat),
      PreReleaseWF TG σ Q →
      Q.length + (σ.G_heap TG).edges.length ≤ fuel →
      let res := cascadeReleaseFuel TG fuel σ Q popped pops frees
      let σ' := res.1
      let Q_rem := res.2.1
      let popped' := res.2.2.1
      let pops' := res.2.2.2.1
      let frees' := res.2.2.2.2
      Q_rem = [] ∧
      StructuralWF TG σ' ∧
      pops' ≤ pops + Q.length + (σ.G_heap TG).edges.length ∧
      frees' + σ'.liveIds.length = frees + σ.liveIds.length ∧
      IsSubgraph (σ'.G_heap TG) (σ.G_heap TG) ∧
      σ'.roots = σ.roots ∧
      (∀ o, o ∈ σ'.liveIds → ∀ r', σ'.heap o = some r' →
        ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots) ∧
      (∀ o, o ∈ σ'.sNew ↔ o ∈ σ.sNew ∧ o ∈ σ'.liveIds) ∧
      (∀ o, o ∈ σ'.sOld ↔ o ∈ σ.sOld ∧ o ∈ σ'.liveIds) ∧
      (∀ o, SafeState.Reach_heap TG σ o → o ∈ σ'.liveIds) ∧
      (∀ u, Adj (σ.G_heap TG) u u → u ∈ σ'.liveIds) ∧
      (∀ u, u ∈ popped → u ∈ popped') ∧
      (∀ u, u ∈ Q → u ∈ popped') ∧
      (∀ u, u ∈ σ'.liveIds → σ.isArc u = true →
        (∃ e ∈ (σ.G_heap TG).edges, e.src ∉ σ'.liveIds ∧ e.dst = u) → u ∈ popped') := by
  intro fuel
  induction fuel with
  | zero =>
    intro σ Q popped pops frees hpre hle
    have hQ : Q = [] := by
      cases Q with
      | nil => rfl
      | cons _ _ => simp at hle
    subst hQ
    dsimp only [cascadeReleaseFuel]
    refine ⟨rfl, hpre.toStructural, by simp, rfl,
            ⟨fun _ h => h, fun _ h => h⟩, rfl,
            fun _ _ r hr => ⟨r, hr, rfl, rfl, rfl⟩,
            fun o => ⟨fun h => ⟨h, SafeState.isCycObj_mem_liveIds (hpre.i4_subset_cyc o (Or.inl h))⟩, fun h => h.1⟩,
            fun o => ⟨fun h => ⟨h, SafeState.isCycObj_mem_liveIds (hpre.i4_subset_cyc o (Or.inr h))⟩, fun h => h.1⟩,
            fun _ h => h.1, fun _ h => h.src_mem,
            fun _ h => h, (fun _ h => by cases h),
            fun _ _ _ ⟨e, he, hnot, _⟩ => absurd ((σ.G_heap TG).edges_valid e he).1 hnot⟩
  | succ fuel ih =>
    intro σ Q popped pops frees hpre hle
    cases Q with
    | nil =>
      dsimp only [cascadeReleaseFuel]
      refine ⟨rfl, hpre.toStructural, by simp, rfl,
              ⟨fun _ h => h, fun _ h => h⟩, rfl,
              fun _ _ r hr => ⟨r, hr, rfl, rfl, rfl⟩,
              fun o => ⟨fun h => ⟨h, SafeState.isCycObj_mem_liveIds (hpre.i4_subset_cyc o (Or.inl h))⟩, fun h => h.1⟩,
              fun o => ⟨fun h => ⟨h, SafeState.isCycObj_mem_liveIds (hpre.i4_subset_cyc o (Or.inr h))⟩, fun h => h.1⟩,
              fun _ h => h.1, fun _ h => h.src_mem,
              fun _ h => h, (fun _ h => by cases h),
              fun _ _ _ ⟨e, he, hnot, _⟩ => absurd ((σ.G_heap TG).edges_valid e he).1 hnot⟩
    | cons z rest =>
      dsimp only [cascadeReleaseFuel]
      have hstep := cascadeStep_preserves hpre
      rcases hstep with ⟨hpre1, hpot1, hlen1, hsub1, hroots1, hslots1, hsNew1, hsOld1, hreach1, hself1, hrest1, hdirty1⟩
      let σ1 := (cascadeStep TG σ z rest).1
      let Q1 := (cascadeStep TG σ z rest).2.1
      let freed1 := (cascadeStep TG σ z rest).2.2
      have hpot1' : Q1.length + (σ1.G_heap TG).edges.length < (z :: rest).length + (σ.G_heap TG).edges.length := hpot1
      have hle1 : Q1.length + (σ1.G_heap TG).edges.length ≤ fuel := by omega
      have hrec := ih σ1 Q1 (z :: popped) (pops + 1) (if freed1 then frees + 1 else frees) hpre1 hle1
      rcases hrec with ⟨hQ2, hsw2, hpops2, hfrees2, hsub2, hroots2, hslots2, hsNew2, hsOld2, hreach2, hself2, hpop2, hQpop2, hdirty2⟩
      have hreach_walk1 : ∀ a b, SafeState.Reach_heap TG σ a → Reach (σ.G_heap TG) a b → Reach (σ1.G_heap TG) a b := by
        intro a b ha hr
        induction hr with
        | refl => exact Reach.refl _
        | @step x y w hadj _ ih_r =>
          have hy_reach : SafeState.Reach_heap TG σ y := by
            obtain ⟨_, r0', hr0', hra⟩ := ha
            exact ⟨hadj.dst_mem, r0', hr0', hra.trans (Reach.single hadj)⟩
          have hx_live1 : x ∈ σ1.liveIds := hreach1 x ha
          have hy_live1 : y ∈ σ1.liveIds := hreach1 y hy_reach
          obtain ⟨e, he, rfl, rfl⟩ := hadj
          obtain ⟨r, hr_x, hs, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he
          have hsome1 : (σ1.heap e.src).isSome := (σ1.heap_dom e.src).mpr hx_live1
          cases hr1 : σ1.heap e.src with
          | none => simp [hr1] at hsome1
          | some r1 =>
            obtain ⟨r0a, hr0a, hty, _, hsl⟩ := hslots1 e.src hx_live1 r1 hr1
            rw [hr_x] at hr0a; cases hr0a
            have he1 : e ∈ (σ1.G_heap TG).edges :=
              SafeState.mem_heapEdges_iff.mpr ⟨r1, hr1, hty ▸ hs, hsl ▸ hval, hy_live1⟩
            exact Reach.step ⟨e, he1, rfl, rfl⟩ (ih_r hy_reach)
      have hreach_step1 : ∀ o, SafeState.Reach_heap TG σ o → SafeState.Reach_heap TG σ1 o := by
        intro o ⟨ho_live, r0, hr0, hr⟩
        have hr0_1 : σ1.rootSupp r0 := by unfold SafeState.rootSupp at hr0 ⊢; rw [hroots1]; exact hr0
        have hr0_reach : SafeState.Reach_heap TG σ r0 :=
          ⟨hpre.i3_root_closure r0 hr0, r0, hr0, Reach.refl r0⟩
        exact ⟨hreach1 o ⟨ho_live, r0, hr0, hr⟩, r0, hr0_1, hreach_walk1 r0 o hr0_reach hr⟩
      refine ⟨hQ2, hsw2, ?_, ?_, ?_, hroots2.trans hroots1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change (cascadeReleaseFuel TG fuel σ1 Q1 (z :: popped) (pops + 1) (if freed1 then frees + 1 else frees)).2.2.2.1 ≤ _
        omega
      · change (cascadeReleaseFuel TG fuel σ1 Q1 (z :: popped) (pops + 1) (if freed1 then frees + 1 else frees)).2.2.2.2 +
               (cascadeReleaseFuel TG fuel σ1 Q1 (z :: popped) (pops + 1) (if freed1 then frees + 1 else frees)).1.liveIds.length = _
        have hlen1' : if freed1 then σ1.liveIds.length + 1 = σ.liveIds.length else σ1.liveIds.length = σ.liveIds.length := hlen1
        have hfrees2' :
            (cascadeReleaseFuel TG fuel σ1 Q1 (z :: popped) (pops + 1) (if freed1 then frees + 1 else frees)).2.2.2.2 +
            (cascadeReleaseFuel TG fuel σ1 Q1 (z :: popped) (pops + 1) (if freed1 then frees + 1 else frees)).1.liveIds.length =
            (if freed1 then frees + 1 else frees) + σ1.liveIds.length := hfrees2
        rw [hfrees2']
        cases hfr : freed1 <;> simp only [hfr, ite_true, Bool.false_eq_true, ite_false] at hlen1' ⊢ <;> omega
      · exact ⟨fun v hv => hsub1.1 v (hsub2.1 v hv), fun e he => hsub1.2 e (hsub2.2 e he)⟩
      · intro o ho2 r2 hr2
        obtain ⟨r1, hr1, hty2, himm2, hsl2⟩ := hslots2 o ho2 r2 hr2
        obtain ⟨r0, hr0, hty1, himm1, hsl1⟩ := hslots1 o (hsub2.1 o ho2) r1 hr1
        exact ⟨r0, hr0, hty2.trans hty1, himm2.trans himm1, hsl2.trans hsl1⟩
      · intro o
        rw [hsNew2, hsNew1]
        constructor
        · rintro ⟨⟨h, _⟩, h2⟩; exact ⟨h, h2⟩
        · rintro ⟨h, h2⟩; exact ⟨⟨h, hsub2.1 o h2⟩, h2⟩
      · intro o
        rw [hsOld2, hsOld1]
        constructor
        · rintro ⟨⟨h, _⟩, h2⟩; exact ⟨h, h2⟩
        · rintro ⟨h, h2⟩; exact ⟨⟨h, hsub2.1 o h2⟩, h2⟩
      · intro o ho; exact hreach2 o (hreach_step1 o ho)
      · intro u hadj
        have hu1 : u ∈ σ1.liveIds := hself1 u hadj
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        obtain ⟨r, hr, hs, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he
        have hsome1 : (σ1.heap e.src).isSome := (σ1.heap_dom e.src).mpr (hsrc ▸ hu1)
        cases hr1 : σ1.heap e.src with
        | none => simp [hr1] at hsome1
        | some r1 =>
          obtain ⟨r0, hr0, hty, _, hsl⟩ := hslots1 e.src (hsrc ▸ hu1) r1 hr1
          rw [hr] at hr0; cases hr0
          have he1 : e ∈ (σ1.G_heap TG).edges :=
            SafeState.mem_heapEdges_iff.mpr ⟨r1, hr1, hty ▸ hs, hsl ▸ hval, hdst ▸ hu1⟩
          exact hself2 u ⟨e, he1, hsrc, hdst⟩
      · intro u hu; exact hpop2 u (List.mem_cons_of_mem z hu)
      · intro u hu
        cases List.mem_cons.mp hu with
        | inl h => subst h; exact hpop2 u (List.mem_cons_self ..)
        | inr hr => exact hQpop2 u (hrest1 u hr)
      · intro u hu2 hu_arc ⟨e, he, hsrc_not2, hdst⟩
        have hu1 : u ∈ σ1.liveIds := hsub2.1 u hu2
        by_cases hsrc1 : e.src ∈ σ1.liveIds
        · obtain ⟨r, hr, hs, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he
          have hsome1 : (σ1.heap e.src).isSome := (σ1.heap_dom e.src).mpr hsrc1
          cases hr1 : σ1.heap e.src with
          | none => simp [hr1] at hsome1
          | some r1 =>
            obtain ⟨r0, hr0, hty, _, hsl⟩ := hslots1 e.src hsrc1 r1 hr1
            rw [hr] at hr0; cases hr0
            have he1 : e ∈ (σ1.G_heap TG).edges :=
              SafeState.mem_heapEdges_iff.mpr ⟨r1, hr1, hty ▸ hs, hsl ▸ hval, hdst ▸ hu1⟩
            have hu_arc1 : σ1.isArc u = true := by
              have hsomeu1 : (σ1.heap u).isSome := (σ1.heap_dom u).mpr hu1
              cases hru1 : σ1.heap u with
              | none => simp [hru1] at hsomeu1
              | some ru1 =>
                obtain ⟨ru0, hru0, _, himm, _⟩ := hslots1 u hu1 ru1 hru1
                unfold SafeState.isArc at hu_arc ⊢
                rw [hru0] at hu_arc
                dsimp only [σ1] at hru1 ⊢
                simp only [hru1, himm]
                exact hu_arc
            exact hdirty2 u hu2 hu_arc1 ⟨e, he1, hsrc_not2, hdst⟩
        · exact hQpop2 u (hdirty1 u hu1 hu_arc ⟨e, he, hsrc1, hdst⟩)

/-- **Lemma 1.1 (`CascadeRelease` Soundness, Termination, Structural Preservation, Parametric DFVS
    Preservation, and Dirty-Seed Tracking)** (`SPEC.md` §2.2 & §5.1). -/
theorem lemma_1_1_cascadeRelease {TG : TypeGraph} {σ : SafeState} {Q : List ObjId}
    (hpre : PreReleaseWF TG σ Q) :
    let res := cascadeRelease TG σ Q
    let σ' := res.1
    let dirty := res.2.1
    let pops := res.2.2.1
    let frees := res.2.2.2
    -- (1) Termination bounds (`≤ |Q| + |E_heap|` pops, `≤ |V|` deallocations)
    pops ≤ Q.length + (σ.G_heap TG).edges.length ∧
    frees ≤ σ.liveIds.length ∧
    frees + σ'.liveIds.length = σ.liveIds.length ∧
    -- (2) Structural invariants (I1, I2, I3, I4, I6) & subgraph/witness containment
    StructuralWF TG σ' ∧
    IsSubgraph (σ'.G_heap TG) (σ.G_heap TG) ∧
    σ'.roots = σ.roots ∧
    (∀ o, o ∈ σ'.liveIds → ∀ r', σ'.heap o = some r' →
      ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots) ∧
    (∀ o, o ∈ σ'.sNew ↔ o ∈ σ.sNew ∧ o ∈ σ'.liveIds) ∧
    (∀ o, o ∈ σ'.sOld ↔ o ∈ σ.sOld ∧ o ∈ σ'.liveIds) ∧
    -- (3) Zero false reclamation of `Reach(σ)` and survival of self-looping vertices
    (∀ o, SafeState.Reach_heap TG σ o → o ∈ σ'.liveIds) ∧
    (∀ u, Adj (σ.G_heap TG) u u → u ∈ σ'.liveIds) ∧
    -- (4) Parametric DFVS preservation (without requiring I5 as precondition!)
    (∀ (Wstar : ObjId → Prop) [DecidablePred Wstar],
      IsDFVS (σ.G_heap TG) Wstar → IsDFVS (σ'.G_heap TG) (fun v => Wstar v ∧ v ∈ σ'.liveIds)) ∧
    -- (5) Instrumented dirty-seed tracking for Theorem 3C (`DIRTY_CASCADE_SEEDS`)
    (∀ u, u ∈ dirty → σ'.isCycObj TG u = true) ∧
    (∀ u, σ'.isCycObj TG u = true → u ∈ Q → u ∈ dirty) ∧
    (∀ u, σ'.isCycObj TG u = true → σ.isArc u = true →
      (∃ e ∈ (σ.G_heap TG).edges, e.src ∉ σ'.liveIds ∧ e.dst = u) → u ∈ dirty) := by
  intro res σ' dirty pops frees
  have hspec := cascadeReleaseFuel_spec (Q.length + (σ.G_heap TG).edges.length) σ Q [] 0 0 hpre (Nat.le_refl _)
  rcases hspec with ⟨_, hsw, hpops, hfrees, hsub, hroots, hslots, hsNew, hsOld, hreach, hself, _, hQpop, hdirty⟩
  change pops ≤ _ ∧ frees ≤ _ ∧ frees + σ'.liveIds.length = _ ∧ _
  have hpops' : pops ≤ 0 + Q.length + (σ.G_heap TG).edges.length := hpops
  have hfrees' : frees + σ'.liveIds.length = 0 + σ.liveIds.length := hfrees
  refine ⟨by omega, by omega, by omega, hsw, hsub, hroots, hslots, hsNew, hsOld, hreach, hself, ?_, ?_, ?_, ?_⟩
  · intro Wstar _ hdfvs v hcyc
    have hE : ∀ e ∈ (inducedSubgraph (σ'.G_heap TG) (fun x => ¬ (Wstar x ∧ x ∈ σ'.liveIds))).edges,
        e ∈ (inducedSubgraph (σ.G_heap TG) (fun x => ¬ Wstar x)).edges := by
      intro e he
      have ⟨he', hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
      have ⟨hs_live, hd_live⟩ := (σ'.G_heap TG).edges_valid e he'
      exact mem_inducedSubgraph_edges.mpr
        ⟨hsub.2 e he', fun hw => hns ⟨hw, hs_live⟩, fun hw => hnd ⟨hw, hd_live⟩⟩
    exact hdfvs v (hcyc.mono hE)
  · intro u hu; exact (List.mem_filter.mp hu).2
  · intro u hcyc huQ
    exact List.mem_filter.mpr ⟨hQpop u huQ, hcyc⟩
  · intro u hcyc hu_arc hex
    exact List.mem_filter.mpr ⟨hdirty u (SafeState.isCycObj_mem_liveIds hcyc) hu_arc hex, hcyc⟩

/-- **Lemma 3.1 (Reachable Total In-Degree Positivity)**:
    Every root-reachable live object `o ∈ Reach(σ)` satisfies `deg^-_root(o) + deg^-_heap(o) > 0`
    (`0 < σ.roots o + inDeg (σ.G_heap TG) o`). Note that a rooted object itself may have
    `inDeg (σ.G_heap TG) o = 0`, so positivity holds for the sum of root multiplicity and heap
    in-degree rather than heap in-degree alone. -/
theorem lemma_3_1_reachable_total_inDeg_pos {TG : TypeGraph} {σ : SafeState} {o : ObjId}
    (hreach : SafeState.Reach_heap TG σ o) :
    0 < σ.roots o + inDeg (σ.G_heap TG) o := by
  obtain ⟨_, r0, hr0, hpath⟩ := hreach
  cases hpath with
  | refl =>
    unfold SafeState.rootSupp at hr0
    omega
  | step hadj hr' =>
    have hp : ReachPlus (σ.G_heap TG) r0 o := ReachPlus.of_adj_reach hadj hr'
    have hin_pos : ∀ a b, ReachPlus (σ.G_heap TG) a b → 0 < inDeg (σ.G_heap TG) b := by
      intro a b hrp
      induction hrp with
      | single ha =>
        obtain ⟨e, he, _, rfl⟩ := ha
        exact (inDeg_pos_iff _ _).mpr ⟨e, he, rfl⟩
      | step _ _ ih => exact ih
    have hpos_o := hin_pos r0 o hp
    omega

/-- **Lemma 3.1 (Reachable Non-Immortal Positivity under `StructuralWF`)**:
    For every root-reachable non-immortal object `o` in a structurally well-formed state `σ`,
    both `deg^-_root(o) + deg^-_heap(o) > 0` and `rc(o) > 0`. -/
theorem lemma_3_1_reachable_nonimmortal_pos {TG : TypeGraph} {σ : SafeState}
    (hs : StructuralWF TG σ) {o : ObjId} {r : ObjRecord}
    (ho : σ.heap o = some r) (hnonimm : r.immortal = false)
    (hreach : SafeState.Reach_heap TG σ o) :
    0 < σ.roots o + inDeg (σ.G_heap TG) o ∧ 0 < r.rc := by
  have hpos := lemma_3_1_reachable_total_inDeg_pos hreach
  have hacc := hs.i1_arc_accounting o r ho hnonimm
  exact ⟨hpos, by omega⟩

/-- **Lemma 3.1 (Reachable Non-Immortal Positivity under `PreReleaseWF`)**:
    In any pre-release state `(σ, Q)`, every root-reachable non-immortal object `o` satisfies
    `0 < σ.roots o + inDeg (σ.G_heap TG) o` and `0 < r.rc`, and therefore survives `CascadeRelease(Q)`. -/
theorem lemma_3_1_prerelease_reachable_pos {TG : TypeGraph} {σ : SafeState} {Q : List ObjId}
    (hpre : PreReleaseWF TG σ Q) {o : ObjId} {r : ObjRecord}
    (ho : σ.heap o = some r) (hnonimm : r.immortal = false)
    (hreach : SafeState.Reach_heap TG σ o) :
    0 < σ.roots o + inDeg (σ.G_heap TG) o ∧
    0 < r.rc ∧
    o ∈ (cascadeRelease TG σ Q).1.liveIds := by
  have hpos := lemma_3_1_reachable_total_inDeg_pos hreach
  have hacc := hpre.modified_accounting o r ho hnonimm
  have hsurv := (lemma_1_1_cascadeRelease hpre).2.2.2.2.2.2.2.2.2.1 o hreach
  exact ⟨hpos, by omega, hsurv⟩

end CascadeReleaseSection

/-! ## 2.6 Atomic Five-Micro-Step Decomposition (`μ_1 .. μ_5`) & Mutator Transitions (`SPEC.md` §2.3) -/

section MutatorTransitions

/-- Barrier policy attached to a strong heap store site (`SPEC.md` §2.3). -/
inductive StoreBarrierPolicy where
  | barrier : StoreBarrierPolicy
  | elide : StoreBarrierPolicy
  deriving DecidableEq, Repr

/-- Type-compatibility precondition for writing value `y` into slot `s` of `u` preserving `(I6)`. -/
def StoreTypeCompat (TG : TypeGraph) (σ : SafeState) (u : ObjId) (y : Val) : Prop :=
  ∀ ru v rv, σ.heap u = some ru → y = Val.ptr v → σ.heap v = some rv →
    (TG.isPrimLeaf ru.ty = true →
      TG.isPrimLeaf rv.ty = true ∧ TG.primDepth rv.ty < TG.primDepth ru.ty) ∧
    (TG.isPrimLeaf rv.ty = false →
      TG.isPrimLeaf ru.ty = false ∧
      ∃ b_s ∈ TG.graph.verts,
        Adj TG.graph (TG.alpha ru.ty) b_s ∧
        TG.SimulatedBy (TG.alpha rv.ty) b_s)

/-- Graph obtained from `G` by deleting all edges originating at slot `(u, s)`
    (used to formalize external-root receiver anchoring independent of the overwritten slot `(u, s)`). -/
def graphWithoutSlot (G : MultiGraph ObjId SlotId) (u : ObjId) (s : SlotId) : MultiGraph ObjId SlotId where
  verts := G.verts
  edges := G.edges.filter (fun e => decide (¬ (e.src = u ∧ e.slot = s)))
  verts_nodup := G.verts_nodup
  edges_nodup := list_nodup_filter G.edges_nodup _
  edges_valid := fun e he => G.edges_valid e (List.mem_filter.mp he).1

theorem mem_graphWithoutSlot_edges {G : MultiGraph ObjId SlotId} {u : ObjId} {s : SlotId}
    {e : Edge ObjId SlotId} :
    e ∈ (graphWithoutSlot G u s).edges ↔ e ∈ G.edges ∧ ¬ (e.src = u ∧ e.slot = s) := by
  simp only [graphWithoutSlot, List.mem_filter, decide_eq_true_eq]

/-- Any path `a ->*_G u` in `G` admits a first-hit prefix to `u` that never exits `u`,
    and therefore never traverses the overwritten slot `(u, s)`. -/
theorem reach_avoiding_target_slot {G : MultiGraph ObjId SlotId} {u : ObjId} {s : SlotId} :
    ∀ {a : ObjId}, Reach G a u → Reach (graphWithoutSlot G u s) a u := by
  have haux : ∀ {a b : ObjId}, Reach G a b → b = u → Reach (graphWithoutSlot G u s) a u := by
    intro a b h
    induction h with
    | refl => intro hbu; subst hbu; exact Reach.refl _
    | @step x y _ hadj _ ih =>
      intro hwu
      by_cases hxu : x = u
      · subst hxu; exact Reach.refl x
      · obtain ⟨e, he, hsrc, hdst⟩ := hadj
        have he' : e ∈ (graphWithoutSlot G u s).edges :=
          mem_graphWithoutSlot_edges.mpr ⟨he, fun h => hxu (hsrc ▸ h.1)⟩
        exact Reach.step ⟨e, he', hsrc, hdst⟩ (ih hwu)
  intro a h
  exact haux h rfl

/-- **External-Root Receiver Anchor (`StoreCopy` / `ClearSlot`)** (`SPEC.md` §2.3–§2.4, E4):
    Receiver `u` is live and reachable in `G_heap(σ)` from an owning external root `r ∈ supp(R)`
    along a directed path completely independent of the overwritten slot `(u, s)`.
    Corresponds at runtime to caller root retention, R8c borrow anchoring, and
    `INLINE_MUT_PINNED_ROOTS`. -/
def ReceiverExternalRootAnchor (TG : TypeGraph) (σ : SafeState) (u : ObjId) (s : SlotId) : Prop :=
  u ∈ σ.liveIds ∧
  ∃ r, σ.rootSupp r ∧ Reach (graphWithoutSlot (σ.G_heap TG) u s) r u

/-- Characterization: `ReceiverExternalRootAnchor TG σ u s ↔ SafeState.Reach_heap TG σ u`
    (any external root path to `u` truncates at first hit of `u`, avoiding slot `(u, s)`). -/
theorem receiverExternalRootAnchor_iff_reach_heap {TG : TypeGraph} {σ : SafeState}
    {u : ObjId} {s : SlotId} :
    ReceiverExternalRootAnchor TG σ u s ↔ SafeState.Reach_heap TG σ u := by
  constructor
  · rintro ⟨hu_live, r, hr, hreach⟩
    exact ⟨hu_live, r, hr, hreach.mono fun e he => (List.mem_filter.mp he).1⟩
  · rintro ⟨hu_live, r, hr, hreach⟩
    exact ⟨hu_live, r, hr, reach_avoiding_target_slot hreach⟩

/-- Direct owning root retention (`σ.roots u ≥ 1`, e.g. caller root or `INLINE_MUT_PINNED_ROOTS`)
    immediately establishes `ReceiverExternalRootAnchor`. -/
theorem receiverExternalRootAnchor_of_direct_root {TG : TypeGraph} {σ : SafeState}
    {u : ObjId} {s : SlotId} (hu_live : u ∈ σ.liveIds) (hroot : σ.roots u ≥ 1) :
    ReceiverExternalRootAnchor TG σ u s :=
  ⟨hu_live, u, hroot, Reach.refl u⟩

/-! ### Explicit Micro-Steps `μ_1 .. μ_5` (`SPEC.md` §2.1 & §2.3) -/

/-- `μ_1` for `StoreCopy` (`retain_new = 1`): retain `y` if non-immortal `ptr(v)`. -/
def micro1_copy (σ : SafeState) (y : Val) : SafeState :=
  match y with
  | Val.ptr v =>
    match σ.heap v with
    | some rv => if rv.immortal then σ else σ.setRc v (rv.rc + 1)
    | none => σ
  | _ => σ

/-- `μ_1` for `StoreMove` (`retain_new = 0`): consume one root occurrence of `y` (no `rc` inc). -/
def micro1_move (σ : SafeState) (y : Val) : SafeState :=
  match y with
  | Val.ptr v => σ.decRoot v
  | _ => σ

/-- **Receiver Liveness Anchor for `StoreMove(u, s, y)`** (`SPEC.md` §2.3–§2.4, E4):
    Either:
    1. *(External-root anchor in `R'` independent of slot `(u, s)`)*: `u` is live and reachable in
       `G_heap(σ)` along a path avoiding the overwritten slot `(u, s)` from an owning root
       `r ∈ supp(R')` surviving `μ_1`'s linear consumption of `y` (caller root retention / R8c
       borrow anchoring distinct from the moved root / `INLINE_MUT_PINNED_ROOTS`); OR
    2. *(Self-move anchor)*: `y = Val.ptr u` (`StoreMove(u, s, u)`), where `μ_3` writes the new
       self-edge `(u, s, u)` into `G_3`, keeping `inDeg(G_3, u) ≥ 1` so `u` survives `μ_4`. -/
def ReceiverMoveAnchor (TG : TypeGraph) (σ : SafeState) (u : ObjId) (s : SlotId) (y : Val) : Prop :=
  (u ∈ σ.liveIds ∧
    ∃ r, (micro1_move σ y).rootSupp r ∧ Reach (graphWithoutSlot (σ.G_heap TG) u s) r u) ∨
  (y = Val.ptr u ∧ u ∈ σ.liveIds)

/-- Constructing `ReceiverMoveAnchor` from any root `r ∈ supp(R')` reaching `u` in `G_heap(σ)`. -/
theorem receiverMoveAnchor_of_post_consume_root {TG : TypeGraph} {σ : SafeState}
    {u r : ObjId} {s : SlotId} {y : Val}
    (hu_live : u ∈ σ.liveIds) (hr1 : (micro1_move σ y).rootSupp r)
    (hreach : Reach (σ.G_heap TG) r u) :
    ReceiverMoveAnchor TG σ u s y :=
  Or.inl ⟨hu_live, r, hr1, reach_avoiding_target_slot hreach⟩

/-- Constructing `ReceiverMoveAnchor` from an owning root `r` distinct from the moved value
    (or held with multiplicity `≥ 2` in `R`). -/
theorem receiverMoveAnchor_of_distinct_root {TG : TypeGraph} {σ : SafeState}
    {u r : ObjId} {s : SlotId} {y : Val}
    (hu_live : u ∈ σ.liveIds) (hr : σ.roots r ≥ 1)
    (hsurv : ∀ v, y = Val.ptr v → r ≠ v ∨ σ.roots v ≥ 2)
    (hreach : Reach (σ.G_heap TG) r u) :
    ReceiverMoveAnchor TG σ u s y := by
  refine receiverMoveAnchor_of_post_consume_root hu_live ?_ hreach
  unfold SafeState.rootSupp micro1_move SafeState.decRoot
  cases y with
  | null => exact hr
  | scalar => exact hr
  | ptr v =>
    dsimp only
    by_cases hrv : r = v
    · subst hrv
      simp only [ite_true]
      rcases hsurv r rfl with hne | hge2
      · exact absurd rfl hne
      · omega
    · simp only [hrv, ite_false]; exact hr

/-- Constructing `ReceiverMoveAnchor` for self-move `StoreMove(u, s, u)` (`y = Val.ptr u`). -/
theorem receiverMoveAnchor_of_self_move {TG : TypeGraph} {σ : SafeState}
    {u : ObjId} {s : SlotId} {y : Val}
    (hy : y = Val.ptr u) (hu_live : u ∈ σ.liveIds) :
    ReceiverMoveAnchor TG σ u s y :=
  Or.inr ⟨hy, hu_live⟩

/-- Under `StoreMove`'s root precondition `hy_root`, `ReceiverMoveAnchor` always implies
    pre-store external-root reachability `SafeState.Reach_heap TG σ u`. -/
theorem receiverMoveAnchor_implies_pre_reach {TG : TypeGraph} {σ : SafeState}
    {u : ObjId} {s : SlotId} {y : Val}
    (hy_root : ∀ v, y = Val.ptr v → σ.roots v ≥ 1)
    (hanchor : ReceiverMoveAnchor TG σ u s y) :
    SafeState.Reach_heap TG σ u := by
  rcases hanchor with ⟨hu_live, r, hr1, hreach⟩ | ⟨hy_eq, hu_live⟩
  · refine ⟨hu_live, r, ?_, hreach.mono fun e he => (List.mem_filter.mp he).1⟩
    unfold SafeState.rootSupp at hr1 ⊢
    unfold micro1_move SafeState.decRoot at hr1
    cases y with
    | null => exact hr1
    | scalar => exact hr1
    | ptr v =>
      dsimp only at hr1
      by_cases hrv : r = v
      · subst hrv; simp only [ite_true] at hr1; omega
      · simp only [hrv, ite_false] at hr1; exact hr1
  · exact ⟨hu_live, u, hy_root u hy_eq, Reach.refl u⟩

/-- `μ_2`: pure load of the overwritten old slot value `z_old := H(u).slots(s)`. -/
def micro2_loadOld (σ : SafeState) (u : ObjId) (s : SlotId) : Option Val :=
  match σ.heap u with
  | some ru => ru.slots s
  | none => none

/-- `μ_3`: overwrite slot `H(u).slots(s) ← y`. -/
def micro3_overwrite (σ : SafeState) (u : ObjId) (s : SlotId) (y : Val) : SafeState :=
  σ.setSlot u s y

/-- `μ_4`: if `z_old = some (ptr z)` with `z ∈ V_arc`, execute `CascadeRelease([z])`. -/
def micro4_releaseOld (TG : TypeGraph) (σ3 : SafeState) (zOld : Option Val) : SafeState :=
  match zOld with
  | some (Val.ptr z) =>
    if σ3.isArc z then (cascadeRelease TG σ3 [z]).1 else σ3
  | _ => σ3

/-- `μ_5`: witness barrier on `u` if `π = barrier`, `y = ptr v`, and `u ∈ V_cyc`. -/
def micro5_witnessBarrier (TG : TypeGraph) (σ4 : SafeState) (u : ObjId) (y : Val)
    (π : StoreBarrierPolicy) : SafeState :=
  match π, y with
  | .barrier, Val.ptr _ =>
    if σ4.isCycObj TG u then σ4.recordWitness u else σ4
  | _, _ => σ4

/-- Full `StoreCopy(u, s, y, π)` macro-step composed from `μ_1 .. μ_5`. -/
def execStoreCopy (TG : TypeGraph) (σ : SafeState) (u : ObjId) (s : SlotId) (y : Val)
    (π : StoreBarrierPolicy) : SafeState :=
  let σ1 := micro1_copy σ y
  let zOld := micro2_loadOld σ1 u s
  let σ3 := micro3_overwrite σ1 u s y
  let σ4 := micro4_releaseOld TG σ3 zOld
  micro5_witnessBarrier TG σ4 u y π

/-- Full `StoreMove(u, s, y, π)` macro-step composed from `μ_1 .. μ_5`. -/
def execStoreMove (TG : TypeGraph) (σ : SafeState) (u : ObjId) (s : SlotId) (y : Val)
    (π : StoreBarrierPolicy) : SafeState :=
  let σ1 := micro1_move σ y
  let zOld := micro2_loadOld σ1 u s
  let σ3 := micro3_overwrite σ1 u s y
  let σ4 := micro4_releaseOld TG σ3 zOld
  micro5_witnessBarrier TG σ4 u y π

/-- `StoreMoveNullOrOOB(y)` sub-rule (`SPEC.md` §2.3(5)). -/
def execStoreMoveNullOrOOB (TG : TypeGraph) (σ : SafeState) (y : Val) : SafeState :=
  match y with
  | Val.ptr v =>
    let σ1 := σ.decRoot v
    if σ1.isArc v then (cascadeRelease TG σ1 [v]).1 else σ1
  | _ => σ

/-- `Alloc(o, t)` for fresh `o ∉ V(σ)` (`SPEC.md` §2.3(1)). -/
def execAlloc (TG : TypeGraph) (σ : SafeState) (o : ObjId) (hfresh : o ∉ σ.liveIds) (t : TypeId) :
    SafeState where
  liveIds := o :: σ.liveIds
  liveIds_nodup := List.nodup_cons.mpr ⟨hfresh, σ.liveIds_nodup⟩
  heap := fun x =>
    if x = o then
      some {
        ty := t
        rc := 1
        immortal := false
        slots := fun s => if s ∈ TG.strongSlots t then some Val.null else none
        hasWeak := false
        inWitness := false
      }
    else σ.heap x
  heap_dom := by
    intro x
    by_cases hx : x = o
    · subst hx; simp
    · simp [hx, σ.heap_dom x]
  roots := fun x => if x = o then σ.roots o + 1 else σ.roots x
  weakIds := σ.weakIds
  weakIds_nodup := σ.weakIds_nodup
  weakCB := σ.weakCB
  weakCB_dom := σ.weakCB_dom
  sNew := σ.sNew
  sNew_nodup := σ.sNew_nodup
  sOld := σ.sOld
  sOld_nodup := σ.sOld_nodup
  allocCtr := if TG.MayCycle t && !σ.sOld.isEmpty then σ.allocCtr + 1 else σ.allocCtr

/-- `AddRoot(o)` (`SPEC.md` §2.3(2)). -/
def execAddRoot (σ : SafeState) (o : ObjId) : SafeState :=
  let σ1 := σ.incRoot o
  match σ.heap o with
  | some ro => if ro.immortal then σ1 else σ1.setRc o (ro.rc + 1)
  | none => σ1

/-- `DropRoot(o)` (`SPEC.md` §2.3(3)). -/
def execDropRoot (TG : TypeGraph) (σ : SafeState) (o : ObjId) : SafeState :=
  let σ1 := σ.decRoot o
  if σ1.isArc o then (cascadeRelease TG σ1 [o]).1 else σ1

/-- `ClearSlot(u, s)` (`SPEC.md` §2.3(6)): identical to `StoreCopy(u, s, null, elide)`. -/
def execClearSlot (TG : TypeGraph) (σ : SafeState) (u : ObjId) (s : SlotId) : SafeState :=
  execStoreCopy TG σ u s Val.null .elide

/-- `WeakDowngrade(o, cbFresh)` (`SPEC.md` §2.3(7)): reuses existing weak CB or allocates `cbFresh`. -/
def execWeakDowngrade (σ : SafeState) (o : ObjId) (cbFresh : WeakId)
    (hfresh : cbFresh ∉ σ.weakIds) : SafeState :=
  match σ.weakIds.find? (fun cb => match σ.weakCB cb with | some wr => wr.target == some o | none => false) with
  | some cb =>
    { σ with
      weakCB := fun c => if c = cb then (σ.weakCB cb).map (fun wr => { wr with weakCount := wr.weakCount + 1 }) else σ.weakCB c
      weakCB_dom := by
        intro c
        by_cases hc : c = cb
        · subst hc; simp [σ.weakCB_dom c]
        · simp [hc, σ.weakCB_dom c] }
  | none =>
    let σ1 := σ.updateObj o (fun r => { r with hasWeak := true })
    { σ1 with
      weakIds := cbFresh :: σ.weakIds
      weakIds_nodup := List.nodup_cons.mpr ⟨hfresh, σ.weakIds_nodup⟩
      weakCB := fun c => if c = cbFresh then some ⟨some o, 1⟩ else σ.weakCB c
      weakCB_dom := by
        intro c
        by_cases hc : c = cbFresh
        · subst hc; simp
        · simp [hc, σ.weakCB_dom c] }

/-- `WeakUpgrade(cb)` (`SPEC.md` §2.3(8)). -/
def execWeakUpgrade (σ : SafeState) (cb : WeakId) : SafeState :=
  match σ.weakCB cb with
  | some ⟨some o, _⟩ => execAddRoot σ o
  | _ => σ

/-- `WeakRelease(cb)` (`SPEC.md` §2.3(9)). -/
def execWeakRelease (σ : SafeState) (cb : WeakId) : SafeState :=
  match hwr : σ.weakCB cb with
  | none => σ
  | some wr =>
    if wr.weakCount > 1 then
      { σ with
        weakCB := fun c => if c = cb then some { wr with weakCount := wr.weakCount - 1 } else σ.weakCB c
        weakCB_dom := by
          intro c
          by_cases hc : c = cb
          · subst hc
            have hmem : c ∈ σ.weakIds := (σ.weakCB_dom c).mp (by simp [hwr])
            simp [hmem]
          · simp [hc, σ.weakCB_dom c] }
    else
      let σ1 := match wr.target with
        | some o => σ.updateObj o (fun r => { r with hasWeak := false })
        | none => σ
      { σ1 with
        weakIds := σ.weakIds.filter (fun c => decide (c ≠ cb))
        weakIds_nodup := list_nodup_filter σ.weakIds_nodup _
        weakCB := fun c => if c = cb then none else σ.weakCB c
        weakCB_dom := by
          intro c
          rw [List.mem_filter, decide_eq_true_eq]
          by_cases hc : c = cb
          · simp [hc]
          · simp [hc, σ.weakCB_dom c] }

/-- Safe-point mutator transition relation `MutatorStep TG σ σ'` (`SPEC.md` §2.3). -/
inductive MutatorStep (TG : TypeGraph) : SafeState → SafeState → Prop where
  | alloc {σ : SafeState} {o : ObjId} (hfresh : o ∉ σ.liveIds) (t : TypeId) :
      MutatorStep TG σ (execAlloc TG σ o hfresh t)
  | addRoot {σ : SafeState} {o : ObjId} (ho : o ∈ σ.liveIds) :
      MutatorStep TG σ (execAddRoot σ o)
  | dropRoot {σ : SafeState} {o : ObjId} (hroot : σ.roots o ≥ 1) :
      MutatorStep TG σ (execDropRoot TG σ o)
  | storeCopy {σ : SafeState} {u : ObjId} {ru : ObjRecord} {s : SlotId} {y : Val}
      (π : StoreBarrierPolicy)
      (hu : σ.heap u = some ru) (harc : ru.immortal = false)
      (hs : s ∈ TG.strongSlots ru.ty)
      (hy : ∀ v, y = Val.ptr v → v ∈ σ.liveIds)
      (hty : StoreTypeCompat TG σ u y)
      (hanchor : ReceiverExternalRootAnchor TG σ u s) :
      MutatorStep TG σ (execStoreCopy TG σ u s y π)
  | storeMove {σ : SafeState} {u : ObjId} {ru : ObjRecord} {s : SlotId} {y : Val}
      (π : StoreBarrierPolicy)
      (hu : σ.heap u = some ru) (harc : ru.immortal = false)
      (hs : s ∈ TG.strongSlots ru.ty)
      (hy_root : ∀ v, y = Val.ptr v → σ.roots v ≥ 1)
      (hty : StoreTypeCompat TG σ u y)
      (hanchor : ReceiverMoveAnchor TG σ u s y) :
      MutatorStep TG σ (execStoreMove TG σ u s y π)
  | storeMoveNullOrOOB {σ : SafeState} {y : Val}
      (hy_root : ∀ v, y = Val.ptr v → σ.roots v ≥ 1) :
      MutatorStep TG σ (execStoreMoveNullOrOOB TG σ y)
  | clearSlot {σ : SafeState} {u : ObjId} {ru : ObjRecord} {s : SlotId}
      (hu : σ.heap u = some ru) (harc : ru.immortal = false)
      (hs : s ∈ TG.strongSlots ru.ty)
      (hanchor : ReceiverExternalRootAnchor TG σ u s) :
      MutatorStep TG σ (execClearSlot TG σ u s)
  | weakDowngrade {σ : SafeState} {o : ObjId} {cbFresh : WeakId}
      (ho_arc : σ.isArc o = true) (hfresh : cbFresh ∉ σ.weakIds) :
      MutatorStep TG σ (execWeakDowngrade σ o cbFresh hfresh)
  | weakUpgrade {σ : SafeState} {cb : WeakId} (hcb : cb ∈ σ.weakIds) :
      MutatorStep TG σ (execWeakUpgrade σ cb)
  | weakRelease {σ : SafeState} {cb : WeakId} (hcb : cb ∈ σ.weakIds)
      (hflag : ∀ c wr o r, σ.weakCB c = some wr → wr.target = some o → σ.heap o = some r → r.hasWeak = true) :
      MutatorStep TG σ (execWeakRelease σ cb)

/-! ## 2.7 Theorem 1 — Conservation of ARC Accounting & Structural Preservation (`SPEC.md` §2.4) -/

theorem recordWitness_preserves_structural {TG : TypeGraph} {σ : SafeState}
    (hs : StructuralWF TG σ) {u : ObjId} (hcyc : σ.isCycObj TG u = true) :
    StructuralWF TG (σ.recordWitness u) ∧
    (∀ e, e ∈ ((σ.recordWitness u).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges) ∧
    (∀ o, (σ.recordWitness u).witnesses o ↔ σ.witnesses o ∨ o = u) := by
  have hu_live : u ∈ σ.liveIds := SafeState.isCycObj_mem_liveIds hcyc
  unfold SafeState.recordWitness
  by_cases hw : u ∈ σ.sNew ∨ u ∈ σ.sOld
  · simp only [hw]
    exact ⟨hs, fun _ => Iff.rfl, fun o => ⟨Or.inl, fun h => h.elim id (fun heq => by subst heq; exact hw)⟩⟩
  · simp only [hw]
    let σ' := { σ.updateObj u (fun r => { r with inWitness := true }) with
      sNew := u :: σ.sNew
      sNew_nodup := List.nodup_cons.mpr ⟨fun h => hw (Or.inl h), σ.sNew_nodup⟩ }
    have hE : ∀ e, e ∈ (σ'.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
      intro e
      simp only [σ', SafeState.G_heap, SafeState.mem_heapEdges_iff, SafeState.updateObj]
      by_cases hsrc : e.src = u
      · subst hsrc
        simp only [ite_true]
        cases hu : σ.heap e.src with
        | none => simp
        | some ru => simp
      · simp [hsrc]
    have hW : ∀ o, σ'.witnesses o ↔ σ.witnesses o ∨ o = u := by
      intro o
      simp only [σ', SafeState.witnesses, List.mem_cons]
      exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inr (fun h2 => Or.inl (Or.inl h2)))
                             (fun h => Or.inl (Or.inr h)),
             fun h => h.elim (fun h1 => h1.elim (fun h2 => Or.inl (Or.inr h2)) Or.inr)
                             (fun h => Or.inl (Or.inl h))⟩
    have hsw : StructuralWF TG σ' := {
      slots_dom := fun o r hr => by
        simp only [σ', SafeState.updateObj] at hr
        by_cases ho : o = u
        · subst ho; simp only [ite_true, Option.map_eq_some_iff] at hr
          obtain ⟨r0, hr0, rfl⟩ := hr; exact hs.slots_dom o r0 hr0
        · simp only [ho, ite_false] at hr; exact hs.slots_dom o r hr
      i1_arc_accounting := fun o r hr himm => by
        rw [inDeg_eq_of_same_edges hE o]
        simp only [σ', SafeState.updateObj] at hr
        by_cases ho : o = u
        · subst ho; simp only [ite_true, Option.map_eq_some_iff] at hr
          obtain ⟨r0, hr0, rfl⟩ := hr; exact hs.i1_arc_accounting o r0 hr0 himm
        · simp only [ho, ite_false] at hr; exact hs.i1_arc_accounting o r hr himm
      i1_immortal := fun o r hr himm => by
        simp only [σ', SafeState.updateObj] at hr
        by_cases ho : o = u
        · subst ho; simp only [ite_true, Option.map_eq_some_iff] at hr
          obtain ⟨r0, hr0, rfl⟩ := hr; exact hs.i1_immortal o r0 hr0 himm
        · simp only [ho, ite_false] at hr; exact hs.i1_immortal o r hr himm
      i2_live_pos := fun o r hr => by
        simp only [σ', SafeState.updateObj] at hr
        by_cases ho : o = u
        · subst ho; simp only [ite_true, Option.map_eq_some_iff] at hr
          obtain ⟨r0, hr0, rfl⟩ := hr; exact hs.i2_live_pos o r0 hr0
        · simp only [ho, ite_false] at hr; exact hs.i2_live_pos o r hr
      i3_root_closure := hs.i3_root_closure
      i3_heap_closure := fun o r s v hr hs_slot hval => by
        simp only [σ', SafeState.updateObj] at hr
        by_cases ho : o = u
        · subst ho; simp only [ite_true, Option.map_eq_some_iff] at hr
          obtain ⟨r0, hr0, rfl⟩ := hr; exact hs.i3_heap_closure o r0 s v hr0 hs_slot hval
        · simp only [ho, ite_false] at hr; exact hs.i3_heap_closure o r s v hr hs_slot hval
      i3_weak_closure := fun cb wr hcb => by
        have ⟨hc, ht⟩ := hs.i3_weak_closure cb wr hcb
        refine ⟨hc, fun o ho => ?_⟩
        have ho_arc := ht o ho
        unfold SafeState.isArc at ho_arc ⊢
        simp only [σ', SafeState.updateObj]
        by_cases h : o = u
        · subst h; simp only [ite_true]; cases h0 : σ.heap o <;> simp only [h0, Option.map_none, Option.map_some] at ho_arc ⊢ <;> exact ho_arc
        · simpa [h] using ho_arc
      i3_weak_unique := fun o r hr => by
        simp only [σ', SafeState.updateObj] at hr
        by_cases ho : o = u
        · subst ho; simp only [ite_true, Option.map_eq_some_iff] at hr
          obtain ⟨r0, hr0, rfl⟩ := hr; exact hs.i3_weak_unique o r0 hr0
        · simp only [ho, ite_false] at hr; exact hs.i3_weak_unique o r hr
      i4_disjoint := fun o ⟨h1, h2⟩ => by
        cases List.mem_cons.mp h1 with
        | inl heq => subst heq; exact hw (Or.inr h2)
        | inr h1' => exact hs.i4_disjoint o ⟨h1', h2⟩
      i4_subset_cyc := fun o hwo => by
        have hcyc_o : σ.isCycObj TG o = true := by
          rcases (hW o).mp hwo with h1 | rfl
          · exact hs.i4_subset_cyc o h1
          · exact hcyc
        unfold SafeState.isCycObj at hcyc_o ⊢
        simp only [σ', SafeState.updateObj]
        by_cases h : o = u
        · subst h; simp only [ite_true]; cases h0 : σ.heap o <;> simp only [h0, Option.map_none, Option.map_some] at hcyc_o ⊢ <;> exact hcyc_o
        · simpa [h] using hcyc_o
      i4_header_bit := fun o r hr => by
        rw [hW o]
        simp only [σ', SafeState.updateObj] at hr
        by_cases ho : o = u
        · subst ho; simp only [ite_true, Option.map_eq_some_iff] at hr
          obtain ⟨r0, hr0, rfl⟩ := hr; simp
        · simp only [ho, ite_false] at hr
          rw [hs.i4_header_bit o r hr]
          simp [ho]
      i6_prim_leaf_closure := fun e he ru rv hru hrv hprim => by
        have he0 := (hE e).mp he
        have hru' : ∃ ru0, σ.heap e.src = some ru0 ∧ ru.ty = ru0.ty := by
          simp only [σ', SafeState.updateObj] at hru
          by_cases h : e.src = u
          · subst h; simp only [ite_true, Option.map_eq_some_iff] at hru
            obtain ⟨r0, hr0, rfl⟩ := hru; exact ⟨r0, hr0, rfl⟩
          · simp only [h, ite_false] at hru; exact ⟨ru, hru, rfl⟩
        have hrv' : ∃ rv0, σ.heap e.dst = some rv0 ∧ rv.ty = rv0.ty := by
          simp only [σ', SafeState.updateObj] at hrv
          by_cases h : e.dst = u
          · subst h; simp only [ite_true, Option.map_eq_some_iff] at hrv
            obtain ⟨r0, hr0, rfl⟩ := hrv; exact ⟨r0, hr0, rfl⟩
          · simp only [h, ite_false] at hrv; exact ⟨rv, hrv, rfl⟩
        obtain ⟨ru0, hru0, htyu⟩ := hru'
        obtain ⟨rv0, hrv0, htyv⟩ := hrv'
        rw [htyu] at hprim
        rw [htyu, htyv]
        exact hs.i6_prim_leaf_closure e he0 ru0 rv0 hru0 hrv0 hprim
      i6_type_graph := fun e he ru rv hru hrv hnp => by
        have he0 := (hE e).mp he
        have hru' : ∃ ru0, σ.heap e.src = some ru0 ∧ ru.ty = ru0.ty := by
          simp only [σ', SafeState.updateObj] at hru
          by_cases h : e.src = u
          · subst h; simp only [ite_true, Option.map_eq_some_iff] at hru
            obtain ⟨r0, hr0, rfl⟩ := hru; exact ⟨r0, hr0, rfl⟩
          · simp only [h, ite_false] at hru; exact ⟨ru, hru, rfl⟩
        have hrv' : ∃ rv0, σ.heap e.dst = some rv0 ∧ rv.ty = rv0.ty := by
          simp only [σ', SafeState.updateObj] at hrv
          by_cases h : e.dst = u
          · subst h; simp only [ite_true, Option.map_eq_some_iff] at hrv
            obtain ⟨r0, hr0, rfl⟩ := hrv; exact ⟨r0, hr0, rfl⟩
          · simp only [h, ite_false] at hrv; exact ⟨rv, hrv, rfl⟩
        obtain ⟨ru0, hru0, htyu⟩ := hru'
        obtain ⟨rv0, hrv0, htyv⟩ := hrv'
        rw [htyv] at hnp
        rw [htyu, htyv]
        exact hs.i6_type_graph e he0 ru0 rv0 hru0 hrv0 hnp
    }
    exact ⟨hsw, hE, hW⟩

/-- Pre-release accounting at intermediate micro-state `σ_3` for `StoreCopy` (Parts A1, A2, A3). -/
theorem storeCopy_preRelease {TG : TypeGraph} {σ : SafeState} (hs : StructuralWF TG σ)
    {u : ObjId} {ru : ObjRecord} (hu : σ.heap u = some ru)
    {s : SlotId} (hslot : s ∈ TG.strongSlots ru.ty) {y : Val}
    (hy : ∀ v, y = Val.ptr v → v ∈ σ.liveIds)
    (hty : StoreTypeCompat TG σ u y) :
    let σ1 := micro1_copy σ y
    let zOld := micro2_loadOld σ1 u s
    let σ3 := micro3_overwrite σ1 u s y
    let Q := match zOld with | some (Val.ptr z) => if σ3.isArc z then [z] else [] | _ => []
    PreReleaseWF TG σ3 Q := by
  intro σ1 zOld σ3 Q
  -- Step 1: `σ1` only possibly increments `rc` of `y = ptr v` (when non-immortal), keeping slots/edges identical.
  have h1_heap_pres : ∀ o r1, σ1.heap o = some r1 →
      ∃ r0, σ.heap o = some r0 ∧
        r1.ty = r0.ty ∧ r1.immortal = r0.immortal ∧ r1.slots = r0.slots ∧
        r1.hasWeak = r0.hasWeak ∧ r1.inWitness = r0.inWitness ∧
        r1.rc = r0.rc + (if y = Val.ptr o ∧ r0.immortal = false then 1 else 0) := by
    intro o r1 hr1
    unfold σ1 micro1_copy at hr1
    cases y with
    | null => exact ⟨r1, hr1, rfl, rfl, rfl, rfl, rfl, by simp⟩
    | scalar => exact ⟨r1, hr1, rfl, rfl, rfl, rfl, rfl, by simp⟩
    | ptr v =>
      cases hv : σ.heap v with
      | none =>
        simp only [hv] at hr1
        have hne : v ≠ o := fun h => by subst h; rw [hv] at hr1; cases hr1
        exact ⟨r1, hr1, rfl, rfl, rfl, rfl, rfl, by simp [hne]⟩
      | some rv =>
        simp only [hv] at hr1
        cases himmv : rv.immortal with
        | true =>
          simp only [himmv, ite_true] at hr1
          by_cases hvo : v = o
          · subst hvo; rw [hv] at hr1; cases hr1
            exact ⟨r1, hv, rfl, rfl, rfl, rfl, rfl, by simp [himmv]⟩
          · exact ⟨r1, hr1, rfl, rfl, rfl, rfl, rfl, by simp [hvo]⟩
        | false =>
          simp only [himmv, Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj] at hr1
          by_cases hov : o = v
          · subst hov
            simp only [ite_true, hv, Option.map_some, Option.some.injEq] at hr1
            cases hr1
            exact ⟨rv, hv, rfl, rfl, rfl, rfl, rfl, by simp [himmv]⟩
          · simp only [hov, ite_false] at hr1
            exact ⟨r1, hr1, rfl, rfl, rfl, rfl, rfl, by simp [Ne.symm hov]⟩
  have h1_live : σ1.liveIds = σ.liveIds := by
    unfold σ1 micro1_copy
    cases y with
    | null => rfl | scalar => rfl
    | ptr v => dsimp only; cases σ.heap v with | none => rfl | some rv => cases h : rv.immortal <;> simp [h, SafeState.setRc, SafeState.updateObj]
  have h1_roots : σ1.roots = σ.roots := by
    unfold σ1 micro1_copy
    cases y with
    | null => rfl | scalar => rfl
    | ptr v => dsimp only; cases σ.heap v with | none => rfl | some rv => cases h : rv.immortal <;> simp [h, SafeState.setRc, SafeState.updateObj]
  have h1_sNew : σ1.sNew = σ.sNew := by
    unfold σ1 micro1_copy
    cases y with
    | null => rfl | scalar => rfl
    | ptr v => dsimp only; cases σ.heap v with | none => rfl | some rv => cases h : rv.immortal <;> simp [h, SafeState.setRc, SafeState.updateObj]
  have h1_sOld : σ1.sOld = σ.sOld := by
    unfold σ1 micro1_copy
    cases y with
    | null => rfl | scalar => rfl
    | ptr v => dsimp only; cases σ.heap v with | none => rfl | some rv => cases h : rv.immortal <;> simp [h, SafeState.setRc, SafeState.updateObj]
  have h1_weakCB : σ1.weakCB = σ.weakCB := by
    unfold σ1 micro1_copy
    cases y with
    | null => rfl | scalar => rfl
    | ptr v => dsimp only; cases σ.heap v with | none => rfl | some rv => cases h : rv.immortal <;> simp [h, SafeState.setRc, SafeState.updateObj]
  have h1_edges : ∀ e, e ∈ (σ1.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
    intro e
    unfold σ1 micro1_copy
    cases y with
    | null => exact Iff.rfl | scalar => exact Iff.rfl
    | ptr v =>
      dsimp only
      cases σ.heap v with
      | none => exact Iff.rfl
      | some rv =>
        cases h : rv.immortal with
        | false => simp only [h, Bool.false_eq_true, ite_false]; exact SafeState.setRc_G_heap_edges TG σ v (rv.rc + 1) e
        | true => simp only [h, ite_true]
  have h1_inDeg : ∀ o, inDeg (σ1.G_heap TG) o = inDeg (σ.G_heap TG) o :=
    fun o => inDeg_eq_of_same_edges h1_edges o
  have hsome_u1 : (σ1.heap u).isSome := (σ1.heap_dom u).mpr (h1_live ▸ (σ.heap_dom u).mp (by simp [hu]))
  cases hu1 : σ1.heap u with
  | none => simp [hu1] at hsome_u1
  | some ru1 =>
    obtain ⟨ru0, hru0, hty_u, himm_u, hsl_u, hwk_u, hwit_u, hrc_u⟩ := h1_heap_pres u ru1 hu1
    rw [hu] at hru0; cases hru0
    have hslot1 : s ∈ TG.strongSlots ru1.ty := hty_u ▸ hslot
    have hzOld_eq : zOld = ru.slots s := by simp [zOld, micro2_loadOld, hu1, hsl_u]
    have h3_heap_pres : ∀ o r3, σ3.heap o = some r3 →
        ∃ r0, σ.heap o = some r0 ∧
          r3.ty = r0.ty ∧ r3.immortal = r0.immortal ∧
          r3.hasWeak = r0.hasWeak ∧ r3.inWitness = r0.inWitness ∧
          r3.rc = r0.rc + (if y = Val.ptr o ∧ r0.immortal = false then 1 else 0) ∧
          (∀ s', r3.slots s' = if o = u ∧ s' = s then some y else r0.slots s') := by
      intro o r3 hr3
      unfold σ3 micro3_overwrite SafeState.setSlot SafeState.updateObj at hr3
      by_cases ho : o = u
      · subst ho
        simp only [ite_true, hu1, Option.map_some, Option.some.injEq] at hr3
        subst hr3
        refine ⟨ru, hu, hty_u, himm_u, hwk_u, hwit_u, hrc_u, fun s' => ?_⟩
        by_cases hs' : s' = s <;> simp [hs', hsl_u]
      · simp only [ho, ite_false] at hr3
        obtain ⟨r0, hr0, hty0, himm0, hsl0, hwk0, hwit0, hrc0⟩ := h1_heap_pres o r3 hr3
        exact ⟨r0, hr0, hty0, himm0, hwk0, hwit0, hrc0, fun s' => by simp [ho, hsl0]⟩
    have h3_live : σ3.liveIds = σ.liveIds := h1_live
    have h3_isArc : ∀ o, σ3.isArc o = σ.isArc o := by
      intro o
      unfold SafeState.isArc
      cases h3o : σ3.heap o with
      | none =>
        have hnot : o ∉ σ.liveIds := by
          rw [← h3_live, ← σ3.heap_dom]; simp [h3o]
        cases h0o : σ.heap o with
        | none => rfl
        | some _ => exact absurd ((σ.heap_dom o).mp (by simp [h0o])) hnot
      | some r3 =>
        obtain ⟨r0, hr0, _, himm0, _, _, _, _⟩ := h3_heap_pres o r3 h3o
        simp only [hr0, himm0]
    have h3_isCyc : ∀ o, σ3.isCycObj TG o = σ.isCycObj TG o := by
      intro o
      unfold SafeState.isCycObj
      cases h3o : σ3.heap o with
      | none =>
        have hnot : o ∉ σ.liveIds := by rw [← h3_live, ← σ3.heap_dom]; simp [h3o]
        cases h0o : σ.heap o with
        | none => rfl
        | some _ => exact absurd ((σ.heap_dom o).mp (by simp [h0o])) hnot
      | some r3 =>
        obtain ⟨r0, hr0, hty0, _, _, _, _, _⟩ := h3_heap_pres o r3 h3o
        simp only [hr0, hty0]
    have hQ_count : ∀ o r0, σ.heap o = some r0 → r0.immortal = false →
        Q.count o = if ru.slots s = some (Val.ptr o) ∧ o ∈ σ.liveIds then 1 else 0 := by
      intro o r0 hr0 himm0
      have ho_live : o ∈ σ.liveIds := (σ.heap_dom o).mp (by simp [hr0])
      have ho_arc : σ3.isArc o = true := by rw [h3_isArc]; simp [SafeState.isArc, hr0, himm0]
      unfold Q; rw [hzOld_eq]
      cases hold : ru.slots s with
      | none => simp
      | some val =>
        cases val with
        | null => simp
        | scalar => simp
        | ptr z =>
          by_cases hzo : z = o
          · subst hzo; simp [ho_arc, ho_live]
          · by_cases hz_arc : σ3.isArc z = true <;> simp [hz_arc, hzo]
    refine {
      slots_dom := fun o r3 hr3 s' => by
        obtain ⟨r0, hr0, hty0, _, _, _, _, hsl0⟩ := h3_heap_pres o r3 hr3
        rw [hsl0 s', hty0]
        by_cases h : o = u ∧ s' = s
        · rcases h with ⟨rfl, rfl⟩
          rw [hu] at hr0; cases hr0
          simp [hslot]
        · simp [h, hs.slots_dom o r0 hr0 s']
      modified_accounting := fun o r3 hr3 himm3 => by
        obtain ⟨r0, hr0, _, himm0, _, _, hrc0, _⟩ := h3_heap_pres o r3 hr3
        have himm0' : r0.immortal = false := himm0.symm.trans himm3
        have ho_live : o ∈ σ.liveIds := (σ.heap_dom o).mp (by simp [hr0])
        have hdelta := SafeState.setSlot_inDeg_delta TG σ1 hu1 hslot1 y o
        rw [h1_inDeg o, h1_live, hsl_u] at hdelta
        have hacc0 := hs.i1_arc_accounting o r0 hr0 himm0'
        have hq := hQ_count o r0 hr0 himm0'
        change r3.rc = inDeg ((σ1.setSlot u s y).G_heap TG) o + σ1.roots o + Q.count o
        rw [h1_roots]
        by_cases hyo : y = Val.ptr o
        · subst hyo
          simp only [ho_live, himm0', and_true, ite_true] at hdelta hrc0 hq
          omega
        · simp only [hyo, ho_live, himm0', and_true, ite_false] at hdelta hrc0 hq
          omega
      i1_immortal := fun o r3 hr3 himm3 => by
        obtain ⟨r0, hr0, hty0, himm0, hwk0, _, _, _⟩ := h3_heap_pres o r3 hr3
        rw [hty0, hwk0]
        exact hs.i1_immortal o r0 hr0 (himm0.symm.trans himm3)
      i2_live_pos := fun o r3 hr3 => by
        obtain ⟨r0, hr0, _, _, _, _, hrc0, _⟩ := h3_heap_pres o r3 hr3
        have := hs.i2_live_pos o r0 hr0
        omega
      i3_root_closure := fun o ho => h3_live ▸ hs.i3_root_closure o (h1_roots ▸ ho)
      i3_heap_closure := fun o r3 s' v hr3 hs' hval => by
        obtain ⟨r0, hr0, hty0, _, _, _, _, hsl0⟩ := h3_heap_pres o r3 hr3
        rw [hsl0 s'] at hval
        rw [h3_live]
        by_cases h : o = u ∧ s' = s
        · simp only [h, and_self, ite_true, Option.some.injEq] at hval
          exact hy v hval
        · simp only [h, ite_false] at hval
          exact hs.i3_heap_closure o r0 s' v hr0 (hty0 ▸ hs') hval
      i3_weak_closure := fun cb wr hcb => by
        have ⟨hc, ht⟩ := hs.i3_weak_closure cb wr (h1_weakCB ▸ hcb)
        exact ⟨hc, fun o ho => by rw [h3_isArc]; exact ht o ho⟩
      i3_weak_unique := fun o r3 hr3 => by
        obtain ⟨r0, hr0, _, _, hwk0, _, _, _⟩ := h3_heap_pres o r3 hr3
        rw [hwk0]
        simpa [σ3, micro3_overwrite, SafeState.setSlot, SafeState.updateObj, h1_weakCB] using
          hs.i3_weak_unique o r0 hr0
      i4_disjoint := fun o h => hs.i4_disjoint o (by simpa [σ3, micro3_overwrite, SafeState.setSlot, SafeState.updateObj, h1_sNew, h1_sOld] using h)
      i4_subset_cyc := fun o hw => by
        rw [h3_isCyc]
        exact hs.i4_subset_cyc o (by simpa [SafeState.witnesses, σ3, micro3_overwrite, SafeState.setSlot, SafeState.updateObj, h1_sNew, h1_sOld] using hw)
      i4_header_bit := fun o r3 hr3 => by
        obtain ⟨r0, hr0, _, _, _, hwit0, _, _⟩ := h3_heap_pres o r3 hr3
        rw [hwit0]
        simpa [SafeState.witnesses, σ3, micro3_overwrite, SafeState.setSlot, SafeState.updateObj, h1_sNew, h1_sOld] using
          hs.i4_header_bit o r0 hr0
      i6_prim_leaf_closure := fun e he ru' rv' hru' hrv' hprim => by
        obtain ⟨ru0, hru0, htyu, _, _, _, _, _⟩ := h3_heap_pres e.src ru' hru'
        obtain ⟨rv0, hrv0, htyv, _, _, _, _, _⟩ := h3_heap_pres e.dst rv' hrv'
        rw [htyu] at hprim; rw [htyu, htyv]
        rcases (SafeState.setSlot_G_heap_edges TG σ1 hu1 hslot1 y e).mp he with
          ⟨rfl, _, hy_eq, _⟩ | ⟨he1, _⟩
        · rw [hu] at hru0; cases hru0
          exact (hty ru e.dst rv0 hu hy_eq hrv0).1 hprim
        · exact hs.i6_prim_leaf_closure e ((h1_edges e).mp he1) ru0 rv0 hru0 hrv0 hprim
      i6_type_graph := fun e he ru' rv' hru' hrv' hnp => by
        obtain ⟨ru0, hru0, htyu, _, _, _, _, _⟩ := h3_heap_pres e.src ru' hru'
        obtain ⟨rv0, hrv0, htyv, _, _, _, _, _⟩ := h3_heap_pres e.dst rv' hrv'
        rw [htyv] at hnp; rw [htyu, htyv]
        rcases (SafeState.setSlot_G_heap_edges TG σ1 hu1 hslot1 y e).mp he with
          ⟨rfl, _, hy_eq, _⟩ | ⟨he1, _⟩
        · rw [hu] at hru0; cases hru0
          exact (hty ru e.dst rv0 hu hy_eq hrv0).2 hnp
        · exact hs.i6_type_graph e ((h1_edges e).mp he1) ru0 rv0 hru0 hrv0 hnp
      worklist_arc := fun w hw => by
        unfold Q at hw
        cases hzo : zOld with
        | none => rw [hzo] at hw; cases hw
        | some val =>
          rw [hzo] at hw
          cases val with
          | null => cases hw
          | scalar => cases hw
          | ptr z =>
            by_cases hz : σ3.isArc z = true
            · simp only [hz, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hw
              subst hw; exact hz
            · simp [hz] at hw
    }

/-- Pre-release accounting at intermediate micro-state `σ_3` for `StoreMove` (Parts B1, B2, B3,
    including self-overwrite `y = z_old = ptr v` and self-cycle `u.s = move(u)`). -/
theorem storeMove_preRelease {TG : TypeGraph} {σ : SafeState} (hs : StructuralWF TG σ)
    {u : ObjId} {ru : ObjRecord} (hu : σ.heap u = some ru)
    {s : SlotId} (hslot : s ∈ TG.strongSlots ru.ty) {y : Val}
    (hy_root : ∀ v, y = Val.ptr v → σ.roots v ≥ 1)
    (hty : StoreTypeCompat TG σ u y) :
    let σ1 := micro1_move σ y
    let zOld := micro2_loadOld σ1 u s
    let σ3 := micro3_overwrite σ1 u s y
    let Q := match zOld with | some (Val.ptr z) => if σ3.isArc z then [z] else [] | _ => []
    PreReleaseWF TG σ3 Q := by
  intro σ1 zOld σ3 Q
  have hy_live : ∀ v, y = Val.ptr v → v ∈ σ.liveIds := fun v hv =>
    hs.i3_root_closure v (hy_root v hv)
  have h1_heap : σ1.heap = σ.heap := by unfold σ1 micro1_move; cases y <;> rfl
  have h1_live : σ1.liveIds = σ.liveIds := by unfold σ1 micro1_move; cases y <;> rfl
  have h1_sNew : σ1.sNew = σ.sNew := by unfold σ1 micro1_move; cases y <;> rfl
  have h1_sOld : σ1.sOld = σ.sOld := by unfold σ1 micro1_move; cases y <;> rfl
  have h1_weakCB : σ1.weakCB = σ.weakCB := by unfold σ1 micro1_move; cases y <;> rfl
  have h1_edges : ∀ e, e ∈ (σ1.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
    intro e; unfold σ1 micro1_move; cases y <;> exact Iff.rfl
  have h1_inDeg : ∀ o, inDeg (σ1.G_heap TG) o = inDeg (σ.G_heap TG) o :=
    fun o => inDeg_eq_of_same_edges h1_edges o
  have h1_roots : ∀ o, σ1.roots o + (if y = Val.ptr o then 1 else 0) = σ.roots o := by
    intro o
    unfold σ1 micro1_move SafeState.decRoot
    cases y with
    | null => simp
    | scalar => simp
    | ptr v =>
      by_cases hov : o = v
      · subst hov
        have hpos := hy_root o rfl
        simp; omega
      · simp [hov, Ne.symm hov]
  have hu1 : σ1.heap u = some ru := h1_heap ▸ hu
  have hzOld_eq : zOld = ru.slots s := by simp [zOld, micro2_loadOld, hu1]
  have h3_heap_pres : ∀ o r3, σ3.heap o = some r3 →
      ∃ r0, σ.heap o = some r0 ∧
        r3.ty = r0.ty ∧ r3.immortal = r0.immortal ∧
        r3.hasWeak = r0.hasWeak ∧ r3.inWitness = r0.inWitness ∧
        r3.rc = r0.rc ∧
        (∀ s', r3.slots s' = if o = u ∧ s' = s then some y else r0.slots s') := by
    intro o r3 hr3
    unfold σ3 micro3_overwrite SafeState.setSlot SafeState.updateObj at hr3
    by_cases ho : o = u
    · subst ho
      simp only [ite_true, hu1, Option.map_some, Option.some.injEq] at hr3
      subst hr3
      refine ⟨ru, hu, rfl, rfl, rfl, rfl, rfl, fun s' => ?_⟩
      by_cases hs' : s' = s <;> simp [hs']
    · simp only [ho, ite_false] at hr3
      rw [h1_heap] at hr3
      exact ⟨r3, hr3, rfl, rfl, rfl, rfl, rfl, fun s' => by simp [ho]⟩
  have h3_live : σ3.liveIds = σ.liveIds := h1_live
  have h3_isArc : ∀ o, σ3.isArc o = σ.isArc o := by
    intro o
    unfold SafeState.isArc
    cases h3o : σ3.heap o with
    | none =>
      have hnot : o ∉ σ.liveIds := by rw [← h3_live, ← σ3.heap_dom]; simp [h3o]
      cases h0o : σ.heap o with
      | none => rfl
      | some _ => exact absurd ((σ.heap_dom o).mp (by simp [h0o])) hnot
    | some r3 =>
      obtain ⟨r0, hr0, _, himm0, _, _, _, _⟩ := h3_heap_pres o r3 h3o
      simp only [hr0, himm0]
  have h3_isCyc : ∀ o, σ3.isCycObj TG o = σ.isCycObj TG o := by
    intro o
    unfold SafeState.isCycObj
    cases h3o : σ3.heap o with
    | none =>
      have hnot : o ∉ σ.liveIds := by rw [← h3_live, ← σ3.heap_dom]; simp [h3o]
      cases h0o : σ.heap o with
      | none => rfl
      | some _ => exact absurd ((σ.heap_dom o).mp (by simp [h0o])) hnot
    | some r3 =>
      obtain ⟨r0, hr0, hty0, _, _, _, _, _⟩ := h3_heap_pres o r3 h3o
      simp only [hr0, hty0]
  have hQ_count : ∀ o r0, σ.heap o = some r0 → r0.immortal = false →
      Q.count o = if ru.slots s = some (Val.ptr o) ∧ o ∈ σ.liveIds then 1 else 0 := by
    intro o r0 hr0 himm0
    have ho_live : o ∈ σ.liveIds := (σ.heap_dom o).mp (by simp [hr0])
    have ho_arc : σ3.isArc o = true := by rw [h3_isArc]; simp [SafeState.isArc, hr0, himm0]
    unfold Q; rw [hzOld_eq]
    cases hold : ru.slots s with
    | none => simp
    | some val =>
      cases val with
      | null => simp
      | scalar => simp
      | ptr z =>
        by_cases hzo : z = o
        · subst hzo; simp [ho_arc, ho_live]
        · by_cases hz_arc : σ3.isArc z = true <;> simp [hz_arc, hzo]
  refine {
    slots_dom := fun o r3 hr3 s' => by
      obtain ⟨r0, hr0, hty0, _, _, _, _, hsl0⟩ := h3_heap_pres o r3 hr3
      rw [hsl0 s', hty0]
      by_cases h : o = u ∧ s' = s
      · rcases h with ⟨rfl, rfl⟩
        rw [hu] at hr0; cases hr0
        simp [hslot]
      · simp [h, hs.slots_dom o r0 hr0 s']
    modified_accounting := fun o r3 hr3 himm3 => by
      obtain ⟨r0, hr0, _, himm0, _, _, hrc0, _⟩ := h3_heap_pres o r3 hr3
      have himm0' : r0.immortal = false := himm0.symm.trans himm3
      have ho_live : o ∈ σ.liveIds := (σ.heap_dom o).mp (by simp [hr0])
      have hdelta := SafeState.setSlot_inDeg_delta TG σ1 hu1 hslot y o
      rw [h1_inDeg o, h1_live] at hdelta
      have hacc0 := hs.i1_arc_accounting o r0 hr0 himm0'
      have hq := hQ_count o r0 hr0 himm0'
      have hrt := h1_roots o
      change r3.rc = inDeg ((σ1.setSlot u s y).G_heap TG) o + σ1.roots o + Q.count o
      by_cases hyo : y = Val.ptr o
      · subst hyo
        simp only [ho_live, and_true, ite_true] at hdelta hrt hq
        omega
      · simp only [hyo, ho_live, and_true, ite_false] at hdelta hrt hq
        omega
    i1_immortal := fun o r3 hr3 himm3 => by
      obtain ⟨r0, hr0, hty0, himm0, hwk0, _, _, _⟩ := h3_heap_pres o r3 hr3
      rw [hty0, hwk0]
      exact hs.i1_immortal o r0 hr0 (himm0.symm.trans himm3)
    i2_live_pos := fun o r3 hr3 => by
      obtain ⟨r0, hr0, _, _, _, _, hrc0, _⟩ := h3_heap_pres o r3 hr3
      exact hrc0 ▸ hs.i2_live_pos o r0 hr0
    i3_root_closure := fun o ho => by
      have hrt := h1_roots o
      have ho1 : σ1.roots o ≥ 1 := ho
      have hpos : σ.roots o ≥ 1 := by omega
      exact h3_live ▸ hs.i3_root_closure o hpos
    i3_heap_closure := fun o r3 s' v hr3 hs' hval => by
      obtain ⟨r0, hr0, hty0, _, _, _, _, hsl0⟩ := h3_heap_pres o r3 hr3
      rw [hsl0 s'] at hval
      rw [h3_live]
      by_cases h : o = u ∧ s' = s
      · simp only [h, and_self, ite_true, Option.some.injEq] at hval
        exact hy_live v hval
      · simp only [h, ite_false] at hval
        exact hs.i3_heap_closure o r0 s' v hr0 (hty0 ▸ hs') hval
    i3_weak_closure := fun cb wr hcb => by
      have ⟨hc, ht⟩ := hs.i3_weak_closure cb wr (h1_weakCB ▸ hcb)
      exact ⟨hc, fun o ho => by rw [h3_isArc]; exact ht o ho⟩
    i3_weak_unique := fun o r3 hr3 => by
      obtain ⟨r0, hr0, _, _, hwk0, _, _, _⟩ := h3_heap_pres o r3 hr3
      rw [hwk0]
      simpa [σ3, micro3_overwrite, SafeState.setSlot, SafeState.updateObj, h1_weakCB] using
        hs.i3_weak_unique o r0 hr0
    i4_disjoint := fun o h => hs.i4_disjoint o (by simpa [σ3, micro3_overwrite, SafeState.setSlot, SafeState.updateObj, h1_sNew, h1_sOld] using h)
    i4_subset_cyc := fun o hw => by
      rw [h3_isCyc]
      exact hs.i4_subset_cyc o (by simpa [SafeState.witnesses, σ3, micro3_overwrite, SafeState.setSlot, SafeState.updateObj, h1_sNew, h1_sOld] using hw)
    i4_header_bit := fun o r3 hr3 => by
      obtain ⟨r0, hr0, _, _, _, hwit0, _, _⟩ := h3_heap_pres o r3 hr3
      rw [hwit0]
      simpa [SafeState.witnesses, σ3, micro3_overwrite, SafeState.setSlot, SafeState.updateObj, h1_sNew, h1_sOld] using
        hs.i4_header_bit o r0 hr0
    i6_prim_leaf_closure := fun e he ru' rv' hru' hrv' hprim => by
      obtain ⟨ru0, hru0, htyu, _, _, _, _, _⟩ := h3_heap_pres e.src ru' hru'
      obtain ⟨rv0, hrv0, htyv, _, _, _, _, _⟩ := h3_heap_pres e.dst rv' hrv'
      rw [htyu] at hprim; rw [htyu, htyv]
      rcases (SafeState.setSlot_G_heap_edges TG σ1 hu1 hslot y e).mp he with
        ⟨rfl, _, hy_eq, _⟩ | ⟨he1, _⟩
      · rw [hu] at hru0; cases hru0
        exact (hty ru e.dst rv0 hu hy_eq hrv0).1 hprim
      · exact hs.i6_prim_leaf_closure e ((h1_edges e).mp he1) ru0 rv0 hru0 hrv0 hprim
    i6_type_graph := fun e he ru' rv' hru' hrv' hnp => by
      obtain ⟨ru0, hru0, htyu, _, _, _, _, _⟩ := h3_heap_pres e.src ru' hru'
      obtain ⟨rv0, hrv0, htyv, _, _, _, _, _⟩ := h3_heap_pres e.dst rv' hrv'
      rw [htyv] at hnp; rw [htyu, htyv]
      rcases (SafeState.setSlot_G_heap_edges TG σ1 hu1 hslot y e).mp he with
        ⟨rfl, _, hy_eq, _⟩ | ⟨he1, _⟩
      · rw [hu] at hru0; cases hru0
        exact (hty ru e.dst rv0 hu hy_eq hrv0).2 hnp
      · exact hs.i6_type_graph e ((h1_edges e).mp he1) ru0 rv0 hru0 hrv0 hnp
    worklist_arc := fun w hw => by
      unfold Q at hw
      cases hzo : zOld with
      | none => rw [hzo] at hw; cases hw
      | some val =>
        rw [hzo] at hw
        cases val with
        | null => cases hw
        | scalar => cases hw
        | ptr z =>
          by_cases hz : σ3.isArc z = true
          · simp only [hz, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hw
            subst hw; exact hz
          · simp [hz] at hw
  }

/-- Helper finishing `μ_4` + `μ_5` from `PreReleaseWF TG σ3 Q`. -/
theorem micro4_5_preserves_structural {TG : TypeGraph} {σ3 : SafeState} {u : ObjId}
    {y : Val} {zOld : Option Val} (π : StoreBarrierPolicy)
    (hpre : PreReleaseWF TG σ3
      (match zOld with | some (Val.ptr z) => if σ3.isArc z then [z] else [] | _ => [])) :
    StructuralWF TG (micro5_witnessBarrier TG (micro4_releaseOld TG σ3 zOld) u y π) := by
  have h4 : StructuralWF TG (micro4_releaseOld TG σ3 zOld) := by
    unfold micro4_releaseOld
    cases zOld with
    | none => exact hpre.toStructural
    | some val =>
      cases val with
      | null => exact hpre.toStructural
      | scalar => exact hpre.toStructural
      | ptr z =>
        by_cases hz : σ3.isArc z = true
        · simp only [hz, ite_true] at hpre ⊢
          exact (lemma_1_1_cascadeRelease hpre).2.2.2.1
        · simp only [hz] at hpre ⊢
          exact hpre.toStructural
  unfold micro5_witnessBarrier
  cases π with
  | elide => exact h4
  | barrier =>
    cases y with
    | null => exact h4
    | scalar => exact h4
    | ptr v =>
      by_cases hcyc : (micro4_releaseOld TG σ3 zOld).isCycObj TG u = true
      · simp only [hcyc, ite_true]
        exact (recordWitness_preserves_structural h4 hcyc).1
      · simp only [hcyc]
        exact h4

private theorem dropRoot_preserves_structural {TG : TypeGraph} {σ : SafeState}
    (hs : StructuralWF TG σ) {o : ObjId} (hroot : σ.roots o ≥ 1) :
    StructuralWF TG (execDropRoot TG σ o) := by
  unfold execDropRoot
  dsimp only
  have h1_inDeg : ∀ x, inDeg ((σ.decRoot o).G_heap TG) x = inDeg (σ.G_heap TG) x := fun _ => rfl
  by_cases ho_arc : (σ.decRoot o).isArc o = true
  · simp only [ho_arc, ite_true]
    have hpre : PreReleaseWF TG (σ.decRoot o) [o] := {
      slots_dom := hs.slots_dom
      modified_accounting := fun x r hr himm => by
        rw [h1_inDeg x]
        have hacc := hs.i1_arc_accounting x r hr himm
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
    }
    exact (lemma_1_1_cascadeRelease hpre).2.2.2.1
  · simp only [ho_arc, Bool.false_eq_true, ite_false]
    exact {
      slots_dom := hs.slots_dom
      i1_arc_accounting := fun x r hr himm => by
        by_cases hxo : x = o
        · subst hxo
          have : (σ.decRoot x).isArc x = true := by simp [SafeState.isArc, hr, himm]
          exact absurd this ho_arc
        · rw [h1_inDeg x]
          simpa [SafeState.decRoot, hxo] using hs.i1_arc_accounting x r hr himm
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
    }

private theorem addRoot_preserves_structural {TG : TypeGraph} {σ : SafeState}
    (hs : StructuralWF TG σ) {o : ObjId} (ho : o ∈ σ.liveIds) :
    StructuralWF TG (execAddRoot σ o) := by
  unfold execAddRoot
  dsimp only
  have hsome : (σ.heap o).isSome := (σ.heap_dom o).mpr ho
  cases hro : σ.heap o with
  | none => simp [hro] at hsome
  | some ro =>
    dsimp only
    cases himm : ro.immortal with
    | true =>
      simp only [ite_true]
      exact {
        slots_dom := hs.slots_dom
        i1_arc_accounting := fun x r hr himmx => by
          by_cases hxo : x = o
          · subst hxo; dsimp only [SafeState.incRoot] at hr; rw [hro] at hr; cases hr; rw [himm] at himmx; cases himmx
          · have hinc_inDeg : inDeg ((σ.incRoot o).G_heap TG) x = inDeg (σ.G_heap TG) x := rfl
            rw [hinc_inDeg]
            simpa [SafeState.incRoot, hxo] using hs.i1_arc_accounting x r hr himmx
        i1_immortal := hs.i1_immortal
        i2_live_pos := hs.i2_live_pos
        i3_root_closure := fun x hx => by
          by_cases hxo : x = o
          · subst hxo; exact ho
          · exact hs.i3_root_closure x (by simpa [SafeState.incRoot, hxo] using hx)
        i3_heap_closure := hs.i3_heap_closure
        i3_weak_closure := hs.i3_weak_closure
        i3_weak_unique := hs.i3_weak_unique
        i4_disjoint := hs.i4_disjoint
        i4_subset_cyc := hs.i4_subset_cyc
        i4_header_bit := hs.i4_header_bit
        i6_prim_leaf_closure := hs.i6_prim_leaf_closure
        i6_type_graph := hs.i6_type_graph
      }
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hE := SafeState.setRc_G_heap_edges TG (σ.incRoot o) o (ro.rc + 1)
      refine {
        slots_dom := fun x r hr => by
          unfold SafeState.setRc SafeState.updateObj SafeState.incRoot at hr
          by_cases hxo : x = o
          · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
            subst hr; exact hs.slots_dom x ro hro
          · simp only [hxo, ite_false] at hr; exact hs.slots_dom x r hr
        i1_arc_accounting := fun x r hr himmx => by
          rw [SafeState.setRc_inDeg]
          unfold SafeState.setRc SafeState.updateObj SafeState.incRoot at hr
          by_cases hxo : x = o
          · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
            subst hr
            have hacc := hs.i1_arc_accounting x ro hro himm
            change ro.rc + 1 = inDeg (σ.G_heap TG) x + (if x = x then σ.roots x + 1 else σ.roots x)
            simp; omega
          · simp only [hxo, ite_false] at hr
            have hacc := hs.i1_arc_accounting x r hr himmx
            change r.rc = inDeg (σ.G_heap TG) x + (if x = o then σ.roots o + 1 else σ.roots x)
            simp [hxo]; exact hacc
        i1_immortal := fun x r hr himmx => by
          unfold SafeState.setRc SafeState.updateObj SafeState.incRoot at hr
          by_cases hxo : x = o
          · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
            subst hr; rw [himm] at himmx; cases himmx
          · simp only [hxo, ite_false] at hr; exact hs.i1_immortal x r hr himmx
        i2_live_pos := fun x r hr => by
          unfold SafeState.setRc SafeState.updateObj SafeState.incRoot at hr
          by_cases hxo : x = o
          · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
            subst hr; dsimp only; omega
          · simp only [hxo, ite_false] at hr; exact hs.i2_live_pos x r hr
        i3_root_closure := fun x hx => by
          by_cases hxo : x = o
          · subst hxo; exact ho
          · exact hs.i3_root_closure x (by simpa [SafeState.setRc, SafeState.updateObj, SafeState.incRoot, hxo] using hx)
        i3_heap_closure := fun x r s v hr hs_slot hval => by
          unfold SafeState.setRc SafeState.updateObj SafeState.incRoot at hr
          by_cases hxo : x = o
          · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
            subst hr; exact hs.i3_heap_closure x ro s v hro hs_slot hval
          · simp only [hxo, ite_false] at hr; exact hs.i3_heap_closure x r s v hr hs_slot hval
        i3_weak_closure := fun cb wr hcb => by
          have ⟨hc, ht⟩ := hs.i3_weak_closure cb wr hcb
          exact ⟨hc, fun x hx => by rw [SafeState.setRc_isArc]; exact ht x hx⟩
        i3_weak_unique := fun x r hr => by
          unfold SafeState.setRc SafeState.updateObj SafeState.incRoot at hr
          by_cases hxo : x = o
          · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
            subst hr; exact hs.i3_weak_unique x ro hro
          · simp only [hxo, ite_false] at hr; exact hs.i3_weak_unique x r hr
        i4_disjoint := hs.i4_disjoint
        i4_subset_cyc := fun x hw => by rw [SafeState.setRc_isCycObj]; exact hs.i4_subset_cyc x hw
        i4_header_bit := fun x r hr => by
          unfold SafeState.setRc SafeState.updateObj SafeState.incRoot at hr
          by_cases hxo : x = o
          · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
            subst hr; exact hs.i4_header_bit x ro hro
          · simp only [hxo, ite_false] at hr; exact hs.i4_header_bit x r hr
        i6_prim_leaf_closure := fun e he ru rv hru hrv hprim => by
          have he0 : e ∈ (σ.G_heap TG).edges := (hE e).mp he
          have hru' : ∃ ru0, σ.heap e.src = some ru0 ∧ ru.ty = ru0.ty := by
            unfold SafeState.setRc SafeState.updateObj SafeState.incRoot at hru
            by_cases h : e.src = o
            · subst h; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hru
              subst hru; exact ⟨ro, hro, rfl⟩
            · simp only [h, ite_false] at hru; exact ⟨ru, hru, rfl⟩
          have hrv' : ∃ rv0, σ.heap e.dst = some rv0 ∧ rv.ty = rv0.ty := by
            unfold SafeState.setRc SafeState.updateObj SafeState.incRoot at hrv
            by_cases h : e.dst = o
            · subst h; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hrv
              subst hrv; exact ⟨ro, hro, rfl⟩
            · simp only [h, ite_false] at hrv; exact ⟨rv, hrv, rfl⟩
          obtain ⟨ru0, hru0, htyu⟩ := hru'
          obtain ⟨rv0, hrv0, htyv⟩ := hrv'
          rw [htyu] at hprim; rw [htyu, htyv]
          exact hs.i6_prim_leaf_closure e he0 ru0 rv0 hru0 hrv0 hprim
        i6_type_graph := fun e he ru rv hru hrv hnp => by
          have he0 : e ∈ (σ.G_heap TG).edges := (hE e).mp he
          have hru' : ∃ ru0, σ.heap e.src = some ru0 ∧ ru.ty = ru0.ty := by
            unfold SafeState.setRc SafeState.updateObj SafeState.incRoot at hru
            by_cases h : e.src = o
            · subst h; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hru
              subst hru; exact ⟨ro, hro, rfl⟩
            · simp only [h, ite_false] at hru; exact ⟨ru, hru, rfl⟩
          have hrv' : ∃ rv0, σ.heap e.dst = some rv0 ∧ rv.ty = rv0.ty := by
            unfold SafeState.setRc SafeState.updateObj SafeState.incRoot at hrv
            by_cases h : e.dst = o
            · subst h; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hrv
              subst hrv; exact ⟨ro, hro, rfl⟩
            · simp only [h, ite_false] at hrv; exact ⟨rv, hrv, rfl⟩
          obtain ⟨ru0, hru0, htyu⟩ := hru'
          obtain ⟨rv0, hrv0, htyv⟩ := hrv'
          rw [htyv] at hnp; rw [htyu, htyv]
          exact hs.i6_type_graph e he0 ru0 rv0 hru0 hrv0 hnp
      }

private theorem alloc_preserves_structural {TG : TypeGraph} {σ : SafeState}
    (hs : StructuralWF TG σ) {o : ObjId} (hfresh : o ∉ σ.liveIds) (t : TypeId) :
    StructuralWF TG (execAlloc TG σ o hfresh t) := by
  let σ' := execAlloc TG σ o hfresh t
  have hroot0 : σ.roots o = 0 :=
    Classical.byContradiction fun hne => hfresh (hs.i3_root_closure o (Nat.pos_of_ne_zero hne))
  have hE : ∀ e, e ∈ (σ'.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
    intro e
    simp only [σ', execAlloc, SafeState.G_heap, SafeState.mem_heapEdges_iff]
    constructor
    · rintro ⟨r, hr, hs_slot, hval, hdst⟩
      by_cases hsrc : e.src = o
      · subst hsrc; simp only [ite_true, Option.some.injEq] at hr; subst hr
        simp [hs_slot] at hval
      · simp only [hsrc, ite_false] at hr
        exact ⟨r, hr, hs_slot, hval, hs.i3_heap_closure e.src r e.slot e.dst hr hs_slot hval⟩
    · rintro ⟨r, hr, hs_slot, hval, hdst⟩
      have hsrc : e.src ≠ o := fun h => hfresh (h ▸ (σ.heap_dom e.src).mp (by simp [hr]))
      exact ⟨r, by simp [hsrc, hr], hs_slot, hval, List.mem_cons_of_mem o hdst⟩
  have hin0 : inDeg (σ'.G_heap TG) o = 0 :=
    cardIn_eq_zero_iff.mpr fun e he hdst => by
      have he0 := (hE e).mp he
      exact hfresh (hdst ▸ ((σ.G_heap TG).edges_valid e he0).2)
  refine {
    slots_dom := fun x r hr s => by
      simp only [execAlloc] at hr
      by_cases hxo : x = o
      · subst hxo; simp only [ite_true, Option.some.injEq] at hr; subst hr
        by_cases h : s ∈ TG.strongSlots t <;> simp [h]
      · simp only [hxo, ite_false] at hr; exact hs.slots_dom x r hr s
    i1_arc_accounting := fun x r hr himm => by
      simp only [execAlloc] at hr
      by_cases hxo : x = o
      · subst hxo; simp only [ite_true, Option.some.injEq] at hr; subst hr
        change 1 = inDeg (σ'.G_heap TG) x + (if x = x then σ.roots x + 1 else σ.roots x)
        simp [hin0, hroot0]
      · simp only [hxo, ite_false] at hr
        rw [inDeg_eq_of_same_edges hE x]
        simpa [σ', execAlloc, hxo] using hs.i1_arc_accounting x r hr himm
    i1_immortal := fun x r hr himm => by
      simp only [execAlloc] at hr
      by_cases hxo : x = o
      · subst hxo; simp only [ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · simp only [hxo, ite_false] at hr; exact hs.i1_immortal x r hr himm
    i2_live_pos := fun x r hr => by
      simp only [execAlloc] at hr
      by_cases hxo : x = o
      · subst hxo; simp only [ite_true, Option.some.injEq] at hr; subst hr; exact Nat.le_refl 1
      · simp only [hxo, ite_false] at hr; exact hs.i2_live_pos x r hr
    i3_root_closure := fun x hx => by
      by_cases hxo : x = o
      · subst hxo; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem o (hs.i3_root_closure x (by simpa [σ', execAlloc, hxo] using hx))
    i3_heap_closure := fun x r s v hr hs_slot hval => by
      simp only [execAlloc] at hr
      by_cases hxo : x = o
      · subst hxo; simp only [ite_true, Option.some.injEq] at hr; subst hr
        simp [hs_slot] at hval
      · simp only [hxo, ite_false] at hr
        exact List.mem_cons_of_mem o (hs.i3_heap_closure x r s v hr hs_slot hval)
    i3_weak_closure := fun cb wr hcb => by
      have ⟨hc, ht⟩ := hs.i3_weak_closure cb wr hcb
      refine ⟨hc, fun x hx => ?_⟩
      have hx_arc := ht x hx
      have hx_ne : x ≠ o := fun h => hfresh (h ▸ SafeState.isArc_mem_liveIds hx_arc)
      unfold SafeState.isArc at hx_arc ⊢
      simpa [σ', execAlloc, hx_ne] using hx_arc
    i3_weak_unique := fun x r hr => by
      simp only [execAlloc] at hr
      by_cases hxo : x = o
      · subst hxo; simp only [ite_true, Option.some.injEq] at hr; subst hr
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨cb, wr, hcb, ht, _⟩
        exact hfresh (SafeState.isArc_mem_liveIds ((hs.i3_weak_closure cb wr hcb).2 x ht))
      · simp only [hxo, ite_false] at hr; exact hs.i3_weak_unique x r hr
    i4_disjoint := hs.i4_disjoint
    i4_subset_cyc := fun x hw => by
      have hx_cyc := hs.i4_subset_cyc x hw
      have hx_ne : x ≠ o := fun h => hfresh (h ▸ SafeState.isCycObj_mem_liveIds hx_cyc)
      unfold SafeState.isCycObj at hx_cyc ⊢
      simpa [σ', execAlloc, hx_ne] using hx_cyc
    i4_header_bit := fun x r hr => by
      simp only [execAlloc] at hr
      by_cases hxo : x = o
      · subst hxo; simp only [ite_true, Option.some.injEq] at hr; subst hr
        simp only [Bool.false_eq_true, false_iff]
        intro hw; exact hfresh (SafeState.isCycObj_mem_liveIds (hs.i4_subset_cyc x hw))
      · simp only [hxo, ite_false] at hr; exact hs.i4_header_bit x r hr
    i6_prim_leaf_closure := fun e he ru rv hru hrv hprim => by
      have he0 := (hE e).mp he
      have hsrc : e.src ≠ o := fun h => hfresh (h ▸ ((σ.G_heap TG).edges_valid e he0).1)
      have hdst : e.dst ≠ o := fun h => hfresh (h ▸ ((σ.G_heap TG).edges_valid e he0).2)
      simp only [execAlloc, hsrc, hdst, ite_false] at hru hrv
      exact hs.i6_prim_leaf_closure e he0 ru rv hru hrv hprim
    i6_type_graph := fun e he ru rv hru hrv hnp => by
      have he0 := (hE e).mp he
      have hsrc : e.src ≠ o := fun h => hfresh (h ▸ ((σ.G_heap TG).edges_valid e he0).1)
      have hdst : e.dst ≠ o := fun h => hfresh (h ▸ ((σ.G_heap TG).edges_valid e he0).2)
      simp only [execAlloc, hsrc, hdst, ite_false] at hru hrv
      exact hs.i6_type_graph e he0 ru rv hru hrv hnp
  }

private theorem weakDowngrade_preserves_structural {TG : TypeGraph} {σ : SafeState}
    (hs : StructuralWF TG σ) {o : ObjId} {cbFresh : WeakId}
    (ho_arc : σ.isArc o = true) (hfresh : cbFresh ∉ σ.weakIds) :
    StructuralWF TG (execWeakDowngrade σ o cbFresh hfresh) := by
  unfold execWeakDowngrade
  cases hfind : σ.weakIds.find? (fun cb => match σ.weakCB cb with | some wr => wr.target == some o | none => false) with
  | some cb =>
    have hcb_mem : cb ∈ σ.weakIds := List.mem_of_find?_eq_some hfind
    have hcb_pred := List.find?_some hfind
    have hsome_cb : (σ.weakCB cb).isSome := (σ.weakCB_dom cb).mpr hcb_mem
    cases hwr : σ.weakCB cb with
    | none => simp [hwr] at hsome_cb
    | some wr0 =>
      simp only [hwr, beq_iff_eq] at hcb_pred
      refine {
        slots_dom := hs.slots_dom
        i1_arc_accounting := hs.i1_arc_accounting
        i1_immortal := hs.i1_immortal
        i2_live_pos := hs.i2_live_pos
        i3_root_closure := hs.i3_root_closure
        i3_heap_closure := hs.i3_heap_closure
        i3_weak_closure := fun c wr hc => by
          by_cases hcc : c = cb
          · subst hcc; simp only [ite_true, hwr, Option.map_some, Option.some.injEq] at hc
            subst hc
            exact ⟨Nat.succ_pos _, (hs.i3_weak_closure c wr0 hwr).2⟩
          · simp only [hcc, ite_false] at hc; exact hs.i3_weak_closure c wr hc
        i3_weak_unique := fun x r hr => by
          rw [hs.i3_weak_unique x r hr]
          constructor
          · rintro ⟨c, wr, hc, ht, huniq⟩
            by_cases hcc : c = cb
            · subst hcc; rw [hwr] at hc; cases hc
              refine ⟨c, { wr0 with weakCount := wr0.weakCount + 1 }, by simp [hwr], ht, ?_⟩
              intro c' wr' hc' ht'
              by_cases h' : c' = c
              · exact h'
              · simp only [h', ite_false] at hc'; exact huniq c' wr' hc' ht'
            · refine ⟨c, wr, by simp [hcc, hc], ht, ?_⟩
              intro c' wr' hc' ht'
              by_cases h' : c' = cb
              · subst h'; simp only [ite_true, hwr, Option.map_some, Option.some.injEq] at hc'
                subst hc'; exact huniq c' wr0 hwr ht'
              · simp only [h', ite_false] at hc'; exact huniq c' wr' hc' ht'
          · rintro ⟨c, wr, hc, ht, huniq⟩
            by_cases hcc : c = cb
            · subst hcc; simp only [ite_true, hwr, Option.map_some, Option.some.injEq] at hc
              subst hc
              refine ⟨c, wr0, hwr, ht, fun c' wr' hc' ht' => ?_⟩
              by_cases h' : c' = c
              · exact h'
              · exact huniq c' wr' (by simp [h', hc']) ht'
            · simp only [hcc, ite_false] at hc
              refine ⟨c, wr, hc, ht, fun c' wr' hc' ht' => ?_⟩
              by_cases h' : c' = cb
              · subst h'; rw [hwr] at hc'; cases hc'
                exact huniq c' { wr0 with weakCount := wr0.weakCount + 1 } (by simp [hwr]) ht'
              · exact huniq c' wr' (by simp [h', hc']) ht'
        i4_disjoint := hs.i4_disjoint
        i4_subset_cyc := hs.i4_subset_cyc
        i4_header_bit := hs.i4_header_bit
        i6_prim_leaf_closure := hs.i6_prim_leaf_closure
        i6_type_graph := hs.i6_type_graph
      }
  | none =>
    have hnone_target : ∀ c wr, σ.weakCB c = some wr → wr.target ≠ some o := by
      intro c wr hc ht
      have hc_mem : c ∈ σ.weakIds := (σ.weakCB_dom c).mp (by simp [hc])
      have hbad := List.find?_eq_none.mp hfind c hc_mem
      simp [hc, ht] at hbad
    have hE : ∀ e, e ∈ ((σ.updateObj o (fun r => { r with hasWeak := true })).G_heap TG).edges ↔
        e ∈ (σ.G_heap TG).edges := by
      intro e
      simp only [SafeState.G_heap, SafeState.mem_heapEdges_iff, SafeState.updateObj]
      by_cases hsrc : e.src = o
      · subst hsrc; simp only [ite_true]; cases σ.heap e.src <;> simp
      · simp [hsrc]
    have ho_live : o ∈ σ.liveIds := SafeState.isArc_mem_liveIds ho_arc
    have hsome_o : (σ.heap o).isSome := (σ.heap_dom o).mpr ho_live
    cases hro : σ.heap o with
    | none => simp [hro] at hsome_o
    | some ro =>
      have ho_nonimm : ro.immortal = false := by
        unfold SafeState.isArc at ho_arc; rw [hro] at ho_arc
        cases h : ro.immortal <;> simp [h] at ho_arc ⊢
      refine {
        slots_dom := fun x r hr => by
          unfold SafeState.updateObj at hr
          by_cases hxo : x = o
          · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
            subst hr; exact hs.slots_dom x ro hro
          · simp only [hxo, ite_false] at hr; exact hs.slots_dom x r hr
        i1_arc_accounting := fun x r hr himm => by
          have hin := inDeg_eq_of_same_edges hE x
          change r.rc = inDeg ((σ.updateObj o (fun r => { r with hasWeak := true })).G_heap TG) x + σ.roots x
          rw [hin]
          unfold SafeState.updateObj at hr
          by_cases hxo : x = o
          · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
            subst hr; exact hs.i1_arc_accounting x ro hro himm
          · simp only [hxo, ite_false] at hr; exact hs.i1_arc_accounting x r hr himm
        i1_immortal := fun x r hr himm => by
          unfold SafeState.updateObj at hr
          by_cases hxo : x = o
          · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
            subst hr; rw [ho_nonimm] at himm; cases himm
          · simp only [hxo, ite_false] at hr; exact hs.i1_immortal x r hr himm
        i2_live_pos := fun x r hr => by
          unfold SafeState.updateObj at hr
          by_cases hxo : x = o
          · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
            subst hr; exact hs.i2_live_pos x ro hro
          · simp only [hxo, ite_false] at hr; exact hs.i2_live_pos x r hr
        i3_root_closure := hs.i3_root_closure
        i3_heap_closure := fun x r s v hr hs_slot hval => by
          unfold SafeState.updateObj at hr
          by_cases hxo : x = o
          · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
            subst hr; exact hs.i3_heap_closure x ro s v hro hs_slot hval
          · simp only [hxo, ite_false] at hr; exact hs.i3_heap_closure x r s v hr hs_slot hval
        i3_weak_closure := fun c wr hc => by
          by_cases hcf : c = cbFresh
          · subst hcf; simp only [ite_true, Option.some.injEq] at hc; subst hc
            refine ⟨Nat.le_refl 1, fun x hx => ?_⟩
            cases hx
            unfold SafeState.isArc SafeState.updateObj
            simp [hro, ho_nonimm]
          · simp only [hcf, ite_false] at hc
            have ⟨hcnt, ht⟩ := hs.i3_weak_closure c wr hc
            refine ⟨hcnt, fun x hx => ?_⟩
            have hxa := ht x hx
            unfold SafeState.isArc SafeState.updateObj
            by_cases hxo : x = o
            · subst hxo; simp [hro, ho_nonimm]
            · simp [hxo]; exact hxa
        i3_weak_unique := fun x r hr => by
          unfold SafeState.updateObj at hr
          by_cases hxo : x = o
          · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
            subst hr
            simp only [true_iff]
            refine ⟨cbFresh, ⟨some x, 1⟩, by simp, rfl, fun c' wr' hc' ht' => ?_⟩
            by_cases hcf : c' = cbFresh
            · exact hcf
            · simp only [hcf, ite_false] at hc'
              exact absurd ht' (hnone_target c' wr' hc')
          · simp only [hxo, ite_false] at hr
            rw [hs.i3_weak_unique x r hr]
            constructor
            · rintro ⟨c, wr, hc, ht, huniq⟩
              have hc_ne : c ≠ cbFresh := fun h => hfresh (h ▸ (σ.weakCB_dom c).mp (by simp [hc]))
              refine ⟨c, wr, by simp [hc_ne, hc], ht, fun c' wr' hc' ht' => ?_⟩
              by_cases hcf : c' = cbFresh
              · subst hcf; simp only [ite_true, Option.some.injEq] at hc'; subst hc'
                cases ht'; exact absurd rfl hxo
              · simp only [hcf, ite_false] at hc'; exact huniq c' wr' hc' ht'
            · rintro ⟨c, wr, hc, ht, huniq⟩
              by_cases hcf : c = cbFresh
              · subst hcf; simp only [ite_true, Option.some.injEq] at hc; subst hc
                cases ht; exact absurd rfl hxo
              · simp only [hcf, ite_false] at hc
                refine ⟨c, wr, hc, ht, fun c' wr' hc' ht' => ?_⟩
                have hc'_ne : c' ≠ cbFresh := fun h => hfresh (h ▸ (σ.weakCB_dom c').mp (by simp [hc']))
                exact huniq c' wr' (by simp [hc'_ne, hc']) ht'
        i4_disjoint := hs.i4_disjoint
        i4_subset_cyc := fun x hw => by
          have hxc := hs.i4_subset_cyc x hw
          unfold SafeState.isCycObj SafeState.updateObj
          by_cases hxo : x = o
          · subst hxo; simp only [ite_true, hro, Option.map_some]; simpa [SafeState.isCycObj, hro] using hxc
          · simp [hxo]; exact hxc
        i4_header_bit := fun x r hr => by
          unfold SafeState.updateObj at hr
          by_cases hxo : x = o
          · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
            subst hr; exact hs.i4_header_bit x ro hro
          · simp only [hxo, ite_false] at hr; exact hs.i4_header_bit x r hr
        i6_prim_leaf_closure := fun e he ru rv hru hrv hprim => by
          have he0 := (hE e).mp he
          have hru' : ∃ ru0, σ.heap e.src = some ru0 ∧ ru.ty = ru0.ty := by
            unfold SafeState.updateObj at hru
            by_cases h : e.src = o
            · subst h; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hru
              subst hru; exact ⟨ro, hro, rfl⟩
            · simp only [h, ite_false] at hru; exact ⟨ru, hru, rfl⟩
          have hrv' : ∃ rv0, σ.heap e.dst = some rv0 ∧ rv.ty = rv0.ty := by
            unfold SafeState.updateObj at hrv
            by_cases h : e.dst = o
            · subst h; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hrv
              subst hrv; exact ⟨ro, hro, rfl⟩
            · simp only [h, ite_false] at hrv; exact ⟨rv, hrv, rfl⟩
          obtain ⟨ru0, hru0, htyu⟩ := hru'
          obtain ⟨rv0, hrv0, htyv⟩ := hrv'
          rw [htyu] at hprim; rw [htyu, htyv]
          exact hs.i6_prim_leaf_closure e he0 ru0 rv0 hru0 hrv0 hprim
        i6_type_graph := fun e he ru rv hru hrv hnp => by
          have he0 := (hE e).mp he
          have hru' : ∃ ru0, σ.heap e.src = some ru0 ∧ ru.ty = ru0.ty := by
            unfold SafeState.updateObj at hru
            by_cases h : e.src = o
            · subst h; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hru
              subst hru; exact ⟨ro, hro, rfl⟩
            · simp only [h, ite_false] at hru; exact ⟨ru, hru, rfl⟩
          have hrv' : ∃ rv0, σ.heap e.dst = some rv0 ∧ rv.ty = rv0.ty := by
            unfold SafeState.updateObj at hrv
            by_cases h : e.dst = o
            · subst h; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hrv
              subst hrv; exact ⟨ro, hro, rfl⟩
            · simp only [h, ite_false] at hrv; exact ⟨rv, hrv, rfl⟩
          obtain ⟨ru0, hru0, htyu⟩ := hru'
          obtain ⟨rv0, hrv0, htyv⟩ := hrv'
          rw [htyv] at hnp; rw [htyu, htyv]
          exact hs.i6_type_graph e he0 ru0 rv0 hru0 hrv0 hnp
      }

private theorem weakRelease_preserves_structural {TG : TypeGraph} {σ : SafeState}
    (hs : StructuralWF TG σ) {cb : WeakId} (hcb : cb ∈ σ.weakIds)
    (hflag : ∀ c wr o r, σ.weakCB c = some wr → wr.target = some o → σ.heap o = some r → r.hasWeak = true) :
    StructuralWF TG (execWeakRelease σ cb) := by
  unfold execWeakRelease
  have hsome : (σ.weakCB cb).isSome := (σ.weakCB_dom cb).mpr hcb
  split
  · next hwr => simp [hwr] at hsome
  · next wr hwr =>
    by_cases hgt : wr.weakCount > 1
    · simp only [hgt, ite_true]
      refine {
        slots_dom := hs.slots_dom
        i1_arc_accounting := hs.i1_arc_accounting
        i1_immortal := hs.i1_immortal
        i2_live_pos := hs.i2_live_pos
        i3_root_closure := hs.i3_root_closure
        i3_heap_closure := hs.i3_heap_closure
        i3_weak_closure := fun c wr' hc => by
          by_cases hcc : c = cb
          · subst hcc; simp only [ite_true, Option.some.injEq] at hc; subst hc
            exact ⟨by dsimp only; omega, (hs.i3_weak_closure c wr hwr).2⟩
          · simp only [hcc, ite_false] at hc; exact hs.i3_weak_closure c wr' hc
        i3_weak_unique := fun x r hr => by
          rw [hs.i3_weak_unique x r hr]
          constructor
          · rintro ⟨c, wr0, hc, ht, huniq⟩
            by_cases hcc : c = cb
            · subst hcc; rw [hwr] at hc; cases hc
              refine ⟨c, { wr with weakCount := wr.weakCount - 1 }, by simp, ht, fun c' wr' hc' ht' => ?_⟩
              by_cases h' : c' = c
              · exact h'
              · simp only [h', ite_false] at hc'; exact huniq c' wr' hc' ht'
            · refine ⟨c, wr0, by simp [hcc, hc], ht, fun c' wr' hc' ht' => ?_⟩
              by_cases h' : c' = cb
              · subst h'; simp only [ite_true, Option.some.injEq] at hc'; subst hc'
                exact huniq c' wr hwr ht'
              · simp only [h', ite_false] at hc'; exact huniq c' wr' hc' ht'
          · rintro ⟨c, wr0, hc, ht, huniq⟩
            by_cases hcc : c = cb
            · subst hcc; simp only [ite_true, Option.some.injEq] at hc; subst hc
              refine ⟨c, wr, hwr, ht, fun c' wr' hc' ht' => ?_⟩
              by_cases h' : c' = c
              · exact h'
              · exact huniq c' wr' (by simp [h', hc']) ht'
            · simp only [hcc, ite_false] at hc
              refine ⟨c, wr0, hc, ht, fun c' wr' hc' ht' => ?_⟩
              by_cases h' : c' = cb
              · subst h'; rw [hwr] at hc'; cases hc'
                exact huniq c' { wr with weakCount := wr.weakCount - 1 } (by simp) ht'
              · exact huniq c' wr' (by simp [h', hc']) ht'
        i4_disjoint := hs.i4_disjoint
        i4_subset_cyc := hs.i4_subset_cyc
        i4_header_bit := hs.i4_header_bit
        i6_prim_leaf_closure := hs.i6_prim_leaf_closure
        i6_type_graph := hs.i6_type_graph
      }
    · simp only [hgt, ite_false]
      cases htar : wr.target with
      | none =>
        refine {
          slots_dom := hs.slots_dom
          i1_arc_accounting := hs.i1_arc_accounting
          i1_immortal := hs.i1_immortal
          i2_live_pos := hs.i2_live_pos
          i3_root_closure := hs.i3_root_closure
          i3_heap_closure := hs.i3_heap_closure
          i3_weak_closure := fun c wr' hc => by
            by_cases hcc : c = cb
            · simp [hcc] at hc
            · simp only [hcc, ite_false] at hc; exact hs.i3_weak_closure c wr' hc
          i3_weak_unique := fun x r hr => by
            rw [hs.i3_weak_unique x r hr]
            constructor
            · rintro ⟨c, wr0, hc, ht, huniq⟩
              have hne : c ≠ cb := fun h => by
                subst h; rw [hwr] at hc; cases hc; rw [htar] at ht; cases ht
              refine ⟨c, wr0, by simp [hne, hc], ht, fun c' wr' hc' ht' => ?_⟩
              by_cases h' : c' = cb
              · simp [h'] at hc'
              · simp only [h', ite_false] at hc'; exact huniq c' wr' hc' ht'
            · rintro ⟨c, wr0, hc, ht, huniq⟩
              by_cases hcc : c = cb
              · simp [hcc] at hc
              · simp only [hcc, ite_false] at hc
                refine ⟨c, wr0, hc, ht, fun c' wr' hc' ht' => ?_⟩
                have hne' : c' ≠ cb := fun h => by
                  subst h; rw [hwr] at hc'; cases hc'; rw [htar] at ht'; cases ht'
                exact huniq c' wr' (by simp [hne', hc']) ht'
          i4_disjoint := hs.i4_disjoint
          i4_subset_cyc := hs.i4_subset_cyc
          i4_header_bit := hs.i4_header_bit
          i6_prim_leaf_closure := hs.i6_prim_leaf_closure
          i6_type_graph := hs.i6_type_graph
        }
      | some o =>
        have ho_arc := (hs.i3_weak_closure cb wr hwr).2 o htar
        have ho_live := SafeState.isArc_mem_liveIds ho_arc
        have hsome_o : (σ.heap o).isSome := (σ.heap_dom o).mpr ho_live
        cases hro : σ.heap o with
        | none => simp [hro] at hsome_o
        | some ro =>
          have ho_hasWeak : ro.hasWeak = true := hflag cb wr o ro hwr htar hro
          obtain ⟨c0, wr0, hc0, ht0, huniq0⟩ := (hs.i3_weak_unique o ro hro).mp ho_hasWeak
          have hcb_eq_c0 : cb = c0 := huniq0 cb wr hwr htar
          have hno_other_cb : ∀ c' wr', σ.weakCB c' = some wr' → wr'.target = some o → c' = cb := by
            intro c' wr' hc' ht'
            exact (huniq0 c' wr' hc' ht').trans hcb_eq_c0.symm
          have hE : ∀ e, e ∈ ((σ.updateObj o (fun r => { r with hasWeak := false })).G_heap TG).edges ↔
              e ∈ (σ.G_heap TG).edges := by
            intro e
            simp only [SafeState.G_heap, SafeState.mem_heapEdges_iff, SafeState.updateObj]
            by_cases hsrc : e.src = o
            · subst hsrc; simp only [ite_true]; cases σ.heap e.src <;> simp
            · simp [hsrc]
          refine {
            slots_dom := fun x r hr => by
              unfold SafeState.updateObj at hr
              by_cases hxo : x = o
              · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
                subst hr; exact hs.slots_dom x ro hro
              · simp only [hxo, ite_false] at hr; exact hs.slots_dom x r hr
            i1_arc_accounting := fun x r hr himm => by
              have hin := inDeg_eq_of_same_edges hE x
              change r.rc = inDeg ((σ.updateObj o (fun r => { r with hasWeak := false })).G_heap TG) x + σ.roots x
              rw [hin]
              unfold SafeState.updateObj at hr
              by_cases hxo : x = o
              · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
                subst hr; exact hs.i1_arc_accounting x ro hro himm
              · simp only [hxo, ite_false] at hr; exact hs.i1_arc_accounting x r hr himm
            i1_immortal := fun x r hr himm => by
              unfold SafeState.updateObj at hr
              by_cases hxo : x = o
              · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
                subst hr
                have ⟨hl, hsl, _⟩ := hs.i1_immortal x ro hro himm
                exact ⟨hl, hsl, rfl⟩
              · simp only [hxo, ite_false] at hr; exact hs.i1_immortal x r hr himm
            i2_live_pos := fun x r hr => by
              unfold SafeState.updateObj at hr
              by_cases hxo : x = o
              · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
                subst hr; exact hs.i2_live_pos x ro hro
              · simp only [hxo, ite_false] at hr; exact hs.i2_live_pos x r hr
            i3_root_closure := hs.i3_root_closure
            i3_heap_closure := fun x r s v hr hs_slot hval => by
              unfold SafeState.updateObj at hr
              by_cases hxo : x = o
              · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
                subst hr; exact hs.i3_heap_closure x ro s v hro hs_slot hval
              · simp only [hxo, ite_false] at hr; exact hs.i3_heap_closure x r s v hr hs_slot hval
            i3_weak_closure := fun c wr' hc => by
              by_cases hcc : c = cb
              · simp [hcc] at hc
              · simp only [hcc, ite_false] at hc
                have ⟨hcnt, ht⟩ := hs.i3_weak_closure c wr' hc
                refine ⟨hcnt, fun x hx => ?_⟩
                have hxa := ht x hx
                unfold SafeState.isArc SafeState.updateObj
                by_cases hxo : x = o
                · subst hxo; simp only [ite_true, hro, Option.map_some]
                  simpa [SafeState.isArc, hro] using hxa
                · simp [hxo]; exact hxa
            i3_weak_unique := fun x r hr => by
              unfold SafeState.updateObj at hr
              by_cases hxo : x = o
              · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
                subst hr
                simp only [Bool.false_eq_true, false_iff]
                rintro ⟨c, wr', hc, ht, _⟩
                by_cases hcc : c = cb
                · simp [hcc] at hc
                · simp only [hcc, ite_false] at hc
                  exact hcc (hno_other_cb c wr' hc ht)
              · simp only [hxo, ite_false] at hr
                rw [hs.i3_weak_unique x r hr]
                constructor
                · rintro ⟨c, wr', hc, ht, huniq⟩
                  have hc_ne : c ≠ cb := fun h => by
                    subst h; rw [hwr] at hc; cases hc; rw [htar] at ht; cases ht; exact hxo rfl
                  refine ⟨c, wr', by simp [hc_ne, hc], ht, fun c' wr'' hc' ht' => ?_⟩
                  by_cases hcc : c' = cb
                  · simp [hcc] at hc'
                  · simp only [hcc, ite_false] at hc'; exact huniq c' wr'' hc' ht'
                · rintro ⟨c, wr', hc, ht, huniq⟩
                  by_cases hcc : c = cb
                  · simp [hcc] at hc
                  · simp only [hcc, ite_false] at hc
                    refine ⟨c, wr', hc, ht, fun c' wr'' hc' ht' => ?_⟩
                    have hne' : c' ≠ cb := fun h => by
                      subst h; rw [hwr] at hc'; cases hc'; rw [htar] at ht'; cases ht'; exact hxo rfl
                    exact huniq c' wr'' (by simp [hne', hc']) ht'
            i4_disjoint := hs.i4_disjoint
            i4_subset_cyc := fun x hw => by
              have hxc := hs.i4_subset_cyc x hw
              unfold SafeState.isCycObj SafeState.updateObj
              by_cases hxo : x = o
              · subst hxo; simp only [ite_true, hro, Option.map_some]; simpa [SafeState.isCycObj, hro] using hxc
              · simp [hxo]; exact hxc
            i4_header_bit := fun x r hr => by
              unfold SafeState.updateObj at hr
              by_cases hxo : x = o
              · subst hxo; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hr
                subst hr; exact hs.i4_header_bit x ro hro
              · simp only [hxo, ite_false] at hr; exact hs.i4_header_bit x r hr
            i6_prim_leaf_closure := fun e he ru rv hru hrv hprim => by
              have he0 := (hE e).mp he
              have hru' : ∃ ru0, σ.heap e.src = some ru0 ∧ ru.ty = ru0.ty := by
                unfold SafeState.updateObj at hru
                by_cases h : e.src = o
                · subst h; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hru
                  subst hru; exact ⟨ro, hro, rfl⟩
                · simp only [h, ite_false] at hru; exact ⟨ru, hru, rfl⟩
              have hrv' : ∃ rv0, σ.heap e.dst = some rv0 ∧ rv.ty = rv0.ty := by
                unfold SafeState.updateObj at hrv
                by_cases h : e.dst = o
                · subst h; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hrv
                  subst hrv; exact ⟨ro, hro, rfl⟩
                · simp only [h, ite_false] at hrv; exact ⟨rv, hrv, rfl⟩
              obtain ⟨ru0, hru0, htyu⟩ := hru'
              obtain ⟨rv0, hrv0, htyv⟩ := hrv'
              rw [htyu] at hprim; rw [htyu, htyv]
              exact hs.i6_prim_leaf_closure e he0 ru0 rv0 hru0 hrv0 hprim
            i6_type_graph := fun e he ru rv hru hrv hnp => by
              have he0 := (hE e).mp he
              have hru' : ∃ ru0, σ.heap e.src = some ru0 ∧ ru.ty = ru0.ty := by
                unfold SafeState.updateObj at hru
                by_cases h : e.src = o
                · subst h; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hru
                  subst hru; exact ⟨ro, hro, rfl⟩
                · simp only [h, ite_false] at hru; exact ⟨ru, hru, rfl⟩
              have hrv' : ∃ rv0, σ.heap e.dst = some rv0 ∧ rv.ty = rv0.ty := by
                unfold SafeState.updateObj at hrv
                by_cases h : e.dst = o
                · subst h; simp only [ite_true, hro, Option.map_some, Option.some.injEq] at hrv
                  subst hrv; exact ⟨ro, hro, rfl⟩
                · simp only [h, ite_false] at hrv; exact ⟨rv, hrv, rfl⟩
              obtain ⟨ru0, hru0, htyu⟩ := hru'
              obtain ⟨rv0, hrv0, htyv⟩ := hrv'
              rw [htyv] at hnp; rw [htyu, htyv]
              exact hs.i6_type_graph e he0 ru0 rv0 hru0 hrv0 hnp
          }

/-- Receiver survival across `μ_4`: whenever receiver `u` is reachable from `R'` or self-anchored
    at `σ_3`, `u` survives `CascadeRelease` in `μ_4` (so `μ_5` never writes a dangling witness). -/
theorem micro4_receiver_survives {TG : TypeGraph} {σ3 : SafeState} {u : ObjId} {zOld : Option Val}
    (hpre : PreReleaseWF TG σ3
      (match zOld with | some (Val.ptr z) => if σ3.isArc z then [z] else [] | _ => []))
    (hlive : SafeState.Reach_heap TG σ3 u ∨ Adj (σ3.G_heap TG) u u) :
    u ∈ (micro4_releaseOld TG σ3 zOld).liveIds := by
  unfold micro4_releaseOld
  have hu3 : u ∈ σ3.liveIds := hlive.elim (fun h => h.1) (fun h => h.src_mem)
  cases zOld with
  | none => exact hu3
  | some val =>
    cases val with
    | null => exact hu3
    | scalar => exact hu3
    | ptr z =>
      by_cases hz : σ3.isArc z = true
      · simp only [hz, ite_true] at hpre ⊢
        have hlem := lemma_1_1_cascadeRelease hpre
        exact hlive.elim (hlem.2.2.2.2.2.2.2.2.2.1 u) (hlem.2.2.2.2.2.2.2.2.2.2.1 u)
      · simp only [hz]; exact hu3

/-- `μ_5` (`micro5_witnessBarrier`) never modifies `liveIds`. -/
theorem micro5_preserves_liveIds (TG : TypeGraph) (σ4 : SafeState) (u : ObjId) (y : Val)
    (π : StoreBarrierPolicy) :
    (micro5_witnessBarrier TG σ4 u y π).liveIds = σ4.liveIds := by
  unfold micro5_witnessBarrier
  cases π with
  | elide => rfl
  | barrier =>
    cases y with
    | null => rfl
    | scalar => rfl
    | ptr _ =>
      dsimp only
      by_cases hcyc : σ4.isCycObj TG u = true
      · simp only [hcyc, ite_true]
        unfold SafeState.recordWitness
        by_cases hw : u ∈ σ4.sNew ∨ u ∈ σ4.sOld
        · simp [hw]
        · simp [hw, SafeState.updateObj]
      · simp [hcyc]

/-- Basic structural preservation facts for `micro1_copy`. -/
private theorem micro1_copy_basic (TG : TypeGraph) (σ : SafeState) (y : Val) :
    (micro1_copy σ y).liveIds = σ.liveIds ∧
    (micro1_copy σ y).roots = σ.roots ∧
    (∀ e, e ∈ ((micro1_copy σ y).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges) ∧
    (∀ o, (micro1_copy σ y).witnesses o ↔ σ.witnesses o) ∧
    (∀ o r, σ.heap o = some r → ∃ r1, (micro1_copy σ y).heap o = some r1 ∧ r1.ty = r.ty) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold micro1_copy
    cases y with
    | null => rfl | scalar => rfl
    | ptr v =>
      dsimp only
      cases σ.heap v with
      | none => rfl
      | some rv => cases h : rv.immortal <;> simp [h, SafeState.setRc, SafeState.updateObj]
  · unfold micro1_copy
    cases y with
    | null => rfl | scalar => rfl
    | ptr v =>
      dsimp only
      cases σ.heap v with
      | none => rfl
      | some rv => cases h : rv.immortal <;> simp [h, SafeState.setRc, SafeState.updateObj]
  · intro e; unfold micro1_copy
    cases y with
    | null => exact Iff.rfl | scalar => exact Iff.rfl
    | ptr v =>
      dsimp only
      cases σ.heap v with
      | none => exact Iff.rfl
      | some rv =>
        cases h : rv.immortal with
        | false => simp only [h, Bool.false_eq_true, ite_false]; exact SafeState.setRc_G_heap_edges TG σ v (rv.rc + 1) e
        | true => simp only [h, ite_true]
  · intro o; unfold micro1_copy SafeState.witnesses
    cases y with
    | null => exact Iff.rfl | scalar => exact Iff.rfl
    | ptr v =>
      dsimp only
      cases σ.heap v with
      | none => exact Iff.rfl
      | some rv => cases h : rv.immortal <;> simp [h, SafeState.setRc, SafeState.updateObj]
  · intro o r hr; unfold micro1_copy
    cases y with
    | null => exact ⟨r, hr, rfl⟩
    | scalar => exact ⟨r, hr, rfl⟩
    | ptr v =>
      dsimp only
      cases hv : σ.heap v with
      | none => exact ⟨r, hr, rfl⟩
      | some rv =>
        cases h : rv.immortal with
        | true => simp only [h, ite_true]; exact ⟨r, hr, rfl⟩
        | false =>
          simp only [h, Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj]
          by_cases hov : o = v
          · subst hov; simp only [ite_true, hr, Option.map_some]; exact ⟨_, rfl, rfl⟩
          · simp only [hov, ite_false]; exact ⟨r, hr, rfl⟩

/-- **E4 Bridge (`StoreCopy` / `ClearSlot`)**: External-root anchoring independent of slot `(u, s)`
    in pre-store state `σ` implies external-root reachability `u ∈ Reach(σ_3)` right before `μ_4`! -/
theorem receiverExternalRootAnchor_implies_sigma3_copy {TG : TypeGraph} {σ : SafeState}
    {u : ObjId} {ru : ObjRecord} (hu : σ.heap u = some ru)
    {s : SlotId} (hslot : s ∈ TG.strongSlots ru.ty) (y : Val)
    (hanchor : ReceiverExternalRootAnchor TG σ u s) :
    SafeState.Reach_heap TG (micro3_overwrite (micro1_copy σ y) u s y) u := by
  obtain ⟨hu_live, r, hr, hreach⟩ := hanchor
  obtain ⟨h1_live, h1_roots, h1_edges, _, h1_heap⟩ := micro1_copy_basic TG σ y
  obtain ⟨ru1, hru1, hty1⟩ := h1_heap u ru hu
  have hslot1 : s ∈ TG.strongSlots ru1.ty := hty1 ▸ hslot
  refine ⟨?_, r, ?_, ?_⟩
  · simpa [SafeState.G_heap, micro3_overwrite, SafeState.setSlot, SafeState.updateObj, h1_live] using hu_live
  · unfold SafeState.rootSupp at hr ⊢
    simpa [micro3_overwrite, SafeState.setSlot, SafeState.updateObj, h1_roots] using hr
  · refine hreach.mono fun e he => ?_
    have ⟨he0, hnot⟩ := mem_graphWithoutSlot_edges.mp he
    exact (SafeState.setSlot_G_heap_edges TG (micro1_copy σ y) hru1 hslot1 y e).mpr
      (Or.inr ⟨(h1_edges e).mpr he0, hnot⟩)

/-- **E4 Bridge (`StoreMove`)**: Pre-store `ReceiverMoveAnchor TG σ u s y` implies receiver `u`
    is either root-reachable in `σ_3` from `supp(R')` OR self-anchored by the new self-edge
    `(u, s, u)` in `G_3` right before `μ_4`! -/
theorem receiverMoveAnchor_implies_sigma3_move {TG : TypeGraph} {σ : SafeState}
    {u : ObjId} {ru : ObjRecord} (hu : σ.heap u = some ru)
    {s : SlotId} (hslot : s ∈ TG.strongSlots ru.ty) {y : Val}
    (hanchor : ReceiverMoveAnchor TG σ u s y) :
    SafeState.Reach_heap TG (micro3_overwrite (micro1_move σ y) u s y) u ∨
    Adj ((micro3_overwrite (micro1_move σ y) u s y).G_heap TG) u u := by
  let σ1 := micro1_move σ y
  have h1_live : σ1.liveIds = σ.liveIds := by unfold σ1 micro1_move; cases y <;> rfl
  have h1_heap : σ1.heap = σ.heap := by unfold σ1 micro1_move; cases y <;> rfl
  have h1_edges : ∀ e, e ∈ (σ1.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
    intro e; unfold σ1 micro1_move; cases y <;> exact Iff.rfl
  have hu1 : σ1.heap u = some ru := h1_heap ▸ hu
  rcases hanchor with ⟨hu_live, r, hr1, hreach⟩ | ⟨hy_eq, hu_live⟩
  · apply Or.inl
    refine ⟨?_, r, ?_, ?_⟩
    · change u ∈ σ1.liveIds; rw [h1_live]; exact hu_live
    · simpa [SafeState.rootSupp, micro3_overwrite, SafeState.setSlot, SafeState.updateObj] using hr1
    · refine hreach.mono fun e he => ?_
      have ⟨he0, hnot⟩ := mem_graphWithoutSlot_edges.mp he
      exact (SafeState.setSlot_G_heap_edges TG σ1 hu1 hslot y e).mpr
        (Or.inr ⟨(h1_edges e).mpr he0, hnot⟩)
  · apply Or.inr
    refine ⟨⟨u, s, u⟩, ?_, rfl, rfl⟩
    exact (SafeState.setSlot_G_heap_edges TG σ1 hu1 hslot y ⟨u, s, u⟩).mpr
      (Or.inl ⟨rfl, rfl, hy_eq, h1_live ▸ hu_live⟩)

/-- **Theorem 1 (`StoreCopy` Accounting & Explicit Receiver Survival Across `μ_4`)** (`SPEC.md` §2.4, E4):
    Under `StructuralWF TG σ` and the explicit external-root receiver anchoring precondition
    `ReceiverExternalRootAnchor TG σ u s`, `StoreCopy` guarantees:
    1. `StructuralWF TG σ'` (I1–I4, I6);
    2. `u ∈ Reach(σ_3)` right before `μ_4`;
    3. `u ∈ V(σ_4)` immediately after `CascadeRelease` in `μ_4` (preventing `z_old` freeing `u` before `μ_5`);
    4. `u ∈ V(σ')` after `μ_5`. -/
theorem theorem_1_storeCopy_preservation {TG : TypeGraph} {σ : SafeState}
    (hs : StructuralWF TG σ)
    {u : ObjId} {ru : ObjRecord} {s : SlotId} {y : Val} (π : StoreBarrierPolicy)
    (hu : σ.heap u = some ru) (hslot : s ∈ TG.strongSlots ru.ty)
    (hy : ∀ v, y = Val.ptr v → v ∈ σ.liveIds)
    (hty : StoreTypeCompat TG σ u y)
    (hanchor : ReceiverExternalRootAnchor TG σ u s) :
    let σ1 := micro1_copy σ y
    let zOld := micro2_loadOld σ1 u s
    let σ3 := micro3_overwrite σ1 u s y
    let σ4 := micro4_releaseOld TG σ3 zOld
    let σ' := execStoreCopy TG σ u s y π
    StructuralWF TG σ' ∧
    SafeState.Reach_heap TG σ3 u ∧
    u ∈ σ4.liveIds ∧
    u ∈ σ'.liveIds := by
  intro σ1 zOld σ3 σ4 σ'
  have hpre := storeCopy_preRelease hs hu hslot hy hty
  have hsw : StructuralWF TG σ' := micro4_5_preserves_structural (u := u) (y := y) π hpre
  have hreach3 : SafeState.Reach_heap TG σ3 u :=
    receiverExternalRootAnchor_implies_sigma3_copy hu hslot y hanchor
  have hu4 : u ∈ σ4.liveIds := micro4_receiver_survives hpre (Or.inl hreach3)
  have hu5 : u ∈ σ'.liveIds := by
    change u ∈ (micro5_witnessBarrier TG σ4 u y π).liveIds
    rw [micro5_preserves_liveIds]
    exact hu4
  exact ⟨hsw, hreach3, hu4, hu5⟩

/-- **Theorem 1 (`StoreMove` Accounting & Explicit Receiver Survival Across `μ_4`)** (`SPEC.md` §2.4, E4):
    Under `StructuralWF TG σ` and the explicit receiver anchor `ReceiverMoveAnchor TG σ u s y`
    (external root path in `R'` independent of `(u, s)` OR self-move `y = Val.ptr u`), `StoreMove`
    guarantees `StructuralWF TG σ'`, `u` anchored in `σ_3`, `u ∈ V(σ_4)` after `μ_4`, and `u ∈ V(σ')`. -/
theorem theorem_1_storeMove_preservation {TG : TypeGraph} {σ : SafeState}
    (hs : StructuralWF TG σ)
    {u : ObjId} {ru : ObjRecord} {s : SlotId} {y : Val} (π : StoreBarrierPolicy)
    (hu : σ.heap u = some ru) (hslot : s ∈ TG.strongSlots ru.ty)
    (hy_root : ∀ v, y = Val.ptr v → σ.roots v ≥ 1)
    (hty : StoreTypeCompat TG σ u y)
    (hanchor : ReceiverMoveAnchor TG σ u s y) :
    let σ1 := micro1_move σ y
    let zOld := micro2_loadOld σ1 u s
    let σ3 := micro3_overwrite σ1 u s y
    let σ4 := micro4_releaseOld TG σ3 zOld
    let σ' := execStoreMove TG σ u s y π
    StructuralWF TG σ' ∧
    (SafeState.Reach_heap TG σ3 u ∨ Adj (σ3.G_heap TG) u u) ∧
    u ∈ σ4.liveIds ∧
    u ∈ σ'.liveIds := by
  intro σ1 zOld σ3 σ4 σ'
  have hpre := storeMove_preRelease hs hu hslot hy_root hty
  have hsw : StructuralWF TG σ' := micro4_5_preserves_structural (u := u) (y := y) π hpre
  have hlive3 := receiverMoveAnchor_implies_sigma3_move hu hslot hanchor
  have hu4 : u ∈ σ4.liveIds := micro4_receiver_survives hpre hlive3
  have hu5 : u ∈ σ'.liveIds := by
    change u ∈ (micro5_witnessBarrier TG σ4 u y π).liveIds
    rw [micro5_preserves_liveIds]
    exact hu4
  exact ⟨hsw, hlive3, hu4, hu5⟩

/-- **Theorem 1 (`ClearSlot` Accounting & Explicit Receiver Survival Across `μ_4`)** (`SPEC.md` §2.4, E4). -/
theorem theorem_1_clearSlot_preservation {TG : TypeGraph} {σ : SafeState}
    (hs : StructuralWF TG σ)
    {u : ObjId} {ru : ObjRecord} {s : SlotId}
    (hu : σ.heap u = some ru) (hslot : s ∈ TG.strongSlots ru.ty)
    (hanchor : ReceiverExternalRootAnchor TG σ u s) :
    let σ3 := micro3_overwrite σ u s Val.null
    let σ4 := micro4_releaseOld TG σ3 (micro2_loadOld σ u s)
    let σ' := execClearSlot TG σ u s
    StructuralWF TG σ' ∧
    SafeState.Reach_heap TG σ3 u ∧
    u ∈ σ4.liveIds ∧
    u ∈ σ'.liveIds :=
  theorem_1_storeCopy_preservation hs .elide hu hslot
    (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) hanchor

/-- **Theorem 1 (Conservation of ARC Accounting & Structural Preservation)** (`SPEC.md` §2.4):
    For every well-formed state `σ` satisfying `WF TG σ` (indeed even `StructuralWF TG σ`) and
    every mutator transition `σ -> σ'` in §2.3 — exhaustively covering `Alloc`, `AddRoot`,
    `DropRoot`, `StoreCopy` (Parts A1–A3, with explicit `ReceiverExternalRootAnchor`), `StoreMove`
    (Parts B0–B3 including self-overwrite and `u.s = move(u)`, with explicit `ReceiverMoveAnchor`),
    `ClearSlot`, `WeakDowngrade`, `WeakUpgrade`, and `WeakRelease` — the post-state `σ'` satisfies
    all structural invariants **(I1), (I2), (I3), (I4), and (I6)** (and for every store/clearSlot,
    receiver `u` provably survives `μ_4` and `μ_5`). -/
theorem theorem_1_arc_preservation {TG : TypeGraph} {σ σ' : SafeState}
    (hs : StructuralWF TG σ) (hstep : MutatorStep TG σ σ') :
    StructuralWF TG σ' := by
  cases hstep with
  | alloc hfresh t => exact alloc_preserves_structural hs hfresh t
  | addRoot ho => exact addRoot_preserves_structural hs ho
  | dropRoot hroot => exact dropRoot_preserves_structural hs hroot
  | storeCopy π hu _ hslot hy hty hanchor =>
    exact (theorem_1_storeCopy_preservation hs π hu hslot hy hty hanchor).1
  | storeMove π hu _ hslot hy_root hty hanchor =>
    exact (theorem_1_storeMove_preservation hs π hu hslot hy_root hty hanchor).1
  | @storeMoveNullOrOOB y hy_root =>
    unfold execStoreMoveNullOrOOB
    cases y with
    | null => exact hs
    | scalar => exact hs
    | ptr v => exact dropRoot_preserves_structural hs (hy_root v rfl)
  | @clearSlot u _ _ hu _ hslot hanchor =>
    exact (theorem_1_clearSlot_preservation hs hu hslot hanchor).1
  | weakDowngrade ho_arc hfresh =>
    exact weakDowngrade_preserves_structural hs ho_arc hfresh
  | @weakUpgrade cb hcb =>
    unfold execWeakUpgrade
    cases hwr : σ.weakCB cb with
    | none => exact hs
    | some wr =>
      cases wr with
      | mk tar cnt =>
        cases tar with
        | none => exact hs
        | some o =>
          have ho_arc := (hs.i3_weak_closure cb ⟨some o, cnt⟩ hwr).2 o rfl
          exact addRoot_preserves_structural hs (SafeState.isArc_mem_liveIds ho_arc)
  | weakRelease hcb hflag =>
    exact weakRelease_preserves_structural hs hcb hflag

/-- **DFVS Preservation Across `μ_1 .. μ_5` for Any Barrier Store** (`SPEC.md` §2.4 closing note):
    Whenever `σ` satisfies `WF TG σ` and a `StoreCopy` or `StoreMove` runs with `π = .barrier`
    (assuming `u ∈ V_cyc` whenever `y = ptr v` can close a cycle), the post-state satisfies
    full `WF TG σ'` (including `(I5)` `IsDFVS`). -/
theorem store_barrier_preserves_wf {TG : TypeGraph} {σ σ1 σ3 : SafeState}
    {u : ObjId} {ru : ObjRecord} {s : SlotId} {y : Val}
    (hwf : WF TG σ) (hu : σ.heap u = some ru)
    (hslot : s ∈ TG.strongSlots ru.ty)
    (h1_edges : ∀ e, e ∈ (σ1.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges)
    (_h1_live : σ1.liveIds = σ.liveIds)
    (h1_w : ∀ o, σ1.witnesses o ↔ σ.witnesses o)
    (hu1 : ∃ ru1, σ1.heap u = some ru1 ∧ ru1.ty = ru.ty)
    (h3_eq : σ3 = micro3_overwrite σ1 u s y)
    (zOld : Option Val)
    (hpre : PreReleaseWF TG σ3
      (match zOld with | some (Val.ptr z) => if σ3.isArc z then [z] else [] | _ => []))
    (hlive : SafeState.Reach_heap TG σ3 u ∨ Adj (σ3.G_heap TG) u u)
    (hcyc_if_ptr : ∀ v, y = Val.ptr v → σ.isCycObj TG u = true) :
    WF TG (micro5_witnessBarrier TG (micro4_releaseOld TG σ3 zOld) u y .barrier) := by
  have hsw := micro4_5_preserves_structural (u := u) (y := y) .barrier hpre
  apply hsw.toWF
  -- Step A: `IsDFVS (σ3.G_heap TG) (fun x => σ3.witnesses x ∨ (y.target?.isSome ∧ x = u))`
  obtain ⟨ru1, hru1, hty1⟩ := hu1
  have hslot1 : s ∈ TG.strongSlots ru1.ty := hty1 ▸ hslot
  have h3_w : ∀ o, σ3.witnesses o ↔ σ.witnesses o := fun o => by
    rw [h3_eq]; exact h1_w o
  have hdfvs3 : IsDFVS (σ3.G_heap TG) (fun x => σ3.witnesses x ∨ (y.target?.isSome ∧ x = u)) := by
    intro v hcyc
    have hE_sub :
        ∀ e ∈ (inducedSubgraph (σ3.G_heap TG)
            (fun x => ¬ (σ3.witnesses x ∨ (y.target?.isSome ∧ x = u)))).edges,
        e ∈ (inducedSubgraph (σ.G_heap TG) (fun x => ¬ σ.witnesses x)).edges := by
      intro e he
      have ⟨he3, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
      rw [h3_eq] at he3
      rcases (SafeState.setSlot_G_heap_edges TG σ1 hru1 hslot1 y e).mp he3 with
        ⟨hsrc_u, _, hy_ptr, _⟩ | ⟨he1, _⟩
      · exfalso
        apply hns
        exact Or.inr ⟨by simp [hy_ptr, Val.target?], hsrc_u⟩
      · exact mem_inducedSubgraph_edges.mpr
          ⟨(h1_edges e).mp he1,
           fun hw => hns (Or.inl ((h3_w e.src).mpr hw)),
           fun hw => hnd (Or.inl ((h3_w e.dst).mpr hw))⟩
    exact hwf.i5_dfvs v (hcyc.mono hE_sub)
  -- Step B: Push `hdfvs3` through `μ_4` (`CascadeRelease` Lemma 1.1(4))!
  let σ4 := micro4_releaseOld TG σ3 zOld
  have hu4 : u ∈ σ4.liveIds := micro4_receiver_survives hpre hlive
  have h4_dfvs_and_w :
      IsDFVS (σ4.G_heap TG) (fun x => σ4.witnesses x ∨ (y.target?.isSome ∧ x = u)) ∧
      (∀ r4, σ4.heap u = some r4 → r4.ty = ru.ty) := by
    unfold σ4 micro4_releaseOld
    have hu3_ty : ∀ r3, σ3.heap u = some r3 → r3.ty = ru.ty := by
      intro r3 hr3
      rw [h3_eq] at hr3
      unfold micro3_overwrite SafeState.setSlot SafeState.updateObj at hr3
      simp only [ite_true, hru1, Option.map_some, Option.some.injEq] at hr3
      subst hr3; exact hty1
    cases zOld with
    | none =>
      refine ⟨?_, hu3_ty⟩
      intro v hcyc
      have hE : ∀ e ∈ (inducedSubgraph (σ3.G_heap TG)
          (fun x => ¬ (σ3.witnesses x ∨ (y.target?.isSome ∧ x = u)))).edges,
          e ∈ (inducedSubgraph (σ3.G_heap TG)
          (fun x => ¬ (σ3.witnesses x ∨ (y.target?.isSome ∧ x = u)))).edges := fun _ h => h
      exact hdfvs3 v hcyc
    | some val =>
      cases val with
      | null => exact ⟨hdfvs3, hu3_ty⟩
      | scalar => exact ⟨hdfvs3, hu3_ty⟩
      | ptr z =>
        by_cases hz : σ3.isArc z = true
        · simp only [hz, ite_true] at hpre ⊢
          have hlem := lemma_1_1_cascadeRelease hpre
          have hdfvs_c := hlem.2.2.2.2.2.2.2.2.2.2.2.1 _ hdfvs3
          refine ⟨?_, ?_⟩
          · intro v hcyc
            have hE :
                ∀ e ∈ (inducedSubgraph ((cascadeRelease TG σ3 [z]).1.G_heap TG)
                    (fun x => ¬ ((cascadeRelease TG σ3 [z]).1.witnesses x ∨ (y.target?.isSome ∧ x = u)))).edges,
                e ∈ (inducedSubgraph ((cascadeRelease TG σ3 [z]).1.G_heap TG)
                    (fun x => ¬ ((σ3.witnesses x ∨ (y.target?.isSome ∧ x = u)) ∧ x ∈ (cascadeRelease TG σ3 [z]).1.liveIds))).edges := by
              intro e he
              have ⟨he4, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
              refine mem_inducedSubgraph_edges.mpr ⟨he4, ?_, ?_⟩
              · rintro ⟨hw | hp, hlive_x⟩
                · apply hns; apply Or.inl
                  rcases hw with hn | ho
                  · exact Or.inl ((hlem.2.2.2.2.2.2.2.1 _).mpr ⟨hn, hlive_x⟩)
                  · exact Or.inr ((hlem.2.2.2.2.2.2.2.2.1 _).mpr ⟨ho, hlive_x⟩)
                · exact hns (Or.inr hp)
              · rintro ⟨hw | hp, hlive_x⟩
                · apply hnd; apply Or.inl
                  rcases hw with hn | ho
                  · exact Or.inl ((hlem.2.2.2.2.2.2.2.1 _).mpr ⟨hn, hlive_x⟩)
                  · exact Or.inr ((hlem.2.2.2.2.2.2.2.2.1 _).mpr ⟨ho, hlive_x⟩)
                · exact hnd (Or.inr hp)
            exact hdfvs_c v (hcyc.mono hE)
          · intro r4 hr4
            have hu4_c : u ∈ (cascadeRelease TG σ3 [z]).1.liveIds := by
              simpa [σ4, micro4_releaseOld, hz] using hu4
            obtain ⟨r3, hr3, hty4, _, _⟩ := hlem.2.2.2.2.2.2.1 u hu4_c r4 hr4
            exact hty4.trans (hu3_ty r3 hr3)
        · simp only [hz]; exact ⟨hdfvs3, hu3_ty⟩
  -- Step C: `μ_5` inserts `u` into `witnesses` whenever `y = ptr v`!
  unfold micro5_witnessBarrier
  cases y with
  | null =>
    intro v hcyc
    have hE : ∀ e ∈ (inducedSubgraph (σ4.G_heap TG) (fun x => ¬ σ4.witnesses x)).edges,
        e ∈ (inducedSubgraph (σ4.G_heap TG) (fun x => ¬ (σ4.witnesses x ∨ (Val.null.target?.isSome ∧ x = u)))).edges := by
      intro e he
      have ⟨he4, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
      exact mem_inducedSubgraph_edges.mpr ⟨he4, fun h => h.elim hns (fun hp => by simp [Val.target?] at hp),
        fun h => h.elim hnd (fun hp => by simp [Val.target?] at hp)⟩
    exact h4_dfvs_and_w.1 v (hcyc.mono hE)
  | scalar =>
    intro v hcyc
    have hE : ∀ e ∈ (inducedSubgraph (σ4.G_heap TG) (fun x => ¬ σ4.witnesses x)).edges,
        e ∈ (inducedSubgraph (σ4.G_heap TG) (fun x => ¬ (σ4.witnesses x ∨ (Val.scalar.target?.isSome ∧ x = u)))).edges := by
      intro e he
      have ⟨he4, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
      exact mem_inducedSubgraph_edges.mpr ⟨he4, fun h => h.elim hns (fun hp => by simp [Val.target?] at hp),
        fun h => h.elim hnd (fun hp => by simp [Val.target?] at hp)⟩
    exact h4_dfvs_and_w.1 v (hcyc.mono hE)
  | ptr v0 =>
    have hcyc_u0 : σ.isCycObj TG u = true := hcyc_if_ptr v0 rfl
    have hmay_u : TG.MayCycle ru.ty = true := by simpa [SafeState.isCycObj, hu] using hcyc_u0
    have hsome4 : (σ4.heap u).isSome := (σ4.heap_dom u).mpr hu4
    have hcyc_u4 : σ4.isCycObj TG u = true := by
      cases hr4 : σ4.heap u with
      | none => simp [hr4] at hsome4
      | some r4 =>
        simp [SafeState.isCycObj, hr4, h4_dfvs_and_w.2 r4 hr4, hmay_u]
    change IsDFVS ((if σ4.isCycObj TG u then σ4.recordWitness u else σ4).G_heap TG)
      (if σ4.isCycObj TG u then σ4.recordWitness u else σ4).witnesses
    simp only [hcyc_u4, ite_true]
    have h4_sw : StructuralWF TG σ4 := micro4_5_preserves_structural (u := u) (y := Val.ptr v0) .elide hpre
    obtain ⟨_, hE5, hW5⟩ := recordWitness_preserves_structural h4_sw hcyc_u4
    intro v hcyc
    have hE :
        ∀ e ∈ (inducedSubgraph ((σ4.recordWitness u).G_heap TG) (fun x => ¬ (σ4.recordWitness u).witnesses x)).edges,
        e ∈ (inducedSubgraph (σ4.G_heap TG) (fun x => ¬ (σ4.witnesses x ∨ ((Val.ptr v0).target?.isSome ∧ x = u)))).edges := by
      intro e he
      have ⟨he5, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
      refine mem_inducedSubgraph_edges.mpr ⟨(hE5 e).mp he5, ?_, ?_⟩
      · rintro (hw | ⟨_, heq⟩)
        · exact hns ((hW5 e.src).mpr (Or.inl hw))
        · exact hns ((hW5 e.src).mpr (Or.inr heq))
      · rintro (hw | ⟨_, heq⟩)
        · exact hnd ((hW5 e.dst).mpr (Or.inl hw))
        · exact hnd ((hW5 e.dst).mpr (Or.inr heq))
    exact h4_dfvs_and_w.1 v (hcyc.mono hE)

/-- **Full `WF` Preservation + Receiver Survival for Barrier `StoreCopy`** (`SPEC.md` §2.4, E4):
    Directly takes the pre-store `ReceiverExternalRootAnchor TG σ u s` precondition, proving full
    `WF TG σ'` (including `(I5)` `IsDFVS`) and explicit survival `u ∈ V(σ_4) ∧ u ∈ V(σ')`. -/
theorem storeCopy_barrier_preserves_wf {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {u : ObjId} {ru : ObjRecord} {s : SlotId} {y : Val}
    (hu : σ.heap u = some ru) (hslot : s ∈ TG.strongSlots ru.ty)
    (hy : ∀ v, y = Val.ptr v → v ∈ σ.liveIds)
    (hty : StoreTypeCompat TG σ u y)
    (hanchor : ReceiverExternalRootAnchor TG σ u s)
    (hcyc_if_ptr : ∀ v, y = Val.ptr v → σ.isCycObj TG u = true) :
    let σ1 := micro1_copy σ y
    let zOld := micro2_loadOld σ1 u s
    let σ3 := micro3_overwrite σ1 u s y
    let σ4 := micro4_releaseOld TG σ3 zOld
    let σ' := execStoreCopy TG σ u s y .barrier
    WF TG σ' ∧ u ∈ σ4.liveIds ∧ u ∈ σ'.liveIds := by
  intro σ1 zOld σ3 σ4 σ'
  obtain ⟨h1_live, _, h1_edges, h1_w, h1_heap⟩ := micro1_copy_basic TG σ y
  have hpre := storeCopy_preRelease hwf.toStructural hu hslot hy hty
  have hlive3 : SafeState.Reach_heap TG σ3 u ∨ Adj (σ3.G_heap TG) u u :=
    Or.inl (receiverExternalRootAnchor_implies_sigma3_copy hu hslot y hanchor)
  have hwf' : WF TG σ' :=
    store_barrier_preserves_wf hwf hu hslot h1_edges h1_live h1_w (h1_heap u ru hu) rfl zOld hpre hlive3 hcyc_if_ptr
  have ⟨_, _, hu4, hu5⟩ := theorem_1_storeCopy_preservation hwf.toStructural .barrier hu hslot hy hty hanchor
  exact ⟨hwf', hu4, hu5⟩

/-- **Full `WF` Preservation + Receiver Survival for Barrier `StoreMove`** (`SPEC.md` §2.4, E4):
    Directly takes the pre-store `ReceiverMoveAnchor TG σ u s y` precondition (external root in `R'`
    independent of `(u, s)` OR self-move `y = Val.ptr u`), proving full `WF TG σ'` (including `(I5)`)
    and explicit survival `u ∈ V(σ_4) ∧ u ∈ V(σ')`. -/
theorem storeMove_barrier_preserves_wf {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {u : ObjId} {ru : ObjRecord} {s : SlotId} {y : Val}
    (hu : σ.heap u = some ru) (hslot : s ∈ TG.strongSlots ru.ty)
    (hy_root : ∀ v, y = Val.ptr v → σ.roots v ≥ 1)
    (hty : StoreTypeCompat TG σ u y)
    (hanchor : ReceiverMoveAnchor TG σ u s y)
    (hcyc_if_ptr : ∀ v, y = Val.ptr v → σ.isCycObj TG u = true) :
    let σ1 := micro1_move σ y
    let zOld := micro2_loadOld σ1 u s
    let σ3 := micro3_overwrite σ1 u s y
    let σ4 := micro4_releaseOld TG σ3 zOld
    let σ' := execStoreMove TG σ u s y .barrier
    WF TG σ' ∧ u ∈ σ4.liveIds ∧ u ∈ σ'.liveIds := by
  intro σ1 zOld σ3 σ4 σ'
  have h1_live : σ1.liveIds = σ.liveIds := by unfold σ1 micro1_move; cases y <;> rfl
  have h1_heap : σ1.heap = σ.heap := by unfold σ1 micro1_move; cases y <;> rfl
  have h1_edges : ∀ e, e ∈ (σ1.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
    intro e; unfold σ1 micro1_move; cases y <;> exact Iff.rfl
  have h1_w : ∀ o, σ1.witnesses o ↔ σ.witnesses o := by
    intro o; unfold σ1 micro1_move SafeState.witnesses; cases y <;> exact Iff.rfl
  have hpre := storeMove_preRelease hwf.toStructural hu hslot hy_root hty
  have hlive3 := receiverMoveAnchor_implies_sigma3_move hu hslot hanchor
  have hwf' : WF TG σ' :=
    store_barrier_preserves_wf hwf hu hslot h1_edges h1_live h1_w ⟨ru, h1_heap ▸ hu, rfl⟩ rfl zOld hpre hlive3 hcyc_if_ptr
  have ⟨_, _, hu4, hu5⟩ := theorem_1_storeMove_preservation hwf.toStructural .barrier hu hslot hy_root hty hanchor
  exact ⟨hwf', hu4, hu5⟩

/-! ### 2.7.1 Machine-Checked Necessity Counterexample for E4 Receiver Anchoring -/

section E4NecessityCounterexample

/-- Minimal 1-class cyclic type graph (`Node = 0`, `vTop = 1`, single strong slot `0`) for E4. -/
private def e4NodeGraph : MultiGraph TypeId Unit where
  verts := [0, 1]
  edges := [⟨0, (), 0⟩, ⟨1, (), 0⟩, ⟨1, (), 1⟩]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

private theorem e4NodeGraph_reach_zero : ∀ w, Reach e4NodeGraph 0 w → w = 0 := by
  have haux : ∀ a w, Reach e4NodeGraph a w → a = 0 → w = 0 := by
    intro a w hr
    induction hr with
    | refl => exact id
    | step hadj _ ih =>
      intro ha; subst ha
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      simp only [e4NodeGraph, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ih hdst.symm
      · simp at hsrc
      · simp at hsrc
  intro w hr; exact haux 0 w hr rfl

private def e4NodeTG : TypeGraph where
  graph := e4NodeGraph
  vTop := 1
  vTop_mem := by decide
  universal_fanout := by
    intro v hv
    simp only [e4NodeGraph, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨⟨1, (), 0⟩, by decide, rfl, rfl⟩
    · exact ⟨⟨1, (), 1⟩, by decide, rfl, rfl⟩
  isPrimLeaf := fun t => decide (t ≥ 2)
  primDepth := fun _ => 0
  isLeaf := fun t => decide (t ≥ 2)
  strongSlots := fun t => if t = 0 then [0] else []
  strongSlots_nodup := fun t => by by_cases h : t = 0 <;> simp [h]
  prim_zero_no_slots := fun t hprim _ => by
    have hne : t ≠ 0 := fun h0 => by subst h0; simp at hprim
    simp [hne]
  alpha := fun t => if t = 0 then 0 else 1
  alpha_mem := fun t _ => by by_cases h : t = 0 <;> simp [e4NodeGraph, h]
  alpha_vTop := by decide
  superClass := fun _ => none
  superClass_non_prim := fun _ _ h => by cases h
  subtype_edge := fun _ _ h => by cases h
  sccId := fun v => if v = 0 then 1 else 0
  isCyclicScc := fun _ => true
  scc_universal := by decide
  isCyclic_universal := rfl
  scc_spec := by
    intro u hu v hv
    simp only [e4NodeGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
    · simp only [ite_true, show (1 : TypeId) ≠ 0 by decide, ite_false]
      exact ⟨(fun h => by cases h), (fun ⟨h01, _⟩ => by cases e4NodeGraph_reach_zero 1 h01)⟩
    · simp only [show (1 : TypeId) ≠ 0 by decide, ite_false, ite_true]
      exact ⟨(fun h => by cases h), (fun ⟨_, h01⟩ => by cases e4NodeGraph_reach_zero 1 h01)⟩
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
  isCyclic_spec := by
    intro u hu
    simp only [e4NodeGraph, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · simp only [true_iff]; exact ReachPlus.single ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩
    · simp only [true_iff]; exact ReachPlus.single ⟨⟨1, (), 1⟩, by decide, rfl, rfl⟩
  prim_implies_leaf := fun _ h => h
  leaf_no_cyclic_reach := fun t hl hnp => by rw [hl] at hnp; cases hnp
  leaf_reach_closed := fun t₁ _ hl hnp => by rw [hl] at hnp; cases hnp

/-- Concrete well-formed state demonstrating E4 necessity:
    - `u = 0` and `z_old = 1` form a 2-cycle `0 -> 1 -> 0` (`rc = 1` each, `W = {0}`, ZERO external roots);
    - `y = 2` is a separate rooted object (`roots 2 = 1`, `rc 2 = 1`, null slot).
    Because `u = 0` is anchored ONLY via `z_old = 1`, overwriting `0.slots[0] ← ptr 2` lets `μ_4`
    (`CascadeRelease([1])`) free `1` and then transitively free `u = 0` BEFORE `μ_5`! -/
def e4_unanchoredState : SafeState where
  liveIds := [0, 1, 2]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 1, false, fun s => if s = 0 then some (Val.ptr 1) else none, false, true⟩
    else if o = 1 then some ⟨0, 1, false, fun s => if s = 0 then some (Val.ptr 0) else none, false, false⟩
    else if o = 2 then some ⟨0, 1, false, fun s => if s = 0 then some Val.null else none, false, false⟩
    else none
  heap_dom := fun o => by
    by_cases h0 : o = 0
    · subst h0; simp
    · by_cases h1 : o = 1
      · subst h1; simp
      · by_cases h2 : o = 2
        · subst h2; simp
        · simp [h0, h1, h2]
  roots := fun o => if o = 2 then 1 else 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := [0]
  sNew_nodup := by decide
  sOld := []
  sOld_nodup := by decide
  allocCtr := 0

private theorem e4_unanchoredState_edges :
    (e4_unanchoredState.G_heap e4NodeTG).edges = [⟨0, 0, 1⟩, ⟨1, 0, 0⟩] := by
  decide

/-- **E4 Necessity Theorem (`e4_unanchored_receiver_freed_in_micro4`)**:
    `e4_unanchoredState` satisfies full `WF e4NodeTG e4_unanchoredState`, yet lacks
    `ReceiverExternalRootAnchor` for receiver `u = 0`. Executing `StoreCopy(0, 0, ptr 2, .barrier)`
    without that precondition causes `μ_4` (`CascadeRelease([1])`) to transitively deallocate `u = 0`
    (`0 ∉ σ_4.liveIds` and `0 ∉ σ'.liveIds`) BEFORE `μ_5` executes! -/
theorem e4_unanchored_receiver_freed_in_micro4 :
    let σ1 := micro1_copy e4_unanchoredState (Val.ptr 2)
    let zOld := micro2_loadOld σ1 0 0
    let σ3 := micro3_overwrite σ1 0 0 (Val.ptr 2)
    let σ4 := micro4_releaseOld e4NodeTG σ3 zOld
    let σ' := execStoreCopy e4NodeTG e4_unanchoredState 0 0 (Val.ptr 2) .barrier
    WF e4NodeTG e4_unanchoredState ∧
    ¬ ReceiverExternalRootAnchor e4NodeTG e4_unanchoredState 0 0 ∧
    0 ∈ e4_unanchoredState.liveIds ∧
    0 ∉ σ4.liveIds ∧
    0 ∉ σ'.liveIds := by
  intro σ1 zOld σ3 σ4 σ'
  have hin0 : inDeg (e4_unanchoredState.G_heap e4NodeTG) 0 = 1 := by
    unfold inDeg; rw [e4_unanchoredState_edges]; decide
  have hin1 : inDeg (e4_unanchoredState.G_heap e4NodeTG) 1 = 1 := by
    unfold inDeg; rw [e4_unanchoredState_edges]; decide
  have hin2 : inDeg (e4_unanchoredState.G_heap e4NodeTG) 2 = 0 := by
    unfold inDeg; rw [e4_unanchoredState_edges]; decide
  have hwf : WF e4NodeTG e4_unanchoredState := {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; simp only [e4_unanchoredState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs : s = 0 <;> simp [e4NodeTG, hs]
      · by_cases h1 : o = 1
        · subst h1; simp only [e4_unanchoredState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; by_cases hs : s = 0 <;> simp [e4NodeTG, hs]
        · by_cases h2 : o = 2
          · subst h2; simp only [e4_unanchoredState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr
            subst hr; by_cases hs : s = 0 <;> simp [e4NodeTG, hs]
          · simp [e4_unanchoredState, h0, h1, h2] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; simp only [e4_unanchoredState, ite_true, Option.some.injEq] at hr; subst hr
        change 1 = inDeg (e4_unanchoredState.G_heap e4NodeTG) 0 + 0; omega
      · by_cases h1 : o = 1
        · subst h1; simp only [e4_unanchoredState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; change 1 = inDeg (e4_unanchoredState.G_heap e4NodeTG) 1 + 0; omega
        · by_cases h2 : o = 2
          · subst h2; simp only [e4_unanchoredState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr
            subst hr; change 1 = inDeg (e4_unanchoredState.G_heap e4NodeTG) 2 + 1; omega
          · simp [e4_unanchoredState, h0, h1, h2] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; simp only [e4_unanchoredState, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · by_cases h1 : o = 1
        · subst h1; simp only [e4_unanchoredState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; cases himm
        · by_cases h2 : o = 2
          · subst h2; simp only [e4_unanchoredState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr
            subst hr; cases himm
          · simp [e4_unanchoredState, h0, h1, h2] at hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [e4_unanchoredState, ite_true, Option.some.injEq] at hr; subst hr; decide
      · by_cases h1 : o = 1
        · subst h1; simp only [e4_unanchoredState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; decide
        · by_cases h2 : o = 2
          · subst h2; simp only [e4_unanchoredState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr
            subst hr; decide
          · simp [e4_unanchoredState, h0, h1, h2] at hr
    i3_root_closure := fun o ho => by
      by_cases h2 : o = 2
      · subst h2; decide
      · simp [e4_unanchoredState, h2] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; simp only [e4_unanchoredState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs : s = 0
        · subst hs; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
        · simp [hs] at hval
      · by_cases h1 : o = 1
        · subst h1; simp only [e4_unanchoredState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr
          by_cases hs : s = 0
          · subst hs; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · simp [hs] at hval
        · by_cases h2 : o = 2
          · subst h2; simp only [e4_unanchoredState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr
            subst hr; by_cases hs : s = 0 <;> simp [hs] at hval
          · simp [e4_unanchoredState, h0, h1, h2] at hr
    i3_weak_closure := fun _ _ h => by simp [e4_unanchoredState] at h
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [e4_unanchoredState, ite_true, Option.some.injEq] at hr; subst hr
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · by_cases h1 : o = 1
        · subst h1; simp only [e4_unanchoredState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
        · by_cases h2 : o = 2
          · subst h2; simp only [e4_unanchoredState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr
            subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
          · simp [e4_unanchoredState, h0, h1, h2] at hr
    i4_disjoint := fun _ ⟨_, h⟩ => by cases h
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h
      · simp only [e4_unanchoredState, List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; decide
      · cases h
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [e4_unanchoredState, ite_true, Option.some.injEq] at hr; subst hr
        simp [SafeState.witnesses, e4_unanchoredState]
      · by_cases h1 : o = 1
        · subst h1; simp only [e4_unanchoredState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; simp [SafeState.witnesses, e4_unanchoredState]
        · by_cases h2 : o = 2
          · subst h2; simp only [e4_unanchoredState, show (2 : ObjId) ≠ 0 by decide, show (2 : ObjId) ≠ 1 by decide, ite_false, ite_true, Option.some.injEq] at hr
            subst hr; simp [SafeState.witnesses, e4_unanchoredState]
          · simp [e4_unanchoredState, h0, h1, h2] at hr
    i5_dfvs := fun v hcyc => by
      have hno_edges : (inducedSubgraph (e4_unanchoredState.G_heap e4NodeTG)
          (fun x => ¬ e4_unanchoredState.witnesses x)).edges = [] := by
        decide
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hno_edges] at he; cases he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hno_edges] at he; cases he
    i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
      rw [e4_unanchoredState_edges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp only [e4_unanchoredState, ite_true, Option.some.injEq] at hru; subst hru
        simp [e4NodeTG] at hprim
      · simp only [e4_unanchoredState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru
        simp [e4NodeTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      rw [e4_unanchoredState_edges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp only [e4_unanchoredState, ite_true, Option.some.injEq] at hru; subst hru
        simp only [e4_unanchoredState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hrv; subst hrv
        exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [e4_unanchoredState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru
        simp only [e4_unanchoredState, ite_true, Option.some.injEq] at hrv; subst hrv
        exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }
  have hnot_anchor : ¬ ReceiverExternalRootAnchor e4NodeTG e4_unanchoredState 0 0 := by
    rintro ⟨_, r, hr, hreach⟩
    have hr2 : r = 2 := by
      unfold SafeState.rootSupp at hr
      by_cases h2 : r = 2
      · exact h2
      · simp [e4_unanchoredState, h2] at hr
    subst hr2
    have hreach_full : Reach (e4_unanchoredState.G_heap e4NodeTG) 2 0 :=
      hreach.mono fun e he => (mem_graphWithoutSlot_edges.mp he).1
    cases hreach_full with
    | step hadj _ =>
      obtain ⟨e, he, hsrc, _⟩ := hadj
      rw [e4_unanchoredState_edges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp at hsrc
  have hdead4 : 0 ∉ σ4.liveIds := by decide
  have hdead5 : 0 ∉ σ'.liveIds := by
    change 0 ∉ (micro5_witnessBarrier e4NodeTG σ4 0 (Val.ptr 2) .barrier).liveIds
    rw [micro5_preserves_liveIds]
    exact hdead4
  exact ⟨hwf, hnot_anchor, by decide, hdead4, hdead5⟩

end E4NecessityCounterexample

/-! ### 2.7.2 Explicit Theorem 3.2 Split: Successful `StoreMove` vs. Failed/Invalid-Slot `StoreMoveNullOrOOB` -/

section Theorem32ExplicitSplit

/-- **Theorem 3.2 (Separate Failed/Invalid-Slot Discard Rule: `StoreMoveNullOrOOB`)**:
    When a move-store targets a null receiver or an out-of-bounds/invalid slot, NO heap slot is
    written and NO witness is inserted; only the consumed root occurrence (`hy_root`) is released
    via `CascadeRelease`. This theorem establishes:
    1. `StructuralWF TG σ'` (invariants I1–I4, I6);
    2. Consumed root release: `σ'.roots = (micro1_move σ y).roots`;
    3. Zero heap store: `IsSubgraph (σ'.G_heap TG) (σ.G_heap TG)` and every surviving object keeps
       identical `ty`, `immortal`, and `slots`;
    4. Zero witness insertion: `σ'.sNew ⊆ σ.sNew` and `σ'.sOld ⊆ σ.sOld`;
    5. Full `WF TG σ'` preservation whenever `IsDFVS (σ.G_heap TG) σ.witnesses` holds — with NO
       receiver-`u` survival claim (since no receiver slot is written). -/
theorem theorem_3_2_storeMoveNullOrOOB_discard {TG : TypeGraph} {σ : SafeState}
    (hs : StructuralWF TG σ) {y : Val}
    (hy_root : ∀ v, y = Val.ptr v → σ.roots v ≥ 1) :
    let σ' := execStoreMoveNullOrOOB TG σ y
    StructuralWF TG σ' ∧
    σ'.roots = (micro1_move σ y).roots ∧
    IsSubgraph (σ'.G_heap TG) (σ.G_heap TG) ∧
    (∀ o, o ∈ σ'.liveIds → ∀ r', σ'.heap o = some r' →
      ∃ r, σ.heap o = some r ∧ r'.ty = r.ty ∧ r'.immortal = r.immortal ∧ r'.slots = r.slots) ∧
    (∀ o, o ∈ σ'.sNew ↔ o ∈ σ.sNew ∧ o ∈ σ'.liveIds) ∧
    (∀ o, o ∈ σ'.sOld ↔ o ∈ σ.sOld ∧ o ∈ σ'.liveIds) ∧
    (IsDFVS (σ.G_heap TG) σ.witnesses → WF TG σ') := by
  intro σ'
  cases y with
  | null =>
    have hEq : σ' = σ := rfl
    rw [hEq]
    refine ⟨hs, rfl, ⟨fun _ h => h, fun _ h => h⟩,
      fun _ _ r hr => ⟨r, hr, rfl, rfl, rfl⟩,
      fun o => ⟨fun h => ⟨h, SafeState.isCycObj_mem_liveIds (hs.i4_subset_cyc o (Or.inl h))⟩, fun h => h.1⟩,
      fun o => ⟨fun h => ⟨h, SafeState.isCycObj_mem_liveIds (hs.i4_subset_cyc o (Or.inr h))⟩, fun h => h.1⟩,
      fun hdfvs => hs.toWF hdfvs⟩
  | scalar =>
    have hEq : σ' = σ := rfl
    rw [hEq]
    refine ⟨hs, rfl, ⟨fun _ h => h, fun _ h => h⟩,
      fun _ _ r hr => ⟨r, hr, rfl, rfl, rfl⟩,
      fun o => ⟨fun h => ⟨h, SafeState.isCycObj_mem_liveIds (hs.i4_subset_cyc o (Or.inl h))⟩, fun h => h.1⟩,
      fun o => ⟨fun h => ⟨h, SafeState.isCycObj_mem_liveIds (hs.i4_subset_cyc o (Or.inr h))⟩, fun h => h.1⟩,
      fun hdfvs => hs.toWF hdfvs⟩
  | ptr v =>
    have hv_root : σ.roots v ≥ 1 := hy_root v rfl
    let σ1 := σ.decRoot v
    have h1_edges : ∀ e, e ∈ (σ1.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := fun _ => Iff.rfl
    have h1_inDeg : ∀ x, inDeg (σ1.G_heap TG) x = inDeg (σ.G_heap TG) x :=
      fun x => inDeg_eq_of_same_edges h1_edges x
    by_cases hv_arc : σ1.isArc v = true
    · have hpre : PreReleaseWF TG σ1 [v] := {
        slots_dom := hs.slots_dom
        modified_accounting := fun x r hr himm => by
          rw [h1_inDeg x]
          have hacc := hs.i1_arc_accounting x r hr himm
          by_cases hxv : x = v
          · subst hxv
            have hcnt : [x].count x = 1 := by simp
            rw [hcnt]
            change r.rc = inDeg (σ.G_heap TG) x + (if x = x then σ.roots x - 1 else σ.roots x) + 1
            simp only [ite_true]; omega
          · have hcnt : [v].count x = 0 := List.count_eq_zero.mpr (by simp [hxv])
            rw [hcnt]; simp only [σ1, SafeState.decRoot, hxv, ite_false]; omega
        i1_immortal := hs.i1_immortal
        i2_live_pos := hs.i2_live_pos
        i3_root_closure := fun x hx => by
          apply hs.i3_root_closure x
          by_cases hxv : x = v
          · subst hxv; omega
          · simp [σ1, SafeState.decRoot, hxv] at hx; exact hx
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
          subst hz; exact hv_arc
      }
      have hlem := lemma_1_1_cascadeRelease hpre
      have hEq : σ' = (cascadeRelease TG σ1 [v]).1 := by
        simp [σ', execStoreMoveNullOrOOB, σ1, hv_arc]
      rw [hEq]
      refine ⟨hlem.2.2.2.1, hlem.2.2.2.2.2.1, hlem.2.2.2.2.1,
        hlem.2.2.2.2.2.2.1, hlem.2.2.2.2.2.2.2.1, hlem.2.2.2.2.2.2.2.2.1, ?_⟩
      intro hdfvs
      apply hlem.2.2.2.1.toWF
      have hdfvs_c := hlem.2.2.2.2.2.2.2.2.2.2.2.1 σ.witnesses hdfvs
      intro x hcyc
      have hE : ∀ e ∈ (inducedSubgraph ((cascadeRelease TG σ1 [v]).1.G_heap TG)
            (fun z => ¬ (cascadeRelease TG σ1 [v]).1.witnesses z)).edges,
          e ∈ (inducedSubgraph ((cascadeRelease TG σ1 [v]).1.G_heap TG)
            (fun z => ¬ (σ.witnesses z ∧ z ∈ (cascadeRelease TG σ1 [v]).1.liveIds))).edges := by
        intro e he
        have ⟨he', hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
        refine mem_inducedSubgraph_edges.mpr ⟨he', ?_, ?_⟩
        · rintro ⟨hw, hl⟩
          apply hns
          rcases hw with hn | ho
          · exact Or.inl ((hlem.2.2.2.2.2.2.2.1 _).mpr ⟨hn, hl⟩)
          · exact Or.inr ((hlem.2.2.2.2.2.2.2.2.1 _).mpr ⟨ho, hl⟩)
        · rintro ⟨hw, hl⟩
          apply hnd
          rcases hw with hn | ho
          · exact Or.inl ((hlem.2.2.2.2.2.2.2.1 _).mpr ⟨hn, hl⟩)
          · exact Or.inr ((hlem.2.2.2.2.2.2.2.2.1 _).mpr ⟨ho, hl⟩)
      exact hdfvs_c x (hcyc.mono hE)
    · have hEq : σ' = σ1 := by
        simp [σ', execStoreMoveNullOrOOB, σ1, hv_arc]
      have hsw1 : StructuralWF TG σ1 := by
        simpa [execDropRoot, σ1, hv_arc] using dropRoot_preserves_structural hs hv_root
      rw [hEq]
      refine ⟨hsw1, rfl, ⟨fun _ h => h, fun _ h => h⟩,
        fun _ _ r hr => ⟨r, hr, rfl, rfl, rfl⟩,
        fun o => ⟨fun h => ⟨h, SafeState.isCycObj_mem_liveIds (hs.i4_subset_cyc o (Or.inl h))⟩, fun h => h.1⟩,
        fun o => ⟨fun h => ⟨h, SafeState.isCycObj_mem_liveIds (hs.i4_subset_cyc o (Or.inr h))⟩, fun h => h.1⟩,
        fun hdfvs => hsw1.toWF hdfvs⟩

/-- **Theorem 3.2 (Separate Successful `StoreMove` Rule)**:
    Explicit standalone preservation and `μ_4 → μ_5` receiver-survival theorem for a valid,
    in-bounds `StoreMove(u, s, y, π)` — explicitly requiring non-null in-heap non-immortal receiver
    `u`, valid field-schema slot `s ∈ TG.strongSlots ru.ty`, valid owning root `hy_root`,
    `(I6)` type-compatibility `StoreTypeCompat`, and `ReceiverMoveAnchor`, and strictly separated
    from the failed/invalid-slot discard rule `theorem_3_2_storeMoveNullOrOOB_discard`. -/
theorem theorem_3_2_successful_storeMove {TG : TypeGraph} {σ : SafeState}
    (hs : StructuralWF TG σ)
    {u : ObjId} {ru : ObjRecord} {s : SlotId} {y : Val} (π : StoreBarrierPolicy)
    (hu : σ.heap u = some ru) (_harc : ru.immortal = false)
    (hslot : s ∈ TG.strongSlots ru.ty)
    (hy_root : ∀ v, y = Val.ptr v → σ.roots v ≥ 1)
    (hty : StoreTypeCompat TG σ u y)
    (hanchor : ReceiverMoveAnchor TG σ u s y) :
    let σ1 := micro1_move σ y
    let zOld := micro2_loadOld σ1 u s
    let σ3 := micro3_overwrite σ1 u s y
    let σ4 := micro4_releaseOld TG σ3 zOld
    let σ' := execStoreMove TG σ u s y π
    (∀ v, y = Val.ptr v → v ∈ σ.liveIds) ∧
    StructuralWF TG σ' ∧
    (SafeState.Reach_heap TG σ3 u ∨ Adj (σ3.G_heap TG) u u) ∧
    u ∈ σ4.liveIds ∧
    u ∈ σ'.liveIds := by
  have hy_live : ∀ v, y = Val.ptr v → v ∈ σ.liveIds := fun v hv =>
    hs.i3_root_closure v (hy_root v hv)
  have hpres := theorem_1_storeMove_preservation hs π hu hslot hy_root hty hanchor
  exact ⟨hy_live, hpres⟩

/-- **Lemma 3.1 Witness (Rooted Object May Have Zero Heap In-Degree)**:
    A freshly allocated object `o` in `initState` is root-reachable with `inDeg = 0` and
    `roots o = 1`, proving that Lemma 3.1 must assert `0 < deg^-_root(o) + deg^-_heap(o)` rather
    than `0 < deg^-_heap(o)`. -/
theorem lemma_3_1_root_zero_heap_inDeg_witness (TG : TypeGraph) (t : TypeId) :
    let σ1 := execAlloc TG initState 0 (by simp [initState]) t
    SafeState.Reach_heap TG σ1 0 ∧
    inDeg (σ1.G_heap TG) 0 = 0 ∧
    σ1.roots 0 = 1 ∧
    0 < σ1.roots 0 + inDeg (σ1.G_heap TG) 0 := by
  intro σ1
  have hreach : SafeState.Reach_heap TG σ1 0 :=
    ⟨by simp [SafeState.G_heap, σ1, execAlloc], 0, by simp [SafeState.rootSupp, σ1, execAlloc, initState], Reach.refl 0⟩
  have hin0 : inDeg (σ1.G_heap TG) 0 = 0 := by
    apply cardIn_eq_zero_iff.mpr
    intro e he _
    obtain ⟨r, hr, hs_slot, hval, _⟩ := SafeState.mem_heapEdges_iff.mp he
    simp only [σ1, execAlloc, initState] at hr
    by_cases h0 : e.src = 0
    · simp only [h0, ite_true, Option.some.injEq] at hr
      subst hr
      simp [hs_slot] at hval
    · simp [h0] at hr
  have hr1 : σ1.roots 0 = 1 := by simp [σ1, execAlloc, initState]
  exact ⟨hreach, hin0, hr1, by omega⟩

end Theorem32ExplicitSplit

/-! ### 2.7.3 Explicit 5-Micro-Step Edge-Case Replays, `DeferGate`, & Standalone `WeakUpgrade` Theorem -/

section EdgeCaseReplaysAndWeakUpgrade

/-- Concrete well-formed self-loop state (`u = 0`, `0 -> 0`, `R(0) = 1`, `rc(0) = 2`, `W = {0}`)
    used to replay self-overwrite aliasing for both `StoreCopy` and `StoreMove`. -/
def a1SelfOverwriteState : SafeState where
  liveIds := [0]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 2, false, fun s => if s = 0 then some (Val.ptr 0) else none, false, true⟩
    else none
  heap_dom := fun o => by by_cases h0 : o = 0 <;> simp [h0]
  roots := fun o => if o = 0 then 1 else 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := [0]
  sNew_nodup := by decide
  sOld := []
  sOld_nodup := by decide
  allocCtr := 0

private theorem a1SelfOverwriteState_edges :
    (a1SelfOverwriteState.G_heap e4NodeTG).edges = [⟨0, 0, 0⟩] := by
  decide

private theorem a1SelfOverwriteState_wf : WF e4NodeTG a1SelfOverwriteState := by
  have hin0 : inDeg (a1SelfOverwriteState.G_heap e4NodeTG) 0 = 1 := by
    unfold inDeg; rw [a1SelfOverwriteState_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1SelfOverwriteState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs : s = 0 <;> simp [e4NodeTG, hs]
      · simp [a1SelfOverwriteState, h0] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1SelfOverwriteState, ite_true, Option.some.injEq] at hr; subst hr
        change 2 = inDeg (a1SelfOverwriteState.G_heap e4NodeTG) 0 + 1; omega
      · simp [a1SelfOverwriteState, h0] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1SelfOverwriteState, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · simp [a1SelfOverwriteState, h0] at hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1SelfOverwriteState, ite_true, Option.some.injEq] at hr; subst hr; decide
      · simp [a1SelfOverwriteState, h0] at hr
    i3_root_closure := fun o ho => by
      by_cases h0 : o = 0
      · subst h0; decide
      · simp [a1SelfOverwriteState, h0] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1SelfOverwriteState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs : s = 0
        · subst hs; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
        · simp [hs] at hval
      · simp [a1SelfOverwriteState, h0] at hr
    i3_weak_closure := fun _ _ h => by simp [a1SelfOverwriteState] at h
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1SelfOverwriteState, ite_true, Option.some.injEq] at hr; subst hr
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · simp [a1SelfOverwriteState, h0] at hr
    i4_disjoint := fun _ ⟨_, h⟩ => by cases h
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h
      · simp only [a1SelfOverwriteState, List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; decide
      · cases h
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1SelfOverwriteState, ite_true, Option.some.injEq] at hr; subst hr
        simp [SafeState.witnesses, a1SelfOverwriteState]
      · simp [a1SelfOverwriteState, h0] at hr
    i5_dfvs := fun v hcyc => by
      have hno : (inducedSubgraph (a1SelfOverwriteState.G_heap e4NodeTG)
          (fun x => ¬ a1SelfOverwriteState.witnesses x)).edges = [] := by decide
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hno] at he; cases he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hno] at he; cases he
    i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
      rw [a1SelfOverwriteState_edges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      simp only [a1SelfOverwriteState, ite_true, Option.some.injEq] at hru; subst hru
      simp [e4NodeTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      rw [a1SelfOverwriteState_edges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      simp only [a1SelfOverwriteState, ite_true, Option.some.injEq] at hru hrv; subst hru; subst hrv
      exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }

/-- **A1.1 Replay 1 (`replay_storeCopy_selfOverwrite_alias`)**:
    Concrete 5-micro-step replay of `StoreCopy(0, 0, ptr 0, π)` when `H(0).slots(0) = ptr 0`
    and `R(0) = 1`: verifies exact intermediate reference counts `rc = 2 → 3 → 3 → 2 → 2` across
    `μ_1 .. μ_5`, survival of `0` across `μ_4` and `μ_5`, and full `WF` preservation for any `π`. -/
theorem replay_storeCopy_selfOverwrite_alias (π : StoreBarrierPolicy) :
    let σ := a1SelfOverwriteState
    let σ1 := micro1_copy σ (Val.ptr 0)
    let zOld := micro2_loadOld σ1 0 0
    let σ3 := micro3_overwrite σ1 0 0 (Val.ptr 0)
    let σ4 := micro4_releaseOld e4NodeTG σ3 zOld
    let σ' := execStoreCopy e4NodeTG σ 0 0 (Val.ptr 0) π
    WF e4NodeTG σ ∧
    (σ.heap 0).map ObjRecord.rc = some 2 ∧
    (σ1.heap 0).map ObjRecord.rc = some 3 ∧
    zOld = some (Val.ptr 0) ∧
    (σ3.heap 0).map ObjRecord.rc = some 3 ∧
    0 ∈ σ4.liveIds ∧
    (σ4.heap 0).map ObjRecord.rc = some 2 ∧
    0 ∈ σ'.liveIds ∧
    (σ'.heap 0).map ObjRecord.rc = some 2 ∧
    WF e4NodeTG σ' := by
  intro σ σ1 zOld σ3 σ4 σ'
  have hwf := a1SelfOverwriteState_wf
  have hty : StoreTypeCompat e4NodeTG σ 0 (Val.ptr 0) := by
    intro ru v rv hru hv hrv
    cases hv
    simp only [σ, a1SelfOverwriteState, ite_true, Option.some.injEq] at hru hrv
    subst hru; subst hrv
    exact ⟨fun hp => by simp [e4NodeTG] at hp,
      fun _ => ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩⟩
  have hsw' : StructuralWF e4NodeTG σ' :=
    (theorem_1_storeCopy_preservation hwf.toStructural π (u := 0) (s := 0) (y := Val.ptr 0)
      rfl (by decide) (fun v hv => by cases hv; decide) hty
      (receiverExternalRootAnchor_of_direct_root (by decide) (by decide))).1
  have hwf' : WF e4NodeTG σ' := by
    apply hsw'.toWF
    have hno : (inducedSubgraph (σ'.G_heap e4NodeTG) (fun x => ¬ σ'.witnesses x)).edges = [] := by
      cases π <;> decide
    intro v hcyc
    cases hcyc with
    | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hno] at he; cases he
    | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hno] at he; cases he
  refine ⟨hwf, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, hwf'⟩
  · cases π <;> decide
  · cases π <;> decide

/-- **A1.1 Replay 2 (`replay_storeMove_selfOverwrite_alias`)**:
    Concrete 5-micro-step replay of `StoreMove(0, 0, ptr 0, π)` when `R(0) = 1` and
    `H(0).slots(0) = ptr 0`: verifies exact intermediate reference counts `rc = 2 → 2 → 2 → 1 → 1`
    and root drop `R(0) = 1 → 0` across `μ_1 .. μ_5`, proving `0` is never prematurely freed in `μ_4`,
    and preserving full `WF` for any `π`. -/
theorem replay_storeMove_selfOverwrite_alias (π : StoreBarrierPolicy) :
    let σ := a1SelfOverwriteState
    let σ1 := micro1_move σ (Val.ptr 0)
    let zOld := micro2_loadOld σ1 0 0
    let σ3 := micro3_overwrite σ1 0 0 (Val.ptr 0)
    let σ4 := micro4_releaseOld e4NodeTG σ3 zOld
    let σ' := execStoreMove e4NodeTG σ 0 0 (Val.ptr 0) π
    WF e4NodeTG σ ∧
    σ.roots 0 = 1 ∧
    (σ.heap 0).map ObjRecord.rc = some 2 ∧
    σ1.roots 0 = 0 ∧
    (σ1.heap 0).map ObjRecord.rc = some 2 ∧
    zOld = some (Val.ptr 0) ∧
    (σ3.heap 0).map ObjRecord.rc = some 2 ∧
    0 ∈ σ4.liveIds ∧
    (σ4.heap 0).map ObjRecord.rc = some 1 ∧
    0 ∈ σ'.liveIds ∧
    (σ'.heap 0).map ObjRecord.rc = some 1 ∧
    σ'.roots 0 = 0 ∧
    WF e4NodeTG σ' := by
  intro σ σ1 zOld σ3 σ4 σ'
  have hwf := a1SelfOverwriteState_wf
  have hty : StoreTypeCompat e4NodeTG σ 0 (Val.ptr 0) := by
    intro ru v rv hru hv hrv
    cases hv
    simp only [σ, a1SelfOverwriteState, ite_true, Option.some.injEq] at hru hrv
    subst hru; subst hrv
    exact ⟨fun hp => by simp [e4NodeTG] at hp,
      fun _ => ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩⟩
  have hsw' : StructuralWF e4NodeTG σ' :=
    (theorem_1_storeMove_preservation hwf.toStructural π (u := 0) (s := 0) (y := Val.ptr 0)
      rfl (by decide) (fun v hv => by cases hv; decide) hty
      (receiverMoveAnchor_of_self_move rfl (by decide))).1
  have hwf' : WF e4NodeTG σ' := by
    apply hsw'.toWF
    have hno : (inducedSubgraph (σ'.G_heap e4NodeTG) (fun x => ¬ σ'.witnesses x)).edges = [] := by
      cases π <;> decide
    intro v hcyc
    cases hcyc with
    | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hno] at he; cases he
    | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hno] at he; cases he
  refine ⟨hwf, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, hwf'⟩
  · cases π <;> decide
  · cases π <;> decide
  · cases π <;> decide

/-- Concrete well-formed 2-cycle state (`0 -> 1 -> 0`, `R(0) = 1`, `R(1) = 0`, `rc(0) = 2`,
    `rc(1) = 1`, `W = {1}` so `0` is NOT yet witnessed) for self-move overwriting `z = 1 ≠ 0`. -/
def a1LastRootSelfMoveState : SafeState where
  liveIds := [0, 1]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 2, false, fun s => if s = 0 then some (Val.ptr 1) else none, false, false⟩
    else if o = 1 then some ⟨0, 1, false, fun s => if s = 0 then some (Val.ptr 0) else none, false, true⟩
    else none
  heap_dom := fun o => by
    by_cases h0 : o = 0
    · subst h0; simp
    · by_cases h1 : o = 1
      · subst h1; simp
      · simp [h0, h1]
  roots := fun o => if o = 0 then 1 else 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := [1]
  sNew_nodup := by decide
  sOld := []
  sOld_nodup := by decide
  allocCtr := 0

private theorem a1LastRootSelfMoveState_edges :
    (a1LastRootSelfMoveState.G_heap e4NodeTG).edges = [⟨0, 0, 1⟩, ⟨1, 0, 0⟩] := by
  decide

private theorem a1LastRootSelfMoveState_wf : WF e4NodeTG a1LastRootSelfMoveState := by
  have hin0 : inDeg (a1LastRootSelfMoveState.G_heap e4NodeTG) 0 = 1 := by
    unfold inDeg; rw [a1LastRootSelfMoveState_edges]; decide
  have hin1 : inDeg (a1LastRootSelfMoveState.G_heap e4NodeTG) 1 = 1 := by
    unfold inDeg; rw [a1LastRootSelfMoveState_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1LastRootSelfMoveState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs : s = 0 <;> simp [e4NodeTG, hs]
      · by_cases h1 : o = 1
        · subst h1; simp only [a1LastRootSelfMoveState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; by_cases hs : s = 0 <;> simp [e4NodeTG, hs]
        · simp [a1LastRootSelfMoveState, h0, h1] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1LastRootSelfMoveState, ite_true, Option.some.injEq] at hr; subst hr
        change 2 = inDeg (a1LastRootSelfMoveState.G_heap e4NodeTG) 0 + 1; omega
      · by_cases h1 : o = 1
        · subst h1; simp only [a1LastRootSelfMoveState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; change 1 = inDeg (a1LastRootSelfMoveState.G_heap e4NodeTG) 1 + 0; omega
        · simp [a1LastRootSelfMoveState, h0, h1] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1LastRootSelfMoveState, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · by_cases h1 : o = 1
        · subst h1; simp only [a1LastRootSelfMoveState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; cases himm
        · simp [a1LastRootSelfMoveState, h0, h1] at hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1LastRootSelfMoveState, ite_true, Option.some.injEq] at hr; subst hr; decide
      · by_cases h1 : o = 1
        · subst h1; simp only [a1LastRootSelfMoveState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; decide
        · simp [a1LastRootSelfMoveState, h0, h1] at hr
    i3_root_closure := fun o ho => by
      by_cases h0 : o = 0
      · subst h0; decide
      · simp [a1LastRootSelfMoveState, h0] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1LastRootSelfMoveState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs : s = 0
        · subst hs; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
        · simp [hs] at hval
      · by_cases h1 : o = 1
        · subst h1; simp only [a1LastRootSelfMoveState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr
          by_cases hs : s = 0
          · subst hs; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · simp [hs] at hval
        · simp [a1LastRootSelfMoveState, h0, h1] at hr
    i3_weak_closure := fun _ _ h => by simp [a1LastRootSelfMoveState] at h
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1LastRootSelfMoveState, ite_true, Option.some.injEq] at hr; subst hr
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · by_cases h1 : o = 1
        · subst h1; simp only [a1LastRootSelfMoveState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
        · simp [a1LastRootSelfMoveState, h0, h1] at hr
    i4_disjoint := fun _ ⟨_, h⟩ => by cases h
    i4_subset_cyc := fun o hw => by
      rcases hw with h | h
      · simp only [a1LastRootSelfMoveState, List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; decide
      · cases h
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1LastRootSelfMoveState, ite_true, Option.some.injEq] at hr; subst hr
        simp [SafeState.witnesses, a1LastRootSelfMoveState]
      · by_cases h1 : o = 1
        · subst h1; simp only [a1LastRootSelfMoveState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; simp [SafeState.witnesses, a1LastRootSelfMoveState]
        · simp [a1LastRootSelfMoveState, h0, h1] at hr
    i5_dfvs := fun v hcyc => by
      have hno : (inducedSubgraph (a1LastRootSelfMoveState.G_heap e4NodeTG)
          (fun x => ¬ a1LastRootSelfMoveState.witnesses x)).edges = [] := by decide
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hno] at he; cases he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hno] at he; cases he
    i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
      rw [a1LastRootSelfMoveState_edges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp only [a1LastRootSelfMoveState, ite_true, Option.some.injEq] at hru; subst hru
        simp [e4NodeTG] at hprim
      · simp only [a1LastRootSelfMoveState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru
        simp [e4NodeTG] at hprim
    i6_type_graph := fun e he ru rv hru hrv _ => by
      rw [a1LastRootSelfMoveState_edges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp only [a1LastRootSelfMoveState, ite_true, Option.some.injEq] at hru; subst hru
        simp only [a1LastRootSelfMoveState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hrv; subst hrv
        exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
      · simp only [a1LastRootSelfMoveState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hru; subst hru
        simp only [a1LastRootSelfMoveState, ite_true, Option.some.injEq] at hrv; subst hrv
        exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
  }

/-- **A1.1 Replay 3 (`replay_storeMove_lastExternalRoot_selfMove`)**:
    Concrete 5-micro-step replay of `StoreMove(0, 0, ptr 0, .barrier)` overwriting `z = 1 ≠ 0`
    when `R(0) = 1`: the last external root of `0` is consumed in `μ_1` (`R'(0) = 0`), yet the new
    self-edge `(0, 0, 0)` installed in `μ_3` anchors `0` across `μ_4`'s `CascadeRelease([1])`
    (which frees `1` and decrements `0` from `rc = 2` to `1`), `0` is newly witnessed in `μ_5`,
    and full `WF` is preserved. -/
theorem replay_storeMove_lastExternalRoot_selfMove :
    let σ := a1LastRootSelfMoveState
    let σ1 := micro1_move σ (Val.ptr 0)
    let zOld := micro2_loadOld σ1 0 0
    let σ3 := micro3_overwrite σ1 0 0 (Val.ptr 0)
    let σ4 := micro4_releaseOld e4NodeTG σ3 zOld
    let σ' := execStoreMove e4NodeTG σ 0 0 (Val.ptr 0) .barrier
    WF e4NodeTG σ ∧
    σ.roots 0 = 1 ∧
    σ1.roots 0 = 0 ∧
    zOld = some (Val.ptr 1) ∧
    Adj (σ3.G_heap e4NodeTG) 0 0 ∧
    1 ∉ σ4.liveIds ∧
    0 ∈ σ4.liveIds ∧
    (σ4.heap 0).map ObjRecord.rc = some 1 ∧
    σ4.sNew = [] ∧
    0 ∈ σ'.liveIds ∧
    1 ∉ σ'.liveIds ∧
    σ'.sNew = [0] ∧
    σ'.witnesses 0 ∧
    WF e4NodeTG σ' := by
  intro σ σ1 zOld σ3 σ4 σ'
  have hwf := a1LastRootSelfMoveState_wf
  have hty : StoreTypeCompat e4NodeTG σ 0 (Val.ptr 0) := by
    intro ru v rv hru hv hrv
    cases hv
    simp only [σ, a1LastRootSelfMoveState, ite_true, Option.some.injEq] at hru hrv
    subst hru; subst hrv
    exact ⟨fun hp => by simp [e4NodeTG] at hp,
      fun _ => ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩⟩
  have hwf' : WF e4NodeTG σ' :=
    (storeMove_barrier_preserves_wf hwf (u := 0) (s := 0) (y := Val.ptr 0)
      rfl (by decide) (fun v hv => by cases hv; decide) hty
      (receiverMoveAnchor_of_self_move rfl (by decide))
      (fun _ _ => by decide)).1
  have hadj3 : Adj (σ3.G_heap e4NodeTG) 0 0 :=
    ⟨⟨0, 0, 0⟩, by decide, rfl, rfl⟩
  refine ⟨hwf, by decide, by decide, by decide, hadj3, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, Or.inl (by decide), hwf'⟩

/-- Concrete well-formed 2-object state (`0` and `v = 1` rooted with null slots, `R(1) = 1`, `W = ∅`)
    used to replay `execStoreMoveNullOrOOB` discarding the last root of `v = 1`. -/
def a1NullOrOOBState : SafeState where
  liveIds := [0, 1]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 1, false, fun s => if s = 0 then some Val.null else none, false, false⟩
    else if o = 1 then some ⟨0, 1, false, fun s => if s = 0 then some Val.null else none, false, false⟩
    else none
  heap_dom := fun o => by
    by_cases h0 : o = 0
    · subst h0; simp
    · by_cases h1 : o = 1
      · subst h1; simp
      · simp [h0, h1]
  roots := fun o => if o = 0 ∨ o = 1 then 1 else 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := []
  sNew_nodup := by decide
  sOld := []
  sOld_nodup := by decide
  allocCtr := 0

private theorem a1NullOrOOBState_edges :
    (a1NullOrOOBState.G_heap e4NodeTG).edges = [] := by
  decide

private theorem a1NullOrOOBState_wf : WF e4NodeTG a1NullOrOOBState := by
  have hin0 : inDeg (a1NullOrOOBState.G_heap e4NodeTG) 0 = 0 := by
    unfold inDeg; rw [a1NullOrOOBState_edges]; decide
  have hin1 : inDeg (a1NullOrOOBState.G_heap e4NodeTG) 1 = 0 := by
    unfold inDeg; rw [a1NullOrOOBState_edges]; decide
  exact {
    slots_dom := fun o r hr s => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1NullOrOOBState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs : s = 0 <;> simp [e4NodeTG, hs]
      · by_cases h1 : o = 1
        · subst h1; simp only [a1NullOrOOBState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; by_cases hs : s = 0 <;> simp [e4NodeTG, hs]
        · simp [a1NullOrOOBState, h0, h1] at hr
    i1_arc_accounting := fun o r hr _ => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1NullOrOOBState, ite_true, Option.some.injEq] at hr; subst hr
        change 1 = inDeg (a1NullOrOOBState.G_heap e4NodeTG) 0 + 1; omega
      · by_cases h1 : o = 1
        · subst h1; simp only [a1NullOrOOBState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; change 1 = inDeg (a1NullOrOOBState.G_heap e4NodeTG) 1 + 1; omega
        · simp [a1NullOrOOBState, h0, h1] at hr
    i1_immortal := fun o r hr himm => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1NullOrOOBState, ite_true, Option.some.injEq] at hr; subst hr; cases himm
      · by_cases h1 : o = 1
        · subst h1; simp only [a1NullOrOOBState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; cases himm
        · simp [a1NullOrOOBState, h0, h1] at hr
    i2_live_pos := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1NullOrOOBState, ite_true, Option.some.injEq] at hr; subst hr; decide
      · by_cases h1 : o = 1
        · subst h1; simp only [a1NullOrOOBState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; decide
        · simp [a1NullOrOOBState, h0, h1] at hr
    i3_root_closure := fun o ho => by
      by_cases h01 : o = 0 ∨ o = 1
      · rcases h01 with rfl | rfl <;> decide
      · simp [a1NullOrOOBState, h01] at ho
    i3_heap_closure := fun o r s v hr _ hval => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1NullOrOOBState, ite_true, Option.some.injEq] at hr; subst hr
        by_cases hs : s = 0 <;> simp [hs] at hval
      · by_cases h1 : o = 1
        · subst h1; simp only [a1NullOrOOBState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; by_cases hs : s = 0 <;> simp [hs] at hval
        · simp [a1NullOrOOBState, h0, h1] at hr
    i3_weak_closure := fun _ _ h => by simp [a1NullOrOOBState] at h
    i3_weak_unique := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1NullOrOOBState, ite_true, Option.some.injEq] at hr; subst hr
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
      · by_cases h1 : o = 1
        · subst h1; simp only [a1NullOrOOBState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
        · simp [a1NullOrOOBState, h0, h1] at hr
    i4_disjoint := fun _ ⟨h, _⟩ => by cases h
    i4_subset_cyc := fun _ hw => by rcases hw with h | h <;> cases h
    i4_header_bit := fun o r hr => by
      by_cases h0 : o = 0
      · subst h0; simp only [a1NullOrOOBState, ite_true, Option.some.injEq] at hr; subst hr
        simp [SafeState.witnesses, a1NullOrOOBState]
      · by_cases h1 : o = 1
        · subst h1; simp only [a1NullOrOOBState, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
          subst hr; simp [SafeState.witnesses, a1NullOrOOBState]
        · simp [a1NullOrOOBState, h0, h1] at hr
    i5_dfvs := fun v hcyc => by
      have hno : (inducedSubgraph (a1NullOrOOBState.G_heap e4NodeTG)
          (fun x => ¬ a1NullOrOOBState.witnesses x)).edges = [] := by decide
      cases hcyc with
      | single hadj => obtain ⟨e, he, _, _⟩ := hadj; rw [hno] at he; cases he
      | step hadj _ => obtain ⟨e, he, _, _⟩ := hadj; rw [hno] at he; cases he
    i6_prim_leaf_closure := fun e he => by rw [a1NullOrOOBState_edges] at he; cases he
    i6_type_graph := fun e he => by rw [a1NullOrOOBState_edges] at he; cases he
  }

/-- **A1.1 Replay 4 (`replay_storeMove_nullOrOOB_lastRoot`)**:
    Concrete replay of `execStoreMoveNullOrOOB` on `y = ptr 1` with `R(1) = 1`: consumes the root
    (`R'(1) = 0`), frees `1` (`1 ∉ liveIds'`), performs zero heap slot mutations on surviving
    objects, inserts zero witnesses (`sNew' = [] ∧ sOld' = []`), and preserves full `WF`. -/
theorem replay_storeMove_nullOrOOB_lastRoot :
    let σ := a1NullOrOOBState
    let σ' := execStoreMoveNullOrOOB e4NodeTG σ (Val.ptr 1)
    WF e4NodeTG σ ∧
    σ.roots 1 = 1 ∧
    1 ∈ σ.liveIds ∧
    σ'.roots 1 = 0 ∧
    1 ∉ σ'.liveIds ∧
    0 ∈ σ'.liveIds ∧
    (∀ o, o ∈ σ'.liveIds → ∀ r', σ'.heap o = some r' →
      ∃ r, σ.heap o = some r ∧ r'.slots = r.slots) ∧
    σ'.sNew = [] ∧
    σ'.sOld = [] ∧
    WF e4NodeTG σ' := by
  intro σ σ'
  have hwf := a1NullOrOOBState_wf
  have hdisc := theorem_3_2_storeMoveNullOrOOB_discard hwf.toStructural (y := Val.ptr 1)
    (fun v hv => by cases hv; decide)
  refine ⟨hwf, by decide, by decide, by decide, by decide, by decide, ?_, by decide, by decide,
    hdisc.2.2.2.2.2.2 hwf.i5_dfvs⟩
  intro o ho r' hr'
  obtain ⟨r, hr, _, _, hsl⟩ := hdisc.2.2.2.1 o ho r' hr'
  exact ⟨r, hr, hsl⟩

/-- **A1.1 Standalone `WeakUpgrade` Theorem (`theorem_1_weakUpgrade_preservation`)**:
    Complete case-by-case preservation theorem for `execWeakUpgrade σ cb` under `WF TG σ`:
    1. `σ.weakCB cb = none` → state is unchanged (`σ' = σ`) and `WF TG σ'`;
    2. `σ.weakCB cb = some ⟨none, cnt⟩` → state is unchanged (`σ' = σ`) and `WF TG σ'`;
    3. `σ.weakCB cb = some ⟨some o, cnt⟩` → target `o` is ARC-managed (`σ.isArc o = true`),
       `rc` increments by `+1`, `roots` increments by `+1` at `o` (unchanged elsewhere),
       zero witness insertion (`sNew' = sNew ∧ sOld' = sOld`), and full `WF TG σ'` is preserved. -/
theorem theorem_1_weakUpgrade_preservation {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) (cb : WeakId) :
    let σ' := execWeakUpgrade σ cb
    WF TG σ' ∧
    σ'.sNew = σ.sNew ∧
    σ'.sOld = σ.sOld ∧
    (σ.weakCB cb = none → σ' = σ) ∧
    (∀ cnt, σ.weakCB cb = some ⟨none, cnt⟩ → σ' = σ) ∧
    (∀ o cnt, σ.weakCB cb = some ⟨some o, cnt⟩ →
      σ.isArc o = true ∧
      (∃ r r', σ.heap o = some r ∧ σ'.heap o = some r' ∧ r'.rc = r.rc + 1) ∧
      σ'.roots o = σ.roots o + 1 ∧
      (∀ x, x ≠ o → σ'.roots x = σ.roots x)) := by
  intro σ'
  cases hcb : σ.weakCB cb with
  | none =>
    have hEq : σ' = σ := by simp [σ', execWeakUpgrade, hcb]
    rw [hEq]
    refine ⟨hwf, rfl, rfl, fun _ => rfl, (fun _ h => by cases h),
      (fun _ _ h => by cases h)⟩
  | some wr =>
    cases wr with
    | mk tar cnt =>
      cases tar with
      | none =>
        have hEq : σ' = σ := by simp [σ', execWeakUpgrade, hcb]
        rw [hEq]
        refine ⟨hwf, rfl, rfl, (fun h => by cases h), fun _ _ => rfl,
          (fun _ _ h => by cases h)⟩
      | some o =>
        have hEq : σ' = execAddRoot σ o := by simp [σ', execWeakUpgrade, hcb]
        have ho_arc : σ.isArc o = true := (hwf.i3_weak_closure cb ⟨some o, cnt⟩ hcb).2 o rfl
        have ho_live : o ∈ σ.liveIds := SafeState.isArc_mem_liveIds ho_arc
        have hsome : (σ.heap o).isSome := (σ.heap_dom o).mpr ho_live
        cases hro : σ.heap o with
        | none => simp [hro] at hsome
        | some ro =>
          have himm : ro.immortal = false := by
            unfold SafeState.isArc at ho_arc; rw [hro] at ho_arc
            cases h : ro.immortal <;> simp [h] at ho_arc ⊢
          have hsw' : StructuralWF TG σ' := by
            rw [hEq]; exact addRoot_preserves_structural hwf.toStructural ho_live
          have hE : ∀ e, e ∈ (σ'.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
            intro e
            rw [hEq]
            unfold execAddRoot
            rw [hro]
            simp only [himm, Bool.false_eq_true, ite_false]
            exact SafeState.setRc_G_heap_edges TG (σ.incRoot o) o (ro.rc + 1) e
          have hsNew' : σ'.sNew = σ.sNew := by
            rw [hEq]; unfold execAddRoot; rw [hro]
            simp [himm, SafeState.setRc, SafeState.updateObj, SafeState.incRoot]
          have hsOld' : σ'.sOld = σ.sOld := by
            rw [hEq]; unfold execAddRoot; rw [hro]
            simp [himm, SafeState.setRc, SafeState.updateObj, SafeState.incRoot]
          have hwf' : WF TG σ' := by
            apply hsw'.toWF
            intro v hcyc
            have hsub : ∀ e ∈ (inducedSubgraph (σ'.G_heap TG) (fun x => ¬ σ'.witnesses x)).edges,
                e ∈ (inducedSubgraph (σ.G_heap TG) (fun x => ¬ σ.witnesses x)).edges := by
              intro e he
              obtain ⟨he', hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
              refine mem_inducedSubgraph_edges.mpr ⟨(hE e).mp he', ?_, ?_⟩
              · simpa [SafeState.witnesses, hsNew', hsOld'] using hns
              · simpa [SafeState.witnesses, hsNew', hsOld'] using hnd
            exact hwf.i5_dfvs v (hcyc.mono hsub)
          refine ⟨hwf', hsNew', hsOld',
            (fun h => by cases h),
            (fun _ h => by cases h),
            fun o' cnt' h => ?_⟩
          cases h
          refine ⟨ho_arc, ⟨ro, { ro with rc := ro.rc + 1 }, hro, ?_, rfl⟩, ?_, ?_⟩
          · rw [hEq]; unfold execAddRoot; rw [hro]
            simp [himm, SafeState.setRc, SafeState.updateObj, SafeState.incRoot, hro]
          · rw [hEq]; unfold execAddRoot; rw [hro]
            simp [himm, SafeState.setRc, SafeState.updateObj, SafeState.incRoot, hro]
          · intro x hxo
            rw [hEq]; unfold execAddRoot; rw [hro]
            simp [himm, SafeState.setRc, SafeState.updateObj, SafeState.incRoot, hxo]

/-- **A1.1 Replay 5 (`replay_deferGate_mu4_before_mu5`)**:
    Concrete `DeferGate` sequence modeling Rule A1 deferral across a store macro-step:
    `enterMacro` (`depth = 1`) → `requestGc .minor` (blocked, `.minor` latched) →
    `requestGc .major` (blocked, `.major` dominates `.minor`, `canFlush = false` mid-store) →
    outermost `exitMacro` after `μ_5` flushes `.major` and restores `canFlush = true`. -/
theorem replay_deferGate_mu4_before_mu5 :
    let g0 : DeferGate := ⟨0, 0, false, .none⟩
    let g1 := g0.enterMacro
    let r2 := g1.requestGc .minor
    let r3 := r2.1.requestGc .major
    let r4 := r3.1.exitMacro
    g0.canFlush = true ∧
    g1.gcDeferDepth = 1 ∧
    g1.canFlush = false ∧
    r2.2 = .none ∧
    r2.1.pending = .minor ∧
    r2.1.canFlush = false ∧
    r3.2 = .none ∧
    r3.1.pending = .major ∧
    r3.1.canFlush = false ∧
    r4.2 = .major ∧
    r4.1.pending = .none ∧
    r4.1.gcDeferDepth = 0 ∧
    r4.1.canFlush = true := by
  decide

end EdgeCaseReplaysAndWeakUpgrade

end MutatorTransitions

end SSCC
