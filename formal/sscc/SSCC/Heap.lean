/-!
# SSCC.Heap — Basic Domains, Directed Multigraphs, Type Graph `G_T`, and Safe-Point States

Mechanizes `formal/sscc/SPEC.md` §1 (and ADR 0015 §5.1 single-inheritance subtype edges in `G_T`
plus universal vertex `v_top` simulation). Designed as the foundational module imported by
`CycleCoverage.lean`, `Compression.lean`, and all Phase 5C operational-semantics modules
(`ReferenceCounting`, `BarrierElimination`, `Collector`, `Soundness`, `Completeness`,
`Termination`).

Kernel-verified using only standard Lean 4 core logic (no holes or extra assumptions).
-/

namespace SSCC

/-! ## 1.1 Basic Identifier Domains and Slot Values -/

abbrev ObjId := Nat
abbrev SlotId := Nat
abbrev TypeId := Nat
abbrev SccId := Nat
abbrev WeakId := Nat

/-- Distinguished universal SCC identifier (`SCC_ID_UNIVERSAL = 0`). -/
def SCC_ID_UNIVERSAL : SccId := 0

/-- Heap slot value (`SPEC.md` §1.1). -/
inductive Val where
  | null : Val
  | ptr (o : ObjId) : Val
  | scalar : Val
  deriving DecidableEq, Repr

def Val.target? : Val → Option ObjId
  | .ptr o => some o
  | _ => none

/-! ## 1.2 Finite Slot-Indexed Directed Multigraphs -/

/-- A slot-indexed directed edge `(src, slot, dst)` permitting parallel edges and self-loops. -/
structure Edge (α ι : Type) where
  src : α
  slot : ι
  dst : α
  deriving DecidableEq, Repr

/-- A finite directed multigraph `G = (V, E)` with duplicate-free vertex and edge lists
    and endpoint validity. -/
structure MultiGraph (α ι : Type) [DecidableEq α] [DecidableEq ι] where
  verts : List α
  edges : List (Edge α ι)
  verts_nodup : verts.Nodup
  edges_nodup : edges.Nodup
  edges_valid : ∀ e ∈ edges, e.src ∈ verts ∧ e.dst ∈ verts

section ListCardinality

variable {α : Type}

/-- Cardinality of a decidable predicate restricted to a duplicate-free list `V`. -/
def cardIn (V : List α) (P : α → Prop) [DecidablePred P] : Nat :=
  (V.filter (fun v => decide (P v))).length

theorem cardIn_le_length (V : List α) (P : α → Prop) [DecidablePred P] :
    cardIn V P ≤ V.length := by
  unfold cardIn
  exact List.length_filter_le _ _

theorem cardIn_mono {V : List α} {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ x ∈ V, P x → Q x) : cardIn V P ≤ cardIn V Q := by
  induction V with
  | nil => simp [cardIn]
  | cons a t ih =>
    simp only [cardIn, List.filter_cons]
    have ht : ∀ x ∈ t, P x → Q x := fun x hx => h x (List.mem_cons_of_mem a hx)
    have hrec := ih ht
    unfold cardIn at hrec
    by_cases hp : P a
    · have hq : Q a := h a (List.mem_cons_self ..) hp
      simp [hp, hq]
      omega
    · by_cases hq : Q a
      · simp [hp, hq]
        omega
      · simp [hp, hq]
        exact hrec

theorem cardIn_congr {V : List α} {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ x ∈ V, P x ↔ Q x) : cardIn V P = cardIn V Q :=
  Nat.le_antisymm
    (cardIn_mono (fun x hx hp => (h x hx).mp hp))
    (cardIn_mono (fun x hx hq => (h x hx).mpr hq))

theorem cardIn_empty (V : List α) : cardIn V (fun _ => False) = 0 := by
  induction V with
  | nil => simp [cardIn]
  | cons a t ih =>
    simp [cardIn] at ih ⊢

theorem cardIn_add_compl (V : List α) (P : α → Prop) [DecidablePred P] :
    cardIn V P + cardIn V (fun x => ¬ P x) = V.length := by
  induction V with
  | nil => simp [cardIn]
  | cons a t ih =>
    unfold cardIn at ih ⊢
    dsimp only at ih ⊢
    simp only [List.filter_cons, List.length_cons]
    by_cases hp : P a
    · have h1 : decide (P a) = true := decide_eq_true_eq.mpr hp
      have h2 : decide (¬ P a) = false := decide_eq_false_iff_not.mpr (fun h => h hp)
      rw [h1, h2]
      simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons]
      omega
    · have h1 : decide (P a) = false := decide_eq_false_iff_not.mpr hp
      have h2 : decide (¬ P a) = true := decide_eq_true_eq.mpr hp
      rw [h1, h2]
      simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons]
      omega

theorem cardIn_union_disjoint {V : List α} {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q]
    (hdisj : ∀ x ∈ V, ¬ (P x ∧ Q x)) :
    cardIn V (fun x => P x ∨ Q x) = cardIn V P + cardIn V Q := by
  induction V with
  | nil => simp [cardIn]
  | cons a t ih =>
    have ht : ∀ x ∈ t, ¬ (P x ∧ Q x) := fun x hx => hdisj x (List.mem_cons_of_mem a hx)
    have hrec := ih ht
    unfold cardIn at hrec ⊢
    dsimp only at hrec ⊢
    simp only [List.filter_cons]
    by_cases hp : P a
    · have hq : ¬ Q a := fun hq => hdisj a (List.mem_cons_self ..) ⟨hp, hq⟩
      have h1 : decide (P a ∨ Q a) = true := decide_eq_true_eq.mpr (Or.inl hp)
      have h2 : decide (P a) = true := decide_eq_true_eq.mpr hp
      have h3 : decide (Q a) = false := decide_eq_false_iff_not.mpr hq
      rw [h1, h2, h3]
      simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons]
      omega
    · by_cases hq : Q a
      · have h1 : decide (P a ∨ Q a) = true := decide_eq_true_eq.mpr (Or.inr hq)
        have h2 : decide (P a) = false := decide_eq_false_iff_not.mpr hp
        have h3 : decide (Q a) = true := decide_eq_true_eq.mpr hq
        rw [h1, h2, h3]
        simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons]
        omega
      · have h1 : decide (P a ∨ Q a) = false :=
          decide_eq_false_iff_not.mpr (fun h => h.elim hp hq)
        have h2 : decide (P a) = false := decide_eq_false_iff_not.mpr hp
        have h3 : decide (Q a) = false := decide_eq_false_iff_not.mpr hq
        rw [h1, h2, h3]
        simp only [Bool.false_eq_true, ite_false]
        exact hrec

theorem cardIn_pos_iff {V : List α} {P : α → Prop} [DecidablePred P] :
    0 < cardIn V P ↔ ∃ x ∈ V, P x := by
  induction V with
  | nil => simp [cardIn]
  | cons a t ih =>
    simp only [cardIn, List.filter_cons] at ih ⊢
    by_cases hp : P a
    · simp only [decide_eq_true_eq.mpr hp]
      exact ⟨fun _ => ⟨a, List.mem_cons_self .., hp⟩, fun _ => Nat.succ_pos _⟩
    · simp only [decide_eq_false_iff_not.mpr hp]
      constructor
      · intro h
        obtain ⟨x, hx, hpx⟩ := ih.mp h
        exact ⟨x, List.mem_cons_of_mem a hx, hpx⟩
      · rintro ⟨x, hx, hpx⟩
        cases List.mem_cons.mp hx with
        | inl heq => subst heq; exact absurd hpx hp
        | inr hxt => exact ih.mpr ⟨x, hxt, hpx⟩

theorem cardIn_eq_zero_iff {V : List α} {P : α → Prop} [DecidablePred P] :
    cardIn V P = 0 ↔ ∀ x ∈ V, ¬ P x := by
  constructor
  · intro h0 x hx hpx
    have hpos : 0 < cardIn V P := cardIn_pos_iff.mpr ⟨x, hx, hpx⟩
    omega
  · intro hall
    exact Classical.byContradiction fun hne => by
      have hpos : 0 < cardIn V P := Nat.pos_of_ne_zero hne
      obtain ⟨x, hx, hpx⟩ := cardIn_pos_iff.mp hpos
      exact hall x hx hpx

theorem cardIn_singleton [DecidableEq α] {V : List α} (hnd : V.Nodup) {a : α} (ha : a ∈ V) :
    cardIn V (fun x => x = a) = 1 := by
  induction V with
  | nil => cases ha
  | cons b t ih =>
    rw [List.nodup_cons] at hnd
    unfold cardIn
    simp only [List.filter_cons]
    cases List.mem_cons.mp ha with
    | inl heq =>
      subst heq
      have h0 : cardIn t (fun x => x = a) = 0 :=
        cardIn_eq_zero_iff.mpr (fun x hx hxa => hnd.1 (hxa ▸ hx))
      unfold cardIn at h0
      dsimp only at h0 ⊢
      simp only [decide_true, ite_true, List.length_cons]
      omega
    | inr hat =>
      have hne : b ≠ a := fun hba => hnd.1 (hba ▸ hat)
      have hdec : decide (b = a) = false := decide_eq_false_iff_not.mpr hne
      rw [hdec]
      simp only [Bool.false_eq_true, ite_false]
      exact ih hnd.2 hat

theorem cardIn_ge_two_of_disjoint_hits {V : List α} {P₁ P₂ W : α → Prop}
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred W]
    (hdisj : ∀ x ∈ V, ¬ (P₁ x ∧ P₂ x))
    (h1 : ∃ x ∈ V, P₁ x ∧ W x)
    (h2 : ∃ y ∈ V, P₂ y ∧ W y) :
    2 ≤ cardIn V W := by
  have h1pos : 1 ≤ cardIn V (fun x => P₁ x ∧ W x) := cardIn_pos_iff.mpr h1
  have h2pos : 1 ≤ cardIn V (fun x => P₂ x ∧ W x) := cardIn_pos_iff.mpr h2
  have hunion :
      cardIn V (fun x => (P₁ x ∧ W x) ∨ (P₂ x ∧ W x)) =
        cardIn V (fun x => P₁ x ∧ W x) + cardIn V (fun x => P₂ x ∧ W x) :=
    cardIn_union_disjoint (fun x hx ⟨h1x, h2x⟩ => hdisj x hx ⟨h1x.1, h2x.1⟩)
  have hle : cardIn V (fun x => (P₁ x ∧ W x) ∨ (P₂ x ∧ W x)) ≤ cardIn V W :=
    cardIn_mono (fun _ _ h => h.elim (fun h1x => h1x.2) (fun h2x => h2x.2))
  omega

theorem list_nodup_filter {V : List α} (hnd : V.Nodup) (p : α → Bool) :
    (V.filter p).Nodup := by
  induction V with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ite_false]
      exact ih hnd.2
    · simp only [ite_true]
      rw [List.nodup_cons]
      exact ⟨fun hmem => hnd.1 (List.mem_filter.mp hmem).1, ih hnd.2⟩

end ListCardinality

section GraphTheory

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- Cardinality of a vertex subset `W` inside `G.verts`. -/
def card (G : MultiGraph α ι) (W : α → Prop) [DecidablePred W] : Nat :=
  cardIn G.verts W

/-- In-degree of `o` restricted to incoming edges originating in `X` (`deg^-_X(o)`). -/
def inDegIn (G : MultiGraph α ι) (X : α → Prop) [DecidablePred X] (o : α) : Nat :=
  (G.edges.filter (fun e => decide (X e.src ∧ e.dst = o))).length

/-- Total in-degree of `o` in `G` (`deg^-_G(o)`). -/
def inDeg (G : MultiGraph α ι) (o : α) : Nat :=
  (G.edges.filter (fun e => decide (e.dst = o))).length

/-- Total out-degree of `o` in `G` (`deg^+_G(o)`). -/
def outDeg (G : MultiGraph α ι) (o : α) : Nat :=
  (G.edges.filter (fun e => decide (e.src = o))).length

theorem inDeg_eq_inDegIn_all (G : MultiGraph α ι) (o : α) :
    inDeg G o = inDegIn G (fun v => v ∈ G.verts) o := by
  unfold inDeg inDegIn
  exact cardIn_congr (V := G.edges) (fun e he => by
    have hv := (G.edges_valid e he).1
    simp [hv])

theorem inDeg_split (G : MultiGraph α ι) (X : α → Prop) [DecidablePred X] (o : α) :
    inDeg G o = inDegIn G X o + inDegIn G (fun v => ¬ X v) o := by
  have h1 :
      cardIn G.edges (fun e => e.dst = o) =
        cardIn G.edges (fun e => (X e.src ∧ e.dst = o) ∨ (¬ X e.src ∧ e.dst = o)) := by
    apply cardIn_congr
    intro e _
    by_cases hx : X e.src <;> simp [hx]
  have h2 :=
    cardIn_union_disjoint (V := G.edges)
      (P := fun e => X e.src ∧ e.dst = o)
      (Q := fun e => ¬ X e.src ∧ e.dst = o)
      (fun e _ ⟨h1, h2⟩ => h2.1 h1.1)
  have h3 := h1.trans h2
  exact h3

theorem inDeg_pos_iff (G : MultiGraph α ι) (o : α) :
    0 < inDeg G o ↔ ∃ e ∈ G.edges, e.dst = o :=
  cardIn_pos_iff (V := G.edges) (P := fun e => e.dst = o)

theorem outDeg_pos_iff (G : MultiGraph α ι) (o : α) :
    0 < outDeg G o ↔ ∃ e ∈ G.edges, e.src = o :=
  cardIn_pos_iff (V := G.edges) (P := fun e => e.src = o)

theorem inDegIn_pos_iff (G : MultiGraph α ι) (X : α → Prop) [DecidablePred X] (o : α) :
    0 < inDegIn G X o ↔ ∃ e ∈ G.edges, X e.src ∧ e.dst = o :=
  cardIn_pos_iff (V := G.edges) (P := fun e => X e.src ∧ e.dst = o)

/-- One-step directed adjacency `u ->_G v`. -/
def Adj (G : MultiGraph α ι) (u v : α) : Prop :=
  ∃ e ∈ G.edges, e.src = u ∧ e.dst = v

theorem Adj.src_mem {G : MultiGraph α ι} {u v : α} (h : Adj G u v) : u ∈ G.verts := by
  obtain ⟨e, he, rfl, _⟩ := h
  exact (G.edges_valid e he).1

theorem Adj.dst_mem {G : MultiGraph α ι} {u v : α} (h : Adj G u v) : v ∈ G.verts := by
  obtain ⟨e, he, _, rfl⟩ := h
  exact (G.edges_valid e he).2

/-- Reflexive-transitive directed reachability `u ->*_G v` (length `≥ 0`). -/
inductive Reach (G : MultiGraph α ι) : α → α → Prop where
  | refl (u : α) : Reach G u u
  | step {u v w : α} : Adj G u v → Reach G v w → Reach G u w

/-- Transitive directed reachability `u ->^+_G v` (length `≥ 1`). -/
inductive ReachPlus (G : MultiGraph α ι) : α → α → Prop where
  | single {u v : α} : Adj G u v → ReachPlus G u v
  | step {u v w : α} : Adj G u v → ReachPlus G v w → ReachPlus G u w

theorem Reach.single {G : MultiGraph α ι} {u v : α} (h : Adj G u v) : Reach G u v :=
  Reach.step h (Reach.refl v)

theorem Reach.trans {G : MultiGraph α ι} {u v w : α}
    (h1 : Reach G u v) (h2 : Reach G v w) : Reach G u w := by
  induction h1 with
  | refl => exact h2
  | step hadj _ ih => exact Reach.step hadj (ih h2)

theorem ReachPlus.toReach {G : MultiGraph α ι} {u v : α}
    (h : ReachPlus G u v) : Reach G u v := by
  induction h with
  | single hadj => exact Reach.single hadj
  | step hadj _ ih => exact Reach.step hadj ih

theorem ReachPlus.trans {G : MultiGraph α ι} {u v w : α}
    (h1 : ReachPlus G u v) (h2 : ReachPlus G v w) : ReachPlus G u w := by
  induction h1 with
  | single hadj => exact ReachPlus.step hadj h2
  | step hadj _ ih => exact ReachPlus.step hadj (ih h2)

theorem Reach.trans_reachPlus {G : MultiGraph α ι} {u v w : α}
    (h1 : Reach G u v) (h2 : ReachPlus G v w) : ReachPlus G u w := by
  induction h1 with
  | refl => exact h2
  | step hadj _ ih => exact ReachPlus.step hadj (ih h2)

theorem ReachPlus.of_adj_reach {G : MultiGraph α ι} {a b c : α}
    (hab : Adj G a b) (hbc : Reach G b c) : ReachPlus G a c := by
  induction hbc generalizing a with
  | refl => exact ReachPlus.single hab
  | step hbd _ ih => exact ReachPlus.step hab (ih hbd)

theorem ReachPlus.trans_reach {G : MultiGraph α ι} {u v w : α}
    (h1 : ReachPlus G u v) (h2 : Reach G v w) : ReachPlus G u w := by
  induction h1 with
  | single hadj => exact ReachPlus.of_adj_reach hadj h2
  | step hadj _ ih => exact ReachPlus.step hadj (ih h2)

theorem ReachPlus.src_mem {G : MultiGraph α ι} {u v : α} (h : ReachPlus G u v) : u ∈ G.verts := by
  cases h with
  | single hadj => exact hadj.src_mem
  | step hadj _ => exact hadj.src_mem

theorem ReachPlus.dst_mem {G : MultiGraph α ι} {u v : α} (h : ReachPlus G u v) : v ∈ G.verts := by
  induction h with
  | single hadj => exact hadj.dst_mem
  | step _ _ ih => exact ih

/-- Forward reachability closure `Reach_G(S)` inside `G.verts`. -/
def ReachSet (G : MultiGraph α ι) (S : α → Prop) (v : α) : Prop :=
  v ∈ G.verts ∧ ∃ u, S u ∧ Reach G u v

/-- Backward reachability (predecessor) closure `Pred_G(S)` inside `G.verts`. -/
def PredSet (G : MultiGraph α ι) (S : α → Prop) (u : α) : Prop :=
  u ∈ G.verts ∧ ∃ v, S v ∧ Reach G u v

/-- Mutual reachability equivalence relation (`u` and `v` lie in the same SCC of `G`). -/
def SameSCC (G : MultiGraph α ι) (u v : α) : Prop :=
  Reach G u v ∧ Reach G v u

theorem SameSCC.refl (G : MultiGraph α ι) (u : α) : SameSCC G u u :=
  ⟨Reach.refl u, Reach.refl u⟩

theorem SameSCC.symm {G : MultiGraph α ι} {u v : α} (h : SameSCC G u v) : SameSCC G v u :=
  ⟨h.2, h.1⟩

theorem SameSCC.trans {G : MultiGraph α ι} {u v w : α}
    (h1 : SameSCC G u v) (h2 : SameSCC G v w) : SameSCC G u w :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- Vertex `u` lies on at least one directed cycle of `G` (`u ->^+_G u`). -/
def Cyclic (G : MultiGraph α ι) (u : α) : Prop :=
  ReachPlus G u u

/-- Vertex `u` is reachable from some directed cycle of `G` (ARC-resistant under `R = ∅`). -/
def CycleReach (G : MultiGraph α ι) (u : α) : Prop :=
  ∃ x, Cyclic G x ∧ Reach G x u

theorem Cyclic.toCycleReach {G : MultiGraph α ι} {u : α} (h : Cyclic G u) : CycleReach G u :=
  ⟨u, h, Reach.refl u⟩

theorem Cyclic.of_sameSCC {G : MultiGraph α ι} {u v : α}
    (hu : Cyclic G u) (hscc : SameSCC G u v) : Cyclic G v :=
  hscc.2.trans_reachPlus (hu.trans_reach hscc.1)

/-- `K` is a non-trivial (cyclic) SCC of `G`. -/
def IsNonTrivialSCC (G : MultiGraph α ι) (K : α → Prop) : Prop :=
  (∃ u ∈ G.verts, K u) ∧
  (∀ u, K u → u ∈ G.verts) ∧
  (∀ u v, K u → K v → SameSCC G u v) ∧
  (∀ u v, K u → SameSCC G u v → K v) ∧
  (∃ u, K u ∧ Cyclic G u)

theorem IsNonTrivialSCC.all_cyclic {G : MultiGraph α ι} {K : α → Prop}
    (hK : IsNonTrivialSCC G K) {v : α} (hv : K v) : Cyclic G v := by
  obtain ⟨_, _, hsame, _, u, hu, hcyc⟩ := hK
  exact hcyc.of_sameSCC (hsame u v hu hv)

/-- Subgraph and spanning-subgraph relations. -/
def IsSubgraph (G₁ G₂ : MultiGraph α ι) : Prop :=
  (∀ v ∈ G₁.verts, v ∈ G₂.verts) ∧ (∀ e ∈ G₁.edges, e ∈ G₂.edges)

def IsSpanningSubgraph (G₁ G₂ : MultiGraph α ι) : Prop :=
  (∀ v, v ∈ G₁.verts ↔ v ∈ G₂.verts) ∧ (∀ e ∈ G₁.edges, e ∈ G₂.edges)

theorem IsSpanningSubgraph.toSubgraph {G₁ G₂ : MultiGraph α ι}
    (h : IsSpanningSubgraph G₁ G₂) : IsSubgraph G₁ G₂ :=
  ⟨fun v hv => (h.1 v).mp hv, h.2⟩

theorem Adj.mono {G₁ G₂ : MultiGraph α ι} (hE : ∀ e ∈ G₁.edges, e ∈ G₂.edges)
    {u v : α} (h : Adj G₁ u v) : Adj G₂ u v := by
  obtain ⟨e, he, hsrc, hdst⟩ := h
  exact ⟨e, hE e he, hsrc, hdst⟩

theorem Reach.mono {G₁ G₂ : MultiGraph α ι} (hE : ∀ e ∈ G₁.edges, e ∈ G₂.edges)
    {u v : α} (h : Reach G₁ u v) : Reach G₂ u v := by
  induction h with
  | refl => exact Reach.refl _
  | step hadj _ ih => exact Reach.step (hadj.mono hE) ih

theorem ReachPlus.mono {G₁ G₂ : MultiGraph α ι} (hE : ∀ e ∈ G₁.edges, e ∈ G₂.edges)
    {u v : α} (h : ReachPlus G₁ u v) : ReachPlus G₂ u v := by
  induction h with
  | single hadj => exact ReachPlus.single (hadj.mono hE)
  | step hadj _ ih => exact ReachPlus.step (hadj.mono hE) ih

theorem Cyclic.mono {G₁ G₂ : MultiGraph α ι} (hE : ∀ e ∈ G₁.edges, e ∈ G₂.edges)
    {u : α} (h : Cyclic G₁ u) : Cyclic G₂ u :=
  ReachPlus.mono hE h

theorem CycleReach.mono {G₁ G₂ : MultiGraph α ι} (hE : ∀ e ∈ G₁.edges, e ∈ G₂.edges)
    {u : α} (h : CycleReach G₁ u) : CycleReach G₂ u := by
  obtain ⟨x, hx, hr⟩ := h
  exact ⟨x, hx.mono hE, hr.mono hE⟩

/-- Induced subgraph `G[X]` (`SPEC.md` §1.1). -/
def inducedSubgraph (G : MultiGraph α ι) (X : α → Prop) [DecidablePred X] : MultiGraph α ι where
  verts := G.verts.filter (fun v => decide (X v))
  edges := G.edges.filter (fun e => decide (X e.src ∧ X e.dst))
  verts_nodup := list_nodup_filter G.verts_nodup _
  edges_nodup := list_nodup_filter G.edges_nodup _
  edges_valid := by
    intro e he
    rw [List.mem_filter] at he
    have hvalid := G.edges_valid e he.1
    have hpred : X e.src ∧ X e.dst := of_decide_eq_true he.2
    exact ⟨List.mem_filter.mpr ⟨hvalid.1, decide_eq_true_eq.mpr hpred.1⟩,
           List.mem_filter.mpr ⟨hvalid.2, decide_eq_true_eq.mpr hpred.2⟩⟩

theorem mem_inducedSubgraph_verts {G : MultiGraph α ι} {X : α → Prop} [DecidablePred X] {v : α} :
    v ∈ (inducedSubgraph G X).verts ↔ v ∈ G.verts ∧ X v := by
  simp [inducedSubgraph]

theorem mem_inducedSubgraph_edges {G : MultiGraph α ι} {X : α → Prop} [DecidablePred X]
    {e : Edge α ι} :
    e ∈ (inducedSubgraph G X).edges ↔ e ∈ G.edges ∧ X e.src ∧ X e.dst := by
  simp [inducedSubgraph]

theorem inducedSubgraph_isSubgraph (G : MultiGraph α ι) (X : α → Prop) [DecidablePred X] :
    IsSubgraph (inducedSubgraph G X) G :=
  ⟨fun _ hv => (mem_inducedSubgraph_verts.mp hv).1,
   fun _ he => (mem_inducedSubgraph_edges.mp he).1⟩

/-- Inserting a single edge into `G` while preserving `edges_nodup` and `edges_valid`. -/
def addEdge (G : MultiGraph α ι) (e : Edge α ι)
    (hsrc : e.src ∈ G.verts) (hdst : e.dst ∈ G.verts) : MultiGraph α ι where
  verts := G.verts
  edges := if e ∈ G.edges then G.edges else e :: G.edges
  verts_nodup := G.verts_nodup
  edges_nodup := by
    split
    · exact G.edges_nodup
    · rename_i hnot
      exact List.nodup_cons.mpr ⟨hnot, G.edges_nodup⟩
  edges_valid := by
    intro e' he'
    split at he'
    · exact G.edges_valid e' he'
    · cases List.mem_cons.mp he' with
      | inl heq => subst heq; exact ⟨hsrc, hdst⟩
      | inr hmem => exact G.edges_valid e' hmem

theorem mem_addEdge_edges {G : MultiGraph α ι} {e : Edge α ι}
    {hsrc : e.src ∈ G.verts} {hdst : e.dst ∈ G.verts} {e' : Edge α ι} :
    e' ∈ (addEdge G e hsrc hdst).edges ↔ e' = e ∨ e' ∈ G.edges := by
  unfold addEdge
  dsimp only
  split
  · rename_i hmem
    constructor
    · intro h; exact Or.inr h
    · rintro (rfl | h)
      · exact hmem
      · exact h
  · exact List.mem_cons

/-- Helper for deduplicated edge union preserving `Nodup`. -/
def unionEdgeList (es₁ es₂ : List (Edge α ι)) : List (Edge α ι) :=
  es₁ ++ es₂.filter (fun e => decide (e ∉ es₁))

theorem mem_unionEdgeList {es₁ es₂ : List (Edge α ι)} {e : Edge α ι} :
    e ∈ unionEdgeList es₁ es₂ ↔ e ∈ es₁ ∨ e ∈ es₂ := by
  unfold unionEdgeList
  rw [List.mem_append, List.mem_filter]
  by_cases h : e ∈ es₁
  · simp [h]
  · simp [h]

theorem nodup_unionEdgeList {es₁ es₂ : List (Edge α ι)}
    (h1 : es₁.Nodup) (h2 : es₂.Nodup) : (unionEdgeList es₁ es₂).Nodup := by
  unfold unionEdgeList
  rw [List.nodup_append]
  refine ⟨h1, list_nodup_filter h2 _, ?_⟩
  intro a ha b hb hab
  subst hab
  rw [List.mem_filter] at hb
  exact (of_decide_eq_true hb.2) ha

/-- Union of edges of `G₁` with an extra edge list `es` whose endpoints lie in `G₁.verts`. -/
def unionEdges (G₁ : MultiGraph α ι) (es : List (Edge α ι))
    (hnd : es.Nodup) (hvalid : ∀ e ∈ es, e.src ∈ G₁.verts ∧ e.dst ∈ G₁.verts) :
    MultiGraph α ι where
  verts := G₁.verts
  edges := unionEdgeList G₁.edges es
  verts_nodup := G₁.verts_nodup
  edges_nodup := nodup_unionEdgeList G₁.edges_nodup hnd
  edges_valid := by
    intro e he
    cases mem_unionEdgeList.mp he with
    | inl h1 => exact G₁.edges_valid e h1
    | inr h2 => exact hvalid e h2

theorem mem_unionEdges_edges {G₁ : MultiGraph α ι} {es : List (Edge α ι)}
    {hnd : es.Nodup} {hvalid : ∀ e ∈ es, e.src ∈ G₁.verts ∧ e.dst ∈ G₁.verts}
    {e : Edge α ι} :
    e ∈ (unionEdges G₁ es hnd hvalid).edges ↔ e ∈ G₁.edges ∨ e ∈ es :=
  mem_unionEdgeList

/-- `G` is a directed acyclic graph (`SPEC.md` §1.1): no vertex reaches itself in `≥ 1` steps. -/
def IsDAG (G : MultiGraph α ι) : Prop :=
  ∀ v, ¬ ReachPlus G v v

/-- `W` is a Directed Feedback Vertex Set (DFVS) of `G` (`SPEC.md` §1.1): `G[V \ W]` is a DAG. -/
def IsDFVS (G : MultiGraph α ι) (W : α → Prop) [DecidablePred W] : Prop :=
  IsDAG (inducedSubgraph G (fun v => ¬ W v))

end GraphTheory

/-! ## 1.3 Closed-World Strong-Reference Type Graph `G_T` (`SPEC.md` §1.2, ADR 0015 §5.1) -/

/-- Closed-world strong-reference type graph `G_T = (V_T, E_T)` with:
    - acyclic leaf types `isLeaf` (including primitive zero-slot leaves `isPrimLeaf`),
    - nominal single-inheritance `superClass` with one-way `(v_Base, v_Sub)` subtype edges,
    - distinguished universal cycle-capable vertex `vTop` (`sccId vTop = SCC_ID_UNIVERSAL = 0`)
      satisfying universal fan-out simulation over all `u ∈ V_T`,
    - exact Tarjan SCC specification (`scc_spec`, `isCyclic_spec`). -/
structure TypeGraph where
  graph : MultiGraph TypeId Unit
  vTop : TypeId
  vTop_mem : vTop ∈ graph.verts
  universal_fanout : ∀ u ∈ graph.verts, Adj graph vTop u
  isPrimLeaf : TypeId → Bool
  primDepth : TypeId → Nat
  isLeaf : TypeId → Bool
  strongSlots : TypeId → List SlotId
  strongSlots_nodup : ∀ t, (strongSlots t).Nodup
  prim_zero_no_slots : ∀ t, isPrimLeaf t = true → primDepth t = 0 → strongSlots t = []
  alpha : TypeId → TypeId
  alpha_mem : ∀ t, isPrimLeaf t = false → alpha t ∈ graph.verts
  alpha_vTop : alpha vTop = vTop
  superClass : TypeId → Option TypeId
  superClass_non_prim :
    ∀ sub base, superClass sub = some base → isPrimLeaf sub = false ∧ isPrimLeaf base = false
  subtype_edge :
    ∀ sub base, superClass sub = some base → Adj graph (alpha base) (alpha sub)
  sccId : TypeId → SccId
  isCyclicScc : SccId → Bool
  scc_universal : sccId vTop = SCC_ID_UNIVERSAL
  isCyclic_universal : isCyclicScc SCC_ID_UNIVERSAL = true
  scc_spec : ∀ u ∈ graph.verts, ∀ v ∈ graph.verts, sccId u = sccId v ↔ SameSCC graph u v
  isCyclic_spec : ∀ u ∈ graph.verts, isCyclicScc (sccId u) = true ↔ Cyclic graph u
  prim_implies_leaf : ∀ t, isPrimLeaf t = true → isLeaf t = true
  leaf_no_cyclic_reach :
    ∀ t, isLeaf t = true → isPrimLeaf t = false → ∀ w, Reach graph (alpha t) w → ¬ Cyclic graph w
  leaf_reach_closed :
    ∀ t₁ t₂, isLeaf t₁ = true → isPrimLeaf t₁ = false → isPrimLeaf t₂ = false →
      Reach graph (alpha t₁) (alpha t₂) → isLeaf t₂ = true

namespace TypeGraph

/-- Reflexive-transitive single-inheritance subtype relation `sub <: base`. -/
inductive IsSubtype (TG : TypeGraph) : TypeId → TypeId → Prop where
  | refl (t : TypeId) : IsSubtype TG t t
  | step {sub mid base : TypeId} :
      TG.superClass sub = some mid → IsSubtype TG mid base → IsSubtype TG sub base

/-- Subtype closure in `G_T`: every nominal inheritance chain `sub <: base` induces a directed
    one-way path `alpha(base) ->*_{G_T} alpha(sub)`. -/
theorem subtype_reach (TG : TypeGraph) {sub base : TypeId}
    (h : IsSubtype TG sub base) : Reach TG.graph (TG.alpha base) (TG.alpha sub) := by
  induction h with
  | refl t => exact Reach.refl _
  | step hsup _ ih => exact ih.trans (Reach.single (TG.subtype_edge _ _ hsup))

/-- Universal vertex `v_top` simulates all outgoing edges to non-primitive types. -/
theorem universal_simulates (TG : TypeGraph) {t u : TypeId}
    (ht : TG.alpha t = TG.vTop) (hu : TG.isPrimLeaf u = false) :
    Adj TG.graph (TG.alpha t) (TG.alpha u) := by
  rw [ht]
  exact TG.universal_fanout (TG.alpha u) (TG.alpha_mem u hu)

/-- Universal vertex `v_top` has a self-loop and is cyclic (`Cyclic G_T v_top`). -/
theorem vTop_cyclic (TG : TypeGraph) : Cyclic TG.graph TG.vTop :=
  ReachPlus.single (TG.universal_fanout TG.vTop TG.vTop_mem)

/-- Type-graph simulation relation `a ≼_T b` (`SPEC.md` §1.2(4)): concrete vertex `a`
    dynamically inhabits / is simulated by static type vertex `b` via universal `v_top`,
    equality, or nominal single-inheritance `sub <: base`. -/
def SimulatedBy (TG : TypeGraph) (a b : TypeId) : Prop :=
  b = TG.vTop ∨ a = b ∨ ∃ sub base, a = TG.alpha sub ∧ b = TG.alpha base ∧ TG.IsSubtype sub base

/-- **(Sim-1 — Subtype & Universal Path Simulation)** (`SPEC.md` §1.2(4)):
    If `a ≼_T b` and `a ∈ V_T`, then `b ->*_{G_T} a`. -/
theorem sim1_subtype_universal_path (TG : TypeGraph) {a b : TypeId}
    (hsim : TG.SimulatedBy a b) (ha : a ∈ TG.graph.verts) : Reach TG.graph b a := by
  rcases hsim with rfl | rfl | ⟨sub, base, rfl, rfl, hsub⟩
  · exact Reach.single (TG.universal_fanout a ha)
  · exact Reach.refl a
  · exact TG.subtype_reach hsub

/-- **(Sim-2 — Universal Collapsing & Closed-SCC Isolation)** (`SPEC.md` §1.2(4)):
    Any vertex `x ∈ V_T` reaching `v_top` collapses into `SCC_ID_UNIVERSAL = 0` (`isCyclic = true`),
    while closed vertices without a path to `v_top` stay outside `SCC_ID_UNIVERSAL`. -/
theorem sim2_universal_collapse (TG : TypeGraph) {x : TypeId} (hx : x ∈ TG.graph.verts) :
    (Reach TG.graph x TG.vTop ↔ TG.sccId x = SCC_ID_UNIVERSAL) ∧
    (Reach TG.graph x TG.vTop → TG.isCyclicScc (TG.sccId x) = true) := by
  have hiff : Reach TG.graph x TG.vTop ↔ TG.sccId x = SCC_ID_UNIVERSAL := by
    rw [← TG.scc_universal]
    rw [TG.scc_spec x hx TG.vTop TG.vTop_mem]
    constructor
    · intro hr
      exact ⟨hr, Reach.single (TG.universal_fanout x hx)⟩
    · intro hsame
      exact hsame.1
  refine ⟨hiff, fun hr => ?_⟩
  rw [hiff.mp hr]
  exact TG.isCyclic_universal

/-- Cycle-capable predicate on types (`SPEC.md` §1.2):
    `MayCycle(t) ↔ t ∉ T_leaf ∧ isCyclic_T(scc_T(alpha(t)))`. -/
def MayCycle (TG : TypeGraph) (t : TypeId) : Bool :=
  (!TG.isLeaf t) && TG.isCyclicScc (TG.sccId (TG.alpha t))

theorem mayCycle_eq_true_iff (TG : TypeGraph) (t : TypeId) :
    TG.MayCycle t = true ↔ TG.isPrimLeaf t = false ∧ Cyclic TG.graph (TG.alpha t) := by
  unfold MayCycle
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnp : TG.isPrimLeaf t = false := by
      cases hp : TG.isPrimLeaf t with
      | false => rfl
      | true =>
        have hleaf := TG.prim_implies_leaf t hp
        rw [h.1] at hleaf
        cases hleaf
    have hcyc := (TG.isCyclic_spec (TG.alpha t) (TG.alpha_mem t hnp)).mp h.2
    exact ⟨hnp, hcyc⟩
  · rintro ⟨hnp, hcyc⟩
    have hnotleaf : TG.isLeaf t = false := by
      cases hl : TG.isLeaf t with
      | false => rfl
      | true => exact absurd hcyc (TG.leaf_no_cyclic_reach t hl hnp (TG.alpha t) (Reach.refl _))
    have hc : TG.isCyclicScc (TG.sccId (TG.alpha t)) = true :=
      (TG.isCyclic_spec (TG.alpha t) (TG.alpha_mem t hnp)).mpr hcyc
    simp [hnotleaf, hc]

theorem leaf_not_mayCycle (TG : TypeGraph) {t : TypeId} (h : TG.isLeaf t = true) :
    TG.MayCycle t = false := by
  simp [MayCycle, h]

theorem prim_not_mayCycle (TG : TypeGraph) {t : TypeId} (h : TG.isPrimLeaf t = true) :
    TG.MayCycle t = false :=
  TG.leaf_not_mayCycle (TG.prim_implies_leaf t h)

theorem not_leaf_of_reach_not_leaf (TG : TypeGraph) {t₁ t₂ : TypeId}
    (hp1 : TG.isPrimLeaf t₁ = false) (hp2 : TG.isPrimLeaf t₂ = false)
    (hr : Reach TG.graph (TG.alpha t₁) (TG.alpha t₂))
    (hnl2 : TG.isLeaf t₂ = false) :
    TG.isLeaf t₁ = false := by
  cases hl1 : TG.isLeaf t₁ with
  | false => rfl
  | true =>
    have hl2 := TG.leaf_reach_closed t₁ t₂ hl1 hp1 hp2 hr
    rw [hnl2] at hl2
    cases hl2

end TypeGraph

/-! ## 1.4 Safe-Point Runtime State Space (`SPEC.md` §1.3) -/

/-- Heap object record (`SPEC.md` §1.3). -/
structure ObjRecord where
  ty : TypeId
  rc : Nat
  immortal : Bool
  slots : SlotId → Option Val
  hasWeak : Bool
  inWitness : Bool

/-- Weak control block record (`SPEC.md` §1.3). -/
structure WeakRecord where
  target : Option ObjId
  weakCount : Nat
  deriving DecidableEq, Repr

/-- Six-tuple safe-point state `σ = (H, R, W_CB, S_new, S_old, alloc_ctr)` (`SPEC.md` §1.3)
    with explicit duplicate-free finite domain enumerations for `H` and `W_CB`. -/
structure SafeState where
  liveIds : List ObjId
  liveIds_nodup : liveIds.Nodup
  heap : ObjId → Option ObjRecord
  heap_dom : ∀ o, (heap o).isSome ↔ o ∈ liveIds
  roots : ObjId → Nat
  weakIds : List WeakId
  weakIds_nodup : weakIds.Nodup
  weakCB : WeakId → Option WeakRecord
  weakCB_dom : ∀ cb, (weakCB cb).isSome ↔ cb ∈ weakIds
  sNew : List ObjId
  sNew_nodup : sNew.Nodup
  sOld : List ObjId
  sOld_nodup : sOld.Nodup
  allocCtr : Nat

namespace SafeState

/-- Non-immortal ARC-managed heap object predicate (`V_arc(σ)`). -/
def isArc (σ : SafeState) (o : ObjId) : Bool :=
  match σ.heap o with
  | some r => !r.immortal
  | none => false

/-- Static immortal literal predicate (`V_imm(σ)`). -/
def isImmortal (σ : SafeState) (o : ObjId) : Bool :=
  match σ.heap o with
  | some r => r.immortal
  | none => false

/-- Cycle-capable live object predicate (`V_cyc(σ)`). -/
def isCycObj (TG : TypeGraph) (σ : SafeState) (o : ObjId) : Bool :=
  match σ.heap o with
  | some r => TG.MayCycle r.ty
  | none => false

/-- Total witness set `W(σ) := S_new(σ) ∪ S_old(σ)`. -/
def witnesses (σ : SafeState) (o : ObjId) : Prop :=
  o ∈ σ.sNew ∨ o ∈ σ.sOld

instance instDecidableWitnesses (σ : SafeState) : DecidablePred σ.witnesses :=
  fun o => inferInstanceAs (Decidable (o ∈ σ.sNew ∨ o ∈ σ.sOld))

/-- Support of the root multiset `supp(R) := {o | R(o) ≥ 1}`. -/
def rootSupp (σ : SafeState) (o : ObjId) : Prop :=
  σ.roots o ≥ 1

instance instDecidableRootSupp (σ : SafeState) : DecidablePred σ.rootSupp :=
  fun o => inferInstanceAs (Decidable (σ.roots o ≥ 1))

theorem isArc_mem_liveIds {σ : SafeState} {o : ObjId} (h : σ.isArc o = true) :
    o ∈ σ.liveIds := by
  unfold isArc at h
  cases ho : σ.heap o with
  | none => rw [ho] at h; cases h
  | some r => exact (σ.heap_dom o).mp (by simp [ho])

theorem isCycObj_mem_liveIds {TG : TypeGraph} {σ : SafeState} {o : ObjId}
    (h : σ.isCycObj TG o = true) : o ∈ σ.liveIds := by
  unfold isCycObj at h
  cases ho : σ.heap o with
  | none => rw [ho] at h; cases h
  | some r => exact (σ.heap_dom o).mp (by simp [ho])

/-- Strong outgoing edges from a single object `u` whose targets lie in `σ.liveIds`. -/
def objStrongEdges (TG : TypeGraph) (σ : SafeState) (u : ObjId) : List (Edge ObjId SlotId) :=
  match σ.heap u with
  | none => []
  | some r =>
    (TG.strongSlots r.ty).filterMap fun s =>
      match r.slots s with
      | some (Val.ptr v) => if v ∈ σ.liveIds then some ⟨u, s, v⟩ else none
      | _ => none

theorem mem_objStrongEdges_iff {TG : TypeGraph} {σ : SafeState} {u : ObjId}
    {e : Edge ObjId SlotId} :
    e ∈ objStrongEdges TG σ u ↔
      e.src = u ∧
      ∃ r, σ.heap u = some r ∧
        e.slot ∈ TG.strongSlots r.ty ∧
        r.slots e.slot = some (Val.ptr e.dst) ∧
        e.dst ∈ σ.liveIds := by
  unfold objStrongEdges
  cases hu : σ.heap u with
  | none =>
    simp
  | some r =>
    simp only [List.mem_filterMap]
    constructor
    · rintro ⟨s, hs, hres⟩
      cases hval : r.slots s with
      | none => simp [hval] at hres
      | some val =>
        cases val with
        | null => simp [hval] at hres
        | scalar => simp [hval] at hres
        | ptr v =>
          simp only [hval] at hres
          split at hres
          · rename_i hv
            cases hres
            exact ⟨rfl, r, rfl, hs, hval, hv⟩
          · cases hres
    · rintro ⟨hsrc, r', hr', hs, hval, hv⟩
      cases hr'
      refine ⟨e.slot, hs, ?_⟩
      cases e with
      | mk src slot dst =>
        simp only at hsrc
        subst hsrc
        simp [hval, hv]

private theorem nodup_filterMap_slot (u : ObjId) (slots : List SlotId) (hnd : slots.Nodup)
    (f : SlotId → Option ObjId) :
    (slots.filterMap fun s => (f s).map fun v => Edge.mk u s v).Nodup := by
  induction slots with
  | nil => simp
  | cons s rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    cases hf : f s with
    | none =>
      simp only [Option.map_none]
      exact ih hnd.2
    | some v =>
      simp only [Option.map_some]
      rw [List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨s', hs', heq⟩ := hmem
      cases hf' : f s' with
      | none => simp [hf'] at heq
      | some v' =>
        simp only [hf', Option.map_some, Option.some.injEq, Edge.mk.injEq] at heq
        exact hnd.1 (heq.2.1 ▸ hs')

theorem nodup_objStrongEdges (TG : TypeGraph) (σ : SafeState) (u : ObjId) :
    (objStrongEdges TG σ u).Nodup := by
  unfold objStrongEdges
  cases hu : σ.heap u with
  | none => simp
  | some r =>
    dsimp only
    have hrew :
        (fun s => match r.slots s with
          | some (Val.ptr v) => if v ∈ σ.liveIds then some (Edge.mk u s v) else none
          | _ => none) =
        (fun s => (match r.slots s with
          | some (Val.ptr v) => if v ∈ σ.liveIds then some v else none
          | _ => none).map fun v => Edge.mk u s v) := by
      funext s
      cases r.slots s with
      | none => rfl
      | some val =>
        cases val with
        | null => rfl
        | scalar => rfl
        | ptr v => by_cases hv : v ∈ σ.liveIds <;> simp [hv]
    rw [hrew]
    exact nodup_filterMap_slot u (TG.strongSlots r.ty) (TG.strongSlots_nodup r.ty) _

/-- Complete list of strong heap edges `E_heap(σ)`. -/
def heapEdges (TG : TypeGraph) (σ : SafeState) : List (Edge ObjId SlotId) :=
  σ.liveIds.flatMap (objStrongEdges TG σ)

theorem mem_heapEdges_iff {TG : TypeGraph} {σ : SafeState} {e : Edge ObjId SlotId} :
    e ∈ heapEdges TG σ ↔
      ∃ r, σ.heap e.src = some r ∧
        e.slot ∈ TG.strongSlots r.ty ∧
        r.slots e.slot = some (Val.ptr e.dst) ∧
        e.dst ∈ σ.liveIds := by
  unfold heapEdges
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨u, _, he⟩
    obtain ⟨hsrc, r, hr, hs, hval, hv⟩ := mem_objStrongEdges_iff.mp he
    subst hsrc
    exact ⟨r, hr, hs, hval, hv⟩
  · rintro ⟨r, hr, hs, hval, hv⟩
    have hsrcMem : e.src ∈ σ.liveIds := (σ.heap_dom e.src).mp (by simp [hr])
    exact ⟨e.src, hsrcMem, mem_objStrongEdges_iff.mpr ⟨rfl, r, hr, hs, hval, hv⟩⟩

private theorem nodup_flatMap_src (us : List ObjId) (hnd : us.Nodup)
    (f : ObjId → List (Edge ObjId SlotId))
    (hfnd : ∀ u, (f u).Nodup)
    (hfsrc : ∀ u e, e ∈ f u → e.src = u) :
    (us.flatMap f).Nodup := by
  induction us with
  | nil => simp
  | cons u rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hfnd u, ih hnd.2, ?_⟩
    intro e1 he1 e2 he2 heq
    subst heq
    rw [List.mem_flatMap] at he2
    obtain ⟨u', hu', he2'⟩ := he2
    have h1 := hfsrc u e1 he1
    have h2 := hfsrc u' e1 he2'
    have huu' : u = u' := h1.symm.trans h2
    exact hnd.1 (huu' ▸ hu')

theorem nodup_heapEdges (TG : TypeGraph) (σ : SafeState) :
    (heapEdges TG σ).Nodup :=
  nodup_flatMap_src σ.liveIds σ.liveIds_nodup (objStrongEdges TG σ)
    (nodup_objStrongEdges TG σ)
    (fun _ _ he => (mem_objStrongEdges_iff.mp he).1)

/-- Strong heap multigraph `G_heap(σ) = (V(σ), E_heap(σ))` (`SPEC.md` §1.3). -/
def G_heap (TG : TypeGraph) (σ : SafeState) : MultiGraph ObjId SlotId where
  verts := σ.liveIds
  edges := heapEdges TG σ
  verts_nodup := σ.liveIds_nodup
  edges_nodup := nodup_heapEdges TG σ
  edges_valid := by
    intro e he
    obtain ⟨r, hr, _, _, hdst⟩ := mem_heapEdges_iff.mp he
    exact ⟨(σ.heap_dom e.src).mp (by simp [hr]), hdst⟩

/-- Cycle-capable subgraph `G_cyc(σ) = G_heap(σ)[V_cyc(σ)]` (`SPEC.md` §1.3). -/
def G_cyc (TG : TypeGraph) (σ : SafeState) : MultiGraph ObjId SlotId :=
  inducedSubgraph (G_heap TG σ) (fun o => σ.isCycObj TG o = true)

/-- Root-reachable live objects `Reach(σ) = Reach_{G_heap(σ)}(supp(R))` (`SPEC.md` §1.3). -/
def Reach_heap (TG : TypeGraph) (σ : SafeState) (o : ObjId) : Prop :=
  ReachSet (G_heap TG σ) σ.rootSupp o

/-- Unreachable ARC-managed live objects `U(σ) = V_arc(σ) \ Reach(σ)` (`SPEC.md` §1.3). -/
def Unreachable (TG : TypeGraph) (σ : SafeState) (o : ObjId) : Prop :=
  σ.isArc o = true ∧ ¬ Reach_heap TG σ o

/-- Count of cycle-capable live objects `L(σ) = |V_cyc(σ)|`. -/
def liveCycCount (TG : TypeGraph) (σ : SafeState) : Nat :=
  card (G_heap TG σ) (fun o => σ.isCycObj TG o = true)

end SafeState

/-! ## 1.5 Global Safe-Point Well-Formedness Invariants `WF(σ)` (`SPEC.md` §1.4 & R6) -/

/-- Well-formedness of safe-point state `σ` relative to closed-world type graph `TG`
    (`SPEC.md` §1.4: I1–I6, including single-inheritance subtype paths and `v_top` simulation). -/
structure WF (TG : TypeGraph) (σ : SafeState) : Prop where
  /-- Slot map domain matches `TG.strongSlots(ty)`. -/
  slots_dom :
    ∀ o r, σ.heap o = some r → ∀ s, (r.slots s).isSome ↔ s ∈ TG.strongSlots r.ty
  /-- **(I1a)** ARC accounting for every non-immortal object. -/
  i1_arc_accounting :
    ∀ o r, σ.heap o = some r → r.immortal = false →
      r.rc = inDeg (σ.G_heap TG) o + σ.roots o
  /-- **(I1b)** Immortal literal restrictions. -/
  i1_immortal :
    ∀ o r, σ.heap o = some r → r.immortal = true →
      TG.isLeaf r.ty = true ∧ TG.strongSlots r.ty = [] ∧ r.hasWeak = false
  /-- **(I2)** Live positivity: every live object has `rc ≥ 1`. -/
  i2_live_pos :
    ∀ o r, σ.heap o = some r → r.rc ≥ 1
  /-- **(I3.1)** Root closure: every rooted object is live. -/
  i3_root_closure :
    ∀ o, σ.roots o ≥ 1 → o ∈ σ.liveIds
  /-- **(I3.2)** Heap pointer closure: no dangling strong pointers. -/
  i3_heap_closure :
    ∀ o r s v, σ.heap o = some r → s ∈ TG.strongSlots r.ty →
      r.slots s = some (Val.ptr v) → v ∈ σ.liveIds
  /-- **(I3.3)** Weak control block closure and positive weak count. -/
  i3_weak_closure :
    ∀ cb wr, σ.weakCB cb = some wr →
      wr.weakCount ≥ 1 ∧ (∀ o, wr.target = some o → σ.isArc o = true)
  /-- **(I3.4)** Unique weak control block bijection (`hasWeak ↔ ∃! cb, target = some o`). -/
  i3_weak_unique :
    ∀ o r, σ.heap o = some r →
      (r.hasWeak = true ↔
        ∃ cb wr, σ.weakCB cb = some wr ∧ wr.target = some o ∧
          ∀ cb' wr', σ.weakCB cb' = some wr' → wr'.target = some o → cb' = cb)
  /-- **(I4a)** Generational witness disjointness: `S_new ∩ S_old = ∅`. -/
  i4_disjoint :
    ∀ o, ¬ (o ∈ σ.sNew ∧ o ∈ σ.sOld)
  /-- **(I4b)** Witness inclusion in cycle-capable live objects: `W(σ) ⊆ V_cyc(σ)`. -/
  i4_subset_cyc :
    ∀ o, σ.witnesses o → σ.isCycObj TG o = true
  /-- **(I4c)** Header-bit bijection: `H(o).inWitness = true ↔ o ∈ W(σ)`. -/
  i4_header_bit :
    ∀ o r, σ.heap o = some r → (r.inWitness = true ↔ σ.witnesses o)
  /-- **(I5)** Conservative DFVS invariant: `G_heap(σ)[V(σ) \ W(σ)]` is a DAG. -/
  i5_dfvs :
    IsDFVS (σ.G_heap TG) σ.witnesses
  /-- **(I6.1)** Primitive-leaf closure (`SPEC.md` §1.4 I6(1)): any strong edge from a
      primitive leaf type `T_prim_leaf` (e.g. `list[String]`) targets a primitive leaf of
      strictly smaller nesting depth `d(v) < d(u)` (vacuous at `d = 0`). -/
  i6_prim_leaf_closure :
    ∀ e ∈ (σ.G_heap TG).edges, ∀ ru rv,
      σ.heap e.src = some ru → σ.heap e.dst = some rv →
      TG.isPrimLeaf ru.ty = true →
      TG.isPrimLeaf rv.ty = true ∧ TG.primDepth rv.ty < TG.primDepth ru.ty
  /-- **(I6.2)** Closed-world type-graph, subtype-closure, and universal-simulation soundness
      (`SPEC.md` §1.4 I6(2)): every strong edge `(u, s, v)` to a non-primitive object `v`
      satisfies `u ∉ T_prim_leaf` and `(alpha(u), b_s) ∈ E_T ∧ alpha(v) ≼_T b_s`. -/
  i6_type_graph :
    ∀ e ∈ (σ.G_heap TG).edges, ∀ ru rv,
      σ.heap e.src = some ru → σ.heap e.dst = some rv →
      TG.isPrimLeaf rv.ty = false →
      TG.isPrimLeaf ru.ty = false ∧
      ∃ b_s ∈ TG.graph.verts,
        Adj TG.graph (TG.alpha ru.ty) b_s ∧
        TG.SimulatedBy (TG.alpha rv.ty) b_s

/-- Derived consequence of (I6.2) + (Sim-1): every strong edge to a non-primitive target
    induces a non-empty directed path `alpha(ty(u)) ->^+_{G_T} alpha(ty(v))` in `G_T`. -/
theorem WF.i6_reachPlus {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {e : Edge ObjId SlotId} (he : e ∈ (σ.G_heap TG).edges)
    {ru rv : ObjRecord} (hu : σ.heap e.src = some ru) (hv : σ.heap e.dst = some rv)
    (hnpv : TG.isPrimLeaf rv.ty = false) :
    TG.isPrimLeaf ru.ty = false ∧ ReachPlus TG.graph (TG.alpha ru.ty) (TG.alpha rv.ty) := by
  obtain ⟨hnpu, b_s, _, hadj, hsim⟩ := hwf.i6_type_graph e he ru rv hu hv hnpv
  have hpath := TG.sim1_subtype_universal_path hsim (TG.alpha_mem rv.ty hnpv)
  exact ⟨hnpu, ReachPlus.of_adj_reach hadj hpath⟩

/-- Derived consequence of (I6): non-leaf targets imply non-leaf sources and a positive path
    in `G_T` (`SPEC.md` §1.4 I6). -/
theorem WF.i6_nonleaf {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {e : Edge ObjId SlotId} (he : e ∈ (σ.G_heap TG).edges)
    {ru rv : ObjRecord} (hu : σ.heap e.src = some ru) (hv : σ.heap e.dst = some rv)
    (hnlv : TG.isLeaf rv.ty = false) :
    TG.isLeaf ru.ty = false ∧ ReachPlus TG.graph (TG.alpha ru.ty) (TG.alpha rv.ty) := by
  have hnpv : TG.isPrimLeaf rv.ty = false := by
    cases hp : TG.isPrimLeaf rv.ty with
    | false => rfl
    | true =>
      have hl := TG.prim_implies_leaf rv.ty hp
      rw [hnlv] at hl
      cases hl
  obtain ⟨hnpu, hpath⟩ := hwf.i6_reachPlus he hu hv hnpv
  exact ⟨TG.not_leaf_of_reach_not_leaf hnpu hnpv hpath.toReach hnlv, hpath⟩

/-- Initial empty safe-point state `σ_0 = (∅, ∅, ∅, ∅, ∅, 0)` (`SPEC.md` §1.4). -/
def initState : SafeState where
  liveIds := []
  liveIds_nodup := List.nodup_nil
  heap := fun _ => none
  heap_dom := by intro o; simp
  roots := fun _ => 0
  weakIds := []
  weakIds_nodup := List.nodup_nil
  weakCB := fun _ => none
  weakCB_dom := by intro cb; simp
  sNew := []
  sNew_nodup := List.nodup_nil
  sOld := []
  sOld_nodup := List.nodup_nil
  allocCtr := 0

/-- Initial state satisfies all global well-formedness invariants `WF(σ_0)` (`SPEC.md` §1.4). -/
theorem init_wf (TG : TypeGraph) : WF TG initState where
  slots_dom := by intro _ _ h; simp [initState] at h
  i1_arc_accounting := by intro _ _ h; simp [initState] at h
  i1_immortal := by intro _ _ h; simp [initState] at h
  i2_live_pos := by intro _ _ h; simp [initState] at h
  i3_root_closure := by intro _ h; simp [initState] at h
  i3_heap_closure := by intro _ _ _ _ h; simp [initState] at h
  i3_weak_closure := by intro _ _ h; simp [initState] at h
  i3_weak_unique := by intro _ _ h; simp [initState] at h
  i4_disjoint := by intro _ h; simp [initState] at h
  i4_subset_cyc := by intro _ h; simp [SafeState.witnesses, initState] at h
  i4_header_bit := by intro _ _ h; simp [initState] at h
  i5_dfvs := by
    intro v hv
    have hmem := hv.src_mem
    simp [inducedSubgraph, SafeState.G_heap, initState] at hmem
  i6_prim_leaf_closure := by
    intro _ he
    simp [SafeState.G_heap, SafeState.heapEdges, initState] at he
  i6_type_graph := by
    intro _ he
    simp [SafeState.G_heap, SafeState.heapEdges, initState] at he

end SSCC
