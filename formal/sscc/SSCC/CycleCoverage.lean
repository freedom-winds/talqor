import SSCC.Heap

/-!
# SSCC.CycleCoverage — Cycles, DFVS, Last-Written-Edge, Deletion-Robust Witness Coverage,
  and the Mixed Mutable/Immutable Boundary

Mechanizes `formal/sscc/SPEC.md` §3, ADR 0015 §5.1 (subtype-quantified `DiffScc`), the
Corollary 4.2 Immutable-DAG Sandwich simplification, the sharp 3-vertex minimality boundary
(general 2-vertex impossibility theorem under `IsDAG I`, minimal 3-vertex self-loop sparsest
counterexample, and minimal 3-vertex loop-free `K_3` counterexample), plus the retained
4-vertex and 5-vertex structural separation remarks.

Kernel-verified using only standard Lean 4 core logic (no holes or extra assumptions).
-/

namespace SSCC

/-! ## 3.0 Classical Minimal Natural Number & Helper Lemmas -/

section LeastNat

theorem exists_least_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k < n, P k
    · obtain ⟨k, hk, hpk⟩ := hlt
      exact ih k hk hpk
    · exact ⟨n, hn, fun k hk hpk => hlt ⟨k, hk, hpk⟩⟩

noncomputable def leastNat {P : Nat → Prop} (h : ∃ n, P n) : Nat :=
  Classical.choose (exists_least_nat h)

theorem leastNat_spec {P : Nat → Prop} (h : ∃ n, P n) : P (leastNat h) :=
  (Classical.choose_spec (exists_least_nat h)).1

theorem leastNat_min {P : Nat → Prop} (h : ∃ n, P n) {k : Nat} (hk : k < leastNat h) : ¬ P k :=
  (Classical.choose_spec (exists_least_nat h)).2 k hk

theorem leastNat_le {P : Nat → Prop} (h : ∃ n, P n) {n : Nat} (hn : P n) : leastNat h ≤ n := by
  exact Classical.byContradiction fun hnot => by
    have hlt : n < leastNat h := Nat.lt_of_not_ge hnot
    exact leastNat_min h hlt hn

theorem exists_dup_indices_of_not_nodup {α : Type} {xs : List α} (h : ¬ xs.Nodup) :
    ∃ i j, i < j ∧ ∃ (hi : i < xs.length) (hj : j < xs.length), xs[i] = xs[j] := by
  induction xs with
  | nil => exact absurd List.nodup_nil h
  | cons a t ih =>
    rw [List.nodup_cons] at h
    by_cases hmem : a ∈ t
    · obtain ⟨k, hk, hkt⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨0, k + 1, Nat.succ_pos k, Nat.succ_pos _, Nat.succ_lt_succ hk, ?_⟩
      simpa using hkt.symm
    · have hnd : ¬ t.Nodup := fun ht => h ⟨hmem, ht⟩
      obtain ⟨i, j, hij, hi, hj, heq⟩ := ih hnd
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, heq⟩

theorem list_length_pos_of_ne_nil {α : Type} {xs : List α} (h : xs ≠ []) : 0 < xs.length := by
  cases xs with
  | nil => exact absurd rfl h
  | cons _ _ => exact Nat.succ_pos _

theorem getElem_inj_of_nodup {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (heq : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (by simp at hj; omega : j' < t.length)) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by simp at hi; omega : i' < t.length)) hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

theorem nodup_of_getElem_inj {α : Type} {xs : List α}
    (hinj : ∀ i j (hi : i < xs.length) (hj : j < xs.length), xs[i] = xs[j] → i = j) :
    xs.Nodup :=
  Classical.byContradiction fun h => by
    obtain ⟨i, j, hij, hi, hj, heq⟩ := exists_dup_indices_of_not_nodup h
    have := hinj i j hi hj heq
    omega

end LeastNat

/-! ## 3.1 Explicit Edge Walks, Simple Directed Cycles, and DFVS Characterization -/

section CyclesAndDFVS

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- An explicit edge-indexed directed walk `u ->* w` in `G`. -/
inductive EdgeWalk (G : MultiGraph α ι) : α → α → List (Edge α ι) → Prop where
  | nil (u : α) : EdgeWalk G u u []
  | cons {u v w : α} {e : Edge α ι} {es : List (Edge α ι)} :
      e ∈ G.edges → e.src = u → e.dst = v → EdgeWalk G v w es → EdgeWalk G u w (e :: es)

theorem EdgeWalk.append {G : MultiGraph α ι} {u v w : α} {es₁ es₂ : List (Edge α ι)}
    (h1 : EdgeWalk G u v es₁) (h2 : EdgeWalk G v w es₂) : EdgeWalk G u w (es₁ ++ es₂) := by
  induction h1 with
  | nil => exact h2
  | cons he hsrc hdst _ ih => exact EdgeWalk.cons he hsrc hdst (ih h2)

theorem EdgeWalk.mem_edges {G : MultiGraph α ι} {u w : α} {es : List (Edge α ι)}
    (hw : EdgeWalk G u w es) {e : Edge α ι} (he : e ∈ es) : e ∈ G.edges := by
  induction hw with
  | nil => cases he
  | cons hmem _ _ _ ih =>
    cases List.mem_cons.mp he with
    | inl h => subst h; exact hmem
    | inr h => exact ih h

theorem EdgeWalk.toReach {G : MultiGraph α ι} {u w : α} {es : List (Edge α ι)}
    (hw : EdgeWalk G u w es) : Reach G u w := by
  induction hw with
  | nil => exact Reach.refl _
  | cons he hsrc hdst _ ih => exact Reach.step ⟨_, he, hsrc, hdst⟩ ih

theorem EdgeWalk.toReachPlus {G : MultiGraph α ι} {u w : α} {es : List (Edge α ι)}
    (hw : EdgeWalk G u w es) (hne : es ≠ []) : ReachPlus G u w := by
  cases hw with
  | nil => exact absurd rfl hne
  | cons he hsrc hdst hw' => exact ReachPlus.of_adj_reach ⟨_, he, hsrc, hdst⟩ hw'.toReach

theorem EdgeWalk.of_reach {G : MultiGraph α ι} {u w : α} (hr : Reach G u w) :
    ∃ es, EdgeWalk G u w es := by
  induction hr with
  | refl u => exact ⟨[], EdgeWalk.nil u⟩
  | step hadj _ ih =>
    obtain ⟨e, he, hsrc, hdst⟩ := hadj
    obtain ⟨es, hw⟩ := ih
    exact ⟨e :: es, EdgeWalk.cons he hsrc hdst hw⟩

theorem EdgeWalk.of_reachPlus {G : MultiGraph α ι} {u w : α} (hr : ReachPlus G u w) :
    ∃ es, es ≠ [] ∧ EdgeWalk G u w es := by
  induction hr with
  | single hadj =>
    obtain ⟨e, he, hsrc, hdst⟩ := hadj
    exact ⟨[e], List.cons_ne_nil _ _, EdgeWalk.cons he hsrc hdst (EdgeWalk.nil _)⟩
  | step hadj _ ih =>
    obtain ⟨e, he, hsrc, hdst⟩ := hadj
    obtain ⟨es, _, hw⟩ := ih
    exact ⟨e :: es, List.cons_ne_nil _ _, EdgeWalk.cons he hsrc hdst hw⟩

theorem EdgeWalk.head_src {G : MultiGraph α ι} {u w : α} {e : Edge α ι} {es : List (Edge α ι)}
    (hw : EdgeWalk G u w (e :: es)) : e.src = u := by
  cases hw with
  | cons _ hsrc _ _ => exact hsrc

theorem EdgeWalk.split_append {G : MultiGraph α ι} {u w : α} {es₁ es₂ : List (Edge α ι)}
    (hw : EdgeWalk G u w (es₁ ++ es₂)) :
    ∃ mid, EdgeWalk G u mid es₁ ∧ EdgeWalk G mid w es₂ := by
  induction es₁ generalizing u with
  | nil => exact ⟨u, EdgeWalk.nil u, hw⟩
  | cons e rest ih =>
    cases hw with
    | cons he hsrc hdst hrest =>
      obtain ⟨mid, h1, h2⟩ := ih hrest
      exact ⟨mid, EdgeWalk.cons he hsrc hdst h1, h2⟩

theorem EdgeWalk.split_at {G : MultiGraph α ι} {u w : α} {es : List (Edge α ι)}
    (hw : EdgeWalk G u w es) {i : Nat} (hi : i < es.length) :
    EdgeWalk G u (es[i]).src (es.take i) ∧ EdgeWalk G (es[i]).src w (es.drop i) := by
  have heq : es.take i ++ es.drop i = es := List.take_append_drop i es
  rw [← heq] at hw
  obtain ⟨mid, h1, h2⟩ := hw.split_append
  have hdrop_ne : es.drop i ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp at hlen
    omega
  cases hdrop : es.drop i with
  | nil => exact absurd hdrop hdrop_ne
  | cons e rest =>
    have h2' : EdgeWalk G mid w (e :: rest) := hdrop ▸ h2
    have hsrc : e.src = mid := h2'.head_src
    have he_eq : es[i] = e := by
      have h0 : (es.drop i)[0]'(by rw [hdrop]; exact Nat.succ_pos _) = es[i] := by
        simp [List.getElem_drop]
      rw [← h0]
      simp [hdrop]
    rw [he_eq, hsrc]
    exact ⟨h1, h2'⟩

theorem EdgeWalk.chain_next {G : MultiGraph α ι} {u w : α} {es : List (Edge α ι)}
    (hw : EdgeWalk G u w es) :
    (∀ i (hi : i + 1 < es.length), (es[i]'(by omega)).dst = (es[i + 1]).src) ∧
    (∀ (hne : es ≠ []), (es[es.length - 1]'(Nat.sub_lt (list_length_pos_of_ne_nil hne) (Nat.succ_pos 0))).dst = w) := by
  induction hw with
  | nil =>
    exact ⟨fun _ hi => by simp at hi, fun hne => absurd rfl hne⟩
  | cons _ _ hdst hw' ih =>
    constructor
    · intro i hi
      cases i with
      | zero =>
        cases hw' with
        | nil => simp at hi
        | cons _ hsrc2 _ _ =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact hdst.trans hsrc2.symm
      | succ k =>
        simp only [List.getElem_cons_succ]
        exact ih.1 k (by simp at hi; omega)
    · intro _
      cases hw' with
      | nil =>
        simpa using hdst
      | @cons _ _ _ e2 es2 _ _ _ _ =>
        have hne2 : e2 :: es2 ≠ [] := List.cons_ne_nil e2 es2
        simpa using ih.2 hne2

/-- A simple directed cycle `C = (v_0, ..., v_{m-1})` (`m ≥ 1`) in `G` (`SPEC.md` §1.1). -/
structure SimpleCycle (G : MultiGraph α ι) where
  verts : List α
  edges : List (Edge α ι)
  nonempty : verts ≠ []
  verts_nodup : verts.Nodup
  len_eq : edges.length = verts.length
  edges_in : ∀ e ∈ edges, e ∈ G.edges
  edges_chain : ∀ i (hi : i < edges.length),
    (edges[i]).src = verts[i]'(by omega) ∧
    (edges[i]).dst = verts[(i + 1) % verts.length]'(Nat.mod_lt _ (list_length_pos_of_ne_nil nonempty))

namespace SimpleCycle

theorem length_pos {G : MultiGraph α ι} (C : SimpleCycle G) : 0 < C.verts.length :=
  list_length_pos_of_ne_nil C.nonempty

theorem edges_length_pos {G : MultiGraph α ι} (C : SimpleCycle G) : 0 < C.edges.length := by
  rw [C.len_eq]; exact C.length_pos

theorem edges_nodup {G : MultiGraph α ι} (C : SimpleCycle G) : C.edges.Nodup :=
  nodup_of_getElem_inj fun i j hi hj heq => by
    have h1 := (C.edges_chain i hi).1
    have h2 := (C.edges_chain j hj).1
    have hv : C.verts[i]'(by have := C.len_eq; omega) = C.verts[j]'(by have := C.len_eq; omega) := by
      rw [← h1, ← h2, heq]
    exact getElem_inj_of_nodup C.verts_nodup _ _ hv

theorem edges_endpoints_mem {G : MultiGraph α ι} (C : SimpleCycle G)
    {e : Edge α ι} (he : e ∈ C.edges) : e.src ∈ C.verts ∧ e.dst ∈ C.verts := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨hsrc, hdst⟩ := C.edges_chain i hi
  exact ⟨hsrc ▸ List.getElem_mem _, hdst ▸ List.getElem_mem _⟩

theorem verts_mem_graph {G : MultiGraph α ι} (C : SimpleCycle G)
    {v : α} (hv : v ∈ C.verts) : v ∈ G.verts := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hi' : i < C.edges.length := by rw [C.len_eq]; exact hi
  have he : C.edges[i] ∈ G.edges := C.edges_in _ (List.getElem_mem _)
  have hsrc : (C.edges[i]).src = C.verts[i] := (C.edges_chain i hi').1
  exact hsrc ▸ (G.edges_valid _ he).1

private theorem walk_steps {G : MultiGraph α ι} (C : SimpleCycle G) :
    ∀ k (i : Nat), 1 ≤ k →
      ReachPlus G
        (C.verts[i % C.verts.length]'(Nat.mod_lt _ C.length_pos))
        (C.verts[(i + k) % C.verts.length]'(Nat.mod_lt _ C.length_pos)) := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro i _
    have hpos := C.length_pos
    have hmod_lt : i % C.verts.length < C.edges.length := by
      rw [C.len_eq]; exact Nat.mod_lt _ hpos
    have hadj :
        Adj G
          (C.verts[i % C.verts.length]'(Nat.mod_lt _ hpos))
          (C.verts[(i + 1) % C.verts.length]'(Nat.mod_lt _ hpos)) := by
      refine ⟨C.edges[i % C.verts.length], C.edges_in _ (List.getElem_mem _), ?_, ?_⟩
      · exact (C.edges_chain _ hmod_lt).1
      · have h := (C.edges_chain _ hmod_lt).2
        have hmod : (i % C.verts.length + 1) % C.verts.length = (i + 1) % C.verts.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        simpa [hmod] using h
    cases k with
    | zero => exact ReachPlus.single hadj
    | succ k' =>
      have hrest := ih (i + 1) (Nat.succ_pos _)
      have hassoc : i + 1 + (k' + 1) = i + (k' + 1 + 1) := by omega
      rw [hassoc] at hrest
      exact ReachPlus.step hadj hrest

theorem reachPlus_all {G : MultiGraph α ι} (C : SimpleCycle G)
    {u v : α} (hu : u ∈ C.verts) (hv : v ∈ C.verts) : ReachPlus G u v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hpos := C.length_pos
  have hi_mod : i % C.verts.length = i := Nat.mod_eq_of_lt hi
  by_cases hij : i < j
  · have h := C.walk_steps (j - i) i (by omega)
    have hsum : (i + (j - i)) % C.verts.length = j := by
      have : i + (j - i) = j := by omega
      rw [this, Nat.mod_eq_of_lt hj]
    simpa [hi_mod, hsum] using h
  · have h := C.walk_steps (C.verts.length - i + j) i (by omega)
    have hsum : (i + (C.verts.length - i + j)) % C.verts.length = j := by
      have : i + (C.verts.length - i + j) = j + C.verts.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    simpa [hi_mod, hsum] using h

theorem all_cyclic {G : MultiGraph α ι} (C : SimpleCycle G) {v : α} (hv : v ∈ C.verts) :
    Cyclic G v :=
  C.reachPlus_all hv hv

theorem all_sameSCC {G : MultiGraph α ι} (C : SimpleCycle G)
    {u v : α} (hu : u ∈ C.verts) (hv : v ∈ C.verts) : SameSCC G u v :=
  ⟨(C.reachPlus_all hu hv).toReach, (C.reachPlus_all hv hu).toReach⟩

/-- Cast a simple cycle into any supergraph containing its edges. -/
def mapSubgraph {G₁ G₂ : MultiGraph α ι} (hE : ∀ e ∈ G₁.edges, e ∈ G₂.edges)
    (C : SimpleCycle G₁) : SimpleCycle G₂ where
  verts := C.verts
  edges := C.edges
  nonempty := C.nonempty
  verts_nodup := C.verts_nodup
  len_eq := C.len_eq
  edges_in := fun e he => hE e (C.edges_in e he)
  edges_chain := C.edges_chain

/-- Restrict a simple cycle to `inducedSubgraph G X` when all its vertices satisfy `X`. -/
def toInduced {G : MultiGraph α ι} {X : α → Prop} [DecidablePred X]
    (C : SimpleCycle G) (hX : ∀ v ∈ C.verts, X v) : SimpleCycle (inducedSubgraph G X) where
  verts := C.verts
  edges := C.edges
  nonempty := C.nonempty
  verts_nodup := C.verts_nodup
  len_eq := C.len_eq
  edges_in := fun e he => by
    have ⟨hsrc, hdst⟩ := C.edges_endpoints_mem he
    exact mem_inducedSubgraph_edges.mpr ⟨C.edges_in e he, hX _ hsrc, hX _ hdst⟩
  edges_chain := C.edges_chain

/-- Spanning subgraph `(G.verts, C.edges)` retaining only the edges of cycle `C`. -/
def cycleSubgraph (G : MultiGraph α ι) (C : SimpleCycle G) : MultiGraph α ι where
  verts := G.verts
  edges := C.edges
  verts_nodup := G.verts_nodup
  edges_nodup := C.edges_nodup
  edges_valid := fun e he => G.edges_valid e (C.edges_in e he)

theorem cycleSubgraph_spanning (G : MultiGraph α ι) (C : SimpleCycle G) :
    IsSpanningSubgraph (cycleSubgraph G C) G :=
  ⟨fun _ => Iff.rfl, fun e he => C.edges_in e he⟩

def inCycleSubgraph (G : MultiGraph α ι) (C : SimpleCycle G) :
    SimpleCycle (cycleSubgraph G C) where
  verts := C.verts
  edges := C.edges
  nonempty := C.nonempty
  verts_nodup := C.verts_nodup
  len_eq := C.len_eq
  edges_in := fun _ he => he
  edges_chain := C.edges_chain

end SimpleCycle

private theorem exists_nodup_closed_walk {G : MultiGraph α ι} {v : α}
    {es : List (Edge α ι)} (hne : es ≠ []) (hw : EdgeWalk G v v es) :
    ∃ es', es' ≠ [] ∧ EdgeWalk G v v es' ∧ (es'.map Edge.src).Nodup := by
  generalize hlen : es.length = n
  induction n using Nat.strongRecOn generalizing es with
  | ind n ih =>
    by_cases hnd : (es.map Edge.src).Nodup
    · exact ⟨es, hne, hw, hnd⟩
    · obtain ⟨i, j, hij, hi, hj, heq⟩ := exists_dup_indices_of_not_nodup hnd
      simp only [List.length_map, List.getElem_map] at hi hj heq
      have hsi := hw.split_at hi
      have hsj := hw.split_at hj
      have hw' : EdgeWalk G v v (es.take i ++ es.drop j) := by
        have h2 : EdgeWalk G (es[i]).src v (es.drop j) := heq ▸ hsj.2
        exact hsi.1.append h2
      have hlen_lt : (es.take i ++ es.drop j).length < n := by
        simp only [List.length_append, List.length_take, List.length_drop]
        omega
      have hne' : es.take i ++ es.drop j ≠ [] := by
        intro hnil
        have hl := congrArg List.length hnil
        simp only [List.length_append, List.length_take, List.length_drop, List.length_nil] at hl
        omega
      exact ih _ hlen_lt hne' hw' rfl

/-- Any cyclic vertex `v` (`v ->^+_G v`) lies on at least one simple directed cycle `C` of `G`. -/
theorem exists_simpleCycle_through_of_cyclic {G : MultiGraph α ι} {v : α}
    (hcyc : Cyclic G v) : ∃ C : SimpleCycle G, v ∈ C.verts := by
  obtain ⟨es0, hne0, hw0⟩ := EdgeWalk.of_reachPlus hcyc
  obtain ⟨es, hne, hw, hnd⟩ := exists_nodup_closed_walk hne0 hw0
  have hvs_ne : es.map Edge.src ≠ [] := by
    intro hnil; apply hne; exact List.map_eq_nil_iff.mp hnil
  have hchain := hw.chain_next
  let C : SimpleCycle G := {
    verts := es.map Edge.src
    edges := es
    nonempty := hvs_ne
    verts_nodup := hnd
    len_eq := by simp
    edges_in := fun e he => hw.mem_edges he
    edges_chain := fun i hi => by
      constructor
      · simp
      · simp only [List.length_map, List.getElem_map]
        by_cases hlast : i + 1 < es.length
        · have hmod : (i + 1) % es.length = i + 1 := Nat.mod_eq_of_lt hlast
          simpa [hmod] using hchain.1 i hlast
        · have heq_len : i + 1 = es.length := by omega
          have hmod : (i + 1) % es.length = 0 := by rw [heq_len, Nat.mod_self]
          have hi_last : i = es.length - 1 := by omega
          have hdst_v : (es[i]).dst = v := by
            simpa [hi_last] using hchain.2 hne
          have hpos_es : 0 < es.length := list_length_pos_of_ne_nil hne
          have hidx_eq : es[(i + 1) % es.length]'(Nat.mod_lt _ hpos_es) = es[0]'hpos_es := by
            congr 1
          have h0_src : (es[0]'hpos_es).src = v := by
            cases es with
            | nil => exact absurd rfl hne
            | cons e0 rest => exact hw.head_src
          rw [hidx_eq, h0_src]
          exact hdst_v
  }
  refine ⟨C, ?_⟩
  cases es with
  | nil => exact absurd rfl hne
  | cons e0 rest =>
    have h0 : e0.src = v := hw.head_src
    simp [C, h0]

theorem isDAG_iff_no_simpleCycle (G : MultiGraph α ι) :
    IsDAG G ↔ (SimpleCycle G → False) := by
  constructor
  · intro hdag C
    cases hv : C.verts with
    | nil => exact C.nonempty hv
    | cons v rest =>
      have hmem : v ∈ C.verts := hv ▸ List.mem_cons_self ..
      exact hdag v (C.all_cyclic hmem)
  · intro hno v hcyc
    obtain ⟨C, _⟩ := exists_simpleCycle_through_of_cyclic hcyc
    exact hno C

theorem isDFVS_iff_hits_all_simpleCycles (G : MultiGraph α ι) (W : α → Prop) [DecidablePred W] :
    IsDFVS G W ↔ ∀ C : SimpleCycle G, ∃ w ∈ C.verts, W w := by
  unfold IsDFVS
  rw [isDAG_iff_no_simpleCycle]
  constructor
  · intro hno C
    exact Classical.byContradiction fun hmiss => by
      have hall : ∀ v ∈ C.verts, ¬ W v := fun v hv hw => hmiss ⟨v, hv, hw⟩
      exact hno (C.toInduced hall)
  · intro hhit Cind
    let C := Cind.mapSubgraph (inducedSubgraph_isSubgraph G (fun v => ¬ W v)).2
    obtain ⟨w, hw_mem, hw⟩ := hhit C
    have hw_ind : w ∈ (inducedSubgraph G (fun v => ¬ W v)).verts := Cind.verts_mem_graph hw_mem
    exact (mem_inducedSubgraph_verts.mp hw_ind).2 hw

/-! ## 3.2 DFVS Number `tauDFVS(G)` Existence & Minimality (`SPEC.md` §1.1 & Cor. 4.1) -/

theorem isDFVS_all_verts (G : MultiGraph α ι) : IsDFVS G (fun v => v ∈ G.verts) := by
  intro v hcyc
  have hv := hcyc.src_mem
  have ⟨h1, h2⟩ := mem_inducedSubgraph_verts.mp hv
  exact h2 h1

theorem exists_dfvs_card (G : MultiGraph α ι) :
    ∃ k, ∃ (W : α → Prop) (_ : DecidablePred W), IsDFVS G W ∧ card G W = k :=
  ⟨card G (fun v => v ∈ G.verts), fun v => v ∈ G.verts, inferInstance, isDFVS_all_verts G, rfl⟩

/-- Minimum cardinality `τ_DFVS(G)` of a Directed Feedback Vertex Set of `G` (`SPEC.md` §1.1). -/
noncomputable def tauDFVS (G : MultiGraph α ι) : Nat :=
  leastNat (exists_dfvs_card G)

theorem tauDFVS_le {G : MultiGraph α ι} {W : α → Prop} [DecidablePred W]
    (h : IsDFVS G W) : tauDFVS G ≤ card G W :=
  leastNat_le (exists_dfvs_card G) ⟨W, inferInstance, h, rfl⟩

theorem exists_min_dfvs (G : MultiGraph α ι) :
    ∃ (W : α → Prop) (_ : DecidablePred W), IsDFVS G W ∧ card G W = tauDFVS G :=
  leastNat_spec (exists_dfvs_card G)

theorem tauDFVS_eq_of_bounds {G : MultiGraph α ι} {k : Nat}
    (hlb : ∀ (W : α → Prop) [DecidablePred W], IsDFVS G W → k ≤ card G W)
    (hub : ∃ (W : α → Prop) (_ : DecidablePred W), IsDFVS G W ∧ card G W = k) :
    tauDFVS G = k := by
  obtain ⟨Wopt, hdec, hdfvs, hcard⟩ := hub
  have hle : tauDFVS G ≤ k := hcard ▸ tauDFVS_le hdfvs
  obtain ⟨Wmin, hdecMin, hdfvsMin, hcardMin⟩ := exists_min_dfvs G
  have hge : k ≤ tauDFVS G := hcardMin ▸ hlb Wmin hdfvsMin
  omega

end CyclesAndDFVS

/-! ## 3.3 Lemma 2.0 (Cycle Homogeneity in `G_T`), Theorem 2.1a/b, and Lemma 2.2 -/

section TypeGraphAndEdgeAddition

/-- Graph-level non-circular (I6) type-graph soundness predicate (`SPEC.md` §1.4 I6(1)-(2))
    incorporating primitive-leaf nesting depth `d`, single-inheritance subtype paths, and
    universal `v_top` simulation `≼_T`. -/
def TypeGraphSound (TG : TypeGraph) (G : MultiGraph ObjId SlotId) (tyOf : ObjId → TypeId) : Prop :=
  (∀ e ∈ G.edges, TG.isPrimLeaf (tyOf e.src) = true →
    TG.isPrimLeaf (tyOf e.dst) = true ∧ TG.primDepth (tyOf e.dst) < TG.primDepth (tyOf e.src)) ∧
  (∀ e ∈ G.edges, TG.isPrimLeaf (tyOf e.dst) = false →
    TG.isPrimLeaf (tyOf e.src) = false ∧
    ∃ b_s ∈ TG.graph.verts,
      Adj TG.graph (TG.alpha (tyOf e.src)) b_s ∧
      TG.SimulatedBy (TG.alpha (tyOf e.dst)) b_s)

theorem WF.toTypeGraphSound {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ) :
    TypeGraphSound TG (σ.G_heap TG)
      (fun o => match σ.heap o with | some r => r.ty | none => TG.vTop) := by
  constructor
  · intro e he hp_src
    have ⟨hsrc_mem, hdst_mem⟩ := (σ.G_heap TG).edges_valid e he
    have hsome_u : (σ.heap e.src).isSome := (σ.heap_dom e.src).mpr hsrc_mem
    have hsome_v : (σ.heap e.dst).isSome := (σ.heap_dom e.dst).mpr hdst_mem
    cases hu : σ.heap e.src with
    | none => simp [hu] at hsome_u
    | some ru =>
      cases hv : σ.heap e.dst with
      | none => simp [hv] at hsome_v
      | some rv =>
        simp only [hu, hv] at hp_src ⊢
        exact hwf.i6_prim_leaf_closure e he ru rv hu hv hp_src
  · intro e he hnp_dst
    have ⟨hsrc_mem, hdst_mem⟩ := (σ.G_heap TG).edges_valid e he
    have hsome_u : (σ.heap e.src).isSome := (σ.heap_dom e.src).mpr hsrc_mem
    have hsome_v : (σ.heap e.dst).isSome := (σ.heap_dom e.dst).mpr hdst_mem
    cases hu : σ.heap e.src with
    | none => simp [hu] at hsome_u
    | some ru =>
      cases hv : σ.heap e.dst with
      | none => simp [hv] at hsome_v
      | some rv =>
        simp only [hu, hv] at hnp_dst ⊢
        exact hwf.i6_type_graph e he ru rv hu hv hnp_dst

private theorem typeGraph_walk_cycle {TG : TypeGraph} {G : MultiGraph ObjId SlotId}
    {tyOf : ObjId → TypeId} (hsound : TypeGraphSound TG G tyOf)
    (C : SimpleCycle G) :
    (∀ v ∈ C.verts, TG.isPrimLeaf (tyOf v) = false) ∧
    (∀ u ∈ C.verts, ∀ v ∈ C.verts, ReachPlus TG.graph (TG.alpha (tyOf u)) (TG.alpha (tyOf v))) := by
  have hall_np : ∀ v ∈ C.verts, TG.isPrimLeaf (tyOf v) = false := by
    intro v hv
    obtain ⟨i0, hi0, rfl⟩ := List.mem_iff_getElem.mp hv
    cases hp0 : TG.isPrimLeaf (tyOf C.verts[i0]) with
    | false => rfl
    | true =>
      -- Primitive-leaf closure `(I6.1)` yields strictly decreasing `primDepth` around `C`, contradiction!
      have hdesc : ∀ k, 1 ≤ k →
          TG.isPrimLeaf (tyOf (C.verts[(i0 + k) % C.verts.length]'(Nat.mod_lt _ C.length_pos))) = true ∧
          TG.primDepth (tyOf (C.verts[(i0 + k) % C.verts.length]'(Nat.mod_lt _ C.length_pos))) <
          TG.primDepth (tyOf (C.verts[i0])) := by
        intro k
        induction k with
        | zero => intro h; omega
        | succ k ih =>
          intro _
          have hpos := C.length_pos
          cases k with
          | zero =>
            have hi0' : i0 < C.edges.length := by rw [C.len_eq]; exact hi0
            have he := C.edges_in _ (List.getElem_mem hi0')
            have ⟨hsrc, hdst⟩ := C.edges_chain i0 hi0'
            have hstep := hsound.1 _ he (hsrc.symm ▸ hp0)
            simpa [hsrc, hdst] using hstep
          | succ k' =>
            have ⟨hp_prev, hd_prev⟩ := ih (Nat.succ_pos _)
            let idx := (i0 + (k' + 1)) % C.verts.length
            have hidx_lt : idx < C.edges.length := by rw [C.len_eq]; exact Nat.mod_lt _ hpos
            have he := C.edges_in _ (List.getElem_mem hidx_lt)
            have ⟨hsrc, hdst⟩ := C.edges_chain idx hidx_lt
            have hstep := hsound.1 _ he (hsrc.symm ▸ hp_prev)
            have hmod_eq : (idx + 1) % C.verts.length = (i0 + (k' + 1 + 1)) % C.verts.length := by
              show ((i0 + (k' + 1)) % C.verts.length + 1) % C.verts.length = _
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : i0 + (k' + 1) + 1 = i0 + (k' + 1 + 1) := by omega
              rw [this]
            have hp_next :
                TG.isPrimLeaf (tyOf (C.verts[(i0 + (k' + 1 + 1)) % C.verts.length]'(Nat.mod_lt _ hpos))) = true := by
              simpa [hdst, hmod_eq] using hstep.1
            have hd_next :
                TG.primDepth (tyOf (C.verts[(i0 + (k' + 1 + 1)) % C.verts.length]'(Nat.mod_lt _ hpos))) <
                TG.primDepth (tyOf (C.verts[idx]'(Nat.mod_lt _ hpos))) := by
              simpa [hsrc, hdst, hmod_eq] using hstep.2
            exact ⟨hp_next, Nat.lt_trans hd_next hd_prev⟩
      have hloop := (hdesc C.verts.length C.length_pos).2
      have hmod_back : (i0 + C.verts.length) % C.verts.length = i0 := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi0]
      simp only [hmod_back] at hloop
      exact absurd hloop (Nat.lt_irrefl _)
  have hsteps : ∀ k (i : Nat), 1 ≤ k →
      ReachPlus TG.graph
        (TG.alpha (tyOf (C.verts[i % C.verts.length]'(Nat.mod_lt _ C.length_pos))))
        (TG.alpha (tyOf (C.verts[(i + k) % C.verts.length]'(Nat.mod_lt _ C.length_pos)))) := by
    intro k
    induction k with
    | zero => intro _ h; omega
    | succ k ih =>
      intro i _
      have hpos := C.length_pos
      have hmod_lt : i % C.verts.length < C.edges.length := by
        rw [C.len_eq]; exact Nat.mod_lt _ hpos
      have he := C.edges_in _ (List.getElem_mem hmod_lt)
      have ⟨hsrc, hdst⟩ := C.edges_chain _ hmod_lt
      have hdst_np : TG.isPrimLeaf (tyOf (C.edges[i % C.verts.length]).dst) = false :=
        hall_np _ (hdst ▸ List.getElem_mem _)
      obtain ⟨_, b_s, _, hadj, hsim⟩ := hsound.2 _ he hdst_np
      have hstep_raw : ReachPlus TG.graph
          (TG.alpha (tyOf (C.edges[i % C.verts.length]).src))
          (TG.alpha (tyOf (C.edges[i % C.verts.length]).dst)) :=
        ReachPlus.of_adj_reach hadj (TG.sim1_subtype_universal_path hsim (TG.alpha_mem _ hdst_np))
      have hmod_eq : (i % C.verts.length + 1) % C.verts.length = (i + 1) % C.verts.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hstep :
          ReachPlus TG.graph
            (TG.alpha (tyOf (C.verts[i % C.verts.length]'(Nat.mod_lt _ hpos))))
            (TG.alpha (tyOf (C.verts[(i + 1) % C.verts.length]'(Nat.mod_lt _ hpos)))) := by
        simpa [hsrc, hdst, hmod_eq] using hstep_raw
      cases k with
      | zero => exact hstep
      | succ k' =>
        have hrest := ih (i + 1) (Nat.succ_pos _)
        have hassoc : i + 1 + (k' + 1) = i + (k' + 1 + 1) := by omega
        rw [hassoc] at hrest
        exact hstep.trans hrest
  refine ⟨hall_np, ?_⟩
  intro u hu v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hi_mod : i % C.verts.length = i := Nat.mod_eq_of_lt hi
  by_cases hij : i < j
  · have h := hsteps (j - i) i (by omega)
    have hsum : (i + (j - i)) % C.verts.length = j := by
      have : i + (j - i) = j := by omega
      rw [this, Nat.mod_eq_of_lt hj]
    simpa [hi_mod, hsum] using h
  · have h := hsteps (C.verts.length - i + j) i (by omega)
    have hsum : (i + (C.verts.length - i + j)) % C.verts.length = j := by
      have : i + (C.verts.length - i + j) = j + C.verts.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    simpa [hi_mod, hsum] using h

/-- **Lemma 2.0 (Cycle Homogeneity in `G_T` — Graph Form)**:
    Under `(I6)` (including single-inheritance subtype paths and `v_top`), every vertex on any
    directed strong cycle `C` is non-leaf, satisfies `MayCycle = true`, and all vertices of `C`
    map to a single non-trivial SCC of `G_T`. -/
theorem lemma_2_0_cycle_homogeneity_graph {TG : TypeGraph} {G : MultiGraph ObjId SlotId}
    {tyOf : ObjId → TypeId} (hsound : TypeGraphSound TG G tyOf) (C : SimpleCycle G) :
    (∀ v ∈ C.verts,
      TG.isPrimLeaf (tyOf v) = false ∧
      TG.isLeaf (tyOf v) = false ∧
      TG.MayCycle (tyOf v) = true) ∧
    (∀ u ∈ C.verts, ∀ v ∈ C.verts,
      TG.sccId (TG.alpha (tyOf u)) = TG.sccId (TG.alpha (tyOf v)) ∧
      TG.isCyclicScc (TG.sccId (TG.alpha (tyOf u))) = true) := by
  obtain ⟨hall_np, hreach⟩ := typeGraph_walk_cycle hsound C
  constructor
  · intro v hv
    have hnp := hall_np v hv
    have hcyc : Cyclic TG.graph (TG.alpha (tyOf v)) := hreach v hv v hv
    have hmay : TG.MayCycle (tyOf v) = true := (TG.mayCycle_eq_true_iff _).mpr ⟨hnp, hcyc⟩
    have hnl : TG.isLeaf (tyOf v) = false := by
      cases hl : TG.isLeaf (tyOf v) with
      | false => rfl
      | true => exact absurd hcyc (TG.leaf_no_cyclic_reach _ hl hnp _ (Reach.refl _))
    exact ⟨hnp, hnl, hmay⟩
  · intro u hu v hv
    have hnpu := hall_np u hu
    have hnpv := hall_np v hv
    have hsame : SameSCC TG.graph (TG.alpha (tyOf u)) (TG.alpha (tyOf v)) :=
      ⟨(hreach u hu v hv).toReach, (hreach v hv u hu).toReach⟩
    have hscc := (TG.scc_spec _ (TG.alpha_mem _ hnpu) _ (TG.alpha_mem _ hnpv)).mpr hsame
    have hcyc := (TG.isCyclic_spec _ (TG.alpha_mem _ hnpu)).mpr (hreach u hu u hu)
    exact ⟨hscc, hcyc⟩

/-- **Lemma 2.0 (Cycle Homogeneity in `G_T` — `SafeState` Form)** (`SPEC.md` §3.1). -/
theorem lemma_2_0_cycle_homogeneity {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    (C : SimpleCycle (σ.G_heap TG)) :
    (∀ v ∈ C.verts,
      σ.isCycObj TG v = true ∧
      ∃ rv, σ.heap v = some rv ∧ TG.isLeaf rv.ty = false ∧ TG.MayCycle rv.ty = true) ∧
    (∀ u ∈ C.verts, ∀ v ∈ C.verts, ∀ ru rv,
      σ.heap u = some ru → σ.heap v = some rv →
      TG.sccId (TG.alpha ru.ty) = TG.sccId (TG.alpha rv.ty) ∧
      TG.isCyclicScc (TG.sccId (TG.alpha ru.ty)) = true) := by
  let tyOf := fun o => match σ.heap o with | some r => r.ty | none => TG.vTop
  obtain ⟨hverts, hsccs⟩ := lemma_2_0_cycle_homogeneity_graph hwf.toTypeGraphSound C
  constructor
  · intro v hv
    have hv_live : v ∈ σ.liveIds := C.verts_mem_graph hv
    have hsome : (σ.heap v).isSome := (σ.heap_dom v).mpr hv_live
    cases hrv : σ.heap v with
    | none => simp [hrv] at hsome
    | some rv =>
      have ⟨_, hnl, hmay⟩ := hverts v hv
      simp only [hrv] at hnl hmay
      exact ⟨by simp [SafeState.isCycObj, hrv, hmay], rv, rfl, hnl, hmay⟩
  · intro u hu v hv ru rv hru hrv
    have h := hsccs u hu v hv
    simpa [tyOf, hru, hrv] using h

/-- **Theorem 2.1a(1) (Unconditional Witness Restoration)** (`SPEC.md` §3.2):
    Inserting edge `(u, s, y)` into `G` while adding source `u` to DFVS `W` unconditionally
    preserves `IsDFVS`. -/
theorem theorem_2_1a_unconditional_restoration {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {G : MultiGraph α ι} {W : α → Prop} [DecidablePred W]
    (hdfvs : IsDFVS G W) {e : Edge α ι}
    (hsrc : e.src ∈ G.verts) (hdst : e.dst ∈ G.verts) :
    IsDFVS (addEdge G e hsrc hdst) (fun x => W x ∨ x = e.src) := by
  rw [isDFVS_iff_hits_all_simpleCycles] at hdfvs ⊢
  intro C
  by_cases hmem_e : e ∈ C.edges
  · have hsrc_in : e.src ∈ C.verts := (C.edges_endpoints_mem hmem_e).1
    exact ⟨e.src, hsrc_in, Or.inr rfl⟩
  · have hsub : ∀ e' ∈ C.edges, e' ∈ G.edges := by
      intro e' he'
      cases mem_addEdge_edges.mp (C.edges_in e' he') with
      | inl heq => exact absurd (heq ▸ he') hmem_e
      | inr hin => exact hin
    let C_old : SimpleCycle G := {
      verts := C.verts
      edges := C.edges
      nonempty := C.nonempty
      verts_nodup := C.verts_nodup
      len_eq := C.len_eq
      edges_in := hsub
      edges_chain := C.edges_chain
    }
    obtain ⟨w, hw_mem, hw⟩ := hdfvs C_old
    exact ⟨w, hw_mem, Or.inl hw⟩

/-- **Theorem 2.1a(2) (Necessary Pre-Store Conditions C1, C2, C3)** (`SPEC.md` §3.2):
    If adding strong edge `e = (u, s, y)` to a DFVS-covered graph `G` breaks `IsDFVS(G', W)`,
    then there exists a simple cycle `C` in `G'` avoiding `W` through `e`, and all three
    pre-store conditions (C1), (C2), (C3) hold simultaneously in `G`. -/
theorem theorem_2_1a_necessary_conditions {TG : TypeGraph} {G : MultiGraph ObjId SlotId}
    {tyOf : ObjId → TypeId} {W : ObjId → Prop} [DecidablePred W]
    (hdfvs : IsDFVS G W) {u y : ObjId} {s : SlotId}
    (hsrc : u ∈ G.verts) (hdst : y ∈ G.verts)
    (hsound' : TypeGraphSound TG (addEdge G ⟨u, s, y⟩ hsrc hdst) tyOf)
    (hbreak : ¬ IsDFVS (addEdge G ⟨u, s, y⟩ hsrc hdst) W) :
    let G' := addEdge G ⟨u, s, y⟩ hsrc hdst
    (∃ C : SimpleCycle G', ⟨u, s, y⟩ ∈ C.edges ∧ ∀ v ∈ C.verts, ¬ W v) ∧
    -- (C1) Same non-trivial SCC in `G_T`
    (TG.sccId (TG.alpha (tyOf u)) = TG.sccId (TG.alpha (tyOf y)) ∧
     TG.isCyclicScc (TG.sccId (TG.alpha (tyOf u))) = true) ∧
    -- (C2) `u = y ∨ inDeg G u ≥ 1`
    (u = y ∨ 1 ≤ inDeg G u) ∧
    -- (C3) `u = y ∨ (¬ isLeaf y ∧ outDeg G y ≥ 1)`
    (u = y ∨ (TG.isLeaf (tyOf y) = false ∧ 1 ≤ outDeg G y)) := by
  intro G'
  have hnot_all : ¬ ∀ C : SimpleCycle G', ∃ w ∈ C.verts, W w := by
    intro hall
    exact hbreak ((isDFVS_iff_hits_all_simpleCycles G' W).mpr hall)
  have hex : ∃ C : SimpleCycle G', ∀ v ∈ C.verts, ¬ W v :=
    Classical.byContradiction fun hno => hnot_all fun C =>
      Classical.byContradiction fun hmiss =>
        hno ⟨C, fun v hv hw => hmiss ⟨v, hv, hw⟩⟩
  obtain ⟨C, havoid⟩ := hex
  have he_in : ⟨u, s, y⟩ ∈ C.edges :=
    Classical.byContradiction fun hnot => by
      have hsub : ∀ e' ∈ C.edges, e' ∈ G.edges := by
        intro e' he'
        cases mem_addEdge_edges.mp (C.edges_in e' he') with
        | inl heq => exact absurd (heq ▸ he') hnot
        | inr hin => exact hin
      let C_old : SimpleCycle G := {
        verts := C.verts
        edges := C.edges
        nonempty := C.nonempty
        verts_nodup := C.verts_nodup
        len_eq := C.len_eq
        edges_in := hsub
        edges_chain := C.edges_chain
      }
      obtain ⟨w, hw_mem, hw⟩ := (isDFVS_iff_hits_all_simpleCycles G W).mp hdfvs C_old
      exact havoid w hw_mem hw
  have ⟨hu_in, hy_in⟩ := C.edges_endpoints_mem he_in
  obtain ⟨hverts_ty, hsccs_ty⟩ := lemma_2_0_cycle_homogeneity_graph hsound' C
  have hC1 := hsccs_ty u hu_in y hy_in
  have hy_nonleaf : TG.isLeaf (tyOf y) = false := (hverts_ty y hy_in).2.1
  obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp he_in
  have hchain_k := C.edges_chain k hk
  rw [hek] at hchain_k
  have hu_eq : u = C.verts[k]'(by have := C.len_eq; omega) := hchain_k.1
  have hy_eq : y = C.verts[(k + 1) % C.verts.length]'(Nat.mod_lt _ C.length_pos) := hchain_k.2
  have hC2_C3 : (u = y ∨ 1 ≤ inDeg G u) ∧ (u = y ∨ (TG.isLeaf (tyOf y) = false ∧ 1 ≤ outDeg G y)) := by
    by_cases hm1 : C.verts.length = 1
    · have hk0 : k = 0 := by have := C.len_eq; omega
      have hmod0 : (k + 1) % C.verts.length = 0 := by rw [hk0, hm1]
      have hv_eq : C.verts[k]'(by have := C.len_eq; omega) =
          C.verts[(k + 1) % C.verts.length]'(Nat.mod_lt _ C.length_pos) := by
        congr 1
        omega
      have huy : u = y := hu_eq.trans (hv_eq.trans hy_eq.symm)
      exact ⟨Or.inl huy, Or.inl huy⟩
    · have hm2 : 2 ≤ C.verts.length := by have := C.length_pos; omega
      have hlen_eq := C.len_eq
      -- Next edge `k' = (k + 1) % m` leaves `y` and differs from `(u, s, y)` since `y ≠ u`.
      let kNext := (k + 1) % C.verts.length
      have hkNext_lt : kNext < C.edges.length := by rw [hlen_eq]; exact Nat.mod_lt _ C.length_pos
      have hk_ne_kNext : k ≠ kNext := by
        intro heq
        have : (k + 1) % C.verts.length = k := heq.symm
        by_cases hlt : k + 1 < C.verts.length
        · rw [Nat.mod_eq_of_lt hlt] at this; omega
        · have hk_top : k + 1 = C.verts.length := by omega
          rw [hk_top, Nat.mod_self] at this; omega
      have huy_ne : u ≠ y := by
        intro heq
        have hv_eq : C.verts[k]'(by omega) = C.verts[kNext]'(Nat.mod_lt _ C.length_pos) :=
          hu_eq.symm.trans (heq.trans hy_eq)
        exact hk_ne_kNext (getElem_inj_of_nodup C.verts_nodup _ _ hv_eq)
      have heNext_chain := C.edges_chain kNext hkNext_lt
      have heNext_src : (C.edges[kNext]).src = y := by
        rw [heNext_chain.1, hy_eq]
      have heNext_ne : C.edges[kNext] ≠ ⟨u, s, y⟩ := by
        intro heq
        have : (C.edges[kNext]).src = u := by rw [heq]
        exact huy_ne (this.symm.trans heNext_src)
      have heNext_G : C.edges[kNext] ∈ G.edges := by
        cases mem_addEdge_edges.mp (C.edges_in _ (List.getElem_mem hkNext_lt)) with
        | inl h => exact absurd h heNext_ne
        | inr h => exact h
      have hout : 1 ≤ outDeg G y := (outDeg_pos_iff G y).mpr ⟨_, heNext_G, heNext_src⟩
      -- Previous edge `kPrev = (k + m - 1) % m` enters `u` and differs from `(u, s, y)`.
      let kPrev := (k + C.verts.length - 1) % C.verts.length
      have hkPrev_lt : kPrev < C.edges.length := by rw [hlen_eq]; exact Nat.mod_lt _ C.length_pos
      have hkPrev_ne_k : kPrev ≠ k := by
        intro heq
        have hstep : (kPrev + 1) % C.verts.length = k % C.verts.length := by
          have : kPrev = (k + C.verts.length - 1) % C.verts.length := rfl
          rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hsub : k + C.verts.length - 1 + 1 = k + C.verts.length := by omega
          rw [hsub, Nat.add_mod_right]
        rw [heq] at hstep
        have hk_mod : k % C.verts.length = k := Nat.mod_eq_of_lt (by omega)
        rw [hk_mod] at hstep
        exact hk_ne_kNext hstep.symm
      have hePrev_chain := C.edges_chain kPrev hkPrev_lt
      have hprev_succ : (kPrev + 1) % C.verts.length = k := by
        have : kPrev = (k + C.verts.length - 1) % C.verts.length := rfl
        rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsub : k + C.verts.length - 1 + 1 = k + C.verts.length := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hePrev_dst : (C.edges[kPrev]).dst = u := by
        rw [hePrev_chain.2, hu_eq]
        simp [hprev_succ]
      have hePrev_ne : C.edges[kPrev] ≠ ⟨u, s, y⟩ := by
        intro heq
        have hsrc_eq : (C.edges[kPrev]).src = u := by rw [heq]
        have hv_eq : C.verts[kPrev]'(Nat.mod_lt _ C.length_pos) = C.verts[k]'(by omega) :=
          hePrev_chain.1.symm.trans (hsrc_eq.trans hu_eq)
        exact hkPrev_ne_k (getElem_inj_of_nodup C.verts_nodup _ _ hv_eq)
      have hePrev_G : C.edges[kPrev] ∈ G.edges := by
        cases mem_addEdge_edges.mp (C.edges_in _ (List.getElem_mem hkPrev_lt)) with
        | inl h => exact absurd h hePrev_ne
        | inr h => exact h
      have hin : 1 ≤ inDeg G u := (inDeg_pos_iff G u).mpr ⟨_, hePrev_G, hePrev_dst⟩
      exact ⟨Or.inr hin, Or.inr ⟨hy_nonleaf, hout⟩⟩
  exact ⟨⟨C, he_in, havoid⟩, hC1, hC2_C3.1, hC2_C3.2⟩

/-- **Subtype-Quantified `DiffScc` Soundness (ADR 0015 §5.1 / R6)**:
    If runtime receiver `ty_u <: T_recv` and runtime value `ty_y <: T_val` traverse static type
    `T_val` (`alpha(ty_u) ->^+_{G_T} alpha(T_val)` via the field edge + subtype path), and
    every subtype `R' <: T_recv` satisfies the subtype-quantified `DiffScc` check against `T_val`,
    then (C1) is falsified (`ty_u` and `ty_y` cannot share a cyclic SCC of `G_T`). -/
theorem subtype_diffScc_falsifies_C1 {TG : TypeGraph}
    {ty_u ty_y T_recv T_val : TypeId}
    (hsub_u : TG.IsSubtype ty_u T_recv)
    (hsub_y : TG.IsSubtype ty_y T_val)
    (hnp_u : TG.isPrimLeaf ty_u = false)
    (hnp_y : TG.isPrimLeaf ty_y = false)
    (hnp_val : TG.isPrimLeaf T_val = false)
    (hfield_reach : ReachPlus TG.graph (TG.alpha ty_u) (TG.alpha T_val))
    (hdiff : ∀ R', TG.IsSubtype R' T_recv →
      ¬ (TG.isCyclicScc (TG.sccId (TG.alpha R')) = true ∧
         TG.isCyclicScc (TG.sccId (TG.alpha T_val)) = true ∧
         TG.sccId (TG.alpha R') = TG.sccId (TG.alpha T_val))) :
    ¬ (TG.sccId (TG.alpha ty_u) = TG.sccId (TG.alpha ty_y) ∧
       TG.isCyclicScc (TG.sccId (TG.alpha ty_u)) = true) := by
  rintro ⟨hscc_uy, hcyc_u⟩
  have hsame_uy : SameSCC TG.graph (TG.alpha ty_u) (TG.alpha ty_y) :=
    (TG.scc_spec _ (TG.alpha_mem _ hnp_u) _ (TG.alpha_mem _ hnp_y)).mp hscc_uy
  have hval_to_y : Reach TG.graph (TG.alpha T_val) (TG.alpha ty_y) :=
    TG.subtype_reach hsub_y
  have hsame_u_val : SameSCC TG.graph (TG.alpha ty_u) (TG.alpha T_val) :=
    ⟨hfield_reach.toReach, hval_to_y.trans hsame_uy.2⟩
  have hscc_u_val : TG.sccId (TG.alpha ty_u) = TG.sccId (TG.alpha T_val) :=
    (TG.scc_spec _ (TG.alpha_mem _ hnp_u) _ (TG.alpha_mem _ hnp_val)).mpr hsame_u_val
  have hcyc_val : TG.isCyclicScc (TG.sccId (TG.alpha T_val)) = true := hscc_u_val ▸ hcyc_u
  exact hdiff ty_u hsub_u ⟨hcyc_u, hcyc_val, hscc_u_val⟩

private theorem list_exists_max {α : Type} (xs : List α) (hne : xs ≠ []) (f : α → Nat) :
    ∃ x ∈ xs, ∀ y ∈ xs, f y ≤ f x := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
      cases List.mem_cons.mp hy with
      | inl h => subst h; exact Nat.le_refl _
      | inr h => cases h
    | cons b t' =>
      obtain ⟨m, hm, hmax⟩ := ih (List.cons_ne_nil b t')
      by_cases hle : f m ≤ f a
      · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
        cases List.mem_cons.mp hy with
        | inl h => subst h; exact Nat.le_refl _
        | inr h => exact Nat.le_trans (hmax y h) hle
      · refine ⟨m, List.mem_cons_of_mem a hm, fun y hy => ?_⟩
        cases List.mem_cons.mp hy with
        | inl h => subst h; omega
        | inr h => exact hmax y h

/-- **Theorem 2.1b (Trace-Level Store-Side Last-Written-Edge Lemma)** (`SPEC.md` §3.2):
    Along any single-threaded trace where each edge `e ∈ C.edges` of a cycle `C` at step `t`
    was written at a strictly distinct step `τ(e) ∈ {1, ..., t}` and persists thereafter, the
    unique edge `e* = (u, s, y) ∈ C.edges` maximizing `τ` satisfies (C1), (C2), and (C3) in the
    pre-store state `σ_{τ(e*) - 1}`. -/
theorem theorem_2_1b_trace_last_written_edge {TG : TypeGraph}
    (G_step : Nat → MultiGraph ObjId SlotId)
    (tyOf : ObjId → TypeId)
    {t : Nat} (C : SimpleCycle (G_step t))
    (hsound_t : TypeGraphSound TG (G_step t) tyOf)
    (τ : Edge ObjId SlotId → Nat)
    (hτ_bounds : ∀ e ∈ C.edges, 1 ≤ τ e ∧ τ e ≤ t)
    (hτ_inj : ∀ e₁ ∈ C.edges, ∀ e₂ ∈ C.edges, e₁ ≠ e₂ → τ e₁ ≠ τ e₂)
    (hpersist : ∀ e ∈ C.edges, ∀ k, τ e ≤ k → k ≤ t → e ∈ (G_step k).edges) :
    ∃ eStar ∈ C.edges,
      (∀ e ∈ C.edges, e ≠ eStar → τ e < τ eStar) ∧
      let G_pre := G_step (τ eStar - 1)
      -- (C1)
      (TG.sccId (TG.alpha (tyOf eStar.src)) = TG.sccId (TG.alpha (tyOf eStar.dst)) ∧
       TG.isCyclicScc (TG.sccId (TG.alpha (tyOf eStar.src))) = true) ∧
      -- (C2)
      (eStar.src = eStar.dst ∨ 1 ≤ inDeg G_pre eStar.src) ∧
      -- (C3)
      (eStar.src = eStar.dst ∨ (TG.isLeaf (tyOf eStar.dst) = false ∧ 1 ≤ outDeg G_pre eStar.dst)) := by
  have hne_e : C.edges ≠ [] := by
    intro hnil
    have hl := C.edges_length_pos
    rw [hnil] at hl
    cases hl
  obtain ⟨eStar, heStar_mem, heStar_max⟩ := list_exists_max C.edges hne_e τ
  have hstrict : ∀ e ∈ C.edges, e ≠ eStar → τ e < τ eStar := by
    intro e he hne
    have hle := heStar_max e he
    have hneq := hτ_inj e he eStar heStar_mem hne
    omega
  have hpre_mem : ∀ e ∈ C.edges, e ≠ eStar → e ∈ (G_step (τ eStar - 1)).edges := by
    intro e he hne
    have hlt := hstrict e he hne
    have hbd := hτ_bounds eStar heStar_mem
    exact hpersist e he (τ eStar - 1) (by omega) (by omega)
  obtain ⟨hverts_ty, hsccs_ty⟩ := lemma_2_0_cycle_homogeneity_graph hsound_t C
  have ⟨hsrc_in, hdst_in⟩ := C.edges_endpoints_mem heStar_mem
  have hC1 := hsccs_ty eStar.src hsrc_in eStar.dst hdst_in
  have hdst_nl := (hverts_ty eStar.dst hdst_in).2.1
  obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp heStar_mem
  have hchain_k := C.edges_chain k hk
  rw [hek] at hchain_k
  refine ⟨eStar, heStar_mem, hstrict, hC1, ?_⟩
  by_cases hm1 : C.verts.length = 1
  · have hk0 : k = 0 := by have := C.len_eq; omega
    have hmod0 : (k + 1) % C.verts.length = 0 := by rw [hk0, hm1]
    have hv_eq : C.verts[k]'(by have := C.len_eq; omega) =
        C.verts[(k + 1) % C.verts.length]'(Nat.mod_lt _ C.length_pos) := by
      congr 1
      omega
    have heq : eStar.src = eStar.dst := hchain_k.1.trans (hv_eq.trans hchain_k.2.symm)
    exact ⟨Or.inl heq, Or.inl heq⟩
  · have hm2 : 2 ≤ C.verts.length := by have := C.length_pos; omega
    have hlen_eq := C.len_eq
    let kNext := (k + 1) % C.verts.length
    have hkNext_lt : kNext < C.edges.length := by rw [hlen_eq]; exact Nat.mod_lt _ C.length_pos
    have hk_ne_kNext : k ≠ kNext := by
      intro heq
      have : (k + 1) % C.verts.length = k := heq.symm
      by_cases hlt : k + 1 < C.verts.length
      · rw [Nat.mod_eq_of_lt hlt] at this; omega
      · have hk_top : k + 1 = C.verts.length := by omega
        rw [hk_top, Nat.mod_self] at this; omega
    have hsrc_ne_dst : eStar.src ≠ eStar.dst := by
      intro heq
      have hv_eq : C.verts[k]'(by omega) = C.verts[kNext]'(Nat.mod_lt _ C.length_pos) :=
        hchain_k.1.symm.trans (heq.trans hchain_k.2)
      exact hk_ne_kNext (getElem_inj_of_nodup C.verts_nodup _ _ hv_eq)
    have heNext_chain := C.edges_chain kNext hkNext_lt
    have heNext_src : (C.edges[kNext]).src = eStar.dst := heNext_chain.1.trans hchain_k.2.symm
    have heNext_ne : C.edges[kNext] ≠ eStar := by
      intro heq; rw [heq] at heNext_src; exact hsrc_ne_dst heNext_src
    have heNext_pre : C.edges[kNext] ∈ (G_step (τ eStar - 1)).edges :=
      hpre_mem _ (List.getElem_mem hkNext_lt) heNext_ne
    have hout : 1 ≤ outDeg (G_step (τ eStar - 1)) eStar.dst :=
      (outDeg_pos_iff _ _).mpr ⟨_, heNext_pre, heNext_src⟩
    let kPrev := (k + C.verts.length - 1) % C.verts.length
    have hkPrev_lt : kPrev < C.edges.length := by rw [hlen_eq]; exact Nat.mod_lt _ C.length_pos
    have hprev_succ : (kPrev + 1) % C.verts.length = k := by
      have : kPrev = (k + C.verts.length - 1) % C.verts.length := rfl
      rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsub : k + C.verts.length - 1 + 1 = k + C.verts.length := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hkPrev_ne_k : kPrev ≠ k := by
      intro heq
      rw [heq] at hprev_succ
      exact hk_ne_kNext hprev_succ.symm
    have hePrev_chain := C.edges_chain kPrev hkPrev_lt
    have hePrev_dst : (C.edges[kPrev]).dst = eStar.src := by
      rw [hePrev_chain.2, hchain_k.1]
      simp [hprev_succ]
    have hePrev_ne : C.edges[kPrev] ≠ eStar := by
      intro heq
      have hsrc_eq : (C.edges[kPrev]).src = eStar.src := by rw [heq]
      have hv_eq : C.verts[kPrev]'(Nat.mod_lt _ C.length_pos) = C.verts[k]'(by omega) :=
        hePrev_chain.1.symm.trans (hsrc_eq.trans hchain_k.1)
      exact hkPrev_ne_k (getElem_inj_of_nodup C.verts_nodup _ _ hv_eq)
    have hePrev_pre : C.edges[kPrev] ∈ (G_step (τ eStar - 1)).edges :=
      hpre_mem _ (List.getElem_mem hkPrev_lt) hePrev_ne
    have hin : 1 ≤ inDeg (G_step (τ eStar - 1)) eStar.src :=
      (inDeg_pos_iff _ _).mpr ⟨_, hePrev_pre, hePrev_dst⟩
    exact ⟨Or.inr hin, Or.inr ⟨hdst_nl, hout⟩⟩

/-- **Lemma 2.2 (Deletion Monotonicity of DFVS)** (`SPEC.md` §3.3 & Lemma 1.1(4)):
    Any DFVS of `G` remains a DFVS of every subgraph `G' ⊆ G`. -/
theorem lemma_2_2_deletion_monotonicity {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {G G' : MultiGraph α ι} {W : α → Prop} [DecidablePred W]
    (hdfvs : IsDFVS G W) (hsub : IsSubgraph G' G) : IsDFVS G' W := by
  rw [isDFVS_iff_hits_all_simpleCycles] at hdfvs ⊢
  intro C
  exact hdfvs (C.mapSubgraph hsub.2)

/-- Restricted form of Lemma 2.2 matching Lemma 1.1(4): `IsDFVS(G', W ∩ V')`. -/
theorem lemma_2_2_deletion_monotonicity_inter {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {G G' : MultiGraph α ι} {W : α → Prop} [DecidablePred W]
    (hdfvs : IsDFVS G W) (hsub : IsSubgraph G' G) :
    IsDFVS G' (fun v => W v ∧ v ∈ G'.verts) := by
  rw [isDFVS_iff_hits_all_simpleCycles] at hdfvs ⊢
  intro C
  obtain ⟨w, hw_mem, hw⟩ := hdfvs (C.mapSubgraph hsub.2)
  exact ⟨w, hw_mem, hw, C.verts_mem_graph hw_mem⟩

end TypeGraphAndEdgeAddition

/-! ## 3.4 Theorem 4 (Deletion-Robust Witness Coverage) & Corollary 4.1 -/

section DeletionRobustCoverage

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- Pure graph reachability form of Deletion-Robust Witness Coverage (`SPEC.md` Def. 3.1). -/
def DeletionRobustCoverage (G : MultiGraph α ι) (W : α → Prop) : Prop :=
  ∀ G' : MultiGraph α ι, IsSpanningSubgraph G' G →
    ∀ C : SimpleCycle G', ∃ w, W w ∧ ∃ v ∈ C.verts, Reach G' w v

/-- Cycle-surviving witness form of Deletion-Robust Witness Coverage (`w ∈ W ∩ Cyclic(G')`,
    matching `talqor_phase4_check.py`). -/
def CyclicDeletionRobustCoverage (G : MultiGraph α ι) (W : α → Prop) : Prop :=
  ∀ G' : MultiGraph α ι, IsSpanningSubgraph G' G →
    ∀ C : SimpleCycle G', ∃ w, W w ∧ Cyclic G' w ∧ ∃ v ∈ C.verts, Reach G' w v

/-- Vertex-level cycle-surviving form (`covers(n, r, c, c)` in `talqor_phase4_check.py`):
    every cyclic vertex of every edge-deletion subgraph `G'` is reachable from `W ∩ Cyclic(G')`. -/
def CyclicDeletionRobustCoverageAll (G : MultiGraph α ι) (W : α → Prop) : Prop :=
  ∀ G' : MultiGraph α ι, IsSpanningSubgraph G' G →
    ∀ v, Cyclic G' v → ∃ w, W w ∧ Cyclic G' w ∧ Reach G' w v

private theorem reach_in_cycleSubgraph_mem {G : MultiGraph α ι} (C : SimpleCycle G)
    {w v : α} (hr : Reach (SimpleCycle.cycleSubgraph G C) w v) (hv : v ∈ C.verts) :
    w ∈ C.verts := by
  cases hr with
  | refl => exact hv
  | step hadj _ =>
    obtain ⟨e, he, hsrc, _⟩ := hadj
    exact hsrc ▸ (C.edges_endpoints_mem he).1

/-- **Theorem 4 (Pure Graph Reachability Form)** (`SPEC.md` §3.4):
    `DeletionRobustCoverage(G, W) ↔ IsDFVS(G, W)`. -/
theorem theorem_4_deletion_robust_coverage (G : MultiGraph α ι) (W : α → Prop) [DecidablePred W] :
    DeletionRobustCoverage G W ↔ IsDFVS G W := by
  rw [isDFVS_iff_hits_all_simpleCycles]
  constructor
  · intro hcov C
    obtain ⟨w, hw, v, hv, hr⟩ :=
      hcov (SimpleCycle.cycleSubgraph G C) (SimpleCycle.cycleSubgraph_spanning G C)
        (SimpleCycle.inCycleSubgraph G C)
    exact ⟨w, reach_in_cycleSubgraph_mem C hr hv, hw⟩
  · intro hdfvs G' hspan C
    obtain ⟨w, hw_mem, hw⟩ := hdfvs (C.mapSubgraph hspan.2)
    exact ⟨w, hw, w, hw_mem, Reach.refl w⟩

/-- **Theorem 4 (Cycle-Surviving Witness Form)** (`talqor_phase4_check.py`):
    `CyclicDeletionRobustCoverage(G, W) ↔ IsDFVS(G, W)`. -/
theorem theorem_4_cyclic_deletion_robust_coverage
    (G : MultiGraph α ι) (W : α → Prop) [DecidablePred W] :
    CyclicDeletionRobustCoverage G W ↔ IsDFVS G W := by
  constructor
  · intro hcov
    exact (theorem_4_deletion_robust_coverage G W).mp fun G' hspan C => by
      obtain ⟨w, hw, _, v, hv, hr⟩ := hcov G' hspan C
      exact ⟨w, hw, v, hv, hr⟩
  · intro hdfvs G' hspan C
    obtain ⟨w, hw_mem, hw⟩ :=
      (isDFVS_iff_hits_all_simpleCycles G W).mp hdfvs (C.mapSubgraph hspan.2)
    exact ⟨w, hw, C.all_cyclic hw_mem, w, hw_mem, Reach.refl w⟩

/-- Equivalence with the vertex-level `covers(n, r, c, c)` form of `talqor_phase4_check.py`. -/
theorem theorem_4_cyclic_all_iff_dfvs (G : MultiGraph α ι) (W : α → Prop) [DecidablePred W] :
    CyclicDeletionRobustCoverageAll G W ↔ IsDFVS G W := by
  rw [← theorem_4_cyclic_deletion_robust_coverage]
  constructor
  · intro hall G' hspan C
    have hv0 : C.verts[0]'C.length_pos ∈ C.verts := List.getElem_mem C.length_pos
    obtain ⟨w, hw, hcyc, hr⟩ := hall G' hspan _ (C.all_cyclic hv0)
    exact ⟨w, hw, hcyc, _, hv0, hr⟩
  · intro hcyc G' hspan v hv
    obtain ⟨C, hvC⟩ := exists_simpleCycle_through_of_cyclic hv
    obtain ⟨w, hw, hw_cyc, u, huC, hr_wu⟩ := hcyc G' hspan C
    exact ⟨w, hw, hw_cyc, hr_wu.trans (C.reachPlus_all huC hvC).toReach⟩

/-- **Corollary 4.1(1) (Tight DFVS Lower Bound)**: every deletion-robust witness set has
    `|W| ≥ τ_DFVS(G)`. -/
theorem corollary_4_1_lower_bound {G : MultiGraph α ι} {W : α → Prop} [DecidablePred W]
    (hcov : DeletionRobustCoverage G W) : tauDFVS G ≤ card G W :=
  tauDFVS_le ((theorem_4_deletion_robust_coverage G W).mp hcov)

/-- **Corollary 4.1(2) (Tightness)**: there exists a deletion-robust witness set of size
    exactly `τ_DFVS(G)`. -/
theorem corollary_4_1_tightness (G : MultiGraph α ι) :
    ∃ (W : α → Prop) (_ : DecidablePred W),
      DeletionRobustCoverage G W ∧ CyclicDeletionRobustCoverage G W ∧ card G W = tauDFVS G := by
  obtain ⟨W, hdec, hdfvs, hcard⟩ := exists_min_dfvs G
  exact ⟨W, hdec,
    (theorem_4_deletion_robust_coverage G W).mpr hdfvs,
    (theorem_4_cyclic_deletion_robust_coverage G W).mpr hdfvs,
    hcard⟩

end DeletionRobustCoverage

/-! ## 3.5 Corollary 4.2 — Mixed Mutable/Immutable Boundary & Immutable-DAG Sandwich -/

section MixedBoundary

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- Legal edge-deletion subgraph `G'` preserving all immutable edges `I` (`I ⊆ G' ⊆ G`). -/
def IsLegalMixedSubgraph (G I G' : MultiGraph α ι) : Prop :=
  IsSpanningSubgraph I G' ∧ IsSpanningSubgraph G' G

/-- Minimal cycle-preserving legal subgraph `G_C = (V, E_imm ∪ E(C))` (`SPEC.md` Cor. 4.2). -/
def minimalCycleGraph (G I : MultiGraph α ι) (hIG : IsSpanningSubgraph I G)
    (C : SimpleCycle G) : MultiGraph α ι :=
  unionEdges I C.edges C.edges_nodup fun e he => by
    have ⟨h1, h2⟩ := G.edges_valid e (C.edges_in e he)
    exact ⟨(hIG.1 _).mpr h1, (hIG.1 _).mpr h2⟩

theorem minimalCycleGraph_legal (G I : MultiGraph α ι) (hIG : IsSpanningSubgraph I G)
    (C : SimpleCycle G) : IsLegalMixedSubgraph G I (minimalCycleGraph G I hIG C) := by
  constructor
  · exact ⟨fun _ => Iff.rfl, fun e he => mem_unionEdges_edges.mpr (Or.inl he)⟩
  · refine ⟨hIG.1, fun e he => ?_⟩
    cases mem_unionEdges_edges.mp he with
    | inl hI => exact hIG.2 e hI
    | inr hC => exact C.edges_in e hC

def cycleInMinimalGraph (G I : MultiGraph α ι) (hIG : IsSpanningSubgraph I G)
    (C : SimpleCycle G) : SimpleCycle (minimalCycleGraph G I hIG C) where
  verts := C.verts
  edges := C.edges
  nonempty := C.nonempty
  verts_nodup := C.verts_nodup
  len_eq := C.len_eq
  edges_in := fun _ he => mem_unionEdges_edges.mpr (Or.inr he)
  edges_chain := C.edges_chain

/-- ARC-resistant deletion-robust coverage under immutable edge subgraph `I` (`SPEC.md` Cor. 4.2(2a)). -/
def MixedARCCoverage (G I : MultiGraph α ι) (W : α → Prop) : Prop :=
  ∀ G' : MultiGraph α ι, IsLegalMixedSubgraph G I G' →
    ∀ C : SimpleCycle G', ∃ w, W w ∧ CycleReach G' w ∧ ∃ v ∈ C.verts, Reach G' w v

/-- ARC + Tarjan-pruning-resistant (cycle-surviving) deletion-robust coverage under `I`
    (`SPEC.md` Cor. 4.2(2b) & `talqor_phase4_check.py`). -/
def MixedCyclicCoverage (G I : MultiGraph α ι) (W : α → Prop) : Prop :=
  ∀ G' : MultiGraph α ι, IsLegalMixedSubgraph G I G' →
    ∀ C : SimpleCycle G', ∃ w, W w ∧ Cyclic G' w ∧ ∃ v ∈ C.verts, Reach G' w v

/-- Exact Immutable-DAG Sandwich condition (`SPEC.md` Cor. 4.2 & `talqor_phase4_check.py`):
    `∀ simple cycle C of G, W ∩ Reach_I(V(C)) ∩ Pred_I(V(C)) ≠ ∅`. -/
def MixedSandwich (G I : MultiGraph α ι) (W : α → Prop) : Prop :=
  ∀ C : SimpleCycle G,
    ∃ w, W w ∧ ReachSet I (fun v => v ∈ C.verts) w ∧ PredSet I (fun v => v ∈ C.verts) w

/-- **Corollary 4.2(2a)**: Exact minimal-subgraph characterization of ARC-resistant mixed coverage. -/
theorem corollary_4_2_arc_minimal {G I : MultiGraph α ι} (hIG : IsSpanningSubgraph I G)
    (W : α → Prop) :
    MixedARCCoverage G I W ↔
      ∀ C : SimpleCycle G,
        ∃ w, W w ∧
          CycleReach (minimalCycleGraph G I hIG C) w ∧
          ∃ v ∈ C.verts, Reach (minimalCycleGraph G I hIG C) w v := by
  constructor
  · intro hcov C
    exact hcov (minimalCycleGraph G I hIG C) (minimalCycleGraph_legal G I hIG C)
      (cycleInMinimalGraph G I hIG C)
  · intro hmin G' hleg C'
    let C := C'.mapSubgraph hleg.2.2
    obtain ⟨w, hw, hcr, v, hv, hr⟩ := hmin C
    have hE : ∀ e ∈ (minimalCycleGraph G I hIG C).edges, e ∈ G'.edges := by
      intro e he
      cases mem_unionEdges_edges.mp he with
      | inl hI => exact hleg.1.2 e hI
      | inr hC => exact C'.edges_in e hC
    exact ⟨w, hw, hcr.mono hE, v, hv, hr.mono hE⟩

/-- **Corollary 4.2(2b)**: Exact minimal-subgraph characterization of cycle-surviving mixed coverage. -/
theorem corollary_4_2_cyclic_minimal {G I : MultiGraph α ι} (hIG : IsSpanningSubgraph I G)
    (W : α → Prop) :
    MixedCyclicCoverage G I W ↔
      ∀ C : SimpleCycle G,
        ∃ w, W w ∧
          Cyclic (minimalCycleGraph G I hIG C) w ∧
          ∃ v ∈ C.verts, Reach (minimalCycleGraph G I hIG C) w v := by
  constructor
  · intro hcov C
    exact hcov (minimalCycleGraph G I hIG C) (minimalCycleGraph_legal G I hIG C)
      (cycleInMinimalGraph G I hIG C)
  · intro hmin G' hleg C'
    let C := C'.mapSubgraph hleg.2.2
    obtain ⟨w, hw, hcyc, v, hv, hr⟩ := hmin C
    have hE : ∀ e ∈ (minimalCycleGraph G I hIG C).edges, e ∈ G'.edges := by
      intro e he
      cases mem_unionEdges_edges.mp he with
      | inl hI => exact hleg.1.2 e hI
      | inr hC => exact C'.edges_in e hC
    exact ⟨w, hw, hcyc.mono hE, v, hv, hr.mono hE⟩

/-- **Corollary 4.2(3a)**: When `E_imm = ∅`, mixed coverage collapses verbatim to Theorem 4 (`IsDFVS`). -/
theorem corollary_4_2_pure_mutable_collapses {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (hempty : I.edges = [])
    (W : α → Prop) [DecidablePred W] :
    (MixedCyclicCoverage G I W ↔ IsDFVS G W) ∧
    (MixedARCCoverage G I W ↔ IsDFVS G W) := by
  have hleg_iff : ∀ G' : MultiGraph α ι, IsLegalMixedSubgraph G I G' ↔ IsSpanningSubgraph G' G := by
    intro G'
    constructor
    · exact fun h => h.2
    · intro hG'
      refine ⟨⟨fun v => (hIG.1 v).trans (hG'.1 v).symm, ?_⟩, hG'⟩
      intro _e he; rw [hempty] at he; cases he
  constructor
  · rw [← theorem_4_cyclic_deletion_robust_coverage]
    constructor
    · intro h G' hspan C; exact h G' ((hleg_iff G').mpr hspan) C
    · intro h G' hleg C; exact h G' ((hleg_iff G').mp hleg) C
  · rw [← theorem_4_deletion_robust_coverage]
    constructor
    · intro h G' hspan C
      obtain ⟨w, hw, _, v, hv, hr⟩ := h G' ((hleg_iff G').mpr hspan) C
      exact ⟨w, hw, v, hv, hr⟩
    · intro h G' hleg C
      have hdfvs := (theorem_4_deletion_robust_coverage G W).mp h
      obtain ⟨w, hw_mem, hw⟩ :=
        (isDFVS_iff_hits_all_simpleCycles G W).mp hdfvs (C.mapSubgraph hleg.2.2)
      exact ⟨w, hw, (C.all_cyclic hw_mem).toCycleReach, w, hw_mem, Reach.refl w⟩

/-- **Corollary 4.2(3b)**: Non-trivial immutable SCCs are sufficient for mixed deletion-robust coverage. -/
theorem corollary_4_2_immutable_scc_sufficient {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (W : α → Prop)
    (hscc : ∀ C : SimpleCycle G, ∃ w, W w ∧ Cyclic I w ∧ ∃ v ∈ C.verts, SameSCC I w v) :
    MixedCyclicCoverage G I W := by
  rw [corollary_4_2_cyclic_minimal hIG]
  intro C
  obtain ⟨w, hw, hcycI, v, hv, hsame⟩ := hscc C
  have hI_in : ∀ e ∈ I.edges, e ∈ (minimalCycleGraph G I hIG C).edges :=
    fun e he => mem_unionEdges_edges.mpr (Or.inl he)
  exact ⟨w, hw, hcycI.mono hI_in, v, hv, hsame.1.mono hI_in⟩

/-! ### Immutable-DAG Sandwich Equivalence (`IsDAG I`) -/

private theorem dag_minimal_cycle_hits_C {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (hdagI : IsDAG I) (C : SimpleCycle G)
    (D : SimpleCycle (minimalCycleGraph G I hIG C)) :
    ∃ u ∈ D.verts, u ∈ C.verts := by
  have hex_C_edge : ∃ e ∈ D.edges, e ∈ C.edges :=
    Classical.byContradiction fun hno => by
      have hall_I : ∀ e ∈ D.edges, e ∈ I.edges := by
        intro e he
        cases mem_unionEdges_edges.mp (D.edges_in e he) with
        | inl hI => exact hI
        | inr hC => exact absurd ⟨e, he, hC⟩ hno
      let D_I : SimpleCycle I := {
        verts := D.verts
        edges := D.edges
        nonempty := D.nonempty
        verts_nodup := D.verts_nodup
        len_eq := D.len_eq
        edges_in := hall_I
        edges_chain := D.edges_chain
      }
      exact (isDAG_iff_no_simpleCycle I).mp hdagI D_I
  obtain ⟨e, heD, heC⟩ := hex_C_edge
  exact ⟨e.src, (D.edges_endpoints_mem heD).1, (C.edges_endpoints_mem heC).1⟩

/-- Suffix extraction: any walk `x ->*_{G_C} w` in `G_C = (V, E_imm ∪ E(C))` is either
    entirely in `I` or ends with an immutable-only suffix `u ->*_I w` from some `u ∈ V(C)`. -/
private theorem reach_I_or_from_C_of_minimal {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (C : SimpleCycle G)
    {x w : α} (hr : Reach (minimalCycleGraph G I hIG C) x w) :
    Reach I x w ∨ ∃ u ∈ C.verts, Reach I u w := by
  induction hr with
  | refl a => exact Or.inl (Reach.refl a)
  | step hadj _ ih =>
    cases ih with
    | inr h => exact Or.inr h
    | inl hbc =>
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      cases mem_unionEdges_edges.mp he with
      | inl hI => exact Or.inl (Reach.step ⟨e, hI, hsrc, hdst⟩ hbc)
      | inr hC => exact Or.inr ⟨_, hdst ▸ (C.edges_endpoints_mem hC).2, hbc⟩

private theorem reach_I_from_C_of_minimal {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (C : SimpleCycle G)
    {x w : α} (hr : Reach (minimalCycleGraph G I hIG C) x w) (hx : x ∈ C.verts) :
    ∃ u ∈ C.verts, Reach I u w := by
  cases reach_I_or_from_C_of_minimal hIG C hr with
  | inl hI => exact ⟨x, hx, hI⟩
  | inr h => exact h

/-- Prefix extraction: any walk `w ->*_{G_C} v` into `v ∈ V(C)` yields an immutable-only
    prefix `w ->*_I v'` reaching some `v' ∈ V(C)`. -/
private theorem reach_I_to_C_of_minimal {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (C : SimpleCycle G)
    {w v : α} (hr : Reach (minimalCycleGraph G I hIG C) w v) (hv : v ∈ C.verts) :
    ∃ v' ∈ C.verts, Reach I w v' := by
  induction hr with
  | refl a => exact ⟨a, hv, Reach.refl a⟩
  | step hadj _ ih =>
    obtain ⟨e, he, hsrc, hdst⟩ := hadj
    cases mem_unionEdges_edges.mp he with
    | inr hC => exact ⟨_, hsrc ▸ (C.edges_endpoints_mem hC).1, Reach.refl _⟩
    | inl hI =>
      obtain ⟨v', hv', hbv'⟩ := ih hv
      exact ⟨v', hv', Reach.step ⟨e, hI, hsrc, hdst⟩ hbv'⟩

/-- Core vertex-level equivalence when `I = (V, E_imm)` is a DAG:
    for any simple cycle `C` of `G` and vertex `w`, cyclic survival + reaching `C` in `G_C`,
    ARC-resistant cycle-reach + reaching `C` in `G_C`, and the immutable-DAG sandwich
    `w ∈ Reach_I(V(C)) ∩ Pred_I(V(C))` are all equivalent. -/
theorem dag_sandwich_vertex_equiv {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (hdagI : IsDAG I) (C : SimpleCycle G) (w : α) :
    (Cyclic (minimalCycleGraph G I hIG C) w ∧ ∃ v ∈ C.verts, Reach (minimalCycleGraph G I hIG C) w v) ↔
    (ReachSet I (fun v => v ∈ C.verts) w ∧ PredSet I (fun v => v ∈ C.verts) w) := by
  constructor
  · rintro ⟨hcyc, v, hv, hr_wv⟩
    obtain ⟨D, hwD⟩ := exists_simpleCycle_through_of_cyclic hcyc
    obtain ⟨u0, hu0D, hu0C⟩ := dag_minimal_cycle_hits_C hIG hdagI C D
    have hr_u0w : Reach (minimalCycleGraph G I hIG C) u0 w := (D.reachPlus_all hu0D hwD).toReach
    obtain ⟨u, huC, hr_uw_I⟩ := reach_I_from_C_of_minimal hIG C hr_u0w hu0C
    obtain ⟨v', hv'C, hr_wv'_I⟩ := reach_I_to_C_of_minimal hIG C hr_wv hv
    have hw_in_I : w ∈ I.verts := hcyc.src_mem
    exact ⟨⟨hw_in_I, u, huC, hr_uw_I⟩, ⟨hw_in_I, v', hv'C, hr_wv'_I⟩⟩
  · rintro ⟨⟨_, u, huC, hr_uw_I⟩, ⟨_, v, hvC, hr_wv_I⟩⟩
    have hI_in : ∀ e ∈ I.edges, e ∈ (minimalCycleGraph G I hIG C).edges :=
      fun e he => mem_unionEdges_edges.mpr (Or.inl he)
    have hr_uw : Reach (minimalCycleGraph G I hIG C) u w := hr_uw_I.mono hI_in
    have hr_wv : Reach (minimalCycleGraph G I hIG C) w v := hr_wv_I.mono hI_in
    have hC_vu : ReachPlus (minimalCycleGraph G I hIG C) v u :=
      (cycleInMinimalGraph G I hIG C).reachPlus_all hvC huC
    have hcyc_w : Cyclic (minimalCycleGraph G I hIG C) w :=
      hr_wv.trans_reachPlus (hC_vu.trans_reach hr_uw)
    exact ⟨hcyc_w, v, hvC, hr_wv⟩

theorem dag_sandwich_vertex_equiv_arc {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (hdagI : IsDAG I) (C : SimpleCycle G) (w : α) :
    (CycleReach (minimalCycleGraph G I hIG C) w ∧ ∃ v ∈ C.verts, Reach (minimalCycleGraph G I hIG C) w v) ↔
    (ReachSet I (fun v => v ∈ C.verts) w ∧ PredSet I (fun v => v ∈ C.verts) w) := by
  constructor
  · rintro ⟨⟨x, hcyc_x, hr_xw⟩, v, hv, hr_wv⟩
    obtain ⟨D, hxD⟩ := exists_simpleCycle_through_of_cyclic hcyc_x
    obtain ⟨u0, hu0D, hu0C⟩ := dag_minimal_cycle_hits_C hIG hdagI C D
    have hr_u0w : Reach (minimalCycleGraph G I hIG C) u0 w :=
      (D.reachPlus_all hu0D hxD).toReach.trans hr_xw
    obtain ⟨u, huC, hr_uw_I⟩ := reach_I_from_C_of_minimal hIG C hr_u0w hu0C
    obtain ⟨v', hv'C, hr_wv'_I⟩ := reach_I_to_C_of_minimal hIG C hr_wv hv
    have hw_in_I : w ∈ I.verts := by
      cases hr_xw with
      | refl => exact hcyc_x.src_mem
      | step hadj hr' =>
        cases hr' with
        | refl => exact hadj.dst_mem
        | step hadj2 hr2 =>
          exact (ReachPlus.of_adj_reach hadj2 hr2).dst_mem
    exact ⟨⟨hw_in_I, u, huC, hr_uw_I⟩, ⟨hw_in_I, v', hv'C, hr_wv'_I⟩⟩
  · intro hsand
    obtain ⟨hcyc, hreach⟩ := (dag_sandwich_vertex_equiv hIG hdagI C w).mpr hsand
    exact ⟨hcyc.toCycleReach, hreach⟩

/-- **Corollary 4.2 (Immutable-DAG Sandwich Simplification — Cycle-Surviving Form)**
    (`SPEC.md` Cor. 4.2 & `talqor_phase4_check.py`):
    When `I = (V, E_imm)` is a DAG, cycle-surviving deletion-robust coverage holds iff
    `∀ simple cycle C of G, W ∩ Reach_I(V(C)) ∩ Pred_I(V(C)) ≠ ∅`. -/
theorem corollary_4_2_dag_sandwich_cyclic {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (hdagI : IsDAG I) (W : α → Prop) :
    MixedCyclicCoverage G I W ↔ MixedSandwich G I W := by
  rw [corollary_4_2_cyclic_minimal hIG]
  unfold MixedSandwich
  constructor
  · intro h C
    obtain ⟨w, hw, hcyc, hreach⟩ := h C
    exact ⟨w, hw, (dag_sandwich_vertex_equiv hIG hdagI C w).mp ⟨hcyc, hreach⟩⟩
  · intro h C
    obtain ⟨w, hw, hsand⟩ := h C
    obtain ⟨hcyc, hreach⟩ := (dag_sandwich_vertex_equiv hIG hdagI C w).mpr hsand
    exact ⟨w, hw, hcyc, hreach⟩

/-- **Corollary 4.2 (Immutable-DAG Sandwich Simplification — ARC-Resistant Form)**:
    When `I = (V, E_imm)` is a DAG, ARC-resistant deletion-robust coverage ALSO collapses to
    the exact same sandwich criterion `MixedSandwich G I W`. -/
theorem corollary_4_2_dag_sandwich_arc {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (hdagI : IsDAG I) (W : α → Prop) :
    MixedARCCoverage G I W ↔ MixedSandwich G I W := by
  rw [corollary_4_2_arc_minimal hIG]
  unfold MixedSandwich
  constructor
  · intro h C
    obtain ⟨w, hw, hcr, hreach⟩ := h C
    exact ⟨w, hw, (dag_sandwich_vertex_equiv_arc hIG hdagI C w).mp ⟨hcr, hreach⟩⟩
  · intro h C
    obtain ⟨w, hw, hsand⟩ := h C
    obtain ⟨hcr, hreach⟩ := (dag_sandwich_vertex_equiv_arc hIG hdagI C w).mpr hsand
    exact ⟨w, hw, hcr, hreach⟩

/-! ### Explicit Mutable-Edge Deletion Subgraphs & Loop-Freeness -/

/-- A directed multigraph is loop-free iff it contains no self-loop edge `(v, s, v)`. -/
def IsLoopFree (G : MultiGraph α ι) : Prop :=
  ∀ e ∈ G.edges, e.src ≠ e.dst

/-- Spanning subgraph obtained by deleting an arbitrary subset `E_del` of mutable edges
    while preserving every immutable edge in `I`. -/
def deleteMutableEdges (G I : MultiGraph α ι) (E_del : List (Edge α ι)) : MultiGraph α ι where
  verts := G.verts
  edges := G.edges.filter (fun e => decide (e ∈ I.edges ∨ e ∉ E_del))
  verts_nodup := G.verts_nodup
  edges_nodup := list_nodup_filter G.edges_nodup _
  edges_valid := fun e he => G.edges_valid e (List.mem_filter.mp he).1

theorem deleteMutableEdges_legal (G I : MultiGraph α ι) (hIG : IsSpanningSubgraph I G)
    (E_del : List (Edge α ι)) :
    IsLegalMixedSubgraph G I (deleteMutableEdges G I E_del) := by
  constructor
  · refine ⟨hIG.1, fun e he => ?_⟩
    exact List.mem_filter.mpr ⟨hIG.2 e he, decide_eq_true_eq.mpr (Or.inl he)⟩
  · exact ⟨fun _ => Iff.rfl, fun e he => (List.mem_filter.mp he).1⟩

/-! ### 2-Vertex Impossibility Theorem Under `IsDAG I` (`|V| ≤ 2`) -/

private theorem reachPlus_of_reach_ne {G : MultiGraph α ι} {u v : α}
    (hr : Reach G u v) (hne : u ≠ v) : ReachPlus G u v := by
  cases hr with
  | refl => exact absurd rfl hne
  | step hadj hr' => exact ReachPlus.of_adj_reach hadj hr'

private theorem length_ge_three_of_three_distinct {V : List α} (hnd : V.Nodup)
    {u v w : α} (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : 3 ≤ V.length := by
  have h_u : cardIn V (fun x => x = u) = 1 := cardIn_singleton hnd hu
  have h_v : cardIn V (fun x => x = v) = 1 := cardIn_singleton hnd hv
  have h_w : cardIn V (fun x => x = w) = 1 := cardIn_singleton hnd hw
  have h_uv : cardIn V (fun x => x = u ∨ x = v) =
      cardIn V (fun x => x = u) + cardIn V (fun x => x = v) :=
    cardIn_union_disjoint (fun _ _ ⟨h1, h2⟩ => huv (h1.symm.trans h2))
  have h_uvw : cardIn V (fun x => (x = u ∨ x = v) ∨ x = w) =
      cardIn V (fun x => x = u ∨ x = v) + cardIn V (fun x => x = w) :=
    cardIn_union_disjoint (fun _ _ ⟨h1, h2⟩ =>
      h1.elim (fun hx => huw (hx.symm.trans h2)) (fun hx => hvw (hx.symm.trans h2)))
  have h_le : cardIn V (fun x => (x = u ∨ x = v) ∨ x = w) ≤ V.length :=
    cardIn_le_length V _
  omega

/-- Every DFVS of `G` satisfies the immutable sandwich criterion trivially (0-step paths in `I`). -/
theorem isDFVS_implies_mixedSandwich {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) {W : α → Prop} [DecidablePred W]
    (hdfvs : IsDFVS G W) : MixedSandwich G I W := by
  intro C
  obtain ⟨w, hwC, hWw⟩ := (isDFVS_iff_hits_all_simpleCycles G W).mp hdfvs C
  have hwI : w ∈ I.verts := (hIG.1 w).mpr (C.verts_mem_graph hwC)
  exact ⟨w, hWw, ⟨hwI, w, hwC, Reach.refl w⟩, ⟨hwI, w, hwC, Reach.refl w⟩⟩

/-- **2-Vertex Impossibility Theorem (Core Collapse to DFVS)**:
    For ANY mixed mutable/immutable multigraph `G` on at most 2 vertices (`|V| ≤ 2`) whose
    immutable subgraph `I` is a DAG (`IsDAG I`), no vertex outside a simple cycle `C` can be
    sandwiched in `I` between vertices of `C` (either endpoints coincide, forming an immutable
    cycle contradicting `IsDAG I`, or `u, v, w` are 3 distinct vertices contradicting `|V| ≤ 2`).
    Hence every sandwich-covering witness set `W` is already a DFVS of `G`. -/
theorem two_vertex_sandwich_implies_dfvs {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (hdagI : IsDAG I)
    (hle2 : G.verts.length ≤ 2)
    {W : α → Prop} [DecidablePred W]
    (hsand : MixedSandwich G I W) : IsDFVS G W := by
  rw [isDFVS_iff_hits_all_simpleCycles]
  intro C
  obtain ⟨w, hWw, ⟨hwI, u, huC, hr_uw⟩, ⟨_, v, hvC, hr_wv⟩⟩ := hsand C
  by_cases hwC : w ∈ C.verts
  · exact ⟨w, hwC, hWw⟩
  · exfalso
    have huw : u ≠ w := fun h => hwC (h ▸ huC)
    have hvw : v ≠ w := fun h => hwC (h ▸ hvC)
    by_cases huv : u = v
    · subst huv
      have hr1 : ReachPlus I u w := reachPlus_of_reach_ne hr_uw huw
      have hr2 : ReachPlus I w u := reachPlus_of_reach_ne hr_wv (Ne.symm huw)
      exact hdagI u (hr1.trans hr2)
    · have huG : u ∈ G.verts := C.verts_mem_graph huC
      have hvG : v ∈ G.verts := C.verts_mem_graph hvC
      have hwG : w ∈ G.verts := (hIG.1 w).mp hwI
      have hge3 : 3 ≤ G.verts.length :=
        length_ge_three_of_three_distinct G.verts_nodup huG hvG hwG huv huw hvw
      omega

/-- Exact collapse `MixedSandwich G I W ↔ IsDFVS G W` for all graphs with `|V| ≤ 2` and `IsDAG I`. -/
theorem theorem_two_vertex_sandwich_iff_dfvs {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (hdagI : IsDAG I)
    (hle2 : G.verts.length ≤ 2)
    (W : α → Prop) [DecidablePred W] :
    MixedSandwich G I W ↔ IsDFVS G W :=
  ⟨two_vertex_sandwich_implies_dfvs hIG hdagI hle2, isDFVS_implies_mixedSandwich hIG⟩

/-- Exact collapse `MixedARCCoverage G I W ↔ IsDFVS G W` for all graphs with `|V| ≤ 2` and `IsDAG I`. -/
theorem theorem_two_vertex_arc_iff_dfvs {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (hdagI : IsDAG I)
    (hle2 : G.verts.length ≤ 2)
    (W : α → Prop) [DecidablePred W] :
    MixedARCCoverage G I W ↔ IsDFVS G W :=
  (corollary_4_2_dag_sandwich_arc hIG hdagI W).trans
    (theorem_two_vertex_sandwich_iff_dfvs hIG hdagI hle2 W)

/-- Exact collapse `MixedCyclicCoverage G I W ↔ IsDFVS G W` for all graphs with `|V| ≤ 2` and `IsDAG I`. -/
theorem theorem_two_vertex_cyclic_iff_dfvs {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (hdagI : IsDAG I)
    (hle2 : G.verts.length ≤ 2)
    (W : α → Prop) [DecidablePred W] :
    MixedCyclicCoverage G I W ↔ IsDFVS G W :=
  (corollary_4_2_dag_sandwich_cyclic hIG hdagI W).trans
    (theorem_two_vertex_sandwich_iff_dfvs hIG hdagI hle2 W)

/-- **2-Vertex Impossibility Theorem (Lower-Bound Form)**:
    For any mixed graph on `|V| ≤ 2` vertices with acyclic immutable subgraph `I`, every
    sandwich / ARC-resistant / cycle-surviving deletion-robust witness set `W` is a DFVS of `G`
    and satisfies `|W| ≥ τ_DFVS(G)`. -/
theorem theorem_two_vertex_impossibility {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (hdagI : IsDAG I)
    (hle2 : G.verts.length ≤ 2)
    (W : α → Prop) [DecidablePred W] :
    (MixedSandwich G I W → IsDFVS G W ∧ tauDFVS G ≤ card G W) ∧
    (MixedARCCoverage G I W → IsDFVS G W ∧ tauDFVS G ≤ card G W) ∧
    (MixedCyclicCoverage G I W → IsDFVS G W ∧ tauDFVS G ≤ card G W) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hdfvs := two_vertex_sandwich_implies_dfvs hIG hdagI hle2 h
    exact ⟨hdfvs, tauDFVS_le hdfvs⟩
  · have hdfvs := (theorem_two_vertex_arc_iff_dfvs hIG hdagI hle2 W).mp h
    exact ⟨hdfvs, tauDFVS_le hdfvs⟩
  · have hdfvs := (theorem_two_vertex_cyclic_iff_dfvs hIG hdagI hle2 W).mp h
    exact ⟨hdfvs, tauDFVS_le hdfvs⟩

/-- **2-Vertex Impossibility Theorem (No Strict Gap `< τ_DFVS(G)`)**:
    No witness subset `W` with `|W| < τ_DFVS(G)` can satisfy the immutable-DAG sandwich,
    ARC-resistant, or cycle-surviving deletion-robust coverage criterion on `|V| ≤ 2` vertices
    when `IsDAG I`. Together with the 3-vertex counterexamples below, `|V| = 3` is sharp. -/
theorem theorem_two_vertex_no_strict_gap {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (hdagI : IsDAG I)
    (hle2 : G.verts.length ≤ 2) :
    (¬ ∃ (W : α → Prop) (_ : DecidablePred W), card G W < tauDFVS G ∧ MixedSandwich G I W) ∧
    (¬ ∃ (W : α → Prop) (_ : DecidablePred W), card G W < tauDFVS G ∧ MixedARCCoverage G I W) ∧
    (¬ ∃ (W : α → Prop) (_ : DecidablePred W), card G W < tauDFVS G ∧ MixedCyclicCoverage G I W) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨W, hdec, hlt, hcov⟩
    have hge := (theorem_two_vertex_impossibility hIG hdagI hle2 W).1 hcov |>.2
    omega
  · rintro ⟨W, hdec, hlt, hcov⟩
    have hge := (theorem_two_vertex_impossibility hIG hdagI hle2 W).2.1 hcov |>.2
    omega
  · rintro ⟨W, hdec, hlt, hcov⟩
    have hge := (theorem_two_vertex_impossibility hIG hdagI hle2 W).2.2 hcov |>.2
    omega

end MixedBoundary

/-! ## 3.6 Machine-Checked Counterexamples for Corollary 4.2 (Minimal 3-Vertex + Structural Remarks) -/

section Counterexamples

/-! ### 3.6.1 Minimal 3-Vertex Counterexample (With Self-Loop, Sparsest)
    `V = {w, b, c}` (`0=w, 1=b, 2=c`), `I = {b -> w, w -> c}` (`IsDAG I`),
    `E_mut = {w -> w, b -> c, c -> b}` (`2^3 = 8` mutable deletion subsets), `τ_DFVS(G) = 2`,
    `W = {w}` (`|W| = 1 < 2`). -/

private def mkEdge3 (u v : Fin 3) : Edge (Fin 3) Unit := ⟨u, (), v⟩

def ex3Verts : List (Fin 3) := [0, 1, 2]
def ex3ImmEdges : List (Edge (Fin 3) Unit) := [mkEdge3 1 0, mkEdge3 0 2]
def ex3LoopMutEdges : List (Edge (Fin 3) Unit) := [mkEdge3 0 0, mkEdge3 1 2, mkEdge3 2 1]
def ex3LoopAllEdges : List (Edge (Fin 3) Unit) := ex3ImmEdges ++ ex3LoopMutEdges

/-- Shared immutable DAG `I_3 = ({w, b, c}, {b -> w, w -> c})` with `0=w, 1=b, 2=c`. -/
def ex3_I : MultiGraph (Fin 3) Unit where
  verts := ex3Verts
  edges := ex3ImmEdges
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

/-- Sparsest 3-vertex mixed graph `G_3^{loop} = ({w, b, c}, I_3 ∪ {w -> w, b <-> c})`. -/
def ex3Loop_G : MultiGraph (Fin 3) Unit where
  verts := ex3Verts
  edges := ex3LoopAllEdges
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

theorem ex3Loop_I_spanning : IsSpanningSubgraph ex3_I ex3Loop_G := by
  constructor
  · intro _; exact Iff.rfl
  · intro e he
    exact List.mem_append_left _ he

theorem ex3Loop_verts_card : ex3Loop_G.verts.length = 3 := rfl
theorem ex3Loop_imm_mut_disjoint : ∀ e ∈ ex3ImmEdges, e ∉ ex3LoopMutEdges := by decide
theorem ex3Loop_mut_card : ex3LoopMutEdges.length = 3 := rfl
theorem ex3Loop_mut_subsets_count : 2 ^ ex3LoopMutEdges.length = 8 := rfl

/-- Candidate singleton witness set `W_3 = {w}` (`w = 0`, cardinality `1 < 2 = τ_DFVS`). -/
def ex3_W (v : Fin 3) : Prop := v = 0

instance : DecidablePred ex3_W := fun v => inferInstanceAs (Decidable (v = 0))

private def ex3Rank : Fin 3 → Nat
  | ⟨1, _⟩ => 0
  | ⟨0, _⟩ => 1
  | ⟨2, _⟩ => 2

private theorem ex3_I_adj_rank {u v : Fin 3} (h : Adj ex3_I u v) : ex3Rank u < ex3Rank v := by
  obtain ⟨e, he, hsrc, hdst⟩ := h
  simp only [ex3_I, ex3ImmEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> (subst hsrc; subst hdst; decide)

private theorem ex3_I_reachPlus_rank {u v : Fin 3} (h : ReachPlus ex3_I u v) :
    ex3Rank u < ex3Rank v := by
  induction h with
  | single hadj => exact ex3_I_adj_rank hadj
  | step hadj _ ih => exact Nat.lt_trans (ex3_I_adj_rank hadj) ih

/-- Machine-checked proof that `I_3 = ({w, b, c}, {b -> w, w -> c})` is a DAG. -/
theorem ex3_I_isDAG : IsDAG ex3_I := fun _v hcyc =>
  Nat.lt_irrefl _ (ex3_I_reachPlus_rank hcyc)

/-- Explicit mutable self-loop `w -> w` (`0 -> 0`) in `G_3^{loop}`. -/
def ex3Loop_cycle_ww : SimpleCycle ex3Loop_G where
  verts := [0]
  edges := [mkEdge3 0 0]
  nonempty := by decide
  verts_nodup := by decide
  len_eq := rfl
  edges_in := by decide
  edges_chain := by
    intro i hi
    match i with
    | 0 => exact ⟨rfl, rfl⟩

/-- Explicit mutable 2-cycle `b <-> c` (`1 <-> 2`) in `G_3^{loop}`. -/
def ex3Loop_cycle_bc : SimpleCycle ex3Loop_G where
  verts := [1, 2]
  edges := [mkEdge3 1 2, mkEdge3 2 1]
  nonempty := by decide
  verts_nodup := by decide
  len_eq := rfl
  edges_in := by decide
  edges_chain := by
    intro i hi
    match i with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl⟩

/-- `W_3 = {w}` is NOT a DFVS of `G_3^{loop}` (misses cycle `b <-> c`). -/
theorem ex3Loop_W_not_dfvs : ¬ IsDFVS ex3Loop_G ex3_W := by
  rw [isDFVS_iff_hits_all_simpleCycles]
  intro h
  obtain ⟨v, hv, hvw⟩ := h ex3Loop_cycle_bc
  simp [ex3Loop_cycle_bc, ex3_W] at hv hvw
  rcases hv with rfl | rfl <;> cases hvw

theorem ex3Loop_W_card : card ex3Loop_G ex3_W = 1 := by decide

/-- Every DFVS of `G_3^{loop}` has cardinality `≥ 2` (must hit disjoint cycles `{w}` and `{b, c}`). -/
theorem ex3Loop_dfvs_ge_two (W : Fin 3 → Prop) [DecidablePred W] (h : IsDFVS ex3Loop_G W) :
    2 ≤ card ex3Loop_G W := by
  rw [isDFVS_iff_hits_all_simpleCycles] at h
  obtain ⟨x, hxC, hWx⟩ := h ex3Loop_cycle_ww
  obtain ⟨y, hyC, hWy⟩ := h ex3Loop_cycle_bc
  exact cardIn_ge_two_of_disjoint_hits
    (P₁ := fun v => v ∈ ex3Loop_cycle_ww.verts)
    (P₂ := fun v => v ∈ ex3Loop_cycle_bc.verts)
    (fun v _ ⟨h1, h2⟩ => by
      simp [ex3Loop_cycle_ww, ex3Loop_cycle_bc] at h1 h2
      subst h1
      rcases h2 with h | h <;> cases h)
    ⟨x, ex3Loop_cycle_ww.verts_mem_graph hxC, hxC, hWx⟩
    ⟨y, ex3Loop_cycle_bc.verts_mem_graph hyC, hyC, hWy⟩

/-- Witness of a 2-element DFVS `{w, b}` (`{0, 1}`) for `G_3^{loop}`. -/
def ex3Loop_optDFVS (v : Fin 3) : Prop := v = 0 ∨ v = 1

instance : DecidablePred ex3Loop_optDFVS := fun v => inferInstanceAs (Decidable (v = 0 ∨ v = 1))

theorem ex3Loop_optDFVS_isDFVS : IsDFVS ex3Loop_G ex3Loop_optDFVS := by
  intro v hcyc
  cases hcyc with
  | single hadj =>
    obtain ⟨e, he, _, _⟩ := hadj
    have hmem := mem_inducedSubgraph_edges.mp he
    simp only [ex3Loop_G, ex3LoopAllEdges, ex3ImmEdges, ex3LoopMutEdges, ex3Loop_optDFVS, mkEdge3,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem.1 with rfl | rfl | rfl | rfl | rfl <;> simp at hmem
  | step hadj _ =>
    obtain ⟨e, he, _, _⟩ := hadj
    have hmem := mem_inducedSubgraph_edges.mp he
    simp only [ex3Loop_G, ex3LoopAllEdges, ex3ImmEdges, ex3LoopMutEdges, ex3Loop_optDFVS, mkEdge3,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem.1 with rfl | rfl | rfl | rfl | rfl <;> simp at hmem

/-- Machine-checked proof that `τ_DFVS(G_3^{loop}) = 2`. -/
theorem ex3Loop_tau_eq_two : tauDFVS ex3Loop_G = 2 :=
  tauDFVS_eq_of_bounds ex3Loop_dfvs_ge_two ⟨ex3Loop_optDFVS, inferInstance, ex3Loop_optDFVS_isDFVS, by decide⟩

private theorem ex3Loop_G_adj_cases {u v : Fin 3} (h : Adj ex3Loop_G u v) :
    (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  obtain ⟨e, he, hsrc, hdst⟩ := h
  simp only [ex3Loop_G, ex3LoopAllEdges, ex3ImmEdges, ex3LoopMutEdges, mkEdge3,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> (subst hsrc; subst hdst; simp)

private theorem ex3Loop_cycle_next_mem {C : SimpleCycle ex3Loop_G} {u : Fin 3} (hu : u ∈ C.verts) :
    ∃ v ∈ C.verts, Adj ex3Loop_G u v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  have hi' : i < C.edges.length := by rw [C.len_eq]; exact hi
  have ⟨hsrc, hdst⟩ := C.edges_chain i hi'
  exact ⟨_, List.getElem_mem _, C.edges[i], C.edges_in _ (List.getElem_mem hi'), hsrc, hdst⟩

theorem ex3Loop_W_sandwich : MixedSandwich ex3Loop_G ex3_I ex3_W := by
  intro C
  have h10 : Adj ex3_I 1 0 := ⟨mkEdge3 1 0, by decide, rfl, rfl⟩
  have h02 : Adj ex3_I 0 2 := ⟨mkEdge3 0 2, by decide, rfl, rfl⟩
  have h0_mem : (0 : Fin 3) ∈ ex3_I.verts := by decide
  refine ⟨0, rfl, ?_⟩
  let v0 : Fin 3 := C.verts[0]'C.length_pos
  have hv0 : v0 ∈ C.verts := List.getElem_mem C.length_pos
  have hv0_cases : v0 = 0 ∨ v0 = 1 ∨ v0 = 2 := by
    rcases v0 with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr rfl)
  rcases hv0_cases with h0 | h1 | h2
  · have hv0' : (0 : Fin 3) ∈ C.verts := h0 ▸ hv0
    exact ⟨⟨h0_mem, 0, hv0', Reach.refl 0⟩, ⟨h0_mem, 0, hv0', Reach.refl 0⟩⟩
  · have hv0' : (1 : Fin 3) ∈ C.verts := h1 ▸ hv0
    obtain ⟨v1, hv1, hadj⟩ := ex3Loop_cycle_next_mem hv0'
    rcases ex3Loop_G_adj_cases hadj with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
    · exact ⟨⟨h0_mem, 0, hv1, Reach.refl 0⟩, ⟨h0_mem, 0, hv1, Reach.refl 0⟩⟩
    · cases h
    · cases h
    · exact ⟨⟨h0_mem, 1, hv0', Reach.single h10⟩, ⟨h0_mem, 2, hv1, Reach.single h02⟩⟩
    · cases h
  · have hv0' : (2 : Fin 3) ∈ C.verts := h2 ▸ hv0
    obtain ⟨v1, hv1, hadj⟩ := ex3Loop_cycle_next_mem hv0'
    have hv1_eq : v1 = 1 := by
      rcases ex3Loop_G_adj_cases hadj with h | h | h | h | h
      all_goals first | exact h.2 | (cases h.1)
    subst hv1_eq
    exact ⟨⟨h0_mem, 1, hv1, Reach.single h10⟩, ⟨h0_mem, 2, hv0', Reach.single h02⟩⟩

/-- **Minimal 3-Vertex Counterexample (With Self-Loop, Sparsest)**:
    `W_3 = {w}` (`|W_3| = 1 < 2 = τ_DFVS(G_3^{loop})`) satisfies full cycle-surviving AND
    ARC-resistant deletion-robust coverage over ALL legal mutable deletions (`2^3 = 8` subsets). -/
theorem ex3Loop_W_covers_cyclic : MixedCyclicCoverage ex3Loop_G ex3_I ex3_W :=
  (corollary_4_2_dag_sandwich_cyclic ex3Loop_I_spanning ex3_I_isDAG ex3_W).mpr ex3Loop_W_sandwich

theorem ex3Loop_W_covers_arc : MixedARCCoverage ex3Loop_G ex3_I ex3_W :=
  (corollary_4_2_dag_sandwich_arc ex3Loop_I_spanning ex3_I_isDAG ex3_W).mpr ex3Loop_W_sandwich

theorem ex3Loop_W_covers_all_deletions (E_del : List (Edge (Fin 3) Unit))
    (C : SimpleCycle (deleteMutableEdges ex3Loop_G ex3_I E_del)) :
    ∃ w, ex3_W w ∧
      Cyclic (deleteMutableEdges ex3Loop_G ex3_I E_del) w ∧
      ∃ v ∈ C.verts, Reach (deleteMutableEdges ex3Loop_G ex3_I E_del) w v :=
  ex3Loop_W_covers_cyclic _ (deleteMutableEdges_legal ex3Loop_G ex3_I ex3Loop_I_spanning E_del) C

theorem ex3Loop_strict_gap : card ex3Loop_G ex3_W < tauDFVS ex3Loop_G := by
  rw [ex3Loop_W_card, ex3Loop_tau_eq_two]
  omega

/-! ### 3.6.2 Minimal 3-Vertex Counterexample (Loop-Free Complete Directed Graph `K_3`)
    `V = {w, b, c}` (`0=w, 1=b, 2=c`), `I = {b -> w, w -> c}` (`IsDAG I`),
    `E_mut = {b -> c, c -> b, w -> b, c -> w}` (zero self-loops, `2^4 = 16` mutable deletion
    subsets), `τ_DFVS(G) = 2` (every singleton misses a 2-cycle), `W = {w}` (`|W| = 1 < 2`). -/

def ex3K3MutEdges : List (Edge (Fin 3) Unit) :=
  [mkEdge3 1 2, mkEdge3 2 1, mkEdge3 0 1, mkEdge3 2 0]
def ex3K3AllEdges : List (Edge (Fin 3) Unit) := ex3ImmEdges ++ ex3K3MutEdges

/-- Loop-free complete 3-vertex mixed graph `K_3 = ({w, b, c}, I_3 ∪ {b <-> c, w -> b, c -> w})`. -/
def ex3K3_G : MultiGraph (Fin 3) Unit where
  verts := ex3Verts
  edges := ex3K3AllEdges
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

theorem ex3K3_I_spanning : IsSpanningSubgraph ex3_I ex3K3_G := by
  constructor
  · intro _; exact Iff.rfl
  · intro e he
    exact List.mem_append_left _ he

theorem ex3K3_verts_card : ex3K3_G.verts.length = 3 := rfl
theorem ex3K3_imm_mut_disjoint : ∀ e ∈ ex3ImmEdges, e ∉ ex3K3MutEdges := by decide
theorem ex3K3_mut_card : ex3K3MutEdges.length = 4 := rfl
theorem ex3K3_mut_subsets_count : 2 ^ ex3K3MutEdges.length = 16 := rfl

/-- Machine-checked proof that `K_3` contains zero self-loops. -/
theorem ex3K3_loop_free : IsLoopFree ex3K3_G := by
  unfold IsLoopFree
  decide

/-- Explicit 2-cycle `b <-> c` (`1 <-> 2`) avoiding `w = 0` in `K_3`. -/
def ex3K3_cycle_bc : SimpleCycle ex3K3_G where
  verts := [1, 2]
  edges := [mkEdge3 1 2, mkEdge3 2 1]
  nonempty := by decide
  verts_nodup := by decide
  len_eq := rfl
  edges_in := by decide
  edges_chain := by
    intro i hi
    match i with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl⟩

/-- Explicit 2-cycle `w <-> c` (`0 <-> 2`) avoiding `b = 1` in `K_3`. -/
def ex3K3_cycle_wc : SimpleCycle ex3K3_G where
  verts := [0, 2]
  edges := [mkEdge3 0 2, mkEdge3 2 0]
  nonempty := by decide
  verts_nodup := by decide
  len_eq := rfl
  edges_in := by decide
  edges_chain := by
    intro i hi
    match i with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl⟩

/-- Explicit 2-cycle `w <-> b` (`0 <-> 1`) avoiding `c = 2` in `K_3`. -/
def ex3K3_cycle_wb : SimpleCycle ex3K3_G where
  verts := [0, 1]
  edges := [mkEdge3 0 1, mkEdge3 1 0]
  nonempty := by decide
  verts_nodup := by decide
  len_eq := rfl
  edges_in := by decide
  edges_chain := by
    intro i hi
    match i with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl⟩

/-- Every singleton `{x}` misses a 2-cycle among the remaining two vertices in `K_3`. -/
theorem ex3K3_no_singleton_dfvs (x : Fin 3) : ¬ IsDFVS ex3K3_G (fun v => v = x) := by
  rw [isDFVS_iff_hits_all_simpleCycles]
  intro h
  rcases x with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ =>
    obtain ⟨v, hv, hvx⟩ := h ex3K3_cycle_bc
    simp [ex3K3_cycle_bc] at hv
    rcases hv with rfl | rfl <;> cases hvx
  | 1, _ =>
    obtain ⟨v, hv, hvx⟩ := h ex3K3_cycle_wc
    simp [ex3K3_cycle_wc] at hv
    rcases hv with rfl | rfl <;> cases hvx
  | 2, _ =>
    obtain ⟨v, hv, hvx⟩ := h ex3K3_cycle_wb
    simp [ex3K3_cycle_wb] at hv
    rcases hv with rfl | rfl <;> cases hvx

/-- `W_3 = {w}` is NOT a DFVS of `K_3` (misses cycle `b <-> c`). -/
theorem ex3K3_W_not_dfvs : ¬ IsDFVS ex3K3_G ex3_W := ex3K3_no_singleton_dfvs 0

theorem ex3K3_W_card : card ex3K3_G ex3_W = 1 := by decide

/-- Every DFVS of `K_3` has cardinality `≥ 2` (must hit all three 2-cycles `{b,c}`, `{w,c}`, `{w,b}`). -/
theorem ex3K3_dfvs_ge_two (W : Fin 3 → Prop) [DecidablePred W] (h : IsDFVS ex3K3_G W) :
    2 ≤ card ex3K3_G W := by
  rw [isDFVS_iff_hits_all_simpleCycles] at h
  have hbc : W 1 ∨ W 2 := by
    obtain ⟨v, hv, hWv⟩ := h ex3K3_cycle_bc
    simp [ex3K3_cycle_bc] at hv
    rcases hv with rfl | rfl
    · exact Or.inl hWv
    · exact Or.inr hWv
  have hwc : W 0 ∨ W 2 := by
    obtain ⟨v, hv, hWv⟩ := h ex3K3_cycle_wc
    simp [ex3K3_cycle_wc] at hv
    rcases hv with rfl | rfl
    · exact Or.inl hWv
    · exact Or.inr hWv
  have hwb : W 0 ∨ W 1 := by
    obtain ⟨v, hv, hWv⟩ := h ex3K3_cycle_wb
    simp [ex3K3_cycle_wb] at hv
    rcases hv with rfl | rfl
    · exact Or.inl hWv
    · exact Or.inr hWv
  unfold card cardIn
  simp only [ex3K3_G, ex3Verts, List.filter_cons, List.filter_nil]
  by_cases h0 : W 0 <;> by_cases h1 : W 1 <;> by_cases h2 : W 2 <;>
    simp_all

/-- Witness of a 2-element DFVS `{w, b}` (`{0, 1}`) for `K_3`. -/
def ex3K3_optDFVS (v : Fin 3) : Prop := v = 0 ∨ v = 1

instance : DecidablePred ex3K3_optDFVS := fun v => inferInstanceAs (Decidable (v = 0 ∨ v = 1))

theorem ex3K3_optDFVS_isDFVS : IsDFVS ex3K3_G ex3K3_optDFVS := by
  intro v hcyc
  cases hcyc with
  | single hadj =>
    obtain ⟨e, he, _, _⟩ := hadj
    have hmem := mem_inducedSubgraph_edges.mp he
    simp only [ex3K3_G, ex3K3AllEdges, ex3ImmEdges, ex3K3MutEdges, ex3K3_optDFVS, mkEdge3,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem.1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hmem
  | step hadj _ =>
    obtain ⟨e, he, _, _⟩ := hadj
    have hmem := mem_inducedSubgraph_edges.mp he
    simp only [ex3K3_G, ex3K3AllEdges, ex3ImmEdges, ex3K3MutEdges, ex3K3_optDFVS, mkEdge3,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem.1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hmem

/-- Machine-checked proof that `τ_DFVS(K_3) = 2`. -/
theorem ex3K3_tau_eq_two : tauDFVS ex3K3_G = 2 :=
  tauDFVS_eq_of_bounds ex3K3_dfvs_ge_two ⟨ex3K3_optDFVS, inferInstance, ex3K3_optDFVS_isDFVS, by decide⟩

private theorem ex3K3_cycle_next_mem {C : SimpleCycle ex3K3_G} {u : Fin 3} (hu : u ∈ C.verts) :
    ∃ v ∈ C.verts, Adj ex3K3_G u v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  have hi' : i < C.edges.length := by rw [C.len_eq]; exact hi
  have ⟨hsrc, hdst⟩ := C.edges_chain i hi'
  exact ⟨_, List.getElem_mem _, C.edges[i], C.edges_in _ (List.getElem_mem hi'), hsrc, hdst⟩

theorem ex3K3_W_sandwich : MixedSandwich ex3K3_G ex3_I ex3_W := by
  intro C
  have h10 : Adj ex3_I 1 0 := ⟨mkEdge3 1 0, by decide, rfl, rfl⟩
  have h02 : Adj ex3_I 0 2 := ⟨mkEdge3 0 2, by decide, rfl, rfl⟩
  have h0_mem : (0 : Fin 3) ∈ ex3_I.verts := by decide
  refine ⟨0, rfl, ?_⟩
  by_cases h0C : (0 : Fin 3) ∈ C.verts
  · exact ⟨⟨h0_mem, 0, h0C, Reach.refl 0⟩, ⟨h0_mem, 0, h0C, Reach.refl 0⟩⟩
  · obtain ⟨v0, hv0⟩ : ∃ v0 : Fin 3, v0 ∈ C.verts := ⟨_, List.getElem_mem C.length_pos⟩
    obtain ⟨v1, hv1, hadj⟩ := ex3K3_cycle_next_mem hv0
    obtain ⟨e, he, hsrc, hdst⟩ := hadj
    have hne : v0 ≠ v1 := by
      rw [← hsrc, ← hdst]
      exact ex3K3_loop_free e he
    have hv0_ne0 : v0 ≠ 0 := fun h => h0C (h ▸ hv0)
    have hv1_ne0 : v1 ≠ 0 := fun h => h0C (h ▸ hv1)
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun ⟨val, hlt⟩ =>
      match val, hlt with
      | 0, _ => Or.inl rfl
      | 1, _ => Or.inr (Or.inl rfl)
      | 2, _ => Or.inr (Or.inr rfl)
    rcases hfin3 v0 with rfl | rfl | rfl
    · exact absurd rfl hv0_ne0
    · rcases hfin3 v1 with rfl | rfl | rfl
      · exact absurd rfl hv1_ne0
      · exact absurd rfl hne
      · exact ⟨⟨h0_mem, 1, hv0, Reach.single h10⟩, ⟨h0_mem, 2, hv1, Reach.single h02⟩⟩
    · rcases hfin3 v1 with rfl | rfl | rfl
      · exact absurd rfl hv1_ne0
      · exact ⟨⟨h0_mem, 1, hv1, Reach.single h10⟩, ⟨h0_mem, 2, hv0, Reach.single h02⟩⟩
      · exact absurd rfl hne

/-- **Minimal 3-Vertex Counterexample (Loop-Free `K_3`)**:
    `W_3 = {w}` (`|W_3| = 1 < 2 = τ_DFVS(K_3)`) satisfies full cycle-surviving AND
    ARC-resistant deletion-robust coverage over ALL legal mutable deletions (`2^4 = 16` subsets)
    with zero self-loops. -/
theorem ex3K3_W_covers_cyclic : MixedCyclicCoverage ex3K3_G ex3_I ex3_W :=
  (corollary_4_2_dag_sandwich_cyclic ex3K3_I_spanning ex3_I_isDAG ex3_W).mpr ex3K3_W_sandwich

theorem ex3K3_W_covers_arc : MixedARCCoverage ex3K3_G ex3_I ex3_W :=
  (corollary_4_2_dag_sandwich_arc ex3K3_I_spanning ex3_I_isDAG ex3_W).mpr ex3K3_W_sandwich

theorem ex3K3_W_covers_all_deletions (E_del : List (Edge (Fin 3) Unit))
    (C : SimpleCycle (deleteMutableEdges ex3K3_G ex3_I E_del)) :
    ∃ w, ex3_W w ∧
      Cyclic (deleteMutableEdges ex3K3_G ex3_I E_del) w ∧
      ∃ v ∈ C.verts, Reach (deleteMutableEdges ex3K3_G ex3_I E_del) w v :=
  ex3K3_W_covers_cyclic _ (deleteMutableEdges_legal ex3K3_G ex3_I ex3K3_I_spanning E_del) C

theorem ex3K3_strict_gap : card ex3K3_G ex3_W < tauDFVS ex3K3_G := by
  rw [ex3K3_W_card, ex3K3_tau_eq_two]
  omega

/-- **Sharp 3-Vertex Minimality Theorem for Corollary 4.2**:
    Under `IsDAG I`, `|V| = 3` is the exact minimum vertex count permitting `|W| < τ_DFVS(G)` —
    impossible on `|V| ≤ 2` vertices, and realized on `|V| = 3` both with a self-loop
    (`ex3Loop_G`, 5 edges / `2^3 = 8` mutable deletions) and loop-free (`ex3K3_G`, `K_3` / `2^4 = 16`
    mutable deletions). -/
theorem corollary_4_2_sharp_three_vertex_minimality :
    (∀ {α ι : Type} [DecidableEq α] [DecidableEq ι] (G I : MultiGraph α ι),
      IsSpanningSubgraph I G → IsDAG I → G.verts.length ≤ 2 →
      ¬ ∃ (W : α → Prop) (_ : DecidablePred W), card G W < tauDFVS G ∧ MixedARCCoverage G I W) ∧
    (ex3Loop_G.verts.length = 3 ∧ IsDAG ex3_I ∧
      card ex3Loop_G ex3_W < tauDFVS ex3Loop_G ∧
      MixedARCCoverage ex3Loop_G ex3_I ex3_W ∧
      MixedCyclicCoverage ex3Loop_G ex3_I ex3_W) ∧
    (ex3K3_G.verts.length = 3 ∧ IsLoopFree ex3K3_G ∧ IsDAG ex3_I ∧
      card ex3K3_G ex3_W < tauDFVS ex3K3_G ∧
      MixedARCCoverage ex3K3_G ex3_I ex3_W ∧
      MixedCyclicCoverage ex3K3_G ex3_I ex3_W) :=
  ⟨fun _G _I hIG hdag hle2 => (theorem_two_vertex_no_strict_gap hIG hdag hle2).2.1,
   ⟨ex3Loop_verts_card, ex3_I_isDAG, ex3Loop_strict_gap, ex3Loop_W_covers_arc, ex3Loop_W_covers_cyclic⟩,
   ⟨ex3K3_verts_card, ex3K3_loop_free, ex3_I_isDAG, ex3K3_strict_gap, ex3K3_W_covers_arc, ex3K3_W_covers_cyclic⟩⟩

/-! ### 3.6.3 Structural Remark: 4-Vertex Disjoint-2-Cycles Separation Example
    (Not minimal — 3 vertices is sharp by `corollary_4_2_sharp_three_vertex_minimality`;
     retained as a loop-free structural remark with two vertex-disjoint mutable 2-cycles:
     `V = {w, a, b, c}`, `I = {b -> w, w -> c}`, `M = {w <-> a, b <-> c}`.) -/

private def mkEdge4 (u v : Fin 4) : Edge (Fin 4) Unit := ⟨u, (), v⟩

def ex4Verts : List (Fin 4) := [0, 1, 2, 3]
def ex4ImmEdges : List (Edge (Fin 4) Unit) := [mkEdge4 2 0, mkEdge4 0 3]
def ex4AllEdges : List (Edge (Fin 4) Unit) :=
  [mkEdge4 2 0, mkEdge4 0 3, mkEdge4 0 1, mkEdge4 1 0, mkEdge4 2 3, mkEdge4 3 2]

/-- Immutable DAG `I_4 = ({w, a, b, c}, {b -> w, w -> c})` with `0=w, 1=a, 2=b, 3=c`. -/
def ex4_I : MultiGraph (Fin 4) Unit where
  verts := ex4Verts
  edges := ex4ImmEdges
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

/-- Full mixed graph `G_4 = ({w, a, b, c}, I_4 ∪ {w <-> a, b <-> c})`. -/
def ex4_G : MultiGraph (Fin 4) Unit where
  verts := ex4Verts
  edges := ex4AllEdges
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

theorem ex4_I_spanning : IsSpanningSubgraph ex4_I ex4_G := by
  constructor
  · intro _; exact Iff.rfl
  · intro e he
    simp only [ex4_I, ex4_G, ex4ImmEdges, ex4AllEdges, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl <;> simp

/-- Candidate single-witness set `W_4 = {w}` (`w = 0`, cardinality `1 < 2 = τ_DFVS(G_4)`). -/
def ex4_W (v : Fin 4) : Prop := v = 0

instance : DecidablePred ex4_W := fun v => inferInstanceAs (Decidable (v = 0))

private def ex4Rank : Fin 4 → Nat
  | ⟨2, _⟩ => 0
  | ⟨0, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨1, _⟩ => 3

private theorem ex4_I_adj_rank {u v : Fin 4} (h : Adj ex4_I u v) : ex4Rank u < ex4Rank v := by
  obtain ⟨e, he, hsrc, hdst⟩ := h
  simp only [ex4_I, ex4ImmEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> (subst hsrc; subst hdst; decide)

private theorem ex4_I_reachPlus_rank {u v : Fin 4} (h : ReachPlus ex4_I u v) :
    ex4Rank u < ex4Rank v := by
  induction h with
  | single hadj => exact ex4_I_adj_rank hadj
  | step hadj _ ih => exact Nat.lt_trans (ex4_I_adj_rank hadj) ih

/-- Machine-checked proof that `I_4` is a DAG. -/
theorem ex4_I_isDAG : IsDAG ex4_I := fun _v hcyc =>
  Nat.lt_irrefl _ (ex4_I_reachPlus_rank hcyc)

/-- Explicit mutable 2-cycle `w <-> a` (`0 <-> 1`) in `G_4`. -/
def ex4_cycle_wa : SimpleCycle ex4_G where
  verts := [0, 1]
  edges := [mkEdge4 0 1, mkEdge4 1 0]
  nonempty := by decide
  verts_nodup := by decide
  len_eq := rfl
  edges_in := by decide
  edges_chain := by
    intro i hi
    match i with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl⟩

/-- Explicit mutable 2-cycle `b <-> c` (`2 <-> 3`) in `G_4`. -/
def ex4_cycle_bc : SimpleCycle ex4_G where
  verts := [2, 3]
  edges := [mkEdge4 2 3, mkEdge4 3 2]
  nonempty := by decide
  verts_nodup := by decide
  len_eq := rfl
  edges_in := by decide
  edges_chain := by
    intro i hi
    match i with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl⟩

/-- `W_4 = {w}` is NOT a DFVS of `G_4` (misses cycle `b <-> c`). -/
theorem ex4_W_not_dfvs : ¬ IsDFVS ex4_G ex4_W := by
  rw [isDFVS_iff_hits_all_simpleCycles]
  intro h
  obtain ⟨v, hv, hvw⟩ := h ex4_cycle_bc
  simp [ex4_cycle_bc, ex4_W] at hv hvw
  rcases hv with rfl | rfl <;> cases hvw

theorem ex4_W_card : card ex4_G ex4_W = 1 := by decide

/-- Every DFVS of `G_4` has cardinality `≥ 2` (must hit disjoint cycles `{w, a}` and `{b, c}`). -/
theorem ex4_dfvs_ge_two (W : Fin 4 → Prop) [DecidablePred W] (h : IsDFVS ex4_G W) :
    2 ≤ card ex4_G W := by
  rw [isDFVS_iff_hits_all_simpleCycles] at h
  obtain ⟨x, hxC, hWx⟩ := h ex4_cycle_wa
  obtain ⟨y, hyC, hWy⟩ := h ex4_cycle_bc
  exact cardIn_ge_two_of_disjoint_hits
    (P₁ := fun v => v ∈ ex4_cycle_wa.verts)
    (P₂ := fun v => v ∈ ex4_cycle_bc.verts)
    (fun v _ ⟨h1, h2⟩ => by
      simp [ex4_cycle_wa, ex4_cycle_bc] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h)
    ⟨x, ex4_cycle_wa.verts_mem_graph hxC, hxC, hWx⟩
    ⟨y, ex4_cycle_bc.verts_mem_graph hyC, hyC, hWy⟩

/-- Witness of a 2-element DFVS `{w, b}` (`{0, 2}`) for `G_4`. -/
def ex4_optDFVS (v : Fin 4) : Prop := v = 0 ∨ v = 2

instance : DecidablePred ex4_optDFVS := fun v => inferInstanceAs (Decidable (v = 0 ∨ v = 2))

theorem ex4_optDFVS_isDFVS : IsDFVS ex4_G ex4_optDFVS := by
  intro v hcyc
  cases hcyc with
  | single hadj =>
    obtain ⟨e, he, _, _⟩ := hadj
    have hmem := mem_inducedSubgraph_edges.mp he
    simp only [ex4_G, ex4AllEdges, ex4_optDFVS, mkEdge4, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem.1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hmem
  | step hadj _ =>
    obtain ⟨e, he, _, _⟩ := hadj
    have hmem := mem_inducedSubgraph_edges.mp he
    simp only [ex4_G, ex4AllEdges, ex4_optDFVS, mkEdge4, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem.1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hmem

/-- Machine-checked proof that `τ_DFVS(G_4) = 2`. -/
theorem ex4_tau_eq_two : tauDFVS ex4_G = 2 :=
  tauDFVS_eq_of_bounds ex4_dfvs_ge_two ⟨ex4_optDFVS, inferInstance, ex4_optDFVS_isDFVS, by decide⟩

private theorem ex4_G_adj_cases {u v : Fin 4} (h : Adj ex4_G u v) :
    (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 1) ∨
    (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  obtain ⟨e, he, hsrc, hdst⟩ := h
  simp only [ex4_G, ex4AllEdges, mkEdge4, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> (subst hsrc; subst hdst; simp)

private theorem ex4_cycle_next_mem {C : SimpleCycle ex4_G} {u : Fin 4} (hu : u ∈ C.verts) :
    ∃ v ∈ C.verts, Adj ex4_G u v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  have hi' : i < C.edges.length := by rw [C.len_eq]; exact hi
  have ⟨hsrc, hdst⟩ := C.edges_chain i hi'
  exact ⟨_, List.getElem_mem _, C.edges[i], C.edges_in _ (List.getElem_mem hi'), hsrc, hdst⟩

theorem ex4_W_sandwich : MixedSandwich ex4_G ex4_I ex4_W := by
  intro C
  have h20 : Adj ex4_I 2 0 := ⟨mkEdge4 2 0, by decide, rfl, rfl⟩
  have h03 : Adj ex4_I 0 3 := ⟨mkEdge4 0 3, by decide, rfl, rfl⟩
  have h0_mem : (0 : Fin 4) ∈ ex4_I.verts := by decide
  refine ⟨0, rfl, ?_⟩
  let v0 : Fin 4 := C.verts[0]'C.length_pos
  have hv0 : v0 ∈ C.verts := List.getElem_mem C.length_pos
  have hv0_cases : v0 = 0 ∨ v0 = 1 ∨ v0 = 2 ∨ v0 = 3 := by
    rcases v0 with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))
  rcases hv0_cases with h0 | h1 | h2 | h3
  · have hv0' : (0 : Fin 4) ∈ C.verts := h0 ▸ hv0
    exact ⟨⟨h0_mem, 0, hv0', Reach.refl 0⟩, ⟨h0_mem, 0, hv0', Reach.refl 0⟩⟩
  · have hv0' : (1 : Fin 4) ∈ C.verts := h1 ▸ hv0
    obtain ⟨v1, hv1, hadj⟩ := ex4_cycle_next_mem hv0'
    have hv1_eq : v1 = 0 := by
      rcases ex4_G_adj_cases hadj with h | h | h | h | h | h
      all_goals first | exact h.2 | (cases h.1)
    subst hv1_eq
    exact ⟨⟨h0_mem, 0, hv1, Reach.refl 0⟩, ⟨h0_mem, 0, hv1, Reach.refl 0⟩⟩
  · have hv0' : (2 : Fin 4) ∈ C.verts := h2 ▸ hv0
    obtain ⟨v1, hv1, hadj⟩ := ex4_cycle_next_mem hv0'
    rcases ex4_G_adj_cases hadj with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
    · exact ⟨⟨h0_mem, 0, hv1, Reach.refl 0⟩, ⟨h0_mem, 0, hv1, Reach.refl 0⟩⟩
    · cases h
    · cases h
    · cases h
    · exact ⟨⟨h0_mem, 2, hv0', Reach.single h20⟩, ⟨h0_mem, 3, hv1, Reach.single h03⟩⟩
    · cases h
  · have hv0' : (3 : Fin 4) ∈ C.verts := h3 ▸ hv0
    obtain ⟨v1, hv1, hadj⟩ := ex4_cycle_next_mem hv0'
    have hv1_eq : v1 = 2 := by
      rcases ex4_G_adj_cases hadj with h | h | h | h | h | h
      all_goals first | exact h.2 | (cases h.1)
    subst hv1_eq
    exact ⟨⟨h0_mem, 2, hv1, Reach.single h20⟩, ⟨h0_mem, 3, hv0', Reach.single h03⟩⟩

/-- **4-Vertex Structural Remark Main Theorem** (non-minimal; loop-free with two vertex-disjoint
    mutable 2-cycles): `W_4 = {w}` (`|W_4| = 1 < 2 = τ_DFVS(G_4)`) satisfies full cycle-surviving
    AND ARC-resistant deletion-robust coverage over ALL mutable-edge deletions of `G_4`. -/
theorem ex4_W_covers_cyclic : MixedCyclicCoverage ex4_G ex4_I ex4_W :=
  (corollary_4_2_dag_sandwich_cyclic ex4_I_spanning ex4_I_isDAG ex4_W).mpr ex4_W_sandwich

theorem ex4_W_covers_arc : MixedARCCoverage ex4_G ex4_I ex4_W :=
  (corollary_4_2_dag_sandwich_arc ex4_I_spanning ex4_I_isDAG ex4_W).mpr ex4_W_sandwich

theorem ex4_strict_gap : card ex4_G ex4_W < tauDFVS ex4_G := by
  rw [ex4_W_card, ex4_tau_eq_two]
  omega

/-! ### 3.6.4 Structural Remark: 5-Vertex Example (`V = {a1, b1, a2, b2, w}`, `w` outside all pure-mutable cycles)
    (Not minimal in vertex count; retained as a structural remark showing a valid singleton witness
     can have zero incident mutable edges and lie outside all pure-mutable cycles.) -/

private def mkEdge5 (u v : Fin 5) : Edge (Fin 5) Unit := ⟨u, (), v⟩

def ex5Verts : List (Fin 5) := [0, 1, 2, 3, 4]
def ex5ImmEdges : List (Edge (Fin 5) Unit) :=
  [mkEdge5 0 4, mkEdge5 4 1, mkEdge5 2 4, mkEdge5 4 3]
def ex5MutEdges : List (Edge (Fin 5) Unit) :=
  [mkEdge5 0 1, mkEdge5 1 0, mkEdge5 2 3, mkEdge5 3 2]
def ex5AllEdges : List (Edge (Fin 5) Unit) :=
  ex5ImmEdges ++ ex5MutEdges

/-- Immutable DAG `I_5 = ({a1, b1, a2, b2, w}, {a1 -> w -> b1, a2 -> w -> b2})`
    with `0=a1, 1=b1, 2=a2, 3=b2, 4=w`. -/
def ex5_I : MultiGraph (Fin 5) Unit where
  verts := ex5Verts
  edges := ex5ImmEdges
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

/-- Pure-mutable subgraph `M_5 = ({a1, b1, a2, b2, w}, {a1 <-> b1, a2 <-> b2})`. -/
def ex5_M : MultiGraph (Fin 5) Unit where
  verts := ex5Verts
  edges := ex5MutEdges
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

/-- Full mixed graph `G_5 = (V_5, I_5 ∪ M_5)`. -/
def ex5_G : MultiGraph (Fin 5) Unit where
  verts := ex5Verts
  edges := ex5AllEdges
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

theorem ex5_I_spanning : IsSpanningSubgraph ex5_I ex5_G := by
  constructor
  · intro _; exact Iff.rfl
  · intro e he
    exact List.mem_append_left _ he

def ex5_W (v : Fin 5) : Prop := v = 4

instance : DecidablePred ex5_W := fun v => inferInstanceAs (Decidable (v = 4))

private def ex5Rank : Fin 5 → Nat
  | ⟨0, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨3, _⟩ => 2

private theorem ex5_I_adj_rank {u v : Fin 5} (h : Adj ex5_I u v) : ex5Rank u < ex5Rank v := by
  obtain ⟨e, he, hsrc, hdst⟩ := h
  simp only [ex5_I, ex5ImmEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> (subst hsrc; subst hdst; decide)

private theorem ex5_I_reachPlus_rank {u v : Fin 5} (h : ReachPlus ex5_I u v) :
    ex5Rank u < ex5Rank v := by
  induction h with
  | single hadj => exact ex5_I_adj_rank hadj
  | step hadj _ ih => exact Nat.lt_trans (ex5_I_adj_rank hadj) ih

/-- Machine-checked proof that `I_5` is a strictly layered DAG. -/
theorem ex5_I_isDAG : IsDAG ex5_I := fun _v hcyc =>
  Nat.lt_irrefl _ (ex5_I_reachPlus_rank hcyc)

/-- Witness `w = 4` lies outside ALL pure-mutable cycles (`w` has zero outgoing edges in `M_5`). -/
theorem ex5_w_outside_mut_cycles : ¬ Cyclic ex5_M (4 : Fin 5) := by
  intro hcyc
  cases hcyc with
  | single hadj =>
    obtain ⟨e, he, hsrc, _⟩ := hadj
    simp only [ex5_M, ex5MutEdges, mkEdge5, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> cases hsrc
  | step hadj _ =>
    obtain ⟨e, he, hsrc, _⟩ := hadj
    simp only [ex5_M, ex5MutEdges, mkEdge5, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> cases hsrc

def ex5_cycle_1 : SimpleCycle ex5_G where
  verts := [0, 1]
  edges := [mkEdge5 0 1, mkEdge5 1 0]
  nonempty := by decide
  verts_nodup := by decide
  len_eq := rfl
  edges_in := by decide
  edges_chain := by
    intro i hi
    match i with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl⟩

def ex5_cycle_2 : SimpleCycle ex5_G where
  verts := [2, 3]
  edges := [mkEdge5 2 3, mkEdge5 3 2]
  nonempty := by decide
  verts_nodup := by decide
  len_eq := rfl
  edges_in := by decide
  edges_chain := by
    intro i hi
    match i with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl⟩

theorem ex5_W_not_dfvs : ¬ IsDFVS ex5_G ex5_W := by
  rw [isDFVS_iff_hits_all_simpleCycles]
  intro h
  obtain ⟨v, hv, hvw⟩ := h ex5_cycle_1
  simp [ex5_cycle_1, ex5_W] at hv hvw
  rcases hv with rfl | rfl <;> cases hvw

theorem ex5_W_card : card ex5_G ex5_W = 1 := by decide

theorem ex5_dfvs_ge_two (W : Fin 5 → Prop) [DecidablePred W] (h : IsDFVS ex5_G W) :
    2 ≤ card ex5_G W := by
  rw [isDFVS_iff_hits_all_simpleCycles] at h
  obtain ⟨x, hxC, hWx⟩ := h ex5_cycle_1
  obtain ⟨y, hyC, hWy⟩ := h ex5_cycle_2
  exact cardIn_ge_two_of_disjoint_hits
    (P₁ := fun v => v ∈ ex5_cycle_1.verts)
    (P₂ := fun v => v ∈ ex5_cycle_2.verts)
    (fun v _ ⟨h1, h2⟩ => by
      simp [ex5_cycle_1, ex5_cycle_2] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h)
    ⟨x, ex5_cycle_1.verts_mem_graph hxC, hxC, hWx⟩
    ⟨y, ex5_cycle_2.verts_mem_graph hyC, hyC, hWy⟩

def ex5_optDFVS (v : Fin 5) : Prop := v = 1 ∨ v = 3

instance : DecidablePred ex5_optDFVS := fun v => inferInstanceAs (Decidable (v = 1 ∨ v = 3))

private theorem ex5_opt_adj_rank {u v : Fin 5}
    (h : Adj (inducedSubgraph ex5_G (fun x => ¬ ex5_optDFVS x)) u v) :
    ex5Rank u < ex5Rank v := by
  obtain ⟨e, he, hsrc, hdst⟩ := h
  have hmem := mem_inducedSubgraph_edges.mp he
  simp only [ex5_G, ex5AllEdges, ex5ImmEdges, ex5MutEdges, ex5_optDFVS, mkEdge5,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hmem
  rcases hmem.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (subst hsrc; subst hdst; decide)
    | (exfalso; simp at hmem)

private theorem ex5_opt_reachPlus_rank {u v : Fin 5}
    (h : ReachPlus (inducedSubgraph ex5_G (fun x => ¬ ex5_optDFVS x)) u v) :
    ex5Rank u < ex5Rank v := by
  induction h with
  | single hadj => exact ex5_opt_adj_rank hadj
  | step hadj _ ih => exact Nat.lt_trans (ex5_opt_adj_rank hadj) ih

theorem ex5_optDFVS_isDFVS : IsDFVS ex5_G ex5_optDFVS := fun _v hcyc =>
  Nat.lt_irrefl _ (ex5_opt_reachPlus_rank hcyc)

/-- Machine-checked proof that `τ_DFVS(G_5) = 2`. -/
theorem ex5_tau_eq_two : tauDFVS ex5_G = 2 :=
  tauDFVS_eq_of_bounds ex5_dfvs_ge_two ⟨ex5_optDFVS, inferInstance, ex5_optDFVS_isDFVS, by decide⟩

private theorem ex5_G_adj_cases {u v : Fin 5} (h : Adj ex5_G u v) :
    (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  obtain ⟨e, he, hsrc, hdst⟩ := h
  simp only [ex5_G, ex5AllEdges, ex5ImmEdges, ex5MutEdges, mkEdge5,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (subst hsrc; subst hdst; simp)

private theorem ex5_cycle_next_mem {C : SimpleCycle ex5_G} {u : Fin 5} (hu : u ∈ C.verts) :
    ∃ v ∈ C.verts, Adj ex5_G u v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  have hi' : i < C.edges.length := by rw [C.len_eq]; exact hi
  have ⟨hsrc, hdst⟩ := C.edges_chain i hi'
  exact ⟨_, List.getElem_mem _, C.edges[i], C.edges_in _ (List.getElem_mem hi'), hsrc, hdst⟩

theorem ex5_W_sandwich : MixedSandwich ex5_G ex5_I ex5_W := by
  intro C
  have h04 : Adj ex5_I 0 4 := ⟨mkEdge5 0 4, by decide, rfl, rfl⟩
  have h41 : Adj ex5_I 4 1 := ⟨mkEdge5 4 1, by decide, rfl, rfl⟩
  have h24 : Adj ex5_I 2 4 := ⟨mkEdge5 2 4, by decide, rfl, rfl⟩
  have h43 : Adj ex5_I 4 3 := ⟨mkEdge5 4 3, by decide, rfl, rfl⟩
  have h4_mem : (4 : Fin 5) ∈ ex5_I.verts := by decide
  refine ⟨4, rfl, ?_⟩
  let v0 : Fin 5 := C.verts[0]'C.length_pos
  have hv0 : v0 ∈ C.verts := List.getElem_mem C.length_pos
  have hv0_cases : v0 = 0 ∨ v0 = 1 ∨ v0 = 2 ∨ v0 = 3 ∨ v0 = 4 := by
    rcases v0 with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rcases hv0_cases with h0 | h1 | h2 | h3 | h4
  · have hv0' : (0 : Fin 5) ∈ C.verts := h0 ▸ hv0
    obtain ⟨v1, hv1, hadj⟩ := ex5_cycle_next_mem hv0'
    rcases ex5_G_adj_cases hadj with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨⟨h4_mem, 4, hv1, Reach.refl 4⟩, ⟨h4_mem, 4, hv1, Reach.refl 4⟩⟩
    · cases h
    · cases h
    · cases h
    · exact ⟨⟨h4_mem, 0, hv0', Reach.single h04⟩, ⟨h4_mem, 1, hv1, Reach.single h41⟩⟩
    · cases h
    · cases h
    · cases h
  · have hv0' : (1 : Fin 5) ∈ C.verts := h1 ▸ hv0
    obtain ⟨v1, hv1, hadj⟩ := ex5_cycle_next_mem hv0'
    have hv1_eq : v1 = 0 := by
      rcases ex5_G_adj_cases hadj with h | h | h | h | h | h | h | h
      all_goals first | exact h.2 | (cases h.1)
    subst hv1_eq
    exact ⟨⟨h4_mem, 0, hv1, Reach.single h04⟩, ⟨h4_mem, 1, hv0', Reach.single h41⟩⟩
  · have hv0' : (2 : Fin 5) ∈ C.verts := h2 ▸ hv0
    obtain ⟨v1, hv1, hadj⟩ := ex5_cycle_next_mem hv0'
    rcases ex5_G_adj_cases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
    · cases h
    · cases h
    · exact ⟨⟨h4_mem, 4, hv1, Reach.refl 4⟩, ⟨h4_mem, 4, hv1, Reach.refl 4⟩⟩
    · cases h
    · cases h
    · cases h
    · exact ⟨⟨h4_mem, 2, hv0', Reach.single h24⟩, ⟨h4_mem, 3, hv1, Reach.single h43⟩⟩
    · cases h
  · have hv0' : (3 : Fin 5) ∈ C.verts := h3 ▸ hv0
    obtain ⟨v1, hv1, hadj⟩ := ex5_cycle_next_mem hv0'
    have hv1_eq : v1 = 2 := by
      rcases ex5_G_adj_cases hadj with h | h | h | h | h | h | h | h
      all_goals first | exact h.2 | (cases h.1)
    subst hv1_eq
    exact ⟨⟨h4_mem, 2, hv1, Reach.single h24⟩, ⟨h4_mem, 3, hv0', Reach.single h43⟩⟩
  · have hv0' : (4 : Fin 5) ∈ C.verts := h4 ▸ hv0
    exact ⟨⟨h4_mem, 4, hv0', Reach.refl 4⟩, ⟨h4_mem, 4, hv0', Reach.refl 4⟩⟩

/-- **5-Vertex Remark Counterexample Main Theorem**: `W_5 = {w}` (`|W_5| = 1 < 2 = τ_DFVS(G_5)`),
    with `w` outside all pure-mutable cycles, satisfies full deletion-robust coverage over ALL
    mutable-edge deletions of `G_5`. -/
theorem ex5_W_covers_cyclic : MixedCyclicCoverage ex5_G ex5_I ex5_W :=
  (corollary_4_2_dag_sandwich_cyclic ex5_I_spanning ex5_I_isDAG ex5_W).mpr ex5_W_sandwich

theorem ex5_W_covers_arc : MixedARCCoverage ex5_G ex5_I ex5_W :=
  (corollary_4_2_dag_sandwich_arc ex5_I_spanning ex5_I_isDAG ex5_W).mpr ex5_W_sandwich

theorem ex5_strict_gap : card ex5_G ex5_W < tauDFVS ex5_G := by
  rw [ex5_W_card, ex5_tau_eq_two]
  omega

end Counterexamples

/-! ## 3.7 General Mixed Mutable/Immutable Coverage Without `IsDAG(I)` (Direction 4A) -/

section GeneralMixedBoundary

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- General closed-form ARC-resistant mixed coverage criterion (no `IsDAG I` assumption):
    `∀ simple cycle C of G, W ∩ (Reach_I(V(C)) ∪ CycleReach(I)) ∩ Pred_I(V(C)) ≠ ∅`. -/
def MixedGeneralARC (G I : MultiGraph α ι) (W : α → Prop) : Prop :=
  ∀ C : SimpleCycle G,
    ∃ w, W w ∧
      (ReachSet I (fun v => v ∈ C.verts) w ∨ CycleReach I w) ∧
      PredSet I (fun v => v ∈ C.verts) w

/-- General closed-form ARC+Tarjan-resistant mixed coverage criterion (no `IsDAG I` assumption):
    `∀ simple cycle C of G, W ∩ (Reach_I(V(C)) ∪ Cyclic(I)) ∩ Pred_I(V(C)) ≠ ∅`. -/
def MixedGeneralCyclic (G I : MultiGraph α ι) (W : α → Prop) : Prop :=
  ∀ C : SimpleCycle G,
    ∃ w, W w ∧
      (ReachSet I (fun v => v ∈ C.verts) w ∨ Cyclic I w) ∧
      PredSet I (fun v => v ∈ C.verts) w

/-- Vertex `u` lies in a **source non-trivial SCC** of `I`: `u` is cyclic in `I` and no cyclic
    vertex of a strictly upstream SCC of `I` reaches `u`. -/
def IsSourceCyclic (I : MultiGraph α ι) (u : α) : Prop :=
  Cyclic I u ∧ ∀ y, Cyclic I y → Reach I y u → Reach I u y

/-- Residual graph `G_dag = G[V \ CycleReach(I)]` after peeling away all vertices reachable
    in `I` from immutable cycles. -/
def residualDAGGraph (G I : MultiGraph α ι) [DecidablePred (CycleReach I)] : MultiGraph α ι :=
  inducedSubgraph G (fun v => ¬ CycleReach I v)

/-- Residual immutable subgraph `I_dag = I[V \ CycleReach(I)]` (always a DAG). -/
def residualImmDAG (I : MultiGraph α ι) [DecidablePred (CycleReach I)] : MultiGraph α ι :=
  inducedSubgraph I (fun v => ¬ CycleReach I v)

/-! ### Local Self-Contained Helpers (Zero Clash When Spliced Into `CycleCoverage.lean`) -/

private theorem dir4a_reach_I_or_from_C {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (C : SimpleCycle G)
    {x w : α} (hr : Reach (minimalCycleGraph G I hIG C) x w) :
    Reach I x w ∨ ∃ u ∈ C.verts, Reach I u w := by
  induction hr with
  | refl a => exact Or.inl (Reach.refl a)
  | step hadj _ ih =>
    cases ih with
    | inr h => exact Or.inr h
    | inl hbc =>
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      cases mem_unionEdges_edges.mp he with
      | inl hI => exact Or.inl (Reach.step ⟨e, hI, hsrc, hdst⟩ hbc)
      | inr hC => exact Or.inr ⟨_, hdst ▸ (C.edges_endpoints_mem hC).2, hbc⟩

private theorem dir4a_reach_I_from_C {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (C : SimpleCycle G)
    {x w : α} (hr : Reach (minimalCycleGraph G I hIG C) x w) (hx : x ∈ C.verts) :
    ∃ u ∈ C.verts, Reach I u w := by
  cases dir4a_reach_I_or_from_C hIG C hr with
  | inl hI => exact ⟨x, hx, hI⟩
  | inr h => exact h

private theorem dir4a_reach_I_to_C {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (C : SimpleCycle G)
    {w v : α} (hr : Reach (minimalCycleGraph G I hIG C) w v) (hv : v ∈ C.verts) :
    ∃ v' ∈ C.verts, Reach I w v' := by
  induction hr with
  | refl a => exact ⟨a, hv, Reach.refl a⟩
  | step hadj _ ih =>
    obtain ⟨e, he, hsrc, hdst⟩ := hadj
    cases mem_unionEdges_edges.mp he with
    | inr hC => exact ⟨_, hsrc ▸ (C.edges_endpoints_mem hC).1, Reach.refl _⟩
    | inl hI =>
      obtain ⟨v', hv', hbv'⟩ := ih hv
      exact ⟨v', hv', Reach.step ⟨e, hI, hsrc, hdst⟩ hbv'⟩

private theorem dir4a_list_exists_max {β : Type} (xs : List β) (hne : xs ≠ []) (f : β → Nat) :
    ∃ x ∈ xs, ∀ y ∈ xs, f y ≤ f x := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
      cases List.mem_cons.mp hy with
      | inl h => subst h; exact Nat.le_refl _
      | inr h => cases h
    | cons b t' =>
      obtain ⟨m, hm, hmax⟩ := ih (List.cons_ne_nil b t')
      by_cases hle : f m ≤ f a
      · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
        cases List.mem_cons.mp hy with
        | inl h => subst h; exact Nat.le_refl _
        | inr h => exact Nat.le_trans (hmax y h) hle
      · refine ⟨m, List.mem_cons_of_mem a hm, fun y hy => ?_⟩
        cases List.mem_cons.mp hy with
        | inl h => subst h; omega
        | inr h => exact hmax y h

private theorem dir4a_cycleReach_mem_verts {G : MultiGraph α ι} {w : α}
    (hcr : CycleReach G w) : w ∈ G.verts := by
  obtain ⟨x, hcyc, hr⟩ := hcr
  cases hr with
  | refl => exact hcyc.src_mem
  | step hadj hr' =>
    cases hr' with
    | refl => exact hadj.dst_mem
    | step hadj2 hr2 => exact (ReachPlus.of_adj_reach hadj2 hr2).dst_mem

private theorem dir4a_cycleReach_closed {G : MultiGraph α ι} {u v : α}
    (hu : CycleReach G u) (hr : Reach G u v) : CycleReach G v := by
  obtain ⟨x, hx, hxu⟩ := hu
  exact ⟨x, hx, hxu.trans hr⟩

private theorem dir4a_forall_imp_of_cardIn_le {V : List α} (hnd : V.Nodup)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hsub : ∀ x ∈ V, P x → Q x) (hle : cardIn V Q ≤ cardIn V P) :
    ∀ x ∈ V, Q x → P x := by
  intro x hx hQx
  by_cases hPx : P x
  · exact hPx
  · exfalso
    have hx1 : cardIn V (fun z => z = x) = 1 := cardIn_singleton hnd hx
    have hunion : cardIn V (fun z => P z ∨ z = x) =
        cardIn V P + cardIn V (fun z => z = x) :=
      cardIn_union_disjoint (fun z _ ⟨hPz, hzx⟩ => hPx (hzx ▸ hPz))
    have hmono : cardIn V (fun z => P z ∨ z = x) ≤ cardIn V Q :=
      cardIn_mono (fun z hz h => h.elim (hsub z hz) (fun hzx => hzx ▸ hQx))
    omega

/-- Every cyclic vertex `x` of a finite graph `I` is reached in `I` by at least one
    source cyclic vertex `u` (`IsSourceCyclic I u`). -/
theorem exists_source_cyclic_reaching {I : MultiGraph α ι} {x : α} (hcyc : Cyclic I x) :
    ∃ u, IsSourceCyclic I u ∧ Reach I u x := by
  classical
  let S : List α := I.verts.filter (fun y => decide (Cyclic I y ∧ Reach I y x))
  have hxS : x ∈ S := by
    simp only [S, List.mem_filter, decide_eq_true_eq]
    exact ⟨hcyc.src_mem, hcyc, Reach.refl x⟩
  have hS_ne : S ≠ [] := by
    intro hnil; rw [hnil] at hxS; cases hxS
  let f : α → Nat := fun y => cardIn I.verts (fun z => Reach I y z)
  obtain ⟨u, huS, humax⟩ := dir4a_list_exists_max S hS_ne f
  have hu_spec : u ∈ I.verts ∧ Cyclic I u ∧ Reach I u x := by
    simp only [S, List.mem_filter, decide_eq_true_eq] at huS
    exact huS
  refine ⟨u, ⟨hu_spec.2.1, ?_⟩, hu_spec.2.2⟩
  intro y hy_cyc hr_yu
  have hyS : y ∈ S := by
    simp only [S, List.mem_filter, decide_eq_true_eq]
    exact ⟨hy_cyc.src_mem, hy_cyc, hr_yu.trans hu_spec.2.2⟩
  have hle : cardIn I.verts (fun z => Reach I y z) ≤ cardIn I.verts (fun z => Reach I u z) :=
    humax y hyS
  have hsub : ∀ z ∈ I.verts, Reach I u z → Reach I y z :=
    fun _ _ h => hr_yu.trans h
  exact dir4a_forall_imp_of_cardIn_le I.verts_nodup hsub hle y hy_cyc.src_mem (Reach.refl y)

/-! ### 3.7.1 Exact Per-Cycle Characterizations Without `IsDAG(I)` -/

/-- Exact vertex-level equivalence for cycle-surviving coverage on `G_C = (V, E_imm ∪ E(C))`
    for **arbitrary** immutable subgraph `I` (no `IsDAG I` assumption). -/
theorem general_cyclic_vertex_equiv {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (C : SimpleCycle G) (w : α) :
    (Cyclic (minimalCycleGraph G I hIG C) w ∧ ∃ v ∈ C.verts, Reach (minimalCycleGraph G I hIG C) w v) ↔
    ((ReachSet I (fun v => v ∈ C.verts) w ∨ Cyclic I w) ∧ PredSet I (fun v => v ∈ C.verts) w) := by
  constructor
  · rintro ⟨hcyc, v, hv, hr_wv⟩
    have hw_in_I : w ∈ I.verts := hcyc.src_mem
    obtain ⟨v', hv'C, hr_wv'_I⟩ := dir4a_reach_I_to_C hIG C hr_wv hv
    refine ⟨?_, ⟨hw_in_I, v', hv'C, hr_wv'_I⟩⟩
    obtain ⟨D, hwD⟩ := exists_simpleCycle_through_of_cyclic hcyc
    by_cases hex : ∃ e ∈ D.edges, e ∈ C.edges
    · obtain ⟨e, heD, heC⟩ := hex
      have hu0D : e.src ∈ D.verts := (D.edges_endpoints_mem heD).1
      have hu0C : e.src ∈ C.verts := (C.edges_endpoints_mem heC).1
      have hr_u0w : Reach (minimalCycleGraph G I hIG C) e.src w := (D.reachPlus_all hu0D hwD).toReach
      obtain ⟨u, huC, hr_uw_I⟩ := dir4a_reach_I_from_C hIG C hr_u0w hu0C
      exact Or.inl ⟨hw_in_I, u, huC, hr_uw_I⟩
    · have hall_I : ∀ e ∈ D.edges, e ∈ I.edges := by
        intro e he
        cases mem_unionEdges_edges.mp (D.edges_in e he) with
        | inl hI => exact hI
        | inr hC => exact absurd ⟨e, he, hC⟩ hex
      let D_I : SimpleCycle I := {
        verts := D.verts
        edges := D.edges
        nonempty := D.nonempty
        verts_nodup := D.verts_nodup
        len_eq := D.len_eq
        edges_in := hall_I
        edges_chain := D.edges_chain
      }
      exact Or.inr (D_I.all_cyclic hwD)
  · rintro ⟨hleft, ⟨_, v, hvC, hr_wv_I⟩⟩
    have hI_in : ∀ e ∈ I.edges, e ∈ (minimalCycleGraph G I hIG C).edges :=
      fun e he => mem_unionEdges_edges.mpr (Or.inl he)
    have hr_wv : Reach (minimalCycleGraph G I hIG C) w v := hr_wv_I.mono hI_in
    cases hleft with
    | inl hreach =>
      obtain ⟨_, u, huC, hr_uw_I⟩ := hreach
      have hr_uw : Reach (minimalCycleGraph G I hIG C) u w := hr_uw_I.mono hI_in
      have hC_vu : ReachPlus (minimalCycleGraph G I hIG C) v u :=
        (cycleInMinimalGraph G I hIG C).reachPlus_all hvC huC
      exact ⟨hr_wv.trans_reachPlus (hC_vu.trans_reach hr_uw), v, hvC, hr_wv⟩
    | inr hcyc_I =>
      exact ⟨hcyc_I.mono hI_in, v, hvC, hr_wv⟩

/-- Exact vertex-level equivalence for ARC-resistant coverage on `G_C = (V, E_imm ∪ E(C))`
    for **arbitrary** immutable subgraph `I` (no `IsDAG I` assumption). -/
theorem general_arc_vertex_equiv {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (C : SimpleCycle G) (w : α) :
    (CycleReach (minimalCycleGraph G I hIG C) w ∧ ∃ v ∈ C.verts, Reach (minimalCycleGraph G I hIG C) w v) ↔
    ((ReachSet I (fun v => v ∈ C.verts) w ∨ CycleReach I w) ∧ PredSet I (fun v => v ∈ C.verts) w) := by
  constructor
  · rintro ⟨hcr, v, hv, hr_wv⟩
    have hw_in_I : w ∈ I.verts :=
      ((minimalCycleGraph_legal G I hIG C).1.1 w).mpr (dir4a_cycleReach_mem_verts hcr)
    obtain ⟨v', hv'C, hr_wv'_I⟩ := dir4a_reach_I_to_C hIG C hr_wv hv
    refine ⟨?_, ⟨hw_in_I, v', hv'C, hr_wv'_I⟩⟩
    obtain ⟨x, hcyc_x, hr_xw⟩ := hcr
    obtain ⟨D, hxD⟩ := exists_simpleCycle_through_of_cyclic hcyc_x
    by_cases hex : ∃ e ∈ D.edges, e ∈ C.edges
    · obtain ⟨e, heD, heC⟩ := hex
      have hu0D : e.src ∈ D.verts := (D.edges_endpoints_mem heD).1
      have hu0C : e.src ∈ C.verts := (C.edges_endpoints_mem heC).1
      have hr_u0w : Reach (minimalCycleGraph G I hIG C) e.src w :=
        (D.reachPlus_all hu0D hxD).toReach.trans hr_xw
      obtain ⟨u, huC, hr_uw_I⟩ := dir4a_reach_I_from_C hIG C hr_u0w hu0C
      exact Or.inl ⟨hw_in_I, u, huC, hr_uw_I⟩
    · have hall_I : ∀ e ∈ D.edges, e ∈ I.edges := by
        intro e he
        cases mem_unionEdges_edges.mp (D.edges_in e he) with
        | inl hI => exact hI
        | inr hC => exact absurd ⟨e, he, hC⟩ hex
      let D_I : SimpleCycle I := {
        verts := D.verts
        edges := D.edges
        nonempty := D.nonempty
        verts_nodup := D.verts_nodup
        len_eq := D.len_eq
        edges_in := hall_I
        edges_chain := D.edges_chain
      }
      have hcyc_x_I : Cyclic I x := D_I.all_cyclic hxD
      cases dir4a_reach_I_or_from_C hIG C hr_xw with
      | inl hr_xw_I => exact Or.inr ⟨x, hcyc_x_I, hr_xw_I⟩
      | inr hfrom =>
        obtain ⟨u, huC, hr_uw_I⟩ := hfrom
        exact Or.inl ⟨hw_in_I, u, huC, hr_uw_I⟩
  · rintro ⟨hleft, hpred⟩
    have hI_in : ∀ e ∈ I.edges, e ∈ (minimalCycleGraph G I hIG C).edges :=
      fun e he => mem_unionEdges_edges.mpr (Or.inl he)
    cases hleft with
    | inl hreach =>
      obtain ⟨hcyc, hreach_C⟩ := (general_cyclic_vertex_equiv hIG C w).mpr ⟨Or.inl hreach, hpred⟩
      exact ⟨hcyc.toCycleReach, hreach_C⟩
    | inr hcr_I =>
      obtain ⟨_, v, hvC, hr_wv_I⟩ := hpred
      exact ⟨hcr_I.mono hI_in, v, hvC, hr_wv_I.mono hI_in⟩

/-- **Theorem 4A.1a (General Mixed Cyclic Coverage Characterization — No `IsDAG I`)**:
    For every mixed multigraph `(G, I)`, `MixedCyclicCoverage G I W ↔ MixedGeneralCyclic G I W`. -/
theorem theorem_4A_general_mixed_cyclic_iff {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (W : α → Prop) :
    MixedCyclicCoverage G I W ↔ MixedGeneralCyclic G I W := by
  rw [corollary_4_2_cyclic_minimal hIG]
  unfold MixedGeneralCyclic
  constructor
  · intro h C
    obtain ⟨w, hWw, hcyc, hreach⟩ := h C
    exact ⟨w, hWw, (general_cyclic_vertex_equiv hIG C w).mp ⟨hcyc, hreach⟩⟩
  · intro h C
    obtain ⟨w, hWw, hgen⟩ := h C
    obtain ⟨hcyc, hreach⟩ := (general_cyclic_vertex_equiv hIG C w).mpr hgen
    exact ⟨w, hWw, hcyc, hreach⟩

/-- **Theorem 4A.1b (General Mixed ARC Coverage Characterization — No `IsDAG I`)**:
    For every mixed multigraph `(G, I)`, `MixedARCCoverage G I W ↔ MixedGeneralARC G I W`. -/
theorem theorem_4A_general_mixed_arc_iff {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (W : α → Prop) :
    MixedARCCoverage G I W ↔ MixedGeneralARC G I W := by
  rw [corollary_4_2_arc_minimal hIG]
  unfold MixedGeneralARC
  constructor
  · intro h C
    obtain ⟨w, hWw, hcr, hreach⟩ := h C
    exact ⟨w, hWw, (general_arc_vertex_equiv hIG C w).mp ⟨hcr, hreach⟩⟩
  · intro h C
    obtain ⟨w, hWw, hgen⟩ := h C
    obtain ⟨hcr, hreach⟩ := (general_arc_vertex_equiv hIG C w).mpr hgen
    exact ⟨w, hWw, hcr, hreach⟩

/-! ### 3.7.2 Global Collapse (`MixedARCCoverage ↔ MixedCyclicCoverage`, No `IsDAG I`) -/

/-- Every source non-trivial SCC of `I` must contain a witness `w ∈ W` under `MixedGeneralARC`. -/
theorem source_cyclic_hit_of_general_arc {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) {W : α → Prop}
    (hga : MixedGeneralARC G I W) {u : α} (hsrc : IsSourceCyclic I u) :
    ∃ w, W w ∧ SameSCC I u w ∧ Cyclic I w := by
  obtain ⟨D0, huD0⟩ := exists_simpleCycle_through_of_cyclic hsrc.1
  let D0_G : SimpleCycle G := D0.mapSubgraph hIG.2
  obtain ⟨w, hWw, hleft, ⟨_, v0, hv0D, hr_wv0⟩⟩ := hga D0_G
  have hv0D0 : v0 ∈ D0.verts := hv0D
  have hr_wu : Reach I w u := hr_wv0.trans (D0.reachPlus_all hv0D0 huD0).toReach
  have hr_uw : Reach I u w := by
    cases hleft with
    | inl hreach =>
      obtain ⟨_, u1, hu1D, hr_u1w⟩ := hreach
      have hu1D0 : u1 ∈ D0.verts := hu1D
      exact (D0.reachPlus_all huD0 hu1D0).toReach.trans hr_u1w
    | inr hcr =>
      obtain ⟨y, hcyc_y, hr_yw⟩ := hcr
      have hr_yu : Reach I y u := hr_yw.trans hr_wu
      have hr_uy : Reach I u y := hsrc.2 y hcyc_y hr_yu
      exact hr_uy.trans hr_yw
  have hsame : SameSCC I u w := ⟨hr_uw, hr_wu⟩
  exact ⟨w, hWw, hsame, hsrc.1.of_sameSCC hsame⟩

/-- **Theorem 4A.2 (Unconditional Global Collapse of ARC & Tarjan-Resistant Mixed Coverage)**:
    Although per-cycle ARC-resistant and cycle-surviving survival genuinely differ on a single
    fixed cycle when `¬ IsDAG I` (see `ex3PerCycleSep_*` below), **globally over all cycles of `G`**
    `MixedARCCoverage G I W` and `MixedCyclicCoverage G I W` coincide on EVERY finite mixed graph
    `(G, I)` without requiring `IsDAG I`. -/
theorem theorem_4A_global_arc_iff_cyclic {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (W : α → Prop) :
    MixedARCCoverage G I W ↔ MixedCyclicCoverage G I W := by
  constructor
  · intro harc
    have hga : MixedGeneralARC G I W := (theorem_4A_general_mixed_arc_iff hIG W).mp harc
    rw [theorem_4A_general_mixed_cyclic_iff hIG W]
    intro C
    obtain ⟨w, hWw, hleft, ⟨hwI, vC, hvC, hr_wvC⟩⟩ := hga C
    cases hleft with
    | inl hreachC =>
      exact ⟨w, hWw, Or.inl hreachC, ⟨hwI, vC, hvC, hr_wvC⟩⟩
    | inr hcr_I =>
      obtain ⟨x0, hcyc_x0, hr_x0w⟩ := hcr_I
      obtain ⟨u, hsrc_u, hr_ux0⟩ := exists_source_cyclic_reaching hcyc_x0
      obtain ⟨w0, hWw0, hsame, hcyc_w0⟩ := source_cyclic_hit_of_general_arc hIG hga hsrc_u
      have hr_w0_vC : Reach I w0 vC := hsame.2.trans (hr_ux0.trans (hr_x0w.trans hr_wvC))
      exact ⟨w0, hWw0, Or.inr hcyc_w0, ⟨hcyc_w0.src_mem, vC, hvC, hr_w0_vC⟩⟩
  · intro hcyc G' hleg C
    obtain ⟨w, hWw, hw_cyc, v, hvC, hr⟩ := hcyc G' hleg C
    exact ⟨w, hWw, hw_cyc.toCycleReach, v, hvC, hr⟩

/-! ### 3.7.3 Exact Source-SCC Decomposition to Residual Immutable DAG -/

theorem residualImmDAG_spanning {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) [DecidablePred (CycleReach I)] :
    IsSpanningSubgraph (residualImmDAG I) (residualDAGGraph G I) := by
  constructor
  · intro v
    simp only [residualImmDAG, residualDAGGraph, mem_inducedSubgraph_verts, hIG.1 v]
  · intro e he
    have ⟨hI, hsrc, hdst⟩ := mem_inducedSubgraph_edges.mp he
    exact mem_inducedSubgraph_edges.mpr ⟨hIG.2 e hI, hsrc, hdst⟩

/-- Peeling off `CycleReach(I)` unconditionally leaves an acyclic immutable residual `I_dag`. -/
theorem residualImmDAG_isDAG (I : MultiGraph α ι) [DecidablePred (CycleReach I)] :
    IsDAG (residualImmDAG I) := by
  intro v hcyc
  have hv_mem : v ∈ (residualImmDAG I).verts := hcyc.src_mem
  have hnot_cr : ¬ CycleReach I v := (mem_inducedSubgraph_verts.mp hv_mem).2
  have hcyc_I : Cyclic I v := hcyc.mono (inducedSubgraph_isSubgraph I _).2
  exact hnot_cr hcyc_I.toCycleReach

private theorem dir4a_reach_to_residualImmDAG {I : MultiGraph α ι} [DecidablePred (CycleReach I)]
    {u v : α} (hr : Reach I u v) (hv : ¬ CycleReach I v) :
    Reach (residualImmDAG I) u v := by
  induction hr with
  | refl a => exact Reach.refl a
  | step hadj hr' ih =>
    rename_i a b c
    have hnot_b : ¬ CycleReach I b := fun hcb => hv (dir4a_cycleReach_closed hcb hr')
    have hnot_a : ¬ CycleReach I a := fun hca => hnot_b (dir4a_cycleReach_closed hca (Reach.single hadj))
    obtain ⟨e, he, hsrc, hdst⟩ := hadj
    have he_dag : e ∈ (residualImmDAG I).edges :=
      mem_inducedSubgraph_edges.mpr ⟨he, hsrc ▸ hnot_a, hdst ▸ hnot_b⟩
    exact Reach.step ⟨e, he_dag, hsrc, hdst⟩ (ih hv)

/-- **Theorem 4A.3 (Exact Source-SCC Decomposition to Residual Immutable DAG)**:
    For every mixed multigraph `(G, I)`, peeling off `CycleReach(I)` leaves a canonical
    immutable-DAG residual `(G_dag, I_dag)` independent of `W`, and both `MixedARCCoverage` and
    `MixedCyclicCoverage` factor cleanly into:
    1. hitting every source non-trivial SCC of `I` (inside `CycleReach(I)`), AND
    2. satisfying the immutable-DAG sandwich criterion `MixedSandwich` on `(G_dag, I_dag)`. -/
theorem theorem_4A_exact_decomposition {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) [DecidablePred (CycleReach I)]
    (W : α → Prop) :
    MixedARCCoverage G I W ↔
      (∀ u, IsSourceCyclic I u → ∃ w, W w ∧ SameSCC I u w) ∧
      MixedSandwich (residualDAGGraph G I) (residualImmDAG I) W := by
  constructor
  · intro harc
    have hga : MixedGeneralARC G I W := (theorem_4A_general_mixed_arc_iff hIG W).mp harc
    have hgc : MixedGeneralCyclic G I W :=
      (theorem_4A_general_mixed_cyclic_iff hIG W).mp ((theorem_4A_global_arc_iff_cyclic hIG W).mp harc)
    constructor
    · intro u hu
      obtain ⟨w, hWw, hsame, _⟩ := source_cyclic_hit_of_general_arc hIG hga hu
      exact ⟨w, hWw, hsame⟩
    · intro C_dag
      let C : SimpleCycle G := C_dag.mapSubgraph (inducedSubgraph_isSubgraph G _).2
      obtain ⟨w, hWw, hleft, ⟨hwI, v, hvC, hr_wv⟩⟩ := hgc C
      have hv_dag : v ∈ (residualDAGGraph G I).verts := C_dag.verts_mem_graph hvC
      have hnot_cr_v : ¬ CycleReach I v := (mem_inducedSubgraph_verts.mp hv_dag).2
      have hnot_cr_w : ¬ CycleReach I w := fun hcw => hnot_cr_v (dir4a_cycleReach_closed hcw hr_wv)
      have hw_Idag : w ∈ (residualImmDAG I).verts :=
        mem_inducedSubgraph_verts.mpr ⟨hwI, hnot_cr_w⟩
      cases hleft with
      | inr hcyc_w => exact absurd hcyc_w.toCycleReach hnot_cr_w
      | inl hreach =>
        obtain ⟨_, u, huC, hr_uw⟩ := hreach
        exact ⟨w, hWw,
          ⟨hw_Idag, u, huC, dir4a_reach_to_residualImmDAG hr_uw hnot_cr_w⟩,
          ⟨hw_Idag, v, hvC, dir4a_reach_to_residualImmDAG hr_wv hnot_cr_v⟩⟩
  · rintro ⟨hsrc, hsand_dag⟩
    rw [theorem_4A_global_arc_iff_cyclic hIG W, theorem_4A_general_mixed_cyclic_iff hIG W]
    intro C
    by_cases hex : ∃ v ∈ C.verts, CycleReach I v
    · obtain ⟨v, hvC, x, hcyc_x, hr_xv⟩ := hex
      obtain ⟨u, hsrc_u, hr_ux⟩ := exists_source_cyclic_reaching hcyc_x
      obtain ⟨w, hWw, hsame⟩ := hsrc u hsrc_u
      have hcyc_w : Cyclic I w := hsrc_u.1.of_sameSCC hsame
      have hr_wv : Reach I w v := hsame.2.trans (hr_ux.trans hr_xv)
      exact ⟨w, hWw, Or.inr hcyc_w, ⟨hcyc_w.src_mem, v, hvC, hr_wv⟩⟩
    · have hall_not : ∀ v ∈ C.verts, ¬ CycleReach I v := fun v hv hcr => hex ⟨v, hv, hcr⟩
      let C_dag : SimpleCycle (residualDAGGraph G I) := C.toInduced hall_not
      obtain ⟨w, hWw, ⟨hw_Idag, u, huC, hr_uw_dag⟩, ⟨_, v, hvC, hr_wv_dag⟩⟩ := hsand_dag C_dag
      have hwI : w ∈ I.verts := (mem_inducedSubgraph_verts.mp hw_Idag).1
      have hsubI : ∀ e ∈ (residualImmDAG I).edges, e ∈ I.edges :=
        (inducedSubgraph_isSubgraph I _).2
      exact ⟨w, hWw,
        Or.inl ⟨hwI, u, huC, hr_uw_dag.mono hsubI⟩,
        ⟨hwI, v, hvC, hr_wv_dag.mono hsubI⟩⟩

/-- **Corollary 4A.4 (Pure-Immutable / Verona Endpoint — Tightened to Source Non-Trivial SCCs)**:
    When `E_mut = ∅` (`I = G`), `G_dag = I_dag` is a DAG so the residual sandwich holds vacuously;
    deletion-robust coverage holds iff `W` hits every **source** non-trivial SCC of `G`. -/
theorem theorem_4A_pure_immutable_source_sccs (G : MultiGraph α ι) (W : α → Prop) :
    MixedARCCoverage G G W ↔ ∀ u, IsSourceCyclic G u → ∃ w, W w ∧ SameSCC G u w := by
  classical
  have hGG : IsSpanningSubgraph G G := ⟨fun _ => Iff.rfl, fun _ h => h⟩
  rw [theorem_4A_exact_decomposition hGG W]
  constructor
  · exact fun h => h.1
  · intro hsrc
    refine ⟨hsrc, fun C_dag => ?_⟩
    exact False.elim ((isDAG_iff_no_simpleCycle (residualImmDAG G)).mp (residualImmDAG_isDAG G) C_dag)

/-! ### 3.7.4 Sharp 1-Vertex Impossibility Without `IsDAG(I)` -/

/-- **1-Vertex Impossibility Theorem (Without `IsDAG I`)**:
    Even when `I` may contain cycles, on at most 1 vertex (`|V| ≤ 1`) every ARC-resistant or
    cycle-surviving witness set `W` is already a DFVS of `G`, so no `W` satisfies `|W| < τ_DFVS(G)`. -/
theorem theorem_one_vertex_impossibility_general {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (hle1 : G.verts.length ≤ 1)
    (W : α → Prop) [DecidablePred W] :
    (MixedARCCoverage G I W ↔ IsDFVS G W) ∧
    (MixedCyclicCoverage G I W ↔ IsDFVS G W) ∧
    (MixedARCCoverage G I W → tauDFVS G ≤ card G W) := by
  have hiff : MixedARCCoverage G I W ↔ IsDFVS G W := by
    rw [theorem_4A_general_mixed_arc_iff hIG W, isDFVS_iff_hits_all_simpleCycles]
    constructor
    · intro hga C
      obtain ⟨w, hWw, _, ⟨hwI, v, hvC, _⟩⟩ := hga C
      have hwG : w ∈ G.verts := (hIG.1 w).mp hwI
      have hvG : v ∈ G.verts := C.verts_mem_graph hvC
      have hwv : w = v := by
        by_cases heq : w = v
        · exact heq
        · exfalso
          have h1 : cardIn G.verts (fun x => x = w) = 1 := cardIn_singleton G.verts_nodup hwG
          have h2 : cardIn G.verts (fun x => x = v) = 1 := cardIn_singleton G.verts_nodup hvG
          have hu : cardIn G.verts (fun x => x = w ∨ x = v) =
              cardIn G.verts (fun x => x = w) + cardIn G.verts (fun x => x = v) :=
            cardIn_union_disjoint (fun _ _ ⟨a, b⟩ => heq (a.symm.trans b))
          have hle := cardIn_le_length G.verts (fun x => x = w ∨ x = v)
          omega
      exact ⟨w, hwv ▸ hvC, hWw⟩
    · intro hdfvs C
      obtain ⟨w, hwC, hWw⟩ := hdfvs C
      have hwI : w ∈ I.verts := (hIG.1 w).mpr (C.verts_mem_graph hwC)
      exact ⟨w, hWw, Or.inl ⟨hwI, w, hwC, Reach.refl w⟩, ⟨hwI, w, hwC, Reach.refl w⟩⟩
  refine ⟨hiff, (theorem_4A_global_arc_iff_cyclic hIG W).symm.trans hiff, fun h => tauDFVS_le (hiff.mp h)⟩

theorem theorem_one_vertex_no_strict_gap_general {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) (hle1 : G.verts.length ≤ 1) :
    ¬ ∃ (W : α → Prop) (_ : DecidablePred W), card G W < tauDFVS G ∧ MixedARCCoverage G I W := by
  rintro ⟨W, hdec, hlt, harc⟩
  have hge := (theorem_one_vertex_impossibility_general hIG hle1 W).2.2 harc
  omega

end GeneralMixedBoundary

/-! ## 3.8 Machine-Checked Witnesses for Direction 4A (2-Vertex Non-DAG & 3-Vertex Per-Cycle Separation) -/

section Direction4AWitnesses

/-! ### 3.8.1 Minimal 2-Vertex Separation When `IsDAG(I)` Is Dropped
    `V = {0, 1}` (`Fin 2`), `I = {0 -> 0, 0 -> 1}` (`¬ IsDAG I`), `E_mut = {1 -> 1}`,
    `τ_DFVS(G) = 2`, `W = {0}` (`|W| = 1 < 2`). Proves `|V| = 2` is sharp without `IsDAG I`
    (and confirms `IsDAG I` is strictly necessary for the 2-vertex impossibility theorem). -/

private def mkEdge2NonDAG (u v : Fin 2) : Edge (Fin 2) Unit := ⟨u, (), v⟩

def ex2NonDAGVerts : List (Fin 2) := [0, 1]
def ex2NonDAGImmEdges : List (Edge (Fin 2) Unit) := [mkEdge2NonDAG 0 0, mkEdge2NonDAG 0 1]
def ex2NonDAGMutEdges : List (Edge (Fin 2) Unit) := [mkEdge2NonDAG 1 1]
def ex2NonDAGAllEdges : List (Edge (Fin 2) Unit) := ex2NonDAGImmEdges ++ ex2NonDAGMutEdges

def ex2NonDAG_I : MultiGraph (Fin 2) Unit where
  verts := ex2NonDAGVerts
  edges := ex2NonDAGImmEdges
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

def ex2NonDAG_G : MultiGraph (Fin 2) Unit where
  verts := ex2NonDAGVerts
  edges := ex2NonDAGAllEdges
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

theorem ex2NonDAG_I_spanning : IsSpanningSubgraph ex2NonDAG_I ex2NonDAG_G := by
  constructor
  · intro _; exact Iff.rfl
  · intro e he; exact List.mem_append_left _ he

theorem ex2NonDAG_verts_card : ex2NonDAG_G.verts.length = 2 := rfl

/-- `I` contains immutable self-loop `0 -> 0`, so `¬ IsDAG ex2NonDAG_I`. -/
theorem ex2NonDAG_I_not_dag : ¬ IsDAG ex2NonDAG_I := by
  intro hdag
  exact hdag 0 (ReachPlus.single ⟨mkEdge2NonDAG 0 0, by decide, rfl, rfl⟩)

def ex2NonDAG_W (v : Fin 2) : Prop := v = 0

instance : DecidablePred ex2NonDAG_W := fun v => inferInstanceAs (Decidable (v = 0))

def ex2NonDAG_cycle_0 : SimpleCycle ex2NonDAG_G where
  verts := [0]
  edges := [mkEdge2NonDAG 0 0]
  nonempty := by decide
  verts_nodup := by decide
  len_eq := rfl
  edges_in := by decide
  edges_chain := by intro i hi; match i with | 0 => exact ⟨rfl, rfl⟩

def ex2NonDAG_cycle_1 : SimpleCycle ex2NonDAG_G where
  verts := [1]
  edges := [mkEdge2NonDAG 1 1]
  nonempty := by decide
  verts_nodup := by decide
  len_eq := rfl
  edges_in := by decide
  edges_chain := by intro i hi; match i with | 0 => exact ⟨rfl, rfl⟩

theorem ex2NonDAG_W_card : card ex2NonDAG_G ex2NonDAG_W = 1 := by decide

theorem ex2NonDAG_W_not_dfvs : ¬ IsDFVS ex2NonDAG_G ex2NonDAG_W := by
  rw [isDFVS_iff_hits_all_simpleCycles]
  intro h
  obtain ⟨v, hv, hvw⟩ := h ex2NonDAG_cycle_1
  simp [ex2NonDAG_cycle_1, ex2NonDAG_W] at hv hvw
  subst hv
  cases hvw

theorem ex2NonDAG_dfvs_ge_two (W : Fin 2 → Prop) [DecidablePred W] (h : IsDFVS ex2NonDAG_G W) :
    2 ≤ card ex2NonDAG_G W := by
  rw [isDFVS_iff_hits_all_simpleCycles] at h
  obtain ⟨x, hxC, hWx⟩ := h ex2NonDAG_cycle_0
  obtain ⟨y, hyC, hWy⟩ := h ex2NonDAG_cycle_1
  exact cardIn_ge_two_of_disjoint_hits
    (P₁ := fun v => v ∈ ex2NonDAG_cycle_0.verts)
    (P₂ := fun v => v ∈ ex2NonDAG_cycle_1.verts)
    (fun v _ ⟨h1, h2⟩ => by
      simp [ex2NonDAG_cycle_0, ex2NonDAG_cycle_1] at h1 h2
      subst h1; cases h2)
    ⟨x, ex2NonDAG_cycle_0.verts_mem_graph hxC, hxC, hWx⟩
    ⟨y, ex2NonDAG_cycle_1.verts_mem_graph hyC, hyC, hWy⟩

theorem ex2NonDAG_tau_eq_two : tauDFVS ex2NonDAG_G = 2 :=
  tauDFVS_eq_of_bounds ex2NonDAG_dfvs_ge_two
    ⟨fun v => v ∈ ex2NonDAG_G.verts, inferInstance, isDFVS_all_verts ex2NonDAG_G, by decide⟩

theorem ex2NonDAG_W_covers_cyclic : MixedCyclicCoverage ex2NonDAG_G ex2NonDAG_I ex2NonDAG_W := by
  rw [theorem_4A_general_mixed_cyclic_iff ex2NonDAG_I_spanning]
  intro C
  have h00 : Adj ex2NonDAG_I 0 0 := ⟨mkEdge2NonDAG 0 0, by decide, rfl, rfl⟩
  have h01 : Adj ex2NonDAG_I 0 1 := ⟨mkEdge2NonDAG 0 1, by decide, rfl, rfl⟩
  have h0_mem : (0 : Fin 2) ∈ ex2NonDAG_I.verts := by decide
  obtain ⟨v0, hv0⟩ : ∃ v0 : Fin 2, v0 ∈ C.verts := ⟨_, List.getElem_mem C.length_pos⟩
  have hr0 : Reach ex2NonDAG_I 0 v0 := by
    rcases v0 with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ => exact Reach.refl 0
    | 1, _ => exact Reach.single h01
  exact ⟨0, rfl, Or.inr (ReachPlus.single h00), ⟨h0_mem, v0, hv0, hr0⟩⟩

theorem ex2NonDAG_W_covers_arc : MixedARCCoverage ex2NonDAG_G ex2NonDAG_I ex2NonDAG_W :=
  (theorem_4A_global_arc_iff_cyclic ex2NonDAG_I_spanning ex2NonDAG_W).mpr ex2NonDAG_W_covers_cyclic

theorem ex2NonDAG_strict_gap : card ex2NonDAG_G ex2NonDAG_W < tauDFVS ex2NonDAG_G := by
  rw [ex2NonDAG_W_card, ex2NonDAG_tau_eq_two]
  omega

/-- **Sharp 2-Vertex Minimality Without `IsDAG(I)`**:
    Dropping `IsDAG(I)` lowers the exact minimum vertex threshold for `|W| < τ_DFVS(G)` from `3`
    down to `2`: impossible on `|V| ≤ 1`, and realized on `|V| = 2` by `ex2NonDAG_G`. -/
theorem theorem_4A_sharp_two_vertex_non_dag :
    (∀ {α ι : Type} [DecidableEq α] [DecidableEq ι] (G I : MultiGraph α ι),
      IsSpanningSubgraph I G → G.verts.length ≤ 1 →
      ¬ ∃ (W : α → Prop) (_ : DecidablePred W), card G W < tauDFVS G ∧ MixedARCCoverage G I W) ∧
    (ex2NonDAG_G.verts.length = 2 ∧ ¬ IsDAG ex2NonDAG_I ∧
      card ex2NonDAG_G ex2NonDAG_W < tauDFVS ex2NonDAG_G ∧
      MixedARCCoverage ex2NonDAG_G ex2NonDAG_I ex2NonDAG_W ∧
      MixedCyclicCoverage ex2NonDAG_G ex2NonDAG_I ex2NonDAG_W) :=
  ⟨fun _G _I hIG hle1 => theorem_one_vertex_no_strict_gap_general hIG hle1,
   ⟨ex2NonDAG_verts_card, ex2NonDAG_I_not_dag, ex2NonDAG_strict_gap,
    ex2NonDAG_W_covers_arc, ex2NonDAG_W_covers_cyclic⟩⟩

/-! ### 3.8.2 3-Vertex Per-Cycle Separation Between ARC-Resistant and Cyclic Survival (`¬ IsDAG I`)
    `V = {a=0, w=1, b=2}`, `I = {a -> a, a -> w, w -> b}`, `E_mut = {b -> b}`, `C = (b -> b)`:
    In `G_C`, vertex `w = 1` satisfies `CycleReach G_C 1 ∧ Reach G_C 1 b`, YET `¬ Cyclic G_C 1`!
    This proves `theorem_4A_global_arc_iff_cyclic` is genuinely global (not a per-witness identity). -/

private def mkEdge3Sep (u v : Fin 3) : Edge (Fin 3) Unit := ⟨u, (), v⟩

def ex3SepImmEdges : List (Edge (Fin 3) Unit) :=
  [mkEdge3Sep 0 0, mkEdge3Sep 0 1, mkEdge3Sep 1 2]
def ex3SepAllEdges : List (Edge (Fin 3) Unit) :=
  ex3SepImmEdges ++ [mkEdge3Sep 2 2]

def ex3Sep_I : MultiGraph (Fin 3) Unit where
  verts := [0, 1, 2]
  edges := ex3SepImmEdges
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

def ex3Sep_G : MultiGraph (Fin 3) Unit where
  verts := [0, 1, 2]
  edges := ex3SepAllEdges
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

theorem ex3Sep_I_spanning : IsSpanningSubgraph ex3Sep_I ex3Sep_G := by
  constructor
  · intro _; exact Iff.rfl
  · intro e he; exact List.mem_append_left _ he

def ex3Sep_cycle_b : SimpleCycle ex3Sep_G where
  verts := [2]
  edges := [mkEdge3Sep 2 2]
  nonempty := by decide
  verts_nodup := by decide
  len_eq := rfl
  edges_in := by decide
  edges_chain := by intro i hi; match i with | 0 => exact ⟨rfl, rfl⟩

private theorem ex3Sep_GC_adj_monotone {u v : Fin 3}
    (h : Adj (minimalCycleGraph ex3Sep_G ex3Sep_I ex3Sep_I_spanning ex3Sep_cycle_b) u v) :
    u.val ≤ v.val ∧ (u = 1 → v = 2) := by
  obtain ⟨e, he, hsrc, hdst⟩ := h
  have hmem := mem_unionEdges_edges.mp he
  simp only [ex3Sep_I, ex3SepImmEdges, ex3Sep_cycle_b, mkEdge3Sep,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (rfl | rfl | rfl) | rfl <;> (subst hsrc; subst hdst; decide)

private theorem ex3Sep_GC_reach_le {u v : Fin 3}
    (h : Reach (minimalCycleGraph ex3Sep_G ex3Sep_I ex3Sep_I_spanning ex3Sep_cycle_b) u v) :
    u.val ≤ v.val := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hadj _ ih => exact Nat.le_trans (ex3Sep_GC_adj_monotone hadj).1 ih

/-- Per-cycle separation witness: in `G_C`, `w = 1` satisfies ARC-resistant cycle reachability +
    reaches `C = (b -> b)`, yet does NOT lie on any cycle of `G_C`. -/
theorem ex3Sep_per_cycle_arc_not_cyclic :
    let G_C := minimalCycleGraph ex3Sep_G ex3Sep_I ex3Sep_I_spanning ex3Sep_cycle_b
    CycleReach G_C 1 ∧
    (∃ v ∈ ex3Sep_cycle_b.verts, Reach G_C 1 v) ∧
    ¬ Cyclic G_C 1 := by
  intro G_C
  have hI_in : ∀ e ∈ ex3Sep_I.edges, e ∈ G_C.edges :=
    fun e he => mem_unionEdges_edges.mpr (Or.inl he)
  have h00 : Adj G_C 0 0 := ⟨mkEdge3Sep 0 0, hI_in _ (by decide), rfl, rfl⟩
  have h01 : Adj G_C 0 1 := ⟨mkEdge3Sep 0 1, hI_in _ (by decide), rfl, rfl⟩
  have h12 : Adj G_C 1 2 := ⟨mkEdge3Sep 1 2, hI_in _ (by decide), rfl, rfl⟩
  refine ⟨⟨0, ReachPlus.single h00, Reach.single h01⟩, ⟨2, by decide, Reach.single h12⟩, ?_⟩
  intro hcyc
  cases hcyc with
  | single hadj =>
    have h2 := (ex3Sep_GC_adj_monotone hadj).2 rfl
    cases h2
  | step hadj hrest =>
    have h2 := (ex3Sep_GC_adj_monotone hadj).2 rfl
    subst h2
    have hle := ex3Sep_GC_reach_le hrest.toReach
    have hcontra : (2 : Nat) ≤ 1 := hle
    omega

end Direction4AWitnesses

/-! ## 3.9 Phase 7A Extensions: Theorem 4.10 Residual Witness Set `W \ Z`, Upstream Acyclic Note,
    2-Node Immutable Self-Loop Warning, and General `4n + 8m` 3-SAT `coNP`-Completeness Reduction -/

section Theorem410RefinementsAndWarning

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- **Theorem 4.10 (Exact Source-SCC Residual-DAG Decomposition with Explicit `W \ Z`)**:
    Letting `Z := CycleReach I`, `MixedARCCoverage G I W` decomposes cleanly over TWO DISJOINT
    witness slices:
    1. `W ∩ Z` hits every source non-trivial SCC of `I` (where `IsSourceCyclic I u` allows
       upstream acyclic vertices in `I` reaching `u`); AND
    2. the residual witness set `W \ Z` (`fun w => W w ∧ ¬ CycleReach I w`) satisfies
       `MixedSandwich` on `(G_dag, I_dag) = (G[V \ Z], I[V \ Z])`. -/
theorem theorem_4_10_exact_decomposition_residual_diff {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) [DecidablePred (CycleReach I)]
    (W : α → Prop) :
    MixedARCCoverage G I W ↔
      (∀ u, IsSourceCyclic I u → ∃ w, (W w ∧ CycleReach I w) ∧ SameSCC I u w) ∧
      MixedSandwich (residualDAGGraph G I) (residualImmDAG I) (fun w => W w ∧ ¬ CycleReach I w) := by
  rw [theorem_4A_exact_decomposition hIG W]
  constructor
  · rintro ⟨hsrc, hsand⟩
    refine ⟨?_, ?_⟩
    · intro u hu
      obtain ⟨w, hWw, hsame⟩ := hsrc u hu
      exact ⟨w, ⟨hWw, (hu.1.of_sameSCC hsame).toCycleReach⟩, hsame⟩
    · intro C_dag
      obtain ⟨w, hWw, hreach, hpred⟩ := hsand C_dag
      have hnot_cr : ¬ CycleReach I w := (mem_inducedSubgraph_verts.mp hreach.1).2
      exact ⟨w, ⟨hWw, hnot_cr⟩, hreach, hpred⟩
  · rintro ⟨hsrc, hsand⟩
    refine ⟨?_, ?_⟩
    · intro u hu
      obtain ⟨w, ⟨hWw, _⟩, hsame⟩ := hsrc u hu
      exact ⟨w, hWw, hsame⟩
    · intro C_dag
      obtain ⟨w, ⟨hWw, _⟩, hreach, hpred⟩ := hsand C_dag
      exact ⟨w, hWw, hreach, hpred⟩

/-- Symmetric `MixedCyclicCoverage` form of Theorem 4.10 with explicit residual witness set `W \ Z`. -/
theorem theorem_4_10_exact_decomposition_cyclic_residual_diff {G I : MultiGraph α ι}
    (hIG : IsSpanningSubgraph I G) [DecidablePred (CycleReach I)]
    (W : α → Prop) :
    MixedCyclicCoverage G I W ↔
      (∀ u, IsSourceCyclic I u → ∃ w, (W w ∧ CycleReach I w) ∧ SameSCC I u w) ∧
      MixedSandwich (residualDAGGraph G I) (residualImmDAG I) (fun w => W w ∧ ¬ CycleReach I w) :=
  (theorem_4A_global_arc_iff_cyclic hIG W).symm.trans
    (theorem_4_10_exact_decomposition_residual_diff hIG W)

/-- **Upstream Acyclic Vertex Note for Source Cyclic SCCs**:
    In `I = ({0, 1}, {0 -> 1, 1 -> 1})`, vertex `0` is acyclic and has an immutable edge `0 -> 1`,
    yet `1` is still a source cyclic vertex (`IsSourceCyclic I 1`) because `IsSourceCyclic` only
    forbids strictly upstream *cyclic* SCCs, allowing upstream acyclic vertices in `I`. -/
theorem isSourceCyclic_allows_upstream_acyclic :
    let I : MultiGraph (Fin 2) Unit := {
      verts := [0, 1]
      edges := [⟨0, (), 1⟩, ⟨1, (), 1⟩]
      verts_nodup := by decide
      edges_nodup := by decide
      edges_valid := by decide
    }
    ¬ Cyclic I 0 ∧ Adj I 0 1 ∧ IsSourceCyclic I 1 := by
  intro I
  have h1_only : ∀ w, Reach I 1 w → w = 1 := by
    have haux : ∀ a w, Reach I a w → a = 1 → w = 1 := by
      intro a w hr
      induction hr with
      | refl => exact id
      | step hadj _ ih =>
        intro ha; subst ha
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        simp only [I, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · simp at hsrc
        · exact ih hdst.symm
    intro w hr; exact haux 1 w hr rfl
  have hnot0 : ¬ Cyclic I 0 := by
    intro hcyc
    cases hcyc with
    | single hadj =>
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      simp only [I, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp at hsrc hdst
    | step hadj hr =>
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      simp only [I, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · cases hdst; cases h1_only 0 hr.toReach
      · simp at hsrc
  have h01 : Adj I 0 1 := ⟨⟨0, (), 1⟩, by decide, rfl, rfl⟩
  have h11 : Cyclic I 1 := ReachPlus.single ⟨⟨1, (), 1⟩, by decide, rfl, rfl⟩
  refine ⟨hnot0, h01, h11, ?_⟩
  intro y hy_cyc _
  rcases y with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ => exact absurd hy_cyc hnot0
  | 1, _ => exact Reach.refl 1

/-! ### 3.9.1 2-Node Immutable Self-Loop Warning (`A -> A, B -> B, A -> B`) -/

private def mkEdge2Imm (u v : Fin 2) : Edge (Fin 2) Unit := ⟨u, (), v⟩

/-- Pure-immutable 2-node graph `A -> A, B -> B, A -> B` (`0 = A`, `1 = B`). -/
def immSelfLoop2_G : MultiGraph (Fin 2) Unit where
  verts := [0, 1]
  edges := [mkEdge2Imm 0 0, mkEdge2Imm 1 1, mkEdge2Imm 0 1]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

/-- Witness set `W = {A}` (`0`) covering the unique source non-trivial SCC `{A}` of `immSelfLoop2_G`. -/
def immSelfLoop2_W (v : Fin 2) : Prop := v = 0

instance : DecidablePred immSelfLoop2_W := fun v => inferInstanceAs (Decidable (v = 0))

/-- Post-reclamation surviving graph after GC reclaims unreachable `A = 0` while `B = 1` stays rooted. -/
def immSelfLoop2_afterReclaimA : MultiGraph (Fin 2) Unit :=
  inducedSubgraph immSelfLoop2_G (fun v => v ≠ 0)

/-- Surviving witness set `W' = W ∩ V(afterReclaimA)` without witness re-election (`W' = ∅`). -/
def immSelfLoop2_W_afterReclaimA (v : Fin 2) : Prop :=
  immSelfLoop2_W v ∧ v ∈ immSelfLoop2_afterReclaimA.verts

instance : DecidablePred immSelfLoop2_W_afterReclaimA :=
  fun v => inferInstanceAs (Decidable (immSelfLoop2_W v ∧ v ∈ immSelfLoop2_afterReclaimA.verts))

private theorem immSelfLoop2_reach_from_1 : ∀ w, Reach immSelfLoop2_G 1 w → w = 1 := by
  have haux : ∀ a w, Reach immSelfLoop2_G a w → a = 1 → w = 1 := by
    intro a w hr
    induction hr with
    | refl => exact id
    | step hadj _ ih =>
      intro ha; subst ha
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      simp only [immSelfLoop2_G, mkEdge2Imm, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simp at hsrc
      · exact ih hdst.symm
      · simp at hsrc
  intro w hr; exact haux 1 w hr rfl

/-- **2-Node Immutable Self-Loop Warning (`A -> A, B -> B, A -> B`, all immutable)**:
    Demonstrates why Theorem 4.10's static source-SCC coverage cannot directly replace `(I5)` DFVS
    across incremental reclamation without witness re-election:
    1. `W = {A}` satisfies static source-SCC coverage (`MixedARCCoverage` & `MixedCyclicCoverage`)
       of `immSelfLoop2_G` (`I = G`);
    2. When only `B = 1` is rooted, `A = 0` is unreachable from `B` (`¬ Reach G 1 0`), so GC may
       reclaim `A` while leaving `B -> B` alive;
    3. Reclaiming `A` without re-electing a witness leaves `W' = ∅` while `B -> B` remains cyclic,
       breaking both `MixedARCCoverage` and `IsDFVS` (leaking `B` upon later root drop);
    4. By contrast, default DFVS (`I5`) requires `tauDFVS = 2` (covering both `A` and `B`), so
       reclaiming `A` preserves `IsDFVS` automatically via Lemma 2.2! -/
theorem theorem_2node_immutable_self_loop_warning :
    MixedARCCoverage immSelfLoop2_G immSelfLoop2_G immSelfLoop2_W ∧
    MixedCyclicCoverage immSelfLoop2_G immSelfLoop2_G immSelfLoop2_W ∧
    ¬ IsDFVS immSelfLoop2_G immSelfLoop2_W ∧
    ¬ Reach immSelfLoop2_G 1 0 ∧
    (∀ v, ¬ immSelfLoop2_W_afterReclaimA v) ∧
    Cyclic immSelfLoop2_afterReclaimA 1 ∧
    ¬ MixedARCCoverage immSelfLoop2_afterReclaimA immSelfLoop2_afterReclaimA immSelfLoop2_W_afterReclaimA ∧
    ¬ IsDFVS immSelfLoop2_afterReclaimA immSelfLoop2_W_afterReclaimA ∧
    tauDFVS immSelfLoop2_G = 2 ∧
    (∀ (W_dfvs : Fin 2 → Prop) [DecidablePred W_dfvs], IsDFVS immSelfLoop2_G W_dfvs →
      IsDFVS immSelfLoop2_afterReclaimA (fun v => W_dfvs v ∧ v ∈ immSelfLoop2_afterReclaimA.verts)) := by
  have h00 : Adj immSelfLoop2_G 0 0 := ⟨mkEdge2Imm 0 0, by decide, rfl, rfl⟩
  have h11 : Adj immSelfLoop2_G 1 1 := ⟨mkEdge2Imm 1 1, by decide, rfl, rfl⟩
  have h01 : Adj immSelfLoop2_G 0 1 := ⟨mkEdge2Imm 0 1, by decide, rfl, rfl⟩
  have hno10 : ¬ Reach immSelfLoop2_G 1 0 := fun h => by cases immSelfLoop2_reach_from_1 0 h
  have harc : MixedARCCoverage immSelfLoop2_G immSelfLoop2_G immSelfLoop2_W := by
    rw [theorem_4A_pure_immutable_source_sccs]
    intro u hu
    rcases u with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ => exact ⟨0, rfl, SameSCC.refl _ 0⟩
    | 1, _ =>
      have h10 := hu.2 0 (ReachPlus.single h00) (Reach.single h01)
      exact absurd h10 hno10
  have hGG : IsSpanningSubgraph immSelfLoop2_G immSelfLoop2_G := ⟨fun _ => Iff.rfl, fun _ h => h⟩
  have hcyc : MixedCyclicCoverage immSelfLoop2_G immSelfLoop2_G immSelfLoop2_W :=
    (theorem_4A_global_arc_iff_cyclic hGG immSelfLoop2_W).mp harc
  have hnot_dfvs : ¬ IsDFVS immSelfLoop2_G immSelfLoop2_W := by
    intro hdfvs
    have he11 : mkEdge2Imm 1 1 ∈ (inducedSubgraph immSelfLoop2_G (fun v => ¬ immSelfLoop2_W v)).edges :=
      mem_inducedSubgraph_edges.mpr ⟨by decide, by decide, by decide⟩
    exact hdfvs 1 (ReachPlus.single ⟨mkEdge2Imm 1 1, he11, rfl, rfl⟩)
  have hW'_empty : ∀ v, ¬ immSelfLoop2_W_afterReclaimA v := by
    intro v ⟨hv0, hv_mem⟩
    subst hv0
    have := (mem_inducedSubgraph_verts.mp hv_mem).2
    exact this rfl
  have hB_cyc : Cyclic immSelfLoop2_afterReclaimA 1 := by
    have he11 : mkEdge2Imm 1 1 ∈ immSelfLoop2_afterReclaimA.edges :=
      mem_inducedSubgraph_edges.mpr ⟨by decide, by decide, by decide⟩
    exact ReachPlus.single ⟨mkEdge2Imm 1 1, he11, rfl, rfl⟩
  have hB_not_arc : ¬ MixedARCCoverage immSelfLoop2_afterReclaimA immSelfLoop2_afterReclaimA immSelfLoop2_W_afterReclaimA := by
    intro hcov
    have hleg : IsLegalMixedSubgraph immSelfLoop2_afterReclaimA immSelfLoop2_afterReclaimA immSelfLoop2_afterReclaimA :=
      ⟨⟨fun _ => Iff.rfl, fun _ h => h⟩, ⟨fun _ => Iff.rfl, fun _ h => h⟩⟩
    obtain ⟨C, _⟩ := exists_simpleCycle_through_of_cyclic hB_cyc
    obtain ⟨w, hWw, _, _, _, _⟩ := hcov immSelfLoop2_afterReclaimA hleg C
    exact hW'_empty w hWw
  have hB_not_dfvs : ¬ IsDFVS immSelfLoop2_afterReclaimA immSelfLoop2_W_afterReclaimA := by
    intro hdfvs
    have he11 : mkEdge2Imm 1 1 ∈ (inducedSubgraph immSelfLoop2_afterReclaimA (fun v => ¬ immSelfLoop2_W_afterReclaimA v)).edges :=
      mem_inducedSubgraph_edges.mpr ⟨mem_inducedSubgraph_edges.mpr ⟨by decide, by decide, by decide⟩, hW'_empty 1, hW'_empty 1⟩
    exact hdfvs 1 (ReachPlus.single ⟨mkEdge2Imm 1 1, he11, rfl, rfl⟩)
  have htau2 : tauDFVS immSelfLoop2_G = 2 := by
    apply tauDFVS_eq_of_bounds
    · intro W _ hW
      rw [isDFVS_iff_hits_all_simpleCycles] at hW
      let C0 : SimpleCycle immSelfLoop2_G := {
        verts := [0], edges := [mkEdge2Imm 0 0], nonempty := by decide, verts_nodup := by decide,
        len_eq := rfl, edges_in := by decide, edges_chain := fun i _ => match i with | 0 => ⟨rfl, rfl⟩
      }
      let C1 : SimpleCycle immSelfLoop2_G := {
        verts := [1], edges := [mkEdge2Imm 1 1], nonempty := by decide, verts_nodup := by decide,
        len_eq := rfl, edges_in := by decide, edges_chain := fun i _ => match i with | 0 => ⟨rfl, rfl⟩
      }
      obtain ⟨x, hxC, hWx⟩ := hW C0
      obtain ⟨y, hyC, hWy⟩ := hW C1
      exact cardIn_ge_two_of_disjoint_hits
        (P₁ := fun v => v ∈ C0.verts) (P₂ := fun v => v ∈ C1.verts)
        (fun v _ ⟨h1, h2⟩ => by simp [C0, C1] at h1 h2; subst h1; cases h2)
        ⟨x, C0.verts_mem_graph hxC, hxC, hWx⟩
        ⟨y, C1.verts_mem_graph hyC, hyC, hWy⟩
    · exact ⟨fun v => v ∈ immSelfLoop2_G.verts, inferInstance, isDFVS_all_verts immSelfLoop2_G, by decide⟩
  have hdfvs_surv : ∀ (W_dfvs : Fin 2 → Prop) [DecidablePred W_dfvs], IsDFVS immSelfLoop2_G W_dfvs →
      IsDFVS immSelfLoop2_afterReclaimA (fun v => W_dfvs v ∧ v ∈ immSelfLoop2_afterReclaimA.verts) :=
    fun _ _ hW => lemma_2_2_deletion_monotonicity_inter hW (inducedSubgraph_isSubgraph immSelfLoop2_G _)
  exact ⟨harc, hcyc, hnot_dfvs, hno10, hW'_empty, hB_cyc, hB_not_arc, hB_not_dfvs, htau2, hdfvs_surv⟩

end Theorem410RefinementsAndWarning

/-! ## 3.10 General `4n + 8m` 3-SAT `coNP`-Completeness Reduction of `MIXED-SANDWICH-VERIFY` -/

section Sat3MixedSandwichReduction

/-- A 3-SAT literal over `n` variables: `(var, polarity)` (`true` = positive `x_i`, `false` = `¬x_i`). -/
abbrev Sat3Lit (n : Nat) := Fin n × Bool

/-- A 3-CNF formula with `n` variables and `m` clauses (each clause has 3 literals). -/
abbrev Sat3Formula (n m : Nat) := Fin m → Fin 3 → Sat3Lit n

/-- Standard 3-SAT satisfiability. -/
def Sat3Satisfiable {n m : Nat} (φ : Sat3Formula n m) : Prop :=
  ∃ assign : Fin n → Bool, ∀ j : Fin m, ∃ h : Fin 3, assign (φ j h).1 = (φ j h).2

/-- Vertices of the `4n + 8m` mixed-graph reduction for a 3-CNF formula on `n` variables and `m` clauses:
    - `4n` variable-selector vertices: `varIn i`, `varOut i`, `varBranch i false`, `varBranch i true`;
    - `5m` clause-selector vertices: `clIn j`, `clOut j`, `clBranch j h` (`h : Fin 3`);
    - `3m` witness vertices: `clWit j h` (`h : Fin 3`). -/
inductive Sat3Vert (n m : Nat) where
  | varIn (i : Fin n)
  | varOut (i : Fin n)
  | varBranch (i : Fin n) (val : Bool)
  | clIn (j : Fin m)
  | clOut (j : Fin m)
  | clBranch (j : Fin m) (h : Fin 3)
  | clWit (j : Fin m) (h : Fin 3)
  deriving DecidableEq

/-- Duplicate-free enumeration of `Fin k` in pure Lean 4 core. -/
def finList : (k : Nat) → List (Fin k)
  | 0 => []
  | k + 1 => ⟨0, Nat.zero_lt_succ k⟩ :: (finList k).map Fin.succ

theorem length_finList : ∀ k, (finList k).length = k
  | 0 => rfl
  | k + 1 => by simp [finList, length_finList k]

theorem mem_finList : ∀ {k : Nat} (i : Fin k), i ∈ finList k
  | 0, i => Fin.elim0 i
  | _ + 1, i =>
    Fin.cases (List.mem_cons_self ..)
      (fun j => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, mem_finList j, rfl⟩)) i

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {xs : List α} (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hm
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    exact hnd.1 ((hinj b a hfb) ▸ hb)

theorem nodup_finList : ∀ k, (finList k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    rw [finList, List.nodup_cons]
    refine ⟨?_, nodup_map_inj (fun a b h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))) (nodup_finList k)⟩
    intro hm
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hm
    have := congrArg Fin.val hb
    simp [Fin.succ] at this

theorem getElem_finList : ∀ (k i : Nat) (hi : i < (finList k).length),
    ((finList k)[i]'hi).val = i
  | 0, _, hi => by simp [finList] at hi
  | _ + 1, 0, _ => rfl
  | k + 1, i + 1, hi => by
    have hi' : i < (finList k).length := by simp [finList] at hi; omega
    simp only [finList, List.getElem_cons_succ, List.getElem_map]
    have hrec := getElem_finList k i hi'
    simp [Fin.succ, hrec]

theorem nodup_flatMap_disj {α β : Type} {xs : List α} {f : α → List β}
    (hnd : xs.Nodup) (hfnd : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ b, b ∈ f x → b ∉ f y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hfnd a (List.mem_cons_self ..),
      ih hnd.2 (fun x hx => hfnd x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne),
      ?_⟩
    intro b hb1 b' hb2 heq
    subst heq
    obtain ⟨y, hy, hby⟩ := List.mem_flatMap.mp hb2
    have hne : a ≠ y := fun h => hnd.1 (h ▸ hy)
    exact hdisj a (List.mem_cons_self ..) y (List.mem_cons_of_mem a hy) hne b hb1 hby

private theorem nodup_append_of_disj {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ a ∈ xs, a ∉ ys) : (xs ++ ys).Nodup :=
  List.nodup_append.mpr ⟨hx, hy, fun a ha _ hb heq => hdisj a ha (heq ▸ hb)⟩

/-- All `4n + 8m` vertices of the 3-SAT reduction graph. -/
def sat3Verts (n m : Nat) : List (Sat3Vert n m) :=
  (finList n).map .varIn ++
  (finList n).map .varOut ++
  (finList n).map (fun i => .varBranch i false) ++
  (finList n).map (fun i => .varBranch i true) ++
  (finList m).map .clIn ++
  (finList m).map .clOut ++
  (finList m).flatMap (fun j => (finList 3).map (.clBranch j)) ++
  (finList m).flatMap (fun j => (finList 3).map (.clWit j))

private theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (c : Nat)
    (h : ∀ x ∈ xs, (f x).length = c) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx)), List.length_cons, Nat.succ_mul]
    omega

theorem sat3Verts_length (n m : Nat) : (sat3Verts n m).length = 4 * n + 8 * m := by
  unfold sat3Verts
  repeat rw [List.length_append]
  simp only [List.length_map, length_finList]
  have h1 : ((finList m).flatMap (fun j => (finList 3).map (Sat3Vert.clBranch (n := n) j))).length = m * 3 := by
    rw [length_flatMap_const _ _ 3 (fun _ _ => by simp [length_finList]), length_finList]
  have h2 : ((finList m).flatMap (fun j => (finList 3).map (Sat3Vert.clWit (n := n) j))).length = m * 3 := by
    rw [length_flatMap_const _ _ 3 (fun _ _ => by simp [length_finList]), length_finList]
  rw [h1, h2]
  omega

theorem mem_sat3Verts {n m : Nat} (v : Sat3Vert n m) : v ∈ sat3Verts n m := by
  unfold sat3Verts
  cases v with
  | varIn i => simp [List.mem_append, mem_finList i]
  | varOut i => simp [List.mem_append, mem_finList i]
  | varBranch i b =>
    cases b <;> simp [List.mem_append, mem_finList i]
  | clIn j => simp [List.mem_append, mem_finList j]
  | clOut j => simp [List.mem_append, mem_finList j]
  | clBranch j h => simp [List.mem_append, mem_finList j, mem_finList h]
  | clWit j h => simp [List.mem_append, mem_finList j, mem_finList h]

theorem sat3Verts_nodup (n m : Nat) : (sat3Verts n m).Nodup := by
  unfold sat3Verts
  have hnd_vi : ((finList n).map (Sat3Vert.varIn (m := m))).Nodup :=
    nodup_map_inj (fun _ _ h => by cases h; rfl) (nodup_finList n)
  have hnd_vo : ((finList n).map (Sat3Vert.varOut (m := m))).Nodup :=
    nodup_map_inj (fun _ _ h => by cases h; rfl) (nodup_finList n)
  have hnd_vf : ((finList n).map (fun i => Sat3Vert.varBranch (m := m) i false)).Nodup :=
    nodup_map_inj (fun _ _ h => by cases h; rfl) (nodup_finList n)
  have hnd_vt : ((finList n).map (fun i => Sat3Vert.varBranch (m := m) i true)).Nodup :=
    nodup_map_inj (fun _ _ h => by cases h; rfl) (nodup_finList n)
  have hnd_ci : ((finList m).map (Sat3Vert.clIn (n := n))).Nodup :=
    nodup_map_inj (fun _ _ h => by cases h; rfl) (nodup_finList m)
  have hnd_co : ((finList m).map (Sat3Vert.clOut (n := n))).Nodup :=
    nodup_map_inj (fun _ _ h => by cases h; rfl) (nodup_finList m)
  have hnd_cb : ((finList m).flatMap (fun j => (finList 3).map (Sat3Vert.clBranch (n := n) j))).Nodup :=
    nodup_flatMap_disj (nodup_finList m)
      (fun _ _ => nodup_map_inj (fun _ _ h => by cases h; rfl) (nodup_finList 3))
      (fun _ _ _ _ hne _ h1 h2 => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
        obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
        cases heq; exact hne rfl)
  have hnd_cw : ((finList m).flatMap (fun j => (finList 3).map (Sat3Vert.clWit (n := n) j))).Nodup :=
    nodup_flatMap_disj (nodup_finList m)
      (fun _ _ => nodup_map_inj (fun _ _ h => by cases h; rfl) (nodup_finList 3))
      (fun _ _ _ _ hne _ h1 h2 => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
        obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
        cases heq; exact hne rfl)
  repeat apply nodup_append_of_disj
  · exact hnd_vi
  · exact hnd_vo
  · intro a ha hb; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; obtain ⟨_, _, h⟩ := List.mem_map.mp hb; cases h
  · exact hnd_vf
  · intro a ha hb; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; simp only [List.mem_append, List.mem_map] at ha
    rcases ha with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · exact hnd_vt
  · intro a ha hb; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; simp only [List.mem_append, List.mem_map] at ha
    rcases ha with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
  · exact hnd_ci
  · intro a ha hb; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; simp only [List.mem_append, List.mem_map] at ha
    rcases ha with ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
  · exact hnd_co
  · intro a ha hb; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; simp only [List.mem_append, List.mem_map] at ha
    rcases ha with (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
  · exact hnd_cb
  · intro a ha hb
    obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
    simp only [List.mem_append, List.mem_map] at ha
    rcases ha with ((((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
  · exact hnd_cw
  · intro a ha hb
    obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at ha
    rcases ha with (((((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, _, _, h⟩ <;> cases h

/-- Depth-2 immutable edges `I`: for each clause `j` and literal `h` (`φ j h = (v, pol)`),
    add `varBranch v (!pol) -> clWit j h` and `clWit j h -> clBranch j h`. -/
def sat3ImmEdges {n m : Nat} (φ : Sat3Formula n m) : List (Edge (Sat3Vert n m) Unit) :=
  (finList m).flatMap (fun j => (finList 3).map (fun h =>
    Edge.mk (.varBranch (φ j h).1 (!(φ j h).2)) () (.clWit j h))) ++
  (finList m).flatMap (fun j => (finList 3).map (fun h =>
    Edge.mk (.clWit j h) () (.clBranch j h)))

/-- Mutable selector-chain edges `M` (closed by the unique back-edge to `varIn 0`). -/
def sat3MutEdges (n m : Nat) (hn : 0 < n) : List (Edge (Sat3Vert n m) Unit) :=
  (finList n).map (fun i => Edge.mk (.varIn i) () (.varBranch i false)) ++
  (finList n).map (fun i => Edge.mk (.varIn i) () (.varBranch i true)) ++
  (finList n).map (fun i => Edge.mk (.varBranch i false) () (.varOut i)) ++
  (finList n).map (fun i => Edge.mk (.varBranch i true) () (.varOut i)) ++
  (finList n).map (fun i =>
    if hlt : i.val + 1 < n then Edge.mk (.varOut i) () (.varIn ⟨i.val + 1, hlt⟩)
    else if hm : 0 < m then Edge.mk (.varOut i) () (.clIn ⟨0, hm⟩)
    else Edge.mk (.varOut i) () (.varIn ⟨0, hn⟩)) ++
  (finList m).flatMap (fun j => (finList 3).map (fun h => Edge.mk (.clIn j) () (.clBranch j h))) ++
  (finList m).flatMap (fun j => (finList 3).map (fun h => Edge.mk (.clBranch j h) () (.clOut j))) ++
  (finList m).map (fun j =>
    if hlt : j.val + 1 < m then Edge.mk (.clOut j) () (.clIn ⟨j.val + 1, hlt⟩)
    else Edge.mk (.clOut j) () (.varIn ⟨0, hn⟩))

theorem sat3ImmEdges_nodup {n m : Nat} (φ : Sat3Formula n m) : (sat3ImmEdges φ).Nodup := by
  unfold sat3ImmEdges
  apply nodup_append_of_disj
  · exact nodup_flatMap_disj (nodup_finList m)
      (fun _ _ => nodup_map_inj (fun _ _ h => by have hd := congrArg Edge.dst h; cases hd; rfl) (nodup_finList 3))
      (fun _ _ _ _ hne _ h1 h2 => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
        obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
        have hd := congrArg Edge.dst heq; cases hd; exact hne rfl)
  · exact nodup_flatMap_disj (nodup_finList m)
      (fun _ _ => nodup_map_inj (fun _ _ h => by cases h; rfl) (nodup_finList 3))
      (fun _ _ _ _ hne _ h1 h2 => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
        obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
        cases heq; exact hne rfl)
  · intro e he1 he2
    obtain ⟨_, _, hm1⟩ := List.mem_flatMap.mp he1
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm1
    obtain ⟨_, _, hm2⟩ := List.mem_flatMap.mp he2
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hm2
    cases heq

theorem sat3MutEdges_nodup (n m : Nat) (hn : 0 < n) : (sat3MutEdges n m hn).Nodup := by
  unfold sat3MutEdges
  have h1 : ((finList n).map (fun i => Edge.mk (Sat3Vert.varIn (m := m) i) () (.varBranch i false))).Nodup :=
    nodup_map_inj (fun _ _ h => by cases h; rfl) (nodup_finList n)
  have h2 : ((finList n).map (fun i => Edge.mk (Sat3Vert.varIn (m := m) i) () (.varBranch i true))).Nodup :=
    nodup_map_inj (fun _ _ h => by cases h; rfl) (nodup_finList n)
  have h3 : ((finList n).map (fun i => Edge.mk (Sat3Vert.varBranch (m := m) i false) () (.varOut i))).Nodup :=
    nodup_map_inj (fun _ _ h => by cases h; rfl) (nodup_finList n)
  have h4 : ((finList n).map (fun i => Edge.mk (Sat3Vert.varBranch (m := m) i true) () (.varOut i))).Nodup :=
    nodup_map_inj (fun _ _ h => by cases h; rfl) (nodup_finList n)
  have h5 : ((finList n).map (fun i =>
      if hlt : i.val + 1 < n then Edge.mk (Sat3Vert.varOut (m := m) i) () (.varIn ⟨i.val + 1, hlt⟩)
      else if hm : 0 < m then Edge.mk (.varOut i) () (.clIn ⟨0, hm⟩)
      else Edge.mk (.varOut i) () (.varIn ⟨0, hn⟩))).Nodup := by
    apply nodup_map_inj _ (nodup_finList n)
    intro a b heq
    have hsrc : (Edge.src (if hlt : a.val + 1 < n then Edge.mk (Sat3Vert.varOut (m := m) a) () (.varIn ⟨a.val + 1, hlt⟩)
        else if hm : 0 < m then Edge.mk (.varOut a) () (.clIn ⟨0, hm⟩)
        else Edge.mk (.varOut a) () (.varIn ⟨0, hn⟩))) =
      Edge.src (if hlt : b.val + 1 < n then Edge.mk (Sat3Vert.varOut (m := m) b) () (.varIn ⟨b.val + 1, hlt⟩)
        else if hm : 0 < m then Edge.mk (.varOut b) () (.clIn ⟨0, hm⟩)
        else Edge.mk (.varOut b) () (.varIn ⟨0, hn⟩)) := congrArg Edge.src heq
    have hsA : ∀ x : Fin n, (if hlt : x.val + 1 < n then Edge.mk (Sat3Vert.varOut (m := m) x) () (.varIn ⟨x.val + 1, hlt⟩)
        else if hm : 0 < m then Edge.mk (.varOut x) () (.clIn ⟨0, hm⟩)
        else Edge.mk (.varOut x) () (.varIn ⟨0, hn⟩)).src = .varOut x := fun x => by
      split
      · rfl
      · split <;> rfl
    rw [hsA a, hsA b] at hsrc
    cases hsrc; rfl
  have h6 : ((finList m).flatMap (fun j => (finList 3).map (fun h => Edge.mk (Sat3Vert.clIn (n := n) j) () (.clBranch j h)))).Nodup :=
    nodup_flatMap_disj (nodup_finList m)
      (fun _ _ => nodup_map_inj (fun _ _ h => by cases h; rfl) (nodup_finList 3))
      (fun _ _ _ _ hne _ ha hb => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hb
        cases heq; exact hne rfl)
  have h7 : ((finList m).flatMap (fun j => (finList 3).map (fun h => Edge.mk (Sat3Vert.clBranch (n := n) j h) () (.clOut j)))).Nodup :=
    nodup_flatMap_disj (nodup_finList m)
      (fun _ _ => nodup_map_inj (fun _ _ h => by cases h; rfl) (nodup_finList 3))
      (fun _ _ _ _ hne _ ha hb => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hb
        cases heq; exact hne rfl)
  have h8 : ((finList m).map (fun j =>
      if hlt : j.val + 1 < m then Edge.mk (Sat3Vert.clOut (n := n) j) () (.clIn ⟨j.val + 1, hlt⟩)
      else Edge.mk (.clOut j) () (.varIn ⟨0, hn⟩))).Nodup := by
    apply nodup_map_inj _ (nodup_finList m)
    intro a b heq
    have hsrc := congrArg Edge.src heq
    have hsC : ∀ x : Fin m, (if hlt : x.val + 1 < m then Edge.mk (Sat3Vert.clOut (n := n) x) () (.clIn ⟨x.val + 1, hlt⟩)
        else Edge.mk (.clOut x) () (.varIn ⟨0, hn⟩)).src = .clOut x := fun x => by split <;> rfl
    rw [hsC a, hsC b] at hsrc
    cases hsrc; rfl
  have hsrc5 : ∀ x : Fin n, (if hlt : x.val + 1 < n then Edge.mk (Sat3Vert.varOut (m := m) x) () (.varIn ⟨x.val + 1, hlt⟩)
      else if hm : 0 < m then Edge.mk (.varOut x) () (.clIn ⟨0, hm⟩)
      else Edge.mk (.varOut x) () (.varIn ⟨0, hn⟩)).src = .varOut x := fun x => by
    split
    · rfl
    · split <;> rfl
  have hsrc8 : ∀ x : Fin m, (if hlt : x.val + 1 < m then Edge.mk (Sat3Vert.clOut (n := n) x) () (.clIn ⟨x.val + 1, hlt⟩)
      else Edge.mk (.clOut x) () (.varIn ⟨0, hn⟩)).src = .clOut x := fun x => by split <;> rfl
  repeat apply nodup_append_of_disj
  · exact h1
  · exact h2
  · intro e ha hb; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; obtain ⟨_, _, h⟩ := List.mem_map.mp hb; cases h
  · exact h3
  · intro e ha hb; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; simp only [List.mem_append, List.mem_map] at ha
    rcases ha with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · exact h4
  · intro e ha hb; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; simp only [List.mem_append, List.mem_map] at ha
    rcases ha with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
  · exact h5
  · intro e ha hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
    have hxs := hsrc5 x
    simp only [List.mem_append, List.mem_map] at ha
    rcases ha with ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;>
      (rw [← h] at hxs; cases hxs)
  · exact h6
  · intro e ha hb
    obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    simp only [List.mem_append, List.mem_map] at ha
    rcases ha with (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨x, _, h⟩
    · cases h
    · cases h
    · cases h
    · cases h
    · have hxs := hsrc5 x; rw [h] at hxs; cases hxs
  · exact h7
  · intro e ha hb
    obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at ha
    rcases ha with ((((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨x, _, h⟩) | ⟨_, _, _, _, h⟩
    · cases h
    · cases h
    · cases h
    · cases h
    · have hxs := hsrc5 x; rw [h] at hxs; cases hxs
    · cases h
  · exact h8
  · intro e ha hb
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    have hys := hsrc8 y
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at ha
    rcases ha with (((((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨x, _, h⟩) | ⟨_, _, _, _, h⟩) | ⟨_, _, _, _, h⟩
    · rw [← h] at hys; cases hys
    · rw [← h] at hys; cases hys
    · rw [← h] at hys; cases hys
    · rw [← h] at hys; cases hys
    · have hxs := hsrc5 x; rw [h] at hxs; rw [hxs] at hys; cases hys
    · rw [← h] at hys; cases hys
    · rw [← h] at hys; cases hys

/-- Candidate witness set `W = { clWit j h | j : Fin m, h : Fin 3 }` (`|W| = 3m`). -/
def sat3Witness {n m : Nat} : Sat3Vert n m → Prop
  | .clWit _ _ => True
  | _ => False

instance {n m : Nat} : DecidablePred (sat3Witness (n := n) (m := m)) := fun v => by
  cases v <;> unfold sat3Witness <;> infer_instance

private theorem sat3ImmEdge_touches_wit {n m : Nat} {φ : Sat3Formula n m}
    {e : Edge (Sat3Vert n m) Unit} (he : e ∈ sat3ImmEdges φ) :
    sat3Witness e.src ∨ sat3Witness e.dst := by
  unfold sat3ImmEdges at he
  rcases List.mem_append.mp he with h1 | h2
  · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h1
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    exact Or.inr trivial
  · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    exact Or.inl trivial

private theorem sat3MutEdge_no_wit {n m : Nat} {hn : 0 < n}
    {e : Edge (Sat3Vert n m) Unit} (he : e ∈ sat3MutEdges n m hn) :
    ¬ sat3Witness e.src ∧ ¬ sat3Witness e.dst := by
  unfold sat3MutEdges at he
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at he
  rcases he with ((((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨x, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) | ⟨y, _, rfl⟩
  all_goals try exact ⟨id, id⟩
  · split
    · exact ⟨id, id⟩
    · split <;> exact ⟨id, id⟩
  · split <;> exact ⟨id, id⟩

/-- Depth-2 immutable DAG `I_φ` of the `4n + 8m` 3-SAT reduction. -/
def sat3ImmGraph {n m : Nat} (φ : Sat3Formula n m) : MultiGraph (Sat3Vert n m) Unit where
  verts := sat3Verts n m
  edges := sat3ImmEdges φ
  verts_nodup := sat3Verts_nodup n m
  edges_nodup := sat3ImmEdges_nodup φ
  edges_valid := fun _ _ => ⟨mem_sat3Verts _, mem_sat3Verts _⟩

/-- Full `4n + 8m` mixed graph `G_φ = (V, I_φ ∪ M)` of the 3-SAT reduction. -/
def sat3Graph {n m : Nat} (hn : 0 < n) (φ : Sat3Formula n m) : MultiGraph (Sat3Vert n m) Unit where
  verts := sat3Verts n m
  edges := sat3ImmEdges φ ++ sat3MutEdges n m hn
  verts_nodup := sat3Verts_nodup n m
  edges_nodup := nodup_append_of_disj (sat3ImmEdges_nodup φ) (sat3MutEdges_nodup n m hn)
    fun _ he1 he2 => (sat3ImmEdge_touches_wit he1).elim (sat3MutEdge_no_wit he2).1 (sat3MutEdge_no_wit he2).2
  edges_valid := fun _ _ => ⟨mem_sat3Verts _, mem_sat3Verts _⟩

theorem sat3ImmGraph_spanning {n m : Nat} (hn : 0 < n) (φ : Sat3Formula n m) :
    IsSpanningSubgraph (sat3ImmGraph φ) (sat3Graph hn φ) :=
  ⟨fun _ => Iff.rfl, fun _ he => List.mem_append_left _ he⟩

theorem sat3Graph_verts_card {n m : Nat} (hn : 0 < n) (φ : Sat3Formula n m) :
    (sat3Graph hn φ).verts.length = 4 * n + 8 * m :=
  sat3Verts_length n m

private def sat3ImmRank {n m : Nat} : Sat3Vert n m → Nat
  | .varBranch _ _ => 0
  | .clWit _ _ => 1
  | .clBranch _ _ => 2
  | _ => 3

private theorem sat3Imm_adj_rank {n m : Nat} {φ : Sat3Formula n m} {u v : Sat3Vert n m}
    (h : Adj (sat3ImmGraph φ) u v) : sat3ImmRank u + 1 = sat3ImmRank v ∧ sat3ImmRank v ≤ 2 := by
  obtain ⟨e, he, hsrc, hdst⟩ := h
  unfold sat3ImmGraph sat3ImmEdges at he
  rcases List.mem_append.mp he with h1 | h2
  · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h1
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    subst hsrc; subst hdst; exact ⟨rfl, Nat.le_succ _⟩
  · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    subst hsrc; subst hdst; exact ⟨rfl, Nat.le_refl _⟩

private theorem sat3Imm_reachPlus_rank {n m : Nat} {φ : Sat3Formula n m} {u v : Sat3Vert n m}
    (h : ReachPlus (sat3ImmGraph φ) u v) : sat3ImmRank u < sat3ImmRank v := by
  induction h with
  | single hadj => have := (sat3Imm_adj_rank hadj).1; omega
  | step hadj _ ih => have := (sat3Imm_adj_rank hadj).1; omega

/-- `I_φ` is a DAG with maximum path length `≤ 2`. -/
theorem sat3ImmGraph_isDAG {n m : Nat} (φ : Sat3Formula n m) : IsDAG (sat3ImmGraph φ) :=
  fun _ hcyc => Nat.lt_irrefl _ (sat3Imm_reachPlus_rank hcyc)

theorem sat3ImmGraph_max_path_len_two {n m : Nat} (φ : Sat3Formula n m)
    {a b c d : Sat3Vert n m}
    (h1 : Adj (sat3ImmGraph φ) a b) (h2 : Adj (sat3ImmGraph φ) b c) (h3 : Adj (sat3ImmGraph φ) c d) :
    False := by
  have r1 := sat3Imm_adj_rank h1
  have r2 := sat3Imm_adj_rank h2
  have r3 := sat3Imm_adj_rank h3
  omega

/-- Exact characterization of predecessors and successors of `clWit j h` in `I_φ`. -/
private theorem sat3Imm_reach_to_wit {n m : Nat} {φ : Sat3Formula n m}
    {u : Sat3Vert n m} {j : Fin m} {h : Fin 3}
    (hr : Reach (sat3ImmGraph φ) u (.clWit j h)) :
    u = .clWit j h ∨ u = .varBranch (φ j h).1 (!(φ j h).2) := by
  cases hr with
  | refl => exact Or.inl rfl
  | step hadj hr' =>
    rename_i mid
    obtain ⟨e, he, hsrc, hdst⟩ := hadj
    unfold sat3ImmGraph sat3ImmEdges at he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨j', _, hm⟩ := List.mem_flatMap.mp h1
      obtain ⟨h', _, rfl⟩ := List.mem_map.mp hm
      subst hsrc; subst hdst
      cases hr' with
      | refl => exact Or.inr rfl
      | step hadj2 hr2 =>
        have hlt := sat3Imm_reachPlus_rank (ReachPlus.of_adj_reach hadj2 hr2)
        simp [sat3ImmRank] at hlt
    · obtain ⟨j', _, hm⟩ := List.mem_flatMap.mp h2
      obtain ⟨h', _, rfl⟩ := List.mem_map.mp hm
      subst hsrc; subst hdst
      cases hr' with
      | step hadj2 hr2 =>
        have hlt := sat3Imm_reachPlus_rank (ReachPlus.of_adj_reach hadj2 hr2)
        simp [sat3ImmRank] at hlt

private theorem sat3Imm_reach_from_wit {n m : Nat} {φ : Sat3Formula n m}
    {v : Sat3Vert n m} {j : Fin m} {h : Fin 3}
    (hr : Reach (sat3ImmGraph φ) (.clWit j h) v) :
    v = .clWit j h ∨ v = .clBranch j h := by
  cases hr with
  | refl => exact Or.inl rfl
  | step hadj hr' =>
    obtain ⟨e, he, hsrc, hdst⟩ := hadj
    unfold sat3ImmGraph sat3ImmEdges at he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h1
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
      cases hsrc
    · obtain ⟨j', _, hm⟩ := List.mem_flatMap.mp h2
      obtain ⟨h', _, rfl⟩ := List.mem_map.mp hm
      cases hsrc; subst hdst
      cases hr' with
      | refl => exact Or.inr rfl
      | step hadj2 _ =>
        have r2 := sat3Imm_adj_rank hadj2
        simp [sat3ImmRank] at r2
        omega

/-- Linear selector-chain position `0 .. 3*(n+m) - 1` on non-witness vertices. -/
private def sat3Pos {n m : Nat} : Sat3Vert n m → Nat
  | .varIn i => 3 * i.val
  | .varBranch i _ => 3 * i.val + 1
  | .varOut i => 3 * i.val + 2
  | .clIn j => 3 * n + 3 * j.val
  | .clBranch j _ => 3 * n + 3 * j.val + 1
  | .clOut j => 3 * n + 3 * j.val + 2
  | .clWit _ _ => 0

private theorem sat3MutEdge_pos {n m : Nat} {hn : 0 < n}
    {e : Edge (Sat3Vert n m) Unit} (he : e ∈ sat3MutEdges n m hn) :
    (sat3Pos e.src + 1 = sat3Pos e.dst ∧ sat3Pos e.dst < 3 * (n + m)) ∨
    (sat3Pos e.src + 1 = 3 * (n + m) ∧ e.dst = .varIn ⟨0, hn⟩) := by
  unfold sat3MutEdges at he
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at he
  rcases he with ((((((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨j, _, h, _, rfl⟩) | ⟨j, _, h, _, rfl⟩) | ⟨j, _, rfl⟩
  · exact Or.inl ⟨by simp [sat3Pos], by simp [sat3Pos]; omega⟩
  · exact Or.inl ⟨by simp [sat3Pos], by simp [sat3Pos]; omega⟩
  · exact Or.inl ⟨by simp [sat3Pos], by simp [sat3Pos]; omega⟩
  · exact Or.inl ⟨by simp [sat3Pos], by simp [sat3Pos]; omega⟩
  · split
    · next hlt => exact Or.inl ⟨by simp [sat3Pos]; omega, by simp [sat3Pos]; omega⟩
    · next hnot =>
      split
      · next hm => exact Or.inl ⟨by simp [sat3Pos]; omega, by simp [sat3Pos]; omega⟩
      · next hm0 => exact Or.inr ⟨by simp [sat3Pos]; omega, rfl⟩
  · exact Or.inl ⟨by simp [sat3Pos], by simp [sat3Pos]; omega⟩
  · exact Or.inl ⟨by simp [sat3Pos], by simp [sat3Pos]; omega⟩
  · split
    · next hlt => exact Or.inl ⟨by simp [sat3Pos]; omega, by simp [sat3Pos]; omega⟩
    · next hnot => exact Or.inr ⟨by simp [sat3Pos]; omega, rfl⟩

private theorem sat3MutEdge_varBranch_dst {n m : Nat} {hn : 0 < n}
    {i : Fin n} {b : Bool} {e : Edge (Sat3Vert n m) Unit}
    (he : e ∈ sat3MutEdges n m hn) (hsrc : e.src = .varBranch i b) :
    e.dst = .varOut i := by
  unfold sat3MutEdges at he
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at he
  rcases he with ((((((⟨i', _, rfl⟩ | ⟨i', _, rfl⟩) | ⟨i', _, rfl⟩) | ⟨i', _, rfl⟩) | ⟨x, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) | ⟨y, _, rfl⟩
  · cases hsrc
  · cases hsrc
  · cases hsrc; rfl
  · cases hsrc; rfl
  · split at hsrc
    · cases hsrc
    · split at hsrc <;> cases hsrc
  · cases hsrc
  · cases hsrc
  · split at hsrc <;> cases hsrc

/-- Vertex along the explicit satisfying-assignment cycle `C_assign` at index `k < 3 * (n + m)`. -/
private def sat3CycleVert {n m : Nat} (assign : Fin n → Bool) (choiceH : Fin m → Fin 3)
    (k : Fin (3 * (n + m))) : Sat3Vert n m :=
  if hlt : k.val < 3 * n then
    let i : Fin n := ⟨k.val / 3, by omega⟩
    match k.val % 3 with
    | 0 => .varIn i
    | 1 => .varBranch i (assign i)
    | _ => .varOut i
  else
    let j : Fin m := ⟨(k.val - 3 * n) / 3, by omega⟩
    match (k.val - 3 * n) % 3 with
    | 0 => .clIn j
    | 1 => .clBranch j (choiceH j)
    | _ => .clOut j

private theorem sat3Pos_cycleVert {n m : Nat} (assign : Fin n → Bool) (choiceH : Fin m → Fin 3)
    (k : Fin (3 * (n + m))) : sat3Pos (sat3CycleVert assign choiceH k) = k.val := by
  unfold sat3CycleVert
  split
  · next hlt =>
    match hm : k.val % 3 with
    | 0 => simp [sat3Pos]; omega
    | 1 => simp [sat3Pos]; omega
    | r + 2 =>
      have : k.val % 3 < 3 := Nat.mod_lt _ (by decide)
      have h2 : k.val % 3 = 2 := by omega
      simp [sat3Pos]; omega
  · next hge =>
    match hm : (k.val - 3 * n) % 3 with
    | 0 => simp [sat3Pos]; omega
    | 1 => simp [sat3Pos]; omega
    | r + 2 =>
      have : (k.val - 3 * n) % 3 < 3 := Nat.mod_lt _ (by decide)
      have h2 : (k.val - 3 * n) % 3 = 2 := by omega
      simp [sat3Pos]; omega

private theorem sat3CycleVert_not_wit {n m : Nat} (assign : Fin n → Bool) (choiceH : Fin m → Fin 3)
    (k : Fin (3 * (n + m))) : ¬ sat3Witness (sat3CycleVert assign choiceH k) := by
  unfold sat3CycleVert
  split
  · match k.val % 3 with | 0 | 1 | _ + 2 => exact id
  · match (k.val - 3 * n) % 3 with | 0 | 1 | _ + 2 => exact id

private theorem sat3CycleVert_edge_mem_mut {n m : Nat} (hn : 0 < n)
    (assign : Fin n → Bool) (choiceH : Fin m → Fin 3)
    (k : Fin (3 * (n + m))) :
    Edge.mk (sat3CycleVert assign choiceH k) ()
      (sat3CycleVert assign choiceH ⟨(k.val + 1) % (3 * (n + m)), Nat.mod_lt _ (by omega)⟩) ∈
      sat3MutEdges n m hn := by
  unfold sat3MutEdges
  have hpos_len : 0 < 3 * (n + m) := by omega
  by_cases hlt : k.val < 3 * n
  · have hmod_eq : k.val % 3 = 0 ∨ k.val % 3 = 1 ∨ k.val % 3 = 2 := by omega
    rcases hmod_eq with hm0 | hm1 | hm2
    · -- `varIn i -> varBranch i (assign i)`
      have hsrc : sat3CycleVert assign choiceH k = .varIn ⟨k.val / 3, by omega⟩ := by
        simp [sat3CycleVert, hlt, hm0]
      have hnext_lt : (k.val + 1) % (3 * (n + m)) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hdst : sat3CycleVert assign choiceH ⟨(k.val + 1) % (3 * (n + m)), Nat.mod_lt _ hpos_len⟩ =
          .varBranch ⟨k.val / 3, by omega⟩ (assign ⟨k.val / 3, by omega⟩) := by
        have hlt1 : (k.val + 1) % (3 * (n + m)) < 3 * n := by omega
        have hdiv1 : (k.val + 1) % (3 * (n + m)) / 3 = k.val / 3 := by omega
        have hmod1 : (k.val + 1) % (3 * (n + m)) % 3 = 1 := by omega
        simp [sat3CycleVert, hlt1, hmod1, hdiv1]
      rw [hsrc, hdst]
      cases hb : assign ⟨k.val / 3, by omega⟩
      · simp [List.mem_append, List.mem_map, mem_finList]
      · simp [List.mem_append, List.mem_map, mem_finList]
    · -- `varBranch i (assign i) -> varOut i`
      have hsrc : sat3CycleVert assign choiceH k = .varBranch ⟨k.val / 3, by omega⟩ (assign ⟨k.val / 3, by omega⟩) := by
        simp [sat3CycleVert, hlt, hm1]
      have hnext_lt : (k.val + 1) % (3 * (n + m)) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hdst : sat3CycleVert assign choiceH ⟨(k.val + 1) % (3 * (n + m)), Nat.mod_lt _ hpos_len⟩ =
          .varOut ⟨k.val / 3, by omega⟩ := by
        have hlt1 : (k.val + 1) % (3 * (n + m)) < 3 * n := by omega
        have hdiv1 : (k.val + 1) % (3 * (n + m)) / 3 = k.val / 3 := by omega
        have hmod1 : (k.val + 1) % (3 * (n + m)) % 3 = 2 := by omega
        simp [sat3CycleVert, hlt1, hmod1, hdiv1]
      rw [hsrc, hdst]
      cases hb : assign ⟨k.val / 3, by omega⟩
      · simp [List.mem_append, List.mem_map, mem_finList]
      · simp [List.mem_append, List.mem_map, mem_finList]
    · -- `varOut i -> next`
      have hsrc : sat3CycleVert assign choiceH k = .varOut ⟨k.val / 3, by omega⟩ := by
        simp [sat3CycleVert, hlt, hm2]
      let i : Fin n := ⟨k.val / 3, by omega⟩
      have hi_val : i.val = k.val / 3 := rfl
      have hmem_map : (if hlti : i.val + 1 < n then Edge.mk (Sat3Vert.varOut (m := m) i) () (Sat3Vert.varIn ⟨i.val + 1, hlti⟩)
          else if hm : 0 < m then Edge.mk (Sat3Vert.varOut i) () (Sat3Vert.clIn ⟨0, hm⟩)
          else Edge.mk (Sat3Vert.varOut i) () (Sat3Vert.varIn ⟨0, hn⟩)) ∈
          (finList n).map (fun i =>
            if hlti : i.val + 1 < n then Edge.mk (Sat3Vert.varOut (m := m) i) () (Sat3Vert.varIn ⟨i.val + 1, hlti⟩)
            else if hm : 0 < m then Edge.mk (Sat3Vert.varOut i) () (Sat3Vert.clIn ⟨0, hm⟩)
            else Edge.mk (Sat3Vert.varOut i) () (Sat3Vert.varIn ⟨0, hn⟩)) :=
        List.mem_map.mpr ⟨i, mem_finList i, rfl⟩
      have hedge_eq : Edge.mk (sat3CycleVert assign choiceH k) ()
            (sat3CycleVert assign choiceH ⟨(k.val + 1) % (3 * (n + m)), Nat.mod_lt _ hpos_len⟩) =
          (if hlti : i.val + 1 < n then Edge.mk (.varOut i) () (.varIn ⟨i.val + 1, hlti⟩)
           else if hm : 0 < m then Edge.mk (.varOut i) () (.clIn ⟨0, hm⟩)
           else Edge.mk (.varOut i) () (.varIn ⟨0, hn⟩)) := by
        rw [hsrc]
        by_cases hlti : i.val + 1 < n
        · simp only [hlti, dite_true]
          have hnext : (k.val + 1) % (3 * (n + m)) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hlt1 : (k.val + 1) % (3 * (n + m)) < 3 * n := by omega
          have hdiv1 : (k.val + 1) % (3 * (n + m)) / 3 = i.val + 1 := by omega
          have hmod1 : (k.val + 1) % (3 * (n + m)) % 3 = 0 := by omega
          simp [i, sat3CycleVert, hlt1, hmod1, hdiv1]
        · simp only [hlti, dite_false]
          by_cases hm : 0 < m
          · simp only [hm, dite_true]
            have hnext : (k.val + 1) % (3 * (n + m)) = 3 * n := by
              have : k.val + 1 = 3 * n := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            have hge1 : ¬ ((k.val + 1) % (3 * (n + m)) < 3 * n) := by omega
            have hdiv1 : ((k.val + 1) % (3 * (n + m)) - 3 * n) / 3 = 0 := by omega
            have hmod1 : ((k.val + 1) % (3 * (n + m)) - 3 * n) % 3 = 0 := by omega
            simp [i, sat3CycleVert, hge1, hmod1, hdiv1]
          · simp only [hm, dite_false]
            have hnext : (k.val + 1) % (3 * (n + m)) = 0 := by
              have : k.val + 1 = 3 * (n + m) := by omega
              rw [this, Nat.mod_self]
            have hlt1 : (k.val + 1) % (3 * (n + m)) < 3 * n := by omega
            have hdiv1 : (k.val + 1) % (3 * (n + m)) / 3 = 0 := by omega
            have hmod1 : (k.val + 1) % (3 * (n + m)) % 3 = 0 := by omega
            simp [i, sat3CycleVert, hlt1, hmod1, hdiv1]
      rw [hedge_eq]
      simp [List.mem_append, hmem_map]
  · -- Clause selector `k.val ≥ 3 * n`
    have hmod_eq : (k.val - 3 * n) % 3 = 0 ∨ (k.val - 3 * n) % 3 = 1 ∨ (k.val - 3 * n) % 3 = 2 := by omega
    rcases hmod_eq with hm0 | hm1 | hm2
    · -- `clIn j -> clBranch j (choiceH j)`
      have hsrc : sat3CycleVert assign choiceH k = .clIn ⟨(k.val - 3 * n) / 3, by omega⟩ := by
        simp [sat3CycleVert, hlt, hm0]
      have hnext : (k.val + 1) % (3 * (n + m)) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hdst : sat3CycleVert assign choiceH ⟨(k.val + 1) % (3 * (n + m)), Nat.mod_lt _ hpos_len⟩ =
          .clBranch ⟨(k.val - 3 * n) / 3, by omega⟩ (choiceH ⟨(k.val - 3 * n) / 3, by omega⟩) := by
        have hge1 : ¬ ((k.val + 1) % (3 * (n + m)) < 3 * n) := by omega
        have hdiv1 : ((k.val + 1) % (3 * (n + m)) - 3 * n) / 3 = (k.val - 3 * n) / 3 := by omega
        have hmod1 : ((k.val + 1) % (3 * (n + m)) - 3 * n) % 3 = 1 := by omega
        simp [sat3CycleVert, hge1, hmod1, hdiv1]
      rw [hsrc, hdst]
      simp [List.mem_append, List.mem_flatMap, List.mem_map, mem_finList]
    · -- `clBranch j (choiceH j) -> clOut j`
      have hsrc : sat3CycleVert assign choiceH k =
          .clBranch ⟨(k.val - 3 * n) / 3, by omega⟩ (choiceH ⟨(k.val - 3 * n) / 3, by omega⟩) := by
        simp [sat3CycleVert, hlt, hm1]
      have hnext : (k.val + 1) % (3 * (n + m)) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hdst : sat3CycleVert assign choiceH ⟨(k.val + 1) % (3 * (n + m)), Nat.mod_lt _ hpos_len⟩ =
          .clOut ⟨(k.val - 3 * n) / 3, by omega⟩ := by
        have hge1 : ¬ ((k.val + 1) % (3 * (n + m)) < 3 * n) := by omega
        have hdiv1 : ((k.val + 1) % (3 * (n + m)) - 3 * n) / 3 = (k.val - 3 * n) / 3 := by omega
        have hmod1 : ((k.val + 1) % (3 * (n + m)) - 3 * n) % 3 = 2 := by omega
        simp [sat3CycleVert, hge1, hmod1, hdiv1]
      rw [hsrc, hdst]
      simp [List.mem_append, List.mem_flatMap, List.mem_map, mem_finList]
    · -- `clOut j -> next`
      have hsrc : sat3CycleVert assign choiceH k = .clOut ⟨(k.val - 3 * n) / 3, by omega⟩ := by
        simp [sat3CycleVert, hlt, hm2]
      let j : Fin m := ⟨(k.val - 3 * n) / 3, by omega⟩
      have hj_val : j.val = (k.val - 3 * n) / 3 := rfl
      have hmem_map : (if hltj : j.val + 1 < m then Edge.mk (Sat3Vert.clOut (n := n) j) () (Sat3Vert.clIn ⟨j.val + 1, hltj⟩)
          else Edge.mk (Sat3Vert.clOut j) () (Sat3Vert.varIn ⟨0, hn⟩)) ∈
          (finList m).map (fun j =>
            if hltj : j.val + 1 < m then Edge.mk (Sat3Vert.clOut (n := n) j) () (Sat3Vert.clIn ⟨j.val + 1, hltj⟩)
            else Edge.mk (Sat3Vert.clOut j) () (Sat3Vert.varIn ⟨0, hn⟩)) :=
        List.mem_map.mpr ⟨j, mem_finList j, rfl⟩
      have hedge_eq : Edge.mk (sat3CycleVert assign choiceH k) ()
            (sat3CycleVert assign choiceH ⟨(k.val + 1) % (3 * (n + m)), Nat.mod_lt _ hpos_len⟩) =
          (if hltj : j.val + 1 < m then Edge.mk (.clOut j) () (.clIn ⟨j.val + 1, hltj⟩)
           else Edge.mk (.clOut j) () (.varIn ⟨0, hn⟩)) := by
        rw [hsrc]
        by_cases hltj : j.val + 1 < m
        · simp only [hltj, dite_true]
          have hnext : (k.val + 1) % (3 * (n + m)) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hge1 : ¬ ((k.val + 1) % (3 * (n + m)) < 3 * n) := by omega
          have hdiv1 : ((k.val + 1) % (3 * (n + m)) - 3 * n) / 3 = j.val + 1 := by omega
          have hmod1 : ((k.val + 1) % (3 * (n + m)) - 3 * n) % 3 = 0 := by omega
          simp [j, sat3CycleVert, hge1, hmod1, hdiv1]
        · simp only [hltj, dite_false]
          have hnext : (k.val + 1) % (3 * (n + m)) = 0 := by
            have : k.val + 1 = 3 * (n + m) := by omega
            rw [this, Nat.mod_self]
          have hlt1 : (k.val + 1) % (3 * (n + m)) < 3 * n := by omega
          have hdiv1 : (k.val + 1) % (3 * (n + m)) / 3 = 0 := by omega
          have hmod1 : (k.val + 1) % (3 * (n + m)) % 3 = 0 := by omega
          simp [j, sat3CycleVert, hlt1, hmod1, hdiv1]
      rw [hedge_eq]
      simp [List.mem_append, hmem_map]

/-- Forward direction of the `4n + 8m` reduction: any satisfying assignment of `φ` induces an
    explicit simple cycle of `sat3Graph hn φ` avoiding all witnesses and unsandwiched in `I_φ`. -/
theorem sat3_satisfiable_implies_not_mixedSandwich {n m : Nat} (hn : 0 < n) (φ : Sat3Formula n m)
    (hsat : Sat3Satisfiable φ) :
    ¬ MixedSandwich (sat3Graph hn φ) (sat3ImmGraph φ) sat3Witness := by
  obtain ⟨assign, hcl⟩ := hsat
  let choiceH : Fin m → Fin 3 := fun j => Classical.choose (hcl j)
  have hchoice : ∀ j : Fin m, assign (φ j (choiceH j)).1 = (φ j (choiceH j)).2 :=
    fun j => Classical.choose_spec (hcl j)
  have hlen_pos : 0 < 3 * (n + m) := by omega
  let vs : List (Sat3Vert n m) := (finList (3 * (n + m))).map (sat3CycleVert assign choiceH)
  let es : List (Edge (Sat3Vert n m) Unit) :=
    (finList (3 * (n + m))).map fun k =>
      Edge.mk (sat3CycleVert assign choiceH k) ()
        (sat3CycleVert assign choiceH ⟨(k.val + 1) % (3 * (n + m)), Nat.mod_lt _ hlen_pos⟩)
  have hvs_len : vs.length = 3 * (n + m) := by simp [vs, length_finList]
  have hvs_ne : vs ≠ [] := by
    intro hnil; have := congrArg List.length hnil; rw [hvs_len] at this; simp at this; omega
  have hvs_nd : vs.Nodup :=
    nodup_map_inj (fun a b h => Fin.ext (by
      have := congrArg sat3Pos h
      rw [sat3Pos_cycleVert, sat3Pos_cycleVert] at this
      exact this)) (nodup_finList _)
  let C : SimpleCycle (sat3Graph hn φ) := {
    verts := vs
    edges := es
    nonempty := hvs_ne
    verts_nodup := hvs_nd
    len_eq := by simp [vs, es]
    edges_in := fun e he => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      exact List.mem_append_right _ (sat3CycleVert_edge_mem_mut hn assign choiceH k)
    edges_chain := fun i hi => by
      have hi' : i < (finList (3 * (n + m))).length := by simp [es] at hi; exact hi
      have hfl_len : (finList (3 * (n + m))).length = 3 * (n + m) := length_finList _
      have hget_i : ((finList (3 * (n + m)))[i]'hi').val = i := getElem_finList _ i hi'
      have hmod_lt : (i + 1) % (3 * (n + m)) < (finList (3 * (n + m))).length := by
        rw [hfl_len]; exact Nat.mod_lt _ hlen_pos
      have hget_next : ((finList (3 * (n + m)))[(i + 1) % (3 * (n + m))]'hmod_lt).val = (i + 1) % (3 * (n + m)) :=
        getElem_finList _ _ hmod_lt
      constructor
      · simp [es, vs]
      · simp only [es, vs, List.getElem_map, List.length_map, hfl_len]
        congr 1
        exact Fin.ext (by rw [hget_i, hget_next])
  }
  intro hsand
  obtain ⟨w, hWw, ⟨_, u, huC, hr_uw⟩, ⟨_, v, hvC, hr_wv⟩⟩ := hsand C
  cases w with
  | varIn _ | varOut _ | varBranch _ _ | clIn _ | clOut _ | clBranch _ _ => cases hWw
  | clWit j h =>
    have hw_not_C : Sat3Vert.clWit j h ∉ C.verts := by
      intro hm
      obtain ⟨k, _, hk⟩ := List.mem_map.mp hm
      exact sat3CycleVert_not_wit assign choiceH k (hk.symm ▸ trivial)
    have hu_eq : u = .varBranch (φ j h).1 (!(φ j h).2) := by
      rcases sat3Imm_reach_to_wit hr_uw with rfl | hEq
      · exact absurd huC hw_not_C
      · exact hEq
    have hv_eq : v = .clBranch j h := by
      rcases sat3Imm_reach_from_wit hr_wv with rfl | hEq
      · exact absurd hvC hw_not_C
      · exact hEq
    -- Extract `assign (φ j h).1 = !(φ j h).2` from `u ∈ C.verts`
    obtain ⟨ku, _, hku⟩ := List.mem_map.mp (hu_eq ▸ huC)
    have hassign_u : assign (φ j h).1 = !(φ j h).2 := by
      unfold sat3CycleVert at hku
      split at hku
      · match hm : ku.val % 3 with
        | 0 => simp [hm] at hku
        | 1 =>
          simp only [hm] at hku
          have ⟨h1, h2⟩ := Sat3Vert.varBranch.inj hku
          rw [← h1]; exact h2
        | _ + 2 => simp [hm] at hku
      · match hm : (ku.val - 3 * n) % 3 with
        | 0 | 1 | _ + 2 => simp [hm] at hku
    -- Extract `h = choiceH j` from `v ∈ C.verts`
    obtain ⟨kv, _, hkv⟩ := List.mem_map.mp (hv_eq ▸ hvC)
    have hh_eq : choiceH j = h := by
      unfold sat3CycleVert at hkv
      split at hkv
      · match hm : kv.val % 3 with
        | 0 | 1 | _ + 2 => simp [hm] at hkv
      · match hm : (kv.val - 3 * n) % 3 with
        | 0 => simp [hm] at hkv
        | 1 =>
          simp only [hm] at hkv
          cases hkv
          rfl
        | _ + 2 => simp [hm] at hkv
    have hsat_j := hchoice j
    rw [hh_eq] at hsat_j
    rw [hsat_j] at hassign_u
    cases hpol : (φ j h).2 <;> simp [hpol] at hassign_u

/-- Backward direction of the `4n + 8m` reduction: any simple cycle avoiding the sandwich in `I_φ`
    traverses the selector chain once, decoding a valid satisfying assignment of `φ`. -/
theorem not_mixedSandwich_implies_sat3_satisfiable {n m : Nat} (hn : 0 < n) (φ : Sat3Formula n m)
    (hnot : ¬ MixedSandwich (sat3Graph hn φ) (sat3ImmGraph φ) sat3Witness) :
    Sat3Satisfiable φ := by
  have hex : ∃ C : SimpleCycle (sat3Graph hn φ),
      ∀ w, sat3Witness w → ¬ (ReachSet (sat3ImmGraph φ) (fun v => v ∈ C.verts) w ∧
                              PredSet (sat3ImmGraph φ) (fun v => v ∈ C.verts) w) :=
    Classical.byContradiction fun hno => hnot fun C =>
      Classical.byContradiction fun hmiss =>
        hno ⟨C, fun w hWw hs => hmiss ⟨w, hWw, hs⟩⟩
  obtain ⟨C, hunsand⟩ := hex
  -- 1. `C` contains no witness vertex `clWit`, so every edge of `C` is mutable!
  have hno_wit : ∀ v ∈ C.verts, ¬ sat3Witness v := fun v hv hWv =>
    hunsand v hWv ⟨⟨mem_sat3Verts v, v, hv, Reach.refl v⟩, ⟨mem_sat3Verts v, v, hv, Reach.refl v⟩⟩
  have hall_mut : ∀ e ∈ C.edges, e ∈ sat3MutEdges n m hn := by
    intro e he
    rcases List.mem_append.mp (C.edges_in e he) with hImm | hMut
    · exfalso
      have ⟨hs, hd⟩ := C.edges_endpoints_mem he
      exact (sat3ImmEdge_touches_wit hImm).elim (hno_wit _ hs) (hno_wit _ hd)
    · exact hMut
  -- Helper: every `u ∈ C.verts` has an outgoing edge in `C.edges`.
  have hnext_edge : ∀ u ∈ C.verts, ∃ e ∈ C.edges, e.src = u ∧ e.dst ∈ C.verts := by
    intro u hu
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
    have hidx' : idx < C.edges.length := by rw [C.len_eq]; exact hidx
    have ⟨hsrc, hdst⟩ := C.edges_chain idx hidx'
    exact ⟨C.edges[idx], List.getElem_mem hidx', hsrc, hdst ▸ List.getElem_mem _⟩
  -- 2. `C` must use the unique back-edge to `varIn 0`, hence `varIn 0 ∈ C.verts`.
  have h0_in_C : Sat3Vert.varIn ⟨0, hn⟩ ∈ C.verts := by
    have hback : ∃ e ∈ C.edges, sat3Pos e.src + 1 = 3 * (n + m) ∧ e.dst = .varIn ⟨0, hn⟩ := by
      refine Classical.byContradiction fun hno_back => ?_
      have hinc : ∀ idx (hidx : idx < C.edges.length),
          sat3Pos (C.verts[idx]'(by have := C.len_eq; omega)) <
          sat3Pos (C.verts[(idx + 1) % C.verts.length]'(Nat.mod_lt _ C.length_pos)) := by
        intro idx hidx
        have he_mem := List.getElem_mem hidx
        have ⟨hsrc, hdst⟩ := C.edges_chain idx hidx
        rcases sat3MutEdge_pos (hall_mut _ he_mem) with ⟨hstep, _⟩ | hb
        · rw [hsrc, hdst] at hstep; omega
        · exact absurd ⟨_, he_mem, hb⟩ hno_back
      have hwalk : ∀ k, 1 ≤ k →
          sat3Pos (C.verts[0]'C.length_pos) <
          sat3Pos (C.verts[k % C.verts.length]'(Nat.mod_lt _ C.length_pos)) := by
        intro k
        induction k with
        | zero => intro h; omega
        | succ k ih =>
          intro _
          cases k with
          | zero =>
            have h0lt : 0 < C.edges.length := C.edges_length_pos
            simpa using hinc 0 h0lt
          | succ k' =>
            have hprev := ih (Nat.succ_pos _)
            let cur := (k' + 1) % C.verts.length
            have hcur_lt : cur < C.edges.length := by rw [C.len_eq]; exact Nat.mod_lt _ C.length_pos
            have hstep := hinc cur hcur_lt
            have hmod : (cur + 1) % C.verts.length = (k' + 1 + 1) % C.verts.length := by
              show ((k' + 1) % C.verts.length + 1) % C.verts.length = _
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hstep' : sat3Pos (C.verts[cur]'(Nat.mod_lt _ C.length_pos)) <
                sat3Pos (C.verts[(k' + 1 + 1) % C.verts.length]'(Nat.mod_lt _ C.length_pos)) := by
              simpa [hmod] using hstep
            exact Nat.lt_trans hprev hstep'
      have hloop := hwalk C.verts.length C.length_pos
      have hmod0 : C.verts.length % C.verts.length = 0 := Nat.mod_self _
      simp only [hmod0] at hloop
      exact Nat.lt_irrefl _ hloop
    obtain ⟨e, he, _, hdst⟩ := hback
    exact hdst ▸ (C.edges_endpoints_mem he).2
  -- 3. `C` visits a vertex at EVERY position `p < 3 * (n + m)`!
  have hall_pos : ∀ p < 3 * (n + m), ∃ v ∈ C.verts, sat3Pos v = p := by
    intro p
    induction p with
    | zero => intro _; exact ⟨.varIn ⟨0, hn⟩, h0_in_C, rfl⟩
    | succ p ih =>
      intro hlt
      obtain ⟨u, huC, hup⟩ := ih (by omega)
      obtain ⟨e, heC, hsrc, hdstC⟩ := hnext_edge u huC
      rcases sat3MutEdge_pos (hall_mut e heC) with ⟨hstep, _⟩ | ⟨hend, _⟩
      · exact ⟨e.dst, hdstC, by rw [← hstep, hsrc, hup]⟩
      · rw [hsrc, hup] at hend; omega
  -- 4. Uniqueness of variable branch in `C`: both `varBranch i false` and `varBranch i true`
  --    point uniquely to `varOut i`, impossible in a simple cycle with `verts.Nodup`!
  have huniq_var : ∀ i : Fin n, ¬ (Sat3Vert.varBranch i false ∈ C.verts ∧ Sat3Vert.varBranch i true ∈ C.verts) := by
    intro i ⟨hf, ht⟩
    obtain ⟨idxF, hidxF, hgetF⟩ := List.mem_iff_getElem.mp hf
    obtain ⟨idxT, hidxT, hgetT⟩ := List.mem_iff_getElem.mp ht
    have hidxF' : idxF < C.edges.length := by rw [C.len_eq]; exact hidxF
    have hidxT' : idxT < C.edges.length := by rw [C.len_eq]; exact hidxT
    have ⟨hsF, hdF⟩ := C.edges_chain idxF hidxF'
    have ⟨hsT, hdT⟩ := C.edges_chain idxT hidxT'
    have hdstF := sat3MutEdge_varBranch_dst (hall_mut _ (List.getElem_mem hidxF')) (hsF.trans hgetF)
    have hdstT := sat3MutEdge_varBranch_dst (hall_mut _ (List.getElem_mem hidxT')) (hsT.trans hgetT)
    have hv_eq : C.verts[(idxF + 1) % C.verts.length]'(Nat.mod_lt _ C.length_pos) =
                 C.verts[(idxT + 1) % C.verts.length]'(Nat.mod_lt _ C.length_pos) := by
      rw [← hdF, ← hdT, hdstF, hdstT]
    have hmod_eq : (idxF + 1) % C.verts.length = (idxT + 1) % C.verts.length :=
      getElem_inj_of_nodup C.verts_nodup _ _ hv_eq
    have hidx_eq : idxF = idxT := by
      by_cases h1 : idxF + 1 < C.verts.length <;> by_cases h2 : idxT + 1 < C.verts.length
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq; omega
      · have : idxT + 1 = C.verts.length := by omega
        rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hmod_eq; omega
      · have : idxF + 1 = C.verts.length := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod_eq; omega
      · omega
    subst hidx_eq
    rw [hgetF] at hgetT; cases hgetT
  -- 5. Decode satisfying assignment `assign i := decide (varBranch i true ∈ C.verts)`!
  let assign : Fin n → Bool := fun i => decide (Sat3Vert.varBranch i true ∈ C.verts)
  have hvar_in_C : ∀ i : Fin n, Sat3Vert.varBranch i (assign i) ∈ C.verts := by
    intro i
    obtain ⟨v, hvC, hvp⟩ := hall_pos (3 * i.val + 1) (by omega)
    have hv_nw := hno_wit v hvC
    cases v with
    | varIn i' => simp [sat3Pos] at hvp; omega
    | varOut i' => simp [sat3Pos] at hvp; omega
    | clIn j' => simp [sat3Pos] at hvp; omega
    | clOut j' => simp [sat3Pos] at hvp; omega
    | clBranch j' _ => simp [sat3Pos] at hvp; omega
    | clWit _ _ => exact absurd trivial hv_nw
    | varBranch i' b =>
      simp only [sat3Pos] at hvp
      have hii' : i' = i := Fin.ext (by omega)
      subst hii'
      cases b with
      | true =>
        have ha : assign i' = true := decide_eq_true_eq.mpr hvC
        rw [ha]; exact hvC
      | false =>
        have hnt : Sat3Vert.varBranch i' true ∉ C.verts := fun ht => huniq_var i' ⟨hvC, ht⟩
        have ha : assign i' = false := decide_eq_false_iff_not.mpr hnt
        rw [ha]; exact hvC
  refine ⟨assign, fun j => ?_⟩
  obtain ⟨v, hvC, hvp⟩ := hall_pos (3 * n + 3 * j.val + 1) (by omega)
  have hv_nw := hno_wit v hvC
  cases v with
  | varIn i' => simp [sat3Pos] at hvp; omega
  | varOut i' => simp [sat3Pos] at hvp; omega
  | varBranch i' _ => simp [sat3Pos] at hvp; omega
  | clIn j' => simp [sat3Pos] at hvp; omega
  | clOut j' => simp [sat3Pos] at hvp; omega
  | clWit _ _ => exact absurd trivial hv_nw
  | clBranch j' h =>
    simp only [sat3Pos] at hvp
    have hjj' : j' = j := Fin.ext (by omega)
    subst hjj'
    refine ⟨h, Classical.byContradiction fun hneq => ?_⟩
    have hflip : assign (φ j' h).1 = !(φ j' h).2 := by
      cases ha : assign (φ j' h).1 <;> cases hp : (φ j' h).2 <;> simp_all
    have hvb_in_C : Sat3Vert.varBranch (φ j' h).1 (!(φ j' h).2) ∈ C.verts :=
      hflip ▸ hvar_in_C (φ j' h).1
    have he1 : Edge.mk (.varBranch (φ j' h).1 (!(φ j' h).2)) () (.clWit j' h) ∈ (sat3ImmGraph φ).edges :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨j', mem_finList j', List.mem_map.mpr ⟨h, mem_finList h, rfl⟩⟩)
    have he2 : Edge.mk (.clWit j' h) () (.clBranch j' h) ∈ (sat3ImmGraph φ).edges :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨j', mem_finList j', List.mem_map.mpr ⟨h, mem_finList h, rfl⟩⟩)
    exact hunsand (.clWit j' h) trivial
      ⟨⟨mem_sat3Verts _, _, hvb_in_C, Reach.single ⟨_, he1, rfl, rfl⟩⟩,
       ⟨mem_sat3Verts _, _, hvC, Reach.single ⟨_, he2, rfl, rfl⟩⟩⟩

/-- **Theorem 4.10 Complexity (`4n + 8m` 3-SAT `coNP`-Completeness Reduction of `MIXED-SANDWICH-VERIFY`)**:
    For every 3-CNF formula `φ` with `n ≥ 1` variables and `m` clauses, the linear-size mixed graph
    `(sat3Graph hn φ, sat3ImmGraph φ, sat3Witness)` satisfies:
    1. Exact vertex count `|V| = 4n + 8m` (with `|W| = 3m` witnesses);
    2. `I_φ` is a spanning immutable DAG of maximum path length `≤ 2`;
    3. `φ` is satisfiable iff `W` FAILS `MixedSandwich(G_φ, I_φ, W)`;
    4. Equivalently, `φ` is UNSATISFIABLE iff `MixedARCCoverage(G_φ, I_φ, W)` iff `MixedCyclicCoverage(G_φ, I_φ, W)`. -/
theorem theorem_4_10_sat3_mixedSandwich_reduction {n m : Nat} (hn : 0 < n) (φ : Sat3Formula n m) :
    (sat3Graph hn φ).verts.length = 4 * n + 8 * m ∧
    IsSpanningSubgraph (sat3ImmGraph φ) (sat3Graph hn φ) ∧
    IsDAG (sat3ImmGraph φ) ∧
    (Sat3Satisfiable φ ↔ ¬ MixedSandwich (sat3Graph hn φ) (sat3ImmGraph φ) sat3Witness) ∧
    (¬ Sat3Satisfiable φ ↔ MixedARCCoverage (sat3Graph hn φ) (sat3ImmGraph φ) sat3Witness) ∧
    (¬ Sat3Satisfiable φ ↔ MixedCyclicCoverage (sat3Graph hn φ) (sat3ImmGraph φ) sat3Witness) := by
  have hiff : Sat3Satisfiable φ ↔ ¬ MixedSandwich (sat3Graph hn φ) (sat3ImmGraph φ) sat3Witness :=
    ⟨sat3_satisfiable_implies_not_mixedSandwich hn φ, not_mixedSandwich_implies_sat3_satisfiable hn φ⟩
  have hunsat_sand : ¬ Sat3Satisfiable φ ↔ MixedSandwich (sat3Graph hn φ) (sat3ImmGraph φ) sat3Witness := by
    rw [hiff, Classical.not_not]
  have hspan := sat3ImmGraph_spanning hn φ
  have hdag := sat3ImmGraph_isDAG φ
  exact ⟨sat3Graph_verts_card hn φ, hspan, hdag, hiff,
    hunsat_sand.trans (corollary_4_2_dag_sandwich_arc hspan hdag sat3Witness).symm,
    hunsat_sand.trans (corollary_4_2_dag_sandwich_cyclic hspan hdag sat3Witness).symm⟩

end Sat3MixedSandwichReduction

end SSCC
