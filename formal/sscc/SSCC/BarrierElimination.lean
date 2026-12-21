import SSCC.ReferenceCounting
import SSCC.CycleCoverage

/-!
# SSCC.BarrierElimination — Unified Ownership–Reachability Lattice & Static Barrier Elimination

Mechanizes `formal/sscc/SPEC.md` §4 (ADR 0014 §1.2–§1.3, ADR 0015 §5.1–§5.2, and `LowVerifier`
rules R1–R9):
- Height-6 ownership lattice `O_bot` and height-3 reachability lattice `R_bot`, with runtime
  concretization predicates `gammaO` and `gammaR` (§4.1) and lattice-order monotonicity.
- **Lemma 2.4** (`MayNotAlias` soundness for all 4 rules — Guardrail B): subtype-aware
  `NullOrDisjointTypes` (with single-inheritance disjointness theorem), `ReceiverFreshAfterValue`,
  `ValueFreshAfterReceiver`, and `UniqueReceiverDistinctOwner` (explicit Pigeonhole Principle on
  live owning root slots).
- **Theorem 2.3** (Soundness of Static Barrier Elimination for all 4 `AcyclicWitnessReason` rules):
  `LeafVal`, subtype-quantified `DiffScc` (`∀ R' <: T_rx` & `SCC_ID_UNIVERSAL` simulation),
  `FreshDisjoint`, and `UniqueOwnedDisjoint`, proving full `WF` preservation across `StoreCopy`
  and `StoreMove` with `π = .elide`.
- **Machine-Checked Necessity Counterexamples (§4.3 & ADR 0015 §5.1)**:
  1. Guardrail A Counterexample 1: `Borrowed` receiver with runtime `rc == 1` leaks a 2-cycle.
  2. Guardrail A Counterexample 2: hidden `WeakUpgrade` turns a `Fresh` object (`inDeg = 0`) into
     `inDeg = 1`, leaking a 2-cycle unless `WeakDowngrade` demotes to `Shared`.
  3. Guardrail B Counterexample: `Fresh` receiver (`inDeg = 0, rc = 1`) self-store `x.next = x`
     closes a 1-cycle and leaks unless `MayNotAlias` is enforced.
  4. Single-Inheritance Unquantified `DiffScc` Counterexample: `Base { next: Sub? }`, `Sub : Base`
     demonstrating why quantifying over all `R' <: T_rx` is mandatory under one-way `(Base, Sub)` edges.

Kernel-verified using only standard Lean 4 core logic (no holes or extra assumptions).
-/

namespace SSCC

/-! ## 4.1 Ownership & Reachability Lattices and Runtime Concretization (`γ_O × γ_R`) -/

section LatticeAndConcretization

/-- Height-6 static ownership lattice `O_bot` (`SPEC.md` §4.1, ADR 0014 §1.2). -/
inductive OwnershipState where
  | bottom
  | fresh
  | uniqueOwned
  | owned
  | shared
  | immortal
  | borrowed
  | consumed
  deriving DecidableEq, Repr

/-- Lattice order `st1 ⊑ st2` on `O_bot`:
    `bottom ⊑ fresh ⊑ uniqueOwned ⊑ owned ⊑ shared ⊑ borrowed ⊑ consumed`
    and `bottom ⊑ immortal ⊑ shared`. -/
def OwnershipState.le : OwnershipState → OwnershipState → Prop
  | .bottom, _ => True
  | .fresh, .fresh | .fresh, .uniqueOwned | .fresh, .owned
  | .fresh, .shared | .fresh, .borrowed | .fresh, .consumed => True
  | .uniqueOwned, .uniqueOwned | .uniqueOwned, .owned
  | .uniqueOwned, .shared | .uniqueOwned, .borrowed | .uniqueOwned, .consumed => True
  | .owned, .owned | .owned, .shared | .owned, .borrowed | .owned, .consumed => True
  | .immortal, .immortal | .immortal, .shared | .immortal, .borrowed | .immortal, .consumed => True
  | .shared, .shared | .shared, .borrowed | .shared, .consumed => True
  | .borrowed, .borrowed | .borrowed, .consumed => True
  | .consumed, .consumed => True
  | _, _ => False

/-- Height-3 static reachability lattice `R_bot` (`SPEC.md` §4.1, ADR 0014 §1.3). -/
inductive ReachabilityState where
  | bottom
  | leaf
  | diffScc (scc : SccId)
  | mayCycle (scc : SccId)
  deriving DecidableEq, Repr

/-- Runtime concretization predicate `γ_O(v, st, σ)` at a safe-point state `σ` (`SPEC.md` §4.1).
    Null and scalar operands satisfy all usable ownership predicates vacuously (`bottom` and
    `consumed` are uninhabited). Notice `borrowed` imposes ZERO guarantee on `inDeg` or `roots`
    (permitting `rc = 1` with `inDeg = 1, roots = 0`). -/
def gammaO (TG : TypeGraph) (σ : SafeState) (v : Val) : OwnershipState → Prop
  | .bottom => False
  | .fresh =>
      ∀ o, v = Val.ptr o →
        ∃ r, σ.heap o = some r ∧ r.immortal = false ∧ r.rc = 1 ∧
          inDeg (σ.G_heap TG) o = 0 ∧ σ.roots o = 1 ∧ r.hasWeak = false
  | .uniqueOwned =>
      ∀ o, v = Val.ptr o →
        ∃ r, σ.heap o = some r ∧ r.immortal = false ∧ r.rc = 1 ∧
          inDeg (σ.G_heap TG) o = 0 ∧ σ.roots o = 1 ∧ r.hasWeak = false
  | .owned =>
      ∀ o, v = Val.ptr o →
        ∃ r, σ.heap o = some r ∧ r.immortal = false ∧
          inDeg (σ.G_heap TG) o = 0 ∧ σ.roots o ≥ 1 ∧ r.hasWeak = false
  | .shared =>
      ∀ o, v = Val.ptr o →
        ∃ r, σ.heap o = some r ∧ r.rc ≥ 1
  | .immortal =>
      ∀ o, v = Val.ptr o →
        ∃ r, σ.heap o = some r ∧ r.immortal = true ∧
          TG.isLeaf r.ty = true ∧ TG.strongSlots r.ty = []
  | .borrowed =>
      ∀ o, v = Val.ptr o → o ∈ σ.liveIds
  | .consumed => False

/-- Runtime concretization predicate `γ_R(v, rs, σ)` at a safe-point state `σ` (`SPEC.md` §4.1). -/
def gammaR (TG : TypeGraph) (σ : SafeState) (v : Val) : ReachabilityState → Prop
  | .bottom => False
  | .leaf =>
      ∀ o, v = Val.ptr o →
        ∃ r, σ.heap o = some r ∧ (TG.isLeaf r.ty = true ∨ r.immortal = true)
  | .diffScc id =>
      ∀ o, v = Val.ptr o →
        ∃ r, σ.heap o = some r ∧ TG.isPrimLeaf r.ty = false ∧
          TG.sccId (TG.alpha r.ty) = id ∧ TG.isCyclicScc id = false
  | .mayCycle id =>
      ∀ o, v = Val.ptr o →
        ∃ r, σ.heap o = some r ∧
          (id = SCC_ID_UNIVERSAL ∨
            (TG.isPrimLeaf r.ty = false ∧ TG.sccId (TG.alpha r.ty) = id ∧
             TG.isCyclicScc id = true))

/-- Monotonicity of `γ_O` along usable states `st1 ⊑ st2` (`st2 ≠ consumed`) under `WF TG σ`. -/
theorem gammaO_mono {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ) {v : Val}
    {st1 st2 : OwnershipState} (hle : st1.le st2) (husable : st2 ≠ .consumed)
    (h1 : gammaO TG σ v st1) : gammaO TG σ v st2 := by
  cases st1 <;> cases st2 <;> simp only [OwnershipState.le] at hle
  all_goals first
    | exact False.elim hle
    | exact False.elim h1
    | exact False.elim (husable rfl)
    | exact h1
    | (intro o ho
       obtain ⟨r, hr, hrest⟩ := h1 o ho
       first
         | exact ⟨r, hr, hrest.1, hrest.2.2.1, by omega, hrest.2.2.2.2⟩
         | exact ⟨r, hr, hwf.i2_live_pos o r hr⟩
         | exact (σ.heap_dom o).mp (by simp [hr]))

/-- Any object satisfying `gammaO _ _ (Val.ptr u) .fresh` or `.uniqueOwned` has zero heap
    in-degree (`inDeg (G_heap σ) u = 0`) and `rc = 1, roots = 1, hasWeak = false`. -/
theorem gammaO_unique_inDeg_zero {TG : TypeGraph} {σ : SafeState} {u : ObjId}
    {st : OwnershipState} (hst : st = .fresh ∨ st = .uniqueOwned)
    (h : gammaO TG σ (Val.ptr u) st) :
    ∃ r, σ.heap u = some r ∧ r.immortal = false ∧ r.rc = 1 ∧
      inDeg (σ.G_heap TG) u = 0 ∧ σ.roots u = 1 ∧ r.hasWeak = false := by
  rcases hst with rfl | rfl <;> exact h u rfl

/-! ### 4.1.1 Ownership Lattice `join`, Order Laws, Height-6 Loop Fixpoint, and
    Clean Separation of Value Concretization (`gammaO_val`) vs. Linear-Use Admissibility -/

/-- Height rank of each element of `O_bot` (bounded above by `6`). -/
def OwnershipState.rank : OwnershipState → Nat
  | .bottom => 0
  | .fresh => 1
  | .immortal => 1
  | .uniqueOwned => 2
  | .owned => 3
  | .shared => 4
  | .borrowed => 5
  | .consumed => 6

/-- Exact least upper bound (`join`, `⊔`) on the height-6 ownership lattice `O_bot`.
    Note `immortal ⊔ fresh = immortal ⊔ uniqueOwned = immortal ⊔ owned = shared`, while all
    elements along the main chain `bottom ⊑ fresh ⊑ uniqueOwned ⊑ owned ⊑ shared ⊑ borrowed ⊑ consumed`
    join to the higher element. -/
def OwnershipState.join : OwnershipState → OwnershipState → OwnershipState
  | .bottom, b => b
  | a, .bottom => a
  | .consumed, _ => .consumed
  | _, .consumed => .consumed
  | .borrowed, _ => .borrowed
  | _, .borrowed => .borrowed
  | .shared, _ => .shared
  | _, .shared => .shared
  | .immortal, .immortal => .immortal
  | .immortal, _ => .shared
  | _, .immortal => .shared
  | .owned, _ => .owned
  | _, .owned => .owned
  | .uniqueOwned, _ => .uniqueOwned
  | _, .uniqueOwned => .uniqueOwned
  | .fresh, .fresh => .fresh

theorem OwnershipState.le_refl (a : OwnershipState) : a.le a := by
  cases a <;> trivial

theorem OwnershipState.le_antisymm {a b : OwnershipState} (h1 : a.le b) (h2 : b.le a) : a = b := by
  cases a <;> cases b <;> simp only [OwnershipState.le] at h1 h2 <;> first | rfl | exact False.elim h1 | exact False.elim h2

theorem OwnershipState.le_trans {a b c : OwnershipState} (h1 : a.le b) (h2 : b.le c) : a.le c := by
  cases a <;> cases b <;> cases c <;> simp only [OwnershipState.le] at h1 h2 ⊢ <;>
    first | trivial | exact False.elim h1 | exact False.elim h2

theorem OwnershipState.le_join_left (a b : OwnershipState) : a.le (a.join b) := by
  cases a <;> cases b <;> trivial

theorem OwnershipState.le_join_right (a b : OwnershipState) : b.le (a.join b) := by
  cases a <;> cases b <;> trivial

theorem OwnershipState.join_le {a b c : OwnershipState} (ha : a.le c) (hb : b.le c) :
    (a.join b).le c := by
  cases a <;> cases b <;> cases c <;> simp only [OwnershipState.le, OwnershipState.join] at ha hb ⊢ <;>
    first | trivial | exact False.elim ha | exact False.elim hb

theorem OwnershipState.join_comm (a b : OwnershipState) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem OwnershipState.join_assoc (a b c : OwnershipState) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem OwnershipState.join_idem (a : OwnershipState) : a.join a = a := by
  cases a <;> rfl

theorem OwnershipState.rank_le_six (a : OwnershipState) : a.rank ≤ 6 := by
  cases a <;> decide

theorem OwnershipState.rank_le_of_le {a b : OwnershipState} (h : a.le b) : a.rank ≤ b.rank := by
  cases a <;> cases b <;> simp only [OwnershipState.le] at h <;> first | decide | exact False.elim h

theorem OwnershipState.rank_lt_of_le_ne {a b : OwnershipState} (h : a.le b) (hne : a ≠ b) :
    a.rank < b.rank := by
  cases a <;> cases b <;> simp only [OwnershipState.le] at h <;>
    first | exact absurd rfl hne | decide | exact False.elim h

/-- Abstract ownership environment mapping `n` SSA registers to `OwnershipState`. -/
abbrev OwnershipEnv (n : Nat) := Fin n → OwnershipState

def OwnershipEnv.bot (n : Nat) : OwnershipEnv n := fun _ => .bottom

def OwnershipEnv.le {n : Nat} (e₁ e₂ : OwnershipEnv n) : Prop :=
  ∀ i : Fin n, (e₁ i).le (e₂ i)

def OwnershipEnv.join {n : Nat} (e₁ e₂ : OwnershipEnv n) : OwnershipEnv n :=
  fun i => (e₁ i).join (e₂ i)

def OwnershipEnv.sumFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun i => f i.succ)

/-- Sum of lattice heights across all `n` registers (`≤ 6 * n`). -/
def OwnershipEnv.totalRank {n : Nat} (e : OwnershipEnv n) : Nat :=
  OwnershipEnv.sumFin (fun i => (e i).rank)

private theorem sumFin_le : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → OwnershipEnv.sumFin f ≤ OwnershipEnv.sumFin g
  | 0, _, _, _ => Nat.le_refl 0
  | _ + 1, _, _, h =>
    Nat.add_le_add (h ⟨0, Nat.zero_lt_succ _⟩) (sumFin_le (fun i => h i.succ))

private theorem sumFin_lt_of_le_of_lt : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → (∃ i, f i < g i) → OwnershipEnv.sumFin f < OwnershipEnv.sumFin g
  | 0, _, _, _, ⟨i, _⟩ => Fin.elim0 i
  | _ + 1, f, g, hle, ⟨i, hilt⟩ => by
    refine Fin.cases ?_ ?_ i hilt
    · intro h0
      have h0' : f ⟨0, Nat.zero_lt_succ _⟩ < g ⟨0, Nat.zero_lt_succ _⟩ := h0
      have hrest := sumFin_le (f := fun j => f j.succ) (g := fun j => g j.succ) (fun j => hle j.succ)
      change f ⟨0, _⟩ + OwnershipEnv.sumFin (fun j => f j.succ) < g ⟨0, _⟩ + OwnershipEnv.sumFin (fun j => g j.succ)
      omega
    · intro j hj
      have h0 := hle ⟨0, Nat.zero_lt_succ _⟩
      have hrest := sumFin_lt_of_le_of_lt (f := fun k => f k.succ) (g := fun k => g k.succ)
        (fun k => hle k.succ) ⟨j, hj⟩
      change f ⟨0, _⟩ + OwnershipEnv.sumFin (fun k => f k.succ) < g ⟨0, _⟩ + OwnershipEnv.sumFin (fun k => g k.succ)
      omega

private theorem sumFin_le_mul : ∀ {n : Nat} {f : Fin n → Nat} {c : Nat},
    (∀ i, f i ≤ c) → OwnershipEnv.sumFin f ≤ c * n
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, c, h => by
    have h0 := h ⟨0, Nat.zero_lt_succ n⟩
    have hr := sumFin_le_mul (f := fun i : Fin n => f i.succ) (c := c) (fun i => h i.succ)
    change f ⟨0, _⟩ + OwnershipEnv.sumFin (fun i : Fin n => f i.succ) ≤ c * (n + 1)
    rw [Nat.mul_succ]
    omega

theorem OwnershipEnv.totalRank_le {n : Nat} (e : OwnershipEnv n) : e.totalRank ≤ 6 * n :=
  sumFin_le_mul (fun i => (e i).rank_le_six)

theorem OwnershipEnv.totalRank_lt_of_le_ne {n : Nat} {e₁ e₂ : OwnershipEnv n}
    (hle : OwnershipEnv.le e₁ e₂) (hne : e₁ ≠ e₂) : e₁.totalRank < e₂.totalRank := by
  have hex : ∃ i : Fin n, e₁ i ≠ e₂ i :=
    Classical.byContradiction fun hno => hne (funext fun i =>
      Classical.byContradiction fun hne_i => hno ⟨i, hne_i⟩)
  obtain ⟨i, hi⟩ := hex
  exact sumFin_lt_of_le_of_lt
    (fun j => OwnershipState.rank_le_of_le (hle j))
    ⟨i, OwnershipState.rank_lt_of_le_ne (hle i) hi⟩

/-- Kleene iteration for loop fixpoint computation on `OwnershipEnv n`. -/
def ownershipIter {n : Nat} (F : OwnershipEnv n → OwnershipEnv n) : Nat → OwnershipEnv n → OwnershipEnv n
  | 0, e => e
  | k + 1, e => F (ownershipIter F k e)

/-- Canonical least-fixpoint operator for finite-register ownership dataflow loops
    (guaranteed to converge in at most `6 * n` iterations). -/
def ownershipLoopFixpoint {n : Nat} (F : OwnershipEnv n → OwnershipEnv n) : OwnershipEnv n :=
  ownershipIter F (6 * n) (OwnershipEnv.bot n)

theorem ownershipIter_ascending {n : Nat} {F : OwnershipEnv n → OwnershipEnv n}
    (hmono : ∀ e₁ e₂, OwnershipEnv.le e₁ e₂ → OwnershipEnv.le (F e₁) (F e₂)) :
    ∀ k, OwnershipEnv.le (ownershipIter F k (OwnershipEnv.bot n))
                         (ownershipIter F (k + 1) (OwnershipEnv.bot n))
  | 0 => fun _ => trivial
  | k + 1 => hmono _ _ (ownershipIter_ascending hmono k)

theorem ownershipIter_stable_of_eq {n : Nat} {F : OwnershipEnv n → OwnershipEnv n}
    {k : Nat} (heq : ownershipIter F k (OwnershipEnv.bot n) = ownershipIter F (k + 1) (OwnershipEnv.bot n)) :
    ∀ d, ownershipIter F (k + d) (OwnershipEnv.bot n) = ownershipIter F k (OwnershipEnv.bot n)
  | 0 => rfl
  | d + 1 => by
    change F (ownershipIter F (k + d) (OwnershipEnv.bot n)) = ownershipIter F k (OwnershipEnv.bot n)
    rw [ownershipIter_stable_of_eq heq d]
    exact heq.symm

private theorem ownershipIter_rank_ge_of_strict {n : Nat} {F : OwnershipEnv n → OwnershipEnv n}
    (hmono : ∀ e₁ e₂, OwnershipEnv.le e₁ e₂ → OwnershipEnv.le (F e₁) (F e₂)) :
    ∀ k, (∀ j < k, ownershipIter F j (OwnershipEnv.bot n) ≠ ownershipIter F (j + 1) (OwnershipEnv.bot n)) →
      k ≤ (ownershipIter F k (OwnershipEnv.bot n)).totalRank
  | 0, _ => Nat.zero_le _
  | k + 1, hstrict => by
    have hprev := ownershipIter_rank_ge_of_strict hmono k (fun j hj => hstrict j (Nat.lt_succ_of_lt hj))
    have hlt := OwnershipEnv.totalRank_lt_of_le_ne (ownershipIter_ascending hmono k) (hstrict k (Nat.lt_succ_self k))
    omega

/-- **Ownership Loop-Fixpoint Convergence & Least-Fixpoint Soundness**:
    For every monotone dataflow transfer `F : OwnershipEnv n → OwnershipEnv n` over `O_bot^n`
    (combining transfer rules with `OwnershipEnv.join` at loop headers), Kleene iteration from
    `OwnershipEnv.bot n` stabilizes to the exact least fixpoint in at most `6 * n` steps. -/
theorem ownership_loop_fixpoint_sound {n : Nat} {F : OwnershipEnv n → OwnershipEnv n}
    (hmono : ∀ e₁ e₂, OwnershipEnv.le e₁ e₂ → OwnershipEnv.le (F e₁) (F e₂)) :
    F (ownershipLoopFixpoint F) = ownershipLoopFixpoint F ∧
    ∀ x : OwnershipEnv n, OwnershipEnv.le (F x) x → OwnershipEnv.le (ownershipLoopFixpoint F) x := by
  have hex_eq : ∃ j ≤ 6 * n,
      ownershipIter F j (OwnershipEnv.bot n) = ownershipIter F (j + 1) (OwnershipEnv.bot n) := by
    refine Classical.byContradiction fun hno => ?_
    have hstrict : ∀ j < 6 * n + 1,
        ownershipIter F j (OwnershipEnv.bot n) ≠ ownershipIter F (j + 1) (OwnershipEnv.bot n) :=
      fun j hj heq => hno ⟨j, Nat.le_of_lt_succ hj, heq⟩
    have hge := ownershipIter_rank_ge_of_strict hmono (6 * n + 1) hstrict
    have hle := OwnershipEnv.totalRank_le (ownershipIter F (6 * n + 1) (OwnershipEnv.bot n))
    omega
  obtain ⟨j, hj_le, hj_eq⟩ := hex_eq
  have hfix : F (ownershipLoopFixpoint F) = ownershipLoopFixpoint F := by
    have h1 := ownershipIter_stable_of_eq hj_eq (6 * n - j)
    have h2 := ownershipIter_stable_of_eq hj_eq (6 * n - j + 1)
    have heq1 : j + (6 * n - j) = 6 * n := by omega
    have heq2 : j + (6 * n - j + 1) = 6 * n + 1 := by omega
    rw [heq1] at h1
    rw [heq2] at h2
    exact h2.trans h1.symm
  have hleast : ∀ x : OwnershipEnv n, OwnershipEnv.le (F x) x →
      ∀ k, OwnershipEnv.le (ownershipIter F k (OwnershipEnv.bot n)) x := by
    intro x hpost k
    induction k with
    | zero => exact fun _ => trivial
    | succ k ih =>
      intro i
      exact OwnershipState.le_trans (hmono _ _ ih i) (hpost i)
  exact ⟨hfix, fun x hpost => hleast x hpost (6 * n)⟩

/-- **Monotone Value Concretization `gammaO_val`** (cleanly separated from linear-use admissibility):
    Maps every `OwnershipState` — INCLUDING `.consumed` as the unconstrained top (`True`) — to its
    runtime heap-invariant predicate, making `gammaO_val` unconditionally monotone over all of `O_bot`:
    - `bottom`: uninhabited (`False`);
    - `fresh` / `uniqueOwned`: ARC object with `rc = 1, inDeg = 0, roots = 1, hasWeak = false`;
    - `owned`: ARC object with `inDeg = 0, roots ≥ 1, hasWeak = false`;
    - `shared`: live heap object with `rc ≥ 1` (arbitrary `inDeg`, `roots`, `hasWeak`);
    - `immortal`: static immortal leaf literal with zero strong slots;
    - `borrowed`: live heap object `o ∈ σ.liveIds` (no constraint on `inDeg` or `roots`);
    - `consumed`: `True` (all heap/ownership guarantees lost after linear consumption). -/
def gammaO_val (TG : TypeGraph) (σ : SafeState) (v : Val) : OwnershipState → Prop
  | .bottom => False
  | .fresh =>
      ∀ o, v = Val.ptr o →
        ∃ r, σ.heap o = some r ∧ r.immortal = false ∧ r.rc = 1 ∧
          inDeg (σ.G_heap TG) o = 0 ∧ σ.roots o = 1 ∧ r.hasWeak = false
  | .uniqueOwned =>
      ∀ o, v = Val.ptr o →
        ∃ r, σ.heap o = some r ∧ r.immortal = false ∧ r.rc = 1 ∧
          inDeg (σ.G_heap TG) o = 0 ∧ σ.roots o = 1 ∧ r.hasWeak = false
  | .owned =>
      ∀ o, v = Val.ptr o →
        ∃ r, σ.heap o = some r ∧ r.immortal = false ∧
          inDeg (σ.G_heap TG) o = 0 ∧ σ.roots o ≥ 1 ∧ r.hasWeak = false
  | .shared =>
      ∀ o, v = Val.ptr o →
        ∃ r, σ.heap o = some r ∧ r.rc ≥ 1
  | .immortal =>
      ∀ o, v = Val.ptr o →
        ∃ r, σ.heap o = some r ∧ r.immortal = true ∧
          TG.isLeaf r.ty = true ∧ TG.strongSlots r.ty = []
  | .borrowed =>
      ∀ o, v = Val.ptr o → o ∈ σ.liveIds
  | .consumed => True

/-- **Unconditional Monotonicity of `gammaO_val`** across the ENTIRE ownership lattice `O_bot`
    (including `Borrowed ⊑ Consumed` without side conditions). -/
theorem gammaO_val_mono {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ) {v : Val}
    {st1 st2 : OwnershipState} (hle : st1.le st2) (h1 : gammaO_val TG σ v st1) :
    gammaO_val TG σ v st2 := by
  cases st1 <;> cases st2 <;> simp only [OwnershipState.le] at hle
  all_goals first
    | exact False.elim hle
    | exact False.elim h1
    | trivial
    | exact h1
    | (intro o ho
       obtain ⟨r, hr, hrest⟩ := h1 o ho
       first
         | exact ⟨r, hr, hrest.1, hrest.2.2.1, by omega, hrest.2.2.2.2⟩
         | exact ⟨r, hr, hwf.i2_live_pos o r hr⟩
         | exact (σ.heap_dom o).mp (by simp [hr]))

/-- `gammaO_val` agrees identically with `gammaO` on all non-`consumed` states. -/
theorem gammaO_val_iff_gammaO_of_ne_consumed {TG : TypeGraph} {σ : SafeState} {v : Val}
    {st : OwnershipState} (hne : st ≠ .consumed) :
    gammaO_val TG σ v st ↔ gammaO TG σ v st := by
  cases st with
  | consumed => exact absurd rfl hne
  | bottom | fresh | uniqueOwned | owned | shared | immortal | borrowed => exact Iff.rfl

/-- Join soundness for `gammaO_val`: merging two control-flow paths preserves value concretization. -/
theorem gammaO_val_join_sound {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ) {v : Val}
    {st1 st2 : OwnershipState} (h : gammaO_val TG σ v st1 ∨ gammaO_val TG σ v st2) :
    gammaO_val TG σ v (st1.join st2) :=
  h.elim
    (fun h1 => gammaO_val_mono hwf (OwnershipState.le_join_left st1 st2) h1)
    (fun h2 => gammaO_val_mono hwf (OwnershipState.le_join_right st1 st2) h2)

/-- **Separate Linear-Use Admissibility Judgment (`LinearUseAdmissible`)**:
    Cleanly orthogonal to the lattice value concretization `gammaO_val`. Governs whether an SSA
    operand `v` in ownership state `st` may legally be read/used at safe point `σ`:
    - `consumed`: **unconditionally prohibited** (`False`), resolving the `Borrowed ⊑ Consumed` tension;
    - `borrowed`: **explicitly requires a live anchor** `hasLiveAnchor` (e.g., R8c dominating owning
      path `SafeState.Reach_heap TG σ o`) in addition to liveness `o ∈ σ.liveIds`;
    - `fresh` / `uniqueOwned` / `owned`: self-anchored by a live owning root (`σ.roots o ≥ 1`);
    - `shared`: live heap object with `rc ≥ 1`;
    - `immortal`: live immortal literal (`r.immortal = true`). -/
def LinearUseAdmissible (_TG : TypeGraph) (σ : SafeState) (v : Val)
    (st : OwnershipState) (hasLiveAnchor : Prop) : Prop :=
  match st with
  | .bottom => False
  | .fresh | .uniqueOwned | .owned => ∀ o, v = Val.ptr o → σ.roots o ≥ 1
  | .shared => ∀ o, v = Val.ptr o → ∃ r, σ.heap o = some r ∧ r.rc ≥ 1
  | .immortal => ∀ o, v = Val.ptr o → ∃ r, σ.heap o = some r ∧ r.immortal = true
  | .borrowed => hasLiveAnchor ∧ (∀ o, v = Val.ptr o → o ∈ σ.liveIds)
  | .consumed => False

theorem linearUseAdmissible_consumed_prohibited {TG : TypeGraph} {σ : SafeState} {v : Val}
    {hasLiveAnchor : Prop} :
    ¬ LinearUseAdmissible TG σ v .consumed hasLiveAnchor :=
  id

theorem linearUseAdmissible_borrowed_requires_anchor {TG : TypeGraph} {σ : SafeState} {v : Val}
    {hasLiveAnchor : Prop} :
    LinearUseAdmissible TG σ v .borrowed hasLiveAnchor ↔
      hasLiveAnchor ∧ (∀ o, v = Val.ptr o → o ∈ σ.liveIds) :=
  Iff.rfl

/-- Every owning/shared/immortal state satisfying `gammaO_val` is directly linear-use admissible
    without an external anchor; `borrowed` additionally requires `hasLiveAnchor`; `consumed` is
    never admissible. -/
theorem gammaO_val_implies_admissible_nonBorrowed {TG : TypeGraph} {σ : SafeState} {v : Val}
    {st : OwnershipState}
    (hne_b : st ≠ .borrowed) (hne_c : st ≠ .consumed)
    (hval : gammaO_val TG σ v st) :
    LinearUseAdmissible TG σ v st True := by
  cases st with
  | bottom => exact False.elim hval
  | fresh =>
    intro o ho
    obtain ⟨_, _, _, _, _, hroot, _⟩ := hval o ho
    omega
  | uniqueOwned =>
    intro o ho
    obtain ⟨_, _, _, _, _, hroot, _⟩ := hval o ho
    omega
  | owned =>
    intro o ho
    obtain ⟨_, _, _, _, hroot, _⟩ := hval o ho
    exact hroot
  | shared => exact hval
  | immortal =>
    intro o ho
    obtain ⟨r, hr, himm, _, _⟩ := hval o ho
    exact ⟨r, hr, himm⟩
  | borrowed => exact absurd rfl hne_b
  | consumed => exact absurd rfl hne_c

end LatticeAndConcretization

/-! ## 4.2 Lemma 2.4 — Soundness of All Four `MayNotAlias` Proof Rules (Guardrail B) -/

section MayNotAlias

/-- Subtype-aware closed-world disjointness of static types `T_u` and `T_v`:
    no concrete runtime type `r` can simultaneously be a subtype of both `T_u` and `T_v`. -/
def StaticTypesDisjoint (TG : TypeGraph) (T_u T_v : TypeId) : Prop :=
  ∀ r_u r_v, TG.IsSubtype r_u T_u → TG.IsSubtype r_v T_v → r_u ≠ r_v

/-- Single-inheritance class hierarchy theorem (ADR 0015 §2): because `TypeGraph.superClass` is a
    optional parent map (`Option TypeId`), any concrete class `x` subtyping both `A` and `B` forces
    `A <: B` or `B <: A` unconditionally! -/
theorem TypeGraph.single_inheritance_closed (TG : TypeGraph) :
    ∀ x a b, TG.IsSubtype x a → TG.IsSubtype x b → TG.IsSubtype a b ∨ TG.IsSubtype b a := by
  intro x a b hxa hxb
  induction hxa with
  | refl => exact Or.inl hxb
  | step hsup _ ih =>
    cases hxb with
    | refl => exact Or.inr (TypeGraph.IsSubtype.step hsup ‹_›)
    | step hsup' hmid' =>
      rw [hsup] at hsup'; cases hsup'
      exact ih hmid'

/-- **Single-Inheritance Nominal Class Disjointness Characterization (ADR 0015 §5.2)**:
    For every `TypeGraph`, two nominal classes `A` and `B` have disjoint runtime concrete instance
    sets (`StaticTypesDisjoint TG A B`) iff `¬ (A <: B) ∧ ¬ (B <: A)`
    (matching `!classes_may_overlap(A, B, layouts)` in `low.rs:7225-7247`). -/
theorem single_inheritance_disjoint_iff (TG : TypeGraph) (A B : TypeId) :
    StaticTypesDisjoint TG A B ↔ ¬ TG.IsSubtype A B ∧ ¬ TG.IsSubtype B A := by
  constructor
  · intro hdisj
    refine ⟨fun hAB => hdisj A A (TypeGraph.IsSubtype.refl A) hAB rfl,
            fun hBA => hdisj B B hBA (TypeGraph.IsSubtype.refl B) rfl⟩
  · rintro ⟨hnAB, hnBA⟩ r_u r_v hru hrv heq
    subst heq
    rcases TG.single_inheritance_closed r_u A B hru hrv with hAB | hBA
    · exact hnAB hAB
    · exact hnBA hBA

/-- **Formal Pigeonhole Lemma on a List of Live Root Slots**:
    If `slots` contains two distinct positions `i ≠ j` holding the same object ID `o`,
    then `slots.count o ≥ 2`. -/
theorem list_count_ge_two_of_two_distinct_indices {α : Type} [DecidableEq α]
    {xs : List α} {i j : Nat} {a : α}
    (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j)
    (hxi : xs[i] = a) (hxj : xs[j] = a) :
    xs.count a ≥ 2 := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons x t ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        simp only [List.getElem_cons_zero] at hxi
        simp only [List.getElem_cons_succ] at hxj
        have hj' : j' < t.length := by simp at hj; omega
        have hmem : a ∈ t := hxj ▸ List.getElem_mem hj'
        have hpos : 0 < t.count a := List.count_pos_iff.mpr hmem
        simp only [hxi, List.count_cons_self]
        omega
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hxj
        simp only [List.getElem_cons_succ] at hxi
        have hi' : i' < t.length := by simp at hi; omega
        have hmem : a ∈ t := hxi ▸ List.getElem_mem hi'
        have hpos : 0 < t.count a := List.count_pos_iff.mpr hmem
        simp only [hxj, List.count_cons_self]
        omega
      | succ j' =>
        simp only [List.getElem_cons_succ] at hxi hxj
        have hi' : i' < t.length := by simp at hi; omega
        have hj' : j' < t.length := by simp at hj; omega
        have hsub : t.count a ≥ 2 := ih hi' hj' (fun h => hne (congrArg Nat.succ h)) hxi hxj
        have hle : t.count a ≤ (x :: t).count a := by
          rw [List.count_cons]
          by_cases h : (x == a) = true <;> simp [h]
        omega

/-- Explicit witness that two runtime objects `u` and `v` are held by two distinct live owning
    root slots in `σ` (modeling distinct non-`Copy`-aliased owning SSA handles in `R(σ)`). -/
def DistinctOwningRootSlots (σ : SafeState) (u v : ObjId) : Prop :=
  ∃ (rootSlots : List ObjId) (iu iv : Nat) (hiu : iu < rootSlots.length) (hiv : iv < rootSlots.length),
    (∀ o, σ.roots o = rootSlots.count o) ∧ iu ≠ iv ∧ rootSlots[iu] = u ∧ rootSlots[iv] = v

/-- All four static `MayNotAliasReason` proof rules verified by `LowVerifier` R7 (`SPEC.md` §4.2). -/
inductive MayNotAliasEvidence (TG : TypeGraph) (σ : SafeState) (u : ObjId) (y : Val) : Prop where
  /-- Rule 1 (`NullOrDisjointTypes`, subtype-aware): `y` is null/scalar, OR `u` and `y` have
      closed static types `T_u, T_y` whose concrete subtype sets are disjoint. -/
  | nullOrDisjointTypes :
      (y = Val.null ∨ y = Val.scalar ∨
        ∃ T_u T_y ru, σ.heap u = some ru ∧ TG.IsSubtype ru.ty T_u ∧
          (∀ v, y = Val.ptr v → ∃ rv, σ.heap v = some rv ∧ TG.IsSubtype rv.ty T_y) ∧
          StaticTypesDisjoint TG T_u T_y) →
      MayNotAliasEvidence TG σ u y
  /-- Rule 2 (`ReceiverFreshAfterValue`): `u` was freshly allocated at a dominating site after
      a prior state `σ_prev` in which every non-null address of `y` was already live (`u ∉ V(σ_prev)`). -/
  | receiverFreshAfterValue :
      (∃ σ_prev : SafeState, u ∉ σ_prev.liveIds ∧ ∀ v, y = Val.ptr v → v ∈ σ_prev.liveIds) →
      MayNotAliasEvidence TG σ u y
  /-- Rule 3 (`ValueFreshAfterReceiver`): symmetric to Rule 2 with `y` freshly allocated strictly
      after `u`'s definition (`u ∈ V(σ_prev)` while `v ∉ V(σ_prev)`). -/
  | valueFreshAfterReceiver :
      (∃ σ_prev : SafeState, u ∈ σ_prev.liveIds ∧ ∀ v, y = Val.ptr v → v ∉ σ_prev.liveIds) →
      MayNotAliasEvidence TG σ u y
  /-- Rule 4 (`UniqueReceiverDistinctOwner`): `u` is `UniqueOwned` (or `Fresh`: `rc = 1, inDeg = 0,
      roots = 1, hasWeak = false`) and `y` is a distinct live owning root handle (Pigeonhole). -/
  | uniqueReceiverDistinctOwner :
      gammaO TG σ (Val.ptr u) .uniqueOwned →
      (∀ v, y = Val.ptr v → DistinctOwningRootSlots σ u v) →
      MayNotAliasEvidence TG σ u y

/-- **Lemma 2.4 (Soundness of the Four `MayNotAlias` Proof Rules — Guardrail B)** (`SPEC.md` §4.2):
    In any well-formed state `σ`, every `MayNotAliasEvidence TG σ u y` rule guarantees `u ≠ v`
    whenever `y = Val.ptr v`. -/
theorem lemma_2_4_mayNotAlias {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {u : ObjId} {y : Val} (hna : MayNotAliasEvidence TG σ u y) :
    ∀ v, y = Val.ptr v → u ≠ v := by
  intro v hy heq
  subst heq
  cases hna with
  | nullOrDisjointTypes h =>
    rcases h with hnull | hscal | ⟨T_u, T_y, ru, hru, hsub_u, hv_ty, hdisj⟩
    · rw [hy] at hnull; cases hnull
    · rw [hy] at hscal; cases hscal
    · obtain ⟨rv, hrv, hsub_v⟩ := hv_ty u hy
      rw [hru] at hrv; cases hrv
      exact hdisj ru.ty ru.ty hsub_u hsub_v rfl
  | receiverFreshAfterValue h =>
    obtain ⟨σ_prev, hu_fresh, hy_old⟩ := h
    exact hu_fresh (hy_old u hy)
  | valueFreshAfterReceiver h =>
    obtain ⟨σ_prev, hu_old, hy_fresh⟩ := h
    exact hy_fresh u hy hu_old
  | uniqueReceiverDistinctOwner huniq hslots =>
    obtain ⟨ru, hru, himm, hrc1, _, _, _⟩ := huniq u rfl
    obtain ⟨slots, iu, iv, hiu, hiv, hmatch, hne, hatu, hatv⟩ := hslots u hy
    have hcnt_ge2 : slots.count u ≥ 2 :=
      list_count_ge_two_of_two_distinct_indices hiu hiv hne hatu hatv
    have hroots_ge2 : σ.roots u ≥ 2 := by rw [hmatch u]; exact hcnt_ge2
    have hacc := hwf.i1_arc_accounting u ru hru himm
    omega

end MayNotAlias

/-! ## 4.3 Theorem 2.3 — Soundness of Static Barrier Elimination (All 4 Rules) -/

section BarrierEliminationSoundness

/-- All four static `AcyclicWitnessReason` rules verified by `LowVerifier` R2–R7 (`SPEC.md` §4.2). -/
inductive AcyclicWitnessEvidence (TG : TypeGraph) (σ : SafeState) (u : ObjId) (s : SlotId) (y : Val) : Prop where
  /-- Rule 1 (`LeafVal`, R3): `y` is null/scalar, leaf-typed, or immortal. -/
  | leafVal :
      gammaR TG σ y .leaf →
      AcyclicWitnessEvidence TG σ u s y
  /-- Rule 2 (`DiffScc`, subtype-quantified — ADR 0015 §5.1, R2):
      For static receiver type `T_rx` and static value type `T_val` (non-primitive-leaf and
      outside `SCC_ID_UNIVERSAL`), every concrete subtype `R' <: T_rx` has `sccId R' ≠ 0` and
      cannot share a cyclic SCC of `G_T` with `T_val`. -/
  | diffScc :
      ∀ (T_rx T_val : TypeId) (ru : ObjRecord),
        σ.heap u = some ru →
        TG.IsSubtype ru.ty T_rx →
        TG.isPrimLeaf T_val = false →
        TG.sccId (TG.alpha T_val) ≠ SCC_ID_UNIVERSAL →
        (∀ v, y = Val.ptr v →
          ∃ rv, σ.heap v = some rv ∧ TG.IsSubtype rv.ty T_val ∧
            (TG.isPrimLeaf ru.ty = false → ReachPlus TG.graph (TG.alpha ru.ty) (TG.alpha T_val))) →
        (∀ R', TG.IsSubtype R' T_rx → TG.isPrimLeaf R' = false →
          TG.sccId (TG.alpha R') ≠ SCC_ID_UNIVERSAL ∧
          ¬ (TG.isCyclicScc (TG.sccId (TG.alpha R')) = true ∧
             TG.isCyclicScc (TG.sccId (TG.alpha T_val)) = true ∧
             TG.sccId (TG.alpha R') = TG.sccId (TG.alpha T_val))) →
        AcyclicWitnessEvidence TG σ u s y
  /-- Rule 3 (`FreshDisjoint`, R4 + R7): receiver `u` satisfies `Fresh` (`inDeg = 0`) and
      `MayNotAlias(u, y)` holds. -/
  | freshDisjoint :
      gammaO TG σ (Val.ptr u) .fresh →
      MayNotAliasEvidence TG σ u y →
      AcyclicWitnessEvidence TG σ u s y
  /-- Rule 4 (`UniqueOwnedDisjoint`, R5 + R7): receiver `u` satisfies `UniqueOwned` (`inDeg = 0`)
      and `MayNotAlias(u, y)` holds. -/
  | uniqueOwnedDisjoint :
      gammaO TG σ (Val.ptr u) .uniqueOwned →
      MayNotAliasEvidence TG σ u y →
      AcyclicWitnessEvidence TG σ u s y

/-- Direct subtype-quantified `DiffScc` helper matching `hdiff` over non-primitive-leaf subtypes `R'`. -/
private theorem diffScc_falsifies_C1_nonPrimLeaf {TG : TypeGraph}
    {ty_u ty_y T_recv T_val : TypeId}
    (hsub_u : TG.IsSubtype ty_u T_recv)
    (hsub_y : TG.IsSubtype ty_y T_val)
    (hnp_u : TG.isPrimLeaf ty_u = false)
    (hnp_y : TG.isPrimLeaf ty_y = false)
    (hnp_val : TG.isPrimLeaf T_val = false)
    (hfield_reach : ReachPlus TG.graph (TG.alpha ty_u) (TG.alpha T_val))
    (hdiff : ∀ R', TG.IsSubtype R' T_recv → TG.isPrimLeaf R' = false →
      ¬ (TG.isCyclicScc (TG.sccId (TG.alpha R')) = true ∧
         TG.isCyclicScc (TG.sccId (TG.alpha T_val)) = true ∧
         TG.sccId (TG.alpha R') = TG.sccId (TG.alpha T_val))) :
    ¬ (TG.sccId (TG.alpha ty_u) = TG.sccId (TG.alpha ty_y) ∧
       TG.isCyclicScc (TG.sccId (TG.alpha ty_u)) = true) := by
  rintro ⟨hscc_eq, hcyc_u⟩
  have hmem_u : TG.alpha ty_u ∈ TG.graph.verts := TG.alpha_mem ty_u hnp_u
  have hmem_y : TG.alpha ty_y ∈ TG.graph.verts := TG.alpha_mem ty_y hnp_y
  have hmem_val : TG.alpha T_val ∈ TG.graph.verts := TG.alpha_mem T_val hnp_val
  have hsame_uy : SameSCC TG.graph (TG.alpha ty_u) (TG.alpha ty_y) :=
    (TG.scc_spec _ hmem_u _ hmem_y).mp hscc_eq
  have hval_to_y : Reach TG.graph (TG.alpha T_val) (TG.alpha ty_y) :=
    TG.subtype_reach hsub_y
  have hval_to_u : Reach TG.graph (TG.alpha T_val) (TG.alpha ty_u) :=
    hval_to_y.trans hsame_uy.2
  have hsame_u_val : SameSCC TG.graph (TG.alpha ty_u) (TG.alpha T_val) :=
    ⟨hfield_reach.toReach, hval_to_u⟩
  have hscc_u_val : TG.sccId (TG.alpha ty_u) = TG.sccId (TG.alpha T_val) :=
    (TG.scc_spec _ hmem_u _ hmem_val).mpr hsame_u_val
  have hcyc_val : TG.isCyclicScc (TG.sccId (TG.alpha T_val)) = true := by
    rw [← hscc_u_val]; exact hcyc_u
  exact hdiff ty_u hsub_u hnp_u ⟨hcyc_u, hcyc_val, hscc_u_val⟩

/-- Clean version of `elided_edge_addition_preserves_dfvs` using `diffScc_falsifies_C1_nonPrimLeaf`. -/
theorem elided_edge_preserves_dfvs {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {u v : ObjId} {ru rv : ObjRecord} {s : SlotId}
    (hu : σ.heap u = some ru) (hv : σ.heap v = some rv)
    (hcompat : StoreTypeCompat TG σ u (Val.ptr v))
    (hev : AcyclicWitnessEvidence TG σ u s (Val.ptr v)) :
    let hu_mem : u ∈ (σ.G_heap TG).verts := (σ.heap_dom u).mp (by simp [hu])
    let hv_mem : v ∈ (σ.G_heap TG).verts := (σ.heap_dom v).mp (by simp [hv])
    IsDFVS (addEdge (σ.G_heap TG) ⟨u, s, v⟩ hu_mem hv_mem) σ.witnesses := by
  intro hu_mem hv_mem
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
    obtain ⟨⟨C, he_in, _⟩, hC1, hC2, _⟩ :=
      theorem_2_1a_necessary_conditions hwf.i5_dfvs hu_mem hv_mem hsound' hbreak
    cases hev with
    | leafVal hleaf =>
      obtain ⟨rv', hrv', hl_or_imm⟩ := hleaf v rfl
      rw [hv] at hrv'; cases hrv'
      have hleaf_v : TG.isLeaf rv.ty = true := by
        rcases hl_or_imm with hl | himm
        · exact hl
        · exact (hwf.i1_immortal v rv hv himm).1
      have hv_in_C : v ∈ C.verts := (C.edges_endpoints_mem he_in).2
      have hv_nl := ((lemma_2_0_cycle_homogeneity_graph hsound' C).1 v hv_in_C).2.1
      simp only [tyOf, hv] at hv_nl
      rw [hleaf_v] at hv_nl; cases hv_nl
    | diffScc T_rx T_val ru' hru' hsub_u hnp_val _ hv_info hdiff =>
      rw [hu] at hru'; cases hru'
      obtain ⟨rv', hrv', hsub_v, hfield_reach⟩ := hv_info v rfl
      rw [hv] at hrv'; cases hrv'
      have hu_in_C : u ∈ C.verts := (C.edges_endpoints_mem he_in).1
      have hv_in_C : v ∈ C.verts := (C.edges_endpoints_mem he_in).2
      have hnp_u : TG.isPrimLeaf ru.ty = false := by
        have h := ((lemma_2_0_cycle_homogeneity_graph hsound' C).1 u hu_in_C).1
        simpa [tyOf, hu] using h
      have hnp_v : TG.isPrimLeaf rv.ty = false := by
        have h := ((lemma_2_0_cycle_homogeneity_graph hsound' C).1 v hv_in_C).1
        simpa [tyOf, hv] using h
      have hC1' : TG.sccId (TG.alpha ru.ty) = TG.sccId (TG.alpha rv.ty) ∧
          TG.isCyclicScc (TG.sccId (TG.alpha ru.ty)) = true := by
        simpa [tyOf, hu, hv] using hC1
      exact diffScc_falsifies_C1_nonPrimLeaf hsub_u hsub_v hnp_u hnp_v hnp_val
        (hfield_reach hnp_u) (fun R' hsubR hnpR => (hdiff R' hsubR hnpR).2) hC1'
    | freshDisjoint hfresh hna =>
      obtain ⟨_, _, _, _, hin0, _, _⟩ := hfresh u rfl
      have hne : u ≠ v := lemma_2_4_mayNotAlias hwf hna v rfl
      rcases hC2 with rfl | hpos
      · exact hne rfl
      · omega
    | uniqueOwnedDisjoint huniq hna =>
      obtain ⟨_, _, _, _, hin0, _, _⟩ := huniq u rfl
      have hne : u ≠ v := lemma_2_4_mayNotAlias hwf hna v rfl
      rcases hC2 with rfl | hpos
      · exact hne rfl
      · omega

/-- Generic helper pushing `IsDFVS` through `μ_3` (overwrite) and `μ_4` (`CascadeRelease`)
    when `π = .elide` and `AcyclicWitnessEvidence` holds at pre-store state `σ`. -/
private theorem elided_store_core_preserves_wf {TG : TypeGraph} {σ σ1 σ3 : SafeState}
    {u : ObjId} {ru : ObjRecord} {s : SlotId} {y : Val}
    (hwf : WF TG σ) (hu : σ.heap u = some ru) (hslot : s ∈ TG.strongSlots ru.ty)
    (hy_live : ∀ v, y = Val.ptr v → v ∈ σ.liveIds)
    (hcompat : StoreTypeCompat TG σ u y)
    (hev : AcyclicWitnessEvidence TG σ u s y)
    (h1_edges : ∀ e, e ∈ (σ1.G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges)
    (h1_w : ∀ o, σ1.witnesses o ↔ σ.witnesses o)
    (hu1 : ∃ ru1, σ1.heap u = some ru1 ∧ ru1.ty = ru.ty)
    (h3_eq : σ3 = micro3_overwrite σ1 u s y)
    (zOld : Option Val)
    (hpre : PreReleaseWF TG σ3
      (match zOld with | some (Val.ptr z) => if σ3.isArc z then [z] else [] | _ => [])) :
    WF TG (micro5_witnessBarrier TG (micro4_releaseOld TG σ3 zOld) u y .elide) := by
  have hsw := micro4_5_preserves_structural (u := u) (y := y) .elide hpre
  apply hsw.toWF
  obtain ⟨ru1, hru1, hty1⟩ := hu1
  have hslot1 : s ∈ TG.strongSlots ru1.ty := hty1 ▸ hslot
  have h3_w : ∀ o, σ3.witnesses o ↔ σ.witnesses o := fun o => by rw [h3_eq]; exact h1_w o
  -- Step 1: `IsDFVS (σ3.G_heap TG) σ3.witnesses`
  have hdfvs3 : IsDFVS (σ3.G_heap TG) σ3.witnesses := by
    cases y with
    | null =>
      intro v hcyc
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
      exact hwf.i5_dfvs v (hcyc.mono hE)
    | scalar =>
      intro v hcyc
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
      exact hwf.i5_dfvs v (hcyc.mono hE)
    | ptr v0 =>
      have hv0_live : v0 ∈ σ.liveIds := hy_live v0 rfl
      have hsome_v0 : (σ.heap v0).isSome := (σ.heap_dom v0).mpr hv0_live
      cases hrv0 : σ.heap v0 with
      | none => simp [hrv0] at hsome_v0
      | some rv0 =>
        have hu_mem : u ∈ (σ.G_heap TG).verts := (σ.heap_dom u).mp (by simp [hu])
        have hv_mem : v0 ∈ (σ.G_heap TG).verts := hv0_live
        have hdfvs_add := elided_edge_preserves_dfvs hwf hu hrv0 hcompat hev
        intro w hcyc
        have hE : ∀ e ∈ (inducedSubgraph (σ3.G_heap TG) (fun x => ¬ σ3.witnesses x)).edges,
            e ∈ (inducedSubgraph (addEdge (σ.G_heap TG) ⟨u, s, v0⟩ hu_mem hv_mem)
              (fun x => ¬ σ.witnesses x)).edges := by
          intro e he
          have ⟨he3, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
          rw [h3_eq] at he3
          refine mem_inducedSubgraph_edges.mpr
            ⟨?_, fun hw => hns ((h3_w _).mpr hw), fun hw => hnd ((h3_w _).mpr hw)⟩
          rcases (SafeState.setSlot_G_heap_edges TG σ1 hru1 hslot1 (Val.ptr v0) e).mp he3 with
            ⟨hsrc, hsl, hval, _⟩ | ⟨he1, _⟩
          · cases hval
            have he_eq : e = ⟨u, s, e.dst⟩ := by
              cases e; cases hsrc; cases hsl; rfl
            exact mem_addEdge_edges.mpr (Or.inl he_eq)
          · exact mem_addEdge_edges.mpr (Or.inr ((h1_edges e).mp he1))
        exact hdfvs_add w (hcyc.mono hE)
  -- Step 2: Push `IsDFVS` through `μ_4` (`CascadeRelease` Lemma 1.1(4)) and `μ_5` (`elide` = identity).
  unfold micro5_witnessBarrier micro4_releaseOld
  cases zOld with
  | none => exact hdfvs3
  | some val =>
    cases val with
    | null => exact hdfvs3
    | scalar => exact hdfvs3
    | ptr z =>
      by_cases hz : σ3.isArc z = true
      · simp only [hz, ite_true] at hpre ⊢
        have hlem := lemma_1_1_cascadeRelease hpre
        have hdfvs_c := hlem.2.2.2.2.2.2.2.2.2.2.2.1 _ hdfvs3
        intro w hcyc
        have hE : ∀ e ∈ (inducedSubgraph ((cascadeRelease TG σ3 [z]).1.G_heap TG)
              (fun x => ¬ (cascadeRelease TG σ3 [z]).1.witnesses x)).edges,
            e ∈ (inducedSubgraph ((cascadeRelease TG σ3 [z]).1.G_heap TG)
              (fun x => ¬ (σ3.witnesses x ∧ x ∈ (cascadeRelease TG σ3 [z]).1.liveIds))).edges := by
          intro e he
          have ⟨he4, hns, hnd⟩ := mem_inducedSubgraph_edges.mp he
          refine mem_inducedSubgraph_edges.mpr ⟨he4, ?_, ?_⟩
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
        exact hdfvs_c w (hcyc.mono hE)
      · simp only [hz]; exact hdfvs3

/-- **Theorem 2.3a (Soundness of Barrier-Elided `StoreCopy` — All 4 Rules)** (`SPEC.md` §4.2):
    Executing `StoreCopy(u, s, y, Elide)` under any of the 4 verified `AcyclicWitnessEvidence`
    rules (`LeafVal`, subtype-quantified `DiffScc`, `FreshDisjoint`, `UniqueOwnedDisjoint`)
    preserves full `WF TG σ'` (including `(I5)` `IsDFVS` with ZERO witness insertion). -/
theorem theorem_2_3_storeCopy_elide_preserves_wf {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {u : ObjId} {ru : ObjRecord} (hu : σ.heap u = some ru)
    {s : SlotId} (hslot : s ∈ TG.strongSlots ru.ty) {y : Val}
    (hy_live : ∀ v, y = Val.ptr v → v ∈ σ.liveIds)
    (hcompat : StoreTypeCompat TG σ u y)
    (hev : AcyclicWitnessEvidence TG σ u s y) :
    WF TG (execStoreCopy TG σ u s y .elide) := by
  unfold execStoreCopy
  dsimp only
  have hpre := storeCopy_preRelease hwf.toStructural hu hslot hy_live hcompat
  have h1_edges : ∀ e, e ∈ ((micro1_copy σ y).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
    intro e; unfold micro1_copy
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
  have h1_w : ∀ o, (micro1_copy σ y).witnesses o ↔ σ.witnesses o := by
    intro o; unfold micro1_copy SafeState.witnesses
    cases y with
    | null => exact Iff.rfl | scalar => exact Iff.rfl
    | ptr v =>
      dsimp only
      cases σ.heap v with
      | none => exact Iff.rfl
      | some rv => cases h : rv.immortal <;> simp [h, SafeState.setRc, SafeState.updateObj]
  have hu1 : ∃ ru1, (micro1_copy σ y).heap u = some ru1 ∧ ru1.ty = ru.ty := by
    unfold micro1_copy
    cases y with
    | null => exact ⟨ru, hu, rfl⟩
    | scalar => exact ⟨ru, hu, rfl⟩
    | ptr v =>
      dsimp only
      cases hv : σ.heap v with
      | none => exact ⟨ru, hu, rfl⟩
      | some rv =>
        cases h : rv.immortal with
        | true => simp only [h, ite_true]; exact ⟨ru, hu, rfl⟩
        | false =>
          simp only [h, Bool.false_eq_true, ite_false, SafeState.setRc, SafeState.updateObj]
          by_cases huv : u = v
          · subst huv; simp only [ite_true, hu, Option.map_some]; exact ⟨_, rfl, rfl⟩
          · simp only [huv, ite_false]; exact ⟨ru, hu, rfl⟩
  exact elided_store_core_preserves_wf hwf hu hslot hy_live hcompat hev
    h1_edges h1_w hu1 rfl _ hpre

/-- **Theorem 2.3b (Soundness of Barrier-Elided `StoreMove` — All 4 Rules)** (`SPEC.md` §4.2):
    Executing `StoreMove(u, s, y, Elide)` under any of the 4 verified `AcyclicWitnessEvidence`
    rules preserves full `WF TG σ'` (including `(I5)` `IsDFVS` with ZERO witness insertion). -/
theorem theorem_2_3_storeMove_elide_preserves_wf {TG : TypeGraph} {σ : SafeState}
    (hwf : WF TG σ) {u : ObjId} {ru : ObjRecord} (hu : σ.heap u = some ru)
    {s : SlotId} (hslot : s ∈ TG.strongSlots ru.ty) {y : Val}
    (hy_root : ∀ v, y = Val.ptr v → σ.roots v ≥ 1)
    (hcompat : StoreTypeCompat TG σ u y)
    (hev : AcyclicWitnessEvidence TG σ u s y) :
    WF TG (execStoreMove TG σ u s y .elide) := by
  unfold execStoreMove
  dsimp only
  have hy_live : ∀ v, y = Val.ptr v → v ∈ σ.liveIds := fun v hv =>
    hwf.i3_root_closure v (hy_root v hv)
  have hpre := storeMove_preRelease hwf.toStructural hu hslot hy_root hcompat
  have h1_edges : ∀ e, e ∈ ((micro1_move σ y).G_heap TG).edges ↔ e ∈ (σ.G_heap TG).edges := by
    intro e; unfold micro1_move; cases y <;> exact Iff.rfl
  have h1_w : ∀ o, (micro1_move σ y).witnesses o ↔ σ.witnesses o := by
    intro o; unfold micro1_move SafeState.witnesses; cases y <;> exact Iff.rfl
  have hu1 : ∃ ru1, (micro1_move σ y).heap u = some ru1 ∧ ru1.ty = ru.ty := by
    unfold micro1_move; cases y <;> exact ⟨ru, hu, rfl⟩
  exact elided_store_core_preserves_wf hwf hu hslot hy_live hcompat hev
    h1_edges h1_w hu1 rfl _ hpre

/-! ### 4.3.1 Explicit Theorem 4.13 Direct Rule Formulations (`LeafVal`, `DiffScc` via `b_s`,
    `FreshDisjoint`, and `UniqueOwnedDisjoint`) -/

/-- **Theorem 4.13 (`LeafVal` Direct via Lemma 4.1 / Lemma 2.0)**:
    Directly invokes `lemma_2_0_cycle_homogeneity_graph` on any simple cycle `C` containing the
    newly added edge `(u, s, v)` — covering BOTH `u = v` (self-loop, where (C3)'s first disjunct
    `u = y` would hold vacuously) and `u ≠ v` uniformly! -/
theorem theorem_4_13_leafVal_direct {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {u v : ObjId} {ru rv : ObjRecord} {s : SlotId}
    (hu : σ.heap u = some ru) (hv : σ.heap v = some rv)
    (hcompat : StoreTypeCompat TG σ u (Val.ptr v))
    (hleaf : gammaR TG σ (Val.ptr v) .leaf) :
    let hu_mem : u ∈ (σ.G_heap TG).verts := (σ.heap_dom u).mp (by simp [hu])
    let hv_mem : v ∈ (σ.G_heap TG).verts := (σ.heap_dom v).mp (by simp [hv])
    IsDFVS (addEdge (σ.G_heap TG) ⟨u, s, v⟩ hu_mem hv_mem) σ.witnesses := by
  intro hu_mem hv_mem
  let G' := addEdge (σ.G_heap TG) ⟨u, s, v⟩ hu_mem hv_mem
  let tyOf : ObjId → TypeId := fun o => match σ.heap o with | some r => r.ty | none => TG.vTop
  have hsound0 : TypeGraphSound TG (σ.G_heap TG) tyOf := hwf.toTypeGraphSound
  have hsound' : TypeGraphSound TG G' tyOf := by
    constructor
    · intro e he hprim
      cases mem_addEdge_edges.mp he with
      | inl heq => subst heq; simp only [tyOf, hu, hv] at hprim ⊢; exact (hcompat ru v rv hu rfl hv).1 hprim
      | inr hin => exact hsound0.1 e hin hprim
    · intro e he hnp
      cases mem_addEdge_edges.mp he with
      | inl heq => subst heq; simp only [tyOf, hu, hv] at hnp ⊢; exact (hcompat ru v rv hu rfl hv).2 hnp
      | inr hin => exact hsound0.2 e hin hnp
  obtain ⟨rv', hrv', hl_or_imm⟩ := hleaf v rfl
  rw [hv] at hrv'; cases hrv'
  have hleaf_v : TG.isLeaf rv.ty = true :=
    hl_or_imm.elim id (fun himm => (hwf.i1_immortal v rv hv himm).1)
  rw [isDFVS_iff_hits_all_simpleCycles]
  intro C
  by_cases he_in : ⟨u, s, v⟩ ∈ C.edges
  · -- Direct contradiction via Lemma 2.0 (Paper Lemma 4.1) on `v ∈ C.verts` (works even if `u = v`)!
    exfalso
    have hv_in_C : v ∈ C.verts := (C.edges_endpoints_mem he_in).2
    have hv_nl := ((lemma_2_0_cycle_homogeneity_graph hsound' C).1 v hv_in_C).2.1
    simp only [tyOf, hv] at hv_nl
    rw [hleaf_v] at hv_nl
    cases hv_nl
  · have hsub : ∀ e' ∈ C.edges, e' ∈ (σ.G_heap TG).edges := by
      intro e' he'
      cases mem_addEdge_edges.mp (C.edges_in e' he') with
      | inl heq => exact absurd (heq ▸ he') he_in
      | inr hin => exact hin
    let C_old : SimpleCycle (σ.G_heap TG) := {
      verts := C.verts
      edges := C.edges
      nonempty := C.nonempty
      verts_nodup := C.verts_nodup
      len_eq := C.len_eq
      edges_in := hsub
      edges_chain := C.edges_chain
    }
    exact (isDFVS_iff_hits_all_simpleCycles (σ.G_heap TG) σ.witnesses).mp hwf.i5_dfvs C_old

/-- Explicit intermediate declared field type vertex `b_s` witness for `DiffScc`:
    captures the exact 3-segment path `α_dyn(R') -> b_s ->* α(T_val) ->* α_dyn(V')` in `G_T`
    (whereas `(I6)` alone only guarantees `b_s ->* α_dyn(V')` without routing through `α(T_val)`). -/
def DeclaredFieldTypePath (TG : TypeGraph) (R' T_val V' : TypeId) : Prop :=
  ∃ b_s ∈ TG.graph.verts,
    Adj TG.graph (TG.alpha R') b_s ∧
    TG.SimulatedBy (TG.alpha T_val) b_s ∧
    TG.IsSubtype V' T_val

/-- Subclass inherited-field expansion for receiver static type `T_rx` and value static type `T_val`:
    every non-primitive concrete subtype `R' <: T_rx` inherits slot `s` with declared field type
    vertex `b_s ∈ V_T` satisfying `(α_dyn(R'), b_s) ∈ E_T` and `α(T_val) ≼_T b_s`. -/
def SubclassInheritedFieldExpansion (TG : TypeGraph) (T_rx T_val : TypeId) : Prop :=
  ∀ R', TG.IsSubtype R' T_rx → TG.isPrimLeaf R' = false →
    ∃ b_s ∈ TG.graph.verts,
      Adj TG.graph (TG.alpha R') b_s ∧
      TG.SimulatedBy (TG.alpha T_val) b_s

/-- Explicit 3-segment path decomposition `α_dyn(R') -> b_s ->* α(T_val) ->* α_dyn(V')`
    (plus universal collapse `b_s = v_top → sccId(α_dyn(R')) = SCC_ID_UNIVERSAL`). -/
theorem declaredFieldTypePath_explicit_chain {TG : TypeGraph} {R' T_val V' : TypeId}
    (hnp_R : TG.isPrimLeaf R' = false) (hnp_val : TG.isPrimLeaf T_val = false)
    (hpath : DeclaredFieldTypePath TG R' T_val V') :
    (∃ b_s ∈ TG.graph.verts,
      Adj TG.graph (TG.alpha R') b_s ∧
      Reach TG.graph b_s (TG.alpha T_val) ∧
      Reach TG.graph (TG.alpha T_val) (TG.alpha V') ∧
      (b_s = TG.vTop → TG.sccId (TG.alpha R') = SCC_ID_UNIVERSAL)) ∧
    ReachPlus TG.graph (TG.alpha R') (TG.alpha T_val) := by
  obtain ⟨b_s, hbs_mem, hadj, hsim_val, hsub_V⟩ := hpath
  have h_bs_val : Reach TG.graph b_s (TG.alpha T_val) :=
    TG.sim1_subtype_universal_path hsim_val (TG.alpha_mem T_val hnp_val)
  have h_val_V : Reach TG.graph (TG.alpha T_val) (TG.alpha V') :=
    TG.subtype_reach hsub_V
  have h_univ : b_s = TG.vTop → TG.sccId (TG.alpha R') = SCC_ID_UNIVERSAL := by
    intro htop
    subst htop
    exact (TG.sim2_universal_collapse (TG.alpha_mem R' hnp_R)).1.mp (Reach.single hadj)
  exact ⟨⟨b_s, hbs_mem, hadj, h_bs_val, h_val_V, h_univ⟩, ReachPlus.of_adj_reach hadj h_bs_val⟩

/-- **Theorem 4.13 (`DiffScc` via Explicit Declared Field Vertex `b_s` & Subclass Inherited-Field Expansion)**:
    Constructs `AcyclicWitnessEvidence.diffScc` and proves `IsDFVS` preservation directly from
    `SubclassInheritedFieldExpansion TG T_rx T_val` (`α_dyn(R') -> b_s ->* α(T_val) ->* α_dyn(V')`)
    and subtype-quantified `DiffScc`. -/
theorem theorem_4_13_diffScc_via_declared_field {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {u v : ObjId} {ru rv : ObjRecord} {s : SlotId} {T_rx T_val : TypeId}
    (hu : σ.heap u = some ru) (hv : σ.heap v = some rv)
    (hcompat : StoreTypeCompat TG σ u (Val.ptr v))
    (hsub_u : TG.IsSubtype ru.ty T_rx)
    (hsub_v : TG.IsSubtype rv.ty T_val)
    (hnp_val : TG.isPrimLeaf T_val = false)
    (hval_ne_univ : TG.sccId (TG.alpha T_val) ≠ SCC_ID_UNIVERSAL)
    (hinherit : SubclassInheritedFieldExpansion TG T_rx T_val)
    (hdiff : ∀ R', TG.IsSubtype R' T_rx → TG.isPrimLeaf R' = false →
      TG.sccId (TG.alpha R') ≠ SCC_ID_UNIVERSAL ∧
      ¬ (TG.isCyclicScc (TG.sccId (TG.alpha R')) = true ∧
         TG.isCyclicScc (TG.sccId (TG.alpha T_val)) = true ∧
         TG.sccId (TG.alpha R') = TG.sccId (TG.alpha T_val))) :
    let hu_mem : u ∈ (σ.G_heap TG).verts := (σ.heap_dom u).mp (by simp [hu])
    let hv_mem : v ∈ (σ.G_heap TG).verts := (σ.heap_dom v).mp (by simp [hv])
    (TG.isPrimLeaf ru.ty = false → DeclaredFieldTypePath TG ru.ty T_val rv.ty) ∧
    IsDFVS (addEdge (σ.G_heap TG) ⟨u, s, v⟩ hu_mem hv_mem) σ.witnesses := by
  have hdecl : TG.isPrimLeaf ru.ty = false → DeclaredFieldTypePath TG ru.ty T_val rv.ty := by
    intro hnp_u
    obtain ⟨b_s, hbs_mem, hadj, hsim⟩ := hinherit ru.ty hsub_u hnp_u
    exact ⟨b_s, hbs_mem, hadj, hsim, hsub_v⟩
  have hev : AcyclicWitnessEvidence TG σ u s (Val.ptr v) := by
    refine AcyclicWitnessEvidence.diffScc T_rx T_val ru hu hsub_u hnp_val hval_ne_univ ?_ hdiff
    intro v' hv'
    cases hv'
    refine ⟨rv, hv, hsub_v, fun hnp_u => ?_⟩
    exact (declaredFieldTypePath_explicit_chain hnp_u hnp_val (hdecl hnp_u)).2
  exact ⟨hdecl, elided_edge_preserves_dfvs hwf hu hv hcompat hev⟩

/-- **Theorem 4.13 (`FreshDisjoint` & `UniqueOwnedDisjoint` Explicit Disjointness Summary)**:
    1. For `FreshDisjoint`: zero heap in-degree (`inDeg = 0` from `gammaO ... .fresh`) combined with
       same-dynamic-allocation dominance (`∃ σ_prev, u ∉ σ_prev.liveIds ∧ v ∈ σ_prev.liveIds`,
       established across loop back-edges, block-params, and zero-cost `Copy` in `VerifierSoundness.lean`
       via `strictlyDominates_last_exec`, `reg_unchanged_after_inst_last_exec`,
       `defined_strictly_before_no_redef`, `trace_copy_alias_eq`, and `uniqueAt_trace_induction`)
       guarantees `u ≠ v` and preserves `IsDFVS`.
    2. For `UniqueOwnedDisjoint`: `gammaO ... .uniqueOwned` combined with two distinct owning root
       multiset slots (`DistinctOwningRootSlots σ u v`, constructed from distinct canonical
       non-`Copy`-aliased owning registers in `VerifierSoundness.lean` via
       `regRootCount_distinct_rootSlots`) guarantees `u ≠ v` by Pigeonhole and preserves `IsDFVS`. -/
theorem theorem_4_13_fresh_and_uniqueOwned_explicit {TG : TypeGraph} {σ : SafeState} (hwf : WF TG σ)
    {u v : ObjId} {ru rv : ObjRecord} {s : SlotId}
    (hu : σ.heap u = some ru) (hv : σ.heap v = some rv)
    (hcompat : StoreTypeCompat TG σ u (Val.ptr v)) :
    let hu_mem : u ∈ (σ.G_heap TG).verts := (σ.heap_dom u).mp (by simp [hu])
    let hv_mem : v ∈ (σ.G_heap TG).verts := (σ.heap_dom v).mp (by simp [hv])
    (gammaO TG σ (Val.ptr u) .fresh →
      (∃ σ_prev : SafeState, u ∉ σ_prev.liveIds ∧ v ∈ σ_prev.liveIds) →
      u ≠ v ∧ IsDFVS (addEdge (σ.G_heap TG) ⟨u, s, v⟩ hu_mem hv_mem) σ.witnesses) ∧
    (gammaO TG σ (Val.ptr u) .uniqueOwned →
      DistinctOwningRootSlots σ u v →
      u ≠ v ∧ IsDFVS (addEdge (σ.G_heap TG) ⟨u, s, v⟩ hu_mem hv_mem) σ.witnesses) := by
  intro hu_mem hv_mem
  constructor
  · intro hfresh ⟨σ_prev, hu_new, hv_old⟩
    have hna : MayNotAliasEvidence TG σ u (Val.ptr v) :=
      MayNotAliasEvidence.receiverFreshAfterValue ⟨σ_prev, hu_new, fun v' hv' => by cases hv'; exact hv_old⟩
    exact ⟨lemma_2_4_mayNotAlias hwf hna v rfl,
      elided_edge_preserves_dfvs hwf hu hv hcompat (AcyclicWitnessEvidence.freshDisjoint hfresh hna)⟩
  · intro huniq hslots
    have hna : MayNotAliasEvidence TG σ u (Val.ptr v) :=
      MayNotAliasEvidence.uniqueReceiverDistinctOwner huniq (fun v' hv' => by cases hv'; exact hslots)
    exact ⟨lemma_2_4_mayNotAlias hwf hna v rfl,
      elided_edge_preserves_dfvs hwf hu hv hcompat (AcyclicWitnessEvidence.uniqueOwnedDisjoint huniq hna)⟩

end BarrierEliminationSoundness

/-! ## 4.4 Formal Counterexamples Proving Necessity of Guardrails A & B & Subtype `DiffScc` (`SPEC.md` §4.3) -/

section GuardrailCounterexamples

/-- Underlying graph for `ceNodeTG` (`Node = 0`, `vTop = 1`). -/
def ceNodeGraph : MultiGraph TypeId Unit where
  verts := [0, 1]
  edges := [⟨0, (), 0⟩, ⟨1, (), 0⟩, ⟨1, (), 1⟩]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

private theorem ceNodeGraph_reach_zero : ∀ w, Reach ceNodeGraph 0 w → w = 0 := by
  have haux : ∀ a w, Reach ceNodeGraph a w → a = 0 → w = 0 := by
    intro a w hr
    induction hr with
    | refl => exact id
    | step hadj _ ih =>
      intro ha; subst ha
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      simp only [ceNodeGraph, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ih hdst.symm
      · simp at hsrc
      · simp at hsrc
  intro w hr; exact haux 0 w hr rfl

/-- Concrete 1-class cyclic type graph (`Node = 0`, single strong slot `next = 0`, `vTop = 1`)
    for Guardrail A & B counterexamples. -/
def ceNodeTG : TypeGraph where
  graph := ceNodeGraph
  vTop := 1
  vTop_mem := by decide
  universal_fanout := by
    intro v hv
    simp only [ceNodeGraph, List.mem_cons, List.not_mem_nil, or_false] at hv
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
  alpha_mem := fun t _ => by by_cases h : t = 0 <;> simp [ceNodeGraph, h]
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
    simp only [ceNodeGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
    · simp only [ite_true, show (1 : TypeId) ≠ 0 by decide, ite_false]
      exact ⟨(fun h => by cases h), (fun ⟨h01, _⟩ => by cases ceNodeGraph_reach_zero 1 h01)⟩
    · simp only [show (1 : TypeId) ≠ 0 by decide, ite_false, ite_true]
      exact ⟨(fun h => by cases h), (fun ⟨_, h01⟩ => by cases ceNodeGraph_reach_zero 1 h01)⟩
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
  isCyclic_spec := by
    intro u hu
    simp only [ceNodeGraph, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · simp only [true_iff]; exact ReachPlus.single ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩
    · simp only [true_iff]; exact ReachPlus.single ⟨⟨1, (), 1⟩, by decide, rfl, rfl⟩
  prim_implies_leaf := fun _ h => h
  leaf_no_cyclic_reach := fun t hl hnp => by rw [hl] at hnp; cases hnp
  leaf_reach_closed := fun t₁ _ hl hnp => by rw [hl] at hnp; cases hnp

/-! ### 4.4.1 Guardrail A Counterexample 1: `Borrowed` Receiver with Runtime `rc == 1` -/

/-- State `σ_A1`: `R = {a=0}`, edge `a(0) -> b(1)`, `W = ∅`, `rc(0) = 1`, `rc(1) = 1`
    (`inDeg 1 = 1`, `roots 1 = 0`). -/
def ceA1_state : SafeState where
  liveIds := [0, 1]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 1, false, fun s => if s = 0 then some (Val.ptr 1) else none, false, false⟩
    else if o = 1 then some ⟨0, 1, false, fun s => if s = 0 then some Val.null else none, false, false⟩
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
  sNew := []
  sNew_nodup := by decide
  sOld := []
  sOld_nodup := by decide
  allocCtr := 0

private theorem ceA1_edges_eq :
    (ceA1_state.G_heap ceNodeTG).edges = [⟨0, 0, 1⟩] := by
  decide

/-- `ceA1_state` is a completely legal well-formed state (`WF ceNodeTG ceA1_state`) where `b = 1`
    is `Borrowed` with runtime `b.rc = 1` and empty witness set `W = ∅`. -/
theorem ceA1_wf_and_borrowed_rc1 :
    WF ceNodeTG ceA1_state ∧
    gammaO ceNodeTG ceA1_state (Val.ptr 1) .borrowed ∧
    (∃ r1, ceA1_state.heap 1 = some r1 ∧ r1.rc = 1 ∧ inDeg (ceA1_state.G_heap ceNodeTG) 1 = 1 ∧
      ceA1_state.roots 1 = 0) := by
  have hin0 : inDeg (ceA1_state.G_heap ceNodeTG) 0 = 0 := by
    unfold inDeg; rw [ceA1_edges_eq]; decide
  have hin1 : inDeg (ceA1_state.G_heap ceNodeTG) 1 = 1 := by
    unfold inDeg; rw [ceA1_edges_eq]; decide
  refine ⟨?_, ?_, ?_⟩
  · exact {
      slots_dom := fun o r hr s => by
        by_cases h0 : o = 0
        · subst h0; simp only [ceA1_state, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs : s = 0 <;> simp [ceNodeTG, hs]
        · by_cases h1 : o = 1
          · subst h1; simp only [ceA1_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
            subst hr; by_cases hs : s = 0 <;> simp [ceNodeTG, hs]
          · simp [ceA1_state, h0, h1] at hr
      i1_arc_accounting := fun o r hr _ => by
        by_cases h0 : o = 0
        · subst h0; simp only [ceA1_state, ite_true, Option.some.injEq] at hr; subst hr
          change 1 = inDeg (ceA1_state.G_heap ceNodeTG) 0 + 1; omega
        · by_cases h1 : o = 1
          · subst h1; simp only [ceA1_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
            subst hr; change 1 = inDeg (ceA1_state.G_heap ceNodeTG) 1 + 0; omega
          · simp [ceA1_state, h0, h1] at hr
      i1_immortal := fun o r hr himm => by
        by_cases h0 : o = 0
        · subst h0; simp only [ceA1_state, ite_true, Option.some.injEq] at hr; subst hr; cases himm
        · by_cases h1 : o = 1
          · subst h1; simp only [ceA1_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
            subst hr; cases himm
          · simp [ceA1_state, h0, h1] at hr
      i2_live_pos := fun o r hr => by
        by_cases h0 : o = 0
        · subst h0; simp only [ceA1_state, ite_true, Option.some.injEq] at hr; subst hr; decide
        · by_cases h1 : o = 1
          · subst h1; simp only [ceA1_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
            subst hr; decide
          · simp [ceA1_state, h0, h1] at hr
      i3_root_closure := fun o ho => by
        by_cases h0 : o = 0
        · subst h0; decide
        · simp [ceA1_state, h0] at ho
      i3_heap_closure := fun o r s v hr _ hval => by
        by_cases h0 : o = 0
        · subst h0; simp only [ceA1_state, ite_true, Option.some.injEq] at hr; subst hr
          by_cases hs : s = 0
          · subst hs; simp only [ite_true, Option.some.injEq, Val.ptr.injEq] at hval; subst hval; decide
          · simp [hs] at hval
        · by_cases h1 : o = 1
          · subst h1; simp only [ceA1_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
            subst hr; by_cases hs : s = 0 <;> simp [hs] at hval
          · simp [ceA1_state, h0, h1] at hr
      i3_weak_closure := fun _ _ h => by simp [ceA1_state] at h
      i3_weak_unique := fun o r hr => by
        by_cases h0 : o = 0
        · subst h0; simp only [ceA1_state, ite_true, Option.some.injEq] at hr; subst hr
          simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
        · by_cases h1 : o = 1
          · subst h1; simp only [ceA1_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
            subst hr; simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, h, _, _⟩; cases h
          · simp [ceA1_state, h0, h1] at hr
      i4_disjoint := fun _ ⟨h, _⟩ => by cases h
      i4_subset_cyc := fun _ hw => by rcases hw with h | h <;> cases h
      i4_header_bit := fun o r hr => by
        by_cases h0 : o = 0
        · subst h0; simp only [ceA1_state, ite_true, Option.some.injEq] at hr; subst hr
          simp [SafeState.witnesses, ceA1_state]
        · by_cases h1 : o = 1
          · subst h1; simp only [ceA1_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hr
            subst hr; simp [SafeState.witnesses, ceA1_state]
          · simp [ceA1_state, h0, h1] at hr
      i5_dfvs := fun v hcyc => by
        have hno1 : ∀ w, Reach (inducedSubgraph (ceA1_state.G_heap ceNodeTG) (fun x => ¬ ceA1_state.witnesses x)) 1 w → w = 1 := by
          have haux : ∀ a w, Reach (inducedSubgraph (ceA1_state.G_heap ceNodeTG) (fun x => ¬ ceA1_state.witnesses x)) a w → a = 1 → w = 1 := by
            intro a w hr
            induction hr with
            | refl => exact id
            | step hadj _ _ =>
              intro ha; subst ha
              obtain ⟨e2, he2, hs2, _⟩ := hadj
              have h2 := (mem_inducedSubgraph_edges.mp he2).1
              rw [ceA1_edges_eq] at h2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
              subst h2; simp at hs2
          intro w hr; exact haux 1 w hr rfl
        cases hcyc with
        | single hadj =>
          obtain ⟨e2, he2, hs2, hd2⟩ := hadj
          have h2 := (mem_inducedSubgraph_edges.mp he2).1
          rw [ceA1_edges_eq] at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          subst h2; rw [← hs2] at hd2; cases hd2
        | step hadj hr =>
          obtain ⟨e2, he2, hs2, hd2⟩ := hadj
          have h2 := (mem_inducedSubgraph_edges.mp he2).1
          rw [ceA1_edges_eq] at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          subst h2; simp only at hs2 hd2; subst hs2; subst hd2
          have := hno1 0 hr.toReach; cases this
      i6_prim_leaf_closure := fun e he ru _ hru _ hprim => by
        rw [ceA1_edges_eq] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; simp only [ceA1_state, ite_true, Option.some.injEq] at hru; subst hru
        simp [ceNodeTG] at hprim
      i6_type_graph := fun e he ru rv hru hrv _ => by
        rw [ceA1_edges_eq] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        simp only [ceA1_state, ite_true, Option.some.injEq] at hru; subst hru
        simp only [ceA1_state, show (1 : ObjId) ≠ 0 by decide, ite_false, ite_true, Option.some.injEq] at hrv; subst hrv
        exact ⟨by decide, 0, by decide, ⟨⟨0, (), 0⟩, by decide, rfl, rfl⟩, Or.inr (Or.inl rfl)⟩
    }
  · intro o ho; cases ho; decide
  · refine ⟨⟨0, 1, false, fun s => if s = 0 then some Val.null else none, false, false⟩,
      by simp [ceA1_state], rfl, hin1, rfl⟩

private theorem cascadeReleaseFuel_roots_eq (TG : TypeGraph) :
    ∀ fuel σ Q popped pops frees,
      (cascadeReleaseFuel TG fuel σ Q popped pops frees).1.roots = σ.roots := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro σ Q popped pops frees
    cases Q with
    | nil => rfl
    | cons z rest =>
      dsimp only [cascadeReleaseFuel]
      rw [ih]
      unfold cascadeStep
      cases σ.heap z with
      | none => rfl
      | some rz =>
        by_cases hgt : rz.rc > 1
        · simp [hgt, SafeState.setRc, SafeState.updateObj]
        · simp [hgt, SafeState.deleteObj]

private theorem execDropRoot_roots_eq (TG : TypeGraph) (σ : SafeState) (o : ObjId) :
    (execDropRoot TG σ o).roots = (σ.decRoot o).roots := by
  unfold execDropRoot
  dsimp only
  by_cases h : (σ.decRoot o).isArc o = true
  · simp only [h, ite_true]; exact cascadeReleaseFuel_roots_eq TG _ _ _ _ _ _
  · simp only [h, Bool.false_eq_true, ite_false]

/-- **Guardrail A Counterexample 1 Theorem (`SPEC.md` §4.3)**:
    Eliding the barrier on `b.next = a` (`execStoreCopy ceNodeTG ceA1_state 1 0 (Val.ptr 0) .elide`)
    despite runtime `b.rc == 1` breaks `IsDFVS` (and therefore `WF`): `{0, 1}` forms an unwitnessed
    cycle with `W = ∅`, and dropping root `0` leaves `{0, 1}` permanently unreachable and live with
    empty witness set `W = ∅`. -/
theorem guardrail_A_ce1_borrowed_rc1_unsound :
    let σ1 := execStoreCopy ceNodeTG ceA1_state 1 0 (Val.ptr 0) .elide
    let σ2 := execDropRoot ceNodeTG σ1 0
    ¬ IsDFVS (σ1.G_heap ceNodeTG) σ1.witnesses ∧
    ¬ WF ceNodeTG σ1 ∧
    (SafeState.Unreachable ceNodeTG σ2 0 ∧ SafeState.Unreachable ceNodeTG σ2 1) ∧
    (∀ w, ¬ σ2.witnesses w) := by
  intro σ1 σ2
  have hE1 : (σ1.G_heap ceNodeTG).edges = [⟨0, 0, 1⟩, ⟨1, 0, 0⟩] := by decide
  have hw1 : ∀ w, ¬ σ1.witnesses w := by
    intro w hw; rcases hw with h | h <;> cases h
  have hnot_dfvs : ¬ IsDFVS (σ1.G_heap ceNodeTG) σ1.witnesses := by
    intro hdfvs
    have he01 : (⟨0, 0, 1⟩ : Edge ObjId SlotId) ∈
        (inducedSubgraph (σ1.G_heap ceNodeTG) (fun x => ¬ σ1.witnesses x)).edges :=
      mem_inducedSubgraph_edges.mpr ⟨by rw [hE1]; decide, hw1 0, hw1 1⟩
    have he10 : (⟨1, 0, 0⟩ : Edge ObjId SlotId) ∈
        (inducedSubgraph (σ1.G_heap ceNodeTG) (fun x => ¬ σ1.witnesses x)).edges :=
      mem_inducedSubgraph_edges.mpr ⟨by rw [hE1]; decide, hw1 1, hw1 0⟩
    exact hdfvs 0 (ReachPlus.step ⟨_, he01, rfl, rfl⟩ (ReachPlus.single ⟨_, he10, rfl, rfl⟩))
  have hroots2 : ∀ o, σ2.roots o = 0 := by
    intro o
    have hr := congrFun (execDropRoot_roots_eq ceNodeTG σ1 0) o
    rw [hr]
    by_cases h : o = 0 <;> simp [σ1, execStoreCopy, micro1_copy, micro2_loadOld,
      micro3_overwrite, micro4_releaseOld, micro5_witnessBarrier, SafeState.decRoot,
      SafeState.setRc, SafeState.setSlot, SafeState.updateObj, ceA1_state, h]
  have harc0 : σ2.isArc 0 = true := by decide
  have harc1 : σ2.isArc 1 = true := by decide
  have hw2 : ∀ w, ¬ σ2.witnesses w := by
    intro w hw
    have hsn : σ2.sNew = [] := by decide
    have hso : σ2.sOld = [] := by decide
    rcases hw with h | h
    · rw [hsn] at h; cases h
    · rw [hso] at h; cases h
  have hu0 : SafeState.Unreachable ceNodeTG σ2 0 := by
    refine ⟨harc0, fun hreach => ?_⟩
    obtain ⟨_, r0, hr0, _⟩ := hreach
    unfold SafeState.rootSupp at hr0
    have := hroots2 r0; omega
  have hu1 : SafeState.Unreachable ceNodeTG σ2 1 := by
    refine ⟨harc1, fun hreach => ?_⟩
    obtain ⟨_, r0, hr0, _⟩ := hreach
    unfold SafeState.rootSupp at hr0
    have := hroots2 r0; omega
  exact ⟨hnot_dfvs, fun hwf1 => hnot_dfvs hwf1.i5_dfvs, ⟨hu0, hu1⟩, hw2⟩

/-! ### 4.4.2 Guardrail A Counterexample 2: Hidden `WeakUpgrade` Breaking `Fresh` (`inDeg = 0`) -/

/-- State `σ_A2`: `x = 0` (`Fresh`: `rc = 1, inDeg = 0, roots = 1, hasWeak = false`) and
    `p = 1` (`roots = 1`), `W = ∅`, zero heap edges. -/
def ceA2_state0 : SafeState where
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

/-- **Guardrail A Counterexample 2 Theorem (`SPEC.md` §4.3)**:
    Starting from `x = 0` satisfying `gammaO _ _ (Val.ptr 0) .fresh` (`inDeg = 0, rc = 1`),
    executing `WeakDowngrade(0)` (leaving `rc(0) = 1`!) followed by `WeakUpgrade(0)` and
    `p.next = move(y)` raises `inDeg(0)` from `0` to `1` (`¬ gammaO ... .fresh`). If `x = 0`
    had not been demoted from `Fresh` on `WeakDowngrade`, eliding the barrier on `x.next = p`
    breaks `IsDFVS` (`0 ↔ 1` with `W = ∅`). -/
theorem guardrail_A_ce2_weak_upgrade_breaks_fresh :
    let σ1 := execWeakDowngrade ceA2_state0 0 0 (by decide)
    let σ2 := execWeakUpgrade σ1 0
    let σ3 := execStoreMove ceNodeTG σ2 1 0 (Val.ptr 0) .elide
    let σ4 := execStoreCopy ceNodeTG σ3 0 0 (Val.ptr 1) .elide
    gammaO ceNodeTG ceA2_state0 (Val.ptr 0) .fresh ∧
    (∃ r1, σ1.heap 0 = some r1 ∧ r1.rc = 1 ∧ r1.hasWeak = true) ∧
    inDeg (σ3.G_heap ceNodeTG) 0 = 1 ∧
    ¬ gammaO ceNodeTG σ3 (Val.ptr 0) .fresh ∧
    ¬ IsDFVS (σ4.G_heap ceNodeTG) σ4.witnesses := by
  intro σ1 σ2 σ3 σ4
  have hE0 : (ceA2_state0.G_heap ceNodeTG).edges = [] := by decide
  have hin0 : inDeg (ceA2_state0.G_heap ceNodeTG) 0 = 0 := by unfold inDeg; rw [hE0]; rfl
  have hfresh0 : gammaO ceNodeTG ceA2_state0 (Val.ptr 0) .fresh := by
    intro o ho; cases ho
    exact ⟨⟨0, 1, false, fun s => if s = 0 then some Val.null else none, false, false⟩,
      by simp [ceA2_state0], rfl, rfl, hin0, rfl, rfl⟩
  have hrc1 : ∃ r1, σ1.heap 0 = some r1 ∧ r1.rc = 1 ∧ r1.hasWeak = true := by
    refine ⟨⟨0, 1, false, fun s => if s = 0 then some Val.null else none, true, false⟩, ?_, rfl, rfl⟩
    simp [σ1, execWeakDowngrade, SafeState.updateObj, ceA2_state0]
  have hE3 : (σ3.G_heap ceNodeTG).edges = [⟨1, 0, 0⟩] := by decide
  have hin3 : inDeg (σ3.G_heap ceNodeTG) 0 = 1 := by unfold inDeg; rw [hE3]; decide
  have hnot_fresh3 : ¬ gammaO ceNodeTG σ3 (Val.ptr 0) .fresh := by
    intro hf
    obtain ⟨_, _, _, _, hz, _, _⟩ := hf 0 rfl
    omega
  have hE4 : (σ4.G_heap ceNodeTG).edges = [⟨0, 0, 1⟩, ⟨1, 0, 0⟩] := by decide
  have hw4 : ∀ w, ¬ σ4.witnesses w := by
    intro w hw
    have hsn : σ4.sNew = [] := by decide
    have hso : σ4.sOld = [] := by decide
    rcases hw with h | h
    · rw [hsn] at h; cases h
    · rw [hso] at h; cases h
  have hnot_dfvs4 : ¬ IsDFVS (σ4.G_heap ceNodeTG) σ4.witnesses := by
    intro hdfvs
    have he01 : (⟨0, 0, 1⟩ : Edge ObjId SlotId) ∈
        (inducedSubgraph (σ4.G_heap ceNodeTG) (fun x => ¬ σ4.witnesses x)).edges :=
      mem_inducedSubgraph_edges.mpr ⟨by rw [hE4]; decide, hw4 0, hw4 1⟩
    have he10 : (⟨1, 0, 0⟩ : Edge ObjId SlotId) ∈
        (inducedSubgraph (σ4.G_heap ceNodeTG) (fun x => ¬ σ4.witnesses x)).edges :=
      mem_inducedSubgraph_edges.mpr ⟨by rw [hE4]; decide, hw4 1, hw4 0⟩
    exact hdfvs 0 (ReachPlus.step ⟨_, he01, rfl, rfl⟩ (ReachPlus.single ⟨_, he10, rfl, rfl⟩))
  exact ⟨hfresh0, hrc1, hin3, hnot_fresh3, hnot_dfvs4⟩

/-! ### 4.4.3 Guardrail B Counterexample: `Fresh` Receiver Self-Cycle (`x.next = x`) -/

/-- State `σ_B`: single fresh object `x = 0` (`rc = 1, inDeg = 0, roots = 1, hasWeak = false`), `W = ∅`. -/
def ceB_state : SafeState where
  liveIds := [0]
  liveIds_nodup := by decide
  heap := fun o =>
    if o = 0 then some ⟨0, 1, false, fun s => if s = 0 then some Val.null else none, false, false⟩
    else none
  heap_dom := fun o => by by_cases h : o = 0 <;> simp [h]
  roots := fun o => if o = 0 then 1 else 0
  weakIds := []
  weakIds_nodup := by decide
  weakCB := fun _ => none
  weakCB_dom := fun _ => by simp
  sNew := []
  sNew_nodup := by decide
  sOld := []
  sOld_nodup := by decide
  allocCtr := 0

/-- **Guardrail B Counterexample Theorem (`SPEC.md` §4.3)**:
    Object `x = 0` in `ceB_state` satisfies `WF` AND `gammaO _ _ (Val.ptr 0) .fresh` (`inDeg = 0, rc = 1`),
    yet eliding the barrier on self-store `x.next = x` (without `MayNotAlias`) closes the self-cycle
    `0 -> 0` with `W = ∅`, breaking `IsDFVS` and leaking `0` permanently upon `DropRoot(0)`. -/
theorem guardrail_B_fresh_self_cycle_unsound :
    let σ1 := execStoreCopy ceNodeTG ceB_state 0 0 (Val.ptr 0) .elide
    let σ2 := execDropRoot ceNodeTG σ1 0
    gammaO ceNodeTG ceB_state (Val.ptr 0) .fresh ∧
    ¬ IsDFVS (σ1.G_heap ceNodeTG) σ1.witnesses ∧
    SafeState.Unreachable ceNodeTG σ2 0 ∧
    (∀ w, ¬ σ2.witnesses w) := by
  intro σ1 σ2
  have hE0 : (ceB_state.G_heap ceNodeTG).edges = [] := by decide
  have hin0 : inDeg (ceB_state.G_heap ceNodeTG) 0 = 0 := by unfold inDeg; rw [hE0]; rfl
  have hfresh0 : gammaO ceNodeTG ceB_state (Val.ptr 0) .fresh := by
    intro o ho; cases ho
    exact ⟨⟨0, 1, false, fun s => if s = 0 then some Val.null else none, false, false⟩,
      by simp [ceB_state], rfl, rfl, hin0, rfl, rfl⟩
  have hE1 : (σ1.G_heap ceNodeTG).edges = [⟨0, 0, 0⟩] := by decide
  have hw1 : ∀ w, ¬ σ1.witnesses w := by
    intro w hw; rcases hw with h | h <;> cases h
  have hnot_dfvs : ¬ IsDFVS (σ1.G_heap ceNodeTG) σ1.witnesses := by
    intro hdfvs
    have he00 : (⟨0, 0, 0⟩ : Edge ObjId SlotId) ∈
        (inducedSubgraph (σ1.G_heap ceNodeTG) (fun x => ¬ σ1.witnesses x)).edges :=
      mem_inducedSubgraph_edges.mpr ⟨by rw [hE1]; decide, hw1 0, hw1 0⟩
    exact hdfvs 0 (ReachPlus.single ⟨_, he00, rfl, rfl⟩)
  have harc0 : σ2.isArc 0 = true := by decide
  have hroots2 : ∀ o, σ2.roots o = 0 := by
    intro o
    have hr := congrFun (execDropRoot_roots_eq ceNodeTG σ1 0) o
    rw [hr]
    by_cases h : o = 0 <;> simp [σ1, execStoreCopy, micro1_copy, micro2_loadOld,
      micro3_overwrite, micro4_releaseOld, micro5_witnessBarrier, SafeState.decRoot,
      SafeState.setRc, SafeState.setSlot, SafeState.updateObj, ceB_state, h]
  have hu0 : SafeState.Unreachable ceNodeTG σ2 0 := by
    refine ⟨harc0, fun hreach => ?_⟩
    obtain ⟨_, r0, hr0, _⟩ := hreach
    unfold SafeState.rootSupp at hr0
    have := hroots2 r0; omega
  have hw2 : ∀ w, ¬ σ2.witnesses w := by
    intro w hw
    have hsn : σ2.sNew = [] := by decide
    have hso : σ2.sOld = [] := by decide
    rcases hw with h | h
    · rw [hsn] at h; cases h
    · rw [hso] at h; cases h
  exact ⟨hfresh0, hnot_dfvs, hu0, hw2⟩

/-! ### 4.4.4 Single-Inheritance Unquantified `DiffScc` Counterexample (ADR 0015 §5.1) -/

/-- Underlying graph for `ceSubTG` (`Base = 0`, `Sub = 1`, `vTop = 2`). -/
def ceSubGraph : MultiGraph TypeId Unit where
  verts := [0, 1, 2]
  edges := [⟨0, (), 1⟩, ⟨1, (), 1⟩, ⟨2, (), 0⟩, ⟨2, (), 1⟩, ⟨2, (), 2⟩]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide

private theorem ceSubGraph_reach_one : ∀ w, Reach ceSubGraph 1 w → w = 1 := by
  have haux : ∀ a w, Reach ceSubGraph a w → a = 1 → w = 1 := by
    intro a w hr
    induction hr with
    | refl => exact id
    | step hadj _ ih =>
      intro ha; subst ha
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      simp only [ceSubGraph, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · simp at hsrc
      · exact ih hdst.symm
      · simp at hsrc
      · simp at hsrc
      · simp at hsrc
  intro w hr; exact haux 1 w hr rfl

private theorem ceSubGraph_reach_zero : ∀ w, Reach ceSubGraph 0 w → w = 0 ∨ w = 1 := by
  have haux : ∀ a w, Reach ceSubGraph a w → a = 0 → w = 0 ∨ w = 1 := by
    intro a w hr
    induction hr with
    | refl => intro ha; exact Or.inl ha
    | step hadj hr' _ =>
      intro ha; subst ha
      obtain ⟨e, he, hsrc, hdst⟩ := hadj
      simp only [ceSubGraph, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · cases hdst; exact Or.inr (ceSubGraph_reach_one _ hr')
      · simp at hsrc
      · simp at hsrc
      · simp at hsrc
      · simp at hsrc
  intro w hr; exact haux 0 w hr rfl

/-- Type graph for `class Base { next: Sub? }; class Sub : Base {}` (`Base = 0`, `Sub = 1`, `vTop = 2`):
    one-way subtype edge `0 -> 1` and field edge `1 -> 1`, NO reverse edge `1 -> 0`. -/
def ceSubTG : TypeGraph where
  graph := ceSubGraph
  vTop := 2
  vTop_mem := by decide
  universal_fanout := by
    intro v hv
    simp only [ceSubGraph, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨⟨2, (), 0⟩, by decide, rfl, rfl⟩
    · exact ⟨⟨2, (), 1⟩, by decide, rfl, rfl⟩
    · exact ⟨⟨2, (), 2⟩, by decide, rfl, rfl⟩
  isPrimLeaf := fun t => decide (t ≥ 3)
  primDepth := fun _ => 0
  isLeaf := fun t => decide (t ≥ 3)
  strongSlots := fun t => if t = 0 ∨ t = 1 then [0] else []
  strongSlots_nodup := fun t => by by_cases h : t = 0 ∨ t = 1 <;> simp [h]
  prim_zero_no_slots := fun t hprim _ => by
    have hne : ¬ (t = 0 ∨ t = 1) := by rintro (rfl | rfl) <;> simp at hprim
    simp [hne]
  alpha := fun t => if t = 0 then 0 else if t = 1 then 1 else 2
  alpha_mem := fun t _ => by
    by_cases h0 : t = 0
    · simp [ceSubGraph, h0]
    · by_cases h1 : t = 1 <;> simp [ceSubGraph, h0, h1]
  alpha_vTop := by decide
  superClass := fun t => if t = 1 then some 0 else none
  superClass_non_prim := fun sub base h => by
    by_cases h1 : sub = 1
    · subst h1; simp only [ite_true, Option.some.injEq] at h; subst h; decide
    · simp [h1] at h
  subtype_edge := fun sub base h => by
    by_cases h1 : sub = 1
    · subst h1; simp only [ite_true, Option.some.injEq] at h; subst h
      exact ⟨⟨0, (), 1⟩, by decide, rfl, rfl⟩
    · simp [h1] at h
  sccId := fun v => if v = 0 then 1 else if v = 1 then 2 else 0
  isCyclicScc := fun id => decide (id ≠ 1)
  scc_universal := by decide
  isCyclic_universal := by decide
  scc_spec := by
    intro u hu v hv
    simp only [ceSubGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
    · simp; rintro ⟨_, h10⟩; cases ceSubGraph_reach_one 0 h10
    · simp; rintro ⟨h02, _⟩; rcases ceSubGraph_reach_zero 2 h02 with h | h <;> cases h
    · simp; rintro ⟨h10, _⟩; cases ceSubGraph_reach_one 0 h10
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
    · simp; rintro ⟨h12, _⟩; cases ceSubGraph_reach_one 2 h12
    · simp; rintro ⟨_, h02⟩; rcases ceSubGraph_reach_zero 2 h02 with h | h <;> cases h
    · simp; rintro ⟨_, h12⟩; cases ceSubGraph_reach_one 2 h12
    · simp; exact ⟨Reach.refl _, Reach.refl _⟩
  isCyclic_spec := by
    intro u hu
    simp only [ceSubGraph, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · simp only [ite_true, show ¬((1 : SccId) ≠ 1) by decide, decide_false, Bool.false_eq_true, false_iff]
      intro hcyc
      cases hcyc with
      | single hadj =>
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        simp only [ceSubGraph, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> simp at hsrc hdst
      | step hadj hr =>
        obtain ⟨e, he, hsrc, hdst⟩ := hadj
        simp only [ceSubGraph, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · cases hdst; cases ceSubGraph_reach_one 0 hr.toReach
        · simp at hsrc
        · simp at hsrc
        · simp at hsrc
        · simp at hsrc
    · simp only [show (1 : TypeId) ≠ 0 by decide, ite_false, ite_true]
      exact ⟨fun _ => ReachPlus.single ⟨⟨1, (), 1⟩, show (⟨1, (), 1⟩ : Edge TypeId Unit) ∈ ceSubGraph.edges by decide, rfl, rfl⟩,
             fun _ => by decide⟩
    · simp only [show (2 : TypeId) ≠ 0 by decide, show (2 : TypeId) ≠ 1 by decide, ite_false]
      exact ⟨fun _ => ReachPlus.single ⟨⟨2, (), 2⟩, show (⟨2, (), 2⟩ : Edge TypeId Unit) ∈ ceSubGraph.edges by decide, rfl, rfl⟩,
             fun _ => by decide⟩
  prim_implies_leaf := fun _ h => h
  leaf_no_cyclic_reach := fun t hl hnp => by rw [hl] at hnp; cases hnp
  leaf_reach_closed := fun t₁ _ hl hnp => by rw [hl] at hnp; cases hnp

/-- **Necessity of Receiver Subtype Quantification (`SPEC.md` §4.2, ADR 0015 §5.1)**:
    In `ceSubTG` (`Base = 0`, `Sub = 1 <: Base`), `sccId Base = 1 ≠ 2 = sccId Sub` and `Base` is
    non-cyclic (`isCyclicScc (sccId Base) = false`) — so an UNQUANTIFIED check on static types
    `(T_rx = Base, T_val = Sub)` would falsely accept `DiffScc`! Yet the subtype-quantified check
    `∀ R' <: Base` inspects `R' = Sub <: Base` and rejects `DiffScc` because `Sub` is cyclic with
    `sccId Sub = sccId Sub`. -/
theorem unquantified_diffScc_unsound_on_inheritance :
    ceSubTG.IsSubtype 1 0 ∧
    ceSubTG.sccId (ceSubTG.alpha 0) ≠ ceSubTG.sccId (ceSubTG.alpha 1) ∧
    ceSubTG.isCyclicScc (ceSubTG.sccId (ceSubTG.alpha 0)) = false ∧
    ¬ (∀ R', ceSubTG.IsSubtype R' 0 → ceSubTG.isPrimLeaf R' = false →
        ¬ (ceSubTG.isCyclicScc (ceSubTG.sccId (ceSubTG.alpha R')) = true ∧
           ceSubTG.isCyclicScc (ceSubTG.sccId (ceSubTG.alpha 1)) = true ∧
           ceSubTG.sccId (ceSubTG.alpha R') = ceSubTG.sccId (ceSubTG.alpha 1))) := by
  have hsub10 : ceSubTG.IsSubtype 1 0 :=
    TypeGraph.IsSubtype.step rfl (TypeGraph.IsSubtype.refl 0)
  refine ⟨hsub10, by decide, by decide, fun hall => ?_⟩
  exact hall 1 hsub10 (by decide) ⟨by decide, by decide, rfl⟩

end GuardrailCounterexamples

end SSCC
