import SSCC.Heap
import SSCC.ReferenceCounting
import SSCC.BarrierElimination
import SSCC.Completeness

/-!
# SSCC.CoreIR — Core SSA/CFG Intermediate Representation, Operational Semantics, and Static Checker (`LowVerifier` R1–R8)

Phase 6B Direction 3 (ECOOP Core Pillar): bridges the abstraction gap between Tier 1
(`BarrierElimination.lean` semantic predicates `gammaO`, `gammaR`, `MayNotAliasEvidence`,
`AcyclicWitnessEvidence`) and Tier 2 (`LowVerifier` R1–R8 in `crates/talqor/src/mir/low.rs`).

## Module Contents
1. **Closed-World Field Layout Schema (`FieldSchema TG`) & Static Types (`StaticTy`)**:
   Connects nominal class/field typing (with ADR 0015 single-inheritance prefix invariance and
   universal `openAny`/`v_top` fallback) directly to `TypeGraph` in `Heap.lean`.
2. **Core SSA/CFG IR Syntax (`CoreOp`, `Inst`, `Terminator`, `Block`, `CoreFunction`)**:
   Covers `Alloc`, `Copy` (zero-cost SSA alias), `Move`, `Borrow`, `Retain`, `Release`,
   `FieldStore` (`Copy | Move` × `Barrier | Elide(witness)`), `FieldLoad`, `ClearSlot`,
   `WeakDowngrade`, `WeakUpgrade`, `WeakRelease`, `ScalarOp`, `Call` (full `CallAbi`:
   `ParamOwnership`, `ReturnOwnership`, `ArgumentAccess`, `returnsFresh`), `ZeroInit`,
   `Jump`/`CondBranch` (with block arguments / phi nodes), and `Ret`, plus explicit
   `effectIn`/`effectOut` tokens (`MidEffectFlow`).
3. **Small-Step Safe-Point Operational Semantics (`ExecState`, `CoreStep`, `CoreTrace`)**:
   Directly reuses `SafeState` (`Heap.lean`), `execAlloc`, `execAddRoot`, `execDropRoot`,
   `execStoreCopy`, `execStoreMove`, `execStoreMoveNullOrOOB`, `execClearSlot`,
   `execWeakDowngrade`, `execWeakUpgrade`, `execWeakRelease` (`ReferenceCounting.lean`),
   and `minorGC`/`majorGC` (`Collector.lean`). Parameterized by `elideMode : Bool`
   (`true` = honor checked `Elide(w)`; `false` = force `Barrier` on all stores) and an
   explicit `CallOracle` interface (zero extra Lean assumptions).
4. **Computable Static Core-IR Verifier (`checkFunction : Bool`) Modeling `LowVerifier` R1–R8**:
   - CFG / SSA dominance / acyclic copy-alias / static type & field-layout well-formedness,
   - **R1**: witness binding, strong pointer receiver, exact effect-token match (`effectIn`),
   - **R2**: subtype-quantified `DiffScc` over all closed subtypes `R' <: T_rx` rejecting `SCC_ID_UNIVERSAL`,
   - **R3**: `LeafVal` (null, scalar, weak, or `TG.isLeaf` nominal type; rejects `openAny`),
   - **R4**: dominating fresh producer (`Alloc` / `ReturnOwnership.fresh` call) + CFG-wide
     non-escape (`valueUnescapedBetween(..., allowWriteInPlace := false)`),
   - **R5**: `UniqueOwnedDisjoint` from `MoveUnique` param or dominating fresh producer +
     non-escape (`valueUnescapedBetween(..., allowWriteInPlace := true)`),
   - **R6**: unconditional rejection of `Borrowed` params, `ZeroInit`, and `BlockParam` phis,
   - **R7**: all 4 `MayNotAliasReason` rules (`NullOrDisjointTypes`, `ReceiverFreshAfterValue`,
     `ValueFreshAfterReceiver`, `UniqueReceiverDistinctOwner` Pigeonhole check),
   - **R8 & R8c**: ownership linearity certificate (`LinState`) preventing use-after-consume,
     double-consume, moving unretained `Borrowed`, `MoveUnique` argument aliasing, and dangling
     borrowed uses/receivers (guaranteeing both `StoreMove` root precondition and E4 receiver anchoring).

Kernel-verified using only standard Lean 4 core logic (no proof holes or extra assumptions).
-/

namespace SSCC.CoreIR

open SSCC

/-! ## 1. Identifiers, Static Types, Closed-World Field Schema, and Subtype Decidability -/

abbrev BlockId := Nat
abbrev RegId := Nat
abbrev FuncId := Nat
abbrev EffectId := Nat

/-- Static Core-IR types (`StaticTy`) connecting closed nominal types in `TypeGraph` to
    scalars, `null`, open/dynamic `openAny` (`v_top`), and typed weak handles. -/
inductive StaticTy where
  | scalar
  | nullTy
  | nominal (ty : TypeId)
  | openAny
  | weak (target : Option TypeId)
  deriving DecidableEq, Repr

/-- Whether a static type denotes a strong ARC-tracked heap pointer (`nominal` or `openAny`). -/
def StaticTy.isStrongPtr : StaticTy → Bool
  | .nominal _ | .openAny => true
  | _ => false

/-- Core-IR runtime value (extends `Heap.Val` with concrete `Int` scalars for branch/output
    observability and `WeakId` handles for `WeakDowngrade`/`WeakUpgrade`/`WeakRelease`). -/
inductive CoreVal where
  | null
  | ptr (o : ObjId)
  | scalar (n : Int)
  | weak (cb : WeakId)
  deriving DecidableEq, Repr

/-- Projection of a `CoreVal` into a `Heap.Val` stored in strong heap slots. -/
def CoreVal.toHeapVal : CoreVal → Val
  | .null => .null
  | .ptr o => .ptr o
  | .scalar _ => .scalar
  | .weak _ => .scalar

/-- Transitivity of single-inheritance subtyping (`TypeGraph.IsSubtype`). -/
theorem isSubtype_trans {TG : TypeGraph} {a b c : TypeId}
    (h1 : TG.IsSubtype a b) (h2 : TG.IsSubtype b c) : TG.IsSubtype a c := by
  induction h1 with
  | refl => exact h2
  | step hsup _ ih => exact TypeGraph.IsSubtype.step hsup (ih h2)

/-- Computable fuel-bounded nominal subtype check walking `TG.superClass`. -/
def isSubtypeBool (TG : TypeGraph) : Nat → TypeId → TypeId → Bool
  | 0, sub, base => sub == base
  | fuel + 1, sub, base =>
    if sub == base then true
    else match TG.superClass sub with
      | none => false
      | some mid => isSubtypeBool TG fuel mid base

theorem isSubtypeBool_sound {TG : TypeGraph} :
    ∀ fuel sub base, isSubtypeBool TG fuel sub base = true → TG.IsSubtype sub base := by
  intro fuel
  induction fuel with
  | zero =>
    intro sub base h
    simp only [isSubtypeBool, beq_iff_eq] at h
    subst h
    exact TypeGraph.IsSubtype.refl _
  | succ fuel ih =>
    intro sub base h
    unfold isSubtypeBool at h
    by_cases heq : sub == base
    · have h' : sub = base := beq_iff_eq.mp heq
      subst h'
      exact TypeGraph.IsSubtype.refl _
    · simp only [heq, Bool.false_eq_true, ite_false] at h
      cases hsup : TG.superClass sub with
      | none => rw [hsup] at h; cases h
      | some mid =>
        rw [hsup] at h
        exact TypeGraph.IsSubtype.step hsup (ih mid base h)

/-- Static subtyping relation `T1 <: T2` on `StaticTy`. -/
def SubStaticTy (TG : TypeGraph) : StaticTy → StaticTy → Prop
  | .scalar, .scalar => True
  | .nullTy, .nullTy => True
  | .nullTy, .nominal _ => True
  | .nullTy, .openAny => True
  | .nominal t1, .nominal t2 => TG.IsSubtype t1 t2
  | .nominal _, .openAny => True
  | .openAny, .openAny => True
  | .weak wt1, .weak wt2 => wt1 = wt2
  | _, _ => False

/-- Computable static subtyping check parameterized by `maxSubDepth`. -/
def subStaticTyBool (TG : TypeGraph) (maxSubDepth : Nat) : StaticTy → StaticTy → Bool
  | .scalar, .scalar => true
  | .nullTy, .nullTy => true
  | .nullTy, .nominal _ => true
  | .nullTy, .openAny => true
  | .nominal t1, .nominal t2 => isSubtypeBool TG maxSubDepth t1 t2
  | .nominal _, .openAny => true
  | .openAny, .openAny => true
  | .weak wt1, .weak wt2 => wt1 == wt2
  | _, _ => false

theorem subStaticTyBool_sound {TG : TypeGraph} {d : Nat} {T1 T2 : StaticTy}
    (h : subStaticTyBool TG d T1 T2 = true) : SubStaticTy TG T1 T2 := by
  cases T1 <;> cases T2 <;> simp only [subStaticTyBool, SubStaticTy] at h ⊢
  all_goals first
    | trivial
    | cases h
    | exact isSubtypeBool_sound d _ _ h
    | exact beq_iff_eq.mp h

/-- Closed-world field layout schema (`MirTypeLayout` + `verify_type_layouts` + `compute_type_sccs`
    contract from `SPEC.md` §4.4.2 row 1). Every assumption here is an explicit field — zero axioms. -/
structure FieldSchema (TG : TypeGraph) where
  /-- Closed finite list of all declared nominal non-universal types (`type_layouts.keys()`). -/
  allNominalTypes : List TypeId
  /-- Maximum inheritance chain depth (finite acyclic `super_class` forest). -/
  maxSubDepth : Nat
  /-- Completeness of `isSubtypeBool` up to `maxSubDepth`. -/
  subtype_complete : ∀ sub base, TG.IsSubtype sub base → isSubtypeBool TG maxSubDepth sub base = true
  /-- Closed-world subclass enumeration: every non-primitive subtype `R' <: T_rx` of a declared
      nominal type `T_rx ∈ allNominalTypes` belongs to `allNominalTypes`. -/
  closed_subtypes_mem : ∀ R' T_rx,
    T_rx ∈ allNominalTypes → TG.IsSubtype R' T_rx → TG.isPrimLeaf R' = false → R' ∈ allNominalTypes
  /-- Declared strong-slot static types for each `TypeId`. -/
  slotTy : TypeId → SlotId → Option StaticTy
  /-- Slot map domain agrees with `TG.strongSlots`. -/
  slotTy_dom : ∀ t s, (slotTy t s).isSome ↔ s ∈ TG.strongSlots t
  /-- Single-inheritance prefix invariance (`verify_type_layouts`, ADR 0015):
      subclasses inherit every strong slot of their superclass with identical declared type. -/
  slotTy_inherit : ∀ sub base s T,
    TG.IsSubtype sub base → slotTy base s = some T → slotTy sub s = some T
  /-- Primitive-leaf nesting depth decreases strictly across strong slots (`SPEC.md` §1.2(1)). -/
  prim_slot_depth : ∀ t s T_slot,
    TG.isPrimLeaf t = true → slotTy t s = some (.nominal T_slot) →
    TG.isPrimLeaf T_slot = true ∧ TG.primDepth T_slot < TG.primDepth t
  /-- Primitive leaves cannot declare `openAny` strong slots. -/
  prim_no_open_slot : ∀ t s,
    TG.isPrimLeaf t = true → slotTy t s ≠ some .openAny
  /-- Faithfulness of `G_T` edges to declared nominal non-primitive strong slots. -/
  nonprim_slot_edge : ∀ t s T_slot,
    TG.isPrimLeaf t = false → slotTy t s = some (.nominal T_slot) →
    TG.isPrimLeaf T_slot = false →
    Adj TG.graph (TG.alpha t) (TG.alpha T_slot)
  /-- Faithfulness of `G_T` edges to declared `openAny` strong slots (maps to `v_top`). -/
  open_slot_edge : ∀ t s,
    TG.isPrimLeaf t = false → slotTy t s = some .openAny →
    Adj TG.graph (TG.alpha t) TG.vTop
  /-- Any type declaring a non-primitive nominal strong slot is itself non-primitive. -/
  nonprim_slot_src_nonprim : ∀ t s T_slot,
    slotTy t s = some (.nominal T_slot) → TG.isPrimLeaf T_slot = false → TG.isPrimLeaf t = false
  /-- Primitive leaf types have no distinct nominal subclasses (`superClass_non_prim`). -/
  prim_subtype_eq : ∀ sub base,
    TG.isPrimLeaf base = true → TG.IsSubtype sub base → sub = base

/-- Runtime static-typing judgment `ValHasStaticTy TG σ weakTys v T`:
    value `v` dynamically inhabits static type `T` at safe-point state `σ`. -/
def ValHasStaticTy (TG : TypeGraph) (σ : SafeState) (weakTys : WeakId → Option TypeId) :
    CoreVal → StaticTy → Prop
  | .scalar _, .scalar => True
  | .null, .nullTy => True
  | .null, .nominal _ => True
  | .null, .openAny => True
  | .ptr o, .nominal T => ∃ r, σ.heap o = some r ∧ TG.IsSubtype r.ty T
  | .ptr o, .openAny => ∃ r, σ.heap o = some r
  | .weak cb, .weak wt => cb ∈ σ.weakIds ∧ weakTys cb = wt
  | _, _ => False

theorem valHasStaticTy_sub {TG : TypeGraph} {σ : SafeState} {wT : WeakId → Option TypeId}
    {v : CoreVal} {T1 T2 : StaticTy}
    (hv : ValHasStaticTy TG σ wT v T1) (hsub : SubStaticTy TG T1 T2) :
    ValHasStaticTy TG σ wT v T2 := by
  cases v <;> cases T1 <;> cases T2 <;> simp only [ValHasStaticTy, SubStaticTy] at hv hsub ⊢
  all_goals first
    | trivial
    | exact False.elim hv
    | exact False.elim hsub
    | (obtain ⟨r, hr, hst⟩ := hv; exact ⟨r, hr, isSubtype_trans hst hsub⟩)
    | (obtain ⟨r, hr, _⟩ := hv; exact ⟨r, hr⟩)
    | (subst hsub; exact hv)

/-- Under a closed-world `FieldSchema TG`, static subtyping of `T_val <: slotTy(T_rx, s)`
    guarantees `StoreTypeCompat TG σ u y` preserving `(I6)`. -/
theorem fieldSchema_storeTypeCompat {TG : TypeGraph} (FS : FieldSchema TG)
    {σ : SafeState} {wT : WeakId → Option TypeId} {u : ObjId} {T_rx T_val T_slot : StaticTy}
    {s : SlotId} {y : CoreVal}
    (hTrx : T_rx = .nominal T_rx_id)
    (hu_ty : ValHasStaticTy TG σ wT (.ptr u) T_rx)
    (hslot : FS.slotTy T_rx_id s = some T_slot)
    (hy_ty : ValHasStaticTy TG σ wT y T_val)
    (hsub : SubStaticTy TG T_val T_slot) :
    StoreTypeCompat TG σ u y.toHeapVal := by
  subst hTrx
  obtain ⟨ru0, hru0, hsub_u⟩ := hu_ty
  have hy_slot : ValHasStaticTy TG σ wT y T_slot := valHasStaticTy_sub hy_ty hsub
  intro ru v rv hru hy_eq hrv
  have hru_eq : ru0 = ru := Option.some.inj (hru0.symm.trans hru)
  subst ru0
  have hy_ptr : y = .ptr v := by
    cases y with
    | ptr v' => simp [CoreVal.toHeapVal] at hy_eq; subst hy_eq; rfl
    | null => simp [CoreVal.toHeapVal] at hy_eq
    | scalar _ => simp [CoreVal.toHeapVal] at hy_eq
    | weak _ => simp [CoreVal.toHeapVal] at hy_eq
  subst hy_ptr
  have hslot_ru : FS.slotTy ru.ty s = some T_slot := FS.slotTy_inherit ru.ty T_rx_id s T_slot hsub_u hslot
  cases T_slot with
  | scalar => simp [ValHasStaticTy] at hy_slot
  | nullTy => simp [ValHasStaticTy] at hy_slot
  | weak _ => simp [ValHasStaticTy] at hy_slot
  | openAny =>
    constructor
    · intro hprim_u
      exact absurd hslot_ru (FS.prim_no_open_slot ru.ty s hprim_u)
    · intro hnp_v
      have hnp_u : TG.isPrimLeaf ru.ty = false := by
        cases h : TG.isPrimLeaf ru.ty with
        | false => rfl
        | true => exact absurd hslot_ru (FS.prim_no_open_slot ru.ty s h)
      exact ⟨hnp_u, TG.vTop, TG.vTop_mem, FS.open_slot_edge ru.ty s hnp_u hslot_ru, Or.inl rfl⟩
  | nominal ts =>
    obtain ⟨rv0, hrv0, hsub_v⟩ := hy_slot
    rw [hrv] at hrv0; cases hrv0
    constructor
    · intro hprim_u
      have ⟨hprim_ts, hdep⟩ := FS.prim_slot_depth ru.ty s ts hprim_u hslot_ru
      have hrv_eq : rv.ty = ts := FS.prim_subtype_eq rv.ty ts hprim_ts hsub_v
      exact ⟨hrv_eq ▸ hprim_ts, hrv_eq ▸ hdep⟩
    · intro hnp_v
      have hnp_ts : TG.isPrimLeaf ts = false := by
        cases h : TG.isPrimLeaf ts with
        | false => rfl
        | true =>
          have heq := FS.prim_subtype_eq rv.ty ts h hsub_v
          rw [heq, h] at hnp_v; cases hnp_v
      have hnp_u : TG.isPrimLeaf ru.ty = false :=
        FS.nonprim_slot_src_nonprim ru.ty s ts hslot_ru hnp_ts
      exact ⟨hnp_u, TG.alpha ts, TG.alpha_mem ts hnp_ts,
             FS.nonprim_slot_edge ru.ty s ts hnp_u hslot_ru hnp_ts,
             Or.inr (Or.inr ⟨rv.ty, ts, rfl, rfl, hsub_v⟩)⟩

/-! ## 2. Core SSA/CFG IR Syntax (`CoreOp`, `AcyclicStoreWitness`, `CallAbi`, `CoreFunction`) -/

/-- Program location `(block, index)` identifying an instruction in a function. -/
structure InstLoc where
  block : BlockId
  index : Nat
  deriving DecidableEq, Repr

/-- Operand of a Core-IR instruction or terminator. -/
inductive Operand where
  | reg (r : RegId)
  | constNull
  | constScalar (n : Int)
  deriving DecidableEq, Repr

/-- Pure scalar binary operator (for concrete branch conditions and observable scalar outputs). -/
inductive ScalarBinOp where
  | add
  | sub
  | eq
  | lt
  deriving DecidableEq, Repr

def ScalarBinOp.eval : ScalarBinOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .eq, a, b => if a == b then 1 else 0
  | .lt, a, b => if a < b then 1 else 0

/-- Store ownership transfer mode (`StoreCopy` vs `StoreMove`). -/
inductive StoreMode where
  | copy
  | move
  deriving DecidableEq, Repr

/-- All four static `MayNotAliasReason` proof rules (`low.rs:3947-4080`, R7, Guardrail B). -/
inductive MayNotAliasReason where
  | nullOrDisjointTypes
  | receiverFreshAfterValue
  | valueFreshAfterReceiver
  | uniqueReceiverDistinctOwner
  deriving DecidableEq, Repr

/-- All four static `AcyclicWitnessReason` rules (`low.rs:3614-3924`, R2–R7). -/
inductive AcyclicWitnessReason where
  | leafVal
  | diffScc (rxScc valScc : SccId) (rxCyclic valCyclic : Bool)
  | freshDisjoint (allocSite : InstLoc) (nonAlias : MayNotAliasReason)
  | uniqueOwnedDisjoint (nonAlias : MayNotAliasReason)
  deriving DecidableEq, Repr

/-- Static acyclic store witness attached to an elided `FieldStore` (`low.rs:3483-3611`, R1). -/
structure AcyclicStoreWitness where
  receiver : Operand
  value : Operand
  effectToken : EffectId
  reason : AcyclicWitnessReason
  deriving DecidableEq, Repr

/-- Barrier policy annotation on a `FieldStore` instruction. -/
inductive StoreAnnotation where
  | barrier
  | elide (witness : AcyclicStoreWitness)
  deriving DecidableEq, Repr

/-- Parameter ownership convention (`call_summary.rs`, `low.rs`, `SPEC.md` §4.4.2). -/
inductive ParamOwnership where
  | borrowed
  | move
  | moveUnique
  deriving DecidableEq, Repr

/-- Return ownership convention (`call_summary.rs`, `low.rs`, `SPEC.md` §4.4.2). -/
inductive ReturnOwnership where
  | owned
  | fresh
  | borrowed (paramIdx : Option Nat)
  deriving DecidableEq, Repr

/-- Callee argument-access summary (`call_summary.rs`, `low.rs:7133-7151`, `SPEC.md` §4.4.2). -/
inductive ArgumentAccess where
  | none
  | read
  | write
  | readWrite
  | capture
  deriving DecidableEq, Repr

/-- Full call-site ABI contract (`CallAbi`, `SPEC.md` §4.4.2). -/
structure CallAbi where
  paramOwnership : List ParamOwnership
  returnOwnership : ReturnOwnership
  argumentAccess : List ArgumentAccess
  returnsFresh : Bool
  deriving DecidableEq, Repr

/-- Core-IR operations covering all LowMIR ownership, store, load, weak, call, and scalar primitives. -/
inductive CoreOp where
  | alloc (ty : TypeId)
  | copy (src : Operand)
  | move (src : Operand)
  | borrow (src : Operand)
  | retain (src : Operand)
  | release (src : Operand)
  | fieldStore (recv : Operand) (slot : SlotId) (val : Operand) (mode : StoreMode) (ann : StoreAnnotation)
  | fieldLoad (recv : Operand) (slot : SlotId)
  | borrowFieldLoad (recv : Operand) (slot : SlotId)
  | clearSlot (recv : Operand) (slot : SlotId)
  | weakDowngrade (src : Operand)
  | weakUpgrade (weakHandle : Operand)
  | weakRelease (weakHandle : Operand)
  | scalarOp (binop : ScalarBinOp) (lhs rhs : Operand)
  | call (callee : FuncId) (args : List Operand) (abi : CallAbi)
  | zeroInit
  deriving DecidableEq, Repr

/-- Core-IR SSA instruction with optional destination register and explicit effect-token chain. -/
structure Inst where
  dst : Option RegId
  dstTy : StaticTy
  op : CoreOp
  effectIn : EffectId
  effectOut : EffectId
  deriving DecidableEq, Repr

/-- Block terminator (unconditional jump, conditional branch with block args / phi nodes, or return). -/
inductive Terminator where
  | jump (target : BlockId) (args : List Operand)
  | condBranch (cond : Operand) (tTarget : BlockId) (tArgs : List Operand)
      (fTarget : BlockId) (fArgs : List Operand)
  | ret (val : Operand)
  deriving DecidableEq, Repr

/-- Function parameter declaration. -/
structure ParamDecl where
  reg : RegId
  ty : StaticTy
  own : ParamOwnership
  deriving DecidableEq, Repr

/-- Basic-block phi parameter declaration (`LowBlockParam`). -/
structure BlockParam where
  reg : RegId
  ty : StaticTy
  own : ParamOwnership
  deriving DecidableEq, Repr

/-- Basic block in SSA-with-block-arguments form. -/
structure Block where
  params : List BlockParam
  insts : List Inst
  term : Terminator
  deriving DecidableEq, Repr

/-- Static defining site of an SSA register (`LowValueDefinition`). -/
inductive RegDef where
  | param (idx : Nat)
  | blockParam (blk : BlockId) (idx : Nat)
  | inst (loc : InstLoc)
  | zeroInit
  deriving DecidableEq, Repr

/-- R8 linearity state per canonical SSA root (`LinState` in `low.rs:7179-7209`, extended with
    `.uninit` to track uninitialized / safely-redefinable loop-local slots with `ownedMult = 0`). -/
inductive LinState where
  | uninit
  | owned (count : Nat)
  | borrowed (extra : Nat)
  | consumed
  | severed
  | maybeConsumed
  deriving DecidableEq, Repr

/-- Zero-multiplicity (`ownedMult = 0`) sublattice predicate `Z_0 = {uninit, consumed, borrowed 0, severed}`. -/
def LinState.isZeroMult : LinState → Bool
  | .uninit | .consumed | .borrowed 0 | .severed => true
  | _ => false

/-- Lattice join on `LinState` preserving exact root multiplicity on all usable/redefinable states:
    `uninit` and `consumed` join to `consumed`; any other distinct pair in `Z_0`
    (`{uninit, consumed, borrowed 0, severed}`) joins to `severed` (unusable, safely redefinable,
    `ownedMult = 0`); any distinct pair outside `Z_0` joins to `maybeConsumed`. -/
def LinState.join : LinState → LinState → LinState
  | a, b =>
    if a == b then a
    else match a, b with
      | .uninit, .consumed | .consumed, .uninit => .consumed
      | _, _ =>
        if a.isZeroMult && b.isZeroMult then .severed
        else .maybeConsumed

/-- Lattice order `a ⊑ b` on `LinState` (`a.join b = b`). -/
def LinState.le (a b : LinState) : Bool :=
  a.join b == b

/-- Core-IR function with embedded dominator and R8 linearity certificates (independently
    re-checked by `checkFunction`). -/
structure CoreFunction where
  params : List ParamDecl
  retTy : StaticTy
  retOwn : ReturnOwnership
  blocks : List Block
  numRegs : Nat
  regTy : RegId → StaticTy
  regDef : RegId → Option RegDef
  dom : BlockId → List BlockId
  linIn : BlockId → RegId → LinState

namespace CoreFunction

def getBlock? (fn : CoreFunction) (b : BlockId) : Option Block :=
  fn.blocks[b]?

def getInst? (fn : CoreFunction) (loc : InstLoc) : Option Inst :=
  match fn.blocks[loc.block]? with
  | some blk => blk.insts[loc.index]?
  | none => none

def opTy (fn : CoreFunction) : Operand → StaticTy
  | .reg r => fn.regTy r
  | .constNull => .nullTy
  | .constScalar _ => .scalar

def termSuccs : Terminator → List BlockId
  | .jump t _ => [t]
  | .condBranch _ t _ f _ => [t, f]
  | .ret _ => []

def termEdges : Terminator → List (BlockId × List Operand)
  | .jump t args => [(t, args)]
  | .condBranch _ t tArgs f fArgs => [(t, tArgs), (f, fArgs)]
  | .ret _ => []

def blockSuccs (fn : CoreFunction) (b : BlockId) : List BlockId :=
  match fn.blocks[b]? with
  | some blk => termSuccs blk.term
  | none => []

def blockEdges (fn : CoreFunction) (b : BlockId) : List (BlockId × List Operand) :=
  match fn.blocks[b]? with
  | some blk => termEdges blk.term
  | none => []

/-- Single step of `Copy`-alias chasing (`low.rs:6328-6354`). -/
def stepCopyAlias (fn : CoreFunction) (r : RegId) : Option RegId :=
  match fn.regDef r with
  | some (.inst loc) =>
    match fn.getInst? loc with
    | some inst =>
      match inst.op with
      | .copy (.reg src) => some src
      | _ => none
    | none => none
  | _ => none

def stripCopyFuel (fn : CoreFunction) : Nat → RegId → RegId
  | 0, r => r
  | fuel + 1, r =>
    match fn.stepCopyAlias r with
    | some src => fn.stripCopyFuel fuel src
    | none => r

/-- Canonical non-`Copy` SSA root register (`strip_copy_aliases`). -/
def stripCopyAliases (fn : CoreFunction) (r : RegId) : RegId :=
  fn.stripCopyFuel fn.numRegs r

/-- True iff `r` shares canonical `Copy`-alias root with `root`. -/
def isCopyAliasOf (fn : CoreFunction) (root r : RegId) : Bool :=
  fn.stripCopyAliases r == fn.stripCopyAliases root

def opInAliases (fn : CoreFunction) (root : RegId) : Operand → Bool
  | .reg r => fn.isCopyAliasOf root r
  | _ => false

/-- Mirrors `may_copy_alias` (`low.rs:6356-6366`). -/
def mayCopyAlias (fn : CoreFunction) (a b : Operand) : Bool :=
  if a == b then true
  else match a, b with
    | .reg ra, .reg rb => fn.stripCopyAliases ra == fn.stripCopyAliases rb
    | _, _ => false

/-- Single step of same-object aliasing (`Copy` or `Borrow`, excluding `BorrowFieldLoad`/`Call`).
    Used for E4 `StoreMove` self-store anchoring (`r1 := borrow r0; fieldStore r1 slot r0 .move`). -/
def stepSameObjAlias (fn : CoreFunction) (r : RegId) : Option RegId :=
  match fn.regDef r with
  | some (.inst loc) =>
    match fn.getInst? loc with
    | some inst =>
      match inst.op with
      | .copy (.reg src) | .borrow (.reg src) => some src
      | _ => none
    | none => none
  | _ => none

def stripSameObjFuel (fn : CoreFunction) : Nat → RegId → RegId
  | 0, r => r
  | fuel + 1, r =>
    match fn.stepSameObjAlias r with
    | some src => fn.stripSameObjFuel fuel src
    | none => r

/-- True iff `a` and `b` are statically guaranteed to evaluate to the identical object via
    `Copy`/`Borrow` alias chains (never crossing `BorrowFieldLoad` or `Call`). -/
def maySameObjAlias (fn : CoreFunction) (a b : Operand) : Bool :=
  if a == b then true
  else match a, b with
    | .reg ra, .reg rb =>
      fn.stripSameObjFuel fn.numRegs ra == fn.stripSameObjFuel fn.numRegs rb
    | _, _ => false

/-- Canonical slot-borrow provenance: returns `some (canonRecv, slot)` iff `r` is defined by
    `CoreOp.borrowFieldLoad (.reg recv) slot`. -/
def slotBorrowOf (fn : CoreFunction) (r : RegId) : Option (RegId × SlotId) :=
  let root := fn.stripCopyAliases r
  match fn.regDef root with
  | some (.inst loc) =>
    match fn.getInst? loc with
    | some inst =>
      match inst.op with
      | .borrowFieldLoad (.reg recv) slot => some (fn.stripCopyAliases recv, slot)
      | _ => none
    | none => none
  | _ => none

/-- Immediate local borrow anchor of a canonical register (`Borrow(src)`, `BorrowFieldLoad(recv, _)`,
    or `Call` returning `ReturnOwnership.borrowed (some k)`), mirroring `borrowed_root_of`. -/
def borrowAnchorOf (fn : CoreFunction) (r : RegId) : Option RegId :=
  let root := fn.stripCopyAliases r
  match fn.regDef root with
  | some (.inst loc) =>
    match fn.getInst? loc with
    | some inst =>
      match inst.op with
      | .borrow (.reg src) => some (fn.stripCopyAliases src)
      | .borrowFieldLoad (.reg recv) _ => some (fn.stripCopyAliases recv)
      | .call _ args abi =>
        match abi.returnOwnership with
        | .borrowed (some k) =>
          match args[k]? with
          | some (.reg a) => some (fn.stripCopyAliases a)
          | _ => none
        | _ => none
      | _ => none
    | none => none
  | _ => none

/-- Whether a canonical register is directly pinned by an external caller root
    (`Borrowed` function parameter or `Call` returning `ReturnOwnership.borrowed none`). -/
def isDirectExtPinnedDef (fn : CoreFunction) (root : RegId) : Bool :=
  match fn.regDef root with
  | some (.param idx) =>
    match fn.params[idx]? with
    | some p => p.own == .borrowed
    | none => false
  | some (.inst loc) =>
    match fn.getInst? loc with
    | some inst =>
      match inst.op with
      | .call _ _ abi => abi.returnOwnership == .borrowed none
      | _ => false
    | none => false
  | _ => false

/-- Initial candidate set for the greatest fixed point of externally-pinned `.borrowed` `BlockParam`s. -/
def initExtPinnedBPCand (fn : CoreFunction) : List RegId :=
  fn.blocks.flatMap fun b =>
    (b.params.filter fun bp => bp.own == .borrowed).map fun bp => bp.reg

/-- Greatest-fixed-point step predicate for an externally-pinned `.borrowed` `BlockParam` register `r`:
    every incoming branch edge to `(blk, idx)` passes `.constNull` or a register whose canonical root
    is directly externally pinned or still in `cand`. -/
def extPinnedBPValid (fn : CoreFunction) (cand : List RegId) (r : RegId) : Bool :=
  match fn.regDef r with
  | some (.blockParam blk idx) =>
    match fn.blocks[blk]? with
    | some b =>
      match b.params[idx]? with
      | some bp =>
        bp.own == .borrowed &&
        (List.range fn.blocks.length).all fun pred =>
          (fn.blockEdges pred).all fun (tgt, args) =>
            if tgt == blk then
              match args[idx]? with
              | some .constNull => true
              | some (.reg a) =>
                let ra := fn.stripCopyAliases a
                fn.isDirectExtPinnedDef ra || cand.contains ra
              | _ => false
            else true
      | none => false
    | none => false
  | _ => false

def stepExtPinnedBPs (fn : CoreFunction) (cand : List RegId) : List RegId :=
  cand.filter (fn.extPinnedBPValid cand)

def iterExtPinnedBPs (fn : CoreFunction) : Nat → List RegId → List RegId
  | 0, cand => cand
  | n + 1, cand => fn.iterExtPinnedBPs n (fn.stepExtPinnedBPs cand)

/-- Greatest fixed point of externally-pinned `.borrowed` `BlockParam` registers, guarded by an
    explicit post-iteration closure check (`if closed then candFinal else []`). -/
def extPinnedBPs (fn : CoreFunction) : List RegId :=
  let candFinal := fn.iterExtPinnedBPs (fn.blocks.length + 1) fn.initExtPinnedBPCand
  if candFinal.all (fn.extPinnedBPValid candFinal) then candFinal else []

/-- Whether a register is statically pinned by an external caller root (`Borrowed` param,
    `Call` returning `Borrowed none`, or greatest-fixed-point externally-pinned `Borrowed` block param). -/
def isExtPinnedBorrowDef (fn : CoreFunction) (root : RegId) : Bool :=
  fn.isDirectExtPinnedDef root || fn.extPinnedBPs.contains root

/-- Whether a register is a Tier-2 local phi-borrow (`Borrowed` `BlockParam` not externally pinned). -/
def isPhiBorrowDef (fn : CoreFunction) (root : RegId) : Bool :=
  let r := fn.stripCopyAliases root
  match fn.regDef r with
  | some (.blockParam blk idx) =>
    match fn.blocks[blk]? with
    | some b =>
      match b.params[idx]? with
      | some bp => bp.own == .borrowed && !fn.isExtPinnedBorrowDef r
      | none => false
    | none => false
  | _ => false

/-- Whether `loc_d` strictly dominates `loc_s` (`low.rs:6471-6483`). -/
def strictlyDominates (fn : CoreFunction) (d s : InstLoc) : Bool :=
  if d.block == s.block then d.index < s.index
  else (fn.dom s.block).contains d.block

/-- Whether a canonical register `root` is a zero-initialized null register
    (either `RegDef.zeroInit` or defined by `CoreOp.zeroInit`, rejected by R6). -/
def isZeroInitReg (fn : CoreFunction) (root : RegId) : Bool :=
  match fn.regDef root with
  | some .zeroInit => true
  | some (.inst loc) =>
    match fn.getInst? loc with
    | some inst => inst.op == .zeroInit
    | none => false
  | _ => false

/-- Whether a canonical register `root` is linear-ownership tracked by R8 (`is_linear_tracked_root`
    in `low.rs:5028-5067`: strong pointer type and not `ZeroInit`). -/
def isTrackedRoot (fn : CoreFunction) (root : RegId) : Bool :=
  (fn.regTy root).isStrongPtr && !fn.isZeroInitReg root

/-- Whether an instruction is a fresh heap producer (`Alloc` or `Call` with `Fresh` return,
    mirroring `is_fresh_alloc_instruction` in `low.rs:6916-6935`). -/
def isFreshProducerInst (inst : Inst) : Bool :=
  match inst.op with
  | .alloc _ => true
  | .call _ _ abi => abi.returnsFresh && (abi.returnOwnership == .fresh)
  | _ => false

/-- Whether operand `op` is defined strictly before instruction location `ref`
    (`operand_defined_strictly_before` in `low.rs:6485-6507`). -/
def operandDefinedStrictlyBefore (fn : CoreFunction) (op : Operand) (ref : InstLoc) : Bool :=
  match op with
  | .constNull | .constScalar _ => true
  | .reg raw =>
    let root := fn.stripCopyAliases raw
    match fn.regDef root with
    | some (.param _) | some .zeroInit => true
    | some (.blockParam blk _) => (fn.dom ref.block).contains blk
    | some (.inst defLoc) => fn.strictlyDominates defLoc ref
    | none => false

/-- Whether operand `op` is strictly dominated at instruction use site `useLoc` (SSA dominance). -/
def operandDominatesInst (fn : CoreFunction) (op : Operand) (useLoc : InstLoc) : Bool :=
  match op with
  | .constNull | .constScalar _ => true
  | .reg r =>
    if r < fn.numRegs then
      match fn.regDef r with
      | some (.param _) | some .zeroInit => true
      | some (.blockParam blk _) => (fn.dom useLoc.block).contains blk
      | some (.inst defLoc) => fn.strictlyDominates defLoc useLoc
      | none => false
    else false

/-- Whether operand `op` is dominated at the terminator of block `b`. -/
def operandDominatesTerm (fn : CoreFunction) (op : Operand) (b : BlockId) : Bool :=
  match op with
  | .constNull | .constScalar _ => true
  | .reg r =>
    if r < fn.numRegs then
      match fn.regDef r with
      | some (.param _) | some .zeroInit => true
      | some (.blockParam blk _) => (fn.dom b).contains blk
      | some (.inst defLoc) => (fn.dom b).contains defLoc.block
      | none => false
    else false

/-- All operands read by an instruction. -/
def instOperands : CoreOp → List Operand
  | .alloc _ | .zeroInit => []
  | .copy s | .move s | .borrow s | .retain s | .release s
  | .fieldLoad s _ | .borrowFieldLoad s _ | .clearSlot s _ | .weakDowngrade s
  | .weakUpgrade s | .weakRelease s => [s]
  | .fieldStore r _ v _ _ => [r, v]
  | .scalarOp _ a b => [a, b]
  | .call _ args _ => args

/-- All operands read by a terminator. -/
def termOperands : Terminator → List Operand
  | .jump _ args => args
  | .condBranch c _ tArgs _ fArgs => c :: (tArgs ++ fArgs)
  | .ret v => [v]

/-- Whether an instruction may escape, alias, retain, consume, or weak-downgrade `root`
    (`inst_may_escape_or_alias_or_retain` in `low.rs:7003-7156`). -/
def instMayEscape (fn : CoreFunction) (root : RegId) (inst : Inst) (allowWriteInPlace : Bool) : Bool :=
  let hit := fn.opInAliases root
  match inst.op with
  | .alloc _ | .copy _ | .fieldLoad _ _ | .borrowFieldLoad _ _ | .weakUpgrade _ | .weakRelease _
  | .scalarOp _ _ _ | .zeroInit => false
  | .move src | .borrow src | .retain src | .release src | .weakDowngrade src => hit src
  | .fieldStore recv _ val _ _ =>
    hit val || (!allowWriteInPlace && hit recv)
  | .clearSlot recv _ =>
    !allowWriteInPlace && hit recv
  | .call _ args abi =>
    (List.range args.length).any fun i =>
      match args[i]? with
      | none => false
      | some arg =>
        if !hit arg then false
        else
          let retBorrowAlias :=
            match abi.returnOwnership with
            | .borrowed none => true
            | .borrowed (some k) => k == i
            | _ => false
          if retBorrowAlias then true
          else
            match abi.paramOwnership[i]?, abi.argumentAccess[i]? with
            | some .borrowed, some .none => false
            | some .borrowed, some .read => false
            | some .borrowed, some .write => !allowWriteInPlace
            | some .borrowed, some .readWrite => !allowWriteInPlace
            | _, _ => true

end CoreFunction

/-! ## 3. Small-Step Safe-Point Operational Semantics (`ExecState`, `CallOracle`, `CoreStep`) -/

/-- Dynamic safe-point execution state of a Core-IR function (`Heap.SafeState` + SSA frame). -/
structure ExecState where
  blk : BlockId
  idx : Nat
  regs : RegId → Option CoreVal
  ownedMult : RegId → Nat
  extRoots : ObjId → Nat
  weakTys : WeakId → Option TypeId
  heap : SafeState
  nextObj : ObjId
  nextWeak : WeakId
  returned : Option CoreVal

/-- Evaluate an operand in register map `regs`. -/
def evalOperand (regs : RegId → Option CoreVal) : Operand → Option CoreVal
  | .reg r => regs r
  | .constNull => some .null
  | .constScalar n => some (.scalar n)

/-- Register map single update. -/
def setReg (regs : RegId → Option CoreVal) (r : RegId) (v : CoreVal) : RegId → Option CoreVal :=
  fun x => if x == r then some v else regs x

/-- Multiplicity map updates (`set`, `inc`, `dec`). -/
def setMult (m : RegId → Nat) (r : RegId) (k : Nat) : RegId → Nat :=
  fun x => if x == r then k else m x

def incMult (m : RegId → Nat) (r : RegId) : RegId → Nat :=
  fun x => if x == r then m r + 1 else m x

def decMult (m : RegId → Nat) (r : RegId) : RegId → Nat :=
  fun x => if x == r then m r - 1 else m x

/-- Sum of `ownedMult r` over all canonical registers `r < fn.numRegs` currently holding `ptr o`. -/
def regRootCount (fn : CoreFunction) (regs : RegId → Option CoreVal) (m : RegId → Nat) (o : ObjId) : Nat :=
  ((List.range fn.numRegs).map fun r =>
    if fn.stripCopyAliases r == r && regs r == some (.ptr o) then m r else 0).sum

/-- Consume 1 owning root token from each strong-pointer `Move`/`MoveUnique` call argument. -/
def consumeCallArgMults (fn : CoreFunction) (args : List Operand) (owns : List ParamOwnership)
    (m : RegId → Nat) : RegId → Nat :=
  match args, owns with
  | [], _ | _, [] => m
  | arg :: restA, own :: restO =>
    let m1 := match own, arg with
      | .move, .reg r | .moveUnique, .reg r =>
        let root := fn.stripCopyAliases r
        if fn.isTrackedRoot root then decMult m root else m
      | _, _ => m
    consumeCallArgMults fn restA restO m1

/-- Evaluate a list of operands simultaneously. -/
def evalOperands (regs : RegId → Option CoreVal) : List Operand → Option (List CoreVal)
  | [] => some []
  | a :: rest =>
    match evalOperand regs a, evalOperands regs rest with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Consume 1 owning root token from each `.move` strong-pointer branch argument. -/
def consumeBranchMults (fn : CoreFunction) :
    List BlockParam → List Operand → (RegId → Nat) → (RegId → Nat)
  | [], _, cur => cur
  | _, [], cur => cur
  | bp :: bps, a :: restA, cur =>
    let cur1 := match bp.own, a with
      | .move, .reg r =>
        let root := fn.stripCopyAliases r
        if bp.ty.isStrongPtr && fn.isTrackedRoot root then decMult cur root else cur
      | _, _ => cur
    consumeBranchMults fn bps restA cur1

/-- Bind evaluated branch-argument values and multiplicities into target `BlockParam` registers. -/
def bindBranchParams : List BlockParam → List CoreVal →
    (RegId → Option CoreVal) → (RegId → Nat) →
    (RegId → Option CoreVal) × (RegId → Nat)
  | [], _, rMap, mMap => (rMap, mMap)
  | _, [], rMap, mMap => (rMap, mMap)
  | bp :: bps, v :: vs, rMap, mMap =>
    let rMap' := setReg rMap bp.reg v
    let mMap' := if bp.own == .move && bp.ty.isStrongPtr then setMult mMap bp.reg 1 else setMult mMap bp.reg 0
    bindBranchParams bps vs rMap' mMap'

/-- Apply parallel block-argument transfer on a `Jump` / `CondBranch` edge. -/
def applyBranchArgs (fn : CoreFunction) (regs : RegId → Option CoreVal) (m : RegId → Nat)
    (bparams : List BlockParam) (args : List Operand) :
    Option ((RegId → Option CoreVal) × (RegId → Nat)) :=
  if bparams.length != args.length then none
  else
    match evalOperands regs args with
    | none => none
    | some vals =>
      let mConsumed := consumeBranchMults fn bparams args m
      some (bindBranchParams bparams vals regs mConsumed)

/-- Witness-stripped `ObjRecord` projection for Observational Equivalence (Theorem 2). -/
structure ObjRecordObs where
  ty : TypeId
  rc : Nat
  immortal : Bool
  slots : SlotId → Option Val
  hasWeak : Bool

def ObjRecord.stripWitness (r : ObjRecord) : ObjRecordObs where
  ty := r.ty
  rc := r.rc
  immortal := r.immortal
  slots := r.slots
  hasWeak := r.hasWeak

/-- Witness-and-rc-stripped `ObjRecord` projection for Asynchronous GC Reachable-Heap Equivalence. -/
structure ObjRecordReachObs where
  ty : TypeId
  immortal : Bool
  slots : SlotId → Option Val
  hasWeak : Bool

def ObjRecord.stripWitnessRc (r : ObjRecord) : ObjRecordReachObs where
  ty := r.ty
  immortal := r.immortal
  slots := r.slots
  hasWeak := r.hasWeak

/-- Full-heap observational equivalence modulo conservative witness sets `S_new / S_old / inWitness / allocCtr`. -/
structure HeapWitnessEquiv (TG : TypeGraph) (σ₁ σ₂ : SafeState) : Prop where
  live_iff : ∀ o, o ∈ σ₁.liveIds ↔ o ∈ σ₂.liveIds
  roots_eq : σ₁.roots = σ₂.roots
  weakIds_iff : ∀ cb, cb ∈ σ₁.weakIds ↔ cb ∈ σ₂.weakIds
  weakCB_eq : σ₁.weakCB = σ₂.weakCB
  heap_obs : ∀ o r₁ r₂, σ₁.heap o = some r₁ → σ₂.heap o = some r₂ →
    r₁.ty = r₂.ty ∧ r₁.immortal = r₂.immortal ∧
    (r₁.immortal = false → r₁.rc = r₂.rc) ∧
    r₁.slots = r₂.slots ∧ r₁.hasWeak = r₂.hasWeak

/-- Reachable-heap observational equivalence (permits asynchronous `MinorGC`/`MajorGC` reclaiming
    different subsets of unreachable garbage `U(σ)`). -/
structure ReachObsEquiv (TG : TypeGraph) (σ₁ σ₂ : SafeState) : Prop where
  roots_eq : σ₁.roots = σ₂.roots
  reach_iff : ∀ o, SafeState.Reach_heap TG σ₁ o ↔ SafeState.Reach_heap TG σ₂ o
  reach_obs : ∀ o, SafeState.Reach_heap TG σ₁ o →
    ∀ r₁ r₂, σ₁.heap o = some r₁ → σ₂.heap o = some r₂ →
      r₁.ty = r₂.ty ∧ r₁.immortal = r₂.immortal ∧ r₁.slots = r₂.slots ∧ r₁.hasWeak = r₂.hasWeak

/-- External callee transition relation (`CallOracle`), isolating interprocedural `CallAbi`
    behavior at the explicit Tier-2 TCB boundary (`SPEC.md` §4.4.2). -/
abbrev CallOracle :=
  FuncId → List CoreVal → CallAbi → StaticTy →
    (SafeState × (ObjId → Nat) × (WeakId → Option TypeId) × ObjId × WeakId) →
    (SafeState × CoreVal × (WeakId → Option TypeId) × ObjId × WeakId) → Prop

/-- Explicit Tier-2 TCB interface assumptions for `CallOracle` (`SPEC.md` §4.4.2):
    every callee call preserves `WF`, respects `CallAbi` root accounting / return typing /
    `ReturnOwnership::Fresh`, honors non-`Capture` `ArgumentAccess` non-escape on uniquely owned
    objects, and behaves observationally deterministically modulo witness sets. -/
structure CallOracleSound (TG : TypeGraph) (FS : FieldSchema TG) (oracle : CallOracle) : Prop where
  /-- Callee preserves `WF TG σ` and weak-CB header flag soundness. -/
  preserves_wf :
    ∀ fid args abi retTy σ extR wT nO nW σ' rv wT' nO' nW',
      WF TG σ →
      (∀ c wr o r, σ.weakCB c = some wr → wr.target = some o → σ.heap o = some r → r.hasWeak = true) →
      (∀ o ∈ σ.liveIds, o < nO) →
      (∀ cb ∈ σ.weakIds, cb < nW) →
      oracle fid args abi retTy (σ, extR, wT, nO, nW) (σ', rv, wT', nO', nW') →
      WF TG σ' ∧
      (∀ c wr o r, σ'.weakCB c = some wr → wr.target = some o → σ'.heap o = some r → r.hasWeak = true)
  /-- Fresh counters advance monotonically, remain strict upper bounds on live IDs, and never
      recycle previously freed IDs (`< nO` / `< nW`). -/
  fresh_bounds :
    ∀ fid args abi retTy σ extR wT nO nW σ' rv wT' nO' nW',
      WF TG σ →
      (∀ o ∈ σ.liveIds, o < nO) →
      (∀ cb ∈ σ.weakIds, cb < nW) →
      oracle fid args abi retTy (σ, extR, wT, nO, nW) (σ', rv, wT', nO', nW') →
      nO ≤ nO' ∧ nW ≤ nW' ∧
      (∀ o ∈ σ'.liveIds, o < nO') ∧ (∀ cb ∈ σ'.weakIds, cb < nW') ∧
      (∀ o ∈ σ'.liveIds, o ∉ σ.liveIds → nO ≤ o) ∧
      (∀ cb ∈ σ'.weakIds, cb ∉ σ.weakIds → nW ≤ cb)
  /-- Surviving objects preserve their runtime type and immortality; existing weak CB types persist. -/
  surviving_type_stable :
    ∀ fid args abi retTy σ extR wT nO nW σ' rv wT' nO' nW',
      WF TG σ →
      oracle fid args abi retTy (σ, extR, wT, nO, nW) (σ', rv, wT', nO', nW') →
      (∀ o r r', σ.heap o = some r → σ'.heap o = some r' →
        r'.ty = r.ty ∧ r'.immortal = r.immortal) ∧
      (∀ cb, cb ∈ σ.weakIds → cb ∈ σ'.weakIds → wT' cb = wT cb) ∧
      (∀ cb wr o, σ'.weakCB cb = some wr → wr.target = some o →
        ∀ t, wT' cb = some t → ∃ r, σ'.heap o = some r ∧ TG.IsSubtype r.ty t)
  /-- Exact root-multiset conservation across calls:
      `σ'.roots o = remainingCallerRoots o + (if retOwn ∈ {owned, fresh} ∧ rv = ptr o then 1 else 0)`
      where `remainingCallerRoots` equals `σ.roots` minus consumed `Move`/`MoveUnique` arguments! -/
  roots_conserved :
    ∀ fid args abi retTy σ extR wT nO nW σ' rv wT' nO' nW',
      WF TG σ →
      oracle fid args abi retTy (σ, extR, wT, nO, nW) (σ', rv, wT', nO', nW') →
      ∀ o,
        let movedCnt := ((args.zip abi.paramOwnership).filter fun p =>
          (p.2 == .move || p.2 == .moveUnique) && (p.1 == .ptr o)).length
        let retAdd := if (abi.returnOwnership == .owned || abi.returnOwnership == .fresh) &&
                         retTy.isStrongPtr && (rv == .ptr o) then 1 else 0
        σ'.roots o + movedCnt = σ.roots o + retAdd
  /-- Return value conforms to declared `retTy` and `abi.returnOwnership`. -/
  ret_spec :
    ∀ fid args abi retTy σ extR wT nO nW σ' rv wT' nO' nW',
      WF TG σ →
      oracle fid args abi retTy (σ, extR, wT, nO, nW) (σ', rv, wT', nO', nW') →
      ValHasStaticTy TG σ' wT' rv retTy ∧
      (abi.returnOwnership = .fresh → abi.returnsFresh = true →
        ∀ o, rv = .ptr o → o ∉ σ.liveIds ∧ nO ≤ o ∧ gammaO TG σ' (.ptr o) .fresh) ∧
      (∀ k, abi.returnOwnership = .borrowed (some k) →
        ∀ o, rv = .ptr o → extR o ≥ 1 ∨ args[k]? = some (.ptr o)) ∧
      (abi.returnOwnership = .borrowed none →
        ∀ o, rv = .ptr o → extR o ≥ 1)
  /-- Non-escape `ArgumentAccess` soundness (Tier-2 TCB, `SPEC.md` §4.4.2 row 6):
      any uniquely owned caller object (`gammaO ... .uniqueOwned`, `extR o = 0`) that is either
      not passed at all OR passed only as `Borrowed` with non-`Capture` access (and not returned
      as a borrowed alias) preserves `gammaO ... .uniqueOwned`, `o ∈ σ'.liveIds`, and `rv ≠ .ptr o`. -/
  non_escape_unique :
    ∀ fid args abi retTy σ extR wT nO nW σ' rv wT' nO' nW',
      WF TG σ →
      oracle fid args abi retTy (σ, extR, wT, nO, nW) (σ', rv, wT', nO', nW') →
      ∀ o, gammaO TG σ (.ptr o) .uniqueOwned → extR o = 0 →
        (∀ i arg, args[i]? = some arg → arg = .ptr o →
          abi.paramOwnership[i]? = some .borrowed ∧
          (abi.argumentAccess[i]? = some .none ∨
           abi.argumentAccess[i]? = some .read ∨
           abi.argumentAccess[i]? = some .write ∨
           abi.argumentAccess[i]? = some .readWrite) ∧
          abi.returnOwnership ≠ .borrowed none ∧
          abi.returnOwnership ≠ .borrowed (some i)) →
        gammaO TG σ' (.ptr o) .uniqueOwned ∧ rv ≠ .ptr o
  /-- Observational determinism modulo witness sets (for Theorem 2A Lockstep Equivalence). -/
  obs_equiv_full :
    ∀ fid args abi retTy σ₁ σ₂ extR wT nO nW σ₁' rv₁ wT₁' nO₁' nW₁',
      WF TG σ₁ → WF TG σ₂ → HeapWitnessEquiv TG σ₁ σ₂ →
      oracle fid args abi retTy (σ₁, extR, wT, nO, nW) (σ₁', rv₁, wT₁', nO₁', nW₁') →
      ∃ σ₂', oracle fid args abi retTy (σ₂, extR, wT, nO, nW) (σ₂', rv₁, wT₁', nO₁', nW₁') ∧
        HeapWitnessEquiv TG σ₁' σ₂'
  /-- Observational determinism on reachable subgraphs (for Theorem 2B Async-GC Equivalence). -/
  obs_equiv_reach :
    ∀ fid args abi retTy σ₁ σ₂ extR wT nO nW σ₁' rv₁ wT₁' nO₁' nW₁',
      WF TG σ₁ → WF TG σ₂ → ReachObsEquiv TG σ₁ σ₂ →
      (∀ arg ∈ args, ∀ o, arg = .ptr o → SafeState.Reach_heap TG σ₁ o) →
      oracle fid args abi retTy (σ₁, extR, wT, nO, nW) (σ₁', rv₁, wT₁', nO₁', nW₁') →
      ∃ σ₂', oracle fid args abi retTy (σ₂, extR, wT, nO, nW) (σ₂', rv₁, wT₁', nO₁', nW₁') ∧
        ReachObsEquiv TG σ₁' σ₂'

/-- Helper for `WeakDowngrade`: mirrors `execWeakDowngrade` while returning the resulting `WeakId`,
    updated `nextWeak`, and updated `weakTys`. -/
def execWeakDowngradeCore (σ : SafeState) (o : ObjId) (cbFresh : WeakId)
    (hfresh : cbFresh ∉ σ.weakIds) (targetTy : Option TypeId)
    (weakTys : WeakId → Option TypeId) (nextWeak : WeakId) :
    SafeState × WeakId × (WeakId → Option TypeId) × WeakId :=
  match σ.weakIds.find? (fun cb => match σ.weakCB cb with | some wr => wr.target == some o | none => false) with
  | some cb =>
    (execWeakDowngrade σ o cbFresh hfresh, cb, weakTys, nextWeak)
  | none =>
    let wT' := fun c => if c == cbFresh then targetTy else weakTys c
    (execWeakDowngrade σ o cbFresh hfresh, cbFresh, wT', nextWeak + 1)

/-- Helper transition definitions for `CoreStep` constructors (keeps constructor return types direct). -/
def stepMoveMult (fn : CoreFunction) (m : RegId → Nat) (src : Operand) (dst : RegId)
    (dstTy : StaticTy) : RegId → Nat :=
  let m1 := match src with
    | .reg r =>
      let root := fn.stripCopyAliases r
      if fn.isTrackedRoot root then decMult m root else m
    | _ => m
  if dstTy.isStrongPtr then setMult m1 dst 1 else setMult m1 dst 0

def stepRetainHeap (σ : SafeState) : CoreVal → SafeState
  | .ptr o => execAddRoot σ o
  | _ => σ

def stepRetainMult (fn : CoreFunction) (m : RegId → Nat) : Operand → RegId → Nat
  | .reg r =>
    let root := fn.stripCopyAliases r
    if fn.isTrackedRoot root then incMult m root else m
  | _ => m

def stepReleaseHeap (TG : TypeGraph) (σ : SafeState) : CoreVal → SafeState
  | .ptr o => execDropRoot TG σ o
  | _ => σ

def stepReleaseMult (fn : CoreFunction) (m : RegId → Nat) : Operand → RegId → Nat
  | .reg r =>
    let root := fn.stripCopyAliases r
    if fn.isTrackedRoot root then decMult m root else m
  | _ => m

def effectiveStorePolicy (elideMode : Bool) (ann : StoreAnnotation) : StoreBarrierPolicy :=
  match elideMode, ann with
  | true, .elide _ => .elide
  | _, _ => .barrier

def stepFieldStorePtrHeap (TG : TypeGraph) (elideMode : Bool) (σ : SafeState)
    (u : ObjId) (slot : SlotId) (yv : CoreVal) (mode : StoreMode) (ann : StoreAnnotation) : SafeState :=
  let policy := effectiveStorePolicy elideMode ann
  match mode with
  | .copy => execStoreCopy TG σ u slot yv.toHeapVal policy
  | .move => execStoreMove TG σ u slot yv.toHeapVal policy

def stepFieldStoreNullHeap (TG : TypeGraph) (σ : SafeState) (yv : CoreVal) (mode : StoreMode) :
    SafeState :=
  match mode with
  | .copy => σ
  | .move => execStoreMoveNullOrOOB TG σ yv.toHeapVal

def stepFieldStoreMult (fn : CoreFunction) (m : RegId → Nat) (val : Operand) (mode : StoreMode) :
    RegId → Nat :=
  match mode, val with
  | .move, .reg r =>
    let root := fn.stripCopyAliases r
    if fn.isTrackedRoot root then decMult m root else m
  | _, _ => m

def valToCoreVal : Val → CoreVal
  | .null => .null
  | .ptr v => .ptr v
  | .scalar => .scalar 0

def stepFieldLoadHeap (σ : SafeState) : Val → SafeState
  | .ptr v => execAddRoot σ v
  | _ => σ

def stepWeakUpgradeVal (σ : SafeState) (cb : WeakId) : CoreVal :=
  match σ.weakCB cb with
  | some ⟨some o, _⟩ => .ptr o
  | _ => .null

def stepCallRegs (regs : RegId → Option CoreVal) (dstOpt : Option RegId) (rv : CoreVal) :
    RegId → Option CoreVal :=
  match dstOpt with
  | none => regs
  | some dst => setReg regs dst rv

def stepCallMult (fn : CoreFunction) (m : RegId → Nat) (args : List Operand) (abi : CallAbi)
    (dstOpt : Option RegId) (dstTy : StaticTy) : RegId → Nat :=
  let m1 := consumeCallArgMults fn args abi.paramOwnership m
  match dstOpt with
  | none => m1
  | some dst =>
    let addOwn := (abi.returnOwnership == .owned || abi.returnOwnership == .fresh) &&
                  dstTy.isStrongPtr
    setMult m1 dst (if addOwn then 1 else 0)

/-- Small-step operational semantics `CoreStep TG oracle elideMode fn st st'` connecting Core-IR
    instructions directly to `ReferenceCounting.lean` mutator transitions and `Collector.lean` GC. -/
inductive CoreStep (TG : TypeGraph) (oracle : CallOracle) (elideMode : Bool) (fn : CoreFunction) :
    ExecState → ExecState → Prop where
  /-- `Alloc(ty)`: allocates fresh `st.nextObj ∉ st.heap.liveIds`, binds `dst`, `ownedMult dst := 1`. -/
  | alloc {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId} {ty : TypeId}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .alloc ty)
      (hdst : inst.dst = some dst)
      (hfresh : st.nextObj ∉ st.heap.liveIds) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst (.ptr st.nextObj)
          ownedMult := setMult st.ownedMult dst 1
          heap := execAlloc TG st.heap st.nextObj hfresh ty
          nextObj := st.nextObj + 1 }

  /-- `Copy(src)`: zero-cost SSA alias (`regs dst := eval src`, `ownedMult` unchanged!). -/
  | copy {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId} {src : Operand} {v : CoreVal}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .copy src)
      (hdst : inst.dst = some dst)
      (heval : evalOperand st.regs src = some v) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst v }

  /-- `Move(src)`: linear root-token transfer (`ownedMult (canon src) -= 1`, `ownedMult dst := 1`,
      heap `SafeState` completely unchanged!). -/
  | move {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId} {src : Operand} {v : CoreVal}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .move src)
      (hdst : inst.dst = some dst)
      (heval : evalOperand st.regs src = some v) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst v
          ownedMult := stepMoveMult fn st.ownedMult src dst inst.dstTy }

  /-- `Borrow(src)`: creates a non-owning `Borrowed(0)` handle aliasing `src` (`ownedMult dst := 0`). -/
  | borrow {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId} {src : Operand} {v : CoreVal}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .borrow src)
      (hdst : inst.dst = some dst)
      (heval : evalOperand st.regs src = some v) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst v
          ownedMult := setMult st.ownedMult dst 0 }

  /-- `Retain(src)`: `AddRoot` on non-null pointer (`rc += 1`, `roots += 1`, `ownedMult (canon src) += 1`). -/
  | retain {st : ExecState} {blk : Block} {inst : Inst} {src : Operand} {v : CoreVal}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .retain src)
      (heval : evalOperand st.regs src = some v) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          ownedMult := stepRetainMult fn st.ownedMult src
          heap := stepRetainHeap st.heap v }

  /-- `Release(src)`: `DropRoot` on non-null pointer (`roots -= 1` + `CascadeRelease`,
      `ownedMult (canon src) -= 1`). -/
  | release {st : ExecState} {blk : Block} {inst : Inst} {src : Operand} {v : CoreVal}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .release src)
      (heval : evalOperand st.regs src = some v) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          ownedMult := stepReleaseMult fn st.ownedMult src
          heap := stepReleaseHeap TG st.heap v }

  /-- `FieldStore(recv, slot, val, mode, ann)` on non-null receiver `u`:
      runs `execStoreCopy` (`mode = .copy`) or `execStoreMove` (`mode = .move`) with
      `policy := if elideMode && ann is elide then .elide else .barrier`. -/
  | fieldStorePtr {st : ExecState} {blk : Block} {inst : Inst}
      {recv val : Operand} {slot : SlotId} {mode : StoreMode} {ann : StoreAnnotation}
      {u : ObjId} {yv : CoreVal}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .fieldStore recv slot val mode ann)
      (hrecv : evalOperand st.regs recv = some (.ptr u))
      (hval : evalOperand st.regs val = some yv) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          ownedMult := stepFieldStoreMult fn st.ownedMult val mode
          heap := stepFieldStorePtrHeap TG elideMode st.heap u slot yv mode ann }

  /-- `FieldStore` on runtime `null` receiver: no-op for `.copy`, `execStoreMoveNullOrOOB` for `.move`. -/
  | fieldStoreNull {st : ExecState} {blk : Block} {inst : Inst}
      {recv val : Operand} {slot : SlotId} {mode : StoreMode} {ann : StoreAnnotation}
      {yv : CoreVal}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .fieldStore recv slot val mode ann)
      (hrecv : evalOperand st.regs recv = some .null)
      (hval : evalOperand st.regs val = some yv) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          ownedMult := stepFieldStoreMult fn st.ownedMult val mode
          heap := stepFieldStoreNullHeap TG st.heap yv mode }

  /-- `FieldLoad(recv, slot)` on non-null receiver `u`: loads slot and retains (`AddRoot`) if pointer. -/
  | fieldLoadPtr {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {recv : Operand} {slot : SlotId} {u : ObjId} {ru : ObjRecord} {hv : Val}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .fieldLoad recv slot)
      (hdst : inst.dst = some dst)
      (hrecv : evalOperand st.regs recv = some (.ptr u))
      (hu : st.heap.heap u = some ru)
      (hslot : ru.slots slot = some hv) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst (valToCoreVal hv)
          ownedMult := if inst.dstTy.isStrongPtr then setMult st.ownedMult dst 1 else setMult st.ownedMult dst 0
          heap := stepFieldLoadHeap st.heap hv }

  /-- `FieldLoad` on runtime `null` receiver: produces `.null` safely (no-op on heap). -/
  | fieldLoadNull {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {recv : Operand} {slot : SlotId}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .fieldLoad recv slot)
      (hdst : inst.dst = some dst)
      (hrecv : evalOperand st.regs recv = some .null) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst .null
          ownedMult := if inst.dstTy.isStrongPtr then setMult st.ownedMult dst 1 else setMult st.ownedMult dst 0 }

  /-- `BorrowFieldLoad(recv, slot)` on non-null receiver `u`: pure unretained slot borrow
      (`ownedMult dst := 0`, `heap` completely unchanged — no `execAddRoot`!). -/
  | borrowFieldLoadPtr {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {recv : Operand} {slot : SlotId} {u : ObjId} {ru : ObjRecord} {hv : Val}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .borrowFieldLoad recv slot)
      (hdst : inst.dst = some dst)
      (hrecv : evalOperand st.regs recv = some (.ptr u))
      (hu : st.heap.heap u = some ru)
      (hslot : ru.slots slot = some hv) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst (valToCoreVal hv)
          ownedMult := setMult st.ownedMult dst 0 }

  /-- `BorrowFieldLoad` on runtime `null` receiver: produces `.null` safely (`ownedMult dst := 0`). -/
  | borrowFieldLoadNull {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {recv : Operand} {slot : SlotId}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .borrowFieldLoad recv slot)
      (hdst : inst.dst = some dst)
      (hrecv : evalOperand st.regs recv = some .null) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst .null
          ownedMult := setMult st.ownedMult dst 0 }

  /-- `ClearSlot(recv, slot)` on non-null receiver `u`: runs `execClearSlot TG st.heap u slot`. -/
  | clearSlotPtr {st : ExecState} {blk : Block} {inst : Inst}
      {recv : Operand} {slot : SlotId} {u : ObjId}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .clearSlot recv slot)
      (hrecv : evalOperand st.regs recv = some (.ptr u)) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          heap := execClearSlot TG st.heap u slot }

  /-- `ClearSlot` on runtime `null` receiver: no-op. -/
  | clearSlotNull {st : ExecState} {blk : Block} {inst : Inst}
      {recv : Operand} {slot : SlotId}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .clearSlot recv slot)
      (hrecv : evalOperand st.regs recv = some .null) :
      CoreStep TG oracle elideMode fn st
        { st with idx := st.idx + 1 }

  /-- `WeakDowngrade(src)` on live ARC object `o`. -/
  | weakDowngradePtr {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {src : Operand} {o : ObjId} {wt : Option TypeId}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .weakDowngrade src)
      (hdst : inst.dst = some dst)
      (hdstTy : inst.dstTy = .weak wt)
      (heval : evalOperand st.regs src = some (.ptr o))
      (harc : st.heap.isArc o = true)
      (hfreshW : st.nextWeak ∉ st.heap.weakIds) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst (.weak (execWeakDowngradeCore st.heap o st.nextWeak hfreshW wt st.weakTys st.nextWeak).2.1)
          ownedMult := setMult st.ownedMult dst 0
          weakTys := (execWeakDowngradeCore st.heap o st.nextWeak hfreshW wt st.weakTys st.nextWeak).2.2.1
          heap := (execWeakDowngradeCore st.heap o st.nextWeak hfreshW wt st.weakTys st.nextWeak).1
          nextWeak := (execWeakDowngradeCore st.heap o st.nextWeak hfreshW wt st.weakTys st.nextWeak).2.2.2 }

  /-- `WeakUpgrade(wh)`: upgrades live weak CB via `execWeakUpgrade` (`AddRoot`), or returns `.null`. -/
  | weakUpgrade {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {wh : Operand} {cb : WeakId}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .weakUpgrade wh)
      (hdst : inst.dst = some dst)
      (heval : evalOperand st.regs wh = some (.weak cb)) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst (stepWeakUpgradeVal st.heap cb)
          ownedMult := if inst.dstTy.isStrongPtr then setMult st.ownedMult dst 1 else setMult st.ownedMult dst 0
          heap := execWeakUpgrade st.heap cb }

  /-- `WeakRelease(wh)`: decrements weak count via `execWeakRelease`. -/
  | weakRelease {st : ExecState} {blk : Block} {inst : Inst} {wh : Operand} {cb : WeakId}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .weakRelease wh)
      (heval : evalOperand st.regs wh = some (.weak cb)) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          heap := execWeakRelease st.heap cb }

  /-- Pure scalar operation (`ScalarOp`). -/
  | scalarOp {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      {bop : ScalarBinOp} {lhs rhs : Operand} {a b : Int}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .scalarOp bop lhs rhs)
      (hdst : inst.dst = some dst)
      (hl : evalOperand st.regs lhs = some (.scalar a))
      (hr : evalOperand st.regs rhs = some (.scalar b)) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst (.scalar (bop.eval a b))
          ownedMult := setMult st.ownedMult dst 0 }

  /-- `ZeroInit`: sets `dst` to `.null` with `ownedMult dst := 0`. -/
  | zeroInit {st : ExecState} {blk : Block} {inst : Inst} {dst : RegId}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .zeroInit)
      (hdst : inst.dst = some dst) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := setReg st.regs dst .null
          ownedMult := setMult st.ownedMult dst 0 }

  /-- `Call(callee, args, abi)`: delegates to `oracle` under `CallAbi` ownership conventions. -/
  | call {st : ExecState} {blk : Block} {inst : Inst}
      {fid : FuncId} {args : List Operand} {abi : CallAbi} {argVals : List CoreVal}
      {heap' : SafeState} {rv : CoreVal} {wT' : WeakId → Option TypeId}
      {nO' : ObjId} {nW' : WeakId}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hinst : blk.insts[st.idx]? = some inst)
      (hop : inst.op = .call fid args abi)
      (hargsLen : argVals.length = args.length)
      (hargsEval : ∀ i, i < args.length → args[i]?.bind (evalOperand st.regs) = argVals[i]?)
      (horacle : oracle fid argVals abi inst.dstTy
        (st.heap, st.extRoots, st.weakTys, st.nextObj, st.nextWeak)
        (heap', rv, wT', nO', nW')) :
      CoreStep TG oracle elideMode fn st
        { st with
          idx := st.idx + 1
          regs := stepCallRegs st.regs inst.dst rv
          ownedMult := stepCallMult fn st.ownedMult args abi inst.dst inst.dstTy
          weakTys := wT'
          heap := heap'
          nextObj := nO'
          nextWeak := nW' }

  /-- Unconditional `Jump(target, args)` terminator. -/
  | jump {st : ExecState} {blk targetBlk : Block} {target : BlockId} {args : List Operand}
      {regs' : RegId → Option CoreVal} {m' : RegId → Nat}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hend : st.idx = blk.insts.length)
      (hterm : blk.term = .jump target args)
      (htarget : fn.blocks[target]? = some targetBlk)
      (happly : applyBranchArgs fn st.regs st.ownedMult targetBlk.params args = some (regs', m')) :
      CoreStep TG oracle elideMode fn st
        { st with
          blk := target
          idx := 0
          regs := regs'
          ownedMult := m' }

  /-- Conditional `CondBranch(cond, tTarget, tArgs, fTarget, fArgs)` terminator. -/
  | condBranch {st : ExecState} {blk targetBlk : Block}
      {cond : Operand} {n : Int}
      {tTarget fTarget : BlockId} {tArgs fArgs : List Operand}
      {regs' : RegId → Option CoreVal} {m' : RegId → Nat}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hend : st.idx = blk.insts.length)
      (hterm : blk.term = .condBranch cond tTarget tArgs fTarget fArgs)
      (hcond : evalOperand st.regs cond = some (.scalar n))
      (htarget : fn.blocks[if n ≠ 0 then tTarget else fTarget]? = some targetBlk)
      (happly : applyBranchArgs fn st.regs st.ownedMult targetBlk.params
        (if n ≠ 0 then tArgs else fArgs) = some (regs', m')) :
      CoreStep TG oracle elideMode fn st
        { st with
          blk := if n ≠ 0 then tTarget else fTarget
          idx := 0
          regs := regs'
          ownedMult := m' }

  /-- `Ret(val)` terminator: halts frame returning concrete `CoreVal`. -/
  | ret {st : ExecState} {blk : Block} {val : Operand} {rv : CoreVal}
      (hret : st.returned = none)
      (hblk : fn.blocks[st.blk]? = some blk)
      (hend : st.idx = blk.insts.length)
      (hterm : blk.term = .ret val)
      (heval : evalOperand st.regs val = some rv) :
      CoreStep TG oracle elideMode fn st
        { st with returned := some rv }

  /-- Safe-point `MinorGC` (parametric over any admissible `SurvivorOperator U`). -/
  | minorGC {st : ExecState} (U : SurvivorOperator TG)
      (hret : st.returned = none) :
      CoreStep TG oracle elideMode fn st
        { st with heap := (minorGC TG U st.heap).1 }

  /-- Safe-point `MajorGC` (parametric over any admissible `SurvivorOperator U`). -/
  | majorGC {st : ExecState} (U : SurvivorOperator TG)
      (hret : st.returned = none) :
      CoreStep TG oracle elideMode fn st
        { st with heap := (majorGC TG U st.heap).1 }

/-- Reflexive-transitive execution trace (recorded as an explicit list of states `[st_0, ..., st_k]`
    so dominance & CFG-path non-escape proofs can inspect the exact history `trace[0..k]`). -/
inductive CoreTrace (TG : TypeGraph) (oracle : CallOracle) (elideMode : Bool) (fn : CoreFunction) :
    List ExecState → Prop where
  | single (st : ExecState) : CoreTrace TG oracle elideMode fn [st]
  | snoc {tr : List ExecState} {st st' : ExecState} :
      CoreTrace TG oracle elideMode fn (tr ++ [st]) →
      CoreStep TG oracle elideMode fn st st' →
      CoreTrace TG oracle elideMode fn (tr ++ [st, st'])

/-! ## 4. Computable Static Core-IR Verifier (`LowVerifier` R1–R8) -/

section CoreVerifier

/-- Bounded fixpoint closure helper for CFG forward/backward reachability sets. -/
def closureStep (adj : BlockId → List BlockId) (S : List BlockId) : List BlockId :=
  S ++ (S.flatMap adj).filter (fun x => !S.contains x)

def iterateClosure (adj : BlockId → List BlockId) : Nat → List BlockId → List BlockId
  | 0, S => S
  | n + 1, S => iterateClosure adj n (closureStep adj S)

def isClosedUnder (adj : BlockId → List BlockId) (S : List BlockId) : Bool :=
  S.all fun b => (adj b).all fun nxt => S.contains nxt

/-- Exact CFG-wide non-escape check `valueUnescapedBetween` mirroring `low.rs:6509-6628`:
    checks that NO instruction and NO `BlockParam` phi incoming edge along ANY CFG path from
    `start` (either `some allocSite` or `none` for entry-block `MoveUnique` parameter) to
    `endLoc` escapes, aliases, retains, consumes, or weak-downgrades `root`. -/
def valueUnescapedBetween (fn : CoreFunction) (root : RegId)
    (start : Option InstLoc) (endLoc : InstLoc) (allowWriteInPlace : Bool) : Bool :=
  let (sb, startIdx) := match start with
    | some loc => (loc.block, loc.index + 1)
    | none => (0, 0)
  let eb := endLoc.block
  let endIdx := endLoc.index
  let n := fn.blocks.length
  let instEsc := fun inst => fn.instMayEscape root inst allowWriteInPlace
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
    closedOk && sbTailOk && betweenOk && ebHeadOk && phiArgsOk

/-! ### 4.1 R8 Linearity Transfer & R8c Borrow Anchoring Check (`low.rs:5173-5480`) -/

/-- Consume 1 owning root token from `st` (`LinState` transfer matching `low.rs:5416-5445`). -/
def consumeLinState : LinState → Option LinState
  | .owned c => if c > 1 then some (.owned (c - 1)) else if c == 1 then some .consumed else none
  | .borrowed c => if c ≥ 1 then some (.borrowed (c - 1)) else none
  | .uninit | .consumed | .severed | .maybeConsumed => none

/-- Retain 1 owning root token on `st` (`low.rs:5381-5388`). -/
def retainLinState : LinState → Option LinState
  | .owned c => if c ≥ 1 then some (.owned (c + 1)) else none
  | .borrowed c => some (.borrowed (c + 1))
  | .uninit | .consumed | .severed | .maybeConsumed => none

/-- R8c borrow-anchoring verification (`find_dangling_borrow_owner`, `low.rs:5358`):
    recursively verifies that a `Borrowed(0)` canonical register chains to either an
    externally caller-pinned borrow or a currently live owning root (`Owned(c ≥ 1)` or `Borrowed(k ≥ 1)`). -/
def checkBorrowAnchoredFuel (fn : CoreFunction) (st : RegId → LinState) : Nat → RegId → Bool
  | 0, _ => false
  | fuel + 1, cur =>
    let root := fn.stripCopyAliases cur
    if fn.isExtPinnedBorrowDef root || fn.isPhiBorrowDef root then true
    else match fn.borrowAnchorOf root with
      | none => false
      | some anc =>
        match st anc with
        | .owned c => c ≥ 1
        | .borrowed k =>
          if k ≥ 1 then true
          else checkBorrowAnchoredFuel fn st fuel anc
        | .uninit | .consumed | .severed | .maybeConsumed => false

/-- Check R8 operand usability + R8c borrow anchoring for a single operand. -/
def checkR8UseOp (fn : CoreFunction) (st : RegId → LinState) : Operand → Bool
  | .constNull | .constScalar _ => true
  | .reg r =>
    let root := fn.stripCopyAliases r
    if !fn.isTrackedRoot root then true
    else
      match st root with
      | .owned c => c ≥ 1
      | .borrowed k =>
        if k ≥ 1 then true
        else checkBorrowAnchoredFuel fn st fn.numRegs root
      | .uninit | .consumed | .severed | .maybeConsumed => false

/-- Whether `dst` is safe to (re-)define as an owning root (`uninit`, `consumed`, or `severed`, all `ownedMult = 0`). -/
def canDefineOwned (st : RegId → LinState) (dst : RegId) : Bool :=
  match st dst with
  | .uninit | .consumed | .severed => true
  | _ => false

/-- Whether `dst` is safe to (re-)define as a non-owning (`ownedMult = 0`) register. -/
def canDefineNonOwned (st : RegId → LinState) (dst : RegId) : Bool :=
  match st dst with
  | .uninit | .consumed | .borrowed 0 | .severed => true
  | _ => false

def setLin (st : RegId → LinState) (r : RegId) (v : LinState) : RegId → LinState :=
  fun x => if x == r then v else st x

/-- Subtype-aware disjointness check for closed nominal types (R7 Rule 1 & R8c slot-borrow non-aliasing,
    ADR 0015 §5.2, `low.rs:7225-7247`): `¬ (A <: B) ∧ ¬ (B <: A)`. -/
def classesDisjointBool (TG : TypeGraph) (FS : FieldSchema TG) (A B : TypeId) : Bool :=
  !isSubtypeBool TG FS.maxSubDepth A B && !isSubtypeBool TG FS.maxSubDepth B A

/-- Invalidate slot-borrow provenance on a single register while preserving exact `ownedMult`:
    - `borrowed 0 ↦ severed` (unusable, `ownedMult = 0`)
    - `borrowed (k + 1) ↦ owned (k + 1)` (preserves `k + 1` retained roots while dropping
      slot-borrow provenance so releasing them transitions to `consumed`, never back to `borrowed 0`!) -/
def severSlotState : LinState → LinState
  | .borrowed 0 => .severed
  | .borrowed (k + 1) => .owned (k + 1)
  | s => s

/-- True iff a slot-borrow `(bRecv, bSlot)` may alias a write to `(writeRecv, writeSlot)`. -/
def slotBorrowConflictsWithWrite (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction)
    (writeRecv : Operand) (writeSlot : SlotId) (bRecv : RegId) (bSlot : SlotId) : Bool :=
  if bSlot != writeSlot then false
  else
    match fn.regTy bRecv, fn.opTy writeRecv with
    | .nominal T_b, .nominal T_w => !classesDisjointBool TG FS T_b T_w
    | _, _ => true

/-- R8c severing pass on `FieldStore` / `ClearSlot`: severs all slot-borrows whose backing slot
    may alias `(writeRecv, writeSlot)`. -/
def severOnWrite (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction)
    (writeRecv : Operand) (writeSlot : SlotId) (st : RegId → LinState) : RegId → LinState :=
  fun r =>
    match fn.slotBorrowOf r with
    | some (bRecv, bSlot) =>
      if slotBorrowConflictsWithWrite TG FS fn writeRecv writeSlot bRecv bSlot then
        severSlotState (st r)
      else st r
    | none => st r

/-- R8c severing pass on potentially mutating `Call` instructions: severs all slot-borrows. -/
def severAllSlotBorrows (fn : CoreFunction) (st : RegId → LinState) : RegId → LinState :=
  fun r =>
    match fn.slotBorrowOf r with
    | some _ => severSlotState (st r)
    | none => st r

/-- Tier-2 R8c severing pass on potentially anchor-consuming or heap-mutating ops: severs all
    Tier-2 `isPhiBorrowDef` registers (`borrowed 0 ↦ severed`, `borrowed (k+1) ↦ owned (k+1)`). -/
def severAllPhiBorrows (fn : CoreFunction) (st : RegId → LinState) : RegId → LinState :=
  fun r => if fn.isPhiBorrowDef r then severSlotState (st r) else st r

/-- R8c local severing pass on (re-)definition of register `dst`: severs any slot-borrow whose
    canonical base receiver is `dst`. -/
def severOnDef (fn : CoreFunction) (dst : RegId) (st : RegId → LinState) : RegId → LinState :=
  fun r =>
    match fn.slotBorrowOf r with
    | some (bRecv, _) => if bRecv == dst then severSlotState (st r) else st r
    | none => st r

/-- True iff a callee ABI is statically read-only on all pre-existing strong heap slots. -/
def isReadOnlyCallAbi (abi : CallAbi) : Bool :=
  abi.argumentAccess.all (fun a => a == .none || a == .read)

/-- Check a single `MoveUnique` call argument at `(loc, i)` (`low.rs:5446-5480`). -/
def checkMoveUniqueCallArg (fn : CoreFunction) (stBefore : RegId → LinState)
    (loc : InstLoc) (args : List Operand) (i : Nat) (arg : Operand) : Bool :=
  match arg with
  | .constNull | .constScalar _ => true
  | .reg r =>
    let root := fn.stripCopyAliases r
    let isUniqState := stBefore root == .owned 1
    let noSiblingAlias :=
      (List.range args.length).all fun j =>
        if j == i then true
        else match args[j]? with
          | some other => !fn.mayCopyAlias arg other
          | none => true
    let uniqueOriginOk :=
      match fn.regDef root with
      | some .zeroInit => true
      | some (.param pidx) =>
        match fn.params[pidx]? with
        | some p => p.own == .moveUnique && valueUnescapedBetween fn root none loc true
        | none => false
      | some (.inst defLoc) =>
        match fn.getInst? defLoc with
        | some dInst =>
          CoreFunction.isFreshProducerInst dInst &&
          fn.strictlyDominates defLoc loc &&
          valueUnescapedBetween fn root (some defLoc) loc true
        | none => false
      | _ => false
    isUniqState && noSiblingAlias && uniqueOriginOk

/-- Sequentially consume `Move`/`MoveUnique` call arguments in R8 linearity state. -/
def consumeCallArgsLin (fn : CoreFunction) (stOrig : RegId → LinState) (loc : InstLoc)
    (allArgs : List Operand) :
    Nat → List Operand → List ParamOwnership → (RegId → LinState) → Option (RegId → LinState)
  | _, [], _, cur => some cur
  | _, _, [], cur => some cur
  | i, arg :: restA, own :: restO, cur =>
    match own with
    | .borrowed => consumeCallArgsLin fn stOrig loc allArgs (i + 1) restA restO cur
    | .move =>
      match arg with
      | .reg r =>
        let root := fn.stripCopyAliases r
        if fn.isTrackedRoot root then
          match consumeLinState (cur root) with
          | some ns => consumeCallArgsLin fn stOrig loc allArgs (i + 1) restA restO (setLin cur root ns)
          | none => none
        else consumeCallArgsLin fn stOrig loc allArgs (i + 1) restA restO cur
      | _ => consumeCallArgsLin fn stOrig loc allArgs (i + 1) restA restO cur
    | .moveUnique =>
      if !checkMoveUniqueCallArg fn stOrig loc allArgs i arg then none
      else match arg with
        | .reg r =>
          let root := fn.stripCopyAliases r
          if fn.isTrackedRoot root then
            match consumeLinState (cur root) with
            | some ns => consumeCallArgsLin fn stOrig loc allArgs (i + 1) restA restO (setLin cur root ns)
            | none => none
          else consumeCallArgsLin fn stOrig loc allArgs (i + 1) restA restO cur
        | _ => consumeCallArgsLin fn stOrig loc allArgs (i + 1) restA restO cur

/-- Single-instruction R8 transfer function returning `some st'` if the instruction passes R8/R8c,
    or `none` on any R8/R8c violation. -/
def stepR8Inst (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction) (loc : InstLoc)
    (inst : Inst) (st : RegId → LinState) :
    Option (RegId → LinState) :=
  -- 1. Check all operands are live (not consumed/uninit/severed) and R8c-anchored before the op.
  if !(CoreFunction.instOperands inst.op).all (checkR8UseOp fn st) then none
  else
    match inst.op with
    | .alloc _ =>
      match inst.dst with
      | some dst =>
        if canDefineOwned st dst then some (setLin (severOnDef fn dst st) dst (.owned 1)) else none
      | none => none
    | .copy _ =>
      -- Zero-cost alias shares canonical root's LinState; dst is never canonical.
      some st
    | .move src =>
      match inst.dst with
      | none => none
      | some dst =>
        let st0 := severAllPhiBorrows fn st
        let st1 := match src with
          | .reg r =>
            let root := fn.stripCopyAliases r
            if fn.isTrackedRoot root then
              match consumeLinState (st0 root) with
              | some ns => some (setLin st0 root ns)
              | none => none
            else some st0
          | _ => some st0
        match st1 with
        | none => none
        | some s1 =>
          if inst.dstTy.isStrongPtr then
            if canDefineOwned s1 dst then some (setLin (severOnDef fn dst s1) dst (.owned 1)) else none
          else
            if canDefineNonOwned s1 dst then some (setLin (severOnDef fn dst s1) dst .uninit) else none
    | .borrow _ =>
      match inst.dst with
      | some dst =>
        if canDefineNonOwned st dst then some (setLin (severOnDef fn dst st) dst (.borrowed 0)) else none
      | none => none
    | .retain src =>
      match src with
      | .reg r =>
        let root := fn.stripCopyAliases r
        if fn.isTrackedRoot root then
          match retainLinState (st root) with
          | some ns => some (setLin st root ns)
          | none => none
        else some st
      | _ => some st
    | .release src =>
      let st0 := severAllPhiBorrows fn st
      match src with
      | .reg r =>
        let root := fn.stripCopyAliases r
        if fn.isTrackedRoot root then
          match consumeLinState (st0 root) with
          | some ns => some (setLin st0 root ns)
          | none => none
        else some st0
      | _ => some st0
    | .fieldStore recv wSlot val mode _ =>
      match mode with
      | .copy => some (severAllPhiBorrows fn (severOnWrite TG FS fn recv wSlot st))
      | .move =>
        let st0 := severAllPhiBorrows fn st
        let s1Opt := match val with
          | .reg r =>
            let root := fn.stripCopyAliases r
            if fn.isTrackedRoot root then
              match consumeLinState (st0 root) with
              | some ns => some (setLin st0 root ns)
              | none => none
            else some st0
          | _ => some st0
        match s1Opt with
        | none => none
        | some s1 =>
          if !(fn.maySameObjAlias recv val || checkR8UseOp fn s1 recv) then none
          else some (severOnWrite TG FS fn recv wSlot s1)
    | .fieldLoad _ _ =>
      match inst.dst with
      | some dst =>
        if inst.dstTy.isStrongPtr then
          if canDefineOwned st dst then some (setLin (severOnDef fn dst st) dst (.owned 1)) else none
        else
          if canDefineNonOwned st dst then some (setLin (severOnDef fn dst st) dst .uninit) else none
      | none => none
    | .borrowFieldLoad _ _ =>
      match inst.dst with
      | some dst =>
        if canDefineNonOwned st dst then
          let v := if inst.dstTy.isStrongPtr then .borrowed 0 else .uninit
          some (setLin (severOnDef fn dst st) dst v)
        else none
      | none => none
    | .clearSlot recv wSlot => some (severAllPhiBorrows fn (severOnWrite TG FS fn recv wSlot st))
    | .weakRelease _ => some st
    | .weakDowngrade _ | .scalarOp _ _ _ | .zeroInit =>
      match inst.dst with
      | some dst =>
        if canDefineNonOwned st dst then some (setLin (severOnDef fn dst st) dst .uninit) else none
      | none => none
    | .weakUpgrade _ =>
      match inst.dst with
      | some dst =>
        if inst.dstTy.isStrongPtr then
          if canDefineOwned st dst then some (setLin (severOnDef fn dst st) dst (.owned 1)) else none
        else
          if canDefineNonOwned st dst then some (setLin (severOnDef fn dst st) dst .uninit) else none
      | none => none
    | .call _ args abi =>
      -- Check ReturnOwnership.borrowed param_index is not moved/consumed!
      let borrowRetOk := match abi.returnOwnership with
        | .borrowed (some k) => abi.paramOwnership[k]? == some .borrowed
        | _ => true
      if !borrowRetOk then none
      else
        match consumeCallArgsLin fn st loc args 0 args abi.paramOwnership st with
        | none => none
        | some s1 =>
          let s2 := severAllPhiBorrows fn (if isReadOnlyCallAbi abi then s1 else severAllSlotBorrows fn s1)
          match inst.dst with
          | none => some s2
          | some dst =>
            if !inst.dstTy.isStrongPtr then
              if canDefineNonOwned s2 dst then some (setLin (severOnDef fn dst s2) dst .uninit) else none
            else
              match abi.returnOwnership with
              | .owned | .fresh =>
                if canDefineOwned s2 dst then some (setLin (severOnDef fn dst s2) dst (.owned 1)) else none
              | .borrowed _ =>
                if canDefineNonOwned s2 dst then some (setLin (severOnDef fn dst s2) dst (.borrowed 0)) else none

/-- Compute R8 `LinState` after executing the first `k` instructions of block `b`. -/
def runR8Prefix (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction) (b : BlockId) :
    Nat → Option (RegId → LinState)
  | 0 => some (fn.linIn b)
  | k + 1 =>
    match runR8Prefix TG FS fn b k with
    | none => none
    | some st =>
      match fn.getInst? ⟨b, k⟩ with
      | none => none
      | some inst => stepR8Inst TG FS fn ⟨b, k⟩ inst st

/-- Phase 1 of branch-edge R8 transfer: consume `.move` strong-pointer arguments, severing
    Tier-2 phi-borrows before consuming any tracked root. -/
def consumeBranchMovesLin (fn : CoreFunction) :
    List BlockParam → List Operand → (RegId → LinState) → Option (RegId → LinState)
  | [], [], cur => some cur
  | bp :: bps, a :: restA, cur =>
    match bp.own with
    | .move =>
      if bp.ty.isStrongPtr then
        match a with
        | .reg r =>
          let root := fn.stripCopyAliases r
          if fn.isTrackedRoot root then
            let cur0 := severAllPhiBorrows fn cur
            match consumeLinState (cur0 root) with
            | some ns => consumeBranchMovesLin fn bps restA (setLin cur0 root ns)
            | none => none
          else consumeBranchMovesLin fn bps restA cur
        | _ => consumeBranchMovesLin fn bps restA cur
      else consumeBranchMovesLin fn bps restA cur
    | .borrowed => consumeBranchMovesLin fn bps restA cur
    | .moveUnique => none
  | _, _, _ => none

/-- Phase 2 of branch-edge R8 transfer: verify every `.borrowed` block-param argument is either
    externally pinned (`isExtPinnedBorrowDef`) or R8c-anchored on `stAfterMoves` (Tier-2 `isPhiBorrowDef`). -/
def checkBranchBorrowsLin (fn : CoreFunction) (stAfterMoves : RegId → LinState) :
    List BlockParam → List Operand → Bool
  | [], [] => true
  | bp :: bps, a :: restA =>
    let ok := match bp.own with
      | .borrowed =>
        if fn.isExtPinnedBorrowDef bp.reg then
          match a with
          | .constNull => true
          | .reg r => fn.isExtPinnedBorrowDef (fn.stripCopyAliases r)
          | .constScalar _ => false
        else
          match a with
          | .constNull => true
          | .reg _ => checkR8UseOp fn stAfterMoves a
          | .constScalar _ => false
      | _ => true
    ok && checkBranchBorrowsLin fn stAfterMoves bps restA
  | _, _ => false

/-- Consume branch-edge owning arguments and verify borrowed block-param pinning/anchoring. -/
def consumeBranchLin (fn : CoreFunction) (bps : List BlockParam) (args : List Operand)
    (stEnd : RegId → LinState) : Option (RegId → LinState) :=
  match consumeBranchMovesLin fn bps args stEnd with
  | none => none
  | some stM => if checkBranchBorrowsLin fn stM bps args then some stM else none

/-- Bind target block-param R8 states after branch-edge argument consumption. -/
def bindBranchParamsLin (fn : CoreFunction) : List BlockParam → (RegId → LinState) → Option (RegId → LinState)
  | [], cur => some cur
  | bp :: bps, cur =>
    if bp.own == .move && bp.ty.isStrongPtr then
      if canDefineOwned cur bp.reg then bindBranchParamsLin fn bps (setLin (severOnDef fn bp.reg cur) bp.reg (.owned 1))
      else none
    else if bp.own == .borrowed && bp.ty.isStrongPtr then
      if canDefineNonOwned cur bp.reg then bindBranchParamsLin fn bps (setLin (severOnDef fn bp.reg cur) bp.reg (.borrowed 0))
      else none
    else
      if canDefineNonOwned cur bp.reg then bindBranchParamsLin fn bps (setLin (severOnDef fn bp.reg cur) bp.reg .uninit)
      else none

/-! ### 4.2 Rules R1–R7: Witness Verification (`verify_acyclic_store_witness` & `verify_may_not_alias`) -/

/-- Subtype-quantified `DiffScc` check (R2, ADR 0015 §5.1, `low.rs:3670, 7192-7223`):
    rejects `DiffScc` unless EVERY closed non-primitive subtype `R' <: T_rx` has
    `sccId(alpha R') ≠ SCC_ID_UNIVERSAL` and cannot share a cyclic SCC with `T_val`. -/
def receiverSubtypesSafeForDiffScc (TG : TypeGraph) (FS : FieldSchema TG)
    (T_rx : TypeId) (valScc : SccId) (valCyc : Bool) : Bool :=
  FS.allNominalTypes.all fun R' =>
    if isSubtypeBool TG FS.maxSubDepth R' T_rx && !TG.isPrimLeaf R' then
      let rScc := TG.sccId (TG.alpha R')
      let rCyc := TG.isCyclicScc rScc
      (rScc != SCC_ID_UNIVERSAL) && !(rCyc && valCyc && (rScc == valScc))
    else true

/-- Verify all 4 `MayNotAliasReason` rules (R7, Guardrail B, `low.rs:3929-4080`). -/
def checkMayNotAlias (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction)
    (stAtSite : RegId → LinState) (rx : RegId) (rxAlloc : Option InstLoc)
    (recv val : Operand) (site : InstLoc) (reason : MayNotAliasReason) : Bool :=
  if fn.mayCopyAlias recv val then false
  else
    match reason with
    | .nullOrDisjointTypes =>
      match val with
      | .constNull | .constScalar _ => true
      | .reg _ =>
        match fn.opTy recv, fn.opTy val with
        | _, .nullTy | _, .scalar | _, .weak _ => true
        | .nominal T_u, .nominal T_v =>
          classesDisjointBool TG FS T_u T_v
        | _, _ => false
    | .receiverFreshAfterValue =>
      match rxAlloc with
      | none => false
      | some allocLoc =>
        valueUnescapedBetween fn rx (some allocLoc) site true &&
        fn.operandDefinedStrictlyBefore val allocLoc
    | .valueFreshAfterReceiver =>
      match val with
      | .reg vxRaw =>
        let vx := fn.stripCopyAliases vxRaw
        match fn.regDef vx with
        | some (.inst valAlloc) =>
          match fn.getInst? valAlloc with
          | some defInst =>
            CoreFunction.isFreshProducerInst defInst &&
            fn.strictlyDominates valAlloc site &&
            valueUnescapedBetween fn vx (some valAlloc) site false &&
            fn.operandDefinedStrictlyBefore recv valAlloc
          | none => false
        | _ => false
      | _ => false
    | .uniqueReceiverDistinctOwner =>
      match val with
      | .reg vxRaw =>
        let vx := fn.stripCopyAliases vxRaw
        let distinctRoot := vx != rx
        let isOwningDef :=
          match fn.regDef vx with
          | some (.param pidx) =>
            match fn.params[pidx]? with
            | some p => p.own == .move || p.own == .moveUnique
            | none => false
          | some (.inst defLoc) =>
            match fn.getInst? defLoc with
            | some dInst =>
              match dInst.op with
              | .alloc _ | .move _ | .fieldLoad _ _ | .weakUpgrade _ => true
              | .call _ _ abi =>
                abi.returnOwnership == .owned || abi.returnOwnership == .fresh
              | _ => false
            | none => false
          | _ => false
        let liveOwned := match stAtSite vx with
          | .owned c => c ≥ 1
          | _ => false
        distinctRoot && (fn.regTy vx).isStrongPtr && isOwningDef && liveOwned
      | _ => false

/-- Verify an `AcyclicStoreWitness` attached to `FieldStore` at `site` (R1–R7, `low.rs:3483-3926`). -/
def checkAcyclicWitness (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction)
    (stAtSite : RegId → LinState) (site : InstLoc) (inst : Inst)
    (recv val : Operand) (w : AcyclicStoreWitness) : Bool :=
  -- R1: exact receiver/value binding, strong nominal pointer receiver, exact effect-token match.
  let r1Ok :=
    (w.receiver == recv) &&
    (w.value == val) &&
    (w.effectToken == inst.effectIn) &&
    match fn.opTy recv with
    | .nominal _ => true
    | _ => false
  if !r1Ok then false
  else
    match w.reason with
    | .leafVal =>
      -- R3: LeafVal (null, scalar, weak, or closed nominal type with `TG.isLeaf = true`; rejects `openAny`).
      match val with
      | .constNull | .constScalar _ => true
      | .reg _ =>
        match fn.opTy val with
        | .scalar | .nullTy | .weak _ => true
        | .nominal T_val => TG.isLeaf T_val
        | .openAny => false
    | .diffScc rxScc valScc rxCyc valCyc =>
      -- R2: subtype-quantified DiffScc recomputed directly from `TG` (`low.rs:3614-3681`).
      match fn.opTy recv, fn.opTy val with
      | .nominal T_rx, .nominal T_val =>
        let closedRx := FS.allNominalTypes.contains T_rx
        let nonPrim := !TG.isPrimLeaf T_rx && !TG.isPrimLeaf T_val
        let expRxScc := TG.sccId (TG.alpha T_rx)
        let expRxCyc := TG.isCyclicScc expRxScc
        let expValScc := TG.sccId (TG.alpha T_val)
        let expValCyc := TG.isCyclicScc expValScc
        closedRx && nonPrim &&
        (rxScc == expRxScc) && (rxCyc == expRxCyc) &&
        (valScc == expValScc) && (valCyc == expValCyc) &&
        (expRxScc != SCC_ID_UNIVERSAL) && (expValScc != SCC_ID_UNIVERSAL) &&
        !(expRxCyc && expValCyc && (expRxScc == expValScc)) &&
        receiverSubtypesSafeForDiffScc TG FS T_rx expValScc expValCyc
      | _, _ => false
    | .freshDisjoint allocSite nonAlias =>
      -- R4 & R6 & R7: FreshDisjoint (dominating fresh alloc + unescaped with allowWriteInPlace=false).
      match recv with
      | .reg rxRaw =>
        let rx := fn.stripCopyAliases rxRaw
        match fn.regDef rx with
        | some (.inst defLoc) =>
          if defLoc != allocSite then false
          else match fn.getInst? allocSite with
            | none => false
            | some allocInst =>
              CoreFunction.isFreshProducerInst allocInst &&
              fn.strictlyDominates allocSite site &&
              valueUnescapedBetween fn rx (some allocSite) site false &&
              checkMayNotAlias TG FS fn stAtSite rx (some allocSite) recv val site nonAlias
        | _ => false
      | _ => false
    | .uniqueOwnedDisjoint nonAlias =>
      -- R5 & R6 & R7: UniqueOwnedDisjoint (`MoveUnique` param or fresh producer; R6 rejects Borrowed/ZeroInit/BlockParam).
      match recv with
      | .reg rxRaw =>
        let rx := fn.stripCopyAliases rxRaw
        match fn.regDef rx with
        | some (.param pidx) =>
          match fn.params[pidx]? with
          | some p =>
            (p.own == .moveUnique) &&
            valueUnescapedBetween fn rx none site true &&
            checkMayNotAlias TG FS fn stAtSite rx none recv val site nonAlias
          | none => false
        | some (.inst defLoc) =>
          match fn.getInst? defLoc with
          | none => false
          | some defInst =>
            CoreFunction.isFreshProducerInst defInst &&
            fn.strictlyDominates defLoc site &&
            valueUnescapedBetween fn rx (some defLoc) site true &&
            checkMayNotAlias TG FS fn stAtSite rx (some defLoc) recv val site nonAlias
        | some .zeroInit | some (.blockParam _ _) | none => false
      | _ => false

/-! ### 4.3 Full Function Checker (`checkDominators`, `checkWellTyped`, `checkR8`, `checkFunction`) -/

/-- Check validity of the dominator certificate `fn.dom`. -/
def checkDominators (fn : CoreFunction) : Bool :=
  let n := fn.blocks.length
  (n > 0) &&
  -- Entry block 0 has no predecessors and `dom 0 = {0}`.
  ((fn.dom 0).contains 0 && (fn.dom 0).all (fun d => d == 0)) &&
  ((List.range n).all fun b => !(fn.blockSuccs b).contains 0) &&
  -- Reflexivity, in-bounds, antisymmetry, and CFG-edge dominance propagation.
  ((List.range n).all fun b =>
    (fn.dom b).contains b &&
    ((fn.dom b).all fun d => d < n) &&
    ((fn.dom b).all fun d => if (fn.dom d).contains b then d == b else true) &&
    ((fn.blockSuccs b).all fun succ =>
      succ < n &&
      (fn.dom succ).all fun d => d == succ || (fn.dom b).contains d))

/-- Check that every register `r < fn.numRegs` has consistent `regDef`, acyclic `Copy` chains,
    and matches its declared `regTy` at its unique defining site. -/
def checkRegDefs (fn : CoreFunction) : Bool :=
  let paramsOk := (List.range fn.params.length).all fun i =>
    match fn.params[i]? with
    | some p =>
      p.reg < fn.numRegs &&
      fn.regDef p.reg == some (.param i) &&
      fn.regTy p.reg == p.ty
    | none => false
  let blocksOk := (List.range fn.blocks.length).all fun b =>
    match fn.blocks[b]? with
    | none => false
    | some blk =>
      let entryNoBParams := if b == 0 then blk.params.isEmpty else true
      let bpOk := (List.range blk.params.length).all fun i =>
        match blk.params[i]? with
        | some bp =>
          bp.reg < fn.numRegs &&
          fn.regDef bp.reg == some (.blockParam b i) &&
          fn.regTy bp.reg == bp.ty &&
          (bp.own == .move || bp.own == .borrowed)
        | none => false
      let instOk := (List.range blk.insts.length).all fun i =>
        match blk.insts[i]? with
        | some inst =>
          match inst.dst with
          | none => true
          | some d =>
            d < fn.numRegs &&
            fn.regDef d == some (.inst ⟨b, i⟩) &&
            fn.regTy d == inst.dstTy
        | none => false
      entryNoBParams && bpOk && instOk
  let defInverseOk := (List.range fn.numRegs).all fun r =>
    match fn.regDef r with
    | none => true
    | some .zeroInit => true
    | some (.param i) =>
      match fn.params[i]? with
      | some p => p.reg == r && fn.regTy r == p.ty
      | none => false
    | some (.blockParam b i) =>
      match fn.blocks[b]? with
      | some blk =>
        match blk.params[i]? with
        | some bp => bp.reg == r && fn.regTy r == bp.ty
        | none => false
      | none => false
    | some (.inst loc) =>
      match fn.getInst? loc with
      | some inst => inst.dst == some r && fn.regTy r == inst.dstTy
      | none => false
  let copyAcyclicOk := (List.range fn.numRegs).all fun r =>
    let root := fn.stripCopyAliases r
    root < fn.numRegs &&
    (fn.stepCopyAlias root).isNone &&
    match fn.stepCopyAlias r with
    | none => root == r
    | some src => src < fn.numRegs && fn.stripCopyAliases src == root && fn.regTy r == fn.regTy src
  paramsOk && blocksOk && defInverseOk && copyAcyclicOk

/-- Check static typing and SSA dominance of every instruction and terminator. -/
def checkTypingAndSSA (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction) : Bool :=
  (List.range fn.blocks.length).all fun b =>
    match fn.blocks[b]? with
    | none => false
    | some blk =>
      let instsOk := (List.range blk.insts.length).all fun i =>
        match blk.insts[i]? with
        | none => false
        | some inst =>
          let loc : InstLoc := ⟨b, i⟩
          let opsDom := (CoreFunction.instOperands inst.op).all (fun op => fn.operandDominatesInst op loc)
          let tyOk := match inst.op with
            | .alloc ty =>
              inst.dst.isSome && inst.dstTy == .nominal ty
            | .copy src =>
              inst.dst.isSome && inst.dstTy == fn.opTy src
            | .move src =>
              inst.dst.isSome && subStaticTyBool TG FS.maxSubDepth (fn.opTy src) inst.dstTy
            | .borrow src =>
              inst.dst.isSome && inst.dstTy == fn.opTy src && (fn.opTy src).isStrongPtr
            | .retain src | .release src =>
              inst.dst.isNone && (fn.opTy src).isStrongPtr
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
              | _ => false
          opsDom && tyOk
      let termOpsDom := (CoreFunction.termOperands blk.term).all (fun op => fn.operandDominatesTerm op b)
      let termTyOk := match blk.term with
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
               | _, _ => false)
      instsOk && termOpsDom && termTyOk

/-- Check R8 linearity certificate (`fn.linIn`) across entry, every block, every CFG edge,
    and every `FieldStore` witness R1–R7. -/
def checkR8AndWitnesses (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction) : Bool :=
  -- 1. Entry block 0 `linIn 0` matches parameter ownership declarations.
  let entryOk := (List.range fn.numRegs).all fun r =>
    match fn.regDef r with
    | some (.param idx) =>
      match fn.params[idx]? with
      | some p =>
        if !p.ty.isStrongPtr then fn.linIn 0 r == .uninit
        else match p.own with
          | .borrowed => fn.linIn 0 r == .borrowed 0
          | .move | .moveUnique => fn.linIn 0 r == .owned 1
      | none => false
    | _ => fn.linIn 0 r == .uninit
  -- 2. For every block `b`, verify `runR8Prefix` succeeds across all instructions,
  --    every elided `FieldStore` passes `checkAcyclicWitness` R1–R7, and terminator/edges satisfy R8.
  let blocksOk := (List.range fn.blocks.length).all fun b =>
    match fn.blocks[b]? with
    | none => false
    | some blk =>
      let witsOk := (List.range blk.insts.length).all fun idx =>
        match runR8Prefix TG FS fn b idx, blk.insts[idx]? with
        | some st, some inst =>
          match inst.op with
          | .fieldStore recv _ val _ (.elide w) =>
            checkAcyclicWitness TG FS fn st ⟨b, idx⟩ inst recv val w
          | _ => true
        | _, _ => false
      match runR8Prefix TG FS fn b blk.insts.length with
      | none => false
      | some stEnd =>
        let termUsesOk := (CoreFunction.termOperands blk.term).all (checkR8UseOp fn stEnd)
        let termEdgesOk :=
          match blk.term with
          | .ret val =>
            match fn.retOwn, val with
            | .owned, .reg r | .fresh, .reg r =>
              let root := fn.stripCopyAliases r
              if fn.isTrackedRoot root then
                (consumeLinState (stEnd root)).isSome
              else true
            | _, _ => true
          | _ =>
            (CoreFunction.termEdges blk.term).all fun (tgt, args) =>
              match fn.blocks[tgt]? with
              | none => false
              | some tblk =>
                match consumeBranchLin fn tblk.params args stEnd with
                | none => false
                | some stAfterConsume =>
                  match bindBranchParamsLin fn tblk.params stAfterConsume with
                  | none => false
                  | some stTarget =>
                    (List.range fn.numRegs).all fun r =>
                      if fn.stripCopyAliases r == r then
                        (stTarget r).le (fn.linIn tgt r)
                      else true
        witsOk && termUsesOk && termEdgesOk
  entryOk && blocksOk

/-- Top-level executable Core-IR static checker (`LowVerifier` R1–R8). -/
def checkFunction (TG : TypeGraph) (FS : FieldSchema TG) (fn : CoreFunction) : Bool :=
  checkDominators fn &&
  checkRegDefs fn &&
  checkTypingAndSSA TG FS fn &&
  checkR8AndWitnesses TG FS fn

end CoreVerifier

end SSCC.CoreIR
