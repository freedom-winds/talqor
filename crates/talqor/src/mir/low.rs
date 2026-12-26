//! Backend-independent Typed LowMIR.
//!
//! LowMIR is a persistent, verified hand-off from SSA MidMIR to native
//! backends.  It exposes physical scalar/pointer categories, memory effects,
//! alias classes and proof-bearing unchecked operations without committing to
//! either Cranelift or LLVM data structures.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::ast::{BinaryOp, UnaryOp};
use crate::hir::TyKind;
use crate::mir::mid::{
    is_safe_const_int_div_mod, MidAliasClass, MidBlock, MidEffectDefinition, MidEffectId,
    MidFunction, MidMemoryOp, MidOperand, MidOperandKind, MidRValue, MidTerminator,
    MidValueDefinition,
};
use crate::mir::opt::{classify_runtime_call, compute_type_sccs, RuntimeEffect, TypeSccGraph};
use crate::mir::{
    BlockId, LocalId, MirFieldLayout, MirFieldStorageKind, MirFuncSig, MirModule, MirTypeLayout,
};

#[path = "low_prepare.rs"]
pub mod low_prepare;
pub use low_prepare::{
    apply_br_live_root_filter, apply_br_live_root_filter_with_options,
    capture_returned_source_locals, compute_ptr_offset_origins, fold_heap_ptr_offset_stores,
    inline_slice_may_close_cycle, materialize_exit_arc_cleanup, normalize_mir_cfg_for_low,
    prepare_low_module, prepare_low_module_with_br_filter, prepare_low_module_with_hazards,
    prepare_low_module_with_hazards_and_timings, rebuild_low_effect_chain,
    record_codegen_low_prepare_timings, record_frontend_timings,
    record_verify_persistent_ir_timings, reset_last_compile_timings,
    snapshot_last_compile_timings, CompileStageTimingsSnapshot, LowModule,
    LowPrepareHazardOptions, LowPrepareOptions, LowPrepareTimings, LowStackSlot,
    LowWitnessSiteDesc,
};

pub type LowValueId = u32;
pub type LowProofId = u32;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LowScalarType {
    I1,
    I64,
    F64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LowPointerKind {
    String,
    Object,
    List,
    Tuple,
    Dict,
    Vector,
    Closure,
    Iterator,
    Exception,
    Task,
    PyObject,
    Tensor,
    Slice,
    Buffer,
    TextSink,
    TaskFrame,
    /// Headerless, 8-byte aligned stack-allocated value `struct` slot
    /// (ADR 0013 / ADR 0014 §4.1.4). Never passed to `talqor_arc_retain` / `talqor_arc_release`.
    StructSlot,
    /// Non-owning weak reference slot (`TAG_WEAK`, null = `0`).
    Weak,
    Opaque,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LowType {
    Void,
    Unit,
    Scalar(LowScalarType),
    Pointer(LowPointerKind),
}

impl LowType {
    pub const I1: Self = Self::Scalar(LowScalarType::I1);
    pub const I64: Self = Self::Scalar(LowScalarType::I64);
    pub const F64: Self = Self::Scalar(LowScalarType::F64);

    pub fn from_tykind(ty: &TyKind) -> Self {
        Self::from_tykind_with_layouts(ty, &BTreeMap::new())
    }

    pub fn from_tykind_with_layouts(
        ty: &TyKind,
        layouts: &BTreeMap<String, MirTypeLayout>,
    ) -> Self {
        match ty {
            TyKind::Int64 | TyKind::Any => Self::I64,
            TyKind::Float64 => Self::F64,
            TyKind::Bool => Self::I1,
            TyKind::None => Self::Unit,
            TyKind::Void => Self::Void,
            TyKind::Class(name) => {
                if layouts.get(name).is_some_and(|layout| layout.is_structure) {
                    Self::Pointer(LowPointerKind::StructSlot)
                } else {
                    Self::Pointer(LowPointerKind::Object)
                }
            }
            TyKind::List(_) => Self::Pointer(LowPointerKind::List),
            TyKind::Nullable(inner) => match inner.non_null() {
                // `Struct?` is heap-boxed with a 24-byte `TalqorObjectHeader`
                // (ADR 0013 §2.2.7 / ADR 0014 §4.1.4), distinct from stack `StructSlot`.
                TyKind::Class(name)
                    if layouts.get(name).is_some_and(|layout| layout.is_structure) =>
                {
                    Self::Pointer(LowPointerKind::Object)
                }
                other if other.is_pointer() => Self::from_tykind_with_layouts(other, layouts),
                TyKind::None | TyKind::Void => Self::Unit,
                _ => Self::I64,
            },
            TyKind::String => Self::Pointer(LowPointerKind::String),
            TyKind::Object | TyKind::Enum(_) => Self::Pointer(LowPointerKind::Object),
            TyKind::Tuple => Self::Pointer(LowPointerKind::Tuple),
            TyKind::Dict => Self::Pointer(LowPointerKind::Dict),
            TyKind::Vector => Self::Pointer(LowPointerKind::Vector),
            TyKind::Closure | TyKind::Func { .. } => Self::Pointer(LowPointerKind::Closure),
            TyKind::Iterator => Self::Pointer(LowPointerKind::Iterator),
            TyKind::Exception => Self::Pointer(LowPointerKind::Exception),
            TyKind::Task => Self::Pointer(LowPointerKind::Task),
            TyKind::PyObject => Self::Pointer(LowPointerKind::PyObject),
            TyKind::Tensor => Self::Pointer(LowPointerKind::Tensor),
        }
    }

    fn is_address(self) -> bool {
        matches!(self, Self::I64 | Self::Pointer(_))
    }
}

/// Interior-pointer provenance for `talqor_intrinsic_ptr_offset` results (and their
/// `LowOp::Copy` / `LowBlockParam` derivatives) rooted at a strong heap object (`#120` item 2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PtrOffsetOrigin {
    /// Derived from strong heap `root` at constant byte offset `byte_offset`.
    HeapRoot {
        root: LowValueId,
        byte_offset: i64,
    },
    /// Dynamic offset, overflow, conflicting roots/offsets, or erased `Any`/heap base.
    Ambiguous,
}

/// Post-call SSCC store barrier (and `--sscc-compress-scc` pre/post inline-mutation guard)
/// attached to a `LowOp::Call` receiving an interior pointer to a cycle-capable embedded
/// `InlineStruct` (`#120` item 3).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct InlineStructMutationBarrier {
    pub root: LowValueId,
    pub slot_offset: u32,
    /// Number of 8-byte payload slots covered (`u32::MAX` => whole object).
    pub num_slots: u32,
    pub arg_index: u16,
    pub site_id: Option<u32>,
}

/// Physical element kind for [`LowOp::Print`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LowPrintKind {
    Int,
    Float,
    Bool,
    Str,
}

/// Physical scalar operand kind for [`LowOp::StringFrom`] and [`LowOp::Power`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LowScalarKind {
    Int,
    Float,
}

#[derive(Debug, Clone)]
pub struct LowFunction {
    pub name: String,
    pub source_sig: MirFuncSig,
    pub signature: LowSignature,
    pub source_local_types: Vec<LowType>,
    pub source_value_types: Vec<TyKind>,
    pub type_layouts: BTreeMap<String, MirTypeLayout>,
    pub blocks: Vec<LowBlock>,
    pub values: Vec<LowValue>,
    pub effects: Vec<LowEffectValue>,
    pub entry_effect: MidEffectId,
    pub proofs: Vec<LowProof>,
    pub is_closure_body: bool,
    pub is_async_resume: bool,
    /// Sorted, deduplicated entry-prologue stack slots for value `struct`s.
    pub stack_slots: Vec<LowStackSlot>,
    /// True once explicit exit `ArcRelease` / `ReleaseStackSlot` cleanup and
    /// `inline_struct_barriers` have been materialized by `low_prepare`.
    pub explicit_arc_cleanup: bool,
    pub witness_by_site: BTreeMap<(BlockId, usize), LowProofId>,
    pub site_id_by_inst: BTreeMap<(BlockId, usize), u32>,
    pub bounds_proof_by_site: BTreeMap<(BlockId, usize), LowProofId>,
    pub inline_struct_barriers: BTreeMap<(BlockId, usize), Vec<InlineStructMutationBarrier>>,
    /// Release sites `(block_id, inst_idx)` statically proved live-root anchored
    /// (Joisha ISMM 2007 §3.4) for `--br-live-root-filter`. Empty when disabled.
    pub br_live_root_filtered_releases: BTreeSet<(BlockId, usize)>,
    /// Deliberately unsafe elided store sites populated ONLY under
    /// `--sscc-unsafe-hazard=no-self-check`. Always empty in verified sound builds.
    pub unsafe_hazard_elided_sites: BTreeSet<(BlockId, usize)>,
    /// Static hazard audit bitmask (`HAZARD_SITE_*`) per store site populated ONLY
    /// under `--sscc-hazard-shadow`. Empty in normal builds.
    pub hazard_site_flags: BTreeMap<(BlockId, usize), u64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LowSignature {
    pub params: Vec<LowType>,
    pub param_ownership: Vec<ParamOwnership>,
    pub return_ty: LowType,
    pub return_ownership: ReturnOwnership,
    pub abi: CallConvention,
    pub is_sret: bool,
    pub sret_byte_size: Option<u32>,
}

#[derive(Debug, Clone)]
pub struct LowBlock {
    pub id: BlockId,
    pub params: Vec<LowBlockParam>,
    pub effect_param: Option<LowEffectParam>,
    pub instructions: Vec<LowInstruction>,
    pub terminator: LowTerminator,
}

#[derive(Debug, Clone)]
pub struct LowBlockParam {
    pub value: LowValueId,
    pub ty: LowType,
    pub incoming: Vec<(BlockId, LowOperand)>,
}

#[derive(Debug, Clone)]
pub struct LowEffectParam {
    pub token: MidEffectId,
    pub incoming: Vec<(BlockId, MidEffectId)>,
}

#[derive(Debug, Clone)]
pub struct LowInstruction {
    pub result: LowValueId,
    pub ty: LowType,
    pub op: LowOp,
    pub effect: LowEffectKind,
    pub effect_flow: Option<LowEffectFlow>,
}

#[derive(Debug, Clone)]
pub struct LowValue {
    pub id: LowValueId,
    pub ty: LowType,
    pub definition: LowValueDefinition,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LowValueDefinition {
    Parameter { index: usize },
    /// Deterministic all-zero bit initialization (ADR 0014 §4.1.1; never LLVM `undef`/`poison`).
    ZeroInit,
    BlockParam { block: BlockId },
    Instruction { block: BlockId, index: usize },
}

#[derive(Debug, Clone)]
pub struct LowEffectValue {
    pub id: MidEffectId,
    pub definition: LowEffectDefinition,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LowEffectDefinition {
    Entry,
    BlockParam { block: BlockId },
    Instruction { block: BlockId, index: usize },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LowEffectFlow {
    pub input: MidEffectId,
    pub output: MidEffectId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LowEffectKind {
    Pure,
    Read,
    Write,
    Allocate,
    Control,
    Unknown,
}

impl LowEffectKind {
    pub const fn requires_token(self) -> bool {
        !matches!(self, Self::Pure)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct LowOperand {
    pub ty: LowType,
    pub kind: LowOperandKind,
}

#[derive(Debug, Clone, PartialEq)]
pub enum LowOperandKind {
    Value(LowValueId),
    ConstInt(i64),
    ConstFloat(f64),
    ConstBool(bool),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallConvention {
    Talqor,
    C,
    Runtime,
    Closure,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArgumentAccess {
    None,
    Read,
    Write,
    ReadWrite,
    Capture,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallEffects {
    pub reads_memory: bool,
    pub writes_memory: bool,
    pub allocates: bool,
    pub may_throw: bool,
    pub may_suspend: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ParamOwnership {
    /// Non-ARC scalar, Unit, Void, or by-value struct copy (no ARC transfer).
    None,
    /// Non-owning borrowed handle (+0). Caller keeps an owning root live across the call.
    /// Callee MUST NOT release without retaining. Unless `argument_access[i] == Capture`,
    /// callee MUST NOT store into heap/global, return without retaining, or call `talqor_weak_downgrade`.
    Borrowed,
    /// Owning transfer (+1). Caller passes a live owning value (Fresh/UniqueOwned/Owned/Shared/Immortal),
    /// transitioning the caller's binding to `Consumed`. Callee owns release/forwarding on all exits.
    Move,
    /// Exclusive owning transfer (+1, rc == 1, in_deg_heap == 0, has_weak == 0).
    /// Caller MUST pass `Fresh` or `UniqueOwned` (becoming `Consumed`) and MUST NOT pass any
    /// aliasing `Borrowed` argument in another slot of the same call.
    MoveUnique,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ReturnOwnership {
    /// Void, Unit, or non-ARC scalar.
    None,
    /// Caller receives one owning ARC reference (+1); callee transfers ownership (`Shared`/`Owned`).
    Owned,
    /// Caller receives an exclusive newly allocated/unaliased reference (+1, rc == 1,
    /// in_deg_heap == 0, has_weak == 0); equivalent to `returns_fresh == true`.
    Fresh,
    /// Non-owning borrowed handle tied to the lifetime of `param_index` (e.g. `talqor_task_get_local_ptr`).
    /// INVALID if `param_index == Some(i)` and `param_ownership[i] ∈ {Move, MoveUnique}` (would dangle).
    Borrowed { param_index: Option<usize> },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallAbi {
    pub convention: CallConvention,
    pub params: Vec<LowType>,
    pub return_ty: LowType,
    pub argument_access: Vec<ArgumentAccess>,
    pub param_ownership: Vec<ParamOwnership>,
    pub effects: CallEffects,
    pub returns_fresh: bool,
    pub return_ownership: ReturnOwnership,
    pub field_writes: crate::mir::opt::FieldWriteSummary,
}

/// Interprocedural ABI ownership & header-mutation summary for a Talqor function
/// (Milestone 3B locked boundary type; invariant: all three `Vec`s have length
/// `func.sig.params.len()`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionCallAbiSummary {
    pub param_access: Vec<ArgumentAccess>,
    pub param_ownership: Vec<ParamOwnership>,
    /// True iff callee (transitively) performs zero writes to `param[i]`'s ARC header
    /// (`+0 ref_count`, `+16 vtable_ptr` color/flag bits, `+40 flags` — no `retain`/`release`/
    /// `weak_downgrade`/`weak_upgrade`/store-barrier, and no GC/SSCC-triggering call when
    /// `param[i]` is cycle-capable or unknown). Required before LLVM emits `readonly`.
    pub param_no_header_writes: Vec<bool>,
    pub return_ownership: ReturnOwnership,
    /// True iff internal, non-exported, not `extern "C"`, not `__talqor_main`,
    /// not referenced by `FuncAddr`, `!is_closure_body`, `!is_async_resume`, and not `sret`.
    pub is_internal_direct_only: bool,
    /// Sound over-approximation of written nominal `(Class, byte_offset)` fields & list mutations
    /// (`UNANALYZED` = fail-closed conservative top).
    pub field_writes: crate::mir::opt::FieldWriteSummary,
}

pub type ModuleCallAbiMap = BTreeMap<String, FunctionCallAbiSummary>;

/// Compile-time SSCC witness elision telemetry aggregated across a module.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SsccCompileStats {
    pub emitted: u64,
    pub eliminated_diffscc: u64,
    pub eliminated_fresh: u64,
    pub eliminated_unique: u64,
    pub eliminated_leaf: u64,
}

impl SsccCompileStats {
    pub const ZERO: Self = Self {
        emitted: 0,
        eliminated_diffscc: 0,
        eliminated_fresh: 0,
        eliminated_unique: 0,
        eliminated_leaf: 0,
    };

    pub const fn total(&self) -> u64 {
        self.emitted
            + self.eliminated_diffscc
            + self.eliminated_fresh
            + self.eliminated_unique
            + self.eliminated_leaf
    }

    pub fn merge(&mut self, other: Self) {
        self.emitted = self.emitted.saturating_add(other.emitted);
        self.eliminated_diffscc = self
            .eliminated_diffscc
            .saturating_add(other.eliminated_diffscc);
        self.eliminated_fresh = self.eliminated_fresh.saturating_add(other.eliminated_fresh);
        self.eliminated_unique = self
            .eliminated_unique
            .saturating_add(other.eliminated_unique);
        self.eliminated_leaf = self.eliminated_leaf.saturating_add(other.eliminated_leaf);
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LowAliasClass {
    Unknown,
    Stack(LocalId),
    ContainerData(LowValueId),
    TaskFrame(LowValueId),
}

#[derive(Debug, Clone, PartialEq)]
pub enum LowOp {
    Copy(LowOperand),
    Binary {
        op: BinaryOp,
        left: LowOperand,
        right: LowOperand,
    },
    Unary {
        op: UnaryOp,
        operand: LowOperand,
    },
    Load {
        address: LowOperand,
        loaded_ty: LowType,
        alias: LowAliasClass,
        alignment: u32,
    },
    Store {
        address: LowOperand,
        value: LowOperand,
        stored_ty: LowType,
        alias: LowAliasClass,
        alignment: u32,
    },
    Guard {
        condition: LowOperand,
        proof: LowProofId,
    },
    Assume {
        condition: LowOperand,
    },
    SliceGuard {
        base: LowOperand,
        start: LowOperand,
        end: LowOperand,
        element_ty: LowType,
        proof: LowProofId,
    },
    SliceLoadUnchecked {
        slice: LowOperand,
        index: LowOperand,
        element_ty: LowType,
        proof: LowProofId,
        alias: LowAliasClass,
    },
    VectorGetChecked {
        vector: LowOperand,
        index: LowOperand,
        element_ty: LowType,
    },
    VectorLoadUnchecked {
        vector: LowOperand,
        index: LowOperand,
        element_ty: LowType,
        proof: LowProofId,
        alias: LowAliasClass,
    },
    ListGetChecked {
        list: LowOperand,
        index: LowOperand,
        element_ty: LowType,
    },
    ListLoadUnchecked {
        list: LowOperand,
        index: LowOperand,
        element_ty: LowType,
        proof: LowProofId,
        alias: LowAliasClass,
    },
    BufferAlloc {
        capacity: LowOperand,
        element_ty: LowType,
    },
    BufferPushUnchecked {
        buffer: LowOperand,
        value: LowOperand,
        proof: LowProofId,
    },
    BufferLoadUnchecked {
        buffer: LowOperand,
        index: LowOperand,
        element_ty: LowType,
        proof: LowProofId,
    },
    BufferMaterialize {
        buffer: LowOperand,
        result_kind: LowPointerKind,
    },
    Text(TextOp),
    Task(TaskOp),
    Call {
        callee: LowCallee,
        args: Vec<LowOperand>,
        abi: CallAbi,
    },
    FunctionAddress(String),
    StackSlotAddr {
        slot_id: u32,
    },
    ArcRelease {
        tag: i64,
        value: LowOperand,
    },
    ReleaseStackSlot {
        slot_id: u32,
    },
    Print {
        kind: LowPrintKind,
        value: LowOperand,
    },
    StringFrom {
        kind: LowScalarKind,
        value: LowOperand,
    },
    StringConcat {
        left: LowOperand,
        right: LowOperand,
    },
    StringLiteral(String),
    ImmortalStringLiteral(String),
    Power {
        kind: LowScalarKind,
        left: LowOperand,
        right: LowOperand,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub enum TextOp {
    New { capacity: LowOperand },
    AppendBytes { sink: LowOperand, bytes: String },
    AppendInt { sink: LowOperand, value: LowOperand },
    AppendFloat { sink: LowOperand, value: LowOperand },
    AppendBool { sink: LowOperand, value: LowOperand },
    Len { sink: LowOperand },
    Clear { sink: LowOperand },
    Finish { sink: LowOperand },
}

#[derive(Debug, Clone, PartialEq)]
pub enum TaskOp {
    ReadyValue {
        value: LowOperand,
    },
    Poll {
        task: LowOperand,
    },
    FrameLoad {
        frame: LowOperand,
        slot: LowOperand,
        loaded_ty: LowType,
        alias: LowAliasClass,
    },
    FrameStore {
        frame: LowOperand,
        slot: LowOperand,
        value: LowOperand,
        alias: LowAliasClass,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub enum LowCallee {
    Direct(String),
    Runtime(String),
    Closure(LowOperand),
    Virtual {
        receiver: LowOperand,
        base_class: String,
        vtable_slot: usize,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub enum LowTerminator {
    Return(LowOperand),
    ReturnVoid,
    Goto(BlockId),
    Branch {
        cond: LowOperand,
        then_block: BlockId,
        else_block: BlockId,
    },
}

#[derive(Debug, Clone)]
pub struct LowProof {
    pub id: LowProofId,
    pub kind: LowProofKind,
    pub definition: LowProofDefinition,
}

pub type SccId = u32;
pub const SCC_ID_UNIVERSAL: SccId = 0;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MayNotAliasReason {
    /// Stored value is statically null (`0` / `None`), or receiver and value
    /// have disjoint concrete nominal types (no subtype overlap; excludes
    /// `List(Any)` and all `v_top` dynamic containers).
    NullOrDisjointTypes,
    /// Receiver is `Fresh` at `alloc_site` strictly dominating the store,
    /// and `value` is a live unconsumed operand defined strictly prior to `alloc_site`.
    ReceiverFreshAfterValue,
    /// Stored value is `Fresh` at its defining site strictly dominating the store,
    /// and `receiver` is a live unconsumed operand defined strictly prior to it.
    ValueFreshAfterReceiver,
    /// Receiver is `UniqueOwned`/`Fresh` (`rc == 1`, `in_deg_heap == 0`, `has_weak == 0`)
    /// and `value` is a distinct (`value != receiver`), simultaneously live owning (+1)
    /// handle (`Fresh`/`UniqueOwned`/`Owned`/`Shared`, never `Borrowed`).
    UniqueReceiverDistinctOwner,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AcyclicWitnessReason {
    /// Distinct SCCs in closed-world `G_T`, or at least one trivial (acyclic) SCC.
    /// Falsifies Theorem 2.1(1).
    DiffScc {
        receiver_scc: SccId,
        value_scc: SccId,
        receiver_cyclic: bool,
        value_cyclic: bool,
    },
    /// Receiver is `Fresh` at `effect_token` AND `MayNotAlias(receiver, value)`.
    /// Falsifies Theorem 2.1(2).
    FreshDisjoint {
        alloc_site: LowProofDefinition,
        non_alias: MayNotAliasReason,
    },
    /// Receiver is `UniqueOwned` at `effect_token` AND `MayNotAlias(receiver, value)`.
    /// Falsifies Theorem 2.1(2).
    UniqueOwnedDisjoint { non_alias: MayNotAliasReason },
    /// Stored value is `Leaf` (null, scalar, `Immortal`, or zero strong edges into `V_T`).
    /// Falsifies Theorem 2.1(3).
    LeafVal,
}

/// Proven source for the upper bound of a [`LowProofKind::IndVarBounds`] witness.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BoundsUpperSource {
    /// Length load (`talqor_intrinsic_{list,vector}_len_known` / `talqor_{list,vec}_len`)
    /// matching `container` and dominating `loop_header`.
    ContainerLen(LowProofDefinition),
    /// `len(container) - offset` with `offset >= 0`.
    ContainerLenMinus {
        len_def: LowProofDefinition,
        offset: i64,
    },
    /// Fill constructor (`talqor_typed_list_fill_{i64,f64}` or `talqor_list_fill_dynamic`)
    /// defining `container` with exact constant `alloc_len >= 0` (never `with_capacity`).
    ConstAllocLen {
        alloc_def: LowProofDefinition,
        alloc_len: i64,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub enum LowProofKind {
    DominatingGuard {
        condition: LowOperand,
    },
    /// Structural witness that `index < upper_bound` holds on the unique-predecessor
    /// true CFG edge into `guarded_block` (ADR 0014 §4.1.6 / `talqor_advice.md` #5).
    /// Does not by itself prove `0 <= index`, `upper_bound <= len(container)`, or
    /// absence of intervening length mutations (superseded by `IndVarBounds` in 3B–3C).
    BranchBounds {
        condition: LowOperand,
        index: LowOperand,
        upper_bound: LowOperand,
        guarded_block: BlockId,
    },
    /// Machine-checkable induction-variable bounds witness (Milestone 3B R10):
    /// proves `0 <= index < len(container)` on every entry to `guarded_block` without
    /// `i64` wraparound or intervening container length mutation.
    IndVarBounds {
        container: LowOperand,
        index: LowOperand,
        iv: LowValueId,
        offset: i64,
        init_const_min: i64,
        step: i64,
        loop_header: BlockId,
        guarded_block: BlockId,
        condition: LowOperand,
        upper_bound: LowOperand,
        upper_inclusive: bool,
        upper_source: BoundsUpperSource,
    },
    SliceBounds {
        base: LowOperand,
        start: LowOperand,
        end: LowOperand,
    },
    /// Structural witness proving a strong heap store cannot close a new reference cycle
    /// (ADR 0014 §4.3). Validated against its defining/consuming store site; never valid
    /// as a proof for non-store unchecked operations.
    AcyclicStoreWitness {
        receiver: LowOperand,
        value: LowOperand,
        effect_token: MidEffectId,
        reason: AcyclicWitnessReason,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct LowProofDefinition {
    pub block: BlockId,
    pub instruction: usize,
}

impl LowFunction {
    pub fn from_mid(mid: &MidFunction) -> Result<Self, String> {
        Self::from_mid_with_layouts(mid, &BTreeMap::new())
    }

    pub fn from_mid_with_layouts(
        mid: &MidFunction,
        type_layouts: &BTreeMap<String, MirTypeLayout>,
    ) -> Result<Self, String> {
        Self::from_mid_with_abis(mid, type_layouts, None)
    }

    pub fn from_mid_with_abis(
        mid: &MidFunction,
        type_layouts: &BTreeMap<String, MirTypeLayout>,
        call_abis: Option<&ModuleCallAbiMap>,
    ) -> Result<Self, String> {
        mid.verify()?;
        LowBuilder::new(mid, type_layouts, call_abis).build()
    }

    /// Assign dense `LowProofId`s, append `proofs`, and re-run [`LowFunction::verify`].
    /// Truncates back to the previous proof count on `Err` so `self` never retains unverified proofs.
    pub fn attach_verified_proofs(&mut self, proofs: Vec<LowProof>) -> Result<(), String> {
        self.attach_verified_proofs_with_unsafe_hazard(proofs, None)
    }

    pub fn attach_verified_proofs_with_unsafe_hazard(
        &mut self,
        proofs: Vec<LowProof>,
        unsafe_hazard: Option<crate::SsccUnsafeHazard>,
    ) -> Result<(), String> {
        let prev_len = self.proofs.len();
        self.proofs.reserve(proofs.len());
        for mut proof in proofs {
            proof.id = self.proofs.len() as LowProofId;
            self.proofs.push(proof);
        }
        if let Err(err) = self.verify_with_unsafe_hazard(unsafe_hazard) {
            self.proofs.truncate(prev_len);
            return Err(err);
        }
        Ok(())
    }

    /// Assign dense `LowProofId`s and append `proofs` without invoking `LowVerifier`.
    /// ONLY used under the opt-in Experiment B `--no-low-verifier` compile-time ablation;
    /// production compilation always calls `attach_verified_proofs*`.
    pub fn attach_proofs_unchecked(&mut self, proofs: Vec<LowProof>) {
        self.proofs.reserve(proofs.len());
        for mut proof in proofs {
            proof.id = self.proofs.len() as LowProofId;
            self.proofs.push(proof);
        }
    }

    pub fn verify(&self) -> Result<(), String> {
        self.verify_with_unsafe_hazard(None)
    }

    pub fn verify_with_unsafe_hazard(
        &self,
        unsafe_hazard: Option<crate::SsccUnsafeHazard>,
    ) -> Result<(), String> {
        LowVerifier::new(self)?.verify_with_unsafe_hazard(unsafe_hazard)
    }
}

/// Summary of LowMIR lowering coverage for `--mir-stats` diagnostics.
#[derive(Debug, Clone)]
pub struct LowCodegenSummary {
    pub lowered_functions: usize,
    pub fallback_functions: usize,
    pub diagnostics: Vec<String>,
}

static LOW_CODEGEN_LOWERED: AtomicUsize = AtomicUsize::new(0);
static LOW_CODEGEN_FALLBACK: AtomicUsize = AtomicUsize::new(0);

/// Cumulative `(lowered, fallback)` function counts for compiler diagnostics.
pub fn low_codegen_counters() -> (usize, usize) {
    (
        LOW_CODEGEN_LOWERED.load(Ordering::Relaxed),
        LOW_CODEGEN_FALLBACK.load(Ordering::Relaxed),
    )
}

/// Record cumulative `(lowered, fallback)` backend preparation counts.
pub fn record_low_codegen_counts(lowered: usize, fallback: usize) {
    LOW_CODEGEN_LOWERED.fetch_add(lowered, Ordering::Relaxed);
    LOW_CODEGEN_FALLBACK.fetch_add(fallback, Ordering::Relaxed);
}

/// Analyze LowMIR lowering coverage for `--mir-stats` without mutating process counters.
///
/// Backed directly by [`prepare_low_module`] (`fallback_functions == 0` for every valid module).
pub fn summarize_module_for_codegen(source: &MirModule) -> LowCodegenSummary {
    match prepare_low_module(source, None, None, LowPrepareOptions::default()) {
        Ok(low_mod) => LowCodegenSummary {
            lowered_functions: low_mod.functions.len(),
            fallback_functions: 0,
            diagnostics: Vec::new(),
        },
        Err(reason) => LowCodegenSummary {
            lowered_functions: 0,
            fallback_functions: source.functions.len(),
            diagnostics: vec![format!("LowMIR lowering error: {reason}")],
        },
    }
}

struct LowBuilder<'a> {
    mid: &'a MidFunction,
    type_layouts: &'a BTreeMap<String, MirTypeLayout>,
    call_abis: Option<&'a ModuleCallAbiMap>,
    proofs: Vec<LowProof>,
    guard_by_site: BTreeMap<(BlockId, usize), LowProofId>,
    predecessors: Vec<BTreeSet<BlockId>>,
    dominators: Vec<BTreeSet<BlockId>>,
}

impl<'a> LowBuilder<'a> {
    fn new(
        mid: &'a MidFunction,
        type_layouts: &'a BTreeMap<String, MirTypeLayout>,
        call_abis: Option<&'a ModuleCallAbiMap>,
    ) -> Self {
        let predecessors = low_predecessors_from_mid(&mid.blocks);
        let dominators = compute_dominators(&predecessors);
        Self {
            mid,
            type_layouts,
            call_abis,
            proofs: Vec::new(),
            guard_by_site: BTreeMap::new(),
            predecessors,
            dominators,
        }
    }

    fn lower_ty(&self, ty: &TyKind) -> LowType {
        LowType::from_tykind_with_layouts(ty, self.type_layouts)
    }

    fn lower_operand(&self, operand: &MidOperand) -> LowOperand {
        LowOperand {
            ty: self.lower_ty(&operand.ty),
            kind: match operand.kind {
                MidOperandKind::Value(value) => LowOperandKind::Value(value),
                MidOperandKind::ConstInt(value) => LowOperandKind::ConstInt(value),
                MidOperandKind::ConstFloat(value) => LowOperandKind::ConstFloat(value),
                MidOperandKind::ConstBool(value) => LowOperandKind::ConstBool(value),
            },
        }
    }

    fn lower_operands(&self, operands: &[MidOperand]) -> Vec<LowOperand> {
        operands
            .iter()
            .map(|operand| self.lower_operand(operand))
            .collect()
    }

    fn lower_terminator(&self, terminator: &MidTerminator) -> LowTerminator {
        match terminator {
            MidTerminator::Return(value) => LowTerminator::Return(self.lower_operand(value)),
            MidTerminator::ReturnVoid => LowTerminator::ReturnVoid,
            MidTerminator::Goto(target) => LowTerminator::Goto(*target),
            MidTerminator::Branch {
                cond,
                then_block,
                else_block,
            } => LowTerminator::Branch {
                cond: self.lower_operand(cond),
                then_block: *then_block,
                else_block: *else_block,
            },
        }
    }

    fn build(mut self) -> Result<LowFunction, String> {
        self.collect_guards()?;
        let blocks = self
            .mid
            .blocks
            .iter()
            .map(|block| self.lower_block(block))
            .collect::<Result<Vec<_>, _>>()?;
        let values = self
            .mid
            .values
            .iter()
            .map(|value| LowValue {
                id: value.id,
                ty: self.lower_ty(&value.ty),
                definition: lower_value_definition(value.definition),
            })
            .collect();
        let source_value_types = self
            .mid
            .values
            .iter()
            .map(|value| value.ty.clone())
            .collect();
        let effects = self
            .mid
            .effects
            .iter()
            .map(|effect| LowEffectValue {
                id: effect.id,
                definition: lower_effect_definition(effect.definition),
            })
            .collect();
        let mut signature = LowSignature {
            params: self
                .mid
                .sig
                .params
                .iter()
                .map(|ty| self.lower_ty(ty))
                .collect(),
            param_ownership: self
                .mid
                .sig
                .params
                .iter()
                .map(|ty| default_param_ownership(ty, self.type_layouts))
                .collect(),
            return_ty: self.lower_ty(&self.mid.sig.return_ty),
            return_ownership: default_return_ownership(&self.mid.sig.return_ty, self.type_layouts),
            abi: CallConvention::Talqor,
            is_sret: false,
            sret_byte_size: None,
        };
        if let Some(summary) = self.call_abis.and_then(|map| map.get(&self.mid.name)) {
            if summary.param_ownership.len() == self.mid.sig.params.len() {
                signature.param_ownership = summary.param_ownership.clone();
                signature.return_ownership = summary.return_ownership;
            }
        }
        let function = LowFunction {
            name: self.mid.name.clone(),
            source_sig: self.mid.sig.clone(),
            signature,
            source_local_types: self
                .mid
                .source_locals
                .iter()
                .map(|local| self.lower_ty(&local.ty))
                .collect(),
            source_value_types,
            type_layouts: self.type_layouts.clone(),
            blocks,
            values,
            effects,
            entry_effect: self.mid.entry_effect,
            proofs: self.proofs,
            is_closure_body: self.mid.is_closure_body,
            is_async_resume: self.mid.is_async_resume,
            stack_slots: Vec::new(),
            explicit_arc_cleanup: false,
            witness_by_site: BTreeMap::new(),
            site_id_by_inst: BTreeMap::new(),
            bounds_proof_by_site: BTreeMap::new(),
            inline_struct_barriers: BTreeMap::new(),
            br_live_root_filtered_releases: BTreeSet::new(),
            unsafe_hazard_elided_sites: BTreeSet::new(),
            hazard_site_flags: BTreeMap::new(),
        };
        function.verify()?;
        Ok(function)
    }

    fn collect_guards(&mut self) -> Result<(), String> {
        for block in &self.mid.blocks {
            for (index, instruction) in block.instructions.iter().enumerate() {
                if let MidRValue::Memory(MidMemoryOp::Guard(condition)) = &instruction.rvalue {
                    let condition = self.lower_operand(condition);
                    let id = self.proofs.len() as LowProofId;
                    self.guard_by_site.insert((block.id, index), id);
                    self.proofs.push(LowProof {
                        id,
                        kind: LowProofKind::DominatingGuard { condition },
                        definition: LowProofDefinition {
                            block: block.id,
                            instruction: index,
                        },
                    });
                }
            }
            let MidTerminator::Branch {
                cond,
                then_block,
                else_block,
            } = &block.terminator
            else {
                continue;
            };
            if then_block == else_block
                || self
                    .predecessors
                    .get(*then_block as usize)
                    .is_none_or(|preds| preds.len() != 1)
            {
                continue;
            }
            let MidOperandKind::Value(condition_value) = cond.kind else {
                continue;
            };
            let Some(value) = self.mid.values.get(condition_value as usize) else {
                continue;
            };
            let MidValueDefinition::Instruction {
                block: condition_block,
                index: condition_index,
            } = value.definition
            else {
                continue;
            };
            if condition_block != block.id {
                continue;
            }
            let Some(condition_instruction) = block.instructions.get(condition_index) else {
                continue;
            };
            let MidRValue::BinaryOp(BinaryOp::Lt, index, upper_bound, TyKind::Bool) =
                &condition_instruction.rvalue
            else {
                continue;
            };
            if index.ty != TyKind::Int64 || upper_bound.ty != TyKind::Int64 {
                continue;
            }
            let condition = self.lower_operand(cond);
            let index = self.lower_operand(index);
            let upper_bound = self.lower_operand(upper_bound);
            let id = self.proofs.len() as LowProofId;
            self.proofs.push(LowProof {
                id,
                kind: LowProofKind::BranchBounds {
                    condition,
                    index,
                    upper_bound,
                    guarded_block: *then_block,
                },
                definition: LowProofDefinition {
                    block: block.id,
                    instruction: block.instructions.len(),
                },
            });
        }
        Ok(())
    }

    fn lower_block(&self, block: &MidBlock) -> Result<LowBlock, String> {
        let instructions = block
            .instructions
            .iter()
            .enumerate()
            .map(|(index, instruction)| {
                let op = self.lower_rvalue(block.id, index, &instruction.rvalue)?;
                let effect = effect_for_op(&op);
                Ok(LowInstruction {
                    result: instruction.result,
                    ty: self.lower_ty(&instruction.ty),
                    op,
                    effect,
                    effect_flow: instruction.effect_flow.map(|flow| LowEffectFlow {
                        input: flow.input,
                        output: flow.output,
                    }),
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        Ok(LowBlock {
            id: block.id,
            params: block
                .params
                .iter()
                .map(|param| LowBlockParam {
                    value: param.value,
                    ty: self.lower_ty(&param.ty),
                    incoming: param
                        .incoming
                        .iter()
                        .map(|(pred, operand)| (*pred, self.lower_operand(operand)))
                        .collect(),
                })
                .collect(),
            effect_param: block.effect_param.as_ref().map(|param| LowEffectParam {
                token: param.token,
                incoming: param.incoming.clone(),
            }),
            instructions,
            terminator: self.lower_terminator(&block.terminator),
        })
    }

    fn lower_rvalue(
        &self,
        block: BlockId,
        index: usize,
        rvalue: &MidRValue,
    ) -> Result<LowOp, String> {
        Ok(match rvalue {
            MidRValue::Use(value) => LowOp::Copy(self.lower_operand(value)),
            MidRValue::BinaryOp(op, left, right, _) => LowOp::Binary {
                op: *op,
                left: self.lower_operand(left),
                right: self.lower_operand(right),
            },
            MidRValue::UnaryOp(op, operand, _) => LowOp::Unary {
                op: *op,
                operand: self.lower_operand(operand),
            },
            MidRValue::Call { func, args, ret_ty } => {
                let mut abi = conservative_call_abi(
                    CallConvention::Talqor,
                    args,
                    ret_ty,
                    false,
                    self.type_layouts,
                );
                if let Some(summary) = self.call_abis.and_then(|map| map.get(func)) {
                    if summary.param_ownership.len() == args.len()
                        && summary.param_access.len() == args.len()
                    {
                        abi.argument_access = summary.param_access.clone();
                        abi.param_ownership = summary.param_ownership.clone();
                        abi.return_ownership = summary.return_ownership;
                        abi.returns_fresh =
                            matches!(summary.return_ownership, ReturnOwnership::Fresh);
                        abi.field_writes = summary.field_writes;
                    }
                }
                LowOp::Call {
                    callee: LowCallee::Direct(func.clone()),
                    args: self.lower_operands(args),
                    abi,
                }
            }
            MidRValue::RuntimeCall {
                func,
                args,
                arg_types,
                ret_ty,
            } => self.lower_runtime_call(block, index, func, args, arg_types, ret_ty)?,
            MidRValue::VirtualCall {
                receiver,
                base_class,
                vtable_slot,
                args,
                arg_types,
                ret_ty,
            } => {
                let mut abi = explicit_call_abi(
                    CallConvention::Talqor,
                    arg_types,
                    ret_ty,
                    false,
                    self.type_layouts,
                );
                if let Some(call_abis) = self.call_abis {
                    if let Some(slot) = self
                        .type_layouts
                        .get(base_class)
                        .and_then(|l| l.vtable_slots.get(*vtable_slot))
                    {
                        if let Some(summary) = call_abis.get(&slot.target_func) {
                            if summary.param_ownership.len() == args.len()
                                && summary.param_access.len() == args.len()
                            {
                                abi.argument_access = summary.param_access.clone();
                                abi.param_ownership = summary
                                    .param_ownership
                                    .iter()
                                    .map(|o| match o {
                                        ParamOwnership::Move | ParamOwnership::MoveUnique => {
                                            ParamOwnership::Borrowed
                                        }
                                        other => *other,
                                    })
                                    .collect();
                                abi.return_ownership = summary.return_ownership;
                                abi.returns_fresh =
                                    matches!(summary.return_ownership, ReturnOwnership::Fresh);
                                abi.field_writes = summary.field_writes;
                            }
                        }
                    }
                }
                LowOp::Call {
                    callee: LowCallee::Virtual {
                        receiver: self.lower_operand(receiver),
                        base_class: base_class.clone(),
                        vtable_slot: *vtable_slot,
                    },
                    args: self.lower_operands(args),
                    abi,
                }
            }
            MidRValue::ClosureCall {
                closure,
                args,
                arg_types,
                ret_ty,
            } => LowOp::Call {
                callee: LowCallee::Closure(self.lower_operand(closure)),
                args: self.lower_operands(args),
                abi: explicit_call_abi(
                    CallConvention::Closure,
                    arg_types,
                    ret_ty,
                    false,
                    self.type_layouts,
                ),
            },
            MidRValue::FuncAddr(name) => LowOp::FunctionAddress(name.clone()),
            MidRValue::PrintInt(value) => LowOp::Print {
                kind: LowPrintKind::Int,
                value: self.lower_operand(value),
            },
            MidRValue::PrintFloat(value) => LowOp::Print {
                kind: LowPrintKind::Float,
                value: self.lower_operand(value),
            },
            MidRValue::PrintBool(value) => LowOp::Print {
                kind: LowPrintKind::Bool,
                value: self.lower_operand(value),
            },
            MidRValue::PrintStr(value) => LowOp::Print {
                kind: LowPrintKind::Str,
                value: self.lower_operand(value),
            },
            MidRValue::StrFromInt(value) => LowOp::StringFrom {
                kind: LowScalarKind::Int,
                value: self.lower_operand(value),
            },
            MidRValue::StrFromFloat(value) => LowOp::StringFrom {
                kind: LowScalarKind::Float,
                value: self.lower_operand(value),
            },
            MidRValue::StrConcat(left, right) => LowOp::StringConcat {
                left: self.lower_operand(left),
                right: self.lower_operand(right),
            },
            MidRValue::StringLit(value) => LowOp::StringLiteral(value.clone()),
            MidRValue::ImmortalStringLit(value) => LowOp::ImmortalStringLiteral(value.clone()),
            MidRValue::StringBuilderAppendLiteral { builder, text } => {
                LowOp::Text(TextOp::AppendBytes {
                    sink: self.lower_operand(builder),
                    bytes: text.clone(),
                })
            }
            MidRValue::PowInt(left, right) => LowOp::Power {
                kind: LowScalarKind::Int,
                left: self.lower_operand(left),
                right: self.lower_operand(right),
            },
            MidRValue::PowFloat(left, right) => LowOp::Power {
                kind: LowScalarKind::Float,
                left: self.lower_operand(left),
                right: self.lower_operand(right),
            },
            MidRValue::Memory(memory) => match memory {
                MidMemoryOp::Load {
                    address,
                    loaded_ty,
                    alias,
                } => {
                    let loaded_ty = self.lower_ty(loaded_ty);
                    LowOp::Load {
                        address: self.lower_operand(address),
                        loaded_ty,
                        alias: lower_alias(*alias),
                        alignment: natural_alignment(loaded_ty),
                    }
                }
                MidMemoryOp::Store {
                    address,
                    value,
                    stored_ty,
                    alias,
                } => {
                    let stored_ty = self.lower_ty(stored_ty);
                    LowOp::Store {
                        address: self.lower_operand(address),
                        value: self.lower_operand(value),
                        stored_ty,
                        alias: lower_alias(*alias),
                        alignment: natural_alignment(stored_ty),
                    }
                }
                MidMemoryOp::Guard(condition) => LowOp::Guard {
                    condition: self.lower_operand(condition),
                    proof: self.guard_by_site[&(block, index)],
                },
                MidMemoryOp::Assume(condition) => LowOp::Assume {
                    condition: self.lower_operand(condition),
                },
            },
        })
    }

    fn lower_runtime_call(
        &self,
        block: BlockId,
        index: usize,
        func: &str,
        args: &[MidOperand],
        arg_types: &[TyKind],
        ret_ty: &TyKind,
    ) -> Result<LowOp, String> {
        let lowered = self.lower_operands(args);
        let binary_args = || -> Result<(LowOperand, LowOperand), String> {
            if lowered.len() != 2 {
                return Err(format!(
                    "LowMIR lowering '{}': {func} expects two arguments",
                    self.mid.name
                ));
            }
            Ok((lowered[0].clone(), lowered[1].clone()))
        };
        match func {
            "talqor_vec_get" | "talqor_intrinsic_vector_get_unchecked_guarded" => {
                let (vector, index) = binary_args()?;
                Ok(LowOp::VectorGetChecked {
                    vector,
                    index,
                    element_ty: self.lower_ty(ret_ty),
                })
            }
            "talqor_intrinsic_vector_load_unchecked" => {
                let (vector, index_operand) = binary_args()?;
                let proof = self
                    .dominating_guard(block, index, &index_operand)
                    .ok_or_else(|| {
                    format!(
                        "LowMIR lowering '{}': unchecked vector load at b{block}:{index} has no dominating guard",
                        self.mid.name
                    )
                })?;
                let alias = match vector.kind {
                    LowOperandKind::Value(value) => LowAliasClass::ContainerData(value),
                    _ => LowAliasClass::Unknown,
                };
                Ok(LowOp::VectorLoadUnchecked {
                    vector,
                    index: index_operand,
                    element_ty: self.lower_ty(ret_ty),
                    proof,
                    alias,
                })
            }
            "talqor_list_get" => {
                let (list, index) = binary_args()?;
                Ok(LowOp::ListGetChecked {
                    list,
                    index,
                    element_ty: self.lower_ty(ret_ty),
                })
            }
            _ => {
                let mut abi = explicit_call_abi(
                    CallConvention::Runtime,
                    arg_types,
                    ret_ty,
                    true,
                    self.type_layouts,
                );
                if is_borrowed_runtime_getter(func) {
                    abi.return_ownership = ReturnOwnership::Borrowed {
                        param_index: (!arg_types.is_empty()).then_some(0),
                    };
                    abi.returns_fresh = false;
                }
                Ok(LowOp::Call {
                    callee: LowCallee::Runtime(func.to_string()),
                    args: lowered,
                    abi,
                })
            }
        }
    }

    fn dominating_guard(
        &self,
        block: BlockId,
        instruction: usize,
        load_index: &LowOperand,
    ) -> Option<LowProofId> {
        self.proofs
            .iter()
            .filter(|proof| {
                let definition = proof.definition;
                match &proof.kind {
                    LowProofKind::DominatingGuard { .. } => {
                        (definition.block == block && definition.instruction < instruction)
                            || (definition.block != block
                                && self.dominators[block as usize].contains(&definition.block))
                    }
                    LowProofKind::BranchBounds {
                        index,
                        guarded_block,
                        ..
                    } => {
                        index == load_index
                            && self.dominators[block as usize].contains(guarded_block)
                    }
                    LowProofKind::SliceBounds { .. }
                    | LowProofKind::IndVarBounds { .. }
                    | LowProofKind::AcyclicStoreWitness { .. } => false,
                }
            })
            .max_by_key(|proof| {
                let same_block = usize::from(proof.definition.block == block);
                (
                    same_block,
                    self.dominators[proof.definition.block as usize].len(),
                    proof.definition.instruction,
                )
            })
            .map(|proof| proof.id)
    }
}

fn default_param_ownership(
    ty: &TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> ParamOwnership {
    if LowType::from_tykind_with_layouts(ty, layouts) == LowType::Pointer(LowPointerKind::StructSlot)
    {
        return ParamOwnership::None;
    }
    if ty.is_pointer() || *ty == TyKind::Any {
        ParamOwnership::Borrowed
    } else {
        ParamOwnership::None
    }
}

fn default_return_ownership(
    ty: &TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> ReturnOwnership {
    if LowType::from_tykind_with_layouts(ty, layouts) == LowType::Pointer(LowPointerKind::StructSlot)
    {
        return ReturnOwnership::None;
    }
    if ty.is_pointer() || *ty == TyKind::Any {
        ReturnOwnership::Owned
    } else {
        ReturnOwnership::None
    }
}

fn verify_return_ownership(
    param_ownership: &[ParamOwnership],
    return_ownership: ReturnOwnership,
) -> Result<(), String> {
    match return_ownership {
        ReturnOwnership::Borrowed {
            param_index: Some(index),
        } => {
            let Some(param_own) = param_ownership.get(index).copied() else {
                return Err(format!(
                    "borrowed return references out-of-bounds parameter index {index} (len {})",
                    param_ownership.len()
                ));
            };
            if matches!(param_own, ParamOwnership::Move | ParamOwnership::MoveUnique) {
                return Err(format!(
                    "borrowed return cannot reference consumed {param_own:?} parameter index {index}"
                ));
            }
        }
        ReturnOwnership::Borrowed { param_index: None } => {
            if param_ownership
                .iter()
                .any(|o| matches!(o, ParamOwnership::Move | ParamOwnership::MoveUnique))
            {
                return Err(
                    "borrowed return with unspecified param_index cannot coexist with consumed Move/MoveUnique parameter"
                        .into(),
                );
            }
        }
        _ => {}
    }
    Ok(())
}

fn conservative_call_abi(
    convention: CallConvention,
    args: &[MidOperand],
    ret_ty: &TyKind,
    runtime: bool,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> CallAbi {
    explicit_call_abi(
        convention,
        &args.iter().map(|arg| arg.ty.clone()).collect::<Vec<_>>(),
        ret_ty,
        runtime,
        layouts,
    )
}

fn explicit_call_abi(
    convention: CallConvention,
    params: &[TyKind],
    ret_ty: &TyKind,
    runtime: bool,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> CallAbi {
    let return_ownership = default_return_ownership(ret_ty, layouts);
    CallAbi {
        convention,
        params: params
            .iter()
            .map(|ty| LowType::from_tykind_with_layouts(ty, layouts))
            .collect(),
        return_ty: LowType::from_tykind_with_layouts(ret_ty, layouts),
        argument_access: params
            .iter()
            .map(|ty| {
                if ty.is_pointer() || *ty == TyKind::Any {
                    ArgumentAccess::Capture
                } else {
                    ArgumentAccess::None
                }
            })
            .collect(),
        param_ownership: params
            .iter()
            .map(|ty| default_param_ownership(ty, layouts))
            .collect(),
        effects: CallEffects {
            reads_memory: true,
            writes_memory: true,
            allocates: runtime,
            may_throw: true,
            may_suspend: *ret_ty == TyKind::Task,
        },
        returns_fresh: false,
        return_ownership,
        field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
    }
}

fn lower_alias(alias: MidAliasClass) -> LowAliasClass {
    match alias {
        MidAliasClass::Unknown => LowAliasClass::Unknown,
        MidAliasClass::Stack(local) => LowAliasClass::Stack(local),
        MidAliasClass::ContainerData(value) => LowAliasClass::ContainerData(value),
        MidAliasClass::TaskFrame(value) => LowAliasClass::TaskFrame(value),
    }
}

fn lower_value_definition(definition: MidValueDefinition) -> LowValueDefinition {
    match definition {
        MidValueDefinition::Parameter { index } => LowValueDefinition::Parameter { index },
        MidValueDefinition::ZeroInit => LowValueDefinition::ZeroInit,
        MidValueDefinition::BlockParam { block } => LowValueDefinition::BlockParam { block },
        MidValueDefinition::Instruction { block, index } => {
            LowValueDefinition::Instruction { block, index }
        }
    }
}

fn lower_effect_definition(definition: MidEffectDefinition) -> LowEffectDefinition {
    match definition {
        MidEffectDefinition::Entry => LowEffectDefinition::Entry,
        MidEffectDefinition::BlockParam { block } => LowEffectDefinition::BlockParam { block },
        MidEffectDefinition::Instruction { block, index } => {
            LowEffectDefinition::Instruction { block, index }
        }
    }
}

fn low_const_int(operand: &LowOperand) -> Option<i64> {
    match operand.kind {
        LowOperandKind::ConstInt(value) => Some(value),
        _ => None,
    }
}

fn effect_for_op(op: &LowOp) -> LowEffectKind {
    match op {
        LowOp::Binary {
            op: op @ (BinaryOp::Div | BinaryOp::Mod),
            left,
            right,
        } => {
            if left.ty == LowType::F64
                || right.ty == LowType::F64
                || is_safe_const_int_div_mod(*op, low_const_int(left), low_const_int(right))
            {
                LowEffectKind::Pure
            } else {
                LowEffectKind::Control
            }
        }
        LowOp::Copy(_)
        | LowOp::Binary { .. }
        | LowOp::Unary { .. }
        | LowOp::FunctionAddress(_)
        | LowOp::StackSlotAddr { .. } => LowEffectKind::Pure,
        LowOp::Load { .. }
        | LowOp::SliceLoadUnchecked { .. }
        | LowOp::VectorGetChecked { .. }
        | LowOp::VectorLoadUnchecked { .. }
        | LowOp::ListGetChecked { .. }
        | LowOp::ListLoadUnchecked { .. }
        | LowOp::BufferLoadUnchecked { .. }
        | LowOp::Text(TextOp::Len { .. })
        | LowOp::Task(TaskOp::FrameLoad { .. }) => LowEffectKind::Read,
        LowOp::Store { .. }
        | LowOp::BufferPushUnchecked { .. }
        | LowOp::Text(
            TextOp::AppendBytes { .. }
            | TextOp::AppendInt { .. }
            | TextOp::AppendFloat { .. }
            | TextOp::AppendBool { .. }
            | TextOp::Clear { .. },
        )
        | LowOp::Task(TaskOp::FrameStore { .. })
        | LowOp::ArcRelease { .. }
        | LowOp::ReleaseStackSlot { .. }
        | LowOp::Print { .. } => LowEffectKind::Write,
        LowOp::Guard { .. } | LowOp::Assume { .. } | LowOp::SliceGuard { .. } => {
            LowEffectKind::Control
        }
        LowOp::BufferAlloc { .. }
        | LowOp::BufferMaterialize { .. }
        | LowOp::Text(TextOp::New { .. })
        | LowOp::StringFrom { .. }
        | LowOp::StringConcat { .. }
        | LowOp::StringLiteral(_)
        | LowOp::ImmortalStringLiteral(_) => LowEffectKind::Allocate,
        LowOp::Call { .. }
        | LowOp::Text(TextOp::Finish { .. })
        | LowOp::Task(TaskOp::ReadyValue { .. } | TaskOp::Poll { .. })
        | LowOp::Power { .. } => LowEffectKind::Unknown,
    }
}

fn low_copy_compatible(source: LowType, target: LowType) -> bool {
    match (source, target) {
        (a, b) if a == b => true,
        (LowType::Pointer(a), LowType::Pointer(b)) => {
            a == LowPointerKind::Opaque || b == LowPointerKind::Opaque
        }
        (
            LowType::I64 | LowType::Unit | LowType::Pointer(_),
            LowType::I64 | LowType::Unit | LowType::Pointer(_),
        ) => true,
        _ => false,
    }
}

fn low_abi_compatible(left: LowType, right: LowType) -> bool {
    left == right || (is_i64_abi_type(left) && is_i64_abi_type(right))
}

fn low_abi_result_compatible(declared: LowType, storage: LowType) -> bool {
    low_abi_compatible(declared, storage)
        // Semantic MIR represents a void call assignment with an unused i64
        // destination. There is no physical return value; the destination is
        // only a statement anchor and must not be consumed.
        || (declared == LowType::Void && storage == LowType::I64)
}

fn is_i64_abi_type(ty: LowType) -> bool {
    matches!(
        ty,
        LowType::I1 | LowType::I64 | LowType::Unit | LowType::Pointer(_)
    )
}

fn is_low_numeric(ty: LowType) -> bool {
    matches!(ty, LowType::I64 | LowType::F64)
}

fn verify_low_binary_types(
    op: BinaryOp,
    left: LowType,
    right: LowType,
    result: LowType,
) -> Result<(), String> {
    use BinaryOp::*;
    let valid = match op {
        Add | Sub | Mul | Div | Mod | Pow => {
            is_low_numeric(left) && is_low_numeric(right) && is_low_numeric(result)
        }
        BitAnd | BitOr | BitXor | Shl | Shr => {
            left == LowType::I64 && right == LowType::I64 && result == LowType::I64
        }
        And | Or => {
            matches!(left, LowType::I1 | LowType::I64)
                && matches!(right, LowType::I1 | LowType::I64)
                && result == LowType::I1
        }
        Eq | Ne | StrictEq => {
            result == LowType::I1
                && left != LowType::Void
                && right != LowType::Void
                && (left == right
                    || (is_low_numeric(left) && is_low_numeric(right))
                    || (is_i64_abi_type(left) && is_i64_abi_type(right)))
        }
        Lt | Gt | Le | Ge => {
            result == LowType::I1 && is_low_numeric(left) && is_low_numeric(right)
        }
    };
    if valid {
        Ok(())
    } else {
        Err(format!(
            "binary operation {op:?} has invalid types {left:?}, {right:?} -> {result:?}"
        ))
    }
}

fn verify_low_unary_types(op: UnaryOp, operand: LowType, result: LowType) -> Result<(), String> {
    let valid = match op {
        UnaryOp::Neg => is_low_numeric(operand) && result == operand,
        UnaryOp::Not => matches!(operand, LowType::I1 | LowType::I64) && result == LowType::I1,
        UnaryOp::BitNot => operand == LowType::I64 && result == LowType::I64,
    };
    if valid {
        Ok(())
    } else {
        Err(format!(
            "unary operation {op:?} has invalid types {operand:?} -> {result:?}"
        ))
    }
}

fn operand_exact_eq(left: &LowOperand, right: &LowOperand) -> bool {
    if left.ty != right.ty {
        return false;
    }
    match (&left.kind, &right.kind) {
        (LowOperandKind::Value(a), LowOperandKind::Value(b)) => a == b,
        (LowOperandKind::ConstInt(a), LowOperandKind::ConstInt(b)) => a == b,
        (LowOperandKind::ConstFloat(a), LowOperandKind::ConstFloat(b)) => a.to_bits() == b.to_bits(),
        (LowOperandKind::ConstBool(a), LowOperandKind::ConstBool(b)) => a == b,
        _ => false,
    }
}

/// Verify ADR 0013 / Milestone 3A invariants on a module's static `MirTypeLayout` table.
///
/// Validates unique `type_id`s, header sizes, sequential 8-byte slot packing, `slot_tags`,
/// absence of `WeakPtr` in value structures, acyclic direct `InlineStruct` containment,
/// `META_IS_STRUCTURE`, `META_NO_ARC_SLOTS`, and `META_MAY_CYCLE` (computed via
/// closed-world iterative Tarjan SCC sharpening in [`compute_type_sccs`]).
pub fn verify_type_layouts(layouts: &BTreeMap<String, MirTypeLayout>) -> Result<(), String> {
    let mut seen_type_ids = HashMap::<i64, &str>::new();
    for (key, layout) in layouts {
        if layout.name != *key {
            return Err(format!(
                "type layout key '{key}' does not match layout.name '{}'",
                layout.name
            ));
        }
        if let Some(existing) = seen_type_ids.insert(layout.type_id, key.as_str()) {
            return Err(format!(
                "duplicate type_id {} shared by '{existing}' and '{key}'",
                layout.type_id
            ));
        }
        let expected_header = if layout.is_structure {
            0
        } else {
            crate::runtime::TALQOR_OBJ_HEADER_BYTES
        };
        if layout.header_bytes != expected_header {
            return Err(format!(
                "type layout '{key}': header_bytes is {}, expected {expected_header}",
                layout.header_bytes
            ));
        }
        let has_struct_flag = (layout.flags & crate::runtime::META_IS_STRUCTURE) != 0;
        if has_struct_flag != layout.is_structure {
            return Err(format!(
                "type layout '{key}': META_IS_STRUCTURE flag does not match is_structure={}",
                layout.is_structure
            ));
        }
        if layout.slot_tags.len() != layout.num_slots {
            return Err(format!(
                "type layout '{key}': slot_tags.len()={} != num_slots={}",
                layout.slot_tags.len(),
                layout.num_slots
            ));
        }
        let expected_byte_size = layout
            .header_bytes
            .checked_add(
                layout
                    .num_slots
                    .checked_mul(8)
                    .ok_or_else(|| format!("type layout '{key}': num_slots overflow"))?,
            )
            .ok_or_else(|| format!("type layout '{key}': byte_size overflow"))?;
        if layout.byte_size != expected_byte_size {
            return Err(format!(
                "type layout '{key}': byte_size is {}, expected {expected_byte_size}",
                layout.byte_size
            ));
        }

        let mut cursor = 0usize;
        let mut expected_tags = Vec::with_capacity(layout.num_slots);
        let mut has_arc_or_dynamic = false;
        for (pos, field) in layout.fields.iter().enumerate() {
            if field.field_idx != pos {
                return Err(format!(
                    "type layout '{key}': field '{}' has field_idx {}, expected {pos}",
                    field.name, field.field_idx
                ));
            }
            if field.slot_offset != cursor {
                return Err(format!(
                    "type layout '{key}': field '{}' has slot_offset {}, expected {cursor}",
                    field.name, field.slot_offset
                ));
            }
            let expected_byte_offset = (layout.header_bytes + cursor * 8) as i64;
            if field.byte_offset != expected_byte_offset {
                return Err(format!(
                    "type layout '{key}': field '{}' has byte_offset {}, expected {expected_byte_offset}",
                    field.name, field.byte_offset
                ));
            }
            match &field.storage {
                MirFieldStorageKind::ScalarI64 => {
                    if field.num_slots != 1
                        || !matches!(field.ty, TyKind::Int64 | TyKind::Void | TyKind::None)
                    {
                        return Err(format!(
                            "type layout '{key}': field '{}' invalid ScalarI64 layout",
                            field.name
                        ));
                    }
                    expected_tags.push(crate::runtime::TAG_INT);
                }
                MirFieldStorageKind::ScalarF64 => {
                    if field.num_slots != 1 || field.ty != TyKind::Float64 {
                        return Err(format!(
                            "type layout '{key}': field '{}' invalid ScalarF64 layout",
                            field.name
                        ));
                    }
                    expected_tags.push(crate::runtime::TAG_FLOAT);
                }
                MirFieldStorageKind::ScalarBool => {
                    if field.num_slots != 1 || field.ty != TyKind::Bool {
                        return Err(format!(
                            "type layout '{key}': field '{}' invalid ScalarBool layout",
                            field.name
                        ));
                    }
                    expected_tags.push(crate::runtime::TAG_BOOL);
                }
                MirFieldStorageKind::WeakPtr => {
                    if layout.is_structure {
                        return Err(format!(
                            "type layout '{key}': value struct cannot contain weak field '{}'",
                            field.name
                        ));
                    }
                    if field.num_slots != 1 {
                        return Err(format!(
                            "type layout '{key}': field '{}' invalid WeakPtr slot count {}",
                            field.name, field.num_slots
                        ));
                    }
                    expected_tags.push(crate::runtime::TAG_WEAK);
                    has_arc_or_dynamic = true;
                }
                MirFieldStorageKind::ScalarNullable => {
                    let is_scalar_opt = matches!(
                        &field.ty,
                        TyKind::Nullable(inner)
                            if matches!(
                                inner.as_ref(),
                                TyKind::Int64 | TyKind::Float64 | TyKind::Bool
                            )
                    );
                    if field.num_slots != 2 || !is_scalar_opt {
                        return Err(format!(
                            "type layout '{key}': field '{}' invalid ScalarNullable layout",
                            field.name
                        ));
                    }
                    expected_tags.push(crate::runtime::SLOT_TAG_DYNAMIC_PAYLOAD);
                    expected_tags.push(crate::runtime::SLOT_TAG_DYNAMIC_TAG);
                }
                MirFieldStorageKind::DynamicAny => {
                    if field.num_slots != 2 || field.ty != TyKind::Any {
                        return Err(format!(
                            "type layout '{key}': field '{}' invalid DynamicAny layout",
                            field.name
                        ));
                    }
                    expected_tags.push(crate::runtime::SLOT_TAG_DYNAMIC_PAYLOAD);
                    expected_tags.push(crate::runtime::SLOT_TAG_DYNAMIC_TAG);
                    has_arc_or_dynamic = true;
                }
                MirFieldStorageKind::InlineStruct {
                    struct_name,
                    byte_size,
                    num_slots,
                } => {
                    let sub = layouts.get(struct_name).ok_or_else(|| {
                        format!(
                            "type layout '{key}': field '{}' references missing inline struct '{struct_name}'",
                            field.name
                        )
                    })?;
                    if !sub.is_structure {
                        return Err(format!(
                            "type layout '{key}': field '{}' inline struct '{struct_name}' is not a structure",
                            field.name
                        ));
                    }
                    if field.num_slots != *num_slots
                        || sub.num_slots != *num_slots
                        || sub.byte_size != *byte_size
                    {
                        return Err(format!(
                            "type layout '{key}': field '{}' inline struct '{struct_name}' size mismatch",
                            field.name
                        ));
                    }
                    expected_tags.extend_from_slice(&sub.slot_tags);
                    if (sub.flags & crate::runtime::META_NO_ARC_SLOTS) == 0 {
                        has_arc_or_dynamic = true;
                    }
                }
                MirFieldStorageKind::ArcPtr { tag } => {
                    if field.num_slots != 1 || *tag != field.ty.tag() {
                        return Err(format!(
                            "type layout '{key}': field '{}' invalid ArcPtr tag {tag} (expected {})",
                            field.name,
                            field.ty.tag()
                        ));
                    }
                    expected_tags.push(*tag);
                    has_arc_or_dynamic = true;
                }
                MirFieldStorageKind::EnumPayload { payload_tys } => {
                    if layout.is_structure {
                        return Err(format!(
                            "type layout '{key}': value struct cannot contain EnumPayload field '{}'",
                            field.name
                        ));
                    }
                    if field.num_slots != 2 || field.ty != TyKind::Any {
                        return Err(format!(
                            "type layout '{key}': field '{}' invalid EnumPayload layout",
                            field.name
                        ));
                    }
                    expected_tags.push(crate::runtime::SLOT_TAG_DYNAMIC_PAYLOAD);
                    expected_tags.push(crate::runtime::SLOT_TAG_DYNAMIC_TAG);
                    if payload_tys
                        .iter()
                        .any(|ty| ty.is_pointer() || *ty == TyKind::Any)
                    {
                        has_arc_or_dynamic = true;
                    }
                }
            }
            cursor += field.num_slots;
        }
        if cursor != layout.num_slots || layout.slot_tags != expected_tags {
            return Err(format!(
                "type layout '{key}': slot tags or total slot count do not match field sequence"
            ));
        }
        let has_no_arc_flag = (layout.flags & crate::runtime::META_NO_ARC_SLOTS) != 0;
        if has_no_arc_flag != !has_arc_or_dynamic {
            return Err(format!(
                "type layout '{key}': META_NO_ARC_SLOTS flag is {has_no_arc_flag}, expected {}",
                !has_arc_or_dynamic
            ));
        }

        // ADR 0015 §2.3: single-inheritance & vtable layout invariants.
        if layout.is_structure {
            if layout.super_class.is_some() {
                return Err(format!(
                    "type layout '{key}': value struct cannot declare super_class"
                ));
            }
            if !layout.vtable_slots.is_empty() {
                return Err(format!(
                    "type layout '{key}': value struct must have empty vtable_slots"
                ));
            }
        }
        for (v_idx, slot) in layout.vtable_slots.iter().enumerate() {
            if slot.slot_idx != v_idx {
                return Err(format!(
                    "type layout '{key}': vtable slot '{}' has slot_idx {}, expected {v_idx}",
                    slot.method_name, slot.slot_idx
                ));
            }
        }
        if let Some(ref base_name) = layout.super_class {
            let base = layouts.get(base_name).ok_or_else(|| {
                format!(
                    "type layout '{key}': super_class '{base_name}' missing from type_layouts"
                )
            })?;
            if base.is_structure {
                return Err(format!(
                    "type layout '{key}': super_class '{base_name}' cannot be a value struct"
                ));
            }
            // Acyclic inheritance check.
            let mut walk = Some(base_name.as_str());
            let mut seen = HashSet::new();
            seen.insert(key.as_str());
            while let Some(cur) = walk {
                if !seen.insert(cur) {
                    return Err(format!(
                        "type layout '{key}': cyclic super_class chain involving '{cur}'"
                    ));
                }
                walk = layouts
                    .get(cur)
                    .and_then(|l| l.super_class.as_deref());
            }
            // Prefix field & slot_tags invariant (`0..K`).
            if layout.fields.len() < base.fields.len() || layout.num_slots < base.num_slots {
                return Err(format!(
                    "type layout '{key}': fewer fields/slots than super_class '{base_name}'"
                ));
            }
            for (i, base_field) in base.fields.iter().enumerate() {
                if layout.fields[i] != *base_field {
                    return Err(format!(
                        "type layout '{key}': inherited field #{i} does not match prefix of '{base_name}'"
                    ));
                }
            }
            if layout.slot_tags[..base.num_slots] != base.slot_tags[..] {
                return Err(format!(
                    "type layout '{key}': slot_tags prefix does not match super_class '{base_name}'"
                ));
            }
            // Vtable prefix invariant (`0..V_base`).
            if layout.vtable_slots.len() < base.vtable_slots.len() {
                return Err(format!(
                    "type layout '{key}': fewer vtable slots ({}) than super_class '{base_name}' ({})",
                    layout.vtable_slots.len(),
                    base.vtable_slots.len()
                ));
            }
            for (v, base_slot) in base.vtable_slots.iter().enumerate() {
                let sub_slot = &layout.vtable_slots[v];
                if sub_slot.slot_idx != v
                    || sub_slot.method_name != base_slot.method_name
                    || sub_slot.declaring_class != base_slot.declaring_class
                {
                    return Err(format!(
                        "type layout '{key}': vtable slot #{v} does not match prefix of '{base_name}'"
                    ));
                }
            }
        }
    }

    let mut inline_state = HashMap::<&str, u8>::new();
    for key in layouts.keys() {
        if inline_struct_has_cycle(key.as_str(), layouts, &mut inline_state) {
            return Err(format!(
                "type layout '{key}': cyclic InlineStruct containment"
            ));
        }
    }

    let sccs = compute_type_sccs(layouts);
    for (key, layout) in layouts {
        let (_, expected_may_cycle) = if layout.is_enum() {
            sccs.scc_of_enum(key.as_str())
        } else {
            sccs.scc_of_class(key.as_str())
        };
        let actual_may_cycle = (layout.flags & crate::runtime::META_MAY_CYCLE) != 0;
        if actual_may_cycle != expected_may_cycle {
            return Err(format!(
                "type layout '{key}': META_MAY_CYCLE flag is {actual_may_cycle}, expected {expected_may_cycle}"
            ));
        }
    }
    Ok(())
}

fn inline_struct_has_cycle<'a>(
    name: &'a str,
    layouts: &'a BTreeMap<String, MirTypeLayout>,
    state: &mut HashMap<&'a str, u8>,
) -> bool {
    match state.get(name).copied() {
        Some(1) => return true,
        Some(2) => return false,
        _ => {}
    }
    let Some(layout) = layouts.get(name) else {
        return false;
    };
    state.insert(name, 1);
    for field in &layout.fields {
        if let MirFieldStorageKind::InlineStruct { struct_name, .. } = &field.storage {
            if let Some((sub_key, _)) = layouts.get_key_value(struct_name.as_str()) {
                if inline_struct_has_cycle(sub_key.as_str(), layouts, state) {
                    return true;
                }
            }
        }
    }
    state.insert(name, 2);
    false
}

fn natural_alignment(ty: LowType) -> u32 {
    match ty {
        LowType::Scalar(LowScalarType::I1) => 1,
        LowType::Scalar(LowScalarType::I64 | LowScalarType::F64) | LowType::Pointer(_) => 8,
        LowType::Unit | LowType::Void => 1,
    }
}

fn low_predecessors_from_mid(blocks: &[MidBlock]) -> Vec<BTreeSet<BlockId>> {
    let mut predecessors = vec![BTreeSet::new(); blocks.len()];
    for block in blocks {
        for successor in mid_successors(&block.terminator) {
            if let Some(target) = predecessors.get_mut(successor as usize) {
                target.insert(block.id);
            }
        }
    }
    predecessors
}

fn mid_successors(terminator: &MidTerminator) -> Vec<BlockId> {
    match terminator {
        MidTerminator::Goto(target) => vec![*target],
        MidTerminator::Branch {
            then_block,
            else_block,
            ..
        } => vec![*then_block, *else_block],
        MidTerminator::Return(_) | MidTerminator::ReturnVoid => Vec::new(),
    }
}

fn low_successors(terminator: &LowTerminator) -> Vec<BlockId> {
    match terminator {
        LowTerminator::Goto(target) => vec![*target],
        LowTerminator::Branch {
            then_block,
            else_block,
            ..
        } => vec![*then_block, *else_block],
        LowTerminator::Return(_) | LowTerminator::ReturnVoid => Vec::new(),
    }
}

fn compute_dominators(predecessors: &[BTreeSet<BlockId>]) -> Vec<BTreeSet<BlockId>> {
    let all = (0..predecessors.len() as BlockId).collect::<BTreeSet<_>>();
    let mut dominators = vec![all.clone(); predecessors.len()];
    if dominators.is_empty() {
        return dominators;
    }
    dominators[0] = BTreeSet::from([0]);
    let mut changed = true;
    while changed {
        changed = false;
        for block in 1..predecessors.len() {
            let mut next = all.clone();
            for predecessor in &predecessors[block] {
                next = next
                    .intersection(&dominators[*predecessor as usize])
                    .copied()
                    .collect();
            }
            next.insert(block as BlockId);
            if next != dominators[block] {
                dominators[block] = next;
                changed = true;
            }
        }
    }
    dominators
}

struct LowVerifier<'a> {
    function: &'a LowFunction,
    predecessors: Vec<BTreeSet<BlockId>>,
    dominators: Vec<BTreeSet<BlockId>>,
    type_sccs: crate::mir::opt::TypeSccGraph,
}

impl<'a> LowVerifier<'a> {
    fn new(function: &'a LowFunction) -> Result<Self, String> {
        if function.blocks.is_empty() {
            return Err(Self::error(function, "function has no entry block"));
        }
        let type_sccs = crate::mir::opt::compute_type_sccs(&function.type_layouts);
        let mut predecessors = vec![BTreeSet::new(); function.blocks.len()];
        for (index, block) in function.blocks.iter().enumerate() {
            if block.id as usize != index {
                return Err(Self::error(
                    function,
                    format!("block b{} lives at index {index}", block.id),
                ));
            }
            for successor in low_successors(&block.terminator) {
                if successor as usize >= function.blocks.len() {
                    return Err(Self::error(function, format!("missing block b{successor}")));
                }
                predecessors[successor as usize].insert(block.id);
            }
        }
        if !predecessors[0].is_empty() {
            return Err(Self::error(
                function,
                "entry block b0 must not have predecessors",
            ));
        }
        let mut reachable = vec![false; function.blocks.len()];
        let mut queue = VecDeque::new();
        reachable[0] = true;
        queue.push_back(0usize);
        while let Some(current) = queue.pop_front() {
            for successor in low_successors(&function.blocks[current].terminator) {
                let succ = successor as usize;
                if !reachable[succ] {
                    reachable[succ] = true;
                    queue.push_back(succ);
                }
            }
        }
        let unreachable = reachable
            .iter()
            .enumerate()
            .filter_map(|(idx, seen)| (!seen).then_some(idx))
            .collect::<Vec<_>>();
        if !unreachable.is_empty() {
            return Err(Self::error(
                function,
                format!("unreachable blocks: {unreachable:?}"),
            ));
        }
        let dominators = compute_dominators(&predecessors);
        Ok(Self {
            function,
            predecessors,
            dominators,
            type_sccs,
        })
    }

    fn verify_with_unsafe_hazard(
        &self,
        unsafe_hazard: Option<crate::SsccUnsafeHazard>,
    ) -> Result<(), String> {
        if !self.function.unsafe_hazard_elided_sites.is_empty()
            && unsafe_hazard != Some(crate::SsccUnsafeHazard::NoSelfCheck)
        {
            return self.fail(
                "unsafe_hazard_elided_sites must be empty unless explicit --sscc-unsafe-hazard=no-self-check is active",
            );
        }
        if !self.function.type_layouts.is_empty() {
            verify_type_layouts(&self.function.type_layouts)
                .map_err(|message| Self::error(self.function, message))?;
        }
        self.verify_signature()?;
        self.verify_tables()?;
        self.verify_proofs()?;
        for block in &self.function.blocks {
            self.verify_block(block)?;
        }
        self.verify_effect_edges()?;
        self.verify_stack_slots_and_barriers()?;
        self.verify_r8_ownership_linearity()?;
        self.verify_fresh_return()?;
        Ok(())
    }

    fn verify_signature(&self) -> Result<(), String> {
        let expected_params = self
            .function
            .source_sig
            .params
            .iter()
            .map(|ty| LowType::from_tykind_with_layouts(ty, &self.function.type_layouts))
            .collect::<Vec<_>>();
        if self.function.signature.params != expected_params
            || self.function.signature.return_ty
                != LowType::from_tykind_with_layouts(
                    &self.function.source_sig.return_ty,
                    &self.function.type_layouts,
                )
        {
            return self.fail("lowered signature does not match source signature");
        }
        if self.function.signature.param_ownership.len() != self.function.signature.params.len() {
            return self.fail(format!(
                "signature param_ownership length {} does not match params length {}",
                self.function.signature.param_ownership.len(),
                self.function.signature.params.len()
            ));
        }
        verify_return_ownership(
            &self.function.signature.param_ownership,
            self.function.signature.return_ownership,
        )
        .map_err(|message| Self::error(self.function, message))?;
        Ok(())
    }

    fn verify_tables(&self) -> Result<(), String> {
        let mut value_definitions = BTreeMap::new();
        for block in &self.function.blocks {
            for param in &block.params {
                if value_definitions
                    .insert(
                        param.value,
                        LowValueDefinition::BlockParam { block: block.id },
                    )
                    .is_some()
                {
                    return self.fail(format!("value v{} has multiple definitions", param.value));
                }
            }
            for (instruction_index, instruction) in block.instructions.iter().enumerate() {
                if value_definitions
                    .insert(
                        instruction.result,
                        LowValueDefinition::Instruction {
                            block: block.id,
                            index: instruction_index,
                        },
                    )
                    .is_some()
                {
                    return self.fail(format!(
                        "value v{} has multiple definitions",
                        instruction.result
                    ));
                }
            }
        }
        if self.function.source_value_types.len() != self.function.values.len() {
            return self.fail(format!(
                "source_value_types length {} does not match values length {}",
                self.function.source_value_types.len(),
                self.function.values.len()
            ));
        }
        let mut parameters = BTreeSet::new();
        for (index, value) in self.function.values.iter().enumerate() {
            if value.id as usize != index {
                return self.fail(format!("value v{} lives at index {index}", value.id));
            }
            let expected_ty = LowType::from_tykind_with_layouts(
                &self.function.source_value_types[index],
                &self.function.type_layouts,
            );
            let struct_slot_refined = value.ty == LowType::Pointer(LowPointerKind::StructSlot)
                && matches!(
                    expected_ty,
                    LowType::I64
                        | LowType::Pointer(
                            LowPointerKind::Object
                                | LowPointerKind::StructSlot
                                | LowPointerKind::Opaque
                        )
                );
            if value.ty != expected_ty && !struct_slot_refined {
                return self.fail(format!(
                    "value v{} has type {:?}, expected {expected_ty:?} for source type {:?}",
                    value.id, value.ty, self.function.source_value_types[index]
                ));
            }
            match value.definition {
                LowValueDefinition::Parameter { index } => {
                    if index >= self.function.signature.params.len()
                        || value.ty != self.function.signature.params[index]
                        || !parameters.insert(index)
                    {
                        return self.fail(format!(
                            "parameter v{} has an invalid index or type",
                            value.id
                        ));
                    }
                }
                LowValueDefinition::ZeroInit => {}
                definition => {
                    if value_definitions.remove(&value.id) != Some(definition) {
                        return self.fail(format!(
                            "value v{} has an inconsistent definition",
                            value.id
                        ));
                    }
                }
            }
        }
        if parameters.len() != self.function.signature.params.len() {
            return self.fail("not every signature parameter has an SSA value");
        }
        if let Some(value) = value_definitions.keys().next() {
            return self.fail(format!("definition references missing value v{value}"));
        }
        let mut effect_definitions = BTreeMap::new();
        for block in &self.function.blocks {
            if let Some(param) = &block.effect_param {
                if effect_definitions
                    .insert(
                        param.token,
                        LowEffectDefinition::BlockParam { block: block.id },
                    )
                    .is_some()
                {
                    return self.fail(format!("effect e{} has multiple definitions", param.token));
                }
            }
            for (instruction_index, instruction) in block.instructions.iter().enumerate() {
                if let Some(flow) = instruction.effect_flow {
                    if effect_definitions
                        .insert(
                            flow.output,
                            LowEffectDefinition::Instruction {
                                block: block.id,
                                index: instruction_index,
                            },
                        )
                        .is_some()
                    {
                        return self
                            .fail(format!("effect e{} has multiple definitions", flow.output));
                    }
                }
            }
        }
        for (index, effect) in self.function.effects.iter().enumerate() {
            if effect.id as usize != index {
                return self.fail(format!("effect e{} lives at index {index}", effect.id));
            }
            if effect.definition != LowEffectDefinition::Entry
                && effect_definitions.remove(&effect.id) != Some(effect.definition)
            {
                return self.fail(format!(
                    "effect e{} has an inconsistent definition",
                    effect.id
                ));
            }
        }
        if let Some(effect) = effect_definitions.keys().next() {
            return self.fail(format!("definition references missing effect e{effect}"));
        }
        if self
            .function
            .effects
            .get(self.function.entry_effect as usize)
            .map(|effect| effect.definition)
            != Some(LowEffectDefinition::Entry)
        {
            return self.fail("entry effect is missing or malformed");
        }
        Ok(())
    }

    fn verify_proofs(&self) -> Result<(), String> {
        let mut sccs: Option<TypeSccGraph> = None;
        for (index, proof) in self.function.proofs.iter().enumerate() {
            if proof.id as usize != index {
                return self.fail(format!("proof p{} lives at index {index}", proof.id));
            }
            if let LowProofKind::BranchBounds {
                condition,
                index,
                upper_bound,
                guarded_block,
            } = &proof.kind
            {
                let block = self
                    .function
                    .blocks
                    .get(proof.definition.block as usize)
                    .ok_or_else(|| {
                        Self::error(
                            self.function,
                            format!("proof p{} has no defining block", proof.id),
                        )
                    })?;
                let condition_matches_bounds = match condition.kind {
                    LowOperandKind::Value(value_id) => self
                        .function
                        .values
                        .get(value_id as usize)
                        .and_then(|value| match value.definition {
                            LowValueDefinition::Instruction { block, index } => self
                                .function
                                .blocks
                                .get(block as usize)
                                .and_then(|block| block.instructions.get(index)),
                            _ => None,
                        })
                        .is_some_and(|instruction| {
                            matches!(
                                &instruction.op,
                                LowOp::Binary {
                                    op: BinaryOp::Lt,
                                    left,
                                    right,
                                } if left == index && right == upper_bound
                            )
                        }),
                    _ => false,
                };
                let unique_pred = (*guarded_block as usize) < self.predecessors.len()
                    && self.predecessors[*guarded_block as usize].len() == 1;
                if proof.definition.instruction != block.instructions.len()
                    || !matches!(
                        &block.terminator,
                        LowTerminator::Branch {
                            cond,
                            then_block,
                            else_block,
                        } if cond == condition
                            && then_block == guarded_block
                            && then_block != else_block
                    )
                    || !unique_pred
                    || condition.ty != LowType::I1
                    || index.ty != LowType::I64
                    || upper_bound.ty != LowType::I64
                    || !condition_matches_bounds
                {
                    return self.fail(format!(
                        "branch-bounds proof p{} does not match its true CFG edge",
                        proof.id
                    ));
                }
                self.verify_operand(condition, UseSite::Terminator(block.id))?;
                self.verify_operand(index, UseSite::Terminator(block.id))?;
                self.verify_operand(upper_bound, UseSite::Terminator(block.id))?;
                continue;
            }
            if matches!(proof.kind, LowProofKind::IndVarBounds { .. }) {
                self.verify_ind_var_bounds(proof)?;
                continue;
            }
            let instruction = self
                .function
                .blocks
                .get(proof.definition.block as usize)
                .and_then(|block| block.instructions.get(proof.definition.instruction))
                .ok_or_else(|| {
                    Self::error(
                        self.function,
                        format!("proof p{} has no defining instruction", proof.id),
                    )
                })?;
            match &proof.kind {
                LowProofKind::DominatingGuard { condition } => {
                    if !matches!(
                        &instruction.op,
                        LowOp::Guard {
                            condition: guard_cond,
                            proof: id,
                        } if *id == proof.id && operand_exact_eq(guard_cond, condition)
                    ) {
                        return self.fail(format!("proof p{} is not defined by a guard", proof.id));
                    }
                }
                LowProofKind::SliceBounds { base, start, end } => {
                    if !matches!(
                        &instruction.op,
                        LowOp::SliceGuard {
                            base: guard_base,
                            start: guard_start,
                            end: guard_end,
                            proof: id,
                            ..
                        } if *id == proof.id
                            && operand_exact_eq(guard_base, base)
                            && operand_exact_eq(guard_start, start)
                            && operand_exact_eq(guard_end, end)
                    ) {
                        return self.fail(format!(
                            "proof p{} is not defined by a matching slice guard",
                            proof.id
                        ));
                    }
                }
                LowProofKind::AcyclicStoreWitness {
                    receiver,
                    value,
                    effect_token,
                    reason,
                } => {
                    self.verify_acyclic_store_witness(
                        proof,
                        instruction,
                        receiver,
                        value,
                        *effect_token,
                        reason,
                        &mut sccs,
                    )?;
                }
                LowProofKind::BranchBounds { .. } | LowProofKind::IndVarBounds { .. } => {
                    unreachable!("handled above")
                }
            }
        }
        Ok(())
    }

    fn verify_block(&self, block: &LowBlock) -> Result<(), String> {
        if block.id == 0 && (!block.params.is_empty() || block.effect_param.is_some()) {
            return self.fail("entry block must not have block parameters");
        }
        if block.id != 0 && block.effect_param.is_none() {
            return self.fail(format!(
                "non-entry block b{} has no effect parameter",
                block.id
            ));
        }
        for param in &block.params {
            let value = self.value(param.value)?;
            if value.ty != param.ty
                || value.definition != (LowValueDefinition::BlockParam { block: block.id })
            {
                return self.fail(format!(
                    "block parameter v{} has inconsistent type or definition",
                    param.value
                ));
            }
            self.verify_incoming(block.id, param.incoming.iter().map(|(pred, _)| *pred))?;
            for (pred, operand) in &param.incoming {
                self.verify_operand(operand, UseSite::Terminator(*pred))?;
                if !low_copy_compatible(operand.ty, param.ty) {
                    return self.fail(format!(
                        "block parameter v{} has an incoming type mismatch",
                        param.value
                    ));
                }
            }
        }
        let mut current_effect = block
            .effect_param
            .as_ref()
            .map(|param| param.token)
            .unwrap_or(self.function.entry_effect);
        if let Some(param) = &block.effect_param {
            self.verify_incoming(block.id, param.incoming.iter().map(|(pred, _)| *pred))?;
        }
        for (index, instruction) in block.instructions.iter().enumerate() {
            let value = self.value(instruction.result)?;
            if value.ty != instruction.ty
                || value.definition
                    != (LowValueDefinition::Instruction {
                        block: block.id,
                        index,
                    })
            {
                return self.fail(format!(
                    "instruction b{}:{index} has inconsistent result",
                    block.id
                ));
            }
            match (instruction.effect.requires_token(), instruction.effect_flow) {
                (false, None) => {}
                (true, Some(flow)) if flow.input == current_effect => current_effect = flow.output,
                (true, Some(flow)) => {
                    return self.fail(format!(
                        "effect chain break at b{}:{index}: expected e{current_effect}, got e{}",
                        block.id, flow.input
                    ))
                }
                (true, None) => {
                    return self.fail(format!(
                        "effectful instruction b{}:{index} has no effect token",
                        block.id
                    ))
                }
                (false, Some(_)) => {
                    return self.fail(format!(
                        "pure instruction b{}:{index} carries an effect token",
                        block.id
                    ))
                }
            }
            self.effect(current_effect)?;
            self.verify_op(block.id, index, instruction)?;
        }
        self.verify_terminator(block)
    }

    fn verify_op(
        &self,
        block: BlockId,
        index: usize,
        instruction: &LowInstruction,
    ) -> Result<(), String> {
        let site = UseSite::Instruction(block, index);
        let expected_effect = effect_for_op(&instruction.op);
        if instruction.effect != expected_effect {
            return self.fail(format!(
                "instruction b{block}:{index} has effect {:?}, expected {expected_effect:?}",
                instruction.effect
            ));
        }
        let mut operands = Vec::new();
        match &instruction.op {
            LowOp::Copy(value) => {
                operands.push(value);
                if !low_copy_compatible(value.ty, instruction.ty) {
                    return self.fail("copy result type mismatch");
                }
            }
            LowOp::Binary { op, left, right } => {
                operands.extend([left, right]);
                verify_low_binary_types(*op, left.ty, right.ty, instruction.ty)
                    .map_err(|message| Self::error(self.function, message))?;
            }
            LowOp::Unary { op, operand } => {
                operands.push(operand);
                verify_low_unary_types(*op, operand.ty, instruction.ty)
                    .map_err(|message| Self::error(self.function, message))?;
            }
            LowOp::Load {
                address,
                loaded_ty,
                alias,
                alignment,
            } => {
                operands.push(address);
                self.verify_alias(*alias, site)?;
                if !address.ty.is_address()
                    || *loaded_ty == LowType::Void
                    || *loaded_ty != instruction.ty
                    || !alignment.is_power_of_two()
                {
                    return self.fail("invalid typed load");
                }
            }
            LowOp::Store {
                address,
                value,
                stored_ty,
                alias,
                alignment,
            } => {
                operands.extend([address, value]);
                self.verify_alias(*alias, site)?;
                if !address.ty.is_address()
                    || *stored_ty == LowType::Void
                    || value.ty != *stored_ty
                    || !alignment.is_power_of_two()
                {
                    return self.fail("invalid typed store");
                }
                // R9: forbid bypassing SSCC store barriers with raw `LowOp::Store` of a
                // cycle-capable pointer or `Any` payload into heap/container/unknown memory.
                let stored_may_cycle = matches!(
                    *stored_ty,
                    LowType::Pointer(kind)
                        if !matches!(
                            kind,
                            LowPointerKind::String
                                | LowPointerKind::Vector
                                | LowPointerKind::Tensor
                                | LowPointerKind::Weak
                                | LowPointerKind::Exception
                                | LowPointerKind::StructSlot
                        )
                ) || (*stored_ty == LowType::I64
                    && self.source_ty(value) == Some(&TyKind::Any));
                let target_is_heap = matches!(
                    address.ty,
                    LowType::Pointer(
                        LowPointerKind::Object
                            | LowPointerKind::List
                            | LowPointerKind::Dict
                            | LowPointerKind::Tuple
                            | LowPointerKind::Closure
                            | LowPointerKind::Task
                            | LowPointerKind::Iterator
                            | LowPointerKind::Opaque
                    )
                ) || (address.ty != LowType::Pointer(LowPointerKind::StructSlot)
                    && matches!(
                        alias,
                        LowAliasClass::Unknown
                            | LowAliasClass::ContainerData(_)
                            | LowAliasClass::TaskFrame(_)
                    ));
                if stored_may_cycle && target_is_heap {
                    return self.fail(format!(
                        "R9 raw LowOp::Store of cycle-capable/Any value ({stored_ty:?}) into heap target is forbidden at {}",
                        site.display()
                    ));
                }
            }
            LowOp::Guard { condition, proof } => {
                operands.push(condition);
                self.verify_guard(*proof, block, index)?;
                if condition.ty != LowType::I1 {
                    return self.fail("guard condition is not i1");
                }
            }
            LowOp::Assume { condition } => {
                operands.push(condition);
                if condition.ty != LowType::I1 {
                    return self.fail("assume condition is not i1");
                }
            }
            LowOp::SliceGuard {
                base,
                start,
                end,
                proof,
                ..
            } => {
                operands.extend([base, start, end]);
                self.verify_guard(*proof, block, index)?;
            }
            LowOp::SliceLoadUnchecked {
                slice,
                index,
                proof,
                alias,
                ..
            } => {
                operands.extend([slice, index]);
                self.verify_unchecked_proof(*proof, site)?;
                self.verify_alias(*alias, site)?;
            }
            LowOp::VectorGetChecked { vector, index, .. } => operands.extend([vector, index]),
            LowOp::VectorLoadUnchecked {
                vector,
                index,
                proof,
                alias,
                ..
            } => {
                operands.extend([vector, index]);
                self.verify_unchecked_proof(*proof, site)?;
                match &self.proof(*proof)?.kind {
                    LowProofKind::BranchBounds {
                        index: proved_index,
                        ..
                    } => {
                        if proved_index != index {
                            return self.fail("unchecked vector index does not match bounds proof");
                        }
                    }
                    LowProofKind::IndVarBounds {
                        container,
                        index: proved_index,
                        ..
                    } => {
                        if !self.may_copy_alias(container, vector)
                            || !operand_exact_eq(proved_index, index)
                        {
                            return self.fail(
                                "unchecked vector load does not match IndVarBounds container/index",
                            );
                        }
                    }
                    _ => {}
                }
                self.verify_alias(*alias, site)?;
            }
            LowOp::ListGetChecked { list, index, .. } => operands.extend([list, index]),
            LowOp::ListLoadUnchecked {
                list,
                index,
                element_ty,
                proof,
                alias,
            } => {
                operands.extend([list, index]);
                // `#109` #4: unchecked list load emits no ARC retain, so only scalar elements are valid.
                if !matches!(
                    *element_ty,
                    LowType::I1 | LowType::I64 | LowType::F64 | LowType::Unit
                ) {
                    return self.fail(format!(
                        "unchecked list load requires scalar element_ty, got {element_ty:?} at {}",
                        site.display()
                    ));
                }
                self.verify_unchecked_proof(*proof, site)?;
                if let LowProofKind::IndVarBounds {
                    container,
                    index: proved_index,
                    ..
                } = &self.proof(*proof)?.kind
                {
                    if !self.may_copy_alias(container, list)
                        || !operand_exact_eq(proved_index, index)
                    {
                        return self.fail(
                            "unchecked list load does not match IndVarBounds container/index",
                        );
                    }
                }
                self.verify_alias(*alias, site)?;
            }
            LowOp::BufferAlloc { capacity, .. } => operands.push(capacity),
            LowOp::BufferPushUnchecked {
                buffer,
                value,
                proof,
            } => {
                operands.extend([buffer, value]);
                self.verify_unchecked_proof(*proof, site)?;
            }
            LowOp::BufferLoadUnchecked {
                buffer,
                index,
                proof,
                ..
            } => {
                operands.extend([buffer, index]);
                self.verify_unchecked_proof(*proof, site)?;
            }
            LowOp::BufferMaterialize { buffer, .. } => operands.push(buffer),
            LowOp::Text(text) => match text {
                TextOp::New { capacity } => operands.push(capacity),
                TextOp::AppendBytes { sink, .. }
                | TextOp::Len { sink }
                | TextOp::Clear { sink }
                | TextOp::Finish { sink } => operands.push(sink),
                TextOp::AppendInt { sink, value }
                | TextOp::AppendFloat { sink, value }
                | TextOp::AppendBool { sink, value } => operands.extend([sink, value]),
            },
            LowOp::Task(task) => match task {
                TaskOp::ReadyValue { value } => operands.push(value),
                TaskOp::Poll { task } => operands.push(task),
                TaskOp::FrameLoad {
                    frame, slot, alias, ..
                } => {
                    operands.extend([frame, slot]);
                    self.verify_alias(*alias, site)?;
                }
                TaskOp::FrameStore {
                    frame,
                    slot,
                    value,
                    alias,
                } => {
                    operands.extend([frame, slot, value]);
                    self.verify_alias(*alias, site)?;
                }
            },
            LowOp::Call { callee, args, abi } => {
                operands.extend(args);
                if let LowCallee::Closure(value) = callee {
                    operands.push(value);
                } else if let LowCallee::Virtual {
                    receiver,
                    base_class,
                    vtable_slot,
                } = callee
                {
                    operands.push(receiver);
                    if receiver.ty != LowType::Pointer(LowPointerKind::Object) {
                        return self.fail(format!(
                            "virtual call receiver must have Object pointer type, found {:?} at {}",
                            receiver.ty,
                            site.display()
                        ));
                    }
                    let Some(base_layout) = self.function.type_layouts.get(base_class) else {
                        return self.fail(format!(
                            "virtual call references unknown base class '{base_class}' at {}",
                            site.display()
                        ));
                    };
                    if base_layout.is_structure {
                        return self.fail(format!(
                            "virtual call cannot dispatch on value struct '{base_class}' at {}",
                            site.display()
                        ));
                    }
                    if *vtable_slot >= base_layout.vtable_slots.len() {
                        return self.fail(format!(
                            "virtual call vtable_slot {vtable_slot} out of bounds for '{base_class}' (len {}) at {}",
                            base_layout.vtable_slots.len(),
                            site.display()
                        ));
                    }
                    let rx_idx = if args
                        .first()
                        .is_some_and(|a| a.ty == LowType::Pointer(LowPointerKind::StructSlot))
                        && abi.return_ty == LowType::Void
                    {
                        1
                    } else {
                        0
                    };
                    if args.get(rx_idx) != Some(receiver) {
                        return self.fail(format!(
                            "virtual call receiver must match args[{rx_idx}] at {}",
                            site.display()
                        ));
                    }
                    if let Some(src_ty) = self.source_ty(receiver) {
                        let valid_rx = match src_ty.non_null() {
                            TyKind::Object | TyKind::Any => true,
                            TyKind::Class(rc) => is_class_subtype_or_eq(
                                rc,
                                base_class,
                                &self.function.type_layouts,
                            ),
                            _ => false,
                        };
                        if !valid_rx {
                            return self.fail(format!(
                                "virtual call receiver static type '{}' is not a subtype of '{base_class}' at {}",
                                src_ty,
                                site.display()
                            ));
                        }
                    }
                    if abi.param_ownership.iter().any(|o| {
                        matches!(o, ParamOwnership::Move | ParamOwnership::MoveUnique)
                    }) {
                        return self.fail(format!(
                            "virtual call ABI cannot use Move/MoveUnique parameter ownership at {}",
                            site.display()
                        ));
                    }
                }
                if abi.params.len() != args.len()
                    || abi.argument_access.len() != args.len()
                    || abi.param_ownership.len() != args.len()
                    || !low_abi_result_compatible(abi.return_ty, instruction.ty)
                {
                    return self.fail(format!(
                        "call ABI {:?} {:?} -> {:?} does not match operands {:?} or result {:?}",
                        abi.convention,
                        abi.params,
                        abi.return_ty,
                        args.iter().map(|operand| operand.ty).collect::<Vec<_>>(),
                        instruction.ty
                    ));
                }
                if abi.returns_fresh != matches!(abi.return_ownership, ReturnOwnership::Fresh) {
                    return self.fail(format!(
                        "call ABI returns_fresh={} disagrees with return_ownership {:?} at {}",
                        abi.returns_fresh,
                        abi.return_ownership,
                        site.display()
                    ));
                }
                verify_return_ownership(&abi.param_ownership, abi.return_ownership)
                    .map_err(|message| Self::error(self.function, message))?;
                if matches!(
                    callee,
                    LowCallee::Runtime(name) if is_borrowed_runtime_getter(name)
                ) && matches!(
                    abi.return_ownership,
                    ReturnOwnership::Owned
                        | ReturnOwnership::Fresh
                        | ReturnOwnership::Borrowed { param_index: None }
                ) {
                    return self.fail(format!(
                        "borrowed runtime getter cannot declare {:?} return ownership at {}",
                        abi.return_ownership,
                        site.display()
                    ));
                }
                if (matches!(callee, LowCallee::Runtime(name) if !is_known_fresh_runtime(name))
                    || matches!(callee, LowCallee::Closure(_)))
                    && (abi.returns_fresh
                        || matches!(abi.return_ownership, ReturnOwnership::Fresh))
                {
                    return self.fail(format!(
                        "non-fresh runtime or closure call cannot declare Fresh return ownership at {}",
                        site.display()
                    ));
                }
                if matches!(
                    callee,
                    LowCallee::Runtime(name)
                        if name == "talqor_arc_retain" || name == "talqor_arc_release"
                ) && args
                    .get(1)
                    .is_some_and(|arg| arg.ty == LowType::Pointer(LowPointerKind::StructSlot))
                {
                    return self.fail(format!(
                        "ARC runtime call cannot accept headerless StructSlot operand at {}",
                        site.display()
                    ));
                }
                if matches!(
                    callee,
                    LowCallee::Runtime(name)
                        if name == "talqor_intrinsic_obj_store_ptr"
                            || name == "talqor_intrinsic_typed_list_store_ptr"
                            || name == "talqor_intrinsic_obj_store_any"
                ) {
                    if let Some(flags) = args.get(4).and_then(low_const_int) {
                        if !(0..=7).contains(&flags) {
                            return self.fail(format!(
                                "store intrinsic has invalid store_flags {flags} (expected 0..=7) at {}",
                                site.display()
                            ));
                        }
                    }
                }
                for (operand, expected) in args.iter().zip(&abi.params) {
                    if !low_abi_compatible(operand.ty, *expected) {
                        return self.fail("call argument type does not match ABI");
                    }
                }
            }
            LowOp::FunctionAddress(_)
            | LowOp::StringLiteral(_)
            | LowOp::ImmortalStringLiteral(_) => {}
            LowOp::StackSlotAddr { slot_id } => {
                if instruction.ty != LowType::Pointer(LowPointerKind::StructSlot) {
                    return self.fail(format!(
                        "StackSlotAddr must produce Pointer(StructSlot), got {:?} at {}",
                        instruction.ty,
                        site.display()
                    ));
                }
                if !self
                    .function
                    .stack_slots
                    .iter()
                    .any(|slot| slot.slot_id == *slot_id)
                {
                    return self.fail(format!(
                        "StackSlotAddr references undeclared slot_id {slot_id} at {}",
                        site.display()
                    ));
                }
            }
            LowOp::ArcRelease { tag, value } => {
                operands.push(value);
                if instruction.ty != LowType::Unit {
                    return self.fail(format!(
                        "ArcRelease must produce Unit, got {:?} at {}",
                        instruction.ty,
                        site.display()
                    ));
                }
                if !crate::runtime::is_arc_tag(*tag) {
                    return self.fail(format!(
                        "ArcRelease has non-ARC tag {tag} at {}",
                        site.display()
                    ));
                }
                if value.ty == LowType::Pointer(LowPointerKind::StructSlot) {
                    return self.fail(format!(
                        "ArcRelease cannot accept headerless StructSlot operand at {}",
                        site.display()
                    ));
                }
            }
            LowOp::ReleaseStackSlot { slot_id } => {
                if instruction.ty != LowType::Unit {
                    return self.fail(format!(
                        "ReleaseStackSlot must produce Unit, got {:?} at {}",
                        instruction.ty,
                        site.display()
                    ));
                }
                let slot_ok = self
                    .function
                    .stack_slots
                    .iter()
                    .any(|slot| slot.slot_id == *slot_id && slot.has_arc_or_dynamic_fields);
                if !slot_ok {
                    return self.fail(format!(
                        "ReleaseStackSlot references missing or scalar-only slot_id {slot_id} at {}",
                        site.display()
                    ));
                }
            }
            LowOp::Print { value, .. } | LowOp::StringFrom { value, .. } => operands.push(value),
            LowOp::StringConcat { left, right } | LowOp::Power { left, right, .. } => {
                operands.extend([left, right])
            }
        }
        for operand in operands {
            self.verify_operand(operand, site)?;
        }
        Ok(())
    }

    fn verify_effect_edges(&self) -> Result<(), String> {
        let outgoing = self
            .function
            .blocks
            .iter()
            .map(|block| {
                block
                    .instructions
                    .iter()
                    .filter_map(|instruction| instruction.effect_flow.map(|flow| flow.output))
                    .next_back()
                    .or_else(|| block.effect_param.as_ref().map(|param| param.token))
                    .unwrap_or(self.function.entry_effect)
            })
            .collect::<Vec<_>>();
        for block in self.function.blocks.iter().skip(1) {
            let param = block
                .effect_param
                .as_ref()
                .expect("checked in verify_block");
            for (predecessor, token) in &param.incoming {
                self.effect(*token)?;
                if outgoing[*predecessor as usize] != *token {
                    return self.fail(format!(
                        "effect parameter e{} in b{} receives e{} from b{}, expected e{}",
                        param.token, block.id, token, predecessor, outgoing[*predecessor as usize]
                    ));
                }
            }
        }
        Ok(())
    }

    fn verify_alias(&self, alias: LowAliasClass, site: UseSite) -> Result<(), String> {
        let (value, expected) = match alias {
            LowAliasClass::Unknown => return Ok(()),
            LowAliasClass::Stack(local) => {
                if local as usize >= self.function.source_local_types.len() {
                    return self.fail(format!("stack alias references missing local %{local}"));
                }
                return Ok(());
            }
            LowAliasClass::ContainerData(value) => (
                value,
                &[
                    LowPointerKind::List,
                    LowPointerKind::Tuple,
                    LowPointerKind::Dict,
                    LowPointerKind::Vector,
                    LowPointerKind::Tensor,
                    LowPointerKind::Slice,
                    LowPointerKind::Buffer,
                ][..],
            ),
            LowAliasClass::TaskFrame(value) => (
                value,
                &[LowPointerKind::Task, LowPointerKind::TaskFrame][..],
            ),
        };
        let referenced = self.value(value)?;
        match referenced.ty {
            LowType::Pointer(kind) if expected.contains(&kind) => {}
            LowType::Pointer(_) => {
                return self.fail(format!(
                    "alias v{value} has incompatible type or does not dominate {}",
                    site.display()
                ));
            }
            _ => return self.fail(format!("alias v{value} is not a pointer")),
        }
        if !self.value_dominates(referenced, site) {
            return self.fail(format!(
                "alias v{value} has incompatible type or does not dominate {}",
                site.display()
            ));
        }
        Ok(())
    }

    fn verify_guard(
        &self,
        proof: LowProofId,
        block: BlockId,
        instruction: usize,
    ) -> Result<(), String> {
        let proof = self.proof(proof)?;
        if proof.definition != (LowProofDefinition { block, instruction }) {
            return self.fail(format!(
                "guard does not define proof p{} at its own site",
                proof.id
            ));
        }
        Ok(())
    }

    fn verify_unchecked_proof(&self, proof: LowProofId, site: UseSite) -> Result<(), String> {
        let proof = self.proof(proof)?;
        if matches!(proof.kind, LowProofKind::AcyclicStoreWitness { .. }) {
            return self.fail(format!(
                "acyclic store witness proof p{} cannot justify a non-store unchecked operation at {}",
                proof.id,
                site.display()
            ));
        }
        if let LowProofKind::BranchBounds { guarded_block, .. } = &proof.kind {
            if !self.dominators[site.block() as usize].contains(guarded_block) {
                return self.fail(format!(
                    "bounds proof p{} true edge does not dominate unchecked operation at {}",
                    proof.id,
                    site.display()
                ));
            }
            return Ok(());
        }
        if let LowProofKind::IndVarBounds {
            loop_header,
            guarded_block,
            ..
        } = &proof.kind
        {
            if !self.dominators[site.block() as usize].contains(guarded_block) {
                return self.fail(format!(
                    "bounds proof p{} true edge does not dominate unchecked operation at {}",
                    proof.id,
                    site.display()
                ));
            }
            let loop_body = self.natural_loop_body(*loop_header);
            if !loop_body.contains(&site.block())
                && !self.no_length_mutation_from_guarded(*guarded_block, site)
            {
                return self.fail(format!(
                    "IndVarBounds proof p{} invalidated by possible length mutation on path from b{guarded_block} to {}",
                    proof.id,
                    site.display()
                ));
            }
            return Ok(());
        }
        let definition = proof.definition;
        let dominates = if definition.block == site.block() {
            matches!(site, UseSite::Instruction(_, use_index) if definition.instruction < use_index)
        } else {
            self.dominators[site.block() as usize].contains(&definition.block)
        };
        if !dominates {
            return self.fail(format!(
                "proof p{} does not dominate unchecked operation at {}",
                proof.id,
                site.display()
            ));
        }
        Ok(())
    }

    fn verify_operand(&self, operand: &LowOperand, site: UseSite) -> Result<(), String> {
        if operand.ty == LowType::Void {
            return self.fail(format!("void operand used at {}", site.display()));
        }
        match operand.kind {
            LowOperandKind::Value(id) => {
                let value = self.value(id)?;
                if value.ty != operand.ty || !self.value_dominates(value, site) {
                    return self.fail(format!(
                        "value v{id} has wrong type or does not dominate {}",
                        site.display()
                    ));
                }
            }
            LowOperandKind::ConstInt(_) if operand.ty != LowType::I64 => {
                return self.fail(format!(
                    "integer constant has invalid type {:?} at {}",
                    operand.ty,
                    site.display()
                ));
            }
            LowOperandKind::ConstFloat(_) if operand.ty != LowType::F64 => {
                return self.fail(format!(
                    "float constant has invalid type {:?} at {}",
                    operand.ty,
                    site.display()
                ));
            }
            LowOperandKind::ConstBool(_) if operand.ty != LowType::I1 => {
                return self.fail(format!(
                    "boolean constant has invalid type {:?} at {}",
                    operand.ty,
                    site.display()
                ));
            }
            LowOperandKind::ConstInt(_)
            | LowOperandKind::ConstFloat(_)
            | LowOperandKind::ConstBool(_) => {}
        }
        Ok(())
    }

    fn value_dominates(&self, value: &LowValue, site: UseSite) -> bool {
        match value.definition {
            LowValueDefinition::Parameter { .. } | LowValueDefinition::ZeroInit => true,
            LowValueDefinition::BlockParam { block } => {
                self.dominators[site.block() as usize].contains(&block)
            }
            LowValueDefinition::Instruction { block, index } if block == site.block() => match site
            {
                UseSite::Instruction(_, use_index) => index < use_index,
                UseSite::Terminator(_) => true,
            },
            LowValueDefinition::Instruction { block, .. } => {
                self.dominators[site.block() as usize].contains(&block)
            }
        }
    }

    fn verify_terminator(&self, block: &LowBlock) -> Result<(), String> {
        let site = UseSite::Terminator(block.id);
        match &block.terminator {
            LowTerminator::Return(value) => {
                self.verify_operand(value, site)?;
                if self.function.signature.return_ty == LowType::Void
                    || !low_copy_compatible(value.ty, self.function.signature.return_ty)
                {
                    return self.fail("return type mismatch");
                }
            }
            LowTerminator::ReturnVoid if self.function.signature.return_ty != LowType::Void => {
                return self.fail("void return from non-void function")
            }
            LowTerminator::ReturnVoid | LowTerminator::Goto(_) => {}
            LowTerminator::Branch { cond, .. } => {
                self.verify_operand(cond, site)?;
                if cond.ty != LowType::I1 {
                    return self.fail("branch condition is not i1");
                }
            }
        }
        Ok(())
    }

    fn verify_incoming(
        &self,
        block: BlockId,
        incoming: impl Iterator<Item = BlockId>,
    ) -> Result<(), String> {
        let collected = incoming.collect::<Vec<_>>();
        let unique = collected.iter().copied().collect::<BTreeSet<_>>();
        if unique.len() != collected.len() {
            return self.fail(format!(
                "block b{block} incoming predecessors contain duplicates"
            ));
        }
        if unique != self.predecessors[block as usize] {
            return self.fail(format!(
                "block b{block} incoming predecessors are incomplete"
            ));
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_acyclic_store_witness(
        &self,
        proof: &LowProof,
        instruction: &LowInstruction,
        receiver: &LowOperand,
        value: &LowOperand,
        effect_token: MidEffectId,
        reason: &AcyclicWitnessReason,
        sccs: &mut Option<TypeSccGraph>,
    ) -> Result<(), String> {
        let site_block = proof.definition.block;
        let site_index = proof.definition.instruction;
        let site = UseSite::Instruction(site_block, site_index);

        // R1: store-site binding, operand dominance, heap receiver category, and effect freshness.
        let Some((site_receiver, site_value, is_fill_result)) = acyclic_store_site(instruction)
        else {
            return self.fail(format!(
                "acyclic store witness p{} is not attached to a recognized store site",
                proof.id
            ));
        };
        if !operand_exact_eq(receiver, &site_receiver) {
            return self.fail(format!(
                "acyclic store witness p{} receiver does not match store site",
                proof.id
            ));
        }
        if is_fill_result {
            if receiver.ty == LowType::Void {
                return self.fail(format!(
                    "acyclic store witness p{} has void fill receiver",
                    proof.id
                ));
            }
            if let LowOperandKind::Value(id) = receiver.kind {
                if self.value(id)?.ty != receiver.ty {
                    return self.fail(format!(
                        "acyclic store witness p{} fill receiver type mismatch",
                        proof.id
                    ));
                }
            }
        } else {
            self.verify_operand(receiver, site)?;
        }
        if !matches!(
            receiver.ty,
            LowType::Pointer(kind)
                if !matches!(kind, LowPointerKind::StructSlot | LowPointerKind::Weak)
        ) {
            return self.fail(format!(
                "acyclic store witness p{} requires a strong heap pointer receiver, got {:?}",
                proof.id, receiver.ty
            ));
        }
        let is_null_value = self.is_null_operand(value);
        let (
            erased_i64_payload,
            has_dynamic_tag,
            dynamic_tag_const,
            is_const_leaf_tag,
            const_leaf_tag_overrides_any,
        ) = match &site_value {
            AcyclicStoreValue::Operand {
                value: expected_value,
                dynamic_tag,
                untagged_i64_payload,
                const_leaf_tag_overrides_any,
            } => {
                if !operand_exact_eq(value, expected_value) {
                    return self.fail(format!(
                        "acyclic store witness p{} value does not match store site",
                        proof.id
                    ));
                }
                self.verify_operand(value, site)?;
                let tag_const = dynamic_tag
                    .as_ref()
                    .and_then(|tag_op| self.resolve_const_int(tag_op));
                let leaf_tag = tag_const.is_some_and(|tag| {
                    !crate::runtime::is_cycle_capable_elem_tag(tag)
                        && is_known_leaf_runtime_tag(tag)
                });
                let erased = value.ty == LowType::I64
                    && !is_null_value
                    && (*untagged_i64_payload || (dynamic_tag.is_some() && !leaf_tag));
                (
                    erased,
                    dynamic_tag.is_some(),
                    tag_const,
                    leaf_tag,
                    *const_leaf_tag_overrides_any,
                )
            }
            AcyclicStoreValue::TagCommit(tag_operand) => {
                self.verify_operand(tag_operand, site)?;
                self.verify_operand(value, site)?;
                if !matches!(reason, AcyclicWitnessReason::LeafVal) {
                    return self.fail(format!(
                        "acyclic store witness p{} split tag-commit setter only permits LeafVal with a compile-time leaf tag",
                        proof.id
                    ));
                }
                let is_const_leaf_tag = matches!(
                    tag_operand.kind,
                    LowOperandKind::ConstInt(tag)
                        if !crate::runtime::is_cycle_capable_elem_tag(tag)
                            && is_known_leaf_runtime_tag(tag)
                );
                if !is_const_leaf_tag {
                    return self.fail(format!(
                        "acyclic store witness p{} split tag-commit setter requires a compile-time non-cycle leaf tag constant",
                        proof.id
                    ));
                }
                (false, false, None, false, false)
            }
        };
        match instruction.effect_flow {
            Some(flow) if flow.input == effect_token => {}
            _ => {
                return self.fail(format!(
                    "acyclic store witness p{} effect_token e{effect_token} does not match store input effect",
                    proof.id
                ));
            }
        }

        match reason {
            // R2: DiffScc structural check (full Tarjan SCC recomputation lands in Milestone 3B).
            AcyclicWitnessReason::DiffScc {
                receiver_scc,
                value_scc,
                receiver_cyclic,
                value_cyclic,
            } => {
                if *receiver_cyclic && *value_cyclic && receiver_scc == value_scc {
                    return self.fail(format!(
                        "acyclic store witness p{} DiffScc connects two cyclic operands in the same SCC {receiver_scc}",
                        proof.id
                    ));
                }
                if self.is_open_scc_type(receiver)
                    && (*receiver_scc != SCC_ID_UNIVERSAL || !*receiver_cyclic)
                {
                    return self.fail(format!(
                        "acyclic store witness p{} DiffScc receiver is an open/dynamic type and must use universal cyclic SCC",
                        proof.id
                    ));
                }
                if (self.is_open_scc_type(value) || erased_i64_payload)
                    && (*value_scc != SCC_ID_UNIVERSAL || !*value_cyclic)
                {
                    return self.fail(format!(
                        "acyclic store witness p{} DiffScc value is an open/dynamic or erased-i64 type and must use universal cyclic SCC",
                        proof.id
                    ));
                }
                let graph = sccs.get_or_insert_with(|| compute_type_sccs(&self.function.type_layouts));
                let (exp_rx_scc, exp_rx_cyc) = self.operand_scc(graph, receiver);
                let (exp_val_scc, exp_val_cyc) = if erased_i64_payload {
                    (SCC_ID_UNIVERSAL, true)
                } else {
                    self.operand_scc(graph, value)
                };
                if (*receiver_scc, *receiver_cyclic) != (exp_rx_scc, exp_rx_cyc)
                    || (*value_scc, *value_cyclic) != (exp_val_scc, exp_val_cyc)
                {
                    return self.fail(format!(
                        "acyclic store witness p{} DiffScc does not match recomputed Tarjan SCCs (got ({receiver_scc},{receiver_cyclic})/({value_scc},{value_cyclic}), expected ({exp_rx_scc},{exp_rx_cyc})/({exp_val_scc},{exp_val_cyc}))",
                        proof.id
                    ));
                }
                // `#71` §3.1: `SCC_ID_UNIVERSAL` collapses supertypes (`Any`/`Object`), unknown
                // types, and open containers, so it may alias any closed SCC at runtime.
                if exp_rx_scc == SCC_ID_UNIVERSAL || exp_val_scc == SCC_ID_UNIVERSAL {
                    return self.fail(format!(
                        "acyclic store witness p{} DiffScc rejects universal SCC operand ({exp_rx_scc} vs {exp_val_scc})",
                        proof.id
                    ));
                }
                // ADR 0015 §5.1 / `#95` #1: subtype-quantified DiffScc soundness check.
                // Under one-way `(v_Base, v_Sub)` edges, a receiver typed `Base` can hold a
                // runtime instance of any subtype `R' <=: Base` that lies in `exp_val_scc`
                // (e.g. `class Base { next: Sub? }; class Sub : Base {}`). Reject `DiffScc`
                // unless EVERY subtype `R' <=: T_receiver` is disjoint from `exp_val_scc`.
                if !receiver_subtypes_safe_for_diff_scc(
                    self.source_ty(receiver),
                    exp_val_scc,
                    exp_val_cyc,
                    &self.function.type_layouts,
                    graph,
                ) {
                    return self.fail(format!(
                        "acyclic store witness p{} DiffScc rejected: a subtype of receiver shares cyclic/universal SCC {exp_val_scc} with stored value",
                        proof.id
                    ));
                }
                // Phase Fix-A-6 (Stage Fix-6A): independent closed-world slot-type compatibility
                // check (`T_val <: T_slot`) closing the production LowVerifier R2 vs Lean CoreIR
                // correspondence gap.
                self.verify_diff_scc_slot_compatibility(
                    proof.id,
                    instruction,
                    receiver,
                    value,
                    is_null_value,
                )?;
            }
            // R3: LeafVal check.
            AcyclicWitnessReason::LeafVal => {
                if const_leaf_tag_overrides_any {
                    if is_const_leaf_tag || is_null_value {
                        return Ok(());
                    }
                    return self.fail(format!(
                        "acyclic store witness p{} LeafVal requires a compile-time leaf tag on store",
                        proof.id
                    ));
                }
                if erased_i64_payload {
                    return self.fail(format!(
                        "acyclic store witness p{} LeafVal rejects erased i64 payload without a compile-time leaf tag",
                        proof.id
                    ));
                }
                if !self.is_leaf_operand(value) {
                    return self.fail(format!(
                        "acyclic store witness p{} LeafVal value is not a verified leaf",
                        proof.id
                    ));
                }
                let is_strict_leaf_ty = matches!(
                    value.ty,
                    LowType::I1
                        | LowType::F64
                        | LowType::Unit
                        | LowType::Pointer(
                            LowPointerKind::String
                                | LowPointerKind::Vector
                                | LowPointerKind::Tensor
                                | LowPointerKind::Weak
                                | LowPointerKind::Exception
                        )
                );
                if !is_null_value && !is_strict_leaf_ty && has_dynamic_tag && !is_const_leaf_tag {
                    let requires_strict_leaf_tag = matches!(
                        &instruction.op,
                        LowOp::Call {
                            callee: LowCallee::Runtime(name),
                            ..
                        } if matches!(
                            name.as_str(),
                            "talqor_task_set_local_ptr" | "talqor_typed_list_fill_i64"
                        )
                    );
                    let tag_matches_typed_ptr = !requires_strict_leaf_tag
                        && matches!(
                            (value.ty, dynamic_tag_const),
                            (
                                LowType::Pointer(LowPointerKind::Object),
                                Some(crate::runtime::TAG_OBJECT)
                            ) | (
                                LowType::Pointer(LowPointerKind::List),
                                Some(crate::runtime::TAG_LIST)
                            )
                        );
                    if !tag_matches_typed_ptr {
                        return self.fail(format!(
                            "acyclic store witness p{} LeafVal requires a compile-time leaf tag on tagged store",
                            proof.id
                        ));
                    }
                }
            }
            // R4 & R7: FreshDisjoint (Guardrails A & B).
            AcyclicWitnessReason::FreshDisjoint {
                alloc_site,
                non_alias,
            } => {
                let LowOperandKind::Value(rx_raw) = receiver.kind else {
                    return self.fail(format!(
                        "acyclic store witness p{} FreshDisjoint receiver must be an SSA value",
                        proof.id
                    ));
                };
                let rx = self.strip_copy_aliases(rx_raw);
                if self.value(rx)?.definition
                    != (LowValueDefinition::Instruction {
                        block: alloc_site.block,
                        index: alloc_site.instruction,
                    })
                {
                    return self.fail(format!(
                        "acyclic store witness p{} alloc_site does not define receiver v{rx}",
                        proof.id
                    ));
                }
                let Some(alloc_inst) = self
                    .function
                    .blocks
                    .get(alloc_site.block as usize)
                    .and_then(|block| block.instructions.get(alloc_site.instruction))
                else {
                    return self.fail(format!(
                        "acyclic store witness p{} alloc_site is out of bounds",
                        proof.id
                    ));
                };
                let is_self_fill = is_fill_result
                    && alloc_site.block == site_block
                    && alloc_site.instruction == site_index;
                if !is_self_fill && !is_fresh_alloc_instruction(alloc_inst) {
                    return self.fail(format!(
                        "acyclic store witness p{} alloc_site is not a fresh allocation",
                        proof.id
                    ));
                }
                if is_self_fill {
                    if !self.operand_defined_strictly_before(value, site_block, site_index) {
                        return self.fail(format!(
                            "acyclic store witness p{} fill-result value is not defined strictly before store",
                            proof.id
                        ));
                    }
                } else {
                    if !self.strictly_dominates(
                        alloc_site.block,
                        alloc_site.instruction,
                        site_block,
                        site_index,
                    ) {
                        return self.fail(format!(
                            "acyclic store witness p{} alloc_site does not strictly dominate store",
                            proof.id
                        ));
                    }
                    if !self.value_unescaped_between(
                        rx,
                        Some((alloc_site.block, alloc_site.instruction)),
                        site_block,
                        site_index,
                        false,
                    ) {
                        return self.fail(format!(
                            "acyclic store witness p{} Fresh receiver v{rx} may escape, be retained, or be weak-downgraded before store",
                            proof.id
                        ));
                    }
                }
                self.verify_may_not_alias(
                    proof.id,
                    rx,
                    receiver,
                    value,
                    Some(*alloc_site),
                    site_block,
                    site_index,
                    is_self_fill,
                    erased_i64_payload,
                    *non_alias,
                )?;
            }
            // R5, R6 & R7: UniqueOwnedDisjoint (Guardrails A & B).
            AcyclicWitnessReason::UniqueOwnedDisjoint { non_alias } => {
                let LowOperandKind::Value(rx_raw) = receiver.kind else {
                    return self.fail(format!(
                        "acyclic store witness p{} UniqueOwnedDisjoint receiver must be an SSA value",
                        proof.id
                    ));
                };
                let rx = self.strip_copy_aliases(rx_raw);
                let rx_alloc = match self.value(rx)?.definition {
                    LowValueDefinition::Parameter { index } => {
                        let ownership = self.function.signature.param_ownership.get(index).copied();
                        if ownership != Some(ParamOwnership::MoveUnique) {
                            return self.fail(format!(
                                "acyclic store witness p{} UniqueOwnedDisjoint rejects {ownership:?} parameter v{rx} (requires MoveUnique)",
                                proof.id
                            ));
                        }
                        if !self.value_unescaped_between(rx, None, site_block, site_index, true) {
                            return self.fail(format!(
                                "acyclic store witness p{} MoveUnique parameter v{rx} may escape, be retained, or be weak-downgraded before store",
                                proof.id
                            ));
                        }
                        None
                    }
                    LowValueDefinition::Instruction { block, index } => {
                        let Some(def_inst) = self
                            .function
                            .blocks
                            .get(block as usize)
                            .and_then(|blk| blk.instructions.get(index))
                        else {
                            return self.fail(format!(
                                "acyclic store witness p{} receiver v{rx} definition is out of bounds",
                                proof.id
                            ));
                        };
                        if !is_fresh_alloc_instruction(def_inst) {
                            return self.fail(format!(
                                "acyclic store witness p{} UniqueOwnedDisjoint receiver v{rx} is not a verified unique allocation",
                                proof.id
                            ));
                        }
                        if !self.strictly_dominates(block, index, site_block, site_index) {
                            return self.fail(format!(
                                "acyclic store witness p{} receiver v{rx} does not strictly dominate store",
                                proof.id
                            ));
                        }
                        if !self.value_unescaped_between(
                            rx,
                            Some((block, index)),
                            site_block,
                            site_index,
                            true,
                        ) {
                            return self.fail(format!(
                                "acyclic store witness p{} UniqueOwned receiver v{rx} may escape, be retained, or be weak-downgraded before store",
                                proof.id
                            ));
                        }
                        Some(LowProofDefinition {
                            block,
                            instruction: index,
                        })
                    }
                    LowValueDefinition::ZeroInit | LowValueDefinition::BlockParam { .. } => {
                        return self.fail(format!(
                            "acyclic store witness p{} UniqueOwnedDisjoint rejects non-unique receiver v{rx}",
                            proof.id
                        ));
                    }
                };
                self.verify_may_not_alias(
                    proof.id,
                    rx,
                    receiver,
                    value,
                    rx_alloc,
                    site_block,
                    site_index,
                    false,
                    erased_i64_payload,
                    *non_alias,
                )?;
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_may_not_alias(
        &self,
        proof_id: LowProofId,
        rx_id: LowValueId,
        receiver: &LowOperand,
        value: &LowOperand,
        rx_alloc: Option<LowProofDefinition>,
        site_block: BlockId,
        site_index: usize,
        is_self_fill: bool,
        erased_i64_payload: bool,
        reason: MayNotAliasReason,
    ) -> Result<(), String> {
        if self.may_copy_alias(receiver, value) {
            return self.fail(format!(
                "acyclic store witness p{proof_id} rejects self-store or Copy-aliased value"
            ));
        }
        match reason {
            MayNotAliasReason::NullOrDisjointTypes => {
                if self.is_null_operand(value)
                    || matches!(
                        value.kind,
                        LowOperandKind::ConstFloat(_) | LowOperandKind::ConstBool(_)
                    )
                {
                    return Ok(());
                }
                if erased_i64_payload
                    || self.is_open_scc_type(receiver)
                    || self.is_open_scc_type(value)
                {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} NullOrDisjointTypes rejects open/dynamic container, List(Any), or erased-i64 operand"
                    ));
                }
                let disjoint = match (self.source_ty(receiver), self.source_ty(value)) {
                    (Some(r_ty), Some(v_ty)) => {
                        concrete_types_disjoint(r_ty, v_ty, &self.function.type_layouts)
                    }
                    _ => false,
                };
                if !disjoint {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} NullOrDisjointTypes operands do not have disjoint concrete nominal types"
                    ));
                }
                Ok(())
            }
            MayNotAliasReason::ReceiverFreshAfterValue => {
                let Some(alloc) = rx_alloc else {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} ReceiverFreshAfterValue requires a local fresh receiver allocation"
                    ));
                };
                let unescaped = is_self_fill
                    || self.value_unescaped_between(
                        rx_id,
                        Some((alloc.block, alloc.instruction)),
                        site_block,
                        site_index,
                        true,
                    );
                if !unescaped
                    || !self.operand_defined_strictly_before(value, alloc.block, alloc.instruction)
                {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} ReceiverFreshAfterValue failed ordering or freshness check"
                    ));
                }
                Ok(())
            }
            MayNotAliasReason::ValueFreshAfterReceiver => {
                let LowOperandKind::Value(vx_raw) = value.kind else {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} ValueFreshAfterReceiver requires an SSA value"
                    ));
                };
                let vx = self.strip_copy_aliases(vx_raw);
                let LowValueDefinition::Instruction { block, index } = self.value(vx)?.definition
                else {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} ValueFreshAfterReceiver value v{vx} is not defined by an allocation instruction"
                    ));
                };
                let Some(def_inst) = self
                    .function
                    .blocks
                    .get(block as usize)
                    .and_then(|blk| blk.instructions.get(index))
                else {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} ValueFreshAfterReceiver definition is out of bounds"
                    ));
                };
                if !is_fresh_alloc_instruction(def_inst)
                    || !self.strictly_dominates(block, index, site_block, site_index)
                    || !self.value_unescaped_between(
                        vx,
                        Some((block, index)),
                        site_block,
                        site_index,
                        false,
                    )
                    || !self.operand_defined_strictly_before(receiver, block, index)
                {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} ValueFreshAfterReceiver failed ordering or freshness check"
                    ));
                }
                Ok(())
            }
            MayNotAliasReason::UniqueReceiverDistinctOwner => {
                let LowOperandKind::Value(vx_raw) = value.kind else {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} UniqueReceiverDistinctOwner requires a distinct owning SSA value"
                    ));
                };
                let vx = self.strip_copy_aliases(vx_raw);
                // Full `Consumed` liveness enforcement lands with 3B R8; in 3A require a
                // statically owning (+1) non-Copy, non-Immortal, non-Borrowed, non-ZeroInit definition.
                let is_distinct_owner = match self.value(vx)?.definition {
                    LowValueDefinition::Parameter { index } => matches!(
                        self.function.signature.param_ownership.get(index).copied(),
                        Some(ParamOwnership::Move | ParamOwnership::MoveUnique)
                    ),
                    LowValueDefinition::Instruction { block, index } => self
                        .function
                        .blocks
                        .get(block as usize)
                        .and_then(|blk| blk.instructions.get(index))
                        .is_some_and(|def_inst| {
                            is_fresh_alloc_instruction(def_inst)
                                || matches!(
                                    &def_inst.op,
                                    LowOp::Call { callee, abi, .. }
                                        if !matches!(
                                            callee,
                                            LowCallee::Runtime(name) if is_borrowed_runtime_getter(name)
                                        ) && matches!(
                                            abi.return_ownership,
                                            ReturnOwnership::Owned | ReturnOwnership::Fresh
                                        )
                                )
                        }),
                    LowValueDefinition::ZeroInit | LowValueDefinition::BlockParam { .. } => false,
                };
                if !is_distinct_owner || !self.value_not_consumed_at(vx, site_block, site_index) {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} UniqueReceiverDistinctOwner rejects non-owning or consumed value v{vx}"
                    ));
                }
                Ok(())
            }
        }
    }

    fn operand_scc(&self, sccs: &TypeSccGraph, operand: &LowOperand) -> (SccId, bool) {
        if let Some(src) = self.source_ty(operand) {
            return sccs.scc_of_type(src);
        }
        match operand.ty {
            LowType::I1
            | LowType::F64
            | LowType::Unit
            | LowType::Pointer(
                LowPointerKind::String
                    | LowPointerKind::Vector
                    | LowPointerKind::Tensor
                    | LowPointerKind::Weak
                    | LowPointerKind::Exception,
            ) => sccs.scc_of_type(&TyKind::Int64),
            _ => (SCC_ID_UNIVERSAL, true),
        }
    }

    fn verify_diff_scc_slot_compatibility(
        &self,
        proof_id: LowProofId,
        instruction: &LowInstruction,
        receiver: &LowOperand,
        value: &LowOperand,
        is_null_value: bool,
    ) -> Result<(), String> {
        match &instruction.op {
            LowOp::Call {
                callee: LowCallee::Runtime(name),
                args,
                ..
            } if name == "talqor_intrinsic_obj_store_ptr" && args.len() > 3 => {
                let rx_ty = self.source_ty(receiver).map(TyKind::non_null);
                let Some(TyKind::Class(rx_name)) = rx_ty else {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc requires closed heap class receiver for talqor_intrinsic_obj_store_ptr, got {rx_ty:?}"
                    ));
                };
                let Some(layout) = self.function.type_layouts.get(rx_name) else {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc receiver class '{rx_name}' missing from type_layouts"
                    ));
                };
                if layout.is_structure
                    || (layout.flags & crate::runtime::META_HAS_DYNAMIC_TAGS) != 0
                {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc requires closed non-struct heap class receiver, got '{rx_name}'"
                    ));
                }
                let Some(byte_offset) = self.resolve_const_int(&args[1]) else {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc requires compile-time constant byte_offset for talqor_intrinsic_obj_store_ptr"
                    ));
                };
                if byte_offset < 0 {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc rejects negative byte_offset {byte_offset} for talqor_intrinsic_obj_store_ptr"
                    ));
                }
                let mut active = HashSet::from([rx_name.as_str()]);
                let Some(resolved_field) = resolve_strong_field_at_byte_offset(
                    layout,
                    byte_offset,
                    &self.function.type_layouts,
                    &mut active,
                ) else {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc target byte_offset {byte_offset} in class '{rx_name}' does not resolve to a strong typed ArcPtr field slot"
                    ));
                };
                let val_ty = self.source_ty(value);
                if !is_assignable_closed_world(
                    val_ty,
                    is_null_value,
                    &resolved_field.ty,
                    &self.function.type_layouts,
                ) {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc slot type incompatibility (T_val <: T_slot): value type {val_ty:?} (null={is_null_value}) is not assignable to field '{rx_name}.{}' slot type {:?}",
                        resolved_field.name, resolved_field.ty
                    ));
                }
                Ok(())
            }
            LowOp::Call {
                callee: LowCallee::Runtime(name),
                args,
                ..
            } if name == "talqor_intrinsic_obj_store_any" && args.len() > 3 => {
                // Closed tagged-union `EnumPayload` variant construction is the ONLY
                // `talqor_intrinsic_obj_store_any` site permitted under `DiffScc`;
                // open `DynamicAny` class fields and arbitrary untyped stores fail closed.
                let rx_ty = self.source_ty(receiver).map(TyKind::non_null);
                let Some(TyKind::Enum(rx_name)) = rx_ty else {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc rejects untyped or open/dynamic store site '{name}' on non-enum receiver {rx_ty:?}"
                    ));
                };
                let Some(layout) = self.function.type_layouts.get(rx_name) else {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc receiver enum '{rx_name}' missing from type_layouts"
                    ));
                };
                if !layout.is_enum()
                    || layout.is_structure
                    || (layout.flags & crate::runtime::META_HAS_DYNAMIC_TAGS) != 0
                {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc rejects untyped or open/dynamic store site '{name}' on enum '{rx_name}'"
                    ));
                }
                let Some(byte_offset) = self.resolve_const_int(&args[1]) else {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc requires compile-time constant byte_offset for {name}"
                    ));
                };
                if byte_offset < 0 {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc rejects negative byte_offset {byte_offset} for {name}"
                    ));
                }
                let Some(field) = layout
                    .fields
                    .iter()
                    .find(|f| f.byte_offset == byte_offset)
                else {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc target byte_offset {byte_offset} in enum '{rx_name}' does not match any payload slot"
                    ));
                };
                let MirFieldStorageKind::EnumPayload { payload_tys } = &field.storage else {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc rejects untyped or open/dynamic store site '{name}' targeting non-EnumPayload field '{rx_name}.{}'",
                        field.name
                    ));
                };
                if !payload_tys
                    .iter()
                    .all(|pty| is_closed_non_void_ty(pty, &self.function.type_layouts))
                {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc rejects open/dynamic EnumPayload union {:?} on '{rx_name}.{}'",
                        payload_tys, field.name
                    ));
                }
                let val_ty = self.source_ty(value);
                let matches_closed_variant = payload_tys.iter().any(|pty| {
                    is_assignable_closed_world(
                        val_ty,
                        is_null_value,
                        pty,
                        &self.function.type_layouts,
                    )
                });
                if !matches_closed_variant {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc slot type incompatibility (T_val <: T_slot): value type {val_ty:?} (null={is_null_value}) is not assignable to any closed variant payload type {:?} of enum field '{rx_name}.{}'",
                        payload_tys, field.name
                    ));
                }
                Ok(())
            }
            LowOp::Call {
                callee: LowCallee::Runtime(name),
                ..
            } if matches!(
                name.as_str(),
                "talqor_intrinsic_typed_list_store_ptr"
                    | "talqor_typed_list_push_ptr"
                    | "talqor_typed_list_fill_i64"
            ) =>
            {
                let rx_ty = self.source_ty(receiver).map(TyKind::non_null);
                let Some(TyKind::List(elem_ty)) = rx_ty else {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc requires closed typed list receiver for {name}, got {rx_ty:?}"
                    ));
                };
                let val_ty = self.source_ty(value);
                if !is_assignable_closed_world(
                    val_ty,
                    is_null_value,
                    elem_ty,
                    &self.function.type_layouts,
                ) {
                    return self.fail(format!(
                        "acyclic store witness p{proof_id} DiffScc slot type incompatibility (T_val <: T_slot): value type {val_ty:?} (null={is_null_value}) is not assignable to list element slot type {elem_ty:?} in {name}"
                    ));
                }
                Ok(())
            }
            LowOp::Call {
                callee: LowCallee::Runtime(name),
                ..
            } => self.fail(format!(
                "acyclic store witness p{proof_id} DiffScc rejects untyped or open/dynamic store site '{name}'"
            )),
            _ => self.fail(format!(
                "acyclic store witness p{proof_id} DiffScc rejects untyped or open/dynamic store site"
            )),
        }
    }

    fn verify_ind_var_bounds(&self, proof: &LowProof) -> Result<(), String> {
        let LowProofKind::IndVarBounds {
            container,
            index,
            iv,
            offset,
            init_const_min,
            step,
            loop_header,
            guarded_block,
            condition,
            upper_bound,
            upper_inclusive,
            upper_source,
        } = &proof.kind
        else {
            unreachable!();
        };
        if *step <= 0 {
            return self.fail(format!(
                "IndVarBounds proof p{} requires step > 0, got {step}",
                proof.id
            ));
        }
        let header_block = self
            .function
            .blocks
            .get(*loop_header as usize)
            .ok_or_else(|| {
                Self::error(
                    self.function,
                    format!("IndVarBounds proof p{} references missing loop header b{loop_header}", proof.id),
                )
            })?;
        if proof.definition.block != *loop_header
            || proof.definition.instruction != header_block.instructions.len()
        {
            return self.fail(format!(
                "IndVarBounds proof p{} must be defined at loop header b{loop_header} terminator",
                proof.id
            ));
        }
        let unique_pred = (*guarded_block as usize) < self.predecessors.len()
            && self.predecessors[*guarded_block as usize].len() == 1;
        if !unique_pred
            || !matches!(
                &header_block.terminator,
                LowTerminator::Branch {
                    cond,
                    then_block,
                    else_block,
                } if operand_exact_eq(cond, condition)
                    && then_block == guarded_block
                    && then_block != else_block
            )
            || condition.ty != LowType::I1
            || upper_bound.ty != LowType::I64
            || index.ty != LowType::I64
        {
            return self.fail(format!(
                "IndVarBounds proof p{} does not match a unique-predecessor true header edge",
                proof.id
            ));
        }
        let term_site = UseSite::Terminator(*loop_header);
        self.verify_operand(condition, term_site)?;
        self.verify_operand(upper_bound, term_site)?;
        self.verify_operand(container, term_site)?;

        let iv_val = self.value(*iv)?;
        if iv_val.ty != LowType::I64
            || iv_val.definition != (LowValueDefinition::BlockParam { block: *loop_header })
        {
            return self.fail(format!(
                "IndVarBounds proof p{} iv v{iv} is not an i64 block param of b{loop_header}",
                proof.id
            ));
        }
        let iv_param = header_block
            .params
            .iter()
            .find(|p| p.value == *iv)
            .ok_or_else(|| {
                Self::error(
                    self.function,
                    format!("IndVarBounds proof p{} missing iv param v{iv}", proof.id),
                )
            })?;
        let mut saw_entry = false;
        let mut saw_backedge = false;
        let mut backedges = Vec::new();
        for (pred, inc_op) in &iv_param.incoming {
            if self.dominators[*pred as usize].contains(loop_header) {
                saw_backedge = true;
                backedges.push(*pred);
                let LowOperandKind::Value(inc_id) = inc_op.kind else {
                    return self.fail(format!(
                        "IndVarBounds proof p{} backedge iv input is not iv + step",
                        proof.id
                    ));
                };
                if !self.value_is_iv_plus_const(inc_id, *iv, *step) {
                    return self.fail(format!(
                        "IndVarBounds proof p{} backedge iv input does not equal v{iv} + {step}",
                        proof.id
                    ));
                }
            } else {
                saw_entry = true;
                if let LowOperandKind::Value(id) = inc_op.kind {
                    let _ = self.value(id)?;
                }
                let init_val = self.resolve_const_int(inc_op);
                if init_val.is_none_or(|c| c < *init_const_min) {
                    return self.fail(format!(
                        "IndVarBounds proof p{} entry iv input is below init_const_min {init_const_min}",
                        proof.id
                    ));
                }
            }
        }
        if !saw_entry || !saw_backedge {
            return self.fail(format!(
                "IndVarBounds proof p{} header b{loop_header} requires entry and backedge iv inputs",
                proof.id
            ));
        }
        if (*init_const_min as i128) + (*offset as i128) < 0 {
            return self.fail(format!(
                "IndVarBounds proof p{} lower bound init_const_min + offset < 0",
                proof.id
            ));
        }

        let expected_cmp = if *upper_inclusive {
            BinaryOp::Le
        } else {
            BinaryOp::Lt
        };
        let cond_ok = match condition.kind {
            LowOperandKind::Value(cid) => self.inst_defining_stripped(cid).is_some_and(|inst| {
                matches!(
                    &inst.op,
                    LowOp::Binary { op, left, right }
                        if *op == expected_cmp
                            && self.operand_is_alias_of(left, *iv)
                            && operand_exact_eq(right, upper_bound)
                )
            }),
            _ => false,
        };
        if !cond_ok {
            return self.fail(format!(
                "IndVarBounds proof p{} branch condition does not compare iv against upper_bound",
                proof.id
            ));
        }

        let idx_ok = match index.kind {
            LowOperandKind::Value(idx_id) => {
                if *offset == 0 {
                    self.strip_copy_aliases(idx_id) == *iv
                } else {
                    self.value_is_iv_plus_const(idx_id, *iv, *offset)
                }
            }
            _ => false,
        };
        if !idx_ok {
            return self.fail(format!(
                "IndVarBounds proof p{} index does not equal v{iv} + {offset}",
                proof.id
            ));
        }

        let LowOperandKind::Value(container_id) = container.kind else {
            return self.fail(format!(
                "IndVarBounds proof p{} container must be an SSA value",
                proof.id
            ));
        };
        let container_root = self.strip_copy_aliases(container_id);
        let source_def = match upper_source {
            BoundsUpperSource::ContainerLen(def) => {
                if !self.dominators[*loop_header as usize].contains(&def.block) {
                    return self.fail(format!(
                        "IndVarBounds proof p{} ContainerLen does not dominate header",
                        proof.id
                    ));
                }
                let len_inst = self
                    .function
                    .blocks
                    .get(def.block as usize)
                    .and_then(|b| b.instructions.get(def.instruction))
                    .ok_or_else(|| {
                        Self::error(self.function, format!("IndVarBounds proof p{} missing ContainerLen", proof.id))
                    })?;
                if !self.is_matching_len_load(len_inst, container_root, container.ty)
                    || !self.operand_is_alias_of(upper_bound, len_inst.result)
                {
                    return self.fail(format!(
                        "IndVarBounds proof p{} upper_bound does not match ContainerLen",
                        proof.id
                    ));
                }
                let ok_bounds = if *upper_inclusive {
                    (*offset as i128) < 0 && (*step as i128) <= 0
                } else {
                    (*offset as i128) <= 0 && (*step as i128) <= 1
                };
                if !ok_bounds {
                    return self.fail(format!(
                        "IndVarBounds proof p{} failed i128 upper/step overflow check",
                        proof.id
                    ));
                }
                *def
            }
            BoundsUpperSource::ContainerLenMinus {
                len_def,
                offset: sub_off,
            } => {
                if *sub_off < 0 || !self.dominators[*loop_header as usize].contains(&len_def.block)
                {
                    return self.fail(format!(
                        "IndVarBounds proof p{} ContainerLenMinus requires offset >= 0 and dominating len",
                        proof.id
                    ));
                }
                let len_inst = self
                    .function
                    .blocks
                    .get(len_def.block as usize)
                    .and_then(|b| b.instructions.get(len_def.instruction))
                    .ok_or_else(|| {
                        Self::error(self.function, format!("IndVarBounds proof p{} missing ContainerLenMinus", proof.id))
                    })?;
                if !self.is_matching_len_load(len_inst, container_root, container.ty) {
                    return self.fail(format!(
                        "IndVarBounds proof p{} ContainerLenMinus does not load matching container len",
                        proof.id
                    ));
                }
                let ub_ok = match upper_bound.kind {
                    LowOperandKind::Value(uid) => self.inst_defining_stripped(uid).is_some_and(|inst| {
                        match &inst.op {
                            LowOp::Binary {
                                op: BinaryOp::Sub,
                                left,
                                right,
                            } => {
                                self.operand_is_alias_of(left, len_inst.result)
                                    && self.resolve_const_int(right) == Some(*sub_off)
                            }
                            LowOp::Binary {
                                op: BinaryOp::Add,
                                left,
                                right,
                            } => {
                                let neg = sub_off.checked_neg();
                                neg.is_some_and(|nk| {
                                    (self.operand_is_alias_of(left, len_inst.result)
                                        && self.resolve_const_int(right) == Some(nk))
                                        || (self.operand_is_alias_of(right, len_inst.result)
                                            && self.resolve_const_int(left) == Some(nk))
                                })
                            }
                            _ => false,
                        }
                    }),
                    _ => false,
                };
                if !ub_ok {
                    return self.fail(format!(
                        "IndVarBounds proof p{} upper_bound does not equal len - {sub_off}",
                        proof.id
                    ));
                }
                let sub = *sub_off as i128;
                let ok_bounds = if *upper_inclusive {
                    (*offset as i128) < sub && (*step as i128) <= sub
                } else {
                    (*offset as i128) <= sub && (*step as i128) <= sub + 1
                };
                if !ok_bounds {
                    return self.fail(format!(
                        "IndVarBounds proof p{} failed ContainerLenMinus i128 overflow check",
                        proof.id
                    ));
                }
                *len_def
            }
            BoundsUpperSource::ConstAllocLen {
                alloc_def,
                alloc_len,
            } => {
                if *alloc_len < 0
                    || !self.dominators[*loop_header as usize].contains(&alloc_def.block)
                {
                    return self.fail(format!(
                        "IndVarBounds proof p{} ConstAllocLen requires alloc_len >= 0 and dominating fill",
                        proof.id
                    ));
                }
                let alloc_inst = self
                    .function
                    .blocks
                    .get(alloc_def.block as usize)
                    .and_then(|b| b.instructions.get(alloc_def.instruction))
                    .ok_or_else(|| {
                        Self::error(self.function, format!("IndVarBounds proof p{} missing ConstAllocLen", proof.id))
                    })?;
                let fill_count = match &alloc_inst.op {
                    LowOp::Call {
                        callee: LowCallee::Runtime(name),
                        args,
                        ..
                    } => match name.as_str() {
                        "talqor_typed_list_fill_f64" => {
                            args.get(1).and_then(|o| self.resolve_const_int(o))
                        }
                        "talqor_typed_list_fill_i64" | "talqor_list_fill_dynamic" => {
                            args.get(2).and_then(|o| self.resolve_const_int(o))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                if self.strip_copy_aliases(alloc_inst.result) != container_root
                    || fill_count != Some(*alloc_len)
                {
                    return self.fail(format!(
                        "IndVarBounds proof p{} ConstAllocLen must be a fill constructor matching container and alloc_len",
                        proof.id
                    ));
                }
                let Some(u) = self.resolve_const_int(upper_bound) else {
                    return self.fail(format!(
                        "IndVarBounds proof p{} ConstAllocLen requires constant upper_bound",
                        proof.id
                    ));
                };
                if u < 0 {
                    return self.fail(format!(
                        "IndVarBounds proof p{} ConstAllocLen upper_bound {u} must be >= 0",
                        proof.id
                    ));
                }
                let iv_max = if *upper_inclusive {
                    u as i128
                } else {
                    (u as i128) - 1
                };
                if iv_max + (*offset as i128) >= (*alloc_len as i128)
                    || iv_max + (*step as i128) > i64::MAX as i128
                {
                    return self.fail(format!(
                        "IndVarBounds proof p{} ConstAllocLen failed i128 upper/step overflow check",
                        proof.id
                    ));
                }
                *alloc_def
            }
        };

        // Ensure zero container length mutations from `source_def` to `loop_header` and inside the loop.
        drop(backedges);
        let loop_body = self.natural_loop_body(*loop_header);
        for &b in &loop_body {
            let start = if b == source_def.block {
                source_def.instruction + 1
            } else {
                0
            };
            if self.function.blocks[b as usize].instructions[start..]
                .iter()
                .any(|inst| low_op_may_mutate_length(&inst.op))
            {
                return self.fail(format!(
                    "IndVarBounds proof p{} invalidated by possible length mutation in loop block b{b}",
                    proof.id
                ));
            }
        }
        if source_def.block != *loop_header {
            let mut back = HashSet::new();
            let mut bq = VecDeque::new();
            for &p in &self.predecessors[*loop_header as usize] {
                if !loop_body.contains(&p) && back.insert(p) {
                    bq.push_back(p);
                }
            }
            while let Some(cur) = bq.pop_front() {
                if cur == source_def.block {
                    continue;
                }
                for &p in &self.predecessors[cur as usize] {
                    if back.insert(p) {
                        bq.push_back(p);
                    }
                }
            }
            for &b in &back {
                let start = if b == source_def.block {
                    source_def.instruction + 1
                } else {
                    0
                };
                if self.function.blocks[b as usize].instructions[start..]
                    .iter()
                    .any(|inst| low_op_may_mutate_length(&inst.op))
                {
                    return self.fail(format!(
                        "IndVarBounds proof p{} invalidated by possible length mutation before header in b{b}",
                        proof.id
                    ));
                }
            }
        }
        Ok(())
    }

    fn natural_loop_body(&self, header: BlockId) -> HashSet<BlockId> {
        let mut body = HashSet::from([header]);
        let mut queue = VecDeque::new();
        for &pred in &self.predecessors[header as usize] {
            if self.dominators[pred as usize].contains(&header) && body.insert(pred) {
                queue.push_back(pred);
            }
        }
        while let Some(cur) = queue.pop_front() {
            for &pred in &self.predecessors[cur as usize] {
                if body.insert(pred) {
                    queue.push_back(pred);
                }
            }
        }
        body
    }

    fn no_length_mutation_from_guarded(&self, guarded_block: BlockId, site: UseSite) -> bool {
        let end_block = site.block();
        let end_idx = match site {
            UseSite::Instruction(_, i) => i,
            UseSite::Terminator(_) => self.function.blocks[end_block as usize].instructions.len(),
        };
        let mut backward = HashSet::new();
        let mut bq = VecDeque::new();
        if end_block != guarded_block {
            for &pred in &self.predecessors[end_block as usize] {
                if backward.insert(pred) {
                    bq.push_back(pred);
                }
            }
            while let Some(cur) = bq.pop_front() {
                if cur == guarded_block {
                    continue;
                }
                for &pred in &self.predecessors[cur as usize] {
                    if backward.insert(pred) {
                        bq.push_back(pred);
                    }
                }
            }
        }
        let eb_loops = backward.contains(&end_block);
        let end_insts = &self.function.blocks[end_block as usize].instructions;
        let end_limit = if eb_loops { end_insts.len() } else { end_idx };
        if end_insts[..end_limit]
            .iter()
            .any(|inst| low_op_may_mutate_length(&inst.op))
        {
            return false;
        }
        for b in backward {
            if b == end_block {
                continue;
            }
            if self.function.blocks[b as usize]
                .instructions
                .iter()
                .any(|inst| low_op_may_mutate_length(&inst.op))
            {
                return false;
            }
        }
        true
    }

    fn operand_is_alias_of(&self, operand: &LowOperand, target: LowValueId) -> bool {
        matches!(
            operand.kind,
            LowOperandKind::Value(id)
                if self.strip_copy_aliases(id) == self.strip_copy_aliases(target)
        )
    }

    fn inst_defining_stripped(&self, id: LowValueId) -> Option<&LowInstruction> {
        let root = self.strip_copy_aliases(id);
        let LowValueDefinition::Instruction { block, index } =
            self.function.values.get(root as usize)?.definition
        else {
            return None;
        };
        self.function
            .blocks
            .get(block as usize)?
            .instructions
            .get(index)
    }

    fn resolve_const_int(&self, operand: &LowOperand) -> Option<i64> {
        match operand.kind {
            LowOperandKind::ConstInt(value) => Some(value),
            LowOperandKind::Value(id) => {
                let root = self.strip_copy_aliases(id);
                let val = self.function.values.get(root as usize)?;
                match val.definition {
                    LowValueDefinition::ZeroInit if val.ty == LowType::I64 => Some(0),
                    LowValueDefinition::Instruction { block, index } => {
                        let inst = self
                            .function
                            .blocks
                            .get(block as usize)?
                            .instructions
                            .get(index)?;
                        match &inst.op {
                            LowOp::Copy(LowOperand {
                                kind: LowOperandKind::ConstInt(value),
                                ..
                            }) => Some(*value),
                            _ => None,
                        }
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn value_is_iv_plus_const(&self, id: LowValueId, iv: LowValueId, delta: i64) -> bool {
        let Some(inst) = self.inst_defining_stripped(id) else {
            return false;
        };
        match &inst.op {
            LowOp::Binary {
                op: BinaryOp::Add,
                left,
                right,
            } => {
                (self.operand_is_alias_of(left, iv) && self.resolve_const_int(right) == Some(delta))
                    || (self.operand_is_alias_of(right, iv)
                        && self.resolve_const_int(left) == Some(delta))
            }
            LowOp::Binary {
                op: BinaryOp::Sub,
                left,
                right,
            } => {
                self.operand_is_alias_of(left, iv)
                    && self
                        .resolve_const_int(right)
                        .and_then(|k| (k as i128).checked_neg())
                        == Some(delta as i128)
            }
            _ => false,
        }
    }

    fn is_matching_len_load(
        &self,
        inst: &LowInstruction,
        container_root: LowValueId,
        container_ty: LowType,
    ) -> bool {
        let LowOp::Call {
            callee: LowCallee::Runtime(name),
            args,
            ..
        } = &inst.op
        else {
            return false;
        };
        let is_list_len = matches!(
            name.as_str(),
            "talqor_intrinsic_list_len_known" | "talqor_list_len"
        );
        let is_vec_len = matches!(
            name.as_str(),
            "talqor_intrinsic_vector_len_known" | "talqor_vec_len"
        );
        let kind_ok = match container_ty {
            LowType::Pointer(LowPointerKind::List) => is_list_len,
            LowType::Pointer(LowPointerKind::Vector) => is_vec_len,
            LowType::I64 => is_list_len || is_vec_len,
            _ => false,
        };
        kind_ok
            && args
                .first()
                .is_some_and(|arg| self.operand_is_alias_of(arg, container_root))
    }

    fn has_any_move_call(&self) -> bool {
        self.function.blocks.iter().any(|block| {
            block.instructions.iter().any(|inst| {
                self.store_move_consumed_operand(inst).is_some()
                    || matches!(
                        &inst.op,
                        LowOp::Call { abi, .. }
                            if abi
                                .param_ownership
                                .iter()
                                .any(|o| matches!(o, ParamOwnership::Move | ParamOwnership::MoveUnique))
                    )
            })
        })
    }

    fn has_any_borrowed_return(&self) -> bool {
        if matches!(
            self.function.signature.return_ownership,
            ReturnOwnership::Borrowed { .. }
        ) {
            return true;
        }
        self.function.blocks.iter().any(|block| {
            block.instructions.iter().any(|inst| {
                self.is_unretained_slot_borrow_inst(inst)
                    || matches!(
                        &inst.op,
                        LowOp::Call { callee, abi, .. }
                            if matches!(abi.return_ownership, ReturnOwnership::Borrowed { .. })
                                || matches!(
                                    callee,
                                    LowCallee::Runtime(name) if is_borrowed_runtime_getter(name)
                                )
                    )
            })
        })
    }

    fn is_unretained_slot_borrow_inst(&self, inst: &LowInstruction) -> bool {
        matches!(
            &inst.op,
            LowOp::Call {
                callee: LowCallee::Runtime(name),
                ..
            } if matches!(
                name.as_str(),
                "talqor_intrinsic_mem_load_i64" | "talqor_intrinsic_typed_list_load_i64"
            )
        ) && self.is_linear_tracked_root(inst.result)
    }

    fn store_move_consumed_operand(&self, inst: &LowInstruction) -> Option<LowValueId> {
        let LowOp::Call {
            callee: LowCallee::Runtime(name),
            args,
            ..
        } = &inst.op
        else {
            return None;
        };
        let (val_idx, flags_idx, tag_idx) = match name.as_str() {
            "talqor_intrinsic_obj_store_ptr" | "talqor_intrinsic_typed_list_store_ptr" => {
                (3usize, 4usize, Some(2usize))
            }
            "talqor_intrinsic_obj_store_any" => (2usize, 4usize, Some(3usize)),
            "talqor_typed_list_push_ptr" => (2usize, 3usize, Some(1usize)),
            _ => return None,
        };
        let flags = args
            .get(flags_idx)
            .and_then(|op| self.resolve_const_int(op))?;
        if (flags & crate::runtime::ARC_STORE_FLAG_RETAIN_NEW) != 0 {
            return None;
        }
        if let Some(ti) = tag_idx {
            if let Some(tag) = args.get(ti).and_then(|op| self.resolve_const_int(op)) {
                if !crate::runtime::is_arc_tag(tag) {
                    return None;
                }
            }
        }
        match args.get(val_idx).map(|op| &op.kind) {
            Some(LowOperandKind::Value(id)) => Some(*id),
            _ => None,
        }
    }

    fn values_may_alias_for_r8c(&self, a: LowValueId, b: LowValueId) -> bool {
        let ra = self.strip_copy_aliases(a);
        let rb = self.strip_copy_aliases(b);
        if ra == rb {
            return true;
        }
        let a_stack = self
            .function
            .values
            .get(ra as usize)
            .is_some_and(|v| v.ty == LowType::Pointer(LowPointerKind::StructSlot));
        let b_stack = self
            .function
            .values
            .get(rb as usize)
            .is_some_and(|v| v.ty == LowType::Pointer(LowPointerKind::StructSlot));
        if a_stack != b_stack {
            return false;
        }
        let ta = self
            .function
            .source_value_types
            .get(ra as usize)
            .map(TyKind::non_null);
        let tb = self
            .function
            .source_value_types
            .get(rb as usize)
            .map(TyKind::non_null);
        match (ta, tb) {
            (Some(TyKind::Class(ca)), Some(TyKind::Class(cb))) => {
                classes_may_overlap(ca, cb, &self.function.type_layouts)
            }
            (Some(TyKind::Enum(ea)), Some(TyKind::Enum(eb))) => ea == eb,
            (Some(TyKind::Class(_)), Some(TyKind::Enum(_)))
            | (Some(TyKind::Enum(_)), Some(TyKind::Class(_)))
            | (Some(TyKind::Class(_)), Some(TyKind::List(_)))
            | (Some(TyKind::List(_)), Some(TyKind::Class(_)))
            | (Some(TyKind::Class(_)), Some(TyKind::Task))
            | (Some(TyKind::Task), Some(TyKind::Class(_))) => false,
            _ => true,
        }
    }

    fn sever_aliasing_slot_borrows(
        &self,
        inst: &LowInstruction,
        state: &mut HashMap<LowValueId, LinState>,
    ) {
        enum WriteKind<'w> {
            ObjField {
                recv: Option<LowValueId>,
                byte_offset: Option<i64>,
                skip_release_old: bool,
            },
            ListSlot {
                list: Option<LowValueId>,
                index_op: Option<&'w LowOperand>,
                skip_release_old: bool,
            },
            TaskSlot {
                task: Option<LowValueId>,
            },
            MutatingCall {
                args: &'w [LowOperand],
                abi: &'w CallAbi,
                unknown_callee: bool,
            },
        }

        let same_index_operand = |a: Option<&LowOperand>, b: Option<&LowOperand>| -> bool {
            match (a.map(|x| &x.kind), b.map(|x| &x.kind)) {
                (Some(LowOperandKind::ConstInt(x)), Some(LowOperandKind::ConstInt(y))) => x == y,
                (Some(LowOperandKind::Value(x)), Some(LowOperandKind::Value(y))) => {
                    self.strip_copy_aliases(*x) == self.strip_copy_aliases(*y)
                }
                _ => false,
            }
        };

        let arg_may_mutate = |call_abi: &CallAbi, idx: usize| -> bool {
            match call_abi.argument_access.get(idx) {
                Some(ArgumentAccess::None | ArgumentAccess::Read) => false,
                Some(ArgumentAccess::Capture) => match call_abi.return_ownership {
                    ReturnOwnership::Borrowed {
                        param_index: Some(k),
                    } => idx != k,
                    ReturnOwnership::Borrowed { param_index: None } => {
                        call_abi.param_ownership.get(idx) != Some(&ParamOwnership::Borrowed)
                    }
                    _ => true,
                },
                Some(ArgumentAccess::Write | ArgumentAccess::ReadWrite) | None => true,
            }
        };

        let write_kind = match &inst.op {
            LowOp::Call { callee, args, abi } => match callee {
                LowCallee::Runtime(name) => match name.as_str() {
                    "talqor_intrinsic_obj_store_ptr" | "talqor_intrinsic_obj_store_any" => {
                        let recv = match args.first().map(|a| &a.kind) {
                            Some(LowOperandKind::Value(id)) => Some(*id),
                            _ => None,
                        };
                        let byte_offset = args.get(1).and_then(|op| self.resolve_const_int(op));
                        let skip_release_old = args
                            .get(4)
                            .and_then(|op| self.resolve_const_int(op))
                            .is_some_and(|f| {
                                (f & crate::runtime::ARC_STORE_FLAG_SKIP_RELEASE_OLD) != 0
                            });
                        Some(WriteKind::ObjField {
                            recv,
                            byte_offset,
                            skip_release_old,
                        })
                    }
                    "talqor_intrinsic_mem_store_i64" => {
                        let recv = match args.first().map(|a| &a.kind) {
                            Some(LowOperandKind::Value(id)) => Some(*id),
                            _ => None,
                        };
                        let byte_offset = args.get(1).and_then(|op| self.resolve_const_int(op));
                        Some(WriteKind::ObjField {
                            recv,
                            byte_offset,
                            skip_release_old: false,
                        })
                    }
                    "talqor_obj_set" => {
                        let recv = match args.first().map(|a| &a.kind) {
                            Some(LowOperandKind::Value(id)) => Some(*id),
                            _ => None,
                        };
                        let byte_offset = args
                            .get(1)
                            .and_then(|op| self.resolve_const_int(op))
                            .and_then(|slot| {
                                (crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64)
                                    .checked_add(slot.checked_mul(8)?)
                            });
                        Some(WriteKind::ObjField {
                            recv,
                            byte_offset,
                            skip_release_old: false,
                        })
                    }
                    "talqor_intrinsic_typed_list_store_ptr" => {
                        let list = match args.first().map(|a| &a.kind) {
                            Some(LowOperandKind::Value(id)) => Some(*id),
                            _ => None,
                        };
                        let skip_release_old = args
                            .get(4)
                            .and_then(|op| self.resolve_const_int(op))
                            .is_some_and(|f| {
                                (f & crate::runtime::ARC_STORE_FLAG_SKIP_RELEASE_OLD) != 0
                            });
                        Some(WriteKind::ListSlot {
                            list,
                            index_op: args.get(1),
                            skip_release_old,
                        })
                    }
                    "talqor_intrinsic_typed_list_store_i64"
                    | "talqor_list_set"
                    | "talqor_list_pop"
                    | "talqor_list_clear" => {
                        let list = match args.first().map(|a| &a.kind) {
                            Some(LowOperandKind::Value(id)) => Some(*id),
                            _ => None,
                        };
                        Some(WriteKind::ListSlot {
                            list,
                            index_op: args.get(1),
                            skip_release_old: false,
                        })
                    }
                    "talqor_task_set_local_ptr" | "talqor_task_set_awaiting" => {
                        let task = match args.first().map(|a| &a.kind) {
                            Some(LowOperandKind::Value(id)) => Some(*id),
                            _ => None,
                        };
                        Some(WriteKind::TaskSlot { task })
                    }
                    _ if abi.convention == CallConvention::C
                        || !name.starts_with("talqor_") =>
                    {
                        Some(WriteKind::MutatingCall {
                            args,
                            abi,
                            unknown_callee: true,
                        })
                    }
                    _ => None,
                },
                LowCallee::Direct(_) => {
                    if abi.convention == CallConvention::C {
                        Some(WriteKind::MutatingCall {
                            args,
                            abi,
                            unknown_callee: true,
                        })
                    } else {
                        let has_mutating_arg = (0..args.len()).any(|i| arg_may_mutate(abi, i));
                        has_mutating_arg.then_some(WriteKind::MutatingCall {
                            args,
                            abi,
                            unknown_callee: false,
                        })
                    }
                }
                LowCallee::Virtual { .. } | LowCallee::Closure(_) => Some(WriteKind::MutatingCall {
                    args,
                    abi,
                    unknown_callee: true,
                }),
            },
            _ => None,
        };

        let Some(write_kind) = write_kind else {
            return;
        };

        let mutating_call_aliases_any = |call_args: &[LowOperand],
                                         call_abi: &CallAbi,
                                         unknown_callee: bool,
                                         owners: &[Option<LowValueId>]|
         -> bool {
            if unknown_callee {
                return true;
            }
            for (idx, arg) in call_args.iter().enumerate() {
                if !arg_may_mutate(call_abi, idx) {
                    continue;
                }
                if let LowOperandKind::Value(aid) = arg.kind {
                    if owners
                        .iter()
                        .any(|owner| owner.is_none_or(|p| self.values_may_alias_for_r8c(p, aid)))
                    {
                        return true;
                    }
                }
            }
            false
        };

        let mut to_sever: Vec<LowValueId> = Vec::new();
        let mut to_promote_owned: Vec<LowValueId> = Vec::new();
        for (&val_id, &lin_state) in state.iter() {
            if lin_state != LinState::Borrowed(0) {
                continue;
            }
            let Some(def_inst) = self.inst_defining_stripped(val_id) else {
                continue;
            };
            let LowOp::Call {
                callee: def_callee,
                args: def_args,
                abi: def_abi,
            } = &def_inst.op
            else {
                continue;
            };

            let mut severed = false;
            let mut promoted_owned = false;
            match def_callee {
                LowCallee::Runtime(name) if name == "talqor_intrinsic_mem_load_i64" => {
                    let parent = match def_args.first().map(|a| &a.kind) {
                        Some(LowOperandKind::Value(id)) => Some(*id),
                        _ => None,
                    };
                    let load_off = def_args.get(1).and_then(|op| self.resolve_const_int(op));
                    match &write_kind {
                        WriteKind::ObjField {
                            recv,
                            byte_offset,
                            skip_release_old,
                        } => {
                            if *skip_release_old {
                                // T3 destructive take: when overwriting the exact same
                                // `(recv, byte_offset)`, the slot's +1 ownership transfers to
                                // `val_id`. Any OTHER aliasing borrow whose exact slot cannot
                                // be proved distinct is still severed fail-closed because the
                                // overwritten slot no longer anchors it once the taken owner
                                // is released.
                                let same_slot = match (parent, *recv, load_off, *byte_offset) {
                                    (Some(p), Some(r), Some(lo), Some(wo)) => {
                                        self.strip_copy_aliases(p) == self.strip_copy_aliases(r)
                                            && lo == wo
                                    }
                                    _ => false,
                                };
                                if same_slot {
                                    promoted_owned = true;
                                } else {
                                    let off_may_match = match (load_off, *byte_offset) {
                                        (Some(lo), Some(wo)) => lo == wo,
                                        _ => true,
                                    };
                                    let recv_may_alias = match (parent, *recv) {
                                        (Some(p), Some(r)) => self.values_may_alias_for_r8c(p, r),
                                        _ => true,
                                    };
                                    if off_may_match && recv_may_alias {
                                        severed = true;
                                    }
                                }
                            } else {
                                let off_may_match = match (load_off, *byte_offset) {
                                    (Some(lo), Some(wo)) => lo == wo,
                                    _ => true,
                                };
                                let recv_may_alias = match (parent, *recv) {
                                    (Some(p), Some(r)) => self.values_may_alias_for_r8c(p, r),
                                    _ => true,
                                };
                                if off_may_match && recv_may_alias {
                                    severed = true;
                                }
                            }
                        }
                        WriteKind::MutatingCall {
                            args: call_args,
                            abi: call_abi,
                            unknown_callee,
                        } => {
                            let field_disjoint = !*unknown_callee
                                && call_abi.field_writes.precise
                                && !call_abi.field_writes.writes_unknown_obj_field
                                && match (parent, load_off) {
                                    (Some(p), Some(off)) => {
                                        let rp = self.strip_copy_aliases(p);
                                        match self
                                            .function
                                            .source_value_types
                                            .get(rp as usize)
                                            .map(TyKind::non_null)
                                        {
                                            Some(TyKind::Class(cls)) => !call_abi
                                                .field_writes
                                                .may_write_obj_field_in_layouts(
                                                    cls,
                                                    off,
                                                    &self.function.type_layouts,
                                                ),
                                            _ => false,
                                        }
                                    }
                                    _ => false,
                                };
                            if !field_disjoint
                                && mutating_call_aliases_any(
                                    call_args,
                                    call_abi,
                                    *unknown_callee,
                                    &[parent],
                                )
                            {
                                severed = true;
                            }
                        }
                        _ => {}
                    }
                }
                LowCallee::Runtime(name) if name == "talqor_intrinsic_typed_list_load_i64" => {
                    let parent = match def_args.first().map(|a| &a.kind) {
                        Some(LowOperandKind::Value(id)) => Some(*id),
                        _ => None,
                    };
                    let load_idx = def_args.get(1);
                    match &write_kind {
                        WriteKind::ListSlot {
                            list,
                            index_op,
                            skip_release_old,
                        } => {
                            if *skip_release_old {
                                let same_slot = match (parent, *list) {
                                    (Some(p), Some(l)) => {
                                        self.strip_copy_aliases(p) == self.strip_copy_aliases(l)
                                            && same_index_operand(load_idx, *index_op)
                                    }
                                    _ => false,
                                };
                                if same_slot {
                                    promoted_owned = true;
                                } else if match (parent, *list) {
                                    (Some(p), Some(l)) => self.values_may_alias_for_r8c(p, l),
                                    _ => true,
                                } {
                                    severed = true;
                                }
                            } else if match (parent, *list) {
                                (Some(p), Some(l)) => self.values_may_alias_for_r8c(p, l),
                                _ => true,
                            } {
                                severed = true;
                            }
                        }
                        WriteKind::MutatingCall {
                            args: call_args,
                            abi: call_abi,
                            unknown_callee,
                        } => {
                            let list_disjoint = !*unknown_callee
                                && !call_abi.field_writes.may_write_list_mutation();
                            if !list_disjoint
                                && mutating_call_aliases_any(
                                    call_args,
                                    call_abi,
                                    *unknown_callee,
                                    &[parent],
                                )
                            {
                                severed = true;
                            }
                        }
                        _ => {}
                    }
                }
                LowCallee::Runtime(name) if is_borrowed_runtime_getter(name) => {
                    let parent = match def_args.first().map(|a| &a.kind) {
                        Some(LowOperandKind::Value(id)) => Some(*id),
                        _ => None,
                    };
                    match &write_kind {
                        WriteKind::TaskSlot { task } => {
                            if match (parent, *task) {
                                (Some(p), Some(t)) => self.values_may_alias_for_r8c(p, t),
                                _ => true,
                            } {
                                severed = true;
                            }
                        }
                        WriteKind::MutatingCall {
                            args: call_args,
                            abi: call_abi,
                            unknown_callee,
                        } => {
                            if mutating_call_aliases_any(
                                call_args,
                                call_abi,
                                *unknown_callee,
                                &[parent],
                            ) {
                                severed = true;
                            }
                        }
                        _ => {}
                    }
                }
                _ if matches!(def_abi.return_ownership, ReturnOwnership::Borrowed { .. }) => {
                    let owners: Vec<Option<LowValueId>> = self
                        .borrowed_roots_of(val_id)
                        .into_iter()
                        .map(Some)
                        .collect();
                    match &write_kind {
                        WriteKind::ObjField { recv, .. } => {
                            // Opaque `ReturnOwnership::Borrowed` results cannot be matched to a
                            // single slot for T3 promotion, so any aliasing write (even with
                            // `skip_release_old`) must sever fail-closed because the slot no
                            // longer anchors the borrow once the taken owner is released.
                            if recv.is_none_or(|r| {
                                owners.iter().any(|o| {
                                    o.is_none_or(|p| self.values_may_alias_for_r8c(p, r))
                                })
                            }) {
                                severed = true;
                            }
                        }
                        WriteKind::ListSlot { list, .. } => {
                            if list.is_none_or(|l| {
                                owners.iter().any(|o| {
                                    o.is_none_or(|p| self.values_may_alias_for_r8c(p, l))
                                })
                            }) {
                                severed = true;
                            }
                        }
                        WriteKind::TaskSlot { task } => {
                            if task.is_none_or(|t| {
                                owners
                                    .iter()
                                    .any(|o| o.is_none_or(|p| self.values_may_alias_for_r8c(p, t)))
                            }) {
                                severed = true;
                            }
                        }
                        WriteKind::MutatingCall {
                            args: call_args,
                            abi: call_abi,
                            unknown_callee,
                        } => {
                            if mutating_call_aliases_any(
                                call_args,
                                call_abi,
                                *unknown_callee,
                                &owners,
                            ) {
                                severed = true;
                            }
                        }
                    }
                }
                _ => {}
            }

            if promoted_owned {
                to_promote_owned.push(val_id);
            } else if severed {
                to_sever.push(val_id);
            }
        }
        for val_id in to_promote_owned {
            state.insert(val_id, LinState::Owned(1));
        }
        for val_id in to_sever {
            state.insert(val_id, LinState::Severed);
        }
    }

    fn is_borrowed_call_result(&self, id: LowValueId) -> bool {
        let Some(inst) = self.inst_defining_stripped(id) else {
            return false;
        };
        matches!(
            &inst.op,
            LowOp::Call { callee, abi, .. }
                if matches!(abi.return_ownership, ReturnOwnership::Borrowed { .. })
                    || matches!(
                        callee,
                        LowCallee::Runtime(name) if is_borrowed_runtime_getter(name)
                    )
        )
    }

    fn find_dangling_borrow_owner(
        &self,
        id: LowValueId,
        state: &HashMap<LowValueId, LinState>,
        out_states: &[Option<HashMap<LowValueId, LinState>>],
    ) -> Option<LowValueId> {
        let start = self.strip_copy_aliases(id);
        if !self.is_linear_tracked_root(start) {
            return None;
        }
        let mut start_state = state
            .get(&start)
            .copied()
            .unwrap_or_else(|| self.initial_lin_state(start));
        // If `start` was also marked `Severed` by a move-call carrying `Capture`, still check
        // whether its backing owner was `Consumed`/`MaybeConsumed` first for the most specific R8c error.
        if start_state == LinState::Severed && self.initial_lin_state(start) == LinState::Borrowed(0)
        {
            start_state = LinState::Borrowed(0);
        }
        if start_state != LinState::Borrowed(0) {
            return None;
        }
        let mut seen = HashSet::new();
        let mut work = vec![start];
        while let Some(cur) = work.pop() {
            let root = self.strip_copy_aliases(cur);
            if !seen.insert(root) {
                continue;
            }
            for owner in self.borrowed_roots_of(root) {
                if matches!(
                    state.get(&owner),
                    Some(LinState::Consumed | LinState::MaybeConsumed | LinState::Severed)
                ) {
                    return Some(owner);
                }
                let owner_state = state
                    .get(&owner)
                    .copied()
                    .unwrap_or_else(|| self.initial_lin_state(owner));
                if owner_state == LinState::Borrowed(0) {
                    work.push(owner);
                }
            }
            if let Some(LowValueDefinition::BlockParam { block }) = self
                .function
                .values
                .get(root as usize)
                .map(|v| v.definition)
            {
                if let Some(param) = self
                    .function
                    .blocks
                    .get(block as usize)
                    .and_then(|b| b.params.iter().find(|p| p.value == root))
                {
                    for (pred, inc) in &param.incoming {
                        let LowOperandKind::Value(src) = inc.kind else {
                            continue;
                        };
                        let sroot = self.strip_copy_aliases(src);
                        if let Some(pred_out) =
                            out_states.get(*pred as usize).and_then(Option::as_ref)
                        {
                            let pstate = pred_out
                                .get(&sroot)
                                .copied()
                                .unwrap_or_else(|| self.initial_lin_state(sroot));
                            if pstate == LinState::Borrowed(0) {
                                work.push(sroot);
                            }
                        }
                    }
                }
            }
        }
        None
    }

    fn may_borrow_from(
        &self,
        id: LowValueId,
        target_root: LowValueId,
        state: &HashMap<LowValueId, LinState>,
        out_states: &[Option<HashMap<LowValueId, LinState>>],
    ) -> bool {
        let start = self.strip_copy_aliases(id);
        if self.borrowed_roots_of(start).contains(&target_root) {
            return true;
        }
        let start_state = state
            .get(&start)
            .copied()
            .unwrap_or_else(|| self.initial_lin_state(start));
        if start_state != LinState::Borrowed(0) {
            return false;
        }
        let mut seen = HashSet::new();
        let mut work = vec![start];
        while let Some(cur) = work.pop() {
            let root = self.strip_copy_aliases(cur);
            if !seen.insert(root) {
                continue;
            }
            for owner in self.borrowed_roots_of(root) {
                if owner == target_root {
                    return true;
                }
                let owner_state = state
                    .get(&owner)
                    .copied()
                    .unwrap_or_else(|| self.initial_lin_state(owner));
                if owner_state == LinState::Borrowed(0) {
                    work.push(owner);
                }
            }
            if let Some(LowValueDefinition::BlockParam { block }) = self
                .function
                .values
                .get(root as usize)
                .map(|v| v.definition)
            {
                if let Some(param) = self
                    .function
                    .blocks
                    .get(block as usize)
                    .and_then(|b| b.params.iter().find(|p| p.value == root))
                {
                    for (pred, inc) in &param.incoming {
                        let LowOperandKind::Value(src) = inc.kind else {
                            continue;
                        };
                        let sroot = self.strip_copy_aliases(src);
                        if sroot == target_root {
                            return true;
                        }
                        if let Some(pred_out) =
                            out_states.get(*pred as usize).and_then(Option::as_ref)
                        {
                            let pstate = pred_out
                                .get(&sroot)
                                .copied()
                                .unwrap_or_else(|| self.initial_lin_state(sroot));
                            if pstate == LinState::Borrowed(0) {
                                work.push(sroot);
                            }
                        }
                    }
                }
            }
        }
        false
    }

    fn may_be_unretained_borrowed_call_result(
        &self,
        id: LowValueId,
        state: &HashMap<LowValueId, LinState>,
        out_states: &[Option<HashMap<LowValueId, LinState>>],
    ) -> bool {
        let start = self.strip_copy_aliases(id);
        let start_state = state
            .get(&start)
            .copied()
            .unwrap_or_else(|| self.initial_lin_state(start));
        if start_state != LinState::Borrowed(0) {
            return false;
        }
        let mut seen = HashSet::new();
        let mut work = vec![start];
        while let Some(cur) = work.pop() {
            let root = self.strip_copy_aliases(cur);
            if !seen.insert(root) {
                continue;
            }
            if self.is_borrowed_call_result(root) {
                return true;
            }
            if let Some(LowValueDefinition::BlockParam { block }) = self
                .function
                .values
                .get(root as usize)
                .map(|v| v.definition)
            {
                if let Some(param) = self
                    .function
                    .blocks
                    .get(block as usize)
                    .and_then(|b| b.params.iter().find(|p| p.value == root))
                {
                    for (pred, inc) in &param.incoming {
                        let LowOperandKind::Value(src) = inc.kind else {
                            continue;
                        };
                        let sroot = self.strip_copy_aliases(src);
                        if !self.is_linear_tracked_root(sroot) {
                            continue;
                        }
                        if let Some(pred_out) =
                            out_states.get(*pred as usize).and_then(Option::as_ref)
                        {
                            let pstate = pred_out
                                .get(&sroot)
                                .copied()
                                .unwrap_or_else(|| self.initial_lin_state(sroot));
                            if pstate == LinState::Borrowed(0) {
                                work.push(sroot);
                            }
                        }
                    }
                }
            }
        }
        false
    }

    fn is_borrowed_anchored_to_param(
        &self,
        start: LowValueId,
        expected_idx: usize,
        state: &HashMap<LowValueId, LinState>,
    ) -> bool {
        let mut seen = HashSet::new();
        let mut work = vec![self.strip_copy_aliases(start)];
        let mut saw_anchor = false;
        while let Some(id) = work.pop() {
            let root = self.strip_copy_aliases(id);
            if !seen.insert(root) {
                continue;
            }
            let cur_state = state
                .get(&root)
                .copied()
                .unwrap_or_else(|| self.initial_lin_state(root));
            if cur_state == LinState::Borrowed(0) {
                if let Some(owner) = self.borrowed_root_of(root) {
                    work.push(owner);
                    continue;
                }
            }
            let Some(val) = self.function.values.get(root as usize) else {
                return false;
            };
            match val.definition {
                LowValueDefinition::Parameter { index } if index == expected_idx => {
                    saw_anchor = true;
                }
                LowValueDefinition::ZeroInit => {}
                LowValueDefinition::BlockParam { block } => {
                    let Some(param) = self
                        .function
                        .blocks
                        .get(block as usize)
                        .and_then(|b| b.params.iter().find(|p| p.value == root))
                    else {
                        return false;
                    };
                    if param.incoming.is_empty() {
                        return false;
                    }
                    for (_, inc) in &param.incoming {
                        match inc.kind {
                            LowOperandKind::ConstInt(0) => {}
                            LowOperandKind::Value(src) => work.push(src),
                            _ => return false,
                        }
                    }
                }
                _ => return false,
            }
        }
        saw_anchor
    }

    fn is_linear_tracked_root(&self, root: LowValueId) -> bool {
        let Some(val) = self.function.values.get(root as usize) else {
            return false;
        };
        let ty_tracked = match val.ty {
            LowType::Pointer(kind) => {
                !matches!(kind, LowPointerKind::StructSlot | LowPointerKind::Weak)
            }
            LowType::I64 => self
                .function
                .source_value_types
                .get(root as usize)
                .is_some_and(|t| t.is_pointer() || *t == TyKind::Any),
            _ => false,
        };
        if !ty_tracked && !self.is_borrowed_call_result(root) {
            return false;
        }
        match val.definition {
            LowValueDefinition::ZeroInit => false,
            LowValueDefinition::Instruction { block, index } => self
                .function
                .blocks
                .get(block as usize)
                .and_then(|b| b.instructions.get(index))
                .is_some_and(|inst| {
                    !matches!(
                        inst.op,
                        LowOp::ImmortalStringLiteral(_)
                            | LowOp::Copy(LowOperand {
                                kind: LowOperandKind::ConstInt(_)
                                    | LowOperandKind::ConstFloat(_)
                                    | LowOperandKind::ConstBool(_),
                                ..
                            })
                    )
                }),
            LowValueDefinition::Parameter { .. } | LowValueDefinition::BlockParam { .. } => true,
        }
    }

    fn initial_lin_state(&self, root: LowValueId) -> LinState {
        let Some(val) = self.function.values.get(root as usize) else {
            return LinState::Owned(1);
        };
        match val.definition {
            LowValueDefinition::Parameter { index } => {
                if self.function.signature.param_ownership.get(index).copied()
                    == Some(ParamOwnership::Borrowed)
                {
                    LinState::Borrowed(0)
                } else {
                    LinState::Owned(1)
                }
            }
            LowValueDefinition::Instruction { block, index } => {
                let is_borrowed = self
                    .function
                    .blocks
                    .get(block as usize)
                    .and_then(|b| b.instructions.get(index))
                    .is_some_and(|inst| match &inst.op {
                        LowOp::Call { callee, abi, .. } => {
                            matches!(abi.return_ownership, ReturnOwnership::Borrowed { .. })
                                || matches!(
                                    callee,
                                    LowCallee::Runtime(name)
                                        if is_borrowed_runtime_getter(name)
                                            || matches!(
                                                name.as_str(),
                                                "talqor_intrinsic_mem_load_i64"
                                                    | "talqor_intrinsic_typed_list_load_i64"
                                            )
                                )
                        }
                        _ => false,
                    });
                if is_borrowed {
                    LinState::Borrowed(0)
                } else {
                    LinState::Owned(1)
                }
            }
            LowValueDefinition::ZeroInit | LowValueDefinition::BlockParam { .. } => {
                LinState::Owned(1)
            }
        }
    }

    fn borrowed_root_of(&self, id: LowValueId) -> Option<LowValueId> {
        let root = self.strip_copy_aliases(id);
        let LowValueDefinition::Instruction { block, index } =
            self.function.values.get(root as usize)?.definition
        else {
            return None;
        };
        let inst = self
            .function
            .blocks
            .get(block as usize)?
            .instructions
            .get(index)?;
        let LowOp::Call { args, abi, .. } = &inst.op else {
            return None;
        };
        let ReturnOwnership::Borrowed {
            param_index: Some(k),
        } = abi.return_ownership
        else {
            return None;
        };
        match args.get(k)?.kind {
            LowOperandKind::Value(arg_id) => Some(self.strip_copy_aliases(arg_id)),
            _ => None,
        }
    }

    fn borrowed_roots_of(&self, id: LowValueId) -> Vec<LowValueId> {
        let root = self.strip_copy_aliases(id);
        let Some(LowValueDefinition::Instruction { block, index }) =
            self.function.values.get(root as usize).map(|v| v.definition)
        else {
            return Vec::new();
        };
        let Some(inst) = self
            .function
            .blocks
            .get(block as usize)
            .and_then(|b| b.instructions.get(index))
        else {
            return Vec::new();
        };
        let LowOp::Call { callee, args, abi } = &inst.op else {
            return Vec::new();
        };
        if matches!(
            callee,
            LowCallee::Runtime(name)
                if matches!(
                    name.as_str(),
                    "talqor_intrinsic_mem_load_i64" | "talqor_intrinsic_typed_list_load_i64"
                )
        ) {
            return match args.first().map(|a| &a.kind) {
                Some(LowOperandKind::Value(arg_id)) => vec![self.strip_copy_aliases(*arg_id)],
                _ => Vec::new(),
            };
        }
        match abi.return_ownership {
            ReturnOwnership::Borrowed {
                param_index: Some(k),
            } => match args.get(k).map(|a| &a.kind) {
                Some(LowOperandKind::Value(arg_id)) => vec![self.strip_copy_aliases(*arg_id)],
                _ => Vec::new(),
            },
            ReturnOwnership::Borrowed { param_index: None } => args
                .iter()
                .filter_map(|arg| match arg.kind {
                    LowOperandKind::Value(arg_id) => {
                        let r = self.strip_copy_aliases(arg_id);
                        self.is_linear_tracked_root(r).then_some(r)
                    }
                    _ => None,
                })
                .collect(),
            _ => Vec::new(),
        }
    }

    fn compute_live_values_for_r8(&self) -> HashSet<LowValueId> {
        let mut live = HashSet::new();
        let mut work = Vec::new();
        for block in &self.function.blocks {
            for inst in &block.instructions {
                visit_low_op_operands(&inst.op, &mut |op| {
                    if let LowOperandKind::Value(id) = op.kind {
                        if live.insert(id) {
                            work.push(id);
                        }
                    }
                });
            }
            visit_low_term_operands(&block.terminator, &mut |op| {
                if let LowOperandKind::Value(id) = op.kind {
                    if live.insert(id) {
                        work.push(id);
                    }
                }
            });
        }
        while let Some(id) = work.pop() {
            if let Some(val) = self.function.values.get(id as usize) {
                if let LowValueDefinition::BlockParam { block } = val.definition {
                    if let Some(param) = self.function.blocks[block as usize]
                        .params
                        .iter()
                        .find(|p| p.value == id)
                    {
                        for (_, op) in &param.incoming {
                            if let LowOperandKind::Value(src) = op.kind {
                                if live.insert(src) {
                                    work.push(src);
                                }
                            }
                        }
                    }
                }
            }
        }
        live
    }

    fn joined_block_param_state(
        &self,
        param: &LowBlockParam,
        out_states: &[Option<HashMap<LowValueId, LinState>>],
    ) -> LinState {
        let mut joined: Option<LinState> = None;
        for (pred, op) in &param.incoming {
            let Some(pred_out) = out_states.get(*pred as usize).and_then(Option::as_ref) else {
                continue;
            };
            let inc_state = match op.kind {
                LowOperandKind::Value(src) => {
                    let sroot = self.strip_copy_aliases(src);
                    if self.is_linear_tracked_root(sroot) {
                        pred_out
                            .get(&sroot)
                            .copied()
                            .unwrap_or_else(|| self.initial_lin_state(sroot))
                    } else {
                        LinState::Owned(1)
                    }
                }
                _ => LinState::Owned(1),
            };
            joined = Some(match joined {
                None => inc_state,
                Some(cur) => cur.join(inc_state),
            });
        }
        joined.unwrap_or_else(|| self.initial_lin_state(param.value))
    }

    fn run_r8_dataflow(
        &self,
    ) -> (
        Vec<HashMap<LowValueId, LinState>>,
        Vec<Option<HashMap<LowValueId, LinState>>>,
    ) {
        let n = self.function.blocks.len();
        let mut in_states: Vec<Option<HashMap<LowValueId, LinState>>> = vec![None; n];
        let mut out_states: Vec<Option<HashMap<LowValueId, LinState>>> = vec![None; n];
        let mut entry = HashMap::new();
        for val in &self.function.values {
            if matches!(val.definition, LowValueDefinition::Parameter { .. })
                && self.is_linear_tracked_root(val.id)
            {
                entry.insert(val.id, self.initial_lin_state(val.id));
            }
        }
        in_states[0] = Some(entry);
        let mut changed = true;
        while changed {
            changed = false;
            for b in 0..n {
                let Some(mut state) = in_states[b].clone() else {
                    continue;
                };
                let block = &self.function.blocks[b];
                for param in &block.params {
                    if self.is_linear_tracked_root(param.value) {
                        let pstate = self.joined_block_param_state(param, &out_states);
                        state.insert(param.value, pstate);
                    }
                }
                for inst in &block.instructions {
                    self.step_r8_instruction(inst, &mut state, false, None, (block.id, 0))
                        .ok();
                }
                if out_states[b].as_ref() != Some(&state) {
                    out_states[b] = Some(state.clone());
                    changed = true;
                }
                for succ in low_successors(&block.terminator) {
                    let s = succ as usize;
                    match &mut in_states[s] {
                        None => {
                            in_states[s] = Some(state.clone());
                            changed = true;
                        }
                        Some(existing) => {
                            for (&k, &v) in &state {
                                match existing.get_mut(&k) {
                                    Some(cur) => {
                                        let joined = cur.join(v);
                                        if joined != *cur {
                                            *cur = joined;
                                            changed = true;
                                        }
                                    }
                                    None => {
                                        existing.insert(k, v);
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        (
            in_states.into_iter().map(Option::unwrap_or_default).collect(),
            out_states,
        )
    }

    fn step_r8_instruction(
        &self,
        inst: &LowInstruction,
        state: &mut HashMap<LowValueId, LinState>,
        check_errors: bool,
        out_states: Option<&[Option<HashMap<LowValueId, LinState>>]>,
        loc: (BlockId, usize),
    ) -> Result<(), String> {
        if check_errors {
            let mut err: Option<String> = None;
            visit_low_op_operands(&inst.op, &mut |op| {
                if err.is_some() {
                    return;
                }
                if let LowOperandKind::Value(id) = op.kind {
                    let root = self.strip_copy_aliases(id);
                    if matches!(
                        state.get(&root),
                        Some(LinState::Consumed | LinState::MaybeConsumed)
                    ) {
                        err = Some(format!(
                            "R8 use-after-consume of moved value v{id} (root v{root}) at b{}:{}",
                            loc.0, loc.1
                        ));
                    } else if let Some(owner) =
                        out_states.and_then(|os| self.find_dangling_borrow_owner(root, state, os))
                    {
                        err = Some(format!(
                            "R8c dangling use of unretained borrowed value v{id} (root v{root}) after owner v{owner} was consumed at b{}:{}",
                            loc.0, loc.1
                        ));
                    } else if matches!(state.get(&root), Some(LinState::Severed)) {
                        err = Some(format!(
                            "R8c dangling use of unretained borrowed value v{id} (root v{root}) after backing parent slot may have been overwritten/severed at b{}:{}",
                            loc.0, loc.1
                        ));
                    }
                }
            });
            if let Some(msg) = err {
                return Err(Self::error(self.function, msg));
            }
        }

        if let LowOp::Call { callee, args, abi } = &inst.op {
            if matches!(callee, LowCallee::Runtime(name) if name == "talqor_arc_retain") {
                if let Some(LowOperand {
                    kind: LowOperandKind::Value(id),
                    ..
                }) = args.get(1)
                {
                    let root = self.strip_copy_aliases(*id);
                    if self.is_linear_tracked_root(root) {
                        let cur = *state.get(&root).unwrap_or(&self.initial_lin_state(root));
                        let next = match cur {
                            LinState::Owned(c) => LinState::Owned(c.saturating_add(1)),
                            LinState::Borrowed(c) => LinState::Borrowed(c.saturating_add(1)),
                            other => other,
                        };
                        state.insert(root, next);
                    }
                }
            } else {
                for (i, (arg, own)) in args.iter().zip(&abi.param_ownership).enumerate() {
                    if !matches!(own, ParamOwnership::Move | ParamOwnership::MoveUnique) {
                        continue;
                    }
                    let LowOperandKind::Value(id) = arg.kind else {
                        continue;
                    };
                    let root = self.strip_copy_aliases(id);
                    if !self.is_linear_tracked_root(root) {
                        if check_errors
                            && *own == ParamOwnership::MoveUnique
                            && self.inst_defining_stripped(root).is_some_and(|def_inst| {
                                matches!(def_inst.op, LowOp::ImmortalStringLiteral(_))
                            })
                        {
                            return Err(Self::error(
                                self.function,
                                format!(
                                    "R8 MoveUnique rejects immortal value v{id} (root v{root}) at b{}:{}",
                                    loc.0, loc.1
                                ),
                            ));
                        }
                        continue;
                    }
                    let cur = *state.get(&root).unwrap_or(&self.initial_lin_state(root));
                    let next = match cur {
                        LinState::Owned(c) if c > 1 => LinState::Owned(c - 1),
                        LinState::Owned(_) => LinState::Consumed,
                        LinState::Borrowed(c) if c >= 1 => LinState::Borrowed(c - 1),
                        LinState::Borrowed(_) => {
                            if check_errors {
                                return Err(Self::error(
                                    self.function,
                                    format!(
                                        "R8 cannot pass unretained Borrowed value v{id} to {own:?} parameter at b{}:{}",
                                        loc.0, loc.1
                                    ),
                                ));
                            }
                            LinState::Consumed
                        }
                        other @ (LinState::Consumed | LinState::MaybeConsumed | LinState::Severed) => {
                            if check_errors {
                                return Err(Self::error(
                                    self.function,
                                    format!(
                                        "R8 double consumption of value v{id} (root v{root}) at b{}:{}",
                                        loc.0, loc.1
                                    ),
                                ));
                            }
                            other
                        }
                    };
                    if check_errors && *own == ParamOwnership::MoveUnique {
                        if !matches!(cur, LinState::Owned(1)) {
                            return Err(Self::error(
                                self.function,
                                format!(
                                    "R8 MoveUnique argument v{id} (root v{root}) must be uniquely owned (Owned(1)), got {cur:?} at b{}:{}",
                                    loc.0, loc.1
                                ),
                            ));
                        }
                        let val = self.value(root)?;
                        if !matches!(val.definition, LowValueDefinition::ZeroInit) {
                            let (unique_def, def_start) = match val.definition {
                                LowValueDefinition::Parameter { index } => (
                                    self.function.signature.param_ownership.get(index).copied()
                                        == Some(ParamOwnership::MoveUnique),
                                    None,
                                ),
                                LowValueDefinition::Instruction { block, index } => (
                                    self.function
                                        .blocks
                                        .get(block as usize)
                                        .and_then(|b| b.instructions.get(index))
                                        .is_some_and(is_fresh_alloc_instruction),
                                    Some((block, index)),
                                ),
                                LowValueDefinition::ZeroInit => (true, None),
                                LowValueDefinition::BlockParam { .. } => (false, None),
                            };
                            if !unique_def
                                || !self.value_unescaped_between(root, def_start, loc.0, loc.1, true)
                            {
                                return Err(Self::error(
                                    self.function,
                                    format!(
                                        "R8 MoveUnique rejects non-unique, Shared, or escaped argument v{id} (root v{root}) at b{}:{}",
                                        loc.0, loc.1
                                    ),
                                ));
                            }
                        }
                    }
                    state.insert(root, next);
                    if check_errors
                        && (*own == ParamOwnership::MoveUnique || next == LinState::Consumed)
                    {
                        for (j, other_arg) in args.iter().enumerate() {
                            if j == i {
                                continue;
                            }
                            if let LowOperandKind::Value(oid) = other_arg.kind {
                                let oroot = self.strip_copy_aliases(oid);
                                let derived = out_states.is_some_and(|os| {
                                    self.may_borrow_from(oid, root, state, os)
                                });
                                if oroot == root || derived {
                                    return Err(Self::error(
                                        self.function,
                                        format!(
                                            "R8 {own:?} argument {i} (v{id}) aliases argument {j} (v{oid}) at b{}:{}",
                                            loc.0, loc.1
                                        ),
                                    ));
                                }
                            }
                        }
                    }
                }
                if let Some(moved_id) = self.store_move_consumed_operand(inst) {
                    let root = self.strip_copy_aliases(moved_id);
                    if self.is_linear_tracked_root(root) {
                        let cur = *state.get(&root).unwrap_or(&self.initial_lin_state(root));
                        let next = match cur {
                            LinState::Owned(c) if c > 1 => LinState::Owned(c - 1),
                            LinState::Owned(_) => LinState::Consumed,
                            LinState::Borrowed(c) if c >= 1 => LinState::Borrowed(c - 1),
                            LinState::Borrowed(_) => LinState::Consumed,
                            other @ (LinState::Consumed | LinState::MaybeConsumed | LinState::Severed) => {
                                if check_errors {
                                    return Err(Self::error(
                                        self.function,
                                        format!(
                                            "R8 double consumption via StoreMove of value v{moved_id} (root v{root}) at b{}:{}",
                                            loc.0, loc.1
                                        ),
                                    ));
                                }
                                other
                            }
                        };
                        state.insert(root, next);
                    }
                }
            }
        }

        self.sever_aliasing_slot_borrows(inst, state);

        if self.strip_copy_aliases(inst.result) == inst.result
            && self.is_linear_tracked_root(inst.result)
        {
            state.insert(inst.result, self.initial_lin_state(inst.result));
        }
        Ok(())
    }

    fn verify_stack_slots_and_barriers(&self) -> Result<(), String> {
        let layout_by_id: HashMap<i64, &MirTypeLayout> = self
            .function
            .type_layouts
            .values()
            .map(|layout| (layout.type_id, layout))
            .collect();

        let mut prev_slot_id: Option<u32> = None;
        for slot in &self.function.stack_slots {
            if prev_slot_id.is_some_and(|prev| slot.slot_id <= prev) {
                return self.fail(format!(
                    "stack_slots must be strictly ascending and unique (saw slot_id {})",
                    slot.slot_id
                ));
            }
            prev_slot_id = Some(slot.slot_id);
            let Some(layout) = layout_by_id.get(&slot.type_id).copied() else {
                return self.fail(format!(
                    "stack slot {} references unknown type_id {}",
                    slot.slot_id, slot.type_id
                ));
            };
            if !layout.is_structure {
                return self.fail(format!(
                    "stack slot {} references non-struct class '{}' (type_id {})",
                    slot.slot_id, layout.name, slot.type_id
                ));
            }
            if (slot.byte_size as usize) < layout.byte_size {
                return self.fail(format!(
                    "stack slot {} byte_size {} is smaller than layout '{}' byte_size {}",
                    slot.slot_id, slot.byte_size, layout.name, layout.byte_size
                ));
            }
            let expected_has_arc = !layout.arc_and_dynamic_slot_byte_offsets().is_empty();
            if slot.has_arc_or_dynamic_fields != expected_has_arc {
                return self.fail(format!(
                    "stack slot {} has_arc_or_dynamic_fields={} disagrees with layout '{}' ({})",
                    slot.slot_id, slot.has_arc_or_dynamic_fields, layout.name, expected_has_arc
                ));
            }
        }

        // Compute transitive `stack_addr_values` across `StructSlot`, `StackSlotAddr`,
        // `Copy`, and `BlockParam`, rejecting mixed `StructSlot` + live heap-pointer phis.
        let mut stack_addr_values: HashSet<LowValueId> = HashSet::new();
        for val in &self.function.values {
            if val.ty == LowType::Pointer(LowPointerKind::StructSlot) {
                stack_addr_values.insert(val.id);
            }
        }
        for block in &self.function.blocks {
            for inst in &block.instructions {
                if matches!(inst.op, LowOp::StackSlotAddr { .. }) {
                    stack_addr_values.insert(inst.result);
                }
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for block in &self.function.blocks {
                for param in &block.params {
                    let any_stack = param.incoming.iter().any(|(_, op)| {
                        matches!(op.kind, LowOperandKind::Value(id) if stack_addr_values.contains(&id))
                    });
                    if !any_stack {
                        continue;
                    }
                    for (_, op) in &param.incoming {
                        if let LowOperandKind::Value(id) = op.kind {
                            if stack_addr_values.contains(&id) {
                                continue;
                            }
                            let vmeta = self.value(id)?;
                            if matches!(vmeta.ty, LowType::Pointer(k) if k != LowPointerKind::StructSlot)
                                && !matches!(vmeta.definition, LowValueDefinition::ZeroInit)
                            {
                                return self.fail(format!(
                                    "block parameter v{} in b{} mixes StructSlot and non-null heap pointer v{}",
                                    param.value, block.id, id
                                ));
                            }
                        }
                    }
                    if stack_addr_values.insert(param.value) {
                        changed = true;
                    }
                }
                for inst in &block.instructions {
                    if let LowOp::Copy(LowOperand {
                        kind: LowOperandKind::Value(src),
                        ..
                    }) = &inst.op
                    {
                        if stack_addr_values.contains(src)
                            && stack_addr_values.insert(inst.result)
                        {
                            changed = true;
                        }
                    }
                }
            }
        }

        // Forbid transitive `StructSlot` addresses (including `I64`-typed copies/phis)
        // in `LowOp::ArcRelease` and `talqor_arc_{retain,release}`.
        for block in &self.function.blocks {
            for (inst_idx, inst) in block.instructions.iter().enumerate() {
                match &inst.op {
                    LowOp::ArcRelease {
                        value: LowOperand {
                            kind: LowOperandKind::Value(id),
                            ..
                        },
                        ..
                    } if stack_addr_values.contains(id) => {
                        return self.fail(format!(
                            "ArcRelease cannot accept transitive StructSlot operand v{id} at b{}:{inst_idx}",
                            block.id
                        ));
                    }
                    LowOp::Call {
                        callee: LowCallee::Runtime(name),
                        args,
                        ..
                    } if name == "talqor_arc_retain" || name == "talqor_arc_release" => {
                        if let Some(LowOperand {
                            kind: LowOperandKind::Value(id),
                            ..
                        }) = args.get(1)
                        {
                            if stack_addr_values.contains(id) {
                                return self.fail(format!(
                                    "ARC runtime call cannot accept transitive StructSlot operand v{id} at b{}:{inst_idx}",
                                    block.id
                                ));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        // Validate `witness_by_site` and `bounds_proof_by_site` sidecar indices.
        for (&(block, index), &proof_id) in &self.function.witness_by_site {
            let proof = self.proof(proof_id)?;
            if !matches!(proof.kind, LowProofKind::AcyclicStoreWitness { .. }) {
                return self.fail(format!(
                    "witness_by_site at b{block}:{index} references non-witness proof p{proof_id}"
                ));
            }
            if proof.definition != (LowProofDefinition { block, instruction: index }) {
                return self.fail(format!(
                    "witness_by_site at b{block}:{index} disagrees with proof p{proof_id} definition"
                ));
            }
        }
        for (&(block, index), &proof_id) in &self.function.bounds_proof_by_site {
            if self
                .function
                .blocks
                .get(block as usize)
                .and_then(|b| b.instructions.get(index))
                .is_none()
            {
                return self.fail(format!(
                    "bounds_proof_by_site references out-of-bounds site b{block}:{index}"
                ));
            }
            let proof = self.proof(proof_id)?;
            if !matches!(proof.kind, LowProofKind::IndVarBounds { .. }) {
                return self.fail(format!(
                    "bounds_proof_by_site at b{block}:{index} references non-IndVarBounds proof p{proof_id}"
                ));
            }
            self.verify_unchecked_proof(proof_id, UseSite::Instruction(block, index))?;
        }

        // Rule (b2): validate every `br_live_root_filtered_releases` site (Joisha ISMM 2007 §3.4).
        for &(block_id, inst_idx) in &self.function.br_live_root_filtered_releases {
            let Some(inst) = self
                .function
                .blocks
                .get(block_id as usize)
                .and_then(|b| b.instructions.get(inst_idx))
            else {
                return self.fail(format!(
                    "br_live_root_filtered_releases references out-of-bounds site b{block_id}:{inst_idx}"
                ));
            };
            let Some((_, rel_op)) =
                crate::mir::opt::br_live_root_filter::extract_arc_release_site(&inst.op)
            else {
                return self.fail(format!(
                    "br_live_root_filtered_releases at b{block_id}:{inst_idx} is not an ArcRelease or talqor_arc_release call"
                ));
            };
            if !matches!(rel_op.kind, LowOperandKind::Value(_)) {
                return self.fail(format!(
                    "br_live_root_filtered_releases at b{block_id}:{inst_idx} must release a Value operand"
                ));
            }
        }

        // Rule (c): validate every `inline_struct_barriers` entry unconditionally.
        for (&(block_id, inst_idx), entries) in &self.function.inline_struct_barriers {
            let Some(inst) = self
                .function
                .blocks
                .get(block_id as usize)
                .and_then(|b| b.instructions.get(inst_idx))
            else {
                return self.fail(format!(
                    "inline_struct_barriers references out-of-bounds site b{block_id}:{inst_idx}"
                ));
            };
            let LowOp::Call { args, .. } = &inst.op else {
                return self.fail(format!(
                    "inline_struct_barriers at b{block_id}:{inst_idx} is not attached to a Call"
                ));
            };
            let site = UseSite::Instruction(block_id, inst_idx);
            for entry in entries {
                if (entry.arg_index as usize) >= args.len() {
                    return self.fail(format!(
                        "inline_struct_barriers at b{block_id}:{inst_idx} arg_index {} out of bounds (len {})",
                        entry.arg_index,
                        args.len()
                    ));
                }
                let root_val = self.value(entry.root)?;
                if root_val.ty != LowType::Pointer(LowPointerKind::Object) {
                    return self.fail(format!(
                        "inline_struct_barriers at b{block_id}:{inst_idx} root v{} must be Pointer(Object), got {:?}",
                        entry.root, root_val.ty
                    ));
                }
                if !self.value_dominates(root_val, site) {
                    return self.fail(format!(
                        "inline_struct_barriers at b{block_id}:{inst_idx} root v{} does not dominate call",
                        entry.root
                    ));
                }
                if entry.num_slots == u32::MAX {
                    if entry.slot_offset != 0 {
                        return self.fail(format!(
                            "inline_struct_barriers at b{block_id}:{inst_idx} whole-object barrier requires slot_offset 0, got {}",
                            entry.slot_offset
                        ));
                    }
                } else {
                    let c_layout = self
                        .function
                        .source_value_types
                        .get(entry.root as usize)
                        .and_then(|ty| match ty.non_null() {
                            TyKind::Class(cls) | TyKind::Enum(cls) => {
                                self.function.type_layouts.get(cls)
                            }
                            _ => None,
                        });
                    let Some(c_layout) = c_layout else {
                        return self.fail(format!(
                            "inline_struct_barriers at b{block_id}:{inst_idx} sliced barrier requires known class layout for root v{}",
                            entry.root
                        ));
                    };
                    let in_bounds = entry
                        .slot_offset
                        .checked_add(entry.num_slots)
                        .is_some_and(|end| (end as usize) <= c_layout.num_slots);
                    if !in_bounds {
                        return self.fail(format!(
                            "inline_struct_barriers at b{block_id}:{inst_idx} slice {}..+{} exceeds '{}' num_slots {}",
                            entry.slot_offset, entry.num_slots, c_layout.name, c_layout.num_slots
                        ));
                    }
                }
            }
        }

        // Rules (a) & (b): after `low_prepare` materializes `explicit_arc_cleanup`,
        // verify every heap `ptr_offset` passed to a potentially mutating call.
        if !self.function.explicit_arc_cleanup {
            return Ok(());
        }
        let origins = low_prepare::compute_ptr_offset_origins(self.function, &stack_addr_values);
        if origins.is_empty() {
            return Ok(());
        }
        let mut sccs: Option<TypeSccGraph> = None;
        for block in &self.function.blocks {
            for (inst_idx, inst) in block.instructions.iter().enumerate() {
                let LowOp::Call { callee, args, abi } = &inst.op else {
                    continue;
                };
                if matches!(
                    callee,
                    LowCallee::Runtime(name) if low_prepare::is_readonly_ptr_offset_runtime(name)
                ) {
                    continue;
                }
                let site = UseSite::Instruction(block.id, inst_idx);
                for (arg_idx, arg) in args.iter().enumerate() {
                    let LowOperandKind::Value(arg_id) = arg.kind else {
                        continue;
                    };
                    let Some(&origin) = origins.get(&arg_id) else {
                        continue;
                    };
                    if matches!(callee, LowCallee::Direct(_))
                        && abi.convention == CallConvention::Talqor
                        && abi
                            .argument_access
                            .get(arg_idx)
                            .is_some_and(|a| matches!(a, ArgumentAccess::None | ArgumentAccess::Read))
                    {
                        continue;
                    }
                    match origin {
                        PtrOffsetOrigin::Ambiguous => {
                            return self.fail(format!(
                                "ambiguous heap ptr_offset v{arg_id} passed to mutating call at b{}:{inst_idx} arg {arg_idx}",
                                block.id
                            ));
                        }
                        PtrOffsetOrigin::HeapRoot { root, byte_offset } => {
                            let root_val = self.value(root)?;
                            if !self.value_dominates(root_val, site) {
                                return self.fail(format!(
                                    "heap ptr_offset root v{root} does not dominate call at b{}:{inst_idx}",
                                    block.id
                                ));
                            }
                            if root_val.ty != LowType::Pointer(LowPointerKind::Object) {
                                return self.fail(format!(
                                    "heap ptr_offset root v{root} must be Pointer(Object), got {:?} at b{}:{inst_idx}",
                                    root_val.ty, block.id
                                ));
                            }
                            let c_layout = self
                                .function
                                .source_value_types
                                .get(root as usize)
                                .and_then(|ty| match ty.non_null() {
                                    TyKind::Class(cls) | TyKind::Enum(cls) => {
                                        self.function.type_layouts.get(cls)
                                    }
                                    _ => None,
                                });
                            let (may_close, req_off, req_num) = if matches!(
                                callee,
                                LowCallee::Runtime(name)
                                    if low_prepare::is_foldable_heap_store_runtime(name)
                            ) {
                                (true, 0, u32::MAX)
                            } else {
                                let graph = sccs.get_or_insert_with(|| {
                                    compute_type_sccs(&self.function.type_layouts)
                                });
                                low_prepare::inline_slice_may_close_cycle(
                                    c_layout,
                                    byte_offset,
                                    None,
                                    &self.function.type_layouts,
                                    graph,
                                )
                            };
                            if !may_close {
                                continue;
                            }
                            let covered = self
                                .function
                                .inline_struct_barriers
                                .get(&(block.id, inst_idx))
                                .is_some_and(|entries| {
                                    entries.iter().any(|b| {
                                        b.arg_index as usize == arg_idx
                                            && b.root == root
                                            && ((b.slot_offset == 0 && b.num_slots == u32::MAX)
                                                || (req_num != u32::MAX
                                                    && b.slot_offset <= req_off
                                                    && req_off.checked_add(req_num).is_some_and(
                                                        |req_end| {
                                                            b.slot_offset
                                                                .checked_add(b.num_slots)
                                                                .is_some_and(|b_end| {
                                                                    b_end >= req_end
                                                                })
                                                        },
                                                    )))
                                    })
                                });
                            if !covered {
                                return self.fail(format!(
                                    "missing inline_struct_barriers entry covering root v{root} slice {req_off}..+{req_num} at b{}:{inst_idx} arg {arg_idx}",
                                    block.id
                                ));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn verify_r8_ownership_linearity(&self) -> Result<(), String> {
        if !self.has_any_move_call() && !self.has_any_borrowed_return() {
            return Ok(());
        }
        let (in_states, out_states) = self.run_r8_dataflow();
        let live_values = self.compute_live_values_for_r8();
        for (b, block) in self.function.blocks.iter().enumerate() {
            let mut state = in_states[b].clone();
            for param in &block.params {
                if self.is_linear_tracked_root(param.value) {
                    let pstate = self.joined_block_param_state(param, &out_states);
                    state.insert(param.value, pstate);
                }
            }
            for (i_idx, inst) in block.instructions.iter().enumerate() {
                self.step_r8_instruction(
                    inst,
                    &mut state,
                    true,
                    Some(&out_states),
                    (block.id, i_idx),
                )?;
            }
            let mut err: Option<String> = None;
            visit_low_term_operands(&block.terminator, &mut |op| {
                if err.is_some() {
                    return;
                }
                if let LowOperandKind::Value(id) = op.kind {
                    let root = self.strip_copy_aliases(id);
                    if matches!(
                        state.get(&root),
                        Some(LinState::Consumed | LinState::MaybeConsumed)
                    ) {
                        err = Some(format!(
                            "R8 use-after-consume of moved value v{id} (root v{root}) at b{} terminator",
                            block.id
                        ));
                    } else if let Some(owner) =
                        self.find_dangling_borrow_owner(root, &state, &out_states)
                    {
                        err = Some(format!(
                            "R8c dangling use of unretained borrowed value v{id} (root v{root}) after owner v{owner} was consumed at b{} terminator",
                            block.id
                        ));
                    } else if matches!(state.get(&root), Some(LinState::Severed)) {
                        err = Some(format!(
                            "R8c dangling use of unretained borrowed value v{id} (root v{root}) after backing parent slot may have been overwritten/severed at b{} terminator",
                            block.id
                        ));
                    }
                }
            });
            if let Some(msg) = err {
                return self.fail(msg);
            }
            if let LowTerminator::Return(op) = &block.terminator {
                if let LowOperandKind::Value(id) = op.kind {
                    let root = self.strip_copy_aliases(id);
                    if self.is_linear_tracked_root(root) {
                        let cur_state = state
                            .get(&root)
                            .copied()
                            .unwrap_or_else(|| self.initial_lin_state(root));
                        if cur_state == LinState::Borrowed(0) {
                            match self.function.signature.return_ownership {
                                ReturnOwnership::Borrowed {
                                    param_index: Some(expected_idx),
                                } => {
                                    if !self.is_borrowed_anchored_to_param(
                                        root,
                                        expected_idx,
                                        &state,
                                    ) {
                                        return self.fail(format!(
                                            "R8c borrowed return v{id} (root v{root}) in b{} is not anchored to parameter {expected_idx}",
                                            block.id
                                        ));
                                    }
                                }
                                ReturnOwnership::Owned | ReturnOwnership::Fresh
                                    if self.may_be_unretained_borrowed_call_result(
                                        root,
                                        &state,
                                        &out_states,
                                    ) =>
                                {
                                    return self.fail(format!(
                                        "R8c cannot return unretained borrowed call result v{id} (root v{root}) as {:?} in b{}",
                                        self.function.signature.return_ownership, block.id
                                    ));
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
            for succ in low_successors(&block.terminator) {
                for param in &self.function.blocks[succ as usize].params {
                    if !live_values.contains(&param.value) {
                        continue;
                    }
                    if let Some((_, op)) = param.incoming.iter().find(|(p, _)| *p == block.id) {
                        if let LowOperandKind::Value(id) = op.kind {
                            let root = self.strip_copy_aliases(id);
                            if matches!(
                                state.get(&root),
                                Some(LinState::Consumed | LinState::MaybeConsumed)
                            ) {
                                return self.fail(format!(
                                    "R8 use-after-consume of moved value v{id} (root v{root}) on edge b{}->b{} phi v{}",
                                    block.id, succ, param.value
                                ));
                            } else if let Some(owner) =
                                self.find_dangling_borrow_owner(root, &state, &out_states)
                            {
                                return self.fail(format!(
                                    "R8c dangling use of unretained borrowed value v{id} (root v{root}) after owner v{owner} was consumed on edge b{}->b{} phi v{}",
                                    block.id, succ, param.value
                                ));
                            } else if matches!(state.get(&root), Some(LinState::Severed)) {
                                return self.fail(format!(
                                    "R8c dangling use of unretained borrowed value v{id} (root v{root}) after backing parent slot may have been overwritten/severed on edge b{}->b{} phi v{}",
                                    block.id, succ, param.value
                                ));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Machine-check that every `LowTerminator::Return(op)` in a function declaring
    /// `ReturnOwnership::Fresh` produces a provably fresh (or null/`ZeroInit`) value
    /// that does not escape, get retained, weak-downgraded, self-stored, or released
    /// before returning (closing the blind-TCB `returns_fresh` summary gap).
    fn verify_fresh_return(&self) -> Result<(), String> {
        if self.function.signature.return_ownership != ReturnOwnership::Fresh {
            return Ok(());
        }
        let ret_ty = self.function.signature.return_ty;
        let ptr_ret = matches!(ret_ty, LowType::Pointer(k) if k != LowPointerKind::StructSlot)
            || (ret_ty == LowType::I64 && self.function.source_sig.return_ty.is_pointer());
        if !ptr_ret {
            return self.fail(format!(
                "R8 ReturnOwnership::Fresh requires a heap pointer return type, got {ret_ty:?} (source {:?})",
                self.function.source_sig.return_ty
            ));
        }
        for block in &self.function.blocks {
            let LowTerminator::Return(op) = &block.terminator else {
                continue;
            };
            if self.is_null_operand(op) {
                continue;
            }
            let LowOperandKind::Value(raw_id) = op.kind else {
                return self.fail(format!(
                    "R8 ReturnOwnership::Fresh rejects non-pointer constant return at b{}",
                    block.id
                ));
            };
            let mut seen_phis: HashSet<LowValueId> = HashSet::new();
            let mut saw_concrete = false;
            self.verify_value_is_fresh_at(
                raw_id,
                block.id,
                block.instructions.len(),
                &mut seen_phis,
                &mut saw_concrete,
                block.id,
            )?;
            if !saw_concrete {
                return self.fail(format!(
                    "R8 ReturnOwnership::Fresh at b{} has no concrete fresh producer",
                    block.id
                ));
            }
        }
        Ok(())
    }

    fn verify_value_is_fresh_at(
        &self,
        raw_id: LowValueId,
        use_block: BlockId,
        use_index: usize,
        seen_phis: &mut HashSet<LowValueId>,
        saw_concrete: &mut bool,
        ret_block: BlockId,
    ) -> Result<(), String> {
        let root = self.strip_copy_aliases(raw_id);
        let val = self.value(root)?;
        match val.definition {
            LowValueDefinition::ZeroInit => {
                *saw_concrete = true;
                Ok(())
            }
            LowValueDefinition::Parameter { index } => self.fail(format!(
                "R8 ReturnOwnership::Fresh cannot return parameter v{root} (index {index}) at b{ret_block}"
            )),
            LowValueDefinition::Instruction { block, index } => {
                let inst = self
                    .function
                    .blocks
                    .get(block as usize)
                    .and_then(|b| b.instructions.get(index))
                    .ok_or_else(|| {
                        Self::error(
                            self.function,
                            format!("R8 ReturnOwnership::Fresh missing defining instruction for v{root}"),
                        )
                    })?;
                if let LowOp::Copy(src) = &inst.op {
                    if self.is_null_operand(src) {
                        *saw_concrete = true;
                        return Ok(());
                    }
                }
                if !is_fresh_alloc_instruction(inst) {
                    return self.fail(format!(
                        "R8 ReturnOwnership::Fresh rejects non-fresh return value v{root} (defined at b{block}:{index}) at b{ret_block}"
                    ));
                }
                if !self.value_unescaped_from_point(
                    root,
                    block,
                    index + 1,
                    use_block,
                    use_index,
                    true,
                    true,
                ) {
                    return self.fail(format!(
                        "R8 ReturnOwnership::Fresh value v{root} may escape, be retained, weak-downgraded, or released before return at b{ret_block}"
                    ));
                }
                *saw_concrete = true;
                Ok(())
            }
            LowValueDefinition::BlockParam { block } => {
                if !seen_phis.insert(root) {
                    return Ok(());
                }
                if !self.value_unescaped_from_point(
                    root,
                    block,
                    0,
                    use_block,
                    use_index,
                    true,
                    true,
                ) {
                    return self.fail(format!(
                        "R8 ReturnOwnership::Fresh phi v{root} may escape, be retained, weak-downgraded, or released before return at b{ret_block}"
                    ));
                }
                let Some(param) = self
                    .function
                    .blocks
                    .get(block as usize)
                    .and_then(|b| b.params.iter().find(|p| p.value == root))
                else {
                    return self.fail(format!(
                        "R8 ReturnOwnership::Fresh missing block param metadata for v{root}"
                    ));
                };
                if param.incoming.is_empty() {
                    return self.fail(format!(
                        "R8 ReturnOwnership::Fresh phi v{root} has no incoming edges"
                    ));
                }
                for (pred, inc_op) in &param.incoming {
                    if self.is_null_operand(inc_op) {
                        *saw_concrete = true;
                        continue;
                    }
                    let LowOperandKind::Value(inc_id) = inc_op.kind else {
                        return self.fail(format!(
                            "R8 ReturnOwnership::Fresh phi v{root} has non-pointer constant incoming edge from b{pred}"
                        ));
                    };
                    let pred_end = self
                        .function
                        .blocks
                        .get(*pred as usize)
                        .map_or(0, |b| b.instructions.len());
                    self.verify_value_is_fresh_at(
                        inc_id,
                        *pred,
                        pred_end,
                        seen_phis,
                        saw_concrete,
                        ret_block,
                    )?;
                }
                Ok(())
            }
        }
    }

    /// Mirrors `acyclic_witness.rs::value_unconsumed_between` (`#81` Must-Fix #5):
    /// rejects any runtime consumer (`talqor_arc_release`, `talqor_task_set_awaiting`,
    /// `talqor_iter_from_list`, move-storing `ObjStorePtr`/`TypedListStorePtr`/`TypedListPushPtr`
    /// failing closed on non-const flags), `Move`/`MoveUnique` call arg, or intervening
    /// `BlockParam` phi alias between `id`'s definition and `(site_block, site_index)`.
    fn value_not_consumed_at(
        &self,
        id: LowValueId,
        site_block: BlockId,
        site_index: usize,
    ) -> bool {
        let Some(val) = self.function.values.get(id as usize) else {
            return false;
        };
        let start = match val.definition {
            LowValueDefinition::Parameter { .. } => None,
            LowValueDefinition::Instruction { block, index } => Some((block, index)),
            LowValueDefinition::ZeroInit | LowValueDefinition::BlockParam { .. } => return false,
        };
        let aliases = self.copy_alias_set(id);
        let (sb, start_idx) = match start {
            Some((block, index)) => (block, index + 1),
            None => (0, 0),
        };
        if sb == site_block {
            return self.function.blocks[sb as usize]
                .instructions
                .get(start_idx..site_index)
                .is_some_and(|slice| !slice.iter().any(|i| inst_may_consume_aliases(i, &aliases)));
        }
        let mut forward = HashSet::new();
        let mut fq = VecDeque::new();
        for succ in low_successors(&self.function.blocks[sb as usize].terminator) {
            if succ != sb && forward.insert(succ) {
                fq.push_back(succ);
            }
        }
        while let Some(cur) = fq.pop_front() {
            for succ in low_successors(&self.function.blocks[cur as usize].terminator) {
                if succ != sb && forward.insert(succ) {
                    fq.push_back(succ);
                }
            }
        }
        let mut backward = HashSet::new();
        let mut bq = VecDeque::new();
        for &pred in &self.predecessors[site_block as usize] {
            if pred != sb && backward.insert(pred) {
                bq.push_back(pred);
            }
        }
        while let Some(cur) = bq.pop_front() {
            for &pred in &self.predecessors[cur as usize] {
                if pred != sb && backward.insert(pred) {
                    bq.push_back(pred);
                }
            }
        }
        let between: BTreeSet<BlockId> = forward
            .intersection(&backward)
            .copied()
            .filter(|&b| b != site_block)
            .collect();
        let eb_loops = backward.contains(&site_block);
        if self.function.blocks[sb as usize].instructions[start_idx..]
            .iter()
            .any(|i| inst_may_consume_aliases(i, &aliases))
        {
            return false;
        }
        for &b in &between {
            if self.function.blocks[b as usize]
                .instructions
                .iter()
                .any(|i| inst_may_consume_aliases(i, &aliases))
            {
                return false;
            }
        }
        let end_insts = &self.function.blocks[site_block as usize].instructions;
        let end_limit = if eb_loops { end_insts.len() } else { site_index };
        if end_insts[..end_limit]
            .iter()
            .any(|i| inst_may_consume_aliases(i, &aliases))
        {
            return false;
        }
        for target in between.iter().copied().chain(std::iter::once(site_block)) {
            for param in &self.function.blocks[target as usize].params {
                for (pred, operand) in &param.incoming {
                    if (*pred == sb || between.contains(pred) || (eb_loops && *pred == site_block))
                        && operand_in_aliases(operand, &aliases)
                    {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn source_ty(&self, operand: &LowOperand) -> Option<&TyKind> {
        match operand.kind {
            LowOperandKind::Value(id) => self.function.source_value_types.get(id as usize),
            LowOperandKind::ConstInt(_)
            | LowOperandKind::ConstFloat(_)
            | LowOperandKind::ConstBool(_) => None,
        }
    }

    fn is_null_operand(&self, operand: &LowOperand) -> bool {
        match operand.kind {
            LowOperandKind::ConstInt(0) => true,
            LowOperandKind::Value(id) => {
                operand.ty == LowType::Unit
                    || self
                        .function
                        .values
                        .get(id as usize)
                        .is_some_and(|val| matches!(val.definition, LowValueDefinition::ZeroInit))
            }
            _ => false,
        }
    }

    fn strip_copy_aliases(&self, mut id: LowValueId) -> LowValueId {
        let mut seen = HashSet::new();
        while seen.insert(id) {
            let Some(val) = self.function.values.get(id as usize) else {
                break;
            };
            let LowValueDefinition::Instruction { block, index } = val.definition else {
                break;
            };
            let Some(inst) = self
                .function
                .blocks
                .get(block as usize)
                .and_then(|blk| blk.instructions.get(index))
            else {
                break;
            };
            match inst.op {
                LowOp::Copy(LowOperand {
                    kind: LowOperandKind::Value(src),
                    ..
                }) => id = src,
                _ => break,
            }
        }
        id
    }

    fn may_copy_alias(&self, left: &LowOperand, right: &LowOperand) -> bool {
        if operand_exact_eq(left, right) {
            return true;
        }
        match (&left.kind, &right.kind) {
            (LowOperandKind::Value(a), LowOperandKind::Value(b)) => {
                self.strip_copy_aliases(*a) == self.strip_copy_aliases(*b)
            }
            _ => false,
        }
    }

    fn copy_alias_set(&self, root: LowValueId) -> HashSet<LowValueId> {
        let canonical = self.strip_copy_aliases(root);
        self.function
            .values
            .iter()
            .filter_map(|val| (self.strip_copy_aliases(val.id) == canonical).then_some(val.id))
            .collect()
    }

    fn is_open_scc_type(&self, operand: &LowOperand) -> bool {
        if let Some(src) = self.source_ty(operand) {
            return ty_is_open_scc(src, &self.function.type_layouts);
        }
        matches!(
            operand.ty,
            LowType::Pointer(
                LowPointerKind::Opaque
                    | LowPointerKind::Dict
                    | LowPointerKind::Tuple
                    | LowPointerKind::Closure
                    | LowPointerKind::Iterator
                    | LowPointerKind::Task
                    | LowPointerKind::TaskFrame
                    | LowPointerKind::PyObject
            )
        )
    }

    fn is_leaf_operand(&self, operand: &LowOperand) -> bool {
        if matches!(
            operand.kind,
            LowOperandKind::ConstInt(_)
                | LowOperandKind::ConstFloat(_)
                | LowOperandKind::ConstBool(_)
        ) || matches!(
            operand.ty,
            LowType::I1
                | LowType::F64
                | LowType::Unit
                | LowType::Pointer(
                    LowPointerKind::String
                        | LowPointerKind::Vector
                        | LowPointerKind::Tensor
                        | LowPointerKind::Weak
                        | LowPointerKind::Exception
                )
        ) {
            return true;
        }
        let LowOperandKind::Value(id) = operand.kind else {
            return false;
        };
        if self
            .function
            .values
            .get(id as usize)
            .is_some_and(|val| matches!(val.definition, LowValueDefinition::ZeroInit))
        {
            return true;
        }
        self.source_ty(operand)
            .is_some_and(|src| self.ty_is_leaf(src, &mut HashSet::new()))
    }

    fn ty_is_leaf(&self, ty: &TyKind, active: &mut HashSet<String>) -> bool {
        if !self.type_sccs.is_leaf_ty(ty) {
            return false;
        }
        match ty {
            TyKind::Int64
            | TyKind::Float64
            | TyKind::Bool
            | TyKind::String
            | TyKind::Exception
            | TyKind::Vector
            | TyKind::Tensor
            | TyKind::None
            | TyKind::Void => true,
            TyKind::Nullable(inner) | TyKind::List(inner) => self.ty_is_leaf(inner, active),
            TyKind::Any
            | TyKind::Object
            | TyKind::Dict
            | TyKind::Tuple
            | TyKind::Closure
            | TyKind::Func { .. }
            | TyKind::Iterator
            | TyKind::Task
            | TyKind::PyObject => false,
            TyKind::Class(name) | TyKind::Enum(name) => {
                if !active.insert(name.clone()) {
                    return false;
                }
                let ok = self
                    .function
                    .type_layouts
                    .get(name)
                    .is_some_and(|layout| (layout.flags & crate::runtime::META_MAY_CYCLE) == 0);
                active.remove(name);
                ok
            }
        }
    }

    fn strictly_dominates(
        &self,
        def_block: BlockId,
        def_index: usize,
        site_block: BlockId,
        site_index: usize,
    ) -> bool {
        if def_block == site_block {
            def_index < site_index
        } else {
            self.dominators[site_block as usize].contains(&def_block)
        }
    }

    fn operand_defined_strictly_before(
        &self,
        operand: &LowOperand,
        ref_block: BlockId,
        ref_index: usize,
    ) -> bool {
        let LowOperandKind::Value(raw_id) = operand.kind else {
            return true;
        };
        let id = self.strip_copy_aliases(raw_id);
        let Some(val) = self.function.values.get(id as usize) else {
            return false;
        };
        match val.definition {
            LowValueDefinition::Parameter { .. } | LowValueDefinition::ZeroInit => true,
            LowValueDefinition::BlockParam { block } => {
                self.dominators[ref_block as usize].contains(&block)
            }
            LowValueDefinition::Instruction { block, index } => {
                self.strictly_dominates(block, index, ref_block, ref_index)
            }
        }
    }

    fn value_unescaped_between(
        &self,
        root: LowValueId,
        start: Option<(BlockId, usize)>,
        end_block: BlockId,
        end_index: usize,
        allow_write_in_place: bool,
    ) -> bool {
        let (sb, start_idx) = match start {
            Some((block, index)) => (block, index + 1),
            None => (0, 0),
        };
        self.value_unescaped_from_point(
            root,
            sb,
            start_idx,
            end_block,
            end_index,
            allow_write_in_place,
            false,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn value_unescaped_from_point(
        &self,
        root: LowValueId,
        sb: BlockId,
        start_idx: usize,
        end_block: BlockId,
        end_index: usize,
        allow_write_in_place: bool,
        allow_fresh_return_helpers: bool,
    ) -> bool {
        let aliases = self.copy_alias_set(root);
        let inst_escapes = |inst: &LowInstruction| -> bool {
            if allow_fresh_return_helpers && is_non_escaping_fresh_return_use(inst, &aliases) {
                return false;
            }
            inst_may_escape_or_alias_or_retain(inst, &aliases, allow_write_in_place)
        };
        if sb == end_block {
            return self.function.blocks[sb as usize]
                .instructions
                .get(start_idx..end_index)
                .is_some_and(|slice| !slice.iter().any(inst_escapes));
        }

        let mut forward = HashSet::new();
        let mut fq = VecDeque::new();
        for succ in low_successors(&self.function.blocks[sb as usize].terminator) {
            if succ != sb && forward.insert(succ) {
                fq.push_back(succ);
            }
        }
        while let Some(cur) = fq.pop_front() {
            for succ in low_successors(&self.function.blocks[cur as usize].terminator) {
                if succ != sb && forward.insert(succ) {
                    fq.push_back(succ);
                }
            }
        }

        let mut backward = HashSet::new();
        let mut bq = VecDeque::new();
        for &pred in &self.predecessors[end_block as usize] {
            if pred != sb && backward.insert(pred) {
                bq.push_back(pred);
            }
        }
        while let Some(cur) = bq.pop_front() {
            for &pred in &self.predecessors[cur as usize] {
                if pred != sb && backward.insert(pred) {
                    bq.push_back(pred);
                }
            }
        }

        let between = forward
            .intersection(&backward)
            .copied()
            .filter(|&b| b != end_block)
            .collect::<BTreeSet<_>>();
        let eb_loops = backward.contains(&end_block);

        if self.function.blocks[sb as usize].instructions[start_idx..]
            .iter()
            .any(inst_escapes)
        {
            return false;
        }
        for &b in &between {
            if self.function.blocks[b as usize]
                .instructions
                .iter()
                .any(inst_escapes)
            {
                return false;
            }
        }
        let end_insts = &self.function.blocks[end_block as usize].instructions;
        let end_limit = if eb_loops { end_insts.len() } else { end_index };
        if end_insts[..end_limit].iter().any(inst_escapes) {
            return false;
        }
        for target in between.iter().copied().chain(std::iter::once(end_block)) {
            for param in &self.function.blocks[target as usize].params {
                for (pred, operand) in &param.incoming {
                    if (*pred == sb
                        || between.contains(pred)
                        || (eb_loops && *pred == end_block))
                        && operand_in_aliases(operand, &aliases)
                    {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn value(&self, id: LowValueId) -> Result<&LowValue, String> {
        self.function
            .values
            .get(id as usize)
            .ok_or_else(|| Self::error(self.function, format!("missing value v{id}")))
    }

    fn proof(&self, id: LowProofId) -> Result<&LowProof, String> {
        self.function
            .proofs
            .get(id as usize)
            .ok_or_else(|| Self::error(self.function, format!("missing proof p{id}")))
    }

    fn effect(&self, id: MidEffectId) -> Result<&LowEffectValue, String> {
        self.function
            .effects
            .get(id as usize)
            .ok_or_else(|| Self::error(self.function, format!("missing effect e{id}")))
    }

    fn fail<T>(&self, message: impl Into<String>) -> Result<T, String> {
        Err(Self::error(self.function, message))
    }

    fn error(function: &LowFunction, message: impl Into<String>) -> String {
        format!("LowMIR verify '{}': {}", function.name, message.into())
    }
}

#[derive(Debug, Clone, Copy)]
enum UseSite {
    Instruction(BlockId, usize),
    Terminator(BlockId),
}

impl UseSite {
    fn block(self) -> BlockId {
        match self {
            Self::Instruction(block, _) | Self::Terminator(block) => block,
        }
    }

    fn display(self) -> String {
        match self {
            Self::Instruction(block, index) => format!("b{block}:{index}"),
            Self::Terminator(block) => format!("b{block} terminator"),
        }
    }
}

enum AcyclicStoreValue {
    Operand {
        value: LowOperand,
        dynamic_tag: Option<LowOperand>,
        untagged_i64_payload: bool,
        const_leaf_tag_overrides_any: bool,
    },
    /// Split tag-commit setter (`talqor_obj_set_tag` / `talqor_closure_set_env_tag`):
    /// valid only for `LeafVal` when the tag operand is a compile-time non-cycle-capable leaf tag.
    TagCommit(LowOperand),
}

fn is_borrowed_runtime_getter(name: &str) -> bool {
    matches!(
        name,
        "talqor_task_get_local_ptr" | "talqor_task_get_awaiting"
    )
}

fn is_known_leaf_runtime_tag(tag: i64) -> bool {
    matches!(
        tag,
        crate::runtime::TAG_INT
            | crate::runtime::TAG_FLOAT
            | crate::runtime::TAG_BOOL
            | crate::runtime::TAG_STRING
            | crate::runtime::TAG_NONE
            | crate::runtime::TAG_VECTOR
            | crate::runtime::TAG_TENSOR
            | crate::runtime::TAG_WEAK
    )
}

fn acyclic_store_site(instruction: &LowInstruction) -> Option<(LowOperand, AcyclicStoreValue, bool)> {
    match &instruction.op {
        LowOp::Call {
            callee: LowCallee::Runtime(name),
            args,
            ..
        } => match name.as_str() {
            "talqor_intrinsic_obj_store_ptr"
            | "talqor_intrinsic_typed_list_store_ptr"
            | "talqor_list_set"
            | "talqor_tuple_set"
            | "talqor_task_set_local_ptr"
                if args.len() > 3 =>
            {
                Some((
                    args[0].clone(),
                    AcyclicStoreValue::Operand {
                        value: args[3].clone(),
                        dynamic_tag: Some(args[2].clone()),
                        untagged_i64_payload: false,
                        const_leaf_tag_overrides_any: false,
                    },
                    false,
                ))
            }
            "talqor_dict_set" if args.len() > 3 => Some((
                args[0].clone(),
                AcyclicStoreValue::Operand {
                    value: args[3].clone(),
                    dynamic_tag: None,
                    untagged_i64_payload: true,
                    const_leaf_tag_overrides_any: false,
                },
                false,
            )),
            "talqor_intrinsic_obj_store_any" if args.len() > 3 => Some((
                args[0].clone(),
                AcyclicStoreValue::Operand {
                    value: args[2].clone(),
                    dynamic_tag: Some(args[3].clone()),
                    untagged_i64_payload: false,
                    const_leaf_tag_overrides_any: true,
                },
                false,
            )),
            "talqor_typed_list_push_ptr" | "talqor_list_push" | "talqor_append"
                if args.len() > 2 =>
            {
                Some((
                    args[0].clone(),
                    AcyclicStoreValue::Operand {
                        value: args[2].clone(),
                        dynamic_tag: Some(args[1].clone()),
                        untagged_i64_payload: false,
                        const_leaf_tag_overrides_any: false,
                    },
                    false,
                ))
            }
            "talqor_intrinsic_list_push_reserved" | "talqor_task_set_result_i64"
                if args.len() > 2 =>
            {
                Some((
                    args[0].clone(),
                    AcyclicStoreValue::Operand {
                        value: args[2].clone(),
                        dynamic_tag: None,
                        untagged_i64_payload: true,
                        const_leaf_tag_overrides_any: false,
                    },
                    false,
                ))
            }
            "talqor_task_set_awaiting" if args.len() > 1 => Some((
                args[0].clone(),
                AcyclicStoreValue::Operand {
                    value: args[1].clone(),
                    dynamic_tag: None,
                    untagged_i64_payload: args[1].ty == LowType::I64,
                    const_leaf_tag_overrides_any: false,
                },
                false,
            )),
            "talqor_obj_set_tag" | "talqor_closure_set_env_tag" if args.len() > 2 => Some((
                args[0].clone(),
                AcyclicStoreValue::TagCommit(args[2].clone()),
                false,
            )),
            "talqor_typed_list_fill_i64" if args.len() > 1 => Some((
                LowOperand {
                    ty: instruction.ty,
                    kind: LowOperandKind::Value(instruction.result),
                },
                AcyclicStoreValue::Operand {
                    value: args[1].clone(),
                    dynamic_tag: Some(args[0].clone()),
                    untagged_i64_payload: false,
                    const_leaf_tag_overrides_any: false,
                },
                true,
            )),
            "talqor_list_fill_dynamic" if args.len() > 1 => Some((
                LowOperand {
                    ty: instruction.ty,
                    kind: LowOperandKind::Value(instruction.result),
                },
                AcyclicStoreValue::Operand {
                    value: args[1].clone(),
                    dynamic_tag: None,
                    untagged_i64_payload: true,
                    const_leaf_tag_overrides_any: false,
                },
                true,
            )),
            _ => None,
        },
        LowOp::Task(TaskOp::FrameStore { frame, value, .. }) => Some((
            frame.clone(),
            AcyclicStoreValue::Operand {
                value: value.clone(),
                dynamic_tag: None,
                untagged_i64_payload: value.ty == LowType::I64,
                const_leaf_tag_overrides_any: false,
            },
            false,
        )),
        LowOp::BufferPushUnchecked { buffer, value, .. } => Some((
            buffer.clone(),
            AcyclicStoreValue::Operand {
                value: value.clone(),
                dynamic_tag: None,
                untagged_i64_payload: false,
                const_leaf_tag_overrides_any: false,
            },
            false,
        )),
        _ => None,
    }
}

fn is_known_allocator_runtime(name: &str) -> bool {
    matches!(
        name,
        "talqor_intrinsic_obj_alloc_fixed"
            | "talqor_obj_alloc_meta"
            | "talqor_obj_new"
            | "talqor_list_new"
            | "talqor_list_with_capacity"
            | "talqor_typed_list_with_capacity"
            | "talqor_typed_list_fill_i64"
            | "talqor_typed_list_fill_f64"
            | "talqor_list_fill_dynamic"
            | "talqor_dict_new"
            | "talqor_tuple_new"
            | "talqor_closure_new"
            | "talqor_intrinsic_struct_box"
    )
}

fn is_known_fresh_runtime(name: &str) -> bool {
    is_known_allocator_runtime(name)
        || matches!(
            name,
            "talqor_vec_new"
                | "talqor_list_clone_to_dynamic"
                | "talqor_list_clone_to_typed"
                | "talqor_str_byte_slice"
                | "talqor_str_byte_slice_checked"
                | "talqor_str_char_at"
        )
}

fn is_non_escaping_fresh_return_use(
    instruction: &LowInstruction,
    aliases: &HashSet<LowValueId>,
) -> bool {
    let LowOp::Call {
        callee: LowCallee::Runtime(name),
        args,
        ..
    } = &instruction.op
    else {
        return false;
    };
    let sole_recv = args
        .first()
        .is_some_and(|arg| operand_in_aliases(arg, aliases))
        && !args[1..].iter().any(|arg| operand_in_aliases(arg, aliases));
    sole_recv
        && matches!(
            name.as_str(),
            "talqor_typed_list_push_i64"
                | "talqor_typed_list_push_f64"
                | "talqor_typed_list_push_ptr"
                | "talqor_list_set"
                | "talqor_list_set_f64"
                | "talqor_append"
                | "talqor_intrinsic_list_len_known"
                | "talqor_list_len"
        )
}

fn is_fresh_alloc_instruction(instruction: &LowInstruction) -> bool {
    if matches!(instruction.op, LowOp::ImmortalStringLiteral(_)) {
        return false;
    }
    if matches!(instruction.effect, LowEffectKind::Allocate) {
        return true;
    }
    match &instruction.op {
        LowOp::Call { callee, abi, .. } => match callee {
            LowCallee::Runtime(name) => {
                !is_borrowed_runtime_getter(name) && is_known_fresh_runtime(name)
            }
            LowCallee::Direct(_) | LowCallee::Virtual { .. } => {
                abi.returns_fresh && matches!(abi.return_ownership, ReturnOwnership::Fresh)
            }
            LowCallee::Closure(_) => false,
        },
        _ => false,
    }
}

fn inst_may_consume_aliases(instruction: &LowInstruction, aliases: &HashSet<LowValueId>) -> bool {
    if let LowOp::ArcRelease { value, .. } = &instruction.op {
        return operand_in_aliases(value, aliases);
    }
    let LowOp::Call { callee, args, abi } = &instruction.op else {
        return false;
    };
    if let LowCallee::Runtime(name) = callee {
        match name.as_str() {
            "talqor_arc_release" | "talqor_task_set_awaiting" => {
                if args.get(1).is_some_and(|a| operand_in_aliases(a, aliases)) {
                    return true;
                }
            }
            "talqor_iter_from_list" => {
                if args.first().is_some_and(|a| operand_in_aliases(a, aliases)) {
                    return true;
                }
            }
            "talqor_intrinsic_obj_store_ptr" | "talqor_intrinsic_typed_list_store_ptr" => {
                let moves = !matches!(
                    args.get(4).map(|a| &a.kind),
                    Some(LowOperandKind::ConstInt(f)) if (*f & 1) != 0
                );
                if moves && args.get(3).is_some_and(|a| operand_in_aliases(a, aliases)) {
                    return true;
                }
            }
            "talqor_intrinsic_obj_store_any" => {
                let moves = !matches!(
                    args.get(4).map(|a| &a.kind),
                    Some(LowOperandKind::ConstInt(f)) if (*f & 1) != 0
                );
                if moves && args.get(2).is_some_and(|a| operand_in_aliases(a, aliases)) {
                    return true;
                }
            }
            "talqor_typed_list_push_ptr" => {
                let moves = !matches!(
                    args.get(3).map(|a| &a.kind),
                    Some(LowOperandKind::ConstInt(f)) if (*f & 1) != 0
                );
                if moves && args.get(2).is_some_and(|a| operand_in_aliases(a, aliases)) {
                    return true;
                }
            }
            _ => {}
        }
    }
    for (idx, arg) in args.iter().enumerate() {
        if operand_in_aliases(arg, aliases)
            && matches!(
                abi.param_ownership.get(idx).copied(),
                Some(ParamOwnership::Move | ParamOwnership::MoveUnique)
            )
        {
            return true;
        }
    }
    false
}

fn operand_in_aliases(operand: &LowOperand, aliases: &HashSet<LowValueId>) -> bool {
    matches!(operand.kind, LowOperandKind::Value(id) if aliases.contains(&id))
}

fn inst_may_escape_or_alias_or_retain(
    instruction: &LowInstruction,
    aliases: &HashSet<LowValueId>,
    allow_write_in_place: bool,
) -> bool {
    match &instruction.op {
        LowOp::Copy(_)
        | LowOp::Binary { .. }
        | LowOp::Unary { .. }
        | LowOp::Load { .. }
        | LowOp::Guard { .. }
        | LowOp::Assume { .. }
        | LowOp::SliceGuard { .. }
        | LowOp::SliceLoadUnchecked { .. }
        | LowOp::VectorGetChecked { .. }
        | LowOp::VectorLoadUnchecked { .. }
        | LowOp::ListGetChecked { .. }
        | LowOp::ListLoadUnchecked { .. }
        | LowOp::BufferLoadUnchecked { .. }
        | LowOp::BufferAlloc { .. }
        | LowOp::Text(TextOp::New { .. } | TextOp::Len { .. })
        | LowOp::Task(TaskOp::FrameLoad { .. })
        | LowOp::FunctionAddress(_)
        | LowOp::Print { .. }
        | LowOp::StringLiteral(_)
        | LowOp::ImmortalStringLiteral(_)
        | LowOp::StackSlotAddr { .. }
        | LowOp::ReleaseStackSlot { .. } => false,
        LowOp::ArcRelease { value, .. } => operand_in_aliases(value, aliases),
        LowOp::Store { address, value, .. } => {
            operand_in_aliases(value, aliases)
                || (!allow_write_in_place && operand_in_aliases(address, aliases))
        }
        LowOp::BufferPushUnchecked { buffer, value, .. } => {
            operand_in_aliases(value, aliases)
                || (!allow_write_in_place && operand_in_aliases(buffer, aliases))
        }
        LowOp::BufferMaterialize { buffer, .. } => operand_in_aliases(buffer, aliases),
        LowOp::Text(TextOp::AppendBytes { sink, .. } | TextOp::Clear { sink } | TextOp::Finish { sink }) => {
            operand_in_aliases(sink, aliases)
        }
        LowOp::Text(
            TextOp::AppendInt { sink, value }
            | TextOp::AppendFloat { sink, value }
            | TextOp::AppendBool { sink, value },
        ) => operand_in_aliases(sink, aliases) || operand_in_aliases(value, aliases),
        LowOp::Task(TaskOp::ReadyValue { value }) => operand_in_aliases(value, aliases),
        LowOp::Task(TaskOp::Poll { task }) => operand_in_aliases(task, aliases),
        LowOp::Task(TaskOp::FrameStore { frame, value, .. }) => {
            operand_in_aliases(value, aliases)
                || (!allow_write_in_place && operand_in_aliases(frame, aliases))
        }
        LowOp::StringFrom { value, .. } => operand_in_aliases(value, aliases),
        LowOp::StringConcat { left, right } | LowOp::Power { left, right, .. } => {
            operand_in_aliases(left, aliases) || operand_in_aliases(right, aliases)
        }
        LowOp::Call { callee, args, abi } => {
            if let LowCallee::Closure(closure) = callee {
                if operand_in_aliases(closure, aliases) {
                    return true;
                }
            }
            if let LowCallee::Virtual { receiver, .. } = callee {
                if operand_in_aliases(receiver, aliases) {
                    return true;
                }
            }
            if let LowCallee::Runtime(name) = callee {
                if matches!(
                    name.as_str(),
                    "talqor_arc_retain"
                        | "talqor_weak_downgrade"
                        | "talqor_arc_release"
                        | "talqor_obj_store_weak"
                        | "talqor_weak_store"
                ) && args.iter().any(|arg| operand_in_aliases(arg, aliases))
                {
                    return true;
                }
                // Exempt `args[0]` (receiver) only for `i64`-erased intrinsic loads/stores
                // (never `args[3]` `new_ptr` or any other argument slot, `#43` §1).
                let is_readonly_recv_intrinsic = matches!(
                    name.as_str(),
                    "talqor_intrinsic_mem_load_i64"
                        | "talqor_intrinsic_mem_load_f64"
                        | "talqor_intrinsic_obj_load_ptr"
                        | "talqor_intrinsic_typed_list_load_i64"
                        | "talqor_intrinsic_typed_list_load_f64"
                        | "talqor_intrinsic_typed_list_load_ptr"
                );
                let is_write_recv_intrinsic = matches!(
                    name.as_str(),
                    "talqor_intrinsic_obj_store_ptr"
                        | "talqor_intrinsic_obj_store_any"
                        | "talqor_intrinsic_typed_list_store_ptr"
                        | "talqor_intrinsic_mem_store_i64"
                        | "talqor_intrinsic_mem_store_f64"
                        | "talqor_intrinsic_typed_list_store_i64"
                        | "talqor_intrinsic_typed_list_store_f64"
                        | "talqor_list_set"
                        | "talqor_list_set_f64"
                        | "talqor_tuple_set"
                );
                if is_readonly_recv_intrinsic || is_write_recv_intrinsic {
                    if args.iter().skip(1).any(|arg| operand_in_aliases(arg, aliases)) {
                        return true;
                    }
                    if is_write_recv_intrinsic
                        && !allow_write_in_place
                        && args.first().is_some_and(|arg| operand_in_aliases(arg, aliases))
                    {
                        return true;
                    }
                    return false;
                }
            }
            for (index, arg) in args.iter().enumerate() {
                if !operand_in_aliases(arg, aliases) {
                    continue;
                }
                let returns_borrowed_alias = matches!(
                    abi.return_ownership,
                    ReturnOwnership::Borrowed { param_index: None }
                ) || matches!(
                    abi.return_ownership,
                    ReturnOwnership::Borrowed { param_index: Some(ret_idx) } if ret_idx == index
                );
                if returns_borrowed_alias {
                    return true;
                }
                let access = abi.argument_access.get(index).copied();
                let ownership = abi.param_ownership.get(index).copied();
                let safe = match (ownership, access) {
                    (
                        Some(ParamOwnership::Borrowed),
                        Some(ArgumentAccess::None | ArgumentAccess::Read),
                    ) => true,
                    (
                        Some(ParamOwnership::Borrowed),
                        Some(ArgumentAccess::Write | ArgumentAccess::ReadWrite),
                    ) => allow_write_in_place,
                    // `ParamOwnership::None` (e.g. `i64`-erased runtime ABI slots) and
                    // `Move` / `MoveUnique` / `Capture` must be treated conservatively as
                    // potentially escaping, retaining, or consuming the heap alias.
                    _ => false,
                };
                if !safe {
                    return true;
                }
            }
            false
        }
    }
}

fn ty_is_open_scc(ty: &TyKind, layouts: &BTreeMap<String, MirTypeLayout>) -> bool {
    match ty.non_null() {
        TyKind::Any
        | TyKind::Object
        | TyKind::Dict
        | TyKind::Tuple
        | TyKind::Closure
        | TyKind::Func { .. }
        | TyKind::Iterator
        | TyKind::Task
        | TyKind::PyObject => true,
        TyKind::List(elem) => ty_is_open_scc(elem, layouts),
        TyKind::Class(name) | TyKind::Enum(name) => match layouts.get(name) {
            None => true,
            Some(layout) => (layout.flags & crate::runtime::META_HAS_DYNAMIC_TAGS) != 0,
        },
        _ => false,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LinState {
    Owned(u16),
    Borrowed(u16),
    Severed,
    Consumed,
    MaybeConsumed,
}

impl LinState {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (a, b) if a == b => a,
            (Self::Consumed | Self::MaybeConsumed, _)
            | (_, Self::Consumed | Self::MaybeConsumed) => Self::MaybeConsumed,
            (Self::Severed, _) | (_, Self::Severed) => Self::Severed,
            (Self::Owned(a), Self::Owned(b)) => Self::Owned(a.min(b)),
            (Self::Borrowed(a), Self::Borrowed(b)) => Self::Borrowed(a.min(b)),
            (Self::Owned(a), Self::Borrowed(b)) | (Self::Borrowed(b), Self::Owned(a)) => {
                // `Owned(a)` holds `a` consumable owned refs; `Borrowed(b)` holds 1 borrowed ref
                // plus `b` consumable retained refs. On both incoming paths at least `min(a, b)`
                // consumable refs exist; downgrading to `Owned(k)` when `k >= 1` is strictly more
                // conservative on post-consume uses (`Consumed` vs `Borrowed(0)`) and preserves
                // exact lattice associativity, commutativity, and finite-height monotonicity.
                let k = a.min(b);
                if k >= 1 {
                    Self::Owned(k)
                } else {
                    Self::Borrowed(0)
                }
            }
        }
    }
}

fn visit_low_op_operands(op: &LowOp, f: &mut impl FnMut(&LowOperand)) {
    match op {
        LowOp::Copy(v)
        | LowOp::Unary { operand: v, .. }
        | LowOp::Load { address: v, .. }
        | LowOp::Guard { condition: v, .. }
        | LowOp::Assume { condition: v }
        | LowOp::BufferAlloc { capacity: v, .. }
        | LowOp::BufferMaterialize { buffer: v, .. }
        | LowOp::Print { value: v, .. }
        | LowOp::StringFrom { value: v, .. }
        | LowOp::ArcRelease { value: v, .. } => f(v),
        LowOp::Binary { left: a, right: b, .. }
        | LowOp::Store {
            address: a,
            value: b,
            ..
        }
        | LowOp::SliceLoadUnchecked {
            slice: a, index: b, ..
        }
        | LowOp::VectorGetChecked {
            vector: a,
            index: b,
            ..
        }
        | LowOp::VectorLoadUnchecked {
            vector: a,
            index: b,
            ..
        }
        | LowOp::ListGetChecked {
            list: a, index: b, ..
        }
        | LowOp::ListLoadUnchecked {
            list: a, index: b, ..
        }
        | LowOp::BufferPushUnchecked {
            buffer: a,
            value: b,
            ..
        }
        | LowOp::BufferLoadUnchecked {
            buffer: a,
            index: b,
            ..
        }
        | LowOp::StringConcat { left: a, right: b }
        | LowOp::Power {
            left: a, right: b, ..
        } => {
            f(a);
            f(b);
        }
        LowOp::SliceGuard {
            base, start, end, ..
        } => {
            f(base);
            f(start);
            f(end);
        }
        LowOp::Text(text) => match text {
            TextOp::New { capacity: v }
            | TextOp::AppendBytes { sink: v, .. }
            | TextOp::Len { sink: v }
            | TextOp::Clear { sink: v }
            | TextOp::Finish { sink: v } => f(v),
            TextOp::AppendInt { sink, value }
            | TextOp::AppendFloat { sink, value }
            | TextOp::AppendBool { sink, value } => {
                f(sink);
                f(value);
            }
        },
        LowOp::Task(task) => match task {
            TaskOp::ReadyValue { value: v } | TaskOp::Poll { task: v } => f(v),
            TaskOp::FrameLoad { frame, slot, .. } => {
                f(frame);
                f(slot);
            }
            TaskOp::FrameStore {
                frame, slot, value, ..
            } => {
                f(frame);
                f(slot);
                f(value);
            }
        },
        LowOp::Call { callee, args, .. } => {
            if let LowCallee::Closure(c) = callee {
                f(c);
            } else if let LowCallee::Virtual { receiver, .. } = callee {
                f(receiver);
            }
            for arg in args {
                f(arg);
            }
        }
        LowOp::FunctionAddress(_)
        | LowOp::StringLiteral(_)
        | LowOp::ImmortalStringLiteral(_)
        | LowOp::StackSlotAddr { .. }
        | LowOp::ReleaseStackSlot { .. } => {}
    }
}

fn visit_low_term_operands(term: &LowTerminator, f: &mut impl FnMut(&LowOperand)) {
    match term {
        LowTerminator::Return(v) => f(v),
        LowTerminator::Branch { cond, .. } => f(cond),
        LowTerminator::ReturnVoid | LowTerminator::Goto(_) => {}
    }
}

fn low_op_may_mutate_length(op: &LowOp) -> bool {
    match op {
        LowOp::Copy(_)
        | LowOp::Binary { .. }
        | LowOp::Unary { .. }
        | LowOp::Load { .. }
        | LowOp::Guard { .. }
        | LowOp::Assume { .. }
        | LowOp::SliceGuard { .. }
        | LowOp::SliceLoadUnchecked { .. }
        | LowOp::VectorGetChecked { .. }
        | LowOp::VectorLoadUnchecked { .. }
        | LowOp::ListGetChecked { .. }
        | LowOp::ListLoadUnchecked { .. }
        | LowOp::BufferLoadUnchecked { .. }
        | LowOp::BufferAlloc { .. }
        | LowOp::FunctionAddress(_)
        | LowOp::Print { .. }
        | LowOp::StringFrom { .. }
        | LowOp::StringConcat { .. }
        | LowOp::StringLiteral(_)
        | LowOp::ImmortalStringLiteral(_)
        | LowOp::Power { .. }
        | LowOp::Text(_)
        | LowOp::StackSlotAddr { .. }
        | LowOp::ArcRelease { .. }
        | LowOp::ReleaseStackSlot { .. } => false,
        LowOp::Call {
            callee: LowCallee::Runtime(name),
            ..
        } => match name.as_str() {
            "talqor_intrinsic_mem_store_i64"
            | "talqor_intrinsic_mem_store_f64"
            | "talqor_intrinsic_obj_store_ptr"
            | "talqor_intrinsic_obj_store_any"
            | "talqor_intrinsic_typed_list_store_i64"
            | "talqor_intrinsic_typed_list_store_f64"
            | "talqor_intrinsic_typed_list_store_ptr"
            | "talqor_intrinsic_mem_load_i64"
            | "talqor_intrinsic_mem_load_f64"
            | "talqor_intrinsic_obj_load_ptr"
            | "talqor_intrinsic_typed_list_load_i64"
            | "talqor_intrinsic_typed_list_load_f64"
            | "talqor_intrinsic_typed_list_load_ptr"
            | "talqor_intrinsic_list_len_known"
            | "talqor_intrinsic_vector_len_known"
            | "talqor_list_len"
            | "talqor_vec_len"
            | "talqor_list_set"
            | "talqor_list_set_f64"
            | "talqor_obj_set"
            | "talqor_obj_set_f64"
            | "talqor_obj_set_tag"
            | "talqor_arc_retain"
            | "talqor_arc_release"
            | "talqor_gc_collect"
            | "talqor_gc_collect_if_pending"
            | "talqor_sscc_oracle_bind"
            | "talqor_sscc_oracle_snapshot" => false,
            other => !matches!(
                classify_runtime_call(other),
                RuntimeEffect::Pure | RuntimeEffect::ReadOnly | RuntimeEffect::AllocOnly
            ),
        },
        LowOp::Store { .. }
        | LowOp::BufferPushUnchecked { .. }
        | LowOp::BufferMaterialize { .. }
        | LowOp::Task(_)
        | LowOp::Call { .. } => true,
    }
}

fn concrete_type_discriminant(ty: &TyKind, layouts: &BTreeMap<String, MirTypeLayout>) -> Option<u8> {
    if ty_is_open_scc(ty, layouts) {
        return None;
    }
    match ty.non_null() {
        TyKind::Int64 => Some(0),
        TyKind::Float64 => Some(1),
        TyKind::Bool => Some(2),
        TyKind::String => Some(3),
        TyKind::None => Some(4),
        TyKind::Void => Some(5),
        TyKind::Exception => Some(6),
        TyKind::Vector => Some(7),
        TyKind::Tensor => Some(8),
        TyKind::Class(_) => Some(9),
        TyKind::List(_) => Some(10),
        TyKind::Enum(_) => Some(11),
        _ => None,
    }
}

/// Returns `true` iff `sub == sup` or walking `layouts[cur].super_class` reaches
/// `sup` along a valid acyclic reference-class inheritance chain.
pub(crate) fn is_class_subtype_or_eq(
    sub: &str,
    sup: &str,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> bool {
    if sub == sup {
        return true;
    }
    let Some(sub_layout) = layouts.get(sub) else {
        return false;
    };
    let Some(sup_layout) = layouts.get(sup) else {
        return false;
    };
    if sub_layout.is_structure || sup_layout.is_structure {
        return false;
    }
    let mut cur = sub;
    let mut visited = HashSet::new();
    visited.insert(cur);
    while let Some(next) = layouts
        .get(cur)
        .and_then(|l| l.super_class.as_deref())
    {
        if next == sup {
            return true;
        }
        if !visited.insert(next) {
            return false;
        }
        cur = next;
    }
    false
}

/// Fail-closed overlap test for `NullOrDisjointTypes`: returns `true` if `a` and `b`
/// can refer to the same runtime instance (equal, one is a subtype of the other, or
/// either has missing/malformed/cyclic layout metadata).
pub(crate) fn classes_may_overlap(
    a: &str,
    b: &str,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> bool {
    if a == b {
        return true;
    }
    let (Some(la), Some(lb)) = (layouts.get(a), layouts.get(b)) else {
        return true;
    };
    let has_valid_acyclic_chain = |start: &str| -> bool {
        let mut cur = start;
        let mut seen = HashSet::new();
        seen.insert(cur);
        while let Some(next) = layouts.get(cur).and_then(|l| l.super_class.as_deref()) {
            if !layouts.contains_key(next) || !seen.insert(next) {
                return false;
            }
            cur = next;
        }
        true
    };
    if !has_valid_acyclic_chain(a) || !has_valid_acyclic_chain(b) {
        return true;
    }
    if la.is_structure || lb.is_structure {
        return false;
    }
    is_class_subtype_or_eq(a, b, layouts) || is_class_subtype_or_eq(b, a, layouts)
}

/// ADR 0015 §5.1 (`#95` #1): under one-way `(v_Base, v_Sub)` edges in `G_T`, a store
/// `u.f = v` through a `Base`-typed receiver can execute on any concrete subtype `R' <=: Base`.
/// `DiffScc` is sound iff `val_scc != SCC_ID_UNIVERSAL` and every concrete subtype `R' <=: T_rx`
/// satisfies `scc_id(R') != SCC_ID_UNIVERSAL` and `!(is_cyclic(R') && val_cyc && scc_id(R') == val_scc)`.
pub(crate) fn receiver_subtypes_safe_for_diff_scc(
    rx_ty: Option<&TyKind>,
    val_scc: SccId,
    val_cyc: bool,
    layouts: &BTreeMap<String, MirTypeLayout>,
    sccs: &TypeSccGraph,
) -> bool {
    if val_scc == SCC_ID_UNIVERSAL {
        return false;
    }
    let Some(ty) = rx_ty else {
        return false;
    };
    match ty.non_null() {
        TyKind::Class(base_name) => {
            if !layouts.contains_key(base_name) {
                return false;
            }
            for candidate in layouts.keys() {
                if is_class_subtype_or_eq(candidate, base_name, layouts) {
                    let (r_scc, r_cyc) = sccs.scc_of_class(candidate);
                    if r_scc == SCC_ID_UNIVERSAL || (r_cyc && val_cyc && r_scc == val_scc) {
                        return false;
                    }
                }
            }
            true
        }
        // `list[T]` is strictly invariant in Talqor; other closed non-class types have no subtypes.
        _ => true,
    }
}

/// Resolves a byte offset inside `layout` to the exact strong typed `ArcPtr` leaf field,
/// recursively flattening `MirFieldStorageKind::InlineStruct` containers (which have
/// `header_bytes == 0`, so nested field offsets are relative to the inline struct's
/// `byte_offset`). Rejects `WeakPtr`, `DynamicAny`, `EnumPayload`, scalars, dynamic-tagged
/// structs, cyclic struct chains, and unmapped offsets (fail-closed `None`).
fn resolve_strong_field_at_byte_offset<'a>(
    layout: &'a MirTypeLayout,
    target_byte_offset: i64,
    layouts: &'a BTreeMap<String, MirTypeLayout>,
    active: &mut HashSet<&'a str>,
) -> Option<&'a MirFieldLayout> {
    if target_byte_offset < 0 {
        return None;
    }
    for field in &layout.fields {
        match &field.storage {
            MirFieldStorageKind::InlineStruct {
                struct_name,
                byte_size,
                ..
            } => {
                let Some(end) = field.byte_offset.checked_add(*byte_size as i64) else {
                    continue;
                };
                if target_byte_offset >= field.byte_offset && target_byte_offset < end {
                    let sub = layouts.get(struct_name)?;
                    if !sub.is_structure
                        || (sub.flags & crate::runtime::META_HAS_DYNAMIC_TAGS) != 0
                        || !active.insert(struct_name.as_str())
                    {
                        return None;
                    }
                    let found = resolve_strong_field_at_byte_offset(
                        sub,
                        target_byte_offset - field.byte_offset,
                        layouts,
                        active,
                    );
                    active.remove(struct_name.as_str());
                    return found;
                }
            }
            MirFieldStorageKind::ArcPtr { .. } => {
                if field.byte_offset == target_byte_offset {
                    return Some(field);
                }
            }
            MirFieldStorageKind::ScalarI64
            | MirFieldStorageKind::ScalarF64
            | MirFieldStorageKind::ScalarBool
            | MirFieldStorageKind::ScalarNullable
            | MirFieldStorageKind::WeakPtr
            | MirFieldStorageKind::DynamicAny
            | MirFieldStorageKind::EnumPayload { .. } => {}
        }
    }
    None
}

fn is_closed_non_void_ty(ty: &TyKind, layouts: &BTreeMap<String, MirTypeLayout>) -> bool {
    let core = ty.non_null();
    if ty_is_open_scc(core, layouts) || matches!(core, TyKind::Void | TyKind::None) {
        return false;
    }
    match core {
        TyKind::List(inner) => is_closed_non_void_ty(inner, layouts),
        _ => true,
    }
}

/// Phase Fix-A-6 (Stage Fix-6A): closed-world slot assignment compatibility (`T_val <: T_slot`)
/// independently enforced by `LowVerifier` R2 (`AcyclicWitnessReason::DiffScc`).
///
/// Rejects open/dynamic slots (`Any`, `Object`, `Dict`, `Tuple`, `Closure`, `Task`, etc.),
/// unnarrowed supertypes (`Base` into `Sub`), invariant list mismatches (`list[Sub]` into
/// `list[Base]`), null written into non-nullable slots, and missing value type metadata.
pub(crate) fn is_assignable_closed_world(
    val_ty: Option<&TyKind>,
    is_null_value: bool,
    slot_ty: &TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> bool {
    if !is_closed_non_void_ty(slot_ty, layouts) {
        return false;
    }
    if is_null_value {
        return slot_ty.is_nullable();
    }
    let Some(vt) = val_ty else {
        return false;
    };
    if matches!(vt, TyKind::None) {
        return slot_ty.is_nullable();
    }
    if !is_closed_non_void_ty(vt, layouts) {
        return false;
    }
    let val_core = vt.non_null();
    let slot_core = slot_ty.non_null();
    match (val_core, slot_core) {
        (TyKind::Class(v_cls), TyKind::Class(s_cls)) => {
            let (Some(vl), Some(sl)) = (layouts.get(v_cls), layouts.get(s_cls)) else {
                return false;
            };
            if (vl.flags & crate::runtime::META_HAS_DYNAMIC_TAGS) != 0
                || (sl.flags & crate::runtime::META_HAS_DYNAMIC_TAGS) != 0
            {
                return false;
            }
            if vl.is_structure || sl.is_structure {
                vl.is_structure && sl.is_structure && v_cls == s_cls
            } else {
                is_class_subtype_or_eq(v_cls, s_cls, layouts)
            }
        }
        (TyKind::Enum(v_en), TyKind::Enum(s_en)) => {
            v_en == s_en
                && layouts
                    .get(s_en)
                    .is_some_and(|l| !l.is_structure && (l.flags & crate::runtime::META_HAS_DYNAMIC_TAGS) == 0)
        }
        (TyKind::List(v_el), TyKind::List(s_el)) => {
            v_el == s_el && is_closed_non_void_ty(s_el, layouts)
        }
        (TyKind::Int64, TyKind::Int64)
        | (TyKind::Float64, TyKind::Float64)
        | (TyKind::Bool, TyKind::Bool)
        | (TyKind::String, TyKind::String)
        | (TyKind::Vector, TyKind::Vector)
        | (TyKind::Tensor, TyKind::Tensor)
        | (TyKind::Exception, TyKind::Exception) => true,
        _ => false,
    }
}

fn concrete_types_disjoint(
    left: &TyKind,
    right: &TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> bool {
    let a = left.non_null();
    let b = right.non_null();
    let (Some(da), Some(db)) = (
        concrete_type_discriminant(a, layouts),
        concrete_type_discriminant(b, layouts),
    ) else {
        return false;
    };
    if da != db {
        return true;
    }
    match (a, b) {
        (TyKind::Class(na), TyKind::Class(nb)) => !classes_may_overlap(na, nb, layouts),
        (TyKind::Enum(na), TyKind::Enum(nb)) => na != nb,
        (TyKind::List(ea), TyKind::List(eb)) => concrete_types_disjoint(ea, eb, layouts),
        _ => false,
    }
}

/// Verify every function in a [`LowModule`] together with cross-function `CallAbi`
/// and canonical vtable-slot ownership invariants (ADR 0014 §4.2, ADR 0015 §3.4).
pub fn verify_low_module(module: &LowModule) -> Result<(), String> {
    if !module.type_layouts.is_empty() {
        verify_type_layouts(&module.type_layouts)
            .map_err(|err| format!("LowMIR module type layouts: {err}"))?;
    }
    let mut fn_sigs: HashMap<&str, &LowSignature> = HashMap::with_capacity(module.functions.len());
    for func in &module.functions {
        func.verify()?;
        if let Some(summary) = module.call_abis.get(&func.name) {
            if summary.param_ownership != func.signature.param_ownership
                || summary.return_ownership != func.signature.return_ownership
            {
                return Err(format!(
                    "LowMIR verify module '{}': function signature ownership ({:?} -> {:?}) disagrees with call_abis summary ({:?} -> {:?})",
                    func.name,
                    func.signature.param_ownership,
                    func.signature.return_ownership,
                    summary.param_ownership,
                    summary.return_ownership,
                ));
            }
        }
        fn_sigs.insert(func.name.as_str(), &func.signature);
    }
    let extern_names: HashSet<&str> = module.externs.iter().map(|e| e.name.as_str()).collect();

    let mut slot_groups: BTreeMap<(&str, usize), BTreeSet<&str>> = BTreeMap::new();
    for layout in module.type_layouts.values() {
        if layout.is_structure {
            continue;
        }
        for slot in &layout.vtable_slots {
            slot_groups
                .entry((slot.declaring_class.as_str(), slot.slot_idx))
                .or_default()
                .insert(slot.target_func.as_str());
        }
    }
    for ((declaring_class, slot_idx), targets) in &slot_groups {
        let mut canonical: Option<(&str, &[ParamOwnership], ReturnOwnership)> = None;
        let mut any_missing = false;
        for &target in targets {
            let Some(sig) = fn_sigs.get(target).copied() else {
                any_missing = true;
                continue;
            };
            if sig
                .param_ownership
                .iter()
                .any(|o| matches!(o, ParamOwnership::Move | ParamOwnership::MoveUnique))
            {
                return Err(format!(
                    "LowMIR verify module vtable slot {declaring_class}[{slot_idx}]: override '{target}' cannot use Move/MoveUnique parameter ownership"
                ));
            }
            if let Some((first_target, exp_params, exp_ret)) = canonical {
                if sig.param_ownership.as_slice() != exp_params || sig.return_ownership != exp_ret {
                    return Err(format!(
                        "LowMIR verify module vtable slot {declaring_class}[{slot_idx}]: override '{target}' ABI ({:?} -> {:?}) disagrees with canonical override '{first_target}' ({exp_params:?} -> {exp_ret:?})",
                        sig.param_ownership, sig.return_ownership
                    ));
                }
            } else {
                canonical = Some((target, sig.param_ownership.as_slice(), sig.return_ownership));
            }
        }
        if any_missing {
            if let Some((first_target, _, exp_ret)) = canonical {
                if exp_ret == ReturnOwnership::Fresh {
                    return Err(format!(
                        "LowMIR verify module vtable slot {declaring_class}[{slot_idx}]: override '{first_target}' cannot claim ReturnOwnership::Fresh when another override is missing"
                    ));
                }
            }
        }
    }

    for func in &module.functions {
        for block in &func.blocks {
            for (inst_idx, inst) in block.instructions.iter().enumerate() {
                let LowOp::Call {
                    callee, args, abi, ..
                } = &inst.op
                else {
                    continue;
                };
                match callee {
                    LowCallee::Direct(name) => {
                        if let Some(callee_sig) = fn_sigs.get(name.as_str()).copied() {
                            if abi.param_ownership != callee_sig.param_ownership
                                || abi.return_ownership != callee_sig.return_ownership
                                || abi.returns_fresh
                                    != matches!(callee_sig.return_ownership, ReturnOwnership::Fresh)
                            {
                                return Err(format!(
                                    "LowMIR verify '{}': call to '{name}' at b{}:{inst_idx} ABI ({:?} -> {:?}, returns_fresh={}) disagrees with callee signature ({:?} -> {:?})",
                                    func.name,
                                    block.id,
                                    abi.param_ownership,
                                    abi.return_ownership,
                                    abi.returns_fresh,
                                    callee_sig.param_ownership,
                                    callee_sig.return_ownership,
                                ));
                            }
                        } else if let Some(summary) = module.call_abis.get(name) {
                            if abi.param_ownership != summary.param_ownership
                                || abi.return_ownership != summary.return_ownership
                                || abi.returns_fresh
                                    != matches!(summary.return_ownership, ReturnOwnership::Fresh)
                            {
                                return Err(format!(
                                    "LowMIR verify '{}': call to '{name}' at b{}:{inst_idx} ABI ({:?} -> {:?}, returns_fresh={}) disagrees with call_abis summary ({:?} -> {:?})",
                                    func.name,
                                    block.id,
                                    abi.param_ownership,
                                    abi.return_ownership,
                                    abi.returns_fresh,
                                    summary.param_ownership,
                                    summary.return_ownership,
                                ));
                            }
                        } else if extern_names.contains(name.as_str())
                            || abi.convention == CallConvention::C
                        {
                            verify_extern_call_abi(
                                func,
                                name,
                                block.id,
                                inst_idx,
                                args,
                                abi,
                                extern_names.contains(name.as_str()),
                            )?;
                        }
                    }
                    LowCallee::Virtual {
                        base_class,
                        vtable_slot,
                        ..
                    } => {
                        let slot = module
                            .type_layouts
                            .get(base_class)
                            .and_then(|l| l.vtable_slots.get(*vtable_slot))
                            .ok_or_else(|| {
                                format!(
                                    "LowMIR verify '{}': virtual call {base_class}[{vtable_slot}] at b{}:{inst_idx} missing slot metadata",
                                    func.name, block.id
                                )
                            })?;
                        if let Some(targets) =
                            slot_groups.get(&(slot.declaring_class.as_str(), slot.slot_idx))
                        {
                            let mut any_missing = false;
                            for &target in targets {
                                let Some(sig) = fn_sigs.get(target).copied() else {
                                    any_missing = true;
                                    continue;
                                };
                                if abi.param_ownership != sig.param_ownership
                                    || abi.return_ownership != sig.return_ownership
                                    || abi.returns_fresh
                                        != matches!(sig.return_ownership, ReturnOwnership::Fresh)
                                {
                                    return Err(format!(
                                        "LowMIR verify '{}': virtual call {base_class}[{vtable_slot}] at b{}:{inst_idx} ABI ({:?} -> {:?}, returns_fresh={}) disagrees with override '{target}' ({:?} -> {:?})",
                                        func.name,
                                        block.id,
                                        abi.param_ownership,
                                        abi.return_ownership,
                                        abi.returns_fresh,
                                        sig.param_ownership,
                                        sig.return_ownership,
                                    ));
                                }
                            }
                            if any_missing
                                && (abi.returns_fresh
                                    || abi.return_ownership == ReturnOwnership::Fresh)
                            {
                                return Err(format!(
                                    "LowMIR verify '{}': virtual call {base_class}[{vtable_slot}] at b{}:{inst_idx} cannot claim ReturnOwnership::Fresh when an override is missing",
                                    func.name, block.id
                                ));
                            }
                        }
                    }
                    LowCallee::Runtime(name) => {
                        if extern_names.contains(name.as_str())
                            || abi.convention == CallConvention::C
                        {
                            verify_extern_call_abi(
                                func,
                                name,
                                block.id,
                                inst_idx,
                                args,
                                abi,
                                extern_names.contains(name.as_str()),
                            )?;
                        }
                    }
                    LowCallee::Closure(_) => {}
                }
            }
        }
    }
    Ok(())
}

fn verify_extern_call_abi(
    func: &LowFunction,
    callee_name: &str,
    block_id: BlockId,
    inst_idx: usize,
    args: &[LowOperand],
    abi: &CallAbi,
    is_declared_extern: bool,
) -> Result<(), String> {
    let fn_name = &func.name;
    if abi.returns_fresh
        || abi.return_ownership == ReturnOwnership::Fresh
        || abi
            .param_ownership
            .iter()
            .any(|o| matches!(o, ParamOwnership::Move | ParamOwnership::MoveUnique))
    {
        return Err(format!(
            "LowMIR verify '{fn_name}': extern call '{callee_name}' at b{block_id}:{inst_idx} cannot claim Fresh return or Move/MoveUnique parameter ownership"
        ));
    }
    if matches!(abi.return_ownership, ReturnOwnership::Borrowed { .. }) {
        return Err(format!(
            "LowMIR verify '{fn_name}': extern call '{callee_name}' at b{block_id}:{inst_idx} cannot claim Borrowed return ownership"
        ));
    }
    if is_declared_extern && abi.convention != CallConvention::C {
        return Err(format!(
            "LowMIR verify '{fn_name}': extern call '{callee_name}' at b{block_id}:{inst_idx} must use CallConvention::C"
        ));
    }
    for (idx, ((ty, own), acc)) in abi
        .params
        .iter()
        .zip(&abi.param_ownership)
        .zip(&abi.argument_access)
        .enumerate()
    {
        let arg_is_heap = args.get(idx).is_some_and(|arg| {
            matches!(arg.ty, LowType::Pointer(_))
                || matches!(arg.kind, LowOperandKind::Value(vid)
                    if func
                        .source_value_types
                        .get(vid as usize)
                        .is_some_and(|t| t.is_pointer() || *t == TyKind::Any))
        });
        if (arg_is_heap || matches!(ty, LowType::Pointer(_)) || *own == ParamOwnership::Borrowed)
            && *acc != ArgumentAccess::Capture
        {
            return Err(format!(
                "LowMIR verify '{fn_name}': extern call '{callee_name}' at b{block_id}:{inst_idx} requires ArgumentAccess::Capture for pointer/Any arguments"
            ));
        }
    }
    Ok(())
}

impl LowModule {
    pub fn verify(&self) -> Result<(), String> {
        verify_low_module(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::mid::{MidEffectKind, MidFunction};
    use crate::mir::{
        MirBlock, MirFieldLayout, MirFunction, MirLocal, MirOperand, MirRValue, MirStmt,
        MirTerminator,
    };

    fn local(id: LocalId, name: &str, ty: TyKind) -> MirLocal {
        MirLocal {
            id,
            name: name.into(),
            ty,
        }
    }

    fn function(
        name: &str,
        params: Vec<TyKind>,
        return_ty: TyKind,
        locals: Vec<MirLocal>,
        blocks: Vec<MirBlock>,
    ) -> MirFunction {
        MirFunction {
            name: name.into(),
            sig: MirFuncSig { params, return_ty },
            locals,
            blocks,
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        }
    }

    fn block(id: BlockId, stmts: Vec<MirStmt>, terminator: MirTerminator) -> MirBlock {
        MirBlock {
            id,
            stmts,
            terminator: Some(terminator),
        }
    }

    #[test]
    fn lowers_pure_scalar_function() {
        let mir = function(
            "add",
            vec![TyKind::Int64],
            TyKind::Int64,
            vec![local(0, "x", TyKind::Int64), local(1, "y", TyKind::Int64)],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    1,
                    MirRValue::BinaryOp(
                        BinaryOp::Add,
                        MirOperand::Local(0),
                        MirOperand::ConstInt(1),
                        TyKind::Int64,
                    ),
                )],
                MirTerminator::Return(MirOperand::Local(1)),
            )],
        );
        let mid = MidFunction::from_mir(&mir).expect("MidMIR");
        let low = LowFunction::from_mid(&mid).expect("LowMIR");
        assert_eq!(low.signature.params, vec![LowType::I64]);
        assert!(matches!(
            low.blocks[0].instructions[0].op,
            LowOp::Binary { .. }
        ));
        low.verify().expect("valid LowMIR");
    }

    #[test]
    fn preserves_cfg_block_parameters() {
        let mir = function(
            "select",
            vec![TyKind::Bool],
            TyKind::Int64,
            vec![
                local(0, "c", TyKind::Bool),
                local(1, "x", TyKind::Int64),
                local(2, "y", TyKind::Int64),
                local(3, "sum", TyKind::Int64),
            ],
            vec![
                block(
                    0,
                    vec![],
                    MirTerminator::Branch {
                        cond: MirOperand::Local(0),
                        then_block: 1,
                        else_block: 2,
                    },
                ),
                block(
                    1,
                    vec![
                        MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(1))),
                        MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(10))),
                    ],
                    MirTerminator::Goto(3),
                ),
                block(
                    2,
                    vec![
                        MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(2))),
                        MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(20))),
                    ],
                    MirTerminator::Goto(3),
                ),
                block(
                    3,
                    vec![MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(1),
                            MirOperand::Local(2),
                            TyKind::Int64,
                        ),
                    )],
                    MirTerminator::Return(MirOperand::Local(3)),
                ),
            ],
        );
        let low = LowFunction::from_mid(&MidFunction::from_mir(&mir).unwrap()).unwrap();
        assert_eq!(low.blocks[3].params.len(), 2);
        assert_eq!(low.blocks[3].params[0].incoming.len(), 2);
        low.verify().unwrap();

        let module = MirModule {
            functions: vec![mir],
            externs: vec![],
            type_layouts: Default::default(),
        };
        let summary = summarize_module_for_codegen(&module);
        assert_eq!(summary.lowered_functions, 1);
        assert_eq!(summary.fallback_functions, 0);
        assert!(summary.diagnostics.is_empty(), "{:?}", summary.diagnostics);
        let prepared =
            prepare_low_module(&module, None, None, LowPrepareOptions::default()).unwrap();
        assert_eq!(prepared.functions.len(), 1);
        assert!(prepared.functions[0].explicit_arc_cleanup);
        assert_eq!(prepared.functions[0].blocks[3].params.len(), 2);
        prepared.functions[0].verify().unwrap();
    }

    #[test]
    fn lowers_checked_vector_to_typed_operation() {
        let mir = function(
            "get",
            vec![TyKind::Vector, TyKind::Int64],
            TyKind::Float64,
            vec![
                local(0, "v", TyKind::Vector),
                local(1, "i", TyKind::Int64),
                local(2, "x", TyKind::Float64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_vec_get".into(),
                        args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                )],
                MirTerminator::Return(MirOperand::Local(2)),
            )],
        );
        let low = LowFunction::from_mid(&MidFunction::from_mir(&mir).unwrap()).unwrap();
        assert!(matches!(
            low.blocks[0].instructions[0].op,
            LowOp::VectorGetChecked {
                element_ty: LowType::F64,
                ..
            }
        ));

        let module = MirModule {
            functions: vec![mir],
            externs: vec![],
            type_layouts: Default::default(),
        };
        let summary = summarize_module_for_codegen(&module);
        assert_eq!(summary.lowered_functions, 1);
        assert_eq!(summary.fallback_functions, 0);
        assert!(summary.diagnostics.is_empty(), "{:?}", summary.diagnostics);
        let prepared =
            prepare_low_module(&module, None, None, LowPrepareOptions::default()).unwrap();
        assert!(matches!(
            prepared.functions[0].blocks[0].instructions[0].op,
            LowOp::VectorGetChecked {
                element_ty: LowType::F64,
                ..
            }
        ));
    }

    #[test]
    fn scalar_direct_and_runtime_calls_share_the_backend_adapter() {
        let mir = function(
            "call_scalar",
            vec![TyKind::Int64],
            TyKind::Int64,
            vec![
                local(0, "x", TyKind::Int64),
                local(1, "a", TyKind::Int64),
                local(2, "b", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        1,
                        MirRValue::Call {
                            func: "twice".into(),
                            args: vec![MirOperand::Local(0)],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "scalar_runtime".into(),
                            args: vec![MirOperand::Local(1)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                ],
                MirTerminator::Return(MirOperand::Local(2)),
            )],
        );
        let module = MirModule {
            functions: vec![mir],
            externs: vec![],
            type_layouts: Default::default(),
        };
        let summary = summarize_module_for_codegen(&module);
        assert_eq!(summary.lowered_functions, 1, "{:?}", summary.diagnostics);
        assert_eq!(summary.fallback_functions, 0);
        assert!(summary.diagnostics.is_empty(), "{:?}", summary.diagnostics);
        let prepared =
            prepare_low_module(&module, None, None, LowPrepareOptions::default()).unwrap();
        let insts = &prepared.functions[0].blocks[0].instructions;
        assert!(matches!(
            insts[0].op,
            LowOp::Call {
                callee: LowCallee::Direct(_),
                ..
            }
        ));
        assert!(matches!(
            insts[1].op,
            LowOp::Call {
                callee: LowCallee::Runtime(_),
                ..
            }
        ));
    }

    #[test]
    fn scalar_comparisons_keep_boolean_result_and_operand_codegen_types() {
        for (name, operand_ty, left, right) in [
            (
                "int_cmp",
                TyKind::Int64,
                MirOperand::ConstInt(2),
                MirOperand::ConstInt(3),
            ),
            (
                "float_cmp",
                TyKind::Float64,
                MirOperand::ConstFloat(2.0),
                MirOperand::ConstFloat(3.0),
            ),
        ] {
            let mir = function(
                name,
                vec![],
                TyKind::Bool,
                vec![local(0, "condition", TyKind::Bool)],
                vec![block(
                    0,
                    vec![MirStmt::Assign(
                        0,
                        MirRValue::BinaryOp(BinaryOp::Lt, left, right, TyKind::Bool),
                    )],
                    MirTerminator::Return(MirOperand::Local(0)),
                )],
            );
            let module = MirModule {
                functions: vec![mir],
                externs: vec![],
                type_layouts: Default::default(),
            };
            let summary = summarize_module_for_codegen(&module);
            assert_eq!(summary.lowered_functions, 1, "{:?}", summary.diagnostics);
            assert_eq!(summary.fallback_functions, 0);
            assert!(summary.diagnostics.is_empty(), "{:?}", summary.diagnostics);
            let prepared =
                prepare_low_module(&module, None, None, LowPrepareOptions::default()).unwrap();
            let inst = &prepared.functions[0].blocks[0].instructions[0];
            assert_eq!(inst.ty, LowType::I1);
            let LowOp::Binary {
                op: BinaryOp::Lt,
                left,
                ..
            } = &inst.op
            else {
                panic!("comparison")
            };
            let actual_operand_ty = match left.kind {
                LowOperandKind::ConstInt(_) => TyKind::Int64,
                LowOperandKind::ConstFloat(_) => TyKind::Float64,
                _ => panic!("constant comparison"),
            };
            assert_eq!(actual_operand_ty, operand_ty);
        }
    }

    #[test]
    fn lowers_typed_memory_load_with_alias_and_alignment() {
        let mir = function(
            "load",
            vec![TyKind::Int64],
            TyKind::Int64,
            vec![local(0, "p", TyKind::Int64), local(1, "x", TyKind::Int64)],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "placeholder".into(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                )],
                MirTerminator::Return(MirOperand::Local(1)),
            )],
        );
        let mut mid = MidFunction::from_mir(&mir).unwrap();
        let instruction = &mut mid.blocks[0].instructions[0];
        instruction.rvalue = MidRValue::Memory(MidMemoryOp::Load {
            address: MidOperand {
                ty: TyKind::Int64,
                kind: MidOperandKind::Value(0),
            },
            loaded_ty: TyKind::Int64,
            alias: MidAliasClass::Stack(0),
        });
        instruction.effect = MidEffectKind::Read;
        mid.verify().unwrap();
        let low = LowFunction::from_mid(&mid).unwrap();
        assert!(matches!(
            low.blocks[0].instructions[0].op,
            LowOp::Load {
                loaded_ty: LowType::I64,
                alias: LowAliasClass::Stack(0),
                alignment: 8,
                ..
            }
        ));
    }

    #[test]
    fn unchecked_vector_load_keeps_a_dominating_guard_proof() {
        let mir = function(
            "unchecked",
            vec![TyKind::Vector, TyKind::Int64, TyKind::Bool],
            TyKind::Float64,
            vec![
                local(0, "v", TyKind::Vector),
                local(1, "i", TyKind::Int64),
                local(2, "in_bounds", TyKind::Bool),
                local(3, "guard", TyKind::Int64),
                local(4, "x", TyKind::Float64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "placeholder_guard".into(),
                            args: vec![MirOperand::Local(2)],
                            arg_types: vec![TyKind::Bool],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "placeholder_load".into(),
                            args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                            arg_types: vec![TyKind::Vector, TyKind::Int64],
                            ret_ty: TyKind::Float64,
                        },
                    ),
                ],
                MirTerminator::Return(MirOperand::Local(4)),
            )],
        );
        let mut mid = MidFunction::from_mir(&mir).unwrap();
        let condition = mid.blocks[0].instructions[0].rvalue.clone();
        let MidRValue::RuntimeCall { args, .. } = condition else {
            panic!("guard placeholder")
        };
        mid.blocks[0].instructions[0].rvalue =
            MidRValue::Memory(MidMemoryOp::Guard(args[0].clone()));
        mid.blocks[0].instructions[0].effect = MidEffectKind::Control;
        let MidRValue::RuntimeCall { func, .. } = &mut mid.blocks[0].instructions[1].rvalue else {
            panic!("load placeholder")
        };
        *func = "talqor_intrinsic_vector_load_unchecked".into();
        mid.verify().unwrap();

        let low = LowFunction::from_mid(&mid).unwrap();
        assert_eq!(low.proofs.len(), 1);
        assert!(matches!(
            low.blocks[0].instructions[1].op,
            LowOp::VectorLoadUnchecked {
                proof: 0,
                alias: LowAliasClass::ContainerData(0),
                ..
            }
        ));
        low.verify().unwrap();
    }

    #[test]
    fn unchecked_vector_load_accepts_matching_true_branch_bounds_proof() {
        let mir = function(
            "branch_unchecked",
            vec![TyKind::Vector, TyKind::Int64, TyKind::Int64],
            TyKind::Float64,
            vec![
                local(0, "v", TyKind::Vector),
                local(1, "i", TyKind::Int64),
                local(2, "len", TyKind::Int64),
                local(3, "in_bounds", TyKind::Bool),
                local(4, "x", TyKind::Float64),
            ],
            vec![
                block(
                    0,
                    vec![MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(1),
                            MirOperand::Local(2),
                            TyKind::Bool,
                        ),
                    )],
                    MirTerminator::Branch {
                        cond: MirOperand::Local(3),
                        then_block: 1,
                        else_block: 2,
                    },
                ),
                block(
                    1,
                    vec![MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_vector_load_unchecked".into(),
                            args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                            arg_types: vec![TyKind::Vector, TyKind::Int64],
                            ret_ty: TyKind::Float64,
                        },
                    )],
                    MirTerminator::Return(MirOperand::Local(4)),
                ),
                block(
                    2,
                    vec![],
                    MirTerminator::Return(MirOperand::ConstFloat(0.0)),
                ),
            ],
        );

        let low = LowFunction::from_mid(&MidFunction::from_mir(&mir).unwrap()).unwrap();
        assert!(matches!(
            low.proofs[0].kind,
            LowProofKind::BranchBounds {
                guarded_block: 1,
                ..
            }
        ));
        assert!(matches!(
            low.blocks[1].instructions[0].op,
            LowOp::VectorLoadUnchecked { proof: 0, .. }
        ));
        low.verify().unwrap();
    }

    #[test]
    fn verifier_rejects_call_abi_mismatch() {
        let mir = function(
            "call",
            vec![TyKind::Int64],
            TyKind::Int64,
            vec![local(0, "x", TyKind::Int64), local(1, "y", TyKind::Int64)],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    1,
                    MirRValue::Call {
                        func: "f".into(),
                        args: vec![MirOperand::Local(0)],
                        ret_ty: TyKind::Int64,
                    },
                )],
                MirTerminator::Return(MirOperand::Local(1)),
            )],
        );
        let mut low = LowFunction::from_mid(&MidFunction::from_mir(&mir).unwrap()).unwrap();
        let LowOp::Call { abi, .. } = &mut low.blocks[0].instructions[0].op else {
            panic!("call")
        };
        abi.params[0] = LowType::F64;
        let error = low.verify().expect_err("bad ABI must fail");
        assert!(error.contains("call argument type"), "{error}");
    }

    #[test]
    fn accepts_i64_runtime_abi_for_boolean_and_pointer_handles() {
        let mir = function(
            "runtime_handles",
            vec![TyKind::Bool, TyKind::String],
            TyKind::Int64,
            vec![
                local(0, "flag", TyKind::Bool),
                local(1, "text", TyKind::String),
                local(2, "result", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "opaque_handle_call".into(),
                        args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                )],
                MirTerminator::Return(MirOperand::Local(2)),
            )],
        );
        let low = LowFunction::from_mid(&MidFunction::from_mir(&mir).unwrap()).unwrap();
        let LowOp::Call { abi, args, .. } = &low.blocks[0].instructions[0].op else {
            panic!("runtime call")
        };
        assert_eq!(abi.params, vec![LowType::I64, LowType::I64]);
        assert_eq!(args[0].ty, LowType::I1);
        assert_eq!(args[1].ty, LowType::Pointer(LowPointerKind::String));
        low.verify().unwrap();
    }

    #[test]
    fn accepts_void_call_with_unused_statement_anchor() {
        let mir = function(
            "void_call",
            vec![TyKind::Int64],
            TyKind::Int64,
            vec![
                local(0, "x", TyKind::Int64),
                local(1, "anchor", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    1,
                    MirRValue::Call {
                        func: "observe".into(),
                        args: vec![MirOperand::Local(0)],
                        ret_ty: TyKind::Void,
                    },
                )],
                MirTerminator::Return(MirOperand::Local(0)),
            )],
        );
        let low = LowFunction::from_mid(&MidFunction::from_mir(&mir).unwrap()).unwrap();
        let LowOp::Call { abi, .. } = &low.blocks[0].instructions[0].op else {
            panic!("direct call")
        };
        assert_eq!(abi.return_ty, LowType::Void);
        assert_eq!(low.blocks[0].instructions[0].ty, LowType::I64);
        low.verify().unwrap();
    }

    #[test]
    fn verifier_rejects_unchecked_load_without_dominating_proof() {
        let mir = function(
            "get",
            vec![TyKind::Vector, TyKind::Int64],
            TyKind::Float64,
            vec![
                local(0, "v", TyKind::Vector),
                local(1, "i", TyKind::Int64),
                local(2, "x", TyKind::Float64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_vec_get".into(),
                        args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                )],
                MirTerminator::Return(MirOperand::Local(2)),
            )],
        );
        let mut low = LowFunction::from_mid(&MidFunction::from_mir(&mir).unwrap()).unwrap();
        let LowOp::VectorGetChecked {
            vector,
            index,
            element_ty,
        } = low.blocks[0].instructions[0].op.clone()
        else {
            panic!("vector get")
        };
        low.blocks[0].instructions[0].op = LowOp::VectorLoadUnchecked {
            vector,
            index,
            element_ty,
            proof: 0,
            alias: LowAliasClass::Unknown,
        };
        let error = low
            .verify()
            .expect_err("unchecked load without proof must fail");
        assert!(error.contains("missing proof"), "{error}");
    }

    #[test]
    fn lowers_nominal_class_parameterized_list_nullable_and_any_with_canonical_types() {
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "Point".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Point".into(),
                type_id: 1,
                is_structure: true,
                header_bytes: 0,
                num_slots: 1,
                byte_size: 8,
                flags: crate::runtime::META_IS_STRUCTURE | crate::runtime::META_NO_ARC_SLOTS,
                slot_tags: vec![crate::runtime::TAG_INT],
                fields: vec![MirFieldLayout {
                    name: "x".into(),
                    ty: TyKind::Int64,
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 1,
                    byte_offset: 0,
                    storage: MirFieldStorageKind::ScalarI64,
                }],
            },
        );

        let node_ty = TyKind::Class("Node".into());
        let opt_node_ty = TyKind::nullable(node_ty.clone());
        let point_ty = TyKind::Class("Point".into());
        let opt_point_ty = TyKind::nullable(point_ty.clone());
        let float_list_ty = TyKind::list_of(TyKind::Float64);
        let untyped_list_ty = TyKind::untyped_list();

        assert_eq!(
            LowType::from_tykind(&node_ty),
            LowType::Pointer(LowPointerKind::Object)
        );
        assert_eq!(
            LowType::from_tykind(&opt_node_ty),
            LowType::Pointer(LowPointerKind::Object)
        );
        assert_eq!(
            LowType::from_tykind_with_layouts(&point_ty, &layouts),
            LowType::Pointer(LowPointerKind::StructSlot)
        );
        assert_eq!(
            LowType::from_tykind_with_layouts(&opt_point_ty, &layouts),
            LowType::Pointer(LowPointerKind::Object)
        );
        assert_eq!(
            LowType::from_tykind(&float_list_ty),
            LowType::Pointer(LowPointerKind::List)
        );
        assert_eq!(
            LowType::from_tykind(&untyped_list_ty),
            LowType::Pointer(LowPointerKind::List)
        );
        assert_eq!(
            LowType::from_tykind(&TyKind::nullable(TyKind::Int64)),
            LowType::I64
        );
        assert_eq!(
            LowType::from_tykind(&TyKind::nullable(TyKind::Float64)),
            LowType::I64
        );
        assert_eq!(
            LowType::from_tykind(&TyKind::nullable(TyKind::Bool)),
            LowType::I64
        );
        assert_eq!(LowType::from_tykind(&TyKind::Any), LowType::I64);

        let abi = explicit_call_abi(
            CallConvention::Runtime,
            &[TyKind::Any, point_ty.clone(), TyKind::Int64],
            &TyKind::Any,
            true,
            &layouts,
        );
        assert_eq!(
            abi.argument_access,
            vec![
                ArgumentAccess::Capture,
                ArgumentAccess::Capture,
                ArgumentAccess::None,
            ]
        );
        assert_eq!(
            abi.param_ownership,
            vec![
                ParamOwnership::Borrowed,
                ParamOwnership::None,
                ParamOwnership::None,
            ]
        );
        assert_eq!(abi.return_ownership, ReturnOwnership::Owned);
        assert!(!abi.returns_fresh);

        let struct_abi = explicit_call_abi(
            CallConvention::Talqor,
            &[point_ty.clone()],
            &point_ty,
            false,
            &layouts,
        );
        assert_eq!(struct_abi.return_ownership, ReturnOwnership::None);

        let mir = function(
            "typed_handles",
            vec![node_ty.clone(), float_list_ty.clone(), TyKind::Any],
            opt_node_ty.clone(),
            vec![
                local(0, "node", node_ty),
                local(1, "xs", float_list_ty),
                local(2, "slot", TyKind::Any),
                local(3, "out", opt_node_ty),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    3,
                    MirRValue::Use(MirOperand::Local(0)),
                )],
                MirTerminator::Return(MirOperand::Local(3)),
            )],
        );

        let mid = MidFunction::from_mir(&mir).expect("MidMIR");
        let low = LowFunction::from_mid_with_layouts(&mid, &layouts).expect("LowMIR");
        assert_eq!(
            low.signature.params,
            vec![
                LowType::Pointer(LowPointerKind::Object),
                LowType::Pointer(LowPointerKind::List),
                LowType::I64,
            ]
        );
        assert_eq!(
            low.signature.param_ownership,
            vec![
                ParamOwnership::Borrowed,
                ParamOwnership::Borrowed,
                ParamOwnership::Borrowed,
            ]
        );
        assert_eq!(
            low.signature.return_ty,
            LowType::Pointer(LowPointerKind::Object)
        );
        assert_eq!(low.signature.return_ownership, ReturnOwnership::Owned);
        low.verify().expect("LowMIR verification");

        let module = MirModule {
            functions: vec![mir],
            externs: vec![],
            type_layouts: layouts,
        };
        let summary = summarize_module_for_codegen(&module);
        assert_eq!(summary.lowered_functions, 1);
        assert_eq!(summary.fallback_functions, 0);
        assert!(summary.diagnostics.is_empty(), "{:?}", summary.diagnostics);
        let prepared =
            prepare_low_module(&module, None, None, LowPrepareOptions::default()).unwrap();
        assert_eq!(prepared.functions.len(), 1);
        prepared.functions[0].verify().unwrap();
    }

    #[test]
    fn layout_allocation_and_boxing_intrinsics_lower_via_prepare_low_module() {
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "Point".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Point".into(),
                type_id: 1,
                is_structure: true,
                header_bytes: 0,
                num_slots: 1,
                byte_size: 8,
                flags: crate::runtime::META_IS_STRUCTURE | crate::runtime::META_NO_ARC_SLOTS,
                slot_tags: vec![crate::runtime::TAG_INT],
                fields: vec![MirFieldLayout {
                    name: "x".into(),
                    ty: TyKind::Int64,
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 1,
                    byte_offset: 0,
                    storage: MirFieldStorageKind::ScalarI64,
                }],
            },
        );
        for (callee, args, arg_types, ret_ty) in [
            (
                "talqor_intrinsic_struct_stack_alloc",
                vec![
                    MirOperand::ConstInt(1),
                    MirOperand::ConstInt(1),
                    MirOperand::ConstInt(8),
                ],
                vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                TyKind::Int64,
            ),
            (
                "talqor_intrinsic_obj_alloc_fixed",
                vec![MirOperand::ConstInt(1), MirOperand::ConstInt(16)],
                vec![TyKind::Int64, TyKind::Int64],
                TyKind::Int64,
            ),
            (
                "talqor_intrinsic_struct_box",
                vec![MirOperand::ConstInt(0), MirOperand::ConstInt(1)],
                vec![TyKind::Int64, TyKind::Int64],
                TyKind::Int64,
            ),
            (
                "talqor_intrinsic_struct_unbox",
                vec![
                    MirOperand::ConstInt(0),
                    MirOperand::ConstInt(0),
                    MirOperand::ConstInt(16),
                ],
                vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                TyKind::Void,
            ),
        ] {
            let mir = function(
                "layout_intrinsic_lower",
                vec![],
                TyKind::Int64,
                vec![local(0, "raw", TyKind::Int64)],
                vec![block(
                    0,
                    vec![MirStmt::Assign(
                        0,
                        MirRValue::RuntimeCall {
                            func: callee.into(),
                            args,
                            arg_types,
                            ret_ty,
                        },
                    )],
                    MirTerminator::Return(MirOperand::ConstInt(0)),
                )],
            );
            let module = MirModule {
                functions: vec![mir],
                externs: vec![],
                type_layouts: layouts.clone(),
            };
            let summary = summarize_module_for_codegen(&module);
            assert_eq!(summary.lowered_functions, 1, "{callee}: {:?}", summary.diagnostics);
            assert_eq!(summary.fallback_functions, 0);
            assert!(summary.diagnostics.is_empty(), "{:?}", summary.diagnostics);
            let prepared =
                prepare_low_module(&module, None, None, LowPrepareOptions::default()).unwrap();
            let lf = &prepared.functions[0];
            lf.verify().unwrap();
            if callee == "talqor_intrinsic_struct_stack_alloc" {
                assert_eq!(lf.stack_slots.len(), 1);
                assert_eq!(lf.stack_slots[0].slot_id, 1);
                assert!(matches!(
                    lf.blocks[0].instructions[0].op,
                    LowOp::StackSlotAddr { slot_id: 1 }
                ));
            }
        }
    }

    #[test]
    fn verifier_enforces_zero_init_void_const_types_and_return_void_contract() {
        let mir = function(
            "zero_init_and_void",
            vec![],
            TyKind::Int64,
            vec![
                local(0, "uninit", TyKind::Int64),
                local(1, "unit_void", TyKind::Void),
            ],
            vec![block(0, vec![], MirTerminator::Return(MirOperand::Local(0)))],
        );
        let low = LowFunction::from_mid(&MidFunction::from_mir(&mir).unwrap()).unwrap();
        assert_eq!(low.values[0].definition, LowValueDefinition::ZeroInit);
        assert_eq!(low.values[1].definition, LowValueDefinition::ZeroInit);
        assert_eq!(low.values[1].ty, LowType::Void);
        low.verify().unwrap();

        let mut void_use = low.clone();
        void_use.blocks[0].terminator = LowTerminator::Return(LowOperand {
            ty: LowType::Void,
            kind: LowOperandKind::Value(1),
        });
        let err = void_use.verify().expect_err("void operand must fail");
        assert!(err.contains("void operand"), "{err}");

        for (bad_operand, expected_substr) in [
            (
                LowOperand {
                    ty: LowType::F64,
                    kind: LowOperandKind::ConstInt(1),
                },
                "integer constant",
            ),
            (
                LowOperand {
                    ty: LowType::I64,
                    kind: LowOperandKind::ConstFloat(1.0),
                },
                "float constant",
            ),
            (
                LowOperand {
                    ty: LowType::I64,
                    kind: LowOperandKind::ConstBool(true),
                },
                "boolean constant",
            ),
        ] {
            let mut bad = low.clone();
            bad.blocks[0].terminator = LowTerminator::Return(bad_operand);
            let err = bad.verify().expect_err("mismatched const type must fail");
            assert!(err.contains(expected_substr), "{err}");
        }

        let none_mir = function(
            "returns_none",
            vec![],
            TyKind::None,
            vec![],
            vec![block(
                0,
                vec![],
                MirTerminator::Return(MirOperand::ConstInt(0)),
            )],
        );
        let mut none_low =
            LowFunction::from_mid(&MidFunction::from_mir(&none_mir).unwrap()).unwrap();
        assert_eq!(none_low.signature.return_ty, LowType::Unit);
        none_low.verify().unwrap();
        none_low.blocks[0].terminator = LowTerminator::ReturnVoid;
        let err = none_low
            .verify()
            .expect_err("ReturnVoid on Unit function must fail");
        assert!(err.contains("void return from non-void"), "{err}");
    }

    #[test]
    fn verifier_enforces_cfg_incoming_edges_and_critical_edge_branch_bounds() {
        let base_mir = function(
            "cfg_base",
            vec![],
            TyKind::Int64,
            vec![],
            vec![block(
                0,
                vec![],
                MirTerminator::Return(MirOperand::ConstInt(0)),
            )],
        );
        let base_low = LowFunction::from_mid(&MidFunction::from_mir(&base_mir).unwrap()).unwrap();

        let mut entry_pred = base_low.clone();
        entry_pred.blocks[0].terminator = LowTerminator::Goto(0);
        let err = entry_pred
            .verify()
            .expect_err("entry predecessor must fail");
        assert!(err.contains("must not have predecessors"), "{err}");

        let mut unreachable = base_low.clone();
        unreachable.blocks.push(LowBlock {
            id: 1,
            params: vec![],
            effect_param: None,
            instructions: vec![],
            terminator: LowTerminator::Return(LowOperand {
                ty: LowType::I64,
                kind: LowOperandKind::ConstInt(1),
            }),
        });
        let err = unreachable
            .verify()
            .expect_err("unreachable block must fail");
        assert!(err.contains("unreachable"), "{err}");

        let dup_mir = function(
            "dup_phi",
            vec![TyKind::Bool],
            TyKind::Int64,
            vec![local(0, "c", TyKind::Bool), local(1, "x", TyKind::Int64)],
            vec![
                block(
                    0,
                    vec![],
                    MirTerminator::Branch {
                        cond: MirOperand::Local(0),
                        then_block: 1,
                        else_block: 2,
                    },
                ),
                block(
                    1,
                    vec![MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(1)))],
                    MirTerminator::Goto(3),
                ),
                block(
                    2,
                    vec![MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(2)))],
                    MirTerminator::Goto(3),
                ),
                block(3, vec![], MirTerminator::Return(MirOperand::Local(1))),
            ],
        );
        let mut dup_low =
            LowFunction::from_mid(&MidFunction::from_mir(&dup_mir).unwrap()).unwrap();
        let first_edge = dup_low.blocks[3].params[0].incoming[0].clone();
        dup_low.blocks[3].params[0].incoming.push(first_edge);
        let err = dup_low
            .verify()
            .expect_err("duplicate incoming edge must fail");
        assert!(err.contains("duplicates"), "{err}");

        let crit_mir = function(
            "crit_edge",
            vec![TyKind::Int64, TyKind::Int64],
            TyKind::Int64,
            vec![
                local(0, "i", TyKind::Int64),
                local(1, "len", TyKind::Int64),
                local(2, "cond", TyKind::Bool),
            ],
            vec![
                block(
                    0,
                    vec![MirStmt::Assign(
                        2,
                        MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(0),
                            MirOperand::Local(1),
                            TyKind::Bool,
                        ),
                    )],
                    MirTerminator::Branch {
                        cond: MirOperand::Local(2),
                        then_block: 1,
                        else_block: 2,
                    },
                ),
                block(
                    1,
                    vec![],
                    MirTerminator::Return(MirOperand::ConstInt(1)),
                ),
                block(2, vec![], MirTerminator::Goto(1)),
            ],
        );
        let mut crit_low =
            LowFunction::from_mid(&MidFunction::from_mir(&crit_mir).unwrap()).unwrap();
        assert!(
            crit_low.proofs.is_empty(),
            "critical edge must not synthesize BranchBounds proof"
        );
        let cond_op = match &crit_low.blocks[0].terminator {
            LowTerminator::Branch { cond, .. } => cond.clone(),
            _ => panic!("expected branch"),
        };
        let (idx_op, bound_op) = match &crit_low.blocks[0].instructions[0].op {
            LowOp::Binary { left, right, .. } => (left.clone(), right.clone()),
            _ => panic!("expected lt"),
        };
        crit_low.proofs.push(LowProof {
            id: 0,
            kind: LowProofKind::BranchBounds {
                condition: cond_op.clone(),
                index: idx_op.clone(),
                upper_bound: bound_op.clone(),
                guarded_block: 1,
            },
            definition: LowProofDefinition {
                block: 0,
                instruction: 1,
            },
        });
        let err = crit_low
            .verify()
            .expect_err("BranchBounds on multi-pred block must fail");
        assert!(err.contains("branch-bounds proof"), "{err}");

        let same_target_mir = function(
            "same_target",
            vec![TyKind::Int64, TyKind::Int64],
            TyKind::Int64,
            vec![
                local(0, "i", TyKind::Int64),
                local(1, "len", TyKind::Int64),
                local(2, "cond", TyKind::Bool),
            ],
            vec![
                block(
                    0,
                    vec![MirStmt::Assign(
                        2,
                        MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(0),
                            MirOperand::Local(1),
                            TyKind::Bool,
                        ),
                    )],
                    MirTerminator::Branch {
                        cond: MirOperand::Local(2),
                        then_block: 1,
                        else_block: 1,
                    },
                ),
                block(
                    1,
                    vec![],
                    MirTerminator::Return(MirOperand::ConstInt(1)),
                ),
            ],
        );
        let mut same_low =
            LowFunction::from_mid(&MidFunction::from_mir(&same_target_mir).unwrap()).unwrap();
        assert!(same_low.proofs.is_empty());
        same_low.proofs.push(LowProof {
            id: 0,
            kind: LowProofKind::BranchBounds {
                condition: cond_op,
                index: idx_op,
                upper_bound: bound_op,
                guarded_block: 1,
            },
            definition: LowProofDefinition {
                block: 0,
                instruction: 1,
            },
        });
        let err = same_low
            .verify()
            .expect_err("BranchBounds with then_block == else_block must fail");
        assert!(err.contains("branch-bounds proof"), "{err}");
    }

    #[test]
    fn verifier_enforces_op_types_div_mod_effects_struct_arc_and_return_ownership() {
        let div_mir = function(
            "div_effects",
            vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
            TyKind::Int64,
            vec![
                local(0, "x", TyKind::Int64),
                local(1, "y", TyKind::Int64),
                local(2, "fx", TyKind::Float64),
                local(3, "a", TyKind::Int64),
                local(4, "b", TyKind::Int64),
                local(5, "c", TyKind::Int64),
                local(6, "d", TyKind::Int64),
                local(7, "e", TyKind::Float64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Div,
                            MirOperand::Local(0),
                            MirOperand::Local(1),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::BinaryOp(
                            BinaryOp::Div,
                            MirOperand::Local(0),
                            MirOperand::ConstInt(2),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        5,
                        MirRValue::BinaryOp(
                            BinaryOp::Div,
                            MirOperand::Local(0),
                            MirOperand::ConstInt(-1),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        6,
                        MirRValue::BinaryOp(
                            BinaryOp::Mod,
                            MirOperand::Local(0),
                            MirOperand::ConstInt(-1),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        7,
                        MirRValue::BinaryOp(
                            BinaryOp::Div,
                            MirOperand::Local(2),
                            MirOperand::ConstFloat(0.0),
                            TyKind::Float64,
                        ),
                    ),
                ],
                MirTerminator::Return(MirOperand::Local(4)),
            )],
        );
        let div_low = LowFunction::from_mid(&MidFunction::from_mir(&div_mir).unwrap()).unwrap();
        assert_eq!(div_low.blocks[0].instructions[0].effect, LowEffectKind::Control);
        assert_eq!(div_low.blocks[0].instructions[1].effect, LowEffectKind::Pure);
        assert_eq!(div_low.blocks[0].instructions[2].effect, LowEffectKind::Control);
        assert_eq!(div_low.blocks[0].instructions[3].effect, LowEffectKind::Pure);
        assert_eq!(div_low.blocks[0].instructions[4].effect, LowEffectKind::Pure);

        let mut bad_bin = div_low.clone();
        bad_bin.blocks[0].instructions[1].op = LowOp::Binary {
            op: BinaryOp::Add,
            left: LowOperand {
                ty: LowType::I1,
                kind: LowOperandKind::ConstBool(true),
            },
            right: LowOperand {
                ty: LowType::I64,
                kind: LowOperandKind::ConstInt(1),
            },
        };
        assert!(bad_bin
            .verify()
            .expect_err("Add on I1 must fail")
            .contains("binary operation"));

        let mut bad_un = div_low.clone();
        bad_un.blocks[0].instructions[1].op = LowOp::Unary {
            op: UnaryOp::BitNot,
            operand: LowOperand {
                ty: LowType::F64,
                kind: LowOperandKind::ConstFloat(1.0),
            },
        };
        assert!(bad_un
            .verify()
            .expect_err("BitNot on F64 must fail")
            .contains("unary operation"));

        let mut layouts = BTreeMap::new();
        layouts.insert(
            "Point".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Point".into(),
                type_id: 1,
                is_structure: true,
                header_bytes: 0,
                num_slots: 1,
                byte_size: 8,
                flags: crate::runtime::META_IS_STRUCTURE | crate::runtime::META_NO_ARC_SLOTS,
                slot_tags: vec![crate::runtime::TAG_INT],
                fields: vec![MirFieldLayout {
                    name: "x".into(),
                    ty: TyKind::Int64,
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 1,
                    byte_offset: 0,
                    storage: MirFieldStorageKind::ScalarI64,
                }],
            },
        );
        let struct_arc_mir = function(
            "bad_struct_release",
            vec![TyKind::Class("Point".into())],
            TyKind::Void,
            vec![
                local(0, "p", TyKind::Class("Point".into())),
                local(1, "anchor", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_release".into(),
                        args: vec![
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            MirOperand::Local(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                )],
                MirTerminator::ReturnVoid,
            )],
        );
        let err = LowFunction::from_mid_with_layouts(
            &MidFunction::from_mir(&struct_arc_mir).unwrap(),
            &layouts,
        )
        .expect_err("talqor_arc_release on StructSlot must fail");
        assert!(err.contains("StructSlot"), "{err}");

        let boxed_arc_mir = function(
            "ok_boxed_release",
            vec![TyKind::nullable(TyKind::Class("Point".into()))],
            TyKind::Void,
            vec![
                local(0, "p", TyKind::nullable(TyKind::Class("Point".into()))),
                local(1, "anchor", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_release".into(),
                        args: vec![
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            MirOperand::Local(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                )],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut boxed_low = LowFunction::from_mid_with_layouts(
            &MidFunction::from_mir(&boxed_arc_mir).unwrap(),
            &layouts,
        )
        .expect("boxed Struct? release must succeed");

        boxed_low.signature.param_ownership = vec![ParamOwnership::Move];
        boxed_low.signature.return_ownership = ReturnOwnership::Borrowed {
            param_index: Some(0),
        };
        assert!(boxed_low
            .verify()
            .expect_err("borrowed return from Move param must fail")
            .contains("consumed"));

        boxed_low.signature.param_ownership = vec![ParamOwnership::MoveUnique];
        assert!(boxed_low
            .verify()
            .expect_err("borrowed return from MoveUnique param must fail")
            .contains("consumed"));

        boxed_low.signature.param_ownership = vec![ParamOwnership::Borrowed];
        boxed_low.signature.return_ownership = ReturnOwnership::None;
        if let LowOp::Call { abi, .. } = &mut boxed_low.blocks[0].instructions[0].op {
            abi.returns_fresh = true;
            abi.return_ownership = ReturnOwnership::Owned;
        }
        assert!(boxed_low
            .verify()
            .expect_err("returns_fresh mismatch must fail")
            .contains("returns_fresh"));
    }

    #[test]
    fn verify_type_layouts_accepts_valid_and_rejects_malformed_layouts() {
        let hdr = crate::runtime::TALQOR_OBJ_HEADER_BYTES;
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "Point".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Point".into(),
                type_id: 1,
                is_structure: true,
                header_bytes: 0,
                num_slots: 1,
                byte_size: 8,
                flags: crate::runtime::META_IS_STRUCTURE | crate::runtime::META_NO_ARC_SLOTS,
                slot_tags: vec![crate::runtime::TAG_INT],
                fields: vec![MirFieldLayout {
                    name: "x".into(),
                    ty: TyKind::Int64,
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 1,
                    byte_offset: 0,
                    storage: MirFieldStorageKind::ScalarI64,
                }],
            },
        );
        layouts.insert(
            "Node".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Node".into(),
                type_id: 2,
                is_structure: false,
                header_bytes: hdr,
                num_slots: 2,
                byte_size: hdr + 16,
                flags: crate::runtime::META_MAY_CYCLE,
                slot_tags: vec![crate::runtime::TAG_OBJECT, crate::runtime::TAG_WEAK],
                fields: vec![
                    MirFieldLayout {
                        name: "next".into(),
                        ty: TyKind::nullable(TyKind::Class("Node".into())),
                        field_idx: 0,
                        slot_offset: 0,
                        num_slots: 1,
                        byte_offset: hdr as i64,
                        storage: MirFieldStorageKind::ArcPtr {
                            tag: crate::runtime::TAG_OBJECT,
                        },
                    },
                    MirFieldLayout {
                        name: "parent".into(),
                        ty: TyKind::nullable(TyKind::Class("Node".into())),
                        field_idx: 1,
                        slot_offset: 1,
                        num_slots: 1,
                        byte_offset: (hdr + 8) as i64,
                        storage: MirFieldStorageKind::WeakPtr,
                    },
                ],
            },
        );
        layouts.insert(
            "Wrapper".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Wrapper".into(),
                type_id: 3,
                is_structure: false,
                header_bytes: hdr,
                num_slots: 1,
                byte_size: hdr + 8,
                flags: 0,
                slot_tags: vec![crate::runtime::TAG_OBJECT],
                fields: vec![MirFieldLayout {
                    name: "root".into(),
                    ty: TyKind::nullable(TyKind::Class("Node".into())),
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 1,
                    byte_offset: hdr as i64,
                    storage: MirFieldStorageKind::ArcPtr {
                        tag: crate::runtime::TAG_OBJECT,
                    },
                }],
            },
        );
        layouts.insert(
            "LeafBox".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "LeafBox".into(),
                type_id: 4,
                is_structure: false,
                header_bytes: hdr,
                num_slots: 3,
                byte_size: hdr + 24,
                flags: crate::runtime::META_NO_ARC_SLOTS,
                slot_tags: vec![
                    crate::runtime::TAG_INT,
                    crate::runtime::SLOT_TAG_DYNAMIC_PAYLOAD,
                    crate::runtime::SLOT_TAG_DYNAMIC_TAG,
                ],
                fields: vec![
                    MirFieldLayout {
                        name: "p".into(),
                        ty: TyKind::Class("Point".into()),
                        field_idx: 0,
                        slot_offset: 0,
                        num_slots: 1,
                        byte_offset: hdr as i64,
                        storage: MirFieldStorageKind::InlineStruct {
                            struct_name: "Point".into(),
                            byte_size: 8,
                            num_slots: 1,
                        },
                    },
                    MirFieldLayout {
                        name: "opt".into(),
                        ty: TyKind::nullable(TyKind::Int64),
                        field_idx: 1,
                        slot_offset: 1,
                        num_slots: 2,
                        byte_offset: (hdr + 8) as i64,
                        storage: MirFieldStorageKind::ScalarNullable,
                    },
                ],
            },
        );
        verify_type_layouts(&layouts).expect("valid layouts must pass");

        let mut bad_hdr = layouts.clone();
        bad_hdr.get_mut("Point").unwrap().header_bytes = hdr;
        assert!(verify_type_layouts(&bad_hdr)
            .expect_err("bad header_bytes must fail")
            .contains("header_bytes"));

        let mut weak_struct = layouts.clone();
        weak_struct.insert(
            "BadStruct".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "BadStruct".into(),
                type_id: 5,
                is_structure: true,
                header_bytes: 0,
                num_slots: 1,
                byte_size: 8,
                flags: crate::runtime::META_IS_STRUCTURE,
                slot_tags: vec![crate::runtime::TAG_WEAK],
                fields: vec![MirFieldLayout {
                    name: "w".into(),
                    ty: TyKind::nullable(TyKind::Class("Node".into())),
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 1,
                    byte_offset: 0,
                    storage: MirFieldStorageKind::WeakPtr,
                }],
            },
        );
        assert!(verify_type_layouts(&weak_struct)
            .expect_err("weak field on struct must fail")
            .contains("weak field"));

        let mut bad_cycle = layouts.clone();
        bad_cycle.get_mut("Wrapper").unwrap().flags = crate::runtime::META_MAY_CYCLE;
        assert!(verify_type_layouts(&bad_cycle)
            .expect_err("wrong META_MAY_CYCLE must fail")
            .contains("META_MAY_CYCLE"));
    }

    #[test]
    fn acyclic_store_witness_accepts_valid_and_rejects_unsound_witnesses() {
        let hdr = crate::runtime::TALQOR_OBJ_HEADER_BYTES;
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "Leaf".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Leaf".into(),
                type_id: 10,
                is_structure: false,
                header_bytes: hdr,
                num_slots: 1,
                byte_size: hdr + 8,
                flags: crate::runtime::META_NO_ARC_SLOTS,
                slot_tags: vec![crate::runtime::TAG_INT],
                fields: vec![MirFieldLayout {
                    name: "v".into(),
                    ty: TyKind::Int64,
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 1,
                    byte_offset: hdr as i64,
                    storage: MirFieldStorageKind::ScalarI64,
                }],
            },
        );
        layouts.insert(
            "Node".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Node".into(),
                type_id: 11,
                is_structure: false,
                header_bytes: hdr,
                num_slots: 2,
                byte_size: hdr + 16,
                flags: crate::runtime::META_MAY_CYCLE,
                slot_tags: vec![crate::runtime::TAG_OBJECT, crate::runtime::TAG_OBJECT],
                fields: vec![
                    MirFieldLayout {
                        name: "next".into(),
                        ty: TyKind::nullable(TyKind::Class("Node".into())),
                        field_idx: 0,
                        slot_offset: 0,
                        num_slots: 1,
                        byte_offset: hdr as i64,
                        storage: MirFieldStorageKind::ArcPtr {
                            tag: crate::runtime::TAG_OBJECT,
                        },
                    },
                    MirFieldLayout {
                        name: "other".into(),
                        ty: TyKind::nullable(TyKind::Class("Other".into())),
                        field_idx: 1,
                        slot_offset: 1,
                        num_slots: 1,
                        byte_offset: (hdr + 8) as i64,
                        storage: MirFieldStorageKind::ArcPtr {
                            tag: crate::runtime::TAG_OBJECT,
                        },
                    },
                ],
            },
        );
        layouts.insert(
            "Other".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Other".into(),
                type_id: 12,
                is_structure: false,
                header_bytes: hdr,
                num_slots: 1,
                byte_size: hdr + 8,
                flags: crate::runtime::META_MAY_CYCLE,
                slot_tags: vec![crate::runtime::TAG_OBJECT],
                fields: vec![MirFieldLayout {
                    name: "next".into(),
                    ty: TyKind::nullable(TyKind::Class("Other".into())),
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 1,
                    byte_offset: hdr as i64,
                    storage: MirFieldStorageKind::ArcPtr {
                        tag: crate::runtime::TAG_OBJECT,
                    },
                }],
            },
        );

        let node_ty = TyKind::Class("Node".into());
        let other_ty = TyKind::Class("Other".into());
        let leaf_ty = TyKind::Class("Leaf".into());

        let store_call_at = |recv: MirOperand, offset: i64, val: MirOperand| MirRValue::RuntimeCall {
            func: "talqor_intrinsic_obj_store_ptr".into(),
            args: vec![
                recv,
                MirOperand::ConstInt(offset),
                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                val,
                MirOperand::ConstInt(1),
                MirOperand::ConstInt(0),
            ],
            arg_types: vec![TyKind::Int64; 6],
            ret_ty: TyKind::Void,
        };
        let store_call = |recv: MirOperand, val: MirOperand| store_call_at(recv, hdr as i64, val);
        let attach = |low: &mut LowFunction,
                      inst_idx: usize,
                      reason: AcyclicWitnessReason| {
            let (recv, val, eff) = match &low.blocks[0].instructions[inst_idx] {
                LowInstruction {
                    op: LowOp::Call { args, .. },
                    effect_flow: Some(flow),
                    ..
                } => (args[0].clone(), args[3].clone(), flow.input),
                _ => panic!("expected effectful store call"),
            };
            low.proofs = vec![LowProof {
                id: 0,
                kind: LowProofKind::AcyclicStoreWitness {
                    receiver: recv,
                    value: val,
                    effect_token: eff,
                    reason,
                },
                definition: LowProofDefinition {
                    block: 0,
                    instruction: inst_idx,
                },
            }];
        };

        // DiffScc + LeafVal + bad effect_token + VectorLoadUnchecked misuse.
        let diff_mir = function(
            "diff_and_vec",
            vec![node_ty.clone(), other_ty.clone(), TyKind::Vector],
            TyKind::Float64,
            vec![
                local(0, "n", node_ty.clone()),
                local(1, "o", other_ty.clone()),
                local(2, "v", TyKind::Vector),
                local(3, "a", TyKind::Int64),
                local(4, "elem", TyKind::Float64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        3,
                        store_call_at(MirOperand::Local(0), (hdr + 8) as i64, MirOperand::Local(1)),
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_vec_get".into(),
                            args: vec![MirOperand::Local(2), MirOperand::ConstInt(0)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Float64,
                        },
                    ),
                ],
                MirTerminator::Return(MirOperand::Local(4)),
            )],
        );
        let mut diff_low = LowFunction::from_mid_with_layouts(
            &MidFunction::from_mir(&diff_mir).unwrap(),
            &layouts,
        )
        .unwrap();
        let sccs = compute_type_sccs(&layouts);
        let (node_scc, node_cyc) = sccs.scc_of_type(&node_ty);
        let (other_scc, other_cyc) = sccs.scc_of_type(&other_ty);
        assert!(node_cyc && other_cyc && node_scc != other_scc);
        attach(
            &mut diff_low,
            0,
            AcyclicWitnessReason::DiffScc {
                receiver_scc: node_scc,
                value_scc: other_scc,
                receiver_cyclic: node_cyc,
                value_cyclic: other_cyc,
            },
        );
        diff_low.verify().expect("valid DiffScc must pass");

        // Writing `Other` into incompatible `Node.next` (`hdr`) slot must be rejected by R2.
        let mut bad_slot_diff = diff_low.clone();
        if let LowOp::Call { args, .. } = &mut bad_slot_diff.blocks[0].instructions[0].op {
            args[1] = LowOperand {
                ty: LowType::I64,
                kind: LowOperandKind::ConstInt(hdr as i64),
            };
        }
        assert!(bad_slot_diff
            .verify()
            .expect_err("DiffScc writing Other into Node.next slot must fail")
            .contains("slot type incompatibility"));

        let mut forged_diff = diff_low.clone();
        attach(
            &mut forged_diff,
            0,
            AcyclicWitnessReason::DiffScc {
                receiver_scc: other_scc,
                value_scc: node_scc,
                receiver_cyclic: other_cyc,
                value_cyclic: node_cyc,
            },
        );
        assert!(forged_diff
            .verify()
            .expect_err("forged swapped Tarjan SCC IDs must fail")
            .contains("Tarjan SCC"));

        let mut bad_eff = diff_low.clone();
        if let LowProofKind::AcyclicStoreWitness { effect_token, .. } = &mut bad_eff.proofs[0].kind
        {
            *effect_token += 99;
        }
        assert!(bad_eff
            .verify()
            .expect_err("stale effect_token must fail")
            .contains("effect_token"));

        let mut bad_use = diff_low.clone();
        let LowOp::VectorGetChecked {
            vector,
            index,
            element_ty,
        } = bad_use.blocks[0].instructions[1].op.clone()
        else {
            panic!("expected vec get");
        };
        bad_use.blocks[0].instructions[1].op = LowOp::VectorLoadUnchecked {
            vector,
            index,
            element_ty,
            proof: 0,
            alias: LowAliasClass::Unknown,
        };
        assert!(bad_use
            .verify()
            .expect_err("AcyclicStoreWitness on VectorLoadUnchecked must fail")
            .contains("non-store unchecked"));

        attach(
            &mut diff_low,
            0,
            AcyclicWitnessReason::DiffScc {
                receiver_scc: 1,
                value_scc: 1,
                receiver_cyclic: true,
                value_cyclic: true,
            },
        );
        assert!(diff_low
            .verify()
            .expect_err("same cyclic SCC must fail")
            .contains("same SCC"));

        attach(&mut diff_low, 0, AcyclicWitnessReason::LeafVal);
        assert!(diff_low
            .verify()
            .expect_err("LeafVal on META_MAY_CYCLE class must fail")
            .contains("LeafVal"));

        // LeafVal positive (Leaf class).
        let leaf_mir = function(
            "leaf_ok",
            vec![node_ty.clone(), leaf_ty.clone()],
            TyKind::Void,
            vec![
                local(0, "n", node_ty.clone()),
                local(1, "l", leaf_ty),
                local(2, "a", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    2,
                    store_call(MirOperand::Local(0), MirOperand::Local(1)),
                )],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut leaf_low = LowFunction::from_mid_with_layouts(
            &MidFunction::from_mir(&leaf_mir).unwrap(),
            &layouts,
        )
        .unwrap();
        attach(&mut leaf_low, 0, AcyclicWitnessReason::LeafVal);
        leaf_low.verify().expect("valid LeafVal class must pass");

        // FreshDisjoint positive + escape / retain / weak_downgrade rejections.
        let fresh_mir = function(
            "fresh_case",
            vec![node_ty.clone()],
            TyKind::Void,
            vec![
                local(0, "existing", node_ty.clone()),
                local(1, "fresh", node_ty.clone()),
                local(2, "a", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_new".into(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: node_ty.clone(),
                        },
                    ),
                    MirStmt::Assign(2, store_call(MirOperand::Local(1), MirOperand::Local(0))),
                ],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut fresh_low = LowFunction::from_mid_with_layouts(
            &MidFunction::from_mir(&fresh_mir).unwrap(),
            &layouts,
        )
        .unwrap();
        if let LowOp::Call { abi, .. } = &mut fresh_low.blocks[0].instructions[0].op {
            abi.returns_fresh = true;
            abi.return_ownership = ReturnOwnership::Fresh;
        }
        attach(
            &mut fresh_low,
            1,
            AcyclicWitnessReason::FreshDisjoint {
                alloc_site: LowProofDefinition {
                    block: 0,
                    instruction: 0,
                },
                non_alias: MayNotAliasReason::ReceiverFreshAfterValue,
            },
        );
        fresh_low.verify().expect("valid FreshDisjoint must pass");

        for (callee, args, arg_types) in [
            ("escape_fn", vec![MirOperand::Local(1)], vec![node_ty.clone()]),
            (
                "talqor_global_escape",
                vec![MirOperand::Local(1)],
                vec![TyKind::Int64],
            ),
            (
                "talqor_weak_downgrade",
                vec![MirOperand::Local(1)],
                vec![TyKind::Int64],
            ),
            (
                "talqor_arc_retain",
                vec![
                    MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                    MirOperand::Local(1),
                ],
                vec![TyKind::Int64, TyKind::Int64],
            ),
        ] {
            let esc_mir = function(
                "fresh_esc",
                vec![node_ty.clone()],
                TyKind::Void,
                vec![
                    local(0, "existing", node_ty.clone()),
                    local(1, "fresh", node_ty.clone()),
                    local(2, "a0", TyKind::Int64),
                    local(3, "a1", TyKind::Int64),
                ],
                vec![block(
                    0,
                    vec![
                        MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_obj_new".into(),
                                args: vec![],
                                arg_types: vec![],
                                ret_ty: node_ty.clone(),
                            },
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: callee.into(),
                                args,
                                arg_types,
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            3,
                            store_call(MirOperand::Local(1), MirOperand::Local(0)),
                        ),
                    ],
                    MirTerminator::ReturnVoid,
                )],
            );
            let mut esc_low = LowFunction::from_mid_with_layouts(
                &MidFunction::from_mir(&esc_mir).unwrap(),
                &layouts,
            )
            .unwrap();
            if let LowOp::Call { abi, .. } = &mut esc_low.blocks[0].instructions[0].op {
                abi.returns_fresh = true;
                abi.return_ownership = ReturnOwnership::Fresh;
            }
            attach(
                &mut esc_low,
                2,
                AcyclicWitnessReason::FreshDisjoint {
                    alloc_site: LowProofDefinition {
                        block: 0,
                        instruction: 0,
                    },
                    non_alias: MayNotAliasReason::ReceiverFreshAfterValue,
                },
            );
            assert!(
                esc_low.verify().is_err(),
                "{callee} between alloc and store must invalidate FreshDisjoint"
            );
        }

        // UniqueOwnedDisjoint + Guardrail A (Borrowed/Move rejected) + Guardrail B (Copy alias / self-store).
        let uniq_mir = function(
            "uniq_case",
            vec![node_ty.clone(), node_ty.clone()],
            TyKind::Void,
            vec![
                local(0, "rx", node_ty.clone()),
                local(1, "val", node_ty.clone()),
                local(2, "a", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    2,
                    store_call(MirOperand::Local(0), MirOperand::Local(1)),
                )],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut uniq_low = LowFunction::from_mid_with_layouts(
            &MidFunction::from_mir(&uniq_mir).unwrap(),
            &layouts,
        )
        .unwrap();
        attach(
            &mut uniq_low,
            0,
            AcyclicWitnessReason::UniqueOwnedDisjoint {
                non_alias: MayNotAliasReason::UniqueReceiverDistinctOwner,
            },
        );
        assert!(uniq_low.verify().is_err(), "Borrowed receiver must fail");
        uniq_low.signature.param_ownership = vec![ParamOwnership::Move, ParamOwnership::Move];
        assert!(uniq_low.verify().is_err(), "Move receiver must fail");
        uniq_low.signature.param_ownership =
            vec![ParamOwnership::MoveUnique, ParamOwnership::Borrowed];
        assert!(
            uniq_low.verify().is_err(),
            "Borrowed value must fail UniqueReceiverDistinctOwner"
        );
        uniq_low.signature.param_ownership = vec![ParamOwnership::MoveUnique, ParamOwnership::Move];
        uniq_low
            .verify()
            .expect("MoveUnique + Move distinct owner must pass");

        let copy_alias_mir = function(
            "copy_self_alias",
            vec![node_ty.clone()],
            TyKind::Void,
            vec![
                local(0, "rx", node_ty.clone()),
                local(1, "alias", node_ty.clone()),
                local(2, "a", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(1, MirRValue::Use(MirOperand::Local(0))),
                    MirStmt::Assign(2, store_call(MirOperand::Local(0), MirOperand::Local(1))),
                ],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut alias_low = LowFunction::from_mid_with_layouts(
            &MidFunction::from_mir(&copy_alias_mir).unwrap(),
            &layouts,
        )
        .unwrap();
        alias_low.signature.param_ownership = vec![ParamOwnership::MoveUnique];
        attach(
            &mut alias_low,
            1,
            AcyclicWitnessReason::UniqueOwnedDisjoint {
                non_alias: MayNotAliasReason::NullOrDisjointTypes,
            },
        );
        assert!(alias_low
            .verify()
            .expect_err("Copy self-alias must fail")
            .contains("Copy-aliased"));

        // Self-store x.f = x rejected.
        let self_mir = function(
            "self_store",
            vec![node_ty.clone()],
            TyKind::Void,
            vec![
                local(0, "rx", node_ty.clone()),
                local(1, "a", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    1,
                    store_call(MirOperand::Local(0), MirOperand::Local(0)),
                )],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut self_low = LowFunction::from_mid_with_layouts(
            &MidFunction::from_mir(&self_mir).unwrap(),
            &layouts,
        )
        .unwrap();
        self_low.signature.param_ownership = vec![ParamOwnership::MoveUnique];
        attach(
            &mut self_low,
            0,
            AcyclicWitnessReason::UniqueOwnedDisjoint {
                non_alias: MayNotAliasReason::NullOrDisjointTypes,
            },
        );
        assert!(self_low
            .verify()
            .expect_err("self-store must fail")
            .contains("self-store"));

        // List(Any) vs List(Node) rejected for NullOrDisjointTypes and non-universal DiffScc.
        let list_any_mir = function(
            "list_any_disjoint",
            vec![TyKind::list_of(node_ty.clone()), TyKind::untyped_list()],
            TyKind::Void,
            vec![
                local(0, "typed", TyKind::list_of(node_ty)),
                local(1, "dyn_list", TyKind::untyped_list()),
                local(2, "a", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    2,
                    store_call(MirOperand::Local(0), MirOperand::Local(1)),
                )],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut list_low = LowFunction::from_mid_with_layouts(
            &MidFunction::from_mir(&list_any_mir).unwrap(),
            &layouts,
        )
        .unwrap();
        list_low.signature.param_ownership =
            vec![ParamOwnership::MoveUnique, ParamOwnership::Borrowed];
        attach(
            &mut list_low,
            0,
            AcyclicWitnessReason::UniqueOwnedDisjoint {
                non_alias: MayNotAliasReason::NullOrDisjointTypes,
            },
        );
        assert!(list_low
            .verify()
            .expect_err("List(Any) must be rejected by NullOrDisjointTypes")
            .contains("open/dynamic"));

        attach(
            &mut list_low,
            0,
            AcyclicWitnessReason::DiffScc {
                receiver_scc: 1,
                value_scc: 2,
                receiver_cyclic: true,
                value_cyclic: true,
            },
        );
        assert!(list_low
            .verify()
            .expect_err("List(Any) with non-universal SCC must fail")
            .contains("universal"));

        // Split tag-commit setter: reject cycle tag, PyObject, and non-LeafVal; accept leaf ConstInt tag.
        let tag_mir = function(
            "split_tag_commit",
            vec![TyKind::Class("Node".into())],
            TyKind::Void,
            vec![
                local(0, "rx", TyKind::Class("Node".into())),
                local(1, "a", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_obj_set_tag".into(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                        ],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Void,
                    },
                )],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut tag_low = LowFunction::from_mid_with_layouts(
            &MidFunction::from_mir(&tag_mir).unwrap(),
            &layouts,
        )
        .unwrap();
        tag_low.signature.param_ownership = vec![ParamOwnership::MoveUnique];
        let tag_eff = tag_low.blocks[0].instructions[0].effect_flow.unwrap().input;
        let rx_op = LowOperand {
            ty: LowType::Pointer(LowPointerKind::Object),
            kind: LowOperandKind::Value(0),
        };
        let zero_op = LowOperand {
            ty: LowType::I64,
            kind: LowOperandKind::ConstInt(0),
        };
        tag_low.proofs = vec![LowProof {
            id: 0,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: rx_op.clone(),
                value: zero_op.clone(),
                effect_token: tag_eff,
                reason: AcyclicWitnessReason::LeafVal,
            },
            definition: LowProofDefinition {
                block: 0,
                instruction: 0,
            },
        }];
        assert!(tag_low
            .verify()
            .expect_err("split tag commit with TAG_OBJECT must fail even with zero value")
            .contains("non-cycle leaf tag"));

        if let LowOp::Call { args, .. } = &mut tag_low.blocks[0].instructions[0].op {
            args[2] = LowOperand {
                ty: LowType::I64,
                kind: LowOperandKind::ConstInt(crate::runtime::TAG_PYOBJECT),
            };
        }
        assert!(tag_low
            .verify()
            .expect_err("split tag commit with TAG_PYOBJECT must fail")
            .contains("non-cycle leaf tag"));

        if let LowOp::Call { args, .. } = &mut tag_low.blocks[0].instructions[0].op {
            args[2] = LowOperand {
                ty: LowType::I64,
                kind: LowOperandKind::ConstInt(crate::runtime::TAG_INT),
            };
        }
        tag_low
            .verify()
            .expect("split tag commit with TAG_INT LeafVal must pass");

        tag_low.proofs[0].kind = LowProofKind::AcyclicStoreWitness {
            receiver: rx_op,
            value: zero_op,
            effect_token: tag_eff,
            reason: AcyclicWitnessReason::UniqueOwnedDisjoint {
                non_alias: MayNotAliasReason::NullOrDisjointTypes,
            },
        };
        assert!(tag_low
            .verify()
            .expect_err("split tag commit must reject non-LeafVal reason")
            .contains("only permits LeafVal"));

        // Borrowed runtime getter `talqor_task_get_local_ptr` lowers as Borrowed and cannot be Owned.
        let getter_mir = function(
            "borrowed_getter",
            vec![TyKind::Class("Node".into()), TyKind::Task],
            TyKind::Void,
            vec![
                local(0, "rx", TyKind::Class("Node".into())),
                local(1, "task", TyKind::Task),
                local(2, "got", TyKind::Class("Node".into())),
                local(3, "a", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_get_local_ptr".into(),
                            args: vec![MirOperand::Local(1), MirOperand::ConstInt(0)],
                            arg_types: vec![TyKind::Task, TyKind::Int64],
                            ret_ty: TyKind::Class("Node".into()),
                        },
                    ),
                    MirStmt::Assign(3, store_call(MirOperand::Local(0), MirOperand::Local(2))),
                ],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut getter_low = LowFunction::from_mid_with_layouts(
            &MidFunction::from_mir(&getter_mir).unwrap(),
            &layouts,
        )
        .unwrap();
        let LowOp::Call { abi, .. } = &getter_low.blocks[0].instructions[0].op else {
            panic!("expected getter call");
        };
        assert_eq!(
            abi.return_ownership,
            ReturnOwnership::Borrowed {
                param_index: Some(0)
            }
        );
        getter_low.signature.param_ownership =
            vec![ParamOwnership::MoveUnique, ParamOwnership::Borrowed];
        attach(
            &mut getter_low,
            1,
            AcyclicWitnessReason::UniqueOwnedDisjoint {
                non_alias: MayNotAliasReason::UniqueReceiverDistinctOwner,
            },
        );
        assert!(getter_low
            .verify()
            .expect_err("borrowed getter result must fail UniqueReceiverDistinctOwner")
            .contains("non-owning"));

        // `talqor_obj_store_weak` and returning a borrowed alias from a Read call invalidate FreshDisjoint.
        let mut borrow_alias_mir = function(
            "fresh_borrowed_alias",
            vec![TyKind::Class("Node".into())],
            TyKind::Void,
            vec![
                local(0, "existing", TyKind::Class("Node".into())),
                local(1, "fresh", TyKind::Class("Node".into())),
                local(2, "alias", TyKind::Class("Node".into())),
                local(3, "a", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_new".into(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Class("Node".into()),
                        },
                    ),
                    MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "peek_alias".into(),
                            args: vec![MirOperand::Local(1)],
                            arg_types: vec![TyKind::Class("Node".into())],
                            ret_ty: TyKind::Class("Node".into()),
                        },
                    ),
                    MirStmt::Assign(3, store_call(MirOperand::Local(1), MirOperand::Local(0))),
                ],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut ba_low = LowFunction::from_mid_with_layouts(
            &MidFunction::from_mir(&borrow_alias_mir).unwrap(),
            &layouts,
        )
        .unwrap();
        if let LowOp::Call { abi, .. } = &mut ba_low.blocks[0].instructions[0].op {
            abi.returns_fresh = true;
            abi.return_ownership = ReturnOwnership::Fresh;
        }
        if let LowOp::Call { abi, .. } = &mut ba_low.blocks[0].instructions[1].op {
            abi.argument_access = vec![ArgumentAccess::Read];
            abi.param_ownership = vec![ParamOwnership::Borrowed];
            abi.return_ownership = ReturnOwnership::Borrowed {
                param_index: Some(0),
            };
        }
        attach(
            &mut ba_low,
            2,
            AcyclicWitnessReason::FreshDisjoint {
                alloc_site: LowProofDefinition {
                    block: 0,
                    instruction: 0,
                },
                non_alias: MayNotAliasReason::ReceiverFreshAfterValue,
            },
        );
        assert!(
            ba_low.verify().is_err(),
            "Read call returning Borrowed alias of Fresh receiver must invalidate FreshDisjoint"
        );
        borrow_alias_mir.name = "fresh_store_weak".into();
        borrow_alias_mir.blocks[0].stmts[1] = MirStmt::Assign(
            2,
            MirRValue::RuntimeCall {
                func: "talqor_obj_store_weak".into(),
                args: vec![MirOperand::Local(1)],
                arg_types: vec![TyKind::Class("Node".into())],
                ret_ty: TyKind::Class("Node".into()),
            },
        );
        let mut wk_low = LowFunction::from_mid_with_layouts(
            &MidFunction::from_mir(&borrow_alias_mir).unwrap(),
            &layouts,
        )
        .unwrap();
        if let LowOp::Call { abi, .. } = &mut wk_low.blocks[0].instructions[0].op {
            abi.returns_fresh = true;
            abi.return_ownership = ReturnOwnership::Fresh;
        }
        if let LowOp::Call { abi, .. } = &mut wk_low.blocks[0].instructions[1].op {
            abi.argument_access = vec![ArgumentAccess::Read];
            abi.param_ownership = vec![ParamOwnership::Borrowed];
        }
        attach(
            &mut wk_low,
            2,
            AcyclicWitnessReason::FreshDisjoint {
                alloc_site: LowProofDefinition {
                    block: 0,
                    instruction: 0,
                },
                non_alias: MayNotAliasReason::ReceiverFreshAfterValue,
            },
        );
        assert!(
            wk_low.verify().is_err(),
            "talqor_obj_store_weak must invalidate FreshDisjoint"
        );

        // Class with META_HAS_DYNAMIC_TAGS or absent from type_layouts is treated as open/universal SCC.
        let mut dyn_layouts = layouts.clone();
        dyn_layouts.insert(
            "DynBox".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "DynBox".into(),
                type_id: 13,
                is_structure: false,
                header_bytes: hdr,
                num_slots: 0,
                byte_size: hdr,
                flags: crate::runtime::META_HAS_DYNAMIC_TAGS
                    | crate::runtime::META_NO_ARC_SLOTS
                    | crate::runtime::META_MAY_CYCLE,
                slot_tags: vec![],
                fields: vec![],
            },
        );
        for open_cls in ["DynBox", "ExternalMissing"] {
            let open_mir = function(
                "open_class",
                vec![TyKind::Class("Node".into()), TyKind::Class(open_cls.into())],
                TyKind::Void,
                vec![
                    local(0, "rx", TyKind::Class("Node".into())),
                    local(1, "ext", TyKind::Class(open_cls.into())),
                    local(2, "a", TyKind::Int64),
                ],
                vec![block(
                    0,
                    vec![MirStmt::Assign(
                        2,
                        store_call(MirOperand::Local(0), MirOperand::Local(1)),
                    )],
                    MirTerminator::ReturnVoid,
                )],
            );
            let mut open_low = LowFunction::from_mid_with_layouts(
                &MidFunction::from_mir(&open_mir).unwrap(),
                &dyn_layouts,
            )
            .unwrap();
            open_low.signature.param_ownership =
                vec![ParamOwnership::MoveUnique, ParamOwnership::Borrowed];
            attach(
                &mut open_low,
                0,
                AcyclicWitnessReason::UniqueOwnedDisjoint {
                    non_alias: MayNotAliasReason::NullOrDisjointTypes,
                },
            );
            assert!(
                open_low.verify().is_err(),
                "{open_cls} must be rejected by NullOrDisjointTypes"
            );
            attach(
                &mut open_low,
                0,
                AcyclicWitnessReason::DiffScc {
                    receiver_scc: 1,
                    value_scc: 2,
                    receiver_cyclic: true,
                    value_cyclic: true,
                },
            );
            assert!(
                open_low.verify().is_err(),
                "{open_cls} must require universal cyclic SCC"
            );
            // `#71` §3.1: universal SCC (0) vs closed cyclic SCC must ALSO be rejected.
            attach(
                &mut open_low,
                0,
                AcyclicWitnessReason::DiffScc {
                    receiver_scc: node_scc,
                    value_scc: SCC_ID_UNIVERSAL,
                    receiver_cyclic: node_cyc,
                    value_cyclic: true,
                },
            );
            assert!(open_low
                .verify()
                .expect_err("DiffScc with universal SCC vs closed SCC must fail")
                .contains("universal SCC"));
        }
    }

    #[test]
    fn milestone_3b_abi_stats_store_flags_indvar_and_r8_contracts() {
        let mut s = SsccCompileStats::ZERO;
        assert_eq!(s.total(), 0);
        s.merge(SsccCompileStats {
            emitted: 1,
            eliminated_diffscc: 2,
            eliminated_fresh: 3,
            eliminated_unique: 4,
            eliminated_leaf: 5,
        });
        assert_eq!(s.total(), 15);

        // `store_flags = 4` (`ARC_STORE_FLAG_NON_HEAP_BASE`) succeeds; `8` is rejected;
        // `attach_verified_proofs` rolls back on Err.
        let hdr = crate::runtime::TALQOR_OBJ_HEADER_BYTES;
        let make_flag_mir = |flags: i64| {
            function(
                "check_flags",
                vec![TyKind::Object, TyKind::Object],
                TyKind::Void,
                vec![
                    local(0, "a", TyKind::Object),
                    local(1, "b", TyKind::Object),
                    local(2, "t", TyKind::Int64),
                ],
                vec![block(
                    0,
                    vec![MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_obj_store_ptr".into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(hdr as i64),
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                MirOperand::Local(1),
                                MirOperand::ConstInt(flags),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64; 6],
                            ret_ty: TyKind::Void,
                        },
                    )],
                    MirTerminator::ReturnVoid,
                )],
            )
        };
        LowFunction::from_mid(&MidFunction::from_mir(&make_flag_mir(
            crate::runtime::ARC_STORE_FLAG_NON_HEAP_BASE,
        ))
        .unwrap())
        .expect("store_flags=4 must succeed");
        assert!(
            LowFunction::from_mid(&MidFunction::from_mir(&make_flag_mir(8)).unwrap())
                .expect_err("store_flags=8 must fail")
                .contains("store_flags")
        );

        // `from_mid_with_abis` + R8a double-move rejection + retain-before-move acceptance.
        let mut abis = ModuleCallAbiMap::new();
        abis.insert(
            "consume".into(),
            FunctionCallAbiSummary {
                param_access: vec![ArgumentAccess::Capture],
                param_ownership: vec![ParamOwnership::Move],
                param_no_header_writes: vec![false],
                return_ownership: ReturnOwnership::None,
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );
        let double_move = function(
            "caller_bad",
            vec![TyKind::Object],
            TyKind::Void,
            vec![
                local(0, "x", TyKind::Object),
                local(1, "a", TyKind::Int64),
                local(2, "b", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        1,
                        MirRValue::Call {
                            func: "consume".into(),
                            args: vec![MirOperand::Local(0)],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        2,
                        MirRValue::Call {
                            func: "consume".into(),
                            args: vec![MirOperand::Local(0)],
                            ret_ty: TyKind::Void,
                        },
                    ),
                ],
                MirTerminator::ReturnVoid,
            )],
        );
        abis.insert(
            "caller_bad".into(),
            FunctionCallAbiSummary {
                param_access: vec![ArgumentAccess::Capture],
                param_ownership: vec![ParamOwnership::Move],
                param_no_header_writes: vec![false],
                return_ownership: ReturnOwnership::None,
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );
        assert!(LowFunction::from_mid_with_abis(
            &MidFunction::from_mir(&double_move).unwrap(),
            &BTreeMap::new(),
            Some(&abis),
        )
        .expect_err("double Move must be rejected by R8")
        .contains("R8"));

        let retained_move = function(
            "caller_ok",
            vec![TyKind::Object],
            TyKind::Void,
            vec![
                local(0, "x", TyKind::Object),
                local(1, "r", TyKind::Int64),
                local(2, "a", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_retain".into(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                MirOperand::Local(0),
                            ],
                            arg_types: vec![TyKind::Int64; 2],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        2,
                        MirRValue::Call {
                            func: "consume".into(),
                            args: vec![MirOperand::Local(0)],
                            ret_ty: TyKind::Void,
                        },
                    ),
                ],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut ok_low = LowFunction::from_mid_with_abis(
            &MidFunction::from_mir(&retained_move).unwrap(),
            &BTreeMap::new(),
            Some(&abis),
        )
        .expect("retained Borrowed -> Move must pass R8");
        let prev = ok_low.proofs.len();
        assert!(ok_low
            .attach_verified_proofs(vec![LowProof {
                id: 0,
                kind: LowProofKind::DominatingGuard {
                    condition: LowOperand {
                        ty: LowType::I1,
                        kind: LowOperandKind::ConstBool(true),
                    },
                },
                definition: LowProofDefinition {
                    block: 0,
                    instruction: 0,
                },
            }])
            .is_err());
        assert_eq!(
            ok_low.proofs.len(),
            prev,
            "attach_verified_proofs must truncate on Err"
        );
    }

    #[test]
    fn milestone_3c_r8c_r9_stack_slot_and_inline_barrier_verifier_contracts() {
        let hdr = crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64;

        // 1. `record_low_codegen_counts` updates process counters monotonically without
        //    poisoning the process-global fallback counter asserted by parallel JIT tests.
        let before = low_codegen_counters();
        record_low_codegen_counts(3, 0);
        let after = low_codegen_counters();
        assert!(after.0 >= before.0 + 3 && after.1 >= before.1);

        // 2. R9: raw `LowOp::Store` of cycle-capable pointer into `Object` rejected.
        let store_mir = function(
            "raw_store",
            vec![TyKind::Object, TyKind::Object],
            TyKind::Void,
            vec![
                local(0, "rx", TyKind::Object),
                local(1, "v", TyKind::Object),
                local(2, "t", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "noop".into(),
                        args: vec![],
                        arg_types: vec![],
                        ret_ty: TyKind::Void,
                    },
                )],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut store_low =
            LowFunction::from_mid(&MidFunction::from_mir(&store_mir).unwrap()).unwrap();
        let rx_id = store_low.values[0].id;
        let v_id = store_low.values[1].id;
        let inst0 = &mut store_low.blocks[0].instructions[0];
        inst0.op = LowOp::Store {
            address: LowOperand {
                ty: LowType::Pointer(LowPointerKind::Object),
                kind: LowOperandKind::Value(rx_id),
            },
            value: LowOperand {
                ty: LowType::Pointer(LowPointerKind::Object),
                kind: LowOperandKind::Value(v_id),
            },
            stored_ty: LowType::Pointer(LowPointerKind::Object),
            alias: LowAliasClass::Unknown,
            alignment: 8,
        };
        inst0.effect = LowEffectKind::Write;
        assert!(store_low
            .verify()
            .expect_err("R9 raw heap pointer store must fail")
            .contains("R9"));

        // 3. `ListLoadUnchecked` rejects pointer `element_ty`.
        let list_mir = function(
            "list_load",
            vec![TyKind::list_of(TyKind::Object), TyKind::Int64],
            TyKind::Object,
            vec![
                local(0, "xs", TyKind::list_of(TyKind::Object)),
                local(1, "i", TyKind::Int64),
                local(2, "out", TyKind::Object),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_get".into(),
                        args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Object,
                    },
                )],
                MirTerminator::Return(MirOperand::Local(2)),
            )],
        );
        let mut list_low =
            LowFunction::from_mid(&MidFunction::from_mir(&list_mir).unwrap()).unwrap();
        let list_inst = &mut list_low.blocks[0].instructions[0];
        list_inst.op = LowOp::ListLoadUnchecked {
            list: LowOperand {
                ty: LowType::Pointer(LowPointerKind::List),
                kind: LowOperandKind::Value(0),
            },
            index: LowOperand {
                ty: LowType::I64,
                kind: LowOperandKind::Value(1),
            },
            element_ty: LowType::Pointer(LowPointerKind::Object),
            proof: 0,
            alias: LowAliasClass::Unknown,
        };
        list_inst.effect = LowEffectKind::Read;
        assert!(list_low
            .verify()
            .expect_err("ListLoadUnchecked with pointer element_ty must fail")
            .contains("scalar element_ty"));

        // 4. `talqor_obj_set` rejected as `AcyclicStoreWitness` site (`#126` C1).
        let obj_set_mir = function(
            "obj_set",
            vec![TyKind::Object, TyKind::Int64],
            TyKind::Void,
            vec![
                local(0, "rx", TyKind::Object),
                local(1, "v", TyKind::Int64),
                local(2, "t", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_obj_set".into(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::Local(1),
                        ],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Void,
                    },
                )],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut obj_set_low =
            LowFunction::from_mid(&MidFunction::from_mir(&obj_set_mir).unwrap()).unwrap();
        let (os_rx, os_val, os_eff) = {
            let inst = &obj_set_low.blocks[0].instructions[0];
            let LowOp::Call { args, .. } = &inst.op else {
                panic!("call")
            };
            (args[0].clone(), args[2].clone(), inst.effect_flow.unwrap().input)
        };
        assert!(obj_set_low
            .attach_verified_proofs(vec![LowProof {
                id: 0,
                kind: LowProofKind::AcyclicStoreWitness {
                    receiver: os_rx,
                    value: os_val,
                    effect_token: os_eff,
                    reason: AcyclicWitnessReason::LeafVal,
                },
                definition: LowProofDefinition {
                    block: 0,
                    instruction: 0,
                },
            }])
            .expect_err("talqor_obj_set must not be a witness site")
            .contains("recognized store site"));

        // 5. `talqor_intrinsic_obj_store_any`: `LeafVal` accepts const `TAG_INT` on `TyKind::Any`,
        //    rejects dynamic tag, and rejects `store_flags = 8`.
        let any_mir = function(
            "store_any",
            vec![TyKind::Object, TyKind::Any, TyKind::Int64],
            TyKind::Void,
            vec![
                local(0, "rx", TyKind::Object),
                local(1, "v", TyKind::Any),
                local(2, "tag", TyKind::Int64),
                local(3, "t", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_obj_store_any".into(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(hdr),
                            MirOperand::Local(1),
                            MirOperand::ConstInt(crate::runtime::TAG_INT),
                            MirOperand::ConstInt(crate::runtime::ARC_STORE_FLAG_NON_HEAP_BASE),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64; 6],
                        ret_ty: TyKind::Void,
                    },
                )],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut any_low =
            LowFunction::from_mid(&MidFunction::from_mir(&any_mir).unwrap()).unwrap();
        let (any_rx, any_val, any_eff) = {
            let inst = &any_low.blocks[0].instructions[0];
            let LowOp::Call { args, .. } = &inst.op else {
                panic!("call")
            };
            (args[0].clone(), args[2].clone(), inst.effect_flow.unwrap().input)
        };
        any_low
            .attach_verified_proofs(vec![LowProof {
                id: 0,
                kind: LowProofKind::AcyclicStoreWitness {
                    receiver: any_rx,
                    value: any_val,
                    effect_token: any_eff,
                    reason: AcyclicWitnessReason::LeafVal,
                },
                definition: LowProofDefinition {
                    block: 0,
                    instruction: 0,
                },
            }])
            .expect("const TAG_INT on talqor_intrinsic_obj_store_any must pass LeafVal");
        if let LowOp::Call { args, .. } = &mut any_low.blocks[0].instructions[0].op {
            args[3] = LowOperand {
                ty: LowType::I64,
                kind: LowOperandKind::Value(2),
            };
        }
        assert!(any_low
            .verify()
            .expect_err("dynamic tag on talqor_intrinsic_obj_store_any must fail LeafVal")
            .contains("compile-time leaf tag"));
        any_low.proofs.clear();
        if let LowOp::Call { args, .. } = &mut any_low.blocks[0].instructions[0].op {
            args[4] = LowOperand {
                ty: LowType::I64,
                kind: LowOperandKind::ConstInt(8),
            };
        }
        assert!(any_low
            .verify()
            .expect_err("store_flags=8 on talqor_intrinsic_obj_store_any must fail")
            .contains("store_flags"));

        // 6. `ReleaseStackSlot` on scalar-only slot & `ArcRelease` on `StructSlot` rejected.
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "Point".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Point".into(),
                type_id: 1,
                is_structure: true,
                header_bytes: 0,
                num_slots: 1,
                byte_size: 8,
                flags: crate::runtime::META_IS_STRUCTURE | crate::runtime::META_NO_ARC_SLOTS,
                slot_tags: vec![crate::runtime::TAG_INT],
                fields: vec![MirFieldLayout {
                    name: "x".into(),
                    ty: TyKind::Int64,
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 1,
                    byte_offset: 0,
                    storage: MirFieldStorageKind::ScalarI64,
                }],
            },
        );
        let slot_mir = function(
            "slot_checks",
            vec![],
            TyKind::Void,
            vec![local(0, "p", TyKind::Int64), local(1, "t", TyKind::None)],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        0,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_struct_stack_alloc".into(),
                            args: vec![
                                MirOperand::ConstInt(1),
                                MirOperand::ConstInt(1),
                                MirOperand::ConstInt(8),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "noop".into(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::None,
                        },
                    ),
                ],
                MirTerminator::ReturnVoid,
            )],
        );
        let slot_base = prepare_low_module(
            &MirModule {
                functions: vec![slot_mir],
                externs: vec![],
                type_layouts: layouts,
            },
            None,
            None,
            LowPrepareOptions::default(),
        )
        .unwrap()
        .functions
        .pop()
        .unwrap();
        let slot_val = slot_base.blocks[0].instructions[0].result;
        let noop_idx = slot_base.blocks[0]
            .instructions
            .iter()
            .position(|i| {
                matches!(&i.op, LowOp::Call { callee: LowCallee::Runtime(n), .. } if n == "noop")
            })
            .unwrap();
        let mut bad_rel_slot = slot_base.clone();
        bad_rel_slot.blocks[0].instructions[noop_idx].op =
            LowOp::ReleaseStackSlot { slot_id: 1 };
        bad_rel_slot.blocks[0].instructions[noop_idx].effect = LowEffectKind::Write;
        assert!(bad_rel_slot
            .verify()
            .expect_err("ReleaseStackSlot on scalar-only slot must fail")
            .contains("scalar-only"));
        let mut bad_arc_slot = slot_base;
        bad_arc_slot.blocks[0].instructions[noop_idx].op = LowOp::ArcRelease {
            tag: crate::runtime::TAG_OBJECT,
            value: LowOperand {
                ty: LowType::Pointer(LowPointerKind::StructSlot),
                kind: LowOperandKind::Value(slot_val),
            },
        };
        bad_arc_slot.blocks[0].instructions[noop_idx].effect = LowEffectKind::Write;
        assert!(bad_arc_slot
            .verify()
            .expect_err("ArcRelease on StructSlot must fail")
            .contains("StructSlot"));

        // 7. Missing `inline_struct_barriers` entry & non-`Object` barrier root rejected.
        let barrier_mir = function(
            "inline_barrier",
            vec![TyKind::Object],
            TyKind::Void,
            vec![
                local(0, "c", TyKind::Object),
                local(1, "p", TyKind::Int64),
                local(2, "t", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_ptr_offset".into(),
                            args: vec![MirOperand::Local(0), MirOperand::ConstInt(hdr)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        2,
                        MirRValue::Call {
                            func: "mutate_inline".into(),
                            args: vec![MirOperand::Local(1)],
                            ret_ty: TyKind::Void,
                        },
                    ),
                ],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut barrier_low = prepare_low_module(
            &MirModule {
                functions: vec![barrier_mir],
                externs: vec![],
                type_layouts: Default::default(),
            },
            None,
            None,
            LowPrepareOptions::default(),
        )
        .unwrap()
        .functions
        .pop()
        .unwrap();
        assert!(!barrier_low.inline_struct_barriers.is_empty());
        barrier_low.verify().unwrap();
        let mut non_obj_root = barrier_low.clone();
        let ptr_val = non_obj_root.blocks[0].instructions[0].result;
        non_obj_root
            .inline_struct_barriers
            .values_mut()
            .next()
            .unwrap()[0]
            .root = ptr_val;
        assert!(non_obj_root
            .verify()
            .expect_err("non-Object barrier root must fail")
            .contains("Pointer(Object)"));
        barrier_low.inline_struct_barriers.clear();
        assert!(barrier_low
            .verify()
            .expect_err("missing inline_struct_barriers must fail")
            .contains("inline_struct_barriers"));

        // 8. R8c-1 (dangling borrowed derivative), R8c-2 (wrong anchor), R8c-3 (unretained getter return).
        let mut abis = ModuleCallAbiMap::new();
        abis.insert(
            "consume".into(),
            FunctionCallAbiSummary {
                param_access: vec![ArgumentAccess::Capture],
                param_ownership: vec![ParamOwnership::Move],
                param_no_header_writes: vec![false],
                return_ownership: ReturnOwnership::None,
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );
        abis.insert(
            "borrow_child".into(),
            FunctionCallAbiSummary {
                param_access: vec![ArgumentAccess::Read],
                param_ownership: vec![ParamOwnership::Borrowed],
                param_no_header_writes: vec![true],
                return_ownership: ReturnOwnership::Borrowed {
                    param_index: Some(0),
                },
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );
        abis.insert(
            "dangling".into(),
            FunctionCallAbiSummary {
                param_access: vec![ArgumentAccess::Capture],
                param_ownership: vec![ParamOwnership::Move],
                param_no_header_writes: vec![false],
                return_ownership: ReturnOwnership::None,
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );
        let dangling_mir = function(
            "dangling",
            vec![TyKind::Object],
            TyKind::Void,
            vec![
                local(0, "x", TyKind::Object),
                local(1, "c", TyKind::Object),
                local(2, "a", TyKind::Int64),
                local(3, "b", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        1,
                        MirRValue::Call {
                            func: "borrow_child".into(),
                            args: vec![MirOperand::Local(0)],
                            ret_ty: TyKind::Object,
                        },
                    ),
                    MirStmt::Assign(
                        2,
                        MirRValue::Call {
                            func: "consume".into(),
                            args: vec![MirOperand::Local(0)],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_retain".into(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                MirOperand::Local(1),
                            ],
                            arg_types: vec![TyKind::Int64; 2],
                            ret_ty: TyKind::Void,
                        },
                    ),
                ],
                MirTerminator::ReturnVoid,
            )],
        );
        assert!(LowFunction::from_mid_with_abis(
            &MidFunction::from_mir(&dangling_mir).unwrap(),
            &BTreeMap::new(),
            Some(&abis),
        )
        .expect_err("R8c-1 dangling borrow must fail")
        .contains("R8c"));

        abis.insert(
            "bad_borrow_ret".into(),
            FunctionCallAbiSummary {
                param_access: vec![ArgumentAccess::Read, ArgumentAccess::Read],
                param_ownership: vec![ParamOwnership::Borrowed, ParamOwnership::Borrowed],
                param_no_header_writes: vec![true, true],
                return_ownership: ReturnOwnership::Borrowed {
                    param_index: Some(0),
                },
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );
        let bad_anchor = function(
            "bad_borrow_ret",
            vec![TyKind::Object, TyKind::Object],
            TyKind::Object,
            vec![
                local(0, "a", TyKind::Object),
                local(1, "b", TyKind::Object),
            ],
            vec![block(0, vec![], MirTerminator::Return(MirOperand::Local(1)))],
        );
        assert!(LowFunction::from_mid_with_abis(
            &MidFunction::from_mir(&bad_anchor).unwrap(),
            &BTreeMap::new(),
            Some(&abis),
        )
        .expect_err("R8c-2 wrong borrowed return anchor must fail")
        .contains("R8c"));
        let good_anchor = function(
            "bad_borrow_ret",
            vec![TyKind::Object, TyKind::Object],
            TyKind::Object,
            vec![
                local(0, "a", TyKind::Object),
                local(1, "b", TyKind::Object),
            ],
            vec![block(0, vec![], MirTerminator::Return(MirOperand::Local(0)))],
        );
        LowFunction::from_mid_with_abis(
            &MidFunction::from_mir(&good_anchor).unwrap(),
            &BTreeMap::new(),
            Some(&abis),
        )
        .expect("R8c-2 matching borrowed return anchor must succeed");

        let leak_getter = function(
            "leak_getter",
            vec![TyKind::Task],
            TyKind::Object,
            vec![
                local(0, "t", TyKind::Task),
                local(1, "p", TyKind::Object),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_local_ptr".into(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Object,
                    },
                )],
                MirTerminator::Return(MirOperand::Local(1)),
            )],
        );
        assert!(
            LowFunction::from_mid(&MidFunction::from_mir(&leak_getter).unwrap())
                .expect_err("R8c-3 unretained borrowed getter return must fail")
                .contains("R8c")
        );
        let retained_getter = function(
            "retained_getter",
            vec![TyKind::Task],
            TyKind::Object,
            vec![
                local(0, "t", TyKind::Task),
                local(1, "p", TyKind::Object),
                local(2, "r", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_get_local_ptr".into(),
                            args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Object,
                        },
                    ),
                    MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_retain".into(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                MirOperand::Local(1),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ),
                ],
                MirTerminator::Return(MirOperand::Local(1)),
            )],
        );
        LowFunction::from_mid(&MidFunction::from_mir(&retained_getter).unwrap())
            .expect("R8c-3 retained borrowed getter return must succeed");

        // 9. K3: erased `I64` payload (`TyKind::Int64`) with non-leaf `TAG_OBJECT` on
        //    `talqor_intrinsic_obj_store_ptr` rejected by `LeafVal` and `DiffScc`.
        let erased_mir = function(
            "erased_i64",
            vec![TyKind::Object, TyKind::Int64],
            TyKind::Void,
            vec![
                local(0, "rx", TyKind::Object),
                local(1, "raw", TyKind::Int64),
                local(2, "t", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_obj_store_ptr".into(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(hdr),
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            MirOperand::Local(1),
                            MirOperand::ConstInt(1),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64; 6],
                        ret_ty: TyKind::Void,
                    },
                )],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut erased_low =
            LowFunction::from_mid(&MidFunction::from_mir(&erased_mir).unwrap()).unwrap();
        let (er_rx, er_val, er_eff) = {
            let inst = &erased_low.blocks[0].instructions[0];
            let LowOp::Call { args, .. } = &inst.op else {
                panic!("call")
            };
            (args[0].clone(), args[3].clone(), inst.effect_flow.unwrap().input)
        };
        assert!(erased_low
            .attach_verified_proofs(vec![LowProof {
                id: 0,
                kind: LowProofKind::AcyclicStoreWitness {
                    receiver: er_rx,
                    value: er_val,
                    effect_token: er_eff,
                    reason: AcyclicWitnessReason::LeafVal,
                },
                definition: LowProofDefinition {
                    block: 0,
                    instruction: 0,
                },
            }])
            .expect_err("erased i64 payload with TAG_OBJECT must fail LeafVal")
            .contains("erased i64"));

        // 10. K4: `Borrowed { param_index: None }` rejected on `talqor_task_get_local_ptr`.
        let mut bad_getter =
            LowFunction::from_mid(&MidFunction::from_mir(&retained_getter).unwrap()).unwrap();
        if let LowOp::Call { abi, .. } = &mut bad_getter.blocks[0].instructions[0].op {
            abi.return_ownership = ReturnOwnership::Borrowed { param_index: None };
        }
        assert!(bad_getter
            .verify()
            .expect_err("borrowed runtime getter with param_index: None must fail")
            .contains("borrowed runtime getter"));

        // 11. Milestone 3D R8c: multi-param `ReturnOwnership::Borrowed { param_index: None }`.
        let mut multi_abis = ModuleCallAbiMap::new();
        multi_abis.insert(
            "select_borrowed".into(),
            FunctionCallAbiSummary {
                param_access: vec![ArgumentAccess::Read, ArgumentAccess::Read],
                param_ownership: vec![ParamOwnership::Borrowed, ParamOwnership::Borrowed],
                param_no_header_writes: vec![true, true],
                return_ownership: ReturnOwnership::Borrowed { param_index: None },
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );
        multi_abis.insert(
            "consume_obj".into(),
            FunctionCallAbiSummary {
                param_access: vec![ArgumentAccess::Capture],
                param_ownership: vec![ParamOwnership::Move],
                param_no_header_writes: vec![false],
                return_ownership: ReturnOwnership::None,
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );
        multi_abis.insert(
            "caller_multi_bad".into(),
            FunctionCallAbiSummary {
                param_access: vec![ArgumentAccess::Capture, ArgumentAccess::Read],
                param_ownership: vec![ParamOwnership::Move, ParamOwnership::Borrowed],
                param_no_header_writes: vec![false, true],
                return_ownership: ReturnOwnership::Owned,
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );
        let multi_dangling = function(
            "caller_multi_bad",
            vec![TyKind::Object, TyKind::Object],
            TyKind::Object,
            vec![
                local(0, "a", TyKind::Object),
                local(1, "b", TyKind::Object),
                local(2, "r", TyKind::Object),
                local(3, "t", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        2,
                        MirRValue::Call {
                            func: "select_borrowed".into(),
                            args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                            ret_ty: TyKind::Object,
                        },
                    ),
                    MirStmt::Assign(
                        3,
                        MirRValue::Call {
                            func: "consume_obj".into(),
                            args: vec![MirOperand::Local(0)],
                            ret_ty: TyKind::Void,
                        },
                    ),
                ],
                MirTerminator::Return(MirOperand::Local(2)),
            )],
        );
        assert!(LowFunction::from_mid_with_abis(
            &MidFunction::from_mir(&multi_dangling).unwrap(),
            &BTreeMap::new(),
            Some(&multi_abis),
        )
        .expect_err("unretained multi-param Borrowed return used after arg Move must fail R8c")
        .contains("R8c"));

        let multi_retained = function(
            "caller_multi_bad",
            vec![TyKind::Object, TyKind::Object],
            TyKind::Object,
            vec![
                local(0, "a", TyKind::Object),
                local(1, "b", TyKind::Object),
                local(2, "r", TyKind::Object),
                local(3, "t1", TyKind::Int64),
                local(4, "t2", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        2,
                        MirRValue::Call {
                            func: "select_borrowed".into(),
                            args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                            ret_ty: TyKind::Object,
                        },
                    ),
                    MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_retain".into(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                MirOperand::Local(2),
                            ],
                            arg_types: vec![TyKind::Int64; 2],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::Call {
                            func: "consume_obj".into(),
                            args: vec![MirOperand::Local(0)],
                            ret_ty: TyKind::Void,
                        },
                    ),
                ],
                MirTerminator::Return(MirOperand::Local(2)),
            )],
        );
        LowFunction::from_mid_with_abis(
            &MidFunction::from_mir(&multi_retained).unwrap(),
            &BTreeMap::new(),
            Some(&multi_abis),
        )
        .expect("retained multi-param Borrowed return before arg Move must pass R8c");
    }

    #[test]
    fn r8_lin_state_join_retained_borrow_and_owned_allows_single_move() {
        assert_eq!(LinState::Owned(1).join(LinState::Borrowed(1)), LinState::Owned(1));
        assert_eq!(LinState::Borrowed(1).join(LinState::Owned(1)), LinState::Owned(1));
        assert_eq!(LinState::Owned(2).join(LinState::Borrowed(1)), LinState::Owned(1));
        assert_eq!(LinState::Owned(1).join(LinState::Borrowed(0)), LinState::Borrowed(0));
        assert_eq!(LinState::Borrowed(0).join(LinState::Owned(2)), LinState::Borrowed(0));
        // Associativity check across mixed Owned/Borrowed triples.
        let states = [
            LinState::Owned(1),
            LinState::Owned(2),
            LinState::Borrowed(0),
            LinState::Borrowed(1),
            LinState::Borrowed(2),
            LinState::Severed,
            LinState::Consumed,
            LinState::MaybeConsumed,
        ];
        for a in states {
            for b in states {
                assert_eq!(a.join(b), b.join(a));
                for c in states {
                    assert_eq!(a.join(b).join(c), a.join(b.join(c)));
                }
            }
        }
    }
}

#[cfg(test)]
#[path = "low_verifier_neg_tests.rs"]
mod low_verifier_neg_tests;
