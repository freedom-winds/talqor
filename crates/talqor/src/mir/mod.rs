//! MIR — Mid-level Intermediate Representation
//!
//! Per tech route S4.5, MIR is Talqor's **formal semantic boundary**.
//! Phase 2: RuntimeCall for objects, collections, closures, iterators, exceptions.

pub mod low;
pub mod lean_export;
pub mod mid;
pub mod opt;

use crate::ast::{BinaryOp, UnaryOp};
use crate::hir::{
    self, HirEnum, HirExpr, HirExternFunction, HirFunction, HirMatchExprArm, HirMatchPattern,
    HirMatchStmtArm, HirModule, HirStmt, TyKind,
};
use crate::mir::opt::MirRuntimeIntrinsic;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

pub type LocalId = u32;
pub type BlockId = u32;

// ---------------------------------------------------------------------------
// MIR static layout metadata (Milestone 2A)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirFieldStorageKind {
    ScalarI64,
    ScalarF64,
    ScalarBool,
    ArcPtr {
        tag: i64,
    },
    WeakPtr,
    ScalarNullable,
    DynamicAny,
    InlineStruct {
        struct_name: String,
        byte_size: usize,
        num_slots: usize,
    },
    /// Closed tagged-union payload pair `[SLOT_TAG_DYNAMIC_PAYLOAD, SLOT_TAG_DYNAMIC_TAG]`
    /// holding any of `payload_tys` across variants of an enum.
    EnumPayload {
        payload_tys: Vec<TyKind>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirFieldLayout {
    pub name: String,
    pub ty: TyKind,
    pub field_idx: usize,
    pub slot_offset: usize,
    pub num_slots: usize,
    pub byte_offset: i64,
    pub storage: MirFieldStorageKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirVtableSlot {
    pub slot_idx: usize,
    pub method_name: String,
    pub target_func: String,
    pub declaring_class: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirTypeLayout {
    pub name: String,
    pub type_id: i64,
    pub is_structure: bool,
    pub header_bytes: usize,
    pub num_slots: usize,
    pub byte_size: usize,
    pub flags: i64,
    pub slot_tags: Vec<i64>,
    pub fields: Vec<MirFieldLayout>,
    pub super_class: Option<String>,
    pub vtable_slots: Vec<MirVtableSlot>,
}

impl MirTypeLayout {
    pub fn is_enum(&self) -> bool {
        self.fields
            .iter()
            .any(|f| matches!(f.storage, MirFieldStorageKind::EnumPayload { .. }))
    }

    pub fn has_arc_or_dynamic_slots(&self) -> bool {
        (self.flags & crate::runtime::META_NO_ARC_SLOTS) == 0
    }

    /// Returns `(stack_byte_offset, tag_or_SLOT_TAG_DYNAMIC_PAYLOAD)` for every
    /// ARC-managed pointer slot or dynamically-tagged `Any` payload slot in a
    /// 0-based stack-allocated value `struct` representation.
    pub fn arc_and_dynamic_slot_byte_offsets(&self) -> Vec<(u32, i64)> {
        if (self.flags & crate::runtime::META_NO_ARC_SLOTS) != 0 {
            return Vec::new();
        }
        let mut scalar_nullable_slots = HashSet::new();
        for f in &self.fields {
            if matches!(f.storage, MirFieldStorageKind::ScalarNullable) {
                scalar_nullable_slots.insert(f.slot_offset);
            }
        }
        self.slot_tags
            .iter()
            .copied()
            .enumerate()
            .filter_map(|(slot_idx, tag)| {
                if scalar_nullable_slots.contains(&slot_idx) {
                    return None;
                }
                if crate::runtime::is_arc_tag(tag)
                    || tag == crate::runtime::SLOT_TAG_DYNAMIC_PAYLOAD
                {
                    Some(((slot_idx * 8) as u32, tag))
                } else {
                    None
                }
            })
            .collect()
    }

    pub fn field(&self, field_idx: usize) -> Option<&MirFieldLayout> {
        self.fields.get(field_idx)
    }

    pub fn may_contain_float_or_any(&self, layouts: &BTreeMap<String, MirTypeLayout>) -> bool {
        fn check(
            layout: &MirTypeLayout,
            layouts: &BTreeMap<String, MirTypeLayout>,
            visited: &mut HashSet<String>,
        ) -> bool {
            if !visited.insert(layout.name.clone()) {
                return false;
            }
            for field in &layout.fields {
                match &field.storage {
                    MirFieldStorageKind::ScalarF64 | MirFieldStorageKind::DynamicAny => {
                        return true;
                    }
                    MirFieldStorageKind::ScalarNullable => {
                        if *field.ty.non_null() == TyKind::Float64 {
                            return true;
                        }
                    }
                    MirFieldStorageKind::InlineStruct { struct_name, .. } => {
                        if let Some(sub) = layouts.get(struct_name) {
                            if check(sub, layouts, visited) {
                                return true;
                            }
                        }
                    }
                    MirFieldStorageKind::ArcPtr { .. } => {
                        if let TyKind::Nullable(inner) = &field.ty {
                            if let TyKind::Class(sub_name) = inner.as_ref() {
                                if let Some(sub) = layouts.get(sub_name) {
                                    if sub.is_structure && check(sub, layouts, visited) {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                    MirFieldStorageKind::EnumPayload { payload_tys } => {
                        if payload_tys
                            .iter()
                            .any(|ty| matches!(ty.non_null(), TyKind::Float64 | TyKind::Any))
                        {
                            return true;
                        }
                    }
                    MirFieldStorageKind::ScalarI64
                    | MirFieldStorageKind::ScalarBool
                    | MirFieldStorageKind::WeakPtr => {}
                }
            }
            false
        }
        let mut visited = HashSet::new();
        check(self, layouts, &mut visited)
    }
}

/// Walks `MirTypeLayout.super_class` up to the root ancestor class (cycle-guarded)
/// so MIR field-aliasing, `FieldWriteSummary`, GVN, LICM, `MidArcOpt`, and LLVM TBAA
/// treat inherited prefix fields on `Base` and `Sub` as the same alias class.
pub(crate) fn root_ancestor_class<'a>(
    class_name: &'a str,
    layouts: &'a BTreeMap<String, MirTypeLayout>,
) -> &'a str {
    let mut cur = class_name;
    let mut steps = 0usize;
    while let Some(layout) = layouts.get(cur) {
        let Some(ref sup) = layout.super_class else {
            break;
        };
        if steps > layouts.len() || !layouts.contains_key(sup.as_str()) {
            break;
        }
        steps += 1;
        cur = sup.as_str();
    }
    cur
}

fn build_type_layouts(
    classes: &HashMap<String, hir::HirClass>,
    enum_defs: &[HirEnum],
) -> BTreeMap<String, MirTypeLayout> {
    fn resolve_one(
        name: &str,
        classes: &HashMap<String, hir::HirClass>,
        resolving: &mut HashSet<String>,
        out: &mut BTreeMap<String, MirTypeLayout>,
    ) -> Option<MirTypeLayout> {
        if let Some(existing) = out.get(name) {
            return Some(existing.clone());
        }
        let cls = classes.get(name)?;
        if !resolving.insert(name.to_string()) {
            return None;
        }

        let header_bytes = if cls.is_structure {
            0
        } else {
            crate::runtime::TALQOR_OBJ_HEADER_BYTES
        };
        let mut ordered_fields = cls.fields.clone();
        ordered_fields.sort_by_key(|f| f.index);

        let mut cur_slot = 0usize;
        let mut slot_tags = Vec::new();
        let mut fields = Vec::with_capacity(ordered_fields.len());

        for (pos, field) in ordered_fields.iter().enumerate() {
            let field_idx = pos;
            let slot_offset = cur_slot;
            let byte_offset = (header_bytes + slot_offset * 8) as i64;

            let (num_slots, storage) = if field.is_weak {
                slot_tags.push(crate::runtime::TAG_WEAK);
                (1, MirFieldStorageKind::WeakPtr)
            } else {
                match &field.ty {
                    TyKind::Int64 | TyKind::Void | TyKind::None => {
                        slot_tags.push(crate::runtime::TAG_INT);
                        (1, MirFieldStorageKind::ScalarI64)
                    }
                    TyKind::Float64 => {
                        slot_tags.push(crate::runtime::TAG_FLOAT);
                        (1, MirFieldStorageKind::ScalarF64)
                    }
                    TyKind::Bool => {
                        slot_tags.push(crate::runtime::TAG_BOOL);
                        (1, MirFieldStorageKind::ScalarBool)
                    }
                    ty if is_scalar_nullable(ty) => {
                        slot_tags.push(crate::runtime::SLOT_TAG_DYNAMIC_PAYLOAD);
                        slot_tags.push(crate::runtime::SLOT_TAG_DYNAMIC_TAG);
                        (2, MirFieldStorageKind::ScalarNullable)
                    }
                    TyKind::Any => {
                        slot_tags.push(crate::runtime::SLOT_TAG_DYNAMIC_PAYLOAD);
                        slot_tags.push(crate::runtime::SLOT_TAG_DYNAMIC_TAG);
                        (2, MirFieldStorageKind::DynamicAny)
                    }
                    TyKind::Class(sub_name)
                        if classes.get(sub_name).is_some_and(|c| c.is_structure) =>
                    {
                        if let Some(sub_layout) = resolve_one(sub_name, classes, resolving, out) {
                            slot_tags.extend_from_slice(&sub_layout.slot_tags);
                            (
                                sub_layout.num_slots,
                                MirFieldStorageKind::InlineStruct {
                                    struct_name: sub_name.clone(),
                                    byte_size: sub_layout.byte_size,
                                    num_slots: sub_layout.num_slots,
                                },
                            )
                        } else {
                            // Guard against malformed cyclic value-struct definitions.
                            let tag = crate::runtime::TAG_OBJECT;
                            slot_tags.push(tag);
                            (1, MirFieldStorageKind::ArcPtr { tag })
                        }
                    }
                    other => {
                        let tag = other.tag();
                        slot_tags.push(tag);
                        (1, MirFieldStorageKind::ArcPtr { tag })
                    }
                }
            };

            cur_slot += num_slots;
            fields.push(MirFieldLayout {
                name: field.name.clone(),
                ty: field.ty.clone(),
                field_idx,
                slot_offset,
                num_slots,
                byte_offset,
                storage,
            });
        }

        resolving.remove(name);

        let num_slots = slot_tags.len();
        let byte_size = header_bytes + num_slots * 8;
        let has_arc_or_dynamic = fields.iter().any(|f| match &f.storage {
            MirFieldStorageKind::ScalarI64
            | MirFieldStorageKind::ScalarF64
            | MirFieldStorageKind::ScalarBool
            | MirFieldStorageKind::ScalarNullable => false,
            MirFieldStorageKind::InlineStruct { struct_name, .. } => out
                .get(struct_name)
                .is_none_or(|sub| (sub.flags & crate::runtime::META_NO_ARC_SLOTS) == 0),
            MirFieldStorageKind::ArcPtr { .. }
            | MirFieldStorageKind::WeakPtr
            | MirFieldStorageKind::DynamicAny
            | MirFieldStorageKind::EnumPayload { .. } => true,
        });

        let mut flags = 0i64;
        if cls.is_structure {
            flags |= crate::runtime::META_IS_STRUCTURE;
        }
        if !has_arc_or_dynamic {
            flags |= crate::runtime::META_NO_ARC_SLOTS;
        }

        let vtable_slots = if cls.is_structure {
            Vec::new()
        } else {
            cls.vtable_slots
                .iter()
                .map(|s| MirVtableSlot {
                    slot_idx: s.slot_idx,
                    method_name: s.method_name.clone(),
                    target_func: s.target_func.clone(),
                    declaring_class: s.declaring_class.clone(),
                })
                .collect()
        };

        let layout = MirTypeLayout {
            name: cls.name.clone(),
            type_id: cls.class_id,
            is_structure: cls.is_structure,
            header_bytes,
            num_slots,
            byte_size,
            flags,
            slot_tags,
            fields,
            super_class: if cls.is_structure {
                None
            } else {
                cls.super_class.clone()
            },
            vtable_slots,
        };
        out.insert(name.to_string(), layout.clone());
        Some(layout)
    }

    let mut names: Vec<String> = classes.keys().cloned().collect();
    names.sort();
    let mut out = BTreeMap::new();
    let mut resolving = HashSet::new();
    for name in &names {
        let _ = resolve_one(name, classes, &mut resolving, &mut out);
    }

    for enum_def in enum_defs {
        if !enum_def.has_payload {
            continue;
        }
        let max_arity = enum_def
            .variants
            .iter()
            .map(|v| v.payload_tys.len())
            .max()
            .unwrap_or(0);
        let header_bytes = crate::runtime::TALQOR_OBJ_HEADER_BYTES;
        let mut slot_tags = Vec::with_capacity(1 + max_arity * 2);
        let mut fields = Vec::with_capacity(1 + max_arity);

        // Slot 0 (+24): discriminant i64
        slot_tags.push(crate::runtime::TAG_INT);
        fields.push(MirFieldLayout {
            name: "__disc".to_string(),
            ty: TyKind::Int64,
            field_idx: 0,
            slot_offset: 0,
            num_slots: 1,
            byte_offset: header_bytes as i64,
            storage: MirFieldStorageKind::ScalarI64,
        });

        let mut has_arc_or_dynamic = false;
        for k in 0..max_arity {
            let mut slot_payload_tys = Vec::new();
            for variant in &enum_def.variants {
                if let Some(pty) = variant.payload_tys.get(k) {
                    if pty.is_pointer() || *pty == TyKind::Any {
                        has_arc_or_dynamic = true;
                    }
                    if !slot_payload_tys.contains(pty) {
                        slot_payload_tys.push(pty.clone());
                    }
                }
            }
            let slot_offset = 1 + 2 * k;
            let byte_offset = (header_bytes + slot_offset * 8) as i64;
            slot_tags.push(crate::runtime::SLOT_TAG_DYNAMIC_PAYLOAD);
            slot_tags.push(crate::runtime::SLOT_TAG_DYNAMIC_TAG);
            fields.push(MirFieldLayout {
                name: format!("__payload_{}", k),
                ty: TyKind::Any,
                field_idx: 1 + k,
                slot_offset,
                num_slots: 2,
                byte_offset,
                storage: MirFieldStorageKind::EnumPayload {
                    payload_tys: slot_payload_tys,
                },
            });
        }

        let num_slots = slot_tags.len();
        let byte_size = header_bytes + num_slots * 8;
        let mut flags = 0i64;
        if !has_arc_or_dynamic {
            flags |= crate::runtime::META_NO_ARC_SLOTS;
        }
        out.insert(
            enum_def.name.clone(),
            MirTypeLayout {
                name: enum_def.name.clone(),
                type_id: enum_def.type_id,
                is_structure: false,
                header_bytes,
                num_slots,
                byte_size,
                flags,
                slot_tags,
                fields,
                super_class: None,
                vtable_slots: Vec::new(),
            },
        );
    }

    let _ = crate::mir::opt::type_scc::sharpen_meta_may_cycle(&mut out);

    out
}

// ---------------------------------------------------------------------------
// MIR nodes
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct MirModule {
    pub functions: Vec<MirFunction>,
    /// C ABI extern function declarations (ADR 0001).
    /// Declared with Linkage::Import in codegen; resolved at JIT time via
    /// dlsym / GetProcAddress, or at AOT link time by the system linker.
    pub externs: Vec<HirExternFunction>,
    /// Deterministic static layout descriptors for every nominal `class` and `struct`.
    pub type_layouts: BTreeMap<String, MirTypeLayout>,
}

impl MirModule {
    pub fn type_layout_by_id(&self, type_id: i64) -> Option<&MirTypeLayout> {
        self.type_layouts
            .values()
            .find(|layout| layout.type_id == type_id)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct MirFunction {
    pub name: String,
    pub sig: MirFuncSig,
    pub locals: Vec<MirLocal>,
    pub blocks: Vec<MirBlock>,
    pub is_closure_body: bool,
    /// True for `f__resume` emitted from an async function body (ADR 0003 §1).
    /// Codegen and downstream passes can treat this as an ordinary function;
    /// the flag is informational for tooling.
    pub is_async_resume: bool,
    /// Pointer-typed temps that were moved-out into named locals (via Let/Assign)
    /// or passed as the sole argument of a constructor chain. Cleanup skips them
    /// to avoid double-release; the receiving named local owns the ARC.
    pub moved_locals: std::collections::HashSet<LocalId>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MirFuncSig {
    pub params: Vec<TyKind>,
    pub return_ty: TyKind,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MirLocal {
    pub id: LocalId,
    pub name: String,
    pub ty: TyKind,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MirBlock {
    pub id: BlockId,
    pub stmts: Vec<MirStmt>,
    pub terminator: Option<MirTerminator>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum MirStmt {
    Assign(LocalId, MirRValue),
}

#[derive(Debug, Clone, PartialEq)]
pub enum MirRValue {
    Use(MirOperand),
    BinaryOp(BinaryOp, MirOperand, MirOperand, TyKind),
    UnaryOp(UnaryOp, MirOperand, TyKind),
    Call {
        func: String,
        args: Vec<MirOperand>,
        ret_ty: TyKind,
    },
    /// Virtual method dispatch through static `TalqorTypeMeta` vtable slot
    VirtualCall {
        receiver: MirOperand,
        base_class: String,
        vtable_slot: usize,
        args: Vec<MirOperand>,
        ret_ty: TyKind,
    },
    /// Generic runtime function call (C ABI)
    RuntimeCall {
        func: String,
        args: Vec<MirOperand>,
        arg_types: Vec<TyKind>,
        ret_ty: TyKind,
    },
    /// Get function address as i64 pointer
    FuncAddr(String),
    /// Call through closure: get func_ptr, call_indirect(sig, func_ptr, [env, args...])
    ClosureCall {
        closure: MirOperand,
        args: Vec<MirOperand>,
        arg_types: Vec<TyKind>,
        ret_ty: TyKind,
    },
    // Runtime string operations
    PrintInt(MirOperand),
    PrintFloat(MirOperand),
    PrintBool(MirOperand),
    PrintStr(MirOperand),
    StrFromInt(MirOperand),
    StrFromFloat(MirOperand),
    StrConcat(MirOperand, MirOperand),
    StringLit(String),
    /// Function-entry pooled literal with an explicit immortal runtime header.
    ImmortalStringLit(String),
    StringBuilderAppendLiteral {
        builder: MirOperand,
        text: String,
    },
    // Power operations (replace placeholder)
    PowInt(MirOperand, MirOperand),
    PowFloat(MirOperand, MirOperand),
}

#[derive(Debug, Clone, PartialEq)]
pub enum MirOperand {
    Local(LocalId),
    ConstInt(i64),
    ConstFloat(f64),
    ConstBool(bool),
}

#[derive(Debug, Clone, PartialEq)]
pub enum MirTerminator {
    Return(MirOperand),
    ReturnVoid,
    Goto(BlockId),
    Branch {
        cond: MirOperand,
        then_block: BlockId,
        else_block: BlockId,
    },
}

// ---------------------------------------------------------------------------
// HIR -> MIR lowering
// ---------------------------------------------------------------------------

pub struct MirBuilder {
    locals: Vec<MirLocal>,
    blocks: Vec<MirBlock>,
    current_block: BlockId,
    next_local: LocalId,
    next_block: BlockId,
    named_locals: HashMap<String, LocalId>,
    loop_stack: Vec<(BlockId, BlockId)>, // (continue_target, exit_block)
    // Exception handling
    in_try: bool,
    try_depth: usize,
    except_block: Option<BlockId>,
    // For-loop tag tracking: var_local_id -> tag_local_id
    tagged_locals: HashMap<LocalId, LocalId>,
    // Current function's return type (for raise to know what to return)
    current_return_ty: TyKind,
    // True when lowering top-level `__talqor_main`
    is_main_fn: bool,
    // True for closure bodies returning a value struct via uniform 1-word boxed Object return ABI
    box_struct_return: bool,
    // Monotonic per-function stack-struct slot counter (0, 1, 2, ...)
    next_struct_slot_id: u32,
    // Hidden `sret` destination parameter for sync functions returning a value struct
    sret_local: Option<(LocalId, MirTypeLayout)>,
    // Fresh temporary locals allocated via `new_temp`
    temp_locals: HashSet<LocalId>,
    // Temp locals for which a pre-assignment `talqor_arc_release` was emitted inside a loop
    pre_released_loop_temps: HashSet<LocalId>,
    // Temp locals that borrow an existing reference (e.g. `DynamicAny` fixed-field load)
    borrowed_temps: HashSet<LocalId>,
    // Named or temporary `TyKind::Any` `(val_local, tag_local)` pairs holding `+1` ARC ownership
    owned_any_locals: Vec<(LocalId, LocalId)>,
    // Borrowed `TyKind::Any` parameter locals that have not yet been reassigned
    any_param_locals: HashSet<LocalId>,
    // Ordered list of weak locals (`MirLocal.ty == TyKind::Int64` holding `TAG_WEAK` `WeakControlBlock*`)
    weak_locals: Vec<LocalId>,
    // Ephemeral `+1` strong temporaries created by weak upgrade loads (`talqor_weak_load` / `talqor_obj_load_weak`)
    // that must be released at statement/condition end unless moved into an owning place.
    pending_ephemeral_arc_temps: Vec<LocalId>,
    // Fast lookup set of weak local IDs
    weak_local_set: HashSet<LocalId>,
    // Upgraded strong `Nullable(Class(C))` types for weak locals
    weak_local_value_tys: HashMap<LocalId, TyKind>,
    // Closure function name -> capture indices `idx` that are weak captures (`TAG_WEAK`)
    func_weak_captures: HashMap<String, HashSet<usize>>,
    // Enclosing closure's capture name -> capture index `idx`
    current_capture_indices: HashMap<String, usize>,
    // Enclosing closure's capture indices `idx` that are weak captures (`TAG_WEAK`)
    current_weak_capture_indices: HashSet<usize>,
    // Enclosing closure's upgraded `Nullable(Class(C))` types for weak capture indices
    current_weak_capture_tys: HashMap<usize, TyKind>,
    // Stable stack-struct slot IDs for reloaded async value-struct locals
    async_struct_slot_of: HashMap<LocalId, u32>,
    // Value-struct names whose `__talqor_struct_eq__{Name}` helper was requested
    requested_struct_eq: BTreeSet<String>,
    // -- Async lowering (ADR 0003) --
    /// True while we are emitting the body of `f__resume` for an async
    /// function. Gates the Await lowering and the suspend/reload dance.
    is_async_resume: bool,
    /// Local holding the self-task pointer inside `f__resume` (always
    /// local 0 — the sole parameter).
    self_task_local: Option<LocalId>,
    /// Declared inner result type of the async function (the `T` in
    /// `async def f() -> T`), so we know whether to publish the final
    /// result via `talqor_task_set_result_i64` or `_f64`.
    async_return_ty: TyKind,
    /// Next state ID to use for an await suspend point. Starts at 1
    /// (state 0 = first entry).
    next_await_state: i64,
    /// Map from named local → slot index in `task.locals_i64`.
    i64_slot_of: HashMap<String, usize>,
    /// Map from named local → slot index in `task.locals_f64`.
    f64_slot_of: HashMap<String, usize>,
    /// Ownership-aware task-frame slots for named pointer locals.
    ptr_slot_of: HashMap<String, usize>,
    /// Running list of (state_id, resume_block) pairs. The state-dispatch
    /// prelude is built from this after the body has been lowered.
    resume_points: Vec<(i64, BlockId)>,
    /// The block where the original body starts (state == 0 target).
    body_entry_block: BlockId,
    /// Temps whose pointer value has been moved into a named local via Let/Assign.
    /// These are skipped by cleanup to avoid double-release — ownership now lives
    /// with the receiving named local. See ADR 0003 §5 (ARC ownership rules).
    moved_locals: std::collections::HashSet<LocalId>,
    /// Class and structure definitions for default field initialization.
    classes: HashMap<String, hir::HirClass>,
    /// Static layout metadata for all nominal classes and value structs.
    type_layouts: BTreeMap<String, MirTypeLayout>,
    /// Declared parameter types of functions/methods/externs for call-site coercion.
    func_sigs: HashMap<String, Vec<TyKind>>,
}

/// Single-word `i64` sentinels encoding `none` for scalar nullable types
/// (`bool?`, `float?`, `int?`) across untagged boundaries (function params,
/// function returns, closure env, async task slots/results).
const SENTINEL_BOOL_NONE: i64 = -1;
const SENTINEL_FLOAT_NONE: i64 = 0x7ff8_0000_5451_0001_u64 as i64;
const SENTINEL_INT_NONE: i64 = i64::MIN + 0x5451;

/// Returns `(none_sentinel_i64, non_null_runtime_tag)` for scalar nullables.
fn scalar_nullable_none_sentinel(ty: &TyKind) -> Option<(i64, i64)> {
    match ty {
        TyKind::Nullable(inner) => match inner.as_ref() {
            TyKind::Bool => Some((SENTINEL_BOOL_NONE, crate::runtime::TAG_BOOL)),
            TyKind::Float64 => Some((SENTINEL_FLOAT_NONE, crate::runtime::TAG_FLOAT)),
            TyKind::Int64 => Some((SENTINEL_INT_NONE, crate::runtime::TAG_INT)),
            _ => None,
        },
        _ => None,
    }
}

/// Statically nullable scalar types (`int?`, `float?`, `bool?`) keep an `i64`
/// MIR local representation paired with a companion runtime tag local.
fn is_scalar_nullable(ty: &TyKind) -> bool {
    scalar_nullable_none_sentinel(ty).is_some()
}

/// Return the value of the side-effect-free integer literal forms that are
/// useful when selecting a range-loop direction during MIR construction.
fn hir_const_int(expr: &HirExpr) -> Option<i64> {
    match expr {
        HirExpr::IntLit(value) => Some(*value),
        HirExpr::Unary {
            op: UnaryOp::Neg,
            operand,
            ty: TyKind::Int64,
        } => hir_const_int(operand)?.checked_neg(),
        _ => None,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum MirListElemStorage {
    TaggedDynamicOrScalarNullable,
    UnboxedI64 { elem_tag: i64 },
    UnboxedBool,
    UnboxedF64,
    UnboxedBoxedValueStruct(MirTypeLayout),
    UnboxedArcPtr { tag: i64 },
}

impl MirListElemStorage {
    fn elem_tag(&self) -> i64 {
        match self {
            Self::TaggedDynamicOrScalarNullable => crate::runtime::LIST_ELEM_DYNAMIC,
            Self::UnboxedI64 { elem_tag } => *elem_tag,
            Self::UnboxedBool => crate::runtime::TAG_BOOL,
            Self::UnboxedF64 => crate::runtime::TAG_FLOAT,
            Self::UnboxedBoxedValueStruct(_) => crate::runtime::TAG_OBJECT,
            Self::UnboxedArcPtr { tag } => *tag,
        }
    }

    fn is_dynamic(&self) -> bool {
        matches!(self, Self::TaggedDynamicOrScalarNullable)
    }
}

#[derive(Debug, Clone)]
enum StructWriteBack {
    BoxedVar {
        tmp_slot: LocalId,
        var_id: LocalId,
        stored_ty: TyKind,
        layout: MirTypeLayout,
    },
    Index {
        tmp_slot: LocalId,
        container: MirOperand,
        index: MirOperand,
        obj_ty: TyKind,
        layout: MirTypeLayout,
    },
    Capture {
        tmp_slot: LocalId,
        idx: usize,
        layout: MirTypeLayout,
    },
}

impl MirBuilder {
    fn new_with_context(
        classes: HashMap<String, hir::HirClass>,
        type_layouts: BTreeMap<String, MirTypeLayout>,
        func_sigs: HashMap<String, Vec<TyKind>>,
    ) -> Self {
        Self {
            locals: Vec::new(),
            blocks: Vec::new(),
            current_block: 0,
            next_local: 0,
            next_block: 0,
            named_locals: HashMap::new(),
            loop_stack: Vec::new(),
            in_try: false,
            try_depth: 0,
            except_block: None,
            tagged_locals: HashMap::new(),
            current_return_ty: TyKind::Void,
            is_main_fn: false,
            box_struct_return: false,
            next_struct_slot_id: 0,
            sret_local: None,
            temp_locals: HashSet::new(),
            pre_released_loop_temps: HashSet::new(),
            borrowed_temps: HashSet::new(),
            owned_any_locals: Vec::new(),
            any_param_locals: HashSet::new(),
            weak_locals: Vec::new(),
            pending_ephemeral_arc_temps: Vec::new(),
            weak_local_set: HashSet::new(),
            weak_local_value_tys: HashMap::new(),
            func_weak_captures: HashMap::new(),
            current_capture_indices: HashMap::new(),
            current_weak_capture_indices: HashSet::new(),
            current_weak_capture_tys: HashMap::new(),
            async_struct_slot_of: HashMap::new(),
            requested_struct_eq: BTreeSet::new(),
            is_async_resume: false,
            self_task_local: None,
            async_return_ty: TyKind::Void,
            next_await_state: 1,
            i64_slot_of: HashMap::new(),
            f64_slot_of: HashMap::new(),
            ptr_slot_of: HashMap::new(),
            resume_points: Vec::new(),
            body_entry_block: 0,
            moved_locals: std::collections::HashSet::new(),
            classes,
            type_layouts,
            func_sigs,
        }
    }

    // -- Public entry --

    pub fn lower_module(hir: &HirModule) -> MirModule {
        let mut functions = Vec::new();
        let classes: HashMap<String, hir::HirClass> = hir
            .classes
            .iter()
            .map(|c| (c.name.clone(), c.clone()))
            .collect();
        let type_layouts = build_type_layouts(&classes, &hir.enum_defs);
        let mut func_sigs: HashMap<String, Vec<TyKind>> = HashMap::new();
        let mut func_weak_captures: HashMap<String, HashSet<usize>> = HashMap::new();
        for f in &hir.functions {
            func_sigs.insert(
                f.name.clone(),
                f.params.iter().map(|p| p.ty.clone()).collect(),
            );
            if !f.weak_captures.is_empty() {
                let weak_idxs: HashSet<usize> = f
                    .captures
                    .iter()
                    .enumerate()
                    .filter_map(|(idx, (cap_name, _))| {
                        f.weak_captures.contains(cap_name).then_some(idx)
                    })
                    .collect();
                if !weak_idxs.is_empty() {
                    func_weak_captures.insert(f.name.clone(), weak_idxs);
                }
            }
        }
        for ext in &hir.externs {
            func_sigs
                .entry(ext.name.clone())
                .or_insert_with(|| ext.params.clone());
        }
        for cls in &hir.classes {
            if let Some(ref init_fn) = cls.init_method {
                func_sigs
                    .entry(init_fn.name.clone())
                    .or_insert_with(|| init_fn.params.iter().map(|p| p.ty.clone()).collect());
            }
            for m in cls.methods.iter().chain(cls.static_methods.iter()) {
                func_sigs
                    .entry(m.name.clone())
                    .or_insert_with(|| m.params.iter().map(|p| p.ty.clone()).collect());
            }
        }

        let mut eq_queue: VecDeque<String> = VecDeque::new();
        let mut eq_seen: BTreeSet<String> = BTreeSet::new();

        for f in &hir.functions {
            Self::emit_function_into(
                f,
                &classes,
                &type_layouts,
                &func_sigs,
                &func_weak_captures,
                &mut functions,
                &mut eq_queue,
                &mut eq_seen,
            );
        }

        // Wrap top-level statements in __talqor_main
        if !hir.main_body.is_empty() {
            let main_fn = HirFunction {
                name: "__talqor_main".to_string(),
                params: vec![],
                return_ty: TyKind::Void,
                body: hir.main_body.clone(),
                is_closure_body: false,
                captures: Vec::new(),
                weak_captures: HashSet::new(),
                is_async: false,
            };
            Self::emit_function_into(
                &main_fn,
                &classes,
                &type_layouts,
                &func_sigs,
                &func_weak_captures,
                &mut functions,
                &mut eq_queue,
                &mut eq_seen,
            );
        }

        while let Some(struct_name) = eq_queue.pop_front() {
            let (eq_fn, more_reqs) =
                Self::build_struct_eq_function(&struct_name, &classes, &type_layouts, &func_sigs);
            functions.push(eq_fn);
            for req in more_reqs {
                if eq_seen.insert(req.clone()) {
                    eq_queue.push_back(req);
                }
            }
        }

        MirModule {
            functions,
            externs: hir.externs.clone(),
            type_layouts,
        }
    }

    /// Dispatch: async functions produce a constructor + `__resume` pair
    /// (ADR 0003 §1); sync functions produce a single MirFunction.
    #[allow(clippy::too_many_arguments)]
    fn emit_function_into(
        f: &HirFunction,
        classes: &HashMap<String, hir::HirClass>,
        type_layouts: &BTreeMap<String, MirTypeLayout>,
        func_sigs: &HashMap<String, Vec<TyKind>>,
        func_weak_captures: &HashMap<String, HashSet<usize>>,
        out: &mut Vec<MirFunction>,
        eq_queue: &mut VecDeque<String>,
        eq_seen: &mut BTreeSet<String>,
    ) {
        if f.is_async {
            let (constructor, resume, reqs) =
                Self::lower_async_function(f, classes, type_layouts, func_sigs, func_weak_captures);
            out.push(constructor);
            out.push(resume);
            for req in reqs {
                if eq_seen.insert(req.clone()) {
                    eq_queue.push_back(req);
                }
            }
        } else {
            let (func, reqs) =
                Self::lower_function(f, classes, type_layouts, func_sigs, func_weak_captures);
            out.push(func);
            for req in reqs {
                if eq_seen.insert(req.clone()) {
                    eq_queue.push_back(req);
                }
            }
        }
    }

    fn lower_function(
        f: &HirFunction,
        classes: &HashMap<String, hir::HirClass>,
        type_layouts: &BTreeMap<String, MirTypeLayout>,
        func_sigs: &HashMap<String, Vec<TyKind>>,
        func_weak_captures: &HashMap<String, HashSet<usize>>,
    ) -> (MirFunction, BTreeSet<String>) {
        let mut b =
            MirBuilder::new_with_context(classes.clone(), type_layouts.clone(), func_sigs.clone());
        b.func_weak_captures = func_weak_captures.clone();
        for (idx, (cap_name, cap_ty)) in f.captures.iter().enumerate() {
            b.current_capture_indices.insert(cap_name.clone(), idx);
            if f.weak_captures.contains(cap_name) {
                b.current_weak_capture_indices.insert(idx);
                b.current_weak_capture_tys.insert(idx, cap_ty.clone());
            }
        }
        b.is_main_fn = f.name == "__talqor_main";
        let return_struct_layout = b.value_struct_layout(&f.return_ty);
        let uses_sret = !f.is_async && !f.is_closure_body && return_struct_layout.is_some();
        b.box_struct_return = f.is_closure_body && return_struct_layout.is_some();
        b.current_return_ty = if b.box_struct_return {
            TyKind::Object
        } else {
            f.return_ty.clone()
        };

        let entry = b.new_block();
        b.current_block = entry;

        let mut sig_params: Vec<TyKind> = Vec::new();
        let mut user_param_locals: Vec<(LocalId, TyKind)> = Vec::new();

        if uses_sret {
            if let Some(ref layout) = return_struct_layout {
                let sret_id = b.new_local("__sret".to_string(), TyKind::Int64);
                b.sret_local = Some((sret_id, layout.clone()));
                sig_params.push(TyKind::Int64);
            }
        }
        for p in &f.params {
            let id = b.new_local(p.name.clone(), p.ty.clone());
            b.named_locals.insert(p.name.clone(), id);
            sig_params.push(p.ty.clone());
            user_param_locals.push((id, p.ty.clone()));
        }

        let params_to_retain: Vec<LocalId> = user_param_locals
            .iter()
            .filter(|(_, pty)| !(f.is_closure_body && b.is_non_dynamic_typed_list_ty(pty)))
            .map(|(id, _)| *id)
            .collect();
        b.retain_pointer_params(params_to_retain);
        if f.is_closure_body {
            for (param_id, pty) in &user_param_locals {
                if b.is_non_dynamic_typed_list_ty(pty) {
                    let conv = b.coerce_list_representation(
                        MirOperand::Local(*param_id),
                        &TyKind::Any,
                        pty,
                    );
                    b.prepare_owned_value(&conv, pty);
                    b.emit(MirStmt::Assign(*param_id, MirRValue::Use(conv)));
                }
            }
        }
        for (id, pty) in &user_param_locals {
            b.reconstruct_scalar_nullable_tag(*id, pty);
        }
        for (param_idx, (param_id, pty)) in user_param_locals.iter().enumerate() {
            if *pty == TyKind::Any && !(f.is_closure_body && param_idx == 0) {
                let tag_local = b.new_local(format!("__any_param_tag_{}", param_idx), TyKind::Int64);
                if param_idx < 32 {
                    b.emit(MirStmt::Assign(
                        tag_local,
                        MirRValue::RuntimeCall {
                            func: "talqor_take_any_arg_tag".to_string(),
                            args: vec![MirOperand::ConstInt(param_idx as i64)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                } else {
                    b.emit(MirStmt::Assign(
                        tag_local,
                        MirRValue::Use(MirOperand::ConstInt(crate::runtime::TAG_INT)),
                    ));
                }
                b.tagged_locals.insert(*param_id, tag_local);
                b.any_param_locals.insert(*param_id);
            }
        }

        // Lower body
        b.lower_stmts(&f.body);

        // Default terminator
        let sig_return_ty = if uses_sret {
            TyKind::Void
        } else if b.box_struct_return {
            TyKind::Object
        } else {
            f.return_ty.clone()
        };
        if !b.block_terminated(b.current_block) {
            if sig_return_ty == TyKind::Any {
                let tag_dummy = b.new_temp(TyKind::Int64);
                b.emit(MirStmt::Assign(
                    tag_dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_set_any_ret_tag".to_string(),
                        args: vec![MirOperand::ConstInt(crate::runtime::TAG_NONE)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
            let term = if sig_return_ty == TyKind::Void {
                MirTerminator::ReturnVoid
            } else if b.box_struct_return {
                MirTerminator::Return(MirOperand::Local(b.new_temp(TyKind::Object)))
            } else if let Some((sentinel, _)) = scalar_nullable_none_sentinel(&f.return_ty) {
                MirTerminator::Return(MirOperand::ConstInt(sentinel))
            } else {
                let zero = match f.return_ty.clone() {
                    TyKind::Int64 => MirOperand::ConstInt(0),
                    TyKind::Float64 => MirOperand::ConstFloat(0.0),
                    TyKind::Bool => MirOperand::ConstBool(false),
                    ret_ty => MirOperand::Local(b.new_temp(ret_ty)),
                };
                MirTerminator::Return(zero)
            };
            b.emit_owned_any_exit_cleanup(None);
            b.emit_weak_locals_exit_cleanup();
            b.set_terminator(b.current_block, term);
        }

        let reqs = b.requested_struct_eq;
        (
            MirFunction {
                name: f.name.clone(),
                sig: MirFuncSig {
                    params: sig_params,
                    return_ty: sig_return_ty,
                },
                locals: b.locals,
                blocks: b.blocks,
                is_closure_body: f.is_closure_body,
                is_async_resume: false,
                moved_locals: b.moved_locals,
            },
            reqs,
        )
    }

    /// Walk the HIR body and pre-assign spill slots for every named local
    /// (params + `let` bindings). Keeps slot indices deterministic and
    /// shared between the constructor and `__resume` halves.
    fn plan_async_slots(
        f: &HirFunction,
    ) -> (
        HashMap<String, usize>,
        HashMap<String, usize>,
        HashMap<String, usize>,
    ) {
        fn visit(
            stmts: &[HirStmt],
            i64s: &mut HashMap<String, usize>,
            f64s: &mut HashMap<String, usize>,
            ptrs: &mut HashMap<String, usize>,
        ) {
            for s in stmts {
                match s {
                    HirStmt::Let { name, ty, .. } => {
                        if i64s.contains_key(name)
                            || f64s.contains_key(name)
                            || ptrs.contains_key(name)
                        {
                            continue;
                        }
                        if *ty == TyKind::Float64 {
                            let idx = f64s.len();
                            f64s.insert(name.clone(), idx);
                        } else if ty.is_pointer() {
                            let idx = ptrs.len();
                            ptrs.insert(name.clone(), idx);
                        } else {
                            let idx = i64s.len();
                            i64s.insert(name.clone(), idx);
                        }
                    }
                    HirStmt::LetWeak { name, .. } => {
                        if i64s.contains_key(name)
                            || f64s.contains_key(name)
                            || ptrs.contains_key(name)
                        {
                            continue;
                        }
                        let idx = ptrs.len();
                        ptrs.insert(name.clone(), idx);
                    }
                    HirStmt::If {
                        then_body,
                        elif_branches,
                        else_body,
                        ..
                    } => {
                        visit(then_body, i64s, f64s, ptrs);
                        for (_, body) in elif_branches {
                            visit(body, i64s, f64s, ptrs);
                        }
                        visit(else_body, i64s, f64s, ptrs);
                    }
                    HirStmt::Match { arms, .. } => {
                        for arm in arms {
                            if let HirMatchPattern::EnumVariant { bindings, .. } = &arm.pattern {
                                for (name_opt, ty) in bindings {
                                    if let Some(name) = name_opt {
                                        if i64s.contains_key(name)
                                            || f64s.contains_key(name)
                                            || ptrs.contains_key(name)
                                        {
                                            continue;
                                        }
                                        if *ty == TyKind::Float64 {
                                            let idx = f64s.len();
                                            f64s.insert(name.clone(), idx);
                                        } else if ty.is_pointer() {
                                            let idx = ptrs.len();
                                            ptrs.insert(name.clone(), idx);
                                        } else {
                                            let idx = i64s.len();
                                            i64s.insert(name.clone(), idx);
                                        }
                                    }
                                }
                            }
                            visit(&arm.body, i64s, f64s, ptrs);
                        }
                    }
                    HirStmt::While { body, .. } => visit(body, i64s, f64s, ptrs),
                    HirStmt::For { body, .. } | HirStmt::ForRange { body, .. } => {
                        visit(body, i64s, f64s, ptrs)
                    }
                    HirStmt::Try {
                        body,
                        except_body,
                        finally_body,
                        ..
                    } => {
                        visit(body, i64s, f64s, ptrs);
                        visit(except_body, i64s, f64s, ptrs);
                        visit(finally_body, i64s, f64s, ptrs);
                    }
                    _ => {}
                }
            }
        }
        let mut i64s: HashMap<String, usize> = HashMap::new();
        let mut f64s: HashMap<String, usize> = HashMap::new();
        let mut ptrs: HashMap<String, usize> = HashMap::new();
        for p in &f.params {
            if p.ty == TyKind::Float64 {
                let idx = f64s.len();
                f64s.insert(p.name.clone(), idx);
            } else if p.ty.is_pointer() {
                let idx = ptrs.len();
                ptrs.insert(p.name.clone(), idx);
            } else {
                let idx = i64s.len();
                i64s.insert(p.name.clone(), idx);
            }
        }
        visit(&f.body, &mut i64s, &mut f64s, &mut ptrs);
        (i64s, f64s, ptrs)
    }

    /// Lower an `async def f(...) -> T { body }` into a constructor +
    /// `f__resume` state machine (ADR 0003 §1).
    fn lower_async_function(
        f: &HirFunction,
        classes: &HashMap<String, hir::HirClass>,
        type_layouts: &BTreeMap<String, MirTypeLayout>,
        func_sigs: &HashMap<String, Vec<TyKind>>,
        func_weak_captures: &HashMap<String, HashSet<usize>>,
    ) -> (MirFunction, MirFunction, BTreeSet<String>) {
        let (i64_slots, f64_slots, ptr_slots) = Self::plan_async_slots(f);
        let num_i64 = i64_slots.len() as i64;
        let num_f64 = f64_slots.len() as i64;
        let num_ptr = ptr_slots.len() as i64;
        let resume_name = format!("{}__resume", f.name);

        let constructor = Self::build_async_constructor(
            f,
            &resume_name,
            num_i64,
            num_f64,
            num_ptr,
            &i64_slots,
            &f64_slots,
            &ptr_slots,
            classes,
            type_layouts,
            func_sigs,
        );
        let (resume, reqs) = Self::build_async_resume(
            f,
            &resume_name,
            i64_slots,
            f64_slots,
            ptr_slots,
            classes,
            type_layouts,
            func_sigs,
            func_weak_captures,
        );
        (constructor, resume, reqs)
    }

    /// Constructor body:
    ///   t = talqor_task_new(func_addr(f__resume), n_i64, n_f64)
    ///   talqor_task_set_local_i64(t, slot_i, param_i)   -- for each param
    ///   talqor_task_set_local_f64(t, slot_j, param_j)
    ///   return t
    #[allow(clippy::too_many_arguments)]
    fn build_async_constructor(
        f: &HirFunction,
        resume_name: &str,
        num_i64: i64,
        num_f64: i64,
        num_ptr: i64,
        i64_slots: &HashMap<String, usize>,
        f64_slots: &HashMap<String, usize>,
        ptr_slots: &HashMap<String, usize>,
        classes: &HashMap<String, hir::HirClass>,
        type_layouts: &BTreeMap<String, MirTypeLayout>,
        func_sigs: &HashMap<String, Vec<TyKind>>,
    ) -> MirFunction {
        let mut b =
            MirBuilder::new_with_context(classes.clone(), type_layouts.clone(), func_sigs.clone());
        b.current_return_ty = TyKind::Task;
        let entry = b.new_block();
        b.current_block = entry;

        let mut param_locals: Vec<(String, LocalId, TyKind)> = Vec::new();
        for p in &f.params {
            let id = b.new_local(p.name.clone(), p.ty.clone());
            b.named_locals.insert(p.name.clone(), id);
            param_locals.push((p.name.clone(), id, p.ty.clone()));
        }
        b.retain_pointer_params(param_locals.iter().map(|(_, id, _)| *id).collect());

        // The pointer-slot constructor extends the legacy scalar-only ABI.
        let func_addr_tmp = b.new_temp(TyKind::Int64);
        b.emit(MirStmt::Assign(
            func_addr_tmp,
            MirRValue::FuncAddr(resume_name.to_string()),
        ));
        let task_local = b.new_temp(TyKind::Task);
        b.emit(MirStmt::Assign(
            task_local,
            MirRValue::RuntimeCall {
                func: "talqor_task_new_with_ptrs".to_string(),
                args: vec![
                    MirOperand::Local(func_addr_tmp),
                    MirOperand::ConstInt(num_i64),
                    MirOperand::ConstInt(num_f64),
                    MirOperand::ConstInt(num_ptr),
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Task,
            },
        ));

        // Spill each param into its slot.
        let dummy = b.new_temp(TyKind::Int64);
        for (name, param_local, ty) in &param_locals {
            if *ty == TyKind::Float64 {
                if let Some(&slot) = f64_slots.get(name) {
                    b.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_local_f64".to_string(),
                            args: vec![
                                MirOperand::Local(task_local),
                                MirOperand::ConstInt(slot as i64),
                                MirOperand::Local(*param_local),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            } else if let Some(layout) = b.value_struct_layout(ty) {
                if let Some(&slot) = ptr_slots.get(name) {
                    let box_tmp =
                        b.emit_struct_box_temp(MirOperand::Local(*param_local), layout.type_id);
                    b.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_local_ptr".to_string(),
                            args: vec![
                                MirOperand::Local(task_local),
                                MirOperand::ConstInt(slot as i64),
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                MirOperand::Local(box_tmp),
                            ],
                            arg_types: vec![
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    b.emit_release_temp_box(box_tmp);
                }
            } else if ty.is_pointer() {
                if let Some(&slot) = ptr_slots.get(name) {
                    b.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_local_ptr".to_string(),
                            args: vec![
                                MirOperand::Local(task_local),
                                MirOperand::ConstInt(slot as i64),
                                MirOperand::ConstInt(ty.tag()),
                                MirOperand::Local(*param_local),
                            ],
                            arg_types: vec![
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            } else {
                if let Some(&slot) = i64_slots.get(name) {
                    b.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_local_i64".to_string(),
                            args: vec![
                                MirOperand::Local(task_local),
                                MirOperand::ConstInt(slot as i64),
                                MirOperand::Local(*param_local),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            }
        }

        b.set_terminator(
            b.current_block,
            MirTerminator::Return(MirOperand::Local(task_local)),
        );

        MirFunction {
            name: f.name.clone(),
            sig: MirFuncSig {
                params: f.params.iter().map(|p| p.ty.clone()).collect(),
                return_ty: TyKind::Task,
            },
            locals: b.locals,
            blocks: b.blocks,
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: b.moved_locals,
        }
    }

    /// Resume body shape:
    ///
    ///   dispatch:
    ///     state = talqor_task_get_state(self)
    ///     if state == 0 goto body_entry
    ///     if state == 1 goto resume_1
    ///     ...
    ///     (fallthrough: return TASK_ERROR — should be unreachable)
    ///   body_entry:
    ///     <original body>, with returns replaced by set_result_* + return TASK_READY
    ///     and each await site split into a suspend + resume_k pair
    #[allow(clippy::too_many_arguments)]
    fn build_async_resume(
        f: &HirFunction,
        resume_name: &str,
        i64_slots: HashMap<String, usize>,
        f64_slots: HashMap<String, usize>,
        ptr_slots: HashMap<String, usize>,
        classes: &HashMap<String, hir::HirClass>,
        type_layouts: &BTreeMap<String, MirTypeLayout>,
        func_sigs: &HashMap<String, Vec<TyKind>>,
        func_weak_captures: &HashMap<String, HashSet<usize>>,
    ) -> (MirFunction, BTreeSet<String>) {
        let mut b =
            MirBuilder::new_with_context(classes.clone(), type_layouts.clone(), func_sigs.clone());
        b.func_weak_captures = func_weak_captures.clone();
        b.current_return_ty = TyKind::Int64; // resume returns status code
        b.is_async_resume = true;
        b.async_return_ty = f.return_ty.clone();
        b.i64_slot_of = i64_slots;
        b.f64_slot_of = f64_slots;
        b.ptr_slot_of = ptr_slots;

        // Dispatch block is block 0 and holds only the state-dispatch prelude.
        let dispatch_block = b.new_block();
        b.current_block = dispatch_block;

        // local 0 = self-task (the sole parameter)
        let self_task = b.new_local("__self_task".to_string(), TyKind::Task);
        b.self_task_local = Some(self_task);
        b.retain_pointer_params(vec![self_task]);

        // Create body_entry block — we'll fill it after emitting dispatch.
        let body_entry = b.new_block();
        b.body_entry_block = body_entry;

        // --- Lower the body into body_entry ---
        b.current_block = body_entry;

        // Reload all pre-assigned named locals from their task slots, then
        // install them in `named_locals` so subsequent lookups find them.
        // Params first (so they're reloadable on state 0 just like `let`s).
        for p in &f.params {
            let local = b.new_local(p.name.clone(), p.ty.clone());
            b.named_locals.insert(p.name.clone(), local);
            b.emit_reload_named(p.name.clone(), local, p.ty.clone());
        }

        b.lower_stmts(&f.body);

        // Default trailing terminator: publish void result and return READY.
        if !b.block_terminated(b.current_block) {
            b.emit_finish_and_return(None);
        }

        // --- Now fill in the dispatch prelude ---
        // We walk resume_points in order, chaining compare+branch blocks.
        b.fill_dispatch(dispatch_block);

        let reqs = b.requested_struct_eq;
        (
            MirFunction {
                name: resume_name.to_string(),
                sig: MirFuncSig {
                    params: vec![TyKind::Task],
                    return_ty: TyKind::Int64, // status code
                },
                locals: b.locals,
                blocks: b.blocks,
                is_closure_body: false,
                is_async_resume: true,
                moved_locals: b.moved_locals,
            },
            reqs,
        )
    }

    /// Emit a reload of `name`'s task-slot value into `local`. No-op if
    /// the name has no spill slot.
    fn emit_reload_named(&mut self, name: String, local: LocalId, ty: TyKind) {
        let self_task = match self.self_task_local {
            Some(t) => t,
            None => return,
        };
        if self.weak_local_set.contains(&local) {
            if let Some(&slot) = self.ptr_slot_of.get(&name) {
                self.emit(MirStmt::Assign(
                    local,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_local_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(self_task),
                            MirOperand::ConstInt(slot as i64),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                let retain = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    retain,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![
                            MirOperand::ConstInt(crate::runtime::TAG_WEAK),
                            MirOperand::Local(local),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
        } else if ty == TyKind::Float64 {
            if let Some(&slot) = self.f64_slot_of.get(&name) {
                self.emit(MirStmt::Assign(
                    local,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_local_f64".to_string(),
                        args: vec![
                            MirOperand::Local(self_task),
                            MirOperand::ConstInt(slot as i64),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ));
            }
        } else if let Some(layout) = self.value_struct_layout(&ty) {
            if let Some(&slot) = self.ptr_slot_of.get(&name) {
                let slot_id = if let Some(&sid) = self.async_struct_slot_of.get(&local) {
                    sid
                } else {
                    let sid = self.alloc_struct_slot_id();
                    self.async_struct_slot_of.insert(local, sid);
                    sid
                };
                self.emit_struct_stack_alloc_into(local, slot_id, &layout);
                let box_ptr = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    box_ptr,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_local_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(self_task),
                            MirOperand::ConstInt(slot as i64),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                let is_nonnull = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    is_nonnull,
                    MirRValue::BinaryOp(
                        BinaryOp::Ne,
                        MirOperand::Local(box_ptr),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                ));
                let unbox_blk = self.new_block();
                let cont_blk = self.new_block();
                self.set_terminator(
                    self.current_block,
                    MirTerminator::Branch {
                        cond: MirOperand::Local(is_nonnull),
                        then_block: unbox_blk,
                        else_block: cont_blk,
                    },
                );
                self.current_block = unbox_blk;
                self.emit_struct_unbox(
                    MirOperand::Local(local),
                    MirOperand::Local(box_ptr),
                    layout.type_id,
                );
                self.set_terminator(unbox_blk, MirTerminator::Goto(cont_blk));
                self.current_block = cont_blk;
            }
        } else if ty.is_pointer() {
            if let Some(&slot) = self.ptr_slot_of.get(&name) {
                self.emit(MirStmt::Assign(
                    local,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_local_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(self_task),
                            MirOperand::ConstInt(slot as i64),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: ty.clone(),
                    },
                ));
                // Frame loads borrow the owning slot. Promote the borrow to a
                // local ownership unit so ordinary ARC cleanup remains valid
                // on READY, PENDING, ERROR, and exceptional exits.
                let retain = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    retain,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![MirOperand::ConstInt(ty.tag()), MirOperand::Local(local)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
        } else {
            if let Some(&slot) = self.i64_slot_of.get(&name) {
                self.emit(MirStmt::Assign(
                    local,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_local_i64".to_string(),
                        args: vec![
                            MirOperand::Local(self_task),
                            MirOperand::ConstInt(slot as i64),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                self.reconstruct_scalar_nullable_tag(local, &ty);
            }
        }
    }

    /// Emit spills for every currently-named local that has a slot.
    fn emit_spill_all(&mut self) {
        let self_task = match self.self_task_local {
            Some(t) => t,
            None => return,
        };
        // Clone out to avoid borrow conflicts while calling `emit`.
        let names: Vec<(String, LocalId, TyKind)> = self
            .named_locals
            .iter()
            .map(|(n, &id)| (n.clone(), id, self.locals[id as usize].ty.clone()))
            .collect();
        let dummy = self.new_temp(TyKind::Int64);
        for (name, local, ty) in names {
            if self.weak_local_set.contains(&local) {
                if let Some(&slot) = self.ptr_slot_of.get(&name) {
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_local_ptr".to_string(),
                            args: vec![
                                MirOperand::Local(self_task),
                                MirOperand::ConstInt(slot as i64),
                                MirOperand::ConstInt(crate::runtime::TAG_WEAK),
                                MirOperand::Local(local),
                            ],
                            arg_types: vec![
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            } else if ty == TyKind::Float64 {
                if let Some(&slot) = self.f64_slot_of.get(&name) {
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_local_f64".to_string(),
                            args: vec![
                                MirOperand::Local(self_task),
                                MirOperand::ConstInt(slot as i64),
                                MirOperand::Local(local),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            } else if let Some(layout) = self.value_struct_layout(&ty) {
                if let Some(&slot) = self.ptr_slot_of.get(&name) {
                    let box_tmp =
                        self.emit_struct_box_temp(MirOperand::Local(local), layout.type_id);
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_local_ptr".to_string(),
                            args: vec![
                                MirOperand::Local(self_task),
                                MirOperand::ConstInt(slot as i64),
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                MirOperand::Local(box_tmp),
                            ],
                            arg_types: vec![
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit_release_temp_box(box_tmp);
                }
            } else if ty.is_pointer() {
                if let Some(&slot) = self.ptr_slot_of.get(&name) {
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_local_ptr".to_string(),
                            args: vec![
                                MirOperand::Local(self_task),
                                MirOperand::ConstInt(slot as i64),
                                MirOperand::ConstInt(ty.tag()),
                                MirOperand::Local(local),
                            ],
                            arg_types: vec![
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            } else {
                if let Some(&slot) = self.i64_slot_of.get(&name) {
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_local_i64".to_string(),
                            args: vec![
                                MirOperand::Local(self_task),
                                MirOperand::ConstInt(slot as i64),
                                MirOperand::Local(local),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            }
        }
    }

    /// Emit reloads for every currently-named local that has a slot.
    fn emit_reload_all(&mut self) {
        let names: Vec<(String, LocalId, TyKind)> = self
            .named_locals
            .iter()
            .map(|(n, &id)| (n.clone(), id, self.locals[id as usize].ty.clone()))
            .collect();
        for (name, local, ty) in names {
            self.emit_reload_named(name, local, ty);
        }
    }

    /// At a `return expr;` inside an async function: publish the final
    /// result into the self-task and return TASK_READY (1).
    /// If `value` is None (return void), publishes a None-tagged zero.
    fn emit_finish_and_return(&mut self, value: Option<(MirOperand, TyKind)>) {
        let self_task = match self.self_task_local {
            Some(t) => t,
            None => {
                self.emit_weak_locals_exit_cleanup();
                self.set_terminator(
                    self.current_block,
                    MirTerminator::Return(MirOperand::ConstInt(crate::runtime::TASK_READY)),
                );
                return;
            }
        };
        let dummy = self.new_temp(TyKind::Int64);
        match value {
            Some((op, ty)) if ty == TyKind::Float64 => {
                self.emit(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_set_result_f64".to_string(),
                        args: vec![MirOperand::Local(self_task), op],
                        arg_types: vec![TyKind::Int64, TyKind::Float64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
            Some((op, ty)) => {
                if let Some(layout) = self.value_struct_layout(&ty) {
                    let box_tmp = self.emit_struct_box_temp(op, layout.type_id);
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_result_i64".to_string(),
                            args: vec![
                                MirOperand::Local(self_task),
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                MirOperand::Local(box_tmp),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit_release_temp_box(box_tmp);
                } else {
                    let tag = MirOperand::ConstInt(ty.tag());
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_result_i64".to_string(),
                            args: vec![MirOperand::Local(self_task), tag, op],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            }
            None => {
                let tag = MirOperand::ConstInt(TyKind::None.tag());
                let payload = if let Some((sentinel, _)) =
                    scalar_nullable_none_sentinel(&self.async_return_ty)
                {
                    MirOperand::ConstInt(sentinel)
                } else {
                    MirOperand::ConstInt(0)
                };
                self.emit(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_set_result_i64".to_string(),
                        args: vec![MirOperand::Local(self_task), tag, payload],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
        }
        self.emit_weak_locals_exit_cleanup();
        self.set_terminator(
            self.current_block,
            MirTerminator::Return(MirOperand::ConstInt(crate::runtime::TASK_READY)),
        );
    }

    fn emit_finish_and_return_tagged(&mut self, val: MirOperand, tag: MirOperand) {
        if let Some(self_task) = self.self_task_local {
            let dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_task_set_result_i64".to_string(),
                    args: vec![MirOperand::Local(self_task), tag, val],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
        }
        self.emit_weak_locals_exit_cleanup();
        self.set_terminator(
            self.current_block,
            MirTerminator::Return(MirOperand::ConstInt(crate::runtime::TASK_READY)),
        );
    }

    /// Populate `dispatch_block` with the state-dispatch cascade:
    ///
    ///   state = get_state(self)
    ///   if state == 0 goto body_entry
    ///   if state == 1 goto resume_1
    ///   ...
    ///   else return TASK_ERROR
    fn fill_dispatch(&mut self, dispatch_block: BlockId) {
        self.current_block = dispatch_block;
        let self_task = self.self_task_local.expect("resume missing self_task");

        // state = talqor_task_get_state(self)
        let state_tmp = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            state_tmp,
            MirRValue::RuntimeCall {
                func: "talqor_task_get_state".to_string(),
                args: vec![MirOperand::Local(self_task)],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));

        // zero_cmp = (state == 0); branch(zero_cmp, body_entry, next_test_0)
        let zero_cmp = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            zero_cmp,
            MirRValue::BinaryOp(
                BinaryOp::Eq,
                MirOperand::Local(state_tmp),
                MirOperand::ConstInt(0),
                TyKind::Bool,
            ),
        ));

        let body_entry = self.body_entry_block;
        let points = self.resume_points.clone();
        let mut next_test = self.new_block();
        self.set_terminator(
            dispatch_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(zero_cmp),
                then_block: body_entry,
                else_block: next_test,
            },
        );

        for (state_id, resume_block) in points.iter() {
            self.current_block = next_test;
            let cmp = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                cmp,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    MirOperand::Local(state_tmp),
                    MirOperand::ConstInt(*state_id),
                    TyKind::Bool,
                ),
            ));
            let after = self.new_block();
            self.set_terminator(
                next_test,
                MirTerminator::Branch {
                    cond: MirOperand::Local(cmp),
                    then_block: *resume_block,
                    else_block: after,
                },
            );
            next_test = after;
        }

        // Final `next_test` is the error trap — unreachable in practice.
        self.current_block = next_test;
        self.set_terminator(
            next_test,
            MirTerminator::Return(MirOperand::ConstInt(crate::runtime::TASK_ERROR)),
        );
    }

    // -- Statement lowering --

    fn lower_stmts(&mut self, stmts: &[HirStmt]) {
        for stmt in stmts {
            if self.block_terminated(self.current_block) {
                break;
            }
            self.lower_stmt(stmt);
            if matches!(stmt, HirStmt::Return(_)) {
                self.pending_ephemeral_arc_temps.clear();
            } else {
                self.flush_ephemeral_arc_temps(None);
            }
        }
    }

    fn lower_scoped_stmts(&mut self, stmts: &[HirStmt]) {
        let saved_locals = self.named_locals.clone();
        self.lower_stmts(stmts);
        self.named_locals = saved_locals;
    }

    fn lower_stmt(&mut self, stmt: &HirStmt) {
        match stmt {
            HirStmt::Let { name, ty, init } => {
                if let Some(layout) = self.value_struct_layout(ty) {
                    if let HirExpr::NewObject {
                        class_name,
                        is_structure: true,
                        num_fields,
                        args,
                        has_init,
                        ..
                    } = init
                    {
                        if class_name == &layout.name {
                            let local = self.new_local(name.clone(), ty.clone());
                            let slot_id = self.alloc_struct_slot_id();
                            self.emit_struct_stack_alloc_into(local, slot_id, &layout);
                            self.init_new_object_fields(
                                local,
                                class_name,
                                true,
                                *num_fields,
                                args,
                                *has_init,
                                &layout,
                            );
                            self.named_locals.insert(name.clone(), local);
                            return;
                        }
                    }

                    let raw_val = self.lower_expr(init);
                    let local = self.new_local(name.clone(), ty.clone());
                    let slot_id = self.alloc_struct_slot_id();
                    self.emit_struct_stack_alloc_into(local, slot_id, &layout);
                    self.named_locals.insert(name.clone(), local);
                    self.assign_into_value_struct_slot(
                        MirOperand::Local(local),
                        raw_val,
                        &init.ty(),
                        &layout,
                    );
                    return;
                }

                let local = self.new_local(name.clone(), ty.clone());
                let raw_val = self.lower_expr(init);
                if is_scalar_nullable(ty) {
                    let tag_local = self.new_local(format!("{}_tag", name), TyKind::Int64);
                    let (val, tag_op) = self.coerce_scalar_nullable_value(raw_val, init, ty);
                    self.named_locals.insert(name.clone(), local);
                    self.emit(MirStmt::Assign(tag_local, MirRValue::Use(tag_op)));
                    self.tagged_locals.insert(local, tag_local);
                    self.emit(MirStmt::Assign(local, MirRValue::Use(val)));
                } else if *ty == TyKind::Any {
                    let (val, tag_op) = self.acquire_owned_any_value(raw_val, init);
                    let tag_local = self.new_local(format!("{}_tag", name), TyKind::Int64);
                    self.named_locals.insert(name.clone(), local);
                    if !self.loop_stack.is_empty() {
                        let rel_dummy = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            rel_dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".to_string(),
                                args: vec![
                                    MirOperand::Local(tag_local),
                                    MirOperand::Local(local),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    }
                    self.emit(MirStmt::Assign(tag_local, MirRValue::Use(tag_op)));
                    self.tagged_locals.insert(local, tag_local);
                    self.emit(MirStmt::Assign(local, MirRValue::Use(val)));
                    if (!self.is_main_fn || name == "_") && !self.is_async_resume {
                        self.owned_any_locals.push((local, tag_local));
                    }
                } else {
                    let init_ty = init.ty();
                    let val = if let Some(s_layout) = self.value_struct_layout(&init_ty) {
                        let box_local = self.emit_struct_box_owned(raw_val, &s_layout, ty.clone());
                        MirOperand::Local(box_local)
                    } else if *ty == TyKind::Float64
                        && (self.operand_ty(&raw_val) != TyKind::Float64
                            || self.dynamic_tag_for_operand(&raw_val).is_some())
                    {
                        self.ensure_float64(raw_val, init)
                    } else if matches!(ty.non_null(), TyKind::List(_)) {
                        self.coerce_list_representation(raw_val, &init_ty, ty)
                    } else {
                        raw_val
                    };
                    self.named_locals.insert(name.clone(), local);
                    self.prepare_owned_value(&val, ty);
                    if !self.loop_stack.is_empty() && self.is_arc_pointer_ty(ty) {
                        let rel_dummy = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            rel_dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(ty.tag()),
                                    MirOperand::Local(local),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    }
                    self.emit(MirStmt::Assign(local, MirRValue::Use(val.clone())));
                    self.zero_moved_temp_in_loop(&val);
                }
            }
            HirStmt::LetWeak { name, ty, init } => {
                let init_op = self.lower_expr(init);
                let init_arg_ty = self.operand_ty(&init_op);
                let local = self.new_local(name.clone(), TyKind::Int64);
                self.named_locals.insert(name.clone(), local);
                self.weak_local_set.insert(local);
                self.weak_local_value_tys.insert(local, ty.clone());
                self.weak_locals.push(local);
                if !self.loop_stack.is_empty() {
                    let rel_dummy = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        rel_dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_release".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_WEAK),
                                MirOperand::Local(local),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
                self.emit(MirStmt::Assign(
                    local,
                    MirRValue::RuntimeCall {
                        func: "talqor_weak_downgrade".to_string(),
                        args: vec![init_op],
                        arg_types: vec![init_arg_ty],
                        ret_ty: TyKind::Int64,
                    },
                ));
            }
            HirStmt::Assign { name, value } => {
                let raw_val = self.lower_expr(value);
                if let Some(&local) = self.named_locals.get(name) {
                    if self.weak_local_set.contains(&local) {
                        let val_arg_ty = self.operand_ty(&raw_val);
                        let new_cb = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            new_cb,
                            MirRValue::RuntimeCall {
                                func: "talqor_weak_downgrade".to_string(),
                                args: vec![raw_val],
                                arg_types: vec![val_arg_ty],
                                ret_ty: TyKind::Int64,
                            },
                        ));
                        let old_cb = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            old_cb,
                            MirRValue::Use(MirOperand::Local(local)),
                        ));
                        self.emit(MirStmt::Assign(
                            local,
                            MirRValue::Use(MirOperand::Local(new_cb)),
                        ));
                        let rel_dummy = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            rel_dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_WEAK),
                                    MirOperand::Local(old_cb),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        return;
                    }
                    let dest_ty = self.locals[local as usize].ty.clone();
                    if let Some(layout) = self.value_struct_layout(&dest_ty) {
                        self.assign_into_value_struct_slot(
                            MirOperand::Local(local),
                            raw_val,
                            &value.ty(),
                            &layout,
                        );
                    } else if is_scalar_nullable(&dest_ty) {
                        let (val, tag_op) =
                            self.coerce_scalar_nullable_value(raw_val, value, &dest_ty);
                        if let Some(&tag_local) = self.tagged_locals.get(&local) {
                            self.emit(MirStmt::Assign(tag_local, MirRValue::Use(tag_op)));
                        }
                        self.emit(MirStmt::Assign(local, MirRValue::Use(val)));
                    } else if dest_ty == TyKind::Any {
                        let (val, tag_op) = self.acquire_owned_any_value(raw_val, value);
                        if let Some(&old_tag_local) = self.tagged_locals.get(&local) {
                            if self.any_param_locals.remove(&local) {
                                if !self.is_main_fn && !self.is_async_resume {
                                    self.owned_any_locals.push((local, old_tag_local));
                                }
                            } else {
                                let rel_dummy = self.new_temp(TyKind::Int64);
                                self.emit(MirStmt::Assign(
                                    rel_dummy,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_arc_release".to_string(),
                                        args: vec![
                                            MirOperand::Local(old_tag_local),
                                            MirOperand::Local(local),
                                        ],
                                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                            }
                            self.emit(MirStmt::Assign(old_tag_local, MirRValue::Use(tag_op)));
                        } else {
                            let tag_local =
                                self.new_local(format!("{}_tag", name), TyKind::Int64);
                            self.emit(MirStmt::Assign(tag_local, MirRValue::Use(tag_op)));
                            self.tagged_locals.insert(local, tag_local);
                            if !self.is_main_fn && !self.is_async_resume {
                                self.owned_any_locals.push((local, tag_local));
                            }
                        }
                        self.emit(MirStmt::Assign(local, MirRValue::Use(val)));
                    } else {
                        let val_ty = value.ty();
                        let val = if let Some(s_layout) = self.value_struct_layout(&val_ty) {
                            let box_local =
                                self.emit_struct_box_owned(raw_val, &s_layout, dest_ty.clone());
                            MirOperand::Local(box_local)
                        } else if dest_ty == TyKind::Float64
                            && (self.operand_ty(&raw_val) != TyKind::Float64
                                || self.dynamic_tag_for_operand(&raw_val).is_some())
                        {
                            self.ensure_float64(raw_val, value)
                        } else if matches!(dest_ty.non_null(), TyKind::List(_)) {
                            self.coerce_list_representation(raw_val, &val_ty, &dest_ty)
                        } else {
                            raw_val
                        };
                        self.prepare_owned_value(&val, &dest_ty);
                        if self.is_arc_pointer_ty(&dest_ty) {
                            let dummy = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                dummy,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(dest_ty.tag()),
                                        MirOperand::Local(local),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ));
                        }
                        self.emit(MirStmt::Assign(local, MirRValue::Use(val.clone())));
                        self.zero_moved_temp_in_loop(&val);
                    }
                }
            }
            HirStmt::FieldAssign {
                object,
                field_idx,
                field_ty,
                value,
            } => {
                if let Some((root_expr, total_offset, field_layout)) =
                    self.resolve_fixed_projection(object, *field_idx)
                {
                    if self.is_value_struct_ty(&root_expr.ty()) {
                        let (root_base, write_back) = self.acquire_mutable_struct_place(root_expr);
                        self.emit_store_fixed_field(
                            root_base,
                            total_offset,
                            &field_layout,
                            value,
                            0,
                        );
                        if let Some(wb) = write_back {
                            self.commit_struct_write_back(wb);
                        }
                    } else {
                        let root_base = self.lower_expr(root_expr);
                        let check_null = self.check_null_mode(false);
                        self.emit_store_fixed_field(
                            root_base,
                            total_offset,
                            &field_layout,
                            value,
                            check_null,
                        );
                    }
                    return;
                }

                // Fallback for dynamically erased `Object` / `Any` receivers
                let obj = self.lower_expr(object);
                let val = self.lower_expr(value);
                let idx = MirOperand::ConstInt(*field_idx as i64);
                let tmp = self.new_temp(TyKind::Int64);
                if *field_ty == TyKind::Float64 {
                    let fval = self.ensure_float64(val, value);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set_f64".to_string(),
                            args: vec![obj.clone(), idx, fval],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                } else if *field_ty.non_null() == TyKind::Float64
                    && !value.ty().is_nullable()
                    && value.ty() != TyKind::Any
                {
                    let fval = self.ensure_float64(val, value);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set_f64".to_string(),
                            args: vec![obj.clone(), idx, fval],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set_tag".to_string(),
                            args: vec![
                                obj.clone(),
                                MirOperand::ConstInt(*field_idx as i64),
                                MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                } else if is_scalar_nullable(field_ty) {
                    let (packed_val, tag) =
                        self.coerce_scalar_nullable_value(val, value, field_ty);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set".to_string(),
                            args: vec![obj.clone(), idx, packed_val],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set_tag".to_string(),
                            args: vec![obj.clone(), MirOperand::ConstInt(*field_idx as i64), tag],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                } else {
                    let val_ty = value.ty();
                    let mut temp_box = None;
                    let mut temp_coerced_list = None;
                    let (packed_val, tag) =
                        if let Some(s_layout) = self.value_struct_layout(&val_ty) {
                            let b = self.emit_struct_box_temp(val, s_layout.type_id);
                            temp_box = Some(b);
                            (
                                MirOperand::Local(b),
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            )
                        } else {
                            let coerced_val = if matches!(field_ty.non_null(), TyKind::List(_)) {
                                let c =
                                    self.coerce_list_representation(val.clone(), &val_ty, field_ty);
                                if c != val {
                                    temp_coerced_list = Some(c.clone());
                                }
                                c
                            } else if *field_ty == TyKind::Any {
                                let c = self.ensure_dynamic_if_typed_list(val.clone(), &val_ty);
                                if c != val {
                                    temp_coerced_list = Some(c.clone());
                                }
                                c
                            } else {
                                val
                            };
                            let tag = if val_ty == TyKind::None {
                                MirOperand::ConstInt(crate::runtime::TAG_NONE)
                            } else if *field_ty == TyKind::Any {
                                self.value_tag_operand(&coerced_val, value)
                            } else {
                                MirOperand::ConstInt(field_ty.tag())
                            };
                            let packed_val = if self.operand_ty(&coerced_val) == TyKind::Float64 {
                                self.pack_float64_to_i64_bits(coerced_val)
                            } else if self.operand_ty(&coerced_val) == TyKind::Bool {
                                self.ensure_i64_from_bool(coerced_val)
                            } else {
                                coerced_val
                            };
                            (packed_val, tag)
                        };
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set".to_string(),
                            args: vec![obj.clone(), idx, packed_val],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set_tag".to_string(),
                            args: vec![obj.clone(), MirOperand::ConstInt(*field_idx as i64), tag],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    if let Some(b) = temp_box {
                        self.emit_release_temp_box(b);
                    }
                    if let Some(cl) = temp_coerced_list {
                        self.release_consumed_fresh_list_or_any_temp(&cl);
                    }
                }
            }
            HirStmt::IndexAssign {
                object,
                index,
                value,
                obj_ty,
            } => {
                let obj = self.lower_expr(object);
                let idx = self.lower_expr(index);
                let val = self.lower_expr(value);
                match obj_ty {
                    TyKind::List(elem_ty) => {
                        let storage = self.classify_list_elem_storage(elem_ty);
                        match storage {
                            MirListElemStorage::TaggedDynamicOrScalarNullable => {
                                let tmp = self.new_temp(TyKind::Int64);
                                if let Some(s_layout) = self.value_struct_layout(&value.ty()) {
                                    let box_tmp = self.emit_struct_box_temp(val, s_layout.type_id);
                                    self.emit(MirStmt::Assign(
                                        tmp,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_list_set".to_string(),
                                            args: vec![
                                                obj,
                                                idx,
                                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                                MirOperand::Local(box_tmp),
                                            ],
                                            arg_types: vec![
                                                TyKind::Int64,
                                                TyKind::Int64,
                                                TyKind::Int64,
                                                TyKind::Int64,
                                            ],
                                            ret_ty: TyKind::Void,
                                        },
                                    ));
                                    self.emit_release_temp_box(box_tmp);
                                } else if **elem_ty == TyKind::Float64
                                    || (**elem_ty == TyKind::Any
                                        && value.ty() == TyKind::Float64
                                        && self.dynamic_tag_for_operand(&val).is_none()
                                        && self.operand_ty(&val) == TyKind::Float64)
                                {
                                    let fval = self.ensure_float64(val, value);
                                    self.emit(MirStmt::Assign(
                                        tmp,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_list_set_f64".to_string(),
                                            args: vec![obj, idx, fval],
                                            arg_types: vec![
                                                TyKind::Int64,
                                                TyKind::Int64,
                                                TyKind::Float64,
                                            ],
                                            ret_ty: TyKind::Void,
                                        },
                                    ));
                                } else if is_scalar_nullable(elem_ty) {
                                    let (coerced_val, tag) =
                                        self.coerce_scalar_nullable_value(val, value, elem_ty);
                                    self.emit(MirStmt::Assign(
                                        tmp,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_list_set".to_string(),
                                            args: vec![obj, idx, tag, coerced_val],
                                            arg_types: vec![
                                                TyKind::Int64,
                                                TyKind::Int64,
                                                TyKind::Int64,
                                                TyKind::Int64,
                                            ],
                                            ret_ty: TyKind::Void,
                                        },
                                    ));
                                } else {
                                    let val_ty = value.ty();
                                    let mut temp_coerced_list = None;
                                    let val = if *elem_ty.non_null() == TyKind::Any {
                                        let c =
                                            self.ensure_dynamic_if_typed_list(val.clone(), &val_ty);
                                        if c != val {
                                            temp_coerced_list = Some(c.clone());
                                        }
                                        c
                                    } else {
                                        val
                                    };
                                    let tag = self.value_tag_operand(&val, value);
                                    let packed_val = if self.operand_ty(&val) == TyKind::Float64 {
                                        self.pack_float64_to_i64_bits(val)
                                    } else {
                                        val
                                    };
                                    self.emit(MirStmt::Assign(
                                        tmp,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_list_set".to_string(),
                                            args: vec![obj, idx, tag, packed_val],
                                            arg_types: vec![
                                                TyKind::Int64,
                                                TyKind::Int64,
                                                TyKind::Int64,
                                                TyKind::Int64,
                                            ],
                                            ret_ty: TyKind::Void,
                                        },
                                    ));
                                    if let Some(cl) = temp_coerced_list {
                                        self.release_consumed_fresh_list_or_any_temp(&cl);
                                    }
                                }
                            }
                            MirListElemStorage::UnboxedI64 { .. } => {
                                let ival = if self.operand_ty(&val) == TyKind::Bool {
                                    self.ensure_i64_from_bool(val)
                                } else {
                                    val
                                };
                                self.emit_typed_list_store_i64(obj, idx, ival, 2);
                            }
                            MirListElemStorage::UnboxedBool => {
                                let bval = self.ensure_i64_from_bool(val);
                                self.emit_typed_list_store_i64(obj, idx, bval, 2);
                            }
                            MirListElemStorage::UnboxedF64 => {
                                let fval = self.ensure_float64(val, value);
                                self.emit_typed_list_store_f64(obj, idx, fval, 2);
                            }
                            MirListElemStorage::UnboxedBoxedValueStruct(s_layout) => {
                                let box_tmp = self.emit_struct_box_temp(val, s_layout.type_id);
                                self.emit_typed_list_store_ptr(
                                    obj,
                                    idx,
                                    crate::runtime::TAG_OBJECT,
                                    MirOperand::Local(box_tmp),
                                    0,
                                    2,
                                );
                            }
                            MirListElemStorage::UnboxedArcPtr { tag } => {
                                let val_ty = value.ty();
                                if let Some(s_layout) = self.value_struct_layout(&val_ty) {
                                    let box_tmp = self.emit_struct_box_temp(val, s_layout.type_id);
                                    self.emit_typed_list_store_ptr(
                                        obj,
                                        idx,
                                        tag,
                                        MirOperand::Local(box_tmp),
                                        0,
                                        2,
                                    );
                                } else {
                                    let raw_val = if matches!(elem_ty.non_null(), TyKind::List(_)) {
                                        self.coerce_list_representation(val, &val_ty, elem_ty)
                                    } else {
                                        val
                                    };
                                    let elide_temp = if obj != raw_val {
                                        match &raw_val {
                                            MirOperand::Local(id)
                                                if self.is_fresh_unmoved_arc_temp(*id, tag) =>
                                            {
                                                Some(*id)
                                            }
                                            _ => None,
                                        }
                                    } else {
                                        None
                                    };
                                    if let Some(temp_id) = elide_temp {
                                        self.emit_typed_list_store_ptr(obj, idx, tag, raw_val, 0, 2);
                                        self.moved_locals.insert(temp_id);
                                        self.zero_moved_temp_in_loop(&MirOperand::Local(temp_id));
                                    } else {
                                        let retain_new =
                                            if matches!(raw_val, MirOperand::ConstInt(0)) {
                                                0
                                            } else {
                                                1
                                            };
                                        self.emit_typed_list_store_ptr(
                                            obj,
                                            idx,
                                            tag,
                                            raw_val.clone(),
                                            retain_new,
                                            2,
                                        );
                                        if let MirOperand::Local(temp_id) = raw_val {
                                            if self.is_fresh_unmoved_arc_temp(temp_id, tag) {
                                                let rel_dummy = self.new_temp(TyKind::Int64);
                                                self.emit(MirStmt::Assign(
                                                    rel_dummy,
                                                    MirRValue::RuntimeCall {
                                                        func: "talqor_arc_release".to_string(),
                                                        args: vec![
                                                            MirOperand::ConstInt(tag),
                                                            MirOperand::Local(temp_id),
                                                        ],
                                                        arg_types: vec![
                                                            TyKind::Int64,
                                                            TyKind::Int64,
                                                        ],
                                                        ret_ty: TyKind::Void,
                                                    },
                                                ));
                                                self.moved_locals.insert(temp_id);
                                                self.zero_moved_temp_in_loop(&MirOperand::Local(
                                                    temp_id,
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    TyKind::Vector => {
                        let tmp = self.new_temp(TyKind::Int64);
                        let fval = self.ensure_float64(val, value);
                        self.emit(MirStmt::Assign(
                            tmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_vec_set".to_string(),
                                args: vec![obj, idx, fval],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    }
                    TyKind::Dict => {
                        let tmp = self.new_temp(TyKind::Int64);
                        let key = self.ensure_string_expr(idx, index);
                        if let Some(s_layout) = self.value_struct_layout(&value.ty()) {
                            let box_tmp = self.emit_struct_box_temp(val, s_layout.type_id);
                            self.emit(MirStmt::Assign(
                                tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_set".to_string(),
                                    args: vec![
                                        obj,
                                        key,
                                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                        MirOperand::Local(box_tmp),
                                    ],
                                    arg_types: vec![
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::Int64,
                                    ],
                                    ret_ty: TyKind::Void,
                                },
                            ));
                            self.emit_release_temp_box(box_tmp);
                        } else if value.ty() == TyKind::Float64
                            && self.dynamic_tag_for_operand(&val).is_none()
                            && self.operand_ty(&val) == TyKind::Float64
                        {
                            self.emit(MirStmt::Assign(
                                tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_set_f64".to_string(),
                                    args: vec![obj, key, val],
                                    arg_types: vec![
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::Float64,
                                    ],
                                    ret_ty: TyKind::Void,
                                },
                            ));
                        } else {
                            let val_ty = value.ty();
                            let mut temp_coerced_list = None;
                            let val = {
                                let c = self.ensure_dynamic_if_typed_list(val.clone(), &val_ty);
                                if c != val {
                                    temp_coerced_list = Some(c.clone());
                                }
                                c
                            };
                            let tag = self.value_tag_operand(&val, value);
                            let packed_val = if self.operand_ty(&val) == TyKind::Float64 {
                                self.pack_float64_to_i64_bits(val)
                            } else if self.operand_ty(&val) == TyKind::Bool {
                                self.ensure_i64_from_bool(val)
                            } else {
                                val
                            };
                            self.emit(MirStmt::Assign(
                                tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_set".to_string(),
                                    args: vec![obj, key, tag, packed_val],
                                    arg_types: vec![
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::Int64,
                                    ],
                                    ret_ty: TyKind::Void,
                                },
                            ));
                            if let Some(cl) = temp_coerced_list {
                                self.release_consumed_fresh_list_or_any_temp(&cl);
                            }
                        }
                    }
                    _ => {}
                }
            }
            HirStmt::If {
                cond,
                then_body,
                elif_branches,
                else_body,
            } => {
                self.lower_if(cond, then_body, elif_branches, else_body);
            }
            HirStmt::Match {
                scrutinee,
                scrutinee_ty,
                arms,
            } => {
                self.lower_match_stmt(scrutinee, scrutinee_ty, arms);
            }
            HirStmt::While { cond, body } => {
                self.lower_while(cond, body);
            }
            HirStmt::For {
                var,
                var_ty,
                iterable,
                iter_ty,
                body,
            } => {
                self.lower_for(var, var_ty.clone(), iterable, iter_ty.clone(), body);
            }
            HirStmt::ForRange {
                var,
                var_ty,
                start,
                stop,
                step,
                body,
            } => {
                self.lower_for_range(var, var_ty.clone(), start, stop, step, body);
            }
            HirStmt::Return(Some(expr)) => {
                let val = self.lower_expr(expr);
                if self.is_async_resume {
                    if self.async_return_ty == TyKind::Float64
                        && (self.operand_ty(&val) != TyKind::Float64
                            || self.dynamic_tag_for_operand(&val).is_some())
                    {
                        let fval = self.ensure_float64(val, expr);
                        self.emit_finish_and_return(Some((fval, TyKind::Float64)));
                    } else if is_scalar_nullable(&self.async_return_ty) {
                        let ret_ty = self.async_return_ty.clone();
                        let (ret_val, tag_op) =
                            self.coerce_scalar_nullable_value(val, expr, &ret_ty);
                        self.emit_finish_and_return_tagged(ret_val, tag_op);
                    } else if self.async_return_ty == TyKind::Any {
                        if let Some(s_layout) = self.value_struct_layout(&expr.ty()) {
                            let box_tmp = self.emit_struct_box_temp(val, s_layout.type_id);
                            if let Some(self_task) = self.self_task_local {
                                let dummy = self.new_temp(TyKind::Int64);
                                self.emit(MirStmt::Assign(
                                    dummy,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_task_set_result_i64".to_string(),
                                        args: vec![
                                            MirOperand::Local(self_task),
                                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                            MirOperand::Local(box_tmp),
                                        ],
                                        arg_types: vec![
                                            TyKind::Int64,
                                            TyKind::Int64,
                                            TyKind::Int64,
                                        ],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                            }
                            self.emit_release_temp_box(box_tmp);
                            self.emit_weak_locals_exit_cleanup();
                            self.set_terminator(
                                self.current_block,
                                MirTerminator::Return(MirOperand::ConstInt(
                                    crate::runtime::TASK_READY,
                                )),
                            );
                        } else {
                            let expr_ty = expr.ty();
                            let mut temp_coerced_list = None;
                            let val = {
                                let c = self.ensure_dynamic_if_typed_list(val.clone(), &expr_ty);
                                if c != val {
                                    temp_coerced_list = Some(c.clone());
                                }
                                c
                            };
                            let tag_op = self.value_tag_operand(&val, expr);
                            let packed = if self.operand_ty(&val) == TyKind::Float64 {
                                self.pack_float64_to_i64_bits(val)
                            } else if self.operand_ty(&val) == TyKind::Bool {
                                self.ensure_i64_from_bool(val)
                            } else {
                                val
                            };
                            if let Some(self_task) = self.self_task_local {
                                let dummy = self.new_temp(TyKind::Int64);
                                self.emit(MirStmt::Assign(
                                    dummy,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_task_set_result_i64".to_string(),
                                        args: vec![MirOperand::Local(self_task), tag_op, packed],
                                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                            }
                            if let Some(cl) = temp_coerced_list {
                                self.release_consumed_fresh_list_or_any_temp(&cl);
                            }
                            self.emit_weak_locals_exit_cleanup();
                            self.set_terminator(
                                self.current_block,
                                MirTerminator::Return(MirOperand::ConstInt(
                                    crate::runtime::TASK_READY,
                                )),
                            );
                        }
                    } else {
                        let expr_ty = expr.ty();
                        let async_ret_ty = self.async_return_ty.clone();
                        let val = if matches!(async_ret_ty.non_null(), TyKind::List(_)) {
                            self.coerce_list_representation(val, &expr_ty, &async_ret_ty)
                        } else {
                            val
                        };
                        let ty = if expr_ty == TyKind::None {
                            TyKind::None
                        } else if self.is_value_struct_ty(&expr_ty) {
                            expr_ty
                        } else {
                            self.operand_ty(&val)
                        };
                        self.emit_finish_and_return(Some((val, ty)));
                    }
                } else if let Some((sret_id, sret_layout)) = self.sret_local.clone() {
                    self.assign_into_value_struct_slot(
                        MirOperand::Local(sret_id),
                        val,
                        &expr.ty(),
                        &sret_layout,
                    );
                    self.emit_owned_any_exit_cleanup(None);
                    self.emit_weak_locals_exit_cleanup();
                    self.set_terminator(self.current_block, MirTerminator::ReturnVoid);
                } else if self.box_struct_return {
                    let box_local = if let Some(s_layout) = self
                        .value_struct_layout(&expr.ty())
                        .or_else(|| self.value_struct_layout(&self.operand_ty(&val)))
                    {
                        if self.is_value_struct_ty(&self.operand_ty(&val)) {
                            self.emit_struct_box_owned(val, &s_layout, TyKind::Object)
                        } else {
                            self.prepare_owned_value(&val, &TyKind::Object);
                            let box_local = self.new_temp(TyKind::Object);
                            self.emit(MirStmt::Assign(box_local, MirRValue::Use(val.clone())));
                            self.zero_moved_temp_in_loop(&val);
                            box_local
                        }
                    } else {
                        self.prepare_owned_value(&val, &TyKind::Object);
                        let box_local = self.new_temp(TyKind::Object);
                        self.emit(MirStmt::Assign(box_local, MirRValue::Use(val.clone())));
                        self.zero_moved_temp_in_loop(&val);
                        box_local
                    };
                    self.emit_owned_any_exit_cleanup(Some(box_local));
                    self.emit_weak_locals_exit_cleanup();
                    self.set_terminator(
                        self.current_block,
                        MirTerminator::Return(MirOperand::Local(box_local)),
                    );
                } else {
                    let expr_ty = expr.ty();
                    let cur_ret_ty = self.current_return_ty.clone();
                    if cur_ret_ty == TyKind::Void {
                        self.emit_owned_any_exit_cleanup(None);
                        self.emit_weak_locals_exit_cleanup();
                        self.set_terminator(self.current_block, MirTerminator::ReturnVoid);
                        return;
                    }
                    if cur_ret_ty == TyKind::Any {
                        let (ret_val, ret_tag) = self.acquire_owned_any_value(val, expr);
                        let tag_dummy = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            tag_dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_set_any_ret_tag".to_string(),
                                args: vec![ret_tag],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        self.emit_owned_any_exit_cleanup(None);
                        self.emit_weak_locals_exit_cleanup();
                        self.set_terminator(self.current_block, MirTerminator::Return(ret_val));
                        return;
                    }
                    let ret_val = if let Some(s_layout) = self.value_struct_layout(&expr_ty) {
                        let box_ty = if self.is_arc_pointer_ty(&cur_ret_ty) {
                            cur_ret_ty
                        } else {
                            TyKind::Object
                        };
                        let box_local = self.emit_struct_box_owned(val, &s_layout, box_ty);
                        MirOperand::Local(box_local)
                    } else if cur_ret_ty == TyKind::Float64
                        && (self.operand_ty(&val) != TyKind::Float64
                            || self.dynamic_tag_for_operand(&val).is_some())
                    {
                        self.ensure_float64(val, expr)
                    } else if is_scalar_nullable(&cur_ret_ty) {
                        let (coerced, _tag) =
                            self.coerce_scalar_nullable_value(val, expr, &cur_ret_ty);
                        coerced
                    } else if matches!(cur_ret_ty.non_null(), TyKind::List(_)) {
                        self.coerce_list_representation(val, &expr_ty, &cur_ret_ty)
                    } else {
                        val
                    };
                    let skip_any = match &ret_val {
                        MirOperand::Local(id) => Some(*id),
                        _ => None,
                    };
                    self.emit_owned_any_exit_cleanup(skip_any);
                    self.emit_weak_locals_exit_cleanup();
                    self.set_terminator(self.current_block, MirTerminator::Return(ret_val));
                }
            }
            HirStmt::Return(None) => {
                if self.is_async_resume {
                    self.emit_finish_and_return(None);
                } else if self.sret_local.is_some() || self.current_return_ty == TyKind::Void {
                    self.emit_owned_any_exit_cleanup(None);
                    self.emit_weak_locals_exit_cleanup();
                    self.set_terminator(self.current_block, MirTerminator::ReturnVoid);
                } else {
                    if self.current_return_ty == TyKind::Any && !self.box_struct_return {
                        let tag_dummy = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            tag_dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_set_any_ret_tag".to_string(),
                                args: vec![MirOperand::ConstInt(crate::runtime::TAG_NONE)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    }
                    let default_val = if self.box_struct_return {
                        MirOperand::Local(self.new_temp(TyKind::Object))
                    } else if let Some((sentinel, _)) =
                        scalar_nullable_none_sentinel(&self.current_return_ty)
                    {
                        MirOperand::ConstInt(sentinel)
                    } else {
                        match self.current_return_ty.clone() {
                            TyKind::Int64 => MirOperand::ConstInt(0),
                            TyKind::Float64 => MirOperand::ConstFloat(0.0),
                            TyKind::Bool => MirOperand::ConstBool(false),
                            ret_ty => MirOperand::Local(self.new_temp(ret_ty)),
                        }
                    };
                    self.emit_owned_any_exit_cleanup(None);
                    self.emit_weak_locals_exit_cleanup();
                    self.set_terminator(self.current_block, MirTerminator::Return(default_val));
                }
            }
            HirStmt::Break => {
                if let Some(&(_, exit_block)) = self.loop_stack.last() {
                    self.set_terminator(self.current_block, MirTerminator::Goto(exit_block));
                }
            }
            HirStmt::Continue => {
                if let Some(&(cond_block, _)) = self.loop_stack.last() {
                    self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));
                }
            }
            HirStmt::Expr(expr) => {
                let _ = self.lower_expr(expr);
            }
            HirStmt::Print { args } => {
                self.lower_print(args);
            }
            HirStmt::Try {
                body,
                except_var,
                except_body,
                finally_body,
            } => {
                self.lower_try(body, except_var, except_body, finally_body);
            }
            HirStmt::Raise { expr } => {
                self.lower_raise(expr);
            }
            HirStmt::Giveup { expr } => {
                let val = self.lower_expr(expr);
                let tmp = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_giveup".to_string(),
                        args: vec![val],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
            HirStmt::Yield { expr, expr_ty } => {
                let val = self.lower_expr(expr);
                let tmp = self.new_temp(TyKind::Int64);
                if let Some(s_layout) = self
                    .value_struct_layout(expr_ty)
                    .or_else(|| self.value_struct_layout(&expr.ty()))
                {
                    // `talqor_iter_yield` transfers ownership of the +1 boxed reference directly.
                    let box_tmp = self.emit_struct_box_temp(val, s_layout.type_id);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_iter_yield".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                MirOperand::Local(box_tmp),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                } else if *expr_ty == TyKind::Float64
                    && self.dynamic_tag_for_operand(&val).is_none()
                    && self.operand_ty(&val) == TyKind::Float64
                {
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_iter_yield_f64".to_string(),
                            args: vec![val],
                            arg_types: vec![TyKind::Float64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                } else {
                    let tag = self.value_tag_operand(&val, expr);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_iter_yield".to_string(),
                            args: vec![tag, val],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            }
            HirStmt::CaptureSet { idx, value, ty } => {
                if self.current_weak_capture_indices.contains(idx) {
                    let raw_val = self.lower_expr(value);
                    let val_arg_ty = self.operand_ty(&raw_val);
                    let new_cb = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        new_cb,
                        MirRValue::RuntimeCall {
                            func: "talqor_weak_downgrade".to_string(),
                            args: vec![raw_val],
                            arg_types: vec![val_arg_ty],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let env_local = self.named_locals.get("__env").copied().unwrap_or(0);
                    let tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_set_env".to_string(),
                            args: vec![
                                MirOperand::Local(env_local),
                                MirOperand::ConstInt(*idx as i64),
                                MirOperand::Local(new_cb),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_set_env_tag".to_string(),
                            args: vec![
                                MirOperand::Local(env_local),
                                MirOperand::ConstInt(*idx as i64),
                                MirOperand::ConstInt(crate::runtime::TAG_WEAK),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_release".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_WEAK),
                                MirOperand::Local(new_cb),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    return;
                }
                let raw_val = self.lower_expr(value);
                let val_ty = value.ty();
                let mut temp_box = None;
                let mut temp_coerced_list = None;
                let (val, cap_tag) = if let Some(s_layout) = self
                    .value_struct_layout(ty)
                    .or_else(|| self.value_struct_layout(&val_ty))
                {
                    let b = self.emit_struct_box_temp(raw_val, s_layout.type_id);
                    temp_box = Some(b);
                    (
                        MirOperand::Local(b),
                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                    )
                } else if is_scalar_nullable(ty) {
                    self.coerce_scalar_nullable_value(raw_val, value, ty)
                } else {
                    let coerced_raw = if matches!(ty.non_null(), TyKind::List(_)) {
                        let c = self.coerce_list_representation(raw_val.clone(), &val_ty, ty);
                        if c != raw_val {
                            temp_coerced_list = Some(c.clone());
                        }
                        c
                    } else if *ty == TyKind::Any {
                        let c = self.ensure_dynamic_if_typed_list(raw_val.clone(), &val_ty);
                        if c != raw_val {
                            temp_coerced_list = Some(c.clone());
                        }
                        c
                    } else {
                        raw_val
                    };
                    let tag_op = if val_ty == TyKind::None {
                        MirOperand::ConstInt(crate::runtime::TAG_NONE)
                    } else if let Some(tag_local) = self.dynamic_tag_for_operand(&coerced_raw) {
                        MirOperand::Local(tag_local)
                    } else {
                        MirOperand::ConstInt(ty.tag())
                    };
                    let packed = if self.operand_ty(&coerced_raw) == TyKind::Float64 {
                        self.pack_float64_to_i64_bits(coerced_raw)
                    } else if self.operand_ty(&coerced_raw) == TyKind::Bool {
                        self.ensure_i64_from_bool(coerced_raw)
                    } else {
                        coerced_raw
                    };
                    (packed, tag_op)
                };
                let env_local = self.named_locals.get("__env").copied().unwrap_or(0); // __env is the first param in closure bodies
                let tmp = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_closure_set_env".to_string(),
                        args: vec![
                            MirOperand::Local(env_local),
                            MirOperand::ConstInt(*idx as i64),
                            val,
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
                // Also set the tag
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_closure_set_env_tag".to_string(),
                        args: vec![
                            MirOperand::Local(env_local),
                            MirOperand::ConstInt(*idx as i64),
                            cap_tag,
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
                if let Some(b) = temp_box {
                    self.emit_release_temp_box(b);
                }
                if let Some(cl) = temp_coerced_list {
                    self.release_consumed_fresh_list_or_any_temp(&cl);
                }
            }
            HirStmt::ModuleConstInit {
                slot_key,
                value,
                ty,
            } => {
                if *ty == TyKind::Any {
                    let mut src_expr = value;
                    while let HirExpr::BitCast {
                        expr: inner,
                        ty: cty,
                    } = src_expr
                    {
                        if *cty == TyKind::Any {
                            src_expr = inner;
                        } else {
                            break;
                        }
                    }
                    let src_ty = src_expr.ty();
                    let raw_val = self.lower_expr(src_expr);
                    let dummy = self.new_temp(TyKind::Int64);

                    if let Some(s_layout) = self.value_struct_layout(&src_ty) {
                        let struct_slot_op =
                            if self.is_value_struct_ty(&self.operand_ty(&raw_val)) {
                                raw_val
                            } else {
                                let tmp_slot = self.emit_struct_stack_alloc(&s_layout);
                                self.assign_into_value_struct_slot(
                                    MirOperand::Local(tmp_slot),
                                    raw_val,
                                    &src_ty,
                                    &s_layout,
                                );
                                MirOperand::Local(tmp_slot)
                            };
                        let box_tmp = self.emit_struct_box_temp(struct_slot_op, s_layout.type_id);
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_module_const_set".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(*slot_key),
                                    MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                    MirOperand::Local(box_tmp),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        self.emit_release_temp_box(box_tmp);
                    } else if src_ty == TyKind::None {
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_module_const_set".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(*slot_key),
                                    MirOperand::ConstInt(crate::runtime::TAG_NONE),
                                    MirOperand::ConstInt(0),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    } else {
                        let pre_dyn_tag = self.dynamic_tag_for_operand(&raw_val);
                        let c_val = self.ensure_dynamic_if_typed_list(raw_val, &src_ty);
                        let tag_op = if let Some(tl) = pre_dyn_tag {
                            MirOperand::Local(tl)
                        } else {
                            self.value_tag_operand(&c_val, src_expr)
                        };
                        let packed = if self.operand_ty(&c_val) == TyKind::Float64 {
                            self.pack_float64_to_i64_bits(c_val)
                        } else if self.operand_ty(&c_val) == TyKind::Bool {
                            self.ensure_i64_from_bool(c_val)
                        } else {
                            c_val
                        };
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_module_const_set".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(*slot_key),
                                    tag_op.clone(),
                                    packed.clone(),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        if let MirOperand::Local(temp_id) = packed {
                            if self.temp_locals.contains(&temp_id)
                                && !self.moved_locals.contains(&temp_id)
                                && !self.borrowed_temps.contains(&temp_id)
                            {
                                let lty = self.locals[temp_id as usize].ty.clone();
                                if self.is_arc_pointer_ty(&lty) {
                                    let rel_dummy = self.new_temp(TyKind::Int64);
                                    self.emit(MirStmt::Assign(
                                        rel_dummy,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_arc_release".to_string(),
                                            args: vec![
                                                MirOperand::ConstInt(lty.tag()),
                                                MirOperand::Local(temp_id),
                                            ],
                                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                                            ret_ty: TyKind::Void,
                                        },
                                    ));
                                    self.moved_locals.insert(temp_id);
                                    self.zero_moved_temp_in_loop(&MirOperand::Local(temp_id));
                                } else if lty == TyKind::Any {
                                    let rel_dummy = self.new_temp(TyKind::Int64);
                                    self.emit(MirStmt::Assign(
                                        rel_dummy,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_arc_release".to_string(),
                                            args: vec![tag_op, MirOperand::Local(temp_id)],
                                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                                            ret_ty: TyKind::Void,
                                        },
                                    ));
                                    self.moved_locals.insert(temp_id);
                                    if !self.loop_stack.is_empty() {
                                        self.emit(MirStmt::Assign(
                                            temp_id,
                                            MirRValue::Use(MirOperand::ConstInt(0)),
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    return;
                }

                let raw_val = self.lower_expr(value);
                let val_ty = value.ty();
                let dummy = self.new_temp(TyKind::Int64);

                if let Some(s_layout) = self
                    .value_struct_layout(ty)
                    .or_else(|| self.value_struct_layout(&val_ty))
                {
                    let struct_slot_op = if self.is_value_struct_ty(&self.operand_ty(&raw_val)) {
                        raw_val
                    } else {
                        let tmp_slot = self.emit_struct_stack_alloc(&s_layout);
                        self.assign_into_value_struct_slot(
                            MirOperand::Local(tmp_slot),
                            raw_val,
                            &val_ty,
                            &s_layout,
                        );
                        MirOperand::Local(tmp_slot)
                    };
                    let box_tmp = self.emit_struct_box_temp(struct_slot_op, s_layout.type_id);
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_set".to_string(),
                            args: vec![
                                MirOperand::ConstInt(*slot_key),
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                MirOperand::Local(box_tmp),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit_release_temp_box(box_tmp);
                } else if is_scalar_nullable(ty) {
                    let (coerced_val, tag_op) =
                        self.coerce_scalar_nullable_value(raw_val, value, ty);
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_set".to_string(),
                            args: vec![MirOperand::ConstInt(*slot_key), tag_op, coerced_val],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                } else if *ty == TyKind::Float64 {
                    let fval = self.ensure_float64(raw_val, value);
                    let bits = self.pack_float64_to_i64_bits(fval);
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_set".to_string(),
                            args: vec![
                                MirOperand::ConstInt(*slot_key),
                                MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                                bits,
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                } else if *ty == TyKind::Bool {
                    let bval = self.ensure_i64_from_bool(raw_val);
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_set".to_string(),
                            args: vec![
                                MirOperand::ConstInt(*slot_key),
                                MirOperand::ConstInt(crate::runtime::TAG_BOOL),
                                bval,
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                } else if val_ty == TyKind::None {
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_set".to_string(),
                            args: vec![
                                MirOperand::ConstInt(*slot_key),
                                MirOperand::ConstInt(crate::runtime::TAG_NONE),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                } else {
                    let val = if matches!(ty.non_null(), TyKind::List(_)) {
                        self.coerce_list_representation(raw_val, &val_ty, ty)
                    } else if *ty == TyKind::Int64 && self.operand_ty(&raw_val) == TyKind::Bool {
                        self.ensure_i64_from_bool(raw_val)
                    } else if *ty == TyKind::Int64 && self.operand_ty(&raw_val) == TyKind::Float64 {
                        let bits = self.pack_float64_to_i64_bits(raw_val);
                        let casted = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            casted,
                            MirRValue::RuntimeCall {
                                func: "talqor_int_cast".to_string(),
                                args: vec![MirOperand::ConstInt(crate::runtime::TAG_FLOAT), bits],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ));
                        MirOperand::Local(casted)
                    } else {
                        raw_val
                    };
                    let tag = ty.tag();
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_set".to_string(),
                            args: vec![
                                MirOperand::ConstInt(*slot_key),
                                MirOperand::ConstInt(tag),
                                val.clone(),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    if self.is_arc_pointer_ty(ty) {
                        if let MirOperand::Local(tid) = val {
                            if self.is_fresh_unmoved_arc_temp(tid, tag) {
                                let rel_dummy = self.new_temp(TyKind::Int64);
                                self.emit(MirStmt::Assign(
                                    rel_dummy,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_arc_release".to_string(),
                                        args: vec![
                                            MirOperand::ConstInt(tag),
                                            MirOperand::Local(tid),
                                        ],
                                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                                self.moved_locals.insert(tid);
                                self.zero_moved_temp_in_loop(&MirOperand::Local(tid));
                            }
                        }
                    }
                }
            }
        }
    }

    // -- Control flow --

    fn lower_if(
        &mut self,
        cond: &HirExpr,
        then_body: &[HirStmt],
        elif_branches: &[(HirExpr, Vec<HirStmt>)],
        else_body: &[HirStmt],
    ) {
        let cond_val = self.lower_expr(cond);
        self.flush_ephemeral_arc_temps(None);
        let then_block = self.new_block();
        let merge_block = self.new_block();

        if elif_branches.is_empty() && else_body.is_empty() {
            self.set_terminator(
                self.current_block,
                MirTerminator::Branch {
                    cond: cond_val,
                    then_block,
                    else_block: merge_block,
                },
            );
            self.current_block = then_block;
            self.lower_scoped_stmts(then_body);
            if !self.block_terminated(self.current_block) {
                self.set_terminator(self.current_block, MirTerminator::Goto(merge_block));
            }
        } else {
            let else_block = self.new_block();
            self.set_terminator(
                self.current_block,
                MirTerminator::Branch {
                    cond: cond_val,
                    then_block,
                    else_block,
                },
            );

            self.current_block = then_block;
            self.lower_scoped_stmts(then_body);
            if !self.block_terminated(self.current_block) {
                self.set_terminator(self.current_block, MirTerminator::Goto(merge_block));
            }

            self.current_block = else_block;
            for (elif_cond, elif_body) in elif_branches {
                let elif_then = self.new_block();
                let elif_else = self.new_block();
                let elif_cond_val = self.lower_expr(elif_cond);
                self.flush_ephemeral_arc_temps(None);
                self.set_terminator(
                    self.current_block,
                    MirTerminator::Branch {
                        cond: elif_cond_val,
                        then_block: elif_then,
                        else_block: elif_else,
                    },
                );
                self.current_block = elif_then;
                self.lower_scoped_stmts(elif_body);
                if !self.block_terminated(self.current_block) {
                    self.set_terminator(self.current_block, MirTerminator::Goto(merge_block));
                }
                self.current_block = elif_else;
            }
            if !else_body.is_empty() {
                self.lower_scoped_stmts(else_body);
            }
            if !self.block_terminated(self.current_block) {
                self.set_terminator(self.current_block, MirTerminator::Goto(merge_block));
            }
        }

        self.current_block = merge_block;
    }

    fn lower_enum_construct(
        &mut self,
        enum_name: &str,
        type_id: i64,
        discriminant: i64,
        args: &[HirExpr],
        arg_tys: &[TyKind],
    ) -> MirOperand {
        let layout = self
            .type_layouts
            .get(enum_name)
            .cloned()
            .expect("payload enum layout must exist in type_layouts");

        // Evaluate ALL payload arguments BEFORE allocating the enum object so
        // construction stores satisfy `FreshDisjoint { ReceiverFreshAfterValue }`
        // (0 construction SSCC barriers).
        enum PreparedEnumArg {
            ScalarI64 {
                val: MirOperand,
                tag: i64,
            },
            ScalarF64 {
                val: MirOperand,
            },
            TaggedAnyOrArc {
                val: MirOperand,
                tag: MirOperand,
                temp_box: Option<LocalId>,
            },
        }

        let mut prepared = Vec::with_capacity(args.len());
        for (idx, arg_expr) in args.iter().enumerate() {
            let pty = arg_tys
                .get(idx)
                .cloned()
                .unwrap_or_else(|| arg_expr.ty());
            let raw = self.lower_expr(arg_expr);
            let val_ty = arg_expr.ty();

            if let Some(s_layout) = self.value_struct_layout(&pty) {
                let b = self.emit_struct_box_temp(raw, s_layout.type_id);
                prepared.push(PreparedEnumArg::TaggedAnyOrArc {
                    val: MirOperand::Local(b),
                    tag: MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                    temp_box: Some(b),
                });
            } else if pty == TyKind::Float64 {
                let fval = if self.operand_ty(&raw) == TyKind::Float64 {
                    raw
                } else {
                    self.ensure_float64(raw, arg_expr)
                };
                prepared.push(PreparedEnumArg::ScalarF64 { val: fval });
            } else if matches!(pty, TyKind::Int64 | TyKind::Void | TyKind::None) {
                let ival = if self.operand_ty(&raw) == TyKind::Bool {
                    self.ensure_i64_from_bool(raw)
                } else {
                    raw
                };
                let tag = if pty == TyKind::None {
                    crate::runtime::TAG_NONE
                } else {
                    crate::runtime::TAG_INT
                };
                prepared.push(PreparedEnumArg::ScalarI64 { val: ival, tag });
            } else if pty == TyKind::Bool {
                let bval = self.ensure_i64_from_bool(raw);
                prepared.push(PreparedEnumArg::ScalarI64 {
                    val: bval,
                    tag: crate::runtime::TAG_BOOL,
                });
            } else if is_scalar_nullable(&pty) {
                let (v, t) = self.coerce_scalar_nullable_value(raw, arg_expr, &pty);
                prepared.push(PreparedEnumArg::TaggedAnyOrArc {
                    val: v,
                    tag: t,
                    temp_box: None,
                });
            } else if pty == TyKind::Any {
                if let Some(s_layout) = self.value_struct_layout(&val_ty) {
                    let b = self.emit_struct_box_temp(raw, s_layout.type_id);
                    prepared.push(PreparedEnumArg::TaggedAnyOrArc {
                        val: MirOperand::Local(b),
                        tag: MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                        temp_box: Some(b),
                    });
                } else if val_ty == TyKind::None {
                    prepared.push(PreparedEnumArg::TaggedAnyOrArc {
                        val: MirOperand::ConstInt(0),
                        tag: MirOperand::ConstInt(crate::runtime::TAG_NONE),
                        temp_box: None,
                    });
                } else {
                    let raw = self.ensure_dynamic_if_typed_list(raw, &val_ty);
                    let tag = self.value_tag_operand(&raw, arg_expr);
                    let packed = if self.operand_ty(&raw) == TyKind::Float64 {
                        self.pack_float64_to_i64_bits(raw)
                    } else if self.operand_ty(&raw) == TyKind::Bool {
                        self.ensure_i64_from_bool(raw)
                    } else {
                        raw
                    };
                    prepared.push(PreparedEnumArg::TaggedAnyOrArc {
                        val: packed,
                        tag,
                        temp_box: None,
                    });
                }
            } else {
                // ARC pointer type (String, Class, Enum, List(T), Tuple, Dict, Vector, Closure, Nullable(ptr), ...)
                let coerced = if matches!(pty.non_null(), TyKind::List(_)) {
                    self.coerce_list_representation(raw, &val_ty, &pty)
                } else {
                    raw
                };
                if val_ty == TyKind::None {
                    prepared.push(PreparedEnumArg::TaggedAnyOrArc {
                        val: MirOperand::ConstInt(0),
                        tag: MirOperand::ConstInt(crate::runtime::TAG_NONE),
                        temp_box: None,
                    });
                } else {
                    prepared.push(PreparedEnumArg::TaggedAnyOrArc {
                        val: coerced,
                        tag: MirOperand::ConstInt(pty.tag()),
                        temp_box: None,
                    });
                }
            }
        }

        // Allocate the contiguous TAG_OBJECT enum instance after all payload args.
        let tmp = self.new_arc_temp(TyKind::Enum(enum_name.to_string()));
        self.emit(MirStmt::Assign(
            tmp,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::ObjAllocFixed
                    .runtime_name()
                    .to_string(),
                args: vec![
                    MirOperand::ConstInt(type_id),
                    MirOperand::ConstInt(layout.num_slots as i64),
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));

        // Slot 0 (+24): write integer discriminant (raw LowOp::Store passes R9).
        let disc_off = crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64;
        self.emit_mem_store_i64(
            MirOperand::Local(tmp),
            disc_off,
            MirOperand::ConstInt(discriminant),
            0,
        );

        // Slots 1+2*k: write payload values + tags.
        for (k, item) in prepared.into_iter().enumerate() {
            let slot_off = (crate::runtime::TALQOR_OBJ_HEADER_BYTES + (1 + 2 * k) * 8) as i64;
            match item {
                PreparedEnumArg::ScalarI64 { val, tag } => {
                    self.emit_mem_store_i64(MirOperand::Local(tmp), slot_off, val, 0);
                    self.emit_mem_store_i64(
                        MirOperand::Local(tmp),
                        slot_off + 8,
                        MirOperand::ConstInt(tag),
                        0,
                    );
                }
                PreparedEnumArg::ScalarF64 { val } => {
                    self.emit_mem_store_f64(MirOperand::Local(tmp), slot_off, val, 0);
                    self.emit_mem_store_i64(
                        MirOperand::Local(tmp),
                        slot_off + 8,
                        MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                        0,
                    );
                }
                PreparedEnumArg::TaggedAnyOrArc { val, tag, temp_box } => {
                    self.emit_obj_store_any(
                        MirOperand::Local(tmp),
                        slot_off,
                        val.clone(),
                        tag.clone(),
                        crate::runtime::ARC_STORE_FLAG_RETAIN_NEW,
                        0,
                    );
                    if let Some(b) = temp_box {
                        self.emit_release_temp_box(b);
                    } else if let MirOperand::Local(temp_id) = val {
                        if self.temp_locals.contains(&temp_id)
                            && !self.moved_locals.contains(&temp_id)
                            && !self.borrowed_temps.contains(&temp_id)
                        {
                            let lty = self.locals[temp_id as usize].ty.clone();
                            if self.is_arc_pointer_ty(&lty) {
                                let rel_dummy = self.new_temp(TyKind::Int64);
                                self.emit(MirStmt::Assign(
                                    rel_dummy,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_arc_release".to_string(),
                                        args: vec![
                                            MirOperand::ConstInt(lty.tag()),
                                            MirOperand::Local(temp_id),
                                        ],
                                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                                self.moved_locals.insert(temp_id);
                                self.zero_moved_temp_in_loop(&MirOperand::Local(temp_id));
                            } else if lty == TyKind::Any {
                                let rel_dummy = self.new_temp(TyKind::Int64);
                                self.emit(MirStmt::Assign(
                                    rel_dummy,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_arc_release".to_string(),
                                        args: vec![tag, MirOperand::Local(temp_id)],
                                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                                self.moved_locals.insert(temp_id);
                                if !self.loop_stack.is_empty() {
                                    self.emit(MirStmt::Assign(
                                        temp_id,
                                        MirRValue::Use(MirOperand::ConstInt(0)),
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }

        MirOperand::Local(tmp)
    }

    fn resolve_match_dyn_tag(
        &mut self,
        scrut_op: &MirOperand,
        scrut_ty: &TyKind,
    ) -> Option<MirOperand> {
        if let Some(tag_id) = self.dynamic_tag_for_operand(scrut_op) {
            return Some(MirOperand::Local(tag_id));
        }
        if *scrut_ty == TyKind::Any {
            let op_ty = self.operand_ty(scrut_op);
            if op_ty != TyKind::Any {
                return Some(MirOperand::ConstInt(op_ty.tag()));
            }
            let inferred = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                inferred,
                MirRValue::RuntimeCall {
                    func: "talqor_infer_erased_any_tag".to_string(),
                    args: vec![scrut_op.clone()],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
            return Some(MirOperand::Local(inferred));
        }
        None
    }

    fn emit_match_tag_guard(
        &mut self,
        scrut_op: &MirOperand,
        scrut_ty: &TyKind,
        expected_tag: i64,
        next_block: BlockId,
    ) {
        if let Some(tag_op) = self.resolve_match_dyn_tag(scrut_op, scrut_ty) {
            let tag_ok = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                tag_ok,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    tag_op,
                    MirOperand::ConstInt(expected_tag),
                    TyKind::Bool,
                ),
            ));
            let payload_blk = self.new_block();
            self.set_terminator(
                self.current_block,
                MirTerminator::Branch {
                    cond: MirOperand::Local(tag_ok),
                    then_block: payload_blk,
                    else_block: next_block,
                },
            );
            self.current_block = payload_blk;
        } else if is_scalar_nullable(scrut_ty) {
            if let Some((sentinel, _)) = scalar_nullable_none_sentinel(scrut_ty) {
                let not_none = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    not_none,
                    MirRValue::BinaryOp(
                        BinaryOp::Ne,
                        scrut_op.clone(),
                        MirOperand::ConstInt(sentinel),
                        TyKind::Bool,
                    ),
                ));
                let payload_blk = self.new_block();
                self.set_terminator(
                    self.current_block,
                    MirTerminator::Branch {
                        cond: MirOperand::Local(not_none),
                        then_block: payload_blk,
                        else_block: next_block,
                    },
                );
                self.current_block = payload_blk;
            }
        }
    }

    fn emit_match_pattern_branch(
        &mut self,
        scrut_op: &MirOperand,
        scrut_ty: &TyKind,
        preloaded_disc: Option<LocalId>,
        pattern: &HirMatchPattern,
        arm_block: BlockId,
        next_block: BlockId,
    ) {
        match pattern {
            HirMatchPattern::Wildcard => {
                self.set_terminator(self.current_block, MirTerminator::Goto(arm_block));
            }
            HirMatchPattern::EnumVariant { discriminant, .. } => {
                if let Some(disc_id) = preloaded_disc {
                    let cmp = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        cmp,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            MirOperand::Local(disc_id),
                            MirOperand::ConstInt(*discriminant),
                            TyKind::Bool,
                        ),
                    ));
                    self.set_terminator(
                        self.current_block,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(cmp),
                            then_block: arm_block,
                            else_block: next_block,
                        },
                    );
                } else {
                    // Nullable payload enum scrutinee (`Enum?`): guard non-null before loading disc.
                    let is_null = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        is_null,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            scrut_op.clone(),
                            MirOperand::ConstInt(0),
                            TyKind::Bool,
                        ),
                    ));
                    let nonnull_blk = self.new_block();
                    self.set_terminator(
                        self.current_block,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(is_null),
                            then_block: next_block,
                            else_block: nonnull_blk,
                        },
                    );
                    self.current_block = nonnull_blk;
                    let disc_id = self.emit_mem_load_i64(
                        scrut_op.clone(),
                        crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64,
                        0,
                    );
                    let cmp = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        cmp,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            MirOperand::Local(disc_id),
                            MirOperand::ConstInt(*discriminant),
                            TyKind::Bool,
                        ),
                    ));
                    self.set_terminator(
                        self.current_block,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(cmp),
                            then_block: arm_block,
                            else_block: next_block,
                        },
                    );
                }
            }
            HirMatchPattern::IntLit(v) => {
                self.emit_match_tag_guard(scrut_op, scrut_ty, crate::runtime::TAG_INT, next_block);
                let op_ty = self.operand_ty(scrut_op);
                if matches!(op_ty, TyKind::Float64 | TyKind::Bool) {
                    self.set_terminator(self.current_block, MirTerminator::Goto(next_block));
                    return;
                }
                let cmp = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    cmp,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        scrut_op.clone(),
                        MirOperand::ConstInt(*v),
                        TyKind::Bool,
                    ),
                ));
                self.set_terminator(
                    self.current_block,
                    MirTerminator::Branch {
                        cond: MirOperand::Local(cmp),
                        then_block: arm_block,
                        else_block: next_block,
                    },
                );
            }
            HirMatchPattern::FloatLit(v) => {
                self.emit_match_tag_guard(
                    scrut_op,
                    scrut_ty,
                    crate::runtime::TAG_FLOAT,
                    next_block,
                );
                let op_ty = self.operand_ty(scrut_op);
                let lhs_f64 = if op_ty == TyKind::Float64 {
                    scrut_op.clone()
                } else if op_ty == TyKind::Bool {
                    self.set_terminator(self.current_block, MirTerminator::Goto(next_block));
                    return;
                } else {
                    // `float?` or `any` carries IEEE-754 f64 bit-pattern in an i64 slot; unpack
                    // to `Float64` so IEEE comparisons (e.g. `-0.0 == +0.0`, `NaN != NaN`) hold.
                    let ftmp = self.new_temp(TyKind::Float64);
                    self.emit(MirStmt::Assign(
                        ftmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_float_cast".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                                scrut_op.clone(),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Float64,
                        },
                    ));
                    MirOperand::Local(ftmp)
                };
                let cmp = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    cmp,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        lhs_f64,
                        MirOperand::ConstFloat(*v),
                        TyKind::Bool,
                    ),
                ));
                self.set_terminator(
                    self.current_block,
                    MirTerminator::Branch {
                        cond: MirOperand::Local(cmp),
                        then_block: arm_block,
                        else_block: next_block,
                    },
                );
            }
            HirMatchPattern::BoolLit(b) => {
                self.emit_match_tag_guard(
                    scrut_op,
                    scrut_ty,
                    crate::runtime::TAG_BOOL,
                    next_block,
                );
                let op_ty = self.operand_ty(scrut_op);
                if op_ty == TyKind::Float64 {
                    self.set_terminator(self.current_block, MirTerminator::Goto(next_block));
                    return;
                }
                let rhs = if op_ty == TyKind::Bool {
                    MirOperand::ConstBool(*b)
                } else {
                    MirOperand::ConstInt(i64::from(*b))
                };
                let cmp = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    cmp,
                    MirRValue::BinaryOp(BinaryOp::Eq, scrut_op.clone(), rhs, TyKind::Bool),
                ));
                self.set_terminator(
                    self.current_block,
                    MirTerminator::Branch {
                        cond: MirOperand::Local(cmp),
                        then_block: arm_block,
                        else_block: next_block,
                    },
                );
            }
            HirMatchPattern::StringLit(s) => {
                self.emit_match_tag_guard(
                    scrut_op,
                    scrut_ty,
                    crate::runtime::TAG_STRING,
                    next_block,
                );
                let op_ty = self.operand_ty(scrut_op);
                if matches!(op_ty, TyKind::Float64 | TyKind::Bool) {
                    self.set_terminator(self.current_block, MirTerminator::Goto(next_block));
                    return;
                }
                if scrut_ty.is_nullable() || *scrut_ty == TyKind::Any {
                    // `talqor_str_eq(0, "")` returns 1, so guard non-null before string equality
                    // to ensure `none` never matches `""`.
                    let nonnull = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        nonnull,
                        MirRValue::BinaryOp(
                            BinaryOp::Ne,
                            scrut_op.clone(),
                            MirOperand::ConstInt(0),
                            TyKind::Bool,
                        ),
                    ));
                    let cmp_blk = self.new_block();
                    self.set_terminator(
                        self.current_block,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(nonnull),
                            then_block: cmp_blk,
                            else_block: next_block,
                        },
                    );
                    self.current_block = cmp_blk;
                }
                let lit_tmp = self.new_temp(TyKind::String);
                self.emit(MirStmt::Assign(
                    lit_tmp,
                    MirRValue::ImmortalStringLit(s.clone()),
                ));
                let cmp_i64 = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    cmp_i64,
                    MirRValue::RuntimeCall {
                        func: "talqor_str_eq".to_string(),
                        args: vec![scrut_op.clone(), MirOperand::Local(lit_tmp)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                let cmp = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    cmp,
                    MirRValue::BinaryOp(
                        BinaryOp::Ne,
                        MirOperand::Local(cmp_i64),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                ));
                self.set_terminator(
                    self.current_block,
                    MirTerminator::Branch {
                        cond: MirOperand::Local(cmp),
                        then_block: arm_block,
                        else_block: next_block,
                    },
                );
            }
            HirMatchPattern::NoneLit => {
                let cond_op = if is_scalar_nullable(scrut_ty) || *scrut_ty == TyKind::Any {
                    if let Some(tag_op) = self.resolve_match_dyn_tag(scrut_op, scrut_ty) {
                        let cmp = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            cmp,
                            MirRValue::BinaryOp(
                                BinaryOp::Eq,
                                tag_op,
                                MirOperand::ConstInt(crate::runtime::TAG_NONE),
                                TyKind::Bool,
                            ),
                        ));
                        MirOperand::Local(cmp)
                    } else if let Some((sentinel, _)) = scalar_nullable_none_sentinel(scrut_ty) {
                        let cmp = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            cmp,
                            MirRValue::BinaryOp(
                                BinaryOp::Eq,
                                scrut_op.clone(),
                                MirOperand::ConstInt(sentinel),
                                TyKind::Bool,
                            ),
                        ));
                        MirOperand::Local(cmp)
                    } else {
                        MirOperand::ConstBool(false)
                    }
                } else {
                    let cmp = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        cmp,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            scrut_op.clone(),
                            MirOperand::ConstInt(0),
                            TyKind::Bool,
                        ),
                    ));
                    MirOperand::Local(cmp)
                };
                self.set_terminator(
                    self.current_block,
                    MirTerminator::Branch {
                        cond: cond_op,
                        then_block: arm_block,
                        else_block: next_block,
                    },
                );
            }
        }
    }

    fn emit_bind_enum_variant_payloads(
        &mut self,
        scrut_op: &MirOperand,
        pattern: &HirMatchPattern,
    ) {
        let HirMatchPattern::EnumVariant { bindings, .. } = pattern else {
            return;
        };
        for (slot_idx, (name_opt, payload_ty)) in bindings.iter().enumerate() {
            let Some(var_name) = name_opt else {
                continue;
            };
            let byte_off = (crate::runtime::TALQOR_OBJ_HEADER_BYTES + (1 + 2 * slot_idx) * 8) as i64;

            if let Some(s_layout) = self.value_struct_layout(payload_ty) {
                // Value-struct payload: load retained box pointer, unbox independent copy into stack slot, release box.
                let box_tmp = self.emit_obj_load_ptr(
                    TyKind::Int64,
                    scrut_op.clone(),
                    byte_off,
                    crate::runtime::TAG_OBJECT,
                    0,
                );
                let local = self.new_local(var_name.clone(), payload_ty.clone());
                let slot_id = self.alloc_struct_slot_id();
                self.emit_struct_stack_alloc_into(local, slot_id, &s_layout);
                self.emit_struct_unbox(
                    MirOperand::Local(local),
                    MirOperand::Local(box_tmp),
                    s_layout.type_id,
                );
                self.emit_release_temp_box(box_tmp);
                self.named_locals.insert(var_name.clone(), local);
            } else if matches!(payload_ty, TyKind::Int64 | TyKind::Void | TyKind::None) {
                let raw = self.emit_mem_load_i64(scrut_op.clone(), byte_off, 0);
                let local = self.new_local(var_name.clone(), payload_ty.clone());
                self.emit(MirStmt::Assign(local, MirRValue::Use(MirOperand::Local(raw))));
                self.named_locals.insert(var_name.clone(), local);
            } else if *payload_ty == TyKind::Float64 {
                let raw = self.emit_mem_load_f64(scrut_op.clone(), byte_off, 0);
                let local = self.new_local(var_name.clone(), TyKind::Float64);
                self.emit(MirStmt::Assign(local, MirRValue::Use(MirOperand::Local(raw))));
                self.named_locals.insert(var_name.clone(), local);
            } else if *payload_ty == TyKind::Bool {
                let raw = self.emit_mem_load_i64(scrut_op.clone(), byte_off, 0);
                let local = self.new_local(var_name.clone(), TyKind::Bool);
                self.emit(MirStmt::Assign(
                    local,
                    MirRValue::BinaryOp(
                        BinaryOp::Ne,
                        MirOperand::Local(raw),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                ));
                self.named_locals.insert(var_name.clone(), local);
            } else if is_scalar_nullable(payload_ty) {
                let raw = self.emit_mem_load_i64(scrut_op.clone(), byte_off, 0);
                let tag = self.emit_mem_load_i64(scrut_op.clone(), byte_off + 8, 0);
                let local = self.new_local(var_name.clone(), payload_ty.clone());
                let tag_local = self.new_local(format!("{}_tag", var_name), TyKind::Int64);
                self.emit(MirStmt::Assign(
                    tag_local,
                    MirRValue::Use(MirOperand::Local(tag)),
                ));
                self.emit(MirStmt::Assign(local, MirRValue::Use(MirOperand::Local(raw))));
                self.tagged_locals.insert(local, tag_local);
                self.named_locals.insert(var_name.clone(), local);
            } else if *payload_ty == TyKind::Any {
                let raw = self.emit_mem_load_i64(scrut_op.clone(), byte_off, 0);
                let tag = self.emit_mem_load_i64(scrut_op.clone(), byte_off + 8, 0);
                let ret_dummy = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    ret_dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![MirOperand::Local(tag), MirOperand::Local(raw)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
                let local = self.new_local(var_name.clone(), TyKind::Any);
                let tag_local = self.new_local(format!("{}_tag", var_name), TyKind::Int64);
                if !self.loop_stack.is_empty() {
                    let rel_dummy = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        rel_dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_release".to_string(),
                            args: vec![
                                MirOperand::Local(tag_local),
                                MirOperand::Local(local),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
                self.emit(MirStmt::Assign(
                    tag_local,
                    MirRValue::Use(MirOperand::Local(tag)),
                ));
                self.emit(MirStmt::Assign(local, MirRValue::Use(MirOperand::Local(raw))));
                self.tagged_locals.insert(local, tag_local);
                if !self.is_main_fn && !self.is_async_resume {
                    self.owned_any_locals.push((local, tag_local));
                }
                self.named_locals.insert(var_name.clone(), local);
            } else {
                // ARC pointer payload (String, Class, Enum, List(T), Tuple, Dict, Vector, Closure, Nullable(ptr), ...)
                let loaded = self.emit_obj_load_ptr(
                    payload_ty.clone(),
                    scrut_op.clone(),
                    byte_off,
                    payload_ty.tag(),
                    0,
                );
                let local = self.new_local(var_name.clone(), payload_ty.clone());
                let loaded_op = MirOperand::Local(loaded);
                self.prepare_owned_value(&loaded_op, payload_ty);
                if !self.loop_stack.is_empty() && self.is_arc_pointer_ty(payload_ty) {
                    let rel_dummy = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        rel_dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_release".to_string(),
                            args: vec![
                                MirOperand::ConstInt(payload_ty.tag()),
                                MirOperand::Local(local),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
                self.emit(MirStmt::Assign(local, MirRValue::Use(loaded_op.clone())));
                self.zero_moved_temp_in_loop(&loaded_op);
                self.named_locals.insert(var_name.clone(), local);
            }
        }
    }

    fn lower_match_stmt(
        &mut self,
        scrutinee: &HirExpr,
        scrutinee_ty: &TyKind,
        arms: &[HirMatchStmtArm],
    ) {
        let scrut_op = self.lower_expr(scrutinee);
        let keep_scrut = match scrut_op {
            MirOperand::Local(id) => Some(id),
            _ => None,
        };
        self.flush_ephemeral_arc_temps(keep_scrut);

        if arms.is_empty() {
            return;
        }

        let merge_block = self.new_block();
        let preloaded_disc = if scrutinee_ty.is_enum() {
            let is_null = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                is_null,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    scrut_op.clone(),
                    MirOperand::ConstInt(0),
                    TyKind::Bool,
                ),
            ));
            let null_blk = self.new_block();
            let nonnull_blk = self.new_block();
            self.set_terminator(
                self.current_block,
                MirTerminator::Branch {
                    cond: MirOperand::Local(is_null),
                    then_block: null_blk,
                    else_block: nonnull_blk,
                },
            );
            self.current_block = null_blk;
            let err_dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                err_dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_null_obj_error".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Void,
                },
            ));
            self.set_terminator(null_blk, MirTerminator::Goto(merge_block));
            self.current_block = nonnull_blk;
            Some(self.emit_mem_load_i64(
                scrut_op.clone(),
                crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64,
                0,
            ))
        } else {
            None
        };

        let saved_locals = self.named_locals.clone();

        for (idx, arm) in arms.iter().enumerate() {
            let is_last = idx + 1 == arms.len();
            if is_last {
                self.named_locals = saved_locals.clone();
                self.emit_bind_enum_variant_payloads(&scrut_op, &arm.pattern);
                self.lower_stmts(&arm.body);
                self.named_locals = saved_locals.clone();
                if !self.block_terminated(self.current_block) {
                    self.set_terminator(self.current_block, MirTerminator::Goto(merge_block));
                }
            } else {
                let arm_block = self.new_block();
                let next_block = self.new_block();
                self.emit_match_pattern_branch(
                    &scrut_op,
                    scrutinee_ty,
                    preloaded_disc,
                    &arm.pattern,
                    arm_block,
                    next_block,
                );
                self.current_block = arm_block;
                self.named_locals = saved_locals.clone();
                self.emit_bind_enum_variant_payloads(&scrut_op, &arm.pattern);
                self.lower_stmts(&arm.body);
                self.named_locals = saved_locals.clone();
                if !self.block_terminated(self.current_block) {
                    self.set_terminator(self.current_block, MirTerminator::Goto(merge_block));
                }
                self.current_block = next_block;
            }
        }

        self.named_locals = saved_locals;
        self.current_block = merge_block;
    }

    fn lower_match_expr(
        &mut self,
        scrutinee: &HirExpr,
        scrutinee_ty: &TyKind,
        arms: &[HirMatchExprArm],
        result_ty: &TyKind,
    ) -> MirOperand {
        let scrut_op = self.lower_expr(scrutinee);
        let keep_scrut = match scrut_op {
            MirOperand::Local(id) => Some(id),
            _ => None,
        };
        self.flush_ephemeral_arc_temps(keep_scrut);

        // Allocate result local matching result_ty's physical ABI.
        let res_struct_layout = self.value_struct_layout(result_ty);
        let res_local = if let Some(ref s_layout) = res_struct_layout {
            self.emit_struct_stack_alloc(s_layout)
        } else if self.is_arc_pointer_ty(result_ty) {
            self.new_arc_temp(result_ty.clone())
        } else {
            self.new_temp(result_ty.clone())
        };
        let res_tag_local = if is_scalar_nullable(result_ty) || *result_ty == TyKind::Any {
            let tl = self.new_temp(TyKind::Int64);
            self.tagged_locals.insert(res_local, tl);
            if *result_ty == TyKind::Any && !self.is_main_fn && !self.is_async_resume {
                self.owned_any_locals.push((res_local, tl));
            }
            Some(tl)
        } else {
            None
        };

        if arms.is_empty() {
            return MirOperand::Local(res_local);
        }

        let merge_block = self.new_block();
        let preloaded_disc = if scrutinee_ty.is_enum() {
            let is_null = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                is_null,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    scrut_op.clone(),
                    MirOperand::ConstInt(0),
                    TyKind::Bool,
                ),
            ));
            let null_blk = self.new_block();
            let nonnull_blk = self.new_block();
            self.set_terminator(
                self.current_block,
                MirTerminator::Branch {
                    cond: MirOperand::Local(is_null),
                    then_block: null_blk,
                    else_block: nonnull_blk,
                },
            );
            self.current_block = null_blk;
            if res_struct_layout.is_none() {
                if let Some(tl) = res_tag_local {
                    self.emit(MirStmt::Assign(
                        tl,
                        MirRValue::Use(MirOperand::ConstInt(crate::runtime::TAG_NONE)),
                    ));
                    self.emit(MirStmt::Assign(
                        res_local,
                        MirRValue::Use(MirOperand::ConstInt(0)),
                    ));
                } else if *result_ty == TyKind::Float64 {
                    self.emit(MirStmt::Assign(
                        res_local,
                        MirRValue::Use(MirOperand::ConstFloat(0.0)),
                    ));
                } else if *result_ty == TyKind::Bool {
                    self.emit(MirStmt::Assign(
                        res_local,
                        MirRValue::Use(MirOperand::ConstBool(false)),
                    ));
                } else {
                    self.emit(MirStmt::Assign(
                        res_local,
                        MirRValue::Use(MirOperand::ConstInt(0)),
                    ));
                }
            }
            let err_dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                err_dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_null_obj_error".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Void,
                },
            ));
            self.set_terminator(null_blk, MirTerminator::Goto(merge_block));
            self.current_block = nonnull_blk;
            Some(self.emit_mem_load_i64(
                scrut_op.clone(),
                crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64,
                0,
            ))
        } else {
            None
        };

        let saved_locals = self.named_locals.clone();

        for (idx, arm) in arms.iter().enumerate() {
            let is_last = idx + 1 == arms.len();
            let arm_block = if is_last {
                self.current_block
            } else {
                let ab = self.new_block();
                let nb = self.new_block();
                self.emit_match_pattern_branch(
                    &scrut_op,
                    scrutinee_ty,
                    preloaded_disc,
                    &arm.pattern,
                    ab,
                    nb,
                );
                self.current_block = ab;
                nb
            };

            self.named_locals = saved_locals.clone();
            self.emit_bind_enum_variant_payloads(&scrut_op, &arm.pattern);
            let raw_val = self.lower_expr(&arm.body);
            if let Some(ref s_layout) = res_struct_layout {
                self.assign_into_value_struct_slot(
                    MirOperand::Local(res_local),
                    raw_val,
                    &arm.body.ty(),
                    s_layout,
                );
            } else if is_scalar_nullable(result_ty) {
                let (v, t) = self.coerce_scalar_nullable_value(raw_val, &arm.body, result_ty);
                if let Some(tl) = res_tag_local {
                    self.emit(MirStmt::Assign(tl, MirRValue::Use(t)));
                }
                self.emit(MirStmt::Assign(res_local, MirRValue::Use(v)));
            } else if *result_ty == TyKind::Any {
                let (v, t) = self.acquire_owned_any_value(raw_val, &arm.body);
                if let Some(tl) = res_tag_local {
                    if !self.loop_stack.is_empty() {
                        let rel_dummy = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            rel_dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".to_string(),
                                args: vec![
                                    MirOperand::Local(tl),
                                    MirOperand::Local(res_local),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    }
                    self.emit(MirStmt::Assign(tl, MirRValue::Use(t)));
                }
                self.emit(MirStmt::Assign(res_local, MirRValue::Use(v)));
            } else {
                let arm_ty = arm.body.ty();
                let val = if let Some(s_layout) = self.value_struct_layout(&arm_ty) {
                    let box_local =
                        self.emit_struct_box_owned(raw_val, &s_layout, result_ty.clone());
                    MirOperand::Local(box_local)
                } else if *result_ty == TyKind::Float64
                    && (self.operand_ty(&raw_val) != TyKind::Float64
                        || self.dynamic_tag_for_operand(&raw_val).is_some())
                {
                    self.ensure_float64(raw_val, &arm.body)
                } else if matches!(result_ty.non_null(), TyKind::List(_)) {
                    self.coerce_list_representation(raw_val, &arm_ty, result_ty)
                } else {
                    raw_val
                };
                self.prepare_owned_value(&val, result_ty);
                self.emit(MirStmt::Assign(res_local, MirRValue::Use(val.clone())));
                self.zero_moved_temp_in_loop(&val);
            }
            self.flush_ephemeral_arc_temps(Some(res_local));
            self.named_locals = saved_locals.clone();
            if !self.block_terminated(self.current_block) {
                self.set_terminator(self.current_block, MirTerminator::Goto(merge_block));
            }
            if !is_last {
                self.current_block = arm_block;
            }
        }

        self.named_locals = saved_locals;
        self.current_block = merge_block;
        MirOperand::Local(res_local)
    }

    fn lower_while(&mut self, cond: &HirExpr, body: &[HirStmt]) {
        let cond_block = self.new_block();
        let body_block = self.new_block();
        let exit_block = self.new_block();

        self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));

        self.current_block = cond_block;
        let cond_val = self.lower_expr(cond);
        self.flush_ephemeral_arc_temps(None);
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: cond_val,
                then_block: body_block,
                else_block: exit_block,
            },
        );

        self.current_block = body_block;
        self.loop_stack.push((cond_block, exit_block));
        self.lower_scoped_stmts(body);
        self.loop_stack.pop();
        if !self.block_terminated(self.current_block) {
            self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));
        }

        self.current_block = exit_block;
    }

    fn lower_for(
        &mut self,
        var: &str,
        var_ty: TyKind,
        iterable: &HirExpr,
        iter_ty: TyKind,
        body: &[HirStmt],
    ) {
        // Lower iterable to get an iterator
        let iter_val = self.lower_expr(iterable);
        let saved_locals = self.named_locals.clone();

        // If iterable is a list, wrap it in an iterator
        let iter_local = self.new_local("__iter".to_string(), TyKind::Iterator);
        self.named_locals.insert("__iter".to_string(), iter_local);

        if !self.loop_stack.is_empty() {
            let rel_dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                rel_dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_release".to_string(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_ITERATOR),
                        MirOperand::Local(iter_local),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
        }

        if iter_ty.is_list() {
            self.prepare_owned_value(&iter_val, &iter_ty);
            self.emit(MirStmt::Assign(
                iter_local,
                MirRValue::RuntimeCall {
                    func: "talqor_iter_from_list".to_string(),
                    args: vec![iter_val.clone()],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
            self.zero_moved_temp_in_loop(&iter_val);
        } else {
            self.prepare_owned_value(&iter_val, &TyKind::Iterator);
            self.emit(MirStmt::Assign(iter_local, MirRValue::Use(iter_val.clone())));
            self.zero_moved_temp_in_loop(&iter_val);
        }
        self.flush_ephemeral_arc_temps(None);

        let val_struct_layout = self.value_struct_layout(&var_ty);
        let use_dynamic_tag = val_struct_layout.is_none()
            && (var_ty == TyKind::Any || !iter_ty.is_list() || is_scalar_nullable(&var_ty));
        let local_ty = if var_ty == TyKind::Float64
            || var_ty.is_pointer()
            || (iter_ty.is_list() && var_ty == TyKind::Bool)
            || var_ty == TyKind::Any
            || is_scalar_nullable(&var_ty)
        {
            var_ty.clone()
        } else {
            TyKind::Int64
        };
        let var_local = self.new_local(var.to_string(), local_ty);
        self.named_locals.insert(var.to_string(), var_local);

        let tag_local = if use_dynamic_tag {
            let tl = self.new_local(format!("{}_tag", var), TyKind::Int64);
            self.tagged_locals.insert(var_local, tl);
            Some(tl)
        } else {
            None
        };

        if let Some(ref s_layout) = val_struct_layout {
            let slot_id = self.alloc_struct_slot_id();
            self.emit_struct_stack_alloc_into(var_local, slot_id, s_layout);
        } else if self.is_arc_pointer_ty(&var_ty) {
            if !self.loop_stack.is_empty() {
                let rel_dummy = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    rel_dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_release".to_string(),
                        args: vec![
                            MirOperand::ConstInt(var_ty.tag()),
                            MirOperand::Local(var_local),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
            self.emit(MirStmt::Assign(
                var_local,
                MirRValue::Use(MirOperand::ConstInt(0)),
            ));
        }

        let cond_block = self.new_block();
        let body_block = self.new_block();
        let exit_block = self.new_block();

        self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));

        // Condition: iter_has_next
        self.current_block = cond_block;
        let has_next = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            has_next,
            MirRValue::RuntimeCall {
                func: "talqor_iter_has_next".to_string(),
                args: vec![MirOperand::Local(iter_local)],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(has_next),
                then_block: body_block,
                else_block: exit_block,
            },
        );

        // Body: advance iterator according to static element type
        self.current_block = body_block;
        if let Some(ref s_layout) = val_struct_layout {
            let box_tmp = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                box_tmp,
                MirRValue::RuntimeCall {
                    func: "talqor_iter_next_data".to_string(),
                    args: vec![MirOperand::Local(iter_local)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
            self.emit_struct_unbox(
                MirOperand::Local(var_local),
                MirOperand::Local(box_tmp),
                s_layout.type_id,
            );
            self.emit_release_temp_box(box_tmp);
        } else if let Some(tl) = tag_local {
            self.emit(MirStmt::Assign(
                tl,
                MirRValue::RuntimeCall {
                    func: "talqor_iter_next_tag".to_string(),
                    args: vec![MirOperand::Local(iter_local)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
            if is_scalar_nullable(&var_ty) {
                let raw = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    raw,
                    MirRValue::RuntimeCall {
                        func: "talqor_iter_next_data".to_string(),
                        args: vec![MirOperand::Local(iter_local)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                let norm = self.normalize_scalar_nullable_from_tag(raw, tl, &var_ty);
                self.emit(MirStmt::Assign(
                    var_local,
                    MirRValue::Use(MirOperand::Local(norm)),
                ));
                self.tagged_locals.insert(var_local, tl);
            } else {
                self.emit(MirStmt::Assign(
                    var_local,
                    MirRValue::RuntimeCall {
                        func: "talqor_iter_next_data".to_string(),
                        args: vec![MirOperand::Local(iter_local)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
            }
        } else if var_ty == TyKind::Float64 {
            let raw = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                raw,
                MirRValue::RuntimeCall {
                    func: "talqor_iter_next_data".to_string(),
                    args: vec![MirOperand::Local(iter_local)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
            self.emit(MirStmt::Assign(
                var_local,
                MirRValue::RuntimeCall {
                    func: "talqor_float_cast".to_string(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                        MirOperand::Local(raw),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Float64,
                },
            ));
        } else if self.is_arc_pointer_ty(&var_ty) {
            let rel_dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                rel_dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_release".to_string(),
                    args: vec![
                        MirOperand::ConstInt(var_ty.tag()),
                        MirOperand::Local(var_local),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
            self.emit(MirStmt::Assign(
                var_local,
                MirRValue::RuntimeCall {
                    func: "talqor_iter_next_data".to_string(),
                    args: vec![MirOperand::Local(iter_local)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
        } else if var_ty == TyKind::Bool {
            let raw = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                raw,
                MirRValue::RuntimeCall {
                    func: "talqor_iter_next_data".to_string(),
                    args: vec![MirOperand::Local(iter_local)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
            self.emit(MirStmt::Assign(
                var_local,
                MirRValue::BinaryOp(
                    BinaryOp::Ne,
                    MirOperand::Local(raw),
                    MirOperand::ConstInt(0),
                    TyKind::Bool,
                ),
            ));
        } else {
            self.emit(MirStmt::Assign(
                var_local,
                MirRValue::RuntimeCall {
                    func: "talqor_iter_next_data".to_string(),
                    args: vec![MirOperand::Local(iter_local)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
        }

        self.loop_stack.push((cond_block, exit_block));
        self.lower_stmts(body);
        self.loop_stack.pop();
        if !self.block_terminated(self.current_block) {
            self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));
        }

        self.named_locals = saved_locals;
        self.current_block = exit_block;
        if self.is_arc_pointer_ty(&var_ty) {
            let rel_dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                rel_dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_release".to_string(),
                    args: vec![
                        MirOperand::ConstInt(var_ty.tag()),
                        MirOperand::Local(var_local),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
            self.emit(MirStmt::Assign(
                var_local,
                MirRValue::Use(MirOperand::ConstInt(0)),
            ));
        }
    }

    fn lower_for_range(
        &mut self,
        var: &str,
        var_ty: TyKind,
        start: &HirExpr,
        stop: &HirExpr,
        step: &HirExpr,
        body: &[HirStmt],
    ) {
        if start.ty() != TyKind::Int64 || stop.ty() != TyKind::Int64 || step.ty() != TyKind::Int64 {
            let iterable = HirExpr::RangeCall {
                start: Box::new(start.clone()),
                stop: Box::new(stop.clone()),
                step: Box::new(step.clone()),
            };
            self.lower_for(var, var_ty, &iterable, TyKind::Iterator, body);
            return;
        }

        let start_val = self.lower_expr(start);
        let stop_val = self.lower_expr(stop);
        // Integer literals (including a negated literal) have no evaluation
        // side effects, so their direction can be selected while building the
        // CFG.  Keeping the step as a constant operand also makes the counted
        // loop directly visible to structural induction analysis at O0.
        let constant_step = hir_const_int(step).filter(|step| *step != 0);
        let step_val = constant_step
            .map(MirOperand::ConstInt)
            .unwrap_or_else(|| self.lower_expr(step));

        let saved_locals = self.named_locals.clone();
        let index_local = self.new_local(format!("{}_index", var), TyKind::Int64);
        let stop_local = self.new_local(format!("{}_stop", var), TyKind::Int64);
        let var_local = self.new_local(var.to_string(), TyKind::Int64);
        self.named_locals.insert(var.to_string(), var_local);

        self.emit(MirStmt::Assign(index_local, MirRValue::Use(start_val)));
        self.emit(MirStmt::Assign(stop_local, MirRValue::Use(stop_val)));
        self.flush_ephemeral_arc_temps(None);

        if let Some(step) = constant_step {
            self.lower_constant_step_range(index_local, stop_local, var_local, step, body);
            self.named_locals = saved_locals;
            return;
        }

        let step_local = self.new_local(format!("{}_step", var), TyKind::Int64);
        self.emit(MirStmt::Assign(step_local, MirRValue::Use(step_val)));

        let direction_block = self.new_block();
        let reverse_check_block = self.new_block();
        let forward_cond_block = self.new_block();
        let reverse_cond_block = self.new_block();
        let body_block = self.new_block();
        let latch_block = self.new_block();
        let exit_block = self.new_block();

        self.set_terminator(self.current_block, MirTerminator::Goto(direction_block));

        self.current_block = direction_block;
        let step_positive = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            step_positive,
            MirRValue::BinaryOp(
                BinaryOp::Gt,
                MirOperand::Local(step_local),
                MirOperand::ConstInt(0),
                TyKind::Bool,
            ),
        ));
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(step_positive),
                then_block: forward_cond_block,
                else_block: reverse_check_block,
            },
        );

        self.current_block = reverse_check_block;
        let step_negative = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            step_negative,
            MirRValue::BinaryOp(
                BinaryOp::Lt,
                MirOperand::Local(step_local),
                MirOperand::ConstInt(0),
                TyKind::Bool,
            ),
        ));
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(step_negative),
                then_block: reverse_cond_block,
                else_block: exit_block,
            },
        );

        self.current_block = forward_cond_block;
        let forward_cond = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            forward_cond,
            MirRValue::BinaryOp(
                BinaryOp::Lt,
                MirOperand::Local(index_local),
                MirOperand::Local(stop_local),
                TyKind::Bool,
            ),
        ));
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(forward_cond),
                then_block: body_block,
                else_block: exit_block,
            },
        );

        self.current_block = reverse_cond_block;
        let reverse_cond = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            reverse_cond,
            MirRValue::BinaryOp(
                BinaryOp::Gt,
                MirOperand::Local(index_local),
                MirOperand::Local(stop_local),
                TyKind::Bool,
            ),
        ));
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(reverse_cond),
                then_block: body_block,
                else_block: exit_block,
            },
        );

        self.current_block = body_block;
        self.emit(MirStmt::Assign(
            var_local,
            MirRValue::Use(MirOperand::Local(index_local)),
        ));
        self.loop_stack.push((latch_block, exit_block));
        self.lower_stmts(body);
        self.loop_stack.pop();
        if !self.block_terminated(self.current_block) {
            self.set_terminator(self.current_block, MirTerminator::Goto(latch_block));
        }

        self.current_block = latch_block;
        let next_index = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            next_index,
            MirRValue::BinaryOp(
                BinaryOp::Add,
                MirOperand::Local(index_local),
                MirOperand::Local(step_local),
                TyKind::Int64,
            ),
        ));
        self.emit(MirStmt::Assign(
            index_local,
            MirRValue::Use(MirOperand::Local(next_index)),
        ));
        self.set_terminator(self.current_block, MirTerminator::Goto(direction_block));

        self.named_locals = saved_locals;
        self.current_block = exit_block;
    }

    /// Lower a range whose non-zero step direction is known without routing
    /// each iteration through the generic positive/negative direction split.
    fn lower_constant_step_range(
        &mut self,
        index_local: LocalId,
        stop_local: LocalId,
        var_local: LocalId,
        step: i64,
        body: &[HirStmt],
    ) {
        debug_assert_ne!(step, 0);

        let cond_block = self.new_block();
        let body_block = self.new_block();
        let latch_block = self.new_block();
        let exit_block = self.new_block();

        self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));

        self.current_block = cond_block;
        let cond = self.new_temp(TyKind::Bool);
        let compare = if step > 0 { BinaryOp::Lt } else { BinaryOp::Gt };
        self.emit(MirStmt::Assign(
            cond,
            MirRValue::BinaryOp(
                compare,
                MirOperand::Local(index_local),
                MirOperand::Local(stop_local),
                TyKind::Bool,
            ),
        ));
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(cond),
                then_block: body_block,
                else_block: exit_block,
            },
        );

        self.current_block = body_block;
        self.emit(MirStmt::Assign(
            var_local,
            MirRValue::Use(MirOperand::Local(index_local)),
        ));
        self.loop_stack.push((latch_block, exit_block));
        self.lower_stmts(body);
        self.loop_stack.pop();
        if !self.block_terminated(self.current_block) {
            self.set_terminator(self.current_block, MirTerminator::Goto(latch_block));
        }

        self.current_block = latch_block;
        let next_index = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            next_index,
            MirRValue::BinaryOp(
                BinaryOp::Add,
                MirOperand::Local(index_local),
                MirOperand::ConstInt(step),
                TyKind::Int64,
            ),
        ));
        self.emit(MirStmt::Assign(
            index_local,
            MirRValue::Use(MirOperand::Local(next_index)),
        ));
        self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));

        self.current_block = exit_block;
    }

    fn lower_print(&mut self, args: &[HirExpr]) {
        let tmp = self.new_temp(TyKind::Int64);
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_write_space".to_string(),
                        args: vec![],
                        arg_types: vec![],
                        ret_ty: TyKind::Void,
                    },
                ));
            }

            // Special case: IndexGet on untyped/scalar-nullable list, tuple, or dict returns tagged data — use write_tagged
            if let HirExpr::IndexGet {
                object,
                index,
                obj_ty,
                ..
            } = arg
            {
                let use_tagged_print = match obj_ty {
                    TyKind::List(elem) => **elem == TyKind::Any || is_scalar_nullable(elem),
                    TyKind::Tuple | TyKind::Dict => true,
                    _ => false,
                };
                if use_tagged_print {
                    let obj = self.lower_expr(object);
                    let raw_idx = self.lower_expr(index);
                    let idx = if *obj_ty == TyKind::Dict {
                        self.ensure_string_expr(raw_idx, index)
                    } else {
                        raw_idx
                    };
                    let (get_tag_fn, get_data_fn) = match obj_ty {
                        TyKind::List(_) => ("talqor_list_get_tag", "talqor_list_get_data"),
                        TyKind::Tuple => ("talqor_tuple_get_tag", "talqor_tuple_get_data"),
                        TyKind::Dict => ("talqor_dict_get_tag", "talqor_dict_get_data"),
                        _ => unreachable!(),
                    };
                    let tag_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        tag_tmp,
                        MirRValue::RuntimeCall {
                            func: get_tag_fn.to_string(),
                            args: vec![obj.clone(), idx.clone()],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let data_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        data_tmp,
                        MirRValue::RuntimeCall {
                            func: get_data_fn.to_string(),
                            args: vec![obj, idx],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_write_tagged".to_string(),
                            args: vec![MirOperand::Local(tag_tmp), MirOperand::Local(data_tmp)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    continue;
                }
            }

            let val = self.lower_expr(arg);
            if let Some(tag_local) = self.dynamic_tag_for_operand(&val) {
                let packed = if self.operand_ty(&val) == TyKind::Float64 {
                    self.pack_float64_to_i64_bits(val)
                } else if self.operand_ty(&val) == TyKind::Bool {
                    self.ensure_i64_from_bool(val)
                } else {
                    val
                };
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_write_tagged".to_string(),
                        args: vec![MirOperand::Local(tag_local), packed],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
                continue;
            }
            let arg_ty = arg.ty();
            if let Some(s_layout) = self.value_struct_layout(&arg_ty) {
                let box_tmp = self.emit_struct_box_temp(val, s_layout.type_id);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_write_obj".to_string(),
                        args: vec![MirOperand::Local(box_tmp)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
                self.emit_release_temp_box(box_tmp);
                continue;
            }
            if arg_ty == TyKind::None {
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_write_tagged".to_string(),
                        args: vec![
                            MirOperand::ConstInt(crate::runtime::TAG_NONE),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
                continue;
            }
            let write_func = match arg_ty.non_null() {
                TyKind::Int64 => "talqor_write_int",
                TyKind::Float64 if !arg_ty.is_nullable() => "talqor_write_float",
                TyKind::Bool => "talqor_write_bool",
                TyKind::String => "talqor_write_str",
                TyKind::List(_) => "talqor_write_list",
                TyKind::Tuple => "talqor_write_tuple",
                TyKind::Dict => "talqor_write_dict",
                TyKind::Vector => "talqor_write_vec",
                TyKind::Tensor => "talqor_write_tensor",
                TyKind::Object | TyKind::Class(_) | TyKind::Enum(_) => "talqor_write_obj",
                _ => "talqor_write_int",
            };
            let at = match &arg_ty {
                TyKind::Float64 => TyKind::Float64,
                _ => TyKind::Int64,
            };
            self.emit(MirStmt::Assign(
                tmp,
                MirRValue::RuntimeCall {
                    func: write_func.to_string(),
                    args: vec![val],
                    arg_types: vec![at],
                    ret_ty: TyKind::Void,
                },
            ));
        }
        self.emit(MirStmt::Assign(
            tmp,
            MirRValue::RuntimeCall {
                func: "talqor_write_newline".to_string(),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Void,
            },
        ));
    }

    fn lower_try(
        &mut self,
        body: &[HirStmt],
        except_var: &Option<String>,
        except_body: &[HirStmt],
        finally_body: &[HirStmt],
    ) {
        let except_block = self.new_block();
        let finally_block = self.new_block();
        let merge_block = self.new_block();

        // Clear any pending exception
        let tmp = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            tmp,
            MirRValue::RuntimeCall {
                func: "talqor_clear_exception".to_string(),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Void,
            },
        ));

        // Set exception handler for try body
        let old_in_try = self.in_try;
        let old_except = self.except_block;
        self.in_try = true;
        self.try_depth += 1;
        self.except_block = Some(except_block);

        // Lower each statement in the try body, checking for exceptions after each
        let saved_try_locals = self.named_locals.clone();
        for stmt in body {
            if self.block_terminated(self.current_block) {
                break;
            }
            self.lower_stmt(stmt);
            if matches!(stmt, HirStmt::Return(_)) {
                self.pending_ephemeral_arc_temps.clear();
            } else {
                self.flush_ephemeral_arc_temps(None);
            }
            // After each statement, check if an exception was raised
            if !self.block_terminated(self.current_block) {
                let has_exc = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    has_exc,
                    MirRValue::RuntimeCall {
                        func: "talqor_has_exception".to_string(),
                        args: vec![],
                        arg_types: vec![],
                        ret_ty: TyKind::Int64,
                    },
                ));
                let next_block = self.new_block();
                self.set_terminator(
                    self.current_block,
                    MirTerminator::Branch {
                        cond: MirOperand::Local(has_exc),
                        then_block: except_block,
                        else_block: next_block,
                    },
                );
                self.current_block = next_block;
            }
        }
        self.named_locals = saved_try_locals;

        self.try_depth -= 1;
        self.in_try = old_in_try;
        self.except_block = old_except;

        // Normal flow: no exception, go to finally
        if !self.block_terminated(self.current_block) {
            self.set_terminator(self.current_block, MirTerminator::Goto(finally_block));
        }

        // Except block
        self.current_block = except_block;
        let saved_except_locals = self.named_locals.clone();
        if let Some(var_name) = except_var {
            let exc_local = self.new_local(var_name.clone(), TyKind::String);
            self.named_locals.insert(var_name.clone(), exc_local);
            if !self.loop_stack.is_empty() {
                let rel_dummy = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    rel_dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_release".to_string(),
                        args: vec![
                            MirOperand::ConstInt(crate::runtime::TAG_STRING),
                            MirOperand::Local(exc_local),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
            self.emit(MirStmt::Assign(
                exc_local,
                MirRValue::RuntimeCall {
                    func: "talqor_get_exception".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Int64,
                },
            ));
        }
        // Clear exception after catching
        self.emit(MirStmt::Assign(
            tmp,
            MirRValue::RuntimeCall {
                func: "talqor_clear_exception".to_string(),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Void,
            },
        ));
        self.lower_stmts(except_body);
        self.named_locals = saved_except_locals;
        if !self.block_terminated(self.current_block) {
            self.set_terminator(self.current_block, MirTerminator::Goto(finally_block));
        }

        // Finally block
        self.current_block = finally_block;
        self.lower_scoped_stmts(finally_body);
        if !self.block_terminated(self.current_block) {
            self.set_terminator(self.current_block, MirTerminator::Goto(merge_block));
        }

        self.current_block = merge_block;
    }

    fn lower_raise(&mut self, expr: &HirExpr) {
        let val = self.lower_expr(expr);
        let tmp = self.new_temp(TyKind::Int64);
        // If the expression is a string literal, it's already a heap string from lower_expr
        self.emit(MirStmt::Assign(
            tmp,
            MirRValue::RuntimeCall {
                func: "talqor_raise".to_string(),
                args: vec![val],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
        self.flush_ephemeral_arc_temps(None);
        self.emit_post_raise_terminator();
    }

    fn emit_raise_void_runtime_error(&mut self, func_name: &str) {
        let tmp = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            tmp,
            MirRValue::RuntimeCall {
                func: func_name.to_string(),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Void,
            },
        ));
        self.flush_ephemeral_arc_temps(None);
        self.emit_post_raise_terminator();
    }

    fn emit_post_raise_terminator(&mut self) {
        // After raise, check if we're in a try block
        if let (true, Some(except_block)) = (self.in_try, self.except_block) {
            self.set_terminator(self.current_block, MirTerminator::Goto(except_block));
        } else if self.current_return_ty == TyKind::Void || self.sret_local.is_some() {
            self.emit_owned_any_exit_cleanup(None);
            self.emit_weak_locals_exit_cleanup();
            self.set_terminator(self.current_block, MirTerminator::ReturnVoid);
        } else {
            // Outside try: return from function with default value matching exact return type
            if self.current_return_ty == TyKind::Any && !self.box_struct_return {
                let tag_dummy = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    tag_dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_set_any_ret_tag".to_string(),
                        args: vec![MirOperand::ConstInt(crate::runtime::TAG_NONE)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
            let default_val = if self.box_struct_return {
                MirOperand::Local(self.new_temp(TyKind::Object))
            } else if let Some((sentinel, _)) =
                scalar_nullable_none_sentinel(&self.current_return_ty)
            {
                MirOperand::ConstInt(sentinel)
            } else {
                match self.current_return_ty.clone() {
                    TyKind::Int64 => MirOperand::ConstInt(0),
                    TyKind::Float64 => MirOperand::ConstFloat(0.0),
                    TyKind::Bool => MirOperand::ConstBool(false),
                    ret_ty => MirOperand::Local(self.new_temp(ret_ty)),
                }
            };
            self.emit_owned_any_exit_cleanup(None);
            self.emit_weak_locals_exit_cleanup();
            self.set_terminator(self.current_block, MirTerminator::Return(default_val));
        }
    }

    // -- Expression lowering --

    fn lower_expr(&mut self, expr: &HirExpr) -> MirOperand {
        match expr {
            HirExpr::IntLit(v) => MirOperand::ConstInt(*v),
            HirExpr::FloatLit(v) => MirOperand::ConstFloat(*v),
            HirExpr::BoolLit(v) => MirOperand::ConstBool(*v),
            HirExpr::NoneLit => MirOperand::ConstInt(0),
            HirExpr::StringLit(s) => {
                let tmp = self.new_arc_temp(TyKind::String);
                self.emit(MirStmt::Assign(tmp, MirRValue::StringLit(s.clone())));
                MirOperand::Local(tmp)
            }
            HirExpr::Var { name, ty } => {
                if let Some(&local) = self.named_locals.get(name) {
                    if self.weak_local_set.contains(&local) {
                        let load_ty = if self.is_arc_pointer_ty(ty) {
                            ty.clone()
                        } else {
                            self.weak_local_value_tys
                                .get(&local)
                                .cloned()
                                .unwrap_or(TyKind::Object)
                        };
                        let dst = self.new_arc_temp(load_ty.clone());
                        self.pending_ephemeral_arc_temps.push(dst);
                        self.emit(MirStmt::Assign(
                            dst,
                            MirRValue::RuntimeCall {
                                func: "talqor_weak_load".to_string(),
                                args: vec![MirOperand::Local(local)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: load_ty,
                            },
                        ));
                        if *ty == TyKind::Bool {
                            let btmp = self.new_temp(TyKind::Bool);
                            self.emit(MirStmt::Assign(
                                btmp,
                                MirRValue::BinaryOp(
                                    BinaryOp::Ne,
                                    MirOperand::Local(dst),
                                    MirOperand::ConstInt(0),
                                    TyKind::Bool,
                                ),
                            ));
                            return MirOperand::Local(btmp);
                        }
                        return MirOperand::Local(dst);
                    }
                    let local_op = MirOperand::Local(local);
                    let stored_ty = self.locals[local as usize].ty.clone();
                    if let Some(s_layout) = self.value_struct_layout(ty) {
                        if self.is_value_struct_ty(&stored_ty) {
                            local_op
                        } else {
                            // Flow-narrowed non-null nullable struct (`S?` / `Any` / `Object` -> `S`).
                            let dst_slot = self.emit_struct_stack_alloc(&s_layout);
                            self.emit_struct_unbox(
                                MirOperand::Local(dst_slot),
                                local_op,
                                s_layout.type_id,
                            );
                            MirOperand::Local(dst_slot)
                        }
                    } else if *ty == TyKind::Float64 && stored_ty != TyKind::Float64 {
                        self.ensure_float64(local_op, expr)
                    } else if *ty == TyKind::Bool && stored_ty != TyKind::Bool {
                        let btmp = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            btmp,
                            MirRValue::BinaryOp(
                                BinaryOp::Ne,
                                local_op,
                                MirOperand::ConstInt(0),
                                TyKind::Bool,
                            ),
                        ));
                        MirOperand::Local(btmp)
                    } else if *ty == TyKind::Int64 && is_scalar_nullable(&stored_ty) {
                        let itmp = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(itmp, MirRValue::Use(local_op)));
                        MirOperand::Local(itmp)
                    } else {
                        local_op
                    }
                } else {
                    MirOperand::ConstInt(0)
                }
            }
            HirExpr::SelfExpr(_) => {
                if let Some(&local) = self.named_locals.get("self") {
                    MirOperand::Local(local)
                } else {
                    MirOperand::ConstInt(0)
                }
            }
            HirExpr::Binary {
                op,
                left,
                right,
                ty,
            } => {
                // String concatenation
                if *ty == TyKind::String && *op == BinaryOp::Add {
                    let l = self.lower_expr(left);
                    let r = self.lower_expr(right);
                    // If either side is not a string, convert first
                    let l = self.ensure_string_expr(l, left);
                    let r = self.ensure_string_expr(r, right);
                    let tmp = self.new_arc_temp(TyKind::String);
                    self.emit(MirStmt::Assign(tmp, MirRValue::StrConcat(l, r)));
                    return MirOperand::Local(tmp);
                }
                let is_eq_family =
                    *op == BinaryOp::Eq || *op == BinaryOp::Ne || *op == BinaryOp::StrictEq;
                let norm_eq_op = if *op == BinaryOp::Ne {
                    BinaryOp::Ne
                } else {
                    BinaryOp::Eq
                };
                // Null equality (`x == none` / `x != none` / `x === none`)
                if is_eq_family && (left.ty() == TyKind::None || right.ty() == TyKind::None) {
                    let l = self.lower_expr(left);
                    let r = self.lower_expr(right);
                    let tmp = self.new_temp(TyKind::Bool);
                    if right.ty() == TyKind::None {
                        if let Some(tag_local) = self.dynamic_tag_for_operand(&l) {
                            self.emit(MirStmt::Assign(
                                tmp,
                                MirRValue::BinaryOp(
                                    norm_eq_op,
                                    MirOperand::Local(tag_local),
                                    MirOperand::ConstInt(crate::runtime::TAG_NONE),
                                    TyKind::Bool,
                                ),
                            ));
                            return MirOperand::Local(tmp);
                        }
                    } else if left.ty() == TyKind::None {
                        if let Some(tag_local) = self.dynamic_tag_for_operand(&r) {
                            self.emit(MirStmt::Assign(
                                tmp,
                                MirRValue::BinaryOp(
                                    norm_eq_op,
                                    MirOperand::ConstInt(crate::runtime::TAG_NONE),
                                    MirOperand::Local(tag_local),
                                    TyKind::Bool,
                                ),
                            ));
                            return MirOperand::Local(tmp);
                        }
                    }
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::BinaryOp(norm_eq_op, l, r, TyKind::Bool),
                    ));
                    return MirOperand::Local(tmp);
                }
                // Value-struct structural equality (`S == S`, `S? == S?`, `S? == S`, `S == any`)
                if is_eq_family {
                    if let Some(res) =
                        self.try_lower_value_struct_equality(left, right, *op == BinaryOp::Ne)
                    {
                        return res;
                    }
                }
                // Reference class / nullable class / Object pointer identity against `TyKind::Any`
                if is_eq_family
                    && ((self.is_ref_class_or_object_ty(&left.ty()) && right.ty() == TyKind::Any)
                        || (left.ty() == TyKind::Any && self.is_ref_class_or_object_ty(&right.ty())))
                {
                    let l_is_obj = self.is_ref_class_or_object_ty(&left.ty());
                    let l = self.lower_expr(left);
                    let r = self.lower_expr(right);
                    let (obj_op, any_op) = if l_is_obj { (l, r) } else { (r, l) };
                    if let Some(tag_local) = self.dynamic_tag_for_operand(&any_op) {
                        let is_obj_tag = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            is_obj_tag,
                            MirRValue::BinaryOp(
                                BinaryOp::Eq,
                                MirOperand::Local(tag_local),
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                TyKind::Bool,
                            ),
                        ));
                        let same_ptr = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            same_ptr,
                            MirRValue::BinaryOp(
                                BinaryOp::Eq,
                                obj_op.clone(),
                                any_op.clone(),
                                TyKind::Bool,
                            ),
                        ));
                        let obj_match = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            obj_match,
                            MirRValue::BinaryOp(
                                BinaryOp::And,
                                MirOperand::Local(is_obj_tag),
                                MirOperand::Local(same_ptr),
                                TyKind::Bool,
                            ),
                        ));
                        let is_none_tag = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            is_none_tag,
                            MirRValue::BinaryOp(
                                BinaryOp::Eq,
                                MirOperand::Local(tag_local),
                                MirOperand::ConstInt(crate::runtime::TAG_NONE),
                                TyKind::Bool,
                            ),
                        ));
                        let obj_is_null = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            obj_is_null,
                            MirRValue::BinaryOp(
                                BinaryOp::Eq,
                                obj_op,
                                MirOperand::ConstInt(0),
                                TyKind::Bool,
                            ),
                        ));
                        let none_match = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            none_match,
                            MirRValue::BinaryOp(
                                BinaryOp::And,
                                MirOperand::Local(is_none_tag),
                                MirOperand::Local(obj_is_null),
                                TyKind::Bool,
                            ),
                        ));
                        let eq_res = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            eq_res,
                            MirRValue::BinaryOp(
                                BinaryOp::Or,
                                MirOperand::Local(obj_match),
                                MirOperand::Local(none_match),
                                TyKind::Bool,
                            ),
                        ));
                        if let MirOperand::Local(aid) = &any_op {
                            if self.temp_locals.contains(aid)
                                && !self.moved_locals.contains(aid)
                                && !self.borrowed_temps.contains(aid)
                                && self.locals[*aid as usize].ty == TyKind::Any
                            {
                                self.moved_locals.insert(*aid);
                                let rel_dummy = self.new_temp(TyKind::Int64);
                                self.emit(MirStmt::Assign(
                                    rel_dummy,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_arc_release".to_string(),
                                        args: vec![
                                            MirOperand::Local(tag_local),
                                            MirOperand::Local(*aid),
                                        ],
                                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                                if !self.loop_stack.is_empty() {
                                    self.emit(MirStmt::Assign(
                                        *aid,
                                        MirRValue::Use(MirOperand::ConstInt(0)),
                                    ));
                                }
                            }
                        }
                        if *op == BinaryOp::Ne {
                            let neg = self.new_temp(TyKind::Bool);
                            self.emit(MirStmt::Assign(
                                neg,
                                MirRValue::UnaryOp(
                                    UnaryOp::Not,
                                    MirOperand::Local(eq_res),
                                    TyKind::Bool,
                                ),
                            ));
                            return MirOperand::Local(neg);
                        }
                        return MirOperand::Local(eq_res);
                    }
                    if matches!(
                        any_op,
                        MirOperand::ConstInt(_)
                            | MirOperand::ConstFloat(_)
                            | MirOperand::ConstBool(_)
                    ) {
                        return MirOperand::ConstBool(*op == BinaryOp::Ne);
                    }
                    let tmp = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::BinaryOp(norm_eq_op, obj_op, any_op, TyKind::Bool),
                    ));
                    return MirOperand::Local(tmp);
                }
                // String equality (including `String` compared with `Any` or `str?`)
                if is_eq_family
                    && (*left.ty().non_null() == TyKind::String
                        || *right.ty().non_null() == TyKind::String)
                {
                    let left_is_opt_str = left.ty() == TyKind::nullable(TyKind::String);
                    let right_is_opt_str = right.ty() == TyKind::nullable(TyKind::String);
                    if (left_is_opt_str || right_is_opt_str)
                        && left.ty() != TyKind::Any
                        && right.ty() != TyKind::Any
                    {
                        let l = self.lower_expr(left);
                        let r = self.lower_expr(right);
                        let eq_op = self.emit_nullable_str_eq(l, r);
                        if *op == BinaryOp::Ne {
                            let neg = self.new_temp(TyKind::Bool);
                            self.emit(MirStmt::Assign(
                                neg,
                                MirRValue::UnaryOp(UnaryOp::Not, eq_op, TyKind::Bool),
                            ));
                            return MirOperand::Local(neg);
                        }
                        return eq_op;
                    }
                    let l = self.lower_expr(left);
                    let r = self.lower_expr(right);
                    let l = self.ensure_string_expr(l, left);
                    let r = self.ensure_string_expr(r, right);
                    let tmp = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_str_eq".to_string(),
                            args: vec![l, r],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    if *op == BinaryOp::Ne {
                        // Negate
                        let neg = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            neg,
                            MirRValue::UnaryOp(UnaryOp::Not, MirOperand::Local(tmp), TyKind::Bool),
                        ));
                        return MirOperand::Local(neg);
                    }
                    return MirOperand::Local(tmp);
                }
                // Scalar-nullable float equality against non-null numeric (`opt_f == 1.5`, `opt_f != 0.0`)
                if is_eq_family
                    && ((left.ty() == TyKind::nullable(TyKind::Float64) && right.ty().is_numeric())
                        || (right.ty() == TyKind::nullable(TyKind::Float64)
                            && left.ty().is_numeric()))
                {
                    let raw_l = self.lower_expr(left);
                    let raw_r = self.lower_expr(right);
                    let lf = if left.ty() == TyKind::nullable(TyKind::Float64) {
                        let ftmp = self.new_temp(TyKind::Float64);
                        self.emit(MirStmt::Assign(
                            ftmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_float_cast".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                                    raw_l,
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Float64,
                            },
                        ));
                        MirOperand::Local(ftmp)
                    } else {
                        self.ensure_float64(raw_l, left)
                    };
                    let rf = if right.ty() == TyKind::nullable(TyKind::Float64) {
                        let ftmp = self.new_temp(TyKind::Float64);
                        self.emit(MirStmt::Assign(
                            ftmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_float_cast".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                                    raw_r,
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Float64,
                            },
                        ));
                        MirOperand::Local(ftmp)
                    } else {
                        self.ensure_float64(raw_r, right)
                    };
                    let tmp = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::BinaryOp(norm_eq_op, lf, rf, TyKind::Bool),
                    ));
                    return MirOperand::Local(tmp);
                }
                // Scalar-nullable bool equality against non-null bool (`opt_b == true`, `opt_b != false`)
                if is_eq_family
                    && ((left.ty() == TyKind::nullable(TyKind::Bool)
                        && right.ty() == TyKind::Bool)
                        || (right.ty() == TyKind::nullable(TyKind::Bool)
                            && left.ty() == TyKind::Bool))
                {
                    let raw_l = self.lower_expr(left);
                    let raw_r = self.lower_expr(right);
                    let li = if self.operand_ty(&raw_l) == TyKind::Bool {
                        self.ensure_i64_from_bool(raw_l)
                    } else {
                        raw_l
                    };
                    let ri = if self.operand_ty(&raw_r) == TyKind::Bool {
                        self.ensure_i64_from_bool(raw_r)
                    } else {
                        raw_r
                    };
                    let tmp = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::BinaryOp(norm_eq_op, li, ri, TyKind::Bool),
                    ));
                    return MirOperand::Local(tmp);
                }
                // Power operator
                if *op == BinaryOp::Pow {
                    let l = self.lower_expr(left);
                    let r = self.lower_expr(right);
                    let tmp = self.new_temp(ty.clone());
                    if *ty == TyKind::Float64 {
                        self.emit(MirStmt::Assign(tmp, MirRValue::PowFloat(l, r)));
                    } else {
                        self.emit(MirStmt::Assign(tmp, MirRValue::PowInt(l, r)));
                    }
                    return MirOperand::Local(tmp);
                }

                // Short-circuit for && / ||
                if *op == BinaryOp::And || *op == BinaryOp::Or {
                    let result = self.new_temp(TyKind::Bool);
                    let l = self.lower_expr(left);
                    self.emit(MirStmt::Assign(result, MirRValue::Use(l)));
                    let rhs_block = self.new_block();
                    let merge_block = self.new_block();
                    if *op == BinaryOp::And {
                        // if l is false, skip rhs
                        self.set_terminator(
                            self.current_block,
                            MirTerminator::Branch {
                                cond: MirOperand::Local(result),
                                then_block: rhs_block,
                                else_block: merge_block,
                            },
                        );
                    } else {
                        // if l is true, skip rhs
                        self.set_terminator(
                            self.current_block,
                            MirTerminator::Branch {
                                cond: MirOperand::Local(result),
                                then_block: merge_block,
                                else_block: rhs_block,
                            },
                        );
                    }
                    self.current_block = rhs_block;
                    let r = self.lower_expr(right);
                    self.emit(MirStmt::Assign(result, MirRValue::Use(r)));
                    self.set_terminator(self.current_block, MirTerminator::Goto(merge_block));
                    self.current_block = merge_block;
                    return MirOperand::Local(result);
                }

                let l = self.lower_expr(left);
                let r = self.lower_expr(right);
                if *op == BinaryOp::StrictEq
                    && self.operand_ty(&l) != self.operand_ty(&r)
                    && left.ty() != TyKind::Any
                    && right.ty() != TyKind::Any
                    && left.ty().non_null() != right.ty().non_null()
                {
                    let l_ty = left.ty();
                    let r_ty = right.ty();
                    self.release_fresh_boxed_any_or_arc_temp(&l, &l_ty);
                    self.release_fresh_boxed_any_or_arc_temp(&r, &r_ty);
                    return MirOperand::ConstBool(false);
                }
                let bin_op = if *op == BinaryOp::StrictEq {
                    BinaryOp::Eq
                } else {
                    *op
                };
                let tmp = self.new_temp(ty.clone());
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::BinaryOp(bin_op, l, r, ty.clone()),
                ));
                MirOperand::Local(tmp)
            }
            HirExpr::Unary { op, operand, ty } => {
                let val = self.lower_expr(operand);
                let tmp = self.new_temp(ty.clone());
                self.emit(MirStmt::Assign(tmp, MirRValue::UnaryOp(*op, val, ty.clone())));
                MirOperand::Local(tmp)
            }
            HirExpr::Call { func, args, ty } => {
                // Special internal calls
                if func == "__print_multi" {
                    // Multi-arg print
                    self.lower_print_from_args(args);
                    return MirOperand::ConstInt(0);
                }
                if func == "__iter_begin" {
                    let tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_iter_begin".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    return MirOperand::Local(tmp);
                }
                if func == "__iter_end" {
                    let tmp = self.new_arc_temp(TyKind::Iterator);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_iter_end".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    return MirOperand::Local(tmp);
                }

                let param_tys = self.func_sigs.get(func).cloned();
                let mut temp_boxes = Vec::new();
                let mut pending_any_tags = Vec::new();
                let mut arg_vals: Vec<MirOperand> = Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    let target_pty = param_tys.as_ref().and_then(|p| p.get(i));
                    let want_any_tag = target_pty == Some(&TyKind::Any) && i < 32;
                    let (coerced, maybe_tag) = self.coerce_call_arg_with_any_tag(
                        a,
                        target_pty,
                        want_any_tag,
                        &mut temp_boxes,
                    );
                    if let Some(tag_op) = maybe_tag {
                        pending_any_tags.push((i as i64, tag_op));
                    }
                    arg_vals.push(coerced);
                }

                if let Some(ret_layout) = self.value_struct_layout(ty) {
                    let sret_tmp = self.emit_struct_stack_alloc(&ret_layout);
                    let mut sret_args = Vec::with_capacity(1 + arg_vals.len());
                    sret_args.push(MirOperand::Local(sret_tmp));
                    sret_args.append(&mut arg_vals);
                    self.emit_set_any_arg_tags(pending_any_tags);
                    let dummy = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::Call {
                            func: func.clone(),
                            args: sret_args,
                            ret_ty: TyKind::Void,
                        },
                    ));
                    for b in temp_boxes {
                        self.emit_release_temp_box(b);
                    }
                    MirOperand::Local(sret_tmp)
                } else if *ty == TyKind::Any {
                    let (tmp, tag_tmp) = self.alloc_owned_any_temp_pair();
                    self.emit_set_any_arg_tags(pending_any_tags);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::Call {
                            func: func.clone(),
                            args: arg_vals,
                            ret_ty: ty.clone(),
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tag_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_take_any_ret_tag".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    for b in temp_boxes {
                        self.emit_release_temp_box(b);
                    }
                    MirOperand::Local(tmp)
                } else {
                    let tmp = self.new_arc_temp(if *ty == TyKind::Void {
                        TyKind::Int64
                    } else {
                        ty.clone()
                    });
                    self.emit_set_any_arg_tags(pending_any_tags);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::Call {
                            func: func.clone(),
                            args: arg_vals,
                            ret_ty: ty.clone(),
                        },
                    ));
                    for b in temp_boxes {
                        self.emit_release_temp_box(b);
                    }
                    self.reconstruct_scalar_nullable_tag(tmp, ty);
                    MirOperand::Local(tmp)
                }
            }
            HirExpr::PrintCall { arg, arg_ty } => {
                if let HirExpr::IndexGet {
                    object,
                    index,
                    obj_ty,
                    ..
                } = arg.as_ref()
                {
                    let use_tagged_print = match obj_ty {
                        TyKind::List(elem) => **elem == TyKind::Any || is_scalar_nullable(elem),
                        TyKind::Tuple | TyKind::Dict => true,
                        _ => false,
                    };
                    if use_tagged_print {
                        let obj = self.lower_expr(object);
                        let raw_idx = self.lower_expr(index);
                        let idx = if *obj_ty == TyKind::Dict {
                            self.ensure_string_expr(raw_idx, index)
                        } else {
                            raw_idx
                        };
                        let (get_tag_fn, get_data_fn) = match obj_ty {
                            TyKind::List(_) => ("talqor_list_get_tag", "talqor_list_get_data"),
                            TyKind::Tuple => ("talqor_tuple_get_tag", "talqor_tuple_get_data"),
                            TyKind::Dict => ("talqor_dict_get_tag", "talqor_dict_get_data"),
                            _ => unreachable!(),
                        };
                        let tag_tmp = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            tag_tmp,
                            MirRValue::RuntimeCall {
                                func: get_tag_fn.to_string(),
                                args: vec![obj.clone(), idx.clone()],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ));
                        let data_tmp = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            data_tmp,
                            MirRValue::RuntimeCall {
                                func: get_data_fn.to_string(),
                                args: vec![obj, idx],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ));
                        let tmp = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            tmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_write_tagged".to_string(),
                                args: vec![
                                    MirOperand::Local(tag_tmp),
                                    MirOperand::Local(data_tmp),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        self.emit(MirStmt::Assign(
                            tmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_write_newline".to_string(),
                                args: vec![],
                                arg_types: vec![],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        return MirOperand::Local(tmp);
                    }
                }

                let val = self.lower_expr(arg);
                if let Some(tag_local) = self.dynamic_tag_for_operand(&val) {
                    let packed = if self.operand_ty(&val) == TyKind::Float64 {
                        self.pack_float64_to_i64_bits(val)
                    } else if self.operand_ty(&val) == TyKind::Bool {
                        self.ensure_i64_from_bool(val)
                    } else {
                        val
                    };
                    let tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_write_tagged".to_string(),
                            args: vec![MirOperand::Local(tag_local), packed],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_write_newline".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    return MirOperand::Local(tmp);
                }
                if let Some(s_layout) = self.value_struct_layout(arg_ty) {
                    let tmp = self.new_temp(TyKind::Int64);
                    let box_tmp = self.emit_struct_box_temp(val, s_layout.type_id);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_write_obj".to_string(),
                            args: vec![MirOperand::Local(box_tmp)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_write_newline".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit_release_temp_box(box_tmp);
                    return MirOperand::Local(tmp);
                }
                if *arg_ty == TyKind::None {
                    let tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_write_tagged".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_NONE),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_write_newline".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    return MirOperand::Local(tmp);
                }

                let tmp = self.new_temp(TyKind::Int64);
                let rvalue = match arg_ty.non_null() {
                    TyKind::Int64 => MirRValue::PrintInt(val),
                    TyKind::Float64 if !arg_ty.is_nullable() => MirRValue::PrintFloat(val),
                    TyKind::Bool => MirRValue::PrintBool(val),
                    TyKind::String => MirRValue::PrintStr(val),
                    TyKind::List(_)
                    | TyKind::Tuple
                    | TyKind::Dict
                    | TyKind::Vector
                    | TyKind::Tensor
                    | TyKind::Object
                    | TyKind::Class(_)
                    | TyKind::Enum(_) => {
                        let write_func = match arg_ty.non_null() {
                            TyKind::List(_) => "talqor_write_list",
                            TyKind::Tuple => "talqor_write_tuple",
                            TyKind::Dict => "talqor_write_dict",
                            TyKind::Vector => "talqor_write_vec",
                            TyKind::Tensor => "talqor_write_tensor",
                            TyKind::Object | TyKind::Class(_) | TyKind::Enum(_) => {
                                "talqor_write_obj"
                            }
                            _ => unreachable!(),
                        };
                        self.emit(MirStmt::Assign(
                            tmp,
                            MirRValue::RuntimeCall {
                                func: write_func.to_string(),
                                args: vec![val],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        MirRValue::RuntimeCall {
                            func: "talqor_write_newline".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Void,
                        }
                    }
                    _ => MirRValue::PrintInt(val),
                };
                self.emit(MirStmt::Assign(tmp, rvalue));
                MirOperand::Local(tmp)
            }
            HirExpr::StrCall { arg, arg_ty } => {
                let val = self.lower_expr(arg);
                if self.dynamic_tag_for_operand(&val).is_some() {
                    return self.ensure_string_expr(val, arg);
                }
                let tmp = self.new_arc_temp(TyKind::String);
                if *arg_ty == TyKind::String {
                    let dummy = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_retain".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_STRING),
                                val.clone(),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
                let rvalue = match arg_ty {
                    TyKind::Int64 => MirRValue::StrFromInt(val),
                    TyKind::Float64 => MirRValue::StrFromFloat(val),
                    TyKind::String => MirRValue::Use(val),
                    _ => MirRValue::StrFromInt(val),
                };
                self.emit(MirStmt::Assign(tmp, rvalue));
                MirOperand::Local(tmp)
            }
            HirExpr::StrFromBoolCall { arg } => {
                let val = self.lower_expr(arg);
                let tmp = self.new_arc_temp(TyKind::String);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_str_from_bool".to_string(),
                        args: vec![val],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            // -- Phase 2 expressions --
            HirExpr::NewObject {
                class_name,
                class_id,
                is_structure,
                num_fields,
                args,
                has_init,
            } => self.lower_new_object(
                class_name,
                *class_id,
                *is_structure,
                *num_fields,
                args,
                *has_init,
            ),
            HirExpr::EnumConstruct {
                enum_name,
                type_id,
                discriminant,
                args,
                arg_tys,
            } => self.lower_enum_construct(enum_name, *type_id, *discriminant, args, arg_tys),
            HirExpr::MatchExpr {
                scrutinee,
                scrutinee_ty,
                arms,
                ty,
            } => self.lower_match_expr(scrutinee, scrutinee_ty, arms, ty),
            HirExpr::FieldGet {
                object,
                field_idx,
                field_ty,
            } => {
                if let Some((root_expr, total_offset, field_layout)) =
                    self.resolve_fixed_projection(object, *field_idx)
                {
                    let root_base = self.lower_expr(root_expr);
                    let root_is_val_struct = self.is_value_struct_ty(&root_expr.ty());
                    let check_null = self.check_null_mode(root_is_val_struct);
                    return self.emit_load_fixed_field(
                        root_base,
                        total_offset,
                        &field_layout,
                        field_ty,
                        check_null,
                    );
                }

                let obj = self.lower_expr(object);
                let idx = MirOperand::ConstInt(*field_idx as i64);
                if *field_ty == TyKind::Float64 {
                    let tmp = self.new_temp(TyKind::Float64);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_get_f64".to_string(),
                            args: vec![obj, idx],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Float64,
                        },
                    ));
                    MirOperand::Local(tmp)
                } else if is_scalar_nullable(field_ty) {
                    let tag_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        tag_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_get_tag".to_string(),
                            args: vec![obj.clone(), idx.clone()],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let raw_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        raw_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_get".to_string(),
                            args: vec![obj, idx],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let dst = self.normalize_scalar_nullable_from_tag(raw_tmp, tag_tmp, field_ty);
                    MirOperand::Local(dst)
                } else if *field_ty == TyKind::Any {
                    let (tmp, tag_tmp) = self.alloc_owned_any_temp_pair();
                    self.emit(MirStmt::Assign(
                        tag_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_get_tag".to_string(),
                            args: vec![obj.clone(), idx.clone()],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_get".to_string(),
                            args: vec![obj, idx],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    MirOperand::Local(tmp)
                } else if let Some(s_layout) = self.value_struct_layout(field_ty) {
                    let box_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        box_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_get".to_string(),
                            args: vec![obj, idx],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let dst_slot = self.emit_struct_stack_alloc(&s_layout);
                    self.emit_struct_unbox(
                        MirOperand::Local(dst_slot),
                        MirOperand::Local(box_tmp),
                        s_layout.type_id,
                    );
                    self.emit_release_temp_box(box_tmp);
                    MirOperand::Local(dst_slot)
                } else {
                    let tmp = self.new_temp(field_ty.clone());
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_get".to_string(),
                            args: vec![obj, idx],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    MirOperand::Local(tmp)
                }
            }
            HirExpr::MethodCall {
                object,
                method_name,
                args,
                ty,
            } => self.lower_method_call(object, method_name, args, ty),
            HirExpr::VirtualMethodCall {
                object,
                base_class,
                vtable_slot,
                static_target,
                args,
                ty,
            } => self.lower_virtual_method_call(
                object,
                base_class,
                *vtable_slot,
                static_target,
                args,
                ty,
            ),
            HirExpr::StaticCall {
                method_name,
                args,
                ty,
            } => {
                let param_tys = self.func_sigs.get(method_name).cloned();
                let mut temp_boxes = Vec::new();
                let mut pending_any_tags = Vec::new();
                let mut arg_vals: Vec<MirOperand> = Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    let target_pty = param_tys.as_ref().and_then(|p| p.get(i));
                    let want_any_tag = target_pty == Some(&TyKind::Any) && i < 32;
                    let (coerced, maybe_tag) = self.coerce_call_arg_with_any_tag(
                        a,
                        target_pty,
                        want_any_tag,
                        &mut temp_boxes,
                    );
                    if let Some(tag_op) = maybe_tag {
                        pending_any_tags.push((i as i64, tag_op));
                    }
                    arg_vals.push(coerced);
                }
                if let Some(ret_layout) = self.value_struct_layout(ty) {
                    let sret_tmp = self.emit_struct_stack_alloc(&ret_layout);
                    let mut sret_args = Vec::with_capacity(1 + arg_vals.len());
                    sret_args.push(MirOperand::Local(sret_tmp));
                    sret_args.append(&mut arg_vals);
                    self.emit_set_any_arg_tags(pending_any_tags);
                    let dummy = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::Call {
                            func: method_name.clone(),
                            args: sret_args,
                            ret_ty: TyKind::Void,
                        },
                    ));
                    for b in temp_boxes {
                        self.emit_release_temp_box(b);
                    }
                    MirOperand::Local(sret_tmp)
                } else if *ty == TyKind::Any {
                    let (tmp, tag_tmp) = self.alloc_owned_any_temp_pair();
                    self.emit_set_any_arg_tags(pending_any_tags);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::Call {
                            func: method_name.clone(),
                            args: arg_vals,
                            ret_ty: ty.clone(),
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tag_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_take_any_ret_tag".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    for b in temp_boxes {
                        self.emit_release_temp_box(b);
                    }
                    MirOperand::Local(tmp)
                } else {
                    let tmp = self.new_arc_temp(if *ty == TyKind::Void {
                        TyKind::Int64
                    } else {
                        ty.clone()
                    });
                    self.emit_set_any_arg_tags(pending_any_tags);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::Call {
                            func: method_name.clone(),
                            args: arg_vals,
                            ret_ty: ty.clone(),
                        },
                    ));
                    for b in temp_boxes {
                        self.emit_release_temp_box(b);
                    }
                    self.reconstruct_scalar_nullable_tag(tmp, ty);
                    MirOperand::Local(tmp)
                }
            }
            HirExpr::ListLit { elements, elem_ty } => {
                let tmp = self.new_arc_temp(TyKind::list_of(elem_ty.clone()));
                let storage = self.classify_list_elem_storage(elem_ty);
                match storage {
                    MirListElemStorage::TaggedDynamicOrScalarNullable => {
                        self.emit(MirStmt::Assign(
                            tmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_with_capacity".to_string(),
                                args: vec![MirOperand::ConstInt(elements.len() as i64)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ));
                        let dummy = self.new_temp(TyKind::Int64);
                        for elem in elements {
                            let item_ty = elem.ty();
                            let val = self.lower_expr(elem);
                            if let Some(s_layout) = self.value_struct_layout(&item_ty) {
                                let box_tmp = self.emit_struct_box_temp(val, s_layout.type_id);
                                self.emit(MirStmt::Assign(
                                    dummy,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_list_push".to_string(),
                                        args: vec![
                                            MirOperand::Local(tmp),
                                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                            MirOperand::Local(box_tmp),
                                        ],
                                        arg_types: vec![
                                            TyKind::Int64,
                                            TyKind::Int64,
                                            TyKind::Int64,
                                        ],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                                self.emit_release_temp_box(box_tmp);
                            } else if *elem_ty == TyKind::Float64 {
                                let fval = self.ensure_float64(val, elem);
                                self.emit(MirStmt::Assign(
                                    dummy,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_list_push_f64".to_string(),
                                        args: vec![MirOperand::Local(tmp), fval],
                                        arg_types: vec![TyKind::Int64, TyKind::Float64],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                            } else if is_scalar_nullable(elem_ty) {
                                let (coerced_val, tag) =
                                    self.coerce_scalar_nullable_value(val, elem, elem_ty);
                                self.emit(MirStmt::Assign(
                                    dummy,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_list_push".to_string(),
                                        args: vec![MirOperand::Local(tmp), tag, coerced_val],
                                        arg_types: vec![
                                            TyKind::Int64,
                                            TyKind::Int64,
                                            TyKind::Int64,
                                        ],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                            } else if item_ty == TyKind::Float64
                                && self.dynamic_tag_for_operand(&val).is_none()
                                && self.operand_ty(&val) == TyKind::Float64
                            {
                                self.emit(MirStmt::Assign(
                                    dummy,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_list_push_f64".to_string(),
                                        args: vec![MirOperand::Local(tmp), val],
                                        arg_types: vec![TyKind::Int64, TyKind::Float64],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                            } else {
                                let mut temp_coerced_list = None;
                                let val = if *elem_ty.non_null() == TyKind::Any {
                                    let c =
                                        self.ensure_dynamic_if_typed_list(val.clone(), &item_ty);
                                    if c != val {
                                        temp_coerced_list = Some(c.clone());
                                    }
                                    c
                                } else {
                                    val
                                };
                                let tag = self.value_tag_operand(&val, elem);
                                let packed_val = if self.operand_ty(&val) == TyKind::Float64 {
                                    self.pack_float64_to_i64_bits(val)
                                } else {
                                    val
                                };
                                self.emit(MirStmt::Assign(
                                    dummy,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_list_push".to_string(),
                                        args: vec![MirOperand::Local(tmp), tag, packed_val],
                                        arg_types: vec![
                                            TyKind::Int64,
                                            TyKind::Int64,
                                            TyKind::Int64,
                                        ],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                                if let Some(cl) = temp_coerced_list {
                                    self.release_consumed_fresh_list_or_any_temp(&cl);
                                }
                            }
                        }
                    }
                    typed_storage => {
                        let elem_tag = typed_storage.elem_tag();
                        self.emit(MirStmt::Assign(
                            tmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_typed_list_with_capacity".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(elem_tag),
                                    MirOperand::ConstInt(elements.len() as i64),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ));
                        let dummy = self.new_temp(TyKind::Int64);
                        for elem in elements {
                            let item_ty = elem.ty();
                            let val = self.lower_expr(elem);
                            match &typed_storage {
                                MirListElemStorage::UnboxedI64 { .. } => {
                                    let ival = if self.operand_ty(&val) == TyKind::Bool {
                                        self.ensure_i64_from_bool(val)
                                    } else {
                                        val
                                    };
                                    self.emit(MirStmt::Assign(
                                        dummy,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_typed_list_push_i64".to_string(),
                                            args: vec![MirOperand::Local(tmp), ival],
                                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                                            ret_ty: TyKind::Void,
                                        },
                                    ));
                                }
                                MirListElemStorage::UnboxedBool => {
                                    let bval = self.ensure_i64_from_bool(val);
                                    self.emit(MirStmt::Assign(
                                        dummy,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_typed_list_push_i64".to_string(),
                                            args: vec![MirOperand::Local(tmp), bval],
                                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                                            ret_ty: TyKind::Void,
                                        },
                                    ));
                                }
                                MirListElemStorage::UnboxedF64 => {
                                    let fval = self.ensure_float64(val, elem);
                                    self.emit(MirStmt::Assign(
                                        dummy,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_typed_list_push_f64".to_string(),
                                            args: vec![MirOperand::Local(tmp), fval],
                                            arg_types: vec![TyKind::Int64, TyKind::Float64],
                                            ret_ty: TyKind::Void,
                                        },
                                    ));
                                }
                                MirListElemStorage::UnboxedBoxedValueStruct(s_layout) => {
                                    let box_tmp = self.emit_struct_box_temp(val, s_layout.type_id);
                                    self.emit(MirStmt::Assign(
                                        dummy,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_typed_list_push_ptr".to_string(),
                                            args: vec![
                                                MirOperand::Local(tmp),
                                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                                MirOperand::Local(box_tmp),
                                                MirOperand::ConstInt(0),
                                            ],
                                            arg_types: vec![
                                                TyKind::Int64,
                                                TyKind::Int64,
                                                TyKind::Int64,
                                                TyKind::Int64,
                                            ],
                                            ret_ty: TyKind::Void,
                                        },
                                    ));
                                }
                                MirListElemStorage::UnboxedArcPtr { tag } => {
                                    if let Some(s_layout) = self.value_struct_layout(&item_ty) {
                                        let box_tmp =
                                            self.emit_struct_box_temp(val, s_layout.type_id);
                                        self.emit(MirStmt::Assign(
                                            dummy,
                                            MirRValue::RuntimeCall {
                                                func: "talqor_typed_list_push_ptr".to_string(),
                                                args: vec![
                                                    MirOperand::Local(tmp),
                                                    MirOperand::ConstInt(*tag),
                                                    MirOperand::Local(box_tmp),
                                                    MirOperand::ConstInt(0),
                                                ],
                                                arg_types: vec![
                                                    TyKind::Int64,
                                                    TyKind::Int64,
                                                    TyKind::Int64,
                                                    TyKind::Int64,
                                                ],
                                                ret_ty: TyKind::Void,
                                            },
                                        ));
                                    } else {
                                        let raw_val =
                                            if matches!(elem_ty.non_null(), TyKind::List(_)) {
                                                self.coerce_list_representation(
                                                    val, &item_ty, elem_ty,
                                                )
                                            } else {
                                                val
                                            };
                                        let elide_temp = if self.try_depth == 0 {
                                            match &raw_val {
                                                MirOperand::Local(id)
                                                    if self.is_fresh_unmoved_arc_temp(*id, *tag) =>
                                                {
                                                    Some(*id)
                                                }
                                                _ => None,
                                            }
                                        } else {
                                            None
                                        };
                                        if let Some(temp_id) = elide_temp {
                                            self.emit(MirStmt::Assign(
                                                dummy,
                                                MirRValue::RuntimeCall {
                                                    func: "talqor_typed_list_push_ptr".to_string(),
                                                    args: vec![
                                                        MirOperand::Local(tmp),
                                                        MirOperand::ConstInt(*tag),
                                                        MirOperand::Local(temp_id),
                                                        MirOperand::ConstInt(0),
                                                    ],
                                                    arg_types: vec![
                                                        TyKind::Int64,
                                                        TyKind::Int64,
                                                        TyKind::Int64,
                                                        TyKind::Int64,
                                                    ],
                                                    ret_ty: TyKind::Void,
                                                },
                                            ));
                                            self.moved_locals.insert(temp_id);
                                            self.zero_moved_temp_in_loop(
                                                &MirOperand::Local(temp_id),
                                            );
                                        } else {
                                            let retain_new =
                                                if matches!(raw_val, MirOperand::ConstInt(0)) {
                                                    0
                                                } else {
                                                    1
                                                };
                                            self.emit(MirStmt::Assign(
                                                dummy,
                                                MirRValue::RuntimeCall {
                                                    func: "talqor_typed_list_push_ptr".to_string(),
                                                    args: vec![
                                                        MirOperand::Local(tmp),
                                                        MirOperand::ConstInt(*tag),
                                                        raw_val.clone(),
                                                        MirOperand::ConstInt(retain_new),
                                                    ],
                                                    arg_types: vec![
                                                        TyKind::Int64,
                                                        TyKind::Int64,
                                                        TyKind::Int64,
                                                        TyKind::Int64,
                                                    ],
                                                    ret_ty: TyKind::Void,
                                                },
                                            ));
                                            if let MirOperand::Local(temp_id) = raw_val {
                                                if self.is_fresh_unmoved_arc_temp(temp_id, *tag) {
                                                    let rel_dummy = self.new_temp(TyKind::Int64);
                                                    self.emit(MirStmt::Assign(
                                                        rel_dummy,
                                                        MirRValue::RuntimeCall {
                                                            func: "talqor_arc_release".to_string(),
                                                            args: vec![
                                                                MirOperand::ConstInt(*tag),
                                                                MirOperand::Local(temp_id),
                                                            ],
                                                            arg_types: vec![
                                                                TyKind::Int64,
                                                                TyKind::Int64,
                                                            ],
                                                            ret_ty: TyKind::Void,
                                                        },
                                                    ));
                                                    self.moved_locals.insert(temp_id);
                                                    self.zero_moved_temp_in_loop(
                                                        &MirOperand::Local(temp_id),
                                                    );
                                                }
                                            }
                                        }
                                    }
                                }
                                MirListElemStorage::TaggedDynamicOrScalarNullable => {
                                    unreachable!()
                                }
                            }
                        }
                    }
                }
                MirOperand::Local(tmp)
            }
            HirExpr::ListFill {
                value,
                count,
                elem_ty,
            } => {
                // Evaluate `value` FIRST and `count` SECOND, strictly once each.
                let storage = self.classify_list_elem_storage(elem_ty);
                let val_ty = value.ty();
                let raw_val_op = self.lower_expr(value);

                match storage {
                    MirListElemStorage::UnboxedBoxedValueStruct(s_layout) => {
                        let count_op = self.lower_expr(count);
                        let stop_local = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(stop_local, MirRValue::Use(count_op)));

                        if self.in_try {
                            if let Some(except_blk) = self.except_block {
                                let has_exc = self.new_temp(TyKind::Bool);
                                self.emit(MirStmt::Assign(
                                    has_exc,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_has_exception".to_string(),
                                        args: vec![],
                                        arg_types: vec![],
                                        ret_ty: TyKind::Int64,
                                    },
                                ));
                                let check_neg_blk = self.new_block();
                                self.set_terminator(
                                    self.current_block,
                                    MirTerminator::Branch {
                                        cond: MirOperand::Local(has_exc),
                                        then_block: except_blk,
                                        else_block: check_neg_blk,
                                    },
                                );
                                self.current_block = check_neg_blk;
                            }
                        }

                        let is_neg = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            is_neg,
                            MirRValue::BinaryOp(
                                BinaryOp::Lt,
                                MirOperand::Local(stop_local),
                                MirOperand::ConstInt(0),
                                TyKind::Bool,
                            ),
                        ));

                        let neg_err_block = self.new_block();
                        let alloc_block = self.new_block();
                        let cond_block = self.new_block();
                        let body_block = self.new_block();
                        let exit_block = self.new_block();
                        self.set_terminator(
                            self.current_block,
                            MirTerminator::Branch {
                                cond: MirOperand::Local(is_neg),
                                then_block: neg_err_block,
                                else_block: alloc_block,
                            },
                        );

                        self.current_block = neg_err_block;
                        self.emit_raise_void_runtime_error("talqor_negative_repeat_error");

                        self.current_block = alloc_block;
                        let list_tmp = self.new_arc_temp(TyKind::list_of(elem_ty.clone()));
                        self.emit(MirStmt::Assign(
                            list_tmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_typed_list_with_capacity".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                    MirOperand::Local(stop_local),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ));

                        let idx_local = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            idx_local,
                            MirRValue::Use(MirOperand::ConstInt(0)),
                        ));
                        self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));

                        self.current_block = cond_block;
                        let cmp = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            cmp,
                            MirRValue::BinaryOp(
                                BinaryOp::Lt,
                                MirOperand::Local(idx_local),
                                MirOperand::Local(stop_local),
                                TyKind::Bool,
                            ),
                        ));
                        self.set_terminator(
                            self.current_block,
                            MirTerminator::Branch {
                                cond: MirOperand::Local(cmp),
                                then_block: body_block,
                                else_block: exit_block,
                            },
                        );

                        self.current_block = body_block;
                        let box_tmp = self.emit_struct_box_temp(raw_val_op, s_layout.type_id);
                        let dummy = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_typed_list_push_ptr".to_string(),
                                args: vec![
                                    MirOperand::Local(list_tmp),
                                    MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                    MirOperand::Local(box_tmp),
                                    MirOperand::ConstInt(0),
                                ],
                                arg_types: vec![
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                ],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        let next_idx = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            next_idx,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(idx_local),
                                MirOperand::ConstInt(1),
                                TyKind::Int64,
                            ),
                        ));
                        self.emit(MirStmt::Assign(
                            idx_local,
                            MirRValue::Use(MirOperand::Local(next_idx)),
                        ));
                        self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));

                        self.current_block = exit_block;
                        MirOperand::Local(list_tmp)
                    }
                    other_storage => {
                        #[derive(Clone, Copy)]
                        enum FillTempCleanup {
                            None,
                            TempBox(LocalId),
                            FreshArc { id: LocalId, tag: i64 },
                            FreshAny { id: LocalId, tag_local: LocalId },
                        }

                        enum BulkFillKind {
                            TypedI64 { elem_tag: i64, val: MirOperand },
                            TypedF64 { val: MirOperand },
                            Dynamic { tag: MirOperand, val: MirOperand },
                        }

                        let mut cleanup = FillTempCleanup::None;
                        let fill_kind = match other_storage {
                            MirListElemStorage::UnboxedI64 { elem_tag } => {
                                let ival = if self.operand_ty(&raw_val_op) == TyKind::Bool {
                                    self.ensure_i64_from_bool(raw_val_op)
                                } else {
                                    raw_val_op
                                };
                                BulkFillKind::TypedI64 {
                                    elem_tag,
                                    val: ival,
                                }
                            }
                            MirListElemStorage::UnboxedBool => {
                                let bval = self.ensure_i64_from_bool(raw_val_op);
                                BulkFillKind::TypedI64 {
                                    elem_tag: crate::runtime::TAG_BOOL,
                                    val: bval,
                                }
                            }
                            MirListElemStorage::UnboxedF64 => {
                                let fval = self.ensure_float64(raw_val_op, value);
                                BulkFillKind::TypedF64 { val: fval }
                            }
                            MirListElemStorage::UnboxedArcPtr { tag } => {
                                let ptr_val = if let Some(s_layout) =
                                    self.value_struct_layout(&val_ty)
                                {
                                    let b = self.emit_struct_box_temp(raw_val_op, s_layout.type_id);
                                    cleanup = FillTempCleanup::TempBox(b);
                                    MirOperand::Local(b)
                                } else {
                                    let coerced =
                                        if matches!(elem_ty.non_null(), TyKind::List(_)) {
                                            self.coerce_list_representation(
                                                raw_val_op, &val_ty, elem_ty,
                                            )
                                        } else {
                                            raw_val_op
                                        };
                                    if let MirOperand::Local(id) = &coerced {
                                        if self.is_fresh_unmoved_arc_temp(*id, tag) {
                                            cleanup = FillTempCleanup::FreshArc { id: *id, tag };
                                        }
                                    }
                                    coerced
                                };
                                BulkFillKind::TypedI64 {
                                    elem_tag: tag,
                                    val: ptr_val,
                                }
                            }
                            MirListElemStorage::TaggedDynamicOrScalarNullable => {
                                let (val_op, tag_op) =
                                    if let Some(s_layout) = self.value_struct_layout(&val_ty) {
                                        let b =
                                            self.emit_struct_box_temp(raw_val_op, s_layout.type_id);
                                        cleanup = FillTempCleanup::TempBox(b);
                                        (
                                            MirOperand::Local(b),
                                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                        )
                                    } else if is_scalar_nullable(elem_ty) {
                                        self.coerce_scalar_nullable_value(raw_val_op, value, elem_ty)
                                    } else if val_ty == TyKind::None {
                                        (
                                            MirOperand::ConstInt(0),
                                            MirOperand::ConstInt(crate::runtime::TAG_NONE),
                                        )
                                    } else {
                                        let raw_val_op = if *elem_ty.non_null() == TyKind::Any {
                                            self.ensure_dynamic_if_typed_list(raw_val_op, &val_ty)
                                        } else {
                                            raw_val_op
                                        };
                                        let tag = self.value_tag_operand(&raw_val_op, value);
                                        let packed =
                                            if self.operand_ty(&raw_val_op) == TyKind::Float64 {
                                                self.pack_float64_to_i64_bits(raw_val_op)
                                            } else if self.operand_ty(&raw_val_op) == TyKind::Bool {
                                                self.ensure_i64_from_bool(raw_val_op)
                                            } else {
                                                raw_val_op
                                            };
                                        if let MirOperand::Local(id) = &packed {
                                            if self.temp_locals.contains(id)
                                                && !self.moved_locals.contains(id)
                                                && !self.borrowed_temps.contains(id)
                                            {
                                                let lty = self.locals[*id as usize].ty.clone();
                                                if self.is_arc_pointer_ty(&lty) {
                                                    cleanup = FillTempCleanup::FreshArc {
                                                        id: *id,
                                                        tag: lty.tag(),
                                                    };
                                                } else if lty == TyKind::Any {
                                                    if let Some(&tl) = self.tagged_locals.get(id) {
                                                        cleanup = FillTempCleanup::FreshAny {
                                                            id: *id,
                                                            tag_local: tl,
                                                        };
                                                    }
                                                }
                                            }
                                        }
                                        (packed, tag)
                                    };
                                BulkFillKind::Dynamic {
                                    tag: tag_op,
                                    val: val_op,
                                }
                            }
                            MirListElemStorage::UnboxedBoxedValueStruct(_) => unreachable!(),
                        };

                        let count_op = self.lower_expr(count);
                        if let FillTempCleanup::FreshAny { id, .. } = cleanup {
                            if !self.block_terminated(self.current_block) {
                                self.moved_locals.insert(id);
                            }
                        }
                        let stop_local = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(stop_local, MirRValue::Use(count_op)));

                        let emit_fill_cleanup = |this: &mut Self, c: FillTempCleanup| match c {
                            FillTempCleanup::None => {}
                            FillTempCleanup::TempBox(b) => {
                                this.emit_release_temp_box(b);
                            }
                            FillTempCleanup::FreshArc { id, tag } => {
                                let rel_dummy = this.new_temp(TyKind::Int64);
                                this.emit(MirStmt::Assign(
                                    rel_dummy,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_arc_release".to_string(),
                                        args: vec![
                                            MirOperand::ConstInt(tag),
                                            MirOperand::Local(id),
                                        ],
                                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                                this.emit(MirStmt::Assign(
                                    id,
                                    MirRValue::Use(MirOperand::ConstInt(0)),
                                ));
                            }
                            FillTempCleanup::FreshAny { id, tag_local } => {
                                let rel_dummy = this.new_temp(TyKind::Int64);
                                this.emit(MirStmt::Assign(
                                    rel_dummy,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_arc_release".to_string(),
                                        args: vec![
                                            MirOperand::Local(tag_local),
                                            MirOperand::Local(id),
                                        ],
                                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                                if !this.loop_stack.is_empty() {
                                    this.emit(MirStmt::Assign(
                                        id,
                                        MirRValue::Use(MirOperand::ConstInt(0)),
                                    ));
                                }
                            }
                        };

                        if self.in_try {
                            if let Some(except_blk) = self.except_block {
                                let has_exc = self.new_temp(TyKind::Bool);
                                self.emit(MirStmt::Assign(
                                    has_exc,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_has_exception".to_string(),
                                        args: vec![],
                                        arg_types: vec![],
                                        ret_ty: TyKind::Int64,
                                    },
                                ));
                                let exc_cleanup_blk = self.new_block();
                                let check_neg_blk = self.new_block();
                                self.set_terminator(
                                    self.current_block,
                                    MirTerminator::Branch {
                                        cond: MirOperand::Local(has_exc),
                                        then_block: exc_cleanup_blk,
                                        else_block: check_neg_blk,
                                    },
                                );
                                self.current_block = exc_cleanup_blk;
                                emit_fill_cleanup(self, cleanup);
                                self.set_terminator(exc_cleanup_blk, MirTerminator::Goto(except_blk));
                                self.current_block = check_neg_blk;
                            }
                        }

                        let is_neg = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            is_neg,
                            MirRValue::BinaryOp(
                                BinaryOp::Lt,
                                MirOperand::Local(stop_local),
                                MirOperand::ConstInt(0),
                                TyKind::Bool,
                            ),
                        ));

                        let neg_err_block = self.new_block();
                        let fill_block = self.new_block();
                        self.set_terminator(
                            self.current_block,
                            MirTerminator::Branch {
                                cond: MirOperand::Local(is_neg),
                                then_block: neg_err_block,
                                else_block: fill_block,
                            },
                        );

                        self.current_block = neg_err_block;
                        emit_fill_cleanup(self, cleanup);
                        self.emit_raise_void_runtime_error("talqor_negative_repeat_error");

                        self.current_block = fill_block;
                        let list_tmp = self.new_arc_temp(TyKind::list_of(elem_ty.clone()));
                        match fill_kind {
                            BulkFillKind::TypedI64 { elem_tag, val } => {
                                self.emit(MirStmt::Assign(
                                    list_tmp,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_typed_list_fill_i64".to_string(),
                                        args: vec![
                                            MirOperand::ConstInt(elem_tag),
                                            val,
                                            MirOperand::Local(stop_local),
                                        ],
                                        arg_types: vec![
                                            TyKind::Int64,
                                            TyKind::Int64,
                                            TyKind::Int64,
                                        ],
                                        ret_ty: TyKind::Int64,
                                    },
                                ));
                            }
                            BulkFillKind::TypedF64 { val } => {
                                self.emit(MirStmt::Assign(
                                    list_tmp,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_typed_list_fill_f64".to_string(),
                                        args: vec![val, MirOperand::Local(stop_local)],
                                        arg_types: vec![TyKind::Float64, TyKind::Int64],
                                        ret_ty: TyKind::Int64,
                                    },
                                ));
                            }
                            BulkFillKind::Dynamic { tag, val } => {
                                self.emit(MirStmt::Assign(
                                    list_tmp,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_list_fill_dynamic".to_string(),
                                        args: vec![tag, val, MirOperand::Local(stop_local)],
                                        arg_types: vec![
                                            TyKind::Int64,
                                            TyKind::Int64,
                                            TyKind::Int64,
                                        ],
                                        ret_ty: TyKind::Int64,
                                    },
                                ));
                            }
                        }
                        emit_fill_cleanup(self, cleanup);
                        MirOperand::Local(list_tmp)
                    }
                }
            }
            HirExpr::TupleLit { elements } => {
                let size = elements.len() as i64;
                let tmp = self.new_arc_temp(TyKind::Tuple);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_tuple_new".to_string(),
                        args: vec![MirOperand::ConstInt(size)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                let dummy = self.new_temp(TyKind::Int64);
                for (i, elem) in elements.iter().enumerate() {
                    let elem_ty = elem.ty();
                    let val = self.lower_expr(elem);
                    if let Some(s_layout) = self.value_struct_layout(&elem_ty) {
                        let box_tmp = self.emit_struct_box_temp(val, s_layout.type_id);
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_tuple_set".to_string(),
                                args: vec![
                                    MirOperand::Local(tmp),
                                    MirOperand::ConstInt(i as i64),
                                    MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                    MirOperand::Local(box_tmp),
                                ],
                                arg_types: vec![
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                ],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        self.emit_release_temp_box(box_tmp);
                    } else if elem_ty == TyKind::Float64
                        && self.dynamic_tag_for_operand(&val).is_none()
                        && self.operand_ty(&val) == TyKind::Float64
                    {
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_tuple_set_f64".to_string(),
                                args: vec![
                                    MirOperand::Local(tmp),
                                    MirOperand::ConstInt(i as i64),
                                    val,
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    } else {
                        let mut temp_coerced_list = None;
                        let val = {
                            let c = self.ensure_dynamic_if_typed_list(val.clone(), &elem_ty);
                            if c != val {
                                temp_coerced_list = Some(c.clone());
                            }
                            c
                        };
                        let tag = self.value_tag_operand(&val, elem);
                        let packed_val = if self.operand_ty(&val) == TyKind::Float64 {
                            self.pack_float64_to_i64_bits(val)
                        } else {
                            val
                        };
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_tuple_set".to_string(),
                                args: vec![
                                    MirOperand::Local(tmp),
                                    MirOperand::ConstInt(i as i64),
                                    tag,
                                    packed_val,
                                ],
                                arg_types: vec![
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                ],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        if let Some(cl) = temp_coerced_list {
                            self.release_consumed_fresh_list_or_any_temp(&cl);
                        }
                    }
                }
                MirOperand::Local(tmp)
            }
            HirExpr::DictLit { keys, values } => {
                let tmp = self.new_arc_temp(TyKind::Dict);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_dict_new".to_string(),
                        args: vec![],
                        arg_types: vec![],
                        ret_ty: TyKind::Int64,
                    },
                ));
                let dummy = self.new_temp(TyKind::Int64);
                for (key, value) in keys.iter().zip(values.iter()) {
                    let raw_k = self.lower_expr(key);
                    let k = self.ensure_string_expr(raw_k, key);
                    let v_ty = value.ty();
                    let v = self.lower_expr(value);
                    if let Some(s_layout) = self.value_struct_layout(&v_ty) {
                        let box_tmp = self.emit_struct_box_temp(v, s_layout.type_id);
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_dict_set".to_string(),
                                args: vec![
                                    MirOperand::Local(tmp),
                                    k,
                                    MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                    MirOperand::Local(box_tmp),
                                ],
                                arg_types: vec![
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                ],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        self.emit_release_temp_box(box_tmp);
                    } else if v_ty == TyKind::Float64
                        && self.dynamic_tag_for_operand(&v).is_none()
                        && self.operand_ty(&v) == TyKind::Float64
                    {
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_dict_set_f64".to_string(),
                                args: vec![MirOperand::Local(tmp), k, v],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    } else {
                        let mut temp_coerced_list = None;
                        let v = {
                            let c = self.ensure_dynamic_if_typed_list(v.clone(), &v_ty);
                            if c != v {
                                temp_coerced_list = Some(c.clone());
                            }
                            c
                        };
                        let tag = self.value_tag_operand(&v, value);
                        let packed_val = if self.operand_ty(&v) == TyKind::Float64 {
                            self.pack_float64_to_i64_bits(v)
                        } else {
                            v
                        };
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_dict_set".to_string(),
                                args: vec![MirOperand::Local(tmp), k, tag, packed_val],
                                arg_types: vec![
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                ],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        if let Some(cl) = temp_coerced_list {
                            self.release_consumed_fresh_list_or_any_temp(&cl);
                        }
                    }
                }
                MirOperand::Local(tmp)
            }
            HirExpr::VectorLit { elements } => {
                let tmp = self.new_arc_temp(TyKind::Vector);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_vec_with_capacity".to_string(),
                        args: vec![MirOperand::ConstInt(elements.len() as i64)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                let dummy = self.new_temp(TyKind::Int64);
                for elem in elements {
                    let raw_val = self.lower_expr(elem);
                    let val = self.ensure_float64(raw_val, elem);
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_vec_push".to_string(),
                            args: vec![MirOperand::Local(tmp), val],
                            arg_types: vec![TyKind::Int64, TyKind::Float64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
                MirOperand::Local(tmp)
            }
            HirExpr::IndexGet {
                object,
                index,
                obj_ty,
                ret_ty,
            } => {
                let obj = self.lower_expr(object);
                let idx = self.lower_expr(index);
                match obj_ty {
                    TyKind::List(elem_ty) => {
                        let storage = self.classify_list_elem_storage(elem_ty);
                        match storage {
                            MirListElemStorage::TaggedDynamicOrScalarNullable => {
                                if let Some(s_layout) = self.value_struct_layout(ret_ty) {
                                    let box_tmp = self.new_temp(TyKind::Int64);
                                    self.emit(MirStmt::Assign(
                                        box_tmp,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_list_get_data".to_string(),
                                            args: vec![obj, idx],
                                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                                            ret_ty: TyKind::Int64,
                                        },
                                    ));
                                    let dst_slot = self.emit_struct_stack_alloc(&s_layout);
                                    self.emit_struct_unbox(
                                        MirOperand::Local(dst_slot),
                                        MirOperand::Local(box_tmp),
                                        s_layout.type_id,
                                    );
                                    self.emit_release_temp_box(box_tmp);
                                    MirOperand::Local(dst_slot)
                                } else if **elem_ty == TyKind::Float64 || *ret_ty == TyKind::Float64
                                {
                                    let dst = self.new_temp(TyKind::Float64);
                                    self.emit(MirStmt::Assign(
                                        dst,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_list_get_data_f64".to_string(),
                                            args: vec![obj, idx],
                                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                                            ret_ty: TyKind::Float64,
                                        },
                                    ));
                                    MirOperand::Local(dst)
                                } else if is_scalar_nullable(ret_ty) {
                                    let tag_tmp = self.new_temp(TyKind::Int64);
                                    self.emit(MirStmt::Assign(
                                        tag_tmp,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_list_get_tag".to_string(),
                                            args: vec![obj.clone(), idx.clone()],
                                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                                            ret_ty: TyKind::Int64,
                                        },
                                    ));
                                    let raw_tmp = self.new_temp(TyKind::Int64);
                                    self.emit(MirStmt::Assign(
                                        raw_tmp,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_list_get_data".to_string(),
                                            args: vec![obj, idx],
                                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                                            ret_ty: TyKind::Int64,
                                        },
                                    ));
                                    let dst = self.normalize_scalar_nullable_from_tag(
                                        raw_tmp, tag_tmp, ret_ty,
                                    );
                                    MirOperand::Local(dst)
                                } else if *ret_ty == TyKind::Any {
                                    let (dst, tag_tmp) = self.alloc_owned_any_temp_pair();
                                    self.emit(MirStmt::Assign(
                                        tag_tmp,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_list_get_tag".to_string(),
                                            args: vec![obj.clone(), idx.clone()],
                                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                                            ret_ty: TyKind::Int64,
                                        },
                                    ));
                                    self.emit(MirStmt::Assign(
                                        dst,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_list_get_data".to_string(),
                                            args: vec![obj, idx],
                                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                                            ret_ty: TyKind::Int64,
                                        },
                                    ));
                                    MirOperand::Local(dst)
                                } else {
                                    let dst = self.new_temp(ret_ty.clone());
                                    self.emit(MirStmt::Assign(
                                        dst,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_list_get_data".to_string(),
                                            args: vec![obj, idx],
                                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                                            ret_ty: TyKind::Int64,
                                        },
                                    ));
                                    MirOperand::Local(dst)
                                }
                            }
                            MirListElemStorage::UnboxedI64 { .. } => {
                                let dst = self.emit_typed_list_load_i64(obj, idx, 2);
                                MirOperand::Local(dst)
                            }
                            MirListElemStorage::UnboxedBool => {
                                let raw = self.emit_typed_list_load_i64(obj, idx, 2);
                                let dst = self.new_temp(TyKind::Bool);
                                self.emit(MirStmt::Assign(
                                    dst,
                                    MirRValue::BinaryOp(
                                        BinaryOp::Ne,
                                        MirOperand::Local(raw),
                                        MirOperand::ConstInt(0),
                                        TyKind::Bool,
                                    ),
                                ));
                                MirOperand::Local(dst)
                            }
                            MirListElemStorage::UnboxedF64 => {
                                let dst = self.emit_typed_list_load_f64(obj, idx, 2);
                                MirOperand::Local(dst)
                            }
                            MirListElemStorage::UnboxedBoxedValueStruct(s_layout) => {
                                let box_tmp = self.emit_typed_list_load_ptr(
                                    TyKind::Int64,
                                    obj,
                                    idx,
                                    crate::runtime::TAG_OBJECT,
                                    2,
                                );
                                let dst_slot = self.emit_struct_stack_alloc(&s_layout);
                                self.emit_struct_unbox(
                                    MirOperand::Local(dst_slot),
                                    MirOperand::Local(box_tmp),
                                    s_layout.type_id,
                                );
                                self.emit_release_temp_box(box_tmp);
                                MirOperand::Local(dst_slot)
                            }
                            MirListElemStorage::UnboxedArcPtr { tag } => {
                                let dst =
                                    self.emit_typed_list_load_ptr(ret_ty.clone(), obj, idx, tag, 2);
                                MirOperand::Local(dst)
                            }
                        }
                    }
                    TyKind::Tuple => {
                        if let Some(s_layout) = self.value_struct_layout(ret_ty) {
                            let box_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                box_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_tuple_get_data".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let dst_slot = self.emit_struct_stack_alloc(&s_layout);
                            self.emit_struct_unbox(
                                MirOperand::Local(dst_slot),
                                MirOperand::Local(box_tmp),
                                s_layout.type_id,
                            );
                            self.emit_release_temp_box(box_tmp);
                            MirOperand::Local(dst_slot)
                        } else if *ret_ty == TyKind::Float64 {
                            let dst = self.new_temp(TyKind::Float64);
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_tuple_get_data_f64".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Float64,
                                },
                            ));
                            MirOperand::Local(dst)
                        } else if is_scalar_nullable(ret_ty) {
                            let tag_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                tag_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_tuple_get_tag".to_string(),
                                    args: vec![obj.clone(), idx.clone()],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let raw_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                raw_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_tuple_get_data".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let dst =
                                self.normalize_scalar_nullable_from_tag(raw_tmp, tag_tmp, ret_ty);
                            MirOperand::Local(dst)
                        } else if *ret_ty == TyKind::Any {
                            let (dst, tag_tmp) = self.alloc_owned_any_temp_pair();
                            self.emit(MirStmt::Assign(
                                tag_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_tuple_get_tag".to_string(),
                                    args: vec![obj.clone(), idx.clone()],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_tuple_get_data".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            MirOperand::Local(dst)
                        } else {
                            let dst = self.new_temp(ret_ty.clone());
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_tuple_get_data".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            MirOperand::Local(dst)
                        }
                    }
                    TyKind::Dict => {
                        let key = self.ensure_string_expr(idx, index);
                        if let Some(s_layout) = self.value_struct_layout(ret_ty) {
                            let box_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                box_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_get_data".to_string(),
                                    args: vec![obj, key],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let dst_slot = self.emit_struct_stack_alloc(&s_layout);
                            self.emit_struct_unbox(
                                MirOperand::Local(dst_slot),
                                MirOperand::Local(box_tmp),
                                s_layout.type_id,
                            );
                            self.emit_release_temp_box(box_tmp);
                            MirOperand::Local(dst_slot)
                        } else if *ret_ty == TyKind::Float64 {
                            let dst = self.new_temp(TyKind::Float64);
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_get_data_f64".to_string(),
                                    args: vec![obj, key],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Float64,
                                },
                            ));
                            MirOperand::Local(dst)
                        } else if is_scalar_nullable(ret_ty) {
                            let tag_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                tag_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_get_tag".to_string(),
                                    args: vec![obj.clone(), key.clone()],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let raw_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                raw_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_get_data".to_string(),
                                    args: vec![obj, key],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let dst =
                                self.normalize_scalar_nullable_from_tag(raw_tmp, tag_tmp, ret_ty);
                            MirOperand::Local(dst)
                        } else if *ret_ty == TyKind::Any {
                            let (dst, tag_tmp) = self.alloc_owned_any_temp_pair();
                            self.emit(MirStmt::Assign(
                                tag_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_get_tag".to_string(),
                                    args: vec![obj.clone(), key.clone()],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_get_data".to_string(),
                                    args: vec![obj, key],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            MirOperand::Local(dst)
                        } else {
                            let dst = self.new_temp(ret_ty.clone());
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_get_data".to_string(),
                                    args: vec![obj, key],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            MirOperand::Local(dst)
                        }
                    }
                    TyKind::Vector => {
                        let ftmp = self.new_temp(TyKind::Float64);
                        self.emit(MirStmt::Assign(
                            ftmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_vec_get".to_string(),
                                args: vec![obj, idx],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Float64,
                            },
                        ));
                        MirOperand::Local(ftmp)
                    }
                    TyKind::String => {
                        let dst = self.new_arc_temp(TyKind::String);
                        self.emit(MirStmt::Assign(
                            dst,
                            MirRValue::RuntimeCall {
                                func: "talqor_str_char_at".to_string(),
                                args: vec![obj, idx],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ));
                        MirOperand::Local(dst)
                    }
                    _ => {
                        if let Some(s_layout) = self.value_struct_layout(ret_ty) {
                            let box_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                box_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_get_data".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let dst_slot = self.emit_struct_stack_alloc(&s_layout);
                            self.emit_struct_unbox(
                                MirOperand::Local(dst_slot),
                                MirOperand::Local(box_tmp),
                                s_layout.type_id,
                            );
                            self.emit_release_temp_box(box_tmp);
                            MirOperand::Local(dst_slot)
                        } else if *ret_ty == TyKind::Float64 {
                            let dst = self.new_temp(TyKind::Float64);
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_get_data_f64".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Float64,
                                },
                            ));
                            MirOperand::Local(dst)
                        } else if is_scalar_nullable(ret_ty) {
                            let tag_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                tag_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_get_tag".to_string(),
                                    args: vec![obj.clone(), idx.clone()],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let raw_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                raw_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_get_data".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let dst =
                                self.normalize_scalar_nullable_from_tag(raw_tmp, tag_tmp, ret_ty);
                            MirOperand::Local(dst)
                        } else if *ret_ty == TyKind::Any {
                            let (dst, tag_tmp) = self.alloc_owned_any_temp_pair();
                            self.emit(MirStmt::Assign(
                                tag_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_get_tag".to_string(),
                                    args: vec![obj.clone(), idx.clone()],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_get_data".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            MirOperand::Local(dst)
                        } else {
                            let dst = self.new_temp(ret_ty.clone());
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_get_data".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            MirOperand::Local(dst)
                        }
                    }
                }
            }
            HirExpr::SliceGet {
                object,
                start,
                end,
                obj_ty,
            } => {
                let obj = self.lower_expr(object);
                let s = self.lower_expr(start);
                let e = self.lower_expr(end);
                if *obj_ty == TyKind::String {
                    let tmp = self.new_arc_temp(TyKind::String);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_str_byte_slice".to_string(),
                            args: vec![obj, s, e],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    return MirOperand::Local(tmp);
                }
                let res_ty = if obj_ty.is_list() {
                    obj_ty.clone()
                } else {
                    TyKind::untyped_list()
                };
                let tmp = self.new_arc_temp(res_ty);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_slice".to_string(),
                        args: vec![obj, s, e],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            HirExpr::ClosureCreate {
                func_name,
                captures,
            } => {
                let tmp = self.new_arc_temp(TyKind::Closure);
                let func_addr = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    func_addr,
                    MirRValue::FuncAddr(func_name.clone()),
                ));
                let num_caps = captures.len() as i64;
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_closure_new".to_string(),
                        args: vec![MirOperand::Local(func_addr), MirOperand::ConstInt(num_caps)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                // Set captured values (with ARC tags so heap captures are properly retained/released)
                let dummy = self.new_temp(TyKind::Int64);
                for (i, (cap_name, cap_ty)) in captures.iter().enumerate() {
                    let is_weak_cap = self
                        .func_weak_captures
                        .get(func_name)
                        .is_some_and(|set| set.contains(&i))
                        || self
                            .named_locals
                            .get(cap_name)
                            .is_some_and(|id| self.weak_local_set.contains(id))
                        || self
                            .current_capture_indices
                            .get(cap_name)
                            .is_some_and(|idx| self.current_weak_capture_indices.contains(idx));
                    if is_weak_cap {
                        let mut temp_weak_cb = None;
                        let mut temp_strong_obj = None;
                        let cb_op = if let Some(&local) = self.named_locals.get(cap_name) {
                            if self.weak_local_set.contains(&local) {
                                MirOperand::Local(local)
                            } else {
                                let arg_ty = self.operand_ty(&MirOperand::Local(local));
                                let new_cb = self.new_temp(TyKind::Int64);
                                self.emit(MirStmt::Assign(
                                    new_cb,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_weak_downgrade".to_string(),
                                        args: vec![MirOperand::Local(local)],
                                        arg_types: vec![arg_ty],
                                        ret_ty: TyKind::Int64,
                                    },
                                ));
                                temp_weak_cb = Some(new_cb);
                                MirOperand::Local(new_cb)
                            }
                        } else if let Some(&outer_idx) = self.current_capture_indices.get(cap_name)
                        {
                            let outer_env = self.named_locals.get("__env").copied().unwrap_or(0);
                            if self.current_weak_capture_indices.contains(&outer_idx) {
                                let cb_tmp = self.new_temp(TyKind::Int64);
                                self.emit(MirStmt::Assign(
                                    cb_tmp,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_closure_get_env".to_string(),
                                        args: vec![
                                            MirOperand::Local(outer_env),
                                            MirOperand::ConstInt(outer_idx as i64),
                                        ],
                                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                                        ret_ty: TyKind::Int64,
                                    },
                                ));
                                temp_weak_cb = Some(cb_tmp);
                                MirOperand::Local(cb_tmp)
                            } else {
                                let obj_tmp = self.new_temp(TyKind::Int64);
                                self.emit(MirStmt::Assign(
                                    obj_tmp,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_closure_get_env".to_string(),
                                        args: vec![
                                            MirOperand::Local(outer_env),
                                            MirOperand::ConstInt(outer_idx as i64),
                                        ],
                                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                                        ret_ty: TyKind::Int64,
                                    },
                                ));
                                let cb_tmp = self.new_temp(TyKind::Int64);
                                self.emit(MirStmt::Assign(
                                    cb_tmp,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_weak_downgrade".to_string(),
                                        args: vec![MirOperand::Local(obj_tmp)],
                                        arg_types: vec![TyKind::Int64],
                                        ret_ty: TyKind::Int64,
                                    },
                                ));
                                temp_weak_cb = Some(cb_tmp);
                                temp_strong_obj = Some(obj_tmp);
                                MirOperand::Local(cb_tmp)
                            }
                        } else {
                            MirOperand::ConstInt(0)
                        };
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_closure_set_env".to_string(),
                                args: vec![
                                    MirOperand::Local(tmp),
                                    MirOperand::ConstInt(i as i64),
                                    cb_op,
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_closure_set_env_tag".to_string(),
                                args: vec![
                                    MirOperand::Local(tmp),
                                    MirOperand::ConstInt(i as i64),
                                    MirOperand::ConstInt(crate::runtime::TAG_WEAK),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        if let Some(cb_id) = temp_weak_cb {
                            self.emit(MirStmt::Assign(
                                dummy,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(crate::runtime::TAG_WEAK),
                                        MirOperand::Local(cb_id),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ));
                        }
                        if let Some(obj_id) = temp_strong_obj {
                            self.emit(MirStmt::Assign(
                                dummy,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                        MirOperand::Local(obj_id),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ));
                        }
                        continue;
                    }
                    let raw_cap_val = if let Some(&local) = self.named_locals.get(cap_name) {
                        MirOperand::Local(local)
                    } else {
                        MirOperand::ConstInt(0)
                    };
                    let mut temp_box = None;
                    let mut temp_coerced_list = None;
                    let (cap_val, cap_tag) =
                        if let Some(s_layout) = self.value_struct_layout(cap_ty) {
                            let b = self.emit_struct_box_temp(raw_cap_val, s_layout.type_id);
                            temp_box = Some(b);
                            (
                                MirOperand::Local(b),
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            )
                        } else {
                            let stored_cap_ty = self.operand_ty(&raw_cap_val);
                            let raw_cap_val = if *cap_ty == TyKind::Any {
                                let c = self
                                    .ensure_dynamic_if_typed_list(raw_cap_val.clone(), &stored_cap_ty);
                                if c != raw_cap_val {
                                    temp_coerced_list = Some(c.clone());
                                }
                                c
                            } else {
                                raw_cap_val
                            };
                            let cap_tag = if let Some(tag_local) =
                                self.dynamic_tag_for_operand(&raw_cap_val)
                            {
                                MirOperand::Local(tag_local)
                            } else if *cap_ty == TyKind::Any && stored_cap_ty != TyKind::Any {
                                MirOperand::ConstInt(stored_cap_ty.tag())
                            } else {
                                MirOperand::ConstInt(cap_ty.tag())
                            };
                            let cap_val = if self.operand_ty(&raw_cap_val) == TyKind::Float64 {
                                self.pack_float64_to_i64_bits(raw_cap_val)
                            } else if self.operand_ty(&raw_cap_val) == TyKind::Bool {
                                self.ensure_i64_from_bool(raw_cap_val)
                            } else {
                                raw_cap_val
                            };
                            (cap_val, cap_tag)
                        };
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_set_env".to_string(),
                            args: vec![
                                MirOperand::Local(tmp),
                                MirOperand::ConstInt(i as i64),
                                cap_val,
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_set_env_tag".to_string(),
                            args: vec![
                                MirOperand::Local(tmp),
                                MirOperand::ConstInt(i as i64),
                                cap_tag,
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    if let Some(b) = temp_box {
                        self.emit_release_temp_box(b);
                    }
                    if let Some(cl) = temp_coerced_list {
                        self.release_consumed_fresh_list_or_any_temp(&cl);
                    }
                }
                MirOperand::Local(tmp)
            }
            HirExpr::ClosureCall {
                closure,
                args,
                ret_ty,
            } => {
                let cls = self.lower_expr(closure);
                let mut temp_boxes = Vec::new();
                let mut pending_any_tags = Vec::new();
                let mut arg_vals: Vec<MirOperand> = Vec::with_capacity(args.len());
                let mut arg_types: Vec<TyKind> = Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    let aty = a.ty();
                    let want_any_tag = i + 1 < 32;
                    let (coerced, maybe_tag) = self.coerce_call_arg_with_any_tag(
                        a,
                        Some(&aty),
                        want_any_tag,
                        &mut temp_boxes,
                    );
                    if let Some(tag_op) = maybe_tag {
                        pending_any_tags.push(((i + 1) as i64, tag_op));
                    }
                    arg_vals.push(coerced);
                    arg_types.push(aty);
                }
                let call_ret_ty = if self.is_value_struct_ty(ret_ty) {
                    TyKind::Object
                } else {
                    ret_ty.clone()
                };
                if let Some(ret_layout) = self.value_struct_layout(ret_ty) {
                    let box_tmp = self.new_temp(TyKind::Object);
                    self.moved_locals.insert(box_tmp);
                    self.emit_set_any_arg_tags(pending_any_tags);
                    self.emit(MirStmt::Assign(
                        box_tmp,
                        MirRValue::ClosureCall {
                            closure: cls,
                            args: arg_vals,
                            arg_types,
                            ret_ty: call_ret_ty,
                        },
                    ));
                    for b in temp_boxes {
                        self.emit_release_temp_box(b);
                    }
                    let dst = self.emit_struct_stack_alloc(&ret_layout);
                    self.emit_struct_unbox(
                        MirOperand::Local(dst),
                        MirOperand::Local(box_tmp),
                        ret_layout.type_id,
                    );
                    self.emit_release_temp_box(box_tmp);
                    MirOperand::Local(dst)
                } else if call_ret_ty == TyKind::Any {
                    let (tmp, tag_tmp) = self.alloc_owned_any_temp_pair();
                    self.emit_set_any_arg_tags(pending_any_tags);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::ClosureCall {
                            closure: cls,
                            args: arg_vals,
                            arg_types,
                            ret_ty: call_ret_ty,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tag_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_take_any_ret_tag".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    for b in temp_boxes {
                        self.emit_release_temp_box(b);
                    }
                    MirOperand::Local(tmp)
                } else {
                    let tmp = self.new_arc_temp(if call_ret_ty == TyKind::Void {
                        TyKind::Int64
                    } else {
                        call_ret_ty.clone()
                    });
                    self.emit_set_any_arg_tags(pending_any_tags);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::ClosureCall {
                            closure: cls,
                            args: arg_vals,
                            arg_types,
                            ret_ty: call_ret_ty,
                        },
                    ));
                    for b in temp_boxes {
                        self.emit_release_temp_box(b);
                    }
                    self.reconstruct_scalar_nullable_tag(tmp, ret_ty);
                    MirOperand::Local(tmp)
                }
            }
            HirExpr::CaptureGet { idx, ty } => {
                // __env is the first param (local 0 in closure body)
                let env = if let Some(&local) = self.named_locals.get("__env") {
                    MirOperand::Local(local)
                } else {
                    MirOperand::ConstInt(0)
                };
                if self.current_weak_capture_indices.contains(idx) {
                    let cb_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        cb_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_get_env".to_string(),
                            args: vec![env, MirOperand::ConstInt(*idx as i64)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let load_ty = if self.is_arc_pointer_ty(ty) {
                        ty.clone()
                    } else {
                        self.current_weak_capture_tys
                            .get(idx)
                            .cloned()
                            .unwrap_or(TyKind::Object)
                    };
                    let dst = self.new_arc_temp(load_ty.clone());
                    self.pending_ephemeral_arc_temps.push(dst);
                    self.emit(MirStmt::Assign(
                        dst,
                        MirRValue::RuntimeCall {
                            func: "talqor_weak_load".to_string(),
                            args: vec![MirOperand::Local(cb_tmp)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: load_ty,
                        },
                    ));
                    let rel_dummy = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        rel_dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_release".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_WEAK),
                                MirOperand::Local(cb_tmp),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    if *ty == TyKind::Bool {
                        let btmp = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            btmp,
                            MirRValue::BinaryOp(
                                BinaryOp::Ne,
                                MirOperand::Local(dst),
                                MirOperand::ConstInt(0),
                                TyKind::Bool,
                            ),
                        ));
                        return MirOperand::Local(btmp);
                    }
                    return MirOperand::Local(dst);
                }
                if let Some(s_layout) = self.value_struct_layout(ty) {
                    let box_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        box_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_get_env".to_string(),
                            args: vec![env, MirOperand::ConstInt(*idx as i64)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let dst_slot = self.emit_struct_stack_alloc(&s_layout);
                    self.emit_struct_unbox(
                        MirOperand::Local(dst_slot),
                        MirOperand::Local(box_tmp),
                        s_layout.type_id,
                    );
                    self.emit_release_temp_box(box_tmp);
                    MirOperand::Local(dst_slot)
                } else if *ty == TyKind::Float64 {
                    let raw = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        raw,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_get_env".to_string(),
                            args: vec![env, MirOperand::ConstInt(*idx as i64)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let ftmp = self.new_temp(TyKind::Float64);
                    self.emit(MirStmt::Assign(
                        ftmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_float_cast".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                                MirOperand::Local(raw),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Float64,
                        },
                    ));
                    MirOperand::Local(ftmp)
                } else if *ty == TyKind::Bool {
                    let raw = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        raw,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_get_env".to_string(),
                            args: vec![env, MirOperand::ConstInt(*idx as i64)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let btmp = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        btmp,
                        MirRValue::BinaryOp(
                            BinaryOp::Ne,
                            MirOperand::Local(raw),
                            MirOperand::ConstInt(0),
                            TyKind::Bool,
                        ),
                    ));
                    MirOperand::Local(btmp)
                } else {
                    let tmp = self.new_arc_temp(ty.clone());
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_get_env".to_string(),
                            args: vec![env, MirOperand::ConstInt(*idx as i64)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    self.reconstruct_scalar_nullable_tag(tmp, ty);
                    MirOperand::Local(tmp)
                }
            }
            HirExpr::ModuleConstGet { slot_key, ty } => {
                if let Some(s_layout) = self.value_struct_layout(ty) {
                    let box_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        box_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_get".to_string(),
                            args: vec![MirOperand::ConstInt(*slot_key)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let dst_slot = self.emit_struct_stack_alloc(&s_layout);
                    self.emit_struct_unbox(
                        MirOperand::Local(dst_slot),
                        MirOperand::Local(box_tmp),
                        s_layout.type_id,
                    );
                    self.emit_release_temp_box(box_tmp);
                    MirOperand::Local(dst_slot)
                } else if *ty == TyKind::Float64 {
                    let raw = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        raw,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_get".to_string(),
                            args: vec![MirOperand::ConstInt(*slot_key)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let ftmp = self.new_temp(TyKind::Float64);
                    self.emit(MirStmt::Assign(
                        ftmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_float_cast".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                                MirOperand::Local(raw),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Float64,
                        },
                    ));
                    MirOperand::Local(ftmp)
                } else if *ty == TyKind::Bool {
                    let raw = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        raw,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_get".to_string(),
                            args: vec![MirOperand::ConstInt(*slot_key)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let btmp = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        btmp,
                        MirRValue::BinaryOp(
                            BinaryOp::Ne,
                            MirOperand::Local(raw),
                            MirOperand::ConstInt(0),
                            TyKind::Bool,
                        ),
                    ));
                    MirOperand::Local(btmp)
                } else if is_scalar_nullable(ty) {
                    let tag_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        tag_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_get_tag".to_string(),
                            args: vec![MirOperand::ConstInt(*slot_key)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let raw_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        raw_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_get".to_string(),
                            args: vec![MirOperand::ConstInt(*slot_key)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let dst = self.normalize_scalar_nullable_from_tag(raw_tmp, tag_tmp, ty);
                    MirOperand::Local(dst)
                } else if *ty == TyKind::Any {
                    let (dst, tag_tmp) = self.alloc_owned_any_temp_pair();
                    self.emit(MirStmt::Assign(
                        tag_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_get_tag".to_string(),
                            args: vec![MirOperand::ConstInt(*slot_key)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        dst,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_get".to_string(),
                            args: vec![MirOperand::ConstInt(*slot_key)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    MirOperand::Local(dst)
                } else if self.is_arc_pointer_ty(ty) {
                    let dst = self.new_arc_temp(ty.clone());
                    self.emit(MirStmt::Assign(
                        dst,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_get".to_string(),
                            args: vec![MirOperand::ConstInt(*slot_key)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    MirOperand::Local(dst)
                } else {
                    let dst = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        dst,
                        MirRValue::RuntimeCall {
                            func: "talqor_module_const_get".to_string(),
                            args: vec![MirOperand::ConstInt(*slot_key)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    MirOperand::Local(dst)
                }
            }
            HirExpr::LenCall { arg, arg_ty } => {
                let val = self.lower_expr(arg);
                let tmp = self.new_temp(TyKind::Int64);
                if matches!(arg_ty, TyKind::List(_)) {
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_list_len".to_string(),
                            args: vec![val],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                } else {
                    let tag = if let Some(tag_local) = self.dynamic_tag_for_operand(&val) {
                        MirOperand::Local(tag_local)
                    } else {
                        MirOperand::ConstInt(arg_ty.tag())
                    };
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_len".to_string(),
                            args: vec![tag, val],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                }
                MirOperand::Local(tmp)
            }
            HirExpr::RangeCall { start, stop, step } => {
                let s = self.lower_expr(start);
                let e = self.lower_expr(stop);
                let st = self.lower_expr(step);
                let tmp = self.new_arc_temp(TyKind::Iterator);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_range".to_string(),
                        args: vec![s, e, st],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            HirExpr::TypeOfCall { arg, arg_ty } => {
                let val = self.lower_expr(arg);
                let tag = if let Some(tag_local) = self.dynamic_tag_for_operand(&val) {
                    MirOperand::Local(tag_local)
                } else {
                    MirOperand::ConstInt(arg_ty.tag())
                };
                let tmp = self.new_arc_temp(TyKind::String);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_type_of".to_string(),
                        args: vec![tag],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            HirExpr::IntCastCall { arg, arg_ty } => {
                let raw_val = self.lower_expr(arg);
                let tag = if let Some(tag_local) = self.dynamic_tag_for_operand(&raw_val) {
                    MirOperand::Local(tag_local)
                } else {
                    MirOperand::ConstInt(arg_ty.tag())
                };
                let val = if self.operand_ty(&raw_val) == TyKind::Float64 {
                    self.pack_float64_to_i64_bits(raw_val)
                } else {
                    raw_val
                };
                let tmp = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_int_cast".to_string(),
                        args: vec![tag, val],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            HirExpr::FloatCastCall { arg, arg_ty } => {
                let raw_val = self.lower_expr(arg);
                if self.dynamic_tag_for_operand(&raw_val).is_none()
                    && self.operand_ty(&raw_val) == TyKind::Float64
                {
                    return raw_val;
                }
                let tag = if let Some(tag_local) = self.dynamic_tag_for_operand(&raw_val) {
                    MirOperand::Local(tag_local)
                } else {
                    MirOperand::ConstInt(arg_ty.tag())
                };
                let tmp = self.new_temp(TyKind::Float64);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_float_cast".to_string(),
                        args: vec![tag, raw_val],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            HirExpr::BitCast { expr: inner, ty } => {
                let inner_ty = inner.ty();
                let inner_op = self.lower_expr(inner);
                if let Some(dst_layout) = self.value_struct_layout(ty) {
                    if self.is_value_struct_ty(&inner_ty)
                        && self.is_value_struct_ty(&self.operand_ty(&inner_op))
                    {
                        inner_op
                    } else {
                        let dst_slot = self.emit_struct_stack_alloc(&dst_layout);
                        self.emit_struct_unbox(
                            MirOperand::Local(dst_slot),
                            inner_op.clone(),
                            dst_layout.type_id,
                        );
                        if matches!(inner.as_ref(), HirExpr::ClosureCall { .. })
                            && matches!(
                                inner_op,
                                MirOperand::Local(id)
                                    if self.temp_locals.contains(&id)
                                        && !self.moved_locals.contains(&id)
                                        && self.locals[id as usize].ty == TyKind::Int64
                            )
                        {
                            if let MirOperand::Local(id) = inner_op {
                                self.moved_locals.insert(id);
                                self.emit_release_temp_box(id);
                            }
                        } else {
                            self.release_fresh_boxed_any_or_arc_temp(&inner_op, &inner_ty);
                        }
                        MirOperand::Local(dst_slot)
                    }
                } else if let Some(src_layout) = self.value_struct_layout(&inner_ty) {
                    if *ty == TyKind::Any {
                        let box_obj =
                            self.emit_struct_box_owned(inner_op, &src_layout, TyKind::Object);
                        let dst = self.new_temp(TyKind::Any);
                        self.borrowed_temps.insert(dst);
                        let tag_tmp = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            tag_tmp,
                            MirRValue::Use(MirOperand::ConstInt(crate::runtime::TAG_OBJECT)),
                        ));
                        self.tagged_locals.insert(dst, tag_tmp);
                        self.emit(MirStmt::Assign(
                            dst,
                            MirRValue::Use(MirOperand::Local(box_obj)),
                        ));
                        MirOperand::Local(dst)
                    } else {
                        let box_ty = if self.is_arc_pointer_ty(ty) {
                            ty.clone()
                        } else {
                            TyKind::Object
                        };
                        let dst = self.emit_struct_box_owned(inner_op, &src_layout, box_ty);
                        MirOperand::Local(dst)
                    }
                } else if ty.is_float() {
                    if self.dynamic_tag_for_operand(&inner_op).is_none()
                        && self.operand_ty(&inner_op) == TyKind::Float64
                    {
                        inner_op
                    } else {
                        self.ensure_float64(inner_op, inner)
                    }
                } else if *ty == TyKind::Bool {
                    if self.operand_ty(&inner_op) == TyKind::Bool {
                        inner_op
                    } else {
                        let dst = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            dst,
                            MirRValue::BinaryOp(
                                BinaryOp::Ne,
                                inner_op,
                                MirOperand::ConstInt(0),
                                TyKind::Bool,
                            ),
                        ));
                        MirOperand::Local(dst)
                    }
                } else if is_scalar_nullable(ty) {
                    let (coerced, tag_op) =
                        self.coerce_scalar_nullable_value(inner_op, inner, ty);
                    let dst = self.new_temp(ty.clone());
                    let tag_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(tag_tmp, MirRValue::Use(tag_op)));
                    self.tagged_locals.insert(dst, tag_tmp);
                    self.emit(MirStmt::Assign(dst, MirRValue::Use(coerced.clone())));
                    self.zero_moved_temp_in_loop(&coerced);
                    MirOperand::Local(dst)
                } else if matches!(ty.non_null(), TyKind::List(_)) {
                    let consume_erased_closure = matches!(
                        inner.as_ref(),
                        HirExpr::ClosureCall { .. }
                    ) && inner_ty == TyKind::Int64;
                    if consume_erased_closure {
                        self.coerce_list_representation_with_mode(
                            inner_op,
                            &TyKind::Any,
                            ty,
                            true,
                        )
                    } else {
                        let coerced =
                            self.coerce_list_representation(inner_op.clone(), &inner_ty, ty);
                        if coerced != inner_op || *ty == self.operand_ty(&coerced) {
                            coerced
                        } else {
                            self.prepare_owned_value(&coerced, ty);
                            let dst = self.new_arc_temp(ty.clone());
                            self.emit(MirStmt::Assign(dst, MirRValue::Use(coerced.clone())));
                            self.zero_moved_temp_in_loop(&coerced);
                            MirOperand::Local(dst)
                        }
                    }
                } else if *ty == self.operand_ty(&inner_op) && *ty != TyKind::Any {
                    inner_op
                } else {
                    let inner_op = if *ty == TyKind::Any {
                        self.ensure_dynamic_if_typed_list(inner_op, &inner_ty)
                    } else {
                        inner_op
                    };
                    let tag_for_any = if *ty == TyKind::Any {
                        Some(self.value_tag_operand(&inner_op, inner))
                    } else {
                        None
                    };
                    let coerced = if self.operand_ty(&inner_op) == TyKind::Float64 {
                        self.pack_float64_to_i64_bits(inner_op)
                    } else if self.operand_ty(&inner_op) == TyKind::Bool {
                        self.ensure_i64_from_bool(inner_op)
                    } else {
                        inner_op
                    };
                    self.prepare_owned_value(&coerced, ty);
                    let dst = self.new_arc_temp(ty.clone());
                    if *ty == TyKind::Any {
                        let moved_owned_any = match &coerced {
                            MirOperand::Local(cid)
                                if self.temp_locals.contains(cid)
                                    && !self.moved_locals.contains(cid)
                                    && !self.borrowed_temps.contains(cid)
                                    && self.locals[*cid as usize].ty == TyKind::Any =>
                            {
                                self.moved_locals.insert(*cid);
                                true
                            }
                            _ => false,
                        };
                        if !moved_owned_any {
                            self.borrowed_temps.insert(dst);
                        }
                    }
                    if let Some(tag_op) = tag_for_any {
                        let tag_tmp = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(tag_tmp, MirRValue::Use(tag_op)));
                        self.tagged_locals.insert(dst, tag_tmp);
                    }
                    self.emit(MirStmt::Assign(dst, MirRValue::Use(coerced.clone())));
                    self.zero_moved_temp_in_loop(&coerced);
                    MirOperand::Local(dst)
                }
            }
            HirExpr::AppendCall {
                list,
                item,
                item_ty,
            } => {
                let list_val = self.lower_expr(list);
                let item_val = self.lower_expr(item);
                let tmp = self.new_temp(TyKind::Int64);
                let list_ty = list.ty();
                if let TyKind::List(ref elem_ty) = list_ty {
                    let storage = self.classify_list_elem_storage(elem_ty);
                    if !storage.is_dynamic() {
                        match storage {
                            MirListElemStorage::UnboxedI64 { .. } => {
                                let ival = if self.operand_ty(&item_val) == TyKind::Bool {
                                    self.ensure_i64_from_bool(item_val)
                                } else {
                                    item_val
                                };
                                self.emit(MirStmt::Assign(
                                    tmp,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_typed_list_push_i64".to_string(),
                                        args: vec![list_val, ival],
                                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                            }
                            MirListElemStorage::UnboxedBool => {
                                let bval = self.ensure_i64_from_bool(item_val);
                                self.emit(MirStmt::Assign(
                                    tmp,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_typed_list_push_i64".to_string(),
                                        args: vec![list_val, bval],
                                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                            }
                            MirListElemStorage::UnboxedF64 => {
                                let fval = self.ensure_float64(item_val, item);
                                self.emit(MirStmt::Assign(
                                    tmp,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_typed_list_push_f64".to_string(),
                                        args: vec![list_val, fval],
                                        arg_types: vec![TyKind::Int64, TyKind::Float64],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                            }
                            MirListElemStorage::UnboxedBoxedValueStruct(s_layout) => {
                                let box_tmp = self.emit_struct_box_temp(item_val, s_layout.type_id);
                                self.emit(MirStmt::Assign(
                                    tmp,
                                    MirRValue::RuntimeCall {
                                        func: "talqor_typed_list_push_ptr".to_string(),
                                        args: vec![
                                            list_val,
                                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                            MirOperand::Local(box_tmp),
                                            MirOperand::ConstInt(0),
                                        ],
                                        arg_types: vec![
                                            TyKind::Int64,
                                            TyKind::Int64,
                                            TyKind::Int64,
                                            TyKind::Int64,
                                        ],
                                        ret_ty: TyKind::Void,
                                    },
                                ));
                            }
                            MirListElemStorage::UnboxedArcPtr { tag } => {
                                let actual_item_ty = item.ty();
                                if let Some(s_layout) = self
                                    .value_struct_layout(item_ty)
                                    .or_else(|| self.value_struct_layout(&actual_item_ty))
                                {
                                    let box_tmp =
                                        self.emit_struct_box_temp(item_val, s_layout.type_id);
                                    self.emit(MirStmt::Assign(
                                        tmp,
                                        MirRValue::RuntimeCall {
                                            func: "talqor_typed_list_push_ptr".to_string(),
                                            args: vec![
                                                list_val,
                                                MirOperand::ConstInt(tag),
                                                MirOperand::Local(box_tmp),
                                                MirOperand::ConstInt(0),
                                            ],
                                            arg_types: vec![
                                                TyKind::Int64,
                                                TyKind::Int64,
                                                TyKind::Int64,
                                                TyKind::Int64,
                                            ],
                                            ret_ty: TyKind::Void,
                                        },
                                    ));
                                } else {
                                    let raw_item = if matches!(elem_ty.non_null(), TyKind::List(_))
                                    {
                                        self.coerce_list_representation(
                                            item_val,
                                            &actual_item_ty,
                                            elem_ty,
                                        )
                                    } else {
                                        item_val
                                    };
                                    let elide_temp = if list_val != raw_item {
                                        match &raw_item {
                                            MirOperand::Local(id)
                                                if self.is_fresh_unmoved_arc_temp(*id, tag) =>
                                            {
                                                Some(*id)
                                            }
                                            _ => None,
                                        }
                                    } else {
                                        None
                                    };
                                    if let Some(temp_id) = elide_temp {
                                        self.emit(MirStmt::Assign(
                                            tmp,
                                            MirRValue::RuntimeCall {
                                                func: "talqor_typed_list_push_ptr".to_string(),
                                                args: vec![
                                                    list_val,
                                                    MirOperand::ConstInt(tag),
                                                    raw_item,
                                                    MirOperand::ConstInt(0),
                                                ],
                                                arg_types: vec![
                                                    TyKind::Int64,
                                                    TyKind::Int64,
                                                    TyKind::Int64,
                                                    TyKind::Int64,
                                                ],
                                                ret_ty: TyKind::Void,
                                            },
                                        ));
                                        self.moved_locals.insert(temp_id);
                                        self.zero_moved_temp_in_loop(&MirOperand::Local(temp_id));
                                    } else {
                                        let retain_new =
                                            if matches!(raw_item, MirOperand::ConstInt(0)) {
                                                0
                                            } else {
                                                1
                                            };
                                        self.emit(MirStmt::Assign(
                                            tmp,
                                            MirRValue::RuntimeCall {
                                                func: "talqor_typed_list_push_ptr".to_string(),
                                                args: vec![
                                                    list_val,
                                                    MirOperand::ConstInt(tag),
                                                    raw_item.clone(),
                                                    MirOperand::ConstInt(retain_new),
                                                ],
                                                arg_types: vec![
                                                    TyKind::Int64,
                                                    TyKind::Int64,
                                                    TyKind::Int64,
                                                    TyKind::Int64,
                                                ],
                                                ret_ty: TyKind::Void,
                                            },
                                        ));
                                        if let MirOperand::Local(temp_id) = raw_item {
                                            if self.is_fresh_unmoved_arc_temp(temp_id, tag) {
                                                let rel_dummy = self.new_temp(TyKind::Int64);
                                                self.emit(MirStmt::Assign(
                                                    rel_dummy,
                                                    MirRValue::RuntimeCall {
                                                        func: "talqor_arc_release".to_string(),
                                                        args: vec![
                                                            MirOperand::ConstInt(tag),
                                                            MirOperand::Local(temp_id),
                                                        ],
                                                        arg_types: vec![
                                                            TyKind::Int64,
                                                            TyKind::Int64,
                                                        ],
                                                        ret_ty: TyKind::Void,
                                                    },
                                                ));
                                                self.moved_locals.insert(temp_id);
                                                self.zero_moved_temp_in_loop(&MirOperand::Local(
                                                    temp_id,
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                            MirListElemStorage::TaggedDynamicOrScalarNullable => unreachable!(),
                        }
                        return MirOperand::Local(tmp);
                    }
                }
                if let Some(s_layout) = self
                    .value_struct_layout(item_ty)
                    .or_else(|| self.value_struct_layout(&item.ty()))
                {
                    let box_tmp = self.emit_struct_box_temp(item_val, s_layout.type_id);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_append".to_string(),
                            args: vec![
                                list_val,
                                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                MirOperand::Local(box_tmp),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit_release_temp_box(box_tmp);
                    return MirOperand::Local(tmp);
                }
                let is_any_list = matches!(
                    list_ty,
                    TyKind::List(ref elem_ty) if **elem_ty == TyKind::Any
                );
                if is_any_list
                    && *item_ty == TyKind::Float64
                    && self.dynamic_tag_for_operand(&item_val).is_none()
                    && self.operand_ty(&item_val) == TyKind::Float64
                {
                    let fval = self.ensure_float64(item_val, item);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_list_push_f64".to_string(),
                            args: vec![list_val, fval],
                            arg_types: vec![TyKind::Int64, TyKind::Float64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                } else if let TyKind::List(ref elem_ty) = list_ty {
                    if is_scalar_nullable(elem_ty) {
                        let (coerced_val, tag) =
                            self.coerce_scalar_nullable_value(item_val, item, elem_ty);
                        self.emit(MirStmt::Assign(
                            tmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_append".to_string(),
                                args: vec![list_val, tag, coerced_val],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    } else {
                        let actual_item_ty = item.ty();
                        let mut temp_coerced_list = None;
                        let item_val = {
                            let c = self
                                .ensure_dynamic_if_typed_list(item_val.clone(), &actual_item_ty);
                            if c != item_val {
                                temp_coerced_list = Some(c.clone());
                            }
                            c
                        };
                        let tag = self.value_tag_operand(&item_val, item);
                        let packed = if self.operand_ty(&item_val) == TyKind::Float64 {
                            self.pack_float64_to_i64_bits(item_val)
                        } else {
                            item_val
                        };
                        self.emit(MirStmt::Assign(
                            tmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_append".to_string(),
                                args: vec![list_val, tag, packed],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        if let Some(cl) = temp_coerced_list {
                            self.release_consumed_fresh_list_or_any_temp(&cl);
                        }
                    }
                } else {
                    let actual_item_ty = item.ty();
                    let mut temp_coerced_list = None;
                    let item_val = {
                        let c =
                            self.ensure_dynamic_if_typed_list(item_val.clone(), &actual_item_ty);
                        if c != item_val {
                            temp_coerced_list = Some(c.clone());
                        }
                        c
                    };
                    let tag = self.value_tag_operand(&item_val, item);
                    let packed = if self.operand_ty(&item_val) == TyKind::Float64 {
                        self.pack_float64_to_i64_bits(item_val)
                    } else {
                        item_val
                    };
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_append".to_string(),
                            args: vec![list_val, tag, packed],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    if let Some(cl) = temp_coerced_list {
                        self.release_consumed_fresh_list_or_any_temp(&cl);
                    }
                }
                MirOperand::Local(tmp)
            }
            HirExpr::RuntimeIntrinsic {
                func,
                args,
                arg_types,
                ret_ty,
            } => {
                let mut arg_vals: Vec<MirOperand> = Vec::with_capacity(args.len());
                let mut abi_arg_types: Vec<TyKind> = Vec::with_capacity(arg_types.len());
                for (i, a) in args.iter().enumerate() {
                    let raw = self.lower_expr(a);
                    let expected_ty = arg_types.get(i).cloned().unwrap_or(TyKind::Int64);
                    if expected_ty == TyKind::Float64 {
                        arg_vals.push(self.ensure_float64(raw, a));
                        abi_arg_types.push(TyKind::Float64);
                    } else if self.operand_ty(&raw) == TyKind::Bool {
                        arg_vals.push(self.ensure_i64_from_bool(raw));
                        abi_arg_types.push(TyKind::Int64);
                    } else {
                        arg_vals.push(raw);
                        abi_arg_types.push(TyKind::Int64);
                    }
                }
                let call_ret_ty = if *ret_ty == TyKind::Void || *ret_ty == TyKind::Float64 {
                    ret_ty.clone()
                } else {
                    TyKind::Int64
                };
                if *ret_ty == TyKind::Any {
                    let (tmp, tag_tmp) = self.alloc_owned_any_temp_pair();
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: func.clone(),
                            args: arg_vals,
                            arg_types: abi_arg_types,
                            ret_ty: call_ret_ty,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tag_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_take_any_ret_tag".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    return MirOperand::Local(tmp);
                }
                if *ret_ty == TyKind::Bool {
                    let raw_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        raw_tmp,
                        MirRValue::RuntimeCall {
                            func: func.clone(),
                            args: arg_vals,
                            arg_types: abi_arg_types,
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let btmp = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        btmp,
                        MirRValue::BinaryOp(
                            BinaryOp::Ne,
                            MirOperand::Local(raw_tmp),
                            MirOperand::ConstInt(0),
                            TyKind::Bool,
                        ),
                    ));
                    return MirOperand::Local(btmp);
                }
                let tmp = self.new_arc_temp(if matches!(ret_ty, TyKind::Void | TyKind::None) {
                    TyKind::Int64
                } else {
                    ret_ty.clone()
                });
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: func.clone(),
                        args: arg_vals,
                        arg_types: abi_arg_types,
                        ret_ty: call_ret_ty,
                    },
                ));
                self.reconstruct_scalar_nullable_tag(tmp, ret_ty);
                MirOperand::Local(tmp)
            }
            HirExpr::Await { task, ret_ty } => self.lower_await(task, ret_ty.clone()),
            HirExpr::RunTask { task, ret_ty } => self.lower_run_task(task, ret_ty.clone()),
        }
    }

    /// Lower `run_task(task_expr)` from sync code (ADR 0003 §8): drive
    /// the task via the scheduler, then pull out its typed inner result.
    /// Emits:
    ///
    ///   t = <task_expr>
    ///   _ = talqor_task_run(t)                 // blocking drive
    ///   result = talqor_task_get_result_i64|_f64(t)
    ///
    /// The task temp lives as a normal MirLocal of TyKind::Task, so the
    /// function-exit ARC cleanup releases it.
    fn lower_run_task(&mut self, task_expr: &HirExpr, ret_ty: TyKind) -> MirOperand {
        let task_val = self.lower_expr(task_expr);
        // Copy into a temp local so ARC cleanup sees it, transferring `+1` ownership
        // from fresh temps (or retaining named locals) to avoid double-release.
        let is_fresh_task_temp = matches!(
            task_val,
            MirOperand::Local(id)
                if self.temp_locals.contains(&id) && !self.moved_locals.contains(&id)
        );
        self.mark_moved_if_pointer_temp(&task_val, &TyKind::Task);
        let task_local = self.new_temp(TyKind::Task);
        self.emit(MirStmt::Assign(task_local, MirRValue::Use(task_val.clone())));
        if is_fresh_task_temp {
            self.zero_moved_temp_in_loop(&task_val);
        } else {
            let ret_dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                ret_dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_retain".to_string(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_TASK),
                        MirOperand::Local(task_local),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
        }

        let dummy = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_task_run".to_string(),
                args: vec![MirOperand::Local(task_local)],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));

        match ret_ty {
            TyKind::Float64 => {
                let tmp = self.new_temp(TyKind::Float64);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_result_f64".to_string(),
                        args: vec![MirOperand::Local(task_local)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            TyKind::None | TyKind::Void => MirOperand::ConstInt(0),
            _ => {
                if let Some(s_layout) = self.value_struct_layout(&ret_ty) {
                    let box_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        box_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_get_result_i64".to_string(),
                            args: vec![MirOperand::Local(task_local)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let dst_slot = self.emit_struct_stack_alloc(&s_layout);
                    self.emit_struct_unbox(
                        MirOperand::Local(dst_slot),
                        MirOperand::Local(box_tmp),
                        s_layout.type_id,
                    );
                    self.emit_release_temp_box(box_tmp);
                    MirOperand::Local(dst_slot)
                } else {
                    let tmp = self.new_temp(ret_ty.clone());
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_get_result_i64".to_string(),
                            args: vec![MirOperand::Local(task_local)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    self.reconstruct_scalar_nullable_tag(tmp, &ret_ty);
                    MirOperand::Local(tmp)
                }
            }
        }
    }

    /// Lower a statement-position `await expr` inside `f__resume` (ADR 0003
    /// §4). Emits the suspend + resume dance:
    ///
    ///   suspend:
    ///     child = <expr>
    ///     talqor_task_set_awaiting(self, child)
    ///     <spill all named locals>
    ///     talqor_task_set_state(self, S)
    ///     return TASK_PENDING
    ///   resume_S:          // target of state-dispatch when state == S
    ///     child = talqor_task_get_awaiting(self)
    ///     status = talqor_task_poll(child)
    ///     if status == PENDING goto pending_ret
    ///     if status == ERROR   goto error_ret
    ///     result = talqor_task_get_result_i64|_f64(child)
    ///     talqor_task_set_awaiting(self, 0)
    ///     <reload all named locals>
    ///     (fall through into the surrounding code with `result`)
    ///   pending_ret:
    ///     return TASK_PENDING
    ///   error_ret:
    ///     talqor_task_propagate_error(self)
    ///     return TASK_ERROR
    fn lower_await(&mut self, task_expr: &HirExpr, ret_ty: TyKind) -> MirOperand {
        if !self.is_async_resume {
            // HIR already emitted a diagnostic; just emit a zero as a
            // safe dummy value and evaluate the child for side effects.
            let _ = self.lower_expr(task_expr);
            return MirOperand::ConstInt(0);
        }
        let self_task = self
            .self_task_local
            .expect("async resume missing self_task");

        // 1. Evaluate the child task expression in the current block.
        //    Ownership of the resulting task is transferred to `self.awaiting`
        //    (set_awaiting does not retain), so mark the holding temp as moved
        //    to keep cleanup from double-releasing it on the PENDING return.
        let child_op = self.lower_expr(task_expr);
        self.mark_moved_if_pointer_temp(&child_op, &TyKind::Task);
        let dummy = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_task_set_awaiting".to_string(),
                args: vec![MirOperand::Local(self_task), child_op.clone()],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
        self.zero_moved_temp_in_loop(&child_op);

        // 2. Spill every named local into task slots.
        self.emit_spill_all();

        // 3. Allocate a state ID and remember the resume block for the
        //    dispatch prelude.
        let state_id = self.next_await_state;
        self.next_await_state += 1;
        let resume_block = self.new_block();
        self.resume_points.push((state_id, resume_block));

        // 4. set_state(self, state_id); return TASK_PENDING
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_task_set_state".to_string(),
                args: vec![MirOperand::Local(self_task), MirOperand::ConstInt(state_id)],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
        self.emit_weak_locals_exit_cleanup();
        self.set_terminator(
            self.current_block,
            MirTerminator::Return(MirOperand::ConstInt(crate::runtime::TASK_PENDING)),
        );

        // 5. Resume block: re-enter with state == state_id.
        self.current_block = resume_block;

        // Re-fetch the child task from task->awaiting. The child is owned by
        // `self.awaiting` and released via `set_awaiting(0)` once ready — this
        // local only borrows, so skip it in cleanup (no retain/release).
        let child_local = self.new_temp(TyKind::Task);
        self.moved_locals.insert(child_local);
        self.emit(MirStmt::Assign(
            child_local,
            MirRValue::RuntimeCall {
                func: "talqor_task_get_awaiting".to_string(),
                args: vec![MirOperand::Local(self_task)],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Task,
            },
        ));

        // status = talqor_task_poll(child)
        let status_local = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            status_local,
            MirRValue::RuntimeCall {
                func: "talqor_task_poll".to_string(),
                args: vec![MirOperand::Local(child_local)],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));

        // cmp_pending = (status == TASK_PENDING)
        let cmp_pending = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            cmp_pending,
            MirRValue::BinaryOp(
                BinaryOp::Eq,
                MirOperand::Local(status_local),
                MirOperand::ConstInt(crate::runtime::TASK_PENDING),
                TyKind::Bool,
            ),
        ));

        let pending_block = self.new_block();
        let not_pending_block = self.new_block();
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(cmp_pending),
                then_block: pending_block,
                else_block: not_pending_block,
            },
        );

        // pending_block: return TASK_PENDING (state stays at S, re-enter next poll)
        self.current_block = pending_block;
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_task_note_await_pending".to_string(),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Void,
            },
        ));
        self.set_terminator(
            pending_block,
            MirTerminator::Return(MirOperand::ConstInt(crate::runtime::TASK_PENDING)),
        );

        // not_pending_block: check for error vs ready
        self.current_block = not_pending_block;
        let cmp_error = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            cmp_error,
            MirRValue::BinaryOp(
                BinaryOp::Eq,
                MirOperand::Local(status_local),
                MirOperand::ConstInt(crate::runtime::TASK_ERROR),
                TyKind::Bool,
            ),
        ));
        let error_block = self.new_block();
        let ready_block = self.new_block();
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(cmp_error),
                then_block: error_block,
                else_block: ready_block,
            },
        );

        // error_block: propagate and return TASK_ERROR
        self.current_block = error_block;
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_task_note_await_error".to_string(),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Void,
            },
        ));
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_task_propagate_error".to_string(),
                args: vec![MirOperand::Local(self_task)],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
        self.set_terminator(
            error_block,
            MirTerminator::Return(MirOperand::ConstInt(crate::runtime::TASK_ERROR)),
        );

        // ready_block: fetch result, clear awaiting, reload locals, fall through.
        self.current_block = ready_block;
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_task_note_await_ready".to_string(),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Void,
            },
        ));
        let result_local = match ret_ty {
            TyKind::Float64 => {
                let tmp = self.new_temp(TyKind::Float64);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_result_f64".to_string(),
                        args: vec![MirOperand::Local(child_local)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ));
                tmp
            }
            TyKind::None | TyKind::Void => {
                // no-value await (e.g. timer_sleep)
                self.new_temp(TyKind::Int64)
            }
            _ => {
                if let Some(s_layout) = self.value_struct_layout(&ret_ty) {
                    let box_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        box_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_get_result_i64".to_string(),
                            args: vec![MirOperand::Local(child_local)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let dst_slot = self.emit_struct_stack_alloc(&s_layout);
                    self.emit_struct_unbox(
                        MirOperand::Local(dst_slot),
                        MirOperand::Local(box_tmp),
                        s_layout.type_id,
                    );
                    self.emit_release_temp_box(box_tmp);
                    dst_slot
                } else {
                    let tmp = self.new_temp(ret_ty.clone());
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_get_result_i64".to_string(),
                            args: vec![MirOperand::Local(child_local)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    self.reconstruct_scalar_nullable_tag(tmp, &ret_ty);
                    tmp
                }
            }
        };

        // Clear awaiting (this releases the child via ARC).
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_task_set_awaiting".to_string(),
                args: vec![MirOperand::Local(self_task), MirOperand::ConstInt(0)],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));

        // Reload every named local.
        self.emit_reload_all();

        MirOperand::Local(result_local)
    }

    fn emit_set_object_field(
        &mut self,
        obj_local: LocalId,
        field_idx: usize,
        target_ty: TyKind,
        val_expr: &HirExpr,
    ) {
        let dummy = self.new_temp(TyKind::Int64);
        let raw_val = self.lower_expr(val_expr);
        if target_ty == TyKind::Float64
            || (*target_ty.non_null() == TyKind::Float64
                && !val_expr.ty().is_nullable()
                && val_expr.ty() != TyKind::Any)
        {
            let fval = self.ensure_float64(raw_val, val_expr);
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_obj_set_f64".to_string(),
                    args: vec![
                        MirOperand::Local(obj_local),
                        MirOperand::ConstInt(field_idx as i64),
                        fval,
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
                    ret_ty: TyKind::Void,
                },
            ));
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_obj_set_tag".to_string(),
                    args: vec![
                        MirOperand::Local(obj_local),
                        MirOperand::ConstInt(field_idx as i64),
                        MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
            return;
        }

        let val_ty = val_expr.ty();
        let mut temp_box = None;
        let mut temp_coerced_list = None;
        let (packed, tag) = if is_scalar_nullable(&target_ty) {
            self.coerce_scalar_nullable_value(raw_val, val_expr, &target_ty)
        } else if let Some(s_layout) = self.value_struct_layout(&val_ty) {
            let b = self.emit_struct_box_temp(raw_val, s_layout.type_id);
            temp_box = Some(b);
            (
                MirOperand::Local(b),
                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
            )
        } else {
            let coerced_raw = if matches!(target_ty.non_null(), TyKind::List(_)) {
                let c = self.coerce_list_representation(raw_val.clone(), &val_ty, &target_ty);
                if c != raw_val {
                    temp_coerced_list = Some(c.clone());
                }
                c
            } else if target_ty == TyKind::Any {
                let c = self.ensure_dynamic_if_typed_list(raw_val.clone(), &val_ty);
                if c != raw_val {
                    temp_coerced_list = Some(c.clone());
                }
                c
            } else {
                raw_val
            };
            let tag = if val_ty == TyKind::None {
                MirOperand::ConstInt(crate::runtime::TAG_NONE)
            } else if target_ty == TyKind::Any {
                self.value_tag_operand(&coerced_raw, val_expr)
            } else {
                MirOperand::ConstInt(target_ty.tag())
            };
            let packed = if self.operand_ty(&coerced_raw) == TyKind::Float64 {
                self.pack_float64_to_i64_bits(coerced_raw)
            } else if self.operand_ty(&coerced_raw) == TyKind::Bool {
                self.ensure_i64_from_bool(coerced_raw)
            } else {
                coerced_raw
            };
            (packed, tag)
        };
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_obj_set".to_string(),
                args: vec![
                    MirOperand::Local(obj_local),
                    MirOperand::ConstInt(field_idx as i64),
                    packed,
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
        // Set tag (`talqor_obj_set_tag` retains heap values via `talqor_arc_retain`).
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_obj_set_tag".to_string(),
                args: vec![
                    MirOperand::Local(obj_local),
                    MirOperand::ConstInt(field_idx as i64),
                    tag,
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
        if let Some(b) = temp_box {
            self.emit_release_temp_box(b);
        }
        if let Some(cl) = temp_coerced_list {
            self.release_consumed_fresh_list_or_any_temp(&cl);
        }
    }

    fn lower_new_object(
        &mut self,
        class_name: &str,
        class_id: i64,
        is_structure: bool,
        num_fields: usize,
        args: &[HirExpr],
        has_init: bool,
    ) -> MirOperand {
        if let Some(layout) = self.type_layouts.get(class_name).cloned() {
            let tmp = if layout.is_structure {
                self.new_temp(TyKind::Class(class_name.to_string()))
            } else {
                self.new_arc_temp(TyKind::Class(class_name.to_string()))
            };
            if layout.is_structure {
                let slot_id = self.alloc_struct_slot_id();
                self.emit_struct_stack_alloc_into(tmp, slot_id, &layout);
            } else {
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: MirRuntimeIntrinsic::ObjAllocFixed
                            .runtime_name()
                            .to_string(),
                        args: vec![
                            MirOperand::ConstInt(layout.type_id),
                            MirOperand::ConstInt(layout.num_slots as i64),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
            }
            self.init_new_object_fields(
                tmp,
                class_name,
                layout.is_structure,
                num_fields,
                args,
                has_init,
                &layout,
            );
            return MirOperand::Local(tmp);
        }

        // Dynamic fallback when nominal layout metadata was omitted
        let tmp = if is_structure {
            self.new_temp(TyKind::Class(class_name.to_string()))
        } else {
            self.new_arc_temp(TyKind::Class(class_name.to_string()))
        };
        let create_func = if is_structure {
            "talqor_struct_new"
        } else {
            "talqor_obj_new"
        };
        self.emit(MirStmt::Assign(
            tmp,
            MirRValue::RuntimeCall {
                func: create_func.to_string(),
                args: vec![
                    MirOperand::ConstInt(class_id),
                    MirOperand::ConstInt(num_fields as i64),
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));

        let class_def = self.classes.get(class_name).cloned();

        if has_init {
            if let Some(ref cls) = class_def {
                for field in &cls.fields {
                    if let Some(ref default_expr) = field.default {
                        self.emit_set_object_field(
                            tmp,
                            field.index,
                            field.ty.clone(),
                            default_expr,
                        );
                    }
                }
            }
            let init_name = format!("{}__init", class_name);
            let init_sig = self.func_sigs.get(&init_name).cloned();
            let mut temp_boxes = Vec::new();
            let mut pending_any_tags = Vec::new();
            let mut call_args = vec![MirOperand::Local(tmp)];
            for (i, a) in args.iter().enumerate() {
                let target_pty = init_sig.as_ref().and_then(|s| s.get(i + 1));
                let want_any_tag = target_pty == Some(&TyKind::Any) && i + 1 < 32;
                let (coerced, maybe_tag) = self.coerce_call_arg_with_any_tag(
                    a,
                    target_pty,
                    want_any_tag,
                    &mut temp_boxes,
                );
                if let Some(tag_op) = maybe_tag {
                    pending_any_tags.push(((i + 1) as i64, tag_op));
                }
                call_args.push(coerced);
            }
            self.emit_set_any_arg_tags(pending_any_tags);
            let dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::Call {
                    func: init_name,
                    args: call_args,
                    ret_ty: TyKind::Void,
                },
            ));
            for b in temp_boxes {
                self.emit_release_temp_box(b);
            }
        } else {
            for i in 0..num_fields {
                let declared_ty = class_def
                    .as_ref()
                    .and_then(|c| c.fields.get(i))
                    .map(|f| f.ty.clone());
                if let Some(arg) = args.get(i) {
                    let target_ty = declared_ty.unwrap_or_else(|| arg.ty());
                    self.emit_set_object_field(tmp, i, target_ty, arg);
                } else if let Some(default_expr) = class_def
                    .as_ref()
                    .and_then(|c| c.fields.get(i))
                    .and_then(|f| f.default.as_ref())
                {
                    let target_ty = declared_ty.unwrap_or_else(|| default_expr.ty());
                    self.emit_set_object_field(tmp, i, target_ty, default_expr);
                }
            }
        }

        MirOperand::Local(tmp)
    }

    #[allow(clippy::too_many_arguments)]
    fn init_new_object_fields(
        &mut self,
        obj_local: LocalId,
        class_name: &str,
        is_stack_slot: bool,
        _num_fields: usize,
        args: &[HirExpr],
        has_init: bool,
        layout: &MirTypeLayout,
    ) {
        let class_def = self.classes.get(class_name).cloned();
        let find_default = |fidx: usize| -> Option<HirExpr> {
            class_def.as_ref().and_then(|cls| {
                cls.fields
                    .iter()
                    .find(|f| f.index == fidx)
                    .or_else(|| cls.fields.get(fidx))
                    .and_then(|f| f.default.clone())
            })
        };

        if has_init {
            for field_layout in &layout.fields {
                if let Some(default_expr) = find_default(field_layout.field_idx) {
                    if matches!(field_layout.storage, MirFieldStorageKind::WeakPtr)
                        && matches!(default_expr, HirExpr::NoneLit)
                        && !is_stack_slot
                    {
                        // Heap objects from `talqor_obj_alloc_meta` already zero-initialize weak slots to `0` (`none`).
                    } else {
                        self.emit_store_fixed_field(
                            MirOperand::Local(obj_local),
                            field_layout.byte_offset,
                            field_layout,
                            &default_expr,
                            0,
                        );
                    }
                } else {
                    self.emit_init_uninitialized_field(
                        MirOperand::Local(obj_local),
                        field_layout.byte_offset,
                        field_layout,
                        is_stack_slot,
                    );
                }
            }

            let init_name = format!("{}__init", class_name);
            let init_sig = self.func_sigs.get(&init_name).cloned();
            let mut temp_boxes = Vec::new();
            let mut pending_any_tags = Vec::new();
            let mut call_args = vec![MirOperand::Local(obj_local)];
            for (i, a) in args.iter().enumerate() {
                let target_pty = init_sig.as_ref().and_then(|s| s.get(i + 1));
                let want_any_tag = target_pty == Some(&TyKind::Any) && i + 1 < 32;
                let (coerced, maybe_tag) = self.coerce_call_arg_with_any_tag(
                    a,
                    target_pty,
                    want_any_tag,
                    &mut temp_boxes,
                );
                if let Some(tag_op) = maybe_tag {
                    pending_any_tags.push(((i + 1) as i64, tag_op));
                }
                call_args.push(coerced);
            }
            self.emit_set_any_arg_tags(pending_any_tags);
            let dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::Call {
                    func: init_name,
                    args: call_args,
                    ret_ty: TyKind::Void,
                },
            ));
            for b in temp_boxes {
                self.emit_release_temp_box(b);
            }
        } else {
            for field_layout in &layout.fields {
                let fidx = field_layout.field_idx;
                if let Some(arg_expr) = args.get(fidx) {
                    if matches!(field_layout.storage, MirFieldStorageKind::WeakPtr)
                        && matches!(arg_expr, HirExpr::NoneLit)
                        && !is_stack_slot
                    {
                        // Heap objects from `talqor_obj_alloc_meta` already zero-initialize weak slots to `0` (`none`).
                    } else {
                        self.emit_store_fixed_field(
                            MirOperand::Local(obj_local),
                            field_layout.byte_offset,
                            field_layout,
                            arg_expr,
                            0,
                        );
                    }
                } else if let Some(default_expr) = find_default(fidx) {
                    if matches!(field_layout.storage, MirFieldStorageKind::WeakPtr)
                        && matches!(default_expr, HirExpr::NoneLit)
                        && !is_stack_slot
                    {
                        // Heap objects from `talqor_obj_alloc_meta` already zero-initialize weak slots to `0` (`none`).
                    } else {
                        self.emit_store_fixed_field(
                            MirOperand::Local(obj_local),
                            field_layout.byte_offset,
                            field_layout,
                            &default_expr,
                            0,
                        );
                    }
                } else {
                    self.emit_init_uninitialized_field(
                        MirOperand::Local(obj_local),
                        field_layout.byte_offset,
                        field_layout,
                        is_stack_slot,
                    );
                }
            }
        }
    }

    fn emit_init_uninitialized_field(
        &mut self,
        base_op: MirOperand,
        total_offset: i64,
        field_layout: &MirFieldLayout,
        is_stack_slot: bool,
    ) {
        match &field_layout.storage {
            MirFieldStorageKind::ScalarNullable => {
                let sentinel = scalar_nullable_none_sentinel(&field_layout.ty)
                    .map(|(s, _)| s)
                    .unwrap_or(0);
                self.emit_mem_store_i64(
                    base_op.clone(),
                    total_offset,
                    MirOperand::ConstInt(sentinel),
                    0,
                );
                self.emit_mem_store_i64(
                    base_op,
                    total_offset + 8,
                    MirOperand::ConstInt(crate::runtime::TAG_NONE),
                    0,
                );
            }
            MirFieldStorageKind::DynamicAny => {
                if is_stack_slot {
                    let old_v = self.emit_mem_load_i64(base_op.clone(), total_offset, 0);
                    let old_t = self.emit_mem_load_i64(base_op.clone(), total_offset + 8, 0);
                    let dummy = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_release".to_string(),
                            args: vec![MirOperand::Local(old_t), MirOperand::Local(old_v)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit_mem_store_i64(
                        base_op.clone(),
                        total_offset,
                        MirOperand::ConstInt(0),
                        0,
                    );
                }
                self.emit_mem_store_i64(
                    base_op,
                    total_offset + 8,
                    MirOperand::ConstInt(crate::runtime::TAG_NONE),
                    0,
                );
            }
            MirFieldStorageKind::InlineStruct { struct_name, .. } => {
                if let Some(sub_layout) = self.type_layouts.get(struct_name).cloned() {
                    let sub_cls = self.classes.get(struct_name).cloned();
                    for sub_field in &sub_layout.fields {
                        let sub_default = sub_cls.as_ref().and_then(|cls| {
                            cls.fields
                                .iter()
                                .find(|f| f.index == sub_field.field_idx)
                                .or_else(|| cls.fields.get(sub_field.field_idx))
                                .and_then(|f| f.default.clone())
                        });
                        if let Some(def_expr) = sub_default {
                            self.emit_store_fixed_field(
                                base_op.clone(),
                                total_offset + sub_field.byte_offset,
                                sub_field,
                                &def_expr,
                                0,
                            );
                        } else {
                            self.emit_init_uninitialized_field(
                                base_op.clone(),
                                total_offset + sub_field.byte_offset,
                                sub_field,
                                is_stack_slot,
                            );
                        }
                    }
                }
            }
            MirFieldStorageKind::ScalarI64
            | MirFieldStorageKind::ScalarBool
            | MirFieldStorageKind::EnumPayload { .. } => {
                if is_stack_slot {
                    self.emit_mem_store_i64(base_op, total_offset, MirOperand::ConstInt(0), 0);
                }
            }
            MirFieldStorageKind::ScalarF64 => {
                if is_stack_slot {
                    self.emit_mem_store_f64(
                        base_op,
                        total_offset,
                        MirOperand::ConstFloat(0.0),
                        0,
                    );
                }
            }
            MirFieldStorageKind::ArcPtr { tag } => {
                if is_stack_slot {
                    self.emit_obj_store_ptr(
                        base_op,
                        total_offset,
                        *tag,
                        MirOperand::ConstInt(0),
                        0,
                        0,
                    );
                }
            }
            MirFieldStorageKind::WeakPtr => {
                if is_stack_slot {
                    self.emit_obj_store_ptr(
                        base_op,
                        total_offset,
                        crate::runtime::TAG_WEAK,
                        MirOperand::ConstInt(0),
                        0,
                        0,
                    );
                }
            }
        }
    }

    fn lower_print_from_args(&mut self, args: &[HirExpr]) {
        self.lower_print(args);
    }

    fn dynamic_tag_for_operand(&self, op: &MirOperand) -> Option<LocalId> {
        match op {
            MirOperand::Local(id) => self.tagged_locals.get(id).copied(),
            _ => None,
        }
    }

    fn value_tag_operand(&mut self, op: &MirOperand, expr: &HirExpr) -> MirOperand {
        if let Some(tag_local) = self.dynamic_tag_for_operand(op) {
            return MirOperand::Local(tag_local);
        }
        let expr_ty = expr.ty();
        if expr_ty.is_nullable() && self.is_arc_pointer_ty(&expr_ty) {
            if matches!(op, MirOperand::ConstInt(0)) {
                return MirOperand::ConstInt(crate::runtime::TAG_NONE);
            }
            let base_tag = expr_ty.tag();
            let is_null = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                is_null,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    op.clone(),
                    MirOperand::ConstInt(0),
                    TyKind::Bool,
                ),
            ));
            let is_null_i64 = self.ensure_i64_from_bool(MirOperand::Local(is_null));
            let delta = crate::runtime::TAG_NONE - base_tag;
            let scaled = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                scaled,
                MirRValue::BinaryOp(
                    BinaryOp::Mul,
                    is_null_i64,
                    MirOperand::ConstInt(delta),
                    TyKind::Int64,
                ),
            ));
            let out_tag = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                out_tag,
                MirRValue::BinaryOp(
                    BinaryOp::Add,
                    MirOperand::ConstInt(base_tag),
                    MirOperand::Local(scaled),
                    TyKind::Int64,
                ),
            ));
            return MirOperand::Local(out_tag);
        }
        if expr_ty != TyKind::Any {
            return MirOperand::ConstInt(expr_ty.tag());
        }
        let op_ty = self.operand_ty(op);
        if op_ty != TyKind::Any {
            return MirOperand::ConstInt(op_ty.tag());
        }
        match op {
            MirOperand::ConstInt(_) => MirOperand::ConstInt(crate::runtime::TAG_INT),
            MirOperand::ConstFloat(_) => MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
            MirOperand::ConstBool(_) => MirOperand::ConstInt(crate::runtime::TAG_BOOL),
            MirOperand::Local(_) => {
                let tag_tmp = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    tag_tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_infer_erased_any_tag".to_string(),
                        args: vec![op.clone()],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(tag_tmp)
            }
        }
    }

    /// Ensure an operand passed to a `Float64` vector slot (`talqor_vec_set` /
    /// `talqor_vec_push`) is an actual `Float64` value rather than an `Int64`
    /// that backends would bitwise-bitcast (or `LowVerifier` would reject).
    fn ensure_float64(&mut self, op: MirOperand, expr: &HirExpr) -> MirOperand {
        if self.dynamic_tag_for_operand(&op).is_none() && self.operand_ty(&op) == TyKind::Float64 {
            return op;
        }
        match op {
            MirOperand::ConstFloat(_) => op,
            MirOperand::ConstInt(n) => MirOperand::ConstFloat(n as f64),
            MirOperand::ConstBool(b) => MirOperand::ConstFloat(if b { 1.0 } else { 0.0 }),
            other => {
                let tag = self.value_tag_operand(&other, expr);
                let ftmp = self.new_temp(TyKind::Float64);
                self.emit(MirStmt::Assign(
                    ftmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_float_cast".to_string(),
                        args: vec![tag, other],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ));
                MirOperand::Local(ftmp)
            }
        }
    }

    /// Convert an operand to a heap `TalqorString`, dispatching on its runtime
    /// companion tag when `op` is a dynamically-tagged `for`-loop variable.
    fn ensure_string_expr(&mut self, op: MirOperand, expr: &HirExpr) -> MirOperand {
        if let Some(tag_local) = self.dynamic_tag_for_operand(&op) {
            let res = self.new_arc_temp(TyKind::String);
            let str_block = self.new_block();
            let check_float_block = self.new_block();
            let float_block = self.new_block();
            let check_bool_block = self.new_block();
            let bool_block = self.new_block();
            let check_none_block = self.new_block();
            let none_block = self.new_block();
            let int_block = self.new_block();
            let done_block = self.new_block();

            let is_str = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                is_str,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    MirOperand::Local(tag_local),
                    MirOperand::ConstInt(crate::runtime::TAG_STRING),
                    TyKind::Bool,
                ),
            ));
            self.set_terminator(
                self.current_block,
                MirTerminator::Branch {
                    cond: MirOperand::Local(is_str),
                    then_block: str_block,
                    else_block: check_float_block,
                },
            );

            self.current_block = str_block;
            self.emit(MirStmt::Assign(
                res,
                MirRValue::RuntimeCall {
                    func: "talqor_str_concat".to_string(),
                    args: vec![op.clone(), MirOperand::ConstInt(0)],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
            self.set_terminator(str_block, MirTerminator::Goto(done_block));

            self.current_block = check_float_block;
            let is_float = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                is_float,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    MirOperand::Local(tag_local),
                    MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                    TyKind::Bool,
                ),
            ));
            self.set_terminator(
                check_float_block,
                MirTerminator::Branch {
                    cond: MirOperand::Local(is_float),
                    then_block: float_block,
                    else_block: check_bool_block,
                },
            );

            self.current_block = float_block;
            let fval = self.new_temp(TyKind::Float64);
            self.emit(MirStmt::Assign(
                fval,
                MirRValue::RuntimeCall {
                    func: "talqor_float_cast".to_string(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                        op.clone(),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Float64,
                },
            ));
            self.emit(MirStmt::Assign(
                res,
                MirRValue::StrFromFloat(MirOperand::Local(fval)),
            ));
            self.set_terminator(float_block, MirTerminator::Goto(done_block));

            self.current_block = check_bool_block;
            let is_bool = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                is_bool,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    MirOperand::Local(tag_local),
                    MirOperand::ConstInt(crate::runtime::TAG_BOOL),
                    TyKind::Bool,
                ),
            ));
            self.set_terminator(
                check_bool_block,
                MirTerminator::Branch {
                    cond: MirOperand::Local(is_bool),
                    then_block: bool_block,
                    else_block: check_none_block,
                },
            );

            self.current_block = bool_block;
            self.emit(MirStmt::Assign(
                res,
                MirRValue::RuntimeCall {
                    func: "talqor_str_from_bool".to_string(),
                    args: vec![op.clone()],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
            self.set_terminator(bool_block, MirTerminator::Goto(done_block));

            self.current_block = check_none_block;
            let is_none = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                is_none,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    MirOperand::Local(tag_local),
                    MirOperand::ConstInt(crate::runtime::TAG_NONE),
                    TyKind::Bool,
                ),
            ));
            self.set_terminator(
                check_none_block,
                MirTerminator::Branch {
                    cond: MirOperand::Local(is_none),
                    then_block: none_block,
                    else_block: int_block,
                },
            );

            self.current_block = none_block;
            self.emit(MirStmt::Assign(
                res,
                MirRValue::StringLit("none".to_string()),
            ));
            self.set_terminator(none_block, MirTerminator::Goto(done_block));

            self.current_block = int_block;
            self.emit(MirStmt::Assign(res, MirRValue::StrFromInt(op)));
            self.set_terminator(int_block, MirTerminator::Goto(done_block));

            self.current_block = done_block;
            return MirOperand::Local(res);
        }
        self.ensure_string(op, expr.ty())
    }

    /// Reconstruct a companion runtime tag local (`TAG_NONE` vs `TAG_INT`/`TAG_FLOAT`/`TAG_BOOL`)
    /// from a scalar-nullable `i64` local's sentinel encoding across untagged boundaries
    /// (function params, function/method/closure returns, capture loads, async task slots/results).
    fn reconstruct_scalar_nullable_tag(
        &mut self,
        val_local: LocalId,
        ty: &TyKind,
    ) -> Option<LocalId> {
        let (sentinel, val_tag) = scalar_nullable_none_sentinel(ty)?;
        let is_none = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            is_none,
            MirRValue::BinaryOp(
                BinaryOp::Eq,
                MirOperand::Local(val_local),
                MirOperand::ConstInt(sentinel),
                TyKind::Bool,
            ),
        ));
        let is_none_i64 = self.ensure_i64_from_bool(MirOperand::Local(is_none));
        let delta = crate::runtime::TAG_NONE - val_tag;
        let scaled = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            scaled,
            MirRValue::BinaryOp(
                BinaryOp::Mul,
                is_none_i64,
                MirOperand::ConstInt(delta),
                TyKind::Int64,
            ),
        ));
        let tag_local = if let Some(&existing) = self.tagged_locals.get(&val_local) {
            existing
        } else {
            let tl = self.new_temp(TyKind::Int64);
            self.tagged_locals.insert(val_local, tl);
            tl
        };
        self.emit(MirStmt::Assign(
            tag_local,
            MirRValue::BinaryOp(
                BinaryOp::Add,
                MirOperand::ConstInt(val_tag),
                MirOperand::Local(scaled),
                TyKind::Int64,
            ),
        ));
        Some(tag_local)
    }

    /// Normalize a `(raw_data_local, tag_local)` pair loaded from a runtime container
    /// (`TalqorObject`, `TalqorList`, `TalqorTuple`, `TalqorDict`, `TalqorIterator`) so that
    /// `TAG_NONE` always carries `ty`'s single-word sentinel in the `i64` data word while
    /// preserving non-null 64-bit integer and IEEE-754 float payloads bit-for-bit.
    fn normalize_scalar_nullable_from_tag(
        &mut self,
        raw_data_local: LocalId,
        tag_local: LocalId,
        ty: &TyKind,
    ) -> LocalId {
        let Some((sentinel, _)) = scalar_nullable_none_sentinel(ty) else {
            let dst = self.new_temp(ty.clone());
            self.emit(MirStmt::Assign(
                dst,
                MirRValue::Use(MirOperand::Local(raw_data_local)),
            ));
            self.tagged_locals.insert(dst, tag_local);
            return dst;
        };
        let is_none = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            is_none,
            MirRValue::BinaryOp(
                BinaryOp::Eq,
                MirOperand::Local(tag_local),
                MirOperand::ConstInt(crate::runtime::TAG_NONE),
                TyKind::Bool,
            ),
        ));
        let is_none_i64 = self.ensure_i64_from_bool(MirOperand::Local(is_none));
        let keep = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            keep,
            MirRValue::BinaryOp(
                BinaryOp::Sub,
                MirOperand::ConstInt(1),
                is_none_i64.clone(),
                TyKind::Int64,
            ),
        ));
        let kept_data = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            kept_data,
            MirRValue::BinaryOp(
                BinaryOp::Mul,
                MirOperand::Local(raw_data_local),
                MirOperand::Local(keep),
                TyKind::Int64,
            ),
        ));
        let none_part = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            none_part,
            MirRValue::BinaryOp(
                BinaryOp::Mul,
                is_none_i64,
                MirOperand::ConstInt(sentinel),
                TyKind::Int64,
            ),
        ));
        let norm_i64 = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            norm_i64,
            MirRValue::BinaryOp(
                BinaryOp::Add,
                MirOperand::Local(kept_data),
                MirOperand::Local(none_part),
                TyKind::Int64,
            ),
        ));
        let dst = self.new_temp(ty.clone());
        self.emit(MirStmt::Assign(
            dst,
            MirRValue::Use(MirOperand::Local(norm_i64)),
        ));
        self.tagged_locals.insert(dst, tag_local);
        dst
    }

    /// Coerce an expression value into the `(data_i64_operand, runtime_tag_operand)` pair
    /// required by a scalar-nullable target type (`int?`, `float?`, `bool?`), guaranteeing
    /// that `none` is encoded with `target_ty`'s single-word sentinel in `data_i64`.
    fn coerce_scalar_nullable_value(
        &mut self,
        raw_val: MirOperand,
        val_expr: &HirExpr,
        target_ty: &TyKind,
    ) -> (MirOperand, MirOperand) {
        let Some((sentinel, val_tag)) = scalar_nullable_none_sentinel(target_ty) else {
            let tag = self.value_tag_operand(&raw_val, val_expr);
            return (raw_val, tag);
        };
        if val_expr.ty() == TyKind::None {
            return (
                MirOperand::ConstInt(sentinel),
                MirOperand::ConstInt(crate::runtime::TAG_NONE),
            );
        }
        if let Some(src_tag) = self.dynamic_tag_for_operand(&raw_val) {
            if self.operand_ty(&raw_val) == *target_ty {
                return (raw_val, MirOperand::Local(src_tag));
            }
            if val_tag == crate::runtime::TAG_FLOAT {
                let ftmp = self.new_temp(TyKind::Float64);
                self.emit(MirStmt::Assign(
                    ftmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_float_cast".to_string(),
                        args: vec![MirOperand::Local(src_tag), raw_val],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ));
                let packed = self.pack_float64_to_i64_bits(MirOperand::Local(ftmp));
                let raw_i64 = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(raw_i64, MirRValue::Use(packed)));
                let is_none = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    is_none,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        MirOperand::Local(src_tag),
                        MirOperand::ConstInt(crate::runtime::TAG_NONE),
                        TyKind::Bool,
                    ),
                ));
                let is_none_i64 = self.ensure_i64_from_bool(MirOperand::Local(is_none));
                let delta = crate::runtime::TAG_NONE - val_tag;
                let scaled = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    scaled,
                    MirRValue::BinaryOp(
                        BinaryOp::Mul,
                        is_none_i64,
                        MirOperand::ConstInt(delta),
                        TyKind::Int64,
                    ),
                ));
                let out_tag = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    out_tag,
                    MirRValue::BinaryOp(
                        BinaryOp::Add,
                        MirOperand::ConstInt(val_tag),
                        MirOperand::Local(scaled),
                        TyKind::Int64,
                    ),
                ));
                let norm = self.normalize_scalar_nullable_from_tag(raw_i64, out_tag, target_ty);
                return (MirOperand::Local(norm), MirOperand::Local(out_tag));
            }
            let raw_i64 = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(raw_i64, MirRValue::Use(raw_val)));
            let norm = self.normalize_scalar_nullable_from_tag(raw_i64, src_tag, target_ty);
            return (MirOperand::Local(norm), MirOperand::Local(src_tag));
        }
        if val_tag == crate::runtime::TAG_FLOAT {
            let fval = self.ensure_float64(raw_val, val_expr);
            let bits = self.pack_float64_to_i64_bits(fval);
            (bits, MirOperand::ConstInt(crate::runtime::TAG_FLOAT))
        } else if val_tag == crate::runtime::TAG_BOOL {
            let bval = self.ensure_i64_from_bool(raw_val);
            (bval, MirOperand::ConstInt(crate::runtime::TAG_BOOL))
        } else {
            let ival = if self.operand_ty(&raw_val) == TyKind::Float64 {
                let bits = self.pack_float64_to_i64_bits(raw_val);
                let casted = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    casted,
                    MirRValue::RuntimeCall {
                        func: "talqor_int_cast".to_string(),
                        args: vec![MirOperand::ConstInt(crate::runtime::TAG_FLOAT), bits],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(casted)
            } else if self.operand_ty(&raw_val) == TyKind::Bool {
                self.ensure_i64_from_bool(raw_val)
            } else {
                raw_val
            };
            (ival, MirOperand::ConstInt(crate::runtime::TAG_INT))
        }
    }

    fn emit_set_any_arg_tags(&mut self, pending_any_tags: Vec<(i64, MirOperand)>) {
        if pending_any_tags.is_empty() {
            return;
        }
        let dummy = self.new_temp(TyKind::Int64);
        for (slot_idx, tag_op) in pending_any_tags {
            if (0..32).contains(&slot_idx) {
                self.emit(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_set_any_arg_tag".to_string(),
                        args: vec![MirOperand::ConstInt(slot_idx), tag_op],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
        }
    }

    fn call_arg_any_tag(
        &mut self,
        op: &MirOperand,
        arg_expr: &HirExpr,
        effective_ty: &TyKind,
        pre_dyn_tag: Option<LocalId>,
    ) -> MirOperand {
        if self.value_struct_layout(effective_ty).is_some() {
            return MirOperand::ConstInt(crate::runtime::TAG_OBJECT);
        }
        if *effective_ty == TyKind::None {
            return MirOperand::ConstInt(crate::runtime::TAG_NONE);
        }
        if let Some(tl) = pre_dyn_tag.or_else(|| self.dynamic_tag_for_operand(op)) {
            return MirOperand::Local(tl);
        }
        if effective_ty.is_nullable() && self.is_arc_pointer_ty(effective_ty) {
            if matches!(op, MirOperand::ConstInt(0)) {
                return MirOperand::ConstInt(crate::runtime::TAG_NONE);
            }
            let base_tag = effective_ty.tag();
            let is_null = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                is_null,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    op.clone(),
                    MirOperand::ConstInt(0),
                    TyKind::Bool,
                ),
            ));
            let is_null_i64 = self.ensure_i64_from_bool(MirOperand::Local(is_null));
            let delta = crate::runtime::TAG_NONE - base_tag;
            let scaled = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                scaled,
                MirRValue::BinaryOp(
                    BinaryOp::Mul,
                    is_null_i64,
                    MirOperand::ConstInt(delta),
                    TyKind::Int64,
                ),
            ));
            let out_tag = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                out_tag,
                MirRValue::BinaryOp(
                    BinaryOp::Add,
                    MirOperand::ConstInt(base_tag),
                    MirOperand::Local(scaled),
                    TyKind::Int64,
                ),
            ));
            return MirOperand::Local(out_tag);
        }
        self.value_tag_operand(op, arg_expr)
    }

    #[allow(dead_code)]
    fn coerce_call_arg_tracking_boxes(
        &mut self,
        arg_expr: &HirExpr,
        param_ty: Option<&TyKind>,
        temp_boxes: &mut Vec<LocalId>,
    ) -> MirOperand {
        self.coerce_call_arg_with_any_tag(arg_expr, param_ty, false, temp_boxes)
            .0
    }

    fn coerce_call_arg_with_any_tag(
        &mut self,
        arg_expr: &HirExpr,
        param_ty: Option<&TyKind>,
        want_any_tag: bool,
        _temp_boxes: &mut Vec<LocalId>,
    ) -> (MirOperand, Option<MirOperand>) {
        let raw_val = self.lower_expr(arg_expr);
        let arg_ty = arg_expr.ty();
        let pre_dyn_tag = self.dynamic_tag_for_operand(&raw_val);
        let Some(pty) = param_ty else {
            if let Some(src_layout) = self.value_struct_layout(&arg_ty) {
                let copy_slot = self.emit_struct_stack_alloc(&src_layout);
                self.assign_into_value_struct_slot(
                    MirOperand::Local(copy_slot),
                    raw_val,
                    &arg_ty,
                    &src_layout,
                );
                let tag = want_any_tag.then_some(MirOperand::ConstInt(crate::runtime::TAG_OBJECT));
                return (MirOperand::Local(copy_slot), tag);
            }
            let tag = if want_any_tag {
                Some(self.call_arg_any_tag(&raw_val, arg_expr, &arg_ty, pre_dyn_tag))
            } else {
                None
            };
            return (raw_val, tag);
        };

        if let Some(dst_layout) = self.value_struct_layout(pty) {
            let copy_slot = self.emit_struct_stack_alloc(&dst_layout);
            self.assign_into_value_struct_slot(
                MirOperand::Local(copy_slot),
                raw_val,
                &arg_ty,
                &dst_layout,
            );
            let tag = want_any_tag.then_some(MirOperand::ConstInt(crate::runtime::TAG_OBJECT));
            (MirOperand::Local(copy_slot), tag)
        } else if let Some(src_layout) = self.value_struct_layout(&arg_ty) {
            let box_ty = if self.is_arc_pointer_ty(pty) {
                pty.clone()
            } else {
                TyKind::Object
            };
            let box_local = self.emit_struct_box_owned(raw_val, &src_layout, box_ty);
            let tag = want_any_tag.then_some(MirOperand::ConstInt(crate::runtime::TAG_OBJECT));
            (MirOperand::Local(box_local), tag)
        } else if *pty == TyKind::Float64
            && (self.operand_ty(&raw_val) != TyKind::Float64
                || self.dynamic_tag_for_operand(&raw_val).is_some())
        {
            let coerced = self.ensure_float64(raw_val, arg_expr);
            let tag = want_any_tag.then_some(MirOperand::ConstInt(crate::runtime::TAG_FLOAT));
            (coerced, tag)
        } else if is_scalar_nullable(pty) {
            let (coerced, tag_op) = self.coerce_scalar_nullable_value(raw_val, arg_expr, pty);
            let out_op = if self.operand_ty(&coerced) == *pty {
                coerced
            } else {
                let dst = self.new_temp(pty.clone());
                let tag_tmp = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(tag_tmp, MirRValue::Use(tag_op.clone())));
                self.tagged_locals.insert(dst, tag_tmp);
                self.emit(MirStmt::Assign(dst, MirRValue::Use(coerced)));
                MirOperand::Local(dst)
            };
            let tag = want_any_tag.then_some(tag_op);
            (out_op, tag)
        } else if *pty == TyKind::Any && self.operand_ty(&raw_val) == TyKind::Float64 {
            let tag = if want_any_tag {
                Some(self.call_arg_any_tag(&raw_val, arg_expr, &arg_ty, pre_dyn_tag))
            } else {
                None
            };
            let packed = self.pack_float64_to_i64_bits(raw_val);
            (packed, tag)
        } else if *pty == TyKind::Any && self.operand_ty(&raw_val) == TyKind::Bool {
            let tag = if want_any_tag {
                Some(self.call_arg_any_tag(&raw_val, arg_expr, &arg_ty, pre_dyn_tag))
            } else {
                None
            };
            let packed = self.ensure_i64_from_bool(raw_val);
            (packed, tag)
        } else if *pty == TyKind::Any {
            let coerced = self.ensure_dynamic_if_typed_list(raw_val, &arg_ty);
            let tag = if want_any_tag {
                Some(self.call_arg_any_tag(&coerced, arg_expr, &arg_ty, pre_dyn_tag))
            } else {
                None
            };
            (coerced, tag)
        } else if matches!(pty.non_null(), TyKind::List(_)) {
            let coerced = self.coerce_list_representation(raw_val, &arg_ty, pty);
            let tag = if want_any_tag {
                Some(self.call_arg_any_tag(&coerced, arg_expr, pty, None))
            } else {
                None
            };
            (coerced, tag)
        } else {
            let tag = if want_any_tag {
                Some(self.call_arg_any_tag(&raw_val, arg_expr, &arg_ty, pre_dyn_tag))
            } else {
                None
            };
            (raw_val, tag)
        }
    }

    // -- Milestone 2A: Fixed-layout class & stack-inline value-struct helpers --

    fn value_struct_layout(&self, ty: &TyKind) -> Option<MirTypeLayout> {
        match ty {
            TyKind::Class(name) => self
                .type_layouts
                .get(name)
                .filter(|layout| layout.is_structure)
                .cloned(),
            _ => None,
        }
    }

    fn nullable_value_struct_layout(&self, ty: &TyKind) -> Option<MirTypeLayout> {
        match ty {
            TyKind::Nullable(inner) => self.value_struct_layout(inner),
            _ => None,
        }
    }

    fn is_value_struct_ty(&self, ty: &TyKind) -> bool {
        self.value_struct_layout(ty).is_some()
    }

    fn is_ref_class_or_object_ty(&self, ty: &TyKind) -> bool {
        if self.is_value_struct_ty(ty) || self.nullable_value_struct_layout(ty).is_some() {
            return false;
        }
        matches!(ty.non_null(), TyKind::Class(_) | TyKind::Object)
    }

    fn is_arc_pointer_ty(&self, ty: &TyKind) -> bool {
        if self.is_value_struct_ty(ty) {
            return false;
        }
        match ty {
            TyKind::String
            | TyKind::Object
            | TyKind::Class(_)
            | TyKind::Enum(_)
            | TyKind::List(_)
            | TyKind::Tuple
            | TyKind::Dict
            | TyKind::Vector
            | TyKind::Tensor
            | TyKind::Closure
            | TyKind::Func { .. }
            | TyKind::Iterator
            | TyKind::Task
            | TyKind::PyObject => true,
            TyKind::Nullable(inner) => matches!(
                inner.as_ref(),
                TyKind::String
                    | TyKind::Object
                    | TyKind::Class(_)
                    | TyKind::Enum(_)
                    | TyKind::List(_)
                    | TyKind::Tuple
                    | TyKind::Dict
                    | TyKind::Vector
                    | TyKind::Tensor
                    | TyKind::Closure
                    | TyKind::Func { .. }
                    | TyKind::Iterator
                    | TyKind::Task
                    | TyKind::PyObject
            ),
            _ => false,
        }
    }

    fn check_null_mode(&self, root_is_value_struct: bool) -> i64 {
        if root_is_value_struct {
            0
        } else if self.try_depth > 0 {
            2
        } else {
            1
        }
    }

    fn alloc_struct_slot_id(&mut self) -> u32 {
        let id = self.next_struct_slot_id;
        self.next_struct_slot_id += 1;
        id
    }

    fn emit_struct_stack_alloc_into(
        &mut self,
        dst: LocalId,
        slot_id: u32,
        layout: &MirTypeLayout,
    ) {
        self.async_struct_slot_of.entry(dst).or_insert(slot_id);
        self.emit(MirStmt::Assign(
            dst,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::StructStackAlloc
                    .runtime_name()
                    .to_string(),
                args: vec![
                    MirOperand::ConstInt(slot_id as i64),
                    MirOperand::ConstInt(layout.type_id),
                    MirOperand::ConstInt(layout.byte_size as i64),
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));
    }

    fn emit_struct_stack_alloc(&mut self, layout: &MirTypeLayout) -> LocalId {
        let dst = self.new_temp(TyKind::Class(layout.name.clone()));
        let slot_id = self.alloc_struct_slot_id();
        self.emit_struct_stack_alloc_into(dst, slot_id, layout);
        dst
    }

    fn emit_struct_box_temp(&mut self, src_ptr: MirOperand, type_id: i64) -> LocalId {
        let dst = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            dst,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::StructBox.runtime_name().to_string(),
                args: vec![src_ptr, MirOperand::ConstInt(type_id)],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));
        dst
    }

    fn emit_struct_box_owned(
        &mut self,
        src_ptr: MirOperand,
        layout: &MirTypeLayout,
        box_ty: TyKind,
    ) -> LocalId {
        let dst = self.new_temp(box_ty.clone());
        if !self.loop_stack.is_empty() && self.is_arc_pointer_ty(&box_ty) {
            self.pre_released_loop_temps.insert(dst);
            let rel_dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                rel_dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_release".to_string(),
                    args: vec![
                        MirOperand::ConstInt(box_ty.tag()),
                        MirOperand::Local(dst),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
        }
        self.emit(MirStmt::Assign(
            dst,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::StructBox.runtime_name().to_string(),
                args: vec![src_ptr, MirOperand::ConstInt(layout.type_id)],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));
        dst
    }

    fn emit_ptr_offset(&mut self, base: MirOperand, byte_offset: i64) -> MirOperand {
        if byte_offset == 0 {
            return base;
        }
        let dst = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            dst,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::PtrOffset.runtime_name().to_string(),
                args: vec![base, MirOperand::ConstInt(byte_offset)],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));
        MirOperand::Local(dst)
    }

    fn emit_struct_unbox(&mut self, dst_ptr: MirOperand, box_ptr: MirOperand, type_id: i64) {
        let dummy = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::StructUnbox.runtime_name().to_string(),
                args: vec![dst_ptr, box_ptr, MirOperand::ConstInt(type_id)],
                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
    }

    fn emit_release_temp_box(&mut self, box_tmp: LocalId) {
        let dummy = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_arc_release".to_string(),
                args: vec![
                    MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                    MirOperand::Local(box_tmp),
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
    }

    fn release_fresh_boxed_any_or_arc_temp(&mut self, op: &MirOperand, src_ty: &TyKind) {
        let MirOperand::Local(id) = op else {
            return;
        };
        if !self.temp_locals.contains(id)
            || self.moved_locals.contains(id)
            || self.borrowed_temps.contains(id)
        {
            return;
        }
        let local_ty = self.locals[*id as usize].ty.clone();
        if *src_ty == TyKind::Any && local_ty == TyKind::Any {
            self.moved_locals.insert(*id);
            if let Some(&tag_local) = self.tagged_locals.get(id) {
                let dummy = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_release".to_string(),
                        args: vec![MirOperand::Local(tag_local), MirOperand::Local(*id)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            } else {
                self.emit_release_temp_box(*id);
            }
            if !self.loop_stack.is_empty() {
                self.emit(MirStmt::Assign(*id, MirRValue::Use(MirOperand::ConstInt(0))));
            }
        } else if self.is_arc_pointer_ty(&local_ty) {
            let dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_release".to_string(),
                    args: vec![
                        MirOperand::ConstInt(local_ty.tag()),
                        MirOperand::Local(*id),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
            self.moved_locals.insert(*id);
            self.zero_moved_temp_in_loop(&MirOperand::Local(*id));
        }
    }

    fn emit_mem_load_i64(&mut self, base: MirOperand, offset: i64, check_null: i64) -> LocalId {
        let dst = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            dst,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::MemLoadI64.runtime_name().to_string(),
                args: vec![
                    base,
                    MirOperand::ConstInt(offset),
                    MirOperand::ConstInt(check_null),
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));
        dst
    }

    fn emit_mem_load_f64(&mut self, base: MirOperand, offset: i64, check_null: i64) -> LocalId {
        let dst = self.new_temp(TyKind::Float64);
        self.emit(MirStmt::Assign(
            dst,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::MemLoadF64.runtime_name().to_string(),
                args: vec![
                    base,
                    MirOperand::ConstInt(offset),
                    MirOperand::ConstInt(check_null),
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Float64,
            },
        ));
        dst
    }

    fn emit_mem_store_i64(
        &mut self,
        base: MirOperand,
        offset: i64,
        val: MirOperand,
        check_null: i64,
    ) {
        let dummy = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::MemStoreI64.runtime_name().to_string(),
                args: vec![
                    base,
                    MirOperand::ConstInt(offset),
                    val,
                    MirOperand::ConstInt(check_null),
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
    }

    fn emit_mem_store_f64(
        &mut self,
        base: MirOperand,
        offset: i64,
        val: MirOperand,
        check_null: i64,
    ) {
        let dummy = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::MemStoreF64.runtime_name().to_string(),
                args: vec![
                    base,
                    MirOperand::ConstInt(offset),
                    val,
                    MirOperand::ConstInt(check_null),
                ],
                arg_types: vec![
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Float64,
                    TyKind::Int64,
                ],
                ret_ty: TyKind::Void,
            },
        ));
    }

    fn emit_obj_load_ptr(
        &mut self,
        dst_ty: TyKind,
        base: MirOperand,
        offset: i64,
        tag: i64,
        check_null: i64,
    ) -> LocalId {
        let dst = self.new_temp(dst_ty.clone());
        if !self.loop_stack.is_empty() && self.is_arc_pointer_ty(&dst_ty) {
            self.pre_released_loop_temps.insert(dst);
            let rel_dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                rel_dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_release".to_string(),
                    args: vec![MirOperand::ConstInt(tag), MirOperand::Local(dst)],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
        }
        self.emit(MirStmt::Assign(
            dst,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::ObjLoadPtr.runtime_name().to_string(),
                args: vec![
                    base,
                    MirOperand::ConstInt(offset),
                    MirOperand::ConstInt(tag),
                    MirOperand::ConstInt(check_null),
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));
        dst
    }

    fn emit_obj_store_ptr(
        &mut self,
        base: MirOperand,
        offset: i64,
        tag: i64,
        new_ptr: MirOperand,
        retain_new: i64,
        check_null: i64,
    ) {
        let dummy = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::ObjStorePtr.runtime_name().to_string(),
                args: vec![
                    base,
                    MirOperand::ConstInt(offset),
                    MirOperand::ConstInt(tag),
                    new_ptr,
                    MirOperand::ConstInt(retain_new),
                    MirOperand::ConstInt(check_null),
                ],
                arg_types: vec![
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                ],
                ret_ty: TyKind::Void,
            },
        ));
    }

    fn emit_obj_store_any(
        &mut self,
        base: MirOperand,
        offset: i64,
        new_val: MirOperand,
        new_tag: MirOperand,
        store_flags: i64,
        check_null: i64,
    ) {
        let dummy = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_intrinsic_obj_store_any".to_string(),
                args: vec![
                    base,
                    MirOperand::ConstInt(offset),
                    new_val,
                    new_tag,
                    MirOperand::ConstInt(store_flags),
                    MirOperand::ConstInt(check_null),
                ],
                arg_types: vec![
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                ],
                ret_ty: TyKind::Void,
            },
        ));
    }

    fn is_fresh_unmoved_arc_temp(&self, id: LocalId, expected_tag: i64) -> bool {
        self.temp_locals.contains(&id)
            && !self.moved_locals.contains(&id)
            && !self.borrowed_temps.contains(&id)
            && !self.tagged_locals.contains_key(&id)
            && self
                .locals
                .get(id as usize)
                .is_some_and(|l| self.is_arc_pointer_ty(&l.ty) && l.ty.tag() == expected_tag)
    }

    // -- Milestone 2B: Unboxed contiguous typed list helpers --

    fn classify_list_elem_storage(&self, elem_ty: &TyKind) -> MirListElemStorage {
        if *elem_ty == TyKind::Any
            || *elem_ty.non_null() == TyKind::Any
            || is_scalar_nullable(elem_ty)
        {
            MirListElemStorage::TaggedDynamicOrScalarNullable
        } else if *elem_ty == TyKind::Int64 {
            MirListElemStorage::UnboxedI64 {
                elem_tag: crate::runtime::TAG_INT,
            }
        } else if matches!(elem_ty, TyKind::None | TyKind::Void)
            || *elem_ty.non_null() == TyKind::None
        {
            MirListElemStorage::UnboxedI64 {
                elem_tag: crate::runtime::TAG_NONE,
            }
        } else if *elem_ty == TyKind::Bool {
            MirListElemStorage::UnboxedBool
        } else if *elem_ty == TyKind::Float64 {
            MirListElemStorage::UnboxedF64
        } else if let Some(s_layout) = self.value_struct_layout(elem_ty) {
            MirListElemStorage::UnboxedBoxedValueStruct(s_layout)
        } else {
            MirListElemStorage::UnboxedArcPtr {
                tag: elem_ty.tag(),
            }
        }
    }

    fn emit_typed_list_load_i64(
        &mut self,
        list_ptr: MirOperand,
        idx: MirOperand,
        check_mode: i64,
    ) -> LocalId {
        let dst = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            dst,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::TypedListLoadI64
                    .runtime_name()
                    .to_string(),
                args: vec![list_ptr, idx, MirOperand::ConstInt(check_mode)],
                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));
        dst
    }

    fn emit_typed_list_load_f64(
        &mut self,
        list_ptr: MirOperand,
        idx: MirOperand,
        check_mode: i64,
    ) -> LocalId {
        let dst = self.new_temp(TyKind::Float64);
        self.emit(MirStmt::Assign(
            dst,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::TypedListLoadF64
                    .runtime_name()
                    .to_string(),
                args: vec![list_ptr, idx, MirOperand::ConstInt(check_mode)],
                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Float64,
            },
        ));
        dst
    }

    fn emit_typed_list_load_ptr(
        &mut self,
        dst_ty: TyKind,
        list_ptr: MirOperand,
        idx: MirOperand,
        elem_tag: i64,
        check_mode: i64,
    ) -> LocalId {
        let dst = self.new_temp(dst_ty.clone());
        if !self.loop_stack.is_empty() && self.is_arc_pointer_ty(&dst_ty) {
            self.pre_released_loop_temps.insert(dst);
            let rel_dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                rel_dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_release".to_string(),
                    args: vec![MirOperand::ConstInt(elem_tag), MirOperand::Local(dst)],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
        }
        self.emit(MirStmt::Assign(
            dst,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::TypedListLoadPtr
                    .runtime_name()
                    .to_string(),
                args: vec![
                    list_ptr,
                    idx,
                    MirOperand::ConstInt(elem_tag),
                    MirOperand::ConstInt(check_mode),
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));
        dst
    }

    fn emit_typed_list_store_i64(
        &mut self,
        list_ptr: MirOperand,
        idx: MirOperand,
        val_i64: MirOperand,
        check_mode: i64,
    ) {
        let dummy = self.new_temp(TyKind::Void);
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::TypedListStoreI64
                    .runtime_name()
                    .to_string(),
                args: vec![list_ptr, idx, val_i64, MirOperand::ConstInt(check_mode)],
                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
    }

    fn emit_typed_list_store_f64(
        &mut self,
        list_ptr: MirOperand,
        idx: MirOperand,
        val_f64: MirOperand,
        check_mode: i64,
    ) {
        let dummy = self.new_temp(TyKind::Void);
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::TypedListStoreF64
                    .runtime_name()
                    .to_string(),
                args: vec![list_ptr, idx, val_f64, MirOperand::ConstInt(check_mode)],
                arg_types: vec![
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Float64,
                    TyKind::Int64,
                ],
                ret_ty: TyKind::Void,
            },
        ));
    }

    fn emit_typed_list_store_ptr(
        &mut self,
        list_ptr: MirOperand,
        idx: MirOperand,
        elem_tag: i64,
        new_ptr: MirOperand,
        retain_new: i64,
        check_mode: i64,
    ) {
        let dummy = self.new_temp(TyKind::Void);
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: MirRuntimeIntrinsic::TypedListStorePtr
                    .runtime_name()
                    .to_string(),
                args: vec![
                    list_ptr,
                    idx,
                    MirOperand::ConstInt(elem_tag),
                    new_ptr,
                    MirOperand::ConstInt(retain_new),
                    MirOperand::ConstInt(check_mode),
                ],
                arg_types: vec![
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                ],
                ret_ty: TyKind::Void,
            },
        ));
    }

    fn release_consumed_fresh_list_or_any_temp(&mut self, op: &MirOperand) {
        let MirOperand::Local(id) = op else {
            return;
        };
        if !self.temp_locals.contains(id)
            || self.moved_locals.contains(id)
            || self.borrowed_temps.contains(id)
        {
            return;
        };
        let local_ty = self.locals[*id as usize].ty.clone();
        if self.is_fresh_unmoved_arc_temp(*id, crate::runtime::TAG_LIST) {
            let dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_release".to_string(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_LIST),
                        MirOperand::Local(*id),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
            self.moved_locals.insert(*id);
            self.zero_moved_temp_in_loop(&MirOperand::Local(*id));
        } else if local_ty == TyKind::Any {
            if let Some(&tag_local) = self.tagged_locals.get(id) {
                let dummy = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_release".to_string(),
                        args: vec![MirOperand::Local(tag_local), MirOperand::Local(*id)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
                self.moved_locals.insert(*id);
                if !self.loop_stack.is_empty() {
                    self.emit(MirStmt::Assign(*id, MirRValue::Use(MirOperand::ConstInt(0))));
                }
            }
        }
    }

    fn is_non_dynamic_typed_list_ty(&self, ty: &TyKind) -> bool {
        let elem = match ty {
            TyKind::List(elem) => elem.as_ref(),
            TyKind::Nullable(inner) => match inner.as_ref() {
                TyKind::List(elem) => elem.as_ref(),
                _ => return false,
            },
            _ => return false,
        };
        !self.classify_list_elem_storage(elem).is_dynamic()
    }

    fn ensure_dynamic_if_typed_list(&mut self, val: MirOperand, val_ty: &TyKind) -> MirOperand {
        match val_ty {
            TyKind::List(elem) if !self.classify_list_elem_storage(elem).is_dynamic() => {
                self.coerce_list_representation(val, val_ty, &TyKind::untyped_list())
            }
            TyKind::Nullable(inner) => match inner.as_ref() {
                TyKind::List(elem) if !self.classify_list_elem_storage(elem).is_dynamic() => self
                    .coerce_list_representation(
                        val,
                        val_ty,
                        &TyKind::nullable(TyKind::untyped_list()),
                    ),
                _ => val,
            },
            _ => val,
        }
    }

    fn packed_elem_spec_for(&self, dst_elem: &TyKind) -> i64 {
        let storage = self.classify_list_elem_storage(dst_elem);
        if storage.is_dynamic() {
            return crate::runtime::LIST_ELEM_DYNAMIC;
        }
        let allow_null = dst_elem.is_nullable() || matches!(dst_elem, TyKind::None | TyKind::Any);
        let expected_type_id = match dst_elem.non_null() {
            TyKind::Class(name) => self
                .type_layouts
                .get(name)
                .map(|l| l.type_id)
                .unwrap_or(0),
            _ => 0,
        };
        crate::runtime::pack_typed_list_elem_spec(storage.elem_tag(), allow_null, expected_type_id)
    }

    fn alloc_list_coercion_temp(&mut self, dst_ty: TyKind) -> LocalId {
        let dst = self.new_temp(dst_ty.clone());
        if !self.loop_stack.is_empty() && self.is_arc_pointer_ty(&dst_ty) {
            self.pre_released_loop_temps.insert(dst);
            let rel_dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                rel_dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_release".to_string(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_LIST),
                        MirOperand::Local(dst),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
        }
        dst
    }

    fn emit_convert_nested_typed_list_elements(
        &mut self,
        dst: LocalId,
        inner_src_ty: &TyKind,
        dst_elem: &TyKind,
        may_be_null: bool,
    ) {
        let after_blk = if may_be_null {
            let is_nonnull = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                is_nonnull,
                MirRValue::BinaryOp(
                    BinaryOp::Ne,
                    MirOperand::Local(dst),
                    MirOperand::ConstInt(0),
                    TyKind::Bool,
                ),
            ));
            let loop_entry_blk = self.new_block();
            let done_blk = self.new_block();
            self.set_terminator(
                self.current_block,
                MirTerminator::Branch {
                    cond: MirOperand::Local(is_nonnull),
                    then_block: loop_entry_blk,
                    else_block: done_blk,
                },
            );
            self.current_block = loop_entry_blk;
            Some(done_blk)
        } else {
            None
        };

        let idx = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(idx, MirRValue::Use(MirOperand::ConstInt(0))));
        let len = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            len,
            MirRValue::RuntimeCall {
                func: "talqor_list_len".to_string(),
                args: vec![MirOperand::Local(dst)],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));

        let cond_blk = self.new_block();
        let body_blk = self.new_block();
        let exit_blk = self.new_block();
        self.set_terminator(self.current_block, MirTerminator::Goto(cond_blk));

        self.current_block = cond_blk;
        let has_more = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            has_more,
            MirRValue::BinaryOp(
                BinaryOp::Lt,
                MirOperand::Local(idx),
                MirOperand::Local(len),
                TyKind::Bool,
            ),
        ));
        self.set_terminator(
            cond_blk,
            MirTerminator::Branch {
                cond: MirOperand::Local(has_more),
                then_block: body_blk,
                else_block: exit_blk,
            },
        );

        self.current_block = body_blk;
        self.loop_stack.push((cond_blk, exit_blk));
        let raw_inner = self.emit_typed_list_load_ptr(
            inner_src_ty.clone(),
            MirOperand::Local(dst),
            MirOperand::Local(idx),
            crate::runtime::TAG_LIST,
            1,
        );
        let conv_inner = self.coerce_list_representation(
            MirOperand::Local(raw_inner),
            inner_src_ty,
            dst_elem,
        );
        if let MirOperand::Local(cid) = conv_inner {
            if self.is_fresh_unmoved_arc_temp(cid, crate::runtime::TAG_LIST) {
                self.emit_typed_list_store_ptr(
                    MirOperand::Local(dst),
                    MirOperand::Local(idx),
                    crate::runtime::TAG_LIST,
                    MirOperand::Local(cid),
                    0,
                    1,
                );
                self.moved_locals.insert(cid);
                self.zero_moved_temp_in_loop(&MirOperand::Local(cid));
            } else {
                self.emit_typed_list_store_ptr(
                    MirOperand::Local(dst),
                    MirOperand::Local(idx),
                    crate::runtime::TAG_LIST,
                    MirOperand::Local(cid),
                    1,
                    1,
                );
            }
        } else {
            let retain_new = if matches!(conv_inner, MirOperand::ConstInt(0)) {
                0
            } else {
                1
            };
            self.emit_typed_list_store_ptr(
                MirOperand::Local(dst),
                MirOperand::Local(idx),
                crate::runtime::TAG_LIST,
                conv_inner,
                retain_new,
                1,
            );
        }

        let next_idx = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            next_idx,
            MirRValue::BinaryOp(
                BinaryOp::Add,
                MirOperand::Local(idx),
                MirOperand::ConstInt(1),
                TyKind::Int64,
            ),
        ));
        self.emit(MirStmt::Assign(
            idx,
            MirRValue::Use(MirOperand::Local(next_idx)),
        ));
        self.loop_stack.pop();

        let has_exc_i64 = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            has_exc_i64,
            MirRValue::RuntimeCall {
                func: "talqor_has_exception".to_string(),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Int64,
            },
        ));
        let has_exc = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            has_exc,
            MirRValue::BinaryOp(
                BinaryOp::Ne,
                MirOperand::Local(has_exc_i64),
                MirOperand::ConstInt(0),
                TyKind::Bool,
            ),
        ));
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(has_exc),
                then_block: exit_blk,
                else_block: cond_blk,
            },
        );

        self.current_block = exit_blk;
        if let Some(done_blk) = after_blk {
            self.set_terminator(exit_blk, MirTerminator::Goto(done_blk));
            self.current_block = done_blk;
        }
    }

    fn coerce_list_representation(
        &mut self,
        val: MirOperand,
        src_ty: &TyKind,
        dst_ty: &TyKind,
    ) -> MirOperand {
        self.coerce_list_representation_with_mode(val, src_ty, dst_ty, false)
    }

    fn coerce_list_representation_with_mode(
        &mut self,
        val: MirOperand,
        src_ty: &TyKind,
        dst_ty: &TyKind,
        consume_erased_any: bool,
    ) -> MirOperand {
        if !consume_erased_any && src_ty == dst_ty {
            return val;
        }
        let (dst_elem, dst_is_nullable) = match dst_ty {
            TyKind::List(elem) => (elem.as_ref(), false),
            TyKind::Nullable(inner) => match inner.as_ref() {
                TyKind::List(elem) => (elem.as_ref(), true),
                _ => return val,
            },
            _ => return val,
        };
        if !consume_erased_any
            && (*src_ty == TyKind::None
                || (src_ty.is_nullable() && matches!(val, MirOperand::ConstInt(0))))
        {
            return val;
        }

        let dst_storage = self.classify_list_elem_storage(dst_elem);
        let target_elem_spec = self.packed_elem_spec_for(dst_elem);

        let src_list_elem = if consume_erased_any {
            None
        } else {
            match src_ty {
                TyKind::List(elem) => Some(elem.as_ref()),
                TyKind::Nullable(inner) => match inner.as_ref() {
                    TyKind::List(elem) => Some(elem.as_ref()),
                    _ => None,
                },
                _ => None,
            }
        };

        if let Some(s_elem) = src_list_elem {
            if s_elem == dst_elem {
                return val;
            }
            let dst = self.alloc_list_coercion_temp(dst_ty.clone());
            if dst_storage.is_dynamic() {
                self.emit(MirStmt::Assign(
                    dst,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_clone_to_dynamic".to_string(),
                        args: vec![val.clone()],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
            } else {
                self.emit(MirStmt::Assign(
                    dst,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_clone_to_typed".to_string(),
                        args: vec![val.clone(), MirOperand::ConstInt(target_elem_spec)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
            }
            self.release_consumed_fresh_list_or_any_temp(&val);
            if !dst_storage.is_dynamic() && matches!(dst_elem.non_null(), TyKind::List(_)) {
                let inner_src_ty = if matches!(s_elem.non_null(), TyKind::List(_)) {
                    s_elem.clone()
                } else if dst_elem.is_nullable() {
                    TyKind::nullable(TyKind::untyped_list())
                } else {
                    TyKind::untyped_list()
                };
                if &inner_src_ty != dst_elem {
                    self.emit_convert_nested_typed_list_elements(
                        dst,
                        &inner_src_ty,
                        dst_elem,
                        dst_is_nullable || src_ty.is_nullable(),
                    );
                }
            }
            return MirOperand::Local(dst);
        }

        // `TyKind::Any` (or dynamic erased value) -> `List(dst_elem)` / `Nullable(List(dst_elem))`
        let dyn_tag_local = if consume_erased_any {
            None
        } else {
            self.dynamic_tag_for_operand(&val)
        };
        let src_tag_op = if consume_erased_any {
            MirOperand::ConstInt(crate::runtime::TAG_UNKNOWN_ANY_CONSUME)
        } else {
            match dyn_tag_local {
                Some(tl) => MirOperand::Local(tl),
                None => match &val {
                    MirOperand::ConstInt(_) => MirOperand::ConstInt(crate::runtime::TAG_INT),
                    MirOperand::ConstFloat(_) => MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                    MirOperand::ConstBool(_) => MirOperand::ConstInt(crate::runtime::TAG_BOOL),
                    MirOperand::Local(_) => {
                        if *src_ty == TyKind::Any {
                            MirOperand::ConstInt(crate::runtime::TAG_UNKNOWN_ANY)
                        } else {
                            MirOperand::ConstInt(src_ty.tag())
                        }
                    }
                },
            }
        };
        let packed_val = if self.operand_ty(&val) == TyKind::Float64 {
            self.pack_float64_to_i64_bits(val.clone())
        } else if self.operand_ty(&val) == TyKind::Bool {
            self.ensure_i64_from_bool(val.clone())
        } else {
            val.clone()
        };

        let dst = self.alloc_list_coercion_temp(dst_ty.clone());
        if dst_is_nullable {
            let is_none = self.new_temp(TyKind::Bool);
            if let Some(tl) = dyn_tag_local {
                self.emit(MirStmt::Assign(
                    is_none,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        MirOperand::Local(tl),
                        MirOperand::ConstInt(crate::runtime::TAG_NONE),
                        TyKind::Bool,
                    ),
                ));
            } else {
                self.emit(MirStmt::Assign(
                    is_none,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        packed_val.clone(),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                ));
            }
            let none_blk = self.new_block();
            let cast_blk = self.new_block();
            let merge_blk = self.new_block();
            self.set_terminator(
                self.current_block,
                MirTerminator::Branch {
                    cond: MirOperand::Local(is_none),
                    then_block: none_blk,
                    else_block: cast_blk,
                },
            );

            self.current_block = none_blk;
            self.emit(MirStmt::Assign(dst, MirRValue::Use(MirOperand::ConstInt(0))));
            self.set_terminator(none_blk, MirTerminator::Goto(merge_blk));

            self.current_block = cast_blk;
            self.emit(MirStmt::Assign(
                dst,
                MirRValue::RuntimeCall {
                    func: "talqor_list_cast_from_tagged".to_string(),
                    args: vec![
                        src_tag_op,
                        packed_val,
                        MirOperand::ConstInt(target_elem_spec),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
            self.set_terminator(cast_blk, MirTerminator::Goto(merge_blk));

            self.current_block = merge_blk;
        } else if matches!(packed_val, MirOperand::ConstInt(_)) {
            self.emit(MirStmt::Assign(
                dst,
                MirRValue::RuntimeCall {
                    func: "talqor_list_cast_from_tagged".to_string(),
                    args: vec![
                        src_tag_op,
                        packed_val,
                        MirOperand::ConstInt(target_elem_spec),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
        } else {
            let is_zero = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                is_zero,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    packed_val.clone(),
                    MirOperand::ConstInt(0),
                    TyKind::Bool,
                ),
            ));
            let zero_blk = self.new_block();
            let cast_blk = self.new_block();
            let merge_blk = self.new_block();
            self.set_terminator(
                self.current_block,
                MirTerminator::Branch {
                    cond: MirOperand::Local(is_zero),
                    then_block: zero_blk,
                    else_block: cast_blk,
                },
            );

            self.current_block = zero_blk;
            self.emit(MirStmt::Assign(
                dst,
                MirRValue::RuntimeCall {
                    func: "talqor_list_cast_from_tagged".to_string(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_INT),
                        MirOperand::ConstInt(0),
                        MirOperand::ConstInt(target_elem_spec),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
            self.set_terminator(zero_blk, MirTerminator::Goto(merge_blk));

            self.current_block = cast_blk;
            self.emit(MirStmt::Assign(
                dst,
                MirRValue::RuntimeCall {
                    func: "talqor_list_cast_from_tagged".to_string(),
                    args: vec![
                        src_tag_op,
                        packed_val,
                        MirOperand::ConstInt(target_elem_spec),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
            self.set_terminator(cast_blk, MirTerminator::Goto(merge_blk));

            self.current_block = merge_blk;
        }
        if !consume_erased_any {
            self.release_consumed_fresh_list_or_any_temp(&val);
        }
        if !dst_storage.is_dynamic() && matches!(dst_elem.non_null(), TyKind::List(_)) {
            let inner_src_ty = if dst_elem.is_nullable() {
                TyKind::nullable(TyKind::untyped_list())
            } else {
                TyKind::untyped_list()
            };
            if &inner_src_ty != dst_elem {
                self.emit_convert_nested_typed_list_elements(
                    dst,
                    &inner_src_ty,
                    dst_elem,
                    dst_is_nullable,
                );
            }
        }
        MirOperand::Local(dst)
    }

    fn peel_inline_struct_chain<'a>(&self, mut expr: &'a HirExpr) -> (&'a HirExpr, i64) {
        let mut offset = 0i64;
        while let HirExpr::FieldGet {
            object, field_idx, ..
        } = expr
        {
            if let TyKind::Class(parent_name) = &object.ty() {
                if let Some(parent_layout) = self.type_layouts.get(parent_name) {
                    if let Some(fl) = parent_layout.field(*field_idx) {
                        if matches!(fl.storage, MirFieldStorageKind::InlineStruct { .. }) {
                            offset += fl.byte_offset;
                            expr = object.as_ref();
                            continue;
                        }
                    }
                }
            }
            break;
        }
        (expr, offset)
    }

    fn resolve_fixed_projection<'a>(
        &self,
        object: &'a HirExpr,
        field_idx: usize,
    ) -> Option<(&'a HirExpr, i64, MirFieldLayout)> {
        let TyKind::Class(obj_class_name) = &object.ty() else {
            return None;
        };
        let obj_layout = self.type_layouts.get(obj_class_name)?;
        let target_field = obj_layout.field(field_idx)?.clone();
        if obj_layout.is_structure {
            let (root_expr, parent_offset) = self.peel_inline_struct_chain(object);
            Some((
                root_expr,
                parent_offset + target_field.byte_offset,
                target_field,
            ))
        } else {
            Some((object, target_field.byte_offset, target_field))
        }
    }

    fn emit_load_fixed_field(
        &mut self,
        root_base: MirOperand,
        total_offset: i64,
        field_layout: &MirFieldLayout,
        proj_ty: &TyKind,
        check_null: i64,
    ) -> MirOperand {
        match &field_layout.storage {
            MirFieldStorageKind::ScalarI64 => {
                let dst = self.emit_mem_load_i64(root_base, total_offset, check_null);
                MirOperand::Local(dst)
            }
            MirFieldStorageKind::ScalarF64 => {
                let dst = self.emit_mem_load_f64(root_base, total_offset, check_null);
                MirOperand::Local(dst)
            }
            MirFieldStorageKind::ScalarBool => {
                let raw = self.emit_mem_load_i64(root_base, total_offset, check_null);
                let btmp = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    btmp,
                    MirRValue::BinaryOp(
                        BinaryOp::Ne,
                        MirOperand::Local(raw),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                ));
                MirOperand::Local(btmp)
            }
            MirFieldStorageKind::ArcPtr { tag } => {
                let dst = self.emit_obj_load_ptr(
                    field_layout.ty.clone(),
                    root_base,
                    total_offset,
                    *tag,
                    check_null,
                );
                MirOperand::Local(dst)
            }
            MirFieldStorageKind::WeakPtr => {
                let result_ty = if self.is_arc_pointer_ty(proj_ty) {
                    proj_ty.clone()
                } else {
                    field_layout.ty.clone()
                };
                if check_null == 1 && !self.block_terminated(self.current_block) {
                    let is_null = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        is_null,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            root_base.clone(),
                            MirOperand::ConstInt(0),
                            TyKind::Bool,
                        ),
                    ));
                    let null_blk = self.new_block();
                    let nonnull_blk = self.new_block();
                    self.set_terminator(
                        self.current_block,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(is_null),
                            then_block: null_blk,
                            else_block: nonnull_blk,
                        },
                    );

                    let saved_ephem = self.pending_ephemeral_arc_temps.clone();
                    self.current_block = null_blk;
                    self.emit_raise_void_runtime_error("talqor_null_obj_error");

                    self.pending_ephemeral_arc_temps = saved_ephem;
                    self.current_block = nonnull_blk;
                }
                let dst = self.new_arc_temp(result_ty.clone());
                self.pending_ephemeral_arc_temps.push(dst);
                let base_ty = self.operand_ty(&root_base);
                let chk = if check_null == 2 { 1 } else { 0 };
                self.emit(MirStmt::Assign(
                    dst,
                    MirRValue::RuntimeCall {
                        func: "talqor_obj_load_weak".to_string(),
                        args: vec![
                            root_base,
                            MirOperand::ConstInt(total_offset),
                            MirOperand::ConstInt(chk),
                        ],
                        arg_types: vec![base_ty, TyKind::Int64, TyKind::Int64],
                        ret_ty: result_ty,
                    },
                ));
                MirOperand::Local(dst)
            }
            MirFieldStorageKind::ScalarNullable => {
                let raw_tmp = self.emit_mem_load_i64(root_base.clone(), total_offset, check_null);
                let next_chk = if check_null == 1 { 0 } else { check_null };
                let tag_tmp = self.emit_mem_load_i64(root_base, total_offset + 8, next_chk);
                let dst =
                    self.normalize_scalar_nullable_from_tag(raw_tmp, tag_tmp, &field_layout.ty);
                MirOperand::Local(dst)
            }
            MirFieldStorageKind::DynamicAny => {
                let raw_tmp = self.emit_mem_load_i64(root_base.clone(), total_offset, check_null);
                let next_chk = if check_null == 1 { 0 } else { check_null };
                let tag_tmp = self.emit_mem_load_i64(root_base, total_offset + 8, next_chk);
                let dst = self.new_temp(TyKind::Any);
                self.borrowed_temps.insert(dst);
                self.emit(MirStmt::Assign(
                    dst,
                    MirRValue::Use(MirOperand::Local(raw_tmp)),
                ));
                self.tagged_locals.insert(dst, tag_tmp);
                MirOperand::Local(dst)
            }
            MirFieldStorageKind::InlineStruct { struct_name, .. } => {
                let sub_layout = self
                    .type_layouts
                    .get(struct_name)
                    .cloned()
                    .expect("inline struct layout must exist");
                let dst_slot = self.emit_struct_stack_alloc(&sub_layout);
                self.emit_copy_struct_at_offsets(
                    MirOperand::Local(dst_slot),
                    0,
                    0,
                    root_base,
                    total_offset,
                    check_null,
                    &sub_layout,
                );
                MirOperand::Local(dst_slot)
            }
            MirFieldStorageKind::EnumPayload { .. } => {
                let raw_tmp = self.emit_mem_load_i64(root_base.clone(), total_offset, check_null);
                let next_chk = if check_null == 1 { 0 } else { check_null };
                let tag_tmp = self.emit_mem_load_i64(root_base, total_offset + 8, next_chk);
                let dst = self.new_temp(TyKind::Any);
                self.borrowed_temps.insert(dst);
                self.emit(MirStmt::Assign(
                    dst,
                    MirRValue::Use(MirOperand::Local(raw_tmp)),
                ));
                self.tagged_locals.insert(dst, tag_tmp);
                MirOperand::Local(dst)
            }
        }
    }

    fn emit_store_fixed_field(
        &mut self,
        base_op: MirOperand,
        total_offset: i64,
        field_layout: &MirFieldLayout,
        val_expr: &HirExpr,
        check_null: i64,
    ) {
        match &field_layout.storage {
            MirFieldStorageKind::ScalarI64 => {
                let raw = self.lower_expr(val_expr);
                let ival = if self.operand_ty(&raw) == TyKind::Bool {
                    self.ensure_i64_from_bool(raw)
                } else if self.operand_ty(&raw) == TyKind::Float64 {
                    let bits = self.pack_float64_to_i64_bits(raw);
                    let casted = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        casted,
                        MirRValue::RuntimeCall {
                            func: "talqor_int_cast".to_string(),
                            args: vec![MirOperand::ConstInt(crate::runtime::TAG_FLOAT), bits],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    MirOperand::Local(casted)
                } else {
                    raw
                };
                self.emit_mem_store_i64(base_op, total_offset, ival, check_null);
            }
            MirFieldStorageKind::ScalarF64 => {
                let raw = self.lower_expr(val_expr);
                let fval = self.ensure_float64(raw, val_expr);
                self.emit_mem_store_f64(base_op, total_offset, fval, check_null);
            }
            MirFieldStorageKind::ScalarBool => {
                let raw = self.lower_expr(val_expr);
                let bval = self.ensure_i64_from_bool(raw);
                self.emit_mem_store_i64(base_op, total_offset, bval, check_null);
            }
            MirFieldStorageKind::ScalarNullable => {
                let raw = self.lower_expr(val_expr);
                let (packed_val, tag_op) =
                    self.coerce_scalar_nullable_value(raw, val_expr, &field_layout.ty);
                self.emit_mem_store_i64(base_op.clone(), total_offset, packed_val, check_null);
                let next_chk = if check_null == 1 { 0 } else { check_null };
                self.emit_mem_store_i64(base_op, total_offset + 8, tag_op, next_chk);
            }
            MirFieldStorageKind::ArcPtr { tag } => {
                let raw = self.lower_expr(val_expr);
                let val_ty = val_expr.ty();
                if let Some(s_layout) = self.value_struct_layout(&val_ty) {
                    let box_tmp = self.emit_struct_box_temp(raw, s_layout.type_id);
                    if check_null != 2 {
                        self.emit_obj_store_ptr(
                            base_op,
                            total_offset,
                            *tag,
                            MirOperand::Local(box_tmp),
                            0,
                            check_null,
                        );
                    } else {
                        self.emit_obj_store_ptr(
                            base_op,
                            total_offset,
                            *tag,
                            MirOperand::Local(box_tmp),
                            1,
                            check_null,
                        );
                        self.emit_release_temp_box(box_tmp);
                    }
                    return;
                }

                let raw = if matches!(field_layout.ty.non_null(), TyKind::List(_)) {
                    self.coerce_list_representation(raw, &val_ty, &field_layout.ty)
                } else {
                    raw
                };

                let elide_temp = if check_null != 2 && base_op != raw {
                    match &raw {
                        MirOperand::Local(id) if self.is_fresh_unmoved_arc_temp(*id, *tag) => {
                            Some(*id)
                        }
                        _ => None,
                    }
                } else {
                    None
                };

                if let Some(temp_id) = elide_temp {
                    self.emit_obj_store_ptr(base_op, total_offset, *tag, raw, 0, check_null);
                    self.moved_locals.insert(temp_id);
                    self.zero_moved_temp_in_loop(&MirOperand::Local(temp_id));
                } else {
                    let retain_new = if matches!(raw, MirOperand::ConstInt(0)) {
                        0
                    } else {
                        1
                    };
                    self.emit_obj_store_ptr(
                        base_op,
                        total_offset,
                        *tag,
                        raw.clone(),
                        retain_new,
                        check_null,
                    );
                    if let MirOperand::Local(temp_id) = raw {
                        if self.is_fresh_unmoved_arc_temp(temp_id, *tag) {
                            let rel_dummy = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                rel_dummy,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(*tag),
                                        MirOperand::Local(temp_id),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ));
                            self.moved_locals.insert(temp_id);
                            self.zero_moved_temp_in_loop(&MirOperand::Local(temp_id));
                        }
                    }
                }
            }
            MirFieldStorageKind::WeakPtr => {
                let val_op = self.lower_expr(val_expr);
                if self.block_terminated(self.current_block) {
                    return;
                }
                if check_null == 1 {
                    let is_null = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        is_null,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            base_op.clone(),
                            MirOperand::ConstInt(0),
                            TyKind::Bool,
                        ),
                    ));
                    let null_blk = self.new_block();
                    let nonnull_blk = self.new_block();
                    self.set_terminator(
                        self.current_block,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(is_null),
                            then_block: null_blk,
                            else_block: nonnull_blk,
                        },
                    );

                    let saved_ephem = self.pending_ephemeral_arc_temps.clone();
                    self.current_block = null_blk;
                    self.emit_raise_void_runtime_error("talqor_null_obj_error");

                    self.pending_ephemeral_arc_temps = saved_ephem;
                    self.current_block = nonnull_blk;
                }
                let base_ty = self.operand_ty(&base_op);
                let val_ty = self.operand_ty(&val_op);
                let chk = if check_null == 2 { 1 } else { 0 };
                let dummy = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_obj_store_weak".to_string(),
                        args: vec![
                            base_op,
                            MirOperand::ConstInt(total_offset),
                            val_op,
                            MirOperand::ConstInt(chk),
                        ],
                        arg_types: vec![base_ty, TyKind::Int64, val_ty, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
            MirFieldStorageKind::DynamicAny => {
                let raw = self.lower_expr(val_expr);
                let val_ty = val_expr.ty();
                let mut temp_box = None;
                let (new_val, new_tag) =
                    if let Some(s_layout) = self.value_struct_layout(&val_ty) {
                        let b = self.emit_struct_box_temp(raw, s_layout.type_id);
                        temp_box = Some(b);
                        (
                            MirOperand::Local(b),
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                        )
                    } else if val_ty == TyKind::None {
                        (
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(crate::runtime::TAG_NONE),
                        )
                    } else {
                        let raw = self.ensure_dynamic_if_typed_list(raw, &val_ty);
                        let tag = self.value_tag_operand(&raw, val_expr);
                        let packed = if self.operand_ty(&raw) == TyKind::Float64 {
                            self.pack_float64_to_i64_bits(raw)
                        } else if self.operand_ty(&raw) == TyKind::Bool {
                            self.ensure_i64_from_bool(raw)
                        } else {
                            raw
                        };
                        (packed, tag)
                    };

                // Atomic 2-slot tagged store via `talqor_intrinsic_obj_store_any` (`#120` Bonus
                // Gap 3 / `#126` A3). Do not bake `ARC_STORE_FLAG_NON_HEAP_BASE` here so folded
                // inlined `c.s` stores stay heap-checked; codegen ORs bit 4 on non-heap bases.
                self.emit_obj_store_any(
                    base_op,
                    total_offset,
                    new_val.clone(),
                    new_tag.clone(),
                    crate::runtime::ARC_STORE_FLAG_RETAIN_NEW,
                    check_null,
                );

                if let Some(b) = temp_box {
                    self.emit_release_temp_box(b);
                } else if let MirOperand::Local(temp_id) = new_val {
                    if self.temp_locals.contains(&temp_id)
                        && !self.moved_locals.contains(&temp_id)
                        && !self.borrowed_temps.contains(&temp_id)
                    {
                        let lty = self.locals[temp_id as usize].ty.clone();
                        if self.is_arc_pointer_ty(&lty) {
                            let rel_dummy = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                rel_dummy,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(lty.tag()),
                                        MirOperand::Local(temp_id),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ));
                            self.moved_locals.insert(temp_id);
                            self.zero_moved_temp_in_loop(&MirOperand::Local(temp_id));
                        } else if lty == TyKind::Any {
                            let rel_dummy = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                rel_dummy,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".to_string(),
                                    args: vec![new_tag, MirOperand::Local(temp_id)],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ));
                            self.moved_locals.insert(temp_id);
                            if !self.loop_stack.is_empty() {
                                self.emit(MirStmt::Assign(
                                    temp_id,
                                    MirRValue::Use(MirOperand::ConstInt(0)),
                                ));
                            }
                        }
                    }
                }
            }
            MirFieldStorageKind::InlineStruct { struct_name, .. } => {
                let sub_layout = self
                    .type_layouts
                    .get(struct_name)
                    .cloned()
                    .expect("inline struct layout must exist");
                let raw = self.lower_expr(val_expr);
                if self.is_value_struct_ty(&val_expr.ty())
                    && self.is_value_struct_ty(&self.operand_ty(&raw))
                {
                    self.emit_copy_struct_at_offsets(
                        base_op,
                        total_offset,
                        check_null,
                        raw,
                        0,
                        0,
                        &sub_layout,
                    );
                } else {
                    let tmp_slot = self.emit_struct_stack_alloc(&sub_layout);
                    self.emit_struct_unbox(
                        MirOperand::Local(tmp_slot),
                        raw.clone(),
                        sub_layout.type_id,
                    );
                    self.release_fresh_boxed_any_or_arc_temp(&raw, &val_expr.ty());
                    self.emit_copy_struct_at_offsets(
                        base_op,
                        total_offset,
                        check_null,
                        MirOperand::Local(tmp_slot),
                        0,
                        0,
                        &sub_layout,
                    );
                }
            }
            MirFieldStorageKind::EnumPayload { .. } => {
                unreachable!("enum payload slots are immutable after construction")
            }
        }
    }

    fn emit_copy_struct(
        &mut self,
        dst_ptr: MirOperand,
        src_ptr: MirOperand,
        layout: &MirTypeLayout,
    ) {
        self.emit_copy_struct_at_offsets(dst_ptr, 0, 0, src_ptr, 0, 0, layout);
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_copy_struct_at_offsets(
        &mut self,
        dst_base: MirOperand,
        dst_off: i64,
        dst_check_null: i64,
        src_base: MirOperand,
        src_off: i64,
        src_check_null: i64,
        layout: &MirTypeLayout,
    ) {
        if src_check_null == 2 || dst_check_null == 2 {
            let cond = if src_check_null == 2 && dst_check_null == 2 {
                let s_null = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    s_null,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        src_base.clone(),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                ));
                let d_null = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    d_null,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        dst_base.clone(),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                ));
                let any_null = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    any_null,
                    MirRValue::BinaryOp(
                        BinaryOp::Or,
                        MirOperand::Local(s_null),
                        MirOperand::Local(d_null),
                        TyKind::Bool,
                    ),
                ));
                any_null
            } else if src_check_null == 2 {
                let s_null = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    s_null,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        src_base.clone(),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                ));
                s_null
            } else {
                let d_null = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    d_null,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        dst_base.clone(),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                ));
                d_null
            };

            let null_blk = self.new_block();
            let ok_blk = self.new_block();
            let done_blk = self.new_block();
            self.set_terminator(
                self.current_block,
                MirTerminator::Branch {
                    cond: MirOperand::Local(cond),
                    then_block: null_blk,
                    else_block: ok_blk,
                },
            );

            self.current_block = null_blk;
            let err_dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                err_dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_null_obj_error".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Void,
                },
            ));
            self.set_terminator(null_blk, MirTerminator::Goto(done_blk));

            self.current_block = ok_blk;
            let inner_src_chk = if src_check_null == 2 {
                0
            } else {
                src_check_null
            };
            let inner_dst_chk = if dst_check_null == 2 {
                0
            } else {
                dst_check_null
            };
            self.emit_copy_struct_at_offsets(
                dst_base,
                dst_off,
                inner_dst_chk,
                src_base,
                src_off,
                inner_src_chk,
                layout,
            );
            self.set_terminator(self.current_block, MirTerminator::Goto(done_blk));

            self.current_block = done_blk;
            return;
        }

        if layout.fields.is_empty() {
            if src_check_null != 0 {
                let _ = self.emit_mem_load_i64(src_base, 0, src_check_null);
            }
            if dst_check_null != 0 {
                let _ = self.emit_mem_load_i64(dst_base, 0, dst_check_null);
            }
            return;
        }

        let mut cur_src_chk = src_check_null;
        let mut cur_dst_chk = dst_check_null;

        for field in &layout.fields {
            let f_src_off = src_off + field.byte_offset;
            let f_dst_off = dst_off + field.byte_offset;
            match &field.storage {
                MirFieldStorageKind::ScalarI64 | MirFieldStorageKind::ScalarBool => {
                    let v = self.emit_mem_load_i64(src_base.clone(), f_src_off, cur_src_chk);
                    self.emit_mem_store_i64(
                        dst_base.clone(),
                        f_dst_off,
                        MirOperand::Local(v),
                        cur_dst_chk,
                    );
                }
                MirFieldStorageKind::ScalarF64 => {
                    let v = self.emit_mem_load_f64(src_base.clone(), f_src_off, cur_src_chk);
                    self.emit_mem_store_f64(
                        dst_base.clone(),
                        f_dst_off,
                        MirOperand::Local(v),
                        cur_dst_chk,
                    );
                }
                MirFieldStorageKind::ArcPtr { tag } => {
                    let v = self.emit_obj_load_ptr(
                        TyKind::Int64,
                        src_base.clone(),
                        f_src_off,
                        *tag,
                        cur_src_chk,
                    );
                    self.emit_obj_store_ptr(
                        dst_base.clone(),
                        f_dst_off,
                        *tag,
                        MirOperand::Local(v),
                        0,
                        cur_dst_chk,
                    );
                }
                MirFieldStorageKind::WeakPtr => {
                    let v = self.emit_obj_load_ptr(
                        TyKind::Int64,
                        src_base.clone(),
                        f_src_off,
                        crate::runtime::TAG_WEAK,
                        cur_src_chk,
                    );
                    self.emit_obj_store_ptr(
                        dst_base.clone(),
                        f_dst_off,
                        crate::runtime::TAG_WEAK,
                        MirOperand::Local(v),
                        0,
                        cur_dst_chk,
                    );
                }
                MirFieldStorageKind::ScalarNullable => {
                    let v = self.emit_mem_load_i64(src_base.clone(), f_src_off, cur_src_chk);
                    let t = self.emit_mem_load_i64(src_base.clone(), f_src_off + 8, 0);
                    self.emit_mem_store_i64(
                        dst_base.clone(),
                        f_dst_off,
                        MirOperand::Local(v),
                        cur_dst_chk,
                    );
                    self.emit_mem_store_i64(
                        dst_base.clone(),
                        f_dst_off + 8,
                        MirOperand::Local(t),
                        0,
                    );
                }
                MirFieldStorageKind::DynamicAny | MirFieldStorageKind::EnumPayload { .. } => {
                    let new_v = self.emit_mem_load_i64(src_base.clone(), f_src_off, cur_src_chk);
                    let new_t = self.emit_mem_load_i64(src_base.clone(), f_src_off + 8, 0);
                    self.emit_obj_store_any(
                        dst_base.clone(),
                        f_dst_off,
                        MirOperand::Local(new_v),
                        MirOperand::Local(new_t),
                        crate::runtime::ARC_STORE_FLAG_RETAIN_NEW,
                        cur_dst_chk,
                    );
                }
                MirFieldStorageKind::InlineStruct { struct_name, .. } => {
                    let sub_layout = self
                        .type_layouts
                        .get(struct_name)
                        .cloned()
                        .expect("inline struct layout must exist");
                    self.emit_copy_struct_at_offsets(
                        dst_base.clone(),
                        f_dst_off,
                        cur_dst_chk,
                        src_base.clone(),
                        f_src_off,
                        cur_src_chk,
                        &sub_layout,
                    );
                }
            }
            cur_src_chk = 0;
            cur_dst_chk = 0;
        }
    }

    fn assign_into_value_struct_slot(
        &mut self,
        dst_slot: MirOperand,
        raw_val: MirOperand,
        src_expr_ty: &TyKind,
        layout: &MirTypeLayout,
    ) {
        if self.is_value_struct_ty(src_expr_ty)
            && self.is_value_struct_ty(&self.operand_ty(&raw_val))
        {
            self.emit_copy_struct(dst_slot, raw_val, layout);
        } else {
            self.emit_struct_unbox(dst_slot, raw_val.clone(), layout.type_id);
            self.release_fresh_boxed_any_or_arc_temp(&raw_val, src_expr_ty);
        }
    }

    fn acquire_mutable_struct_place(
        &mut self,
        root_expr: &HirExpr,
    ) -> (MirOperand, Option<StructWriteBack>) {
        let Some(layout) = self.value_struct_layout(&root_expr.ty()) else {
            return (self.lower_expr(root_expr), None);
        };

        match root_expr {
            HirExpr::Var { name, .. } => {
                if let Some(&var_id) = self.named_locals.get(name) {
                    let stored_ty = self.locals[var_id as usize].ty.clone();
                    if self.is_value_struct_ty(&stored_ty) {
                        (MirOperand::Local(var_id), None)
                    } else {
                        let tmp_slot = self.emit_struct_stack_alloc(&layout);
                        self.emit_struct_unbox(
                            MirOperand::Local(tmp_slot),
                            MirOperand::Local(var_id),
                            layout.type_id,
                        );
                        (
                            MirOperand::Local(tmp_slot),
                            Some(StructWriteBack::BoxedVar {
                                tmp_slot,
                                var_id,
                                stored_ty,
                                layout,
                            }),
                        )
                    }
                } else {
                    (MirOperand::Local(self.emit_struct_stack_alloc(&layout)), None)
                }
            }
            HirExpr::SelfExpr(_) => {
                if let Some(&self_id) = self.named_locals.get("self") {
                    (MirOperand::Local(self_id), None)
                } else {
                    (MirOperand::Local(self.emit_struct_stack_alloc(&layout)), None)
                }
            }
            HirExpr::IndexGet {
                object,
                index,
                obj_ty,
                ..
            } if matches!(obj_ty, TyKind::List(_) | TyKind::Dict | TyKind::Tuple) => {
                let container = self.lower_expr(object);
                let raw_idx = self.lower_expr(index);
                let idx = if *obj_ty == TyKind::Dict {
                    self.ensure_string_expr(raw_idx, index)
                } else {
                    raw_idx
                };
                let box_tmp = match obj_ty {
                    TyKind::List(elem) if !self.classify_list_elem_storage(elem).is_dynamic() => {
                        self.emit_typed_list_load_ptr(
                            TyKind::Int64,
                            container.clone(),
                            idx.clone(),
                            crate::runtime::TAG_OBJECT,
                            2,
                        )
                    }
                    _ => {
                        let get_fn = match obj_ty {
                            TyKind::List(_) => "talqor_list_get_data",
                            TyKind::Dict => "talqor_dict_get_data",
                            TyKind::Tuple => "talqor_tuple_get_data",
                            _ => unreachable!(),
                        };
                        let bt = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            bt,
                            MirRValue::RuntimeCall {
                                func: get_fn.to_string(),
                                args: vec![container.clone(), idx.clone()],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ));
                        bt
                    }
                };
                let tmp_slot = self.emit_struct_stack_alloc(&layout);
                self.emit_struct_unbox(
                    MirOperand::Local(tmp_slot),
                    MirOperand::Local(box_tmp),
                    layout.type_id,
                );
                self.emit_release_temp_box(box_tmp);
                (
                    MirOperand::Local(tmp_slot),
                    Some(StructWriteBack::Index {
                        tmp_slot,
                        container,
                        index: idx,
                        obj_ty: obj_ty.clone(),
                        layout,
                    }),
                )
            }
            HirExpr::CaptureGet { idx, .. } => {
                let op = self.lower_expr(root_expr);
                if let MirOperand::Local(tmp_slot) = op {
                    (
                        MirOperand::Local(tmp_slot),
                        Some(StructWriteBack::Capture {
                            tmp_slot,
                            idx: *idx,
                            layout,
                        }),
                    )
                } else {
                    (op, None)
                }
            }
            _ => (self.lower_expr(root_expr), None),
        }
    }

    fn commit_struct_write_back(&mut self, wb: StructWriteBack) {
        match wb {
            StructWriteBack::BoxedVar {
                tmp_slot,
                var_id,
                stored_ty,
                layout,
            } => {
                if self.is_arc_pointer_ty(&stored_ty) {
                    let new_box =
                        self.emit_struct_box_temp(MirOperand::Local(tmp_slot), layout.type_id);
                    let dummy = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_release".to_string(),
                            args: vec![
                                MirOperand::ConstInt(stored_ty.tag()),
                                MirOperand::Local(var_id),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        var_id,
                        MirRValue::Use(MirOperand::Local(new_box)),
                    ));
                } else {
                    let box_obj = self.emit_struct_box_owned(
                        MirOperand::Local(tmp_slot),
                        &layout,
                        TyKind::Object,
                    );
                    if let Some(&tag_local) = self.tagged_locals.get(&var_id) {
                        self.emit(MirStmt::Assign(
                            tag_local,
                            MirRValue::Use(MirOperand::ConstInt(crate::runtime::TAG_OBJECT)),
                        ));
                    }
                    self.emit(MirStmt::Assign(
                        var_id,
                        MirRValue::Use(MirOperand::Local(box_obj)),
                    ));
                }
            }
            StructWriteBack::Index {
                tmp_slot,
                container,
                index,
                obj_ty,
                layout,
            } => {
                let new_box =
                    self.emit_struct_box_temp(MirOperand::Local(tmp_slot), layout.type_id);
                if let TyKind::List(ref elem) = obj_ty {
                    if !self.classify_list_elem_storage(elem).is_dynamic() {
                        self.emit_typed_list_store_ptr(
                            container,
                            index,
                            crate::runtime::TAG_OBJECT,
                            MirOperand::Local(new_box),
                            0,
                            2,
                        );
                        return;
                    }
                }
                let set_fn = match obj_ty {
                    TyKind::List(_) => "talqor_list_set",
                    TyKind::Dict => "talqor_dict_set",
                    TyKind::Tuple => "talqor_tuple_set",
                    _ => return,
                };
                let dummy = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: set_fn.to_string(),
                        args: vec![
                            container,
                            index,
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            MirOperand::Local(new_box),
                        ],
                        arg_types: vec![
                            TyKind::Int64,
                            TyKind::Int64,
                            TyKind::Int64,
                            TyKind::Int64,
                        ],
                        ret_ty: TyKind::Void,
                    },
                ));
                self.emit_release_temp_box(new_box);
            }
            StructWriteBack::Capture {
                tmp_slot,
                idx,
                layout,
            } => {
                let env_local = self.named_locals.get("__env").copied().unwrap_or(0);
                let new_box =
                    self.emit_struct_box_temp(MirOperand::Local(tmp_slot), layout.type_id);
                let dummy = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_closure_set_env".to_string(),
                        args: vec![
                            MirOperand::Local(env_local),
                            MirOperand::ConstInt(idx as i64),
                            MirOperand::Local(new_box),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
                self.emit(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_closure_set_env_tag".to_string(),
                        args: vec![
                            MirOperand::Local(env_local),
                            MirOperand::ConstInt(idx as i64),
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
                self.emit_release_temp_box(new_box);
            }
        }
    }

    fn lower_method_call(
        &mut self,
        object: &HirExpr,
        method_name: &str,
        args: &[HirExpr],
        ty: &TyKind,
    ) -> MirOperand {
        let param_tys = self.func_sigs.get(method_name).cloned();

        if self.is_value_struct_ty(&object.ty()) {
            let (root_expr, sub_offset) = self.peel_inline_struct_chain(object);
            if self.is_value_struct_ty(&root_expr.ty()) {
                let (root_base, write_back) = self.acquire_mutable_struct_place(root_expr);
                let self_ptr = self.emit_ptr_offset(root_base, sub_offset);

                let mut temp_boxes = Vec::new();
                let mut pending_any_tags = Vec::new();
                let mut call_args = Vec::with_capacity(1 + args.len());
                call_args.push(self_ptr);
                for (i, a) in args.iter().enumerate() {
                    let target_pty = param_tys.as_ref().and_then(|p| p.get(i + 1));
                    let want_any_tag = target_pty == Some(&TyKind::Any) && i + 1 < 32;
                    let (coerced, maybe_tag) = self.coerce_call_arg_with_any_tag(
                        a,
                        target_pty,
                        want_any_tag,
                        &mut temp_boxes,
                    );
                    if let Some(tag_op) = maybe_tag {
                        pending_any_tags.push(((i + 1) as i64, tag_op));
                    }
                    call_args.push(coerced);
                }

                let res_op = if let Some(ret_layout) = self.value_struct_layout(ty) {
                    let sret_tmp = self.emit_struct_stack_alloc(&ret_layout);
                    let mut sret_args = Vec::with_capacity(1 + call_args.len());
                    sret_args.push(MirOperand::Local(sret_tmp));
                    sret_args.append(&mut call_args);
                    self.emit_set_any_arg_tags(pending_any_tags);
                    let dummy = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::Call {
                            func: method_name.to_string(),
                            args: sret_args,
                            ret_ty: TyKind::Void,
                        },
                    ));
                    MirOperand::Local(sret_tmp)
                } else if *ty == TyKind::Any {
                    let (tmp, tag_tmp) = self.alloc_owned_any_temp_pair();
                    self.emit_set_any_arg_tags(pending_any_tags);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::Call {
                            func: method_name.to_string(),
                            args: call_args,
                            ret_ty: ty.clone(),
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tag_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_take_any_ret_tag".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    MirOperand::Local(tmp)
                } else {
                    let tmp = self.new_arc_temp(if *ty == TyKind::Void {
                        TyKind::Int64
                    } else {
                        ty.clone()
                    });
                    self.emit_set_any_arg_tags(pending_any_tags);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::Call {
                            func: method_name.to_string(),
                            args: call_args,
                            ret_ty: ty.clone(),
                        },
                    ));
                    self.reconstruct_scalar_nullable_tag(tmp, ty);
                    MirOperand::Local(tmp)
                };

                for b in temp_boxes {
                    self.emit_release_temp_box(b);
                }
                if let Some(wb) = write_back {
                    self.commit_struct_write_back(wb);
                }
                return res_op;
            } else {
                // Heap-class-rooted inline struct receiver (`entity.pos.mutate()`).
                let root_base = self.lower_expr(root_expr);
                let mut temp_boxes = Vec::new();
                let mut pending_any_tags = Vec::new();
                let mut user_arg_ops = Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    let target_pty = param_tys.as_ref().and_then(|p| p.get(i + 1));
                    let want_any_tag = target_pty == Some(&TyKind::Any) && i + 1 < 32;
                    let (coerced, maybe_tag) = self.coerce_call_arg_with_any_tag(
                        a,
                        target_pty,
                        want_any_tag,
                        &mut temp_boxes,
                    );
                    if let Some(tag_op) = maybe_tag {
                        pending_any_tags.push(((i + 1) as i64, tag_op));
                    }
                    user_arg_ops.push(coerced);
                }

                let ret_layout = self.value_struct_layout(ty);
                let (res_local, res_any_tag) = if let Some(ref rl) = ret_layout {
                    (self.emit_struct_stack_alloc(rl), None)
                } else if *ty == TyKind::Any {
                    let (dst, tag_tmp) = self.alloc_owned_any_temp_pair();
                    (dst, Some(tag_tmp))
                } else {
                    (
                        self.new_arc_temp(if *ty == TyKind::Void {
                            TyKind::Int64
                        } else {
                            ty.clone()
                        }),
                        None,
                    )
                };

                if self.try_depth > 0 {
                    let is_null = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        is_null,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            root_base.clone(),
                            MirOperand::ConstInt(0),
                            TyKind::Bool,
                        ),
                    ));
                    let null_blk = self.new_block();
                    let ok_blk = self.new_block();
                    let done_blk = self.new_block();
                    self.set_terminator(
                        self.current_block,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(is_null),
                            then_block: null_blk,
                            else_block: ok_blk,
                        },
                    );

                    self.current_block = null_blk;
                    if let Some(tag_tmp) = res_any_tag {
                        self.emit(MirStmt::Assign(
                            res_local,
                            MirRValue::Use(MirOperand::ConstInt(0)),
                        ));
                        self.emit(MirStmt::Assign(
                            tag_tmp,
                            MirRValue::Use(MirOperand::ConstInt(crate::runtime::TAG_NONE)),
                        ));
                    }
                    let err_dummy = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        err_dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_null_obj_error".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.set_terminator(null_blk, MirTerminator::Goto(done_blk));

                    self.current_block = ok_blk;
                    let addr = self.emit_ptr_offset(root_base, sub_offset);
                    if ret_layout.is_some() {
                        let mut sret_args = Vec::with_capacity(2 + user_arg_ops.len());
                        sret_args.push(MirOperand::Local(res_local));
                        sret_args.push(addr);
                        sret_args.append(&mut user_arg_ops);
                        self.emit_set_any_arg_tags(pending_any_tags);
                        let dummy = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::Call {
                                func: method_name.to_string(),
                                args: sret_args,
                                ret_ty: TyKind::Void,
                            },
                        ));
                    } else {
                        let mut call_args = Vec::with_capacity(1 + user_arg_ops.len());
                        call_args.push(addr);
                        call_args.append(&mut user_arg_ops);
                        self.emit_set_any_arg_tags(pending_any_tags);
                        self.emit(MirStmt::Assign(
                            res_local,
                            MirRValue::Call {
                                func: method_name.to_string(),
                                args: call_args,
                                ret_ty: ty.clone(),
                            },
                        ));
                        if let Some(tag_tmp) = res_any_tag {
                            self.emit(MirStmt::Assign(
                                tag_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_take_any_ret_tag".to_string(),
                                    args: vec![],
                                    arg_types: vec![],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                        }
                    }
                    self.set_terminator(ok_blk, MirTerminator::Goto(done_blk));

                    self.current_block = done_blk;
                } else {
                    let _ = self.emit_mem_load_i64(root_base.clone(), 0, 1);
                    let addr = self.emit_ptr_offset(root_base, sub_offset);
                    if ret_layout.is_some() {
                        let mut sret_args = Vec::with_capacity(2 + user_arg_ops.len());
                        sret_args.push(MirOperand::Local(res_local));
                        sret_args.push(addr);
                        sret_args.append(&mut user_arg_ops);
                        self.emit_set_any_arg_tags(pending_any_tags);
                        let dummy = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::Call {
                                func: method_name.to_string(),
                                args: sret_args,
                                ret_ty: TyKind::Void,
                            },
                        ));
                    } else {
                        let mut call_args = Vec::with_capacity(1 + user_arg_ops.len());
                        call_args.push(addr);
                        call_args.append(&mut user_arg_ops);
                        self.emit_set_any_arg_tags(pending_any_tags);
                        self.emit(MirStmt::Assign(
                            res_local,
                            MirRValue::Call {
                                func: method_name.to_string(),
                                args: call_args,
                                ret_ty: ty.clone(),
                            },
                        ));
                        if let Some(tag_tmp) = res_any_tag {
                            self.emit(MirStmt::Assign(
                                tag_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_take_any_ret_tag".to_string(),
                                    args: vec![],
                                    arg_types: vec![],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                        }
                    }
                }

                for b in temp_boxes {
                    self.emit_release_temp_box(b);
                }
                if ret_layout.is_none() && res_any_tag.is_none() {
                    self.reconstruct_scalar_nullable_tag(res_local, ty);
                }
                return MirOperand::Local(res_local);
            }
        }

        // Standard heap-class receiver
        let obj = self.lower_expr(object);
        let mut temp_boxes = Vec::new();
        let mut pending_any_tags = Vec::new();
        let mut call_args = Vec::with_capacity(1 + args.len());
        call_args.push(obj);
        for (i, a) in args.iter().enumerate() {
            let target_pty = param_tys.as_ref().and_then(|p| p.get(i + 1));
            let want_any_tag = target_pty == Some(&TyKind::Any) && i + 1 < 32;
            let (coerced, maybe_tag) = self.coerce_call_arg_with_any_tag(
                a,
                target_pty,
                want_any_tag,
                &mut temp_boxes,
            );
            if let Some(tag_op) = maybe_tag {
                pending_any_tags.push(((i + 1) as i64, tag_op));
            }
            call_args.push(coerced);
        }

        if let Some(ret_layout) = self.value_struct_layout(ty) {
            let sret_tmp = self.emit_struct_stack_alloc(&ret_layout);
            let mut sret_args = Vec::with_capacity(1 + call_args.len());
            sret_args.push(MirOperand::Local(sret_tmp));
            sret_args.append(&mut call_args);
            self.emit_set_any_arg_tags(pending_any_tags);
            let dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::Call {
                    func: method_name.to_string(),
                    args: sret_args,
                    ret_ty: TyKind::Void,
                },
            ));
            for b in temp_boxes {
                self.emit_release_temp_box(b);
            }
            MirOperand::Local(sret_tmp)
        } else if *ty == TyKind::Any {
            let (tmp, tag_tmp) = self.alloc_owned_any_temp_pair();
            self.emit_set_any_arg_tags(pending_any_tags);
            self.emit(MirStmt::Assign(
                tmp,
                MirRValue::Call {
                    func: method_name.to_string(),
                    args: call_args,
                    ret_ty: ty.clone(),
                },
            ));
            self.emit(MirStmt::Assign(
                tag_tmp,
                MirRValue::RuntimeCall {
                    func: "talqor_take_any_ret_tag".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Int64,
                },
            ));
            for b in temp_boxes {
                self.emit_release_temp_box(b);
            }
            MirOperand::Local(tmp)
        } else {
            let tmp = self.new_arc_temp(if *ty == TyKind::Void {
                TyKind::Int64
            } else {
                ty.clone()
            });
            self.emit_set_any_arg_tags(pending_any_tags);
            self.emit(MirStmt::Assign(
                tmp,
                MirRValue::Call {
                    func: method_name.to_string(),
                    args: call_args,
                    ret_ty: ty.clone(),
                },
            ));
            for b in temp_boxes {
                self.emit_release_temp_box(b);
            }
            self.reconstruct_scalar_nullable_tag(tmp, ty);
            MirOperand::Local(tmp)
        }
    }

    fn lower_virtual_method_call(
        &mut self,
        object: &HirExpr,
        base_class: &str,
        vtable_slot: usize,
        static_target: &str,
        args: &[HirExpr],
        ty: &TyKind,
    ) -> MirOperand {
        let param_tys = self.func_sigs.get(static_target).cloned();
        let obj = self.lower_expr(object);
        let mut temp_boxes = Vec::new();
        let mut pending_any_tags = Vec::new();
        let mut call_args = Vec::with_capacity(1 + args.len());
        call_args.push(obj.clone());
        for (i, a) in args.iter().enumerate() {
            let target_pty = param_tys.as_ref().and_then(|p| p.get(i + 1));
            let want_any_tag = target_pty == Some(&TyKind::Any) && i + 1 < 32;
            let (coerced, maybe_tag) = self.coerce_call_arg_with_any_tag(
                a,
                target_pty,
                want_any_tag,
                &mut temp_boxes,
            );
            if let Some(tag_op) = maybe_tag {
                pending_any_tags.push(((i + 1) as i64, tag_op));
            }
            call_args.push(coerced);
        }

        if let Some(ret_layout) = self.value_struct_layout(ty) {
            let sret_tmp = self.emit_struct_stack_alloc(&ret_layout);
            let mut sret_args = Vec::with_capacity(1 + call_args.len());
            sret_args.push(MirOperand::Local(sret_tmp));
            sret_args.append(&mut call_args);
            self.emit_set_any_arg_tags(pending_any_tags);
            let dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::VirtualCall {
                    receiver: obj,
                    base_class: base_class.to_string(),
                    vtable_slot,
                    args: sret_args,
                    ret_ty: TyKind::Void,
                },
            ));
            for b in temp_boxes {
                self.emit_release_temp_box(b);
            }
            MirOperand::Local(sret_tmp)
        } else if *ty == TyKind::Any {
            let (tmp, tag_tmp) = self.alloc_owned_any_temp_pair();
            self.emit_set_any_arg_tags(pending_any_tags);
            self.emit(MirStmt::Assign(
                tmp,
                MirRValue::VirtualCall {
                    receiver: obj,
                    base_class: base_class.to_string(),
                    vtable_slot,
                    args: call_args,
                    ret_ty: ty.clone(),
                },
            ));
            self.emit(MirStmt::Assign(
                tag_tmp,
                MirRValue::RuntimeCall {
                    func: "talqor_take_any_ret_tag".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Int64,
                },
            ));
            for b in temp_boxes {
                self.emit_release_temp_box(b);
            }
            MirOperand::Local(tmp)
        } else {
            let tmp = self.new_arc_temp(if *ty == TyKind::Void {
                TyKind::Int64
            } else {
                ty.clone()
            });
            self.emit_set_any_arg_tags(pending_any_tags);
            self.emit(MirStmt::Assign(
                tmp,
                MirRValue::VirtualCall {
                    receiver: obj,
                    base_class: base_class.to_string(),
                    vtable_slot,
                    args: call_args,
                    ret_ty: ty.clone(),
                },
            ));
            for b in temp_boxes {
                self.emit_release_temp_box(b);
            }
            self.reconstruct_scalar_nullable_tag(tmp, ty);
            MirOperand::Local(tmp)
        }
    }

    fn emit_nullable_str_eq(&mut self, l: MirOperand, r: MirOperand) -> MirOperand {
        let res = self.new_temp(TyKind::Bool);
        let same_ptr = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            same_ptr,
            MirRValue::BinaryOp(BinaryOp::Eq, l.clone(), r.clone(), TyKind::Bool),
        ));
        let same_blk = self.new_block();
        let check_l_blk = self.new_block();
        let check_r_blk = self.new_block();
        let false_blk = self.new_block();
        let cmp_blk = self.new_block();
        let merge_blk = self.new_block();

        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(same_ptr),
                then_block: same_blk,
                else_block: check_l_blk,
            },
        );

        self.current_block = same_blk;
        self.emit(MirStmt::Assign(
            res,
            MirRValue::Use(MirOperand::ConstBool(true)),
        ));
        self.set_terminator(same_blk, MirTerminator::Goto(merge_blk));

        self.current_block = check_l_blk;
        let l_null = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            l_null,
            MirRValue::BinaryOp(BinaryOp::Eq, l.clone(), MirOperand::ConstInt(0), TyKind::Bool),
        ));
        self.set_terminator(
            check_l_blk,
            MirTerminator::Branch {
                cond: MirOperand::Local(l_null),
                then_block: false_blk,
                else_block: check_r_blk,
            },
        );

        self.current_block = check_r_blk;
        let r_null = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            r_null,
            MirRValue::BinaryOp(BinaryOp::Eq, r.clone(), MirOperand::ConstInt(0), TyKind::Bool),
        ));
        self.set_terminator(
            check_r_blk,
            MirTerminator::Branch {
                cond: MirOperand::Local(r_null),
                then_block: false_blk,
                else_block: cmp_blk,
            },
        );

        self.current_block = false_blk;
        self.emit(MirStmt::Assign(
            res,
            MirRValue::Use(MirOperand::ConstBool(false)),
        ));
        self.set_terminator(false_blk, MirTerminator::Goto(merge_blk));

        self.current_block = cmp_blk;
        let raw_eq = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            raw_eq,
            MirRValue::RuntimeCall {
                func: "talqor_str_eq".to_string(),
                args: vec![l, r],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));
        let eq_bool = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            eq_bool,
            MirRValue::BinaryOp(
                BinaryOp::Ne,
                MirOperand::Local(raw_eq),
                MirOperand::ConstInt(0),
                TyKind::Bool,
            ),
        ));
        self.emit(MirStmt::Assign(
            res,
            MirRValue::Use(MirOperand::Local(eq_bool)),
        ));
        self.set_terminator(cmp_blk, MirTerminator::Goto(merge_blk));

        self.current_block = merge_blk;
        MirOperand::Local(res)
    }

    fn peel_value_struct_bitcast<'a>(
        &self,
        expr: &'a HirExpr,
    ) -> Option<(&'a HirExpr, MirTypeLayout)> {
        if let Some(layout) = self.value_struct_layout(&expr.ty()) {
            return Some((expr, layout));
        }
        if let HirExpr::BitCast { expr: inner, ty } = expr {
            if matches!(ty, TyKind::Any | TyKind::Object | TyKind::Nullable(_)) {
                return self.peel_value_struct_bitcast(inner);
            }
        }
        None
    }

    fn emit_boxed_vs_unboxed_struct_eq(
        &mut self,
        unboxed_addr: MirOperand,
        boxed_op: MirOperand,
        boxed_ty: &TyKind,
        s_layout: &MirTypeLayout,
    ) -> LocalId {
        self.requested_struct_eq.insert(s_layout.name.clone());
        let eq_fn_name = format!("__talqor_struct_eq__{}", s_layout.name);
        let res = self.new_temp(TyKind::Bool);
        let false_blk = self.new_block();
        let merge_blk = self.new_block();

        let check_nonnull_blk = if *boxed_ty == TyKind::Any {
            let tag_op = match self.dynamic_tag_for_operand(&boxed_op) {
                Some(tl) => MirOperand::Local(tl),
                None => MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
            };
            let is_obj_tag = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                is_obj_tag,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    tag_op,
                    MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                    TyKind::Bool,
                ),
            ));
            let nn_blk = self.new_block();
            self.set_terminator(
                self.current_block,
                MirTerminator::Branch {
                    cond: MirOperand::Local(is_obj_tag),
                    then_block: nn_blk,
                    else_block: false_blk,
                },
            );
            nn_blk
        } else {
            self.current_block
        };

        self.current_block = check_nonnull_blk;
        let is_nonnull = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            is_nonnull,
            MirRValue::BinaryOp(
                BinaryOp::Ne,
                boxed_op.clone(),
                MirOperand::ConstInt(0),
                TyKind::Bool,
            ),
        ));
        let check_tid_or_cmp_blk = self.new_block();
        self.set_terminator(
            check_nonnull_blk,
            MirTerminator::Branch {
                cond: MirOperand::Local(is_nonnull),
                then_block: check_tid_or_cmp_blk,
                else_block: false_blk,
            },
        );

        let cmp_blk = if matches!(boxed_ty, TyKind::Any | TyKind::Object) {
            self.current_block = check_tid_or_cmp_blk;
            let raw_tid_slot = self.emit_mem_load_i64(boxed_op.clone(), 8, 0);
            // `TalqorObjectHeader` packs `type_id: u32` at +8 and `gc_buf_slot: u32` at +12.
            let tid = self.new_temp(TyKind::Int64);
            #[cfg(target_endian = "little")]
            {
                self.emit(MirStmt::Assign(
                    tid,
                    MirRValue::BinaryOp(
                        BinaryOp::BitAnd,
                        MirOperand::Local(raw_tid_slot),
                        MirOperand::ConstInt(0xFFFF_FFFF),
                        TyKind::Int64,
                    ),
                ));
            }
            #[cfg(target_endian = "big")]
            {
                let shifted = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    shifted,
                    MirRValue::BinaryOp(
                        BinaryOp::Shr,
                        MirOperand::Local(raw_tid_slot),
                        MirOperand::ConstInt(32),
                        TyKind::Int64,
                    ),
                ));
                self.emit(MirStmt::Assign(
                    tid,
                    MirRValue::BinaryOp(
                        BinaryOp::BitAnd,
                        MirOperand::Local(shifted),
                        MirOperand::ConstInt(0xFFFF_FFFF),
                        TyKind::Int64,
                    ),
                ));
            }
            let tid_match = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                tid_match,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    MirOperand::Local(tid),
                    MirOperand::ConstInt(s_layout.type_id),
                    TyKind::Bool,
                ),
            ));
            let actual_cmp_blk = self.new_block();
            self.set_terminator(
                check_tid_or_cmp_blk,
                MirTerminator::Branch {
                    cond: MirOperand::Local(tid_match),
                    then_block: actual_cmp_blk,
                    else_block: false_blk,
                },
            );
            actual_cmp_blk
        } else {
            check_tid_or_cmp_blk
        };

        self.current_block = false_blk;
        self.emit(MirStmt::Assign(
            res,
            MirRValue::Use(MirOperand::ConstBool(false)),
        ));
        self.set_terminator(false_blk, MirTerminator::Goto(merge_blk));

        self.current_block = cmp_blk;
        let payload_addr = self.emit_ptr_offset(
            boxed_op.clone(),
            crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64,
        );
        let call_eq = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            call_eq,
            MirRValue::Call {
                func: eq_fn_name,
                args: vec![unboxed_addr, payload_addr],
                ret_ty: TyKind::Bool,
            },
        ));
        self.emit(MirStmt::Assign(
            res,
            MirRValue::Use(MirOperand::Local(call_eq)),
        ));
        self.set_terminator(cmp_blk, MirTerminator::Goto(merge_blk));

        self.current_block = merge_blk;
        self.release_fresh_boxed_any_or_arc_temp(&boxed_op, boxed_ty);
        res
    }

    fn try_lower_value_struct_equality(
        &mut self,
        left: &HirExpr,
        right: &HirExpr,
        negate: bool,
    ) -> Option<MirOperand> {
        let peeled_l = self.peel_value_struct_bitcast(left);
        let peeled_r = self.peel_value_struct_bitcast(right);
        let opt_l = self.nullable_value_struct_layout(&left.ty());
        let opt_r = self.nullable_value_struct_layout(&right.ty());

        let finish = |this: &mut Self, eq_local: LocalId| -> MirOperand {
            if negate {
                let neg = this.new_temp(TyKind::Bool);
                this.emit(MirStmt::Assign(
                    neg,
                    MirRValue::UnaryOp(UnaryOp::Not, MirOperand::Local(eq_local), TyKind::Bool),
                ));
                MirOperand::Local(neg)
            } else {
                MirOperand::Local(eq_local)
            }
        };

        if let (Some((l_expr, l_layout)), Some((r_expr, r_layout))) = (&peeled_l, &peeled_r) {
            let l_addr = self.lower_expr(l_expr);
            let r_addr = self.lower_expr(r_expr);
            if l_layout.name != r_layout.name {
                return Some(MirOperand::ConstBool(negate));
            }
            self.requested_struct_eq.insert(l_layout.name.clone());
            let eq_local = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                eq_local,
                MirRValue::Call {
                    func: format!("__talqor_struct_eq__{}", l_layout.name),
                    args: vec![l_addr, r_addr],
                    ret_ty: TyKind::Bool,
                },
            ));
            return Some(finish(self, eq_local));
        }

        if let Some((l_expr, s_layout)) = peeled_l {
            let r_ty = right.ty();
            if opt_r.as_ref().is_some_and(|rl| rl.name != s_layout.name) {
                let _ = self.lower_expr(l_expr);
                let r_op = self.lower_expr(right);
                self.release_fresh_boxed_any_or_arc_temp(&r_op, &r_ty);
                return Some(MirOperand::ConstBool(negate));
            }
            if opt_r.is_some() || matches!(r_ty, TyKind::Any | TyKind::Object) {
                let l_addr = self.lower_expr(l_expr);
                let r_op = self.lower_expr(right);
                let eq_local = self.emit_boxed_vs_unboxed_struct_eq(l_addr, r_op, &r_ty, &s_layout);
                return Some(finish(self, eq_local));
            }
        }

        if let Some((r_expr, s_layout)) = peeled_r {
            let l_ty = left.ty();
            if opt_l.as_ref().is_some_and(|ll| ll.name != s_layout.name) {
                let l_op = self.lower_expr(left);
                let _ = self.lower_expr(r_expr);
                self.release_fresh_boxed_any_or_arc_temp(&l_op, &l_ty);
                return Some(MirOperand::ConstBool(negate));
            }
            if opt_l.is_some() || matches!(l_ty, TyKind::Any | TyKind::Object) {
                let l_op = self.lower_expr(left);
                let r_addr = self.lower_expr(r_expr);
                let eq_local = self.emit_boxed_vs_unboxed_struct_eq(r_addr, l_op, &l_ty, &s_layout);
                return Some(finish(self, eq_local));
            }
        }

        if let (Some(l_layout), Some(r_layout)) = (opt_l.clone(), opt_r.clone()) {
            let l_ty = left.ty();
            let r_ty = right.ty();
            let l_box = self.lower_expr(left);
            let r_box = self.lower_expr(right);
            if l_layout.name != r_layout.name {
                let l_null = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    l_null,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        l_box.clone(),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                ));
                let r_null = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    r_null,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        r_box.clone(),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                ));
                let both_null = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    both_null,
                    MirRValue::BinaryOp(
                        BinaryOp::And,
                        MirOperand::Local(l_null),
                        MirOperand::Local(r_null),
                        TyKind::Bool,
                    ),
                ));
                self.release_fresh_boxed_any_or_arc_temp(&l_box, &l_ty);
                self.release_fresh_boxed_any_or_arc_temp(&r_box, &r_ty);
                return Some(finish(self, both_null));
            }

            self.requested_struct_eq.insert(l_layout.name.clone());
            let res = self.new_temp(TyKind::Bool);
            let check_r_blk;
            let false_blk;
            let cmp_blk;
            let merge_blk;

            if l_layout.may_contain_float_or_any(&self.type_layouts) {
                let l_null = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    l_null,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        l_box.clone(),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                ));
                let l_null_blk = self.new_block();
                check_r_blk = self.new_block();
                false_blk = self.new_block();
                cmp_blk = self.new_block();
                merge_blk = self.new_block();

                self.set_terminator(
                    self.current_block,
                    MirTerminator::Branch {
                        cond: MirOperand::Local(l_null),
                        then_block: l_null_blk,
                        else_block: check_r_blk,
                    },
                );

                self.current_block = l_null_blk;
                let r_also_null = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    r_also_null,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        r_box.clone(),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                ));
                self.emit(MirStmt::Assign(
                    res,
                    MirRValue::Use(MirOperand::Local(r_also_null)),
                ));
                self.set_terminator(l_null_blk, MirTerminator::Goto(merge_blk));
            } else {
                let same_ptr = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    same_ptr,
                    MirRValue::BinaryOp(BinaryOp::Eq, l_box.clone(), r_box.clone(), TyKind::Bool),
                ));
                let same_blk = self.new_block();
                let check_l_blk = self.new_block();
                check_r_blk = self.new_block();
                false_blk = self.new_block();
                cmp_blk = self.new_block();
                merge_blk = self.new_block();

                self.set_terminator(
                    self.current_block,
                    MirTerminator::Branch {
                        cond: MirOperand::Local(same_ptr),
                        then_block: same_blk,
                        else_block: check_l_blk,
                    },
                );

                self.current_block = same_blk;
                self.emit(MirStmt::Assign(
                    res,
                    MirRValue::Use(MirOperand::ConstBool(true)),
                ));
                self.set_terminator(same_blk, MirTerminator::Goto(merge_blk));

                self.current_block = check_l_blk;
                let l_null = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    l_null,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        l_box.clone(),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                ));
                self.set_terminator(
                    check_l_blk,
                    MirTerminator::Branch {
                        cond: MirOperand::Local(l_null),
                        then_block: false_blk,
                        else_block: check_r_blk,
                    },
                );
            }

            self.current_block = check_r_blk;
            let r_null = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                r_null,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    r_box.clone(),
                    MirOperand::ConstInt(0),
                    TyKind::Bool,
                ),
            ));
            self.set_terminator(
                check_r_blk,
                MirTerminator::Branch {
                    cond: MirOperand::Local(r_null),
                    then_block: false_blk,
                    else_block: cmp_blk,
                },
            );

            self.current_block = false_blk;
            self.emit(MirStmt::Assign(
                res,
                MirRValue::Use(MirOperand::ConstBool(false)),
            ));
            self.set_terminator(false_blk, MirTerminator::Goto(merge_blk));

            self.current_block = cmp_blk;
            let l_pay = self.emit_ptr_offset(
                l_box.clone(),
                crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64,
            );
            let r_pay = self.emit_ptr_offset(
                r_box.clone(),
                crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64,
            );
            let call_eq = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                call_eq,
                MirRValue::Call {
                    func: format!("__talqor_struct_eq__{}", l_layout.name),
                    args: vec![l_pay, r_pay],
                    ret_ty: TyKind::Bool,
                },
            ));
            self.emit(MirStmt::Assign(
                res,
                MirRValue::Use(MirOperand::Local(call_eq)),
            ));
            self.set_terminator(cmp_blk, MirTerminator::Goto(merge_blk));

            self.current_block = merge_blk;
            self.release_fresh_boxed_any_or_arc_temp(&l_box, &l_ty);
            self.release_fresh_boxed_any_or_arc_temp(&r_box, &r_ty);
            return Some(finish(self, res));
        }

        if let Some(s_layout) = opt_l.filter(|_| matches!(right.ty(), TyKind::Any | TyKind::Object))
        {
            let l_ty = left.ty();
            let r_ty = right.ty();
            let l_box = self.lower_expr(left);
            let r_op = self.lower_expr(right);
            let eq_local = self.emit_nullable_struct_vs_any_eq(l_box, &l_ty, r_op, &r_ty, &s_layout);
            return Some(finish(self, eq_local));
        }

        if let Some(s_layout) = opt_r.filter(|_| matches!(left.ty(), TyKind::Any | TyKind::Object))
        {
            let l_ty = left.ty();
            let r_ty = right.ty();
            let l_op = self.lower_expr(left);
            let r_box = self.lower_expr(right);
            let eq_local = self.emit_nullable_struct_vs_any_eq(r_box, &r_ty, l_op, &l_ty, &s_layout);
            return Some(finish(self, eq_local));
        }

        None
    }

    fn emit_nullable_struct_vs_any_eq(
        &mut self,
        opt_box: MirOperand,
        opt_ty: &TyKind,
        any_op: MirOperand,
        any_ty: &TyKind,
        s_layout: &MirTypeLayout,
    ) -> LocalId {
        let res = self.new_temp(TyKind::Bool);
        let opt_is_null = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            opt_is_null,
            MirRValue::BinaryOp(
                BinaryOp::Eq,
                opt_box.clone(),
                MirOperand::ConstInt(0),
                TyKind::Bool,
            ),
        ));
        let opt_null_blk = self.new_block();
        let opt_nonnull_blk = self.new_block();
        let merge_blk = self.new_block();
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(opt_is_null),
                then_block: opt_null_blk,
                else_block: opt_nonnull_blk,
            },
        );

        self.current_block = opt_null_blk;
        let other_is_null = if *any_ty == TyKind::Any {
            if let Some(tl) = self.dynamic_tag_for_operand(&any_op) {
                let t_none = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    t_none,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        MirOperand::Local(tl),
                        MirOperand::ConstInt(crate::runtime::TAG_NONE),
                        TyKind::Bool,
                    ),
                ));
                t_none
            } else {
                let p_zero = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    p_zero,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        any_op.clone(),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                ));
                p_zero
            }
        } else {
            let p_zero = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                p_zero,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    any_op.clone(),
                    MirOperand::ConstInt(0),
                    TyKind::Bool,
                ),
            ));
            p_zero
        };
        self.emit(MirStmt::Assign(
            res,
            MirRValue::Use(MirOperand::Local(other_is_null)),
        ));
        self.set_terminator(opt_null_blk, MirTerminator::Goto(merge_blk));

        self.current_block = opt_nonnull_blk;
        let opt_payload = self.emit_ptr_offset(
            opt_box.clone(),
            crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64,
        );
        let nonnull_eq =
            self.emit_boxed_vs_unboxed_struct_eq(opt_payload, any_op, any_ty, s_layout);
        self.emit(MirStmt::Assign(
            res,
            MirRValue::Use(MirOperand::Local(nonnull_eq)),
        ));
        self.set_terminator(self.current_block, MirTerminator::Goto(merge_blk));

        self.current_block = merge_blk;
        self.release_fresh_boxed_any_or_arc_temp(&opt_box, opt_ty);
        res
    }

    fn build_struct_eq_function(
        struct_name: &str,
        classes: &HashMap<String, hir::HirClass>,
        type_layouts: &BTreeMap<String, MirTypeLayout>,
        func_sigs: &HashMap<String, Vec<TyKind>>,
    ) -> (MirFunction, BTreeSet<String>) {
        let mut b =
            MirBuilder::new_with_context(classes.clone(), type_layouts.clone(), func_sigs.clone());
        b.current_return_ty = TyKind::Bool;

        let entry = b.new_block();
        b.current_block = entry;

        let lhs = b.new_local("lhs".to_string(), TyKind::Int64);
        let rhs = b.new_local("rhs".to_string(), TyKind::Int64);

        let Some(layout) = type_layouts.get(struct_name).cloned() else {
            b.set_terminator(entry, MirTerminator::Return(MirOperand::ConstBool(true)));
            return (
                MirFunction {
                    name: format!("__talqor_struct_eq__{}", struct_name),
                    sig: MirFuncSig {
                        params: vec![TyKind::Int64, TyKind::Int64],
                        return_ty: TyKind::Bool,
                    },
                    locals: b.locals,
                    blocks: b.blocks,
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals: b.moved_locals,
                },
                b.requested_struct_eq,
            );
        };

        if layout.fields.is_empty() {
            b.set_terminator(entry, MirTerminator::Return(MirOperand::ConstBool(true)));
            return (
                MirFunction {
                    name: format!("__talqor_struct_eq__{}", struct_name),
                    sig: MirFuncSig {
                        params: vec![TyKind::Int64, TyKind::Int64],
                        return_ty: TyKind::Bool,
                    },
                    locals: b.locals,
                    blocks: b.blocks,
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals: b.moved_locals,
                },
                b.requested_struct_eq,
            );
        }

        let ret_false_blk = b.new_block();
        b.set_terminator(
            ret_false_blk,
            MirTerminator::Return(MirOperand::ConstBool(false)),
        );

        if !layout.may_contain_float_or_any(type_layouts) {
            let same_addr = b.new_temp(TyKind::Bool);
            b.emit(MirStmt::Assign(
                same_addr,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    MirOperand::Local(lhs),
                    MirOperand::Local(rhs),
                    TyKind::Bool,
                ),
            ));
            let same_ret_blk = b.new_block();
            let fields_start_blk = b.new_block();
            b.set_terminator(
                entry,
                MirTerminator::Branch {
                    cond: MirOperand::Local(same_addr),
                    then_block: same_ret_blk,
                    else_block: fields_start_blk,
                },
            );
            b.set_terminator(
                same_ret_blk,
                MirTerminator::Return(MirOperand::ConstBool(true)),
            );
            b.current_block = fields_start_blk;
        }

        for field in &layout.fields {
            let off = field.byte_offset;
            let next_blk = b.new_block();
            match &field.storage {
                MirFieldStorageKind::ScalarI64 | MirFieldStorageKind::ScalarBool => {
                    let lv = b.emit_mem_load_i64(MirOperand::Local(lhs), off, 0);
                    let rv = b.emit_mem_load_i64(MirOperand::Local(rhs), off, 0);
                    let eq = b.new_temp(TyKind::Bool);
                    b.emit(MirStmt::Assign(
                        eq,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            MirOperand::Local(lv),
                            MirOperand::Local(rv),
                            TyKind::Bool,
                        ),
                    ));
                    b.set_terminator(
                        b.current_block,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(eq),
                            then_block: next_blk,
                            else_block: ret_false_blk,
                        },
                    );
                }
                MirFieldStorageKind::ScalarF64 => {
                    let lv = b.emit_mem_load_f64(MirOperand::Local(lhs), off, 0);
                    let rv = b.emit_mem_load_f64(MirOperand::Local(rhs), off, 0);
                    let eq = b.new_temp(TyKind::Bool);
                    b.emit(MirStmt::Assign(
                        eq,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            MirOperand::Local(lv),
                            MirOperand::Local(rv),
                            TyKind::Bool,
                        ),
                    ));
                    b.set_terminator(
                        b.current_block,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(eq),
                            then_block: next_blk,
                            else_block: ret_false_blk,
                        },
                    );
                }
                MirFieldStorageKind::InlineStruct {
                    struct_name: sub_name,
                    ..
                } => {
                    b.requested_struct_eq.insert(sub_name.clone());
                    let l_sub = b.emit_ptr_offset(MirOperand::Local(lhs), off);
                    let r_sub = b.emit_ptr_offset(MirOperand::Local(rhs), off);
                    let eq = b.new_temp(TyKind::Bool);
                    b.emit(MirStmt::Assign(
                        eq,
                        MirRValue::Call {
                            func: format!("__talqor_struct_eq__{}", sub_name),
                            args: vec![l_sub, r_sub],
                            ret_ty: TyKind::Bool,
                        },
                    ));
                    b.set_terminator(
                        b.current_block,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(eq),
                            then_block: next_blk,
                            else_block: ret_false_blk,
                        },
                    );
                }
                MirFieldStorageKind::ScalarNullable | MirFieldStorageKind::EnumPayload { .. } => {
                    let lt = b.emit_mem_load_i64(MirOperand::Local(lhs), off + 8, 0);
                    let rt = b.emit_mem_load_i64(MirOperand::Local(rhs), off + 8, 0);
                    let tags_eq = b.new_temp(TyKind::Bool);
                    b.emit(MirStmt::Assign(
                        tags_eq,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            MirOperand::Local(lt),
                            MirOperand::Local(rt),
                            TyKind::Bool,
                        ),
                    ));
                    let tag_ok_blk = b.new_block();
                    b.set_terminator(
                        b.current_block,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(tags_eq),
                            then_block: tag_ok_blk,
                            else_block: ret_false_blk,
                        },
                    );

                    b.current_block = tag_ok_blk;
                    let is_none = b.new_temp(TyKind::Bool);
                    b.emit(MirStmt::Assign(
                        is_none,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            MirOperand::Local(lt),
                            MirOperand::ConstInt(crate::runtime::TAG_NONE),
                            TyKind::Bool,
                        ),
                    ));
                    let cmp_val_blk = b.new_block();
                    b.set_terminator(
                        tag_ok_blk,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(is_none),
                            then_block: next_blk,
                            else_block: cmp_val_blk,
                        },
                    );

                    b.current_block = cmp_val_blk;
                    let val_eq = b.new_temp(TyKind::Bool);
                    if *field.ty.non_null() == TyKind::Float64 {
                        let lf = b.emit_mem_load_f64(MirOperand::Local(lhs), off, 0);
                        let rf = b.emit_mem_load_f64(MirOperand::Local(rhs), off, 0);
                        b.emit(MirStmt::Assign(
                            val_eq,
                            MirRValue::BinaryOp(
                                BinaryOp::Eq,
                                MirOperand::Local(lf),
                                MirOperand::Local(rf),
                                TyKind::Bool,
                            ),
                        ));
                    } else {
                        let lv = b.emit_mem_load_i64(MirOperand::Local(lhs), off, 0);
                        let rv = b.emit_mem_load_i64(MirOperand::Local(rhs), off, 0);
                        b.emit(MirStmt::Assign(
                            val_eq,
                            MirRValue::BinaryOp(
                                BinaryOp::Eq,
                                MirOperand::Local(lv),
                                MirOperand::Local(rv),
                                TyKind::Bool,
                            ),
                        ));
                    }
                    b.set_terminator(
                        cmp_val_blk,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(val_eq),
                            then_block: next_blk,
                            else_block: ret_false_blk,
                        },
                    );
                }
                MirFieldStorageKind::ArcPtr { .. } => {
                    let lp = b.emit_mem_load_i64(MirOperand::Local(lhs), off, 0);
                    let rp = b.emit_mem_load_i64(MirOperand::Local(rhs), off, 0);
                    if field.ty == TyKind::String
                        || field.ty == TyKind::nullable(TyKind::String)
                    {
                        let eq_op =
                            b.emit_nullable_str_eq(MirOperand::Local(lp), MirOperand::Local(rp));
                        b.set_terminator(
                            b.current_block,
                            MirTerminator::Branch {
                                cond: eq_op,
                                then_block: next_blk,
                                else_block: ret_false_blk,
                            },
                        );
                    } else if let Some(sub_layout) = b.nullable_value_struct_layout(&field.ty) {
                        b.requested_struct_eq.insert(sub_layout.name.clone());
                        let chk_r_blk;
                        let cmp_box_blk;
                        if sub_layout.may_contain_float_or_any(type_layouts) {
                            let l_zero = b.new_temp(TyKind::Bool);
                            b.emit(MirStmt::Assign(
                                l_zero,
                                MirRValue::BinaryOp(
                                    BinaryOp::Eq,
                                    MirOperand::Local(lp),
                                    MirOperand::ConstInt(0),
                                    TyKind::Bool,
                                ),
                            ));
                            let l_null_blk = b.new_block();
                            chk_r_blk = b.new_block();
                            cmp_box_blk = b.new_block();
                            b.set_terminator(
                                b.current_block,
                                MirTerminator::Branch {
                                    cond: MirOperand::Local(l_zero),
                                    then_block: l_null_blk,
                                    else_block: chk_r_blk,
                                },
                            );

                            b.current_block = l_null_blk;
                            let r_also_zero = b.new_temp(TyKind::Bool);
                            b.emit(MirStmt::Assign(
                                r_also_zero,
                                MirRValue::BinaryOp(
                                    BinaryOp::Eq,
                                    MirOperand::Local(rp),
                                    MirOperand::ConstInt(0),
                                    TyKind::Bool,
                                ),
                            ));
                            b.set_terminator(
                                l_null_blk,
                                MirTerminator::Branch {
                                    cond: MirOperand::Local(r_also_zero),
                                    then_block: next_blk,
                                    else_block: ret_false_blk,
                                },
                            );
                        } else {
                            let same_p = b.new_temp(TyKind::Bool);
                            b.emit(MirStmt::Assign(
                                same_p,
                                MirRValue::BinaryOp(
                                    BinaryOp::Eq,
                                    MirOperand::Local(lp),
                                    MirOperand::Local(rp),
                                    TyKind::Bool,
                                ),
                            ));
                            let chk_l_blk = b.new_block();
                            chk_r_blk = b.new_block();
                            cmp_box_blk = b.new_block();
                            b.set_terminator(
                                b.current_block,
                                MirTerminator::Branch {
                                    cond: MirOperand::Local(same_p),
                                    then_block: next_blk,
                                    else_block: chk_l_blk,
                                },
                            );

                            b.current_block = chk_l_blk;
                            let l_zero = b.new_temp(TyKind::Bool);
                            b.emit(MirStmt::Assign(
                                l_zero,
                                MirRValue::BinaryOp(
                                    BinaryOp::Eq,
                                    MirOperand::Local(lp),
                                    MirOperand::ConstInt(0),
                                    TyKind::Bool,
                                ),
                            ));
                            b.set_terminator(
                                chk_l_blk,
                                MirTerminator::Branch {
                                    cond: MirOperand::Local(l_zero),
                                    then_block: ret_false_blk,
                                    else_block: chk_r_blk,
                                },
                            );
                        }

                        b.current_block = chk_r_blk;
                        let r_zero = b.new_temp(TyKind::Bool);
                        b.emit(MirStmt::Assign(
                            r_zero,
                            MirRValue::BinaryOp(
                                BinaryOp::Eq,
                                MirOperand::Local(rp),
                                MirOperand::ConstInt(0),
                                TyKind::Bool,
                            ),
                        ));
                        b.set_terminator(
                            chk_r_blk,
                            MirTerminator::Branch {
                                cond: MirOperand::Local(r_zero),
                                then_block: ret_false_blk,
                                else_block: cmp_box_blk,
                            },
                        );

                        b.current_block = cmp_box_blk;
                        let l_pay = b.emit_ptr_offset(
                            MirOperand::Local(lp),
                            crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64,
                        );
                        let r_pay = b.emit_ptr_offset(
                            MirOperand::Local(rp),
                            crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64,
                        );
                        let eq = b.new_temp(TyKind::Bool);
                        b.emit(MirStmt::Assign(
                            eq,
                            MirRValue::Call {
                                func: format!("__talqor_struct_eq__{}", sub_layout.name),
                                args: vec![l_pay, r_pay],
                                ret_ty: TyKind::Bool,
                            },
                        ));
                        b.set_terminator(
                            cmp_box_blk,
                            MirTerminator::Branch {
                                cond: MirOperand::Local(eq),
                                then_block: next_blk,
                                else_block: ret_false_blk,
                            },
                        );
                    } else {
                        let eq = b.new_temp(TyKind::Bool);
                        b.emit(MirStmt::Assign(
                            eq,
                            MirRValue::BinaryOp(
                                BinaryOp::Eq,
                                MirOperand::Local(lp),
                                MirOperand::Local(rp),
                                TyKind::Bool,
                            ),
                        ));
                        b.set_terminator(
                            b.current_block,
                            MirTerminator::Branch {
                                cond: MirOperand::Local(eq),
                                then_block: next_blk,
                                else_block: ret_false_blk,
                            },
                        );
                    }
                }
                MirFieldStorageKind::WeakPtr => {
                    let lp = b.emit_mem_load_i64(MirOperand::Local(lhs), off, 0);
                    let rp = b.emit_mem_load_i64(MirOperand::Local(rhs), off, 0);
                    let eq = b.new_temp(TyKind::Bool);
                    b.emit(MirStmt::Assign(
                        eq,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            MirOperand::Local(lp),
                            MirOperand::Local(rp),
                            TyKind::Bool,
                        ),
                    ));
                    b.set_terminator(
                        b.current_block,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(eq),
                            then_block: next_blk,
                            else_block: ret_false_blk,
                        },
                    );
                }
                MirFieldStorageKind::DynamicAny => {
                    let lt = b.emit_mem_load_i64(MirOperand::Local(lhs), off + 8, 0);
                    let rt = b.emit_mem_load_i64(MirOperand::Local(rhs), off + 8, 0);
                    let tags_eq = b.new_temp(TyKind::Bool);
                    b.emit(MirStmt::Assign(
                        tags_eq,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            MirOperand::Local(lt),
                            MirOperand::Local(rt),
                            TyKind::Bool,
                        ),
                    ));
                    let tag_ok_blk = b.new_block();
                    b.set_terminator(
                        b.current_block,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(tags_eq),
                            then_block: tag_ok_blk,
                            else_block: ret_false_blk,
                        },
                    );

                    b.current_block = tag_ok_blk;
                    let is_none = b.new_temp(TyKind::Bool);
                    b.emit(MirStmt::Assign(
                        is_none,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            MirOperand::Local(lt),
                            MirOperand::ConstInt(crate::runtime::TAG_NONE),
                            TyKind::Bool,
                        ),
                    ));
                    let chk_flt_blk = b.new_block();
                    b.set_terminator(
                        tag_ok_blk,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(is_none),
                            then_block: next_blk,
                            else_block: chk_flt_blk,
                        },
                    );

                    b.current_block = chk_flt_blk;
                    let is_flt = b.new_temp(TyKind::Bool);
                    b.emit(MirStmt::Assign(
                        is_flt,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            MirOperand::Local(lt),
                            MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                            TyKind::Bool,
                        ),
                    ));
                    let flt_blk = b.new_block();
                    let chk_str_blk = b.new_block();
                    b.set_terminator(
                        chk_flt_blk,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(is_flt),
                            then_block: flt_blk,
                            else_block: chk_str_blk,
                        },
                    );

                    b.current_block = flt_blk;
                    let lf = b.emit_mem_load_f64(MirOperand::Local(lhs), off, 0);
                    let rf = b.emit_mem_load_f64(MirOperand::Local(rhs), off, 0);
                    let feq = b.new_temp(TyKind::Bool);
                    b.emit(MirStmt::Assign(
                        feq,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            MirOperand::Local(lf),
                            MirOperand::Local(rf),
                            TyKind::Bool,
                        ),
                    ));
                    b.set_terminator(
                        flt_blk,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(feq),
                            then_block: next_blk,
                            else_block: ret_false_blk,
                        },
                    );

                    b.current_block = chk_str_blk;
                    let lv = b.emit_mem_load_i64(MirOperand::Local(lhs), off, 0);
                    let rv = b.emit_mem_load_i64(MirOperand::Local(rhs), off, 0);
                    let is_str = b.new_temp(TyKind::Bool);
                    b.emit(MirStmt::Assign(
                        is_str,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            MirOperand::Local(lt),
                            MirOperand::ConstInt(crate::runtime::TAG_STRING),
                            TyKind::Bool,
                        ),
                    ));
                    let str_blk = b.new_block();
                    let raw_blk = b.new_block();
                    b.set_terminator(
                        chk_str_blk,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(is_str),
                            then_block: str_blk,
                            else_block: raw_blk,
                        },
                    );

                    b.current_block = str_blk;
                    let seq =
                        b.emit_nullable_str_eq(MirOperand::Local(lv), MirOperand::Local(rv));
                    b.set_terminator(
                        b.current_block,
                        MirTerminator::Branch {
                            cond: seq,
                            then_block: next_blk,
                            else_block: ret_false_blk,
                        },
                    );

                    b.current_block = raw_blk;
                    let req = b.new_temp(TyKind::Bool);
                    b.emit(MirStmt::Assign(
                        req,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            MirOperand::Local(lv),
                            MirOperand::Local(rv),
                            TyKind::Bool,
                        ),
                    ));
                    b.set_terminator(
                        raw_blk,
                        MirTerminator::Branch {
                            cond: MirOperand::Local(req),
                            then_block: next_blk,
                            else_block: ret_false_blk,
                        },
                    );
                }
            }
            b.current_block = next_blk;
        }

        b.set_terminator(
            b.current_block,
            MirTerminator::Return(MirOperand::ConstBool(true)),
        );

        let reqs = b.requested_struct_eq;
        (
            MirFunction {
                name: format!("__talqor_struct_eq__{}", struct_name),
                sig: MirFuncSig {
                    params: vec![TyKind::Int64, TyKind::Int64],
                    return_ty: TyKind::Bool,
                },
                locals: b.locals,
                blocks: b.blocks,
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: b.moved_locals,
            },
            reqs,
        )
    }

    // Helper: ensure operand is a string, converting if needed
    fn ensure_string(&mut self, op: MirOperand, from_ty: TyKind) -> MirOperand {
        match from_ty {
            TyKind::String => op,
            TyKind::Int64 => {
                let tmp = self.new_arc_temp(TyKind::String);
                self.emit(MirStmt::Assign(tmp, MirRValue::StrFromInt(op)));
                MirOperand::Local(tmp)
            }
            TyKind::Float64 => {
                let tmp = self.new_arc_temp(TyKind::String);
                self.emit(MirStmt::Assign(tmp, MirRValue::StrFromFloat(op)));
                MirOperand::Local(tmp)
            }
            TyKind::Bool => {
                let tmp = self.new_arc_temp(TyKind::String);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_str_from_bool".to_string(),
                        args: vec![op],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            _ => op,
        }
    }

    /// Pack a `Float64` operand into IEEE-754 `i64` bits for `Nullable(Float64)` or `Any` storage
    /// while remaining strictly well-typed across MidMIR, LowMIR, Cranelift, and LLVM.
    fn pack_float64_to_i64_bits(&mut self, op: MirOperand) -> MirOperand {
        match op {
            MirOperand::ConstFloat(f) => MirOperand::ConstInt(f.to_bits() as i64),
            MirOperand::ConstInt(n) => MirOperand::ConstInt((n as f64).to_bits() as i64),
            MirOperand::ConstBool(b) => {
                MirOperand::ConstInt((if b { 1.0_f64 } else { 0.0_f64 }).to_bits() as i64)
            }
            other => {
                let box_tmp = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    box_tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_with_capacity".to_string(),
                        args: vec![MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                let dummy = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_push_f64".to_string(),
                        args: vec![MirOperand::Local(box_tmp), other],
                        arg_types: vec![TyKind::Int64, TyKind::Float64],
                        ret_ty: TyKind::Void,
                    },
                ));
                let bits = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    bits,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_get_data".to_string(),
                        args: vec![MirOperand::Local(box_tmp), MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                self.emit(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_release".to_string(),
                        args: vec![
                            MirOperand::ConstInt(crate::runtime::TAG_LIST),
                            MirOperand::Local(box_tmp),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
                MirOperand::Local(bits)
            }
        }
    }

    /// Widen a `Bool` operand to an `Int64` `0`/`1` value for `bool?`, `list[bool]`, field, or `any` storage.
    fn ensure_i64_from_bool(&mut self, op: MirOperand) -> MirOperand {
        match op {
            MirOperand::ConstBool(b) => MirOperand::ConstInt(if b { 1 } else { 0 }),
            MirOperand::ConstInt(_) => op,
            other => {
                let op_ty = self.operand_ty(&other);
                if op_ty == TyKind::Int64 {
                    return other;
                }
                if op_ty == TyKind::Bool {
                    if self.block_terminated(self.current_block) {
                        return MirOperand::ConstInt(0);
                    }
                    let dst = self.new_temp(TyKind::Int64);
                    let one_blk = self.new_block();
                    let zero_blk = self.new_block();
                    let merge_blk = self.new_block();
                    self.set_terminator(
                        self.current_block,
                        MirTerminator::Branch {
                            cond: other,
                            then_block: one_blk,
                            else_block: zero_blk,
                        },
                    );
                    self.current_block = one_blk;
                    self.emit(MirStmt::Assign(dst, MirRValue::Use(MirOperand::ConstInt(1))));
                    self.set_terminator(one_blk, MirTerminator::Goto(merge_blk));

                    self.current_block = zero_blk;
                    self.emit(MirStmt::Assign(dst, MirRValue::Use(MirOperand::ConstInt(0))));
                    self.set_terminator(zero_blk, MirTerminator::Goto(merge_blk));

                    self.current_block = merge_blk;
                    return MirOperand::Local(dst);
                }
                let itmp = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    itmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_int_cast".to_string(),
                        args: vec![MirOperand::ConstInt(crate::runtime::TAG_BOOL), other],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(itmp)
            }
        }
    }

    fn operand_ty(&self, op: &MirOperand) -> TyKind {
        match op {
            MirOperand::ConstInt(_) => TyKind::Int64,
            MirOperand::ConstFloat(_) => TyKind::Float64,
            MirOperand::ConstBool(_) => TyKind::Bool,
            MirOperand::Local(id) => self
                .locals
                .get(*id as usize)
                .map(|l| l.ty.clone())
                .unwrap_or(TyKind::Int64),
        }
    }

    // -- Infrastructure --

    /// Produce an owned `(+1)` `(packed_i64_val, runtime_tag_op)` pair suitable for
    /// storing into a named `TyKind::Any` local (`let x: any = ...` or `x = ...`).
    fn acquire_owned_any_value(
        &mut self,
        raw_val: MirOperand,
        expr: &HirExpr,
    ) -> (MirOperand, MirOperand) {
        let expr_ty = expr.ty();
        if let Some(s_layout) = self.value_struct_layout(&expr_ty) {
            let box_tmp = self.emit_struct_box_temp(raw_val, s_layout.type_id);
            return (
                MirOperand::Local(box_tmp),
                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
            );
        }
        if expr_ty == TyKind::None {
            return (
                MirOperand::ConstInt(0),
                MirOperand::ConstInt(crate::runtime::TAG_NONE),
            );
        }

        let raw_val = self.ensure_dynamic_if_typed_list(raw_val, &expr_ty);
        let tag_op = self.value_tag_operand(&raw_val, expr);
        let raw_ty = self.operand_ty(&raw_val);
        let packed = if raw_ty == TyKind::Float64 {
            self.pack_float64_to_i64_bits(raw_val)
        } else if raw_ty == TyKind::Bool {
            self.ensure_i64_from_bool(raw_val)
        } else {
            raw_val
        };

        if let MirOperand::Local(temp_id) = &packed {
            if self.temp_locals.contains(temp_id)
                && !self.moved_locals.contains(temp_id)
                && !self.borrowed_temps.contains(temp_id)
            {
                let local_ty = self.locals[*temp_id as usize].ty.clone();
                if self.is_arc_pointer_ty(&local_ty) || local_ty == TyKind::Any {
                    self.moved_locals.insert(*temp_id);
                    self.zero_moved_temp_in_loop(&packed);
                    return (packed, tag_op);
                }
            }
        }

        let needs_retain = !matches!(packed, MirOperand::ConstInt(0))
            && match &tag_op {
                MirOperand::ConstInt(t) => crate::runtime::is_arc_tag(*t),
                _ => true,
            };
        if needs_retain {
            let dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_retain".to_string(),
                    args: vec![tag_op.clone(), packed.clone()],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
        }

        (packed, tag_op)
    }

    fn alloc_owned_any_temp_pair(&mut self) -> (LocalId, LocalId) {
        let tag_tmp = self.new_temp(TyKind::Int64);
        let dst = self.new_temp(TyKind::Any);
        if !self.loop_stack.is_empty() {
            self.pre_released_loop_temps.insert(dst);
            let rel_dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                rel_dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_release".to_string(),
                    args: vec![MirOperand::Local(tag_tmp), MirOperand::Local(dst)],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
        }
        self.tagged_locals.insert(dst, tag_tmp);
        if !self.is_async_resume {
            self.owned_any_locals.push((dst, tag_tmp));
        }
        (dst, tag_tmp)
    }

    fn emit_owned_any_exit_cleanup(&mut self, skip_local: Option<LocalId>) {
        if self.owned_any_locals.is_empty() {
            return;
        }
        let entries = self.owned_any_locals.clone();
        for (val_local, tag_local) in entries {
            if Some(val_local) == skip_local || self.moved_locals.contains(&val_local) {
                continue;
            }
            let dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_release".to_string(),
                    args: vec![MirOperand::Local(tag_local), MirOperand::Local(val_local)],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
        }
    }

    fn flush_ephemeral_arc_temps(&mut self, keep_local: Option<LocalId>) {
        if self.pending_ephemeral_arc_temps.is_empty() {
            return;
        }
        if self.block_terminated(self.current_block) {
            self.pending_ephemeral_arc_temps.clear();
            return;
        }
        let pending = std::mem::take(&mut self.pending_ephemeral_arc_temps);
        for tid in pending {
            if Some(tid) == keep_local || self.moved_locals.contains(&tid) {
                continue;
            }
            let tag = self.locals[tid as usize].ty.tag();
            if crate::runtime::is_arc_tag(tag) {
                let rel_dummy = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    rel_dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_release".to_string(),
                        args: vec![MirOperand::ConstInt(tag), MirOperand::Local(tid)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
                self.emit(MirStmt::Assign(
                    tid,
                    MirRValue::Use(MirOperand::ConstInt(0)),
                ));
            }
        }
    }

    fn emit_weak_locals_exit_cleanup(&mut self) {
        if self.weak_locals.is_empty() {
            return;
        }
        let entries = self.weak_locals.clone();
        for w_local in entries {
            let dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_release".to_string(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_WEAK),
                        MirOperand::Local(w_local),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
        }
    }

    fn zero_moved_temp_in_loop(&mut self, op: &MirOperand) {
        if self.loop_stack.is_empty() {
            return;
        }
        if let MirOperand::Local(id) = op {
            if self.temp_locals.contains(id)
                && self.moved_locals.contains(id)
                && self.pre_released_loop_temps.contains(id)
            {
                let local_ty = self.locals[*id as usize].ty.clone();
                if self.is_arc_pointer_ty(&local_ty) || local_ty == TyKind::Any {
                    self.emit(MirStmt::Assign(*id, MirRValue::Use(MirOperand::ConstInt(0))));
                }
            }
        }
    }

    /// If `op` is a fresh temp and `dest_ty` is an ARC pointer type, mark the
    /// temp as moved-out so cleanup only releases the receiving named local
    /// (avoids double-release — ADR 0003 §5).
    fn mark_moved_if_pointer_temp(&mut self, op: &MirOperand, dest_ty: &TyKind) {
        if !self.is_arc_pointer_ty(dest_ty) {
            return;
        }
        if let MirOperand::Local(id) = op {
            let idx = *id as usize;
            if idx < self.locals.len()
                && !self.borrowed_temps.contains(id)
                && (self.temp_locals.contains(id) || self.locals[idx].name.starts_with("_t"))
            {
                self.moved_locals.insert(*id);
            }
        }
    }

    /// Produce one owned reference for a local assignment. Fresh temporaries
    /// are moved; aliases of named locals are copied and therefore retained.
    fn prepare_owned_value(&mut self, op: &MirOperand, dest_ty: &TyKind) {
        if !self.is_arc_pointer_ty(dest_ty) {
            return;
        }
        let MirOperand::Local(id) = op else {
            return;
        };
        let is_fresh_temp = !self.borrowed_temps.contains(id)
            && (self.temp_locals.contains(id)
                || self
                    .locals
                    .get(*id as usize)
                    .is_some_and(|local| local.name.starts_with("_t")));
        if is_fresh_temp {
            self.mark_moved_if_pointer_temp(op, dest_ty);
            return;
        }

        let dummy = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_arc_retain".to_string(),
                args: vec![MirOperand::ConstInt(dest_ty.tag()), op.clone()],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
    }

    fn retain_pointer_params(&mut self, params: Vec<LocalId>) {
        for local in params {
            let ty = self.locals[local as usize].ty.clone();
            if !self.is_arc_pointer_ty(&ty) {
                continue;
            }
            let dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_retain".to_string(),
                    args: vec![MirOperand::ConstInt(ty.tag()), MirOperand::Local(local)],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
        }
    }

    fn new_local(&mut self, name: String, ty: TyKind) -> LocalId {
        let id = self.next_local;
        self.next_local += 1;
        self.locals.push(MirLocal { id, name, ty });
        id
    }

    fn new_temp(&mut self, ty: TyKind) -> LocalId {
        let name = format!("_t{}", self.next_local);
        let id = self.new_local(name, ty);
        self.temp_locals.insert(id);
        id
    }

    fn new_arc_temp(&mut self, ty: TyKind) -> LocalId {
        let tmp = self.new_temp(ty.clone());
        if !self.loop_stack.is_empty() && self.is_arc_pointer_ty(&ty) {
            self.pre_released_loop_temps.insert(tmp);
            let rel_dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                rel_dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_release".to_string(),
                    args: vec![MirOperand::ConstInt(ty.tag()), MirOperand::Local(tmp)],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
        }
        tmp
    }

    fn new_block(&mut self) -> BlockId {
        let id = self.next_block;
        self.next_block += 1;
        self.blocks.push(MirBlock {
            id,
            stmts: Vec::new(),
            terminator: None,
        });
        id
    }

    fn emit(&mut self, stmt: MirStmt) {
        let idx = self.current_block as usize;
        if idx < self.blocks.len() {
            self.blocks[idx].stmts.push(stmt);
        }
    }

    fn set_terminator(&mut self, block: BlockId, term: MirTerminator) {
        let idx = block as usize;
        if idx < self.blocks.len() {
            self.blocks[idx].terminator = Some(term);
        }
    }

    fn block_terminated(&self, block: BlockId) -> bool {
        let idx = block as usize;
        idx < self.blocks.len() && self.blocks[idx].terminator.is_some()
    }
}

// ---------------------------------------------------------------------------
// Unit tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::{HirClass, HirField, HirParam};
    use crate::mir::opt::{
        analyze_control_flow, analyze_induction_variables, analyze_loops, optimize_module,
        DominatorTree, InductionUpdateOp, OptLevel, OptimizeOptions,
    };

    /// Helper: parse Talqor source, lower to HIR, then to MIR.
    fn source_to_mir(src: &str) -> MirModule {
        let (program, diag) = crate::parser::parse(src);
        assert!(
            !diag.has_errors(),
            "parse errors: {}",
            diag.format(src, "<test>")
        );
        let hir = crate::hir::HirLowering::new_with_module_context(None)
            .lower(&program)
            .unwrap_or_else(|d| panic!("HIR errors: {}", d.format(src, "<test>")));
        MirBuilder::lower_module(&hir)
    }

    fn collect_runtime_calls(func: &MirFunction) -> Vec<&str> {
        func.blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match stmt {
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) => Some(func.as_str()),
                _ => None,
            })
            .collect()
    }

    fn optimize_src(src: &str, level: OptLevel) -> MirModule {
        let mut mir = source_to_mir(src);
        optimize_module(&mut mir, OptimizeOptions::new(level))
            .expect("optimization should succeed");
        mir
    }

    fn main_function(module: &MirModule) -> &MirFunction {
        module
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing __talqor_main")
    }

    #[test]
    fn test_async_emits_two_functions() {
        let mir = source_to_mir("async def func f() -> Number.int32 { return 1; }");
        // Should contain both the constructor `f` and the resume `f__resume`.
        let names: Vec<&str> = mir.functions.iter().map(|f| f.name.as_str()).collect();
        assert!(
            names.contains(&"f"),
            "missing constructor 'f' in {:?}",
            names
        );
        assert!(
            names.contains(&"f__resume"),
            "missing 'f__resume' in {:?}",
            names
        );

        // Constructor returns Task.
        let ctor = mir.functions.iter().find(|f| f.name == "f").unwrap();
        assert_eq!(ctor.sig.return_ty, TyKind::Task);

        // Resume takes one Task param and returns Int64 (status code).
        let resume = mir
            .functions
            .iter()
            .find(|f| f.name == "f__resume")
            .unwrap();
        assert_eq!(resume.sig.params, vec![TyKind::Task]);
        assert_eq!(resume.sig.return_ty, TyKind::Int64);
        assert!(resume.is_async_resume);
    }

    #[test]
    fn test_async_resume_has_dispatch() {
        let mir =
            source_to_mir("async def func g(x: Number.int32) -> Number.int32 { return x * 2; }");
        let resume = mir
            .functions
            .iter()
            .find(|f| f.name == "g__resume")
            .unwrap();

        // Block 0 is the dispatch block — it must contain a RuntimeCall to
        // talqor_task_get_state (the state-dispatch prelude).
        let b0 = &resume.blocks[0];
        let has_get_state = b0.stmts.iter().any(|s| match s {
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) => {
                func == "talqor_task_get_state"
            }
            _ => false,
        });
        assert!(
            has_get_state,
            "dispatch block must call talqor_task_get_state"
        );
    }

    #[test]
    fn range_for_direct_lowering_removes_iterator_runtime_calls() {
        let mir = source_to_mir(
            r#"
            for i in range(1, 10, 2) run {
                print(i);
            }
            "#,
        );
        let main = mir
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing __talqor_main");
        let calls = collect_runtime_calls(main);
        assert!(
            !calls
                .iter()
                .any(|func| *func == "talqor_range" || func.starts_with("talqor_iter_")),
            "counting loop should not lower through range/iterator runtime calls: {:?}",
            calls
        );
    }

    #[test]
    fn positive_literal_range_is_a_canonical_counted_loop() {
        let mir = source_to_mir(
            r#"
            for unrelated_name in range(0, 10) run {
                print(unrelated_name);
            }
            "#,
        );
        let mut main = main_function(&mir).clone();

        // Structural loop analysis must remain valid even if local display
        // names are discarded by a later MIR stage.
        for local in &mut main.locals {
            local.name = format!("opaque_{}", local.id);
        }
        let cfg = analyze_control_flow(&main);
        let dom = DominatorTree::compute(&main, &cfg);
        let loops = analyze_loops(&main, &cfg, &dom);
        let induction = analyze_induction_variables(&main, &loops);

        assert_eq!(loops.len(), 1, "expected one canonical natural loop");
        assert_eq!(induction.len(), 1, "expected one induction variable");
        assert_eq!(induction[0].loop_header, loops[0].header);
        assert_eq!(induction[0].step, MirOperand::ConstInt(1));
        assert_eq!(induction[0].update_op, InductionUpdateOp::Add);
        assert!(main.blocks[loops[0].header as usize]
            .stmts
            .iter()
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::BinaryOp(BinaryOp::Lt, _, _, TyKind::Bool))
            )));
    }

    #[test]
    fn negative_literal_range_is_a_canonical_reverse_counted_loop() {
        let mir = source_to_mir(
            r#"
            for cursor in range(9, -1, -2) run {
                print(cursor);
            }
            "#,
        );
        let main = main_function(&mir);
        let cfg = analyze_control_flow(main);
        let dom = DominatorTree::compute(main, &cfg);
        let loops = analyze_loops(main, &cfg, &dom);
        let induction = analyze_induction_variables(main, &loops);

        assert_eq!(loops.len(), 1, "expected one canonical natural loop");
        assert_eq!(induction.len(), 1, "expected one induction variable");
        assert_eq!(induction[0].step, MirOperand::ConstInt(-2));
        assert_eq!(induction[0].update_op, InductionUpdateOp::Add);
        assert!(main.blocks[loops[0].header as usize]
            .stmts
            .iter()
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::BinaryOp(BinaryOp::Gt, _, _, TyKind::Bool))
            )));
    }

    #[test]
    fn dynamic_range_step_keeps_direction_dispatch() {
        let mir = source_to_mir(
            r#"
            let stride = 2;
            for cursor in range(0, 10, stride) run {
                print(cursor);
            }
            "#,
        );
        let main = main_function(&mir);
        let cfg = analyze_control_flow(main);
        let dom = DominatorTree::compute(main, &cfg);
        let loops = analyze_loops(main, &cfg, &dom);
        let induction = analyze_induction_variables(main, &loops);

        assert_eq!(loops.len(), 1);
        assert!(induction
            .iter()
            .any(|info| matches!(info.step, MirOperand::Local(_))));

        let direction_checks = main
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::BinaryOp(
                            BinaryOp::Gt | BinaryOp::Lt,
                            MirOperand::Local(_),
                            MirOperand::ConstInt(0),
                            TyKind::Bool,
                        )
                    )
                )
            })
            .count();
        assert_eq!(direction_checks, 2, "dynamic step lost generic dispatch");
    }

    #[test]
    fn range_for_falls_back_when_bounds_are_not_int64() {
        let mir = source_to_mir(
            r#"
            let stop = 4.0;
            for i in range(stop) run {
                print(i);
            }
            "#,
        );
        let main = mir
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing __talqor_main");
        let calls = collect_runtime_calls(main);
        assert!(calls.contains(&"talqor_range"));
        assert!(calls.iter().any(|func| func.starts_with("talqor_iter_")));
    }

    #[test]
    fn range_for_stays_specialized_across_opt_levels() {
        let src = r#"
            let start = 8;
            let stop = -8;
            let step = -2;
            for i in range(start, stop, step) run {
                if (i == 0) {
                    continue;
                }
                print(i);
            }
        "#;

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let mir = optimize_src(src, level);
            let main = main_function(&mir);
            let calls = collect_runtime_calls(main);
            assert!(
                !calls
                    .iter()
                    .any(|func| *func == "talqor_range" || func.starts_with("talqor_iter_")),
                "optimized counting loop at {} should stay specialized: {:?}",
                level.as_str(),
                calls
            );
        }
    }

    #[test]
    fn vector_literal_preallocates_capacity_in_mir() {
        let mir = source_to_mir("let xs = vector[1.0, 2.0, 3.0];");
        let main = main_function(&mir);
        let has_prealloc = main.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::RuntimeCall {
                            func,
                            args,
                            arg_types,
                            ..
                        }
                    ) if func == "talqor_vec_with_capacity"
                        && args.as_slice() == [MirOperand::ConstInt(3)]
                        && arg_types.as_slice() == [TyKind::Int64]
                )
            })
        });

        assert!(
            has_prealloc,
            "vector literal did not lower to vec_with_capacity"
        );
    }

    #[test]
    fn list_literal_preallocates_capacity_in_mir() {
        let mir = source_to_mir("let xs = [1, 2, 3];");
        let main = main_function(&mir);
        let has_typed_prealloc = main.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::RuntimeCall {
                            func,
                            args,
                            arg_types,
                            ..
                        }
                    ) if func == "talqor_typed_list_with_capacity"
                        && args.as_slice()
                            == [
                                MirOperand::ConstInt(crate::runtime::TAG_INT),
                                MirOperand::ConstInt(3),
                            ]
                        && arg_types.as_slice() == [TyKind::Int64, TyKind::Int64]
                )
            })
        });

        assert!(
            has_typed_prealloc,
            "typed list[int] literal did not lower to talqor_typed_list_with_capacity"
        );

        let dyn_mir = source_to_mir(r#"let dyn_xs = [1, "two", true];"#);
        let dyn_main = main_function(&dyn_mir);
        let has_dyn_prealloc = dyn_main.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::RuntimeCall {
                            func,
                            args,
                            arg_types,
                            ..
                        }
                    ) if func == "talqor_list_with_capacity"
                        && args.as_slice() == [MirOperand::ConstInt(3)]
                        && arg_types.as_slice() == [TyKind::Int64]
                )
            })
        });

        assert!(
            has_dyn_prealloc,
            "heterogeneous list[any] literal did not lower to talqor_list_with_capacity"
        );
    }

    #[test]
    fn vector_index_assign_and_int_elements_convert_to_f64_and_verify_mid_low() {
        let mir = source_to_mir(
            r#"
            let v = vector[1, 2, 3];
            let i = 1;
            let k = 9;
            v[0] = 3.5;
            v[i] = 7;
            v[2] = k;
            "#,
        );
        let main = main_function(&mir);
        let calls = collect_runtime_calls(main);

        assert_eq!(
            calls.iter().filter(|&&f| f == "talqor_vec_set").count(),
            3,
            "expected three talqor_vec_set calls, got {:?}",
            calls
        );
        assert!(
            calls.contains(&"talqor_float_cast"),
            "dynamic Int64 element assignment should emit talqor_float_cast: {:?}",
            calls
        );

        let mut vec_set_values = Vec::new();
        for block in &main.blocks {
            for stmt in &block.stmts {
                if let MirStmt::Assign(
                    _,
                    MirRValue::RuntimeCall {
                        func,
                        args,
                        arg_types,
                        ret_ty,
                    },
                ) = stmt
                {
                    if func == "talqor_vec_push" {
                        assert_eq!(arg_types.as_slice(), &[TyKind::Int64, TyKind::Float64]);
                        assert!(
                            matches!(args[1], MirOperand::ConstFloat(_)),
                            "int literal in vector[...] must convert to ConstFloat, got {:?}",
                            args[1]
                        );
                    }
                    if func == "talqor_vec_set" {
                        assert_eq!(
                            arg_types.as_slice(),
                            &[TyKind::Int64, TyKind::Int64, TyKind::Float64]
                        );
                        assert_eq!(*ret_ty, TyKind::Void);
                        vec_set_values.push(args[2].clone());
                    }
                }
            }
        }

        assert_eq!(vec_set_values.len(), 3);
        assert_eq!(vec_set_values[0], MirOperand::ConstFloat(3.5));
        assert_eq!(vec_set_values[1], MirOperand::ConstFloat(7.0));
        match vec_set_values[2] {
            MirOperand::Local(id) => {
                assert_eq!(main.locals[id as usize].ty, TyKind::Float64);
            }
            ref other => panic!("expected Float64 temp local, got {:?}", other),
        }

        let mid = crate::mir::mid::MidFunction::from_mir(main)
            .expect("MidFunction::from_mir should succeed for vector IndexAssign");
        let low = crate::mir::low::LowFunction::from_mid(&mid)
            .expect("LowFunction::from_mid should verify Float64 ABI for vector IndexAssign");
        low.verify().expect("LowFunction::verify should pass");
    }

    #[test]
    fn dict_index_assign_get_and_print_lower_and_verify_mid_low() {
        let mir = source_to_mir(
            r#"
            let d = {"seed": 1};
            d["a"] = 42;
            d["b"] = 2.5;
            d["c"] = "ok";
            d[99] = true;
            let x = d["a"];
            print(d["c"]);
            print("b:", d["b"]);
            "#,
        );
        let main = main_function(&mir);
        let calls = collect_runtime_calls(main);

        assert!(
            calls.contains(&"talqor_dict_set"),
            "expected talqor_dict_set in {:?}",
            calls
        );
        assert!(
            calls.contains(&"talqor_dict_set_f64"),
            "expected talqor_dict_set_f64 in {:?}",
            calls
        );
        assert!(
            calls.contains(&"talqor_dict_get_data"),
            "expected talqor_dict_get_data in {:?}",
            calls
        );
        assert!(
            calls.contains(&"talqor_dict_get_tag"),
            "expected talqor_dict_get_tag for print(d[...]) in {:?}",
            calls
        );
        assert!(
            calls.contains(&"talqor_write_tagged"),
            "expected talqor_write_tagged for print(d[...]) in {:?}",
            calls
        );
        assert!(
            !calls.contains(&"talqor_list_get_data"),
            "dict IndexGet must NOT fall back to talqor_list_get_data: {:?}",
            calls
        );

        let has_str_from_int_key = main
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .any(|s| matches!(s, MirStmt::Assign(_, MirRValue::StrFromInt(MirOperand::ConstInt(99)))));
        assert!(
            has_str_from_int_key,
            "non-string dict key should convert via ensure_string (StrFromInt)"
        );

        let mid = crate::mir::mid::MidFunction::from_mir(main)
            .expect("MidFunction::from_mir should succeed for dict IndexAssign/IndexGet");
        let low = crate::mir::low::LowFunction::from_mid(&mid)
            .expect("LowFunction::from_mid should verify for dict IndexAssign/IndexGet");
        low.verify().expect("LowFunction::verify should pass");
    }

    #[test]
    fn list_index_assign_preserves_none_and_dynamic_loop_tags() {
        let mir = source_to_mir(
            r#"
            let xs: Dataset.list = [1, 2];
            xs[0] = none;
            for item in xs run {
                xs[1] = item;
            }
            "#,
        );
        let main = main_function(&mir);

        let mut list_set_tags = Vec::new();
        for block in &main.blocks {
            for stmt in &block.stmts {
                if let MirStmt::Assign(
                    _,
                    MirRValue::RuntimeCall {
                        func,
                        args,
                        ..
                    },
                ) = stmt
                {
                    if func == "talqor_list_set" {
                        list_set_tags.push(args[2].clone());
                    }
                }
            }
        }

        assert_eq!(list_set_tags.len(), 2);
        assert_eq!(
            list_set_tags[0],
            MirOperand::ConstInt(crate::runtime::TAG_NONE),
            "assigning none must preserve TAG_NONE rather than TAG_INT"
        );
        match list_set_tags[1] {
            MirOperand::Local(tag_id) => {
                assert_eq!(main.locals[tag_id as usize].name, "item_tag");
            }
            ref other => panic!("expected dynamic loop tag local, got {:?}", other),
        }

        let mid = crate::mir::mid::MidFunction::from_mir(main)
            .expect("MidFunction::from_mir should succeed for list IndexAssign");
        let low = crate::mir::low::LowFunction::from_mid(&mid)
            .expect("LowFunction::from_mid should verify for list IndexAssign");
        low.verify().expect("LowFunction::verify should pass");
    }

    #[test]
    fn for_loop_tagged_local_does_not_leak_or_clobber_shadowed_locals() {
        // Case 1: rebinding `x` after `for x in ["hello"]` must use the new Float64 LocalId,
        // NOT the loop's dynamic tag local.
        let rebind_mir = source_to_mir(
            r#"
            let d = {"seed": 1};
            for x in ["hello"] run {
                print(x);
            }
            let x = 2.5;
            d["b"] = x;
            print(x);
            "#,
        );
        let rebind_main = main_function(&rebind_mir);
        let rebind_calls = collect_runtime_calls(rebind_main);
        assert!(
            rebind_calls.contains(&"talqor_dict_set_f64"),
            "rebinding `let x = 2.5` after `for x` must emit talqor_dict_set_f64, got {:?}",
            rebind_calls
        );
        let has_print_float = rebind_main
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .any(|s| matches!(s, MirStmt::Assign(_, MirRValue::PrintFloat(_))));
        assert!(
            has_print_float,
            "print(x) on rebound Float64 `x` must emit PrintFloat rather than write_tagged"
        );
        let rebind_mid = crate::mir::mid::MidFunction::from_mir(rebind_main)
            .expect("MidFunction::from_mir should pass after rebinding loop variable name");
        let rebind_low = crate::mir::low::LowFunction::from_mid(&rebind_mid)
            .expect("LowFunction::from_mid should verify after rebinding loop variable name");
        rebind_low
            .verify()
            .expect("LowFunction::verify should pass");

        // Case 2: shadowing outer `let x = 2.5` with `for x in [1, 2]` must restore outer `x`
        // after the loop exits while keeping mutations to outer variables intact.
        let shadow_mir = source_to_mir(
            r#"
            let x = 2.5;
            let v = vector[0.0];
            for x in [1, 2] run {
                print(x);
            }
            v[0] = x;
            "#,
        );
        let shadow_main = main_function(&shadow_mir);
        let shadow_calls = collect_runtime_calls(shadow_main);
        assert!(
            !shadow_calls.contains(&"talqor_float_cast"),
            "outer `x: Float64` restored after shadowing `for x` must pass Float64 directly without float_cast: {:?}",
            shadow_calls
        );
        let shadow_mid = crate::mir::mid::MidFunction::from_mir(shadow_main)
            .expect("MidFunction::from_mir should pass after shadowed loop variable");
        let shadow_low = crate::mir::low::LowFunction::from_mid(&shadow_mid)
            .expect("LowFunction::from_mid should verify after shadowed loop variable");
        shadow_low
            .verify()
            .expect("LowFunction::verify should pass");
    }

    #[test]
    fn dict_key_from_dynamically_tagged_for_loop_dispatches_by_runtime_tag() {
        let mir = source_to_mir(
            r#"
            let d = {"seed": 0};
            let keys: Dataset.list = ["a", "b"];
            for k in keys run {
                d[k] = 10;
                let v = d[k];
                print(d[k]);
                print("val:", d[k]);
            }
            "#,
        );
        let main = main_function(&mir);
        let calls = collect_runtime_calls(main);

        let k_local = main
            .locals
            .iter()
            .find(|l| l.name == "k")
            .expect("missing loop local `k`")
            .id;

        // Every `StrFromInt(Local(k))` must live ONLY inside the fallback int branch of
        // `ensure_string_expr` (guarded by `TAG_STRING` / `TAG_FLOAT` / `TAG_BOOL` checks),
        // never in the loop body entry block where `talqor_iter_next_data` defines `k`.
        for block in &main.blocks {
            let defines_k = block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(dst, MirRValue::RuntimeCall { func, .. })
                        if *dst == k_local && func == "talqor_iter_next_data"
                )
            });
            if defines_k {
                let unconditional_str_from_int = block.stmts.iter().any(|stmt| {
                    matches!(
                        stmt,
                        MirStmt::Assign(_, MirRValue::StrFromInt(MirOperand::Local(id)))
                            if *id == k_local
                    )
                });
                assert!(
                    !unconditional_str_from_int,
                    "loop body entry block must not unconditionally emit StrFromInt(k)"
                );
            }
        }

        // Four dict key conversions (`d[k] = 10`, `d[k]`, `print(d[k])`, `print("val:", d[k])`)
        // must each emit a TAG_STRING branch using `talqor_str_concat`.
        assert_eq!(
            calls.iter().filter(|&&f| f == "talqor_str_concat").count(),
            4,
            "expected TAG_STRING branch at all dict key sites, got {:?}",
            calls
        );

        let mid = crate::mir::mid::MidFunction::from_mir(main)
            .expect("MidFunction::from_mir should succeed for dynamic-tag dict key dispatch");
        let low = crate::mir::low::LowFunction::from_mid(&mid)
            .expect("LowFunction::from_mid should verify for dynamic-tag dict key dispatch");
        low.verify().expect("LowFunction::verify should pass");
    }

    #[test]
    fn list_fill_evaluates_value_and_count_once_and_verifies_mid_low() {
        let src = r#"
            fn make_val() -> str {
                return "seed"
            }
            fn make_count() -> int {
                return 3
            }
            let ints = [0; 4]
            let floats = [2.5; 2]
            let strs = [make_val(); make_count()]
            let empty_zero = ["unused"; 0]
        "#;
        let mir = source_to_mir(src);
        let main = main_function(&mir);
        let calls = collect_runtime_calls(main);

        assert!(calls.contains(&"talqor_typed_list_fill_i64"));
        assert!(calls.contains(&"talqor_typed_list_fill_f64"));
        assert!(!calls.contains(&"talqor_list_push"));
        assert!(!calls.contains(&"talqor_typed_list_push_i64"));
        assert!(!calls.contains(&"talqor_typed_list_push_f64"));
        assert!(calls.contains(&"talqor_negative_repeat_error"));

        // `make_val()` and `make_count()` must each appear strictly once in MIR,
        // evaluated in value-first, count-second order with zero MIR fill loop.
        let direct_calls: Vec<&str> = main
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .filter_map(|s| match s {
                MirStmt::Assign(_, MirRValue::Call { func, .. }) => Some(func.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(
            direct_calls,
            vec!["make_val", "make_count"],
            "ListFill must evaluate value first and count second, once each: {:?}",
            direct_calls
        );

        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func)
                .unwrap_or_else(|e| panic!("MidFunction::from_mir failed on {}: {}", func.name, e));
            let low = crate::mir::low::LowFunction::from_mid(&mid)
                .unwrap_or_else(|e| panic!("LowFunction::from_mid failed on {}: {}", func.name, e));
            low.verify()
                .unwrap_or_else(|e| panic!("LowFunction::verify failed on {}: {}", func.name, e));
        }

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let _ = optimize_src(src, level);
        }
    }

    #[test]
    fn list_fill_negative_count_raises_inside_and_outside_try_and_verifies() {
        let src = r#"
            fn make_filled(n: int) {
                return [1; n]
            }
            try {
                let bad = [1; -2]
                print(len(bad))
            } except (str e) {
                print(e)
            }
            try {
                let bad2 = make_filled(-1)
                print(len(bad2))
            } except (str e) {
                print(e)
            }
        "#;
        let mir = source_to_mir(src);
        let main = main_function(&mir);
        assert!(collect_runtime_calls(main).contains(&"talqor_negative_repeat_error"));
        let make_filled = mir
            .functions
            .iter()
            .find(|f| f.name == "make_filled")
            .expect("missing make_filled");
        assert_eq!(make_filled.sig.return_ty, TyKind::list_of(TyKind::Int64));
        assert!(collect_runtime_calls(make_filled).contains(&"talqor_negative_repeat_error"));

        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func)
                .unwrap_or_else(|e| panic!("MidFunction::from_mir failed on {}: {}", func.name, e));
            let low = crate::mir::low::LowFunction::from_mid(&mid)
                .unwrap_or_else(|e| panic!("LowFunction::from_mid failed on {}: {}", func.name, e));
            low.verify()
                .unwrap_or_else(|e| panic!("LowFunction::verify failed on {}: {}", func.name, e));
        }

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let opt_mir = optimize_src(src, level);
            let opt_main = main_function(&opt_mir);
            assert!(
                collect_runtime_calls(opt_main).contains(&"talqor_negative_repeat_error"),
                "[1; -2] inside try at {} must fold to talqor_negative_repeat_error",
                level.as_str()
            );
        }
    }

    #[test]
    fn class_field_defaults_initialize_in_mir_with_and_without_init() {
        let src = r#"
            class Counter {
                count = 7
                label = "ok"
                opt_ratio: float? = none
            }
            class Stepper {
                count = 10
                step = 1
                opt_scale: float? = none
                fn _init(step: int) {
                    self.step = step
                }
            }
            let a = Counter()
            let b = Stepper(5)
            print(a.count, a.label, b.count, b.step)
        "#;
        let mir = source_to_mir(src);
        let main = main_function(&mir);

        // `float? = none` defaults must NOT coerce `none` through `talqor_intrinsic_mem_store_f64`
        // or legacy `talqor_obj_set_f64`.
        let main_calls = collect_runtime_calls(main);
        assert!(
            !main_calls.contains(&"talqor_intrinsic_mem_store_f64")
                && !main_calls.contains(&"talqor_obj_set_f64"),
            "nullable float? = none default must store TAG_NONE, not f64: {:?}",
            main_calls
        );

        // Verify `Counter()` (no `_init`) and `Stepper(5)` (with `_init`) both emit
        // fixed-layout `talqor_intrinsic_obj_alloc_fixed` + `talqor_intrinsic_mem_store_i64` /
        // `talqor_intrinsic_obj_store_ptr` for their declared field defaults,
        // and that `Stepper__init` is invoked AFTER `Stepper`'s defaults are stored.
        let mut events: Vec<String> = Vec::new();
        for block in &main.blocks {
            for stmt in &block.stmts {
                match stmt {
                    MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                        if func == "talqor_intrinsic_obj_alloc_fixed"
                            || func == "talqor_intrinsic_mem_store_i64"
                            || func == "talqor_intrinsic_obj_store_ptr" =>
                    {
                        events.push(func.clone());
                    }
                    MirStmt::Assign(_, MirRValue::Call { func, .. }) => {
                        events.push(func.clone());
                    }
                    _ => {}
                }
            }
        }

        let init_pos = events
            .iter()
            .position(|e| e == "Stepper__init")
            .expect("missing Stepper__init call");
        let second_new_pos = events
            .iter()
            .rposition(|e| e == "talqor_intrinsic_obj_alloc_fixed")
            .expect("missing second talqor_intrinsic_obj_alloc_fixed");
        assert!(second_new_pos < init_pos);
        // Stepper has 2 scalar int defaults (`count`, `step`) + 1 two-slot `float? = none`
        // default (sentinel word + TAG_NONE word) = 4 i64 stores before `Stepper__init`.
        let stores_before_init = events[second_new_pos..init_pos]
            .iter()
            .filter(|e| e.as_str() == "talqor_intrinsic_mem_store_i64")
            .count();
        assert_eq!(
            stores_before_init, 4,
            "Stepper field defaults must be initialized before Stepper__init: {:?}",
            events
        );

        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func)
                .unwrap_or_else(|e| panic!("MidFunction::from_mir failed on {}: {}", func.name, e));
            let low = crate::mir::low::LowFunction::from_mid(&mid)
                .unwrap_or_else(|e| panic!("LowFunction::from_mid failed on {}: {}", func.name, e));
            low.verify()
                .unwrap_or_else(|e| panic!("LowFunction::verify failed on {}: {}", func.name, e));
        }
    }

    #[test]
    fn inferred_float_return_coerces_int_return_branches_in_sync_and_async_mir() {
        let src = r#"
            fn clamp(x: float) {
                if x < 0.0 {
                    return 0
                }
                return x
            }
            fn clamp_var(x: float, lo: int) {
                if x < 0.0 {
                    return lo
                }
                return x
            }
            async fn async_clamp(x: float) {
                if x < 0.0 {
                    return 0
                }
                return x
            }
            print(clamp(-1.5), clamp_var(-2.0, 0))
        "#;
        let mir = source_to_mir(src);

        let clamp = mir
            .functions
            .iter()
            .find(|f| f.name == "clamp")
            .expect("missing clamp");
        assert_eq!(clamp.sig.return_ty, TyKind::Float64);
        assert!(
            clamp
                .blocks
                .iter()
                .any(|b| b.terminator == Some(MirTerminator::Return(MirOperand::ConstFloat(0.0)))),
            "return 0 in float-inferred clamp must coerce to ConstFloat(0.0): {:?}",
            clamp.blocks
        );

        let clamp_var = mir
            .functions
            .iter()
            .find(|f| f.name == "clamp_var")
            .expect("missing clamp_var");
        assert_eq!(clamp_var.sig.return_ty, TyKind::Float64);
        assert!(collect_runtime_calls(clamp_var).contains(&"talqor_float_cast"));

        let async_resume = mir
            .functions
            .iter()
            .find(|f| f.name == "async_clamp__resume")
            .expect("missing async_clamp__resume");
        assert!(
            !collect_runtime_calls(async_resume).contains(&"talqor_task_set_result_i64"),
            "async float-inferred function must publish f64 results on all value returns"
        );
        assert!(collect_runtime_calls(async_resume).contains(&"talqor_task_set_result_f64"));

        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func)
                .unwrap_or_else(|e| panic!("MidFunction::from_mir failed on {}: {}", func.name, e));
            let low = crate::mir::low::LowFunction::from_mid(&mid)
                .unwrap_or_else(|e| panic!("LowFunction::from_mid failed on {}: {}", func.name, e));
            low.verify()
                .unwrap_or_else(|e| panic!("LowFunction::verify failed on {}: {}", func.name, e));
        }

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let _ = optimize_src(src, level);
        }
    }

    #[test]
    fn half_open_range_and_compound_assign_are_canonical_in_mir() {
        let src = r#"
            enum Op { Add = 1, Sub = 2 }
            fn idx() {
                return 0
            }
            let arr = [0; 4]
            for i in 0..4 {
                arr[i] += Op.Add
            }
            arr[idx()] += Op.Sub
        "#;
        let mir = source_to_mir(src);
        let main = main_function(&mir);
        let calls = collect_runtime_calls(main);

        assert!(
            !calls
                .iter()
                .any(|f| *f == "talqor_range" || f.starts_with("talqor_iter_")),
            "0..4 loop must not emit talqor_range or iterator calls: {:?}",
            calls
        );

        let idx_calls = main
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .filter(|s| matches!(s, MirStmt::Assign(_, MirRValue::Call { func, .. }) if func == "idx"))
            .count();
        assert_eq!(idx_calls, 1, "arr[idx()] += ... must call idx() once");

        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func)
                .unwrap_or_else(|e| panic!("MidFunction::from_mir failed on {}: {}", func.name, e));
            let low = crate::mir::low::LowFunction::from_mid(&mid)
                .unwrap_or_else(|e| panic!("LowFunction::from_mid failed on {}: {}", func.name, e));
            low.verify()
                .unwrap_or_else(|e| panic!("LowFunction::verify failed on {}: {}", func.name, e));
        }
    }

    #[test]
    fn milestone_1b_typed_lists_classes_nullable_bitcast_and_any_str_eq_verify_mid_low() {
        use std::collections::HashMap;

        let node_ty = TyKind::Class("Node".to_string());
        let opt_node_ty = TyKind::nullable(node_ty.clone());
        let float_list_ty = TyKind::list_of(TyKind::Float64);
        let node_list_ty = TyKind::list_of(node_ty.clone());
        let any_list_ty = TyKind::untyped_list();

        let hir = HirModule {
            consts: HashMap::new(),
            enum_defs: Vec::new(),
            classes: vec![HirClass {
                name: "Node".to_string(),
                class_id: 1,
                is_structure: false,
                super_class: None,
                vtable_slots: vec![],
                fields: vec![HirField {
                    name: "weight".to_string(),
                    ty: TyKind::nullable(TyKind::Float64),
                    index: 0,
                    default: Some(HirExpr::NoneLit),
                    is_private: false,
                    is_const: false,
                    is_weak: false,
                }],
                methods: vec![],
                static_methods: vec![],
                init_method: None,
                private_methods: vec![],
            }],
            functions: vec![HirFunction {
                name: "cast_and_check".to_string(),
                params: vec![
                    HirParam {
                        name: "p".to_string(),
                        ty: opt_node_ty.clone(),
                    },
                    HirParam {
                        name: "raw".to_string(),
                        ty: any_list_ty.clone(),
                    },
                ],
                return_ty: node_ty.clone(),
                is_closure_body: false,
                captures: vec![],
                weak_captures: HashSet::new(),
                is_async: false,
                body: vec![
                    // `let act: any = raw[0]; if act == "relu" { ... }`
                    HirStmt::Let {
                        name: "act".to_string(),
                        ty: TyKind::Any,
                        init: HirExpr::IndexGet {
                            object: Box::new(HirExpr::Var {
                                name: "raw".to_string(),
                                ty: any_list_ty.clone(),
                            }),
                            index: Box::new(HirExpr::IntLit(0)),
                            obj_ty: any_list_ty.clone(),
                            ret_ty: TyKind::Any,
                        },
                    },
                    HirStmt::If {
                        cond: HirExpr::Binary {
                            op: BinaryOp::Eq,
                            left: Box::new(HirExpr::Var {
                                name: "act".to_string(),
                                ty: TyKind::Any,
                            }),
                            right: Box::new(HirExpr::StringLit("relu".to_string())),
                            ty: TyKind::Bool,
                        },
                        then_body: vec![HirStmt::If {
                            cond: HirExpr::Binary {
                                op: BinaryOp::Ne,
                                left: Box::new(HirExpr::Var {
                                    name: "p".to_string(),
                                    ty: opt_node_ty.clone(),
                                }),
                                right: Box::new(HirExpr::NoneLit),
                                ty: TyKind::Bool,
                            },
                            then_body: vec![HirStmt::Return(Some(HirExpr::BitCast {
                                expr: Box::new(HirExpr::Var {
                                    name: "p".to_string(),
                                    ty: opt_node_ty,
                                }),
                                ty: node_ty.clone(),
                            }))],
                            elif_branches: vec![],
                            else_body: vec![],
                        }],
                        elif_branches: vec![],
                        else_body: vec![],
                    },
                    HirStmt::Return(Some(HirExpr::BitCast {
                        expr: Box::new(HirExpr::IndexGet {
                            object: Box::new(HirExpr::Var {
                                name: "raw".to_string(),
                                ty: any_list_ty.clone(),
                            }),
                            index: Box::new(HirExpr::IntLit(1)),
                            obj_ty: any_list_ty,
                            ret_ty: TyKind::Any,
                        }),
                        ty: node_ty.clone(),
                    })),
                ],
            }],
            main_body: vec![
                HirStmt::Let {
                    name: "xs".to_string(),
                    ty: float_list_ty.clone(),
                    init: HirExpr::ListLit {
                        elements: vec![HirExpr::IntLit(1), HirExpr::FloatLit(2.5)],
                        elem_ty: TyKind::Float64,
                    },
                },
                HirStmt::Let {
                    name: "ys".to_string(),
                    ty: float_list_ty.clone(),
                    init: HirExpr::ListFill {
                        value: Box::new(HirExpr::IntLit(3)),
                        count: Box::new(HirExpr::IntLit(2)),
                        elem_ty: TyKind::Float64,
                    },
                },
                HirStmt::IndexAssign {
                    object: HirExpr::Var {
                        name: "xs".to_string(),
                        ty: float_list_ty.clone(),
                    },
                    index: HirExpr::IntLit(0),
                    value: HirExpr::FloatLit(4.5),
                    obj_ty: float_list_ty.clone(),
                },
                HirStmt::Expr(HirExpr::AppendCall {
                    list: Box::new(HirExpr::Var {
                        name: "xs".to_string(),
                        ty: float_list_ty.clone(),
                    }),
                    item: Box::new(HirExpr::IntLit(5)),
                    item_ty: TyKind::Int64,
                }),
                HirStmt::Print {
                    args: vec![HirExpr::IndexGet {
                        object: Box::new(HirExpr::Var {
                            name: "xs".to_string(),
                            ty: float_list_ty.clone(),
                        }),
                        index: Box::new(HirExpr::IntLit(0)),
                        obj_ty: float_list_ty.clone(),
                        ret_ty: TyKind::Float64,
                    }],
                },
                HirStmt::For {
                    var: "v".to_string(),
                    var_ty: TyKind::Float64,
                    iterable: HirExpr::Var {
                        name: "ys".to_string(),
                        ty: float_list_ty,
                    },
                    iter_ty: TyKind::list_of(TyKind::Float64),
                    body: vec![HirStmt::Print {
                        args: vec![HirExpr::Var {
                            name: "v".to_string(),
                            ty: TyKind::Float64,
                        }],
                    }],
                },
                HirStmt::Let {
                    name: "nodes".to_string(),
                    ty: node_list_ty.clone(),
                    init: HirExpr::ListLit {
                        elements: vec![HirExpr::NewObject {
                            class_name: "Node".to_string(),
                            class_id: 1,
                            is_structure: false,
                            num_fields: 1,
                            args: vec![],
                            has_init: false,
                        }],
                        elem_ty: node_ty.clone(),
                    },
                },
                HirStmt::For {
                    var: "n".to_string(),
                    var_ty: node_ty.clone(),
                    iterable: HirExpr::Var {
                        name: "nodes".to_string(),
                        ty: node_list_ty,
                    },
                    iter_ty: TyKind::list_of(node_ty),
                    body: vec![HirStmt::Print {
                        args: vec![HirExpr::Var {
                            name: "n".to_string(),
                            ty: TyKind::Class("Node".to_string()),
                        }],
                    }],
                },
                HirStmt::Let {
                    name: "opt_i".to_string(),
                    ty: TyKind::nullable(TyKind::Int64),
                    init: HirExpr::IntLit(0),
                },
                HirStmt::If {
                    cond: HirExpr::Binary {
                        op: BinaryOp::Ne,
                        left: Box::new(HirExpr::Var {
                            name: "opt_i".to_string(),
                            ty: TyKind::nullable(TyKind::Int64),
                        }),
                        right: Box::new(HirExpr::NoneLit),
                        ty: TyKind::Bool,
                    },
                    then_body: vec![HirStmt::Print {
                        args: vec![HirExpr::Var {
                            name: "opt_i".to_string(),
                            ty: TyKind::Int64,
                        }],
                    }],
                    elif_branches: vec![],
                    else_body: vec![],
                },
            ],
            externs: vec![],
            enums: HashMap::new(),
        };

        let mir = MirBuilder::lower_module(&hir);
        let cast_fn = mir
            .functions
            .iter()
            .find(|f| f.name == "cast_and_check")
            .expect("missing cast_and_check");
        let cast_calls = collect_runtime_calls(cast_fn);
        assert!(
            cast_calls.contains(&"talqor_str_eq"),
            "Any == String must emit talqor_str_eq: {:?}",
            cast_calls
        );
        // 2 param retains (`p` and `raw`) + 1 retain when BitCasting borrowed `p` (`(Node)(p)`),
        // and NO extra retain when BitCasting fresh temp `raw[1]`.
        assert_eq!(
            cast_calls
                .iter()
                .filter(|&&c| c == "talqor_arc_retain")
                .count(),
            3,
            "expected exact ARC retains in cast_and_check: {:?}",
            cast_calls
        );

        let main = main_function(&mir);
        let main_calls = collect_runtime_calls(main);
        assert!(main_calls.contains(&"talqor_typed_list_with_capacity"));
        assert!(main_calls.contains(&"talqor_typed_list_push_f64"));
        assert!(main_calls.contains(&"talqor_typed_list_fill_f64"));
        assert!(main_calls.contains(&"talqor_intrinsic_typed_list_store_f64"));
        assert!(main_calls.contains(&"talqor_intrinsic_typed_list_load_f64"));
        assert!(main_calls.contains(&"talqor_typed_list_push_ptr"));
        assert!(main_calls.contains(&"talqor_write_float"));
        assert!(main_calls.contains(&"talqor_write_obj"));
        assert!(
            !main_calls.contains(&"talqor_list_get_tag"),
            "statically typed list[float] print(xs[0]) must not call talqor_list_get_tag: {:?}",
            main_calls
        );

        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func)
                .unwrap_or_else(|e| panic!("MidFunction::from_mir failed on {}: {}", func.name, e));
            let low = crate::mir::low::LowFunction::from_mid(&mid)
                .unwrap_or_else(|e| panic!("LowFunction::from_mid failed on {}: {}", func.name, e));
            low.verify()
                .unwrap_or_else(|e| panic!("LowFunction::verify failed on {}: {}", func.name, e));
        }
    }

    /// Optimize `mir` at `level`, verify every function through MidMIR + LowMIR,
    /// and execute `__talqor_main` via Cranelift `JitCompiler`, asserting that no
    /// runtime exception (`raise "..."`) was triggered.
    fn run_mir_via_jit(mut mir: MirModule, level: OptLevel) {
        optimize_module(&mut mir, OptimizeOptions::new(level))
            .unwrap_or_else(|e| panic!("optimize_module ({}) failed: {}", level.as_str(), e));
        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func).unwrap_or_else(|e| {
                panic!(
                    "MidFunction::from_mir ({}) failed on {}: {}",
                    level.as_str(),
                    func.name,
                    e
                )
            });
            let low = crate::mir::low::LowFunction::from_mid(&mid).unwrap_or_else(|e| {
                panic!(
                    "LowFunction::from_mid ({}) failed on {}: {}",
                    level.as_str(),
                    func.name,
                    e
                )
            });
            low.verify().unwrap_or_else(|e| {
                panic!(
                    "LowFunction::verify ({}) failed on {}: {}",
                    level.as_str(),
                    func.name,
                    e
                )
            });
        }
        crate::runtime::talqor_clear_exception();
        let mut jit = crate::codegen::JitCompiler::new().expect("JitCompiler::new should succeed");
        jit.compile_and_run(&mir).unwrap_or_else(|e| {
            panic!("JIT compile_and_run ({}) failed: {}", level.as_str(), e)
        });
        if crate::runtime::talqor_has_exception() != 0 {
            let exc_ptr = crate::runtime::talqor_get_exception();
            let msg = if exc_ptr == 0 {
                "<null exception>".to_string()
            } else {
                unsafe { (&*(exc_ptr as *const crate::runtime::TalqorString)).value.clone() }
            };
            crate::runtime::talqor_arc_release(crate::runtime::TAG_STRING, exc_ptr);
            crate::runtime::talqor_clear_exception();
            panic!(
                "JIT execution ({}) raised exception: {}",
                level.as_str(),
                msg
            );
        }
    }

    #[test]
    fn closure_capturing_typed_class_and_list_retains_env_and_executes_jit_without_uaf() {
        let src = r#"
            class Node {
                val: int = 0
                fn _init(v: int) {
                    self.val = v
                }
            }
            fn run_closure_arc() -> int {
                let n = Node(42)
                let xs = [10, 20]
                let f = fn (delta: int) -> int {
                    return n.val + xs[0] + xs[1] + delta
                }
                let r1 = f(1)
                let r2 = f(2)
                let r3 = f(3)
                return r1 + r2 + r3 + n.val + len(xs)
            }
            let total = run_closure_arc()
            if total != 266 {
                raise "closure ARC UAF/mismatch: " + str(total)
            }
        "#;

        let base_mir = source_to_mir(src);
        let host_fn = base_mir
            .functions
            .iter()
            .find(|f| f.name == "run_closure_arc")
            .expect("missing run_closure_arc");
        let host_calls = collect_runtime_calls(host_fn);
        assert!(
            host_calls.contains(&"talqor_closure_set_env_tag"),
            "ClosureCreate must emit talqor_closure_set_env_tag to retain heap captures: {:?}",
            host_calls
        );

        let mut env_tags = Vec::new();
        for block in &host_fn.blocks {
            for stmt in &block.stmts {
                if let MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. }) = stmt {
                    if func == "talqor_closure_set_env_tag" {
                        env_tags.push(args[2].clone());
                    }
                }
            }
        }
        assert!(
            env_tags.contains(&MirOperand::ConstInt(crate::runtime::TAG_OBJECT)),
            "captured Class('Node') must register TAG_OBJECT in closure env: {:?}",
            env_tags
        );
        assert!(
            env_tags.contains(&MirOperand::ConstInt(crate::runtime::TAG_LIST)),
            "captured list[int] must register TAG_LIST in closure env: {:?}",
            env_tags
        );

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            run_mir_via_jit(source_to_mir(src), level);
        }
    }

    #[test]
    fn for_loop_over_list_retains_source_list_for_post_loop_use_across_opt_levels() {
        let src = r#"
            fn sum_and_reuse() -> int {
                let xs = [10, 20, 30]
                let s = 0
                for x in xs {
                    s = s + x
                }
                return s + len(xs) + xs[0] + xs[2]
            }
            let ans = sum_and_reuse()
            if ans != 103 {
                raise "for-loop list reuse failed: " + str(ans)
            }
        "#;

        let base_mir = source_to_mir(src);
        let sum_fn = base_mir
            .functions
            .iter()
            .find(|f| f.name == "sum_and_reuse")
            .expect("missing sum_and_reuse");
        let calls = collect_runtime_calls(sum_fn);
        let retain_pos = calls
            .iter()
            .position(|&c| c == "talqor_arc_retain")
            .expect("expected talqor_arc_retain before talqor_iter_from_list");
        let iter_pos = calls
            .iter()
            .position(|&c| c == "talqor_iter_from_list")
            .expect("expected talqor_iter_from_list");
        assert!(
            retain_pos < iter_pos,
            "lower_for must retain borrowed list before talqor_iter_from_list: {:?}",
            calls
        );

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            run_mir_via_jit(source_to_mir(src), level);
        }
    }

    #[test]
    fn scalar_nullable_tags_and_sentinels_preserve_across_fields_lists_params_returns_and_print() {
        let src = r#"
            class Box {
                val: int? = none
                weight: float? = none
                fn _init(val: int?, weight: float?) {
                    self.val = val
                    self.weight = weight
                }
            }

            class PlainBox {
                val: int? = none
                weight: float? = none
            }

            fn is_missing(x: int?) -> bool {
                return x == none
            }

            fn accept_opt(x: float?) -> str {
                if x == none {
                    return "missing"
                }
                return str(x)
            }

            fn echo_opt_float(x: float?) -> float? {
                return x
            }

            fn echo_opt_int(x: int?) -> int? {
                return x
            }

            let b = Box(0, 0.0)
            if b.val == none {
                raise "b.val (0) wrongly equaled none"
            }
            if b.weight == none {
                raise "b.weight (0.0) wrongly equaled none"
            }
            if str(b.weight) != "0.0" {
                raise "str(b.weight) expected 0.0, got " + str(b.weight)
            }

            let b_none = Box(none, none)
            if b_none.val != none {
                raise "b_none.val expected none"
            }
            if b_none.weight != none {
                raise "b_none.weight expected none"
            }
            if str(b_none.weight) != "none" {
                raise "str(b_none.weight) expected none, got " + str(b_none.weight)
            }

            let pb = PlainBox()
            if pb.val != none || pb.weight != none {
                raise "PlainBox defaults expected none"
            }
            pb.val = 0
            pb.weight = 1.5
            if pb.val == none || pb.weight == none {
                raise "PlainBox assigned (0, 1.5) wrongly equaled none"
            }
            if str(pb.weight) != "1.5" {
                raise "str(pb.weight) expected 1.5, got " + str(pb.weight)
            }
            print(pb.weight)

            let xs: list[int?] = [0, none]
            let y0 = xs[0]
            let y1 = xs[1]
            if y0 == none {
                raise "xs[0] (0) wrongly equaled none"
            }
            if y1 != none {
                raise "xs[1] (none) failed to equal none"
            }

            if is_missing(0) {
                raise "is_missing(0) wrongly returned true"
            }
            if !is_missing(none) {
                raise "is_missing(none) wrongly returned false"
            }
            if is_missing(b.val) {
                raise "is_missing(b.val) wrongly returned true"
            }
            if !is_missing(b_none.val) {
                raise "is_missing(b_none.val) wrongly returned false"
            }
            if is_missing(y0) || !is_missing(y1) {
                raise "is_missing on list[int?] elements failed"
            }

            if accept_opt(1.5) != "1.5" {
                raise "accept_opt(1.5) failed: " + accept_opt(1.5)
            }
            if accept_opt(2) != "2.0" {
                raise "accept_opt(2) failed: " + accept_opt(2)
            }
            if accept_opt(0.0) != "0.0" {
                raise "accept_opt(0.0) failed: " + accept_opt(0.0)
            }
            if accept_opt(none) != "missing" {
                raise "accept_opt(none) failed: " + accept_opt(none)
            }

            if echo_opt_float(0.0) == none || echo_opt_float(none) != none {
                raise "echo_opt_float sentinel roundtrip failed"
            }
            if echo_opt_int(0) == none || echo_opt_int(none) != none {
                raise "echo_opt_int sentinel roundtrip failed"
            }
        "#;

        let base_mir = source_to_mir(src);
        let main = main_function(&base_mir);
        let main_calls = collect_runtime_calls(main);
        assert!(
            main_calls.contains(&"talqor_intrinsic_mem_load_i64"),
            "FieldGet on scalar-nullable fields must emit fixed-layout talqor_intrinsic_mem_load_i64: {:?}",
            main_calls
        );
        assert!(
            main_calls.contains(&"talqor_list_get_tag"),
            "IndexGet on list[int?] must emit talqor_list_get_tag: {:?}",
            main_calls
        );
        assert!(
            main_calls.contains(&"talqor_write_tagged"),
            "print(pb.weight) on float? must emit talqor_write_tagged: {:?}",
            main_calls
        );

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            run_mir_via_jit(source_to_mir(src), level);
        }
    }

    #[test]
    fn milestone_2a_fixed_offset_class_layout_fields_embedded_struct_and_recoverable_null_deref() {
        let src = r#"
            struct Vec2 {
                x: int = 0
                y: int = 0
                fn _init(x: int, y: int) {
                    self.x = x
                    self.y = y
                }
                fn translate(dx: int, dy: int) {
                    self.x += dx
                    self.y += dy
                }
            }

            class Child {
                code: int = 0
                fn _init(code: int) {
                    self.code = code
                }
            }

            class Entity {
                id: int
                speed: float
                active: bool
                name: str
                child: Child?
                scores: list[int]
                opt_i: int?
                opt_f: float?
                pos: Vec2
                fn _init(id: int, speed: float, active: bool, name: str, pos: Vec2) {
                    self.id = id
                    self.speed = speed
                    self.active = active
                    self.name = name
                    self.scores = [10, 20]
                    self.pos = pos
                }
            }

            fn run_entity_checks() -> int {
                let e = Entity(7, 2.5, true, "hero", Vec2(3, 4))
                if e.id != 7 || !e.active || e.name != "hero" {
                    raise "entity basic fields mismatch"
                }
                if e.speed != 2.5 || len(e.scores) != 2 || e.scores[1] != 20 {
                    raise "entity float/list fields mismatch"
                }
                if e.child != none || e.opt_i != none || e.opt_f != none {
                    raise "uninitialized nullable fields in Entity must default to none"
                }

                e.child = Child(42)
                e.opt_i = 0
                e.opt_f = 0.0
                if e.opt_i == none || e.opt_f == none {
                    raise "assigned 0 / 0.0 in fixed-layout nullable fields wrongly equaled none"
                }
                let ch = e.child
                let child_code = 0
                if ch != none {
                    child_code = ch.code
                }
                if child_code != 42 {
                    raise "nested class field load mismatch: " + str(child_code)
                }

                // Chained inline-struct field compound assignment & in-place method mutation
                e.pos.x += 5
                e.pos.translate(2, 3)
                if e.pos.x != 10 || e.pos.y != 7 {
                    raise "embedded inline struct mutation on class failed: " + str(e.pos.x) + "," + str(e.pos.y)
                }

                // Recoverable null-deref inside try (`check_null == 2`)
                let caught = 0
                let opt_e: Entity? = none
                try {
                    let bad_e = (Entity)(opt_e)
                    let bad_id = bad_e.id
                    caught = bad_id + 100
                } except (str err) {
                    if err == "null object dereference" {
                        caught += 1
                    }
                }
                try {
                    let bad_e2 = (Entity)(opt_e)
                    bad_e2.pos.translate(1, 1)
                } except (str err2) {
                    if err2 == "null object dereference" {
                        caught += 10
                    }
                }
                if caught != 11 {
                    raise "recoverable null dereference in try failed: " + str(caught)
                }

                return e.id + child_code + e.pos.x + e.pos.y + caught
            }

            let res = run_entity_checks()
            if res != 77 {
                raise "expected 77, got " + str(res)
            }
        "#;

        let mir = source_to_mir(src);

        let vec2_layout = mir
            .type_layouts
            .get("Vec2")
            .expect("missing Vec2 MirTypeLayout");
        assert!(vec2_layout.is_structure);
        assert_eq!(vec2_layout.header_bytes, 0);
        assert_eq!(vec2_layout.num_slots, 2);
        assert_eq!(vec2_layout.byte_size, 16);
        assert!(!vec2_layout.has_arc_or_dynamic_slots());
        assert_ne!(vec2_layout.flags & crate::runtime::META_IS_STRUCTURE, 0);
        assert_ne!(vec2_layout.flags & crate::runtime::META_NO_ARC_SLOTS, 0);

        let entity_layout = mir
            .type_layouts
            .get("Entity")
            .expect("missing Entity MirTypeLayout");
        assert!(!entity_layout.is_structure);
        assert_eq!(
            entity_layout.header_bytes,
            crate::runtime::TALQOR_OBJ_HEADER_BYTES
        );
        // 1(id) + 1(speed) + 1(active) + 1(name) + 1(child) + 1(scores) + 2(opt_i) + 2(opt_f) + 2(pos) = 12 slots
        assert_eq!(entity_layout.num_slots, 12);
        assert_eq!(entity_layout.byte_size, 24 + 12 * 8);
        assert!(entity_layout.has_arc_or_dynamic_slots());
        assert_eq!(
            mir.type_layout_by_id(entity_layout.type_id),
            Some(entity_layout)
        );

        let check_fn = mir
            .functions
            .iter()
            .find(|f| f.name == "run_entity_checks")
            .expect("missing run_entity_checks");
        let calls = collect_runtime_calls(check_fn);
        assert!(calls.contains(&"talqor_intrinsic_obj_alloc_fixed"));
        assert!(calls.contains(&"talqor_intrinsic_mem_load_i64"));
        assert!(calls.contains(&"talqor_intrinsic_mem_load_f64"));
        assert!(calls.contains(&"talqor_intrinsic_mem_store_i64"));
        assert!(calls.contains(&"talqor_intrinsic_obj_load_ptr"));
        assert!(calls.contains(&"talqor_intrinsic_obj_store_ptr"));
        assert!(!calls.contains(&"talqor_obj_new"));
        assert!(!calls.contains(&"talqor_obj_get"));
        assert!(!calls.contains(&"talqor_obj_set"));

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            run_mir_via_jit(source_to_mir(src), level);
        }
    }

    #[test]
    fn milestone_2a_true_value_struct_copy_independence_sret_containers_and_nested_mutation() {
        let src = r#"
            struct Vec2 {
                x: int = 0
                y: int = 0
                fn _init(x: int, y: int) {
                    self.x = x
                    self.y = y
                }
                fn translate(dx: int, dy: int) {
                    self.x += dx
                    self.y += dy
                }
                fn sum() -> int {
                    return self.x + self.y
                }
            }

            struct Outer {
                tag: int = 0
                inner: Vec2
                fn _init(tag: int, inner: Vec2) {
                    self.tag = tag
                    self.inner = inner
                }
            }

            fn make_vec(x: int, y: int) -> Vec2 {
                return Vec2(x, y)
            }

            fn mutate_by_value_param(p: Vec2) -> int {
                p.x = 999
                p.translate(1, 1)
                return p.x + p.y
            }

            fn test_value_semantics() -> int {
                let a = make_vec(10, 20)
                // 1. Let copy independence
                let b = a
                b.x = 55
                if a.x != 10 || b.x != 55 {
                    raise "let b = a failed value independence"
                }

                // 2. Assign copy independence + self-assignment safety
                b = a
                a.y = 88
                a = a
                if b.y != 20 || a.y != 88 {
                    raise "b = a failed value independence"
                }

                // 3. Pass-by-value parameter independence
                let param_res = mutate_by_value_param(a)
                if param_res != 1089 || a.x != 10 || a.y != 88 {
                    raise "fn(p: Vec2) mutated caller struct!"
                }

                // 4. In-place receiver mutation
                a.translate(5, -8)
                if a.x != 15 || a.y != 80 {
                    raise "in-place a.translate failed: " + str(a.x) + "," + str(a.y)
                }

                // 5. [s; n] ListFill boxes independent copies per slot + compound element assign
                let grid = [Vec2(1, 2); 3]
                grid[0].x = 95
                grid[0].x += 5
                grid[1].translate(30, 40)
                if grid[0].x != 100 || grid[1].x != 31 || grid[1].y != 42 || grid[2].x != 1 || grid[2].y != 2 {
                    raise "[s; n] failed element independence"
                }

                // 6. for-loop over list[Vec2] unboxes independent value copies
                let total_grid = 0
                for item in grid {
                    let copy_item = item
                    copy_item.x += 1
                    total_grid += copy_item.sum()
                }
                if grid[2].x != 1 {
                    raise "for-loop variable mutation leaked back to list[Vec2]"
                }
                // (101+2) + (32+42) + (2+2) = 103 + 74 + 4 = 181
                if total_grid != 181 {
                    raise "unexpected total_grid: " + str(total_grid)
                }

                // 7. Nested inline struct chained compound assignment & method mutation
                let o = Outer(9, Vec2(3, 4))
                let o_copy = o
                o.inner.x += 7
                o.inner.translate(2, 6)
                if o.inner.x != 12 || o.inner.y != 10 || o_copy.inner.x != 3 || o_copy.inner.y != 4 {
                    raise "nested Outer.inner value mutation or copy independence failed"
                }

                // 8. Closure capturing and returning value struct via sret
                let captured = Vec2(4, 5)
                let shifter = fn (d: int) -> Vec2 {
                    return Vec2(captured.x + d, captured.y + d)
                }
                let shifted = shifter(3)
                if shifted.x != 7 || shifted.y != 8 {
                    raise "closure sret value struct return failed"
                }

                return a.sum() + total_grid + o.inner.sum() + shifted.sum()
            }

            let ans = test_value_semantics()
            // a.sum()=95 + 181 + 22 + 15 = 313
            if ans != 313 {
                raise "expected 313, got " + str(ans)
            }
        "#;

        let mir = source_to_mir(src);

        let make_vec_fn = mir
            .functions
            .iter()
            .find(|f| f.name == "make_vec")
            .expect("missing make_vec");
        // sret ABI: hidden __sret param 0 (`Int64`), return_ty = `Void`
        assert_eq!(make_vec_fn.sig.return_ty, TyKind::Void);
        assert_eq!(
            make_vec_fn.sig.params,
            vec![TyKind::Int64, TyKind::Int64, TyKind::Int64]
        );
        assert_eq!(make_vec_fn.locals[0].name, "__sret");

        let closure_fn = mir
            .functions
            .iter()
            .find(|f| f.is_closure_body)
            .expect("missing shifter closure body");
        assert_eq!(closure_fn.sig.return_ty, TyKind::Object);
        assert!(
            !closure_fn.locals.iter().any(|l| l.name == "__sret"),
            "closure body must never use hidden __sret: {:?}",
            closure_fn.locals
        );

        let mutate_fn = mir
            .functions
            .iter()
            .find(|f| f.name == "mutate_by_value_param")
            .expect("missing mutate_by_value_param");
        let mutate_calls = collect_runtime_calls(mutate_fn);
        assert!(
            !mutate_calls.contains(&"talqor_arc_retain")
                && !mutate_calls.contains(&"talqor_intrinsic_struct_box"),
            "pure value-struct function must not retain or heap-box: {:?}",
            mutate_calls
        );

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            run_mir_via_jit(source_to_mir(src), level);
        }
    }

    #[test]
    fn milestone_2a_value_struct_structural_equality_across_scalars_strings_nullables_and_boxes() {
        let src = r#"
            struct InnerTag {
                label: str
                note: str?
                opt_n: int?
                fn _init(label: str, note: str?, opt_n: int?) {
                    self.label = label
                    self.note = note
                    self.opt_n = opt_n
                }
            }

            struct Sample {
                id: int
                ratio: float
                ok: bool
                inner: InnerTag
                fn _init(id: int, ratio: float, ok: bool, inner: InnerTag) {
                    self.id = id
                    self.ratio = ratio
                    self.ok = ok
                    self.inner = inner
                }
            }

            fn check_structural_eq() {
                let dyn_hello = "he" + "llo"
                let s1 = Sample(1, 0.0, true, InnerTag(dyn_hello, none, 0))
                let s2 = Sample(1, -0.0, true, InnerTag("hello", none, 0))
                if s1 != s2 || !(s1 == s2) {
                    raise "identical Sample values must compare structurally equal"
                }

                // Critical: `str?` `none` (0) vs `""` (empty string) must NOT compare equal!
                let s_empty_note = Sample(1, 0.0, true, InnerTag("hello", "", 0))
                if s1 == s_empty_note || !(s1 != s_empty_note) {
                    raise "str? none wrongly compared equal to empty string"
                }

                let s_empty_note2 = Sample(1, 0.0, true, InnerTag("hello", "" + "", 0))
                if s_empty_note != s_empty_note2 {
                    raise "two non-null empty str? fields must compare equal"
                }

                // `int?` `0` vs `none` must NOT compare equal
                let s_none_int = Sample(1, 0.0, true, InnerTag("hello", none, none))
                if s1 == s_none_int {
                    raise "int? 0 wrongly compared equal to int? none"
                }

                // Boxed `Sample? == Sample?` and `Sample? == Sample`
                let opt1: Sample? = s1
                let opt2: Sample? = s2
                let opt_null: Sample? = none
                if opt1 != opt2 || opt1 == opt_null || opt_null != none {
                    raise "Sample? == Sample? structural equality failed"
                }
                if opt1 != s2 || s2 != opt1 || opt_null == s1 {
                    raise "Sample? == Sample structural equality failed"
                }

                // IEEE-754 NaN inside `Sample` and `Sample?` must never short-circuit to true
                let nan_v = Sample(1, 0.0 / 0.0, true, InnerTag("hello", none, 0))
                if nan_v == nan_v || !(nan_v != nan_v) {
                    raise "Sample containing NaN must compare unequal to itself"
                }
                let opt_nan: Sample? = nan_v
                if opt_nan == opt_nan || !(opt_nan != opt_nan) {
                    raise "Sample? containing NaN must compare unequal to itself"
                }
                let opt_none2: Sample? = none
                if opt_null != opt_none2 || !(opt_null == opt_none2) {
                    raise "Sample? none == none must remain true"
                }
            }

            check_structural_eq()
        "#;

        let mir = source_to_mir(src);
        let fn_names: Vec<&str> = mir.functions.iter().map(|f| f.name.as_str()).collect();
        assert!(
            fn_names.contains(&"__talqor_struct_eq__Sample")
                && fn_names.contains(&"__talqor_struct_eq__InnerTag"),
            "expected synthesized __talqor_struct_eq__ helpers in {:?}",
            fn_names
        );

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            run_mir_via_jit(source_to_mir(src), level);
        }
    }

    #[test]
    fn milestone_2a_loop_arc_pointer_let_move_elision_and_struct_with_str_execute_cleanly() {
        let src = r#"
            struct NamedVec {
                tag: str
                x: int
                fn _init(tag: str, x: int) {
                    self.tag = tag
                    self.x = x
                }
            }

            class Holder {
                title: str = "init"
            }

            fn make_named(i: int) -> NamedVec {
                return NamedVec("vec_" + str(i), i * 2)
            }

            fn consume_by_value(v: NamedVec) -> int {
                v.tag = "overwritten_" + v.tag
                return len(v.tag) + v.x
            }

            fn run_loop_arc_stress() -> int {
                let h = Holder()
                let acc = 0
                let stash: list[NamedVec] = []
                for i in 0..200 {
                    let loop_str = "iter_" + str(i)
                    h.title = "title_" + str(i)
                    let a = make_named(i)
                    let b = a
                    b = a
                    acc += len(loop_str) + consume_by_value(b) + len(a.tag)
                    if i < 4 {
                        append(stash, a)
                    }
                }
                if h.title != "title_199" {
                    raise "unexpected final holder title: " + h.title
                }
                if len(stash) != 4 || stash[3].tag != "vec_3" || stash[3].x != 6 {
                    raise "boxed list[NamedVec] corrupted across loop"
                }
                return acc + stash[3].x
            }

            let out = run_loop_arc_stress()
            if out != 46276 {
                raise "expected 46276, got " + str(out)
            }
        "#;

        let mir = source_to_mir(src);
        let stress_fn = mir
            .functions
            .iter()
            .find(|f| f.name == "run_loop_arc_stress")
            .expect("missing run_loop_arc_stress");

        let named_vec_layout = mir
            .type_layouts
            .get("NamedVec")
            .expect("missing NamedVec layout");
        assert_eq!(
            named_vec_layout.arc_and_dynamic_slot_byte_offsets(),
            vec![(0, crate::runtime::TAG_STRING)]
        );

        // Verify `h.title = "title_" + str(i)` uses move elision (`retain_new == ConstInt(0)`).
        let has_move_elided_obj_store = stress_fn.blocks.iter().flat_map(|b| &b.stmts).any(|s| {
            matches!(
                s,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                    if func == "talqor_intrinsic_obj_store_ptr"
                        && args.get(4) == Some(&MirOperand::ConstInt(0))
            )
        });
        assert!(
            has_move_elided_obj_store,
            "expected ObjStorePtr move elision (retain_new = 0) on fresh temp store"
        );

        // Verify `let loop_str = ...` inside the loop emits `talqor_arc_release` for `loop_str`
        // before overwriting it on subsequent iterations.
        let loop_str_id = stress_fn
            .locals
            .iter()
            .find(|l| l.name == "loop_str")
            .expect("missing loop_str local")
            .id;
        let releases_loop_str = stress_fn.blocks.iter().flat_map(|b| &b.stmts).any(|s| {
            matches!(
                s,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                    if func == "talqor_arc_release"
                        && args.get(1) == Some(&MirOperand::Local(loop_str_id))
            )
        });
        assert!(
            releases_loop_str,
            "HirStmt::Let inside a loop must release previous iteration's ARC pointer on loop_str"
        );

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            run_mir_via_jit(source_to_mir(src), level);
        }
    }

    #[test]
    fn milestone_2a_conformance_closure_struct_return_compound_list_assign_any_and_loop_field_arc()
    {
        let src = r#"
            struct Vec2 {
                x: int = 0
                y: int = 0
                fn _init(x: int, y: int) {
                    self.x = x
                    self.y = y
                }
                fn sum() -> int {
                    return self.x + self.y
                }
            }

            struct AnyCarrier {
                payload = ([0, "seed"])[0]
                opt_i: int? = none
            }

            fn call_erased_discard_and_cast(cb: Extended.Function) -> Vec2 {
                let _ = cb(10)
                return (Vec2)(cb(7))
            }

            fn run_closure_and_any_checks() -> int {
                let f = (a: int) => Vec2(a, a + 1)
                let _ = f(10)
                let p = f(5)
                if p.x != 5 || p.y != 6 {
                    raise "arrow closure returning Vec2 failed"
                }

                let base = 20
                let g = fn (d: int) -> Vec2 {
                    return Vec2(base + d, base + d + 2)
                }
                let q = call_erased_discard_and_cast(g)
                if q.x != 27 || q.y != 29 {
                    raise "erased Extended.Function returning Vec2 failed"
                }

                let grid = [Vec2(3, 4), Vec2(8, 9)]
                grid[0].x += 5
                if grid[0].x != 8 || grid[0].y != 4 || grid[1].x != 8 {
                    raise "grid[0].x += 5 failed to update list[Vec2] element in place"
                }

                let c = AnyCarrier { payload: "dyn_" + str(42), opt_i: 99 }
                let snap = c.payload
                c.payload = Vec2(2, 3)
                let unboxed = (Vec2)(c.payload)
                if (str)(snap) != "dyn_42" || unboxed.sum() != 5 || c.opt_i != 99 {
                    raise "DynamicAny / ScalarNullable field semantics failed"
                }

                return p.sum() + q.sum() + grid[0].sum() + unboxed.sum()
            }

            let res = run_closure_and_any_checks()
            if res != 84 {
                raise "expected 84, got " + str(res)
            }
        "#;

        let mir = source_to_mir(src);
        let carrier_layout = mir
            .type_layouts
            .get("AnyCarrier")
            .expect("missing AnyCarrier layout");
        assert_eq!(
            carrier_layout.slot_tags,
            vec![
                crate::runtime::SLOT_TAG_DYNAMIC_PAYLOAD,
                crate::runtime::SLOT_TAG_DYNAMIC_TAG,
                crate::runtime::SLOT_TAG_DYNAMIC_PAYLOAD,
                crate::runtime::SLOT_TAG_DYNAMIC_TAG,
            ]
        );

        let closure_bodies: Vec<&MirFunction> =
            mir.functions.iter().filter(|f| f.is_closure_body).collect();
        assert_eq!(closure_bodies.len(), 2);
        for cfn in closure_bodies {
            assert_eq!(cfn.sig.return_ty, TyKind::Object);
            assert!(!cfn.locals.iter().any(|l| l.name == "__sret"));
        }

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            run_mir_via_jit(source_to_mir(src), level);
        }

        // Verify reading `s.tag` (`str` field) inside a loop without moving into a `let`
        // maintains balanced RuntimeCounters across O0, O1, and O2.
        let loop_read_src = r#"
            struct TagBox {
                tag: str
                weight: int
                fn _init(tag: str, weight: int) {
                    self.tag = tag
                    self.weight = weight
                }
            }

            fn read_tag_in_loop() -> int {
                let s = TagBox(str(12345), 7)
                let acc = 0
                for i in 0..200 {
                    acc += len(s.tag)
                }
                return acc + s.weight
            }

            let total = read_tag_in_loop()
            if total != 1007 {
                raise str(total)
            }
        "#;

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let mut loop_mir = source_to_mir(loop_read_src);
            optimize_module(&mut loop_mir, OptimizeOptions::new(level)).unwrap_or_else(|e| {
                panic!("optimize_module ({}) failed: {}", level.as_str(), e)
            });
            for func in &loop_mir.functions {
                let mid = crate::mir::mid::MidFunction::from_mir(func).unwrap_or_else(|e| {
                    panic!(
                        "MidFunction::from_mir ({}) failed on {}: {}",
                        level.as_str(),
                        func.name,
                        e
                    )
                });
                let low = crate::mir::low::LowFunction::from_mid(&mid).unwrap_or_else(|e| {
                    panic!(
                        "LowFunction::from_mid ({}) failed on {}: {}",
                        level.as_str(),
                        func.name,
                        e
                    )
                });
                low.verify().unwrap_or_else(|e| {
                    panic!(
                        "LowFunction::verify ({}) failed on {}: {}",
                        level.as_str(),
                        func.name,
                        e
                    )
                });
            }

            let mut measured = None;
            for _attempt in 0..3 {
                let mut jit = crate::codegen::JitCompiler::new().expect("JitCompiler::new failed");
                let _guard = crate::runtime::runtime_counter_test_lock();
                crate::runtime::runtime_counters_set_enabled(true);
                let before = crate::runtime::runtime_counters_snapshot();
                let res = jit.compile_and_run(&loop_mir);
                let after = crate::runtime::runtime_counters_snapshot();
                crate::runtime::runtime_counters_set_enabled(false);
                drop(_guard);
                res.unwrap_or_else(|e| {
                    panic!(
                        "JIT execution ({}) failed with runtime error: {}",
                        level.as_str(),
                        e
                    )
                });
                if after.arc_retain_calls >= before.arc_retain_calls
                    && after.arc_release_calls >= before.arc_release_calls
                    && after.arc_deallocations >= before.arc_deallocations
                    && after.allocation_count >= before.allocation_count
                {
                    measured = Some((
                        after.allocation_count - before.allocation_count,
                        after.arc_deallocations - before.arc_deallocations,
                        after.arc_retain_calls - before.arc_retain_calls,
                        after.arc_release_calls - before.arc_release_calls,
                    ));
                    break;
                }
            }

            let (allocs_delta, deallocs_delta, retains_delta, releases_delta) =
                measured.expect("failed to capture monotonic RuntimeCounters delta");
            assert!(
                allocs_delta >= 1,
                "expected at least 1 heap string allocation at {}, got {}",
                level.as_str(),
                allocs_delta
            );
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "unbalanced ARC deallocations vs allocations at {} (allocs={}, deallocs={}, retains={}, releases={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta,
                retains_delta,
                releases_delta
            );
            assert_eq!(
                releases_delta,
                retains_delta + deallocs_delta,
                "unbalanced ARC retains vs releases reading s.tag in loop at {} (allocs={}, deallocs={}, retains={}, releases={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta,
                retains_delta,
                releases_delta
            );
        }
    }

    #[test]
    fn milestone_2b_mir_lowering_signatures_typed_intrinsics_bulk_fill_len_and_coercions() {
        let src = r#"
            struct Pair {
                a: int = 0
                b: int = 0
                fn _init(a: int, b: int) {
                    self.a = a
                    self.b = b
                }
            }

            class Entry {
                id: int = 0
                fn _init(id: int) {
                    self.id = id
                }
            }

            fn known_len(xs: list[int]) -> int {
                return len(xs)
            }

            fn narrowed_nullable_len(opt_xs: list[int]?) -> int {
                if opt_xs != none {
                    return len(opt_xs)
                }
                return 0
            }

            fn inspect_lowering(any_val: Extended.Any) -> int {
                let ints = [1, 2]
                ints[0] = 9
                append(ints, 3)

                let flts = [1.5; 3]
                flts[1] = 4.25
                append(flts, 8.0)

                let flags = [true, false]
                flags[1] = true

                let entries = [Entry(1)]
                entries[0] = Entry(2)
                append(entries, Entry(3))

                let pairs = [Pair(1, 2); 2]
                pairs[0].a += 5

                let dyn_fill: Dataset.list = [any_val; 2]
                let widened: Dataset.list = ints
                let narrowed: list[int] = (list[int])(widened)
                let from_any: list[int] = (list[int])(any_val)

                let pick_b = 0
                if flags[0] {
                    pick_b = 1
                }
                return narrowed[0] + entries[0].id + pairs[0].a + pick_b + len(dyn_fill) + len(from_any) + int(flts[1])
            }
        "#;

        let mir = source_to_mir(src);

        let known_len_fn = mir
            .functions
            .iter()
            .find(|f| f.name == "known_len")
            .expect("missing known_len");
        let known_len_calls = collect_runtime_calls(known_len_fn);
        assert!(
            known_len_calls.contains(&"talqor_list_len")
                && !known_len_calls.contains(&"talqor_intrinsic_list_len_known"),
            "unoptimized base MIR must emit talqor_list_len before shape recognition: {:?}",
            known_len_calls
        );
        for opt_level in [OptLevel::O1, OptLevel::O2] {
            let opt_mir = optimize_src(src, opt_level);
            let opt_known_len_fn = opt_mir
                .functions
                .iter()
                .find(|f| f.name == "known_len")
                .expect("missing optimized known_len");
            let opt_known_len_calls = collect_runtime_calls(opt_known_len_fn);
            assert!(
                opt_known_len_calls.contains(&"talqor_intrinsic_list_len_known"),
                "len(xs: list[int]) must specialize to ListLenKnown at {}: {:?}",
                opt_level.as_str(),
                opt_known_len_calls
            );
        }

        let narrowed_len_fn = mir
            .functions
            .iter()
            .find(|f| f.name == "narrowed_nullable_len")
            .expect("missing narrowed_nullable_len");
        let narrowed_len_calls = collect_runtime_calls(narrowed_len_fn);
        assert!(
            narrowed_len_calls.contains(&"talqor_list_len")
                && !narrowed_len_calls.contains(&"talqor_intrinsic_list_len_known"),
            "len(opt_xs) on flow-narrowed list[int]? must keep talqor_list_len for shape verification: {:?}",
            narrowed_len_calls
        );

        let inspect_fn = mir
            .functions
            .iter()
            .find(|f| f.name == "inspect_lowering")
            .expect("missing inspect_lowering");
        let calls = collect_runtime_calls(inspect_fn);

        for expected in [
            "talqor_typed_list_with_capacity",
            "talqor_typed_list_push_i64",
            "talqor_typed_list_push_f64",
            "talqor_typed_list_push_ptr",
            "talqor_typed_list_fill_f64",
            "talqor_list_fill_dynamic",
            "talqor_intrinsic_typed_list_load_i64",
            "talqor_intrinsic_typed_list_load_f64",
            "talqor_intrinsic_typed_list_load_ptr",
            "talqor_intrinsic_typed_list_store_i64",
            "talqor_intrinsic_typed_list_store_f64",
            "talqor_intrinsic_typed_list_store_ptr",
            "talqor_list_clone_to_dynamic",
            "talqor_list_clone_to_typed",
            "talqor_list_cast_from_tagged",
        ] {
            assert!(
                calls.contains(&expected),
                "missing expected Milestone 2B call `{}` in {:?}",
                expected,
                calls
            );
        }

        // Verify all TypedListStore* intrinsics assign to a `TyKind::Void` destination local
        // and that fresh `Entry(...)` stores/pushes elide retain (`retain_new == 0`).
        let mut saw_elided_store_ptr = false;
        let mut saw_elided_push_ptr = false;
        for block in &inspect_fn.blocks {
            for stmt in &block.stmts {
                if let MirStmt::Assign(
                    dst,
                    MirRValue::RuntimeCall {
                        func,
                        args,
                        ret_ty,
                        ..
                    },
                ) = stmt
                {
                    if matches!(
                        func.as_str(),
                        "talqor_intrinsic_typed_list_store_i64"
                            | "talqor_intrinsic_typed_list_store_f64"
                            | "talqor_intrinsic_typed_list_store_ptr"
                    ) {
                        assert_eq!(*ret_ty, TyKind::Void);
                        assert_eq!(
                            inspect_fn.locals[*dst as usize].ty,
                            TyKind::Void,
                            "{} destination local must have TyKind::Void",
                            func
                        );
                    }
                    if func == "talqor_intrinsic_typed_list_store_ptr"
                        && args.get(4) == Some(&MirOperand::ConstInt(0))
                    {
                        saw_elided_store_ptr = true;
                    }
                    if func == "talqor_typed_list_push_ptr"
                        && args.get(3) == Some(&MirOperand::ConstInt(0))
                    {
                        saw_elided_push_ptr = true;
                    }
                }
            }
        }
        assert!(
            saw_elided_store_ptr,
            "expected move-elided TypedListStorePtr (retain_new = 0)"
        );
        assert!(
            saw_elided_push_ptr,
            "expected move-elided talqor_typed_list_push_ptr (retain_new = 0)"
        );

        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func)
                .unwrap_or_else(|e| panic!("MidFunction::from_mir failed on {}: {}", func.name, e));
            let low = crate::mir::low::LowFunction::from_mid(&mid)
                .unwrap_or_else(|e| panic!("LowFunction::from_mid failed on {}: {}", func.name, e));
            low.verify()
                .unwrap_or_else(|e| panic!("LowFunction::verify failed on {}: {}", func.name, e));
        }

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let _ = optimize_src(src, level);
        }
    }

    #[test]
    fn milestone_2b_typed_lists_scalars_classes_structs_nested_neg_index_and_oob_defaults() {
        let src = r#"
            struct Vec2 {
                x: int = 0
                y: int = 0
                fn _init(x: int, y: int) {
                    self.x = x
                    self.y = y
                }
                fn translate(dx: int, dy: int) {
                    self.x += dx
                    self.y += dy
                }
                fn sum() -> int {
                    return self.x + self.y
                }
            }

            struct LabeledVec {
                tag: str
                pos: Vec2
                fn _init(tag: str, pos: Vec2) {
                    self.tag = tag
                    self.pos = pos
                }
            }

            class Item {
                code: int = 0
                name: str = ""
                fn _init(code: int, name: str) {
                    self.code = code
                    self.name = name
                }
            }

            fn run_typed_array_suite() -> int {
                // 1. list[int]: positive/negative indexing, append, OOB soft default & no-op OOB store
                let xs = [10, 20, 30]
                xs[1] += 5
                append(xs, 40)
                if len(xs) != 4 || xs[0] != 10 || xs[1] != 25 || xs[-1] != 40 || xs[-3] != 25 {
                    raise "list[int] basic/negative read failed"
                }
                xs[-2] = 99
                xs[50] = 777
                xs[-50] = 888
                if xs[2] != 99 || xs[50] != 0 || xs[-50] != 0 || len(xs) != 4 {
                    raise "list[int] negative store or OOB soft default failed"
                }

                // 2. list[float]: mixed int/float elements, negative wrap, OOB soft 0.0
                let fs: list[float] = [1, 2.5, -3.25]
                fs[0] = 4
                append(fs, 6)
                fs[-2] = 7.5
                if fs[0] != 4.0 || fs[2] != 7.5 || fs[-1] != 6.0 || fs[99] != 0.0 || fs[-99] != 0.0 {
                    raise "list[float] operations or OOB 0.0 default failed"
                }

                // 3. list[bool]: 0/1 normalization, negative wrap, OOB soft false
                let bs = [true, false, true]
                bs[1] = true
                bs[-1] = false
                append(bs, true)
                if !bs[0] || !bs[1] || bs[2] || !bs[-1] || bs[42] || bs[-42] {
                    raise "list[bool] operations or OOB false default failed"
                }

                // 4. list[Class] & list[Class?]: ARC retain/release, self-assign, OOB drop, OOB none
                let items = [Item(1, "a"), Item(2, "b")]
                append(items, Item(3, "c"))
                items[0] = items[0]
                items[-2] = Item(22, "bb_" + str(2))
                // OOB store of a fresh unmoved ARC temp must safely drop the temp without mutating `items`
                items[88] = Item(999, "oob_" + str(999))
                if len(items) != 3 || items[0].code != 1 || items[1].code != 22 || items[1].name != "bb_2" || items[-1].code != 3 {
                    raise "list[Class] operations failed"
                }

                let opt_items: list[Item?] = [Item(5, "x"), none, Item(6, "y")]
                if opt_items[1] != none || opt_items[77] != none || opt_items[-77] != none {
                    raise "list[Class?] none or OOB soft default failed"
                }
                opt_items[-2] = Item(7, "z_" + str(7))
                opt_items[0] = none
                append(opt_items, none)
                let mid_item = opt_items[1]
                let mid_code = 0
                if mid_item != none {
                    mid_code = mid_item.code
                }
                if opt_items[0] != none || mid_code != 7 || opt_items[-1] != none || len(opt_items) != 4 {
                    raise "list[Class?] updates failed"
                }

                // 5. list[Struct]: independent boxed value copies + write-back on element field/method mutation
                let pts = [
                    LabeledVec("p_" + str(1), Vec2(1, 2)),
                    LabeledVec("p_" + str(2), Vec2(3, 4))
                ]
                let copy_p0 = pts[0]
                copy_p0.pos.x = 500
                if pts[0].pos.x != 1 {
                    raise "list[Struct] read failed value isolation"
                }
                pts[0].pos.x += 10
                pts[-1].pos.translate(5, 6)
                pts[0].tag = "updated_" + str(11)
                if pts[0].pos.x != 11 || pts[0].tag != "updated_11" || pts[1].pos.x != 8 || pts[1].pos.y != 10 {
                    raise "list[Struct] in-place write-back failed"
                }

                // 6. list[list[int]]: nested typed 2D arrays & OOB null-list soft read
                let mat: list[list[int]] = [[1, 2], [3, 4]]
                append(mat, [5, 6])
                mat[1][0] += 10
                mat[-1][-1] = 60
                if mat[1][0] != 13 || mat[2][1] != 60 || mat[99][0] != 0 {
                    raise "list[list[int]] nested indexing or OOB soft read failed"
                }

                return xs[2] + items[1].code + mid_code + pts[0].pos.sum() + pts[1].pos.sum() + mat[1][0] + mat[2][1]
            }

            let res = run_typed_array_suite()
            // 99 + 22 + 7 + (11+2) + (8+10) + 13 + 60 = 232
            if res != 232 {
                raise "expected 232, got " + str(res)
            }
        "#;

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            run_mir_via_jit(source_to_mir(src), level);
        }
    }

    #[test]
    fn milestone_2b_bulk_fill_and_boundary_cloning_isolation_between_typed_and_dynamic_lists() {
        let src = r#"
            struct Vec2 {
                x: int = 0
                y: int = 0
                fn _init(x: int, y: int) {
                    self.x = x
                    self.y = y
                }
            }

            class BoxedCounter {
                n: int = 0
                fn _init(n: int) {
                    self.n = n
                }
            }

            class Bag {
                raw: Dataset.list
                nums: list[int]
                fn _init(raw: Dataset.list, nums: list[int]) {
                    self.raw = raw
                    self.nums = nums
                }
            }

            fn accept_dynamic(xs: Dataset.list) -> Dataset.list {
                xs[0] = "mutated_in_dynamic"
                append(xs, true)
                return xs
            }

            fn accept_typed(xs: list[int]) -> int {
                xs[0] = 888
                return xs[0] + xs[1] + xs[2]
            }

            fn cast_any_to_ints(v: Extended.Any) -> list[int] {
                return (list[int])(v)
            }

            fn test_fills_and_boundaries() -> int {
                // 1. O(n) bulk [val; n]: scalars, ARC pointers, structs, n == 0, and n < 0 in try
                let zeros = [7; 5]
                let halves = [0.5; 4]
                let flags = [true; 3]
                if len(zeros) != 5 || zeros[4] != 7 || len(halves) != 4 || halves[3] != 0.5 || !flags[2] {
                    raise "scalar [val; n] bulk fill failed"
                }

                // Class reference fill shares the same reference across slots (reference semantics)
                let shared_boxes = [BoxedCounter(10); 4]
                shared_boxes[0].n = 42
                if len(shared_boxes) != 4 || shared_boxes[3].n != 42 {
                    raise "[Class; n] reference fill semantics failed"
                }

                // Value struct fill allocates independent copies per slot (value semantics)
                let grid = [Vec2(3, 4); 4]
                grid[0].x = 99
                if grid[0].x != 99 || grid[1].x != 3 || grid[3].x != 3 || grid[3].y != 4 {
                    raise "[Struct; n] value independence failed"
                }

                // Zero-length fill with fresh ARC temp must not leak or fail
                let empty_boxes = [BoxedCounter(5); 0]
                if len(empty_boxes) != 0 {
                    raise "zero-count [Class; 0] expected len 0"
                }

                // Negative fill count with fresh ARC temp inside try must clean up temp and raise
                let caught_neg = 0
                let neg_n = -3
                try {
                    let bad_fill = [BoxedCounter(77); neg_n]
                    caught_neg = len(bad_fill) + 100
                } except (str e) {
                    if e == "list repeat count cannot be negative" {
                        caught_neg = 1
                    }
                }
                if caught_neg != 1 {
                    raise "negative [Class; n] failed to raise expected error"
                }

                // 2. list[T] -> Dataset.list boundary cloning isolation
                let src_ints = [10, 20, 30]
                let dyn_clone: Dataset.list = src_ints
                dyn_clone[0] = "heterogeneous_" + str(1)
                append(dyn_clone, false)
                src_ints[1] = 200
                if len(src_ints) != 3 || src_ints[0] != 10 || src_ints[1] != 200 || (int)(dyn_clone[1]) != 20 || len(dyn_clone) != 4 {
                    raise "list[int] -> Dataset.list let-coercion failed isolation"
                }

                // Passing list[int] to fn(Dataset.list) clones at call boundary without mutating caller's list[int]
                let after_dyn_fn = accept_dynamic(src_ints)
                if src_ints[0] != 10 || len(src_ints) != 3 || len(after_dyn_fn) != 4 {
                    raise "fn(Dataset.list) call-arg coercion failed isolation"
                }

                // 3. Dataset.list -> list[T] & any -> list[T] narrowing clone isolation + numeric int->float promotion
                let raw_nums: Dataset.list = [4, 5, 6]
                let typed_copy = (list[int])(raw_nums)
                typed_copy[0] = 400
                raw_nums[2] = "diverged"
                if (int)(raw_nums[0]) != 4 || typed_copy[0] != 400 || typed_copy[2] != 6 {
                    raise "Dataset.list -> list[int] narrowing failed isolation"
                }

                let raw_for_fn: Dataset.list = [1, 2, 3]
                let fn_sum = accept_typed((list[int])(raw_for_fn))
                if fn_sum != 893 || (int)(raw_for_fn[0]) != 1 {
                    raise "narrowed call arg isolation failed"
                }

                let mixed_nums: Dataset.list = [1, 2.5, 3]
                let flt_copy = (list[float])(mixed_nums)
                if flt_copy[0] != 1.0 || flt_copy[1] != 2.5 || flt_copy[2] != 3.0 {
                    raise "Dataset.list -> list[float] int promotion failed"
                }

                let any_carrier: Extended.Any = [7, 8, 9]
                let from_any = cast_any_to_ints(any_carrier)
                from_any[0] = 70
                let from_any_again = cast_any_to_ints(any_carrier)
                if from_any[0] != 70 || from_any_again[0] != 7 {
                    raise "any -> list[int] cast failed clone isolation"
                }

                // Field boundary coercion on class constructor
                let bag = Bag(src_ints, (list[int])([11, 22]))
                append(bag.raw, "extra")
                if len(src_ints) != 3 || len(bag.raw) != 4 || bag.nums[1] != 22 {
                    raise "class field Dataset.list coercion failed isolation"
                }

                // 4. Runtime type error on incompatible narrowing casts inside try
                let caught_casts = 0
                try {
                    let bad_dyn: Dataset.list = [1, "not_an_int", 3]
                    let nope = (list[int])(bad_dyn)
                    caught_casts += len(nope) + 100
                } except (str err1) {
                    caught_casts += 1
                }
                try {
                    let non_list_any: Extended.Any = 12345
                    let nope2 = cast_any_to_ints(non_list_any)
                    caught_casts += len(nope2) + 100
                } except (str err2) {
                    caught_casts += 10
                }
                if caught_casts != 11 {
                    raise "incompatible list narrowing casts failed to raise inside try: " + str(caught_casts)
                }

                return shared_boxes[3].n + grid[0].x + src_ints[1] + typed_copy[0] + from_any[0] + bag.nums[1] + caught_casts
            }

            let total = test_fills_and_boundaries()
            // 42 + 99 + 200 + 400 + 70 + 22 + 11 = 844
            if total != 844 {
                raise "expected 844, got " + str(total)
            }
        "#;

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            run_mir_via_jit(source_to_mir(src), level);
        }
    }

    #[test]
    fn milestone_2b_loop_typed_list_arc_conservation_across_literals_fills_stores_and_clones() {
        // Note: uses heap-allocated `str(n)` (no immortal string literals inside
        // `run_milestone_2b_arc_conservation`) so every allocation starts at `ref_count = 1`
        // with 0 initial retains, enabling exact `deallocs == allocs` and
        // `releases == retains + deallocs` verification across O0, O1, and O2.
        let src = r#"
            struct TagVec {
                x: int
                label: str
                fn _init(x: int, label: str) {
                    self.x = x
                    self.label = label
                }
            }

            class Node {
                val: int
                label: str
                fn _init(val: int, label: str) {
                    self.val = val
                    self.label = label
                }
            }

            fn run_milestone_2b_arc_conservation() -> int {
                let acc = 0
                for i in 0..40 {
                    let ints = [i, i + 1, i + 2]
                    let filled_ints = [i + 3; 4]
                    let nodes = [Node(i, str(1000 + i)), Node(i + 1, str(2000 + i))]
                    nodes[0] = Node(i + 2, str(3000 + i))
                    nodes[99] = Node(i + 9, str(4000 + i))
                    append(nodes, Node(i + 3, str(5000 + i)))

                    let filled_nodes = [Node(i, str(6000 + i)); 3]
                    let zero_strs = [str(7000 + i); 0]
                    let vecs = [TagVec(i, str(8000 + i)); 2]
                    vecs[0].x += 5

                    let dyn_ints: Dataset.list = ints
                    let roundtrip: list[int] = (list[int])(dyn_ints)

                    acc += roundtrip[0] + filled_ints[3] + nodes[0].val + len(filled_nodes[2].label) + len(zero_strs) + vecs[0].x + len(vecs[1].label)
                }
                return acc
            }

            let out = run_milestone_2b_arc_conservation()
            // Per iteration i:
            // roundtrip[0]=i, filled_ints[3]=i+3, nodes[0].val=i+2, len("60.."(4))=4,
            // len(zero_strs)=0, vecs[0].x=i+5, len("80.."(4))=4
            // => 4*i + 18; sum_{i=0..39}(4*i + 18) = 4*(39*40/2) + 40*18 = 3120 + 720 = 3840
            if out != 3840 {
                raise str(out)
            }
        "#;

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let mut mir = source_to_mir(src);
            optimize_module(&mut mir, OptimizeOptions::new(level))
                .unwrap_or_else(|e| panic!("optimize_module ({}) failed: {}", level.as_str(), e));
            for func in &mir.functions {
                let mid = crate::mir::mid::MidFunction::from_mir(func).unwrap_or_else(|e| {
                    panic!(
                        "MidFunction::from_mir ({}) failed on {}: {}",
                        level.as_str(),
                        func.name,
                        e
                    )
                });
                let low = crate::mir::low::LowFunction::from_mid(&mid).unwrap_or_else(|e| {
                    panic!(
                        "LowFunction::from_mid ({}) failed on {}: {}",
                        level.as_str(),
                        func.name,
                        e
                    )
                });
                low.verify().unwrap_or_else(|e| {
                    panic!(
                        "LowFunction::verify ({}) failed on {}: {}",
                        level.as_str(),
                        func.name,
                        e
                    )
                });
            }

            let mut measured = None;
            for _attempt in 0..3 {
                let mut jit = crate::codegen::JitCompiler::new().expect("JitCompiler::new failed");
                let _guard = crate::runtime::runtime_counter_test_lock();
                crate::runtime::runtime_counters_set_enabled(true);
                let before = crate::runtime::runtime_counters_snapshot();
                let res = jit.compile_and_run(&mir);
                let after = crate::runtime::runtime_counters_snapshot();
                crate::runtime::runtime_counters_set_enabled(false);
                drop(_guard);
                res.unwrap_or_else(|e| {
                    panic!(
                        "JIT execution ({}) failed with runtime error: {}",
                        level.as_str(),
                        e
                    )
                });
                if after.arc_retain_calls >= before.arc_retain_calls
                    && after.arc_release_calls >= before.arc_release_calls
                    && after.arc_deallocations >= before.arc_deallocations
                    && after.allocation_count >= before.allocation_count
                {
                    measured = Some((
                        after.allocation_count - before.allocation_count,
                        after.arc_deallocations - before.arc_deallocations,
                        after.arc_retain_calls - before.arc_retain_calls,
                        after.arc_release_calls - before.arc_release_calls,
                    ));
                    break;
                }
            }

            let (allocs_delta, deallocs_delta, retains_delta, releases_delta) =
                measured.expect("failed to capture monotonic RuntimeCounters delta");
            assert!(
                allocs_delta >= 40,
                "expected loop heap allocations at {}, got {}",
                level.as_str(),
                allocs_delta
            );
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "Milestone 2B leaked or double-deallocated heap objects at {} (allocs={}, deallocs={}, retains={}, releases={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta,
                retains_delta,
                releases_delta
            );
            // Note: Cranelift JIT inlines `[ptr + 0] += 1` retains for `TAG_OBJECT`/`TAG_LIST`
            // in `TypedListLoadPtr`/`ObjLoadPtr` fast paths without incrementing the C
            // `ARC_RETAIN_CALLS` counter, whereas releases go through `talqor_arc_release`.
            assert!(
                releases_delta >= retains_delta + deallocs_delta,
                "Milestone 2B ARC conservation failed at {} (allocs={}, deallocs={}, retains={}, releases={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta,
                retains_delta,
                releases_delta
            );
        }
    }

    #[test]
    fn milestone_2b_conformance_review_regressions() {
        // Uses heap-allocated `str(n)` (no immortal string literals) so every heap
        // allocation starts at `ref_count = 1`, enabling exact `deallocs == allocs`
        // verification across O0, O1, and O2 for all review reproductions.
        let src = r#"
            class Node {
                val: int
                label: str
                fn _init(val: int, label: str) {
                    self.val = val
                    self.label = label
                }
            }

            class Small {
                a: int
                fn _init(a: int) {
                    self.a = a
                }
            }

            class Large {
                a: int
                b: int
                c: int
                label: str
                fn _init(a: int, b: int, c: int, label: str) {
                    self.a = a
                    self.b = b
                    self.c = c
                    self.label = label
                }
            }

            class AnyHolder {
                slot: Extended.Any
                fn _init(slot: Extended.Any) {
                    self.slot = slot
                }
            }

            fn boom_double_free() -> int {
                let sum = 0
                for outer in 0..4 {
                    for x in [10, 20, 30] {
                        sum += x
                    }
                    for n in [Node(outer + 1, str(100 + outer)), Node(outer + 2, str(200 + outer))] {
                        sum += n.val
                    }
                    try {
                        for n2 in [Node(5, str(300 + outer)), Node(6, str(400 + outer))] {
                            sum += n2.val
                            raise str(999)
                        }
                    } except (str e) {
                        sum += 1
                    }
                }
                return sum
            }

            fn erase_via_param_and_mutate(a: Extended.Any) -> int {
                append(a, str(500))
                let as_dyn = (Dataset.list)(a)
                return len(as_dyn)
            }

            fn erase_via_return(xs: list[int]) -> Extended.Any {
                return xs
            }

            fn check_any_and_container_isolation() -> int {
                let xs: list[int] = [10, 20]
                let erased_any: Extended.Any = xs
                append(erased_any, str(400))
                if len(xs) != 2 || xs[0] != 10 || xs[1] != 20 || len(erased_any) != 3 {
                    raise str(1001)
                }

                let plen = erase_via_param_and_mutate(xs)
                if plen != 3 || len(xs) != 2 || xs[0] != 10 || xs[1] != 20 {
                    raise str(1002)
                }

                let ret_any: Extended.Any = erase_via_return(xs)
                append(ret_any, str(501))
                if len(xs) != 2 || len(ret_any) != 3 {
                    raise str(1003)
                }

                let cast_any: Extended.Any = (Extended.Any)(xs)
                append(cast_any, str(502))
                if len(xs) != 2 || len(cast_any) != 3 {
                    raise str(1004)
                }

                let holder = AnyHolder(xs)
                append(holder.slot, str(503))
                holder.slot = xs
                append(holder.slot, str(504))
                let holder_dyn = (Dataset.list)(holder.slot)
                if len(xs) != 2 || len(holder_dyn) != 3 {
                    raise str(1005)
                }

                let dyn_outer: Dataset.list = [xs, 99]
                append(dyn_outer[0], str(601))
                let dyn_filled: Dataset.list = [xs; 2]
                append(dyn_filled[0], str(604))
                dyn_outer[1] = xs
                append(dyn_outer[1], str(605))

                let tup = (xs, 1)
                append(tup[0], str(602))

                let dct = {str(1): xs}
                append(dct[str(1)], str(603))
                dct[str(2)] = xs
                append(dct[str(2)], str(606))

                if len(xs) != 2 || xs[0] != 10 || xs[1] != 20 {
                    raise str(1006)
                }
                return xs[0] + xs[1] + plen
            }

            fn invoke_erased_cb(cb: Extended.Function, xs: list[int]) -> int {
                return cb(xs)
            }

            fn invoke_erased_cb_any(cb: Extended.Function, arg: Extended.Any) -> int {
                return cb(arg)
            }

            fn check_closure_isolation_and_defense() -> int {
                let xs: list[int] = [11, 22]

                let raw_mut_cb: Extended.Function = fn (raw: Dataset.list) -> int {
                    raw[0] = str(700)
                    append(raw, str(701))
                    return len(raw)
                }
                let r1 = invoke_erased_cb(raw_mut_cb, xs)
                if r1 != 3 || len(xs) != 2 || xs[0] != 11 || xs[1] != 22 {
                    raise str(2001)
                }

                let typed_mut_cb: Extended.Function = fn (ys: list[int]) -> int {
                    ys[0] = 999
                    append(ys, 33)
                    return ys[0] + len(ys)
                }
                let r2 = invoke_erased_cb(typed_mut_cb, xs)
                if r2 != 1002 || len(xs) != 2 || xs[0] != 11 || xs[1] != 22 {
                    raise str(2002)
                }

                let f = fn (ys: list[int]) -> int {
                    return ys[0] + ys[1]
                }
                if false {
                    f = fn (raw: Dataset.list) -> int {
                        raw[0] = str(800)
                        return 0
                    }
                }
                let r3 = f(xs)
                if r3 != 33 || len(xs) != 2 || xs[0] != 11 || xs[1] != 22 {
                    raise str(2003)
                }

                let g = fn (ys: list[int]) -> int {
                    return ys[0]
                }
                let take_alt = 1
                if take_alt == 1 {
                    g = fn (raw: Dataset.list) -> int {
                        raw[0] = str(801)
                        append(raw, str(802))
                        return len(raw)
                    }
                }
                let r4 = g(xs)
                if r4 != 3 || len(xs) != 2 || xs[0] != 11 || xs[1] != 22 {
                    raise str(2004)
                }

                let node_cb: Extended.Function = fn (ns: list[Node]) -> int {
                    return len(ns)
                }
                let caught_cb_bad = 0
                try {
                    let _ = invoke_erased_cb_any(node_cb, 1094795585)
                    caught_cb_bad = 100
                } except (str e1) {
                    caught_cb_bad += 1
                }
                try {
                    let _ = invoke_erased_cb_any(node_cb, 0)
                    caught_cb_bad = 200
                } except (str e2) {
                    caught_cb_bad += 10
                }
                if caught_cb_bad != 11 {
                    raise str(2005)
                }

                return r1 + r2 + r3 + r4 + caught_cb_bad
            }

            fn narrow(x: Extended.Any) -> list[int] {
                return (list[int])(x)
            }

            fn cast_cb_to_typed(cb: Extended.Function) -> list[int] {
                return (list[int])(cb())
            }

            fn cast_cb_to_dyn(cb: Extended.Function) -> Dataset.list {
                return (Dataset.list)(cb())
            }

            fn check_narrow_and_nested_and_cb_return() -> int {
                let caught = 0
                try {
                    let nope1 = narrow(1094795585)
                    caught = len(nope1) + 999
                } except (str e1) {
                    caught += 1
                }
                try {
                    let nope2 = narrow(0)
                    caught = len(nope2) + 999
                } except (str e2) {
                    caught += 10
                }

                let ok_any: Extended.Any = [42, 43]
                let ok_ints = narrow(ok_any)
                if len(ok_ints) != 2 || ok_ints[0] != 42 || ok_ints[1] != 43 {
                    raise str(3001)
                }

                let bad_cls_dyn: Dataset.list = [Small(7)]
                try {
                    let fake_large = (list[Large])(bad_cls_dyn)
                    caught = len(fake_large[0].label) + 999
                } except (str e3) {
                    caught += 100
                }

                let null_cls_dyn: Dataset.list = [none]
                try {
                    let bad_non_null = (list[Large])(null_cls_dyn)
                    caught = len(bad_non_null) + 999
                } except (str e4) {
                    caught += 1000
                }
                let ok_opt_large = (list[Large?])(null_cls_dyn)
                if len(ok_opt_large) != 1 || ok_opt_large[0] != none {
                    raise str(3002)
                }

                let raw_row0: Dataset.list = [Node(10, str(910)), Node(20, str(920))]
                let raw_2d: Dataset.list = [raw_row0, [Node(30, str(930))]]
                let typed_2d: list[list[Node]] = (list[list[Node]])(raw_2d)
                raw_row0[0] = str(999)
                if typed_2d[0][0].val != 10 || typed_2d[0][1].val != 20 || typed_2d[1][0].val != 30 {
                    raise str(3003)
                }

                let bad_row: Dataset.list = [Small(1)]
                let bad_2d: Dataset.list = [[Node(1, str(901))], bad_row]
                try {
                    let nope_2d = (list[list[Node]])(bad_2d)
                    caught = len(nope_2d) + 999
                } except (str e5) {
                    caught += 10000
                }

                let mk_ints: Extended.Function = () => [100, 200, 300]
                let cb_typed = cast_cb_to_typed(mk_ints)
                let cb_dyn = cast_cb_to_dyn(mk_ints)
                if len(cb_typed) != 3 || cb_typed[1] != 200 || len(cb_dyn) != 3 || (int)(cb_dyn[2]) != 300 {
                    raise str(3004)
                }

                let mk_bad: Extended.Function = () => 1094795585
                try {
                    let nope_cb = cast_cb_to_typed(mk_bad)
                    caught = len(nope_cb) + 999
                } except (str e6) {
                    caught += 100000
                }

                if caught != 111111 {
                    raise str(caught)
                }
                return ok_ints[0] + typed_2d[0][1].val + cb_typed[1] + (int)(cb_dyn[2]) + caught
            }

            fn sum_var(...args: list[int]) -> int {
                let total = 0
                for v in args {
                    total += v
                }
                return total + len(args)
            }

            fn raise_count() -> int {
                raise str(777)
                return 3
            }

            fn check_variadic_and_fill_throw() -> int {
                let v0 = sum_var()
                let v1 = sum_var(5)
                let v3 = sum_var(10, 20, 30)
                if v0 != 0 || v1 != 6 || v3 != 63 {
                    raise str(4001)
                }

                let caught_fill = 0
                try {
                    let doomed = [Node(1, str(701)); raise_count()]
                    caught_fill = len(doomed) + 100
                } except (str e) {
                    if e == str(777) {
                        caught_fill = 1
                    }
                }
                if caught_fill != 1 {
                    raise str(4002)
                }
                return v0 + v1 + v3 + caught_fill
            }

            fn run_conformance_regressions() -> int {
                let s1 = boom_double_free()
                let s2 = check_any_and_container_isolation()
                let s3 = check_closure_isolation_and_defense()
                let s4 = check_narrow_and_nested_and_cb_return()
                let s5 = check_variadic_and_fill_throw()
                return s1 + s2 + s3 + s4 + s5
            }

            let out = run_conformance_regressions()
            if out != 113116 {
                raise str(out)
            }
        "#;

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let mut mir = source_to_mir(src);
            optimize_module(&mut mir, OptimizeOptions::new(level))
                .unwrap_or_else(|e| panic!("optimize_module ({}) failed: {}", level.as_str(), e));
            for func in &mir.functions {
                let mid = crate::mir::mid::MidFunction::from_mir(func).unwrap_or_else(|e| {
                    panic!(
                        "MidFunction::from_mir ({}) failed on {}: {}",
                        level.as_str(),
                        func.name,
                        e
                    )
                });
                let low = crate::mir::low::LowFunction::from_mid(&mid).unwrap_or_else(|e| {
                    panic!(
                        "LowFunction::from_mid ({}) failed on {}: {}",
                        level.as_str(),
                        func.name,
                        e
                    )
                });
                low.verify().unwrap_or_else(|e| {
                    panic!(
                        "LowFunction::verify ({}) failed on {}: {}",
                        level.as_str(),
                        func.name,
                        e
                    )
                });
            }

            let mut measured = None;
            for _attempt in 0..3 {
                let mut jit = crate::codegen::JitCompiler::new().expect("JitCompiler::new failed");
                let _guard = crate::runtime::runtime_counter_test_lock();
                crate::runtime::runtime_counters_set_enabled(true);
                let before = crate::runtime::runtime_counters_snapshot();
                let res = jit.compile_and_run(&mir);
                let after = crate::runtime::runtime_counters_snapshot();
                crate::runtime::runtime_counters_set_enabled(false);
                drop(_guard);
                res.unwrap_or_else(|e| {
                    panic!(
                        "JIT execution ({}) failed with runtime error: {}",
                        level.as_str(),
                        e
                    )
                });
                if after.arc_retain_calls >= before.arc_retain_calls
                    && after.arc_release_calls >= before.arc_release_calls
                    && after.arc_deallocations >= before.arc_deallocations
                    && after.allocation_count >= before.allocation_count
                {
                    measured = Some((
                        after.allocation_count - before.allocation_count,
                        after.arc_deallocations - before.arc_deallocations,
                        after.arc_retain_calls - before.arc_retain_calls,
                        after.arc_release_calls - before.arc_release_calls,
                    ));
                    break;
                }
            }

            let (allocs_delta, deallocs_delta, retains_delta, releases_delta) =
                measured.expect("failed to capture monotonic RuntimeCounters delta");
            assert!(
                allocs_delta >= 20,
                "expected heap allocations during conformance regression suite at {}, got {}",
                level.as_str(),
                allocs_delta
            );
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "Milestone 2B conformance regressions leaked or double-deallocated heap objects at {} (allocs={}, deallocs={}, retains={}, releases={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta,
                retains_delta,
                releases_delta
            );
            assert!(
                releases_delta >= retains_delta + deallocs_delta,
                "Milestone 2B conformance regressions ARC conservation failed at {} (allocs={}, deallocs={}, retains={}, releases={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta,
                retains_delta,
                releases_delta
            );
        }
    }

    fn collect_module_const_keys(mir: &MirModule) -> Vec<i64> {
        let mut keys = Vec::new();
        for func in &mir.functions {
            for block in &func.blocks {
                for stmt in &block.stmts {
                    if let MirStmt::Assign(
                        _,
                        MirRValue::RuntimeCall {
                            func: rfn, args, ..
                        },
                    ) = stmt
                    {
                        if matches!(
                            rfn.as_str(),
                            "talqor_module_const_set"
                                | "talqor_module_const_get"
                                | "talqor_module_const_get_tag"
                        ) {
                            if let Some(MirOperand::ConstInt(k)) = args.first() {
                                if !keys.contains(k) {
                                    keys.push(*k);
                                }
                            }
                        }
                    }
                }
            }
        }
        keys
    }

    fn verify_and_measure_jit_with_module_consts(
        mut mir: MirModule,
        level: OptLevel,
        extra_const_keys: &[i64],
    ) -> (u64, u64, u64, u64) {
        let mut const_keys = collect_module_const_keys(&mir);
        for &k in extra_const_keys {
            if !const_keys.contains(&k) {
                const_keys.push(k);
            }
        }
        optimize_module(&mut mir, OptimizeOptions::new(level))
            .unwrap_or_else(|e| panic!("optimize_module ({}) failed: {}", level.as_str(), e));
        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func).unwrap_or_else(|e| {
                panic!(
                    "MidFunction::from_mir ({}) failed on {}: {}",
                    level.as_str(),
                    func.name,
                    e
                )
            });
            let low = crate::mir::low::LowFunction::from_mid(&mid).unwrap_or_else(|e| {
                panic!(
                    "LowFunction::from_mid ({}) failed on {}: {}",
                    level.as_str(),
                    func.name,
                    e
                )
            });
            low.verify().unwrap_or_else(|e| {
                panic!(
                    "LowFunction::verify ({}) failed on {}: {}",
                    level.as_str(),
                    func.name,
                    e
                )
            });
        }

        let mut measured = None;
        for _attempt in 0..3 {
            let mut jit = crate::codegen::JitCompiler::new().expect("JitCompiler::new failed");
            let _guard = crate::runtime::runtime_counter_test_lock();
            crate::runtime::talqor_clear_exception();
            if !const_keys.is_empty() {
                crate::runtime::clear_module_consts_for_test(&const_keys);
            }
            crate::runtime::runtime_counters_set_enabled(true);
            let before = crate::runtime::runtime_counters_snapshot();
            let res = jit.compile_and_run(&mir);
            let had_exc = crate::runtime::talqor_has_exception() != 0;
            let exc_msg = if had_exc {
                let exc_ptr = crate::runtime::talqor_get_exception();
                let msg = if exc_ptr == 0 {
                    "<null exception>".to_string()
                } else {
                    unsafe { (&*(exc_ptr as *const crate::runtime::TalqorString)).value.clone() }
                };
                crate::runtime::talqor_arc_release(crate::runtime::TAG_STRING, exc_ptr);
                crate::runtime::talqor_clear_exception();
                Some(msg)
            } else {
                None
            };
            if !const_keys.is_empty() {
                crate::runtime::clear_module_consts_for_test(&const_keys);
            }
            let after = crate::runtime::runtime_counters_snapshot();
            crate::runtime::runtime_counters_set_enabled(false);
            drop(_guard);

            res.unwrap_or_else(|e| {
                panic!(
                    "JIT execution ({}) failed with runtime error: {}",
                    level.as_str(),
                    e
                )
            });
            if let Some(msg) = exc_msg {
                panic!(
                    "JIT execution ({}) raised exception: {}",
                    level.as_str(),
                    msg
                );
            }
            if after.arc_retain_calls >= before.arc_retain_calls
                && after.arc_release_calls >= before.arc_release_calls
                && after.arc_deallocations >= before.arc_deallocations
                && after.allocation_count >= before.allocation_count
            {
                measured = Some((
                    after.allocation_count - before.allocation_count,
                    after.arc_deallocations - before.arc_deallocations,
                    after.arc_retain_calls - before.arc_retain_calls,
                    after.arc_release_calls - before.arc_release_calls,
                ));
                break;
            }
        }
        measured.expect("failed to capture monotonic RuntimeCounters delta")
    }

    #[test]
    fn milestone_2c_tier1_compile_time_folded_module_consts_emit_zero_const_get_calls() {
        let src = r#"
            enum Mode { Fast = 3, Exact = 7 }

            const PI = 3.141592653589793
            const DAYS_PER_YEAR = 365.24
            const SOLAR_MASS = 4.0 * PI * PI
            const SCALE_FACTOR: int = (10 + 5) * 2
            const BANNER: str = "orbital"
            const ENABLED: bool = true
            const ACTIVE_MODE = Mode.Exact

            class Planet {
                mass_ratio: float = 0.0
                fn _init(mass_ratio: float) {
                    self.mass_ratio = mass_ratio
                }
                fn scaled_mass() -> float {
                    return self.mass_ratio * SOLAR_MASS + DAYS_PER_YEAR
                }
            }

            fn compute_header(bonus: int) -> int {
                if !ENABLED || BANNER != "orbital" {
                    raise "tier1 bool/str const mismatch"
                }
                return SCALE_FACTOR + ACTIVE_MODE + bonus + len(BANNER)
            }

            fn check_tier1() -> int {
                let p = Planet(0.5)
                let m = p.scaled_mass()
                let expected_m = 0.5 * 4.0 * 3.141592653589793 * 3.141592653589793 + 365.24
                let diff = m - expected_m
                if diff < -0.000000001 || diff > 0.000000001 {
                    raise "tier1 float const fold mismatch"
                }
                let clos = fn (k: int) -> int {
                    if ENABLED {
                        return k * SCALE_FACTOR + ACTIVE_MODE
                    }
                    return 0
                }
                return compute_header(3) + clos(2)
            }

            let ans = check_tier1()
            if ans != 114 {
                raise "expected 114, got " + str(ans)
            }
        "#;

        let base_mir = source_to_mir(src);
        for func in &base_mir.functions {
            let calls = collect_runtime_calls(func);
            assert!(
                !calls.contains(&"talqor_module_const_get")
                    && !calls.contains(&"talqor_module_const_get_tag")
                    && !calls.contains(&"talqor_module_const_set"),
                "Tier-1 compile-time constants must fold without runtime module-const calls in `{}`: {:?}",
                func.name,
                calls
            );
        }

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            run_mir_via_jit(source_to_mir(src), level);
        }
    }

    #[test]
    fn milestone_2c_tier2_module_consts_list_struct_class_isolation_and_exact_arc_conservation() {
        // Uses heap-allocated `str(code)` for error assertions (no string literals) so
        // `ImmortalStringLit` pooling at O1/O2 does not skew `deallocs == allocs`.
        let src = r#"
            struct Vec2 {
                x: float = 0.0
                y: float = 0.0
                fn sum() -> float {
                    return self.x + self.y
                }
            }

            class Node {
                val: int = 0
                fn _init(val: int) {
                    self.val = val
                }
                fn matches_sentinel() -> bool {
                    return self == SENTINEL
                }
                fn add_sentinel_and_prime(idx: int) -> int {
                    return self.val + SENTINEL.val + PRIMES[idx]
                }
            }

            const PRIMES: list[int] = [2, 3, 5, 7]
            const ORIGIN = Vec2 { x: 1.5, y: -2.5 }
            const SENTINEL = Node(99)

            fn copy_and_mutate_origin() -> int {
                let p = ORIGIN
                p.x = 100.0
                p.y = 200.0
                if ORIGIN.x != 1.5 || ORIGIN.y != -2.5 {
                    raise str(2001)
                }
                if p.x != 100.0 || p.y != 200.0 || ORIGIN.sum() != -1.0 {
                    raise str(2002)
                }
                return int(p.x) + int(ORIGIN.x * 2.0)
            }

            fn read_across_fn_method_and_closure() -> int {
                let c1 = copy_and_mutate_origin()
                let other = Node(1)
                if other.matches_sentinel() || !SENTINEL.matches_sentinel() {
                    raise str(2003)
                }
                let m_sum = other.add_sentinel_and_prime(2)
                let clos = fn (i: int) -> int {
                    let local_o = ORIGIN
                    local_o.x = 50.0
                    return PRIMES[i] + SENTINEL.val + int(ORIGIN.x * 2.0) + int(local_o.x)
                }
                let k0 = clos(0)
                let k3 = clos(3)
                if len(PRIMES) != 4 || ORIGIN.x != 1.5 || ORIGIN.y != -2.5 {
                    raise str(2004)
                }
                return c1 + m_sum + k0 + k3
            }

            let total = read_across_fn_method_and_closure()
            if total != 521 {
                raise str(total)
            }
        "#;

        let base_mir = source_to_mir(src);
        let const_keys = collect_module_const_keys(&base_mir);
        assert_eq!(
            const_keys.len(),
            3,
            "expected 3 Tier-2 module const slot keys (PRIMES, ORIGIN, SENTINEL), got {:?}",
            const_keys
        );

        let main_calls = collect_runtime_calls(main_function(&base_mir));
        assert_eq!(
            main_calls
                .iter()
                .filter(|&&c| c == "talqor_module_const_set")
                .count(),
            3,
            "__talqor_main must initialize all 3 Tier-2 module consts once: {:?}",
            main_calls
        );

        let method_fn = base_mir
            .functions
            .iter()
            .find(|f| f.name == "Node_add_sentinel_and_prime")
            .expect("missing Node_add_sentinel_and_prime");
        let method_calls = collect_runtime_calls(method_fn);
        assert!(
            method_calls.contains(&"talqor_module_const_get")
                && method_calls.contains(&"talqor_intrinsic_typed_list_load_i64"),
            "PRIMES must preserve typed list[int] representation across ModuleConstGet: {:?}",
            method_calls
        );

        let copy_fn = base_mir
            .functions
            .iter()
            .find(|f| f.name == "copy_and_mutate_origin")
            .expect("missing copy_and_mutate_origin");
        let copy_calls = collect_runtime_calls(copy_fn);
        assert!(
            copy_calls.contains(&"talqor_module_const_get")
                && copy_calls.contains(&"talqor_intrinsic_struct_unbox"),
            "reading value-struct const ORIGIN must unbox into an independent stack copy: {:?}",
            copy_calls
        );

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let (allocs_delta, deallocs_delta, retains_delta, releases_delta) =
                verify_and_measure_jit_with_module_consts(source_to_mir(src), level, &const_keys);
            assert!(
                allocs_delta >= 4,
                "expected heap allocations for PRIMES, boxed ORIGIN, SENTINEL, and closure at {}, got {}",
                level.as_str(),
                allocs_delta
            );
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "Tier-2 module consts leaked or double-freed heap objects at {} (allocs={}, deallocs={}, retains={}, releases={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta,
                retains_delta,
                releases_delta
            );
        }
    }

    #[test]
    fn milestone_2c_direct_hir_module_const_all_types_roundtrip_and_arc_conservation() {
        let (empty_prog, _) = crate::parser::parse("");
        let mut hir = crate::hir::HirLowering::new_with_module_context(None)
            .lower(&empty_prog)
            .expect("empty HIR should lower");

        let k_int: i64 = 0x2C01_0001;
        let k_flt: i64 = 0x2C01_0002;
        let k_bool: i64 = 0x2C01_0003;
        let k_opt_i_zero: i64 = 0x2C01_0004;
        let k_opt_i_none: i64 = 0x2C01_0005;
        let k_obj: i64 = 0x2C01_0006;
        let k_any_obj: i64 = 0x2C01_0007;
        let k_str: i64 = 0x2C01_0008;
        let all_keys = [
            k_int,
            k_flt,
            k_bool,
            k_opt_i_zero,
            k_opt_i_none,
            k_obj,
            k_any_obj,
            k_str,
        ];

        let opt_int_ty = TyKind::nullable(TyKind::Int64);
        let node_ty = TyKind::Class("Node".to_string());

        hir.classes = vec![HirClass {
            name: "Node".to_string(),
            class_id: 1,
            is_structure: false,
            super_class: None,
            vtable_slots: vec![],
            fields: vec![HirField {
                name: "val".to_string(),
                ty: TyKind::Int64,
                index: 0,
                default: Some(HirExpr::IntLit(0)),
                is_private: false,
                is_const: false,
                is_weak: false,
            }],
            methods: vec![],
            static_methods: vec![],
            init_method: None,
            private_methods: vec![],
        }];

        hir.functions = vec![HirFunction {
            name: "verify_all_const_kinds".to_string(),
            params: vec![],
            return_ty: TyKind::Int64,
            is_closure_body: false,
            captures: vec![],
            weak_captures: HashSet::new(),
            is_async: false,
            body: vec![
                // if !CONST_BOOL { raise str(901) }
                HirStmt::If {
                    cond: HirExpr::Unary {
                        op: UnaryOp::Not,
                        operand: Box::new(HirExpr::ModuleConstGet {
                            slot_key: k_bool,
                            ty: TyKind::Bool,
                        }),
                        ty: TyKind::Bool,
                    },
                    then_body: vec![HirStmt::Raise {
                        expr: HirExpr::StrCall {
                            arg: Box::new(HirExpr::IntLit(901)),
                            arg_ty: TyKind::Int64,
                        },
                    }],
                    elif_branches: vec![],
                    else_body: vec![],
                },
                // if CONST_OPT_ZERO == none || CONST_OPT_NONE != none { raise str(902) }
                HirStmt::If {
                    cond: HirExpr::Binary {
                        op: BinaryOp::Or,
                        left: Box::new(HirExpr::Binary {
                            op: BinaryOp::Eq,
                            left: Box::new(HirExpr::ModuleConstGet {
                                slot_key: k_opt_i_zero,
                                ty: opt_int_ty.clone(),
                            }),
                            right: Box::new(HirExpr::NoneLit),
                            ty: TyKind::Bool,
                        }),
                        right: Box::new(HirExpr::Binary {
                            op: BinaryOp::Ne,
                            left: Box::new(HirExpr::ModuleConstGet {
                                slot_key: k_opt_i_none,
                                ty: opt_int_ty.clone(),
                            }),
                            right: Box::new(HirExpr::NoneLit),
                            ty: TyKind::Bool,
                        }),
                        ty: TyKind::Bool,
                    },
                    then_body: vec![HirStmt::Raise {
                        expr: HirExpr::StrCall {
                            arg: Box::new(HirExpr::IntLit(902)),
                            arg_ty: TyKind::Int64,
                        },
                    }],
                    elif_branches: vec![],
                    else_body: vec![],
                },
                // if CONST_ANY_OBJ != CONST_OBJ || len(CONST_STR) != 3 { raise str(903) }
                HirStmt::If {
                    cond: HirExpr::Binary {
                        op: BinaryOp::Or,
                        left: Box::new(HirExpr::Binary {
                            op: BinaryOp::Ne,
                            left: Box::new(HirExpr::ModuleConstGet {
                                slot_key: k_any_obj,
                                ty: TyKind::Any,
                            }),
                            right: Box::new(HirExpr::ModuleConstGet {
                                slot_key: k_obj,
                                ty: node_ty.clone(),
                            }),
                            ty: TyKind::Bool,
                        }),
                        right: Box::new(HirExpr::Binary {
                            op: BinaryOp::Ne,
                            left: Box::new(HirExpr::LenCall {
                                arg: Box::new(HirExpr::ModuleConstGet {
                                    slot_key: k_str,
                                    ty: TyKind::String,
                                }),
                                arg_ty: TyKind::String,
                            }),
                            right: Box::new(HirExpr::IntLit(3)),
                            ty: TyKind::Bool,
                        }),
                        ty: TyKind::Bool,
                    },
                    then_body: vec![HirStmt::Raise {
                        expr: HirExpr::StrCall {
                            arg: Box::new(HirExpr::IntLit(903)),
                            arg_ty: TyKind::Int64,
                        },
                    }],
                    elif_branches: vec![],
                    else_body: vec![],
                },
                // return CONST_INT + int(CONST_FLT * 4.0) + len(CONST_STR)
                // = 42 + int(13.0) + 3 = 58
                HirStmt::Return(Some(HirExpr::Binary {
                    op: BinaryOp::Add,
                    left: Box::new(HirExpr::Binary {
                        op: BinaryOp::Add,
                        left: Box::new(HirExpr::ModuleConstGet {
                            slot_key: k_int,
                            ty: TyKind::Int64,
                        }),
                        right: Box::new(HirExpr::IntCastCall {
                            arg: Box::new(HirExpr::Binary {
                                op: BinaryOp::Mul,
                                left: Box::new(HirExpr::ModuleConstGet {
                                    slot_key: k_flt,
                                    ty: TyKind::Float64,
                                }),
                                right: Box::new(HirExpr::FloatLit(4.0)),
                                ty: TyKind::Float64,
                            }),
                            arg_ty: TyKind::Float64,
                        }),
                        ty: TyKind::Int64,
                    }),
                    right: Box::new(HirExpr::LenCall {
                        arg: Box::new(HirExpr::ModuleConstGet {
                            slot_key: k_str,
                            ty: TyKind::String,
                        }),
                        arg_ty: TyKind::String,
                    }),
                    ty: TyKind::Int64,
                })),
            ],
        }];

        hir.main_body = vec![
            HirStmt::ModuleConstInit {
                slot_key: k_int,
                value: HirExpr::IntLit(42),
                ty: TyKind::Int64,
            },
            HirStmt::ModuleConstInit {
                slot_key: k_flt,
                value: HirExpr::FloatLit(3.25),
                ty: TyKind::Float64,
            },
            HirStmt::ModuleConstInit {
                slot_key: k_bool,
                value: HirExpr::BoolLit(true),
                ty: TyKind::Bool,
            },
            HirStmt::ModuleConstInit {
                slot_key: k_opt_i_zero,
                value: HirExpr::IntLit(0),
                ty: opt_int_ty.clone(),
            },
            HirStmt::ModuleConstInit {
                slot_key: k_opt_i_none,
                value: HirExpr::NoneLit,
                ty: opt_int_ty,
            },
            HirStmt::ModuleConstInit {
                slot_key: k_obj,
                value: HirExpr::NewObject {
                    class_name: "Node".to_string(),
                    class_id: 1,
                    is_structure: false,
                    num_fields: 1,
                    args: vec![HirExpr::IntLit(7)],
                    has_init: false,
                },
                ty: node_ty.clone(),
            },
            HirStmt::ModuleConstInit {
                slot_key: k_any_obj,
                value: HirExpr::BitCast {
                    expr: Box::new(HirExpr::ModuleConstGet {
                        slot_key: k_obj,
                        ty: node_ty.clone(),
                    }),
                    ty: TyKind::Any,
                },
                ty: TyKind::Any,
            },
            HirStmt::ModuleConstInit {
                slot_key: k_str,
                value: HirExpr::StrCall {
                    arg: Box::new(HirExpr::IntLit(777)),
                    arg_ty: TyKind::Int64,
                },
                ty: TyKind::String,
            },
            HirStmt::Let {
                name: "res".to_string(),
                ty: TyKind::Int64,
                init: HirExpr::Call {
                    func: "verify_all_const_kinds".to_string(),
                    args: vec![],
                    ty: TyKind::Int64,
                },
            },
            HirStmt::If {
                cond: HirExpr::Binary {
                    op: BinaryOp::Ne,
                    left: Box::new(HirExpr::Var {
                        name: "res".to_string(),
                        ty: TyKind::Int64,
                    }),
                    right: Box::new(HirExpr::IntLit(58)),
                    ty: TyKind::Bool,
                },
                then_body: vec![HirStmt::Raise {
                    expr: HirExpr::StrCall {
                        arg: Box::new(HirExpr::Var {
                            name: "res".to_string(),
                            ty: TyKind::Int64,
                        }),
                        arg_ty: TyKind::Int64,
                    },
                }],
                elif_branches: vec![],
                else_body: vec![],
            },
        ];

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let mir = MirBuilder::lower_module(&hir);
            let (allocs_delta, deallocs_delta, retains_delta, releases_delta) =
                verify_and_measure_jit_with_module_consts(mir, level, &all_keys);
            assert!(
                allocs_delta >= 2,
                "expected heap object and string allocations at {}, got {}",
                level.as_str(),
                allocs_delta
            );
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "direct HIR ModuleConstInit/Get leaked or double-freed at {} (allocs={}, deallocs={}, retains={}, releases={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta,
                retains_delta,
                releases_delta
            );
        }
    }

    #[test]
    fn milestone_2c_reference_class_pointer_identity_eq_ne_and_any_tag_disambiguation() {
        let src = r#"
            class Node {
                val: int = 0
                fn _init(val: int) {
                    self.val = val
                }
            }

            fn same_node(x: Node, y: Node) -> bool {
                return x == y
            }

            fn same_opt_node(x: Node?, y: Node) -> bool {
                return x == y && x != none
            }

            fn verify_ref_identity() -> int {
                let a = Node(1)
                let b = Node(1)
                let alias = a

                // Two distinct Node(1) instances with identical fields compare unequal
                if a == b || !(a != b) || same_node(a, b) {
                    raise str(3001)
                }
                if !(a == a) || (a != a) || !(a == alias) || (a != alias) || !same_node(a, alias) {
                    raise str(3002)
                }

                // Nullable Node? comparisons against Node, Node?, and none
                let opt_a: Node? = a
                let opt_b: Node? = b
                let opt_none: Node? = none
                let opt_none2: Node? = none
                if !(opt_a == a) || (opt_a != a) || !(a == opt_a) || (a != opt_a) || !same_opt_node(opt_a, a) {
                    raise str(3003)
                }
                if (opt_a == opt_b) || !(opt_a != opt_b) || (opt_a == b) || !(opt_a != b) || same_opt_node(opt_b, a) {
                    raise str(3004)
                }
                if !(opt_none == none) || (opt_none != none) || !(opt_none == opt_none2) || (opt_a == none) || !(opt_a != none) || same_opt_node(opt_none, a) {
                    raise str(3005)
                }

                // Dynamic Extended.Any tag disambiguation:
                // (0: Extended.Any) != (none: Node?), (none: Extended.Any) == (none: Node?), (a: Extended.Any) == a
                if ((Extended.Any)(0) == opt_none) || !((Extended.Any)(0) != opt_none) {
                    raise str(3006)
                }
                if (opt_none == (Extended.Any)(0)) || !(opt_none != (Extended.Any)(0)) {
                    raise str(3007)
                }
                if ((Extended.Any)(false) == opt_none) || !((Extended.Any)(false) != opt_none) {
                    raise str(3008)
                }
                if !((Extended.Any)(none) == opt_none) || ((Extended.Any)(none) != opt_none) {
                    raise str(3009)
                }
                if !(opt_none == (Extended.Any)(none)) || (opt_none != (Extended.Any)(none)) {
                    raise str(3010)
                }
                if !((Extended.Any)(a) == a) || ((Extended.Any)(a) != a) || !((Extended.Any)(a) == opt_a) {
                    raise str(3011)
                }
                if ((Extended.Any)(a) == b) || !((Extended.Any)(a) != b) || ((Extended.Any)(a) == opt_none) {
                    raise str(3012)
                }

                // Named Extended.Any locals and dynamic Dataset.list elements
                let any_zero: Extended.Any = 0
                let any_none: Extended.Any = none
                let any_a: Extended.Any = a
                if (any_zero == opt_none) || !(any_zero != opt_none) || !(any_none == opt_none) || !(any_a == a) || (any_a == b) {
                    raise str(3013)
                }

                let bag: Dataset.list = [0, none, a, b]
                if (bag[0] == opt_none) || !(bag[0] != opt_none) {
                    raise str(3014)
                }
                if !(bag[1] == opt_none) || (bag[1] != opt_none) || (bag[1] == a) {
                    raise str(3015)
                }
                if !(bag[2] == a) || (bag[2] != a) || (bag[2] == b) || !(bag[3] == b) {
                    raise str(3016)
                }

                return a.val + b.val + 40
            }

            let out = verify_ref_identity()
            if out != 42 {
                raise str(out)
            }
        "#;

        let base_mir = source_to_mir(src);
        assert!(
            !base_mir
                .functions
                .iter()
                .any(|f| f.name.starts_with("__talqor_struct_eq__")),
            "reference class equality must never synthesize structural __talqor_struct_eq__ helpers"
        );

        let same_node_fn = base_mir
            .functions
            .iter()
            .find(|f| f.name == "same_node")
            .expect("missing same_node");
        let same_node_calls = collect_runtime_calls(same_node_fn);
        assert_eq!(
            same_node_calls,
            vec!["talqor_arc_retain", "talqor_arc_retain"],
            "C == C must emit zero comparison runtime calls and zero extra ARC retains beyond param entry: {:?}",
            same_node_calls
        );
        let has_ptr_eq = same_node_fn.blocks.iter().flat_map(|b| &b.stmts).any(|s| {
            matches!(
                s,
                MirStmt::Assign(_, MirRValue::BinaryOp(BinaryOp::Eq, _, _, TyKind::Bool))
            )
        });
        assert!(has_ptr_eq, "same_node must emit a single BinaryOp::Eq");

        let same_opt_fn = base_mir
            .functions
            .iter()
            .find(|f| f.name == "same_opt_node")
            .expect("missing same_opt_node");
        let same_opt_calls = collect_runtime_calls(same_opt_fn);
        assert_eq!(
            same_opt_calls,
            vec!["talqor_arc_retain", "talqor_arc_retain"],
            "C? == C and C? != none must emit zero comparison runtime calls: {:?}",
            same_opt_calls
        );

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let (allocs_delta, deallocs_delta, _, _) =
                verify_and_measure_jit_with_module_consts(source_to_mir(src), level, &[]);
            assert!(allocs_delta >= 3);
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "reference class identity checks leaked or double-freed at {}",
                level.as_str()
            );
        }
    }

    #[test]
    fn milestone_2c_string_primitives_utf8_indexing_slicing_recoverable_errors_and_tight_loop_arc()
    {
        let src = r#"
            fn check_string_ops() -> int {
                let s = "abcdef"
                if str_byte_len(s) != 6 {
                    raise "ascii str_byte_len mismatch"
                }
                if str_byte_at(s, 0) != 97 || str_byte_at(s, 5) != 102 || str_byte_at(s, -1) != 102 || str_byte_at(s, -6) != 97 {
                    raise "ascii str_byte_at positive/negative mismatch"
                }
                if s[0] != "a" || s[5] != "f" || s[-1] != "f" || s[-2] != "e" {
                    raise "ascii s[i] indexing mismatch"
                }
                if s[1:4] != "bcd" || s[:4] != "abcd" || s[2:] != "cdef" || s[-3:] != "def" || str_slice(s, 1, 5) != "bcde" {
                    raise "ascii s[a:b] / str_slice mismatch"
                }

                // UTF-8 multi-byte: "a" (1B: 97), "é" (2B: 195, 169), "€" (3B: 226, 130, 172), "z" (1B: 122) = 7 bytes
                let u = "aé€z"
                if str_byte_len(u) != 7 {
                    raise "utf8 str_byte_len expected 7, got " + str(str_byte_len(u))
                }
                if str_byte_at(u, 0) != 97 || str_byte_at(u, 1) != 195 || str_byte_at(u, 2) != 169 {
                    raise "utf8 2-byte str_byte_at mismatch"
                }
                if str_byte_at(u, 3) != 226 || str_byte_at(u, 4) != 130 || str_byte_at(u, 5) != 172 || str_byte_at(u, 6) != 122 {
                    raise "utf8 3-byte str_byte_at mismatch"
                }
                if str_byte_at(u, -1) != 122 || str_byte_at(u, -6) != 195 || str_byte_at(u, -7) != 97 {
                    raise "utf8 negative str_byte_at mismatch"
                }

                // Valid UTF-8 character boundary indexing & slicing
                if u[0] != "a" || u[1] != "é" || u[3] != "€" || u[6] != "z" || u[-1] != "z" {
                    raise "utf8 valid boundary u[i] mismatch"
                }
                if u[1:3] != "é" || u[3:6] != "€" || u[:3] != "aé" || u[3:] != "€z" || str_slice(u, 1, 6) != "é€" {
                    raise "utf8 valid boundary slicing mismatch"
                }

                // Catchable errors on OOB and mid-UTF-8 codepoint indexing/slicing
                let caught = 0
                try {
                    let b1 = str_byte_at(u, 7)
                    caught = b1 + 9999999
                } except (str e1) {
                    caught += 1
                }
                try {
                    let b2 = str_byte_at(u, -8)
                    caught = b2 + 9999999
                } except (str e2) {
                    caught += 10
                }
                try {
                    let mid1 = u[2]
                    caught = len(mid1) + 9999999
                } except (str e3) {
                    caught += 100
                }
                try {
                    let mid2 = u[4]
                    caught = len(mid2) + 9999999
                } except (str e4) {
                    caught += 1000
                }
                try {
                    let bad_sl1 = u[1:2]
                    caught = len(bad_sl1) + 9999999
                } except (str e5) {
                    caught += 10000
                }
                try {
                    let bad_sl2 = str_slice(u, 2, 6)
                    caught = len(bad_sl2) + 9999999
                } except (str e6) {
                    caught += 100000
                }
                try {
                    let oob_ch = u[99]
                    caught = len(oob_ch) + 9999999
                } except (str e7) {
                    caught += 1000000
                }
                if caught != 1111111 {
                    raise "expected caught == 1111111, got " + str(caught)
                }
                return caught
            }

            let out = check_string_ops()
            if out != 1111111 {
                raise "unexpected check_string_ops result: " + str(out)
            }
        "#;

        let base_mir = source_to_mir(src);
        let ops_fn = base_mir
            .functions
            .iter()
            .find(|f| f.name == "check_string_ops")
            .expect("missing check_string_ops");
        let ops_calls = collect_runtime_calls(ops_fn);
        assert!(
            ops_calls.contains(&"talqor_str_byte_len")
                && ops_calls.contains(&"talqor_str_byte_at")
                && ops_calls.contains(&"talqor_str_char_at")
                && ops_calls.contains(&"talqor_str_byte_slice"),
            "expected string primitive runtime calls in check_string_ops: {:?}",
            ops_calls
        );
        assert!(
            !ops_calls.contains(&"talqor_list_get_data")
                && !ops_calls.contains(&"talqor_list_slice"),
            "s[i] and s[a:b] on TyKind::String must never lower to list indexing/slicing: {:?}",
            ops_calls
        );

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            run_mir_via_jit(source_to_mir(src), level);
        }

        // Tight-loop zero-allocation ARC conservation for `str_byte_len` and `str_byte_at`
        let tight_loop_src = r#"
            fn tight_byte_scan() -> int {
                let s = str(12345678)
                let n = str_byte_len(s)
                let acc = 0
                for rep in 0..50 {
                    for j in 0..n {
                        acc += str_byte_at(s, j) + str_byte_len(s)
                    }
                }
                return acc
            }

            let res = tight_byte_scan()
            if res != 24200 {
                raise str(res)
            }
        "#;

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let (allocs_delta, deallocs_delta, retains_delta, releases_delta) =
                verify_and_measure_jit_with_module_consts(
                    source_to_mir(tight_loop_src),
                    level,
                    &[],
                );
            assert_eq!(
                allocs_delta,
                1,
                "tight str_byte_at/str_byte_len loop must allocate zero heap objects beyond initial str(12345678) at {}, got {}",
                level.as_str(),
                allocs_delta
            );
            assert_eq!(
                deallocs_delta,
                1,
                "tight str_byte_at/str_byte_len loop leaked or double-freed at {} (allocs={}, deallocs={}, retains={}, releases={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta,
                retains_delta,
                releases_delta
            );
        }
    }

    #[test]
    fn milestone_2c_conformance_review_regressions() {
        // Part A: Zero-StringLit end-to-end conformance suite verifying `[P0-1]`, `[P1-6]`,
        // `[P0-2]`, `[P0-3]`, `[P0-4]` strict equality & float formatting, and `[P1-2]`/`[P1-4]`
        // string byte methods & checked slicing with exact `deallocs == allocs` across O0, O1, O2.
        let arc_conformance_src = r#"
            struct Small {
                x: int = 0
                fn _init(x: int) {
                    self.x = x
                }
            }

            class Node {
                val: int = 0
                fn _init(val: int) {
                    self.val = val
                }
                fn cmp_self_any(a: Extended.Any) -> bool {
                    return self == a
                }
                fn echo_any(a: Extended.Any) -> Extended.Any {
                    return a
                }
            }

            // [P0-1] & [P1-6]: Forward-referenced aliased closure const returning float,
            // plus unannotated `apply(v: float)` called above its own definition.
            fn run_alias() -> float {
                return ALIAS(4)
            }

            fn call_apply_above(v: float) -> float {
                return apply(v)
            }

            fn apply(v: float) {
                return BASE(v)
            }

            const BASE = (x: float) => x * 2.5
            const ALIAS = BASE

            // [P0-2]: `(Extended.Any)(...)` casts in Tier-2 module const initializers
            const ANY_NODE = (Extended.Any)(Node(7))
            const ANY_SMALL = (Extended.Any)(Small(3))
            const ANY_LIST = (Extended.Any)([10, 20, 30])

            // [P0-4]: Compile-time strict equality `===` without cross-numeric coercion
            const STRICT_MISMATCH = (1 === 1.0)
            const STRICT_MATCH = (2 === 2)

            // [P0-3]: Parameter, call-site, and return tag propagation for `Extended.Any`
            fn cmp_any(n: Node?, a: Extended.Any) -> bool {
                return n == a
            }

            fn id_any(a: Extended.Any) -> Extended.Any {
                return a
            }

            fn erase_via_return(xs: list[int]) -> Extended.Any {
                return xs
            }

            fn verify_all_regressions() -> int {
                let r1 = run_alias()
                let r2 = call_apply_above(6.0)
                let r3 = apply(2.0)
                if r1 != 10.0 || r2 != 15.0 || r3 != 5.0 {
                    raise str(5001)
                }

                if STRICT_MISMATCH || !STRICT_MATCH {
                    raise str(5002)
                }

                // [P0-2] + [P0-3]: Read `(Extended.Any)(...)` module consts and pass through `Any` calls
                let unboxed_small = (Small)(id_any(ANY_SMALL))
                let dyn_list = (Dataset.list)(id_any(ANY_LIST))
                if unboxed_small.x != 3 || len(dyn_list) != 3 || (int)(dyn_list[0]) != 10 || (int)(dyn_list[2]) != 30 {
                    raise str(5003)
                }
                if cmp_any(none, ANY_NODE) || cmp_any(Node(7), ANY_NODE) {
                    raise str(5004)
                }

                // [P0-3]: Exact runtime tag disambiguation across params, nested calls, methods, closures, and returns
                let n = Node(42)
                if cmp_any(none, 0) || cmp_any(none, false) || cmp_any(none, 0.0) {
                    raise str(5005)
                }
                if !cmp_any(none, none) || !cmp_any(n, n) || cmp_any(n, Node(42)) || cmp_any(n, Small(1)) {
                    raise str(5006)
                }
                if cmp_any(none, id_any(0)) || cmp_any(none, id_any(false)) || cmp_any(none, id_any(0.0)) {
                    raise str(5007)
                }
                if !cmp_any(none, id_any(none)) || !cmp_any(n, id_any(id_any(n))) || cmp_any(n, id_any(Small(1))) {
                    raise str(5008)
                }
                if !n.cmp_self_any(n.echo_any(n)) || n.cmp_self_any(n.echo_any(0)) || n.cmp_self_any(n.echo_any(Small(1))) {
                    raise str(5009)
                }
                let clos_id = (v: Extended.Any) => v
                let clos_cmp = (v: Extended.Any) => n == v
                if clos_cmp(0) || clos_cmp(false) || clos_cmp(none) || !clos_cmp(clos_id(n)) {
                    raise str(5010)
                }

                // Ignored / discarded `-> Extended.Any` heap-returning calls must release cleanly
                id_any(str(888))
                let _ = id_any(str(889))
                let _ = erase_via_return([1, 2, 3])

                // [P0-4] & [P1-2]: Whole-float formatting `str(3.0) == "3.0"` and string byte methods
                let rt_whole = str(3.0)
                if rt_whole.byte_len() != 3 || rt_whole.byte_at(0) != 51 || rt_whole.byte_at(1) != 46 || rt_whole.byte_at(2) != 48 {
                    raise str(5011)
                }

                let digits = str(123456)
                let mid_sub = digits.byte_slice(1, 4)
                if digits.byte_len() != 6 || digits.byte_at(0) != 49 || digits.byte_at(-1) != 54 {
                    raise str(5012)
                }
                if mid_sub.byte_len() != 3 || mid_sub.byte_at(0) != 50 || mid_sub.byte_at(2) != 52 {
                    raise str(5013)
                }

                let caught = 0
                try {
                    let s1 = str_slice(digits, -1, 3)
                    caught = s1.byte_len() + 999999
                } except (str e1) {
                    caught += 1
                }
                try {
                    let s2 = str_slice(digits, 0, 99)
                    caught = s2.byte_len() + 999999
                } except (str e2) {
                    caught += 10
                }
                try {
                    let s3 = str_slice(digits, 4, 2)
                    caught = s3.byte_len() + 999999
                } except (str e3) {
                    caught += 100
                }
                try {
                    let s4 = digits.byte_slice(-1, 3)
                    caught = s4.byte_len() + 999999
                } except (str e4) {
                    caught += 1000
                }
                try {
                    let s5 = digits.byte_slice(0, 99)
                    caught = s5.byte_len() + 999999
                } except (str e5) {
                    caught += 10000
                }
                try {
                    let s6 = digits.byte_slice(4, 2)
                    caught = s6.byte_len() + 999999
                } except (str e6) {
                    caught += 100000
                }
                if caught != 111111 {
                    raise str(caught)
                }

                return int(r1 + r2 + r3) + unboxed_small.x + caught
            }

            // Top-level temporary `ModuleConstGet { ty: TyKind::Any }` in `__talqor_main`
            if ANY_NODE == none {
                raise str(5099)
            }
            let total = verify_all_regressions()
            if total != 111144 {
                raise str(total)
            }
        "#;

        let arc_base_mir = source_to_mir(arc_conformance_src);
        let const_keys = collect_module_const_keys(&arc_base_mir);
        assert!(
            const_keys.len() >= 5,
            "expected Tier-2 module const keys for BASE, ALIAS, ANY_NODE, ANY_SMALL, ANY_LIST; got {:?}",
            const_keys
        );

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let (allocs_delta, deallocs_delta, retains_delta, releases_delta) =
                verify_and_measure_jit_with_module_consts(
                    source_to_mir(arc_conformance_src),
                    level,
                    &const_keys,
                );
            assert!(
                allocs_delta >= 8,
                "expected heap allocations at {}, got {}",
                level.as_str(),
                allocs_delta
            );
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "Milestone 2C conformance regressions leaked or double-freed at {} (allocs={}, deallocs={}, retains={}, releases={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta,
                retains_delta,
                releases_delta
            );
        }

        // Part B: Compile-time Tier-1 `const S_WHOLE = str(3.0)` (`[P0-4]`) and UTF-8 multi-byte
        // `s.byte_len()` / `s.byte_at()` / `s.byte_slice()` / `str_slice` / `"aé🚀z"[3:2]` (`[P1-2]`, `[P1-3]`).
        let utf8_and_const_str_src = r#"
            const S_WHOLE = str(3.0)
            const STRICT_MISMATCH = (1 === 1.0)
            const STRICT_MATCH = (2 === 2)

            fn check_const_str_and_utf8() -> int {
                if STRICT_MISMATCH || !STRICT_MATCH {
                    raise str(6001)
                }
                if str_byte_len(S_WHOLE) != 3 || str_byte_at(S_WHOLE, 0) != 51 || str_byte_at(S_WHOLE, 1) != 46 || str_byte_at(S_WHOLE, 2) != 48 {
                    raise str(6002)
                }
                if S_WHOLE.byte_len() != 3 || S_WHOLE.byte_at(1) != 46 || S_WHOLE.byte_slice(0, 3) != "3.0" {
                    raise str(6003)
                }

                // "a" (1B: [0..1]), "é" (2B: [1..3]), "🚀" (4B: [3..7]), "z" (1B: [7..8]) => 8 bytes
                let u = "aé🚀z"
                if u.byte_len() != 8 || u.byte_at(0) != 97 || u.byte_at(1) != 195 || u.byte_at(3) != 240 || u.byte_at(7) != 122 {
                    raise str(6004)
                }
                if u.byte_slice(1, 7) != "é🚀" || str_slice(u, 3, 7) != "🚀" || u[7:3] != "" {
                    raise str(6005)
                }

                let caught = 0
                // [P1-3]: Inverted slice with non-UTF-8-boundary index MUST raise before clamping!
                try {
                    let bad_inv = "aé🚀z"[3:2]
                    caught = bad_inv.byte_len() + 999999
                } except (str e1) {
                    caught += 1
                }
                try {
                    let bad_inv2 = u[5:4]
                    caught = bad_inv2.byte_len() + 999999
                } except (str e2) {
                    caught += 10
                }
                // [P1-2]: `str_slice` and `.byte_slice` reject negative, OOB, inverted, and mid-codepoint bounds
                try {
                    let bad_neg = str_slice(u, -1, 3)
                    caught = bad_neg.byte_len() + 999999
                } except (str e3) {
                    caught += 100
                }
                try {
                    let bad_oob = str_slice(u, 0, 9)
                    caught = bad_oob.byte_len() + 999999
                } except (str e4) {
                    caught += 1000
                }
                try {
                    let bad_ord = str_slice(u, 7, 3)
                    caught = bad_ord.byte_len() + 999999
                } except (str e5) {
                    caught += 10000
                }
                try {
                    let bad_mid = u.byte_slice(1, 2)
                    caught = bad_mid.byte_len() + 999999
                } except (str e6) {
                    caught += 100000
                }
                if caught != 111111 {
                    raise str(caught)
                }
                return caught
            }

            let res = check_const_str_and_utf8()
            if res != 111111 {
                raise str(res)
            }
        "#;

        let utf8_mir = source_to_mir(utf8_and_const_str_src);
        let utf8_const_keys = collect_module_const_keys(&utf8_mir);
        let (o0_allocs, o0_deallocs, _, _) = verify_and_measure_jit_with_module_consts(
            source_to_mir(utf8_and_const_str_src),
            OptLevel::O0,
            &utf8_const_keys,
        );
        assert_eq!(
            o0_deallocs, o0_allocs,
            "UTF-8 / S_WHOLE regression test leaked or double-freed at O0"
        );
        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            run_mir_via_jit(source_to_mir(utf8_and_const_str_src), level);
        }
    }

    /// Helper for Milestone 2D tests: flushes any leftover thread-local cycle-collector
    /// candidates before snapshotting RuntimeCounters, verifies MidMIR + LowMIR across
    /// every function at `level`, executes via Cranelift JIT, and returns
    /// `(allocs_delta, deallocs_delta, retains_delta, releases_delta)`.
    fn verify_and_measure_2d_jit(mut mir: MirModule, level: OptLevel) -> (u64, u64, u64, u64) {
        let const_keys = collect_module_const_keys(&mir);
        optimize_module(&mut mir, OptimizeOptions::new(level))
            .unwrap_or_else(|e| panic!("optimize_module ({}) failed: {}", level.as_str(), e));
        crate::mir::opt::verify_module(&mir)
            .unwrap_or_else(|e| panic!("verify_module ({}) failed: {}", level.as_str(), e));
        // `MidMIR` requires unreachable blocks to have been pruned by `CfgSimplifyPass` (`O1`/`O2`).
        if level != OptLevel::O0 {
            for func in &mir.functions {
                let mid = crate::mir::mid::MidFunction::from_mir(func).unwrap_or_else(|e| {
                    panic!(
                        "MidFunction::from_mir ({}) failed on {}: {}",
                        level.as_str(),
                        func.name,
                        e
                    )
                });
                let low = crate::mir::low::LowFunction::from_mid(&mid).unwrap_or_else(|e| {
                    panic!(
                        "LowFunction::from_mid ({}) failed on {}: {}",
                        level.as_str(),
                        func.name,
                        e
                    )
                });
                low.verify().unwrap_or_else(|e| {
                    panic!(
                        "LowFunction::verify ({}) failed on {}: {}",
                        level.as_str(),
                        func.name,
                        e
                    )
                });
            }
        }

        let mut measured = None;
        for _attempt in 0..3 {
            let mut jit = crate::codegen::JitCompiler::new().expect("JitCompiler::new failed");
            let _guard = crate::runtime::runtime_counter_test_lock();
            crate::runtime::talqor_clear_exception();
            if !const_keys.is_empty() {
                crate::runtime::clear_module_consts_for_test(&const_keys);
            }
            let _ = crate::runtime::talqor_gc_collect();
            crate::runtime::runtime_counters_set_enabled(true);
            let before = crate::runtime::runtime_counters_snapshot();
            let res = jit.compile_and_run(&mir);
            let had_exc = crate::runtime::talqor_has_exception() != 0;
            let exc_msg = if had_exc {
                let exc_ptr = crate::runtime::talqor_get_exception();
                let msg = if exc_ptr == 0 {
                    "<null exception>".to_string()
                } else {
                    unsafe { (&*(exc_ptr as *const crate::runtime::TalqorString)).value.clone() }
                };
                crate::runtime::talqor_arc_release(crate::runtime::TAG_STRING, exc_ptr);
                crate::runtime::talqor_clear_exception();
                Some(msg)
            } else {
                None
            };
            if !const_keys.is_empty() {
                crate::runtime::clear_module_consts_for_test(&const_keys);
            }
            let after = crate::runtime::runtime_counters_snapshot();
            crate::runtime::runtime_counters_set_enabled(false);
            drop(_guard);

            res.unwrap_or_else(|e| {
                panic!(
                    "JIT execution ({}) failed with runtime error: {}",
                    level.as_str(),
                    e
                )
            });
            if let Some(msg) = exc_msg {
                panic!(
                    "JIT execution ({}) raised exception: {}",
                    level.as_str(),
                    msg
                );
            }
            if after.arc_retain_calls >= before.arc_retain_calls
                && after.arc_release_calls >= before.arc_release_calls
                && after.arc_deallocations >= before.arc_deallocations
                && after.allocation_count >= before.allocation_count
            {
                measured = Some((
                    after.allocation_count - before.allocation_count,
                    after.arc_deallocations - before.arc_deallocations,
                    after.arc_retain_calls - before.arc_retain_calls,
                    after.arc_release_calls - before.arc_release_calls,
                ));
                break;
            }
        }
        measured.expect("failed to capture monotonic RuntimeCounters delta")
    }

    #[test]
    fn milestone_2d_doubly_linked_list_weak_prev_deterministic_reclamation_and_layout_flags() {
        let src = r#"
            class WeakOnly {
                val: int = 0
                weak link: WeakOnly? = none
            }

            class DNode {
                val: int = 0
                next: DNode? = none
                weak prev: DNode? = none
            }

            fn build_and_traverse_100() -> int {
                let head = DNode(0, none, none)
                let tail = head
                for i in 1..100 {
                    let curr = DNode(i, none, tail)
                    tail.next = curr
                    tail = curr
                }

                // Forward traversal: 0 + 1 + ... + 99 = 4950
                let fwd_sum = 0
                let fwd_count = 0
                let cursor: DNode? = head
                while cursor != none {
                    let cur_node = cursor
                    if cur_node != none {
                        fwd_sum += cur_node.val
                        fwd_count += 1
                        cursor = cur_node.next
                    }
                }
                if fwd_count != 100 || fwd_sum != 4950 {
                    raise str(1001)
                }

                // Backward traversal via `weak prev`: 99 + 98 + ... + 0 = 4950
                let bwd_sum = 0
                let bwd_count = 0
                let back: DNode? = tail
                while back != none {
                    let back_node = back
                    if back_node != none {
                        bwd_sum += back_node.val
                        bwd_count += 1
                        let p = back_node.prev
                        if p != none {
                            back = p
                        } else {
                            back = none
                        }
                    }
                }
                if bwd_count != 100 || bwd_sum != 4950 {
                    raise str(1002)
                }

                // Also verify weak-only class field assignment and read
                let w1 = WeakOnly(7, none)
                let w2 = WeakOnly(8, w1)
                w1.link = w2
                let up = w1.link
                let bonus = 0
                if up != none {
                    bonus = up.val
                }
                return fwd_sum + bwd_sum + bonus
            }

            let total = build_and_traverse_100()
            if total != 9908 {
                raise str(total)
            }
            // All 100 DNode instances and WeakOnly nodes MUST already be deterministically
            // reclaimed on scope exit because `weak prev` / `weak link` formed zero strong cycles!
            let leftover_cycles = gc_collect()
            if leftover_cycles != 0 {
                raise str(1099)
            }
        "#;

        let base_mir = source_to_mir(src);
        let weak_only_layout = base_mir
            .type_layouts
            .get("WeakOnly")
            .expect("missing WeakOnly layout");
        assert_eq!(
            weak_only_layout.slot_tags,
            vec![crate::runtime::TAG_INT, crate::runtime::TAG_WEAK]
        );
        assert_eq!(
            weak_only_layout.fields[1].storage,
            MirFieldStorageKind::WeakPtr
        );
        assert!(weak_only_layout.has_arc_or_dynamic_slots());
        assert_eq!(
            weak_only_layout.flags & crate::runtime::META_NO_ARC_SLOTS,
            0,
            "class with weak slot must NOT set META_NO_ARC_SLOTS"
        );
        assert_eq!(
            weak_only_layout.flags & crate::runtime::META_MAY_CYCLE,
            0,
            "class with ONLY scalar + weak slots must NOT set META_MAY_CYCLE"
        );

        let dnode_layout = base_mir
            .type_layouts
            .get("DNode")
            .expect("missing DNode layout");
        assert_eq!(
            dnode_layout.slot_tags,
            vec![
                crate::runtime::TAG_INT,
                crate::runtime::TAG_OBJECT,
                crate::runtime::TAG_WEAK,
            ]
        );
        assert_eq!(dnode_layout.fields[2].storage, MirFieldStorageKind::WeakPtr);
        assert_ne!(
            dnode_layout.flags & crate::runtime::META_MAY_CYCLE,
            0,
            "DNode has strong `next: DNode?` so META_MAY_CYCLE must be set"
        );

        let trav_fn = base_mir
            .functions
            .iter()
            .find(|f| f.name == "build_and_traverse_100")
            .expect("missing build_and_traverse_100");
        let trav_calls = collect_runtime_calls(trav_fn);
        assert!(trav_calls.contains(&"talqor_obj_load_weak"));
        assert!(trav_calls.contains(&"talqor_obj_store_weak"));

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let (allocs_delta, deallocs_delta, _, _) =
                verify_and_measure_2d_jit(source_to_mir(src), level);
            assert!(
                allocs_delta >= 102,
                "expected >= 102 heap allocations for 100-node DLL at {}, got {}",
                level.as_str(),
                allocs_delta
            );
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "100-node doubly-linked list leaked or double-freed at {} (allocs={}, deallocs={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta
            );
        }
    }

    #[test]
    fn milestone_2d_local_let_weak_bare_weak_const_weak_immediate_expiration_and_loop_arc() {
        let src = r#"
            class Node {
                val: int = 0
                fn _init(val: int) {
                    self.val = val
                }
            }

            fn check_local_weak_forms() -> int {
                let n: Node? = Node(42)
                let weak w: Node? = n
                weak w2 = n
                const weak cw: Node? = n

                if w == none || w2 == none || cw == none {
                    raise str(2001)
                }

                let acc = 0
                let u1: Node? = w
                if u1 != none {
                    acc += u1.val
                }
                u1 = none

                let u2: Node? = w2
                if u2 != none {
                    acc += u2.val
                }
                u2 = none
                let u3: Node? = cw
                if u3 != none {
                    acc += u3.val
                }
                u3 = none
                if acc != 126 {
                    raise str(2002)
                }

                // Loop weak loads and loop `let weak` pre-release conservation
                let loop_sum = 0
                for i in 0..30 {
                    let weak lw: Node? = n
                    let ulw: Node? = lw
                    if ulw != none {
                        loop_sum += ulw.val
                    }
                    ulw = none
                    let uw: Node? = w
                    if uw != none {
                        loop_sum += uw.val
                    }
                    uw = none
                }
                if loop_sum != 2520 {
                    raise str(2003)
                }

                // Drop strong owner `n = none`: all three weak locals MUST immediately become `none`!
                n = none
                if w != none || w2 != none || cw != none {
                    raise str(2004)
                }

                // Reassign mutable `w` and `w2` to a new object `n2`, then clear `w = none`
                let n2: Node? = Node(99)
                w = n2
                w2 = n2
                w = w
                if w == none || w2 == none {
                    raise str(2005)
                }
                let uw2: Node? = w
                if uw2 != none {
                    acc += uw2.val
                }
                uw2 = none
                w = none
                // Clearing `w = none` must NOT drop `n2` or expire `w2`!
                if w != none || n2 == none || w2 == none {
                    raise str(2006)
                }
                n2 = none
                if w2 != none {
                    raise str(2007)
                }

                return acc + loop_sum
            }

            let ans = check_local_weak_forms()
            if ans != 2745 {
                raise str(ans)
            }
        "#;

        let base_mir = source_to_mir(src);
        let check_fn = base_mir
            .functions
            .iter()
            .find(|f| f.name == "check_local_weak_forms")
            .expect("missing check_local_weak_forms");
        for w_name in ["w", "w2", "cw"] {
            let w_local = check_fn
                .locals
                .iter()
                .find(|l| l.name == w_name)
                .unwrap_or_else(|| panic!("missing weak local `{}`", w_name));
            assert_eq!(
                w_local.ty,
                TyKind::Int64,
                "weak local `{}` MirLocal.ty must be TyKind::Int64 so emit_arc_cleanup does not TAG_OBJECT-release WeakControlBlock*",
                w_name
            );
        }
        let calls = collect_runtime_calls(check_fn);
        assert!(calls.contains(&"talqor_weak_downgrade"));
        assert!(calls.contains(&"talqor_weak_load"));

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let (allocs_delta, deallocs_delta, _, _) =
                verify_and_measure_2d_jit(source_to_mir(src), level);
            assert!(allocs_delta >= 2);
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "local weak bindings leaked or double-freed at {} (allocs={}, deallocs={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta
            );
        }
    }

    #[test]
    fn milestone_2d_closure_weak_capture_and_async_weak_spill_across_await() {
        let src = r#"
            class Node {
                val: int = 0
                fn _init(val: int) {
                    self.val = val
                }
            }

            fn make_escaped_weak_reader(target: Node) -> Extended.Function {
                let weak w: Node? = target
                return fn () -> int {
                    let up = w
                    if up != none {
                        return up.val
                    }
                    return -1
                }
            }

            fn verify_weak_closures() -> int {
                let n: Node? = Node(64)
                let weak w: Node? = n
                let get_opt = fn () -> Node? {
                    return w
                }
                let get_val = fn () -> int {
                    let up = w
                    if up != none {
                        return up.val
                    }
                    return -1
                }

                let first_opt = get_opt()
                if first_opt == none {
                    raise str(3001)
                }
                let first_v = 0
                if first_opt != none {
                    first_v = first_opt.val
                }
                // Release upgraded strong temporary reference before dropping `n`!
                first_opt = none
                if first_v != 64 || get_val() != 64 {
                    raise str(3002)
                }

                // Escaped closure whose enclosing `let weak` frame already returned
                let escaped_target: Node? = Node(88)
                let escaped_reader: Extended.Function = () => -99
                if escaped_target != none {
                    escaped_reader = make_escaped_weak_reader(escaped_target)
                }
                if (int)(escaped_reader()) != 88 {
                    raise str(3003)
                }

                // Dropping `n` and `escaped_target` MUST free both objects immediately
                // even though `get_opt`, `get_val`, and `escaped_reader` are still alive!
                n = none
                escaped_target = none
                if get_opt() != none || get_val() != -1 || (int)(escaped_reader()) != -1 {
                    raise str(3004)
                }
                if gc_collect() != 0 {
                    raise str(3005)
                }

                return first_v + 88
            }

            let out = verify_weak_closures()
            if out != 152 {
                raise str(out)
            }
        "#;

        let base_mir = source_to_mir(src);
        let maker_fn = base_mir
            .functions
            .iter()
            .find(|f| f.name == "make_escaped_weak_reader")
            .expect("missing make_escaped_weak_reader");
        let saw_weak_env_tag = maker_fn.blocks.iter().flat_map(|b| &b.stmts).any(|s| {
            matches!(
                s,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                    if func == "talqor_closure_set_env_tag"
                        && args.get(2) == Some(&MirOperand::ConstInt(crate::runtime::TAG_WEAK))
            )
        });
        assert!(
            saw_weak_env_tag,
            "ClosureCreate capturing weak local must set TAG_WEAK on closure env slot"
        );

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let (allocs_delta, deallocs_delta, _, _) =
                verify_and_measure_2d_jit(source_to_mir(src), level);
            assert!(allocs_delta >= 4);
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "weak closure capture leaked or double-freed at {} (allocs={}, deallocs={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta
            );
        }

        // Also verify async weak local spilling/reloading across `await` with `TAG_WEAK`
        // both in MIR structure and end-to-end JIT execution via `RunTask`.
        let async_parse_src = r#"
            class Node {
                val: int = 0
                fn _init(val: int) {
                    self.val = val
                }
            }
            async fn step_val(v: int) -> int {
                return v + 5
            }
            async fn hold_weak_across_await(n: Node) -> int {
                let weak w: Node? = n
                let delta = await step_val(10)
                let up = w
                if up != none {
                    return up.val + delta
                }
                return -1
            }
        "#;
        let async_mir = source_to_mir(async_parse_src);
        let resume_fn = async_mir
            .functions
            .iter()
            .find(|f| f.name == "hold_weak_across_await__resume")
            .expect("missing hold_weak_across_await__resume");
        let saw_weak_task_spill = resume_fn.blocks.iter().flat_map(|b| &b.stmts).any(|s| {
            matches!(
                s,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                    if func == "talqor_task_set_local_ptr"
                        && args.get(2) == Some(&MirOperand::ConstInt(crate::runtime::TAG_WEAK))
            )
        });
        assert!(
            saw_weak_task_spill,
            "async f__resume must spill weak locals to ptr_slot_of with TAG_WEAK"
        );

        // Execute `hold_weak_across_await(Node(27))` inside a regular function (so function-exit
        // `emit_arc_cleanup` runs, unlike top-level `__talqor_main`) across O0/O1/O2
        let (prog, _) = crate::parser::parse(async_parse_src);
        let mut async_hir = crate::hir::HirLowering::new_with_module_context(None)
            .lower(&prog)
            .expect("async HIR should lower");
        async_hir.functions.push(HirFunction {
            name: "drive_hold_weak".to_string(),
            params: vec![],
            return_ty: TyKind::Int64,
            body: vec![HirStmt::Return(Some(HirExpr::RunTask {
                task: Box::new(HirExpr::Call {
                    func: "hold_weak_across_await".to_string(),
                    args: vec![HirExpr::NewObject {
                        class_name: "Node".to_string(),
                        class_id: async_hir.classes[0].class_id,
                        is_structure: false,
                        num_fields: 1,
                        args: vec![HirExpr::IntLit(27)],
                        has_init: true,
                    }],
                    ty: TyKind::Task,
                }),
                ret_ty: TyKind::Int64,
            }))],
            is_closure_body: false,
            captures: vec![],
            weak_captures: HashSet::new(),
            is_async: false,
        });
        async_hir.main_body = vec![
            HirStmt::Let {
                name: "res".to_string(),
                ty: TyKind::Int64,
                init: HirExpr::Call {
                    func: "drive_hold_weak".to_string(),
                    args: vec![],
                    ty: TyKind::Int64,
                },
            },
            HirStmt::If {
                cond: HirExpr::Binary {
                    op: BinaryOp::Ne,
                    left: Box::new(HirExpr::Var {
                        name: "res".to_string(),
                        ty: TyKind::Int64,
                    }),
                    right: Box::new(HirExpr::IntLit(42)),
                    ty: TyKind::Bool,
                },
                then_body: vec![HirStmt::Raise {
                    expr: HirExpr::StrCall {
                        arg: Box::new(HirExpr::Var {
                            name: "res".to_string(),
                            ty: TyKind::Int64,
                        }),
                        arg_ty: TyKind::Int64,
                    },
                }],
                elif_branches: vec![],
                else_body: vec![],
            },
        ];
        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let (allocs_delta, deallocs_delta, _, _) =
                verify_and_measure_2d_jit(MirBuilder::lower_module(&async_hir), level);
            assert!(allocs_delta >= 2);
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "async weak spill across await leaked or double-freed at {} (allocs={}, deallocs={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta
            );
        }
    }

    #[test]
    fn milestone_2d_trial_deletion_cycle_collector_strong_cycles_without_weak_and_live_rescue() {
        let src = r#"
            class CNode {
                val: int = 0
                next: CNode? = none
                fn _init(val: int) {
                    self.val = val
                }
            }

            class RichCycle {
                val: int = 0
                label: str
                nums: list[int]
                next: RichCycle? = none
                live_neighbor: CNode? = none
                fn _init(val: int, label: str, nums: list[int], live_neighbor: CNode?) {
                    self.val = val
                    self.label = label
                    self.nums = nums
                    self.live_neighbor = live_neighbor
                }
            }

            fn spawn_two_node_cycle_with_weak_observer() -> Extended.Function {
                let a = CNode(10)
                let b = CNode(20)
                a.next = b
                b.next = a
                let weak obs: CNode? = a
                return fn () -> bool {
                    return obs == none
                }
            }

            fn spawn_self_loop() {
                let s = CNode(30)
                s.next = s
            }

            fn spawn_three_node_ring() {
                let a = CNode(1)
                let b = CNode(2)
                let c = CNode(3)
                a.next = b
                b.next = c
                c.next = a
            }

            fn spawn_cyclic_any_list() {
                let xs: Dataset.list = []
                append(xs, xs)
            }

            fn spawn_rich_cycle_anchoring_live_neighbor(ext: CNode) {
                let r1 = RichCycle(100, str(9100), [10, 20, 30], ext)
                let r2 = RichCycle(200, str(9200), [40, 50], ext)
                r1.next = r2
                r2.next = r1
            }

            fn verify_cycle_collector() -> int {
                let live_ext = CNode(777)
                let is_pair_collected = spawn_two_node_cycle_with_weak_observer()
                spawn_self_loop()
                spawn_three_node_ring()
                spawn_cyclic_any_list()
                spawn_rich_cycle_anchoring_live_neighbor(live_ext)

                let collected = gc_collect()
                if collected < 2 {
                    raise str(4001)
                }
                // WeakControlBlock targeting collected white cycle nodes must be cleared!
                if !(bool)(is_pair_collected()) {
                    raise str(4002)
                }
                // Live external neighbor referenced by collected cycle MUST be rescued untouched!
                if live_ext.val != 777 {
                    raise str(4003)
                }
                // Second gc_collect() with no new cyclic garbage returns 0
                if gc_collect() != 0 {
                    raise str(4004)
                }
                return live_ext.val
            }

            let out = verify_cycle_collector()
            if out != 777 {
                raise str(out)
            }
        "#;

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let (allocs_delta, deallocs_delta, _, _) =
                verify_and_measure_2d_jit(source_to_mir(src), level);
            assert!(
                allocs_delta >= 12,
                "expected >= 12 heap allocations across strong cycle topologies at {}, got {}",
                level.as_str(),
                allocs_delta
            );
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "strong cycle collection leaked or double-freed at {} (allocs={}, deallocs={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta
            );
        }
    }

    #[test]
    fn milestone_2d_stress_5000_cyclic_pairs_auto_threshold_gc_and_zero_net_leaks() {
        let src = r#"
            class PairNode {
                id: int = 0
                peer: PairNode? = none
                fn _init(id: int) {
                    self.id = id
                }
            }

            fn alloc_cyclic_pair(i: int) {
                let a = PairNode(i)
                let b = PairNode(i + 1)
                a.peer = b
                b.peer = a
            }

            fn run_5000_pair_stress() -> int {
                for i in 0..5000 {
                    alloc_cyclic_pair(i)
                }
                // Automatic threshold collection MUST have fired during the 10,000-object loop,
                // leaving strictly fewer than 10,000 white objects for the final sweep.
                let tail_swept = gc_collect()
                if tail_swept >= 10000 {
                    raise str(5001)
                }
                return tail_swept
            }

            let _ = run_5000_pair_stress()
        "#;

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let (allocs_delta, deallocs_delta, _, _) =
                verify_and_measure_2d_jit(source_to_mir(src), level);
            assert!(
                allocs_delta >= 10000,
                "expected >= 10,000 cyclic object allocations at {}, got {}",
                level.as_str(),
                allocs_delta
            );
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "5,000-pair (10,000-object) cyclic stress test leaked or double-freed at {} (allocs={}, deallocs={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta
            );
        }
    }

    #[test]
    fn milestone_2d_try_and_raise_flush_ephemeral_weak_temps_and_strong_upgrade_pin() {
        let src = r#"
            class Node {
                val: int = 0
                fn _init(val: int) {
                    self.val = val
                }
            }

            class Holder {
                weak link: Node? = none
                fn _init(link: Node?) {
                    self.link = link
                }
            }

            fn tag_alive(flag: bool) -> str {
                if flag {
                    return str(7111)
                }
                return str(7222)
            }

            fn check_try_ephemeral_weak_local_flush() -> bool {
                let n: Node? = Node(10)
                let weak w: Node? = n
                try {
                    let alive = (w != none)
                    if !alive {
                        return false
                    }
                    n = none
                    return w == none
                } except (str err) {
                    return false
                }
                return false
            }

            fn check_try_ephemeral_weak_field_flush() -> bool {
                let n: Node? = Node(20)
                let h = Holder(n)
                try {
                    let alive = (h.link != none)
                    if !alive {
                        return false
                    }
                    n = none
                    return h.link == none
                } except (str err) {
                    return false
                }
                return false
            }

            fn check_raise_ephemeral_weak_flush() -> bool {
                let n: Node? = Node(30)
                let weak w: Node? = n
                try {
                    raise tag_alive(w != none)
                } except (str err) {
                    n = none
                    return err == str(7111) && w == none
                }
                return false
            }

            fn check_strong_local_upgrade_pins_target() -> int {
                let n: Node? = Node(42)
                let weak w: Node? = n
                let u = w
                if u != none {
                    n = none
                    return u.val
                }
                return -1
            }

            if !check_try_ephemeral_weak_local_flush() {
                raise str(7001)
            }
            if !check_try_ephemeral_weak_field_flush() {
                raise str(7002)
            }
            if !check_raise_ephemeral_weak_flush() {
                raise str(7003)
            }
            let pinned_val = check_strong_local_upgrade_pins_target()
            if pinned_val != 42 {
                raise str(pinned_val)
            }
        "#;

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let (allocs_delta, deallocs_delta, _, _) =
                verify_and_measure_2d_jit(source_to_mir(src), level);
            assert!(allocs_delta >= 4);
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "try/raise ephemeral weak flush + strong upgrade leaked or double-freed at {} (allocs={}, deallocs={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta
            );
        }
    }

    #[test]
    fn milestone_2d_weak_field_null_receiver_halts_outside_try_and_catches_in_try() {
        let src = r#"
            class Node {
                val: int = 0
                fn _init(val: int) {
                    self.val = val
                }
            }

            class Holder {
                weak link: Node? = none
            }

            fn read_weak_outside_try(opt_h: Holder?, log: list[int]) -> Node? {
                let bad_h = (Holder)(opt_h)
                let got = bad_h.link
                append(log, 201)
                return got
            }

            fn write_weak_outside_try(opt_h: Holder?, target: Node?, log: list[int]) {
                let bad_h = (Holder)(opt_h)
                bad_h.link = target
                append(log, 202)
            }

            fn write_fresh_weak_outside_try(opt_h: Holder?, log: list[int]) {
                let bad_h = (Holder)(opt_h)
                bad_h.link = Node(555)
                append(log, 203)
            }

            fn verify_weak_null_receiver_behavior() -> int {
                let side_effects: list[int] = []
                let live_n: Node? = Node(77)
                let opt_h: Holder? = none
                let caught = 0

                // Inside try (`check_null == 2`): caught cleanly without running subsequent statements
                // ("null object dereference" is 23 UTF-8 bytes starting with 'n' = 110 and ending with 'e' = 101;
                // checked via byte primitives so `LiteralPoolPass` hoists zero `ImmortalStringLit` headers at `-O2`)
                try {
                    let bad_h1 = (Holder)(opt_h)
                    let ignored_load = bad_h1.link
                    append(side_effects, 101)
                } except (str err1) {
                    if err1.byte_len() == 23 && err1.byte_at(0) == 110 && err1.byte_at(22) == 101 {
                        caught += 1
                    }
                }

                try {
                    let bad_h2 = (Holder)(opt_h)
                    bad_h2.link = live_n
                    append(side_effects, 102)
                } except (str err2) {
                    if err2.byte_len() == 23 && err2.byte_at(0) == 110 && err2.byte_at(22) == 101 {
                        caught += 10
                    }
                }

                // Outside try (`check_null == 1`): callee must halt immediately before mutating `side_effects`!
                try {
                    let ignored_res = read_weak_outside_try(opt_h, side_effects)
                    append(side_effects, 301)
                } except (str err3) {
                    if err3.byte_len() == 23 && err3.byte_at(0) == 110 && err3.byte_at(22) == 101 {
                        caught += 100
                    }
                }

                try {
                    write_weak_outside_try(opt_h, live_n, side_effects)
                    append(side_effects, 302)
                } except (str err4) {
                    if err4.byte_len() == 23 && err4.byte_at(0) == 110 && err4.byte_at(22) == 101 {
                        caught += 1000
                    }
                }

                try {
                    write_fresh_weak_outside_try(opt_h, side_effects)
                    append(side_effects, 303)
                } except (str err5) {
                    if err5.byte_len() == 23 && err5.byte_at(0) == 110 && err5.byte_at(22) == 101 {
                        caught += 10000
                    }
                }

                if len(side_effects) != 0 {
                    raise str(8000 + len(side_effects))
                }
                return caught
            }

            let code = verify_weak_null_receiver_behavior()
            if code != 11111 {
                raise str(code)
            }
        "#;

        let base_mir = source_to_mir(src);
        let read_fn = base_mir
            .functions
            .iter()
            .find(|f| f.name == "read_weak_outside_try")
            .expect("missing read_weak_outside_try");
        assert!(
            collect_runtime_calls(read_fn).contains(&"talqor_null_obj_error"),
            "check_null == 1 weak field load must emit explicit talqor_null_obj_error halt branch"
        );
        let write_fn = base_mir
            .functions
            .iter()
            .find(|f| f.name == "write_weak_outside_try")
            .expect("missing write_weak_outside_try");
        assert!(
            collect_runtime_calls(write_fn).contains(&"talqor_null_obj_error"),
            "check_null == 1 weak field store must emit explicit talqor_null_obj_error halt branch"
        );

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let (allocs_delta, deallocs_delta, _, _) =
                verify_and_measure_2d_jit(source_to_mir(src), level);
            assert!(allocs_delta >= 2);
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "null-receiver WeakPtr load/store leaked or double-freed at {} (allocs={}, deallocs={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta
            );
        }
    }

    #[test]
    fn milestone_2d_closed_world_layout_flags_and_zero_call_bool_to_i64() {
        let src = r#"
            class BoxedOpt {
                x: int? = none
                fn _init(x: int?) {
                    self.x = x
                }
            }

            class Permute {
                v: list[int]
                fn _init(v: list[int]) {
                    self.v = v
                }
            }

            class Queens {
                free_rows: list[bool]
                queen_rows: list[int]
                fn _init(free_rows: list[bool], queen_rows: list[int]) {
                    self.free_rows = free_rows
                    self.queen_rows = queen_rows
                }
            }

            class Body {
                x: float = 0.0
                y: float = 0.0
                vx: float = 0.0
                mass: float = 1.0
            }

            class NBodySystem {
                bodies: list[Body]
                fn _init(bodies: list[Body]) {
                    self.bodies = bodies
                }
            }

            class Ball {
                x: int = 0
                y: int = 0
                bounced: bool = false
            }

            class Node {
                next: Node? = none
            }

            class TowersDisk {
                size: int = 0
                next: TowersDisk? = none
            }

            class A {
                b: B? = none
            }

            class B {
                a: A? = none
            }

            class Holder {
                x: Extended.Any
                fn _init(x: Extended.Any) {
                    self.x = x
                }
            }

            class IterBox {
                it: Extended.Iterator
                fn _init(it: Extended.Iterator) {
                    self.it = it
                }
            }

            fn exercise_bool_stores(q: Queens, b: Ball, idx: int, flag: bool) -> int {
                q.free_rows[idx] = flag
                q.free_rows[idx + 1] = !flag
                q.free_rows[idx + 2] = true
                b.bounced = flag
                let opt_b: bool? = flag
                let acc = 0
                if q.free_rows[idx] {
                    acc += 10
                }
                if q.free_rows[idx + 1] {
                    acc += 20
                }
                if q.free_rows[idx + 2] {
                    acc += 40
                }
                if b.bounced {
                    acc += 100
                }
                if opt_b != none {
                    if opt_b {
                        acc += 1000
                    }
                }
                return acc
            }

            fn run_checks() -> int {
                let q = Queens([false; 4], [0; 4])
                let b = Ball(1, 2, false)
                let box_opt = BoxedOpt(99)
                let box_val = 0
                let bx = box_opt.x
                if bx != none {
                    box_val = bx
                }
                return exercise_bool_stores(q, b, 0, true) + exercise_bool_stores(q, b, 1, false) + box_val
            }

            let total = run_checks()
            if total != 1309 {
                raise str(total)
            }
        "#;

        let mir = source_to_mir(src);
        let flag = |name: &str, mask: i64| -> bool {
            let layout = mir
                .type_layouts
                .get(name)
                .unwrap_or_else(|| panic!("missing MirTypeLayout for `{}`", name));
            (layout.flags & mask) != 0
        };

        // BoxedOpt { x: int? = none } -> META_NO_ARC_SLOTS set, META_MAY_CYCLE clear
        assert!(
            flag("BoxedOpt", crate::runtime::META_NO_ARC_SLOTS),
            "BoxedOpt(int?) must set META_NO_ARC_SLOTS"
        );
        assert!(!mir.type_layouts["BoxedOpt"].has_arc_or_dynamic_slots());
        assert!(
            !flag("BoxedOpt", crate::runtime::META_MAY_CYCLE),
            "BoxedOpt(int?) must NOT set META_MAY_CYCLE"
        );

        // Acyclic benchmark classes -> META_MAY_CYCLE clear
        for acyclic in ["Permute", "Queens", "Body", "NBodySystem", "Ball"] {
            assert!(
                !flag(acyclic, crate::runtime::META_MAY_CYCLE),
                "`{}` cannot reach a strong reference cycle or open type, so META_MAY_CYCLE must be clear",
                acyclic
            );
        }
        assert!(flag("Body", crate::runtime::META_NO_ARC_SLOTS));
        assert!(flag("Ball", crate::runtime::META_NO_ARC_SLOTS));
        assert!(!flag("Permute", crate::runtime::META_NO_ARC_SLOTS));
        assert!(!flag("Queens", crate::runtime::META_NO_ARC_SLOTS));
        assert!(!flag("NBodySystem", crate::runtime::META_NO_ARC_SLOTS));

        // Self-cyclic, mutually-cyclic, and open-typed classes -> META_MAY_CYCLE set
        for cyclic_or_open in ["Node", "TowersDisk", "A", "B", "Holder", "IterBox"] {
            assert!(
                flag(cyclic_or_open, crate::runtime::META_MAY_CYCLE),
                "`{}` can reach a strong cycle or open type, so META_MAY_CYCLE must be set",
                cyclic_or_open
            );
            assert!(
                !flag(cyclic_or_open, crate::runtime::META_NO_ARC_SLOTS),
                "`{}` holds ARC or DynamicAny slots, so META_NO_ARC_SLOTS must be clear",
                cyclic_or_open
            );
        }

        // Zero-call ensure_i64_from_bool check
        let bool_fn = mir
            .functions
            .iter()
            .find(|f| f.name == "exercise_bool_stores")
            .expect("missing exercise_bool_stores");
        let bool_calls = collect_runtime_calls(bool_fn);
        assert!(
            !bool_calls.contains(&"talqor_int_cast"),
            "ensure_i64_from_bool on Bool operands must emit zero talqor_int_cast C calls, got {:?}",
            bool_calls
        );

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let (allocs_delta, deallocs_delta, _, _) =
                verify_and_measure_2d_jit(source_to_mir(src), level);
            assert!(allocs_delta >= 3);
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "layout flags + zero-call bool widening test leaked or double-freed at {} (allocs={}, deallocs={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta
            );
        }
    }

    #[test]
    fn capture_get_in_loop_uses_arc_temp_and_frees_without_leak() {
        let src = r#"
class Boxed {
    count: int
    dest: int
    fn init(count: int, dest: int) {
        self.count = count
        self.dest = dest
    }
}

class Holder {
    cb: fn(int) -> int
    fn init(cb: fn(int) -> int) {
        self.cb = cb
    }
    fn invoke(x: int) -> int {
        return self.cb(x)
    }
}

fn make_holder() -> Holder {
    let data = Boxed(0, 1)
    let h = Holder(fn (x: int) -> int {
        let i = 0
        while i < x {
            data.count = data.count + 1
            if data.count == 2 {
                data.dest = data.dest + 1
                data.count = 0
            }
            i = i + 1
        }
        return data.dest
    })
    return h
}

fn execute_all() -> int {
    let total = 0
    let k = 0
    while k < 10 {
        let h = make_holder()
        total = total + h.invoke(25)
        k = k + 1
    }
    return total
}

let total = execute_all()
if total != 130 {
    raise str(total)
}
        "#;

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let (allocs_delta, deallocs_delta, _, _) =
                verify_and_measure_2d_jit(source_to_mir(src), level);
            assert!(allocs_delta >= 30, "expected >= 30 allocations, got {}", allocs_delta);
            assert_eq!(
                deallocs_delta,
                allocs_delta,
                "CaptureGet in loop leaked or double-freed at {} (allocs={}, deallocs={})",
                level.as_str(),
                allocs_delta,
                deallocs_delta
            );
        }
    }
}
