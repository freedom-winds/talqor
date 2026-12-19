//! Dominator-scoped Global Value Numbering (GVN) and alias-aware load
//! elimination on persistent SSA `MidFunction`.
//!
//! Incorporates all `#43` §2 locks:
//! - Globally monotonic `epoch` bumped at every `MidEffectParam` merge (never reset to `0`).
//! - Never CSEs managed (`ARC` / `Any` / `StructSlot`) values across `release`/reassignment.
//! - Separate `ListDataPtr` vs `ListLen` vs `ListData` regions; no `ObjField` disjointness
//!   across `StructSlot` / `PtrOffset` / `I64` / `Object` / `Any`.
//! - Never CSEs `vtable_ptr` (`+16`) or `flags` (`+40`) loads across `release` or GC.
//! - `f64::to_bits()` expression keys (no NaN-payload reordering on `Float64` `Add`/`Mul`).

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use crate::ast::{BinaryOp, UnaryOp};
use crate::hir::TyKind;
use crate::mir::mid::{
    MidFunction, MidMemoryOp, MidOperand, MidOperandKind, MidRValue, MidValueDefinition,
    MidValueId,
};
use crate::mir::{BlockId, MirFieldStorageKind, MirTypeLayout};

use super::call_summary::CallSummary;
use super::effect::{classify_runtime_call, RuntimeEffect};
use super::mid_opt::{
    alias_class_to_region, clobber_affects, clobbered_regions, compute_mid_effect,
    is_arc_or_managed_ty, is_release_or_gc, is_retaining_load, obj_field_region_for_base,
    operand_const_int, rebuild_tables_and_effects, ClobberSet, MidCfg, MidDomTree,
    MidMemoryRegion, MidOperandKey,
};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum GvnExprKey {
    Binary {
        op: BinaryOp,
        left: MidOperandKey,
        right: MidOperandKey,
        left_ty: TyKind,
        right_ty: TyKind,
        res_ty: TyKind,
    },
    Unary {
        op: UnaryOp,
        operand: MidOperandKey,
        op_ty: TyKind,
        res_ty: TyKind,
    },
    PureRuntime {
        func: String,
        args: Vec<MidOperandKey>,
        res_ty: TyKind,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct GvnLoadKey {
    kind: LoadKind,
    base: MidOperandKey,
    index_or_offset: Option<MidOperandKey>,
    epoch: u64,
    gc_epoch: u64,
    res_ty: TyKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum LoadKind {
    MidLoad,
    MemLoadI64,
    MemLoadF64,
    ListLen,
    VecLen,
    TypedListLoadI64,
    TypedListLoadF64,
}

#[derive(Debug, Clone, Copy)]
struct GvnLoadEntry {
    leader: MidValueId,
    check_mode: i64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum EpochBucket {
    ListLen,
    ListDataPtr,
    ListData,
    VecLen,
    VecData,
    ObjField,
    Stack,
    TaskFrame,
    AnyHeap,
}

const ALL_BUCKETS: [EpochBucket; 9] = [
    EpochBucket::ListLen,
    EpochBucket::ListDataPtr,
    EpochBucket::ListData,
    EpochBucket::VecLen,
    EpochBucket::VecData,
    EpochBucket::ObjField,
    EpochBucket::Stack,
    EpochBucket::TaskFrame,
    EpochBucket::AnyHeap,
];

fn bucket_for_region(region: &MidMemoryRegion) -> EpochBucket {
    match region {
        MidMemoryRegion::ListLen => EpochBucket::ListLen,
        MidMemoryRegion::ListDataPtr => EpochBucket::ListDataPtr,
        MidMemoryRegion::ListData => EpochBucket::ListData,
        MidMemoryRegion::VecLen => EpochBucket::VecLen,
        MidMemoryRegion::VecData => EpochBucket::VecData,
        MidMemoryRegion::ObjField { .. } => EpochBucket::ObjField,
        MidMemoryRegion::Stack(_) => EpochBucket::Stack,
        MidMemoryRegion::TaskFrame => EpochBucket::TaskFrame,
        MidMemoryRegion::AnyHeap => EpochBucket::AnyHeap,
    }
}

fn bucket_region_probe(bucket: EpochBucket) -> MidMemoryRegion {
    match bucket {
        EpochBucket::ListLen => MidMemoryRegion::ListLen,
        EpochBucket::ListDataPtr => MidMemoryRegion::ListDataPtr,
        EpochBucket::ListData => MidMemoryRegion::ListData,
        EpochBucket::VecLen => MidMemoryRegion::VecLen,
        EpochBucket::VecData => MidMemoryRegion::VecData,
        EpochBucket::ObjField => MidMemoryRegion::ObjField {
            class_name: None,
            offset: None,
        },
        EpochBucket::Stack => MidMemoryRegion::AnyHeap,
        EpochBucket::TaskFrame => MidMemoryRegion::TaskFrame,
        EpochBucket::AnyHeap => MidMemoryRegion::AnyHeap,
    }
}

fn concrete_non_weak_obj_field<'a>(
    region: &'a MidMemoryRegion,
    layouts: &'a BTreeMap<String, MirTypeLayout>,
) -> Option<(&'a str, i64)> {
    let MidMemoryRegion::ObjField {
        class_name: Some(cls),
        offset: Some(off),
    } = region
    else {
        return None;
    };
    if *off < 24 {
        return None;
    }
    let layout = layouts.get(cls.as_str())?;
    if layout.is_structure {
        return None;
    }
    let is_inline_or_weak = layout.fields.iter().any(|f| match f.storage {
        MirFieldStorageKind::InlineStruct { byte_size, .. } => {
            *off >= f.byte_offset && *off < f.byte_offset + (byte_size as i64)
        }
        MirFieldStorageKind::WeakPtr => f.byte_offset == *off,
        _ => false,
    });
    if is_inline_or_weak {
        return None;
    }
    Some((crate::mir::root_ancestor_class(cls.as_str(), layouts), *off))
}

struct GvnState<'a> {
    func: &'a MidFunction,
    cfg: &'a MidCfg,
    dom: &'a MidDomTree,
    layouts: &'a BTreeMap<String, MirTypeLayout>,
    summaries: &'a BTreeMap<String, CallSummary>,
    expr_scopes: Vec<HashMap<GvnExprKey, MidValueId>>,
    load_scopes: Vec<HashMap<GvnLoadKey, GvnLoadEntry>>,
    leader_map: HashMap<MidValueId, MidValueId>,
    tracked_obj_fields: HashSet<(String, i64)>,
    next_epoch: u64,
    gc_epoch: u64,
    replacements: Vec<(BlockId, usize, MidValueId)>,
}

impl<'a> GvnState<'a> {
    fn fresh_epoch(&mut self) -> u64 {
        self.next_epoch += 1;
        self.next_epoch
    }

    fn canonical_id(&self, id: MidValueId) -> MidValueId {
        self.leader_map.get(&id).copied().unwrap_or(id)
    }

    fn canonical_key(&self, op: &MidOperand) -> MidOperandKey {
        match op.kind {
            MidOperandKind::Value(id) => MidOperandKey::Value(self.canonical_id(id)),
            _ => MidOperandKey::from_operand(op),
        }
    }

    /// Strips same-type SSA `Use(Value(src))` copy aliases (and GVN leaders) on a load base
    /// operand so managed copies like `%6 = use %4; %4 = use %0` hash identically to `%0`.
    fn canonical_load_base_key(&self, op: &MidOperand) -> MidOperandKey {
        let MidOperandKind::Value(mut id) = op.kind else {
            return MidOperandKey::from_operand(op);
        };
        let mut seen = HashSet::new();
        loop {
            id = self.canonical_id(id);
            if !seen.insert(id) {
                break;
            }
            let Some(val) = self.func.values.get(id as usize) else {
                break;
            };
            let MidValueDefinition::Instruction { block, index } = val.definition else {
                break;
            };
            let Some(inst) = self
                .func
                .blocks
                .get(block as usize)
                .and_then(|b| b.instructions.get(index))
            else {
                break;
            };
            if let MidRValue::Use(MidOperand {
                ty,
                kind: MidOperandKind::Value(src),
            }) = &inst.rvalue
            {
                if *ty == inst.ty {
                    id = *src;
                    continue;
                }
            }
            break;
        }
        MidOperandKey::Value(id)
    }

    fn lookup_expr(&self, key: &GvnExprKey) -> Option<MidValueId> {
        self.expr_scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(key).copied())
    }

    fn lookup_load(&self, key: &GvnLoadKey) -> Option<GvnLoadEntry> {
        self.load_scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(key).copied())
    }

    /// Returns `Some(blocks)` containing every intermediate block strictly between `idom_b` and
    /// merge block `merge_b` iff every path from `idom_b` into `merge_b` stays strictly dominated
    /// by `idom_b` and has no cycle passing through `merge_b`.
    fn collect_acyclic_diamond_blocks(
        &self,
        idom_b: BlockId,
        merge_b: BlockId,
    ) -> Option<Vec<BlockId>> {
        let preds = &self.cfg.preds[merge_b as usize];
        if preds.iter().any(|&p| self.dom.dominates(merge_b, p)) {
            return None;
        }
        let mut visited = HashSet::<BlockId>::new();
        let mut queue = VecDeque::<BlockId>::new();
        let mut out = Vec::<BlockId>::new();
        for &p in preds {
            if p == merge_b {
                return None;
            }
            if p != idom_b && visited.insert(p) {
                queue.push_back(p);
            }
        }
        while let Some(cur) = queue.pop_front() {
            if cur == merge_b || !self.dom.dominates(idom_b, cur) {
                return None;
            }
            out.push(cur);
            let cur_preds = &self.cfg.preds[cur as usize];
            if cur_preds.is_empty() {
                return None;
            }
            for &p in cur_preds {
                if p == merge_b {
                    return None;
                }
                if p != idom_b && visited.insert(p) {
                    queue.push_back(p);
                }
            }
        }
        Some(out)
    }

    fn is_flat_leaf_arc_release(name: &str, args: &[MidOperand]) -> bool {
        name == "talqor_arc_release"
            && matches!(
                args.first().and_then(operand_const_int),
                Some(
                    crate::runtime::TAG_STRING
                        | crate::runtime::TAG_VECTOR
                        | crate::runtime::TAG_TENSOR
                )
            )
    }

    /// Filters `field_epochs` for a single instruction inside an acyclic merge diamond,
    /// removing every concrete `(class, offset)` entry that `rvalue` may modify and clearing
    /// `field_epochs` on any imprecise `ObjField`/`AllHeap` clobber.
    fn invalidate_diamond_field_epochs(
        &self,
        rvalue: &MidRValue,
        field_epochs: &mut HashMap<(String, i64), u64>,
    ) {
        if field_epochs.is_empty() {
            return;
        }
        match rvalue {
            MidRValue::Call { func: callee, .. } => {
                if let Some(summary) = self.summaries.get(callee) {
                    if summary.effects.field_writes.precise {
                        let eff = summary.effects;
                        if eff.field_writes.writes_unknown_obj_field {
                            field_epochs.clear();
                        } else if eff.field_writes.obj_field_bits != 0 {
                            field_epochs.retain(|(cls, off), _| {
                                !eff.may_write_obj_field_in_layouts(cls, *off, self.layouts)
                            });
                        }
                        return;
                    }
                }
                field_epochs.clear();
            }
            MidRValue::RuntimeCall {
                func: name, args, ..
            } => match name.as_str() {
                "talqor_intrinsic_mem_store_i64"
                | "talqor_intrinsic_mem_store_f64"
                | "talqor_intrinsic_obj_store_ptr"
                | "talqor_intrinsic_obj_store_any" => {
                    let off = args.get(1).and_then(operand_const_int);
                    let region = args
                        .first()
                        .map(|b| obj_field_region_for_base(self.func, b, off, self.layouts))
                        .unwrap_or(MidMemoryRegion::AnyHeap);
                    if let Some((wcls, woff)) = concrete_non_weak_obj_field(&region, self.layouts) {
                        let is_any = name == "talqor_intrinsic_obj_store_any";
                        field_epochs.retain(|(c, o), _| {
                            !(crate::mir::root_ancestor_class(c.as_str(), self.layouts) == wcls
                                && (o.abs_diff(woff) < 8 || (is_any && o.abs_diff(woff + 8) < 8)))
                        });
                    } else {
                        field_epochs.clear();
                    }
                }
                "talqor_intrinsic_typed_list_store_i64"
                | "talqor_intrinsic_typed_list_store_f64"
                | "talqor_intrinsic_typed_list_store_ptr"
                | "talqor_list_set"
                | "talqor_list_set_f64"
                | "talqor_raise"
                | "talqor_null_obj_error"
                | "talqor_negative_repeat_error" => {}
                _ if Self::is_flat_leaf_arc_release(name, args) => {}
                _ => {
                    let clobber =
                        clobbered_regions(rvalue, self.func, self.layouts, self.summaries);
                    if matches!(clobber, ClobberSet::AllHeap)
                        || clobber_affects(&clobber, &bucket_region_probe(EpochBucket::ObjField))
                    {
                        field_epochs.clear();
                    }
                }
            },
            _ => {
                let clobber = clobbered_regions(rvalue, self.func, self.layouts, self.summaries);
                if matches!(clobber, ClobberSet::AllHeap)
                    || clobber_affects(&clobber, &bucket_region_probe(EpochBucket::ObjField))
                {
                    field_epochs.clear();
                }
            }
        }
    }

    fn visit_block(
        &mut self,
        block_id: BlockId,
        idom: Option<BlockId>,
        mut epochs: HashMap<EpochBucket, u64>,
        mut field_epochs: HashMap<(String, i64), u64>,
        gc_ep: u64,
    ) {
        self.expr_scopes.push(HashMap::new());
        self.load_scopes.push(HashMap::new());
        let saved_gc = self.gc_epoch;
        self.gc_epoch = gc_ep;
        let saved_leaders_len = self.leader_map.len();
        let mut added_leaders = Vec::new();

        // On any CFG merge:
        // - If `(idom, block_id)` is a read-only, release/GC-free acyclic diamond, keep all
        //   region and per-field epochs intact.
        // - If `(idom, block_id)` is a general acyclic diamond, bump all coarse region epochs
        //   and `gc_epoch`, while retaining concrete non-weak `field_epochs` not written by any
        //   instruction inside the diamond.
        // - Otherwise (loop header or non-diamond merge), bump all epochs and clear `field_epochs`.
        if self.cfg.preds[block_id as usize].len() > 1 {
            if let Some(diamond_blocks) =
                idom.and_then(|dom_id| self.collect_acyclic_diamond_blocks(dom_id, block_id))
            {
                let all_readonly = diamond_blocks.iter().all(|&cur| {
                    self.func.blocks[cur as usize]
                        .instructions
                        .iter()
                        .all(|inst| {
                            !is_release_or_gc(&inst.rvalue, self.summaries)
                                && clobbered_regions(
                                    &inst.rvalue,
                                    self.func,
                                    self.layouts,
                                    self.summaries,
                                ) == ClobberSet::None
                        })
                });
                if !all_readonly {
                    for bucket in ALL_BUCKETS {
                        let fresh = self.fresh_epoch();
                        epochs.insert(bucket, fresh);
                    }
                    self.gc_epoch = self.fresh_epoch();
                    for cur in diamond_blocks {
                        for inst in &self.func.blocks[cur as usize].instructions {
                            self.invalidate_diamond_field_epochs(&inst.rvalue, &mut field_epochs);
                            if field_epochs.is_empty() {
                                break;
                            }
                        }
                        if field_epochs.is_empty() {
                            break;
                        }
                    }
                }
            } else {
                for bucket in ALL_BUCKETS {
                    let fresh = self.fresh_epoch();
                    epochs.insert(bucket, fresh);
                }
                field_epochs.clear();
                self.gc_epoch = self.fresh_epoch();
            }
        }

        let num_insts = self.func.blocks[block_id as usize].instructions.len();
        for i_idx in 0..num_insts {
            let inst_result = self.func.blocks[block_id as usize].instructions[i_idx].result;
            let inst_ty = self.func.blocks[block_id as usize].instructions[i_idx].ty.clone();
            let managed = is_arc_or_managed_ty(&inst_ty, self.layouts);

            if let MidRValue::Use(MidOperand {
                ty,
                kind: MidOperandKind::Value(src),
            }) = &self.func.blocks[block_id as usize].instructions[i_idx].rvalue
            {
                if !managed && *ty == inst_ty {
                    let leader = self.canonical_id(*src);
                    if self.leader_map.insert(inst_result, leader).is_none() {
                        added_leaders.push(inst_result);
                    }
                }
                continue;
            }

            if !is_retaining_load(&self.func.blocks[block_id as usize].instructions[i_idx].rvalue) {
                let expr_opt = if !managed {
                    self.expr_key(
                        &self.func.blocks[block_id as usize].instructions[i_idx].rvalue,
                        &inst_ty,
                    )
                } else {
                    None
                };
                if let Some(expr_key) = expr_opt {
                    if let Some(leader) = self.lookup_expr(&expr_key) {
                        self.replacements.push((block_id, i_idx, leader));
                        if self.leader_map.insert(inst_result, leader).is_none() {
                            added_leaders.push(inst_result);
                        }
                        continue;
                    }
                    self.expr_scopes
                        .last_mut()
                        .unwrap()
                        .insert(expr_key, inst_result);
                } else if let Some((mut load_key, region, check_mode, is_header_flags)) = self
                    .load_key(
                        &self.func.blocks[block_id as usize].instructions[i_idx].rvalue,
                        &inst_ty,
                    )
                {
                    let concrete_field = concrete_non_weak_obj_field(&region, self.layouts)
                        .map(|(c, o)| (c.to_string(), o));
                    // Managed (pointer-typed) non-retaining `MemLoadI64` is eligible ONLY on
                    // concrete non-weak class fields (`off >= 24`, e.g. borrowed `self.v` /
                    // `self.piles` after `MidArcOptPass` T5): it performs zero ARC retain and
                    // cannot become `Consumed` in `LowVerifier` R8.
                    let eligible_load = !managed
                        || (load_key.kind == LoadKind::MemLoadI64 && concrete_field.is_some());
                    if eligible_load {
                        if let Some(ref fk) = concrete_field {
                            self.tracked_obj_fields.insert(fk.clone());
                            load_key.epoch = *field_epochs
                                .entry(fk.clone())
                                .or_insert_with(|| *epochs.get(&EpochBucket::ObjField).unwrap_or(&0));
                        } else {
                            let bucket = bucket_for_region(&region);
                            load_key.epoch = *epochs.get(&bucket).unwrap_or(&0);
                        }
                        load_key.gc_epoch = if is_header_flags { self.gc_epoch } else { 0 };
                        if let Some(entry) = self.lookup_load(&load_key) {
                            // Require identical check_mode unless candidate is already unchecked (`0`),
                            // preventing a soft-0 `check_mode == 2` load from suppressing a `1` trap.
                            if entry.check_mode == check_mode || check_mode == 0 {
                                self.replacements.push((block_id, i_idx, entry.leader));
                                if self.leader_map.insert(inst_result, entry.leader).is_none() {
                                    added_leaders.push(inst_result);
                                }
                                continue;
                            }
                        }
                        self.load_scopes.last_mut().unwrap().insert(
                            load_key,
                            GvnLoadEntry {
                                leader: inst_result,
                                check_mode,
                            },
                        );
                    }
                }
            }

            let rvalue = &self.func.blocks[block_id as usize].instructions[i_idx].rvalue;
            let mut handled_precise = false;
            match rvalue {
                MidRValue::Call { func: callee, .. } => {
                    if let Some(summary) = self.summaries.get(callee) {
                        if summary.effects.field_writes.precise {
                            handled_precise = true;
                            let eff = summary.effects;
                            if eff.field_writes.writes_unknown_obj_field {
                                let fresh = self.fresh_epoch();
                                epochs.insert(EpochBucket::ObjField, fresh);
                                field_epochs.clear();
                            } else if eff.field_writes.obj_field_bits != 0 {
                                let fresh_obj = self.fresh_epoch();
                                epochs.insert(EpochBucket::ObjField, fresh_obj);
                                let to_bump: Vec<(String, i64)> = self
                                    .tracked_obj_fields
                                    .iter()
                                    .filter(|(cls, off)| {
                                        eff.may_write_obj_field_in_layouts(cls, *off, self.layouts)
                                    })
                                    .cloned()
                                    .collect();
                                for fk in to_bump {
                                    let fresh = self.fresh_epoch();
                                    field_epochs.insert(fk, fresh);
                                }
                            }
                            if eff.may_write_list_data() {
                                let fresh = self.fresh_epoch();
                                epochs.insert(EpochBucket::ListData, fresh);
                                let fresh2 = self.fresh_epoch();
                                epochs.insert(EpochBucket::VecData, fresh2);
                            }
                            if eff.may_write_list_len_or_ptr() {
                                for b in [
                                    EpochBucket::ListLen,
                                    EpochBucket::ListDataPtr,
                                    EpochBucket::VecLen,
                                ] {
                                    let fresh = self.fresh_epoch();
                                    epochs.insert(b, fresh);
                                }
                            }
                            if eff.writes {
                                for b in [
                                    EpochBucket::Stack,
                                    EpochBucket::TaskFrame,
                                    EpochBucket::AnyHeap,
                                ] {
                                    let fresh = self.fresh_epoch();
                                    epochs.insert(b, fresh);
                                }
                            }
                        }
                    }
                }
                MidRValue::RuntimeCall {
                    func: name, args, ..
                } if matches!(
                    name.as_str(),
                    "talqor_intrinsic_mem_store_i64"
                        | "talqor_intrinsic_mem_store_f64"
                        | "talqor_intrinsic_obj_store_ptr"
                        | "talqor_intrinsic_obj_store_any"
                ) =>
                {
                    let off = args.get(1).and_then(operand_const_int);
                    let region = args
                        .first()
                        .map(|b| obj_field_region_for_base(self.func, b, off, self.layouts))
                        .unwrap_or(MidMemoryRegion::AnyHeap);
                    if let Some((wcls, woff)) = concrete_non_weak_obj_field(&region, self.layouts) {
                        handled_precise = true;
                        let is_any = name == "talqor_intrinsic_obj_store_any";
                        let fresh_obj = self.fresh_epoch();
                        epochs.insert(EpochBucket::ObjField, fresh_obj);
                        let fresh_any = self.fresh_epoch();
                        epochs.insert(EpochBucket::AnyHeap, fresh_any);
                        let to_bump: Vec<(String, i64)> = self
                            .tracked_obj_fields
                            .iter()
                            .filter(|(c, o)| {
                                crate::mir::root_ancestor_class(c.as_str(), self.layouts) == wcls
                                    && (o.abs_diff(woff) < 8
                                        || (is_any && o.abs_diff(woff + 8) < 8))
                            })
                            .cloned()
                            .collect();
                        for fk in to_bump {
                            let fresh = self.fresh_epoch();
                            field_epochs.insert(fk, fresh);
                        }
                    }
                }
                MidRValue::RuntimeCall {
                    func: name, args, ..
                } if matches!(
                    name.as_str(),
                    "talqor_intrinsic_typed_list_store_ptr"
                        | "talqor_list_set"
                        | "talqor_list_set_f64"
                ) =>
                {
                    let _ = args;
                    handled_precise = true;
                    for b in [
                        EpochBucket::ListData,
                        EpochBucket::ListDataPtr,
                        EpochBucket::VecData,
                        EpochBucket::AnyHeap,
                    ] {
                        let fresh = self.fresh_epoch();
                        epochs.insert(b, fresh);
                    }
                }
                MidRValue::RuntimeCall {
                    func: name, args, ..
                } if matches!(
                    name.as_str(),
                    "talqor_raise" | "talqor_null_obj_error" | "talqor_negative_repeat_error"
                ) || Self::is_flat_leaf_arc_release(name, args) =>
                {
                    handled_precise = true;
                    let fresh = self.fresh_epoch();
                    epochs.insert(EpochBucket::AnyHeap, fresh);
                }
                _ => {}
            }

            if !handled_precise {
                let clobber = clobbered_regions(rvalue, self.func, self.layouts, self.summaries);
                match &clobber {
                    ClobberSet::None => {}
                    ClobberSet::AllHeap => {
                        for bucket in ALL_BUCKETS {
                            let fresh = self.fresh_epoch();
                            epochs.insert(bucket, fresh);
                        }
                        field_epochs.clear();
                    }
                    ClobberSet::Regions(regs) => {
                        for bucket in ALL_BUCKETS {
                            let affected = if bucket == EpochBucket::Stack {
                                regs.iter().any(|r| {
                                    matches!(r, MidMemoryRegion::Stack(_) | MidMemoryRegion::AnyHeap)
                                })
                            } else {
                                clobber_affects(&clobber, &bucket_region_probe(bucket))
                            };
                            if affected {
                                let fresh = self.fresh_epoch();
                                epochs.insert(bucket, fresh);
                                if bucket == EpochBucket::ObjField {
                                    field_epochs.clear();
                                }
                            }
                        }
                    }
                }
            }
            if is_release_or_gc(rvalue, self.summaries) {
                self.gc_epoch = self.fresh_epoch();
            }
        }

        let end_gc = self.gc_epoch;
        let children = self.dom.children[block_id as usize].clone();
        for child in children {
            self.visit_block(
                child,
                Some(block_id),
                epochs.clone(),
                field_epochs.clone(),
                end_gc,
            );
        }

        for id in added_leaders {
            self.leader_map.remove(&id);
        }
        debug_assert_eq!(self.leader_map.len(), saved_leaders_len);
        self.gc_epoch = saved_gc;
        self.load_scopes.pop();
        self.expr_scopes.pop();
    }

    fn expr_key(&self, rvalue: &MidRValue, res_ty: &TyKind) -> Option<GvnExprKey> {
        match rvalue {
            MidRValue::BinaryOp(op, l, r, _) => {
                // Allow dominator-scoped GVN on safe/pure ops; skip potentially-trapping Div/Mod
                // to avoid cross-effect reordering assumptions if later passes move instructions.
                if compute_mid_effect(rvalue).requires_token() {
                    return None;
                }
                let mut lk = self.canonical_key(l);
                let mut rk = self.canonical_key(r);
                let mut lt = l.ty.clone();
                let mut rt = r.ty.clone();
                let is_comm = matches!(
                    op,
                    BinaryOp::Add
                        | BinaryOp::Mul
                        | BinaryOp::BitAnd
                        | BinaryOp::BitOr
                        | BinaryOp::BitXor
                        | BinaryOp::And
                        | BinaryOp::Or
                        | BinaryOp::Eq
                        | BinaryOp::Ne
                        | BinaryOp::StrictEq
                );
                // Avoid commuting `Float64` `Add`/`Mul` to stay NaN-payload-exact.
                let float_arith = matches!(op, BinaryOp::Add | BinaryOp::Mul)
                    && (lt == TyKind::Float64 || rt == TyKind::Float64);
                if is_comm && !float_arith && (lk > rk || (lk == rk && format!("{lt:?}") > format!("{rt:?}")))
                {
                    std::mem::swap(&mut lk, &mut rk);
                    std::mem::swap(&mut lt, &mut rt);
                }
                Some(GvnExprKey::Binary {
                    op: *op,
                    left: lk,
                    right: rk,
                    left_ty: lt,
                    right_ty: rt,
                    res_ty: res_ty.clone(),
                })
            }
            MidRValue::UnaryOp(op, v, _) => Some(GvnExprKey::Unary {
                op: *op,
                operand: self.canonical_key(v),
                op_ty: v.ty.clone(),
                res_ty: res_ty.clone(),
            }),
            MidRValue::RuntimeCall { func, args, .. }
                if classify_runtime_call(func) == RuntimeEffect::Pure =>
            {
                Some(GvnExprKey::PureRuntime {
                    func: func.clone(),
                    args: args.iter().map(|a| self.canonical_key(a)).collect(),
                    res_ty: res_ty.clone(),
                })
            }
            _ => None,
        }
    }

    fn load_key(
        &self,
        rvalue: &MidRValue,
        res_ty: &TyKind,
    ) -> Option<(GvnLoadKey, MidMemoryRegion, i64, bool)> {
        match rvalue {
            MidRValue::Memory(MidMemoryOp::Load { address, alias, .. }) => Some((
                GvnLoadKey {
                    kind: LoadKind::MidLoad,
                    base: self.canonical_load_base_key(address),
                    index_or_offset: None,
                    epoch: 0,
                    gc_epoch: 0,
                    res_ty: res_ty.clone(),
                },
                alias_class_to_region(*alias),
                0,
                false,
            )),
            MidRValue::RuntimeCall { func, args, .. } => match func.as_str() {
                "talqor_intrinsic_mem_load_i64" | "talqor_intrinsic_mem_load_f64"
                    if args.len() >= 3 =>
                {
                    let off = operand_const_int(&args[1]);
                    let check_mode = operand_const_int(&args[2])?;
                    let region = obj_field_region_for_base(self.func, &args[0], off, self.layouts);
                    let is_header = !matches!(region, MidMemoryRegion::ObjField { .. })
                        || off.is_none_or(|o| o < 24);
                    let kind = if func == "talqor_intrinsic_mem_load_i64" {
                        LoadKind::MemLoadI64
                    } else {
                        LoadKind::MemLoadF64
                    };
                    Some((
                        GvnLoadKey {
                            kind,
                            base: self.canonical_load_base_key(&args[0]),
                            index_or_offset: Some(self.canonical_key(&args[1])),
                            epoch: 0,
                            gc_epoch: 0,
                            res_ty: res_ty.clone(),
                        },
                        region,
                        check_mode,
                        is_header,
                    ))
                }
                "talqor_intrinsic_list_len_known" | "talqor_list_len" if !args.is_empty() => Some((
                    GvnLoadKey {
                        kind: LoadKind::ListLen,
                        base: self.canonical_load_base_key(&args[0]),
                        index_or_offset: None,
                        epoch: 0,
                        gc_epoch: 0,
                        res_ty: res_ty.clone(),
                    },
                    MidMemoryRegion::ListLen,
                    0,
                    false,
                )),
                "talqor_intrinsic_vector_len_known" | "talqor_vec_len" if !args.is_empty() => Some((
                    GvnLoadKey {
                        kind: LoadKind::VecLen,
                        base: self.canonical_load_base_key(&args[0]),
                        index_or_offset: None,
                        epoch: 0,
                        gc_epoch: 0,
                        res_ty: res_ty.clone(),
                    },
                    MidMemoryRegion::VecLen,
                    0,
                    false,
                )),
                "talqor_intrinsic_typed_list_load_i64" | "talqor_intrinsic_typed_list_load_f64"
                    if args.len() >= 3 =>
                {
                    let check_mode = operand_const_int(&args[2])?;
                    let kind = if func == "talqor_intrinsic_typed_list_load_i64" {
                        LoadKind::TypedListLoadI64
                    } else {
                        LoadKind::TypedListLoadF64
                    };
                    Some((
                        GvnLoadKey {
                            kind,
                            base: self.canonical_load_base_key(&args[0]),
                            index_or_offset: Some(self.canonical_key(&args[1])),
                            epoch: 0,
                            gc_epoch: 0,
                            res_ty: res_ty.clone(),
                        },
                        MidMemoryRegion::ListData,
                        check_mode,
                        false,
                    ))
                }
                _ => None,
            },
            _ => None,
        }
    }
}

pub fn run_mid_gvn(
    func: &mut MidFunction,
    layouts: &BTreeMap<String, MirTypeLayout>,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    if func.blocks.is_empty() {
        return false;
    }
    let cfg = MidCfg::compute(func);
    let dom = MidDomTree::compute(&cfg);
    let mut state = GvnState {
        func,
        cfg: &cfg,
        dom: &dom,
        layouts,
        summaries,
        expr_scopes: Vec::new(),
        load_scopes: Vec::new(),
        leader_map: HashMap::new(),
        tracked_obj_fields: HashSet::new(),
        next_epoch: 1,
        gc_epoch: 1,
        replacements: Vec::new(),
    };
    let initial_epochs: HashMap<EpochBucket, u64> = ALL_BUCKETS.into_iter().map(|b| (b, 1)).collect();
    state.visit_block(0, None, initial_epochs, HashMap::new(), 1);
    let replacements = state.replacements;
    if replacements.is_empty() {
        return false;
    }
    let mut applied = false;
    for (block_id, i_idx, leader) in replacements {
        let inst = &mut func.blocks[block_id as usize].instructions[i_idx];
        let leader_ty = func.values[leader as usize].ty.clone();
        if leader_ty == inst.ty {
            inst.rvalue = MidRValue::Use(MidOperand::value(leader, leader_ty));
            applied = true;
        }
    }
    if !applied {
        return false;
    }
    rebuild_tables_and_effects(func);
    true
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::*;
    use crate::mir::{
        MirBlock, MirFieldLayout, MirFuncSig, MirFunction, MirLocal, MirOperand, MirRValue,
        MirStmt, MirTerminator,
    };

    #[test]
    fn gvn_eliminates_list_len_across_typed_store_but_not_vtable_across_release() {
        let mir = MirFunction {
            name: "gvn_regions".into(),
            sig: MirFuncSig {
                params: vec![TyKind::list_of(TyKind::Int64), TyKind::Class("Node".into())],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "xs".into(), ty: TyKind::list_of(TyKind::Int64) },
                MirLocal { id: 1, name: "obj".into(), ty: TyKind::Class("Node".into()) },
                MirLocal { id: 2, name: "n1".into(), ty: TyKind::Int64 },
                MirLocal { id: 3, name: "a0".into(), ty: TyKind::Int64 },
                MirLocal { id: 4, name: "n2".into(), ty: TyKind::Int64 },
                MirLocal { id: 5, name: "vt1".into(), ty: TyKind::Int64 },
                MirLocal { id: 6, name: "a1".into(), ty: TyKind::Int64 },
                MirLocal { id: 7, name: "vt2".into(), ty: TyKind::Int64 },
                MirLocal { id: 8, name: "out".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(2, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_list_len_known".into(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::list_of(TyKind::Int64)],
                        ret_ty: TyKind::Int64,
                    }),
                    MirStmt::Assign(3, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_typed_list_store_i64".into(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(0), MirOperand::ConstInt(9), MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::Int64; 4],
                        ret_ty: TyKind::Void,
                    }),
                    MirStmt::Assign(4, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_list_len_known".into(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::list_of(TyKind::Int64)],
                        ret_ty: TyKind::Int64,
                    }),
                    MirStmt::Assign(5, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".into(),
                        args: vec![MirOperand::Local(1), MirOperand::ConstInt(16), MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Int64,
                    }),
                    MirStmt::Assign(6, MirRValue::RuntimeCall {
                        func: "talqor_arc_release".into(),
                        args: vec![MirOperand::ConstInt(crate::runtime::TAG_OBJECT), MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::Int64; 2],
                        ret_ty: TyKind::Void,
                    }),
                    MirStmt::Assign(7, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".into(),
                        args: vec![MirOperand::Local(1), MirOperand::ConstInt(16), MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Int64,
                    }),
                    MirStmt::Assign(8, MirRValue::BinaryOp(BinaryOp::Add, MirOperand::Local(4), MirOperand::Local(7), TyKind::Int64)),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(8))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let mut mid = MidFunction::from_mir(&mir).unwrap();
        assert!(run_mid_gvn(&mut mid, &BTreeMap::new(), &BTreeMap::new()));
        mid.verify().unwrap();
        assert!(matches!(mid.blocks[0].instructions[2].rvalue, MidRValue::Use(_)));
        assert!(matches!(mid.blocks[0].instructions[5].rvalue, MidRValue::RuntimeCall { .. }));
    }

    #[test]
    fn gvn_preserves_unmodified_class_field_across_recursive_call_using_field_write_summary() {
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "State".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "State".into(),
                type_id: 30,
                is_structure: false,
                header_bytes: 24,
                num_slots: 2,
                byte_size: 40,
                flags: 0,
                slot_tags: vec![crate::runtime::TAG_LIST, crate::runtime::TAG_INT],
                fields: vec![
                    crate::mir::MirFieldLayout {
                        name: "v".into(),
                        ty: TyKind::list_of(TyKind::Int64),
                        field_idx: 0,
                        slot_offset: 0,
                        num_slots: 1,
                        byte_offset: 24,
                        storage: MirFieldStorageKind::ArcPtr {
                            tag: crate::runtime::TAG_LIST,
                        },
                    },
                    crate::mir::MirFieldLayout {
                        name: "count".into(),
                        ty: TyKind::Int64,
                        field_idx: 1,
                        slot_offset: 1,
                        num_slots: 1,
                        byte_offset: 32,
                        storage: MirFieldStorageKind::ScalarI64,
                    },
                ],
            },
        );
        let st_ty = TyKind::Class("State".into());
        let list_ty = TyKind::list_of(TyKind::Int64);
        let mir = MirFunction {
            name: "rec_step".into(),
            sig: MirFuncSig {
                params: vec![st_ty.clone()],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "self".into(), ty: st_ty },
                MirLocal { id: 1, name: "v1".into(), ty: list_ty.clone() },
                MirLocal { id: 2, name: "a".into(), ty: TyKind::Int64 },
                MirLocal { id: 3, name: "v2".into(), ty: list_ty },
                MirLocal { id: 4, name: "c1".into(), ty: TyKind::Int64 },
                MirLocal { id: 5, name: "c2".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(1, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".into(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(24), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Int64,
                    }),
                    MirStmt::Assign(4, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".into(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(32), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Int64,
                    }),
                    MirStmt::Assign(2, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_store_i64".into(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(32), MirOperand::ConstInt(7), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64; 4],
                        ret_ty: TyKind::Void,
                    }),
                    MirStmt::Assign(2, MirRValue::Call {
                        func: "rec_step".into(),
                        args: vec![MirOperand::Local(0)],
                        ret_ty: TyKind::Int64,
                    }),
                    MirStmt::Assign(3, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".into(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(24), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Int64,
                    }),
                    MirStmt::Assign(5, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".into(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(32), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Int64,
                    }),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(5))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::from([1, 3]),
        };
        let module = crate::mir::MirModule {
            functions: vec![mir.clone()],
            externs: vec![],
            type_layouts: layouts.clone(),
        };
        let summaries = super::super::call_summary::analyze_module_summaries(&module);
        let mut mid = MidFunction::from_mir(&mir).unwrap();
        assert!(run_mid_gvn(&mut mid, &layouts, &summaries));
        mid.verify().unwrap();
        // Unmodified `(State, 24)` (`self.v`) is CSE'd across both store to `+32` and recursive call.
        assert!(matches!(mid.blocks[0].instructions[4].rvalue, MidRValue::Use(_)));
        // Modified `(State, 32)` (`self.count`) is NOT CSE'd.
        assert!(matches!(mid.blocks[0].instructions[5].rvalue, MidRValue::RuntimeCall { .. }));
    }

    #[test]
    fn gvn_invalidates_erased_and_any_heap_loads_on_concrete_store_while_preserving_disjoint_field() {
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "State".to_string(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "State".into(),
                type_id: 30,
                is_structure: false,
                header_bytes: 24,
                num_slots: 2,
                byte_size: 40,
                flags: 0,
                slot_tags: vec![crate::runtime::TAG_INT, crate::runtime::TAG_INT],
                fields: vec![
                    MirFieldLayout {
                        name: "a".into(),
                        ty: TyKind::Int64,
                        field_idx: 0,
                        slot_offset: 0,
                        num_slots: 1,
                        byte_offset: 24,
                        storage: MirFieldStorageKind::ScalarI64,
                    },
                    MirFieldLayout {
                        name: "b".into(),
                        ty: TyKind::Int64,
                        field_idx: 1,
                        slot_offset: 1,
                        num_slots: 1,
                        byte_offset: 32,
                        storage: MirFieldStorageKind::ScalarI64,
                    },
                ],
            },
        );
        let st_ty = TyKind::Class("State".into());
        let erased_ty = TyKind::Class("Unknown".into());
        let helper = MirFunction {
            name: "write_b".into(),
            sig: MirFuncSig {
                params: vec![st_ty.clone()],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "s".into(), ty: st_ty.clone() },
                MirLocal { id: 1, name: "t".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_store_i64".into(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(32),
                            MirOperand::ConstInt(99),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64; 4],
                        ret_ty: TyKind::Void,
                    },
                )],
                terminator: Some(MirTerminator::Return(MirOperand::ConstInt(0))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let mir = MirFunction {
            name: "check_erased".into(),
            sig: MirFuncSig {
                params: vec![st_ty.clone(), erased_ty.clone(), TyKind::Int64],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "s".into(), ty: st_ty },
                MirLocal { id: 1, name: "erased".into(), ty: erased_ty },
                MirLocal { id: 2, name: "raw".into(), ty: TyKind::Int64 },
                MirLocal { id: 3, name: "a1".into(), ty: TyKind::Int64 },
                MirLocal { id: 4, name: "e1".into(), ty: TyKind::Int64 },
                MirLocal { id: 5, name: "r1".into(), ty: TyKind::Int64 },
                MirLocal { id: 6, name: "tmp".into(), ty: TyKind::Int64 },
                MirLocal { id: 7, name: "a2".into(), ty: TyKind::Int64 },
                MirLocal { id: 8, name: "e2".into(), ty: TyKind::Int64 },
                MirLocal { id: 9, name: "r2".into(), ty: TyKind::Int64 },
                MirLocal { id: 10, name: "e3".into(), ty: TyKind::Int64 },
                MirLocal { id: 11, name: "a3".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    // 0: concrete (State, 24)
                    MirStmt::Assign(3, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".into(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(24), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Int64,
                    }),
                    // 1: non-concrete ObjField (Unknown, 32)
                    MirStmt::Assign(4, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".into(),
                        args: vec![MirOperand::Local(1), MirOperand::ConstInt(32), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Int64,
                    }),
                    // 2: AnyHeap (raw i64 ptr, 32)
                    MirStmt::Assign(5, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".into(),
                        args: vec![MirOperand::Local(2), MirOperand::ConstInt(32), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Int64,
                    }),
                    // 3: concrete store to (State, 32)
                    MirStmt::Assign(6, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_store_i64".into(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(32), MirOperand::ConstInt(7), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64; 4],
                        ret_ty: TyKind::Void,
                    }),
                    // 4: disjoint concrete (State, 24) -> MUST CSE
                    MirStmt::Assign(7, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".into(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(24), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Int64,
                    }),
                    // 5: non-concrete ObjField -> MUST NOT CSE across concrete store
                    MirStmt::Assign(8, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".into(),
                        args: vec![MirOperand::Local(1), MirOperand::ConstInt(32), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Int64,
                    }),
                    // 6: AnyHeap -> MUST NOT CSE across concrete store
                    MirStmt::Assign(9, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".into(),
                        args: vec![MirOperand::Local(2), MirOperand::ConstInt(32), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Int64,
                    }),
                    // 7: call writing concrete (State, 32)
                    MirStmt::Assign(6, MirRValue::Call {
                        func: "write_b".into(),
                        args: vec![MirOperand::Local(0)],
                        ret_ty: TyKind::Int64,
                    }),
                    // 8: non-concrete ObjField -> MUST NOT CSE across call writing (State, 32)
                    MirStmt::Assign(10, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".into(),
                        args: vec![MirOperand::Local(1), MirOperand::ConstInt(32), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Int64,
                    }),
                    // 9: disjoint concrete (State, 24) -> MUST STILL CSE across call
                    MirStmt::Assign(11, MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".into(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(24), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Int64,
                    }),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(11))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let module = crate::mir::MirModule {
            functions: vec![helper, mir.clone()],
            externs: vec![],
            type_layouts: layouts.clone(),
        };
        let summaries = super::super::call_summary::analyze_module_summaries(&module);
        let mut mid = MidFunction::from_mir(&mir).unwrap();
        assert!(run_mid_gvn(&mut mid, &layouts, &summaries));
        mid.verify().unwrap();
        assert!(matches!(mid.blocks[0].instructions[4].rvalue, MidRValue::Use(_)));
        assert!(matches!(mid.blocks[0].instructions[5].rvalue, MidRValue::RuntimeCall { .. }));
        assert!(matches!(mid.blocks[0].instructions[6].rvalue, MidRValue::RuntimeCall { .. }));
        assert!(matches!(mid.blocks[0].instructions[8].rvalue, MidRValue::RuntimeCall { .. }));
        assert!(matches!(mid.blocks[0].instructions[9].rvalue, MidRValue::Use(_)));
    }

    #[test]
    fn gvn_preserves_field_load_across_readonly_diamond_but_invalidates_on_store_or_release() {
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "Board".to_string(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Board".into(),
                type_id: 31,
                is_structure: false,
                header_bytes: 24,
                num_slots: 2,
                byte_size: 40,
                flags: 0,
                slot_tags: vec![crate::runtime::TAG_LIST, crate::runtime::TAG_INT],
                fields: vec![
                    MirFieldLayout {
                        name: "piles".into(),
                        ty: TyKind::list_of(TyKind::Int64),
                        field_idx: 0,
                        slot_offset: 0,
                        num_slots: 1,
                        byte_offset: 24,
                        storage: MirFieldStorageKind::ArcPtr {
                            tag: crate::runtime::TAG_LIST,
                        },
                    },
                    MirFieldLayout {
                        name: "sz".into(),
                        ty: TyKind::Int64,
                        field_idx: 1,
                        slot_offset: 1,
                        num_slots: 1,
                        byte_offset: 32,
                        storage: MirFieldStorageKind::ScalarI64,
                    },
                ],
            },
        );
        let board_ty = TyKind::Class("Board".into());
        let list_ty = TyKind::list_of(TyKind::Int64);

        let build_diamond = |branch_extra: Option<MirStmt>| MirFunction {
            name: "diamond_load".into(),
            sig: MirFuncSig {
                params: vec![board_ty.clone(), TyKind::Bool],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "self".into(), ty: board_ty.clone() },
                MirLocal { id: 1, name: "flag".into(), ty: TyKind::Bool },
                MirLocal { id: 2, name: "p1".into(), ty: list_ty.clone() },
                MirLocal { id: 3, name: "sz".into(), ty: TyKind::Int64 },
                MirLocal { id: 4, name: "c".into(), ty: TyKind::Bool },
                MirLocal { id: 5, name: "p2".into(), ty: list_ty.clone() },
                MirLocal { id: 6, name: "tmp".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![
                // b0 (`idom`): loads `self.piles` into `p1`, branches on `flag`.
                MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_load_i64".into(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(24),
                                MirOperand::ConstInt(1),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Int64,
                        },
                    )],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(1),
                        then_block: 1,
                        else_block: 2,
                    }),
                },
                // b1 (short-circuit `then` arm): read-only load of `self.sz` (+ optional extra stmt).
                MirBlock {
                    id: 1,
                    stmts: {
                        let mut stmts = vec![
                            MirStmt::Assign(
                                3,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_mem_load_i64".into(),
                                    args: vec![
                                        MirOperand::Local(0),
                                        MirOperand::ConstInt(32),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: vec![TyKind::Int64; 3],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                4,
                                MirRValue::BinaryOp(
                                    BinaryOp::Gt,
                                    MirOperand::Local(3),
                                    MirOperand::ConstInt(0),
                                    TyKind::Bool,
                                ),
                            ),
                        ];
                        if let Some(extra) = branch_extra {
                            stmts.push(extra);
                        }
                        stmts
                    },
                    terminator: Some(MirTerminator::Goto(3)),
                },
                // b2 (short-circuit `else` arm): pure constant `false`.
                MirBlock {
                    id: 2,
                    stmts: vec![MirStmt::Assign(4, MirRValue::Use(MirOperand::ConstBool(false)))],
                    terminator: Some(MirTerminator::Goto(3)),
                },
                // b3 (merge block): reloads `self.piles` into `p2`.
                MirBlock {
                    id: 3,
                    stmts: vec![
                        MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_mem_load_i64".into(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::ConstInt(24),
                                    MirOperand::ConstInt(1),
                                ],
                                arg_types: vec![TyKind::Int64; 3],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            6,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_list_len_known".into(),
                                args: vec![MirOperand::Local(5)],
                                arg_types: vec![list_ty.clone()],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(6))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::from([2, 5]),
        };

        // 1. Read-only diamond: `b3`'s `self.piles` MUST CSE to `b0`'s `p1`.
        let mut ro_mid = MidFunction::from_mir(&build_diamond(None)).unwrap();
        assert!(run_mid_gvn(&mut ro_mid, &layouts, &BTreeMap::new()));
        ro_mid.verify().unwrap();
        assert!(matches!(ro_mid.blocks[3].instructions[0].rvalue, MidRValue::Use(_)));

        // 2. Diamond with store to `self.piles` in `b1`: MUST NOT CSE in `b3`.
        let store_extra = MirStmt::Assign(
            6,
            MirRValue::RuntimeCall {
                func: "talqor_intrinsic_mem_store_i64".into(),
                args: vec![
                    MirOperand::Local(0),
                    MirOperand::ConstInt(24),
                    MirOperand::ConstInt(0),
                    MirOperand::ConstInt(1),
                ],
                arg_types: vec![TyKind::Int64; 4],
                ret_ty: TyKind::Void,
            },
        );
        let mut store_mid = MidFunction::from_mir(&build_diamond(Some(store_extra))).unwrap();
        assert!(!run_mid_gvn(&mut store_mid, &layouts, &BTreeMap::new()));
        assert!(matches!(
            store_mid.blocks[3].instructions[0].rvalue,
            MidRValue::RuntimeCall { .. }
        ));

        // 3. Diamond with `talqor_arc_release` in `b1`: MUST NOT CSE in `b3`.
        let rel_extra = MirStmt::Assign(
            6,
            MirRValue::RuntimeCall {
                func: "talqor_arc_release".into(),
                args: vec![
                    MirOperand::ConstInt(crate::runtime::TAG_LIST),
                    MirOperand::Local(2),
                ],
                arg_types: vec![TyKind::Int64, list_ty.clone()],
                ret_ty: TyKind::Void,
            },
        );
        let mut rel_mid = MidFunction::from_mir(&build_diamond(Some(rel_extra))).unwrap();
        assert!(!run_mid_gvn(&mut rel_mid, &layouts, &BTreeMap::new()));
        assert!(matches!(
            rel_mid.blocks[3].instructions[0].rvalue,
            MidRValue::RuntimeCall { .. }
        ));
    }

    #[test]
    fn gvn_preserves_disjoint_class_field_across_diamond_with_copy_alias_raise_and_other_class_store() {
        let mut layouts = BTreeMap::new();
        let disk_ty = TyKind::Class("Disk".into());
        let list_ty = TyKind::list_of(TyKind::nullable(disk_ty.clone()));
        let towers_ty = TyKind::Class("Towers".into());
        layouts.insert(
            "Towers".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Towers".into(),
                type_id: 51,
                is_structure: false,
                header_bytes: 24,
                num_slots: 1,
                byte_size: 32,
                flags: 0,
                slot_tags: vec![crate::runtime::TAG_LIST],
                fields: vec![MirFieldLayout {
                    name: "piles".into(),
                    ty: list_ty.clone(),
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 1,
                    byte_offset: 24,
                    storage: MirFieldStorageKind::ArcPtr {
                        tag: crate::runtime::TAG_LIST,
                    },
                }],
            },
        );
        layouts.insert(
            "Disk".into(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Disk".into(),
                type_id: 52,
                is_structure: false,
                header_bytes: 24,
                num_slots: 2,
                byte_size: 40,
                flags: 0,
                slot_tags: vec![crate::runtime::TAG_INT, crate::runtime::TAG_OBJECT],
                fields: vec![
                    MirFieldLayout {
                        name: "size".into(),
                        ty: TyKind::Int64,
                        field_idx: 0,
                        slot_offset: 0,
                        num_slots: 1,
                        byte_offset: 24,
                        storage: MirFieldStorageKind::ScalarI64,
                    },
                    MirFieldLayout {
                        name: "next".into(),
                        ty: TyKind::nullable(disk_ty.clone()),
                        field_idx: 1,
                        slot_offset: 1,
                        num_slots: 1,
                        byte_offset: 32,
                        storage: MirFieldStorageKind::ArcPtr {
                            tag: crate::runtime::TAG_OBJECT,
                        },
                    },
                ],
            },
        );

        let mir = MirFunction {
            name: "towers_diamond_copy_alias".into(),
            sig: MirFuncSig {
                params: vec![towers_ty.clone(), disk_ty.clone(), TyKind::Bool],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "self".into(), ty: towers_ty.clone() },
                MirLocal { id: 1, name: "disk".into(), ty: disk_ty },
                MirLocal { id: 2, name: "is_empty".into(), ty: TyKind::Bool },
                MirLocal { id: 3, name: "s_copy0".into(), ty: towers_ty.clone() },
                MirLocal { id: 4, name: "s_copy1".into(), ty: towers_ty.clone() },
                MirLocal { id: 5, name: "piles0".into(), ty: list_ty.clone() },
                MirLocal { id: 6, name: "err_msg".into(), ty: TyKind::String },
                MirLocal { id: 7, name: "s_copy2".into(), ty: towers_ty },
                MirLocal { id: 8, name: "piles1".into(), ty: list_ty.clone() },
                MirLocal { id: 9, name: "out".into(), ty: TyKind::Int64 },
                MirLocal { id: 10, name: "tmp".into(), ty: TyKind::Void },
            ],
            blocks: vec![
                // b0: `s_copy0 = Use(self); s_copy1 = Use(s_copy0); piles0 = mem_load(s_copy1, 24)`
                MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(0))),
                        MirStmt::Assign(4, MirRValue::Use(MirOperand::Local(3))),
                        MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_mem_load_i64".into(),
                                args: vec![
                                    MirOperand::Local(4),
                                    MirOperand::ConstInt(24),
                                    MirOperand::ConstInt(1),
                                ],
                                arg_types: vec![TyKind::Int64; 3],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(2),
                        then_block: 1,
                        else_block: 2,
                    }),
                },
                // b1 (cold raise arm): `string_lit + talqor_raise + talqor_arc_release(TAG_STRING)`.
                MirBlock {
                    id: 1,
                    stmts: vec![
                        MirStmt::Assign(6, MirRValue::StringLit("empty".into())),
                        MirStmt::Assign(
                            10,
                            MirRValue::RuntimeCall {
                                func: "talqor_raise".into(),
                                args: vec![MirOperand::Local(6)],
                                arg_types: vec![TyKind::String],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            10,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".into(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_STRING),
                                    MirOperand::Local(6),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::String],
                                ret_ty: TyKind::Void,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::Goto(3)),
                },
                // b2 (hot pop arm): `obj_store_ptr(Disk+32) + typed_list_store_ptr(piles0, 0, ...)`.
                MirBlock {
                    id: 2,
                    stmts: vec![
                        MirStmt::Assign(
                            10,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_obj_store_ptr".into(),
                                args: vec![
                                    MirOperand::Local(1),
                                    MirOperand::ConstInt(32),
                                    MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                    MirOperand::ConstInt(0),
                                    MirOperand::ConstInt(crate::runtime::ARC_STORE_FLAG_SKIP_RELEASE_OLD),
                                    MirOperand::ConstInt(1),
                                ],
                                arg_types: vec![TyKind::Int64; 6],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            10,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_typed_list_store_ptr".into(),
                                args: vec![
                                    MirOperand::Local(5),
                                    MirOperand::ConstInt(0),
                                    MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                    MirOperand::ConstInt(0),
                                    MirOperand::ConstInt(crate::runtime::ARC_STORE_FLAG_SKIP_RELEASE_OLD),
                                    MirOperand::ConstInt(2),
                                ],
                                arg_types: vec![TyKind::Int64; 6],
                                ret_ty: TyKind::Void,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::Goto(3)),
                },
                // b3 (merge): `s_copy2 = Use(s_copy0); piles1 = mem_load(s_copy2, 24)` -> CSEs to `piles0`!
                MirBlock {
                    id: 3,
                    stmts: vec![
                        MirStmt::Assign(7, MirRValue::Use(MirOperand::Local(3))),
                        MirStmt::Assign(
                            8,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_mem_load_i64".into(),
                                args: vec![
                                    MirOperand::Local(7),
                                    MirOperand::ConstInt(24),
                                    MirOperand::ConstInt(1),
                                ],
                                arg_types: vec![TyKind::Int64; 3],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            9,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_list_len_known".into(),
                                args: vec![MirOperand::Local(8)],
                                arg_types: vec![list_ty],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(9))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::from([3, 4, 5, 7, 8]),
        };

        let mut mid = MidFunction::from_mir(&mir).unwrap();
        assert!(run_mid_gvn(&mut mid, &layouts, &BTreeMap::new()));
        mid.verify().unwrap();
        // `b3`'s `piles1` (`instructions[1]`) MUST CSE to `b0`'s `piles0`.
        assert!(matches!(
            mid.blocks[3].instructions[1].rvalue,
            MidRValue::Use(_)
        ));
    }
}
