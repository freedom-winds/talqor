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

use std::collections::{BTreeMap, HashMap};

use crate::ast::{BinaryOp, UnaryOp};
use crate::hir::TyKind;
use crate::mir::mid::{
    MidFunction, MidMemoryOp, MidOperand, MidOperandKind, MidRValue, MidValueId,
};
use crate::mir::{BlockId, MirTypeLayout};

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

struct GvnState<'a> {
    func: &'a MidFunction,
    cfg: &'a MidCfg,
    dom: &'a MidDomTree,
    layouts: &'a BTreeMap<String, MirTypeLayout>,
    summaries: &'a BTreeMap<String, CallSummary>,
    expr_scopes: Vec<HashMap<GvnExprKey, MidValueId>>,
    load_scopes: Vec<HashMap<GvnLoadKey, GvnLoadEntry>>,
    leader_map: HashMap<MidValueId, MidValueId>,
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

    fn visit_block(&mut self, block_id: BlockId, mut epochs: HashMap<EpochBucket, u64>, gc_ep: u64) {
        self.expr_scopes.push(HashMap::new());
        self.load_scopes.push(HashMap::new());
        let saved_gc = self.gc_epoch;
        self.gc_epoch = gc_ep;
        let saved_leaders_len = self.leader_map.len();
        let mut added_leaders = Vec::new();

        // Bump all region epochs to fresh globally monotonic IDs on any CFG merge.
        if self.cfg.preds[block_id as usize].len() > 1 {
            for bucket in ALL_BUCKETS {
                let fresh = self.fresh_epoch();
                epochs.insert(bucket, fresh);
            }
            self.gc_epoch = self.fresh_epoch();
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

            if !managed
                && !is_retaining_load(&self.func.blocks[block_id as usize].instructions[i_idx].rvalue)
            {
                let expr_opt = self.expr_key(
                    &self.func.blocks[block_id as usize].instructions[i_idx].rvalue,
                    &inst_ty,
                );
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
                    let bucket = bucket_for_region(&region);
                    load_key.epoch = *epochs.get(&bucket).unwrap_or(&0);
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

            let clobber = clobbered_regions(
                &self.func.blocks[block_id as usize].instructions[i_idx].rvalue,
                self.func,
                self.layouts,
                self.summaries,
            );
            match &clobber {
                ClobberSet::None => {}
                ClobberSet::AllHeap => {
                    for bucket in ALL_BUCKETS {
                        let fresh = self.fresh_epoch();
                        epochs.insert(bucket, fresh);
                    }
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
                        }
                    }
                }
            }
            if is_release_or_gc(
                &self.func.blocks[block_id as usize].instructions[i_idx].rvalue,
                self.summaries,
            ) {
                self.gc_epoch = self.fresh_epoch();
            }
        }

        let end_gc = self.gc_epoch;
        let children = self.dom.children[block_id as usize].clone();
        for child in children {
            self.visit_block(child, epochs.clone(), end_gc);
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
                    base: self.canonical_key(address),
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
                            base: self.canonical_key(&args[0]),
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
                        base: self.canonical_key(&args[0]),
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
                        base: self.canonical_key(&args[0]),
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
                            base: self.canonical_key(&args[0]),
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
        next_epoch: 1,
        gc_epoch: 1,
        replacements: Vec::new(),
    };
    let initial_epochs: HashMap<EpochBucket, u64> = ALL_BUCKETS.into_iter().map(|b| (b, 1)).collect();
    state.visit_block(0, initial_epochs, 1);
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
    use crate::mir::{MirBlock, MirFuncSig, MirFunction, MirLocal, MirOperand, MirRValue, MirStmt, MirTerminator};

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
}
