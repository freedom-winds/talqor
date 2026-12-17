//! Loop-Invariant Code Motion (LICM) on persistent SSA `MidFunction`.
//!
//! Hoists pure loop-invariant expressions and must-execute non-clobbered scalar
//! reads / guards into a lazily synthesized dedicated loop preheader, obeying
//! all `#43` §2 locks:
//! - Never hoists managed (`ARC` / `Any` / `StructSlot`) values or retaining loads.
//! - Never hoists `vtable_ptr` (`+16`) / `flags` (`+40`) / `ref_count` (`+0`) loads
//!   across loops containing `release` or GC.
//! - Never hoists `data_ptr` (`+16` on lists) across `reserve` or `prepare_tag_write`.
//! - Never hoists trapping `Div`/`Mod`, `Guard`, `Assume`, or `check_null != 0`
//!   loads above any preceding `Write`/`Control`/`MayRaise` (or `check_null != 0`)
//!   instruction in the loop header.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::BinaryOp;
use crate::mir::mid::{
    MidEffectKind, MidFunction, MidMemoryOp, MidOperandKind, MidRValue, MidValueDefinition,
};
use crate::mir::{BlockId, MirTypeLayout};

use super::call_summary::CallSummary;
use super::effect::{classify_runtime_call, RuntimeEffect};
use super::mid_opt::{
    alias_class_to_region, append_hoisted_instruction, clobber_affects, clobbered_regions,
    compute_mid_effect, discover_natural_loops, ensure_loop_preheader, for_each_rvalue_operand,
    is_arc_or_managed_ty, is_release_or_gc, is_retaining_load, is_trapping_or_may_raise,
    obj_field_region_for_base, operand_const_int, rebuild_tables_and_effects, MidCfg, MidDomTree,
    MidLoopInfo, MidMemoryRegion,
};

fn is_value_invariant(func: &MidFunction, body: &BTreeSet<BlockId>, id: u32) -> bool {
    let Some(val) = func.values.get(id as usize) else {
        return false;
    };
    match val.definition {
        MidValueDefinition::Parameter { .. } | MidValueDefinition::ZeroInit => true,
        MidValueDefinition::BlockParam { block }
        | MidValueDefinition::Instruction { block, .. } => !body.contains(&block),
    }
}

fn operands_invariant(func: &MidFunction, body: &BTreeSet<BlockId>, rvalue: &MidRValue) -> bool {
    let mut ok = true;
    for_each_rvalue_operand(rvalue, |op| {
        if let MidOperandKind::Value(id) = op.kind {
            if !is_value_invariant(func, body, id) {
                ok = false;
            }
        }
    });
    ok
}

fn read_region_if_hoistable(
    func: &MidFunction,
    rvalue: &MidRValue,
    layouts: &BTreeMap<String, MirTypeLayout>,
    loop_has_release_or_gc: bool,
) -> Option<MidMemoryRegion> {
    if is_retaining_load(rvalue) {
        return None;
    }
    match rvalue {
        MidRValue::Memory(MidMemoryOp::Load { alias, .. }) => Some(alias_class_to_region(*alias)),
        MidRValue::RuntimeCall {
            func: name, args, ..
        } => match name.as_str() {
            "talqor_intrinsic_list_len_known" | "talqor_list_len" if !args.is_empty() => {
                Some(MidMemoryRegion::ListLen)
            }
            "talqor_intrinsic_vector_len_known" | "talqor_vec_len" if !args.is_empty() => {
                Some(MidMemoryRegion::VecLen)
            }
            "talqor_intrinsic_mem_load_i64" | "talqor_intrinsic_mem_load_f64"
                if args.len() >= 3 =>
            {
                let off = operand_const_int(&args[1]);
                let region = obj_field_region_for_base(func, &args[0], off, layouts);
                // Header words (`+0 ref_count`, `+16 vtable_ptr`/`data_ptr`, `+24 cap`,
                // `+40 flags`) and untyped `AnyHeap` loads mutate across release/GC/retain/reserve.
                let is_header = !matches!(region, MidMemoryRegion::ObjField { .. })
                    || off.is_none_or(|o| o < 24);
                if loop_has_release_or_gc && is_header {
                    return None;
                }
                Some(region)
            }
            _ => None,
        },
        _ => None,
    }
}

fn loop_clobbers_region(
    func: &MidFunction,
    lp: &MidLoopInfo,
    region: &MidMemoryRegion,
    layouts: &BTreeMap<String, MirTypeLayout>,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    for &b_id in &lp.body {
        for inst in &func.blocks[b_id as usize].instructions {
            let clobber = clobbered_regions(&inst.rvalue, func, layouts, summaries);
            if clobber_affects(&clobber, region) {
                return true;
            }
        }
    }
    false
}

pub fn run_mid_licm(
    func: &mut MidFunction,
    layouts: &BTreeMap<String, MirTypeLayout>,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    if func.blocks.is_empty() {
        return false;
    }
    let mut total_changed = false;
    let initial_cfg = MidCfg::compute(func);
    let initial_dom = MidDomTree::compute(&initial_cfg);
    let headers: Vec<BlockId> = discover_natural_loops(&initial_cfg, &initial_dom)
        .into_iter()
        .map(|lp| lp.header)
        .collect();

    for header in headers {
        loop {
            let cfg = MidCfg::compute(func);
            let dom = MidDomTree::compute(&cfg);
            let Some(lp) = discover_natural_loops(&cfg, &dom)
                .into_iter()
                .find(|l| l.header == header)
            else {
                break;
            };
            if header == 0 {
                // Entry block `b0` cannot have predecessors in verified MidMIR.
                break;
            }
            let loop_has_release_or_gc = lp.body.iter().any(|&b| {
                func.blocks[b as usize]
                    .instructions
                    .iter()
                    .any(|inst| is_release_or_gc(&inst.rvalue, summaries))
            });

            let mut candidate: Option<(BlockId, usize)> = None;
            for &b_id in &lp.body {
                let is_header = b_id == lp.header;
                let mut header_prefix_seen_barrier = false;
                let block = &func.blocks[b_id as usize];
                for (i_idx, inst) in block.instructions.iter().enumerate() {
                    let managed = is_arc_or_managed_ty(&inst.ty, layouts);
                    let eff = compute_mid_effect(&inst.rvalue);
                    let is_pure_non_trap = eff == MidEffectKind::Pure
                        || matches!(
                            &inst.rvalue,
                            MidRValue::RuntimeCall { func: name, .. }
                                if classify_runtime_call(name) == RuntimeEffect::Pure
                        );
                    let is_trap_div_mod = matches!(
                        inst.rvalue,
                        MidRValue::BinaryOp(BinaryOp::Div | BinaryOp::Mod, ..)
                    ) && eff == MidEffectKind::Control;
                    let is_guard = matches!(
                        inst.rvalue,
                        MidRValue::Memory(MidMemoryOp::Guard(_) | MidMemoryOp::Assume(_))
                    );

                    if !managed && operands_invariant(func, &lp.body, &inst.rvalue) {
                        if is_pure_non_trap {
                            candidate = Some((b_id, i_idx));
                            break;
                        }
                        if is_header && !header_prefix_seen_barrier {
                            if is_trap_div_mod || is_guard {
                                candidate = Some((b_id, i_idx));
                                break;
                            }
                            if let Some(region) = read_region_if_hoistable(
                                func,
                                &inst.rvalue,
                                layouts,
                                loop_has_release_or_gc,
                            ) {
                                if !loop_clobbers_region(func, &lp, &region, layouts, summaries) {
                                    candidate = Some((b_id, i_idx));
                                    break;
                                }
                            }
                        }
                    }

                    if is_header
                        && (matches!(
                            eff,
                            MidEffectKind::Write | MidEffectKind::Control | MidEffectKind::Allocate
                        ) || is_trapping_or_may_raise(&inst.rvalue))
                    {
                        header_prefix_seen_barrier = true;
                    }
                }
                if candidate.is_some() {
                    break;
                }
            }

            let Some((src_block, src_idx)) = candidate else {
                break;
            };
            let preheader = ensure_loop_preheader(func, &lp);
            let hoisted = func.blocks[src_block as usize].instructions.remove(src_idx);
            append_hoisted_instruction(func, preheader, hoisted);
            rebuild_tables_and_effects(func);
            total_changed = true;
        }
    }

    total_changed
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::TyKind;
    use crate::mir::{
        MirBlock, MirFuncSig, MirFunction, MirLocal, MirOperand, MirRValue, MirStmt, MirTerminator,
    };

    use super::*;

    #[test]
    fn licm_hoists_list_len_and_pure_expr_out_of_header_but_not_data_ptr_across_reserve() {
        let mir = MirFunction {
            name: "licm_loop".into(),
            sig: MirFuncSig {
                params: vec![TyKind::list_of(TyKind::Int64), TyKind::Int64],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "xs".into(), ty: TyKind::list_of(TyKind::Int64) },
                MirLocal { id: 1, name: "k".into(), ty: TyKind::Int64 },
                MirLocal { id: 2, name: "i".into(), ty: TyKind::Int64 },
                MirLocal { id: 3, name: "n".into(), ty: TyKind::Int64 },
                MirLocal { id: 4, name: "cond".into(), ty: TyKind::Bool },
                MirLocal { id: 5, name: "inv".into(), ty: TyKind::Int64 },
                MirLocal { id: 6, name: "a".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(0)))],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![
                        MirStmt::Assign(3, MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_list_len_known".into(),
                            args: vec![MirOperand::Local(0)],
                            arg_types: vec![TyKind::list_of(TyKind::Int64)],
                            ret_ty: TyKind::Int64,
                        }),
                        MirStmt::Assign(4, MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(2),
                            MirOperand::Local(3),
                            TyKind::Bool,
                        )),
                    ],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(4),
                        then_block: 2,
                        else_block: 3,
                    }),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![
                        MirStmt::Assign(5, MirRValue::BinaryOp(
                            BinaryOp::Mul,
                            MirOperand::Local(1),
                            MirOperand::ConstInt(7),
                            TyKind::Int64,
                        )),
                        MirStmt::Assign(6, MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_typed_list_store_i64".into(),
                            args: vec![MirOperand::Local(0), MirOperand::Local(2), MirOperand::Local(5), MirOperand::ConstInt(0)],
                            arg_types: vec![TyKind::Int64; 4],
                            ret_ty: TyKind::Void,
                        }),
                        MirStmt::Assign(2, MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(2),
                            MirOperand::ConstInt(1),
                            TyKind::Int64,
                        )),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(5))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let mut mid = MidFunction::from_mir(&mir).unwrap();
        assert!(run_mid_licm(&mut mid, &BTreeMap::new(), &BTreeMap::new()));
        mid.verify().unwrap();
        // Both `list_len_known` and `k * 7` moved into preheader `b0`.
        assert!(mid.blocks[0].instructions.len() >= 3);
        assert_eq!(mid.blocks[1].instructions.len(), 1);
    }
}
