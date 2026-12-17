//! Sparse Conditional Constant Propagation (SCCP) on persistent SSA `MidFunction`.
//!
//! Supports both an analysis-only entry point ([`analyze_mid_sccp`]) and rewrite
//! mode ([`run_mid_sccp`]). Uses `f64::to_bits()` lattice keys (`-0.0 != +0.0`,
//! `NaN` convergence), ADR 0014 §4.1.1 `ZeroInit` semantics, and exact integer
//! `Div`/`Mod` trap preservation.

use std::collections::{BTreeSet, VecDeque};

use crate::ast::{BinaryOp, UnaryOp};
use crate::hir::TyKind;
use crate::mir::mid::{
    MidFunction, MidOperand, MidOperandKind, MidRValue, MidTerminator, MidValueDefinition,
    MidValueId,
};
use crate::mir::{BlockId, MirOperand, MirRValue};

use super::effect::{classify_runtime_call, try_fold_pure_runtime_call, RuntimeEffect};
use super::mid_opt::{
    for_each_rvalue_operand, mid_operand_bits_eq, prune_unreachable_blocks,
    rebuild_tables_and_effects,
};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum MidConst {
    Int(i64),
    FloatBits(u64),
    Bool(bool),
    /// Proven null pointer (`0` / `none`). Used for `==`/`!=` comparison folding;
    /// never materialized directly into `Pointer(_)` operands (`#43` §2).
    NullPtr,
    ImmortalStr(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MidConstLattice {
    Top,
    Const(MidConst),
    Bottom,
}

impl MidConstLattice {
    fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Top, x) | (x, Self::Top) => x.clone(),
            (Self::Const(a), Self::Const(b)) if a == b => Self::Const(a.clone()),
            _ => Self::Bottom,
        }
    }
}

#[derive(Debug, Clone)]
pub struct MidSccpResult {
    pub values: Vec<MidConstLattice>,
    pub executable_edges: BTreeSet<(BlockId, BlockId)>,
    pub executable_blocks: BTreeSet<BlockId>,
}

/// Read-only Wegman-Zadeck SCCP analysis on a verified [`MidFunction`].
pub fn analyze_mid_sccp(func: &MidFunction) -> MidSccpResult {
    let n_values = func.values.len();
    let mut lattice = vec![MidConstLattice::Top; n_values];
    for val in &func.values {
        lattice[val.id as usize] = match val.definition {
            MidValueDefinition::Parameter { .. } => MidConstLattice::Bottom,
            MidValueDefinition::ZeroInit => match &val.ty {
                TyKind::Void => MidConstLattice::Top,
                TyKind::Float64 => MidConstLattice::Const(MidConst::FloatBits(0.0f64.to_bits())),
                TyKind::Bool => MidConstLattice::Const(MidConst::Bool(false)),
                ty if ty.is_pointer() => MidConstLattice::Const(MidConst::NullPtr),
                // `Int64`, `None`, `Any`, and scalar `Nullable` hold raw `0i64` payload word.
                _ => MidConstLattice::Const(MidConst::Int(0)),
            },
            MidValueDefinition::BlockParam { .. } | MidValueDefinition::Instruction { .. } => {
                MidConstLattice::Top
            }
        };
    }

    // Build def -> use adjacency list (block params + instructions + terminators).
    #[derive(Clone, Copy)]
    enum SsaUser {
        BlockParam(BlockId, usize),
        Inst(BlockId, usize),
        Term(BlockId),
    }
    let mut users = vec![Vec::<SsaUser>::new(); n_values];
    for block in &func.blocks {
        for (p_idx, param) in block.params.iter().enumerate() {
            for (_, op) in &param.incoming {
                if let MidOperandKind::Value(id) = op.kind {
                    users[id as usize].push(SsaUser::BlockParam(block.id, p_idx));
                }
            }
        }
        for (i_idx, inst) in block.instructions.iter().enumerate() {
            for_each_rvalue_operand(&inst.rvalue, |op| {
                if let MidOperandKind::Value(id) = op.kind {
                    users[id as usize].push(SsaUser::Inst(block.id, i_idx));
                }
            });
        }
        match &block.terminator {
            MidTerminator::Branch {
                cond:
                    MidOperand {
                        kind: MidOperandKind::Value(id),
                        ..
                    },
                ..
            } => users[*id as usize].push(SsaUser::Term(block.id)),
            _ => {}
        }
    }

    let mut exec_edges = BTreeSet::<(BlockId, BlockId)>::new();
    let mut exec_blocks = BTreeSet::<BlockId>::new();
    let mut cfg_work = VecDeque::<BlockId>::new();
    let mut ssa_work = VecDeque::<MidValueId>::new();

    if !func.blocks.is_empty() {
        exec_blocks.insert(0);
        cfg_work.push_back(0);
    }

    let eval_op = |op: &MidOperand, lat: &[MidConstLattice]| -> MidConstLattice {
        match op.kind {
            MidOperandKind::Value(id) => lat[id as usize].clone(),
            MidOperandKind::ConstInt(v) => MidConstLattice::Const(MidConst::Int(v)),
            MidOperandKind::ConstFloat(v) => MidConstLattice::Const(MidConst::FloatBits(v.to_bits())),
            MidOperandKind::ConstBool(v) => MidConstLattice::Const(MidConst::Bool(v)),
        }
    };

    while !cfg_work.is_empty() || !ssa_work.is_empty() {
        while let Some(b_id) = cfg_work.pop_front() {
            let block = &func.blocks[b_id as usize];
            for (p_idx, _) in block.params.iter().enumerate() {
                if visit_block_param(func, b_id, p_idx, &exec_edges, &eval_op, &mut lattice) {
                    ssa_work.push_back(block.params[p_idx].value);
                }
            }
            for (i_idx, _) in block.instructions.iter().enumerate() {
                if visit_instruction(func, b_id, i_idx, &eval_op, &mut lattice) {
                    ssa_work.push_back(block.instructions[i_idx].result);
                }
            }
            visit_terminator(
                func,
                b_id,
                &eval_op,
                &mut lattice,
                &mut exec_edges,
                &mut exec_blocks,
                &mut cfg_work,
                &mut ssa_work,
            );
        }
        while let Some(val_id) = ssa_work.pop_front() {
            for &user in &users[val_id as usize] {
                match user {
                    SsaUser::BlockParam(b_id, p_idx) if exec_blocks.contains(&b_id) => {
                        if visit_block_param(func, b_id, p_idx, &exec_edges, &eval_op, &mut lattice)
                        {
                            ssa_work.push_back(func.blocks[b_id as usize].params[p_idx].value);
                        }
                    }
                    SsaUser::Inst(b_id, i_idx) if exec_blocks.contains(&b_id) => {
                        if visit_instruction(func, b_id, i_idx, &eval_op, &mut lattice) {
                            ssa_work.push_back(func.blocks[b_id as usize].instructions[i_idx].result);
                        }
                    }
                    SsaUser::Term(b_id) if exec_blocks.contains(&b_id) => {
                        visit_terminator(
                            func,
                            b_id,
                            &eval_op,
                            &mut lattice,
                            &mut exec_edges,
                            &mut exec_blocks,
                            &mut cfg_work,
                            &mut ssa_work,
                        );
                    }
                    _ => {}
                }
            }
        }
    }

    MidSccpResult {
        values: lattice,
        executable_edges: exec_edges,
        executable_blocks: exec_blocks,
    }
}

fn visit_block_param(
    func: &MidFunction,
    block_id: BlockId,
    p_idx: usize,
    exec_edges: &BTreeSet<(BlockId, BlockId)>,
    eval_op: &impl Fn(&MidOperand, &[MidConstLattice]) -> MidConstLattice,
    lattice: &mut [MidConstLattice],
) -> bool {
    let param = &func.blocks[block_id as usize].params[p_idx];
    let mut next = MidConstLattice::Top;
    for (pred, op) in &param.incoming {
        if exec_edges.contains(&(*pred, block_id)) {
            next = next.join(&eval_op(op, lattice));
            if next == MidConstLattice::Bottom {
                break;
            }
        }
    }
    let slot = &mut lattice[param.value as usize];
    if *slot != next {
        *slot = next;
        true
    } else {
        false
    }
}

fn visit_instruction(
    func: &MidFunction,
    block_id: BlockId,
    i_idx: usize,
    eval_op: &impl Fn(&MidOperand, &[MidConstLattice]) -> MidConstLattice,
    lattice: &mut [MidConstLattice],
) -> bool {
    let inst = &func.blocks[block_id as usize].instructions[i_idx];
    let next = match &inst.rvalue {
        MidRValue::Use(op) => {
            let v = eval_op(op, lattice);
            match (&inst.ty, v) {
                (ty, MidConstLattice::Const(MidConst::Int(0))) if ty.is_pointer() => {
                    MidConstLattice::Const(MidConst::NullPtr)
                }
                (_, other) => other,
            }
        }
        MidRValue::ImmortalStringLit(s) => MidConstLattice::Const(MidConst::ImmortalStr(s.clone())),
        MidRValue::BinaryOp(op, l, r, res_ty) => {
            let lv = eval_op(l, lattice);
            let rv = eval_op(r, lattice);
            eval_binary(*op, &l.ty, &r.ty, res_ty, &lv, &rv)
        }
        MidRValue::UnaryOp(op, v, res_ty) => {
            let vv = eval_op(v, lattice);
            eval_unary(*op, &v.ty, res_ty, &vv)
        }
        MidRValue::RuntimeCall {
            func: name, args, ..
        } => {
            if classify_runtime_call(name) != RuntimeEffect::Pure {
                MidConstLattice::Bottom
            } else {
                let mut mir_args = Vec::with_capacity(args.len());
                let mut all_const = true;
                let mut any_top = false;
                for arg in args {
                    match eval_op(arg, lattice) {
                        MidConstLattice::Top => {
                            any_top = true;
                            all_const = false;
                        }
                        MidConstLattice::Const(MidConst::Int(i)) => {
                            mir_args.push(MirOperand::ConstInt(i));
                        }
                        MidConstLattice::Const(MidConst::FloatBits(b)) => {
                            mir_args.push(MirOperand::ConstFloat(f64::from_bits(b)));
                        }
                        MidConstLattice::Const(MidConst::Bool(b)) => {
                            mir_args.push(MirOperand::ConstBool(b));
                        }
                        _ => all_const = false,
                    }
                }
                if any_top {
                    MidConstLattice::Top
                } else if all_const {
                    match try_fold_pure_runtime_call(name, &mir_args) {
                        Some(MirRValue::Use(MirOperand::ConstInt(i))) => {
                            MidConstLattice::Const(MidConst::Int(i))
                        }
                        Some(MirRValue::Use(MirOperand::ConstFloat(f))) => {
                            MidConstLattice::Const(MidConst::FloatBits(f.to_bits()))
                        }
                        Some(MirRValue::Use(MirOperand::ConstBool(b))) => {
                            MidConstLattice::Const(MidConst::Bool(b))
                        }
                        _ => MidConstLattice::Bottom,
                    }
                } else {
                    MidConstLattice::Bottom
                }
            }
        }
        _ => MidConstLattice::Bottom,
    };
    let slot = &mut lattice[inst.result as usize];
    if *slot != next {
        *slot = next;
        true
    } else {
        false
    }
}

#[allow(clippy::too_many_arguments)]
fn visit_terminator(
    func: &MidFunction,
    block_id: BlockId,
    eval_op: &impl Fn(&MidOperand, &[MidConstLattice]) -> MidConstLattice,
    lattice: &mut [MidConstLattice],
    exec_edges: &mut BTreeSet<(BlockId, BlockId)>,
    exec_blocks: &mut BTreeSet<BlockId>,
    cfg_work: &mut VecDeque<BlockId>,
    ssa_work: &mut VecDeque<MidValueId>,
) {
    let cond_val = match &func.blocks[block_id as usize].terminator {
        MidTerminator::Branch { cond, .. } => Some(eval_op(cond, lattice)),
        _ => None,
    };
    let mut mark_edge = |succ: BlockId| {
        if exec_edges.insert((block_id, succ)) {
            if exec_blocks.insert(succ) {
                cfg_work.push_back(succ);
            } else {
                for p_idx in 0..func.blocks[succ as usize].params.len() {
                    if visit_block_param(func, succ, p_idx, exec_edges, eval_op, lattice) {
                        ssa_work.push_back(func.blocks[succ as usize].params[p_idx].value);
                    }
                }
            }
        }
    };
    match &func.blocks[block_id as usize].terminator {
        MidTerminator::Goto(target) => mark_edge(*target),
        MidTerminator::Branch {
            then_block,
            else_block,
            ..
        } => match cond_val.expect("branch evaluated above") {
            MidConstLattice::Top => {}
            MidConstLattice::Const(MidConst::Bool(true)) => mark_edge(*then_block),
            MidConstLattice::Const(MidConst::Bool(false)) => mark_edge(*else_block),
            _ => {
                mark_edge(*then_block);
                mark_edge(*else_block);
            }
        },
        MidTerminator::Return(_) | MidTerminator::ReturnVoid => {}
    }
}

fn eval_binary(
    op: BinaryOp,
    l_ty: &TyKind,
    r_ty: &TyKind,
    res_ty: &TyKind,
    lv: &MidConstLattice,
    rv: &MidConstLattice,
) -> MidConstLattice {
    use BinaryOp::*;
    use MidConst::*;
    use MidConstLattice::*;
    // `x % -1 == 0` for all `i64` (including `i64::MIN`, ADR 0014 §4.1.5).
    if op == Mod
        && *l_ty == TyKind::Int64
        && *r_ty == TyKind::Int64
        && *res_ty == TyKind::Int64
        && matches!(rv, Const(Int(-1)))
    {
        return Const(Int(0));
    }
    match (lv, rv) {
        (Bottom, _) | (_, Bottom) => Bottom,
        (Top, _) | (_, Top) => Top,
        (Const(a), Const(b)) => match (a, b) {
            (Int(x), Int(y)) if *l_ty == TyKind::Int64 && *r_ty == TyKind::Int64 => match op {
                Add => Const(Int(x.wrapping_add(*y))),
                Sub => Const(Int(x.wrapping_sub(*y))),
                Mul => Const(Int(x.wrapping_mul(*y))),
                Div => {
                    if *y == 0 || (*x == i64::MIN && *y == -1) {
                        Bottom
                    } else {
                        Const(Int(x / y))
                    }
                }
                Mod => {
                    if *y == 0 {
                        Bottom
                    } else if *x == i64::MIN && *y == -1 {
                        Const(Int(0))
                    } else {
                        Const(Int(x % y))
                    }
                }
                BitAnd => Const(Int(x & y)),
                BitOr => Const(Int(x | y)),
                BitXor => Const(Int(x ^ y)),
                Shl if (0..64).contains(y) => Const(Int(x.wrapping_shl(*y as u32))),
                Shr if (0..64).contains(y) => Const(Int(x.wrapping_shr(*y as u32))),
                Eq | StrictEq => Const(Bool(x == y)),
                Ne => Const(Bool(x != y)),
                Lt => Const(Bool(x < y)),
                Gt => Const(Bool(x > y)),
                Le => Const(Bool(x <= y)),
                Ge => Const(Bool(x >= y)),
                Shl | Shr | Pow | And | Or => Bottom,
            },
            (FloatBits(xb), FloatBits(yb))
                if *l_ty == TyKind::Float64 && *r_ty == TyKind::Float64 =>
            {
                let x = f64::from_bits(*xb);
                let y = f64::from_bits(*yb);
                match op {
                    Add => Const(FloatBits((x + y).to_bits())),
                    Sub => Const(FloatBits((x - y).to_bits())),
                    Mul => Const(FloatBits((x * y).to_bits())),
                    Div => Const(FloatBits((x / y).to_bits())),
                    Mod => Const(FloatBits((x % y).to_bits())),
                    Eq | StrictEq => Const(Bool(x == y)),
                    Ne => Const(Bool(x != y)),
                    Lt => Const(Bool(x < y)),
                    Gt => Const(Bool(x > y)),
                    Le => Const(Bool(x <= y)),
                    Ge => Const(Bool(x >= y)),
                    _ => Bottom,
                }
            }
            (Bool(x), Bool(y)) if *l_ty == TyKind::Bool && *r_ty == TyKind::Bool => match op {
                And => Const(Bool(*x && *y)),
                Or => Const(Bool(*x || *y)),
                Eq | StrictEq => Const(Bool(x == y)),
                Ne => Const(Bool(x != y)),
                _ => Bottom,
            },
            // Fold `null == null` / `null != null` (incl. `ConstInt(0)`), never materializing `NullPtr`.
            (NullPtr, NullPtr) | (NullPtr, Int(0)) | (Int(0), NullPtr)
                if *res_ty == TyKind::Bool =>
            {
                match op {
                    Eq | StrictEq => Const(Bool(true)),
                    Ne => Const(Bool(false)),
                    _ => Bottom,
                }
            }
            _ => Bottom,
        },
    }
}

fn eval_unary(op: UnaryOp, ty: &TyKind, res_ty: &TyKind, v: &MidConstLattice) -> MidConstLattice {
    match v {
        MidConstLattice::Top => MidConstLattice::Top,
        MidConstLattice::Bottom => MidConstLattice::Bottom,
        MidConstLattice::Const(c) => match (op, ty, res_ty, c) {
            (UnaryOp::Neg, TyKind::Int64, TyKind::Int64, MidConst::Int(x)) => {
                MidConstLattice::Const(MidConst::Int(x.wrapping_neg()))
            }
            (UnaryOp::Neg, TyKind::Float64, TyKind::Float64, MidConst::FloatBits(b)) => {
                MidConstLattice::Const(MidConst::FloatBits((-f64::from_bits(*b)).to_bits()))
            }
            (UnaryOp::Not, TyKind::Bool, TyKind::Bool, MidConst::Bool(b)) => {
                MidConstLattice::Const(MidConst::Bool(!*b))
            }
            (UnaryOp::BitNot, TyKind::Int64, TyKind::Int64, MidConst::Int(x)) => {
                MidConstLattice::Const(MidConst::Int(!*x))
            }
            _ => MidConstLattice::Bottom,
        },
    }
}

fn scalar_const_operand(ty: &TyKind, lat: &MidConstLattice) -> Option<MidOperand> {
    match (ty, lat) {
        (TyKind::Int64, MidConstLattice::Const(MidConst::Int(i))) => Some(MidOperand {
            ty: TyKind::Int64,
            kind: MidOperandKind::ConstInt(*i),
        }),
        (TyKind::Float64, MidConstLattice::Const(MidConst::FloatBits(b))) => Some(MidOperand {
            ty: TyKind::Float64,
            kind: MidOperandKind::ConstFloat(f64::from_bits(*b)),
        }),
        (TyKind::Bool, MidConstLattice::Const(MidConst::Bool(b))) => Some(MidOperand {
            ty: TyKind::Bool,
            kind: MidOperandKind::ConstBool(*b),
        }),
        _ => None,
    }
}

/// Apply SCCP analysis results in place, preserving `MidVerifier` and effect chains.
pub fn run_mid_sccp(func: &mut MidFunction) -> bool {
    let result = analyze_mid_sccp(func);
    apply_mid_sccp(func, &result)
}

pub fn apply_mid_sccp(func: &mut MidFunction, result: &MidSccpResult) -> bool {
    let mut changed = false;
    let rewrite_op = |op: &mut MidOperand| -> bool {
        let MidOperandKind::Value(id) = op.kind else {
            return false;
        };
        let Some(c_op) = scalar_const_operand(&op.ty, &result.values[id as usize]) else {
            return false;
        };
        if !mid_operand_bits_eq(op, &c_op) {
            *op = c_op;
            true
        } else {
            false
        }
    };

    for block in &mut func.blocks {
        if !result.executable_blocks.contains(&block.id) {
            continue;
        }
        for param in &mut block.params {
            for (_, op) in &mut param.incoming {
                changed |= rewrite_op(op);
            }
        }
        for inst in &mut block.instructions {
            // Only replace an entire instruction with a constant when it has no
            // observable side effect (or is a `Control` `Div`/`Mod` proven constant).
            let can_fold_inst = !inst.effect.requires_token()
                || matches!(
                    inst.rvalue,
                    MidRValue::BinaryOp(BinaryOp::Div | BinaryOp::Mod, ..)
                )
                || matches!(
                    &inst.rvalue,
                    MidRValue::RuntimeCall { func: name, .. }
                        if super::effect::classify_runtime_call(name) == super::effect::RuntimeEffect::Pure
                );
            if can_fold_inst {
                if let Some(c_op) = scalar_const_operand(&inst.ty, &result.values[inst.result as usize])
                {
                    let already_same = matches!(&inst.rvalue, MidRValue::Use(cur) if mid_operand_bits_eq(cur, &c_op));
                    if !already_same {
                        inst.rvalue = MidRValue::Use(c_op);
                        changed = true;
                        continue;
                    }
                }
            }
            super::mid_opt::for_each_rvalue_operand_mut(&mut inst.rvalue, |op| {
                changed |= rewrite_op(op);
            });
        }
        match &mut block.terminator {
            MidTerminator::Branch {
                cond,
                then_block,
                else_block,
            } => {
                changed |= rewrite_op(cond);
                let then_exec = result.executable_edges.contains(&(block.id, *then_block));
                let else_exec = result.executable_edges.contains(&(block.id, *else_block));
                if then_exec && !else_exec {
                    block.terminator = MidTerminator::Goto(*then_block);
                    changed = true;
                } else if else_exec && !then_exec {
                    block.terminator = MidTerminator::Goto(*else_block);
                    changed = true;
                }
            }
            MidTerminator::Return(op) => {
                changed |= rewrite_op(op);
            }
            MidTerminator::Goto(_) | MidTerminator::ReturnVoid => {}
        }
    }

    if changed {
        prune_unreachable_blocks(func);
        rebuild_tables_and_effects(func);
    }
    changed
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::*;
    use crate::mir::{LocalId, MirBlock, MirFuncSig, MirFunction, MirLocal, MirStmt, MirTerminator};

    fn make_fn(
        name: &str,
        params: Vec<TyKind>,
        ret: TyKind,
        locals: Vec<(LocalId, TyKind)>,
        blocks: Vec<MirBlock>,
    ) -> MidFunction {
        let mir = MirFunction {
            name: name.into(),
            sig: MirFuncSig {
                params,
                return_ty: ret,
            },
            locals: locals
                .into_iter()
                .map(|(id, ty)| MirLocal {
                    id,
                    name: format!("l{id}"),
                    ty,
                })
                .collect(),
            blocks,
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        MidFunction::from_mir(&mir).unwrap()
    }

    #[test]
    fn sccp_folds_zero_init_null_cmp_mod_neg_one_and_preserves_traps_and_signed_zero() {
        let mut mid = make_fn(
            "sccp_props",
            vec![TyKind::Int64, TyKind::Bool],
            TyKind::Float64,
            vec![
                (0, TyKind::Int64),
                (1, TyKind::Bool),
                (2, TyKind::Int64), // ZeroInit -> 0
                (3, TyKind::Int64), // x % -1 -> 0
                (4, TyKind::Int64), // i64::MIN / -1 -> stays Bottom (traps)
                (5, TyKind::Float64),
                (6, TyKind::Class("Node".into())), // ZeroInit -> NullPtr
                (7, TyKind::Bool),                 // null == 0 -> true
                (8, TyKind::Float64),              // NaN convergence
            ],
            vec![
                MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            3,
                            MirRValue::BinaryOp(
                                BinaryOp::Mod,
                                MirOperand::Local(0),
                                MirOperand::ConstInt(-1),
                                TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(
                            4,
                            MirRValue::BinaryOp(
                                BinaryOp::Div,
                                MirOperand::ConstInt(i64::MIN),
                                MirOperand::ConstInt(-1),
                                TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(
                            7,
                            MirRValue::BinaryOp(
                                BinaryOp::Eq,
                                MirOperand::Local(6),
                                MirOperand::ConstInt(0),
                                TyKind::Bool,
                            ),
                        ),
                        MirStmt::Assign(8, MirRValue::Use(MirOperand::ConstFloat(f64::NAN))),
                    ],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(1),
                        then_block: 1,
                        else_block: 2,
                    }),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(5, MirRValue::Use(MirOperand::ConstFloat(-0.0)))],
                    terminator: Some(MirTerminator::Goto(3)),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![MirStmt::Assign(5, MirRValue::Use(MirOperand::ConstFloat(0.0)))],
                    terminator: Some(MirTerminator::Goto(3)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(5))),
                },
            ],
        );

        let res = analyze_mid_sccp(&mid);
        let i_mod = mid.blocks[0].instructions[0].result as usize;
        let i_div = mid.blocks[0].instructions[1].result as usize;
        let i_eq = mid.blocks[0].instructions[2].result as usize;
        let phi_f = mid.blocks[3]
            .params
            .iter()
            .find(|p| p.source_local == 5)
            .unwrap()
            .value as usize;
        assert_eq!(res.values[2], MidConstLattice::Const(MidConst::Int(0)));
        assert_eq!(res.values[i_mod], MidConstLattice::Const(MidConst::Int(0)));
        assert_eq!(res.values[i_div], MidConstLattice::Bottom);
        assert_eq!(res.values[i_eq], MidConstLattice::Const(MidConst::Bool(true)));
        assert_eq!(res.values[phi_f], MidConstLattice::Bottom);

        assert!(run_mid_sccp(&mut mid));
        mid.verify().unwrap();
        assert!(!run_mid_sccp(&mut mid), "SCCP must converge on NaN");
    }
}
