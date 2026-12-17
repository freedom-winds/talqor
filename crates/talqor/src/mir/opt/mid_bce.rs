//! Verifiable ABCD-style Monotonic Induction-Variable Bounds-Check Elimination
//! on persistent SSA `MidFunction` (Bodík, Gupta, Sarkar, PLDI 2000; fixes
//! `paper/talqor_advice.md` #5).
//!
//! Uses a bounded difference-constraint graph (`v - u <= c` in `i128`, max 32
//! nodes per loop) and incorporates all `#43` §2 locks:
//! - Overflow guard: ascending `iv += step` (`step >= 1`) requires either
//!   `step == 1 && !upper_inclusive` or compile-time `upper` satisfying
//!   `upper + step + upper_inclusive <= i64::MAX` (in `i128`).
//! - `ConstAllocLen` accepts **only** fill constructors (`talqor_typed_list_fill_i64`,
//!   `talqor_typed_list_fill_f64`, `talqor_list_fill_dynamic`) with constant
//!   `count >= 0` — never `with_capacity`.
//! - `ContainerLenMinus { offset }` enforces `offset >= 0` (so `len(null) == 0`
//!   cannot satisfy `0 <= idx < -offset`).
//! - `check_mode` `1 | 2 -> 0` lowering is sound for `ContainerLen` /
//!   `ContainerLenMinus` because `0 <= idx < len(A)` implies `len(A) > 0 => A != 0`;
//!   for `ConstAllocLen`, `A` is directly defined by the non-null fill constructor.
//! - Rejects critical edges (`preds[guarded_block].len() != 1` or `then == else`)
//!   and any intervening length mutation along `forward ∩ backward` CFG paths.

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::mid::{
    MidFunction, MidOperand, MidOperandKind, MidRValue, MidTerminator, MidValueDefinition,
    MidValueId,
};
use crate::mir::{BlockId, MirTypeLayout};

use super::call_summary::CallSummary;
use super::mid_opt::{
    discover_natural_loops, is_length_mutator, operand_const_int, strip_copy_aliases,
    terminator_successors, MidCfg, MidDomTree, MidLoopInfo,
};

const MAX_ABCD_NODES: usize = 32;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MidBoundsUpperSource {
    ContainerLen {
        block: BlockId,
        instruction: usize,
    },
    ContainerLenMinus {
        block: BlockId,
        instruction: usize,
        offset: i64,
    },
    ConstAllocLen {
        block: BlockId,
        instruction: usize,
        alloc_len: i64,
    },
}

/// Machine-checkable witness record handed from `MidBCE` into `LowFunction`
/// (`LowProofKind::IndVarBounds`) during 3B/3C lowering.
#[derive(Debug, Clone, PartialEq)]
pub struct MidBceProof {
    pub site_block: BlockId,
    pub site_instruction: usize,
    pub container: MidValueId,
    pub index: MidValueId,
    pub iv: MidValueId,
    pub offset: i64,
    pub init_const_min: i64,
    pub step: i64,
    pub loop_header: BlockId,
    pub guarded_block: BlockId,
    pub upper_bound: MidOperand,
    pub upper_inclusive: bool,
    pub upper_source: MidBoundsUpperSource,
}

/// Bounded difference-constraint graph encoding inequalities `dst - src <= weight`.
struct DiffGraph {
    node_ids: HashMap<MidValueId, usize>,
    edges: Vec<(usize, usize, i128)>,
    count: usize,
}

const NODE_ZERO: usize = 0;
const NODE_LEN: usize = 1;

impl DiffGraph {
    fn new() -> Self {
        Self {
            node_ids: HashMap::new(),
            edges: Vec::new(),
            count: 2,
        }
    }

    fn intern(&mut self, val: MidValueId) -> Option<usize> {
        if let Some(&id) = self.node_ids.get(&val) {
            return Some(id);
        }
        if self.count >= MAX_ABCD_NODES {
            return None;
        }
        let id = self.count;
        self.count += 1;
        self.node_ids.insert(val, id);
        Some(id)
    }

    fn add_le(&mut self, dst: usize, src: usize, weight: i128) {
        self.edges.push((src, dst, weight));
    }

    /// Returns `Some(d)` where `dst - src <= d` via bounded Bellman-Ford,
    /// returning `None` if unreachable or if a negative cycle is detected.
    fn shortest_diff(&self, src: usize, dst: usize) -> Option<i128> {
        let mut dist = vec![i128::MAX / 4; self.count];
        dist[src] = 0;
        for _ in 0..self.count.saturating_sub(1) {
            let mut updated = false;
            for &(u, v, w) in &self.edges {
                if dist[u] < i128::MAX / 8 {
                    let cand = dist[u].saturating_add(w);
                    if cand < dist[v] {
                        dist[v] = cand;
                        updated = true;
                    }
                }
            }
            if !updated {
                break;
            }
        }
        for &(u, v, w) in &self.edges {
            if dist[u] < i128::MAX / 8 && dist[u].saturating_add(w) < dist[v] {
                return None;
            }
        }
        (dist[dst] < i128::MAX / 8).then_some(dist[dst])
    }
}

fn match_affine_iv(func: &MidFunction, val: MidValueId, iv: MidValueId) -> Option<i64> {
    let root = strip_copy_aliases(func, val);
    if root == iv {
        return Some(0);
    }
    let MidValueDefinition::Instruction { block, index } = func.values.get(root as usize)?.definition
    else {
        return None;
    };
    let inst = func.blocks.get(block as usize)?.instructions.get(index)?;
    match &inst.rvalue {
        MidRValue::BinaryOp(BinaryOp::Add, l, r, TyKind::Int64) => {
            if let (MidOperandKind::Value(lv), Some(k)) = (&l.kind, operand_const_int(r)) {
                if strip_copy_aliases(func, *lv) == iv {
                    return Some(k);
                }
            }
            if let (Some(k), MidOperandKind::Value(rv)) = (operand_const_int(l), &r.kind) {
                if strip_copy_aliases(func, *rv) == iv {
                    return Some(k);
                }
            }
            None
        }
        MidRValue::BinaryOp(BinaryOp::Sub, l, r, TyKind::Int64) => {
            if let (MidOperandKind::Value(lv), Some(k)) = (&l.kind, operand_const_int(r)) {
                if strip_copy_aliases(func, *lv) == iv {
                    return k.checked_neg();
                }
            }
            None
        }
        _ => None,
    }
}

fn resolve_len_load(
    func: &MidFunction,
    val: MidValueId,
    container: MidValueId,
    is_vec: bool,
) -> Option<(BlockId, usize)> {
    let root = strip_copy_aliases(func, val);
    let MidValueDefinition::Instruction { block, index } = func.values.get(root as usize)?.definition
    else {
        return None;
    };
    let inst = func.blocks.get(block as usize)?.instructions.get(index)?;
    if let MidRValue::RuntimeCall {
        func: name, args, ..
    } = &inst.rvalue
    {
        let matches_len = if is_vec {
            matches!(
                name.as_str(),
                "talqor_intrinsic_vector_len_known" | "talqor_vec_len"
            )
        } else {
            matches!(
                name.as_str(),
                "talqor_intrinsic_list_len_known" | "talqor_list_len"
            )
        };
        if matches_len {
            if let Some(MidOperand {
                kind: MidOperandKind::Value(c_id),
                ..
            }) = args.first()
            {
                if strip_copy_aliases(func, *c_id) == container {
                    return Some((block, index));
                }
            }
        }
    }
    None
}

fn resolve_upper_source(
    func: &MidFunction,
    dom: &MidDomTree,
    upper: &MidOperand,
    container: MidValueId,
    header: BlockId,
    is_vec: bool,
) -> Option<MidBoundsUpperSource> {
    match upper.kind {
        MidOperandKind::ConstInt(u) => {
            if u < 0 {
                return None;
            }
            if is_vec {
                return None;
            }
            let c_root = strip_copy_aliases(func, container);
            let MidValueDefinition::Instruction { block, index } =
                func.values.get(c_root as usize)?.definition
            else {
                return None;
            };
            if !dom.dominates(block, header) {
                return None;
            }
            let inst = func.blocks.get(block as usize)?.instructions.get(index)?;
            // `ConstAllocLen` accepts ONLY fill constructors, never `with_capacity` (`#43` §2).
            if let MidRValue::RuntimeCall {
                func: name, args, ..
            } = &inst.rvalue
            {
                let count_idx = match name.as_str() {
                    "talqor_typed_list_fill_f64" => 1,
                    "talqor_typed_list_fill_i64" | "talqor_list_fill_dynamic" => 2,
                    _ => return None,
                };
                let count = args.get(count_idx).and_then(operand_const_int)?;
                if count >= 0 && u <= count {
                    return Some(MidBoundsUpperSource::ConstAllocLen {
                        block,
                        instruction: index,
                        alloc_len: count,
                    });
                }
            }
            None
        }
        MidOperandKind::Value(u_id) => {
            if let Some((b, i)) = resolve_len_load(func, u_id, container, is_vec) {
                if dom.dominates(b, header) {
                    return Some(MidBoundsUpperSource::ContainerLen {
                        block: b,
                        instruction: i,
                    });
                }
            }
            let u_root = strip_copy_aliases(func, u_id);
            let MidValueDefinition::Instruction { block, index } =
                func.values.get(u_root as usize)?.definition
            else {
                return None;
            };
            let inst = func.blocks.get(block as usize)?.instructions.get(index)?;
            let (base_id, offset) = match &inst.rvalue {
                MidRValue::BinaryOp(BinaryOp::Sub, l, r, TyKind::Int64) => {
                    let MidOperandKind::Value(lv) = l.kind else {
                        return None;
                    };
                    (lv, operand_const_int(r)?)
                }
                MidRValue::BinaryOp(BinaryOp::Add, l, r, TyKind::Int64) => {
                    if let (MidOperandKind::Value(lv), Some(k)) = (&l.kind, operand_const_int(r)) {
                        (*lv, k.checked_neg()?)
                    } else if let (Some(k), MidOperandKind::Value(rv)) =
                        (operand_const_int(l), &r.kind)
                    {
                        (*rv, k.checked_neg()?)
                    } else {
                        return None;
                    }
                }
                _ => return None,
            };
            if offset < 0 {
                return None;
            }
            let (lb, li) = resolve_len_load(func, base_id, container, is_vec)?;
            if dom.dominates(lb, header) {
                Some(MidBoundsUpperSource::ContainerLenMinus {
                    block: lb,
                    instruction: li,
                    offset,
                })
            } else {
                None
            }
        }
        _ => None,
    }
}

fn no_length_mutation_between(
    func: &MidFunction,
    cfg: &MidCfg,
    def_block: BlockId,
    def_idx: usize,
    site_block: BlockId,
    site_idx: usize,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    if def_block == site_block {
        return func.blocks[def_block as usize]
            .instructions
            .get((def_idx + 1)..site_idx)
            .is_some_and(|slice| !slice.iter().any(|i| is_length_mutator(&i.rvalue, summaries)));
    }
    let mut forward = HashSet::new();
    let mut fq = VecDeque::new();
    for succ in terminator_successors(&func.blocks[def_block as usize].terminator) {
        if succ != def_block && forward.insert(succ) {
            fq.push_back(succ);
        }
    }
    while let Some(cur) = fq.pop_front() {
        for succ in terminator_successors(&func.blocks[cur as usize].terminator) {
            if succ != def_block && forward.insert(succ) {
                fq.push_back(succ);
            }
        }
    }
    let mut backward = HashSet::new();
    let mut bq = VecDeque::new();
    for &pred in &cfg.preds[site_block as usize] {
        if pred != def_block && backward.insert(pred) {
            bq.push_back(pred);
        }
    }
    while let Some(cur) = bq.pop_front() {
        for &pred in &cfg.preds[cur as usize] {
            if pred != def_block && backward.insert(pred) {
                bq.push_back(pred);
            }
        }
    }
    let site_loops = backward.contains(&site_block);
    if func.blocks[def_block as usize].instructions[(def_idx + 1)..]
        .iter()
        .any(|i| is_length_mutator(&i.rvalue, summaries))
    {
        return false;
    }
    for &b in forward.intersection(&backward) {
        if b == site_block {
            continue;
        }
        if func.blocks[b as usize]
            .instructions
            .iter()
            .any(|i| is_length_mutator(&i.rvalue, summaries))
        {
            return false;
        }
    }
    let limit = if site_loops {
        func.blocks[site_block as usize].instructions.len()
    } else {
        site_idx
    };
    !func.blocks[site_block as usize].instructions[..limit]
        .iter()
        .any(|i| is_length_mutator(&i.rvalue, summaries))
}

fn check_mode_arg_index(func_name: &str) -> Option<usize> {
    match func_name {
        "talqor_intrinsic_typed_list_load_i64" | "talqor_intrinsic_typed_list_load_f64" => Some(2),
        "talqor_intrinsic_typed_list_load_ptr"
        | "talqor_intrinsic_typed_list_store_i64"
        | "talqor_intrinsic_typed_list_store_f64" => Some(3),
        "talqor_intrinsic_typed_list_store_ptr" => Some(5),
        _ => None,
    }
}

struct CanonicalIv {
    iv: MidValueId,
    init_min: i64,
    step: i64,
    guarded_block: BlockId,
    upper: MidOperand,
    upper_inclusive: bool,
}

fn resolve_const_int(func: &MidFunction, op: &MidOperand) -> Option<i64> {
    match op.kind {
        MidOperandKind::ConstInt(v) => Some(v),
        MidOperandKind::Value(vid) => {
            let root = strip_copy_aliases(func, vid);
            match func.values.get(root as usize)?.definition {
                MidValueDefinition::ZeroInit => Some(0),
                MidValueDefinition::Instruction { block, index } => match &func
                    .blocks
                    .get(block as usize)?
                    .instructions
                    .get(index)?
                    .rvalue
                {
                    MidRValue::Use(MidOperand {
                        kind: MidOperandKind::ConstInt(v),
                        ..
                    }) => Some(*v),
                    _ => None,
                },
                _ => None,
            }
        }
        _ => None,
    }
}

fn match_canonical_iv(func: &MidFunction, cfg: &MidCfg, lp: &MidLoopInfo) -> Option<CanonicalIv> {
    let header = &func.blocks[lp.header as usize];
    let MidTerminator::Branch {
        cond:
            MidOperand {
                kind: MidOperandKind::Value(cond_id),
                ..
            },
        then_block,
        else_block,
    } = &header.terminator
    else {
        return None;
    };
    if !lp.body.contains(then_block)
        || lp.body.contains(else_block)
        || then_block == else_block
        || cfg.preds[*then_block as usize].len() != 1
    {
        return None;
    }
    let MidValueDefinition::Instruction {
        block: cb,
        index: ci,
    } = func.values.get(*cond_id as usize)?.definition
    else {
        return None;
    };
    if cb != lp.header {
        return None;
    }
    let (iv_op, upper, upper_inclusive) = match &header.instructions[ci].rvalue {
        MidRValue::BinaryOp(BinaryOp::Lt, l, r, TyKind::Bool) => (l, r.clone(), false),
        MidRValue::BinaryOp(BinaryOp::Le, l, r, TyKind::Bool) => (l, r.clone(), true),
        _ => return None,
    };
    let MidOperandKind::Value(iv_id) = iv_op.kind else {
        return None;
    };
    if iv_op.ty != TyKind::Int64 || upper.ty != TyKind::Int64 {
        return None;
    }
    let iv_param = header.params.iter().find(|p| p.value == iv_id)?;

    let mut init_min: Option<i64> = None;
    let mut step: Option<i64> = None;
    let mut has_latch = false;
    for &(pred, ref op) in &iv_param.incoming {
        if lp.latches.contains(&pred) {
            has_latch = true;
            let MidOperandKind::Value(next_id) = op.kind else {
                return None;
            };
            let k = match_affine_iv(func, next_id, iv_id)?;
            if k < 1 {
                return None;
            }
            if let Some(prev) = step {
                if prev != k {
                    return None;
                }
            }
            step = Some(k);
        } else if !lp.body.contains(&pred) {
            let c = resolve_const_int(func, op)?;
            init_min = Some(init_min.map_or(c, |m| m.min(c)));
        } else {
            return None;
        }
    }
    if !has_latch {
        return None;
    }
    let init_min = init_min?;
    let step = step?;
    // Overflow guard: prevent `iv + step` from wrapping past `i64::MAX` into negative.
    let no_wrap = (step == 1 && !upper_inclusive)
        || resolve_const_int(func, &upper).is_some_and(|u| {
            (u as i128) <= (i64::MAX as i128) - (step as i128) - i128::from(upper_inclusive)
        });
    if !no_wrap {
        return None;
    }
    Some(CanonicalIv {
        iv: iv_id,
        init_min,
        step,
        guarded_block: *then_block,
        upper,
        upper_inclusive,
    })
}

fn abcd_proves_in_bounds(
    civ: &CanonicalIv,
    index_id: MidValueId,
    offset: i64,
    upper_source: MidBoundsUpperSource,
) -> bool {
    let mut g = DiffGraph::new();
    let Some(n_iv) = g.intern(civ.iv) else {
        return false;
    };
    let Some(n_idx) = g.intern(index_id) else {
        return false;
    };
    // `iv >= init_min` <=> `ZERO - iv <= -init_min`.
    g.add_le(NODE_ZERO, n_iv, -(civ.init_min as i128));
    // `idx == iv + offset`.
    g.add_le(n_idx, n_iv, offset as i128);
    g.add_le(n_iv, n_idx, -(offset as i128));

    let cmp_slack: i128 = if civ.upper_inclusive { 0 } else { -1 };
    match upper_source {
        MidBoundsUpperSource::ContainerLen { .. } => {
            g.add_le(n_iv, NODE_LEN, cmp_slack);
        }
        MidBoundsUpperSource::ContainerLenMinus { offset: sub_k, .. } => {
            if sub_k < 0 {
                return false;
            }
            g.add_le(n_iv, NODE_LEN, cmp_slack - (sub_k as i128));
        }
        MidBoundsUpperSource::ConstAllocLen { alloc_len, .. } => {
            let Some(u) = operand_const_int(&civ.upper) else {
                return false;
            };
            // `iv <= u + cmp_slack` and `LEN >= alloc_len` => `iv - LEN <= u + cmp_slack - alloc_len`.
            g.add_le(n_iv, NODE_LEN, (u as i128) + cmp_slack - (alloc_len as i128));
        }
    }

    let lower_ok = g.shortest_diff(n_idx, NODE_ZERO).is_some_and(|d| d <= 0);
    let upper_ok = g.shortest_diff(NODE_LEN, n_idx).is_some_and(|d| d <= -1);
    lower_ok && upper_ok
}

pub fn run_mid_bce(
    func: &mut MidFunction,
    _layouts: &BTreeMap<String, MirTypeLayout>,
    summaries: &BTreeMap<String, CallSummary>,
) -> (bool, Vec<MidBceProof>) {
    if func.blocks.is_empty() {
        return (false, Vec::new());
    }
    let cfg = MidCfg::compute(func);
    let dom = MidDomTree::compute(&cfg);
    let loops = discover_natural_loops(&cfg, &dom);
    if loops.is_empty() {
        return (false, Vec::new());
    }

    let mut rewrites = Vec::<(BlockId, usize, Option<usize>, MidBceProof)>::new();
    let mut seen_sites = HashSet::<(BlockId, usize)>::new();
    for lp in &loops {
        let Some(civ) = match_canonical_iv(func, &cfg, lp) else {
            continue;
        };
        for &b_id in &lp.body {
            if !dom.dominates(civ.guarded_block, b_id) {
                continue;
            }
            let block = &func.blocks[b_id as usize];
            for (i_idx, inst) in block.instructions.iter().enumerate() {
                let MidRValue::RuntimeCall {
                    func: name, args, ..
                } = &inst.rvalue
                else {
                    continue;
                };
                let (cm_idx, is_vec) = if let Some(ci) = check_mode_arg_index(name) {
                    if !matches!(args.get(ci).and_then(operand_const_int), Some(1 | 2)) {
                        continue;
                    }
                    (Some(ci), false)
                } else if matches!(
                    name.as_str(),
                    "talqor_vec_get" | "talqor_intrinsic_vector_get_unchecked_guarded"
                ) && args.len() == 2
                    && !civ.upper_inclusive
                {
                    (None, true)
                } else {
                    continue;
                };
                let (Some(MidOperand {
                    kind: MidOperandKind::Value(c_id),
                    ..
                }), Some(MidOperand {
                    kind: MidOperandKind::Value(idx_id),
                    ..
                })) = (args.first(), args.get(1))
                else {
                    continue;
                };
                let container = strip_copy_aliases(func, *c_id);
                if !dom.def_strictly_dominates(func, container, b_id, i_idx) {
                    continue;
                }
                let Some(offset) = match_affine_iv(func, *idx_id, civ.iv) else {
                    continue;
                };
                if is_vec && (*idx_id != civ.iv || offset != 0) {
                    continue;
                }
                // Guard signed addition `iv + offset` against overflow in `i128`.
                if (civ.init_min as i128) + (offset as i128) < 0 {
                    continue;
                }
                let Some(upper_source) =
                    resolve_upper_source(func, &dom, &civ.upper, container, lp.header, is_vec)
                else {
                    continue;
                };
                if !abcd_proves_in_bounds(&civ, *idx_id, offset, upper_source) {
                    continue;
                }
                let (ub, ui) = match upper_source {
                    MidBoundsUpperSource::ContainerLen { block, instruction }
                    | MidBoundsUpperSource::ContainerLenMinus {
                        block, instruction, ..
                    }
                    | MidBoundsUpperSource::ConstAllocLen { block, instruction, .. } => {
                        (block, instruction)
                    }
                };
                if !no_length_mutation_between(func, &cfg, ub, ui, b_id, i_idx, summaries) {
                    continue;
                }
                if !seen_sites.insert((b_id, i_idx)) {
                    continue;
                }
                rewrites.push((
                    b_id,
                    i_idx,
                    cm_idx,
                    MidBceProof {
                        site_block: b_id,
                        site_instruction: i_idx,
                        container,
                        index: *idx_id,
                        iv: civ.iv,
                        offset,
                        init_const_min: civ.init_min,
                        step: civ.step,
                        loop_header: lp.header,
                        guarded_block: civ.guarded_block,
                        upper_bound: civ.upper.clone(),
                        upper_inclusive: civ.upper_inclusive,
                        upper_source,
                    },
                ));
            }
        }
    }

    if rewrites.is_empty() {
        return (false, Vec::new());
    }
    let mut proofs = Vec::with_capacity(rewrites.len());
    for (b_id, i_idx, cm_idx, proof) in rewrites {
        if let MidRValue::RuntimeCall { func: name, args, .. } =
            &mut func.blocks[b_id as usize].instructions[i_idx].rvalue
        {
            if let Some(ci) = cm_idx {
                args[ci] = MidOperand {
                    ty: TyKind::Int64,
                    kind: MidOperandKind::ConstInt(0),
                };
            } else {
                *name = "talqor_intrinsic_vector_load_unchecked".into();
            }
            proofs.push(proof);
        }
    }
    // Replacing `check_mode` or swapping `talqor_vec_get` -> `talqor_intrinsic_vector_load_unchecked`
    // keeps `MidEffectKind::Unknown` and all value/block/effect IDs unchanged, preserving proof indices.
    (true, proofs)
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::mir::{
        MirBlock, MirFuncSig, MirFunction, MirLocal, MirOperand, MirRValue, MirStmt, MirTerminator,
    };

    use super::*;

    fn typed_list_loop(step: i64, with_push: bool) -> MidFunction {
        let mut body_stmts = vec![MirStmt::Assign(
            5,
            MirRValue::RuntimeCall {
                func: "talqor_intrinsic_typed_list_load_i64".into(),
                args: vec![MirOperand::Local(0), MirOperand::Local(1), MirOperand::ConstInt(2)],
                arg_types: vec![TyKind::Int64; 3],
                ret_ty: TyKind::Int64,
            },
        )];
        if with_push {
            body_stmts.push(MirStmt::Assign(
                6,
                MirRValue::RuntimeCall {
                    func: "talqor_typed_list_push_i64".into(),
                    args: vec![MirOperand::Local(0), MirOperand::ConstInt(1)],
                    arg_types: vec![TyKind::Int64; 2],
                    ret_ty: TyKind::Void,
                },
            ));
        }
        body_stmts.push(MirStmt::Assign(
            1,
            MirRValue::BinaryOp(
                BinaryOp::Add,
                MirOperand::Local(1),
                MirOperand::ConstInt(step),
                TyKind::Int64,
            ),
        ));
        let mir = MirFunction {
            name: "bce_loop".into(),
            sig: MirFuncSig {
                params: vec![TyKind::list_of(TyKind::Int64)],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "xs".into(), ty: TyKind::list_of(TyKind::Int64) },
                MirLocal { id: 1, name: "i".into(), ty: TyKind::Int64 },
                MirLocal { id: 2, name: "n".into(), ty: TyKind::Int64 },
                MirLocal { id: 3, name: "cond".into(), ty: TyKind::Bool },
                MirLocal { id: 4, name: "unused".into(), ty: TyKind::Int64 },
                MirLocal { id: 5, name: "v".into(), ty: TyKind::Int64 },
                MirLocal { id: 6, name: "a".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(0))),
                        MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_list_len_known".into(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![TyKind::list_of(TyKind::Int64)],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(1),
                            MirOperand::Local(2),
                            TyKind::Bool,
                        ),
                    )],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(3),
                        then_block: 2,
                        else_block: 3,
                    }),
                },
                MirBlock {
                    id: 2,
                    stmts: body_stmts,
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
        MidFunction::from_mir(&mir).unwrap()
    }

    #[test]
    fn bce_lowers_check_mode_for_unit_step_and_rejects_step2_overflow_or_push() {
        let mut ok = typed_list_loop(1, false);
        let (changed, proofs) = run_mid_bce(&mut ok, &BTreeMap::new(), &BTreeMap::new());
        assert!(changed);
        assert_eq!(proofs.len(), 1);
        ok.verify().unwrap();
        let MidRValue::RuntimeCall { args, .. } = &ok.blocks[2].instructions[0].rvalue else {
            panic!("expected load");
        };
        assert_eq!(operand_const_int(&args[2]), Some(0));

        let mut step2 = typed_list_loop(2, false);
        let (c2, _) = run_mid_bce(&mut step2, &BTreeMap::new(), &BTreeMap::new());
        assert!(!c2, "step 2 with symbolic upper bound could wrap at i64::MAX");

        let mut pushed = typed_list_loop(1, true);
        let (c3, _) = run_mid_bce(&mut pushed, &BTreeMap::new(), &BTreeMap::new());
        assert!(!c3, "intervening push must block BCE");
    }
}
