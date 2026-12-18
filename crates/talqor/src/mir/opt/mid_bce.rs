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
    MidAliasClass, MidBlock, MidBlockParam, MidEffectKind, MidFunction, MidInstruction,
    MidMemoryOp, MidOperand, MidOperandKind, MidRValue, MidTerminator, MidValueDefinition,
    MidValueId,
};
use crate::mir::{BlockId, LocalId, MirLocal, MirTypeLayout};

use super::call_summary::CallSummary;
use super::mid_opt::{
    discover_natural_loops, ensure_loop_preheader, for_each_rvalue_operand,
    for_each_rvalue_operand_mut, for_each_terminator_operand, for_each_terminator_operand_mut,
    is_length_mutator, operand_const_int, rebuild_tables_and_effects, strip_copy_aliases,
    terminator_successors, MidCfg, MidDomTree, MidLoopInfo,
};

const MAX_ABCD_NODES: usize = 32;
const MAX_VERSION_LOOP_BLOCKS: usize = 24;
const MAX_VERSION_CONTAINERS: usize = 4;
const MAX_VERSION_LOOPS_PER_FN: usize = 2;
const MAX_FUNC_BLOCKS_FOR_VERSIONING: usize = 160;
const MAX_AFFINE_CONST_ABS: i64 = 1_000_000;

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
    if let Some(u) = resolve_const_int(func, upper) {
        if u < 0 || is_vec {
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
        // Do NOT reject `u > count` prematurely here: `abcd_proves_in_bounds` checks the
        // exact `i128` bound `u + cmp_slack + offset - alloc_len <= -1` (allowing `i - 1`).
        if let MidRValue::RuntimeCall {
            func: name, args, ..
        } = &inst.rvalue
        {
            let count_idx = match name.as_str() {
                "talqor_typed_list_fill_f64" => 1,
                "talqor_typed_list_fill_i64" | "talqor_list_fill_dynamic" => 2,
                _ => return None,
            };
            let count = args.get(count_idx).and_then(|o| resolve_const_int(func, o))?;
            if count >= 0 {
                return Some(MidBoundsUpperSource::ConstAllocLen {
                    block,
                    instruction: index,
                    alloc_len: count,
                });
            }
        }
        return None;
    }
    match upper.kind {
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
                    (lv, resolve_const_int(func, r)?)
                }
                MidRValue::BinaryOp(BinaryOp::Add, l, r, TyKind::Int64) => {
                    if let (MidOperandKind::Value(lv), Some(k)) =
                        (&l.kind, resolve_const_int(func, r))
                    {
                        (*lv, k.checked_neg()?)
                    } else if let (Some(k), MidOperandKind::Value(rv)) =
                        (resolve_const_int(func, l), &r.kind)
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

#[derive(Debug, Clone, Copy, Default)]
struct IntRange {
    min: Option<i64>,
    max: Option<i64>,
}

impl IntRange {
    fn tighten_min(&mut self, v: i64) {
        self.min = Some(self.min.map_or(v, |prev| prev.max(v)));
    }

    fn tighten_max(&mut self, v: i64) {
        self.max = Some(self.max.map_or(v, |prev| prev.min(v)));
    }
}

#[derive(Debug, Clone)]
struct DomGuards {
    ranges: HashMap<MidValueId, IntRange>,
    /// Symbolic upper bounds `val <= rhs` (when `inclusive`) or `val < rhs` (when `!inclusive`).
    sym_upper: HashMap<MidValueId, Vec<(MidOperand, bool)>>,
}

impl DomGuards {
    fn record_cmp(&mut self, func: &MidFunction, op: BinaryOp, l: &MidOperand, r: &MidOperand) {
        let mut apply = |var_op: &MidOperand, bound_op: &MidOperand, cmp: BinaryOp| {
            let MidOperandKind::Value(vid) = var_op.kind else {
                return;
            };
            let root = strip_copy_aliases(func, vid);
            let c_opt = resolve_const_int(func, bound_op);
            match cmp {
                BinaryOp::Ge => {
                    if let Some(c) = c_opt {
                        self.ranges.entry(root).or_default().tighten_min(c);
                    }
                }
                BinaryOp::Gt => {
                    if let Some(c) = c_opt {
                        if let Some(lo) = c.checked_add(1) {
                            self.ranges.entry(root).or_default().tighten_min(lo);
                        }
                    } else {
                        // Strict `x > y` for any `i64` `y >= i64::MIN` implies `x >= i64::MIN + 1`.
                        self.ranges
                            .entry(root)
                            .or_default()
                            .tighten_min(i64::MIN + 1);
                    }
                }
                BinaryOp::Le => {
                    if let Some(c) = c_opt {
                        self.ranges.entry(root).or_default().tighten_max(c);
                    }
                    self.sym_upper
                        .entry(root)
                        .or_default()
                        .push((bound_op.clone(), true));
                }
                BinaryOp::Lt => {
                    if let Some(c) = c_opt {
                        if let Some(hi) = c.checked_sub(1) {
                            self.ranges.entry(root).or_default().tighten_max(hi);
                        }
                    } else {
                        // Strict `x < y` for any `i64` `y <= i64::MAX` implies `x <= i64::MAX - 1`.
                        self.ranges
                            .entry(root)
                            .or_default()
                            .tighten_max(i64::MAX - 1);
                    }
                    self.sym_upper
                        .entry(root)
                        .or_default()
                        .push((bound_op.clone(), false));
                }
                _ => {}
            }
        };
        apply(l, r, op);
        let flipped = match op {
            BinaryOp::Lt => Some(BinaryOp::Gt),
            BinaryOp::Le => Some(BinaryOp::Ge),
            BinaryOp::Gt => Some(BinaryOp::Lt),
            BinaryOp::Ge => Some(BinaryOp::Le),
            _ => None,
        };
        if let Some(fop) = flipped {
            apply(r, l, fop);
        }
    }
}

fn collect_dom_guards(
    func: &MidFunction,
    cfg: &MidCfg,
    dom: &MidDomTree,
    target_block: BlockId,
    enclosing_ivs: &[(BlockId, &CanonicalIv)],
) -> DomGuards {
    let mut guards = DomGuards {
        ranges: HashMap::new(),
        sym_upper: HashMap::new(),
    };
    for &(guarded_b, outer) in enclosing_ivs {
        if !outer.no_wrap_proven || !dom.dominates(guarded_b, target_block) {
            continue;
        }
        let r = guards.ranges.entry(outer.iv).or_default();
        r.tighten_min(outer.init_min);
        if let Some(u) = resolve_const_int(func, &outer.upper) {
            if let Some(hi) = if outer.upper_inclusive {
                Some(u)
            } else {
                u.checked_sub(1)
            } {
                r.tighten_max(hi);
            }
        } else if !outer.upper_inclusive {
            // Strict `outer.iv < upper` for any `i64` `upper <= i64::MAX` implies `outer.iv <= i64::MAX - 1`.
            r.tighten_max(i64::MAX - 1);
        }
        guards
            .sym_upper
            .entry(outer.iv)
            .or_default()
            .push((outer.upper.clone(), outer.upper_inclusive));
    }

    // Walk dominators of `target_block` and harvest single-pred branch guards.
    for &cur in &dom.dominators[target_block as usize] {
        if cur == 0 || cfg.preds[cur as usize].len() != 1 {
            continue;
        }
        let pred = cfg.preds[cur as usize][0];
        let pblock = &func.blocks[pred as usize];
        let MidTerminator::Branch {
            cond:
                MidOperand {
                    kind: MidOperandKind::Value(cond_id),
                    ..
                },
            then_block,
            else_block,
        } = &pblock.terminator
        else {
            continue;
        };
        if then_block == else_block {
            continue;
        }
        let croot = strip_copy_aliases(func, *cond_id);
        let Some(MidValueDefinition::Instruction { block: cb, index: ci }) =
            func.values.get(croot as usize).map(|v| v.definition)
        else {
            continue;
        };
        if let MidRValue::BinaryOp(op, l, r, TyKind::Bool) =
            &func.blocks[cb as usize].instructions[ci].rvalue
        {
            let eff_op = if *then_block == cur {
                Some(*op)
            } else if *else_block == cur {
                match op {
                    BinaryOp::Lt => Some(BinaryOp::Ge),
                    BinaryOp::Le => Some(BinaryOp::Gt),
                    BinaryOp::Gt => Some(BinaryOp::Le),
                    BinaryOp::Ge => Some(BinaryOp::Lt),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(eop) = eff_op {
                guards.record_cmp(func, eop, l, r);
            }
        }
    }
    guards
}

fn eval_dom_range(
    func: &MidFunction,
    dom: &MidDomTree,
    header: BlockId,
    guards: &DomGuards,
    op: &MidOperand,
    depth: usize,
) -> IntRange {
    if let Some(c) = resolve_const_int(func, op) {
        return IntRange {
            min: Some(c),
            max: Some(c),
        };
    }
    if depth == 0 {
        return IntRange::default();
    }
    let MidOperandKind::Value(vid) = op.kind else {
        return IntRange::default();
    };
    let root = strip_copy_aliases(func, vid);
    let mut out = guards.ranges.get(&root).copied().unwrap_or_default();
    let Some(vmeta) = func.values.get(root as usize) else {
        return out;
    };
    if let MidValueDefinition::Instruction { block, index } = vmeta.definition {
        if block != header && dom.dominates(block, header) {
            let inst = &func.blocks[block as usize].instructions[index];
            match &inst.rvalue {
                MidRValue::BinaryOp(BinaryOp::Add, l, r, TyKind::Int64) => {
                    let lr = eval_dom_range(func, dom, header, guards, l, depth - 1);
                    let rr = eval_dom_range(func, dom, header, guards, r, depth - 1);
                    if let (Some(lo), Some(hi)) = (
                        lr.min.zip(rr.min).and_then(|(a, b)| a.checked_add(b)),
                        lr.max.zip(rr.max).and_then(|(a, b)| a.checked_add(b)),
                    ) {
                        out.tighten_min(lo);
                        out.tighten_max(hi);
                    }
                }
                MidRValue::BinaryOp(BinaryOp::Sub, l, r, TyKind::Int64) => {
                    let lr = eval_dom_range(func, dom, header, guards, l, depth - 1);
                    let rr = eval_dom_range(func, dom, header, guards, r, depth - 1);
                    if let (Some(lo), Some(hi)) = (
                        lr.min.zip(rr.max).and_then(|(a, b)| a.checked_sub(b)),
                        lr.max.zip(rr.min).and_then(|(a, b)| a.checked_sub(b)),
                    ) {
                        out.tighten_min(lo);
                        out.tighten_max(hi);
                    }
                }
                MidRValue::BinaryOp(BinaryOp::Mul, l, r, TyKind::Int64) => {
                    let lr = eval_dom_range(func, dom, header, guards, l, depth - 1);
                    let rr = eval_dom_range(func, dom, header, guards, r, depth - 1);
                    if let (Some(lo_l), Some(lo_r), Some(hi_l), Some(hi_r)) =
                        (lr.min, rr.min, lr.max, rr.max)
                    {
                        if lo_l >= 0 && lo_r >= 0 && lo_l <= hi_l && lo_r <= hi_r {
                            if let (Some(lo), Some(hi)) =
                                (lo_l.checked_mul(lo_r), hi_l.checked_mul(hi_r))
                            {
                                out.tighten_min(lo);
                                out.tighten_max(hi);
                            }
                        }
                    }
                }
                MidRValue::RuntimeCall { func: name, .. }
                    if matches!(
                        name.as_str(),
                        "talqor_intrinsic_list_len_known"
                            | "talqor_list_len"
                            | "talqor_intrinsic_vector_len_known"
                            | "talqor_vec_len"
                    ) =>
                {
                    // Runtime container lengths are always non-negative and fit in 8-byte element addressing.
                    out.tighten_min(0);
                    out.tighten_max(i64::MAX / 8);
                }
                _ => {}
            }
        }
    }
    out
}

fn match_invariant_step_add(
    func: &MidFunction,
    lp: &MidLoopInfo,
    dom: &MidDomTree,
    next_id: MidValueId,
    iv: MidValueId,
) -> Option<MidOperand> {
    let root = strip_copy_aliases(func, next_id);
    let MidValueDefinition::Instruction { block, index } = func.values.get(root as usize)?.definition
    else {
        return None;
    };
    let inst = func.blocks.get(block as usize)?.instructions.get(index)?;
    let MidRValue::BinaryOp(BinaryOp::Add, l, r, TyKind::Int64) = &inst.rvalue else {
        return None;
    };
    let is_invariant = |op: &MidOperand| match op.kind {
        MidOperandKind::ConstInt(_) => true,
        MidOperandKind::Value(vid) => {
            let r = strip_copy_aliases(func, vid);
            match func.values.get(r as usize).map(|v| v.definition) {
                Some(MidValueDefinition::Parameter { .. } | MidValueDefinition::ZeroInit) => true,
                Some(
                    MidValueDefinition::BlockParam { block: b }
                    | MidValueDefinition::Instruction { block: b, .. },
                ) => !lp.body.contains(&b) && dom.dominates(b, lp.header),
                None => false,
            }
        }
        _ => false,
    };
    if matches!(l.kind, MidOperandKind::Value(lv) if strip_copy_aliases(func, lv) == iv)
        && is_invariant(r)
    {
        return Some(r.clone());
    }
    if matches!(r.kind, MidOperandKind::Value(rv) if strip_copy_aliases(func, rv) == iv)
        && is_invariant(l)
    {
        return Some(l.clone());
    }
    None
}

struct CanonicalIv {
    iv: MidValueId,
    init_min: i64,
    /// Constant step (`> 0` ascending, `-1` descending) or `0` for proven positive symbolic step.
    step: i64,
    /// Upper bound on step magnitude (used for `i128` overflow check on ascending strided loops).
    step_max: Option<i64>,
    guarded_block: BlockId,
    upper: MidOperand,
    upper_inclusive: bool,
    /// True iff this IV is proven not to wrap `i64` in its loop header/latch (safe to export
    /// into enclosing-loop `DomGuards` for inner loops).
    no_wrap_proven: bool,
    /// True iff this IV satisfies `LowVerifier::verify_ind_var_bounds` (constant positive step,
    /// constant init, ascending `iv < upper` / `iv <= upper` header comparison).
    can_emit_low_proof: bool,
    /// Additional candidate symbolic upper bounds for descending loops (e.g. from dominating
    /// `start < len(xs)` guards on the entry value of `iv`).
    alt_uppers: Vec<(MidOperand, bool)>,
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

fn match_canonical_iv(
    func: &MidFunction,
    cfg: &MidCfg,
    dom: &MidDomTree,
    lp: &MidLoopInfo,
    guards: &DomGuards,
) -> Option<CanonicalIv> {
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
    let MidRValue::BinaryOp(cmp_op, l, r, TyKind::Bool) = &header.instructions[ci].rvalue else {
        return None;
    };
    if l.ty != TyKind::Int64 || r.ty != TyKind::Int64 {
        return None;
    }
    let header_iv = |op: &MidOperand| -> Option<MidValueId> {
        let MidOperandKind::Value(id) = op.kind else {
            return None;
        };
        header.params.iter().any(|p| p.value == id).then_some(id)
    };
    let (iv_id, bound_op, is_ascending, inclusive, direct_cmp) =
        if let Some(id) = header_iv(l) {
            match cmp_op {
                BinaryOp::Lt => (id, r.clone(), true, false, true),
                BinaryOp::Le => (id, r.clone(), true, true, true),
                BinaryOp::Gt => (id, r.clone(), false, false, false),
                BinaryOp::Ge => (id, r.clone(), false, true, false),
                _ => return None,
            }
        } else if let Some(id) = header_iv(r) {
            match cmp_op {
                BinaryOp::Gt => (id, l.clone(), true, false, false),
                BinaryOp::Ge => (id, l.clone(), true, true, false),
                BinaryOp::Lt => (id, l.clone(), false, false, false),
                BinaryOp::Le => (id, l.clone(), false, true, false),
                _ => return None,
            }
        } else {
            return None;
        };
    let iv_param = header.params.iter().find(|p| p.value == iv_id)?;

    if is_ascending {
        let mut init_min: Option<i64> = None;
        let mut all_const_init = true;
        let mut const_step: Option<i64> = None;
        let mut sym_step_val: Option<MidValueId> = None;
        let mut has_latch = false;
        for &(pred, ref op) in &iv_param.incoming {
            if lp.latches.contains(&pred) {
                has_latch = true;
                let MidOperandKind::Value(next_id) = op.kind else {
                    return None;
                };
                if let Some(k) = match_affine_iv(func, next_id, iv_id) {
                    if k < 1 || sym_step_val.is_some() {
                        return None;
                    }
                    if let Some(prev) = const_step {
                        if prev != k {
                            return None;
                        }
                    }
                    const_step = Some(k);
                } else {
                    let step_op = match_invariant_step_add(func, lp, dom, next_id, iv_id)?;
                    if let Some(k) = resolve_const_int(func, &step_op) {
                        if k < 1 || sym_step_val.is_some() {
                            return None;
                        }
                        if let Some(prev) = const_step {
                            if prev != k {
                                return None;
                            }
                        }
                        const_step = Some(k);
                    } else if let MidOperandKind::Value(sv) = step_op.kind {
                        let sroot = strip_copy_aliases(func, sv);
                        if const_step.is_some() {
                            return None;
                        }
                        if let Some(prev) = sym_step_val {
                            if prev != sroot {
                                return None;
                            }
                        }
                        sym_step_val = Some(sroot);
                    } else {
                        return None;
                    }
                }
            } else if !lp.body.contains(&pred) {
                if let Some(c) = resolve_const_int(func, op) {
                    init_min = Some(init_min.map_or(c, |m| m.min(c)));
                } else {
                    all_const_init = false;
                    let r = eval_dom_range(func, dom, lp.header, guards, op, 6);
                    let c = r.min?;
                    init_min = Some(init_min.map_or(c, |m| m.min(c)));
                }
            } else {
                return None;
            }
        }
        if !has_latch {
            return None;
        }
        let init_min = init_min?;
        let (step, step_max) = if let Some(k) = const_step {
            (k, Some(k))
        } else {
            let sroot = sym_step_val?;
            let step_op = MidOperand::value(sroot, TyKind::Int64);
            let sr = eval_dom_range(func, dom, lp.header, guards, &step_op, 6);
            if sr.min.is_none_or(|m| m < 1) {
                return None;
            }
            (0, sr.max)
        };
        let upper_range = eval_dom_range(func, dom, lp.header, guards, &bound_op, 6);
        let no_wrap_const = (step == 1 && !inclusive)
            || match (upper_range.max, step_max) {
                (Some(u_max), Some(s_max)) => {
                    let iv_max = (u_max as i128) - i128::from(!inclusive);
                    iv_max + (s_max as i128) <= (i64::MAX as i128)
                }
                _ => false,
            };
        // Note: constant step with `ContainerLenMinus { offset }` is checked in `run_mid_bce`
        // once `upper_source` is resolved, so only bail here if symbolic step lacks overflow proof.
        if !no_wrap_const && step == 0 {
            return None;
        }
        Some(CanonicalIv {
            iv: iv_id,
            init_min,
            step,
            step_max,
            guarded_block: *then_block,
            upper: bound_op,
            upper_inclusive: inclusive,
            no_wrap_proven: no_wrap_const,
            can_emit_low_proof: direct_cmp && all_const_init && step >= 1,
            alt_uppers: Vec::new(),
        })
    } else {
        // Descending unit-step loop: `iv = start; while iv >= lower (or iv > lower) { ...; iv -= 1 }`.
        let lower_const = resolve_const_int(func, &bound_op)?;
        let lower_min = if inclusive {
            lower_const
        } else {
            lower_const.checked_add(1)?
        };
        if lower_min <= i64::MIN {
            return None;
        }
        let mut entry_ops: Vec<MidOperand> = Vec::new();
        let mut has_latch = false;
        for &(pred, ref op) in &iv_param.incoming {
            if lp.latches.contains(&pred) {
                has_latch = true;
                let MidOperandKind::Value(next_id) = op.kind else {
                    return None;
                };
                if match_affine_iv(func, next_id, iv_id) != Some(-1) {
                    return None;
                }
            } else if !lp.body.contains(&pred) {
                entry_ops.push(op.clone());
            } else {
                return None;
            }
        }
        if !has_latch || entry_ops.is_empty() {
            return None;
        }
        // Require either a single entry value (or matching entry values) or all-constant entries
        // (taking the maximum starting constant).
        let upper = if entry_ops.len() == 1 {
            entry_ops.pop().unwrap()
        } else {
            let mut max_c: Option<i64> = None;
            for op in &entry_ops {
                let c = resolve_const_int(func, op)?;
                max_c = Some(max_c.map_or(c, |m| m.max(c)));
            }
            MidOperand {
                ty: TyKind::Int64,
                kind: MidOperandKind::ConstInt(max_c?),
            }
        };
        let mut alt_uppers = Vec::new();
        if let MidOperandKind::Value(uid) = upper.kind {
            let uroot = strip_copy_aliases(func, uid);
            if let Some(syms) = guards.sym_upper.get(&uroot) {
                alt_uppers.extend(syms.iter().cloned());
            }
        }
        Some(CanonicalIv {
            iv: iv_id,
            init_min: lower_min,
            step: -1,
            step_max: None,
            guarded_block: *then_block,
            upper,
            upper_inclusive: true,
            no_wrap_proven: lower_min > i64::MIN,
            can_emit_low_proof: false,
            alt_uppers,
        })
    }
}

fn abcd_proves_in_bounds(
    func: &MidFunction,
    civ: &CanonicalIv,
    index_id: MidValueId,
    offset: i64,
    upper_op: &MidOperand,
    upper_inclusive: bool,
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

    let cmp_slack: i128 = if upper_inclusive { 0 } else { -1 };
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
            let Some(u) = resolve_const_int(func, upper_op) else {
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

fn ascending_step_overflow_safe(
    func: &MidFunction,
    civ: &CanonicalIv,
    upper_op: &MidOperand,
    upper_inclusive: bool,
    upper_source: MidBoundsUpperSource,
) -> bool {
    if civ.step == -1 {
        return civ.init_min > i64::MIN;
    }
    if civ.step == 1 && !upper_inclusive {
        return true;
    }
    let Some(s_max) = civ.step_max else {
        return false;
    };
    if let Some(u_const) = resolve_const_int(func, upper_op) {
        let iv_max = (u_const as i128) - i128::from(!upper_inclusive);
        return iv_max + (s_max as i128) <= (i64::MAX as i128);
    }
    if let MidBoundsUpperSource::ContainerLenMinus { offset: sub_k, .. } = upper_source {
        let sub = sub_k as i128;
        return if upper_inclusive {
            (s_max as i128) <= sub
        } else {
            (s_max as i128) <= sub + 1
        };
    }
    false
}

fn rvalue_may_mutate_list_len_for_versioning(
    rv: &MidRValue,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    if let MidRValue::Call { func: callee, .. } = rv {
        return summaries.get(callee).is_none_or(|s| {
            !s.effects.field_writes.precise || s.effects.may_write_list_len_or_ptr()
        });
    }
    is_length_mutator(rv, summaries)
}

fn loop_may_mutate_list_len(
    func: &MidFunction,
    lp: &MidLoopInfo,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    for &b in &lp.body {
        for inst in &func.blocks[b as usize].instructions {
            if rvalue_may_mutate_list_len_for_versioning(&inst.rvalue, summaries) {
                return true;
            }
        }
    }
    false
}

fn is_value_invariant_and_dominating(
    func: &MidFunction,
    dom: &MidDomTree,
    lp: &MidLoopInfo,
    id: MidValueId,
) -> bool {
    let root = strip_copy_aliases(func, id);
    let Some(val) = func.values.get(root as usize) else {
        return false;
    };
    if !matches!(val.ty.non_null(), TyKind::List(_)) && val.ty != TyKind::Int64 {
        return false;
    }
    match val.definition {
        MidValueDefinition::Parameter { .. } => true,
        MidValueDefinition::ZeroInit => false,
        MidValueDefinition::BlockParam { block } | MidValueDefinition::Instruction { block, .. } => {
            !lp.body.contains(&block) && dom.dominates(block, lp.header)
        }
    }
}

fn is_scalar_invariant_and_dominating(
    func: &MidFunction,
    dom: &MidDomTree,
    lp: &MidLoopInfo,
    id: MidValueId,
) -> bool {
    let root = strip_copy_aliases(func, id);
    let Some(val) = func.values.get(root as usize) else {
        return false;
    };
    if val.ty != TyKind::Int64 {
        return false;
    }
    match val.definition {
        MidValueDefinition::Parameter { .. } | MidValueDefinition::ZeroInit => true,
        MidValueDefinition::BlockParam { block } | MidValueDefinition::Instruction { block, .. } => {
            !lp.body.contains(&block) && dom.dominates(block, lp.header)
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum VersionedIdxKind {
    ConstIdx(i64),
    InvariantVal(MidValueId),
    IvPlusConst { offset: i64 },
    InvAffineIv { inv: MidValueId, coeff: i64, k: i64 },
}

fn const_iv_bounds(func: &MidFunction, civ: &CanonicalIv) -> Option<(i64, i64)> {
    let u = resolve_const_int(func, &civ.upper)?;
    let hi = if civ.upper_inclusive {
        u
    } else {
        u.checked_sub(1)?
    };
    (civ.init_min <= hi).then_some((civ.init_min, hi))
}

fn match_inv_plus_or_minus_iv(
    func: &MidFunction,
    dom: &MidDomTree,
    lp: &MidLoopInfo,
    iv: MidValueId,
    id: MidValueId,
) -> Option<(MidValueId, i64, i64)> {
    let root = strip_copy_aliases(func, id);
    let MidValueDefinition::Instruction { block, index } =
        func.values.get(root as usize)?.definition
    else {
        return None;
    };
    let inst = &func.blocks[block as usize].instructions[index];
    match &inst.rvalue {
        MidRValue::BinaryOp(BinaryOp::Add, l, r, TyKind::Int64) => {
            if let (&MidOperandKind::Value(lv), &MidOperandKind::Value(rv)) = (&l.kind, &r.kind) {
                if is_scalar_invariant_and_dominating(func, dom, lp, lv) {
                    if let Some(k) = match_affine_iv(func, rv, iv) {
                        return Some((strip_copy_aliases(func, lv), 1, k));
                    }
                }
                if is_scalar_invariant_and_dominating(func, dom, lp, rv) {
                    if let Some(k) = match_affine_iv(func, lv, iv) {
                        return Some((strip_copy_aliases(func, rv), 1, k));
                    }
                }
            }
            None
        }
        MidRValue::BinaryOp(BinaryOp::Sub, l, r, TyKind::Int64) => {
            if let (&MidOperandKind::Value(lv), &MidOperandKind::Value(rv)) = (&l.kind, &r.kind) {
                if is_scalar_invariant_and_dominating(func, dom, lp, lv) {
                    if let Some(k) = match_affine_iv(func, rv, iv) {
                        let neg_k = k.checked_neg()?;
                        return Some((strip_copy_aliases(func, lv), -1, neg_k));
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn classify_versioned_index(
    func: &MidFunction,
    dom: &MidDomTree,
    lp: &MidLoopInfo,
    civ: &CanonicalIv,
    idx_op: &MidOperand,
) -> Option<VersionedIdxKind> {
    if let Some(c) = resolve_const_int(func, idx_op) {
        return (c >= 0).then_some(VersionedIdxKind::ConstIdx(c));
    }
    let MidOperandKind::Value(vid) = idx_op.kind else {
        return None;
    };
    let root = strip_copy_aliases(func, vid);
    if is_scalar_invariant_and_dominating(func, dom, lp, root) {
        return Some(VersionedIdxKind::InvariantVal(root));
    }
    if let Some(offset) = match_affine_iv(func, root, civ.iv) {
        if let Some((iv_min, iv_max)) = const_iv_bounds(func, civ) {
            let lo = iv_min.checked_add(offset)?;
            let hi = iv_max.checked_add(offset)?;
            if lo >= 0 && lo <= hi {
                return Some(VersionedIdxKind::IvPlusConst { offset });
            }
            return None;
        }
        // Runtime upper bound: require `offset == 0`, `init_min >= 0`, and loop-invariant `upper`.
        if offset == 0 && civ.init_min >= 0 {
            if let MidOperandKind::Value(uid) = civ.upper.kind {
                if is_scalar_invariant_and_dominating(func, dom, lp, uid) {
                    return Some(VersionedIdxKind::IvPlusConst { offset: 0 });
                }
            }
        }
        return None;
    }

    // Affine `inv + iv + k` or `inv - iv + k` for bounded constant-range IVs (e.g. `c + r`, `c - r + 7`).
    let (iv_min, iv_max) = const_iv_bounds(func, civ)?;
    if iv_min.abs() > MAX_AFFINE_CONST_ABS || iv_max.abs() > MAX_AFFINE_CONST_ABS {
        return None;
    }
    let matched = if let Some(m) = match_inv_plus_or_minus_iv(func, dom, lp, civ.iv, root) {
        Some(m)
    } else if let Some(MidValueDefinition::Instruction { block, index }) =
        func.values.get(root as usize).map(|v| v.definition)
    {
        match &func.blocks[block as usize].instructions[index].rvalue {
            MidRValue::BinaryOp(BinaryOp::Add, l, r, TyKind::Int64) => {
                if let (&MidOperandKind::Value(lv), Some(c)) = (&l.kind, resolve_const_int(func, r)) {
                    match_inv_plus_or_minus_iv(func, dom, lp, civ.iv, lv)
                        .and_then(|(inv, coeff, k0)| (k0 == 0).then_some((inv, coeff, c)))
                } else if let (Some(c), &MidOperandKind::Value(rv)) =
                    (resolve_const_int(func, l), &r.kind)
                {
                    match_inv_plus_or_minus_iv(func, dom, lp, civ.iv, rv)
                        .and_then(|(inv, coeff, k0)| (k0 == 0).then_some((inv, coeff, c)))
                } else {
                    None
                }
            }
            MidRValue::BinaryOp(BinaryOp::Sub, l, r, TyKind::Int64) => {
                if let (&MidOperandKind::Value(lv), Some(c)) = (&l.kind, resolve_const_int(func, r)) {
                    let neg_c = c.checked_neg()?;
                    match_inv_plus_or_minus_iv(func, dom, lp, civ.iv, lv)
                        .and_then(|(inv, coeff, k0)| (k0 == 0).then_some((inv, coeff, neg_c)))
                } else {
                    None
                }
            }
            _ => None,
        }
    } else {
        None
    };

    let (inv, coeff, k) = matched?;
    if k.abs() > MAX_AFFINE_CONST_ABS {
        return None;
    }
    let hi_shift = if coeff == 1 {
        iv_max.max(iv_max + k).max(k).max(0)
    } else {
        (-iv_min).max(k - iv_min).max(k).max(0)
    };
    if hi_shift < 0 || hi_shift > 2 * MAX_AFFINE_CONST_ABS {
        return None;
    }
    Some(VersionedIdxKind::InvAffineIv { inv, coeff, k })
}

fn loop_has_direct_uses_outside(func: &MidFunction, lp: &MidLoopInfo) -> bool {
    let mut loop_defs = HashSet::<MidValueId>::new();
    for &b in &lp.body {
        let blk = &func.blocks[b as usize];
        for p in &blk.params {
            loop_defs.insert(p.value);
        }
        for inst in &blk.instructions {
            loop_defs.insert(inst.result);
        }
    }
    for blk in &func.blocks {
        if lp.body.contains(&blk.id) {
            continue;
        }
        for p in &blk.params {
            for (pred, op) in &p.incoming {
                if !lp.body.contains(pred) {
                    if let MidOperandKind::Value(id) = op.kind {
                        if loop_defs.contains(&id) {
                            return true;
                        }
                    }
                }
            }
        }
        let mut escaped = false;
        for inst in &blk.instructions {
            for_each_rvalue_operand(&inst.rvalue, |op| {
                if let MidOperandKind::Value(id) = op.kind {
                    if loop_defs.contains(&id) {
                        escaped = true;
                    }
                }
            });
            if let MidRValue::Memory(
                MidMemoryOp::Load { alias, .. } | MidMemoryOp::Store { alias, .. },
            ) = &inst.rvalue
            {
                if let MidAliasClass::ContainerData(id) | MidAliasClass::TaskFrame(id) = *alias {
                    if loop_defs.contains(&id) {
                        escaped = true;
                    }
                }
            }
            if escaped {
                return true;
            }
        }
        for_each_terminator_operand(&blk.terminator, |op| {
            if let MidOperandKind::Value(id) = op.kind {
                if loop_defs.contains(&id) {
                    escaped = true;
                }
            }
        });
        if escaped {
            return true;
        }
    }
    false
}

fn loop_has_unchecked_typed_list_op(func: &MidFunction, lp: &MidLoopInfo) -> bool {
    lp.body.iter().any(|&b| {
        func.blocks[b as usize].instructions.iter().any(|inst| {
            matches!(
                &inst.rvalue,
                MidRValue::RuntimeCall { func: name, args, .. }
                    if check_mode_arg_index(name)
                        .and_then(|ci| args.get(ci))
                        .and_then(operand_const_int)
                        == Some(0)
            )
        })
    })
}

/// Detect whether `lp` is already the slow-path fallback of a previously versioned loop
/// (idempotency across `MidOptPass #1` & `#2`, including after `CfgSimplifyPass`).
fn is_already_versioned_slow_loop(
    func: &MidFunction,
    cfg: &MidCfg,
    lp: &MidLoopInfo,
    all_loops: &[MidLoopInfo],
) -> bool {
    let unchecked_headers: HashSet<BlockId> = all_loops
        .iter()
        .filter(|other| other.header != lp.header && loop_has_unchecked_typed_list_op(func, other))
        .map(|other| other.header)
        .collect();
    if unchecked_headers.is_empty() {
        return false;
    }
    let outside_preds: Vec<BlockId> = cfg.preds[lp.header as usize]
        .iter()
        .copied()
        .filter(|p| !lp.body.contains(p))
        .collect();
    let mut branch_preds = Vec::new();
    for p in outside_preds {
        let pblk = &func.blocks[p as usize];
        // Look through single-`Goto` preheader blocks (e.g. `slow_entry` even after `MidLICM`
        // hoists loop-invariant instructions into it between `MidOptPass #1` and `#2`).
        if p != 0 && matches!(pblk.terminator, MidTerminator::Goto(t) if t == lp.header) {
            branch_preds.extend(cfg.preds[p as usize].iter().copied());
        } else {
            branch_preds.push(p);
        }
    }
    for bp in branch_preds {
        let MidTerminator::Branch {
            then_block,
            else_block,
            ..
        } = func.blocks[bp as usize].terminator
        else {
            continue;
        };
        if then_block == else_block {
            continue;
        }
        // Walk forward along `then_block` guard chain (up to 64 hops) to see if it enters a fast loop.
        let mut cur = then_block;
        for _ in 0..64 {
            if unchecked_headers.contains(&cur) {
                return true;
            }
            match func.blocks[cur as usize].terminator {
                MidTerminator::Branch {
                    then_block: next_t,
                    else_block: next_e,
                    ..
                } if next_t != next_e => cur = next_t,
                MidTerminator::Goto(next) => cur = next,
                _ => break,
            }
        }
    }
    false
}

fn site_is_statically_provable(
    func: &MidFunction,
    cfg: &MidCfg,
    dom: &MidDomTree,
    lp: &MidLoopInfo,
    civ: &CanonicalIv,
    container: MidValueId,
    idx_id: MidValueId,
    b_id: BlockId,
    i_idx: usize,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    let Some(offset) = match_affine_iv(func, idx_id, civ.iv) else {
        return false;
    };
    if (civ.init_min as i128) + (offset as i128) < 0 {
        return false;
    }
    let mut resolved = resolve_upper_source(func, dom, &civ.upper, container, lp.header, false)
        .map(|src| (civ.upper.clone(), civ.upper_inclusive, src));
    if resolved.is_none() && !civ.alt_uppers.is_empty() {
        for (alt_op, alt_inc) in &civ.alt_uppers {
            if let Some(src) = resolve_upper_source(func, dom, alt_op, container, lp.header, false)
            {
                resolved = Some((alt_op.clone(), *alt_inc, src));
                break;
            }
        }
    }
    let Some((eff_upper, eff_inclusive, upper_source)) = resolved else {
        return false;
    };
    if !ascending_step_overflow_safe(func, civ, &eff_upper, eff_inclusive, upper_source) {
        return false;
    }
    if !abcd_proves_in_bounds(
        func,
        civ,
        idx_id,
        offset,
        &eff_upper,
        eff_inclusive,
        upper_source,
    ) {
        return false;
    }
    let (ub, ui) = match upper_source {
        MidBoundsUpperSource::ContainerLen { block, instruction }
        | MidBoundsUpperSource::ContainerLenMinus {
            block, instruction, ..
        }
        | MidBoundsUpperSource::ConstAllocLen {
            block, instruction, ..
        } => (block, instruction),
    };
    no_length_mutation_between(func, cfg, ub, ui, b_id, i_idx, summaries)
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum GuardCmp {
    /// `lhs >= rhs_const`
    ValGeConst(MidValueId, i64),
    /// `lhs < rhs`
    ValLtVal(MidValueId, MidValueId),
    /// `lhs <= rhs`
    ValLeVal(MidValueId, MidValueId),
    /// `const_lo < rhs`
    ConstLtVal(i64, MidValueId),
    /// `lhs < len - shift` (`shift >= 0`)
    ValLtValMinusConst(MidValueId, MidValueId, i64),
}

fn alloc_scalar_source_local(func: &mut MidFunction, prefix: &str, ty: TyKind) -> LocalId {
    let id = func.source_locals.len() as LocalId;
    func.source_locals.push(MirLocal {
        id,
        name: format!("__{prefix}_{id}"),
        ty,
    });
    id
}

fn version_checked_loops(
    func: &mut MidFunction,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    let mut any_versioned = false;
    let mut versioned_count = 0usize;

    while versioned_count < MAX_VERSION_LOOPS_PER_FN
        && func.blocks.len() <= MAX_FUNC_BLOCKS_FOR_VERSIONING
    {
        let cfg = MidCfg::compute(func);
        let dom = MidDomTree::compute(&cfg);
        let mut loops = discover_natural_loops(&cfg, &dom);
        if loops.is_empty() {
            break;
        }
        loops.sort_by(|a, b| b.body.len().cmp(&a.body.len()).then_with(|| a.header.cmp(&b.header)));

        let mut matched_ivs: Vec<(usize, CanonicalIv)> = Vec::new();
        for (lp_idx, lp) in loops.iter().enumerate() {
            let enclosing: Vec<(BlockId, &CanonicalIv)> = matched_ivs
                .iter()
                .filter(|(_, civ)| civ.no_wrap_proven)
                .map(|(_, civ)| (civ.guarded_block, civ))
                .collect();
            let guards = collect_dom_guards(func, &cfg, &dom, lp.header, &enclosing);
            if let Some(civ) = match_canonical_iv(func, &cfg, &dom, lp, &guards) {
                matched_ivs.push((lp_idx, civ));
            }
        }

        // Find the first eligible inner loop (smallest body first) with unproved checked `typed_list_*` sites.
        let mut chosen_header: Option<BlockId> = None;
        for (lp_idx, civ) in matched_ivs.iter().rev() {
            let lp = &loops[*lp_idx];
            if lp.header == 0
                || lp.body.len() > MAX_VERSION_LOOP_BLOCKS
                || !civ.no_wrap_proven
                || loop_may_mutate_list_len(func, lp, summaries)
                || loop_has_direct_uses_outside(func, lp)
                || is_already_versioned_slow_loop(func, &cfg, lp, &loops)
            {
                continue;
            }
            let mut containers = Vec::<MidValueId>::new();
            let mut has_site = false;
            for &b_id in &lp.body {
                if !dom.dominates(civ.guarded_block, b_id) {
                    continue;
                }
                for (i_idx, inst) in func.blocks[b_id as usize].instructions.iter().enumerate() {
                    let MidRValue::RuntimeCall {
                        func: name, args, ..
                    } = &inst.rvalue
                    else {
                        continue;
                    };
                    let Some(ci) = check_mode_arg_index(name) else {
                        continue;
                    };
                    if !matches!(args.get(ci).and_then(operand_const_int), Some(1 | 2)) {
                        continue;
                    }
                    let (Some(MidOperand {
                        kind: MidOperandKind::Value(c_id),
                        ..
                    }), Some(idx_op)) = (args.first(), args.get(1))
                    else {
                        continue;
                    };
                    let container = strip_copy_aliases(func, *c_id);
                    if !is_value_invariant_and_dominating(func, &dom, lp, container) {
                        continue;
                    }
                    if let MidOperandKind::Value(idx_id) = idx_op.kind {
                        if site_is_statically_provable(
                            func, &cfg, &dom, lp, civ, container, idx_id, b_id, i_idx, summaries,
                        ) {
                            continue;
                        }
                    }
                    if classify_versioned_index(func, &dom, lp, civ, idx_op).is_some() {
                        if !containers.contains(&container) {
                            if containers.len() >= MAX_VERSION_CONTAINERS {
                                continue;
                            }
                            containers.push(container);
                        }
                        has_site = true;
                    }
                }
            }
            if has_site {
                chosen_header = Some(lp.header);
                break;
            }
        }

        let Some(target_header) = chosen_header else {
            break;
        };

        // Ensure a dedicated preheader first (may rebuild tables if a new preheader is synthesized).
        let target_lp_pre = {
            let cfg0 = MidCfg::compute(func);
            let dom0 = MidDomTree::compute(&cfg0);
            discover_natural_loops(&cfg0, &dom0)
                .into_iter()
                .find(|l| l.header == target_header)
        };
        let Some(target_lp_pre) = target_lp_pre else {
            break;
        };
        let preheader = ensure_loop_preheader(func, &target_lp_pre);

        // Re-analyze on the post-preheader tables so all `MidValueId`s are exact.
        let cfg = MidCfg::compute(func);
        let dom = MidDomTree::compute(&cfg);
        let mut loops = discover_natural_loops(&cfg, &dom);
        loops.sort_by(|a, b| b.body.len().cmp(&a.body.len()).then_with(|| a.header.cmp(&b.header)));
        let mut matched_ivs: Vec<(usize, CanonicalIv)> = Vec::new();
        for (lp_idx, lp) in loops.iter().enumerate() {
            let enclosing: Vec<(BlockId, &CanonicalIv)> = matched_ivs
                .iter()
                .filter(|(_, civ)| civ.no_wrap_proven)
                .map(|(_, civ)| (civ.guarded_block, civ))
                .collect();
            let guards = collect_dom_guards(func, &cfg, &dom, lp.header, &enclosing);
            if let Some(civ) = match_canonical_iv(func, &cfg, &dom, lp, &guards) {
                matched_ivs.push((lp_idx, civ));
            }
        }
        let Some((lp_idx, civ)) = matched_ivs
            .into_iter()
            .find(|(idx, _)| loops[*idx].header == target_header)
        else {
            break;
        };
        let lp = &loops[lp_idx];

        // Collect all versionable `(block, inst_idx, cm_idx)` sites and per-container index specs.
        let mut container_order = Vec::<MidValueId>::new();
        let mut container_specs = HashMap::<MidValueId, Vec<VersionedIdxKind>>::new();
        let mut version_sites = HashMap::<(BlockId, usize), usize>::new();
        for &b_id in &lp.body {
            if !dom.dominates(civ.guarded_block, b_id) {
                continue;
            }
            for (i_idx, inst) in func.blocks[b_id as usize].instructions.iter().enumerate() {
                let MidRValue::RuntimeCall {
                    func: name, args, ..
                } = &inst.rvalue
                else {
                    continue;
                };
                let Some(ci) = check_mode_arg_index(name) else {
                    continue;
                };
                if !matches!(args.get(ci).and_then(operand_const_int), Some(1 | 2)) {
                    continue;
                }
                let (Some(MidOperand {
                    kind: MidOperandKind::Value(c_id),
                    ..
                }), Some(idx_op)) = (args.first(), args.get(1))
                else {
                    continue;
                };
                let container = strip_copy_aliases(func, *c_id);
                if !is_value_invariant_and_dominating(func, &dom, lp, container) {
                    continue;
                }
                if let MidOperandKind::Value(idx_id) = idx_op.kind {
                    if site_is_statically_provable(
                        func, &cfg, &dom, lp, &civ, container, idx_id, b_id, i_idx, summaries,
                    ) {
                        continue;
                    }
                }
                let Some(spec) = classify_versioned_index(func, &dom, lp, &civ, idx_op) else {
                    continue;
                };
                if !container_specs.contains_key(&container) {
                    if container_order.len() >= MAX_VERSION_CONTAINERS {
                        continue;
                    }
                    container_order.push(container);
                }
                let specs = container_specs.entry(container).or_default();
                if !specs.contains(&spec) {
                    specs.push(spec);
                }
                version_sites.insert((b_id, i_idx), ci);
            }
        }
        if version_sites.is_empty() || container_order.is_empty() {
            break;
        }

        // Synthesize `slow_entry` block, guard chain blocks, and cloned `fast_body` blocks.
        let mut next_val_id = func.values.len() as MidValueId;
        let slow_entry_id = func.blocks.len() as BlockId;
        let mut new_blocks = Vec::<MidBlock>::new();
        new_blocks.push(MidBlock {
            id: slow_entry_id,
            params: Vec::new(),
            effect_param: None,
            instructions: Vec::new(),
            terminator: MidTerminator::Goto(lp.header),
        });

        let mut next_block_id = slow_entry_id + 1;
        // Allocate cloned block IDs for `lp.body`.
        let mut body_sorted: Vec<BlockId> = lp.body.iter().copied().collect();
        body_sorted.sort_unstable();
        let mut block_remap = HashMap::<BlockId, BlockId>::new();
        for &old_b in &body_sorted {
            block_remap.insert(old_b, next_block_id);
            next_block_id += 1;
        }
        let fast_header_id = block_remap[&lp.header];

        // Emit guard sequence: each check ends in `Branch { cond, then_block: next, else_block: slow_entry_id }`.
        // We build a list of `(block_id, instructions, cond_val)` and chain them starting at `preheader`.
        struct GuardStage {
            insts: Vec<MidInstruction>,
            cond: MidValueId,
        }
        let mut stages = Vec::<GuardStage>::new();
        let const_bounds = const_iv_bounds(func, &civ);
        let mut seen_cmps = HashSet::<GuardCmp>::new();

        let make_inst = |func: &mut MidFunction,
                         next_vid: &mut MidValueId,
                         prefix: &str,
                         ty: TyKind,
                         rvalue: MidRValue|
         -> (MidValueId, MidInstruction) {
            let vid = *next_vid;
            *next_vid += 1;
            let src_local = alloc_scalar_source_local(func, prefix, ty.clone());
            let inst = MidInstruction {
                result: vid,
                source_local: src_local,
                ty,
                rvalue,
                effect: MidEffectKind::Pure,
                effect_flow: None,
            };
            (vid, inst)
        };

        for &container in &container_order {
            let c_ty = func.values[container as usize].ty.clone();
            let c_op = MidOperand::value(container, c_ty.clone());
            // Stage 1 for container: `container != 0` (non-null check).
            let (nn_id, nn_inst) = make_inst(
                func,
                &mut next_val_id,
                "bce_nn",
                TyKind::Bool,
                MidRValue::BinaryOp(
                    BinaryOp::Ne,
                    c_op.clone(),
                    MidOperand {
                        ty: TyKind::Int64,
                        kind: MidOperandKind::ConstInt(0),
                    },
                    TyKind::Bool,
                ),
            );
            stages.push(GuardStage {
                insts: vec![nn_inst],
                cond: nn_id,
            });

            // Stage 2+ for container: `len = talqor_intrinsic_list_len_known(container)` + bounds checks.
            let (len_id, len_inst) = make_inst(
                func,
                &mut next_val_id,
                "bce_len",
                TyKind::Int64,
                MidRValue::RuntimeCall {
                    func: "talqor_intrinsic_list_len_known".into(),
                    args: vec![c_op],
                    arg_types: vec![c_ty],
                    ret_ty: TyKind::Int64,
                },
            );
            let mut pending_insts = vec![len_inst];
            let mut cmps = Vec::<GuardCmp>::new();
            for spec in &container_specs[&container] {
                match *spec {
                    VersionedIdxKind::ConstIdx(c) => {
                        cmps.push(GuardCmp::ConstLtVal(c, len_id));
                    }
                    VersionedIdxKind::InvariantVal(v) => {
                        cmps.push(GuardCmp::ValGeConst(v, 0));
                        cmps.push(GuardCmp::ValLtVal(v, len_id));
                    }
                    VersionedIdxKind::IvPlusConst { offset } => {
                        if let Some((_iv_min, iv_max)) = const_bounds {
                            let hi = iv_max + offset;
                            cmps.push(GuardCmp::ConstLtVal(hi, len_id));
                        } else if let MidOperandKind::Value(uid) = civ.upper.kind {
                            let uroot = strip_copy_aliases(func, uid);
                            cmps.push(GuardCmp::ValGeConst(uroot, 0));
                            if civ.upper_inclusive {
                                cmps.push(GuardCmp::ValLtVal(uroot, len_id));
                            } else {
                                cmps.push(GuardCmp::ValLeVal(uroot, len_id));
                            }
                        }
                    }
                    VersionedIdxKind::InvAffineIv { inv, coeff, k } => {
                        let (iv_min, iv_max) = const_bounds.unwrap();
                        let (min_inv, hi_shift) = if coeff == 1 {
                            (-(iv_min + k), iv_max.max(iv_max + k).max(k).max(0))
                        } else {
                            (iv_max - k, (-iv_min).max(k - iv_min).max(k).max(0))
                        };
                        cmps.push(GuardCmp::ValGeConst(inv, min_inv));
                        if hi_shift == 0 {
                            cmps.push(GuardCmp::ValLtVal(inv, len_id));
                        } else {
                            cmps.push(GuardCmp::ValLtValMinusConst(inv, len_id, hi_shift));
                        }
                    }
                }
            }

            let mut emitted_any_for_container = false;
            for cmp in cmps {
                if !seen_cmps.insert(cmp.clone()) {
                    continue;
                }
                let (cid, mut cmp_insts) = match cmp {
                    GuardCmp::ValGeConst(v, c) => {
                        let (id, inst) = make_inst(
                            func,
                            &mut next_val_id,
                            "bce_ge",
                            TyKind::Bool,
                            MidRValue::BinaryOp(
                                BinaryOp::Ge,
                                MidOperand::value(v, TyKind::Int64),
                                MidOperand {
                                    ty: TyKind::Int64,
                                    kind: MidOperandKind::ConstInt(c),
                                },
                                TyKind::Bool,
                            ),
                        );
                        (id, vec![inst])
                    }
                    GuardCmp::ValLtVal(a, b) => {
                        let (id, inst) = make_inst(
                            func,
                            &mut next_val_id,
                            "bce_lt",
                            TyKind::Bool,
                            MidRValue::BinaryOp(
                                BinaryOp::Lt,
                                MidOperand::value(a, TyKind::Int64),
                                MidOperand::value(b, TyKind::Int64),
                                TyKind::Bool,
                            ),
                        );
                        (id, vec![inst])
                    }
                    GuardCmp::ValLeVal(a, b) => {
                        let (id, inst) = make_inst(
                            func,
                            &mut next_val_id,
                            "bce_le",
                            TyKind::Bool,
                            MidRValue::BinaryOp(
                                BinaryOp::Le,
                                MidOperand::value(a, TyKind::Int64),
                                MidOperand::value(b, TyKind::Int64),
                                TyKind::Bool,
                            ),
                        );
                        (id, vec![inst])
                    }
                    GuardCmp::ConstLtVal(c, b) => {
                        let (id, inst) = make_inst(
                            func,
                            &mut next_val_id,
                            "bce_clt",
                            TyKind::Bool,
                            MidRValue::BinaryOp(
                                BinaryOp::Lt,
                                MidOperand {
                                    ty: TyKind::Int64,
                                    kind: MidOperandKind::ConstInt(c),
                                },
                                MidOperand::value(b, TyKind::Int64),
                                TyKind::Bool,
                            ),
                        );
                        (id, vec![inst])
                    }
                    GuardCmp::ValLtValMinusConst(v, l, shift) => {
                        let (sub_id, sub_inst) = make_inst(
                            func,
                            &mut next_val_id,
                            "bce_lim",
                            TyKind::Int64,
                            MidRValue::BinaryOp(
                                BinaryOp::Sub,
                                MidOperand::value(l, TyKind::Int64),
                                MidOperand {
                                    ty: TyKind::Int64,
                                    kind: MidOperandKind::ConstInt(shift),
                                },
                                TyKind::Int64,
                            ),
                        );
                        let (cmp_id, cmp_inst) = make_inst(
                            func,
                            &mut next_val_id,
                            "bce_ltm",
                            TyKind::Bool,
                            MidRValue::BinaryOp(
                                BinaryOp::Lt,
                                MidOperand::value(v, TyKind::Int64),
                                MidOperand::value(sub_id, TyKind::Int64),
                                TyKind::Bool,
                            ),
                        );
                        (cmp_id, vec![sub_inst, cmp_inst])
                    }
                };
                let mut stage_insts = std::mem::take(&mut pending_insts);
                stage_insts.append(&mut cmp_insts);
                stages.push(GuardStage {
                    insts: stage_insts,
                    cond: cid,
                });
                emitted_any_for_container = true;
            }
            if !emitted_any_for_container {
                // Defensive: container had no remaining unique guards (drop unused `len_inst`).
                let _ = pending_insts;
            }
        }

        // Allocate block IDs for guard stages `1..stages.len()` (stage 0 lives in `preheader`).
        let mut guard_block_ids = Vec::<BlockId>::with_capacity(stages.len());
        guard_block_ids.push(preheader);
        for _ in 1..stages.len() {
            guard_block_ids.push(next_block_id);
            next_block_id += 1;
        }
        let last_guard_block = *guard_block_ids.last().unwrap();

        // Build value remap for cloned `fast_body` blocks.
        let mut val_remap = HashMap::<MidValueId, MidValueId>::new();
        for &old_b in &body_sorted {
            let blk = &func.blocks[old_b as usize];
            for p in &blk.params {
                val_remap.insert(p.value, next_val_id);
                next_val_id += 1;
            }
            for inst in &blk.instructions {
                val_remap.insert(inst.result, next_val_id);
                next_val_id += 1;
            }
        }
        let remap_op = |op: &mut MidOperand, map: &HashMap<MidValueId, MidValueId>| {
            if let MidOperandKind::Value(id) = &mut op.kind {
                if let Some(&mapped) = map.get(id) {
                    *id = mapped;
                }
            }
        };

        // Clone `fast_body` blocks in `body_sorted` order.
        for &old_b in &body_sorted {
            let orig = &func.blocks[old_b as usize];
            let new_b = block_remap[&old_b];
            let mut cloned_params = Vec::with_capacity(orig.params.len());
            for p in &orig.params {
                let mut incoming = Vec::with_capacity(p.incoming.len());
                for (pred, op) in &p.incoming {
                    if let Some(&mapped_pred) = block_remap.get(pred) {
                        let mut op_c = op.clone();
                        remap_op(&mut op_c, &val_remap);
                        incoming.push((mapped_pred, op_c));
                    } else if old_b == lp.header && *pred == preheader {
                        incoming.push((last_guard_block, op.clone()));
                    } else {
                        incoming.push((*pred, op.clone()));
                    }
                }
                cloned_params.push(MidBlockParam {
                    value: val_remap[&p.value],
                    source_local: p.source_local,
                    ty: p.ty.clone(),
                    incoming,
                });
            }
            let mut cloned_insts = Vec::with_capacity(orig.instructions.len());
            for (i_idx, inst) in orig.instructions.iter().enumerate() {
                let mut c = inst.clone();
                c.result = val_remap[&inst.result];
                c.effect_flow = None;
                for_each_rvalue_operand_mut(&mut c.rvalue, |op| remap_op(op, &val_remap));
                if let MidRValue::Memory(
                    MidMemoryOp::Load { alias, .. } | MidMemoryOp::Store { alias, .. },
                ) = &mut c.rvalue
                {
                    match alias {
                        MidAliasClass::ContainerData(id) | MidAliasClass::TaskFrame(id) => {
                            if let Some(&mapped) = val_remap.get(id) {
                                *id = mapped;
                            }
                        }
                        MidAliasClass::Unknown | MidAliasClass::Stack(_) => {}
                    }
                }
                if let Some(&cm_idx) = version_sites.get(&(old_b, i_idx)) {
                    if let MidRValue::RuntimeCall { args, .. } = &mut c.rvalue {
                        args[cm_idx] = MidOperand {
                            ty: TyKind::Int64,
                            kind: MidOperandKind::ConstInt(0),
                        };
                    }
                }
                cloned_insts.push(c);
            }
            let mut cloned_term = orig.terminator.clone();
            for_each_terminator_operand_mut(&mut cloned_term, |op| remap_op(op, &val_remap));
            match &mut cloned_term {
                MidTerminator::Goto(t) => {
                    if let Some(&nb) = block_remap.get(t) {
                        *t = nb;
                    }
                }
                MidTerminator::Branch {
                    then_block,
                    else_block,
                    ..
                } => {
                    if let Some(&nb) = block_remap.get(then_block) {
                        *then_block = nb;
                    }
                    if let Some(&nb) = block_remap.get(else_block) {
                        *else_block = nb;
                    }
                }
                MidTerminator::Return(_) | MidTerminator::ReturnVoid => {}
            }
            new_blocks.push(MidBlock {
                id: new_b,
                params: cloned_params,
                effect_param: None,
                instructions: cloned_insts,
                terminator: cloned_term,
            });
        }

        // Build guard blocks `1..stages.len()` and wire stage 0 into `preheader`.
        let num_stages = stages.len();
        for (idx, stage) in stages.into_iter().enumerate() {
            let next_ok = if idx + 1 < num_stages {
                guard_block_ids[idx + 1]
            } else {
                fast_header_id
            };
            let term = MidTerminator::Branch {
                cond: MidOperand::value(stage.cond, TyKind::Bool),
                then_block: next_ok,
                else_block: slow_entry_id,
            };
            if idx == 0 {
                func.blocks[preheader as usize].instructions.extend(stage.insts);
                func.blocks[preheader as usize].terminator = term;
            } else {
                new_blocks.push(MidBlock {
                    id: guard_block_ids[idx],
                    params: Vec::new(),
                    effect_param: None,
                    instructions: stage.insts,
                    terminator: term,
                });
            }
        }

        // Rewrite `lp.header` outside entry edge `preheader -> slow_entry_id`.
        for p in &mut func.blocks[lp.header as usize].params {
            for (pred, _) in &mut p.incoming {
                if *pred == preheader {
                    *pred = slow_entry_id;
                }
            }
        }

        // Duplicate exit-block `BlockParam` incoming edges from `lp.body` to `fast_body`.
        for blk in &mut func.blocks {
            if lp.body.contains(&blk.id) {
                continue;
            }
            for p in &mut blk.params {
                let mut extra = Vec::new();
                for (pred, op) in &p.incoming {
                    if let Some(&fast_pred) = block_remap.get(pred) {
                        let mut op_c = op.clone();
                        remap_op(&mut op_c, &val_remap);
                        extra.push((fast_pred, op_c));
                    }
                }
                p.incoming.extend(extra);
            }
        }

        func.blocks.extend(new_blocks);
        rebuild_tables_and_effects(func);
        any_versioned = true;
        versioned_count += 1;
    }

    any_versioned
}

pub fn run_mid_bce(
    func: &mut MidFunction,
    _layouts: &BTreeMap<String, MirTypeLayout>,
    summaries: &BTreeMap<String, CallSummary>,
) -> (bool, Vec<MidBceProof>) {
    if func.blocks.is_empty() {
        return (false, Vec::new());
    }
    // Phase 1: General loop-preheader bounds-check versioning for loops whose checked
    // `typed_list_*` sites cannot be proven statically without a preheader guard.
    let versioned_changed = version_checked_loops(func, summaries);

    let cfg = MidCfg::compute(func);
    let dom = MidDomTree::compute(&cfg);
    let mut loops = discover_natural_loops(&cfg, &dom);
    if loops.is_empty() {
        return (versioned_changed, Vec::new());
    }
    // Sort outer loops before inner loops so enclosing IV bounds feed into nested loops.
    loops.sort_by(|a, b| b.body.len().cmp(&a.body.len()).then_with(|| a.header.cmp(&b.header)));

    let mut matched_ivs: Vec<(usize, CanonicalIv)> = Vec::new();
    for (lp_idx, lp) in loops.iter().enumerate() {
        let enclosing: Vec<(BlockId, &CanonicalIv)> = matched_ivs
            .iter()
            .filter(|(_, civ)| civ.no_wrap_proven)
            .map(|(_, civ)| (civ.guarded_block, civ))
            .collect();
        let guards = collect_dom_guards(func, &cfg, &dom, lp.header, &enclosing);
        if let Some(civ) = match_canonical_iv(func, &cfg, &dom, lp, &guards) {
            matched_ivs.push((lp_idx, civ));
        }
    }

    let mut rewrites = Vec::<(BlockId, usize, Option<usize>, Option<MidBceProof>)>::new();
    let mut seen_sites = HashSet::<(BlockId, usize)>::new();
    for (lp_idx, civ) in &matched_ivs {
        let lp = &loops[*lp_idx];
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
                    && civ.can_emit_low_proof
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
                let mut resolved: Option<(MidOperand, bool, MidBoundsUpperSource)> =
                    resolve_upper_source(func, &dom, &civ.upper, container, lp.header, is_vec)
                        .map(|src| (civ.upper.clone(), civ.upper_inclusive, src));
                if resolved.is_none() && !civ.alt_uppers.is_empty() {
                    for (alt_op, alt_inc) in &civ.alt_uppers {
                        if let Some(src) =
                            resolve_upper_source(func, &dom, alt_op, container, lp.header, is_vec)
                        {
                            resolved = Some((alt_op.clone(), *alt_inc, src));
                            break;
                        }
                    }
                }
                let Some((eff_upper, eff_inclusive, upper_source)) = resolved else {
                    continue;
                };
                if !ascending_step_overflow_safe(func, civ, &eff_upper, eff_inclusive, upper_source)
                {
                    continue;
                }
                if !abcd_proves_in_bounds(
                    func,
                    civ,
                    *idx_id,
                    offset,
                    &eff_upper,
                    eff_inclusive,
                    upper_source,
                ) {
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
                let low_proof = civ.can_emit_low_proof.then(|| MidBceProof {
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
                    upper_bound: eff_upper,
                    upper_inclusive: eff_inclusive,
                    upper_source,
                });
                rewrites.push((b_id, i_idx, cm_idx, low_proof));
            }
        }
    }

    if rewrites.is_empty() {
        return (versioned_changed, Vec::new());
    }
    let mut proofs = Vec::with_capacity(rewrites.len());
    for (b_id, i_idx, cm_idx, proof_opt) in rewrites {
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
            if let Some(proof) = proof_opt {
                proofs.push(proof);
            }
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

    #[test]
    fn bce_proves_nested_strided_const_alloc_offset_minus1_and_descending_unit_step() {
        // 1. Nested strided loop (`i in 2..=5000`, `k = i + i; while k <= 5000 { flags[k - 1] = 0; k += i }`)
        //    with `flags = fill(TAG_BOOL, 1, 5000)` and `i - 1` / `k - 1` indexing.
        let strided_mir = MirFunction {
            name: "strided_sieve_pattern".into(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "flags".into(), ty: TyKind::list_of(TyKind::Bool) },
                MirLocal { id: 1, name: "i".into(), ty: TyKind::Int64 },
                MirLocal { id: 2, name: "c1".into(), ty: TyKind::Bool },
                MirLocal { id: 3, name: "im1".into(), ty: TyKind::Int64 },
                MirLocal { id: 4, name: "v".into(), ty: TyKind::Int64 },
                MirLocal { id: 5, name: "k".into(), ty: TyKind::Int64 },
                MirLocal { id: 6, name: "c2".into(), ty: TyKind::Bool },
                MirLocal { id: 7, name: "km1".into(), ty: TyKind::Int64 },
                MirLocal { id: 8, name: "a".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            0,
                            MirRValue::RuntimeCall {
                                func: "talqor_typed_list_fill_i64".into(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_BOOL),
                                    MirOperand::ConstInt(1),
                                    MirOperand::ConstInt(5000),
                                ],
                                arg_types: vec![TyKind::Int64; 3],
                                ret_ty: TyKind::list_of(TyKind::Bool),
                            },
                        ),
                        MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(2))),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(
                        2,
                        MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(1),
                            MirOperand::ConstInt(5001),
                            TyKind::Bool,
                        ),
                    )],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(2),
                        then_block: 2,
                        else_block: 6,
                    }),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![
                        MirStmt::Assign(
                            3,
                            MirRValue::BinaryOp(
                                BinaryOp::Sub,
                                MirOperand::Local(1),
                                MirOperand::ConstInt(1),
                                TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_typed_list_load_i64".into(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::Local(3),
                                    MirOperand::ConstInt(1),
                                ],
                                arg_types: vec![TyKind::Int64; 3],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(1),
                                MirOperand::Local(1),
                                TyKind::Int64,
                            ),
                        ),
                    ],
                    terminator: Some(MirTerminator::Goto(3)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![MirStmt::Assign(
                        6,
                        MirRValue::BinaryOp(
                            BinaryOp::Le,
                            MirOperand::Local(5),
                            MirOperand::ConstInt(5000),
                            TyKind::Bool,
                        ),
                    )],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(6),
                        then_block: 4,
                        else_block: 5,
                    }),
                },
                MirBlock {
                    id: 4,
                    stmts: vec![
                        MirStmt::Assign(
                            7,
                            MirRValue::BinaryOp(
                                BinaryOp::Sub,
                                MirOperand::Local(5),
                                MirOperand::ConstInt(1),
                                TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(
                            8,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_typed_list_store_i64".into(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::Local(7),
                                    MirOperand::ConstInt(0),
                                    MirOperand::ConstInt(1),
                                ],
                                arg_types: vec![TyKind::Int64; 4],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(5),
                                MirOperand::Local(1),
                                TyKind::Int64,
                            ),
                        ),
                    ],
                    terminator: Some(MirTerminator::Goto(3)),
                },
                MirBlock {
                    id: 5,
                    stmts: vec![MirStmt::Assign(
                        1,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(1),
                            MirOperand::ConstInt(1),
                            TyKind::Int64,
                        ),
                    )],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 6,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(4))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let mut mid = MidFunction::from_mir(&strided_mir).unwrap();
        let (changed, proofs) = run_mid_bce(&mut mid, &BTreeMap::new(), &BTreeMap::new());
        assert!(changed);
        assert_eq!(proofs.len(), 1, "outer const-step loop emits LowMIR proof");
        mid.verify().unwrap();
        let MidRValue::RuntimeCall { args: outer_args, .. } = &mid.blocks[2].instructions[1].rvalue
        else {
            panic!("outer load");
        };
        assert_eq!(operand_const_int(&outer_args[2]), Some(0));
        let MidRValue::RuntimeCall { args: inner_args, .. } = &mid.blocks[4].instructions[1].rvalue
        else {
            panic!("inner store");
        };
        assert_eq!(operand_const_int(&inner_args[3]), Some(0));

        // 2. Descending unit-step loop: `i = len(xs) - 1; while i >= 0 { xs[i]; i -= 1 }`.
        let desc_mir = MirFunction {
            name: "desc_loop".into(),
            sig: MirFuncSig {
                params: vec![TyKind::list_of(TyKind::Int64)],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "xs".into(), ty: TyKind::list_of(TyKind::Int64) },
                MirLocal { id: 1, name: "n".into(), ty: TyKind::Int64 },
                MirLocal { id: 2, name: "i".into(), ty: TyKind::Int64 },
                MirLocal { id: 3, name: "cond".into(), ty: TyKind::Bool },
                MirLocal { id: 4, name: "v".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_list_len_known".into(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![TyKind::list_of(TyKind::Int64)],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::BinaryOp(
                                BinaryOp::Sub,
                                MirOperand::Local(1),
                                MirOperand::ConstInt(1),
                                TyKind::Int64,
                            ),
                        ),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Gt,
                            MirOperand::Local(2),
                            MirOperand::ConstInt(-1),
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
                    stmts: vec![
                        MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_typed_list_load_i64".into(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::Local(2),
                                    MirOperand::ConstInt(2),
                                ],
                                arg_types: vec![TyKind::Int64; 3],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::BinaryOp(
                                BinaryOp::Sub,
                                MirOperand::Local(2),
                                MirOperand::ConstInt(1),
                                TyKind::Int64,
                            ),
                        ),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(4))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let mut desc_mid = MidFunction::from_mir(&desc_mir).unwrap();
        let (c_desc, _) = run_mid_bce(&mut desc_mid, &BTreeMap::new(), &BTreeMap::new());
        assert!(c_desc, "descending range(len-1, -1, -1) must be proven in-bounds");
        desc_mid.verify().unwrap();
        let MidRValue::RuntimeCall { args: d_args, .. } = &desc_mid.blocks[2].instructions[0].rvalue
        else {
            panic!("desc load");
        };
        assert_eq!(operand_const_int(&d_args[2]), Some(0));
    }

    #[test]
    fn bce_rejects_wrapping_add_mul_and_unbounded_outer_iv_propagation() {
        let list_ty = TyKind::list_of(TyKind::Int64);
        // Helper: `if i >= 2 { k = i op i; while k <= 5000 { flags[k - 1] = 0; k += 1 } }`
        // With `i` unbounded above (`max = None`), `i + i` or `i * i` can wrap negative in i64,
        // so `k - 1` must NOT have its bounds check eliminated.
        for op in [BinaryOp::Add, BinaryOp::Mul] {
            let mir = MirFunction {
                name: format!("wrap_{op:?}"),
                sig: MirFuncSig {
                    params: vec![TyKind::Int64],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal { id: 0, name: "i".into(), ty: TyKind::Int64 },
                    MirLocal { id: 1, name: "flags".into(), ty: list_ty.clone() },
                    MirLocal { id: 2, name: "g".into(), ty: TyKind::Bool },
                    MirLocal { id: 3, name: "k".into(), ty: TyKind::Int64 },
                    MirLocal { id: 4, name: "kc".into(), ty: TyKind::Bool },
                    MirLocal { id: 5, name: "km1".into(), ty: TyKind::Int64 },
                    MirLocal { id: 6, name: "tmp".into(), ty: TyKind::Int64 },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(
                                1,
                                MirRValue::RuntimeCall {
                                    func: "talqor_typed_list_fill_i64".into(),
                                    args: vec![
                                        MirOperand::ConstInt(crate::runtime::TAG_INT),
                                        MirOperand::ConstInt(1),
                                        MirOperand::ConstInt(5000),
                                    ],
                                    arg_types: vec![TyKind::Int64; 3],
                                    ret_ty: list_ty.clone(),
                                },
                            ),
                            MirStmt::Assign(
                                2,
                                MirRValue::BinaryOp(
                                    BinaryOp::Ge,
                                    MirOperand::Local(0),
                                    MirOperand::ConstInt(2),
                                    TyKind::Bool,
                                ),
                            ),
                        ],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(2),
                            then_block: 1,
                            else_block: 4,
                        }),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            3,
                            MirRValue::BinaryOp(
                                op,
                                MirOperand::Local(0),
                                MirOperand::Local(0),
                                TyKind::Int64,
                            ),
                        )],
                        terminator: Some(MirTerminator::Goto(2)),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![MirStmt::Assign(
                            4,
                            MirRValue::BinaryOp(
                                BinaryOp::Le,
                                MirOperand::Local(3),
                                MirOperand::ConstInt(5000),
                                TyKind::Bool,
                            ),
                        )],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(4),
                            then_block: 3,
                            else_block: 4,
                        }),
                    },
                    MirBlock {
                        id: 3,
                        stmts: vec![
                            MirStmt::Assign(
                                5,
                                MirRValue::BinaryOp(
                                    BinaryOp::Sub,
                                    MirOperand::Local(3),
                                    MirOperand::ConstInt(1),
                                    TyKind::Int64,
                                ),
                            ),
                            MirStmt::Assign(
                                6,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_typed_list_store_i64".into(),
                                    args: vec![
                                        MirOperand::Local(1),
                                        MirOperand::Local(5),
                                        MirOperand::ConstInt(0),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: vec![TyKind::Int64; 4],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(
                                3,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(3),
                                    MirOperand::ConstInt(1),
                                    TyKind::Int64,
                                ),
                            ),
                        ],
                        terminator: Some(MirTerminator::Goto(2)),
                    },
                    MirBlock {
                        id: 4,
                        stmts: vec![],
                        terminator: Some(MirTerminator::Return(MirOperand::ConstInt(0))),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            };
            let mut mid = MidFunction::from_mir(&mir).unwrap();
            let (changed, _) = run_mid_bce(&mut mid, &BTreeMap::new(), &BTreeMap::new());
            assert!(
                !changed,
                "unbounded i >= 2 with wrapping {op:?} must not eliminate bounds check"
            );
        }

        // Unbounded outer inclusive loop `i = 2; while i <= n { k = i; while k <= 5000 { flags[k - 1] = 0; k += 1 }; i += 1 }`:
        // `i` can wrap at `n == i64::MAX`, so `no_wrap_proven` is false and `i >= 2` must NOT
        // propagate into inner `k`.
        let outer_wrap_mir = MirFunction {
            name: "outer_wrap".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "n".into(), ty: TyKind::Int64 },
                MirLocal { id: 1, name: "flags".into(), ty: list_ty.clone() },
                MirLocal { id: 2, name: "i".into(), ty: TyKind::Int64 },
                MirLocal { id: 3, name: "ic".into(), ty: TyKind::Bool },
                MirLocal { id: 4, name: "k".into(), ty: TyKind::Int64 },
                MirLocal { id: 5, name: "kc".into(), ty: TyKind::Bool },
                MirLocal { id: 6, name: "km1".into(), ty: TyKind::Int64 },
                MirLocal { id: 7, name: "tmp".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_typed_list_fill_i64".into(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_INT),
                                    MirOperand::ConstInt(1),
                                    MirOperand::ConstInt(5000),
                                ],
                                arg_types: vec![TyKind::Int64; 3],
                                ret_ty: list_ty,
                            },
                        ),
                        MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(2))),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Le,
                            MirOperand::Local(2),
                            MirOperand::Local(0),
                            TyKind::Bool,
                        ),
                    )],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(3),
                        then_block: 2,
                        else_block: 6,
                    }),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![MirStmt::Assign(4, MirRValue::Use(MirOperand::Local(2)))],
                    terminator: Some(MirTerminator::Goto(3)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![MirStmt::Assign(
                        5,
                        MirRValue::BinaryOp(
                            BinaryOp::Le,
                            MirOperand::Local(4),
                            MirOperand::ConstInt(5000),
                            TyKind::Bool,
                        ),
                    )],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(5),
                        then_block: 4,
                        else_block: 5,
                    }),
                },
                MirBlock {
                    id: 4,
                    stmts: vec![
                        MirStmt::Assign(
                            6,
                            MirRValue::BinaryOp(
                                BinaryOp::Sub,
                                MirOperand::Local(4),
                                MirOperand::ConstInt(1),
                                TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_typed_list_store_i64".into(),
                                args: vec![
                                    MirOperand::Local(1),
                                    MirOperand::Local(6),
                                    MirOperand::ConstInt(0),
                                    MirOperand::ConstInt(1),
                                ],
                                arg_types: vec![TyKind::Int64; 4],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            4,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(4),
                                MirOperand::ConstInt(1),
                                TyKind::Int64,
                            ),
                        ),
                    ],
                    terminator: Some(MirTerminator::Goto(3)),
                },
                MirBlock {
                    id: 5,
                    stmts: vec![MirStmt::Assign(
                        2,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(2),
                            MirOperand::ConstInt(1),
                            TyKind::Int64,
                        ),
                    )],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 6,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::ConstInt(0))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let mut outer_mid = MidFunction::from_mir(&outer_wrap_mir).unwrap();
        let (outer_changed, _) = run_mid_bce(&mut outer_mid, &BTreeMap::new(), &BTreeMap::new());
        assert!(
            !outer_changed,
            "unbounded outer inclusive IV must not leak init_min into inner loop DomGuards"
        );
    }

    #[test]
    fn bce_proves_triangular_j_eq_i_plus_1_and_versions_affine_and_descending_loops_idempotently() {
        let list_ty = TyKind::list_of(TyKind::Int64);

        // 1. Triangular nested loop `for i in 0..n { for j in i + 1..n { xs[j] } }` (`NBody` pattern):
        // must prove `xs[j]` statically with ZERO versioning (block count stays 6).
        let tri_mir = MirFunction {
            name: "triangular".into(),
            sig: MirFuncSig {
                params: vec![list_ty.clone()],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "xs".into(), ty: list_ty.clone() },
                MirLocal { id: 1, name: "n".into(), ty: TyKind::Int64 },
                MirLocal { id: 2, name: "i".into(), ty: TyKind::Int64 },
                MirLocal { id: 3, name: "ic".into(), ty: TyKind::Bool },
                MirLocal { id: 4, name: "j".into(), ty: TyKind::Int64 },
                MirLocal { id: 5, name: "jc".into(), ty: TyKind::Bool },
                MirLocal { id: 6, name: "acc".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_list_len_known".into(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![list_ty.clone()],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(0))),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(2),
                            MirOperand::Local(1),
                            TyKind::Bool,
                        ),
                    )],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(3),
                        then_block: 2,
                        else_block: 5,
                    }),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![MirStmt::Assign(
                        4,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(2),
                            MirOperand::ConstInt(1),
                            TyKind::Int64,
                        ),
                    )],
                    terminator: Some(MirTerminator::Goto(3)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![MirStmt::Assign(
                        5,
                        MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(4),
                            MirOperand::Local(1),
                            TyKind::Bool,
                        ),
                    )],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(5),
                        then_block: 4,
                        else_block: 6,
                    }),
                },
                MirBlock {
                    id: 4,
                    stmts: vec![
                        MirStmt::Assign(
                            6,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_typed_list_load_i64".into(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::Local(4),
                                    MirOperand::ConstInt(1),
                                ],
                                arg_types: vec![TyKind::Int64; 3],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            4,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(4),
                                MirOperand::ConstInt(1),
                                TyKind::Int64,
                            ),
                        ),
                    ],
                    terminator: Some(MirTerminator::Goto(3)),
                },
                MirBlock {
                    id: 5,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(6))),
                },
                MirBlock {
                    id: 6,
                    stmts: vec![MirStmt::Assign(
                        2,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(2),
                            MirOperand::ConstInt(1),
                            TyKind::Int64,
                        ),
                    )],
                    terminator: Some(MirTerminator::Goto(1)),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let mut tri_mid = MidFunction::from_mir(&tri_mir).unwrap();
        let (tri_changed, _) = run_mid_bce(&mut tri_mid, &BTreeMap::new(), &BTreeMap::new());
        assert!(tri_changed, "triangular j = i + 1..n must prove static BCE");
        tri_mid.verify().unwrap();
        assert_eq!(tri_mid.blocks.len(), 7, "static triangular BCE must not clone blocks");
        let MidRValue::RuntimeCall { args: t_args, .. } = &tri_mid.blocks[4].instructions[0].rvalue
        else {
            panic!("expected load");
        };
        assert_eq!(operand_const_int(&t_args[2]), Some(0));

        // 2. General loop-preheader versioning on descending loop with invariant `n1` and `i`
        // (plus `c + r` / `c - r + 7` affine indices) + idempotency on second run.
        let ver_mir = MirFunction {
            name: "versioned_affine".into(),
            sig: MirFuncSig {
                params: vec![list_ty.clone(), TyKind::Int64],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal { id: 0, name: "v".into(), ty: list_ty },
                MirLocal { id: 1, name: "c".into(), ty: TyKind::Int64 },
                MirLocal { id: 2, name: "r".into(), ty: TyKind::Int64 },
                MirLocal { id: 3, name: "rc".into(), ty: TyKind::Bool },
                MirLocal { id: 4, name: "idx1".into(), ty: TyKind::Int64 },
                MirLocal { id: 5, name: "idx2".into(), ty: TyKind::Int64 },
                MirLocal { id: 6, name: "idx3".into(), ty: TyKind::Int64 },
                MirLocal { id: 7, name: "a".into(), ty: TyKind::Int64 },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(0)))],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(2),
                            MirOperand::ConstInt(8),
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
                    stmts: vec![
                        MirStmt::Assign(
                            4,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(1),
                                MirOperand::Local(2),
                                TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::BinaryOp(
                                BinaryOp::Sub,
                                MirOperand::Local(1),
                                MirOperand::Local(2),
                                TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(
                            6,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(5),
                                MirOperand::ConstInt(7),
                                TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_typed_list_load_i64".into(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::Local(4),
                                    MirOperand::ConstInt(2),
                                ],
                                arg_types: vec![TyKind::Int64; 3],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_typed_list_store_i64".into(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::Local(6),
                                    MirOperand::Local(7),
                                    MirOperand::ConstInt(2),
                                ],
                                arg_types: vec![TyKind::Int64; 4],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(2),
                                MirOperand::ConstInt(1),
                                TyKind::Int64,
                            ),
                        ),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::ConstInt(0))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let mut ver_mid = MidFunction::from_mir(&ver_mir).unwrap();
        let (v_changed, _) = run_mid_bce(&mut ver_mid, &BTreeMap::new(), &BTreeMap::new());
        assert!(v_changed, "affine c+r / c-r+7 loop must be preheader-versioned");
        ver_mid.verify().unwrap();
        let unchecked_count: usize = ver_mid
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .filter(|inst| {
                matches!(
                    &inst.rvalue,
                    MidRValue::RuntimeCall { func: name, args, .. }
                        if check_mode_arg_index(name)
                            .and_then(|ci| args.get(ci))
                            .and_then(operand_const_int)
                            == Some(0)
                )
            })
            .count();
        assert_eq!(unchecked_count, 2, "fast-path loop must have both accesses unchecked");
        // Second pass must be strictly idempotent (never double-version the slow-path fallback).
        let blocks_after_first = ver_mid.blocks.len();
        let (v_changed_2, _) = run_mid_bce(&mut ver_mid, &BTreeMap::new(), &BTreeMap::new());
        assert!(!v_changed_2, "loop versioning must be idempotent across repeated runs");
        assert_eq!(ver_mid.blocks.len(), blocks_after_first);

        // Even after `MidLICM` hoists an instruction into `slow_entry` (`Goto(slow_header)`),
        // a subsequent `run_mid_bce` pass must STILL recognize the versioned slow loop and not double-version.
        let slow_entry_idx = ver_mid
            .blocks
            .iter()
            .position(|b| b.id != 0 && matches!(b.terminator, MidTerminator::Goto(1)))
            .expect("expected slow_entry Goto(1) block");
        let dummy_local = alloc_scalar_source_local(&mut ver_mid, "licm_hoist", TyKind::Int64);
        let dummy_vid = ver_mid.values.len() as MidValueId;
        ver_mid.blocks[slow_entry_idx]
            .instructions
            .push(MidInstruction {
                result: dummy_vid,
                source_local: dummy_local,
                ty: TyKind::Int64,
                rvalue: MidRValue::Use(MidOperand {
                    ty: TyKind::Int64,
                    kind: MidOperandKind::ConstInt(42),
                }),
                effect: MidEffectKind::Pure,
                effect_flow: None,
            });
        rebuild_tables_and_effects(&mut ver_mid);
        ver_mid.verify().unwrap();
        let (v_changed_3, _) = run_mid_bce(&mut ver_mid, &BTreeMap::new(), &BTreeMap::new());
        assert!(
            !v_changed_3,
            "MidLICM hoisting into slow_entry must not trigger double versioning"
        );
        assert_eq!(ver_mid.blocks.len(), blocks_after_first);
    }
}
