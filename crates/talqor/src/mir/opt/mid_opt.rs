//! Shared MidMIR analysis, CFG/effect maintenance, ARC-safe 3B de-SSA bridge,
//! and the `MidOptPass` production driver (Milestone 3B Track 1).
//!
//! Operates directly on persistent SSA [`MidFunction`] across *all* functions
//! (including pointers, objects, typed lists, structs, and strings), solving
//! the scalar-only exclusion in `paper/talqor_advice.md` #6 while preserving
//! `MidVerifier` invariants and `MidEffectFlow` chains.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::low::ParamOwnership;
use crate::mir::mid::{
    is_safe_const_int_div_mod, MidAliasClass, MidBlock, MidBlockParam, MidEffectDefinition,
    MidEffectFlow, MidEffectId, MidEffectKind, MidEffectParam, MidEffectValue, MidFunction,
    MidInstruction, MidMemoryOp, MidOperand, MidOperandKind, MidRValue, MidTerminator, MidValue,
    MidValueDefinition, MidValueId,
};
use crate::mir::{
    BlockId, LocalId, MirBlock, MirFunction, MirLocal, MirModule, MirOperand, MirRValue, MirStmt,
    MirTerminator, MirTypeLayout,
};

use super::call_summary::{analyze_module_summaries, CallSummary};
use super::devirt::run_mid_devirt;
use super::effect::{classify_runtime_call, RuntimeEffect};
use super::mid_bce::{run_mid_bce, MidBceProof};
use super::mid_gvn::run_mid_gvn;
use super::mid_inline::run_mid_inliner;
use super::mid_licm::run_mid_licm;
use super::mid_sccp::run_mid_sccp;
use super::pass::{MirPass, OptLevel, PassContext, PassResult};
use super::verify::verify_function;

/// Module-level MidMIR carrier pairing each function with its `moved_locals`
/// set, static ADR 0013 layout table, and verified BCE proof records.
#[derive(Debug, Clone)]
pub struct MidModule {
    pub functions: Vec<MidFunction>,
    pub moved_locals: Vec<HashSet<LocalId>>,
    pub type_layouts: BTreeMap<String, MirTypeLayout>,
    pub bce_proofs: BTreeMap<String, Vec<MidBceProof>>,
}

/// General production optimizer operating on persistent SSA [`MidFunction`].
#[derive(Debug, Default)]
pub struct MidOptPass;

impl MirPass for MidOptPass {
    fn name(&self) -> &'static str {
        "mid_opt"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_mid_opt {
            return PassResult::unchanged();
        }

        let mut summaries = analyze_module_summaries(module);
        // `MidOptPass` runs after `MidArcOptPass` T1 (`#140`); mark any callee with a
        // promoted `Move`/`MoveUnique` parameter as potentially releasing on exit since
        // `analyze_module_summaries` inspects `MirFunction` without `ctx.call_abis()`,
        // then propagate transitively across direct callers (`#148` §3).
        for (name, abi) in ctx.call_abis() {
            if abi
                .param_ownership
                .iter()
                .any(|o| matches!(o, ParamOwnership::Move | ParamOwnership::MoveUnique))
            {
                if let Some(summary) = summaries.get_mut(name) {
                    summary.effects.releases = true;
                }
            }
        }
        propagate_transitive_releases(module, &mut summaries);
        let mut mid_functions = Vec::with_capacity(module.functions.len());
        let mut moved_locals = Vec::with_capacity(module.functions.len());
        let mut lowered_indices = Vec::new();

        for (idx, func) in module.functions.iter().enumerate() {
            if let Ok(mid) = MidFunction::from_mir(func) {
                lowered_indices.push(idx);
                mid_functions.push(mid);
                moved_locals.push(func.moved_locals.clone());
            }
        }
        if mid_functions.is_empty() {
            return PassResult::unchanged();
        }

        let mut mid_module = MidModule {
            functions: mid_functions,
            moved_locals,
            type_layouts: module.type_layouts.clone(),
            bce_proofs: BTreeMap::new(),
        };
        let mut fn_changed = vec![false; mid_module.functions.len()];

        for (i, func) in mid_module.functions.iter_mut().enumerate() {
            fn_changed[i] |= run_verified(func, run_mid_sccp);
        }

        // Closed-world CHA/RTA devirtualization (`devirt -> mid_inline -> devirt`, ADR 0015 §4).
        let devirt_1 = run_mid_devirt(&mut mid_module);
        for (i, did) in devirt_1.into_iter().enumerate() {
            fn_changed[i] |= did;
        }

        if ctx.enable_inlining {
            let inlined = run_mid_inliner(&mut mid_module);
            let mut any_inlined = false;
            for (i, did_inline) in inlined.into_iter().enumerate() {
                fn_changed[i] |= did_inline;
                any_inlined |= did_inline;
            }
            if any_inlined {
                let devirt_2 = run_mid_devirt(&mut mid_module);
                for (i, did) in devirt_2.into_iter().enumerate() {
                    fn_changed[i] |= did;
                }
            }
        }

        let layouts = &mid_module.type_layouts;
        for (i, func) in mid_module.functions.iter_mut().enumerate() {
            let moved = &mid_module.moved_locals[i];
            let mut c = fn_changed[i];
            c |= run_verified(func, run_mid_sccp);
            c |= run_verified(func, |f| run_mid_gvn(f, layouts, &summaries));
            c |= run_verified(func, |f| {
                eliminate_dead_pure_instructions(f, layouts, moved)
            });
            c |= run_verified(func, |f| run_mid_licm(f, layouts, &summaries));
            c |= run_verified(func, |f| run_mid_gvn(f, layouts, &summaries));
            c |= run_verified(func, |f| {
                eliminate_dead_pure_instructions(f, layouts, moved)
            });
            c |= run_verified(func, |f| run_mid_list_prereserve(f, &summaries));
            // Run MidBCE last so recorded `MidBceProof` value/instruction indices stay exact.
            if ctx.enable_bounds {
                let mut proofs = Vec::new();
                let bce_changed = run_verified(func, |f| {
                    let (did, emitted) = run_mid_bce(f, layouts, &summaries);
                    if did {
                        proofs = emitted;
                    }
                    did
                });
                if bce_changed {
                    c = true;
                    mid_module.bce_proofs.insert(func.name.clone(), proofs);
                }
            }
            fn_changed[i] = c;
        }

        let mut any_committed = false;
        for (slot, &orig_idx) in lowered_indices.iter().enumerate() {
            if !fn_changed[slot] {
                continue;
            }
            let mid_fn = &mid_module.functions[slot];
            if mid_fn.verify().is_err() {
                continue;
            }
            if let Ok(lowered) = mid_to_mir_arc_safe(
                mid_fn,
                &mid_module.moved_locals[slot],
                &mid_module.type_layouts,
            ) {
                module.functions[orig_idx] = lowered;
                any_committed = true;
            }
        }

        if any_committed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

fn run_verified(func: &mut MidFunction, pass: impl FnOnce(&mut MidFunction) -> bool) -> bool {
    let snapshot = func.clone();
    if !pass(func) {
        return false;
    }
    if func.verify().is_ok() {
        true
    } else {
        *func = snapshot;
        false
    }
}

pub(crate) fn compute_mid_effect(rvalue: &MidRValue) -> MidEffectKind {
    match rvalue {
        MidRValue::BinaryOp(op @ (BinaryOp::Div | BinaryOp::Mod), left, right, _) => {
            if left.ty == TyKind::Float64
                || right.ty == TyKind::Float64
                || is_safe_const_int_div_mod(*op, operand_const_int(left), operand_const_int(right))
            {
                MidEffectKind::Pure
            } else {
                MidEffectKind::Control
            }
        }
        MidRValue::Use(_)
        | MidRValue::BinaryOp(..)
        | MidRValue::UnaryOp(..)
        | MidRValue::FuncAddr(_) => MidEffectKind::Pure,
        MidRValue::Memory(MidMemoryOp::Load { .. }) => MidEffectKind::Read,
        MidRValue::Memory(MidMemoryOp::Store { .. }) => MidEffectKind::Write,
        MidRValue::Memory(MidMemoryOp::Guard(_) | MidMemoryOp::Assume(_)) => MidEffectKind::Control,
        MidRValue::StringLit(_)
        | MidRValue::ImmortalStringLit(_)
        | MidRValue::StrFromInt(_)
        | MidRValue::StrFromFloat(_)
        | MidRValue::StrConcat(..) => MidEffectKind::Allocate,
        MidRValue::PrintInt(_)
        | MidRValue::PrintFloat(_)
        | MidRValue::PrintBool(_)
        | MidRValue::PrintStr(_)
        | MidRValue::StringBuilderAppendLiteral { .. } => MidEffectKind::Write,
        MidRValue::Call { .. }
        | MidRValue::VirtualCall { .. }
        | MidRValue::RuntimeCall { .. }
        | MidRValue::ClosureCall { .. }
        | MidRValue::PowInt(..)
        | MidRValue::PowFloat(..) => MidEffectKind::Unknown,
    }
}

pub(crate) fn operand_const_int(operand: &MidOperand) -> Option<i64> {
    match operand.kind {
        MidOperandKind::ConstInt(value) => Some(value),
        _ => None,
    }
}

/// Returns a deterministic all-zero operand per ADR 0014 §4.1.1, or `None` for
/// `TyKind::Void` (never emit `Use(zero)` for `Void`).
pub(crate) fn typed_zero_operand(ty: &TyKind) -> Option<MidOperand> {
    match ty {
        TyKind::Void => None,
        TyKind::Float64 => Some(MidOperand {
            ty: TyKind::Float64,
            kind: MidOperandKind::ConstFloat(0.0),
        }),
        TyKind::Bool => Some(MidOperand {
            ty: TyKind::Bool,
            kind: MidOperandKind::ConstBool(false),
        }),
        _ => Some(MidOperand {
            ty: TyKind::Int64,
            kind: MidOperandKind::ConstInt(0),
        }),
    }
}

/// Bit-exact operand equality using `f64::to_bits()` so `NaN` converges and
/// `-0.0` remains distinct from `+0.0`.
pub(crate) fn mid_operand_bits_eq(left: &MidOperand, right: &MidOperand) -> bool {
    if left.ty != right.ty {
        return false;
    }
    match (&left.kind, &right.kind) {
        (MidOperandKind::Value(a), MidOperandKind::Value(b)) => a == b,
        (MidOperandKind::ConstInt(a), MidOperandKind::ConstInt(b)) => a == b,
        (MidOperandKind::ConstFloat(a), MidOperandKind::ConstFloat(b)) => a.to_bits() == b.to_bits(),
        (MidOperandKind::ConstBool(a), MidOperandKind::ConstBool(b)) => a == b,
        _ => false,
    }
}

pub(crate) fn is_arc_or_managed_ty(ty: &TyKind, layouts: &BTreeMap<String, MirTypeLayout>) -> bool {
    if *ty == TyKind::Any || crate::codegen::arc_cleanup_tag(ty).is_some() {
        return true;
    }
    matches!(ty, TyKind::Class(name) if layouts.get(name).is_some_and(|l| l.is_structure))
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum MidOperandKey {
    Value(MidValueId),
    ConstInt(i64),
    ConstFloatBits(u64),
    ConstBool(bool),
}

impl MidOperandKey {
    pub(crate) fn from_operand(operand: &MidOperand) -> Self {
        match operand.kind {
            MidOperandKind::Value(id) => Self::Value(id),
            MidOperandKind::ConstInt(v) => Self::ConstInt(v),
            MidOperandKind::ConstFloat(v) => Self::ConstFloatBits(v.to_bits()),
            MidOperandKind::ConstBool(v) => Self::ConstBool(v),
        }
    }
}

pub(crate) fn terminator_successors(terminator: &MidTerminator) -> Vec<BlockId> {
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

pub(crate) fn for_each_rvalue_operand<'a>(rvalue: &'a MidRValue, mut f: impl FnMut(&'a MidOperand)) {
    match rvalue {
        MidRValue::Use(op)
        | MidRValue::UnaryOp(_, op, _)
        | MidRValue::PrintInt(op)
        | MidRValue::PrintFloat(op)
        | MidRValue::PrintBool(op)
        | MidRValue::PrintStr(op)
        | MidRValue::StrFromInt(op)
        | MidRValue::StrFromFloat(op)
        | MidRValue::StringBuilderAppendLiteral { builder: op, .. } => f(op),
        MidRValue::BinaryOp(_, l, r, _)
        | MidRValue::StrConcat(l, r)
        | MidRValue::PowInt(l, r)
        | MidRValue::PowFloat(l, r) => {
            f(l);
            f(r);
        }
        MidRValue::Call { args, .. } | MidRValue::RuntimeCall { args, .. } => {
            for arg in args {
                f(arg);
            }
        }
        MidRValue::ClosureCall { closure, args, .. } => {
            f(closure);
            for arg in args {
                f(arg);
            }
        }
        MidRValue::VirtualCall { receiver, args, .. } => {
            f(receiver);
            for arg in args {
                f(arg);
            }
        }
        MidRValue::Memory(mem) => match mem {
            MidMemoryOp::Load { address, .. }
            | MidMemoryOp::Guard(address)
            | MidMemoryOp::Assume(address) => f(address),
            MidMemoryOp::Store { address, value, .. } => {
                f(address);
                f(value);
            }
        },
        MidRValue::FuncAddr(_)
        | MidRValue::StringLit(_)
        | MidRValue::ImmortalStringLit(_) => {}
    }
}

pub(crate) fn for_each_rvalue_operand_mut(
    rvalue: &mut MidRValue,
    mut f: impl FnMut(&mut MidOperand),
) {
    match rvalue {
        MidRValue::Use(op)
        | MidRValue::UnaryOp(_, op, _)
        | MidRValue::PrintInt(op)
        | MidRValue::PrintFloat(op)
        | MidRValue::PrintBool(op)
        | MidRValue::PrintStr(op)
        | MidRValue::StrFromInt(op)
        | MidRValue::StrFromFloat(op)
        | MidRValue::StringBuilderAppendLiteral { builder: op, .. } => f(op),
        MidRValue::BinaryOp(_, l, r, _)
        | MidRValue::StrConcat(l, r)
        | MidRValue::PowInt(l, r)
        | MidRValue::PowFloat(l, r) => {
            f(l);
            f(r);
        }
        MidRValue::Call { args, .. } | MidRValue::RuntimeCall { args, .. } => {
            for arg in args {
                f(arg);
            }
        }
        MidRValue::ClosureCall { closure, args, .. } => {
            f(closure);
            for arg in args {
                f(arg);
            }
        }
        MidRValue::VirtualCall { receiver, args, .. } => {
            f(receiver);
            for arg in args {
                f(arg);
            }
        }
        MidRValue::Memory(mem) => match mem {
            MidMemoryOp::Load { address, .. }
            | MidMemoryOp::Guard(address)
            | MidMemoryOp::Assume(address) => f(address),
            MidMemoryOp::Store { address, value, .. } => {
                f(address);
                f(value);
            }
        },
        MidRValue::FuncAddr(_)
        | MidRValue::StringLit(_)
        | MidRValue::ImmortalStringLit(_) => {}
    }
}

pub(crate) fn for_each_terminator_operand<'a>(
    terminator: &'a MidTerminator,
    mut f: impl FnMut(&'a MidOperand),
) {
    match terminator {
        MidTerminator::Return(op) | MidTerminator::Branch { cond: op, .. } => f(op),
        MidTerminator::ReturnVoid | MidTerminator::Goto(_) => {}
    }
}

pub(crate) fn for_each_terminator_operand_mut(
    terminator: &mut MidTerminator,
    mut f: impl FnMut(&mut MidOperand),
) {
    match terminator {
        MidTerminator::Return(op) | MidTerminator::Branch { cond: op, .. } => f(op),
        MidTerminator::ReturnVoid | MidTerminator::Goto(_) => {}
    }
}

pub(crate) fn strip_copy_aliases(func: &MidFunction, mut id: MidValueId) -> MidValueId {
    let mut seen = HashSet::new();
    while seen.insert(id) {
        let Some(val) = func.values.get(id as usize) else {
            break;
        };
        let MidValueDefinition::Instruction { block, index } = val.definition else {
            break;
        };
        let Some(inst) = func
            .blocks
            .get(block as usize)
            .and_then(|blk| blk.instructions.get(index))
        else {
            break;
        };
        match inst.rvalue {
            MidRValue::Use(MidOperand {
                kind: MidOperandKind::Value(src),
                ..
            }) => id = src,
            _ => break,
        }
    }
    id
}

#[derive(Debug, Clone)]
pub(crate) struct MidCfg {
    pub preds: Vec<Vec<BlockId>>,
    pub succs: Vec<Vec<BlockId>>,
}

impl MidCfg {
    pub(crate) fn compute(func: &MidFunction) -> Self {
        let n = func.blocks.len();
        let mut pred_sets = vec![BTreeSet::new(); n];
        let mut succ_sets = vec![BTreeSet::new(); n];
        for block in &func.blocks {
            for succ in terminator_successors(&block.terminator) {
                if (succ as usize) < n {
                    succ_sets[block.id as usize].insert(succ);
                    pred_sets[succ as usize].insert(block.id);
                }
            }
        }
        Self {
            preds: pred_sets
                .into_iter()
                .map(|s| s.into_iter().collect())
                .collect(),
            succs: succ_sets
                .into_iter()
                .map(|s| s.into_iter().collect())
                .collect(),
        }
    }
}

#[derive(Debug, Clone)]
pub(crate) struct MidDomTree {
    pub dominators: Vec<BTreeSet<BlockId>>,
    pub children: Vec<Vec<BlockId>>,
}

impl MidDomTree {
    pub(crate) fn compute(cfg: &MidCfg) -> Self {
        let n = cfg.preds.len();
        if n == 0 {
            return Self {
                dominators: Vec::new(),
                children: Vec::new(),
            };
        }
        let all: BTreeSet<BlockId> = (0..n as BlockId).collect();
        let mut dominators = vec![all.clone(); n];
        dominators[0] = BTreeSet::from([0]);
        let mut changed = true;
        while changed {
            changed = false;
            for b in 1..n {
                if cfg.preds[b].is_empty() {
                    continue;
                }
                let mut next = all.clone();
                for &p in &cfg.preds[b] {
                    next = next.intersection(&dominators[p as usize]).copied().collect();
                }
                next.insert(b as BlockId);
                if next != dominators[b] {
                    dominators[b] = next;
                    changed = true;
                }
            }
        }
        let mut idom = vec![None; n];
        for b in 1..n {
            let strict: Vec<BlockId> = dominators[b]
                .iter()
                .copied()
                .filter(|&d| d as usize != b)
                .collect();
            idom[b] = strict.iter().copied().find(|&cand| {
                strict
                    .iter()
                    .all(|&other| other == cand || dominators[cand as usize].contains(&other))
            });
        }
        let mut children = vec![Vec::new(); n];
        for (b, parent) in idom.iter().enumerate().skip(1) {
            if let Some(p) = parent {
                children[*p as usize].push(b as BlockId);
            }
        }
        for bucket in &mut children {
            bucket.sort_unstable();
        }
        Self {
            dominators,
            children,
        }
    }

    pub(crate) fn dominates(&self, a: BlockId, b: BlockId) -> bool {
        self.dominators
            .get(b as usize)
            .is_some_and(|set| set.contains(&a))
    }

    pub(crate) fn def_strictly_dominates(
        &self,
        func: &MidFunction,
        val: MidValueId,
        block: BlockId,
        index: usize,
    ) -> bool {
        let Some(v) = func.values.get(val as usize) else {
            return false;
        };
        match v.definition {
            MidValueDefinition::Parameter { .. } | MidValueDefinition::ZeroInit => true,
            MidValueDefinition::BlockParam { block: db } => self.dominates(db, block),
            MidValueDefinition::Instruction {
                block: db,
                index: di,
            } => {
                if db == block {
                    di < index
                } else {
                    self.dominates(db, block)
                }
            }
        }
    }
}

#[derive(Debug, Clone)]
pub(crate) struct MidLoopInfo {
    pub header: BlockId,
    pub latches: BTreeSet<BlockId>,
    pub body: BTreeSet<BlockId>,
}

pub(crate) fn discover_natural_loops(cfg: &MidCfg, dom: &MidDomTree) -> Vec<MidLoopInfo> {
    let mut by_header: BTreeMap<BlockId, MidLoopInfo> = BTreeMap::new();
    for (tail_idx, succs) in cfg.succs.iter().enumerate() {
        let tail = tail_idx as BlockId;
        for &header in succs {
            if !dom.dominates(header, tail) {
                continue;
            }
            let entry = by_header.entry(header).or_insert_with(|| MidLoopInfo {
                header,
                latches: BTreeSet::new(),
                body: BTreeSet::from([header]),
            });
            entry.latches.insert(tail);
            let mut work = VecDeque::new();
            if entry.body.insert(tail) {
                work.push_back(tail);
            }
            while let Some(cur) = work.pop_front() {
                for &pred in &cfg.preds[cur as usize] {
                    if entry.body.insert(pred) {
                        work.push_back(pred);
                    }
                }
            }
        }
    }
    let mut loops: Vec<MidLoopInfo> = by_header.into_values().collect();
    loops.sort_by_key(|lp| (lp.body.len(), lp.header));
    loops
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum MidMemoryRegion {
    ListLen,
    /// Separate from `ListLen` (`#43` §2): `talqor_list_prepare_tag_write` and
    /// `reserve` reallocate `data_ptr` without modifying `len`.
    ListDataPtr,
    ListData,
    VecLen,
    VecData,
    /// `class_name` is `Some(name)` ONLY when the base is a direct non-`PtrOffset`,
    /// non-`is_structure` `TyKind::Class(name)` (`#43` §2).
    ObjField {
        class_name: Option<String>,
        offset: Option<i64>,
    },
    Stack(LocalId),
    TaskFrame,
    AnyHeap,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ClobberSet {
    None,
    Regions(Vec<MidMemoryRegion>),
    AllHeap,
}

pub(crate) fn regions_may_alias(a: &MidMemoryRegion, b: &MidMemoryRegion) -> bool {
    use MidMemoryRegion::*;
    match (a, b) {
        (AnyHeap, _) | (_, AnyHeap) => true,
        (ListLen, ListLen)
        | (ListDataPtr, ListDataPtr)
        | (ListData, ListData)
        | (VecLen, VecLen)
        | (VecData, VecData)
        | (TaskFrame, TaskFrame) => true,
        (Stack(l1), Stack(l2)) => l1 == l2,
        (
            ObjField {
                class_name: c1,
                offset: o1,
            },
            ObjField {
                class_name: c2,
                offset: o2,
            },
        ) => {
            // StructSlot / PtrOffset / I64 / Object / Any use `class_name: None, offset: None`
            // and conservatively alias all object fields (including embedded InlineStruct slices).
            let classes_overlap = match (c1, c2) {
                (Some(n1), Some(n2)) => n1 == n2,
                _ => return true,
            };
            if !classes_overlap {
                return false;
            }
            match (o1, o2) {
                (Some(a_off), Some(b_off)) => a_off.abs_diff(*b_off) < 8,
                _ => true,
            }
        }
        _ => false,
    }
}

pub(crate) fn clobber_affects(clobber: &ClobberSet, region: &MidMemoryRegion) -> bool {
    match clobber {
        ClobberSet::None => false,
        ClobberSet::AllHeap => true,
        ClobberSet::Regions(regs) => regs.iter().any(|r| regions_may_alias(r, region)),
    }
}

fn is_ptr_offset_value(func: &MidFunction, id: MidValueId) -> bool {
    let root = strip_copy_aliases(func, id);
    let Some(val) = func.values.get(root as usize) else {
        return false;
    };
    let MidValueDefinition::Instruction { block, index } = val.definition else {
        return false;
    };
    func.blocks
        .get(block as usize)
        .and_then(|b| b.instructions.get(index))
        .is_some_and(|inst| {
            matches!(
                &inst.rvalue,
                MidRValue::RuntimeCall { func: name, .. } if name == "talqor_intrinsic_ptr_offset"
            )
        })
}

pub(crate) fn obj_field_region_for_base(
    func: &MidFunction,
    base: &MidOperand,
    offset: Option<i64>,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> MidMemoryRegion {
    let Some(off) = offset else {
        return MidMemoryRegion::AnyHeap;
    };
    let MidOperandKind::Value(id) = &base.kind else {
        return MidMemoryRegion::AnyHeap;
    };
    if is_ptr_offset_value(func, *id) {
        return MidMemoryRegion::AnyHeap;
    }
    let root = strip_copy_aliases(func, *id);
    let Some(val) = func.values.get(root as usize) else {
        return MidMemoryRegion::AnyHeap;
    };
    match val.ty.non_null() {
        TyKind::Class(name) | TyKind::Enum(name) => {
            let Some(layout) = layouts.get(name) else {
                return MidMemoryRegion::AnyHeap;
            };
            if layout.is_structure || off < 24 {
                return MidMemoryRegion::AnyHeap;
            }
            // Check inline-struct and weak-field overlap against the CONCRETE layout
            // before canonicalizing to the root ancestor class (subclass-added fields
            // at `off >= base_size` are not present in the root ancestor's `fields`).
            let is_inline_or_weak = layout.fields.iter().any(|f| match f.storage {
                crate::mir::MirFieldStorageKind::InlineStruct { byte_size, .. } => {
                    off >= f.byte_offset && off < f.byte_offset + (byte_size as i64)
                }
                crate::mir::MirFieldStorageKind::WeakPtr => f.byte_offset == off,
                _ => false,
            });
            if is_inline_or_weak {
                return MidMemoryRegion::AnyHeap;
            }
            let root_cls = crate::mir::root_ancestor_class(name.as_str(), layouts);
            MidMemoryRegion::ObjField {
                class_name: Some(root_cls.to_string()),
                offset: Some(off),
            }
        }
        TyKind::List(_) => match off {
            8 => MidMemoryRegion::ListLen,
            16 => MidMemoryRegion::ListDataPtr,
            _ => MidMemoryRegion::AnyHeap,
        },
        TyKind::Vector if off == 8 => MidMemoryRegion::VecLen,
        _ => MidMemoryRegion::AnyHeap,
    }
}

pub(crate) fn alias_class_to_region(alias: MidAliasClass) -> MidMemoryRegion {
    match alias {
        MidAliasClass::Unknown => MidMemoryRegion::AnyHeap,
        MidAliasClass::Stack(local) => MidMemoryRegion::Stack(local),
        MidAliasClass::ContainerData(_) => MidMemoryRegion::AnyHeap,
        MidAliasClass::TaskFrame(_) => MidMemoryRegion::TaskFrame,
    }
}

pub(crate) fn is_retaining_load(rvalue: &MidRValue) -> bool {
    matches!(
        rvalue,
        MidRValue::RuntimeCall { func, .. }
            if matches!(
                func.as_str(),
                "talqor_intrinsic_obj_load_ptr"
                    | "talqor_intrinsic_typed_list_load_ptr"
                    | "talqor_list_get_data"
                    | "talqor_tuple_get_data"
                    | "talqor_dict_get_data"
                    | "talqor_weak_load"
                    | "talqor_obj_load_weak"
                    | "talqor_module_const_get"
                    | "talqor_list_get"
                    | "talqor_obj_get"
                    | "talqor_closure_get_env"
                    | "talqor_list_pop"
                    | "talqor_dict_get"
                    | "talqor_tuple_get"
            )
    )
}

pub(crate) fn is_trapping_or_may_raise(rvalue: &MidRValue) -> bool {
    match compute_mid_effect(rvalue) {
        MidEffectKind::Pure => false,
        MidEffectKind::Control => true,
        MidEffectKind::Read => false,
        MidEffectKind::Write | MidEffectKind::Allocate => true,
        MidEffectKind::Unknown => match rvalue {
            MidRValue::RuntimeCall { func, args, .. } => match func.as_str() {
                "talqor_intrinsic_mem_load_i64"
                | "talqor_intrinsic_mem_load_f64"
                | "talqor_intrinsic_typed_list_load_i64"
                | "talqor_intrinsic_typed_list_load_f64" => {
                    args.get(2).and_then(operand_const_int) != Some(0)
                }
                "talqor_intrinsic_obj_load_ptr" | "talqor_intrinsic_typed_list_load_ptr" => {
                    args.get(3).and_then(operand_const_int) != Some(0)
                }
                "talqor_intrinsic_list_len_known"
                | "talqor_intrinsic_vector_len_known"
                | "talqor_list_len"
                | "talqor_vec_len"
                | "talqor_intrinsic_ptr_offset" => false,
                name => !matches!(classify_runtime_call(name), RuntimeEffect::Pure),
            },
            _ => true,
        },
    }
}

fn propagate_transitive_releases(
    module: &MirModule,
    summaries: &mut BTreeMap<String, CallSummary>,
) {
    let mut changed = true;
    while changed {
        changed = false;
        for func in &module.functions {
            if summaries.get(&func.name).is_some_and(|s| s.effects.releases) {
                continue;
            }
            let calls_releasing = func.blocks.iter().any(|block| {
                block.stmts.iter().any(|MirStmt::Assign(_, rv)| {
                    matches!(
                        rv,
                        MirRValue::Call { func: callee, .. }
                            if summaries.get(callee).is_some_and(|s| s.effects.releases)
                    )
                })
            });
            if calls_releasing {
                if let Some(summary) = summaries.get_mut(&func.name) {
                    summary.effects.releases = true;
                    changed = true;
                }
            }
        }
    }
}

pub(crate) fn is_release_or_gc(
    rvalue: &MidRValue,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    match rvalue {
        MidRValue::Call { func, .. } => summaries.get(func).is_none_or(|s| {
            s.effects.writes
                || s.effects.allocates
                || s.effects.releases
                || s.effects.retains
                || s.effects.may_raise
        }),
        MidRValue::ClosureCall { .. } | MidRValue::VirtualCall { .. } => true,
        MidRValue::RuntimeCall { func, .. } => match func.as_str() {
            "talqor_intrinsic_mem_store_i64" | "talqor_intrinsic_mem_store_f64" => false,
            "talqor_arc_retain"
            | "talqor_arc_release"
            | "talqor_gc_collect"
            | "talqor_gc_collect_if_pending"
            | "talqor_sscc_oracle_bind"
            | "talqor_sscc_oracle_snapshot"
            | "talqor_weak_downgrade"
            | "talqor_weak_load"
            | "talqor_obj_load_weak"
            | "talqor_obj_store_weak"
            | "talqor_list_reserve"
            | "talqor_intrinsic_obj_store_ptr"
            | "talqor_intrinsic_obj_store_any"
            | "talqor_intrinsic_typed_list_store_i64"
            | "talqor_intrinsic_typed_list_store_f64"
            | "talqor_intrinsic_typed_list_store_ptr"
            | "talqor_list_set"
            | "talqor_list_set_f64"
            | "talqor_obj_set"
            | "talqor_obj_set_f64"
            | "talqor_obj_set_tag"
            | "talqor_dict_set"
            | "talqor_tuple_set"
            | "talqor_closure_set_env"
            | "talqor_closure_set_env_tag" => true,
            other => matches!(
                classify_runtime_call(other),
                RuntimeEffect::AllocOnly
                    | RuntimeEffect::RetainRelease
                    | RuntimeEffect::Impure
                    | RuntimeEffect::MayRaise
            ),
        },
        _ => false,
    }
}

pub(crate) fn is_length_mutator(
    rvalue: &MidRValue,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    match rvalue {
        MidRValue::Use(_)
        | MidRValue::BinaryOp(..)
        | MidRValue::UnaryOp(..)
        | MidRValue::FuncAddr(_)
        | MidRValue::StringLit(_)
        | MidRValue::ImmortalStringLit(_)
        | MidRValue::StrFromInt(_)
        | MidRValue::StrFromFloat(_)
        | MidRValue::StrConcat(..)
        | MidRValue::PrintInt(_)
        | MidRValue::PrintFloat(_)
        | MidRValue::PrintBool(_)
        | MidRValue::PrintStr(_)
        | MidRValue::PowInt(..)
        | MidRValue::PowFloat(..)
        | MidRValue::Memory(_)
        | MidRValue::StringBuilderAppendLiteral { .. } => false,
        MidRValue::Call { func, .. } => summaries
            .get(func)
            .is_none_or(|s| s.effects.writes || s.effects.may_raise),
        MidRValue::ClosureCall { .. } | MidRValue::VirtualCall { .. } => true,
        MidRValue::RuntimeCall { func, .. } => match func.as_str() {
            "talqor_intrinsic_mem_store_i64"
            | "talqor_intrinsic_mem_store_f64"
            | "talqor_intrinsic_obj_store_ptr"
            | "talqor_intrinsic_obj_store_any"
            | "talqor_intrinsic_typed_list_store_i64"
            | "talqor_intrinsic_typed_list_store_f64"
            | "talqor_intrinsic_typed_list_store_ptr"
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
            name => !matches!(
                classify_runtime_call(name),
                RuntimeEffect::Pure | RuntimeEffect::ReadOnly | RuntimeEffect::AllocOnly
            ),
        },
    }
}

pub(crate) fn clobbered_regions(
    rvalue: &MidRValue,
    func: &MidFunction,
    layouts: &BTreeMap<String, MirTypeLayout>,
    summaries: &BTreeMap<String, CallSummary>,
) -> ClobberSet {
    match rvalue {
        MidRValue::Use(_)
        | MidRValue::BinaryOp(..)
        | MidRValue::UnaryOp(..)
        | MidRValue::FuncAddr(_)
        | MidRValue::StringLit(_)
        | MidRValue::ImmortalStringLit(_)
        | MidRValue::StrFromInt(_)
        | MidRValue::StrFromFloat(_)
        | MidRValue::StrConcat(..)
        | MidRValue::PrintInt(_)
        | MidRValue::PrintFloat(_)
        | MidRValue::PrintBool(_)
        | MidRValue::PrintStr(_)
        | MidRValue::PowInt(..)
        | MidRValue::PowFloat(..)
        | MidRValue::StringBuilderAppendLiteral { .. } => ClobberSet::None,
        MidRValue::Memory(mem) => match mem {
            MidMemoryOp::Load { .. } | MidMemoryOp::Guard(_) | MidMemoryOp::Assume(_) => {
                ClobberSet::None
            }
            MidMemoryOp::Store { alias, .. } => {
                ClobberSet::Regions(vec![alias_class_to_region(*alias)])
            }
        },
        MidRValue::Call { func: callee, .. } => {
            if summaries.get(callee).is_some_and(|s| {
                !s.effects.writes
                    && !s.effects.allocates
                    && !s.effects.releases
                    && !s.effects.retains
                    && !s.effects.may_raise
            }) {
                ClobberSet::None
            } else {
                ClobberSet::AllHeap
            }
        }
        MidRValue::ClosureCall { .. } | MidRValue::VirtualCall { .. } => ClobberSet::AllHeap,
        MidRValue::RuntimeCall {
            func: name, args, ..
        } => match name.as_str() {
            "talqor_arc_retain" => ClobberSet::None,
            "talqor_intrinsic_obj_store_any" => ClobberSet::AllHeap,
            "talqor_intrinsic_mem_store_i64"
            | "talqor_intrinsic_mem_store_f64"
            | "talqor_intrinsic_obj_store_ptr" => {
                let off = args.get(1).and_then(operand_const_int);
                let mut regs = vec![args
                    .first()
                    .map(|b| obj_field_region_for_base(func, b, off, layouts))
                    .unwrap_or(MidMemoryRegion::AnyHeap)];
                if name == "talqor_intrinsic_obj_store_ptr" {
                    // May release an overwritten cycle-capable pointer (triggers GC/weak).
                    regs.push(MidMemoryRegion::AnyHeap);
                }
                ClobberSet::Regions(regs)
            }
            "talqor_intrinsic_typed_list_store_i64" | "talqor_intrinsic_typed_list_store_f64" => {
                ClobberSet::Regions(vec![MidMemoryRegion::ListData])
            }
            "talqor_intrinsic_typed_list_store_ptr" => ClobberSet::Regions(vec![
                MidMemoryRegion::ListData,
                // Static `TAG_NONE` widening can call `talqor_list_prepare_tag_write` (`#43` §2).
                MidMemoryRegion::ListDataPtr,
                MidMemoryRegion::AnyHeap,
            ]),
            "talqor_list_set" | "talqor_list_set_f64" => ClobberSet::Regions(vec![
                MidMemoryRegion::ListData,
                MidMemoryRegion::ListDataPtr,
                MidMemoryRegion::AnyHeap,
            ]),
            "talqor_list_reserve" => ClobberSet::Regions(vec![
                MidMemoryRegion::ListDataPtr,
                MidMemoryRegion::AnyHeap,
            ]),
            "talqor_task_set_local_ptr"
            | "talqor_task_set_result_i64"
            | "talqor_task_set_awaiting" => {
                ClobberSet::Regions(vec![MidMemoryRegion::TaskFrame, MidMemoryRegion::AnyHeap])
            }
            other => match classify_runtime_call(other) {
                RuntimeEffect::Pure | RuntimeEffect::ReadOnly | RuntimeEffect::AllocOnly => {
                    ClobberSet::None
                }
                RuntimeEffect::RetainRelease | RuntimeEffect::MayRaise | RuntimeEffect::Impure => {
                    ClobberSet::AllHeap
                }
            },
        },
    }
}

/// Remove unreachable blocks starting from `b0`, prune dead `incoming` entries,
/// and compact `BlockId`s densely to `0..blocks.len()`.
pub(crate) fn prune_unreachable_blocks(func: &mut MidFunction) -> bool {
    if func.blocks.is_empty() {
        return false;
    }
    let n = func.blocks.len();
    let mut reachable = vec![false; n];
    let mut queue = VecDeque::new();
    reachable[0] = true;
    queue.push_back(0usize);
    while let Some(cur) = queue.pop_front() {
        for succ in terminator_successors(&func.blocks[cur].terminator) {
            let s = succ as usize;
            if s < n && !reachable[s] {
                reachable[s] = true;
                queue.push_back(s);
            }
        }
    }
    if reachable.iter().all(|&r| r) {
        return false;
    }
    let mut remap = vec![None::<BlockId>; n];
    let mut next_id: BlockId = 0;
    for (old, &seen) in reachable.iter().enumerate() {
        if seen {
            remap[old] = Some(next_id);
            next_id += 1;
        }
    }
    let mut new_blocks = Vec::with_capacity(next_id as usize);
    for (old_idx, mut block) in std::mem::take(&mut func.blocks).into_iter().enumerate() {
        let Some(new_id) = remap[old_idx] else {
            continue;
        };
        block.id = new_id;
        for param in &mut block.params {
            param.incoming = std::mem::take(&mut param.incoming)
                .into_iter()
                .filter_map(|(pred, op)| remap[pred as usize].map(|np| (np, op)))
                .collect();
        }
        if let Some(ep) = &mut block.effect_param {
            ep.incoming = std::mem::take(&mut ep.incoming)
                .into_iter()
                .filter_map(|(pred, tok)| remap[pred as usize].map(|np| (np, tok)))
                .collect();
        }
        match &mut block.terminator {
            MidTerminator::Goto(target) => *target = remap[*target as usize].unwrap(),
            MidTerminator::Branch {
                then_block,
                else_block,
                ..
            } => {
                *then_block = remap[*then_block as usize].unwrap();
                *else_block = remap[*else_block as usize].unwrap();
            }
            MidTerminator::Return(_) | MidTerminator::ReturnVoid => {}
        }
        new_blocks.push(block);
    }
    func.blocks = new_blocks;
    for val in &mut func.values {
        match &mut val.definition {
            MidValueDefinition::BlockParam { block }
            | MidValueDefinition::Instruction { block, .. } => {
                if let Some(nb) = remap[*block as usize] {
                    *block = nb;
                }
            }
            MidValueDefinition::Parameter { .. } | MidValueDefinition::ZeroInit => {}
        }
    }
    true
}

/// Recompute `instruction.effect`, densely re-index `values` (`0..m`) and
/// `effects` (`0..e`), and re-thread every `MidEffectFlow` and `MidEffectParam`.
pub(crate) fn rebuild_tables_and_effects(func: &mut MidFunction) {
    // 1. Collect old initial (Parameter / ZeroInit) value IDs keyed by source_local.
    let num_locals = func.source_locals.len();
    let num_params = func.sig.params.len();
    let mut old_initial = vec![None::<MidValueId>; num_locals];
    for val in &func.values {
        if matches!(
            val.definition,
            MidValueDefinition::Parameter { .. } | MidValueDefinition::ZeroInit
        ) {
            if let Some(local) = val.source_local {
                if (local as usize) < num_locals && old_initial[local as usize].is_none() {
                    old_initial[local as usize] = Some(val.id);
                }
            }
        }
    }

    // 2. Assign dense new MidValueIds: initials first, then block params, then instructions.
    let mut val_remap = HashMap::<MidValueId, MidValueId>::new();
    let mut new_values = Vec::<MidValue>::new();
    for local_idx in 0..num_locals {
        let new_id = new_values.len() as MidValueId;
        if let Some(old_id) = old_initial[local_idx] {
            val_remap.insert(old_id, new_id);
        }
        let definition = if local_idx < num_params {
            MidValueDefinition::Parameter { index: local_idx }
        } else {
            MidValueDefinition::ZeroInit
        };
        new_values.push(MidValue {
            id: new_id,
            ty: func.source_locals[local_idx].ty.clone(),
            source_local: Some(local_idx as LocalId),
            definition,
        });
    }
    for (b_idx, block) in func.blocks.iter_mut().enumerate() {
        block.id = b_idx as BlockId;
        for param in &mut block.params {
            let new_id = new_values.len() as MidValueId;
            val_remap.insert(param.value, new_id);
            param.value = new_id;
            new_values.push(MidValue {
                id: new_id,
                ty: param.ty.clone(),
                source_local: Some(param.source_local),
                definition: MidValueDefinition::BlockParam { block: block.id },
            });
        }
        for (i_idx, inst) in block.instructions.iter_mut().enumerate() {
            let new_id = new_values.len() as MidValueId;
            val_remap.insert(inst.result, new_id);
            inst.result = new_id;
            new_values.push(MidValue {
                id: new_id,
                ty: inst.ty.clone(),
                source_local: Some(inst.source_local),
                definition: MidValueDefinition::Instruction {
                    block: block.id,
                    index: i_idx,
                },
            });
        }
    }
    let remap_op = |op: &mut MidOperand| {
        if let MidOperandKind::Value(id) = &mut op.kind {
            if let Some(&mapped) = val_remap.get(id) {
                *id = mapped;
            }
        }
    };
    for block in &mut func.blocks {
        for param in &mut block.params {
            for (_, op) in &mut param.incoming {
                remap_op(op);
            }
        }
        for inst in &mut block.instructions {
            for_each_rvalue_operand_mut(&mut inst.rvalue, remap_op);
            if let MidRValue::Memory(MidMemoryOp::Load { alias, .. } | MidMemoryOp::Store { alias, .. }) =
                &mut inst.rvalue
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
        }
        for_each_terminator_operand_mut(&mut block.terminator, remap_op);
    }
    func.values = new_values;

    // 3. Ensure source_locals indices are dense and rebuild effects + effect_flow chains.
    for (idx, local) in func.source_locals.iter_mut().enumerate() {
        local.id = idx as LocalId;
    }
    let cfg = MidCfg::compute(func);
    // Prune stale or duplicate `incoming` entries on value block params (e.g. when a
    // reachable predecessor's `Branch` was folded to `Goto` a different target).
    for block in &mut func.blocks {
        let valid_preds: HashSet<BlockId> = cfg.preds[block.id as usize].iter().copied().collect();
        for param in &mut block.params {
            let mut seen = HashSet::new();
            param.incoming = std::mem::take(&mut param.incoming)
                .into_iter()
                .filter(|(pred, _)| valid_preds.contains(pred) && seen.insert(*pred))
                .collect();
        }
    }
    let mut new_effects = vec![MidEffectValue {
        id: 0,
        definition: MidEffectDefinition::Entry,
    }];
    let mut outgoing = vec![0 as MidEffectId; func.blocks.len()];
    for block in &mut func.blocks {
        let mut current = if block.id == 0 {
            block.effect_param = None;
            0
        } else {
            let tok = new_effects.len() as MidEffectId;
            new_effects.push(MidEffectValue {
                id: tok,
                definition: MidEffectDefinition::BlockParam { block: block.id },
            });
            block.effect_param = Some(MidEffectParam {
                token: tok,
                incoming: Vec::new(),
            });
            tok
        };
        for (i_idx, inst) in block.instructions.iter_mut().enumerate() {
            inst.effect = compute_mid_effect(&inst.rvalue);
            if inst.effect.requires_token() {
                let out_tok = new_effects.len() as MidEffectId;
                new_effects.push(MidEffectValue {
                    id: out_tok,
                    definition: MidEffectDefinition::Instruction {
                        block: block.id,
                        index: i_idx,
                    },
                });
                inst.effect_flow = Some(MidEffectFlow {
                    input: current,
                    output: out_tok,
                });
                current = out_tok;
            } else {
                inst.effect_flow = None;
            }
        }
        outgoing[block.id as usize] = current;
    }
    for block in &mut func.blocks {
        if let Some(ep) = &mut block.effect_param {
            ep.incoming = cfg.preds[block.id as usize]
                .iter()
                .map(|&pred| (pred, outgoing[pred as usize]))
                .collect();
        }
    }
    func.effects = new_effects;
    func.entry_effect = 0;
}

/// Remove pure dead instructions whose SSA result has zero uses (never drops
/// `Control` trapping `Div`/`Mod`, any effectful instruction, or pure writes such
/// as `x = 0` after `talqor_arc_release` targeting unmoved managed locals while
/// 3B MIR still relies on implicit exit `emit_arc_cleanup`).
pub(crate) fn eliminate_dead_pure_instructions(
    func: &mut MidFunction,
    layouts: &BTreeMap<String, MirTypeLayout>,
    moved_locals: &HashSet<LocalId>,
) -> bool {
    let mut used = HashSet::<MidValueId>::new();
    for block in &func.blocks {
        for param in &block.params {
            for (_, op) in &param.incoming {
                if let MidOperandKind::Value(id) = op.kind {
                    used.insert(id);
                }
            }
        }
        for inst in &block.instructions {
            for_each_rvalue_operand(&inst.rvalue, |op| {
                if let MidOperandKind::Value(id) = op.kind {
                    used.insert(id);
                }
            });
            if let MidRValue::Memory(MidMemoryOp::Load { alias, .. } | MidMemoryOp::Store { alias, .. }) =
                &inst.rvalue
            {
                if let MidAliasClass::ContainerData(id) | MidAliasClass::TaskFrame(id) = *alias {
                    used.insert(id);
                }
            }
        }
        for_each_terminator_operand(&block.terminator, |op| {
            if let MidOperandKind::Value(id) = op.kind {
                used.insert(id);
            }
        });
    }
    let mut changed = false;
    let source_locals = &func.source_locals;
    for block in &mut func.blocks {
        let before = block.instructions.len();
        block.instructions.retain(|inst| {
            if inst.effect.requires_token() || used.contains(&inst.result) {
                return true;
            }
            !moved_locals.contains(&inst.source_local)
                && source_locals
                    .get(inst.source_local as usize)
                    .is_some_and(|local| is_arc_or_managed_ty(&local.ty, layouts))
        });
        changed |= block.instructions.len() != before;
    }
    if changed {
        rebuild_tables_and_effects(func);
    }
    changed
}

/// ARC-safe Milestone 3B bridge lowering a verified [`MidFunction`] back to
/// [`MirFunction`] without double-freeing managed ARC/Any/Struct locals.
///
/// - Non-managed scalar SSA values get fresh [`MirLocal`]s with staged parallel
///   copy blocks on phi edges.
/// - Managed (`ARC` / `Any` / value-`struct`) SSA values remain pinned to their
///   `source_local`, gated by a backward SSA live-range interference check so
///   two distinct managed values sharing a `source_local` are never simultaneously
///   live. If any managed values interfere (or `MidRValue::Memory` is present),
///   returns `Err` so 3B leaves the original `MirFunction` untouched until 3C
///   native `LowFunction` codegen.
pub fn mid_to_mir_arc_safe(
    mid: &MidFunction,
    moved_locals: &HashSet<LocalId>,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> Result<MirFunction, String> {
    mid.verify()?;

    let cfg = MidCfg::compute(mid);
    let mut locals = mid.source_locals.clone();
    let num_values = mid.values.len();
    let mut value_local = vec![0 as LocalId; num_values];
    let mut is_managed_val = vec![false; num_values];

    for (idx, val) in mid.values.iter().enumerate() {
        let managed = is_arc_or_managed_ty(&val.ty, layouts);
        is_managed_val[idx] = managed;
        match val.definition {
            MidValueDefinition::Parameter { index } => {
                value_local[idx] = index as LocalId;
            }
            MidValueDefinition::ZeroInit => {
                value_local[idx] = val
                    .source_local
                    .ok_or_else(|| format!("de-SSA '{}': ZeroInit v{idx} lacks source_local", mid.name))?;
            }
            MidValueDefinition::BlockParam { .. } | MidValueDefinition::Instruction { .. } => {
                if managed {
                    let src = val.source_local.ok_or_else(|| {
                        format!("de-SSA '{}': managed v{idx} lacks source_local", mid.name)
                    })?;
                    value_local[idx] = src;
                } else {
                    let new_id = locals.len() as LocalId;
                    locals.push(MirLocal {
                        id: new_id,
                        name: format!("__mid_v{idx}"),
                        ty: val.ty.clone(),
                    });
                    value_local[idx] = new_id;
                }
            }
        }
    }

    // Compute backward-reachable `MidValueId`s from real instructions and terminators
    // (propagating through `BlockParam.incoming` only when the param itself is
    // reachable), so dead minimal-SSA block params neither trigger spurious
    // managed edge-copy/interference rollbacks nor emit redundant edge copies.
    let mut def_block_param = vec![None::<(usize, usize)>; num_values];
    let mut used_vals = HashSet::<MidValueId>::new();
    let mut work = VecDeque::<MidValueId>::new();
    let mark_val =
        |id: MidValueId, used: &mut HashSet<MidValueId>, queue: &mut VecDeque<MidValueId>| {
            if used.insert(id) {
                queue.push_back(id);
            }
        };
    for (bi, block) in mid.blocks.iter().enumerate() {
        for (pi, param) in block.params.iter().enumerate() {
            if let Some(slot) = def_block_param.get_mut(param.value as usize) {
                *slot = Some((bi, pi));
            }
        }
        for inst in &block.instructions {
            for_each_rvalue_operand(&inst.rvalue, |op| {
                if let MidOperandKind::Value(id) = op.kind {
                    mark_val(id, &mut used_vals, &mut work);
                }
            });
            if let MidRValue::Memory(
                MidMemoryOp::Load { alias, .. } | MidMemoryOp::Store { alias, .. },
            ) = &inst.rvalue
            {
                if let MidAliasClass::ContainerData(id) | MidAliasClass::TaskFrame(id) = *alias {
                    mark_val(id, &mut used_vals, &mut work);
                }
            }
        }
        for_each_terminator_operand(&block.terminator, |op| {
            if let MidOperandKind::Value(id) = op.kind {
                mark_val(id, &mut used_vals, &mut work);
            }
        });
    }
    while let Some(id) = work.pop_front() {
        if let Some((bi, pi)) = def_block_param.get(id as usize).copied().flatten() {
            for (_, op) in &mid.blocks[bi].params[pi].incoming {
                if let MidOperandKind::Value(src) = op.kind {
                    mark_val(src, &mut used_vals, &mut work);
                }
            }
        }
    }

    // Reject if any *live* managed block param incoming comes from a different local
    // (or non-local constant) — 3B avoids emitting untracked managed edge copies.
    // Dead minimal-SSA block params (e.g. loop-header phis for locals whose loads
    // were CSE'd by GVN or hoisted by LICM) are never read and emit no edge copies.
    for block in &mid.blocks {
        for param in &block.params {
            if !is_managed_val[param.value as usize] || !used_vals.contains(&param.value) {
                continue;
            }
            let target_local = value_local[param.value as usize];
            for (_, op) in &param.incoming {
                match op.kind {
                    MidOperandKind::Value(src_id)
                        if value_local[src_id as usize] == target_local => {}
                    _ => {
                        return Err(format!(
                            "de-SSA '{}': managed block param v{} requires edge copy",
                            mid.name, param.value
                        ));
                    }
                }
            }
        }
    }

    // Backward liveness for managed SSA values to guarantee zero interference
    // between distinct values mapped to the same `source_local`.
    let n_blocks = mid.blocks.len();
    let mut live_in = vec![HashSet::<MidValueId>::new(); n_blocks];
    let mut live_out = vec![HashSet::<MidValueId>::new(); n_blocks];
    let mut changed = true;
    while changed {
        changed = false;
        for b in (0..n_blocks).rev() {
            let block = &mid.blocks[b];
            let mut out = HashSet::<MidValueId>::new();
            for &succ in &cfg.succs[b] {
                let succ_blk = &mid.blocks[succ as usize];
                for &v in &live_in[succ as usize] {
                    if !succ_blk.params.iter().any(|p| p.value == v) {
                        out.insert(v);
                    }
                }
                for p in &succ_blk.params {
                    if !live_in[succ as usize].contains(&p.value) {
                        continue;
                    }
                    if let Some((_, op)) = p.incoming.iter().find(|(pred, _)| *pred == block.id) {
                        if let MidOperandKind::Value(id) = op.kind {
                            if is_managed_val[id as usize] {
                                out.insert(id);
                            }
                        }
                    }
                }
            }
            let mut cur = out.clone();
            for_each_terminator_operand(&block.terminator, |op| {
                if let MidOperandKind::Value(id) = op.kind {
                    if is_managed_val[id as usize] {
                        cur.insert(id);
                    }
                }
            });
            for inst in block.instructions.iter().rev() {
                cur.remove(&inst.result);
                for_each_rvalue_operand(&inst.rvalue, |op| {
                    if let MidOperandKind::Value(id) = op.kind {
                        if is_managed_val[id as usize] {
                            cur.insert(id);
                        }
                    }
                });
            }
            if out != live_out[b] || cur != live_in[b] {
                live_out[b] = out;
                live_in[b] = cur;
                changed = true;
            }
        }
    }
    for (b, block) in mid.blocks.iter().enumerate() {
        let mut cur = live_out[b].clone();
        for_each_terminator_operand(&block.terminator, |op| {
            if let MidOperandKind::Value(id) = op.kind {
                if is_managed_val[id as usize] {
                    cur.insert(id);
                }
            }
        });
        for inst in block.instructions.iter().rev() {
            if is_managed_val[inst.result as usize] {
                let def_local = value_local[inst.result as usize];
                if cur
                    .iter()
                    .any(|&live| live != inst.result && value_local[live as usize] == def_local)
                {
                    return Err(format!(
                        "de-SSA '{}': managed v{} interferes on local %{def_local}",
                        mid.name, inst.result
                    ));
                }
            }
            cur.remove(&inst.result);
            for_each_rvalue_operand(&inst.rvalue, |op| {
                if let MidOperandKind::Value(id) = op.kind {
                    if is_managed_val[id as usize] {
                        cur.insert(id);
                    }
                }
            });
        }
        // Check simultaneously live managed values at block entry (incl. block params).
        let mut active_locals = HashMap::<LocalId, MidValueId>::new();
        for &live in &cur {
            let lid = value_local[live as usize];
            if let Some(&prev) = active_locals.get(&lid) {
                if prev != live {
                    return Err(format!(
                        "de-SSA '{}': managed v{prev} and v{live} collide on local %{lid}",
                        mid.name
                    ));
                }
            }
            active_locals.insert(lid, live);
        }
    }

    let op_to_mir = |op: &MidOperand| -> MirOperand {
        match op.kind {
            MidOperandKind::Value(id) => MirOperand::Local(value_local[id as usize]),
            MidOperandKind::ConstInt(v) => MirOperand::ConstInt(v),
            MidOperandKind::ConstFloat(v) => MirOperand::ConstFloat(v),
            MidOperandKind::ConstBool(v) => MirOperand::ConstBool(v),
        }
    };

    let first_fresh_scalar = mid.source_locals.len() as LocalId;

    // Emit sequentialized parallel copies for live scalar block params, skipping
    // identity copies and allocating a cycle-breaking temp only on genuine cycles.
    // Unconditional `Goto` edges append directly to the predecessor block.
    let mut next_block = mid.blocks.len() as BlockId;
    let mut edge_blocks = BTreeMap::<(BlockId, BlockId), BlockId>::new();
    let mut goto_edge_stmts = HashMap::<BlockId, Vec<MirStmt>>::new();
    let mut synthetic = Vec::<MirBlock>::new();
    for block in &mid.blocks {
        for &succ in &cfg.succs[block.id as usize] {
            let scalar_params: Vec<&MidBlockParam> = mid.blocks[succ as usize]
                .params
                .iter()
                .filter(|p| !is_managed_val[p.value as usize] && used_vals.contains(&p.value))
                .collect();
            if scalar_params.is_empty() {
                continue;
            }
            let mut pending: Vec<(LocalId, MirOperand, &TyKind)> =
                Vec::with_capacity(scalar_params.len());
            for param in scalar_params {
                let (_, inc) = param
                    .incoming
                    .iter()
                    .find(|(pred, _)| *pred == block.id)
                    .ok_or_else(|| {
                        format!(
                            "de-SSA '{}': b{succ} param v{} missing edge from b{}",
                            mid.name, param.value, block.id
                        )
                    })?;
                let dst = value_local[param.value as usize];
                let src = op_to_mir(inc);
                if matches!(src, MirOperand::Local(s) if s == dst) {
                    continue;
                }
                pending.push((dst, src, &param.ty));
            }
            if pending.is_empty() {
                continue;
            }
            let mut stmts = Vec::with_capacity(pending.len());
            while !pending.is_empty() {
                if let Some(pos) = pending.iter().position(|(dst, _, _)| {
                    !pending
                        .iter()
                        .any(|(_, other_src, _)| matches!(other_src, MirOperand::Local(s) if s == dst))
                }) {
                    let (dst, src, _) = pending.remove(pos);
                    stmts.push(MirStmt::Assign(dst, MirRValue::Use(src)));
                } else {
                    let (dst, src, ty) = pending.remove(0);
                    let tmp = locals.len() as LocalId;
                    locals.push(MirLocal {
                        id: tmp,
                        name: format!("__mid_edge_b{}_b{}_c{}", block.id, succ, tmp),
                        ty: ty.clone(),
                    });
                    stmts.push(MirStmt::Assign(tmp, MirRValue::Use(MirOperand::Local(dst))));
                    for (_, other_src, _) in &mut pending {
                        if matches!(other_src, MirOperand::Local(s) if *s == dst) {
                            *other_src = MirOperand::Local(tmp);
                        }
                    }
                    stmts.push(MirStmt::Assign(dst, MirRValue::Use(src)));
                }
            }
            if matches!(block.terminator, MidTerminator::Goto(t) if t == succ) {
                goto_edge_stmts.insert(block.id, stmts);
            } else {
                let edge_id = next_block;
                next_block += 1;
                edge_blocks.insert((block.id, succ), edge_id);
                synthetic.push(MirBlock {
                    id: edge_id,
                    stmts,
                    terminator: Some(MirTerminator::Goto(succ)),
                });
            }
        }
    }

    let mut blocks = Vec::with_capacity(mid.blocks.len() + synthetic.len());
    for block in &mid.blocks {
        let mut stmts = Vec::with_capacity(block.instructions.len());
        for inst in &block.instructions {
            let dst = value_local[inst.result as usize];
            let rv = mid_rvalue_to_mir(&inst.rvalue, &op_to_mir)?;
            if matches!(rv, MirRValue::Use(MirOperand::Local(s)) if s == dst) {
                continue;
            }
            stmts.push(MirStmt::Assign(dst, rv));
        }
        if let Some(extra) = goto_edge_stmts.remove(&block.id) {
            stmts.extend(extra);
        }
        let target = |succ: BlockId| edge_blocks.get(&(block.id, succ)).copied().unwrap_or(succ);
        let term = match &block.terminator {
            MidTerminator::Return(op) => MirTerminator::Return(op_to_mir(op)),
            MidTerminator::ReturnVoid => MirTerminator::ReturnVoid,
            MidTerminator::Goto(succ) => MirTerminator::Goto(target(*succ)),
            MidTerminator::Branch {
                cond,
                then_block,
                else_block,
            } => MirTerminator::Branch {
                cond: op_to_mir(cond),
                then_block: target(*then_block),
                else_block: target(*else_block),
            },
        };
        blocks.push(MirBlock {
            id: block.id,
            stmts,
            terminator: Some(term),
        });
    }
    blocks.extend(synthetic);

    // Coalesce adjacent `s = rv; dst = s` pairs for single-def, single-use fresh
    // scalar locals of identical non-managed type (e.g. `i_next = i + 1; i = i_next`).
    let mut local_defs = vec![0usize; locals.len()];
    let mut local_uses = vec![0usize; locals.len()];
    let mut bump_op = |op: &MirOperand| {
        if let MirOperand::Local(id) = *op {
            if let Some(slot) = local_uses.get_mut(id as usize) {
                *slot += 1;
            }
        }
    };
    for block in &blocks {
        for MirStmt::Assign(dst, rv) in &block.stmts {
            if let Some(slot) = local_defs.get_mut(*dst as usize) {
                *slot += 1;
            }
            match rv {
                MirRValue::Use(op)
                | MirRValue::UnaryOp(_, op, _)
                | MirRValue::PrintInt(op)
                | MirRValue::PrintFloat(op)
                | MirRValue::PrintBool(op)
                | MirRValue::PrintStr(op)
                | MirRValue::StrFromInt(op)
                | MirRValue::StrFromFloat(op)
                | MirRValue::StringBuilderAppendLiteral { builder: op, .. } => bump_op(op),
                MirRValue::BinaryOp(_, l, r, _)
                | MirRValue::StrConcat(l, r)
                | MirRValue::PowInt(l, r)
                | MirRValue::PowFloat(l, r) => {
                    bump_op(l);
                    bump_op(r);
                }
                MirRValue::Call { args, .. } | MirRValue::RuntimeCall { args, .. } => {
                    for arg in args {
                        bump_op(arg);
                    }
                }
                MirRValue::ClosureCall { closure, args, .. } => {
                    bump_op(closure);
                    for arg in args {
                        bump_op(arg);
                    }
                }
                MirRValue::VirtualCall { receiver, args, .. } => {
                    bump_op(receiver);
                    for arg in args {
                        bump_op(arg);
                    }
                }
                MirRValue::FuncAddr(_)
                | MirRValue::StringLit(_)
                | MirRValue::ImmortalStringLit(_) => {}
            }
        }
        if let Some(term) = &block.terminator {
            match term {
                MirTerminator::Return(op) | MirTerminator::Branch { cond: op, .. } => bump_op(op),
                MirTerminator::ReturnVoid | MirTerminator::Goto(_) => {}
            }
        }
    }
    for block in &mut blocks {
        let mut kept: Vec<MirStmt> = Vec::with_capacity(block.stmts.len());
        for stmt in std::mem::take(&mut block.stmts) {
            if let MirStmt::Assign(dst, MirRValue::Use(MirOperand::Local(use_s))) = &stmt {
                if *dst == *use_s {
                    continue;
                }
                let can_fold = matches!(
                    kept.last(),
                    Some(MirStmt::Assign(s, _))
                        if *s == *use_s
                            && *s >= first_fresh_scalar
                            && local_defs[*s as usize] == 1
                            && local_uses[*s as usize] == 1
                            && locals[*s as usize].ty == locals[*dst as usize].ty
                            && !is_arc_or_managed_ty(&locals[*dst as usize].ty, layouts)
                );
                if can_fold {
                    if let Some(MirStmt::Assign(prev_dst, _)) = kept.last_mut() {
                        *prev_dst = *dst;
                    }
                    continue;
                }
            }
            kept.push(stmt);
        }
        block.stmts = kept;
    }

    let out = MirFunction {
        name: mid.name.clone(),
        sig: mid.sig.clone(),
        locals,
        blocks,
        is_closure_body: mid.is_closure_body,
        is_async_resume: mid.is_async_resume,
        moved_locals: moved_locals.clone(),
    };
    verify_function(&out)?;
    Ok(out)
}

fn mid_rvalue_to_mir(
    rvalue: &MidRValue,
    op_to_mir: &impl Fn(&MidOperand) -> MirOperand,
) -> Result<MirRValue, String> {
    Ok(match rvalue {
        MidRValue::Use(op) => MirRValue::Use(op_to_mir(op)),
        MidRValue::BinaryOp(op, l, r, ty) => {
            MirRValue::BinaryOp(*op, op_to_mir(l), op_to_mir(r), ty.clone())
        }
        MidRValue::UnaryOp(op, v, ty) => MirRValue::UnaryOp(*op, op_to_mir(v), ty.clone()),
        MidRValue::Call { func, args, ret_ty } => MirRValue::Call {
            func: func.clone(),
            args: args.iter().map(op_to_mir).collect(),
            ret_ty: ret_ty.clone(),
        },
        MidRValue::RuntimeCall {
            func,
            args,
            arg_types,
            ret_ty,
        } => MirRValue::RuntimeCall {
            func: func.clone(),
            args: args.iter().map(op_to_mir).collect(),
            arg_types: arg_types.clone(),
            ret_ty: ret_ty.clone(),
        },
        MidRValue::FuncAddr(name) => MirRValue::FuncAddr(name.clone()),
        MidRValue::ClosureCall {
            closure,
            args,
            arg_types,
            ret_ty,
        } => MirRValue::ClosureCall {
            closure: op_to_mir(closure),
            args: args.iter().map(op_to_mir).collect(),
            arg_types: arg_types.clone(),
            ret_ty: ret_ty.clone(),
        },
        MidRValue::VirtualCall {
            receiver,
            base_class,
            vtable_slot,
            args,
            ret_ty,
            ..
        } => MirRValue::VirtualCall {
            receiver: op_to_mir(receiver),
            base_class: base_class.clone(),
            vtable_slot: *vtable_slot,
            args: args.iter().map(op_to_mir).collect(),
            ret_ty: ret_ty.clone(),
        },
        MidRValue::PrintInt(op) => MirRValue::PrintInt(op_to_mir(op)),
        MidRValue::PrintFloat(op) => MirRValue::PrintFloat(op_to_mir(op)),
        MidRValue::PrintBool(op) => MirRValue::PrintBool(op_to_mir(op)),
        MidRValue::PrintStr(op) => MirRValue::PrintStr(op_to_mir(op)),
        MidRValue::StrFromInt(op) => MirRValue::StrFromInt(op_to_mir(op)),
        MidRValue::StrFromFloat(op) => MirRValue::StrFromFloat(op_to_mir(op)),
        MidRValue::StrConcat(l, r) => MirRValue::StrConcat(op_to_mir(l), op_to_mir(r)),
        MidRValue::StringLit(s) => MirRValue::StringLit(s.clone()),
        MidRValue::ImmortalStringLit(s) => MirRValue::ImmortalStringLit(s.clone()),
        MidRValue::StringBuilderAppendLiteral { builder, text } => {
            MirRValue::StringBuilderAppendLiteral {
                builder: op_to_mir(builder),
                text: text.clone(),
            }
        }
        MidRValue::PowInt(l, r) => MirRValue::PowInt(op_to_mir(l), op_to_mir(r)),
        MidRValue::PowFloat(l, r) => MirRValue::PowFloat(op_to_mir(l), op_to_mir(r)),
        MidRValue::Memory(_) => {
            return Err("MidMemoryOp cannot lower back to Semantic MIR in 3B".into());
        }
    })
}

/// Ensure a natural loop has a dedicated preheader block (a single predecessor
/// outside `loop_info.body` ending in `Goto(header)`). Returns its `BlockId`.
pub(crate) fn ensure_loop_preheader(func: &mut MidFunction, loop_info: &MidLoopInfo) -> BlockId {
    let cfg = MidCfg::compute(func);
    let outside_preds: Vec<BlockId> = cfg.preds[loop_info.header as usize]
        .iter()
        .copied()
        .filter(|p| !loop_info.body.contains(p))
        .collect();
    if outside_preds.len() == 1 {
        let pred = outside_preds[0];
        if matches!(func.blocks[pred as usize].terminator, MidTerminator::Goto(t) if t == loop_info.header)
        {
            return pred;
        }
    }

    let preheader_id = func.blocks.len() as BlockId;
    let mut preheader_params = Vec::new();
    let header_idx = loop_info.header as usize;

    for param in &mut func.blocks[header_idx].params {
        let mut outside_incoming = Vec::new();
        let mut inside_incoming = Vec::new();
        for (pred, op) in std::mem::take(&mut param.incoming) {
            if loop_info.body.contains(&pred) {
                inside_incoming.push((pred, op));
            } else {
                outside_incoming.push((pred, op));
            }
        }
        if outside_incoming.len() == 1 {
            inside_incoming.push((preheader_id, outside_incoming.pop().unwrap().1));
        } else {
            let new_val = func.values.len() as MidValueId;
            func.values.push(MidValue {
                id: new_val,
                ty: param.ty.clone(),
                source_local: Some(param.source_local),
                definition: MidValueDefinition::BlockParam {
                    block: preheader_id,
                },
            });
            preheader_params.push(MidBlockParam {
                value: new_val,
                source_local: param.source_local,
                ty: param.ty.clone(),
                incoming: outside_incoming,
            });
            inside_incoming.push((preheader_id, MidOperand::value(new_val, param.ty.clone())));
        }
        param.incoming = inside_incoming;
    }

    for &pred in &outside_preds {
        match &mut func.blocks[pred as usize].terminator {
            MidTerminator::Goto(t) if *t == loop_info.header => *t = preheader_id,
            MidTerminator::Branch {
                then_block,
                else_block,
                ..
            } => {
                if *then_block == loop_info.header {
                    *then_block = preheader_id;
                }
                if *else_block == loop_info.header {
                    *else_block = preheader_id;
                }
            }
            _ => {}
        }
    }

    func.blocks.push(MidBlock {
        id: preheader_id,
        params: preheader_params,
        effect_param: None,
        instructions: Vec::new(),
        terminator: MidTerminator::Goto(loop_info.header),
    });
    rebuild_tables_and_effects(func);
    preheader_id
}

pub(crate) fn append_hoisted_instruction(
    func: &mut MidFunction,
    preheader: BlockId,
    inst: MidInstruction,
) {
    func.blocks[preheader as usize].instructions.push(inst);
}

const MAX_LIST_PRERESERVE_CAP: i64 = 65_536;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EmptyListAllocKind {
    TypedWithCap,
    UntypedWithCap,
    UntypedNew,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ListPrereserveCap {
    Const(i64),
    Dynamic(MidValueId),
}

fn resolve_const_i64(func: &MidFunction, operand: &MidOperand) -> Option<i64> {
    match operand.kind {
        MidOperandKind::ConstInt(v) => Some(v),
        MidOperandKind::Value(id) => {
            let root = strip_copy_aliases(func, id);
            let MidValueDefinition::Instruction { block, index } =
                func.values.get(root as usize)?.definition
            else {
                return None;
            };
            let inst = func.blocks.get(block as usize)?.instructions.get(index)?;
            match &inst.rvalue {
                MidRValue::Use(op) => operand_const_int(op),
                _ => None,
            }
        }
        _ => None,
    }
}

fn rvalue_uses_any_alias(rvalue: &MidRValue, aliases: &HashSet<MidValueId>) -> bool {
    let mut found = false;
    for_each_rvalue_operand(rvalue, |op| {
        if let MidOperandKind::Value(id) = op.kind {
            if aliases.contains(&id) {
                found = true;
            }
        }
    });
    found
}

fn terminator_uses_any_alias(term: &MidTerminator, aliases: &HashSet<MidValueId>) -> bool {
    let mut found = false;
    for_each_terminator_operand(term, |op| {
        if let MidOperandKind::Value(id) = op.kind {
            if aliases.contains(&id) {
                found = true;
            }
        }
    });
    found
}

fn is_matching_list_push(
    rvalue: &MidRValue,
    kind: EmptyListAllocKind,
    aliases: &HashSet<MidValueId>,
) -> bool {
    let MidRValue::RuntimeCall {
        func: name, args, ..
    } = rvalue
    else {
        return false;
    };
    let kind_ok = match kind {
        EmptyListAllocKind::TypedWithCap => matches!(
            name.as_str(),
            "talqor_typed_list_push_i64"
                | "talqor_typed_list_push_f64"
                | "talqor_typed_list_push_ptr"
        ),
        EmptyListAllocKind::UntypedWithCap | EmptyListAllocKind::UntypedNew => matches!(
            name.as_str(),
            "talqor_list_push" | "talqor_list_push_f64" | "talqor_append"
        ),
    };
    if !kind_ok || args.len() < 2 {
        return false;
    }
    let recv_ok = matches!(args[0].kind, MidOperandKind::Value(id) if aliases.contains(&id));
    let other_uses_alias = args
        .iter()
        .skip(1)
        .any(|a| matches!(a.kind, MidOperandKind::Value(id) if aliases.contains(&id)));
    recv_ok && !other_uses_alias
}

fn blocks_strictly_between(cfg: &MidCfg, start: BlockId, end: BlockId) -> BTreeSet<BlockId> {
    let mut forward = HashSet::new();
    let mut fq = VecDeque::new();
    for &succ in &cfg.succs[start as usize] {
        if succ != start && succ != end && forward.insert(succ) {
            fq.push_back(succ);
        }
    }
    while let Some(cur) = fq.pop_front() {
        for &succ in &cfg.succs[cur as usize] {
            if succ != start && succ != end && forward.insert(succ) {
                fq.push_back(succ);
            }
        }
    }

    let mut backward = HashSet::new();
    let mut bq = VecDeque::new();
    for &pred in &cfg.preds[end as usize] {
        if pred != start && pred != end && backward.insert(pred) {
            bq.push_back(pred);
        }
    }
    while let Some(cur) = bq.pop_front() {
        for &pred in &cfg.preds[cur as usize] {
            if pred != start && pred != end && backward.insert(pred) {
                bq.push_back(pred);
            }
        }
    }

    forward.intersection(&backward).copied().collect()
}

fn rvalue_safe_for_total_prereserve(
    rvalue: &MidRValue,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    match rvalue {
        MidRValue::Call { func: callee, .. } => summaries
            .get(callee)
            .is_some_and(|s| !s.effects.may_raise && !s.effects.may_suspend),
        MidRValue::ClosureCall { .. }
        | MidRValue::VirtualCall { .. }
        | MidRValue::PowInt(..)
        | MidRValue::PrintInt(_)
        | MidRValue::PrintFloat(_)
        | MidRValue::PrintBool(_)
        | MidRValue::PrintStr(_)
        | MidRValue::StringBuilderAppendLiteral { .. } => false,
        MidRValue::RuntimeCall { func: name, .. } => {
            classify_runtime_call(name) == RuntimeEffect::Pure
                || matches!(
                    name.as_str(),
                    "talqor_typed_list_push_i64"
                        | "talqor_typed_list_push_f64"
                        | "talqor_typed_list_push_ptr"
                        | "talqor_list_push"
                        | "talqor_list_push_f64"
                        | "talqor_append"
                        | "talqor_obj_alloc_meta"
                        | "talqor_intrinsic_obj_alloc_fixed"
                        | "talqor_obj_new"
                        | "talqor_arc_retain"
                        | "talqor_arc_release"
                )
        }
        MidRValue::BinaryOp(BinaryOp::Div | BinaryOp::Mod, ..) => {
            compute_mid_effect(rvalue) == MidEffectKind::Pure
        }
        MidRValue::Memory(MidMemoryOp::Guard(_)) => false,
        MidRValue::Use(_)
        | MidRValue::BinaryOp(..)
        | MidRValue::UnaryOp(..)
        | MidRValue::FuncAddr(_)
        | MidRValue::StringLit(_)
        | MidRValue::ImmortalStringLit(_)
        | MidRValue::StrFromInt(_)
        | MidRValue::StrFromFloat(_)
        | MidRValue::StrConcat(..)
        | MidRValue::PowFloat(..)
        | MidRValue::Memory(
            MidMemoryOp::Load { .. } | MidMemoryOp::Store { .. } | MidMemoryOp::Assume(_),
        ) => true,
    }
}

fn unconditionally_reaches_without_trap(
    func: &MidFunction,
    cfg: &MidCfg,
    start_block: BlockId,
    start_inst_idx: usize,
    target: BlockId,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    if !func.blocks[start_block as usize].instructions[start_inst_idx + 1..]
        .iter()
        .all(|inst| rvalue_safe_for_total_prereserve(&inst.rvalue, summaries))
    {
        return false;
    }
    let mut cur = start_block;
    let mut seen = HashSet::new();
    while cur != target {
        if !seen.insert(cur) {
            return false;
        }
        if cur != start_block
            && !func.blocks[cur as usize]
                .instructions
                .iter()
                .all(|inst| rvalue_safe_for_total_prereserve(&inst.rvalue, summaries))
        {
            return false;
        }
        let succs = &cfg.succs[cur as usize];
        if succs.len() != 1 {
            return false;
        }
        cur = succs[0];
    }
    true
}

fn loop_is_total_without_early_exit(
    func: &MidFunction,
    lp: &MidLoopInfo,
    has_nested_loop: bool,
    cfg: &MidCfg,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    if has_nested_loop {
        return false;
    }
    for &b in &lp.body {
        if b != lp.header
            && cfg.succs[b as usize]
                .iter()
                .any(|succ| !lp.body.contains(succ))
        {
            return false;
        }
        if !func.blocks[b as usize]
            .instructions
            .iter()
            .all(|inst| rvalue_safe_for_total_prereserve(&inst.rvalue, summaries))
        {
            return false;
        }
    }
    true
}

fn extract_counted_loop_trip_bound(
    func: &MidFunction,
    lp: &MidLoopInfo,
    has_nested_loop: bool,
    cfg: &MidCfg,
    dom: &MidDomTree,
    summaries: &BTreeMap<String, CallSummary>,
) -> Option<(BlockId, ListPrereserveCap)> {
    if lp.header == 0 || lp.latches.len() != 1 {
        return None;
    }
    let latch = *lp.latches.iter().next()?;
    let header_block = func.blocks.get(lp.header as usize)?;
    let MidTerminator::Branch {
        cond,
        then_block,
        else_block,
    } = &header_block.terminator
    else {
        return None;
    };
    let then_in = lp.body.contains(then_block);
    let else_in = lp.body.contains(else_block);
    if then_in == else_in {
        return None;
    }
    let mut enter_on_true = then_in;
    let mut cond_id = match cond.kind {
        MidOperandKind::Value(id) => strip_copy_aliases(func, id),
        _ => return None,
    };
    let mut seen = HashSet::new();
    let (mut cmp_op, lhs, rhs) = loop {
        if !seen.insert(cond_id) {
            return None;
        }
        let MidValueDefinition::Instruction { block, index } =
            func.values.get(cond_id as usize)?.definition
        else {
            return None;
        };
        if block != lp.header {
            return None;
        }
        let inst = func.blocks[block as usize].instructions.get(index)?;
        match &inst.rvalue {
            MidRValue::UnaryOp(
                crate::ast::UnaryOp::Not,
                MidOperand {
                    kind: MidOperandKind::Value(inner),
                    ..
                },
                TyKind::Bool,
            ) => {
                enter_on_true = !enter_on_true;
                cond_id = strip_copy_aliases(func, *inner);
            }
            MidRValue::BinaryOp(op, l, r, TyKind::Bool) => break (*op, l, r),
            _ => return None,
        }
    };

    if !enter_on_true {
        cmp_op = match cmp_op {
            BinaryOp::Lt => BinaryOp::Ge,
            BinaryOp::Le => BinaryOp::Gt,
            BinaryOp::Gt => BinaryOp::Le,
            BinaryOp::Ge => BinaryOp::Lt,
            BinaryOp::Ne => BinaryOp::Eq,
            BinaryOp::Eq => BinaryOp::Ne,
            _ => return None,
        };
    }

    let find_unit_iv = |op: &MidOperand| -> Option<i64> {
        let MidOperandKind::Value(id) = op.kind else {
            return None;
        };
        let iv_root = strip_copy_aliases(func, id);
        let param = header_block
            .params
            .iter()
            .find(|p| p.value == iv_root && p.ty == TyKind::Int64)?;
        let mut init_const: Option<i64> = None;
        let mut latch_next: Option<MidValueId> = None;
        for (pred, incoming) in &param.incoming {
            if *pred == latch {
                if let MidOperandKind::Value(nv) = incoming.kind {
                    latch_next = Some(strip_copy_aliases(func, nv));
                } else {
                    return None;
                }
            } else if !lp.body.contains(pred) {
                let k = resolve_const_i64(func, incoming)?;
                if k < 0 {
                    return None;
                }
                match init_const {
                    Some(prev) if prev != k => return None,
                    None => init_const = Some(k),
                    _ => {}
                }
            } else {
                return None;
            }
        }
        let start = init_const?;
        let next_id = latch_next?;
        let MidValueDefinition::Instruction {
            block: upd_block,
            index: upd_idx,
        } = func.values.get(next_id as usize)?.definition
        else {
            return None;
        };
        if !lp.body.contains(&upd_block) || !dom.dominates(upd_block, latch) {
            return None;
        }
        let upd_inst = func.blocks[upd_block as usize].instructions.get(upd_idx)?;
        let MidRValue::BinaryOp(BinaryOp::Add, l, r, TyKind::Int64) = &upd_inst.rvalue else {
            return None;
        };
        let step_ok = match (&l.kind, resolve_const_i64(func, r)) {
            (MidOperandKind::Value(lv), Some(1)) if strip_copy_aliases(func, *lv) == iv_root => {
                true
            }
            _ => matches!(
                (resolve_const_i64(func, l), &r.kind),
                (Some(1), MidOperandKind::Value(rv)) if strip_copy_aliases(func, *rv) == iv_root
            ),
        };
        step_ok.then_some(start)
    };

    let (start, upper_op, inclusive, is_ne) = match cmp_op {
        BinaryOp::Lt => (find_unit_iv(lhs)?, rhs, false, false),
        BinaryOp::Le => (find_unit_iv(lhs)?, rhs, true, false),
        BinaryOp::Gt => (find_unit_iv(rhs)?, lhs, false, false),
        BinaryOp::Ge => (find_unit_iv(rhs)?, lhs, true, false),
        BinaryOp::Ne => {
            if let Some(s) = find_unit_iv(lhs) {
                (s, rhs, false, true)
            } else {
                (find_unit_iv(rhs)?, lhs, false, true)
            }
        }
        _ => return None,
    };

    if let Some(u) = resolve_const_i64(func, upper_op) {
        let trip_count = if inclusive {
            u.checked_add(1)?.checked_sub(start)?
        } else {
            u.checked_sub(start)?
        };
        if (1..=MAX_LIST_PRERESERVE_CAP).contains(&trip_count) {
            return Some((latch, ListPrereserveCap::Const(trip_count)));
        }
        return None;
    }

    if is_ne || start != 0 || inclusive {
        return None;
    }
    let MidOperandKind::Value(u_raw) = upper_op.kind else {
        return None;
    };
    let u = strip_copy_aliases(func, u_raw);
    if func.values.get(u as usize)?.ty != TyKind::Int64 {
        return None;
    }
    if loop_is_total_without_early_exit(func, lp, has_nested_loop, cfg, summaries) {
        Some((latch, ListPrereserveCap::Dynamic(u)))
    } else {
        None
    }
}

/// General counted-loop list capacity pre-reserve (`MidOptPass`, gated on `enable_mid_opt`).
///
/// When a fresh empty list (`talqor_typed_list_with_capacity(tag, 0)`,
/// `talqor_list_with_capacity(0)`, or `talqor_list_new()`) is unused before entering a
/// counted `start..N` loop whose body executes a single unconditional append to that list
/// without reading or escaping it, upgrades initial capacity from `0` to the trip count
/// while keeping `len == 0` (100% semantics-preserving even on early exit).
fn run_mid_list_prereserve(
    func: &mut MidFunction,
    summaries: &BTreeMap<String, CallSummary>,
) -> bool {
    if func.blocks.is_empty() {
        return false;
    }
    let cfg = MidCfg::compute(func);
    let dom = MidDomTree::compute(&cfg);
    let loops = discover_natural_loops(&cfg, &dom);
    if loops.is_empty() {
        return false;
    }

    let mut allocs: Vec<(BlockId, usize, MidValueId, EmptyListAllocKind)> = Vec::new();
    for block in &func.blocks {
        for (idx, inst) in block.instructions.iter().enumerate() {
            let MidRValue::RuntimeCall {
                func: name, args, ..
            } = &inst.rvalue
            else {
                continue;
            };
            let kind = match name.as_str() {
                "talqor_typed_list_with_capacity"
                    if args.len() == 2 && resolve_const_i64(func, &args[1]) == Some(0) =>
                {
                    EmptyListAllocKind::TypedWithCap
                }
                "talqor_list_with_capacity"
                    if args.len() == 1 && resolve_const_i64(func, &args[0]) == Some(0) =>
                {
                    EmptyListAllocKind::UntypedWithCap
                }
                "talqor_list_new" if args.is_empty() => EmptyListAllocKind::UntypedNew,
                _ => continue,
            };
            allocs.push((block.id, idx, inst.result, kind));
        }
    }
    if allocs.is_empty() {
        return false;
    }

    let mut alias_groups: HashMap<MidValueId, HashSet<MidValueId>> = HashMap::new();
    for &(_, _, root, _) in &allocs {
        alias_groups.entry(root).or_default().insert(root);
    }
    for val in &func.values {
        let root = strip_copy_aliases(func, val.id);
        if let Some(group) = alias_groups.get_mut(&root) {
            group.insert(val.id);
        }
    }

    let mut replacements: BTreeMap<(BlockId, usize), (EmptyListAllocKind, ListPrereserveCap)> =
        BTreeMap::new();

    for lp in &loops {
        let mut inner_blocks = HashSet::new();
        for other in &loops {
            if other.header != lp.header && lp.body.contains(&other.header) {
                inner_blocks.extend(other.body.iter().copied());
            }
        }
        let has_nested_loop = !inner_blocks.is_empty();
        let Some((latch, cap_source)) =
            extract_counted_loop_trip_bound(func, lp, has_nested_loop, &cfg, &dom, summaries)
        else {
            continue;
        };

        for &(alloc_block, alloc_idx, xs_root, kind) in &allocs {
            if replacements.contains_key(&(alloc_block, alloc_idx)) {
                continue;
            }
            if lp.body.contains(&alloc_block) || !dom.dominates(alloc_block, lp.header) {
                continue;
            }
            if let ListPrereserveCap::Dynamic(u) = cap_source {
                if !dom.def_strictly_dominates(func, u, alloc_block, alloc_idx)
                    || !unconditionally_reaches_without_trap(
                        func,
                        &cfg,
                        alloc_block,
                        alloc_idx,
                        lp.header,
                        summaries,
                    )
                {
                    continue;
                }
            }
            let aliases = &alias_groups[&xs_root];

            // 1. Verify `xs` is unused (no non-Use reads/writes/escapes/phis) before entering `lp`.
            let between = blocks_strictly_between(&cfg, alloc_block, lp.header);
            let mut used_before = func.blocks[alloc_block as usize].instructions[alloc_idx + 1..]
                .iter()
                .any(|inst| {
                    !matches!(inst.rvalue, MidRValue::Use(_))
                        && rvalue_uses_any_alias(&inst.rvalue, aliases)
                })
                || terminator_uses_any_alias(&func.blocks[alloc_block as usize].terminator, aliases);
            if !used_before {
                for &b in &between {
                    let blk = &func.blocks[b as usize];
                    if blk.params.iter().any(|p| {
                        p.incoming.iter().any(|(_, op)| {
                            matches!(op.kind, MidOperandKind::Value(id) if aliases.contains(&id))
                        })
                    }) || blk.instructions.iter().any(|inst| {
                        !matches!(inst.rvalue, MidRValue::Use(_))
                            && rvalue_uses_any_alias(&inst.rvalue, aliases)
                    }) || terminator_uses_any_alias(&blk.terminator, aliases)
                    {
                        used_before = true;
                        break;
                    }
                }
            }
            if used_before {
                continue;
            }

            // 2. Verify `lp.body` executes 1 unconditional push to `xs` with zero other uses/phis.
            let mut push_blocks: Vec<BlockId> = Vec::new();
            let mut invalid_in_loop = false;
            for &b in &lp.body {
                let blk = &func.blocks[b as usize];
                if blk.params.iter().any(|p| {
                    p.incoming.iter().any(|(_, op)| {
                        matches!(op.kind, MidOperandKind::Value(id) if aliases.contains(&id))
                    })
                }) || terminator_uses_any_alias(&blk.terminator, aliases)
                {
                    invalid_in_loop = true;
                    break;
                }
                for inst in &blk.instructions {
                    if matches!(inst.rvalue, MidRValue::Use(_)) {
                        continue;
                    }
                    if is_matching_list_push(&inst.rvalue, kind, aliases) {
                        push_blocks.push(b);
                    } else if rvalue_uses_any_alias(&inst.rvalue, aliases) {
                        invalid_in_loop = true;
                        break;
                    }
                }
                if invalid_in_loop {
                    break;
                }
            }
            if invalid_in_loop
                || push_blocks.len() != 1
                || inner_blocks.contains(&push_blocks[0])
                || !dom.dominates(push_blocks[0], latch)
            {
                continue;
            }

            replacements.insert((alloc_block, alloc_idx), (kind, cap_source));
        }
    }

    if replacements.is_empty() {
        return false;
    }

    let mut need_rebuild = false;
    let mut next_val_id = func.values.len() as MidValueId;
    // Process in reverse `(block_id, inst_idx)` order so splitting a block at a
    // higher instruction index preserves lower instruction indices in that block.
    for ((block_id, inst_idx), (kind, cap_source)) in replacements.into_iter().rev() {
        let rewrite_alloc_rvalue = |rvalue: &mut MidRValue, new_cap_op: MidOperand| {
            if let MidRValue::RuntimeCall {
                func: name,
                args,
                arg_types,
                ..
            } = rvalue
            {
                match kind {
                    EmptyListAllocKind::TypedWithCap => {
                        args[1] = new_cap_op;
                    }
                    EmptyListAllocKind::UntypedWithCap => {
                        args[0] = new_cap_op;
                    }
                    EmptyListAllocKind::UntypedNew => {
                        *name = "talqor_list_with_capacity".to_string();
                        *args = vec![new_cap_op];
                        *arg_types = vec![TyKind::Int64];
                    }
                }
            }
        };

        match cap_source {
            ListPrereserveCap::Const(n) => {
                let new_cap_op = MidOperand {
                    ty: TyKind::Int64,
                    kind: MidOperandKind::ConstInt(n),
                };
                rewrite_alloc_rvalue(
                    &mut func.blocks[block_id as usize].instructions[inst_idx].rvalue,
                    new_cap_op,
                );
            }
            ListPrereserveCap::Dynamic(u) => {
                // Clamp dynamic capacity in IR to `min(u, MAX_LIST_PRERESERVE_CAP)`
                // (runtime already clamps `cap.max(0)` for negative values).
                need_rebuild = true;
                let cmp_local = func.source_locals.len() as LocalId;
                func.source_locals.push(MirLocal {
                    id: cmp_local,
                    name: format!("_prereserve_cmp_{cmp_local}"),
                    ty: TyKind::Bool,
                });
                let cap_local = func.source_locals.len() as LocalId;
                func.source_locals.push(MirLocal {
                    id: cap_local,
                    name: format!("_prereserve_cap_{cap_local}"),
                    ty: TyKind::Int64,
                });
                let cmp_val = next_val_id;
                next_val_id += 1;
                let clamped_val = next_val_id;
                next_val_id += 1;

                let hi_block = func.blocks.len() as BlockId;
                let cont_block = hi_block + 1;

                let tail_insts = func.blocks[block_id as usize]
                    .instructions
                    .split_off(inst_idx);
                let old_term = std::mem::replace(
                    &mut func.blocks[block_id as usize].terminator,
                    MidTerminator::Branch {
                        cond: MidOperand {
                            ty: TyKind::Bool,
                            kind: MidOperandKind::Value(cmp_val),
                        },
                        then_block: hi_block,
                        else_block: cont_block,
                    },
                );
                func.blocks[block_id as usize]
                    .instructions
                    .push(MidInstruction {
                        result: cmp_val,
                        source_local: cmp_local,
                        ty: TyKind::Bool,
                        rvalue: MidRValue::BinaryOp(
                            BinaryOp::Gt,
                            MidOperand {
                                ty: TyKind::Int64,
                                kind: MidOperandKind::Value(u),
                            },
                            MidOperand {
                                ty: TyKind::Int64,
                                kind: MidOperandKind::ConstInt(MAX_LIST_PRERESERVE_CAP),
                            },
                            TyKind::Bool,
                        ),
                        effect: MidEffectKind::Pure,
                        effect_flow: None,
                    });

                let mut cont_insts = tail_insts;
                rewrite_alloc_rvalue(
                    &mut cont_insts[0].rvalue,
                    MidOperand {
                        ty: TyKind::Int64,
                        kind: MidOperandKind::Value(clamped_val),
                    },
                );

                for succ in terminator_successors(&old_term) {
                    if let Some(succ_blk) = func.blocks.get_mut(succ as usize) {
                        for param in &mut succ_blk.params {
                            for (pred, _) in &mut param.incoming {
                                if *pred == block_id {
                                    *pred = cont_block;
                                }
                            }
                        }
                    }
                }

                func.blocks.push(MidBlock {
                    id: hi_block,
                    params: Vec::new(),
                    effect_param: None,
                    instructions: Vec::new(),
                    terminator: MidTerminator::Goto(cont_block),
                });
                func.blocks.push(MidBlock {
                    id: cont_block,
                    params: vec![MidBlockParam {
                        value: clamped_val,
                        source_local: cap_local,
                        ty: TyKind::Int64,
                        incoming: vec![
                            (
                                hi_block,
                                MidOperand {
                                    ty: TyKind::Int64,
                                    kind: MidOperandKind::ConstInt(MAX_LIST_PRERESERVE_CAP),
                                },
                            ),
                            (
                                block_id,
                                MidOperand {
                                    ty: TyKind::Int64,
                                    kind: MidOperandKind::Value(u),
                                },
                            ),
                        ],
                    }],
                    effect_param: None,
                    instructions: cont_insts,
                    terminator: old_term,
                });
            }
        }
    }
    if need_rebuild {
        rebuild_tables_and_effects(func);
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::MirFuncSig;

    fn empty_fn(name: &str, stmts: Vec<MirStmt>) -> MirFunction {
        MirFunction {
            name: name.to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Void,
            },
            locals: vec![MirLocal {
                id: 0,
                name: "tmp".to_string(),
                ty: TyKind::Void,
            }],
            blocks: vec![MirBlock {
                id: 0,
                stmts,
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        }
    }

    #[test]
    fn sscc_alloc_gc_clobbers_and_transitive_move_releases() {
        let leaf = empty_fn("leaf_move", vec![]);
        let mid_caller = empty_fn(
            "mid_caller",
            vec![MirStmt::Assign(
                0,
                MirRValue::Call {
                    func: "leaf_move".to_string(),
                    args: vec![],
                    ret_ty: TyKind::Void,
                },
            )],
        );
        let outer = empty_fn(
            "outer_caller",
            vec![MirStmt::Assign(
                0,
                MirRValue::Call {
                    func: "mid_caller".to_string(),
                    args: vec![],
                    ret_ty: TyKind::Void,
                },
            )],
        );
        let pure_fn = empty_fn("pure_fn", vec![]);
        let alloc_fn = empty_fn("alloc_fn", vec![]);
        let mid_ir = MidFunction::from_mir(&pure_fn).expect("mid");
        let module = MirModule {
            functions: vec![leaf, mid_caller, outer, pure_fn, alloc_fn],
            externs: vec![],
            type_layouts: BTreeMap::new(),
        };
        let mut summaries = analyze_module_summaries(&module);
        summaries.get_mut("leaf_move").unwrap().effects.releases = true;
        summaries.get_mut("alloc_fn").unwrap().effects.allocates = true;
        propagate_transitive_releases(&module, &mut summaries);

        assert!(summaries["mid_caller"].effects.releases);
        assert!(summaries["outer_caller"].effects.releases);
        assert!(!summaries["pure_fn"].effects.releases);

        let layouts = BTreeMap::new();
        let alloc_call = MidRValue::Call {
            func: "alloc_fn".to_string(),
            args: vec![],
            ret_ty: TyKind::Void,
        };
        assert!(is_release_or_gc(&alloc_call, &summaries));
        assert!(matches!(
            clobbered_regions(&alloc_call, &mid_ir, &layouts, &summaries),
            ClobberSet::AllHeap
        ));

        let rt = |name: &str| MidRValue::RuntimeCall {
            func: name.to_string(),
            args: vec![],
            arg_types: vec![],
            ret_ty: TyKind::Void,
        };
        assert!(is_release_or_gc(
            &rt("talqor_intrinsic_typed_list_store_i64"),
            &summaries
        ));
        assert!(is_release_or_gc(
            &rt("talqor_intrinsic_typed_list_store_f64"),
            &summaries
        ));
        let obj_any = rt("talqor_intrinsic_obj_store_any");
        assert!(is_release_or_gc(&obj_any, &summaries));
        assert!(!is_length_mutator(&obj_any, &summaries));
        assert!(matches!(
            clobbered_regions(&obj_any, &mid_ir, &layouts, &summaries),
            ClobberSet::AllHeap
        ));
        assert!(is_release_or_gc(
            &rt("talqor_intrinsic_obj_alloc_fixed"),
            &summaries
        ));
    }

    #[test]
    fn prereserves_counted_loop_list_capacity_and_rejects_unsafe_cases() {
        let summaries = BTreeMap::new();
        let make_counted_push_fn =
            |name: &str,
             typed: bool,
             upper: MirOperand,
             read_before: bool,
             read_in_loop: bool,
             conditional_push: bool| {
                let list_ty = if typed {
                    TyKind::list_of(TyKind::Object)
                } else {
                    TyKind::untyped_list()
                };
                let alloc_rv = if typed {
                    MirRValue::RuntimeCall {
                        func: "talqor_typed_list_with_capacity".to_string(),
                        args: vec![
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: list_ty.clone(),
                    }
                } else {
                    MirRValue::RuntimeCall {
                        func: "talqor_list_new".to_string(),
                        args: vec![],
                        arg_types: vec![],
                        ret_ty: list_ty.clone(),
                    }
                };
                let push_rv = if typed {
                    MirRValue::RuntimeCall {
                        func: "talqor_typed_list_push_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(1),
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64; 4],
                        ret_ty: TyKind::Void,
                    }
                } else {
                    MirRValue::RuntimeCall {
                        func: "talqor_list_push".to_string(),
                        args: vec![
                            MirOperand::Local(1),
                            MirOperand::ConstInt(crate::runtime::TAG_INT),
                            MirOperand::Local(2),
                        ],
                        arg_types: vec![TyKind::Int64; 3],
                        ret_ty: TyKind::Void,
                    }
                };

                let mut entry_stmts = vec![
                    MirStmt::Assign(1, alloc_rv),
                    MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(0))),
                ];
                if read_before {
                    entry_stmts.push(MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: "talqor_list_len".to_string(),
                            args: vec![MirOperand::Local(1)],
                            arg_types: vec![list_ty.clone()],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                }

                let mut blocks = vec![
                    MirBlock {
                        id: 0,
                        stmts: entry_stmts,
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            3,
                            MirRValue::BinaryOp(
                                BinaryOp::Lt,
                                MirOperand::Local(2),
                                upper,
                                TyKind::Bool,
                            ),
                        )],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(3),
                            then_block: 2,
                            else_block: if conditional_push { 5 } else { 3 },
                        }),
                    },
                ];

                if conditional_push {
                    blocks.push(MirBlock {
                        id: 2,
                        stmts: vec![MirStmt::Assign(
                            6,
                            MirRValue::BinaryOp(
                                BinaryOp::Gt,
                                MirOperand::Local(2),
                                MirOperand::ConstInt(5),
                                TyKind::Bool,
                            ),
                        )],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(6),
                            then_block: 3,
                            else_block: 4,
                        }),
                    });
                    blocks.push(MirBlock {
                        id: 3,
                        stmts: vec![MirStmt::Assign(4, push_rv)],
                        terminator: Some(MirTerminator::Goto(4)),
                    });
                    blocks.push(MirBlock {
                        id: 4,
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
                    });
                    blocks.push(MirBlock {
                        id: 5,
                        stmts: vec![],
                        terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
                    });
                } else {
                    let mut body_stmts = vec![MirStmt::Assign(4, push_rv)];
                    if read_in_loop {
                        body_stmts.push(MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_len".to_string(),
                                args: vec![MirOperand::Local(1)],
                                arg_types: vec![list_ty.clone()],
                                ret_ty: TyKind::Int64,
                            },
                        ));
                    }
                    body_stmts.push(MirStmt::Assign(
                        2,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(2),
                            MirOperand::ConstInt(1),
                            TyKind::Int64,
                        ),
                    ));
                    blocks.push(MirBlock {
                        id: 2,
                        stmts: body_stmts,
                        terminator: Some(MirTerminator::Goto(1)),
                    });
                    blocks.push(MirBlock {
                        id: 3,
                        stmts: vec![],
                        terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
                    });
                }

                MirFunction {
                    name: name.to_string(),
                    sig: MirFuncSig {
                        params: vec![TyKind::Int64],
                        return_ty: list_ty.clone(),
                    },
                    locals: vec![
                        MirLocal {
                            id: 0,
                            name: "n".to_string(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 1,
                            name: "xs".to_string(),
                            ty: list_ty,
                        },
                        MirLocal {
                            id: 2,
                            name: "i".to_string(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 3,
                            name: "cond".to_string(),
                            ty: TyKind::Bool,
                        },
                        MirLocal {
                            id: 4,
                            name: "tmp".to_string(),
                            ty: TyKind::Void,
                        },
                        MirLocal {
                            id: 5,
                            name: "len".to_string(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 6,
                            name: "flag".to_string(),
                            ty: TyKind::Bool,
                        },
                    ],
                    blocks,
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals: HashSet::new(),
                }
            };

        // 1. Typed list[Object] with constant 0..100 -> capacity upgraded to 100.
        let mut mid_const = MidFunction::from_mir(&make_counted_push_fn(
            "const_typed",
            true,
            MirOperand::ConstInt(100),
            false,
            false,
            false,
        ))
        .expect("mid_const");
        assert!(run_mid_list_prereserve(&mut mid_const, &summaries));
        mid_const.verify().expect("verified const_typed");
        match &mid_const.blocks[0].instructions[0].rvalue {
            MidRValue::RuntimeCall { func, args, .. } => {
                assert_eq!(func, "talqor_typed_list_with_capacity");
                assert_eq!(operand_const_int(&args[1]), Some(100));
            }
            other => panic!("unexpected rvalue: {other:?}"),
        }

        // 2. Untyped list_new with dominating dynamic `n` -> rewritten to
        //    `talqor_list_with_capacity(min(n, MAX_LIST_PRERESERVE_CAP))` via IR clamp diamond.
        let mut mid_dyn = MidFunction::from_mir(&make_counted_push_fn(
            "dyn_untyped",
            false,
            MirOperand::Local(0),
            false,
            false,
            false,
        ))
        .expect("mid_dyn");
        assert!(run_mid_list_prereserve(&mut mid_dyn, &summaries));
        mid_dyn.verify().expect("verified dyn_untyped");
        assert!(mid_dyn.blocks[0].instructions.iter().any(|inst| matches!(
            &inst.rvalue,
            MidRValue::BinaryOp(
                BinaryOp::Gt,
                _,
                MidOperand {
                    kind: MidOperandKind::ConstInt(MAX_LIST_PRERESERVE_CAP),
                    ..
                },
                TyKind::Bool
            )
        )));
        let cap_arg = mid_dyn
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .find_map(|inst| match &inst.rvalue {
                MidRValue::RuntimeCall { func, args, .. }
                    if func == "talqor_list_with_capacity" && args.len() == 1 =>
                {
                    match args[0].kind {
                        MidOperandKind::Value(id) => Some(id),
                        _ => None,
                    }
                }
                _ => None,
            })
            .expect("clamped talqor_list_with_capacity call");
        assert!(matches!(
            mid_dyn.values[cap_arg as usize].definition,
            MidValueDefinition::BlockParam { .. }
        ));

        // 3. Rejects dynamic `n` with non-allowlisted Impure runtime call inside loop
        //    or raising call between alloc and loop header.
        let mut impure_loop_mir =
            make_counted_push_fn("dyn_impure", false, MirOperand::Local(0), false, false, false);
        impure_loop_mir.blocks[2].stmts.insert(
            0,
            MirStmt::Assign(
                4,
                MirRValue::RuntimeCall {
                    func: "talqor_unknown_impure_hook".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Void,
                },
            ),
        );
        let mut mid_impure = MidFunction::from_mir(&impure_loop_mir).expect("mid_impure");
        assert!(
            !run_mid_list_prereserve(&mut mid_impure, &summaries),
            "dynamic loop with non-allowlisted Impure call must NOT pre-reserve"
        );

        let mut trap_before_mir = make_counted_push_fn(
            "dyn_trap_before",
            false,
            MirOperand::Local(0),
            false,
            false,
            false,
        );
        trap_before_mir.blocks[0].stmts.push(MirStmt::Assign(
            4,
            MirRValue::RuntimeCall {
                func: "talqor_raise".to_string(),
                args: vec![MirOperand::ConstInt(0)],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
        let mut mid_trap_before =
            MidFunction::from_mir(&trap_before_mir).expect("mid_trap_before");
        assert!(
            !run_mid_list_prereserve(&mut mid_trap_before, &summaries),
            "dynamic alloc with raising op before header must NOT pre-reserve"
        );

        // 4. Rejects read before loop, read inside loop, conditional push, and oversized constant.
        for (label, upper, read_before, read_in_loop, cond_push) in [
            ("read_before", MirOperand::ConstInt(100), true, false, false),
            ("read_in_loop", MirOperand::ConstInt(100), false, true, false),
            ("cond_push", MirOperand::ConstInt(100), false, false, true),
            ("oversized", MirOperand::ConstInt(100_000), false, false, false),
        ] {
            let mut mid = MidFunction::from_mir(&make_counted_push_fn(
                label,
                true,
                upper,
                read_before,
                read_in_loop,
                cond_push,
            ))
            .expect(label);
            assert!(
                !run_mid_list_prereserve(&mut mid, &summaries),
                "case {label} must NOT pre-reserve"
            );
        }
    }

    #[test]
    fn mid_to_mir_ignores_dead_managed_block_params_but_rejects_live_edge_copies() {
        let cls_ty = TyKind::Class("Box".to_string());
        let list_ty = TyKind::list_of(TyKind::Bool);
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "Box".to_string(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Box".to_string(),
                type_id: 1,
                is_structure: false,
                header_bytes: 24,
                num_slots: 1,
                byte_size: 32,
                flags: 0,
                slot_tags: vec![crate::runtime::TAG_LIST],
                fields: vec![crate::mir::MirFieldLayout {
                    name: "rows".to_string(),
                    ty: list_ty.clone(),
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 1,
                    byte_offset: 24,
                    storage: crate::mir::MirFieldStorageKind::ArcPtr {
                        tag: crate::runtime::TAG_LIST,
                    },
                }],
            },
        );

        let make_box_loop = |name: &str, return_xs2: bool| -> MirFunction {
            let ret_ty = if return_xs2 {
                list_ty.clone()
            } else {
                TyKind::Int64
            };
            let exit_term = if return_xs2 {
                MirTerminator::Return(MirOperand::Local(4))
            } else {
                MirTerminator::Return(MirOperand::Local(7))
            };
            MirFunction {
                name: name.to_string(),
                sig: MirFuncSig {
                    params: vec![cls_ty.clone()],
                    return_ty: ret_ty,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "self".to_string(),
                        ty: cls_ty.clone(),
                    },
                    MirLocal {
                        id: 1,
                        name: "i".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 2,
                        name: "cond".to_string(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 3,
                        name: "xs1".to_string(),
                        ty: list_ty.clone(),
                    },
                    MirLocal {
                        id: 4,
                        name: "xs2".to_string(),
                        ty: list_ty.clone(),
                    },
                    MirLocal {
                        id: 5,
                        name: "v1".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 6,
                        name: "v2".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 7,
                        name: "sum".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(0))),
                            MirStmt::Assign(7, MirRValue::Use(MirOperand::ConstInt(0))),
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
                                MirOperand::ConstInt(8),
                                TyKind::Bool,
                            ),
                        )],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(2),
                            then_block: 2,
                            else_block: 3,
                        }),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![
                            MirStmt::Assign(
                                3,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_mem_load_i64".to_string(),
                                    args: vec![
                                        MirOperand::Local(0),
                                        MirOperand::ConstInt(24),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: vec![cls_ty.clone(), TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_mem_load_i64".to_string(),
                                    args: vec![
                                        MirOperand::Local(0),
                                        MirOperand::ConstInt(24),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: vec![cls_ty.clone(), TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                5,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_typed_list_load_i64".to_string(),
                                    args: vec![
                                        MirOperand::Local(3),
                                        MirOperand::Local(1),
                                        MirOperand::ConstInt(2),
                                    ],
                                    arg_types: vec![list_ty.clone(), TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                6,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_typed_list_load_i64".to_string(),
                                    args: vec![
                                        MirOperand::Local(4),
                                        MirOperand::Local(1),
                                        MirOperand::ConstInt(2),
                                    ],
                                    arg_types: vec![list_ty.clone(), TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                7,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(5),
                                    MirOperand::Local(6),
                                    TyKind::Int64,
                                ),
                            ),
                            MirStmt::Assign(
                                1,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(1),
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
                        terminator: Some(exit_term),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::from([3, 4]),
            }
        };

        // 1. Dead managed loop-header BlockParam whose back-edge incoming was rewritten
        //    to another local (e.g. via GVN CSE) must NOT trigger rollback.
        let mir_dead = make_box_loop("dead_managed_phi", false);
        let mut mid_dead = MidFunction::from_mir(&mir_dead).expect("mid_dead");
        let v_xs1 = mid_dead.blocks[2].instructions[0].result;
        let xs2_phi = mid_dead.blocks[1]
            .params
            .iter_mut()
            .find(|p| p.source_local == 4)
            .expect("minimal-SSA dead phi for xs2");
        for (pred, op) in &mut xs2_phi.incoming {
            if *pred == 2 {
                *op = MidOperand::value(v_xs1, list_ty.clone());
            }
        }
        mid_dead.verify().expect("mid_dead verified");
        mid_to_mir_arc_safe(&mid_dead, &mir_dead.moved_locals, &layouts)
            .expect("dead managed block param with rewritten incoming must succeed");

        // 2. Real MidGVN + MidLICM hoisting a managed field load into b0 while b1 retains
        //    its dead minimal-SSA phi `(b0, ZeroInit)` must NOT falsely interfere on local %3.
        let mut mid_opt = MidFunction::from_mir(&mir_dead).expect("mid_opt");
        assert!(run_mid_gvn(&mut mid_opt, &layouts, &BTreeMap::new()));
        assert!(run_mid_licm(&mut mid_opt, &layouts, &BTreeMap::new()));
        mid_opt.verify().expect("mid_opt verified");
        let lowered = mid_to_mir_arc_safe(&mid_opt, &mir_dead.moved_locals, &layouts)
            .expect("LICM-hoisted managed field load must not roll back");
        assert!(
            lowered.blocks[0].stmts.iter().any(|s| matches!(
                s,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_intrinsic_mem_load_i64"
            )),
            "expected hoisted field load in preheader b0"
        );
        assert!(
            !lowered.blocks[2].stmts.iter().any(|s| matches!(
                s,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_intrinsic_mem_load_i64"
            )),
            "loop body b2 should have no remaining field reloads"
        );

        // 3. LIVE managed BlockParam with a differing-local incoming MUST still be rejected.
        let mir_live = make_box_loop("live_managed_phi", true);
        let mut mid_live = MidFunction::from_mir(&mir_live).expect("mid_live");
        let v_xs1_live = mid_live.blocks[2].instructions[0].result;
        let xs2_phi_live = mid_live.blocks[1]
            .params
            .iter_mut()
            .find(|p| p.source_local == 4)
            .expect("live phi for xs2");
        for (pred, op) in &mut xs2_phi_live.incoming {
            if *pred == 2 {
                *op = MidOperand::value(v_xs1_live, list_ty.clone());
            }
        }
        mid_live.verify().expect("mid_live verified");
        let err = mid_to_mir_arc_safe(&mid_live, &mir_live.moved_locals, &layouts)
            .expect_err("live managed block param requiring edge copy must be rejected");
        assert!(
            err.contains("requires edge copy"),
            "unexpected rejection error: {err}"
        );
    }
}
