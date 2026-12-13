use std::collections::{BTreeMap, BTreeSet, HashSet};

use crate::hir::TyKind;
use crate::mir::{BlockId, LocalId, MirFunction, MirOperand, MirRValue, MirStmt, MirTerminator};

use super::effect::{classify_runtime_call, RuntimeEffect};

#[derive(Debug, Clone)]
pub struct ControlFlowInfo {
    pub predecessors: Vec<Vec<BlockId>>,
    pub successors: Vec<Vec<BlockId>>,
}

impl ControlFlowInfo {
    pub fn successors(&self, block: BlockId) -> &[BlockId] {
        &self.successors[block as usize]
    }

    pub fn predecessors(&self, block: BlockId) -> &[BlockId] {
        &self.predecessors[block as usize]
    }
}

#[derive(Debug, Clone)]
pub struct DominatorTree {
    dominators: Vec<BTreeSet<BlockId>>,
    pub idom: Vec<Option<BlockId>>,
    pub children: Vec<Vec<BlockId>>,
    pub preorder: Vec<BlockId>,
}

impl DominatorTree {
    pub fn compute(func: &MirFunction, cfg: &ControlFlowInfo) -> Self {
        let block_count = func.blocks.len();
        let all_blocks = (0..block_count as BlockId).collect::<BTreeSet<_>>();
        let mut dominators = vec![all_blocks.clone(); block_count];
        dominators[0] = BTreeSet::from([0]);

        let mut changed = true;
        while changed {
            changed = false;
            for block in 1..block_count as BlockId {
                let preds = cfg.predecessors(block);
                if preds.is_empty() {
                    continue;
                }

                let mut next = all_blocks.clone();
                for pred in preds {
                    next = next
                        .intersection(&dominators[*pred as usize])
                        .copied()
                        .collect();
                }
                next.insert(block);

                if next != dominators[block as usize] {
                    dominators[block as usize] = next;
                    changed = true;
                }
            }
        }

        let mut idom = vec![None; block_count];
        for block in 1..block_count as BlockId {
            let strict_dominators = dominators[block as usize]
                .iter()
                .copied()
                .filter(|candidate| *candidate != block)
                .collect::<Vec<_>>();
            let immediate = strict_dominators.iter().copied().find(|candidate| {
                strict_dominators.iter().all(|other| {
                    *other == *candidate || dominators[*candidate as usize].contains(other)
                })
            });
            idom[block as usize] = immediate;
        }

        let mut children = vec![Vec::new(); block_count];
        for (block, parent) in idom.iter().enumerate().skip(1) {
            if let Some(parent) = parent {
                children[*parent as usize].push(block as BlockId);
            }
        }
        for bucket in &mut children {
            bucket.sort_unstable();
        }

        let mut preorder = Vec::with_capacity(block_count);
        compute_preorder(0, &children, &mut preorder);

        Self {
            dominators,
            idom,
            children,
            preorder,
        }
    }

    pub fn dominates(&self, dominator: BlockId, dominated: BlockId) -> bool {
        self.dominators[dominated as usize].contains(&dominator)
    }
}

fn compute_preorder(block: BlockId, children: &[Vec<BlockId>], preorder: &mut Vec<BlockId>) {
    preorder.push(block);
    for child in &children[block as usize] {
        compute_preorder(*child, children, preorder);
    }
}

#[derive(Debug, Clone)]
pub struct LoopInfo {
    pub header: BlockId,
    pub latches: Vec<BlockId>,
    pub body: BTreeSet<BlockId>,
    pub preheader: Option<BlockId>,
    pub exit_blocks: Vec<BlockId>,
}

#[derive(Debug, Clone)]
pub struct ScalarEligibility {
    pub function_eligible: bool,
    pub eligible_locals: HashSet<LocalId>,
    pub excluded_reason: Option<&'static str>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InductionUpdateOp {
    Add,
    Sub,
}

#[derive(Debug, Clone)]
pub struct InductionVariableInfo {
    pub loop_header: BlockId,
    pub local: LocalId,
    pub ty: TyKind,
    pub update_block: BlockId,
    pub update_stmt_idx: usize,
    pub update_value_locals: Vec<LocalId>,
    pub step: MirOperand,
    pub update_op: InductionUpdateOp,
}

pub fn analyze_control_flow(func: &MirFunction) -> ControlFlowInfo {
    let mut successors = vec![Vec::new(); func.blocks.len()];
    let mut predecessors = vec![Vec::new(); func.blocks.len()];

    for block in &func.blocks {
        let succs = successors_of(block.terminator.as_ref());
        successors[block.id as usize] = succs.clone();
        for succ in succs {
            predecessors[succ as usize].push(block.id);
        }
    }

    for bucket in &mut predecessors {
        bucket.sort_unstable();
        bucket.dedup();
    }
    for bucket in &mut successors {
        bucket.sort_unstable();
        bucket.dedup();
    }

    ControlFlowInfo {
        predecessors,
        successors,
    }
}

pub fn analyze_loops(
    func: &MirFunction,
    cfg: &ControlFlowInfo,
    dominators: &DominatorTree,
) -> Vec<LoopInfo> {
    let mut loops_by_header = BTreeMap::<BlockId, LoopInfo>::new();

    for block in &func.blocks {
        for target in cfg.successors(block.id) {
            if !dominators.dominates(*target, block.id) {
                continue;
            }

            let loop_entry = loops_by_header.entry(*target).or_insert_with(|| LoopInfo {
                header: *target,
                latches: Vec::new(),
                body: BTreeSet::from([*target]),
                preheader: None,
                exit_blocks: Vec::new(),
            });

            if !loop_entry.latches.contains(&block.id) {
                loop_entry.latches.push(block.id);
            }
            loop_entry
                .body
                .extend(collect_natural_loop(cfg, block.id, *target));
        }
    }

    for loop_info in loops_by_header.values_mut() {
        loop_info.latches.sort_unstable();
        loop_info.preheader = find_preheader(cfg, loop_info);
        loop_info.exit_blocks = loop_info
            .body
            .iter()
            .flat_map(|block| cfg.successors(*block).iter().copied())
            .filter(|target| !loop_info.body.contains(target))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
    }

    loops_by_header.into_values().collect()
}

pub fn compute_dominance_frontiers(
    func: &MirFunction,
    cfg: &ControlFlowInfo,
    dominators: &DominatorTree,
) -> Vec<BTreeSet<BlockId>> {
    let mut frontiers = vec![BTreeSet::new(); func.blocks.len()];

    for block in 0..func.blocks.len() as BlockId {
        let Some(idom) = dominators.idom[block as usize] else {
            continue;
        };
        if cfg.predecessors(block).len() < 2 {
            continue;
        }

        for pred in cfg.predecessors(block) {
            let mut runner = *pred;
            while runner != idom {
                frontiers[runner as usize].insert(block);
                let Some(parent) = dominators.idom[runner as usize] else {
                    break;
                };
                runner = parent;
            }
        }
    }

    frontiers
}

pub fn analyze_induction_variables(
    func: &MirFunction,
    loops: &[LoopInfo],
) -> Vec<InductionVariableInfo> {
    let mut induction_vars = Vec::new();

    for loop_info in loops {
        let Some(preheader) = loop_info.preheader else {
            continue;
        };

        let defs_in_loop = collect_loop_defs(func, loop_info);
        if defs_in_loop.is_empty() {
            continue;
        }

        let invariant_locals = func
            .locals
            .iter()
            .map(|local| local.id)
            .filter(|local| !defs_in_loop.contains_key(local))
            .collect::<HashSet<_>>();

        for local in func.locals.iter().map(|local| local.id) {
            if !matches!(
                func.locals[local as usize].ty,
                TyKind::Int64 | TyKind::Float64
            ) {
                continue;
            }
            if !has_assignment_in_block(func, preheader, local) {
                continue;
            }

            let Some(defs) = defs_in_loop.get(&local) else {
                continue;
            };
            let [update_site] = defs.as_slice() else {
                continue;
            };

            let Some((step, update_op, value_locals)) =
                match_induction_update(func, *update_site, local, &defs_in_loop, &invariant_locals)
            else {
                continue;
            };

            induction_vars.push(InductionVariableInfo {
                loop_header: loop_info.header,
                local,
                ty: func.locals[local as usize].ty.clone(),
                update_block: update_site.0,
                update_stmt_idx: update_site.1,
                update_value_locals: value_locals,
                step,
                update_op,
            });
        }
    }

    induction_vars
}

fn collect_natural_loop(
    cfg: &ControlFlowInfo,
    latch: BlockId,
    header: BlockId,
) -> BTreeSet<BlockId> {
    let mut loop_blocks = BTreeSet::from([header, latch]);
    let mut stack = vec![latch];

    while let Some(block) = stack.pop() {
        for pred in cfg.predecessors(block) {
            if loop_blocks.insert(*pred) {
                stack.push(*pred);
            }
        }
    }

    loop_blocks
}

fn find_preheader(cfg: &ControlFlowInfo, loop_info: &LoopInfo) -> Option<BlockId> {
    let outside_preds = cfg
        .predecessors(loop_info.header)
        .iter()
        .copied()
        .filter(|pred| !loop_info.body.contains(pred))
        .collect::<Vec<_>>();

    let [candidate] = outside_preds.as_slice() else {
        return None;
    };

    match cfg.successors(*candidate) {
        [only] if *only == loop_info.header => Some(*candidate),
        _ => None,
    }
}

pub fn analyze_scalar_eligibility(func: &MirFunction) -> ScalarEligibility {
    if func.is_async_resume {
        return ScalarEligibility {
            function_eligible: false,
            eligible_locals: HashSet::new(),
            excluded_reason: Some("async resume function"),
        };
    }

    let eligible_locals = func
        .locals
        .iter()
        .filter(|local| is_scalar_ty(&local.ty))
        .map(|local| local.id)
        .collect::<HashSet<_>>();

    if eligible_locals.len() != func.locals.len() {
        return ScalarEligibility {
            function_eligible: false,
            eligible_locals,
            excluded_reason: Some("non-scalar locals present"),
        };
    }

    if has_fragile_control_path(func) {
        return ScalarEligibility {
            function_eligible: false,
            eligible_locals,
            excluded_reason: Some("call or may-raise runtime path present"),
        };
    }

    ScalarEligibility {
        function_eligible: true,
        eligible_locals,
        excluded_reason: None,
    }
}

fn has_fragile_control_path(func: &MirFunction) -> bool {
    func.blocks.iter().any(|block| {
        block.stmts.iter().any(|stmt| match stmt {
            MirStmt::Assign(_, MirRValue::Call { .. } | MirRValue::ClosureCall { .. }) => true,
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) => {
                matches!(
                    classify_runtime_call(func),
                    RuntimeEffect::MayRaise | RuntimeEffect::Impure | RuntimeEffect::RetainRelease
                )
            }
            MirStmt::Assign(_, _) => false,
        })
    })
}

fn is_scalar_ty(ty: &TyKind) -> bool {
    matches!(ty, TyKind::Int64 | TyKind::Float64 | TyKind::Bool)
}

fn successors_of(term: Option<&MirTerminator>) -> Vec<BlockId> {
    match term {
        Some(MirTerminator::Goto(target)) => vec![*target],
        Some(MirTerminator::Branch {
            then_block,
            else_block,
            ..
        }) => vec![*then_block, *else_block],
        Some(MirTerminator::Return(_)) | Some(MirTerminator::ReturnVoid) | None => Vec::new(),
    }
}

fn collect_loop_defs(
    func: &MirFunction,
    loop_info: &LoopInfo,
) -> BTreeMap<LocalId, Vec<(BlockId, usize)>> {
    let mut defs = BTreeMap::<LocalId, Vec<(BlockId, usize)>>::new();

    for block_id in &loop_info.body {
        for (stmt_idx, stmt) in func.blocks[*block_id as usize].stmts.iter().enumerate() {
            let MirStmt::Assign(dst, _) = stmt;
            defs.entry(*dst).or_default().push((*block_id, stmt_idx));
        }
    }

    defs
}

fn has_assignment_in_block(func: &MirFunction, block_id: BlockId, local: LocalId) -> bool {
    func.blocks[block_id as usize]
        .stmts
        .iter()
        .any(|stmt| matches!(stmt, MirStmt::Assign(dst, _) if *dst == local))
}

fn match_induction_update(
    func: &MirFunction,
    site: (BlockId, usize),
    local: LocalId,
    defs_in_loop: &BTreeMap<LocalId, Vec<(BlockId, usize)>>,
    invariant_locals: &HashSet<LocalId>,
) -> Option<(MirOperand, InductionUpdateOp, Vec<LocalId>)> {
    let MirStmt::Assign(_, rvalue) = &func.blocks[site.0 as usize].stmts[site.1];
    match rvalue {
        MirRValue::BinaryOp(op, left, right, ty)
            if *ty == func.locals[local as usize].ty
                && matches!(ty, TyKind::Int64 | TyKind::Float64) =>
        {
            match op {
                crate::ast::BinaryOp::Add => {
                    if matches!(left, MirOperand::Local(value) if *value == local)
                        && operand_is_loop_invariant(right, defs_in_loop, invariant_locals)
                    {
                        return Some((right.clone(), InductionUpdateOp::Add, Vec::new()));
                    }
                    if matches!(right, MirOperand::Local(value) if *value == local)
                        && operand_is_loop_invariant(left, defs_in_loop, invariant_locals)
                    {
                        return Some((left.clone(), InductionUpdateOp::Add, Vec::new()));
                    }
                }
                crate::ast::BinaryOp::Sub => {
                    if matches!(left, MirOperand::Local(value) if *value == local)
                        && operand_is_loop_invariant(right, defs_in_loop, invariant_locals)
                    {
                        return Some((right.clone(), InductionUpdateOp::Sub, Vec::new()));
                    }
                }
                _ => {}
            }
        }
        MirRValue::Use(MirOperand::Local(value_local)) => {
            return resolve_induction_update_chain(
                func,
                site,
                local,
                *value_local,
                defs_in_loop,
                invariant_locals,
            );
        }
        _ => {}
    }

    None
}

fn resolve_induction_update_chain(
    func: &MirFunction,
    site: (BlockId, usize),
    local: LocalId,
    start_local: LocalId,
    defs_in_loop: &BTreeMap<LocalId, Vec<(BlockId, usize)>>,
    invariant_locals: &HashSet<LocalId>,
) -> Option<(MirOperand, InductionUpdateOp, Vec<LocalId>)> {
    let mut chain = vec![start_local];
    let mut current_local = start_local;
    let mut current_site = site;
    let mut seen = HashSet::from([start_local]);

    loop {
        let defs = defs_in_loop.get(&current_local)?;
        let [source_site] = defs.as_slice() else {
            return None;
        };
        if source_site.0 != site.0 || source_site.1 >= current_site.1 {
            return None;
        }

        let MirStmt::Assign(_, source_rvalue) =
            &func.blocks[source_site.0 as usize].stmts[source_site.1];
        match source_rvalue {
            MirRValue::BinaryOp(op, left, right, ty)
                if *ty == func.locals[local as usize].ty
                    && matches!(ty, TyKind::Int64 | TyKind::Float64) =>
            {
                match op {
                    crate::ast::BinaryOp::Add => {
                        if matches!(left, MirOperand::Local(value) if *value == local)
                            && operand_is_loop_invariant(right, defs_in_loop, invariant_locals)
                        {
                            return Some((right.clone(), InductionUpdateOp::Add, chain));
                        }
                        if matches!(right, MirOperand::Local(value) if *value == local)
                            && operand_is_loop_invariant(left, defs_in_loop, invariant_locals)
                        {
                            return Some((left.clone(), InductionUpdateOp::Add, chain));
                        }
                    }
                    crate::ast::BinaryOp::Sub => {
                        if matches!(left, MirOperand::Local(value) if *value == local)
                            && operand_is_loop_invariant(right, defs_in_loop, invariant_locals)
                        {
                            return Some((right.clone(), InductionUpdateOp::Sub, chain));
                        }
                    }
                    _ => {}
                }
                return None;
            }
            MirRValue::Use(MirOperand::Local(next_local)) => {
                if !seen.insert(*next_local) {
                    return None;
                }
                chain.push(*next_local);
                current_local = *next_local;
                current_site = *source_site;
            }
            _ => return None,
        }
    }
}

fn operand_is_loop_invariant(
    operand: &MirOperand,
    defs_in_loop: &BTreeMap<LocalId, Vec<(BlockId, usize)>>,
    invariant_locals: &HashSet<LocalId>,
) -> bool {
    match operand {
        MirOperand::Local(local) => {
            invariant_locals.contains(local) && !defs_in_loop.contains_key(local)
        }
        MirOperand::ConstInt(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => true,
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::ast::BinaryOp;
    use crate::hir::TyKind;
    use crate::mir::{MirBlock, MirFuncSig, MirLocal, MirOperand};

    use super::*;

    fn simple_loop_function() -> MirFunction {
        MirFunction {
            name: "loop".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "n".to_string(),
                    ty: TyKind::Int64,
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
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(0)))],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(
                        2,
                        MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(1),
                            MirOperand::Local(0),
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
                    id: 3,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        }
    }

    #[test]
    fn dominators_and_loops_identify_counting_shape() {
        let func = simple_loop_function();
        let cfg = analyze_control_flow(&func);
        let dom = DominatorTree::compute(&func, &cfg);
        let loops = analyze_loops(&func, &cfg, &dom);
        let induction = analyze_induction_variables(&func, &loops);

        assert!(dom.dominates(1, 2));
        assert_eq!(loops.len(), 1);
        assert_eq!(loops[0].header, 1);
        assert_eq!(loops[0].preheader, Some(0));
        assert!(loops[0].body.contains(&1));
        assert!(loops[0].body.contains(&2));
        assert_eq!(loops[0].latches, vec![2]);
        assert_eq!(induction.len(), 1);
        assert_eq!(induction[0].local, 1);
        assert!(induction[0].update_value_locals.is_empty());
    }

    #[test]
    fn scalar_eligibility_rejects_pointer_locals() {
        let mut func = simple_loop_function();
        func.locals.push(MirLocal {
            id: 3,
            name: "vec".to_string(),
            ty: TyKind::Vector,
        });

        let eligibility = analyze_scalar_eligibility(&func);
        assert!(!eligibility.function_eligible);
        assert_eq!(
            eligibility.excluded_reason,
            Some("non-scalar locals present")
        );
    }

    #[test]
    fn dominance_frontier_marks_merge_blocks() {
        let func = MirFunction {
            name: "merge".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Int64,
            },
            locals: vec![MirLocal {
                id: 0,
                name: "flag".to_string(),
                ty: TyKind::Bool,
            }],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(0),
                        then_block: 1,
                        else_block: 2,
                    }),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Goto(3)),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Goto(3)),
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

        let cfg = analyze_control_flow(&func);
        let dom = DominatorTree::compute(&func, &cfg);
        let frontiers = compute_dominance_frontiers(&func, &cfg, &dom);

        assert!(frontiers[1].contains(&3));
        assert!(frontiers[2].contains(&3));
    }

    #[test]
    fn induction_analysis_traces_update_copy_chains() {
        let func = MirFunction {
            name: "loop_copy_chain".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "i".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 1,
                    name: "cond".to_string(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 2,
                    name: "next".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "copy".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(0, MirRValue::Use(MirOperand::ConstInt(0)))],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(
                        1,
                        MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(0),
                            MirOperand::ConstInt(8),
                            TyKind::Bool,
                        ),
                    )],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(1),
                        then_block: 2,
                        else_block: 3,
                    }),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![
                        MirStmt::Assign(
                            2,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(0),
                                MirOperand::ConstInt(1),
                                TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(2))),
                        MirStmt::Assign(0, MirRValue::Use(MirOperand::Local(3))),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(0))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let cfg = analyze_control_flow(&func);
        let dom = DominatorTree::compute(&func, &cfg);
        let loops = analyze_loops(&func, &cfg, &dom);
        let induction = analyze_induction_variables(&func, &loops);

        assert_eq!(induction.len(), 1);
        assert_eq!(induction[0].local, 0);
        assert_eq!(induction[0].update_value_locals, vec![3, 2]);
    }
}
