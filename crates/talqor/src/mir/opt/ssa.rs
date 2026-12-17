use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::ast::{BinaryOp, UnaryOp};
use crate::hir::TyKind;
use crate::mir::{
    BlockId, LocalId, MirBlock, MirFuncSig, MirFunction, MirLocal, MirOperand, MirRValue, MirStmt,
    MirTerminator,
};

use super::analysis::{
    analyze_control_flow, analyze_scalar_eligibility, compute_dominance_frontiers, ControlFlowInfo,
    DominatorTree,
};
use super::effect::{classify_runtime_call, try_fold_pure_runtime_call, RuntimeEffect};
use super::liveness::analyze_function_liveness;

pub type ScalarSsaValueId = u32;

#[derive(Debug, Clone)]
pub struct ScalarSsaFunction {
    pub name: String,
    pub sig: MirFuncSig,
    pub blocks: Vec<ScalarSsaBlock>,
    pub values: Vec<ScalarSsaValue>,
    pub original_locals: Vec<MirLocal>,
    pub is_closure_body: bool,
    pub is_async_resume: bool,
}

#[derive(Debug, Clone)]
pub struct ScalarSsaBlock {
    pub id: BlockId,
    pub phis: Vec<ScalarSsaValueId>,
    pub statements: Vec<ScalarSsaValueId>,
    pub terminator: ScalarSsaTerminator,
}

#[derive(Debug, Clone)]
pub struct ScalarSsaValue {
    pub id: ScalarSsaValueId,
    pub source_local: LocalId,
    pub ty: TyKind,
    pub kind: ScalarSsaValueKind,
}

#[derive(Debug, Clone)]
pub enum ScalarSsaValueKind {
    Param,
    Phi {
        block: BlockId,
        incomings: Vec<(BlockId, ScalarSsaValueId)>,
    },
    Assign(ScalarSsaRValue),
}

#[derive(Debug, Clone, PartialEq)]
pub enum ScalarSsaOperand {
    Value(ScalarSsaValueId),
    ConstInt(i64),
    ConstFloat(f64),
    ConstBool(bool),
}

#[derive(Debug, Clone, PartialEq)]
pub enum ScalarSsaRValue {
    Use(ScalarSsaOperand),
    BinaryOp(BinaryOp, ScalarSsaOperand, ScalarSsaOperand, TyKind),
    UnaryOp(UnaryOp, ScalarSsaOperand, TyKind),
    Call {
        func: String,
        args: Vec<ScalarSsaOperand>,
        ret_ty: TyKind,
    },
    RuntimeCall {
        func: String,
        args: Vec<ScalarSsaOperand>,
        arg_types: Vec<TyKind>,
        ret_ty: TyKind,
    },
    FuncAddr(String),
    ClosureCall {
        closure: ScalarSsaOperand,
        args: Vec<ScalarSsaOperand>,
        arg_types: Vec<TyKind>,
        ret_ty: TyKind,
    },
    PrintInt(ScalarSsaOperand),
    PrintFloat(ScalarSsaOperand),
    PrintBool(ScalarSsaOperand),
    PrintStr(ScalarSsaOperand),
    StrFromInt(ScalarSsaOperand),
    StrFromFloat(ScalarSsaOperand),
    StrConcat(ScalarSsaOperand, ScalarSsaOperand),
    StringLit(String),
    ImmortalStringLit(String),
    StringBuilderAppendLiteral {
        builder: ScalarSsaOperand,
        text: String,
    },
    PowInt(ScalarSsaOperand, ScalarSsaOperand),
    PowFloat(ScalarSsaOperand, ScalarSsaOperand),
}

#[derive(Debug, Clone, PartialEq)]
pub enum ScalarSsaTerminator {
    Return(ScalarSsaOperand),
    ReturnVoid,
    Goto(BlockId),
    Branch {
        cond: ScalarSsaOperand,
        then_block: BlockId,
        else_block: BlockId,
    },
}

impl ScalarSsaFunction {
    pub fn build(func: &MirFunction) -> Result<Self, String> {
        let eligibility = analyze_scalar_eligibility(func);
        if !eligibility.function_eligible {
            return Err(format!(
                "SSA build '{}' rejected: {}",
                func.name,
                eligibility.excluded_reason.unwrap_or("ineligible")
            ));
        }

        let cfg = analyze_control_flow(func);
        let dominators = DominatorTree::compute(func, &cfg);
        let frontiers = compute_dominance_frontiers(func, &cfg, &dominators);
        let liveness = analyze_function_liveness(func);
        let phi_locals = insert_phi_nodes(func, &cfg, &frontiers, &liveness.live_in);

        let mut builder = ScalarSsaBuilder::new(func, cfg, dominators, phi_locals);
        builder.build()
    }

    pub fn verify(&self) -> Result<(), String> {
        let (cfg, dominators) = self.cfg_and_dominators();
        let def_sites = self.definition_sites()?;
        let mut seen = HashSet::new();

        for block in &self.blocks {
            if block.id as usize >= self.blocks.len() {
                return Err(format!(
                    "SSA verify '{}': block b{} out of bounds",
                    self.name, block.id
                ));
            }

            for phi in &block.phis {
                if !seen.insert(*phi) {
                    return Err(format!(
                        "SSA verify '{}': value v{} appears multiple times in block lists",
                        self.name, phi
                    ));
                }
                let value = self
                    .values
                    .get(*phi as usize)
                    .ok_or_else(|| format!("SSA verify '{}': missing phi v{}", self.name, phi))?;
                let ScalarSsaValueKind::Phi {
                    block: phi_block,
                    incomings,
                } = &value.kind
                else {
                    return Err(format!(
                        "SSA verify '{}': block b{} phi list references non-phi v{}",
                        self.name, block.id, phi
                    ));
                };

                if *phi_block != block.id {
                    return Err(format!(
                        "SSA verify '{}': phi v{} attached to wrong block",
                        self.name, phi
                    ));
                }

                let expected_preds = cfg
                    .predecessors(block.id)
                    .iter()
                    .copied()
                    .collect::<BTreeSet<_>>();
                let actual_preds = incomings
                    .iter()
                    .map(|(pred, _)| *pred)
                    .collect::<BTreeSet<_>>();
                if expected_preds != actual_preds {
                    return Err(format!(
                        "SSA verify '{}': phi v{} predecessor mismatch",
                        self.name, phi
                    ));
                }

                for (pred, incoming) in incomings {
                    self.ensure_value_edge_dominates(*incoming, *pred, &dominators)?;
                }
            }

            for (stmt_idx, stmt) in block.statements.iter().enumerate() {
                if !seen.insert(*stmt) {
                    return Err(format!(
                        "SSA verify '{}': value v{} appears multiple times in block lists",
                        self.name, stmt
                    ));
                }
                let value = self.values.get(*stmt as usize).ok_or_else(|| {
                    format!(
                        "SSA verify '{}': missing statement value v{}",
                        self.name, stmt
                    )
                })?;
                let ScalarSsaValueKind::Assign(rvalue) = &value.kind else {
                    return Err(format!(
                        "SSA verify '{}': block b{} statement list references non-assign v{}",
                        self.name, block.id, stmt
                    ));
                };

                for operand in rvalue_operands(rvalue) {
                    self.ensure_value_dominates_use(
                        operand,
                        block.id,
                        stmt_idx,
                        &def_sites,
                        &dominators,
                    )?;
                }
            }

            for operand in terminator_operands(&block.terminator) {
                self.ensure_value_dominates_terminator(
                    operand,
                    block.id,
                    block.statements.len(),
                    &def_sites,
                    &dominators,
                )?;
            }
        }

        Ok(())
    }

    pub fn to_mir(&self) -> Result<MirFunction, String> {
        let param_count = self.sig.params.len();
        let mut locals = self
            .original_locals
            .iter()
            .take(param_count)
            .cloned()
            .collect::<Vec<_>>();
        let mut value_locals = vec![0u32; self.values.len()];

        for value in &self.values {
            if matches!(value.kind, ScalarSsaValueKind::Param) {
                value_locals[value.id as usize] = value.source_local;
                continue;
            }

            let source = self
                .original_locals
                .get(value.source_local as usize)
                .ok_or_else(|| {
                    format!(
                        "de-SSA '{}': source local {} missing for v{}",
                        self.name, value.source_local, value.id
                    )
                })?;
            let local_id = locals.len() as LocalId;
            locals.push(MirLocal {
                id: local_id,
                name: format!("{}#ssa{}", source.name, value.id),
                ty: value.ty.clone(),
            });
            value_locals[value.id as usize] = local_id;
        }

        let mut blocks = self
            .blocks
            .iter()
            .map(|block| {
                let mut stmts = Vec::with_capacity(block.statements.len());
                for value_id in &block.statements {
                    stmts.push(self.assign_value_to_mir(*value_id, &value_locals)?);
                }
                Ok(MirBlock {
                    id: block.id,
                    stmts,
                    terminator: Some(self.terminator_to_mir(&block.terminator, &value_locals)),
                })
            })
            .collect::<Result<Vec<_>, String>>()?;

        let predecessors = ssa_predecessors(&self.blocks);
        let mut next_block = blocks.len() as BlockId;

        for block in &self.blocks {
            if block.phis.is_empty() {
                continue;
            }

            for pred in predecessors[block.id as usize].clone() {
                let mut copies = Vec::new();
                for phi in &block.phis {
                    copies.push(self.phi_copy_for_pred(*phi, pred, &value_locals)?);
                }
                let copies = lower_parallel_phi_copies(&mut locals, copies);

                if copies.is_empty() {
                    continue;
                }

                let successor_count = mir_successor_count(
                    blocks[pred as usize]
                        .terminator
                        .as_ref()
                        .expect("terminator always present"),
                );

                if successor_count > 1 {
                    let split = next_block;
                    next_block += 1;
                    rewrite_edge_target(
                        blocks[pred as usize]
                            .terminator
                            .as_mut()
                            .expect("terminator always present"),
                        block.id,
                        split,
                    )?;
                    blocks.push(MirBlock {
                        id: split,
                        stmts: copies,
                        terminator: Some(MirTerminator::Goto(block.id)),
                    });
                } else {
                    blocks[pred as usize].stmts.extend(copies);
                }
            }
        }

        Ok(MirFunction {
            name: self.name.clone(),
            sig: self.sig.clone(),
            locals,
            blocks,
            is_closure_body: self.is_closure_body,
            is_async_resume: self.is_async_resume,
            moved_locals: HashSet::new(),
        })
    }

    pub fn run_sccp(&mut self) -> bool {
        if self.blocks.is_empty() {
            return false;
        }

        let mut executable = vec![false; self.blocks.len()];
        let mut lattice = vec![SccpLattice::Unknown; self.values.len()];
        executable[0] = true;

        for value in &self.values {
            if matches!(value.kind, ScalarSsaValueKind::Param) {
                lattice[value.id as usize] = SccpLattice::Overdefined;
            }
        }

        loop {
            let mut changed = false;

            for block in &self.blocks {
                if !executable[block.id as usize] {
                    continue;
                }

                for phi in &block.phis {
                    let next = self.evaluate_phi(*phi, &executable, &lattice);
                    changed |= merge_lattice(&mut lattice[*phi as usize], next);
                }

                for value_id in &block.statements {
                    let next = self.evaluate_value(*value_id, &lattice);
                    changed |= merge_lattice(&mut lattice[*value_id as usize], next);
                }

                changed |=
                    self.mark_executable_successors(&block.terminator, &lattice, &mut executable);
            }

            if !changed {
                break;
            }
        }

        self.rewrite_with_constants(&lattice)
    }

    pub fn run_gvn_cse(&mut self) -> bool {
        if self.blocks.is_empty() {
            return false;
        }

        let (_, dominators) = self.cfg_and_dominators();
        let initial = ScalarSsaGvnState::new(self.values.len());
        let mut changed = false;
        self.walk_dom_tree_for_gvn(0, &dominators, &initial, &mut changed);
        changed
    }

    fn cfg_and_dominators(&self) -> (ControlFlowInfo, DominatorTree) {
        let stub = self.to_cfg_stub();
        let cfg = analyze_control_flow(&stub);
        let dominators = DominatorTree::compute(&stub, &cfg);
        (cfg, dominators)
    }

    fn to_cfg_stub(&self) -> MirFunction {
        MirFunction {
            name: self.name.clone(),
            sig: self.sig.clone(),
            locals: self.original_locals.clone(),
            blocks: self
                .blocks
                .iter()
                .map(|block| MirBlock {
                    id: block.id,
                    stmts: Vec::new(),
                    terminator: Some(ssa_terminator_to_stub(&block.terminator)),
                })
                .collect(),
            is_closure_body: self.is_closure_body,
            is_async_resume: self.is_async_resume,
            moved_locals: HashSet::new(),
        }
    }

    fn definition_sites(&self) -> Result<HashMap<ScalarSsaValueId, DefSite>, String> {
        let mut sites = HashMap::new();

        for value in &self.values {
            if matches!(value.kind, ScalarSsaValueKind::Param) {
                sites.insert(value.id, DefSite::Param);
            }
        }

        for block in &self.blocks {
            for phi in &block.phis {
                sites.insert(*phi, DefSite::Phi);
            }
            for (stmt_idx, value) in block.statements.iter().enumerate() {
                sites.insert(
                    *value,
                    DefSite::Stmt {
                        block: block.id,
                        stmt_idx,
                    },
                );
            }
        }

        if sites.len() != self.values.len() {
            return Err(format!(
                "SSA verify '{}': definition count mismatch ({} vs {})",
                self.name,
                sites.len(),
                self.values.len()
            ));
        }

        Ok(sites)
    }

    fn ensure_value_dominates_use(
        &self,
        operand: &ScalarSsaOperand,
        block: BlockId,
        stmt_idx: usize,
        def_sites: &HashMap<ScalarSsaValueId, DefSite>,
        dominators: &DominatorTree,
    ) -> Result<(), String> {
        let ScalarSsaOperand::Value(value) = operand else {
            return Ok(());
        };
        let site = def_sites.get(value).ok_or_else(|| {
            format!(
                "SSA verify '{}': use references missing v{}",
                self.name, value
            )
        })?;
        match site {
            DefSite::Param | DefSite::Phi => {
                self.ensure_block_dominates_value(*value, block, dominators)
            }
            DefSite::Stmt {
                block: def_block,
                stmt_idx: def_idx,
            } if *def_block == block => {
                if *def_idx >= stmt_idx {
                    return Err(format!(
                        "SSA verify '{}': v{} used before definition in b{}",
                        self.name, value, block
                    ));
                }
                Ok(())
            }
            DefSite::Stmt { .. } => self.ensure_block_dominates_value(*value, block, dominators),
        }
    }

    fn ensure_value_dominates_terminator(
        &self,
        operand: &ScalarSsaOperand,
        block: BlockId,
        stmt_count: usize,
        def_sites: &HashMap<ScalarSsaValueId, DefSite>,
        dominators: &DominatorTree,
    ) -> Result<(), String> {
        self.ensure_value_dominates_use(operand, block, stmt_count, def_sites, dominators)
    }

    fn ensure_value_edge_dominates(
        &self,
        value: ScalarSsaValueId,
        predecessor: BlockId,
        dominators: &DominatorTree,
    ) -> Result<(), String> {
        self.ensure_block_dominates_value(value, predecessor, dominators)
    }

    fn ensure_block_dominates_value(
        &self,
        value: ScalarSsaValueId,
        block: BlockId,
        dominators: &DominatorTree,
    ) -> Result<(), String> {
        let value_block = self.value_block(value)?;
        if dominators.dominates(value_block, block) {
            Ok(())
        } else {
            Err(format!(
                "SSA verify '{}': v{} from b{} does not dominate b{}",
                self.name, value, value_block, block
            ))
        }
    }

    fn value_block(&self, value: ScalarSsaValueId) -> Result<BlockId, String> {
        let data = self
            .values
            .get(value as usize)
            .ok_or_else(|| format!("SSA verify '{}': missing value v{}", self.name, value))?;
        match data.kind {
            ScalarSsaValueKind::Param => Ok(0),
            ScalarSsaValueKind::Phi { block, .. } => Ok(block),
            ScalarSsaValueKind::Assign(_) => self
                .blocks
                .iter()
                .find(|block| block.statements.contains(&value))
                .map(|block| block.id)
                .ok_or_else(|| {
                    format!(
                        "SSA verify '{}': statement value v{} is not attached to a block",
                        self.name, value
                    )
                }),
        }
    }

    fn assign_value_to_mir(
        &self,
        value_id: ScalarSsaValueId,
        value_locals: &[LocalId],
    ) -> Result<MirStmt, String> {
        let value = self.values.get(value_id as usize).ok_or_else(|| {
            format!(
                "de-SSA '{}': missing assignment value v{}",
                self.name, value_id
            )
        })?;
        let ScalarSsaValueKind::Assign(rvalue) = &value.kind else {
            return Err(format!(
                "de-SSA '{}': expected assign value, found v{}",
                self.name, value_id
            ));
        };
        Ok(MirStmt::Assign(
            value_locals[value_id as usize],
            self.rvalue_to_mir(rvalue, value_locals),
        ))
    }

    fn phi_copy_for_pred(
        &self,
        phi_id: ScalarSsaValueId,
        pred: BlockId,
        value_locals: &[LocalId],
    ) -> Result<ParallelCopy, String> {
        let value = self
            .values
            .get(phi_id as usize)
            .ok_or_else(|| format!("de-SSA '{}': missing phi value v{}", self.name, phi_id))?;
        let ScalarSsaValueKind::Phi { incomings, .. } = &value.kind else {
            return Err(format!(
                "de-SSA '{}': expected phi value, found v{}",
                self.name, phi_id
            ));
        };
        let incoming = incomings
            .iter()
            .find(|(block, _)| *block == pred)
            .ok_or_else(|| {
                format!(
                    "de-SSA '{}': phi v{} has no incoming from b{}",
                    self.name, phi_id, pred
                )
            })?;
        Ok(ParallelCopy {
            dst: value_locals[phi_id as usize],
            src: MirOperand::Local(value_locals[incoming.1 as usize]),
            ty: value.ty.clone(),
        })
    }

    fn rvalue_to_mir(&self, rvalue: &ScalarSsaRValue, value_locals: &[LocalId]) -> MirRValue {
        match rvalue {
            ScalarSsaRValue::Use(operand) => {
                MirRValue::Use(ssa_operand_to_mir(operand, value_locals))
            }
            ScalarSsaRValue::BinaryOp(op, left, right, ty) => MirRValue::BinaryOp(
                *op,
                ssa_operand_to_mir(left, value_locals),
                ssa_operand_to_mir(right, value_locals),
                ty.clone(),
            ),
            ScalarSsaRValue::UnaryOp(op, operand, ty) => {
                MirRValue::UnaryOp(*op, ssa_operand_to_mir(operand, value_locals), ty.clone())
            }
            ScalarSsaRValue::Call { func, args, ret_ty } => MirRValue::Call {
                func: func.clone(),
                args: args
                    .iter()
                    .map(|operand| ssa_operand_to_mir(operand, value_locals))
                    .collect(),
                ret_ty: ret_ty.clone(),
            },
            ScalarSsaRValue::RuntimeCall {
                func,
                args,
                arg_types,
                ret_ty,
            } => MirRValue::RuntimeCall {
                func: func.clone(),
                args: args
                    .iter()
                    .map(|operand| ssa_operand_to_mir(operand, value_locals))
                    .collect(),
                arg_types: arg_types.clone(),
                ret_ty: ret_ty.clone(),
            },
            ScalarSsaRValue::FuncAddr(name) => MirRValue::FuncAddr(name.clone()),
            ScalarSsaRValue::ClosureCall {
                closure,
                args,
                arg_types,
                ret_ty,
            } => MirRValue::ClosureCall {
                closure: ssa_operand_to_mir(closure, value_locals),
                args: args
                    .iter()
                    .map(|operand| ssa_operand_to_mir(operand, value_locals))
                    .collect(),
                arg_types: arg_types.clone(),
                ret_ty: ret_ty.clone(),
            },
            ScalarSsaRValue::PrintInt(operand) => {
                MirRValue::PrintInt(ssa_operand_to_mir(operand, value_locals))
            }
            ScalarSsaRValue::PrintFloat(operand) => {
                MirRValue::PrintFloat(ssa_operand_to_mir(operand, value_locals))
            }
            ScalarSsaRValue::PrintBool(operand) => {
                MirRValue::PrintBool(ssa_operand_to_mir(operand, value_locals))
            }
            ScalarSsaRValue::PrintStr(operand) => {
                MirRValue::PrintStr(ssa_operand_to_mir(operand, value_locals))
            }
            ScalarSsaRValue::StrFromInt(operand) => {
                MirRValue::StrFromInt(ssa_operand_to_mir(operand, value_locals))
            }
            ScalarSsaRValue::StrFromFloat(operand) => {
                MirRValue::StrFromFloat(ssa_operand_to_mir(operand, value_locals))
            }
            ScalarSsaRValue::StrConcat(left, right) => MirRValue::StrConcat(
                ssa_operand_to_mir(left, value_locals),
                ssa_operand_to_mir(right, value_locals),
            ),
            ScalarSsaRValue::StringLit(text) => MirRValue::StringLit(text.clone()),
            ScalarSsaRValue::ImmortalStringLit(text) => MirRValue::ImmortalStringLit(text.clone()),
            ScalarSsaRValue::StringBuilderAppendLiteral { builder, text } => {
                MirRValue::StringBuilderAppendLiteral {
                    builder: ssa_operand_to_mir(builder, value_locals),
                    text: text.clone(),
                }
            }
            ScalarSsaRValue::PowInt(left, right) => MirRValue::PowInt(
                ssa_operand_to_mir(left, value_locals),
                ssa_operand_to_mir(right, value_locals),
            ),
            ScalarSsaRValue::PowFloat(left, right) => MirRValue::PowFloat(
                ssa_operand_to_mir(left, value_locals),
                ssa_operand_to_mir(right, value_locals),
            ),
        }
    }

    fn terminator_to_mir(
        &self,
        term: &ScalarSsaTerminator,
        value_locals: &[LocalId],
    ) -> MirTerminator {
        match term {
            ScalarSsaTerminator::Return(operand) => {
                MirTerminator::Return(ssa_operand_to_mir(operand, value_locals))
            }
            ScalarSsaTerminator::ReturnVoid => MirTerminator::ReturnVoid,
            ScalarSsaTerminator::Goto(target) => MirTerminator::Goto(*target),
            ScalarSsaTerminator::Branch {
                cond,
                then_block,
                else_block,
            } => MirTerminator::Branch {
                cond: ssa_operand_to_mir(cond, value_locals),
                then_block: *then_block,
                else_block: *else_block,
            },
        }
    }

    fn evaluate_phi(
        &self,
        phi_id: ScalarSsaValueId,
        executable: &[bool],
        lattice: &[SccpLattice],
    ) -> SccpLattice {
        let Some(value) = self.values.get(phi_id as usize) else {
            return SccpLattice::Unknown;
        };
        let ScalarSsaValueKind::Phi { incomings, .. } = &value.kind else {
            return SccpLattice::Unknown;
        };

        let mut result = SccpLattice::Unknown;
        for (pred, incoming) in incomings {
            if !executable[*pred as usize] {
                continue;
            }
            merge_lattice(&mut result, lattice[*incoming as usize]);
            if matches!(result, SccpLattice::Overdefined) {
                break;
            }
        }

        result
    }

    fn evaluate_value(&self, value_id: ScalarSsaValueId, lattice: &[SccpLattice]) -> SccpLattice {
        let Some(value) = self.values.get(value_id as usize) else {
            return SccpLattice::Unknown;
        };

        match &value.kind {
            ScalarSsaValueKind::Param => SccpLattice::Overdefined,
            ScalarSsaValueKind::Phi { .. } => lattice[value_id as usize],
            ScalarSsaValueKind::Assign(rvalue) => evaluate_rvalue_lattice(rvalue, lattice),
        }
    }

    fn mark_executable_successors(
        &self,
        term: &ScalarSsaTerminator,
        lattice: &[SccpLattice],
        executable: &mut [bool],
    ) -> bool {
        let mut changed = false;

        match term {
            ScalarSsaTerminator::Goto(target) => {
                changed |= mark_block_executable(*target, executable);
            }
            ScalarSsaTerminator::Branch {
                cond,
                then_block,
                else_block,
            } => match operand_lattice(cond, lattice) {
                SccpLattice::Constant(value) => match scalar_const_truthy(value) {
                    Some(take_then) => {
                        let target = if take_then { *then_block } else { *else_block };
                        changed |= mark_block_executable(target, executable);
                    }
                    None => {
                        changed |= mark_block_executable(*then_block, executable);
                        changed |= mark_block_executable(*else_block, executable);
                    }
                },
                SccpLattice::Overdefined => {
                    changed |= mark_block_executable(*then_block, executable);
                    changed |= mark_block_executable(*else_block, executable);
                }
                SccpLattice::Unknown => {}
            },
            ScalarSsaTerminator::Return(_) | ScalarSsaTerminator::ReturnVoid => {}
        }

        changed
    }

    fn rewrite_with_constants(&mut self, lattice: &[SccpLattice]) -> bool {
        let mut changed = false;

        for block_idx in 0..self.blocks.len() {
            let statement_ids = self.blocks[block_idx].statements.clone();
            for value_id in statement_ids {
                let replacement = lattice[value_id as usize].constant_operand();
                let Some(value) = self.values.get_mut(value_id as usize) else {
                    continue;
                };
                let ScalarSsaValueKind::Assign(rvalue) = &mut value.kind else {
                    continue;
                };

                if let Some(constant) = replacement {
                    let folded = ScalarSsaRValue::Use(constant);
                    if !ssa_rvalue_bits_eq(rvalue, &folded) {
                        *rvalue = folded;
                        changed = true;
                    }
                    continue;
                }

                let rewritten = rewrite_rvalue_with_constants(rvalue, lattice);
                if !ssa_rvalue_bits_eq(rvalue, &rewritten) {
                    *rvalue = rewritten;
                    changed = true;
                }
            }

            let rewritten_term =
                rewrite_terminator_with_constants(&self.blocks[block_idx].terminator, lattice);
            if !ssa_terminator_bits_eq(&self.blocks[block_idx].terminator, &rewritten_term) {
                self.blocks[block_idx].terminator = rewritten_term;
                changed = true;
            }
        }

        changed
    }

    fn walk_dom_tree_for_gvn(
        &mut self,
        block_id: BlockId,
        dominators: &DominatorTree,
        incoming: &ScalarSsaGvnState,
        changed: &mut bool,
    ) {
        let mut state = incoming.clone();
        let statement_ids = self.blocks[block_id as usize].statements.clone();

        for value_id in statement_ids {
            let Some(value) = self.values.get_mut(value_id as usize) else {
                continue;
            };
            let ScalarSsaValueKind::Assign(rvalue) = &mut value.kind else {
                continue;
            };

            let rewritten = rewrite_rvalue_with_gvn_leaders(rvalue, &state);
            if !ssa_rvalue_bits_eq(rvalue, &rewritten) {
                *rvalue = rewritten;
                *changed = true;
            }

            if let Some(key) = scalar_ssa_expr_key(rvalue, &state) {
                if let Some(leader) = state.available.get(&key).copied() {
                    let leader = state.canonical_value(leader);
                    let folded = ScalarSsaRValue::Use(ScalarSsaOperand::Value(leader));
                    if !ssa_rvalue_bits_eq(rvalue, &folded) {
                        *rvalue = folded;
                        *changed = true;
                    }
                    state.set_leader(value_id, leader);
                    continue;
                }
            }

            match rvalue {
                ScalarSsaRValue::Use(ScalarSsaOperand::Value(other)) => {
                    state.set_leader(value_id, *other);
                }
                _ => state.set_leader(value_id, value_id),
            }

            if let Some(key) = scalar_ssa_expr_key(rvalue, &state) {
                state.available.insert(key, state.canonical_value(value_id));
            }
        }

        let rewritten_term =
            rewrite_terminator_with_gvn_leaders(&self.blocks[block_id as usize].terminator, &state);
        if !ssa_terminator_bits_eq(&self.blocks[block_id as usize].terminator, &rewritten_term) {
            self.blocks[block_id as usize].terminator = rewritten_term;
            *changed = true;
        }

        for child in &dominators.children[block_id as usize] {
            self.walk_dom_tree_for_gvn(*child, dominators, &state, changed);
        }
    }
}

#[derive(Debug, Clone, Copy)]
enum DefSite {
    Param,
    Phi,
    Stmt { block: BlockId, stmt_idx: usize },
}

#[derive(Debug, Clone, Copy)]
enum ScalarConst {
    Int(i64),
    Float(f64),
    Bool(bool),
}

impl PartialEq for ScalarConst {
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (Self::Int(a), Self::Int(b)) => a == b,
            // Compare IEEE-754 bit patterns so `-0.0` and `+0.0` stay distinct
            // and identical `NaN` payloads converge without spurious churn (ADR 0014 §4.1.5).
            (Self::Float(a), Self::Float(b)) => a.to_bits() == b.to_bits(),
            (Self::Bool(a), Self::Bool(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for ScalarConst {}

impl ScalarConst {
    fn to_operand(self) -> ScalarSsaOperand {
        match self {
            Self::Int(value) => ScalarSsaOperand::ConstInt(value),
            Self::Float(value) => ScalarSsaOperand::ConstFloat(value),
            Self::Bool(value) => ScalarSsaOperand::ConstBool(value),
        }
    }

    fn to_mir_operand(self) -> MirOperand {
        match self {
            Self::Int(value) => MirOperand::ConstInt(value),
            Self::Float(value) => MirOperand::ConstFloat(value),
            Self::Bool(value) => MirOperand::ConstBool(value),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SccpLattice {
    Unknown,
    Constant(ScalarConst),
    Overdefined,
}

impl SccpLattice {
    fn constant_operand(self) -> Option<ScalarSsaOperand> {
        match self {
            Self::Constant(value) => Some(value.to_operand()),
            Self::Unknown | Self::Overdefined => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum CanonicalSsaOperand {
    Value(ScalarSsaValueId),
    ConstInt(i64),
    ConstFloat(u64),
    ConstBool(bool),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum ScalarSsaExprKey {
    Use(CanonicalSsaOperand),
    Binary {
        op: BinaryOp,
        left: CanonicalSsaOperand,
        right: CanonicalSsaOperand,
        ty: TyKind,
    },
    Unary {
        op: UnaryOp,
        operand: CanonicalSsaOperand,
        ty: TyKind,
    },
    RuntimeCall {
        func: String,
        args: Vec<CanonicalSsaOperand>,
        ret_ty: TyKind,
    },
    PowInt(CanonicalSsaOperand, CanonicalSsaOperand),
    PowFloat(CanonicalSsaOperand, CanonicalSsaOperand),
}

#[derive(Debug, Clone)]
struct ScalarSsaGvnState {
    leaders: Vec<ScalarSsaValueId>,
    available: HashMap<ScalarSsaExprKey, ScalarSsaValueId>,
}

impl ScalarSsaGvnState {
    fn new(value_count: usize) -> Self {
        Self {
            leaders: (0..value_count as ScalarSsaValueId).collect(),
            available: HashMap::new(),
        }
    }

    fn canonical_value(&self, value: ScalarSsaValueId) -> ScalarSsaValueId {
        let mut current = value;
        while self.leaders[current as usize] != current {
            current = self.leaders[current as usize];
        }
        current
    }

    fn set_leader(&mut self, value: ScalarSsaValueId, leader: ScalarSsaValueId) {
        self.leaders[value as usize] = self.canonical_value(leader);
    }

    fn canonical_operand(&self, operand: &ScalarSsaOperand) -> CanonicalSsaOperand {
        match operand {
            ScalarSsaOperand::Value(value) => {
                CanonicalSsaOperand::Value(self.canonical_value(*value))
            }
            ScalarSsaOperand::ConstInt(value) => CanonicalSsaOperand::ConstInt(*value),
            ScalarSsaOperand::ConstFloat(value) => CanonicalSsaOperand::ConstFloat(value.to_bits()),
            ScalarSsaOperand::ConstBool(value) => CanonicalSsaOperand::ConstBool(*value),
        }
    }
}

struct ScalarSsaBuilder<'a> {
    func: &'a MirFunction,
    cfg: ControlFlowInfo,
    dominators: DominatorTree,
    phi_locals: Vec<BTreeSet<LocalId>>,
    blocks: Vec<ScalarSsaBlock>,
    values: Vec<ScalarSsaValue>,
    value_stack: HashMap<LocalId, Vec<ScalarSsaValueId>>,
    phi_values: HashMap<(BlockId, LocalId), ScalarSsaValueId>,
}

impl<'a> ScalarSsaBuilder<'a> {
    fn new(
        func: &'a MirFunction,
        cfg: ControlFlowInfo,
        dominators: DominatorTree,
        phi_locals: Vec<BTreeSet<LocalId>>,
    ) -> Self {
        Self {
            func,
            cfg,
            dominators,
            phi_locals,
            blocks: func
                .blocks
                .iter()
                .map(|block| ScalarSsaBlock {
                    id: block.id,
                    phis: Vec::new(),
                    statements: Vec::new(),
                    terminator: ScalarSsaTerminator::ReturnVoid,
                })
                .collect(),
            values: Vec::new(),
            value_stack: HashMap::new(),
            phi_values: HashMap::new(),
        }
    }

    fn build(&mut self) -> Result<ScalarSsaFunction, String> {
        for param in 0..self.func.sig.params.len() as LocalId {
            let ty = self.func.locals[param as usize].ty.clone();
            let value = self.new_value(param, ty, ScalarSsaValueKind::Param);
            self.value_stack.entry(param).or_default().push(value);
        }

        for block_id in 0..self.blocks.len() as BlockId {
            let phi_locals = self.phi_locals[block_id as usize]
                .iter()
                .copied()
                .collect::<Vec<_>>();
            for local in phi_locals {
                let ty = self.func.locals[local as usize].ty.clone();
                let phi = self.new_value(
                    local,
                    ty,
                    ScalarSsaValueKind::Phi {
                        block: block_id,
                        incomings: Vec::new(),
                    },
                );
                self.phi_values.insert((block_id, local), phi);
                self.blocks[block_id as usize].phis.push(phi);
            }
        }

        self.rename_block(0)?;

        Ok(ScalarSsaFunction {
            name: self.func.name.clone(),
            sig: self.func.sig.clone(),
            blocks: self.blocks.clone(),
            values: self.values.clone(),
            original_locals: self.func.locals.clone(),
            is_closure_body: self.func.is_closure_body,
            is_async_resume: self.func.is_async_resume,
        })
    }

    fn rename_block(&mut self, block_id: BlockId) -> Result<(), String> {
        let mut pushed = Vec::<LocalId>::new();
        let phi_values = self.blocks[block_id as usize]
            .phis
            .iter()
            .copied()
            .collect::<Vec<_>>();

        for phi in phi_values {
            let local = self.values[phi as usize].source_local;
            self.value_stack.entry(local).or_default().push(phi);
            pushed.push(local);
        }

        for stmt in &self.func.blocks[block_id as usize].stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            let rewritten = self.rewrite_rvalue(rvalue)?;
            let ty = self.func.locals[*dst as usize].ty.clone();
            let value = self.new_value(*dst, ty, ScalarSsaValueKind::Assign(rewritten));
            self.blocks[block_id as usize].statements.push(value);
            self.value_stack.entry(*dst).or_default().push(value);
            pushed.push(*dst);
        }

        self.blocks[block_id as usize].terminator = self.rewrite_terminator(
            self.func.blocks[block_id as usize]
                .terminator
                .as_ref()
                .expect("verified MIR"),
        )?;

        let successors = self.cfg.successors(block_id).to_vec();
        for succ in successors {
            let phi_locals = self.phi_locals[succ as usize]
                .iter()
                .copied()
                .collect::<Vec<_>>();
            for local in phi_locals {
                let current = self.current_value(local)?;
                let phi = self.phi_values[&(succ, local)];
                let ScalarSsaValueKind::Phi { incomings, .. } = &mut self.values[phi as usize].kind
                else {
                    return Err(format!(
                        "SSA build '{}': expected phi for b{} local {}",
                        self.func.name, succ, local
                    ));
                };
                incomings.push((block_id, current));
            }
        }

        let children = self.dominators.children[block_id as usize].clone();
        for child in children {
            self.rename_block(child)?;
        }

        for local in pushed.into_iter().rev() {
            self.value_stack
                .get_mut(&local)
                .expect("local stack exists")
                .pop();
        }

        Ok(())
    }

    fn rewrite_rvalue(&self, rvalue: &MirRValue) -> Result<ScalarSsaRValue, String> {
        match rvalue {
            MirRValue::Use(operand) => Ok(ScalarSsaRValue::Use(self.rewrite_operand(operand)?)),
            MirRValue::BinaryOp(op, left, right, ty) => Ok(ScalarSsaRValue::BinaryOp(
                *op,
                self.rewrite_operand(left)?,
                self.rewrite_operand(right)?,
                ty.clone(),
            )),
            MirRValue::UnaryOp(op, operand, ty) => Ok(ScalarSsaRValue::UnaryOp(
                *op,
                self.rewrite_operand(operand)?,
                ty.clone(),
            )),
            MirRValue::Call { func, args, ret_ty } => Ok(ScalarSsaRValue::Call {
                func: func.clone(),
                args: self.rewrite_operands(args)?,
                ret_ty: ret_ty.clone(),
            }),
            MirRValue::RuntimeCall {
                func,
                args,
                arg_types,
                ret_ty,
            } => Ok(ScalarSsaRValue::RuntimeCall {
                func: func.clone(),
                args: self.rewrite_operands(args)?,
                arg_types: arg_types.clone(),
                ret_ty: ret_ty.clone(),
            }),
            MirRValue::FuncAddr(name) => Ok(ScalarSsaRValue::FuncAddr(name.clone())),
            MirRValue::ClosureCall {
                closure,
                args,
                arg_types,
                ret_ty,
            } => Ok(ScalarSsaRValue::ClosureCall {
                closure: self.rewrite_operand(closure)?,
                args: self.rewrite_operands(args)?,
                arg_types: arg_types.clone(),
                ret_ty: ret_ty.clone(),
            }),
            MirRValue::PrintInt(operand) => {
                Ok(ScalarSsaRValue::PrintInt(self.rewrite_operand(operand)?))
            }
            MirRValue::PrintFloat(operand) => {
                Ok(ScalarSsaRValue::PrintFloat(self.rewrite_operand(operand)?))
            }
            MirRValue::PrintBool(operand) => {
                Ok(ScalarSsaRValue::PrintBool(self.rewrite_operand(operand)?))
            }
            MirRValue::PrintStr(operand) => {
                Ok(ScalarSsaRValue::PrintStr(self.rewrite_operand(operand)?))
            }
            MirRValue::StrFromInt(operand) => {
                Ok(ScalarSsaRValue::StrFromInt(self.rewrite_operand(operand)?))
            }
            MirRValue::StrFromFloat(operand) => Ok(ScalarSsaRValue::StrFromFloat(
                self.rewrite_operand(operand)?,
            )),
            MirRValue::StrConcat(left, right) => Ok(ScalarSsaRValue::StrConcat(
                self.rewrite_operand(left)?,
                self.rewrite_operand(right)?,
            )),
            MirRValue::StringLit(text) => Ok(ScalarSsaRValue::StringLit(text.clone())),
            MirRValue::ImmortalStringLit(text) => {
                Ok(ScalarSsaRValue::ImmortalStringLit(text.clone()))
            }
            MirRValue::StringBuilderAppendLiteral { builder, text } => {
                Ok(ScalarSsaRValue::StringBuilderAppendLiteral {
                    builder: self.rewrite_operand(builder)?,
                    text: text.clone(),
                })
            }
            MirRValue::PowInt(left, right) => Ok(ScalarSsaRValue::PowInt(
                self.rewrite_operand(left)?,
                self.rewrite_operand(right)?,
            )),
            MirRValue::PowFloat(left, right) => Ok(ScalarSsaRValue::PowFloat(
                self.rewrite_operand(left)?,
                self.rewrite_operand(right)?,
            )),
        }
    }

    fn rewrite_terminator(&self, term: &MirTerminator) -> Result<ScalarSsaTerminator, String> {
        match term {
            MirTerminator::Return(operand) => {
                Ok(ScalarSsaTerminator::Return(self.rewrite_operand(operand)?))
            }
            MirTerminator::ReturnVoid => Ok(ScalarSsaTerminator::ReturnVoid),
            MirTerminator::Goto(target) => Ok(ScalarSsaTerminator::Goto(*target)),
            MirTerminator::Branch {
                cond,
                then_block,
                else_block,
            } => Ok(ScalarSsaTerminator::Branch {
                cond: self.rewrite_operand(cond)?,
                then_block: *then_block,
                else_block: *else_block,
            }),
        }
    }

    fn rewrite_operand(&self, operand: &MirOperand) -> Result<ScalarSsaOperand, String> {
        match operand {
            MirOperand::Local(local) => Ok(ScalarSsaOperand::Value(self.current_value(*local)?)),
            MirOperand::ConstInt(value) => Ok(ScalarSsaOperand::ConstInt(*value)),
            MirOperand::ConstFloat(value) => Ok(ScalarSsaOperand::ConstFloat(*value)),
            MirOperand::ConstBool(value) => Ok(ScalarSsaOperand::ConstBool(*value)),
        }
    }

    fn rewrite_operands(&self, operands: &[MirOperand]) -> Result<Vec<ScalarSsaOperand>, String> {
        operands
            .iter()
            .map(|operand| self.rewrite_operand(operand))
            .collect()
    }

    fn current_value(&self, local: LocalId) -> Result<ScalarSsaValueId, String> {
        self.value_stack
            .get(&local)
            .and_then(|values| values.last())
            .copied()
            .ok_or_else(|| {
                format!(
                    "SSA build '{}': local {} is used before definition",
                    self.func.name, local
                )
            })
    }

    fn new_value(
        &mut self,
        source_local: LocalId,
        ty: TyKind,
        kind: ScalarSsaValueKind,
    ) -> ScalarSsaValueId {
        let id = self.values.len() as ScalarSsaValueId;
        self.values.push(ScalarSsaValue {
            id,
            source_local,
            ty,
            kind,
        });
        id
    }
}

#[derive(Debug, Clone)]
struct ParallelCopy {
    dst: LocalId,
    src: MirOperand,
    ty: TyKind,
}

fn lower_parallel_phi_copies(
    locals: &mut Vec<MirLocal>,
    copies: Vec<ParallelCopy>,
) -> Vec<MirStmt> {
    let mut pending = copies
        .into_iter()
        .filter(|copy| !matches!(&copy.src, MirOperand::Local(src) if *src == copy.dst))
        .collect::<Vec<_>>();
    let mut lowered = Vec::new();

    while !pending.is_empty() {
        if let Some(idx) = pending.iter().position(|copy| match &copy.src {
            MirOperand::Local(src) => !pending.iter().any(|other| other.dst == *src),
            MirOperand::ConstInt(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => true,
        }) {
            let copy = pending.remove(idx);
            lowered.push(MirStmt::Assign(copy.dst, MirRValue::Use(copy.src)));
            continue;
        }

        let cycle = pending[0].clone();
        let MirOperand::Local(src_local) = cycle.src else {
            unreachable!("constant phi copies are emitted directly");
        };
        let temp_local = locals.len() as LocalId;
        locals.push(MirLocal {
            id: temp_local,
            name: format!("phi_tmp{}", temp_local),
            ty: cycle.ty,
        });
        lowered.push(MirStmt::Assign(
            temp_local,
            MirRValue::Use(MirOperand::Local(src_local)),
        ));
        for copy in &mut pending {
            if matches!(&copy.src, MirOperand::Local(src) if *src == src_local) {
                copy.src = MirOperand::Local(temp_local);
            }
        }
    }

    lowered
}

fn merge_lattice(slot: &mut SccpLattice, incoming: SccpLattice) -> bool {
    let merged = match (*slot, incoming) {
        (SccpLattice::Overdefined, _) | (_, SccpLattice::Overdefined) => SccpLattice::Overdefined,
        (SccpLattice::Unknown, value) => value,
        (SccpLattice::Constant(current), SccpLattice::Unknown) => SccpLattice::Constant(current),
        (SccpLattice::Constant(left), SccpLattice::Constant(right)) if left == right => {
            SccpLattice::Constant(left)
        }
        (SccpLattice::Constant(_), SccpLattice::Constant(_)) => SccpLattice::Overdefined,
    };

    if *slot == merged {
        false
    } else {
        *slot = merged;
        true
    }
}

fn mark_block_executable(block: BlockId, executable: &mut [bool]) -> bool {
    let Some(slot) = executable.get_mut(block as usize) else {
        return false;
    };
    if *slot {
        false
    } else {
        *slot = true;
        true
    }
}

fn operand_lattice(operand: &ScalarSsaOperand, lattice: &[SccpLattice]) -> SccpLattice {
    match operand {
        ScalarSsaOperand::Value(value) => lattice
            .get(*value as usize)
            .copied()
            .unwrap_or(SccpLattice::Unknown),
        ScalarSsaOperand::ConstInt(value) => SccpLattice::Constant(ScalarConst::Int(*value)),
        ScalarSsaOperand::ConstFloat(value) => SccpLattice::Constant(ScalarConst::Float(*value)),
        ScalarSsaOperand::ConstBool(value) => SccpLattice::Constant(ScalarConst::Bool(*value)),
    }
}

fn rewrite_operand_with_constants(
    operand: &ScalarSsaOperand,
    lattice: &[SccpLattice],
) -> ScalarSsaOperand {
    match operand {
        ScalarSsaOperand::Value(value) => lattice
            .get(*value as usize)
            .and_then(|entry| entry.constant_operand())
            .unwrap_or_else(|| operand.clone()),
        ScalarSsaOperand::ConstInt(_)
        | ScalarSsaOperand::ConstFloat(_)
        | ScalarSsaOperand::ConstBool(_) => operand.clone(),
    }
}

fn rewrite_operands_with_constants(
    operands: &[ScalarSsaOperand],
    lattice: &[SccpLattice],
) -> Vec<ScalarSsaOperand> {
    operands
        .iter()
        .map(|operand| rewrite_operand_with_constants(operand, lattice))
        .collect()
}

fn rewrite_rvalue_with_constants(
    rvalue: &ScalarSsaRValue,
    lattice: &[SccpLattice],
) -> ScalarSsaRValue {
    match rvalue {
        ScalarSsaRValue::Use(operand) => {
            ScalarSsaRValue::Use(rewrite_operand_with_constants(operand, lattice))
        }
        ScalarSsaRValue::BinaryOp(op, left, right, ty) => ScalarSsaRValue::BinaryOp(
            *op,
            rewrite_operand_with_constants(left, lattice),
            rewrite_operand_with_constants(right, lattice),
            ty.clone(),
        ),
        ScalarSsaRValue::UnaryOp(op, operand, ty) => ScalarSsaRValue::UnaryOp(
            *op,
            rewrite_operand_with_constants(operand, lattice),
            ty.clone(),
        ),
        ScalarSsaRValue::Call { func, args, ret_ty } => ScalarSsaRValue::Call {
            func: func.clone(),
            args: rewrite_operands_with_constants(args, lattice),
            ret_ty: ret_ty.clone(),
        },
        ScalarSsaRValue::RuntimeCall {
            func,
            args,
            arg_types,
            ret_ty,
        } => ScalarSsaRValue::RuntimeCall {
            func: func.clone(),
            args: rewrite_operands_with_constants(args, lattice),
            arg_types: arg_types.clone(),
            ret_ty: ret_ty.clone(),
        },
        ScalarSsaRValue::FuncAddr(name) => ScalarSsaRValue::FuncAddr(name.clone()),
        ScalarSsaRValue::ClosureCall {
            closure,
            args,
            arg_types,
            ret_ty,
        } => ScalarSsaRValue::ClosureCall {
            closure: rewrite_operand_with_constants(closure, lattice),
            args: rewrite_operands_with_constants(args, lattice),
            arg_types: arg_types.clone(),
            ret_ty: ret_ty.clone(),
        },
        ScalarSsaRValue::PrintInt(operand) => {
            ScalarSsaRValue::PrintInt(rewrite_operand_with_constants(operand, lattice))
        }
        ScalarSsaRValue::PrintFloat(operand) => {
            ScalarSsaRValue::PrintFloat(rewrite_operand_with_constants(operand, lattice))
        }
        ScalarSsaRValue::PrintBool(operand) => {
            ScalarSsaRValue::PrintBool(rewrite_operand_with_constants(operand, lattice))
        }
        ScalarSsaRValue::PrintStr(operand) => {
            ScalarSsaRValue::PrintStr(rewrite_operand_with_constants(operand, lattice))
        }
        ScalarSsaRValue::StrFromInt(operand) => {
            ScalarSsaRValue::StrFromInt(rewrite_operand_with_constants(operand, lattice))
        }
        ScalarSsaRValue::StrFromFloat(operand) => {
            ScalarSsaRValue::StrFromFloat(rewrite_operand_with_constants(operand, lattice))
        }
        ScalarSsaRValue::StrConcat(left, right) => ScalarSsaRValue::StrConcat(
            rewrite_operand_with_constants(left, lattice),
            rewrite_operand_with_constants(right, lattice),
        ),
        ScalarSsaRValue::StringLit(text) => ScalarSsaRValue::StringLit(text.clone()),
        ScalarSsaRValue::ImmortalStringLit(text) => {
            ScalarSsaRValue::ImmortalStringLit(text.clone())
        }
        ScalarSsaRValue::StringBuilderAppendLiteral { builder, text } => {
            ScalarSsaRValue::StringBuilderAppendLiteral {
                builder: rewrite_operand_with_constants(builder, lattice),
                text: text.clone(),
            }
        }
        ScalarSsaRValue::PowInt(left, right) => ScalarSsaRValue::PowInt(
            rewrite_operand_with_constants(left, lattice),
            rewrite_operand_with_constants(right, lattice),
        ),
        ScalarSsaRValue::PowFloat(left, right) => ScalarSsaRValue::PowFloat(
            rewrite_operand_with_constants(left, lattice),
            rewrite_operand_with_constants(right, lattice),
        ),
    }
}

fn rewrite_terminator_with_constants(
    term: &ScalarSsaTerminator,
    lattice: &[SccpLattice],
) -> ScalarSsaTerminator {
    match term {
        ScalarSsaTerminator::Return(operand) => {
            ScalarSsaTerminator::Return(rewrite_operand_with_constants(operand, lattice))
        }
        ScalarSsaTerminator::ReturnVoid => ScalarSsaTerminator::ReturnVoid,
        ScalarSsaTerminator::Goto(target) => ScalarSsaTerminator::Goto(*target),
        ScalarSsaTerminator::Branch {
            cond,
            then_block,
            else_block,
        } => ScalarSsaTerminator::Branch {
            cond: rewrite_operand_with_constants(cond, lattice),
            then_block: *then_block,
            else_block: *else_block,
        },
    }
}

fn rewrite_operand_with_gvn_leaders(
    operand: &ScalarSsaOperand,
    state: &ScalarSsaGvnState,
) -> ScalarSsaOperand {
    match operand {
        ScalarSsaOperand::Value(value) => ScalarSsaOperand::Value(state.canonical_value(*value)),
        ScalarSsaOperand::ConstInt(_)
        | ScalarSsaOperand::ConstFloat(_)
        | ScalarSsaOperand::ConstBool(_) => operand.clone(),
    }
}

fn rewrite_operands_with_gvn_leaders(
    operands: &[ScalarSsaOperand],
    state: &ScalarSsaGvnState,
) -> Vec<ScalarSsaOperand> {
    operands
        .iter()
        .map(|operand| rewrite_operand_with_gvn_leaders(operand, state))
        .collect()
}

fn rewrite_rvalue_with_gvn_leaders(
    rvalue: &ScalarSsaRValue,
    state: &ScalarSsaGvnState,
) -> ScalarSsaRValue {
    match rvalue {
        ScalarSsaRValue::Use(operand) => {
            ScalarSsaRValue::Use(rewrite_operand_with_gvn_leaders(operand, state))
        }
        ScalarSsaRValue::BinaryOp(op, left, right, ty) => ScalarSsaRValue::BinaryOp(
            *op,
            rewrite_operand_with_gvn_leaders(left, state),
            rewrite_operand_with_gvn_leaders(right, state),
            ty.clone(),
        ),
        ScalarSsaRValue::UnaryOp(op, operand, ty) => ScalarSsaRValue::UnaryOp(
            *op,
            rewrite_operand_with_gvn_leaders(operand, state),
            ty.clone(),
        ),
        ScalarSsaRValue::Call { func, args, ret_ty } => ScalarSsaRValue::Call {
            func: func.clone(),
            args: rewrite_operands_with_gvn_leaders(args, state),
            ret_ty: ret_ty.clone(),
        },
        ScalarSsaRValue::RuntimeCall {
            func,
            args,
            arg_types,
            ret_ty,
        } => ScalarSsaRValue::RuntimeCall {
            func: func.clone(),
            args: rewrite_operands_with_gvn_leaders(args, state),
            arg_types: arg_types.clone(),
            ret_ty: ret_ty.clone(),
        },
        ScalarSsaRValue::FuncAddr(name) => ScalarSsaRValue::FuncAddr(name.clone()),
        ScalarSsaRValue::ClosureCall {
            closure,
            args,
            arg_types,
            ret_ty,
        } => ScalarSsaRValue::ClosureCall {
            closure: rewrite_operand_with_gvn_leaders(closure, state),
            args: rewrite_operands_with_gvn_leaders(args, state),
            arg_types: arg_types.clone(),
            ret_ty: ret_ty.clone(),
        },
        ScalarSsaRValue::PrintInt(operand) => {
            ScalarSsaRValue::PrintInt(rewrite_operand_with_gvn_leaders(operand, state))
        }
        ScalarSsaRValue::PrintFloat(operand) => {
            ScalarSsaRValue::PrintFloat(rewrite_operand_with_gvn_leaders(operand, state))
        }
        ScalarSsaRValue::PrintBool(operand) => {
            ScalarSsaRValue::PrintBool(rewrite_operand_with_gvn_leaders(operand, state))
        }
        ScalarSsaRValue::PrintStr(operand) => {
            ScalarSsaRValue::PrintStr(rewrite_operand_with_gvn_leaders(operand, state))
        }
        ScalarSsaRValue::StrFromInt(operand) => {
            ScalarSsaRValue::StrFromInt(rewrite_operand_with_gvn_leaders(operand, state))
        }
        ScalarSsaRValue::StrFromFloat(operand) => {
            ScalarSsaRValue::StrFromFloat(rewrite_operand_with_gvn_leaders(operand, state))
        }
        ScalarSsaRValue::StrConcat(left, right) => ScalarSsaRValue::StrConcat(
            rewrite_operand_with_gvn_leaders(left, state),
            rewrite_operand_with_gvn_leaders(right, state),
        ),
        ScalarSsaRValue::StringLit(text) => ScalarSsaRValue::StringLit(text.clone()),
        ScalarSsaRValue::ImmortalStringLit(text) => {
            ScalarSsaRValue::ImmortalStringLit(text.clone())
        }
        ScalarSsaRValue::StringBuilderAppendLiteral { builder, text } => {
            ScalarSsaRValue::StringBuilderAppendLiteral {
                builder: rewrite_operand_with_gvn_leaders(builder, state),
                text: text.clone(),
            }
        }
        ScalarSsaRValue::PowInt(left, right) => ScalarSsaRValue::PowInt(
            rewrite_operand_with_gvn_leaders(left, state),
            rewrite_operand_with_gvn_leaders(right, state),
        ),
        ScalarSsaRValue::PowFloat(left, right) => ScalarSsaRValue::PowFloat(
            rewrite_operand_with_gvn_leaders(left, state),
            rewrite_operand_with_gvn_leaders(right, state),
        ),
    }
}

fn rewrite_terminator_with_gvn_leaders(
    term: &ScalarSsaTerminator,
    state: &ScalarSsaGvnState,
) -> ScalarSsaTerminator {
    match term {
        ScalarSsaTerminator::Return(operand) => {
            ScalarSsaTerminator::Return(rewrite_operand_with_gvn_leaders(operand, state))
        }
        ScalarSsaTerminator::ReturnVoid => ScalarSsaTerminator::ReturnVoid,
        ScalarSsaTerminator::Goto(target) => ScalarSsaTerminator::Goto(*target),
        ScalarSsaTerminator::Branch {
            cond,
            then_block,
            else_block,
        } => ScalarSsaTerminator::Branch {
            cond: rewrite_operand_with_gvn_leaders(cond, state),
            then_block: *then_block,
            else_block: *else_block,
        },
    }
}

fn scalar_ssa_expr_key(
    rvalue: &ScalarSsaRValue,
    state: &ScalarSsaGvnState,
) -> Option<ScalarSsaExprKey> {
    match rvalue {
        ScalarSsaRValue::Use(operand) => {
            Some(ScalarSsaExprKey::Use(state.canonical_operand(operand)))
        }
        ScalarSsaRValue::BinaryOp(op, left, right, ty) => Some(ScalarSsaExprKey::Binary {
            op: *op,
            left: state.canonical_operand(left),
            right: state.canonical_operand(right),
            ty: ty.clone(),
        }),
        ScalarSsaRValue::UnaryOp(op, operand, ty) => Some(ScalarSsaExprKey::Unary {
            op: *op,
            operand: state.canonical_operand(operand),
            ty: ty.clone(),
        }),
        ScalarSsaRValue::RuntimeCall {
            func, args, ret_ty, ..
        } if classify_runtime_call(func) == RuntimeEffect::Pure => {
            Some(ScalarSsaExprKey::RuntimeCall {
                func: func.clone(),
                args: args
                    .iter()
                    .map(|operand| state.canonical_operand(operand))
                    .collect(),
                ret_ty: ret_ty.clone(),
            })
        }
        ScalarSsaRValue::PowInt(left, right) => Some(ScalarSsaExprKey::PowInt(
            state.canonical_operand(left),
            state.canonical_operand(right),
        )),
        ScalarSsaRValue::PowFloat(left, right) => Some(ScalarSsaExprKey::PowFloat(
            state.canonical_operand(left),
            state.canonical_operand(right),
        )),
        ScalarSsaRValue::Call { .. }
        | ScalarSsaRValue::RuntimeCall { .. }
        | ScalarSsaRValue::FuncAddr(_)
        | ScalarSsaRValue::ClosureCall { .. }
        | ScalarSsaRValue::PrintInt(_)
        | ScalarSsaRValue::PrintFloat(_)
        | ScalarSsaRValue::PrintBool(_)
        | ScalarSsaRValue::PrintStr(_)
        | ScalarSsaRValue::StrFromInt(_)
        | ScalarSsaRValue::StrFromFloat(_)
        | ScalarSsaRValue::StrConcat(_, _)
        | ScalarSsaRValue::StringLit(_)
        | ScalarSsaRValue::ImmortalStringLit(_)
        | ScalarSsaRValue::StringBuilderAppendLiteral { .. } => None,
    }
}

fn evaluate_rvalue_lattice(rvalue: &ScalarSsaRValue, lattice: &[SccpLattice]) -> SccpLattice {
    match rvalue {
        ScalarSsaRValue::Use(operand) => operand_lattice(operand, lattice),
        ScalarSsaRValue::BinaryOp(op, left, right, _) => evaluate_binary(
            *op,
            operand_lattice(left, lattice),
            operand_lattice(right, lattice),
        ),
        ScalarSsaRValue::UnaryOp(op, operand, _) => {
            evaluate_unary(*op, operand_lattice(operand, lattice))
        }
        ScalarSsaRValue::RuntimeCall { func, args, .. } => {
            evaluate_runtime_call(func, args, lattice)
        }
        ScalarSsaRValue::PowInt(left, right) => evaluate_pow_int(
            operand_lattice(left, lattice),
            operand_lattice(right, lattice),
        ),
        ScalarSsaRValue::PowFloat(left, right) => evaluate_pow_float(
            operand_lattice(left, lattice),
            operand_lattice(right, lattice),
        ),
        ScalarSsaRValue::Call { .. }
        | ScalarSsaRValue::FuncAddr(_)
        | ScalarSsaRValue::ClosureCall { .. }
        | ScalarSsaRValue::PrintInt(_)
        | ScalarSsaRValue::PrintFloat(_)
        | ScalarSsaRValue::PrintBool(_)
        | ScalarSsaRValue::PrintStr(_)
        | ScalarSsaRValue::StrFromInt(_)
        | ScalarSsaRValue::StrFromFloat(_)
        | ScalarSsaRValue::StrConcat(_, _)
        | ScalarSsaRValue::StringLit(_)
        | ScalarSsaRValue::ImmortalStringLit(_)
        | ScalarSsaRValue::StringBuilderAppendLiteral { .. } => SccpLattice::Overdefined,
    }
}

fn evaluate_runtime_call(
    func: &str,
    args: &[ScalarSsaOperand],
    lattice: &[SccpLattice],
) -> SccpLattice {
    if classify_runtime_call(func) != RuntimeEffect::Pure {
        return SccpLattice::Overdefined;
    }

    let mut mir_args = Vec::with_capacity(args.len());
    for arg in args {
        match operand_lattice(arg, lattice) {
            SccpLattice::Constant(value) => mir_args.push(value.to_mir_operand()),
            SccpLattice::Unknown => return SccpLattice::Unknown,
            SccpLattice::Overdefined => return SccpLattice::Overdefined,
        }
    }

    match try_fold_pure_runtime_call(func, &mir_args) {
        Some(MirRValue::Use(operand)) => scalar_const_from_mir_operand(&operand)
            .map(SccpLattice::Constant)
            .unwrap_or(SccpLattice::Overdefined),
        Some(_) => SccpLattice::Overdefined,
        None => SccpLattice::Overdefined,
    }
}

fn evaluate_binary(op: BinaryOp, left: SccpLattice, right: SccpLattice) -> SccpLattice {
    match (left, right) {
        (SccpLattice::Constant(left), SccpLattice::Constant(right)) => {
            fold_scalar_binary(op, left, right)
                .map(SccpLattice::Constant)
                .unwrap_or(SccpLattice::Overdefined)
        }
        (SccpLattice::Unknown, _) | (_, SccpLattice::Unknown) => SccpLattice::Unknown,
        (SccpLattice::Overdefined, _) | (_, SccpLattice::Overdefined) => SccpLattice::Overdefined,
    }
}

fn evaluate_unary(op: UnaryOp, operand: SccpLattice) -> SccpLattice {
    match operand {
        SccpLattice::Constant(value) => fold_scalar_unary(op, value)
            .map(SccpLattice::Constant)
            .unwrap_or(SccpLattice::Overdefined),
        SccpLattice::Unknown => SccpLattice::Unknown,
        SccpLattice::Overdefined => SccpLattice::Overdefined,
    }
}

fn evaluate_pow_int(left: SccpLattice, right: SccpLattice) -> SccpLattice {
    match (left, right) {
        (
            SccpLattice::Constant(ScalarConst::Int(base)),
            SccpLattice::Constant(ScalarConst::Int(exp)),
        ) if exp >= 0 => {
            let mut result = 1i64;
            let mut current = base;
            let mut power = exp;
            while power > 0 {
                if power & 1 == 1 {
                    result = result.wrapping_mul(current);
                }
                current = current.wrapping_mul(current);
                power >>= 1;
            }
            SccpLattice::Constant(ScalarConst::Int(result))
        }
        (SccpLattice::Unknown, _) | (_, SccpLattice::Unknown) => SccpLattice::Unknown,
        _ => SccpLattice::Overdefined,
    }
}

fn evaluate_pow_float(left: SccpLattice, right: SccpLattice) -> SccpLattice {
    match (left, right) {
        (
            SccpLattice::Constant(ScalarConst::Float(base)),
            SccpLattice::Constant(ScalarConst::Float(exp)),
        ) => SccpLattice::Constant(ScalarConst::Float(base.powf(exp))),
        (SccpLattice::Unknown, _) | (_, SccpLattice::Unknown) => SccpLattice::Unknown,
        _ => SccpLattice::Overdefined,
    }
}

fn fold_scalar_binary(op: BinaryOp, left: ScalarConst, right: ScalarConst) -> Option<ScalarConst> {
    match (left, right) {
        (ScalarConst::Int(left), ScalarConst::Int(right)) => match op {
            BinaryOp::Add => Some(ScalarConst::Int(left.wrapping_add(right))),
            BinaryOp::Sub => Some(ScalarConst::Int(left.wrapping_sub(right))),
            BinaryOp::Mul => Some(ScalarConst::Int(left.wrapping_mul(right))),
            BinaryOp::BitAnd => Some(ScalarConst::Int(left & right)),
            BinaryOp::BitOr => Some(ScalarConst::Int(left | right)),
            BinaryOp::BitXor => Some(ScalarConst::Int(left ^ right)),
            BinaryOp::Shl => u32::try_from(right)
                .ok()
                .and_then(|s| left.checked_shl(s))
                .map(ScalarConst::Int),
            BinaryOp::Shr => u32::try_from(right)
                .ok()
                .and_then(|s| left.checked_shr(s))
                .map(ScalarConst::Int),
            BinaryOp::Eq | BinaryOp::StrictEq => Some(ScalarConst::Bool(left == right)),
            BinaryOp::Ne => Some(ScalarConst::Bool(left != right)),
            BinaryOp::Lt => Some(ScalarConst::Bool(left < right)),
            BinaryOp::Gt => Some(ScalarConst::Bool(left > right)),
            BinaryOp::Le => Some(ScalarConst::Bool(left <= right)),
            BinaryOp::Ge => Some(ScalarConst::Bool(left >= right)),
            BinaryOp::And | BinaryOp::Or | BinaryOp::Div | BinaryOp::Mod | BinaryOp::Pow => None,
        },
        (ScalarConst::Float(left), ScalarConst::Float(right)) => match op {
            BinaryOp::Add => Some(ScalarConst::Float(left + right)),
            BinaryOp::Sub => Some(ScalarConst::Float(left - right)),
            BinaryOp::Mul => Some(ScalarConst::Float(left * right)),
            BinaryOp::Div => Some(ScalarConst::Float(left / right)),
            BinaryOp::Eq | BinaryOp::StrictEq => Some(ScalarConst::Bool(left == right)),
            BinaryOp::Ne => Some(ScalarConst::Bool(left != right)),
            BinaryOp::Lt => Some(ScalarConst::Bool(left < right)),
            BinaryOp::Gt => Some(ScalarConst::Bool(left > right)),
            BinaryOp::Le => Some(ScalarConst::Bool(left <= right)),
            BinaryOp::Ge => Some(ScalarConst::Bool(left >= right)),
            BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor
            | BinaryOp::Shl
            | BinaryOp::Shr
            | BinaryOp::And
            | BinaryOp::Or
            | BinaryOp::Mod
            | BinaryOp::Pow => None,
        },
        (ScalarConst::Bool(left), ScalarConst::Bool(right)) => match op {
            BinaryOp::And => Some(ScalarConst::Bool(left && right)),
            BinaryOp::Or => Some(ScalarConst::Bool(left || right)),
            BinaryOp::Eq | BinaryOp::StrictEq => Some(ScalarConst::Bool(left == right)),
            BinaryOp::Ne => Some(ScalarConst::Bool(left != right)),
            BinaryOp::Lt => Some(ScalarConst::Bool((left as u8) < (right as u8))),
            BinaryOp::Gt => Some(ScalarConst::Bool((left as u8) > (right as u8))),
            BinaryOp::Le => Some(ScalarConst::Bool((left as u8) <= (right as u8))),
            BinaryOp::Ge => Some(ScalarConst::Bool((left as u8) >= (right as u8))),
            BinaryOp::Add
            | BinaryOp::Sub
            | BinaryOp::Mul
            | BinaryOp::Div
            | BinaryOp::Mod
            | BinaryOp::Pow
            | BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor
            | BinaryOp::Shl
            | BinaryOp::Shr => None,
        },
        _ => None,
    }
}

fn fold_scalar_unary(op: UnaryOp, operand: ScalarConst) -> Option<ScalarConst> {
    match (op, operand) {
        (UnaryOp::Neg, ScalarConst::Int(value)) => Some(ScalarConst::Int(value.wrapping_neg())),
        (UnaryOp::Neg, ScalarConst::Float(value)) => Some(ScalarConst::Float(-value)),
        (UnaryOp::Not, ScalarConst::Bool(value)) => Some(ScalarConst::Bool(!value)),
        (UnaryOp::Not, ScalarConst::Int(value)) => Some(ScalarConst::Bool(value == 0)),
        (UnaryOp::BitNot, ScalarConst::Int(value)) => Some(ScalarConst::Int(!value)),
        _ => None,
    }
}

fn scalar_const_from_mir_operand(operand: &MirOperand) -> Option<ScalarConst> {
    match operand {
        MirOperand::ConstInt(value) => Some(ScalarConst::Int(*value)),
        MirOperand::ConstFloat(value) => Some(ScalarConst::Float(*value)),
        MirOperand::ConstBool(value) => Some(ScalarConst::Bool(*value)),
        MirOperand::Local(_) => None,
    }
}

fn ssa_operand_bits_eq(left: &ScalarSsaOperand, right: &ScalarSsaOperand) -> bool {
    match (left, right) {
        (ScalarSsaOperand::Value(a), ScalarSsaOperand::Value(b)) => a == b,
        (ScalarSsaOperand::ConstInt(a), ScalarSsaOperand::ConstInt(b)) => a == b,
        (ScalarSsaOperand::ConstFloat(a), ScalarSsaOperand::ConstFloat(b)) => {
            a.to_bits() == b.to_bits()
        }
        (ScalarSsaOperand::ConstBool(a), ScalarSsaOperand::ConstBool(b)) => a == b,
        _ => false,
    }
}

fn ssa_operands_bits_eq(left: &[ScalarSsaOperand], right: &[ScalarSsaOperand]) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .zip(right.iter())
            .all(|(a, b)| ssa_operand_bits_eq(a, b))
}

fn ssa_rvalue_bits_eq(left: &ScalarSsaRValue, right: &ScalarSsaRValue) -> bool {
    match (left, right) {
        (ScalarSsaRValue::Use(a), ScalarSsaRValue::Use(b))
        | (ScalarSsaRValue::PrintInt(a), ScalarSsaRValue::PrintInt(b))
        | (ScalarSsaRValue::PrintFloat(a), ScalarSsaRValue::PrintFloat(b))
        | (ScalarSsaRValue::PrintBool(a), ScalarSsaRValue::PrintBool(b))
        | (ScalarSsaRValue::PrintStr(a), ScalarSsaRValue::PrintStr(b))
        | (ScalarSsaRValue::StrFromInt(a), ScalarSsaRValue::StrFromInt(b))
        | (ScalarSsaRValue::StrFromFloat(a), ScalarSsaRValue::StrFromFloat(b)) => {
            ssa_operand_bits_eq(a, b)
        }
        (
            ScalarSsaRValue::BinaryOp(op1, l1, r1, t1),
            ScalarSsaRValue::BinaryOp(op2, l2, r2, t2),
        ) => op1 == op2 && ssa_operand_bits_eq(l1, l2) && ssa_operand_bits_eq(r1, r2) && t1 == t2,
        (ScalarSsaRValue::UnaryOp(op1, a1, t1), ScalarSsaRValue::UnaryOp(op2, a2, t2)) => {
            op1 == op2 && ssa_operand_bits_eq(a1, a2) && t1 == t2
        }
        (
            ScalarSsaRValue::Call {
                func: f1,
                args: a1,
                ret_ty: r1,
            },
            ScalarSsaRValue::Call {
                func: f2,
                args: a2,
                ret_ty: r2,
            },
        ) => f1 == f2 && ssa_operands_bits_eq(a1, a2) && r1 == r2,
        (
            ScalarSsaRValue::RuntimeCall {
                func: f1,
                args: a1,
                arg_types: at1,
                ret_ty: r1,
            },
            ScalarSsaRValue::RuntimeCall {
                func: f2,
                args: a2,
                arg_types: at2,
                ret_ty: r2,
            },
        ) => f1 == f2 && ssa_operands_bits_eq(a1, a2) && at1 == at2 && r1 == r2,
        (ScalarSsaRValue::FuncAddr(a), ScalarSsaRValue::FuncAddr(b))
        | (ScalarSsaRValue::StringLit(a), ScalarSsaRValue::StringLit(b))
        | (ScalarSsaRValue::ImmortalStringLit(a), ScalarSsaRValue::ImmortalStringLit(b)) => a == b,
        (
            ScalarSsaRValue::ClosureCall {
                closure: c1,
                args: a1,
                arg_types: at1,
                ret_ty: r1,
            },
            ScalarSsaRValue::ClosureCall {
                closure: c2,
                args: a2,
                arg_types: at2,
                ret_ty: r2,
            },
        ) => ssa_operand_bits_eq(c1, c2) && ssa_operands_bits_eq(a1, a2) && at1 == at2 && r1 == r2,
        (
            ScalarSsaRValue::StringBuilderAppendLiteral {
                builder: b1,
                text: t1,
            },
            ScalarSsaRValue::StringBuilderAppendLiteral {
                builder: b2,
                text: t2,
            },
        ) => ssa_operand_bits_eq(b1, b2) && t1 == t2,
        (ScalarSsaRValue::StrConcat(l1, r1), ScalarSsaRValue::StrConcat(l2, r2))
        | (ScalarSsaRValue::PowInt(l1, r1), ScalarSsaRValue::PowInt(l2, r2))
        | (ScalarSsaRValue::PowFloat(l1, r1), ScalarSsaRValue::PowFloat(l2, r2)) => {
            ssa_operand_bits_eq(l1, l2) && ssa_operand_bits_eq(r1, r2)
        }
        _ => false,
    }
}

fn ssa_terminator_bits_eq(left: &ScalarSsaTerminator, right: &ScalarSsaTerminator) -> bool {
    match (left, right) {
        (ScalarSsaTerminator::Return(a), ScalarSsaTerminator::Return(b)) => {
            ssa_operand_bits_eq(a, b)
        }
        (ScalarSsaTerminator::ReturnVoid, ScalarSsaTerminator::ReturnVoid) => true,
        (ScalarSsaTerminator::Goto(a), ScalarSsaTerminator::Goto(b)) => a == b,
        (
            ScalarSsaTerminator::Branch {
                cond: c1,
                then_block: t1,
                else_block: e1,
            },
            ScalarSsaTerminator::Branch {
                cond: c2,
                then_block: t2,
                else_block: e2,
            },
        ) => ssa_operand_bits_eq(c1, c2) && t1 == t2 && e1 == e2,
        _ => false,
    }
}

fn scalar_const_truthy(value: ScalarConst) -> Option<bool> {
    match value {
        ScalarConst::Int(value) => Some(value != 0),
        // Never fold float branch conditions (e.g. NaN != 0.0).
        ScalarConst::Float(_) => None,
        ScalarConst::Bool(value) => Some(value),
    }
}

fn insert_phi_nodes(
    func: &MirFunction,
    cfg: &ControlFlowInfo,
    frontiers: &[BTreeSet<BlockId>],
    live_in: &[HashSet<LocalId>],
) -> Vec<BTreeSet<LocalId>> {
    let mut def_blocks = BTreeMap::<LocalId, BTreeSet<BlockId>>::new();
    for local in 0..func.sig.params.len() as LocalId {
        def_blocks.entry(local).or_default().insert(0);
    }
    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, _) = stmt;
            def_blocks.entry(*dst).or_default().insert(block.id);
        }
    }

    let mut phis = vec![BTreeSet::new(); func.blocks.len()];
    for (local, defs) in def_blocks {
        let mut worklist = defs.iter().copied().collect::<Vec<_>>();
        let mut queued = defs;

        while let Some(block) = worklist.pop() {
            for frontier in &frontiers[block as usize] {
                if !live_in[*frontier as usize].contains(&local) {
                    continue;
                }
                if !phis[*frontier as usize].insert(local) {
                    continue;
                }
                if queued.insert(*frontier) {
                    worklist.push(*frontier);
                }
            }
        }
    }

    for (block_id, locals) in phis.iter_mut().enumerate() {
        if cfg.predecessors(block_id as BlockId).len() < 2 {
            locals.clear();
        }
    }

    phis
}

fn ssa_operand_to_mir(operand: &ScalarSsaOperand, value_locals: &[LocalId]) -> MirOperand {
    match operand {
        ScalarSsaOperand::Value(value) => MirOperand::Local(value_locals[*value as usize]),
        ScalarSsaOperand::ConstInt(value) => MirOperand::ConstInt(*value),
        ScalarSsaOperand::ConstFloat(value) => MirOperand::ConstFloat(*value),
        ScalarSsaOperand::ConstBool(value) => MirOperand::ConstBool(*value),
    }
}

fn ssa_terminator_to_stub(term: &ScalarSsaTerminator) -> MirTerminator {
    match term {
        ScalarSsaTerminator::Return(_) => MirTerminator::Return(MirOperand::ConstInt(0)),
        ScalarSsaTerminator::ReturnVoid => MirTerminator::ReturnVoid,
        ScalarSsaTerminator::Goto(target) => MirTerminator::Goto(*target),
        ScalarSsaTerminator::Branch {
            then_block,
            else_block,
            ..
        } => MirTerminator::Branch {
            cond: MirOperand::ConstBool(true),
            then_block: *then_block,
            else_block: *else_block,
        },
    }
}

fn rvalue_operands(rvalue: &ScalarSsaRValue) -> Vec<&ScalarSsaOperand> {
    match rvalue {
        ScalarSsaRValue::Use(operand)
        | ScalarSsaRValue::PrintInt(operand)
        | ScalarSsaRValue::PrintFloat(operand)
        | ScalarSsaRValue::PrintBool(operand)
        | ScalarSsaRValue::PrintStr(operand)
        | ScalarSsaRValue::StrFromInt(operand)
        | ScalarSsaRValue::StrFromFloat(operand) => vec![operand],
        ScalarSsaRValue::StringBuilderAppendLiteral { builder, .. } => vec![builder],
        ScalarSsaRValue::BinaryOp(_, left, right, _)
        | ScalarSsaRValue::StrConcat(left, right)
        | ScalarSsaRValue::PowInt(left, right)
        | ScalarSsaRValue::PowFloat(left, right) => vec![left, right],
        ScalarSsaRValue::UnaryOp(_, operand, _) => vec![operand],
        ScalarSsaRValue::Call { args, .. } | ScalarSsaRValue::RuntimeCall { args, .. } => {
            args.iter().collect()
        }
        ScalarSsaRValue::ClosureCall { closure, args, .. } => {
            let mut operands = vec![closure];
            operands.extend(args.iter());
            operands
        }
        ScalarSsaRValue::FuncAddr(_)
        | ScalarSsaRValue::StringLit(_)
        | ScalarSsaRValue::ImmortalStringLit(_) => Vec::new(),
    }
}

fn terminator_operands(term: &ScalarSsaTerminator) -> Vec<&ScalarSsaOperand> {
    match term {
        ScalarSsaTerminator::Return(operand) => vec![operand],
        ScalarSsaTerminator::Branch { cond, .. } => vec![cond],
        ScalarSsaTerminator::ReturnVoid | ScalarSsaTerminator::Goto(_) => Vec::new(),
    }
}

fn ssa_predecessors(blocks: &[ScalarSsaBlock]) -> Vec<Vec<BlockId>> {
    let mut predecessors = vec![Vec::new(); blocks.len()];
    for block in blocks {
        for succ in ssa_successors(&block.terminator) {
            predecessors[succ as usize].push(block.id);
        }
    }
    for bucket in &mut predecessors {
        bucket.sort_unstable();
        bucket.dedup();
    }
    predecessors
}

fn ssa_successors(term: &ScalarSsaTerminator) -> Vec<BlockId> {
    match term {
        ScalarSsaTerminator::Goto(target) => vec![*target],
        ScalarSsaTerminator::Branch {
            then_block,
            else_block,
            ..
        } => vec![*then_block, *else_block],
        ScalarSsaTerminator::Return(_) | ScalarSsaTerminator::ReturnVoid => Vec::new(),
    }
}

fn mir_successor_count(term: &MirTerminator) -> usize {
    match term {
        MirTerminator::Goto(_) => 1,
        MirTerminator::Branch { .. } => 2,
        MirTerminator::Return(_) | MirTerminator::ReturnVoid => 0,
    }
}

fn rewrite_edge_target(
    term: &mut MirTerminator,
    old_target: BlockId,
    new_target: BlockId,
) -> Result<(), String> {
    match term {
        MirTerminator::Goto(target) if *target == old_target => {
            *target = new_target;
            Ok(())
        }
        MirTerminator::Branch {
            then_block,
            else_block,
            ..
        } => {
            let mut replaced = false;
            if *then_block == old_target {
                *then_block = new_target;
                replaced = true;
            }
            if *else_block == old_target {
                *else_block = new_target;
                replaced = true;
            }
            if replaced {
                Ok(())
            } else {
                Err(format!(
                    "de-SSA: edge target b{} not found in branch terminator",
                    old_target
                ))
            }
        }
        _ => Err(format!(
            "de-SSA: edge target b{} not found in terminator",
            old_target
        )),
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::ast::BinaryOp;
    use crate::hir::TyKind;
    use crate::mir::opt::verify_function;

    use super::*;

    fn branch_join_function() -> MirFunction {
        MirFunction {
            name: "branch_join".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::Bool],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "flag".to_string(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 1,
                    name: "x".to_string(),
                    ty: TyKind::Int64,
                },
            ],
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
                    stmts: vec![MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(1)))],
                    terminator: Some(MirTerminator::Goto(3)),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(2)))],
                    terminator: Some(MirTerminator::Goto(3)),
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

    fn loop_phi_function() -> MirFunction {
        MirFunction {
            name: "loop_phi".to_string(),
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

    fn critical_edge_phi_function() -> MirFunction {
        MirFunction {
            name: "critical_phi".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::Bool, TyKind::Bool],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "a".to_string(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 1,
                    name: "b".to_string(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 2,
                    name: "x".to_string(),
                    ty: TyKind::Int64,
                },
            ],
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
                    stmts: vec![MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(10)))],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(1),
                        then_block: 3,
                        else_block: 4,
                    }),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(20)))],
                    terminator: Some(MirTerminator::Goto(3)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(2))),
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
        }
    }

    fn cross_block_constant_phi_function() -> MirFunction {
        MirFunction {
            name: "cross_block_const".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "flag".to_string(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 1,
                    name: "x".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(
                        0,
                        MirRValue::Use(MirOperand::ConstBool(true)),
                    )],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(0),
                        then_block: 2,
                        else_block: 3,
                    }),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(1)))],
                    terminator: Some(MirTerminator::Goto(4)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(2)))],
                    terminator: Some(MirTerminator::Goto(4)),
                },
                MirBlock {
                    id: 4,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        }
    }

    fn dominated_duplicate_expr_function() -> MirFunction {
        MirFunction {
            name: "dominated_duplicate_expr".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64, TyKind::Int64],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "a".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 1,
                    name: "b".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "x".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "y".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(
                        2,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(0),
                            MirOperand::Local(1),
                            TyKind::Int64,
                        ),
                    )],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(0),
                            MirOperand::Local(1),
                            TyKind::Int64,
                        ),
                    )],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(3))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        }
    }

    #[test]
    fn ssa_build_inserts_phi_at_branch_join() {
        let ssa = ScalarSsaFunction::build(&branch_join_function()).expect("ssa build");
        let merge = &ssa.blocks[3];
        assert_eq!(merge.phis.len(), 1);
        let phi = &ssa.values[merge.phis[0] as usize];
        let ScalarSsaValueKind::Phi { incomings, .. } = &phi.kind else {
            panic!("expected phi");
        };
        assert_eq!(phi.source_local, 1);
        assert_eq!(incomings.len(), 2);
        assert!(ssa.verify().is_ok());
    }

    #[test]
    fn ssa_build_inserts_phi_at_loop_header() {
        let ssa = ScalarSsaFunction::build(&loop_phi_function()).expect("ssa build");
        let header = &ssa.blocks[1];
        assert_eq!(header.phis.len(), 1);
        let phi = &ssa.values[header.phis[0] as usize];
        assert_eq!(phi.source_local, 1);
        assert!(ssa.verify().is_ok());
    }

    #[test]
    fn ssa_deconstruction_round_trips_to_valid_mir() {
        let ssa = ScalarSsaFunction::build(&branch_join_function()).expect("ssa build");
        let mir = ssa.to_mir().expect("de-ssa");
        verify_function(&mir).expect("round-tripped MIR should verify");
        assert!(mir.blocks[1].stmts.iter().any(|stmt| matches!(
            stmt,
            MirStmt::Assign(_, MirRValue::Use(MirOperand::ConstInt(1)))
        )));
    }

    #[test]
    fn ssa_deconstruction_splits_critical_edges_for_phi_copies() {
        let ssa = ScalarSsaFunction::build(&critical_edge_phi_function()).expect("ssa build");
        let mir = ssa.to_mir().expect("de-ssa");
        verify_function(&mir).expect("critical-edge split MIR should verify");
        assert!(mir.blocks.len() > 5);
        assert!(mir.blocks.iter().any(|block| {
            matches!(block.terminator, Some(MirTerminator::Goto(3)))
                && block.stmts.iter().any(|stmt| {
                    matches!(
                        stmt,
                        MirStmt::Assign(_, MirRValue::Use(MirOperand::Local(_)))
                    )
                })
        }));
    }

    #[test]
    fn ssa_sccp_folds_cross_block_constant_branch_and_phi() {
        let mut ssa =
            ScalarSsaFunction::build(&cross_block_constant_phi_function()).expect("ssa build");

        assert!(
            ssa.run_sccp(),
            "sccp should rewrite constants across blocks"
        );
        assert!(matches!(
            ssa.blocks[1].terminator,
            ScalarSsaTerminator::Branch {
                cond: ScalarSsaOperand::ConstBool(true),
                then_block: 2,
                else_block: 3,
            }
        ));
        assert!(matches!(
            ssa.blocks[4].terminator,
            ScalarSsaTerminator::Return(ScalarSsaOperand::ConstInt(1))
        ));

        let mir = ssa.to_mir().expect("de-ssa");
        verify_function(&mir).expect("sccp MIR should verify");
        assert!(matches!(
            mir.blocks[1].terminator,
            Some(MirTerminator::Branch {
                cond: MirOperand::ConstBool(true),
                then_block: 2,
                else_block: 3,
            })
        ));
        assert!(matches!(
            mir.blocks[4].terminator,
            Some(MirTerminator::Return(MirOperand::ConstInt(1)))
        ));
    }

    #[test]
    fn ssa_gvn_reuses_dominated_scalar_expression() {
        let mut ssa =
            ScalarSsaFunction::build(&dominated_duplicate_expr_function()).expect("ssa build");

        assert!(
            ssa.run_gvn_cse(),
            "gvn should eliminate the dominated duplicate add"
        );
        assert!(ssa.verify().is_ok());

        let mir = ssa.to_mir().expect("de-ssa");
        verify_function(&mir).expect("gvn MIR should verify");
        assert!(matches!(
            mir.blocks[1].stmts[0],
            MirStmt::Assign(_, MirRValue::Use(MirOperand::Local(_)))
        ));
    }

    #[test]
    fn ssa_parallel_copy_lowering_breaks_cycles_with_temps() {
        let mut locals = vec![
            MirLocal {
                id: 0,
                name: "a".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 1,
                name: "b".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let lowered = lower_parallel_phi_copies(
            &mut locals,
            vec![
                ParallelCopy {
                    dst: 0,
                    src: MirOperand::Local(1),
                    ty: TyKind::Int64,
                },
                ParallelCopy {
                    dst: 1,
                    src: MirOperand::Local(0),
                    ty: TyKind::Int64,
                },
            ],
        );

        assert!(locals.iter().any(|local| local.name.starts_with("phi_tmp")));
        assert_eq!(lowered.len(), 3);
    }

    #[test]
    fn ssa_fold_scalar_binary_rejects_negative_and_out_of_range_shifts() {
        assert_eq!(
            fold_scalar_binary(BinaryOp::Shl, ScalarConst::Int(1), ScalarConst::Int(3)),
            Some(ScalarConst::Int(8))
        );
        assert_eq!(
            fold_scalar_binary(BinaryOp::Shr, ScalarConst::Int(16), ScalarConst::Int(2)),
            Some(ScalarConst::Int(4))
        );
        assert_eq!(
            fold_scalar_binary(BinaryOp::Shl, ScalarConst::Int(1), ScalarConst::Int(-1)),
            None
        );
        assert_eq!(
            fold_scalar_binary(BinaryOp::Shl, ScalarConst::Int(1), ScalarConst::Int(64)),
            None
        );
        assert_eq!(
            fold_scalar_binary(BinaryOp::Shr, ScalarConst::Int(1), ScalarConst::Int(-5)),
            None
        );
        assert_eq!(
            fold_scalar_binary(BinaryOp::Shr, ScalarConst::Int(1), ScalarConst::Int(64)),
            None
        );
    }

    #[test]
    fn sccp_distinguishes_signed_zero_and_converges_on_nan_without_folding_float_branch() {
        let mut slot = SccpLattice::Constant(ScalarConst::Float(-0.0));
        assert!(merge_lattice(
            &mut slot,
            SccpLattice::Constant(ScalarConst::Float(0.0))
        ));
        assert_eq!(slot, SccpLattice::Overdefined);

        let mut nan_slot = SccpLattice::Constant(ScalarConst::Float(f64::NAN));
        assert!(!merge_lattice(
            &mut nan_slot,
            SccpLattice::Constant(ScalarConst::Float(f64::NAN))
        ));
        assert_eq!(nan_slot, SccpLattice::Constant(ScalarConst::Float(f64::NAN)));

        assert_eq!(scalar_const_truthy(ScalarConst::Float(f64::NAN)), None);
        assert_eq!(scalar_const_truthy(ScalarConst::Float(0.0)), None);
        assert_eq!(scalar_const_truthy(ScalarConst::Bool(true)), Some(true));
        assert_eq!(scalar_const_truthy(ScalarConst::Bool(false)), Some(false));
    }
}
