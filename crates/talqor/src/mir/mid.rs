//! Persistent SSA MidMIR.
//!
//! This IR is deliberately independent from the scalar-only optimization
//! track. Every MIR local, including containers and other pointer values, is
//! renamed into SSA. Blocks carry typed value parameters (phis), while
//! side-effecting instructions thread a separate effect token chain. The
//! explicit memory operation family is reserved for later Typed LowMIR
//! lowering and is not synthesized from generic runtime calls yet.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use crate::ast::{BinaryOp, UnaryOp};
use crate::hir::TyKind;
use crate::mir::opt::{
    analyze_control_flow, compute_dominance_frontiers, verify_function, DominatorTree,
};
use crate::mir::{
    BlockId, LocalId, MirFuncSig, MirFunction, MirLocal, MirOperand, MirRValue, MirStmt,
    MirTerminator,
};

pub type MidValueId = u32;
pub type MidEffectId = u32;

#[derive(Debug, Clone)]
pub struct MidFunction {
    pub name: String,
    pub sig: MirFuncSig,
    pub source_locals: Vec<MirLocal>,
    pub blocks: Vec<MidBlock>,
    pub values: Vec<MidValue>,
    pub effects: Vec<MidEffectValue>,
    pub entry_effect: MidEffectId,
    pub is_closure_body: bool,
    pub is_async_resume: bool,
}

#[derive(Debug, Clone)]
pub struct MidBlock {
    pub id: BlockId,
    /// Typed block parameters are MidMIR's persistent phi representation.
    pub params: Vec<MidBlockParam>,
    /// Non-entry blocks merge predecessor effect chains through this token.
    pub effect_param: Option<MidEffectParam>,
    pub instructions: Vec<MidInstruction>,
    pub terminator: MidTerminator,
}

#[derive(Debug, Clone)]
pub struct MidBlockParam {
    pub value: MidValueId,
    pub source_local: LocalId,
    pub ty: TyKind,
    pub incoming: Vec<(BlockId, MidOperand)>,
}

#[derive(Debug, Clone)]
pub struct MidEffectParam {
    pub token: MidEffectId,
    pub incoming: Vec<(BlockId, MidEffectId)>,
}

#[derive(Debug, Clone)]
pub struct MidInstruction {
    pub result: MidValueId,
    pub source_local: LocalId,
    pub ty: TyKind,
    pub rvalue: MidRValue,
    pub effect: MidEffectKind,
    pub effect_flow: Option<MidEffectFlow>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MidEffectKind {
    Pure,
    Read,
    Write,
    Allocate,
    Control,
    Unknown,
}

impl MidEffectKind {
    pub const fn requires_token(self) -> bool {
        !matches!(self, Self::Pure)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MidEffectFlow {
    pub input: MidEffectId,
    pub output: MidEffectId,
}

#[derive(Debug, Clone)]
pub struct MidValue {
    pub id: MidValueId,
    pub ty: TyKind,
    pub source_local: Option<LocalId>,
    pub definition: MidValueDefinition,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MidValueDefinition {
    Parameter { index: usize },
    /// Deterministic all-zero entry value for an unassigned non-parameter local
    /// (`0`, `+0.0`, `false`, null pointer `0`, `Unit`, raw `0i64` for `Any` and
    /// scalar `Nullable`, or an unused `Void` anchor). Never LLVM `undef`/`poison`.
    ZeroInit,
    BlockParam { block: BlockId },
    Instruction { block: BlockId, index: usize },
}

#[derive(Debug, Clone)]
pub struct MidEffectValue {
    pub id: MidEffectId,
    pub definition: MidEffectDefinition,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MidEffectDefinition {
    Entry,
    BlockParam { block: BlockId },
    Instruction { block: BlockId, index: usize },
}

#[derive(Debug, Clone, PartialEq)]
pub struct MidOperand {
    pub ty: TyKind,
    pub kind: MidOperandKind,
}

#[derive(Debug, Clone, PartialEq)]
pub enum MidOperandKind {
    Value(MidValueId),
    ConstInt(i64),
    ConstFloat(f64),
    ConstBool(bool),
}

impl MidOperand {
    pub fn value(value: MidValueId, ty: TyKind) -> Self {
        Self {
            ty,
            kind: MidOperandKind::Value(value),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum MidRValue {
    Use(MidOperand),
    BinaryOp(BinaryOp, MidOperand, MidOperand, TyKind),
    UnaryOp(UnaryOp, MidOperand, TyKind),
    Call {
        func: String,
        args: Vec<MidOperand>,
        ret_ty: TyKind,
    },
    VirtualCall {
        receiver: MidOperand,
        base_class: String,
        vtable_slot: usize,
        args: Vec<MidOperand>,
        arg_types: Vec<TyKind>,
        ret_ty: TyKind,
    },
    RuntimeCall {
        func: String,
        args: Vec<MidOperand>,
        arg_types: Vec<TyKind>,
        ret_ty: TyKind,
    },
    FuncAddr(String),
    ClosureCall {
        closure: MidOperand,
        args: Vec<MidOperand>,
        arg_types: Vec<TyKind>,
        ret_ty: TyKind,
    },
    PrintInt(MidOperand),
    PrintFloat(MidOperand),
    PrintBool(MidOperand),
    PrintStr(MidOperand),
    StrFromInt(MidOperand),
    StrFromFloat(MidOperand),
    StrConcat(MidOperand, MidOperand),
    StringLit(String),
    ImmortalStringLit(String),
    StringBuilderAppendLiteral {
        builder: MidOperand,
        text: String,
    },
    PowInt(MidOperand, MidOperand),
    PowFloat(MidOperand, MidOperand),
    /// Typed memory operations are the hand-off surface for future LowMIR.
    Memory(MidMemoryOp),
}

#[derive(Debug, Clone, PartialEq)]
pub enum MidMemoryOp {
    Load {
        address: MidOperand,
        loaded_ty: TyKind,
        alias: MidAliasClass,
    },
    Store {
        address: MidOperand,
        value: MidOperand,
        stored_ty: TyKind,
        alias: MidAliasClass,
    },
    Guard(MidOperand),
    Assume(MidOperand),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MidAliasClass {
    Unknown,
    Stack(LocalId),
    ContainerData(MidValueId),
    TaskFrame(MidValueId),
}

#[derive(Debug, Clone, PartialEq)]
pub enum MidTerminator {
    Return(MidOperand),
    ReturnVoid,
    Goto(BlockId),
    Branch {
        cond: MidOperand,
        then_block: BlockId,
        else_block: BlockId,
    },
}

impl MidFunction {
    pub fn from_mir(func: &MirFunction) -> Result<Self, String> {
        verify_function(func)?;
        if func.blocks.is_empty() {
            return Err(format!(
                "MidMIR build '{}': function has no entry",
                func.name
            ));
        }

        let cfg = analyze_control_flow(func);
        if !cfg.predecessors(0).is_empty() {
            return Err(format!(
                "MidMIR build '{}': entry block must not have predecessors",
                func.name
            ));
        }
        let dominators = DominatorTree::compute(func, &cfg);
        if dominators.preorder.len() != func.blocks.len() {
            return Err(format!(
                "MidMIR build '{}': unreachable blocks must be removed first",
                func.name
            ));
        }
        let frontiers = compute_dominance_frontiers(func, &cfg, &dominators);
        let phi_locals = place_block_params(func, &frontiers);
        MidBuilder::new(func, cfg, dominators, phi_locals).build()
    }

    pub fn verify(&self) -> Result<(), String> {
        MidVerifier::new(self)?.verify()
    }
}

fn place_block_params(
    func: &MirFunction,
    frontiers: &[BTreeSet<BlockId>],
) -> Vec<BTreeSet<LocalId>> {
    let mut def_blocks = vec![BTreeSet::from([0]); func.locals.len()];
    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, _) = stmt;
            def_blocks[*dst as usize].insert(block.id);
        }
    }

    let mut params = vec![BTreeSet::new(); func.blocks.len()];
    for local in 0..func.locals.len() as LocalId {
        if func.locals[local as usize].ty == TyKind::Void {
            continue;
        }
        let mut work = def_blocks[local as usize]
            .iter()
            .copied()
            .collect::<Vec<_>>();
        let mut queued = def_blocks[local as usize].clone();
        while let Some(block) = work.pop() {
            for frontier in &frontiers[block as usize] {
                if !params[*frontier as usize].insert(local) {
                    continue;
                }
                if queued.insert(*frontier) {
                    work.push(*frontier);
                }
            }
        }
    }
    params
}

struct MidBuilder<'a> {
    source: &'a MirFunction,
    cfg: crate::mir::opt::ControlFlowInfo,
    dominators: DominatorTree,
    blocks: Vec<MidBlock>,
    values: Vec<MidValue>,
    effects: Vec<MidEffectValue>,
    value_stacks: Vec<Vec<MidValueId>>,
    outgoing_effects: Vec<Option<MidEffectId>>,
}

impl<'a> MidBuilder<'a> {
    fn new(
        source: &'a MirFunction,
        cfg: crate::mir::opt::ControlFlowInfo,
        dominators: DominatorTree,
        phi_locals: Vec<BTreeSet<LocalId>>,
    ) -> Self {
        let mut builder = Self {
            source,
            cfg,
            dominators,
            blocks: source
                .blocks
                .iter()
                .map(|block| MidBlock {
                    id: block.id,
                    params: Vec::new(),
                    effect_param: None,
                    instructions: Vec::new(),
                    terminator: MidTerminator::ReturnVoid,
                })
                .collect(),
            values: Vec::new(),
            effects: vec![MidEffectValue {
                id: 0,
                definition: MidEffectDefinition::Entry,
            }],
            value_stacks: vec![Vec::new(); source.locals.len()],
            outgoing_effects: vec![None; source.blocks.len()],
        };

        for (index, local) in source.locals.iter().enumerate() {
            let definition = if index < source.sig.params.len() {
                MidValueDefinition::Parameter { index }
            } else {
                MidValueDefinition::ZeroInit
            };
            let value = builder.new_value(local.ty.clone(), Some(local.id), definition);
            builder.value_stacks[index].push(value);
        }

        for block in 0..source.blocks.len() as BlockId {
            for local in &phi_locals[block as usize] {
                let ty = source.locals[*local as usize].ty.clone();
                let value = builder.new_value(
                    ty.clone(),
                    Some(*local),
                    MidValueDefinition::BlockParam { block },
                );
                builder.blocks[block as usize].params.push(MidBlockParam {
                    value,
                    source_local: *local,
                    ty,
                    incoming: Vec::new(),
                });
            }
            if block != 0 {
                let token = builder.new_effect(MidEffectDefinition::BlockParam { block });
                builder.blocks[block as usize].effect_param = Some(MidEffectParam {
                    token,
                    incoming: Vec::new(),
                });
            }
        }
        builder
    }

    fn build(mut self) -> Result<MidFunction, String> {
        self.rename_block(0)?;
        let function = MidFunction {
            name: self.source.name.clone(),
            sig: self.source.sig.clone(),
            source_locals: self.source.locals.clone(),
            blocks: self.blocks,
            values: self.values,
            effects: self.effects,
            entry_effect: 0,
            is_closure_body: self.source.is_closure_body,
            is_async_resume: self.source.is_async_resume,
        };
        function.verify()?;
        Ok(function)
    }

    fn rename_block(&mut self, block: BlockId) -> Result<(), String> {
        let mut pushed = Vec::new();
        for param in self.blocks[block as usize].params.clone() {
            self.value_stacks[param.source_local as usize].push(param.value);
            pushed.push(param.source_local);
        }

        let mut current_effect = self.blocks[block as usize]
            .effect_param
            .as_ref()
            .map(|param| param.token)
            .unwrap_or(0);

        for (index, stmt) in self.source.blocks[block as usize].stmts.iter().enumerate() {
            let MirStmt::Assign(dst, rvalue) = stmt;
            let rewritten = self.rewrite_rvalue(rvalue)?;
            let effect = effect_for_rvalue(rvalue, &self.source.locals);
            let effect_flow = if effect.requires_token() {
                let output = self.new_effect(MidEffectDefinition::Instruction { block, index });
                let flow = MidEffectFlow {
                    input: current_effect,
                    output,
                };
                current_effect = output;
                Some(flow)
            } else {
                None
            };
            let ty = self.source.locals[*dst as usize].ty.clone();
            let value = self.new_value(
                ty.clone(),
                Some(*dst),
                MidValueDefinition::Instruction { block, index },
            );
            self.blocks[block as usize]
                .instructions
                .push(MidInstruction {
                    result: value,
                    source_local: *dst,
                    ty,
                    rvalue: rewritten,
                    effect,
                    effect_flow,
                });
            self.value_stacks[*dst as usize].push(value);
            pushed.push(*dst);
        }

        self.blocks[block as usize].terminator = self.rewrite_terminator(
            self.source.blocks[block as usize]
                .terminator
                .as_ref()
                .expect("verified MIR has terminators"),
        )?;
        self.outgoing_effects[block as usize] = Some(current_effect);

        for successor in self.cfg.successors(block).to_vec() {
            let incoming = self.blocks[successor as usize]
                .params
                .iter()
                .map(|param| {
                    let value = self.current_value(param.source_local)?;
                    Ok((param.value, MidOperand::value(value, param.ty.clone())))
                })
                .collect::<Result<Vec<_>, String>>()?;
            for (param_value, operand) in incoming {
                self.blocks[successor as usize]
                    .params
                    .iter_mut()
                    .find(|param| param.value == param_value)
                    .expect("parameter exists")
                    .incoming
                    .push((block, operand));
            }
            if let Some(param) = &mut self.blocks[successor as usize].effect_param {
                param.incoming.push((block, current_effect));
            }
        }

        for child in self.dominators.children[block as usize].clone() {
            self.rename_block(child)?;
        }
        for local in pushed.into_iter().rev() {
            self.value_stacks[local as usize].pop();
        }
        Ok(())
    }

    fn rewrite_operand(&self, operand: &MirOperand) -> Result<MidOperand, String> {
        Ok(match operand {
            MirOperand::Local(local) => {
                let value = self.current_value(*local)?;
                MidOperand::value(value, self.source.locals[*local as usize].ty.clone())
            }
            MirOperand::ConstInt(value) => MidOperand {
                ty: TyKind::Int64,
                kind: MidOperandKind::ConstInt(*value),
            },
            MirOperand::ConstFloat(value) => MidOperand {
                ty: TyKind::Float64,
                kind: MidOperandKind::ConstFloat(*value),
            },
            MirOperand::ConstBool(value) => MidOperand {
                ty: TyKind::Bool,
                kind: MidOperandKind::ConstBool(*value),
            },
        })
    }

    fn rewrite_operands(&self, operands: &[MirOperand]) -> Result<Vec<MidOperand>, String> {
        operands
            .iter()
            .map(|operand| self.rewrite_operand(operand))
            .collect()
    }

    fn rewrite_rvalue(&self, rvalue: &MirRValue) -> Result<MidRValue, String> {
        Ok(match rvalue {
            MirRValue::Use(value) => MidRValue::Use(self.rewrite_operand(value)?),
            MirRValue::BinaryOp(op, left, right, ty) => MidRValue::BinaryOp(
                *op,
                self.rewrite_operand(left)?,
                self.rewrite_operand(right)?,
                ty.clone(),
            ),
            MirRValue::UnaryOp(op, operand, ty) => {
                MidRValue::UnaryOp(*op, self.rewrite_operand(operand)?, ty.clone())
            }
            MirRValue::Call { func, args, ret_ty } => MidRValue::Call {
                func: func.clone(),
                args: self.rewrite_operands(args)?,
                ret_ty: ret_ty.clone(),
            },
            MirRValue::VirtualCall {
                receiver,
                base_class,
                vtable_slot,
                args,
                ret_ty,
            } => {
                let lowered_rx = self.rewrite_operand(receiver)?;
                let lowered_args = self.rewrite_operands(args)?;
                let arg_types = lowered_args.iter().map(|op| op.ty.clone()).collect();
                MidRValue::VirtualCall {
                    receiver: lowered_rx,
                    base_class: base_class.clone(),
                    vtable_slot: *vtable_slot,
                    args: lowered_args,
                    arg_types,
                    ret_ty: ret_ty.clone(),
                }
            }
            MirRValue::RuntimeCall {
                func,
                args,
                arg_types,
                ret_ty,
            } => MidRValue::RuntimeCall {
                func: func.clone(),
                args: self.rewrite_operands(args)?,
                arg_types: arg_types.clone(),
                ret_ty: ret_ty.clone(),
            },
            MirRValue::FuncAddr(name) => MidRValue::FuncAddr(name.clone()),
            MirRValue::ClosureCall {
                closure,
                args,
                arg_types,
                ret_ty,
            } => MidRValue::ClosureCall {
                closure: self.rewrite_operand(closure)?,
                args: self.rewrite_operands(args)?,
                arg_types: arg_types.clone(),
                ret_ty: ret_ty.clone(),
            },
            MirRValue::PrintInt(value) => MidRValue::PrintInt(self.rewrite_operand(value)?),
            MirRValue::PrintFloat(value) => MidRValue::PrintFloat(self.rewrite_operand(value)?),
            MirRValue::PrintBool(value) => MidRValue::PrintBool(self.rewrite_operand(value)?),
            MirRValue::PrintStr(value) => MidRValue::PrintStr(self.rewrite_operand(value)?),
            MirRValue::StrFromInt(value) => MidRValue::StrFromInt(self.rewrite_operand(value)?),
            MirRValue::StrFromFloat(value) => MidRValue::StrFromFloat(self.rewrite_operand(value)?),
            MirRValue::StrConcat(left, right) => {
                MidRValue::StrConcat(self.rewrite_operand(left)?, self.rewrite_operand(right)?)
            }
            MirRValue::StringLit(text) => MidRValue::StringLit(text.clone()),
            MirRValue::ImmortalStringLit(text) => MidRValue::ImmortalStringLit(text.clone()),
            MirRValue::StringBuilderAppendLiteral { builder, text } => {
                MidRValue::StringBuilderAppendLiteral {
                    builder: self.rewrite_operand(builder)?,
                    text: text.clone(),
                }
            }
            MirRValue::PowInt(left, right) => {
                MidRValue::PowInt(self.rewrite_operand(left)?, self.rewrite_operand(right)?)
            }
            MirRValue::PowFloat(left, right) => {
                MidRValue::PowFloat(self.rewrite_operand(left)?, self.rewrite_operand(right)?)
            }
        })
    }

    fn rewrite_terminator(&self, term: &MirTerminator) -> Result<MidTerminator, String> {
        Ok(match term {
            MirTerminator::Return(value) => MidTerminator::Return(self.rewrite_operand(value)?),
            MirTerminator::ReturnVoid => MidTerminator::ReturnVoid,
            MirTerminator::Goto(target) => MidTerminator::Goto(*target),
            MirTerminator::Branch {
                cond,
                then_block,
                else_block,
            } => MidTerminator::Branch {
                cond: self.rewrite_operand(cond)?,
                then_block: *then_block,
                else_block: *else_block,
            },
        })
    }

    fn current_value(&self, local: LocalId) -> Result<MidValueId, String> {
        self.value_stacks
            .get(local as usize)
            .and_then(|stack| stack.last())
            .copied()
            .ok_or_else(|| {
                format!(
                    "MidMIR build '{}': missing local %{}",
                    self.source.name, local
                )
            })
    }

    fn new_value(
        &mut self,
        ty: TyKind,
        source_local: Option<LocalId>,
        definition: MidValueDefinition,
    ) -> MidValueId {
        let id = self.values.len() as MidValueId;
        self.values.push(MidValue {
            id,
            ty,
            source_local,
            definition,
        });
        id
    }

    fn new_effect(&mut self, definition: MidEffectDefinition) -> MidEffectId {
        let id = self.effects.len() as MidEffectId;
        self.effects.push(MidEffectValue { id, definition });
        id
    }
}

/// Returns `true` iff a non-float `Div` or `Mod` is statically proven never to trap
/// (`Mod` traps on `% 0` and evaluates `i64::MIN % -1` to `0`; `Div` traps on `/ 0`
/// and `i64::MIN / -1`, per ADR 0014 §4.1.5). Shared by MidMIR and LowMIR effect
/// classification so both IRs thread identical effect tokens.
pub(crate) fn is_safe_const_int_div_mod(
    op: BinaryOp,
    left_const: Option<i64>,
    right_const: Option<i64>,
) -> bool {
    match (op, right_const) {
        (BinaryOp::Mod, Some(divisor)) => divisor != 0,
        (BinaryOp::Div, Some(divisor)) => {
            divisor != 0 && (divisor != -1 || matches!(left_const, Some(lhs) if lhs != i64::MIN))
        }
        _ => false,
    }
}

fn mir_operand_is_float(operand: &MirOperand, locals: &[MirLocal]) -> bool {
    match operand {
        MirOperand::ConstFloat(_) => true,
        MirOperand::Local(id) => locals
            .get(*id as usize)
            .is_some_and(|local| local.ty == TyKind::Float64),
        MirOperand::ConstInt(_) | MirOperand::ConstBool(_) => false,
    }
}

fn mir_operand_const_int(operand: &MirOperand) -> Option<i64> {
    match operand {
        MirOperand::ConstInt(value) => Some(*value),
        _ => None,
    }
}

fn mid_operand_const_int(operand: &MidOperand) -> Option<i64> {
    match operand.kind {
        MidOperandKind::ConstInt(value) => Some(value),
        _ => None,
    }
}

fn effect_for_rvalue(rvalue: &MirRValue, locals: &[MirLocal]) -> MidEffectKind {
    match rvalue {
        MirRValue::BinaryOp(op @ (BinaryOp::Div | BinaryOp::Mod), left, right, _) => {
            if mir_operand_is_float(left, locals)
                || mir_operand_is_float(right, locals)
                || is_safe_const_int_div_mod(
                    *op,
                    mir_operand_const_int(left),
                    mir_operand_const_int(right),
                )
            {
                MidEffectKind::Pure
            } else {
                MidEffectKind::Control
            }
        }
        MirRValue::Use(_)
        | MirRValue::BinaryOp(..)
        | MirRValue::UnaryOp(..)
        | MirRValue::FuncAddr(_) => MidEffectKind::Pure,
        MirRValue::StringLit(_)
        | MirRValue::ImmortalStringLit(_)
        | MirRValue::StrFromInt(_)
        | MirRValue::StrFromFloat(_)
        | MirRValue::StrConcat(..) => MidEffectKind::Allocate,
        MirRValue::PrintInt(_)
        | MirRValue::PrintFloat(_)
        | MirRValue::PrintBool(_)
        | MirRValue::PrintStr(_)
        | MirRValue::StringBuilderAppendLiteral { .. } => MidEffectKind::Write,
        MirRValue::Call { .. }
        | MirRValue::VirtualCall { .. }
        | MirRValue::RuntimeCall { .. }
        | MirRValue::ClosureCall { .. }
        | MirRValue::PowInt(..)
        | MirRValue::PowFloat(..) => MidEffectKind::Unknown,
    }
}

struct MidVerifier<'a> {
    function: &'a MidFunction,
    predecessors: Vec<BTreeSet<BlockId>>,
    successors: Vec<BTreeSet<BlockId>>,
    dominators: Vec<BTreeSet<BlockId>>,
}

impl<'a> MidVerifier<'a> {
    fn new(function: &'a MidFunction) -> Result<Self, String> {
        if function.blocks.is_empty() {
            return Err(Self::error(function, "function has no entry block"));
        }

        let mut predecessors = vec![BTreeSet::new(); function.blocks.len()];
        let mut successors = vec![BTreeSet::new(); function.blocks.len()];
        for (index, block) in function.blocks.iter().enumerate() {
            if block.id as usize != index {
                return Err(Self::error(
                    function,
                    format!("block b{} lives at index {index}", block.id),
                ));
            }
            for target in terminator_successors(&block.terminator) {
                if target as usize >= function.blocks.len() {
                    return Err(Self::error(
                        function,
                        format!("block b{} jumps to missing block b{target}", block.id),
                    ));
                }
                successors[index].insert(target);
                predecessors[target as usize].insert(block.id);
            }
        }
        if !predecessors[0].is_empty() {
            return Err(Self::error(function, "entry block b0 has predecessors"));
        }

        let dominators = compute_mid_dominators(&predecessors);
        let reachable = reachable_blocks(&successors);
        if reachable.len() != function.blocks.len() {
            let missing = (0..function.blocks.len() as BlockId)
                .filter(|block| !reachable.contains(block))
                .collect::<Vec<_>>();
            return Err(Self::error(
                function,
                format!("unreachable blocks: {missing:?}"),
            ));
        }

        Ok(Self {
            function,
            predecessors,
            successors,
            dominators,
        })
    }

    fn verify(&self) -> Result<(), String> {
        self.verify_source_locals()?;
        self.verify_value_table()?;
        self.verify_effect_table()?;
        self.verify_blocks()?;
        Ok(())
    }

    fn verify_source_locals(&self) -> Result<(), String> {
        if self.function.sig.params.len() > self.function.source_locals.len() {
            return self.fail("signature has more parameters than source locals");
        }
        for (index, local) in self.function.source_locals.iter().enumerate() {
            if local.id as usize != index {
                return self.fail(format!(
                    "source local %{} ('{}') lives at index {index}",
                    local.id, local.name
                ));
            }
            if let Some(parameter_ty) = self.function.sig.params.get(index) {
                if *parameter_ty != local.ty {
                    return self.fail(format!(
                        "parameter {index} has type {parameter_ty:?}, but source local %{} has type {:?}",
                        local.id, local.ty
                    ));
                }
            }
        }
        Ok(())
    }

    fn verify_value_table(&self) -> Result<(), String> {
        let mut node_definitions = BTreeMap::<MidValueId, MidValueDefinition>::new();
        let mut initial_locals = HashSet::new();

        for block in &self.function.blocks {
            for param in &block.params {
                self.insert_value_definition(
                    &mut node_definitions,
                    param.value,
                    MidValueDefinition::BlockParam { block: block.id },
                )?;
            }
            for (index, instruction) in block.instructions.iter().enumerate() {
                self.insert_value_definition(
                    &mut node_definitions,
                    instruction.result,
                    MidValueDefinition::Instruction {
                        block: block.id,
                        index,
                    },
                )?;
            }
        }

        for (index, value) in self.function.values.iter().enumerate() {
            if value.id as usize != index {
                return self.fail(format!("value v{} lives at index {index}", value.id));
            }
            match value.definition {
                MidValueDefinition::Parameter { index } => {
                    let Some(local) = value.source_local else {
                        return self.fail(format!("parameter v{} has no source local", value.id));
                    };
                    if index >= self.function.sig.params.len()
                        || local as usize != index
                        || value.ty != self.function.sig.params[index]
                    {
                        return self.fail(format!(
                            "parameter v{} has inconsistent index, local, or type",
                            value.id
                        ));
                    }
                    if !initial_locals.insert(local) {
                        return self
                            .fail(format!("source local %{local} has multiple initial values"));
                    }
                }
                MidValueDefinition::ZeroInit => {
                    let Some(local) = value.source_local else {
                        return self.fail(format!("zero-init v{} has no source local", value.id));
                    };
                    let source = self.source_local(local)?;
                    if (local as usize) < self.function.sig.params.len() || value.ty != source.ty {
                        return self.fail(format!(
                            "zero-init v{} has inconsistent local or type",
                            value.id
                        ));
                    }
                    if !initial_locals.insert(local) {
                        return self
                            .fail(format!("source local %{local} has multiple initial values"));
                    }
                }
                definition => {
                    let actual = node_definitions.remove(&value.id).ok_or_else(|| {
                        Self::error(
                            self.function,
                            format!(
                                "value v{} claims a definition with no defining node",
                                value.id
                            ),
                        )
                    })?;
                    if actual != definition {
                        return self.fail(format!(
                            "value v{} definition mismatch: table {definition:?}, node {actual:?}",
                            value.id
                        ));
                    }
                }
            }
        }
        if let Some((value, _)) = node_definitions.first_key_value() {
            return self.fail(format!("defining node references missing value v{value}"));
        }
        if initial_locals.len() != self.function.source_locals.len() {
            return self.fail("not every source local has exactly one initial SSA value");
        }
        Ok(())
    }

    fn verify_effect_table(&self) -> Result<(), String> {
        if self.function.entry_effect as usize >= self.function.effects.len() {
            return self.fail(format!(
                "entry effect e{} is missing",
                self.function.entry_effect
            ));
        }
        let mut node_definitions = BTreeMap::<MidEffectId, MidEffectDefinition>::new();
        for block in &self.function.blocks {
            if let Some(param) = &block.effect_param {
                self.insert_effect_definition(
                    &mut node_definitions,
                    param.token,
                    MidEffectDefinition::BlockParam { block: block.id },
                )?;
            }
            for (index, instruction) in block.instructions.iter().enumerate() {
                if let Some(flow) = instruction.effect_flow {
                    self.insert_effect_definition(
                        &mut node_definitions,
                        flow.output,
                        MidEffectDefinition::Instruction {
                            block: block.id,
                            index,
                        },
                    )?;
                }
            }
        }

        let mut entry_count = 0;
        for (index, effect) in self.function.effects.iter().enumerate() {
            if effect.id as usize != index {
                return self.fail(format!("effect e{} lives at index {index}", effect.id));
            }
            match effect.definition {
                MidEffectDefinition::Entry => {
                    entry_count += 1;
                    if effect.id != self.function.entry_effect {
                        return self.fail(format!(
                            "entry effect definition is e{}, function names e{}",
                            effect.id, self.function.entry_effect
                        ));
                    }
                }
                definition => {
                    let actual = node_definitions.remove(&effect.id).ok_or_else(|| {
                        Self::error(
                            self.function,
                            format!(
                                "effect e{} claims a definition with no defining node",
                                effect.id
                            ),
                        )
                    })?;
                    if actual != definition {
                        return self.fail(format!(
                            "effect e{} definition mismatch: table {definition:?}, node {actual:?}",
                            effect.id
                        ));
                    }
                }
            }
        }
        if entry_count != 1 {
            return self.fail(format!("expected one entry effect, found {entry_count}"));
        }
        if let Some((effect, _)) = node_definitions.first_key_value() {
            return self.fail(format!("defining node references missing effect e{effect}"));
        }
        Ok(())
    }

    fn verify_blocks(&self) -> Result<(), String> {
        let mut outgoing_effects = vec![self.function.entry_effect; self.function.blocks.len()];
        for block in &self.function.blocks {
            if block.id == 0 {
                if !block.params.is_empty() {
                    return self.fail("entry block must not have value parameters");
                }
                if block.effect_param.is_some() {
                    return self.fail("entry block must not have an effect parameter");
                }
            } else if block.effect_param.is_none() {
                return self.fail(format!(
                    "non-entry block b{} has no effect parameter",
                    block.id
                ));
            }

            self.verify_block_params(block)?;
            let mut current_effect = block
                .effect_param
                .as_ref()
                .map(|param| param.token)
                .unwrap_or(self.function.entry_effect);
            for (index, instruction) in block.instructions.iter().enumerate() {
                self.verify_instruction(block.id, index, instruction)?;
                match (instruction.effect.requires_token(), instruction.effect_flow) {
                    (false, None) => {}
                    (false, Some(_)) => {
                        return self.fail(format!(
                            "pure instruction b{}:{index} carries an effect token",
                            block.id
                        ));
                    }
                    (true, None) => {
                        return self.fail(format!(
                            "effectful instruction b{}:{index} has no effect token",
                            block.id
                        ));
                    }
                    (true, Some(flow)) => {
                        if flow.input != current_effect {
                            return self.fail(format!(
                                "effect chain break at b{}:{index}: expected e{current_effect}, got e{}",
                                block.id, flow.input
                            ));
                        }
                        self.effect(flow.input)?;
                        self.effect(flow.output)?;
                        current_effect = flow.output;
                    }
                }
            }
            outgoing_effects[block.id as usize] = current_effect;
            self.verify_terminator(block)?;
        }

        for block in &self.function.blocks {
            let Some(param) = &block.effect_param else {
                continue;
            };
            self.verify_incoming_predecessors(
                block.id,
                param.incoming.iter().map(|(pred, _)| *pred),
                "effect parameter",
            )?;
            for (pred, token) in &param.incoming {
                self.effect(*token)?;
                if *token != outgoing_effects[*pred as usize] {
                    return self.fail(format!(
                        "effect parameter e{} in b{} receives e{} from b{}, expected e{}",
                        param.token, block.id, token, pred, outgoing_effects[*pred as usize]
                    ));
                }
            }
        }
        Ok(())
    }

    fn verify_block_params(&self, block: &MidBlock) -> Result<(), String> {
        let mut locals = HashSet::new();
        for param in &block.params {
            if param.ty == TyKind::Void {
                return self.fail(format!(
                    "block parameter v{} in b{} cannot have Void type",
                    param.value, block.id
                ));
            }
            let value = self.value(param.value)?;
            let source = self.source_local(param.source_local)?;
            if !locals.insert(param.source_local) {
                return self.fail(format!(
                    "block b{} has duplicate parameter for source local %{}",
                    block.id, param.source_local
                ));
            }
            if value.ty != param.ty
                || value.source_local != Some(param.source_local)
                || source.ty != param.ty
            {
                return self.fail(format!(
                    "block parameter v{} in b{} has inconsistent type or source local",
                    param.value, block.id
                ));
            }
            self.verify_incoming_predecessors(
                block.id,
                param.incoming.iter().map(|(pred, _)| *pred),
                "value parameter",
            )?;
            for (pred, operand) in &param.incoming {
                if !operand.ty.same_runtime_rep(&param.ty) {
                    return self.fail(format!(
                        "block parameter v{} in b{} receives {:?} from b{}, expected {:?}",
                        param.value, block.id, operand.ty, pred, param.ty
                    ));
                }
                self.verify_operand(operand, UseSite::Terminator(*pred))?;
            }
        }
        Ok(())
    }

    fn verify_instruction(
        &self,
        block: BlockId,
        index: usize,
        instruction: &MidInstruction,
    ) -> Result<(), String> {
        let value = self.value(instruction.result)?;
        let source = self.source_local(instruction.source_local)?;
        if value.ty != instruction.ty
            || value.source_local != Some(instruction.source_local)
            || source.ty != instruction.ty
        {
            return self.fail(format!(
                "instruction b{block}:{index} result v{} has inconsistent type or source local",
                instruction.result
            ));
        }
        let expected_effect = effect_for_mid_rvalue(&instruction.rvalue);
        if instruction.effect != expected_effect {
            return self.fail(format!(
                "instruction b{block}:{index} has effect {:?}, expected {expected_effect:?}",
                instruction.effect
            ));
        }
        let site = UseSite::Instruction(block, index);
        self.verify_rvalue(&instruction.rvalue, &instruction.ty, site)
    }

    fn verify_rvalue(
        &self,
        rvalue: &MidRValue,
        result_ty: &TyKind,
        site: UseSite,
    ) -> Result<(), String> {
        match rvalue {
            MidRValue::Use(operand) => {
                // Mirror `LowVerifier::low_copy_compatible`: Semantic MIR copies raw `Int64`
                // handle words (e.g. `DynamicAny` / `mem_load_i64` / synthetic pointer params)
                // into and out of pointer/nullable locals, while still rejecting non-zero
                // integer literals, `Bool`, `Float64`, and `Void` mismatches.
                let raw_word_ptr_copy = (operand.ty == TyKind::Int64
                    && (result_ty.is_pointer() || result_ty.is_nullable())
                    && !matches!(operand.kind, MidOperandKind::ConstInt(v) if v != 0))
                    || ((operand.ty.is_pointer() || operand.ty.is_nullable())
                        && *result_ty == TyKind::Int64);
                if raw_word_ptr_copy {
                    self.verify_operand(operand, site)?;
                } else {
                    self.expect_type(operand, result_ty, site, "use operand")?;
                }
            }
            MidRValue::BinaryOp(op, left, right, ty) => {
                if ty != result_ty {
                    return self.fail(format!(
                        "binary operation annotation {ty:?} does not match result {result_ty:?}"
                    ));
                }
                self.verify_operand(left, site)?;
                self.verify_operand(right, site)?;
                verify_binary_types(*op, &left.ty, &right.ty, result_ty)
                    .map_err(|message| Self::error(self.function, message))?;
            }
            MidRValue::UnaryOp(op, operand, ty) => {
                if ty != result_ty {
                    return self.fail(format!(
                        "unary operation annotation {ty:?} does not match result {result_ty:?}"
                    ));
                }
                self.verify_operand(operand, site)?;
                verify_unary_types(*op, &operand.ty, result_ty)
                    .map_err(|message| Self::error(self.function, message))?;
            }
            MidRValue::Call { args, ret_ty, .. } => {
                self.verify_operands(args, site)?;
                self.expect_result_abi(result_ty, ret_ty, "call")?;
            }
            MidRValue::VirtualCall {
                receiver,
                args,
                arg_types,
                ret_ty,
                ..
            } => {
                self.verify_operand(receiver, site)?;
                if args.len() != arg_types.len() {
                    return self.fail(format!(
                        "virtual call has {} operands but {} argument types",
                        args.len(),
                        arg_types.len()
                    ));
                }
                for (operand, expected) in args.iter().zip(arg_types) {
                    self.verify_operand(operand, site)?;
                    if !abi_compatible(&operand.ty, expected) {
                        return self.fail(format!(
                            "virtual call operand has type {:?}, incompatible with ABI type {expected:?}",
                            operand.ty
                        ));
                    }
                }
                self.expect_result_abi(result_ty, ret_ty, "virtual call")?;
            }
            MidRValue::RuntimeCall {
                args,
                arg_types,
                ret_ty,
                ..
            }
            | MidRValue::ClosureCall {
                args,
                arg_types,
                ret_ty,
                ..
            } => {
                if args.len() != arg_types.len() {
                    return self.fail(format!(
                        "call has {} operands but {} argument types",
                        args.len(),
                        arg_types.len()
                    ));
                }
                for (operand, expected) in args.iter().zip(arg_types) {
                    self.verify_operand(operand, site)?;
                    if !abi_compatible(&operand.ty, expected) {
                        return self.fail(format!(
                            "call operand has type {:?}, incompatible with ABI type {expected:?}",
                            operand.ty
                        ));
                    }
                }
                self.expect_result_abi(result_ty, ret_ty, "call")?;
                if let MidRValue::ClosureCall { closure, .. } = rvalue {
                    self.verify_operand(closure, site)?;
                    if !abi_compatible(&closure.ty, &TyKind::Closure) {
                        return self
                            .fail(format!("closure call receiver has type {:?}", closure.ty));
                    }
                }
            }
            MidRValue::FuncAddr(_) => {
                self.require_type(result_ty, &TyKind::Int64, "function address result")?;
            }
            MidRValue::PrintInt(operand) => {
                self.expect_type(operand, &TyKind::Int64, site, "print operand")?;
                self.require_type(result_ty, &TyKind::Int64, "print result")?;
            }
            MidRValue::PrintFloat(operand) => {
                self.expect_type(operand, &TyKind::Float64, site, "print operand")?;
                self.require_type(result_ty, &TyKind::Int64, "print result")?;
            }
            MidRValue::PrintBool(operand) => {
                self.expect_type(operand, &TyKind::Bool, site, "print operand")?;
                self.require_type(result_ty, &TyKind::Int64, "print result")?;
            }
            MidRValue::PrintStr(operand) => {
                self.expect_type(operand, &TyKind::String, site, "print operand")?;
                self.require_type(result_ty, &TyKind::Int64, "print result")?;
            }
            MidRValue::StrFromInt(operand) => {
                self.expect_type(operand, &TyKind::Int64, site, "string conversion operand")?;
                self.require_type(result_ty, &TyKind::String, "string conversion result")?;
            }
            MidRValue::StrFromFloat(operand) => {
                self.expect_type(operand, &TyKind::Float64, site, "string conversion operand")?;
                self.require_type(result_ty, &TyKind::String, "string conversion result")?;
            }
            MidRValue::StrConcat(left, right) => {
                self.expect_type(left, &TyKind::String, site, "string concat operand")?;
                self.expect_type(right, &TyKind::String, site, "string concat operand")?;
                self.require_type(result_ty, &TyKind::String, "string concat result")?;
            }
            MidRValue::StringLit(_) | MidRValue::ImmortalStringLit(_) => {
                self.require_type(result_ty, &TyKind::String, "string literal result")?;
            }
            MidRValue::StringBuilderAppendLiteral { builder, .. } => {
                self.verify_operand(builder, site)?;
                if !abi_compatible(&builder.ty, &TyKind::String) {
                    return self.fail(format!(
                        "string builder has incompatible type {:?}",
                        builder.ty
                    ));
                }
                if !abi_compatible(result_ty, &builder.ty) {
                    return self.fail(format!(
                        "string builder append result has type {result_ty:?}, builder has {:?}",
                        builder.ty
                    ));
                }
            }
            MidRValue::PowInt(left, right) => {
                self.expect_type(left, &TyKind::Int64, site, "integer power operand")?;
                self.expect_type(right, &TyKind::Int64, site, "integer power operand")?;
                self.require_type(result_ty, &TyKind::Int64, "integer power result")?;
            }
            MidRValue::PowFloat(left, right) => {
                self.verify_operand(left, site)?;
                self.verify_operand(right, site)?;
                if !(left.ty.is_numeric() || left.ty == TyKind::Any)
                    || !(right.ty.is_numeric() || right.ty == TyKind::Any)
                {
                    return self.fail("floating power operands must be numeric");
                }
                self.require_type(result_ty, &TyKind::Float64, "floating power result")?;
            }
            MidRValue::Memory(operation) => self.verify_memory(operation, result_ty, site)?,
        }
        Ok(())
    }

    fn verify_memory(
        &self,
        operation: &MidMemoryOp,
        result_ty: &TyKind,
        site: UseSite,
    ) -> Result<(), String> {
        match operation {
            MidMemoryOp::Load {
                address,
                loaded_ty,
                alias,
            } => {
                self.verify_operand(address, site)?;
                if !is_address_type(&address.ty) {
                    return self.fail(format!("load address has type {:?}", address.ty));
                }
                self.verify_alias(*alias, site)?;
                self.require_type(result_ty, loaded_ty, "load result")?;
            }
            MidMemoryOp::Store {
                address,
                value,
                stored_ty,
                alias,
            } => {
                self.verify_operand(address, site)?;
                if !is_address_type(&address.ty) {
                    return self.fail(format!("store address has type {:?}", address.ty));
                }
                self.verify_alias(*alias, site)?;
                self.expect_type(value, stored_ty, site, "stored value")?;
                if !matches!(result_ty, TyKind::None | TyKind::Void | TyKind::Int64) {
                    return self.fail(format!("store result has invalid type {result_ty:?}"));
                }
            }
            MidMemoryOp::Guard(condition) | MidMemoryOp::Assume(condition) => {
                self.verify_operand(condition, site)?;
                if condition.ty != TyKind::Bool {
                    return self.fail(format!(
                        "memory condition has type {:?}, expected Bool",
                        condition.ty
                    ));
                }
                if !matches!(result_ty, TyKind::None | TyKind::Void | TyKind::Int64) {
                    return self.fail(format!("guard result has invalid type {result_ty:?}"));
                }
            }
        }
        Ok(())
    }

    fn verify_alias(&self, alias: MidAliasClass, site: UseSite) -> Result<(), String> {
        match alias {
            MidAliasClass::Unknown => Ok(()),
            MidAliasClass::Stack(local) => {
                self.source_local(local)?;
                Ok(())
            }
            MidAliasClass::ContainerData(value) => {
                let value = self.value(value)?;
                if !matches!(
                    value.ty,
                    TyKind::List(_)
                        | TyKind::Tuple
                        | TyKind::Dict
                        | TyKind::Vector
                        | TyKind::Tensor
                ) {
                    return self.fail(format!(
                        "container alias references v{} of type {:?}",
                        value.id, value.ty
                    ));
                }
                if !self.value_dominates(value, site) {
                    return self.fail(format!(
                        "container alias v{} does not dominate {}",
                        value.id,
                        site.display()
                    ));
                }
                Ok(())
            }
            MidAliasClass::TaskFrame(value) => {
                let value = self.value(value)?;
                if value.ty != TyKind::Task {
                    return self.fail(format!(
                        "task-frame alias references v{} of type {:?}",
                        value.id, value.ty
                    ));
                }
                if !self.value_dominates(value, site) {
                    return self.fail(format!(
                        "task-frame alias v{} does not dominate {}",
                        value.id,
                        site.display()
                    ));
                }
                Ok(())
            }
        }
    }

    fn verify_terminator(&self, block: &MidBlock) -> Result<(), String> {
        let site = UseSite::Terminator(block.id);
        match &block.terminator {
            MidTerminator::Return(operand) => {
                self.verify_operand(operand, site)?;
                let ret_ty = &self.function.sig.return_ty;
                let bool_mismatch = (operand.ty == TyKind::Bool) != (*ret_ty == TyKind::Bool);
                let valid = if *ret_ty == TyKind::Void || bool_mismatch {
                    false
                } else if *ret_ty == TyKind::Float64 {
                    operand.ty == TyKind::Float64
                } else if matches!(ret_ty, TyKind::Nullable(inner) if !inner.is_pointer()) {
                    operand.ty == *ret_ty
                        || matches!(operand.ty, TyKind::Int64 | TyKind::Any | TyKind::None)
                } else {
                    abi_compatible(&operand.ty, ret_ty)
                };
                if !valid {
                    return self.fail(format!(
                        "return in b{} has type {:?}, function returns {:?}",
                        block.id, operand.ty, self.function.sig.return_ty
                    ));
                }
            }
            MidTerminator::ReturnVoid => {
                // `TyKind::None` lowers to a non-void `i64` return ABI in both backends,
                // so only `TyKind::Void` may terminate with `ReturnVoid` (ADR 0014 §4.1).
                if self.function.sig.return_ty != TyKind::Void {
                    return self.fail(format!(
                        "void return in b{} for function returning {:?}",
                        block.id, self.function.sig.return_ty
                    ));
                }
            }
            MidTerminator::Goto(target) => self.verify_cfg_edge(block.id, *target)?,
            MidTerminator::Branch {
                cond,
                then_block,
                else_block,
            } => {
                self.verify_operand(cond, site)?;
                if cond.ty != TyKind::Bool {
                    return self.fail(format!(
                        "branch condition has type {:?}, expected Bool",
                        cond.ty
                    ));
                }
                self.verify_cfg_edge(block.id, *then_block)?;
                self.verify_cfg_edge(block.id, *else_block)?;
            }
        }
        Ok(())
    }

    fn verify_cfg_edge(&self, from: BlockId, to: BlockId) -> Result<(), String> {
        if !self.successors[from as usize].contains(&to) {
            return self.fail(format!("missing CFG edge b{from} -> b{to}"));
        }
        Ok(())
    }

    fn verify_operands(&self, operands: &[MidOperand], site: UseSite) -> Result<(), String> {
        for operand in operands {
            self.verify_operand(operand, site)?;
        }
        Ok(())
    }

    fn verify_operand(&self, operand: &MidOperand, site: UseSite) -> Result<(), String> {
        if operand.ty == TyKind::Void {
            return self.fail(format!("void operand cannot be used at {}", site.display()));
        }
        match operand.kind {
            MidOperandKind::Value(value_id) => {
                let value = self.value(value_id)?;
                if value.ty != operand.ty {
                    return self.fail(format!(
                        "operand v{value_id} claims type {:?}, value table has {:?}",
                        operand.ty, value.ty
                    ));
                }
                if !self.value_dominates(value, site) {
                    return self.fail(format!(
                        "value v{value_id} does not dominate its use at {}",
                        site.display()
                    ));
                }
            }
            MidOperandKind::ConstInt(_) if operand.ty != TyKind::Int64 => {
                return self.fail(format!("integer constant claims type {:?}", operand.ty));
            }
            MidOperandKind::ConstFloat(_) if operand.ty != TyKind::Float64 => {
                return self.fail(format!("float constant claims type {:?}", operand.ty));
            }
            MidOperandKind::ConstBool(_) if operand.ty != TyKind::Bool => {
                return self.fail(format!("boolean constant claims type {:?}", operand.ty));
            }
            _ => {}
        }
        Ok(())
    }

    fn value_dominates(&self, value: &MidValue, site: UseSite) -> bool {
        match value.definition {
            MidValueDefinition::Parameter { .. } | MidValueDefinition::ZeroInit => true,
            MidValueDefinition::BlockParam { block } => {
                self.dominators[site.block() as usize].contains(&block)
            }
            MidValueDefinition::Instruction { block, index } => {
                if block == site.block() {
                    match site {
                        UseSite::Instruction(_, use_index) => index < use_index,
                        UseSite::Terminator(_) => true,
                    }
                } else {
                    self.dominators[site.block() as usize].contains(&block)
                }
            }
        }
    }

    fn verify_incoming_predecessors(
        &self,
        block: BlockId,
        incoming: impl Iterator<Item = BlockId>,
        kind: &str,
    ) -> Result<(), String> {
        let incoming = incoming.collect::<Vec<_>>();
        let unique = incoming.iter().copied().collect::<BTreeSet<_>>();
        if unique.len() != incoming.len() {
            return self.fail(format!("{kind} in b{block} has duplicate incoming edges"));
        }
        if unique != self.predecessors[block as usize] {
            return self.fail(format!(
                "{kind} in b{block} has incoming predecessors {unique:?}, expected {:?}",
                self.predecessors[block as usize]
            ));
        }
        Ok(())
    }

    fn insert_value_definition(
        &self,
        definitions: &mut BTreeMap<MidValueId, MidValueDefinition>,
        value: MidValueId,
        definition: MidValueDefinition,
    ) -> Result<(), String> {
        if definitions.insert(value, definition).is_some() {
            return self.fail(format!("value v{value} has multiple defining nodes"));
        }
        Ok(())
    }

    fn insert_effect_definition(
        &self,
        definitions: &mut BTreeMap<MidEffectId, MidEffectDefinition>,
        effect: MidEffectId,
        definition: MidEffectDefinition,
    ) -> Result<(), String> {
        if definitions.insert(effect, definition).is_some() {
            return self.fail(format!("effect e{effect} has multiple defining nodes"));
        }
        Ok(())
    }

    fn value(&self, value: MidValueId) -> Result<&MidValue, String> {
        self.function.values.get(value as usize).ok_or_else(|| {
            Self::error(
                self.function,
                format!("reference to missing value v{value}"),
            )
        })
    }

    fn effect(&self, effect: MidEffectId) -> Result<&MidEffectValue, String> {
        self.function.effects.get(effect as usize).ok_or_else(|| {
            Self::error(
                self.function,
                format!("reference to missing effect e{effect}"),
            )
        })
    }

    fn source_local(&self, local: LocalId) -> Result<&MirLocal, String> {
        self.function
            .source_locals
            .get(local as usize)
            .ok_or_else(|| {
                Self::error(
                    self.function,
                    format!("reference to missing source local %{local}"),
                )
            })
    }

    fn expect_type(
        &self,
        operand: &MidOperand,
        expected: &TyKind,
        site: UseSite,
        context: &str,
    ) -> Result<(), String> {
        self.verify_operand(operand, site)?;
        if matches!(operand.kind, MidOperandKind::ConstInt(0))
            && (expected.is_nullable() || expected.is_pointer())
        {
            return Ok(());
        }
        self.require_type(&operand.ty, expected, context)
    }

    fn require_type(
        &self,
        actual: &TyKind,
        expected: &TyKind,
        context: &str,
    ) -> Result<(), String> {
        if !mid_value_type_compatible(actual, expected) {
            return self.fail(format!(
                "{context} has type {actual:?}, expected {expected:?}"
            ));
        }
        Ok(())
    }

    fn expect_result_abi(
        &self,
        result: &TyKind,
        declared: &TyKind,
        context: &str,
    ) -> Result<(), String> {
        if *declared == TyKind::Void && *result == TyKind::Int64 {
            return Ok(());
        }
        if !abi_compatible(result, declared) {
            return self.fail(format!(
                "{context} result has type {result:?}, incompatible with declared {declared:?}"
            ));
        }
        Ok(())
    }

    fn fail<T>(&self, message: impl Into<String>) -> Result<T, String> {
        Err(Self::error(self.function, message))
    }

    fn error(function: &MidFunction, message: impl Into<String>) -> String {
        format!("MidMIR verify '{}': {}", function.name, message.into())
    }
}

#[derive(Debug, Clone, Copy)]
enum UseSite {
    Instruction(BlockId, usize),
    Terminator(BlockId),
}

impl UseSite {
    fn block(self) -> BlockId {
        match self {
            Self::Instruction(block, _) | Self::Terminator(block) => block,
        }
    }

    fn display(self) -> String {
        match self {
            Self::Instruction(block, index) => format!("b{block}:{index}"),
            Self::Terminator(block) => format!("b{block} terminator"),
        }
    }
}

fn terminator_successors(terminator: &MidTerminator) -> Vec<BlockId> {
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

fn reachable_blocks(successors: &[BTreeSet<BlockId>]) -> BTreeSet<BlockId> {
    let mut reachable = BTreeSet::new();
    let mut work = vec![0];
    while let Some(block) = work.pop() {
        if reachable.insert(block) {
            work.extend(successors[block as usize].iter().copied());
        }
    }
    reachable
}

fn compute_mid_dominators(predecessors: &[BTreeSet<BlockId>]) -> Vec<BTreeSet<BlockId>> {
    let all = (0..predecessors.len() as BlockId).collect::<BTreeSet<_>>();
    let mut dominators = vec![all.clone(); predecessors.len()];
    dominators[0] = BTreeSet::from([0]);
    let mut changed = true;
    while changed {
        changed = false;
        for block in 1..predecessors.len() as BlockId {
            let mut next = all.clone();
            for predecessor in &predecessors[block as usize] {
                next = next
                    .intersection(&dominators[*predecessor as usize])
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
    dominators
}

fn effect_for_mid_rvalue(rvalue: &MidRValue) -> MidEffectKind {
    match rvalue {
        MidRValue::BinaryOp(op @ (BinaryOp::Div | BinaryOp::Mod), left, right, _) => {
            if left.ty == TyKind::Float64
                || right.ty == TyKind::Float64
                || is_safe_const_int_div_mod(
                    *op,
                    mid_operand_const_int(left),
                    mid_operand_const_int(right),
                )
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

fn verify_binary_types(
    op: BinaryOp,
    left: &TyKind,
    right: &TyKind,
    result: &TyKind,
) -> Result<(), String> {
    use BinaryOp::*;
    let valid = match op {
        Add | Sub | Mul | Div | Mod | Pow => {
            (left.is_numeric() || *left == TyKind::Any)
                && (right.is_numeric() || *right == TyKind::Any)
                && (result.is_numeric() || *result == TyKind::Any)
        }
        BitAnd | BitOr | BitXor | Shl | Shr => {
            matches!(left, TyKind::Int64 | TyKind::Any)
                && matches!(right, TyKind::Int64 | TyKind::Any)
                && matches!(result, TyKind::Int64 | TyKind::Any)
        }
        And | Or => {
            (*left == TyKind::Bool || *left == TyKind::Any)
                && (*right == TyKind::Bool || *right == TyKind::Any)
                && *result == TyKind::Bool
        }
        Eq | Ne | StrictEq => {
            *result == TyKind::Bool
                && (left == right
                    || (left.is_numeric() && right.is_numeric())
                    || left.same_runtime_rep(right)
                    || matches!(left, TyKind::Nullable(inner) if **inner == *right)
                    || matches!(right, TyKind::Nullable(inner) if **inner == *left)
                    || ((left.is_pointer() || left.is_nullable())
                        && matches!(right, TyKind::None | TyKind::Int64))
                    || ((right.is_pointer() || right.is_nullable())
                        && matches!(left, TyKind::None | TyKind::Int64))
                    || (*left == TyKind::Any && is_i64_abi_type(right))
                    || (*right == TyKind::Any && is_i64_abi_type(left)))
        }
        Lt | Gt | Le | Ge => {
            *result == TyKind::Bool
                && (left.is_numeric() || *left == TyKind::Any)
                && (right.is_numeric() || *right == TyKind::Any)
        }
    };
    if valid {
        Ok(())
    } else {
        Err(format!(
            "binary operation {op:?} has invalid types {left:?}, {right:?} -> {result:?}"
        ))
    }
}

fn verify_unary_types(op: UnaryOp, operand: &TyKind, result: &TyKind) -> Result<(), String> {
    let valid = match op {
        UnaryOp::Neg => (operand.is_numeric() || *operand == TyKind::Any) && result == operand,
        UnaryOp::Not => {
            (*operand == TyKind::Bool || *operand == TyKind::Any) && *result == TyKind::Bool
        }
        UnaryOp::BitNot => {
            matches!(operand, TyKind::Int64 | TyKind::Any)
                && matches!(result, TyKind::Int64 | TyKind::Any)
        }
    };
    if valid {
        Ok(())
    } else {
        Err(format!(
            "unary operation {op:?} has invalid types {operand:?} -> {result:?}"
        ))
    }
}

fn mid_value_type_compatible(actual: &TyKind, expected: &TyKind) -> bool {
    let actual_scalar_nullable = matches!(actual, TyKind::Nullable(inner) if !inner.is_pointer());
    let expected_scalar_nullable =
        matches!(expected, TyKind::Nullable(inner) if !inner.is_pointer());
    actual == expected
        || actual.same_runtime_rep(expected)
        || (actual_scalar_nullable && *expected == TyKind::Int64)
        || (*actual == TyKind::Int64 && expected_scalar_nullable)
}

fn abi_compatible(actual: &TyKind, expected: &TyKind) -> bool {
    actual == expected
        || actual.same_runtime_rep(expected)
        || (is_i64_abi_type(actual) && is_i64_abi_type(expected))
}

fn is_i64_abi_type(ty: &TyKind) -> bool {
    matches!(
        ty,
        TyKind::Int64
            | TyKind::Bool
            | TyKind::None
            | TyKind::Any
            | TyKind::Object
            | TyKind::Class(_)
            | TyKind::Enum(_)
            | TyKind::List(_)
            | TyKind::Nullable(_)
    ) || ty.is_pointer()
}

fn is_address_type(ty: &TyKind) -> bool {
    match ty {
        TyKind::Int64 | TyKind::Object | TyKind::Class(_) | TyKind::Enum(_) | TyKind::List(_) => {
            true
        }
        TyKind::Nullable(inner) => is_address_type(inner),
        other => other.is_pointer(),
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::*;
    use crate::mir::{MirBlock, MirFuncSig};

    fn local(id: LocalId, name: &str, ty: TyKind) -> MirLocal {
        MirLocal {
            id,
            name: name.to_string(),
            ty,
        }
    }

    fn block(id: BlockId, stmts: Vec<MirStmt>, terminator: MirTerminator) -> MirBlock {
        MirBlock {
            id,
            stmts,
            terminator: Some(terminator),
        }
    }

    fn function(
        name: &str,
        params: Vec<TyKind>,
        return_ty: TyKind,
        locals: Vec<MirLocal>,
        blocks: Vec<MirBlock>,
    ) -> MirFunction {
        MirFunction {
            name: name.to_string(),
            sig: MirFuncSig { params, return_ty },
            locals,
            blocks,
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        }
    }

    fn scalar_function() -> MirFunction {
        function(
            "scalar",
            vec![TyKind::Int64],
            TyKind::Int64,
            vec![local(0, "x", TyKind::Int64), local(1, "sum", TyKind::Int64)],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    1,
                    MirRValue::BinaryOp(
                        BinaryOp::Add,
                        MirOperand::Local(0),
                        MirOperand::ConstInt(1),
                        TyKind::Int64,
                    ),
                )],
                MirTerminator::Return(MirOperand::Local(1)),
            )],
        )
    }

    fn branch_function() -> MirFunction {
        function(
            "branch_phi",
            vec![TyKind::Bool],
            TyKind::Int64,
            vec![
                local(0, "cond", TyKind::Bool),
                local(1, "result", TyKind::Int64),
            ],
            vec![
                block(
                    0,
                    vec![],
                    MirTerminator::Branch {
                        cond: MirOperand::Local(0),
                        then_block: 1,
                        else_block: 2,
                    },
                ),
                block(
                    1,
                    vec![MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(11)))],
                    MirTerminator::Goto(3),
                ),
                block(
                    2,
                    vec![MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(22)))],
                    MirTerminator::Goto(3),
                ),
                block(3, vec![], MirTerminator::Return(MirOperand::Local(1))),
            ],
        )
    }

    fn mixed_vector_loop_function() -> MirFunction {
        function(
            "mixed_vector_loop",
            vec![TyKind::Vector, TyKind::Int64],
            TyKind::Int64,
            vec![
                local(0, "vector", TyKind::Vector),
                local(1, "stop", TyKind::Int64),
                local(2, "index", TyKind::Int64),
                local(3, "sum", TyKind::Int64),
                local(4, "condition", TyKind::Bool),
                local(5, "element", TyKind::Int64),
                local(6, "next_sum", TyKind::Int64),
                local(7, "next_index", TyKind::Int64),
            ],
            vec![
                block(
                    0,
                    vec![
                        MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(0))),
                        MirStmt::Assign(3, MirRValue::Use(MirOperand::ConstInt(0))),
                    ],
                    MirTerminator::Goto(1),
                ),
                block(
                    1,
                    vec![MirStmt::Assign(
                        4,
                        MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(2),
                            MirOperand::Local(1),
                            TyKind::Bool,
                        ),
                    )],
                    MirTerminator::Branch {
                        cond: MirOperand::Local(4),
                        then_block: 2,
                        else_block: 3,
                    },
                ),
                block(
                    2,
                    vec![
                        MirStmt::Assign(
                            5,
                            MirRValue::Call {
                                func: "vector_get".to_string(),
                                args: vec![MirOperand::Local(0), MirOperand::Local(2)],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            6,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(3),
                                MirOperand::Local(5),
                                TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(6))),
                        MirStmt::Assign(
                            7,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(2),
                                MirOperand::ConstInt(1),
                                TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(7))),
                    ],
                    MirTerminator::Goto(1),
                ),
                block(3, vec![], MirTerminator::Return(MirOperand::Local(3))),
            ],
        )
    }

    #[test]
    fn builds_and_verifies_pure_scalar_ssa() {
        let mid = MidFunction::from_mir(&scalar_function()).expect("scalar MidMIR");
        mid.verify().expect("valid scalar MidMIR");
        assert_eq!(mid.blocks[0].instructions.len(), 1);
        assert!(mid.blocks[0].effect_param.is_none());
        assert!(mid.blocks[0].instructions[0].effect_flow.is_none());
    }

    #[test]
    fn builds_mixed_vector_and_scalar_loop_without_scalar_eligibility_filter() {
        let mid = MidFunction::from_mir(&mixed_vector_loop_function()).expect("loop MidMIR");
        mid.verify().expect("valid mixed MidMIR");

        let header = &mid.blocks[1];
        assert!(header.params.iter().any(|param| param.source_local == 2));
        assert!(header.params.iter().any(|param| param.source_local == 3));
        assert_eq!(header.effect_param.as_ref().unwrap().incoming.len(), 2);
        assert_eq!(mid.values[0].ty, TyKind::Vector);
    }

    #[test]
    fn branch_merge_has_complete_typed_phi_incoming_edges() {
        let mid = MidFunction::from_mir(&branch_function()).expect("branch MidMIR");
        let result = mid.blocks[3]
            .params
            .iter()
            .find(|param| param.source_local == 1)
            .expect("result phi");
        assert_eq!(result.ty, TyKind::Int64);
        assert_eq!(
            result
                .incoming
                .iter()
                .map(|(predecessor, _)| *predecessor)
                .collect::<BTreeSet<_>>(),
            BTreeSet::from([1, 2])
        );
        mid.verify().expect("valid branch MidMIR");
    }

    #[test]
    fn verifier_rejects_incomplete_phi_incoming_edges() {
        let mut mid = MidFunction::from_mir(&branch_function()).expect("branch MidMIR");
        let phi = mid.blocks[3]
            .params
            .iter_mut()
            .find(|param| param.source_local == 1)
            .expect("result phi");
        phi.incoming.pop();

        let error = mid.verify().expect_err("missing phi edge must fail");
        assert!(error.contains("incoming predecessors"), "{error}");
    }

    #[test]
    fn verifier_rejects_invalid_cfg_target() {
        let mut mid = MidFunction::from_mir(&branch_function()).expect("branch MidMIR");
        mid.blocks[0].terminator = MidTerminator::Goto(99);

        let error = mid.verify().expect_err("invalid CFG target must fail");
        assert!(error.contains("missing block b99"), "{error}");
    }

    #[test]
    fn verifier_rejects_operand_type_mismatch() {
        let mut mid = MidFunction::from_mir(&scalar_function()).expect("scalar MidMIR");
        mid.blocks[0].instructions[0].rvalue = MidRValue::Use(MidOperand {
            ty: TyKind::Bool,
            kind: MidOperandKind::ConstBool(true),
        });

        let error = mid.verify().expect_err("invalid type must fail");
        assert!(error.contains("expected Int64"), "{error}");
    }

    #[test]
    fn verifier_rejects_non_dominating_value_use() {
        let mut mid = MidFunction::from_mir(&branch_function()).expect("branch MidMIR");
        let value_from_b2 = mid
            .values
            .iter()
            .find(|value| {
                matches!(
                    value.definition,
                    MidValueDefinition::Instruction { block: 2, .. }
                )
            })
            .expect("b2 value");
        mid.blocks[1].instructions[0].rvalue =
            MidRValue::Use(MidOperand::value(value_from_b2.id, value_from_b2.ty.clone()));

        let error = mid.verify().expect_err("non-dominating use must fail");
        assert!(error.contains("does not dominate"), "{error}");
    }

    #[test]
    fn verifier_rejects_broken_effect_chain() {
        let mut mid = MidFunction::from_mir(&mixed_vector_loop_function()).expect("loop MidMIR");
        let call = mid.blocks[2]
            .instructions
            .iter_mut()
            .find(|instruction| instruction.effect.requires_token())
            .expect("effectful call");
        let flow = call.effect_flow.as_mut().expect("call effect flow");
        flow.input = flow.output;

        let error = mid.verify().expect_err("broken effect chain must fail");
        assert!(error.contains("effect chain break"), "{error}");
    }

    #[test]
    fn verifier_accepts_nullable_nominal_class_list_and_any_comparisons() {
        let node_ty = TyKind::Class("Node".to_string());
        let opt_node_ty = TyKind::nullable(node_ty.clone());
        let list_int_ty = TyKind::list_of(TyKind::Int64);
        let list_any_ty = TyKind::untyped_list();

        let mir = function(
            "nullable_and_class_check",
            vec![opt_node_ty.clone(), list_int_ty.clone(), TyKind::Any],
            list_any_ty.clone(),
            vec![
                local(0, "p", opt_node_ty),
                local(1, "xs", list_int_ty),
                local(2, "any_v", TyKind::Any),
                local(3, "is_non_null", TyKind::Bool),
                local(4, "any_eq", TyKind::Bool),
                local(5, "unwrapped", node_ty),
                local(6, "erased_obj", TyKind::Object),
                local(7, "out", list_any_ty),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Ne,
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            TyKind::Bool,
                        ),
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::BinaryOp(
                            BinaryOp::Eq,
                            MirOperand::Local(2),
                            MirOperand::ConstInt(7),
                            TyKind::Bool,
                        ),
                    ),
                    MirStmt::Assign(5, MirRValue::Use(MirOperand::Local(0))),
                    MirStmt::Assign(6, MirRValue::Use(MirOperand::Local(5))),
                    MirStmt::Assign(7, MirRValue::Use(MirOperand::Local(1))),
                ],
                MirTerminator::Return(MirOperand::Local(7)),
            )],
        );

        let mid = MidFunction::from_mir(&mir).expect("valid Milestone 1B MidMIR");
        mid.verify().expect("MidVerifier accepts Milestone 1B types");
    }

    #[test]
    fn unassigned_locals_use_zero_init_and_void_operands_are_rejected() {
        let mir = function(
            "zero_init_and_void",
            vec![],
            TyKind::Void,
            vec![local(0, "x", TyKind::Int64), local(1, "v", TyKind::Void)],
            vec![block(0, vec![], MirTerminator::ReturnVoid)],
        );
        let mut mid = MidFunction::from_mir(&mir).expect("valid MidMIR");
        assert_eq!(mid.values[0].definition, MidValueDefinition::ZeroInit);
        assert_eq!(mid.values[1].definition, MidValueDefinition::ZeroInit);

        mid.blocks[0].terminator =
            MidTerminator::Return(MidOperand::value(mid.values[1].id, TyKind::Void));
        let err = mid.verify().expect_err("void operand must be rejected");
        assert!(err.contains("void operand"), "{err}");
    }

    #[test]
    fn verifier_enforces_strict_bool_conditions_and_return_contracts() {
        // Branch condition rejects `Any`.
        let mut mid = MidFunction::from_mir(&function(
            "any_branch",
            vec![TyKind::Any],
            TyKind::Void,
            vec![local(0, "c", TyKind::Any)],
            vec![
                block(0, vec![], MirTerminator::Goto(1)),
                block(1, vec![], MirTerminator::ReturnVoid),
            ],
        ))
        .expect("base MidMIR");
        mid.blocks[0].terminator = MidTerminator::Branch {
            cond: MidOperand::value(0, TyKind::Any),
            then_block: 1,
            else_block: 1,
        };
        let err = mid.verify().expect_err("Any branch condition must fail");
        assert!(err.contains("branch condition"), "{err}");

        // Guard condition rejects `Any`.
        let mut guard_mid = MidFunction::from_mir(&function(
            "any_guard",
            vec![TyKind::Any],
            TyKind::Void,
            vec![local(0, "c", TyKind::Any), local(1, "g", TyKind::Int64)],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "placeholder".into(),
                        args: vec![],
                        arg_types: vec![],
                        ret_ty: TyKind::Int64,
                    },
                )],
                MirTerminator::ReturnVoid,
            )],
        ))
        .expect("guard base");
        guard_mid.blocks[0].instructions[0].rvalue =
            MidRValue::Memory(MidMemoryOp::Guard(MidOperand::value(0, TyKind::Any)));
        guard_mid.blocks[0].instructions[0].effect = MidEffectKind::Control;
        let err = guard_mid.verify().expect_err("Any guard must fail");
        assert!(err.contains("memory condition"), "{err}");

        // `ReturnVoid` is rejected for `TyKind::None`, while explicit `Return` passes.
        let none_void = function(
            "none_ret_void",
            vec![],
            TyKind::None,
            vec![],
            vec![block(0, vec![], MirTerminator::ReturnVoid)],
        );
        let err = MidFunction::from_mir(&none_void).expect_err("ReturnVoid on None must fail");
        assert!(err.contains("void return"), "{err}");

        let none_ok = function(
            "none_ret_val",
            vec![],
            TyKind::None,
            vec![local(0, "tmp", TyKind::None)],
            vec![block(0, vec![], MirTerminator::Return(MirOperand::Local(0)))],
        );
        MidFunction::from_mir(&none_ok).expect("Return(ZeroInit: None) must succeed");

        // `Bool <-> Int64` mismatch on `Return` is rejected.
        let bad_bool_ret = function(
            "int_from_bool",
            vec![],
            TyKind::Bool,
            vec![],
            vec![block(
                0,
                vec![],
                MirTerminator::Return(MirOperand::ConstInt(1)),
            )],
        );
        assert!(MidFunction::from_mir(&bad_bool_ret).is_err());

        let bad_int_ret = function(
            "bool_from_int",
            vec![],
            TyKind::Int64,
            vec![],
            vec![block(
                0,
                vec![],
                MirTerminator::Return(MirOperand::ConstBool(true)),
            )],
        );
        assert!(MidFunction::from_mir(&bad_int_ret).is_err());

        // `Use` of an `Int64` handle local (or null `ConstInt(0)`) into pointer locals is
        // permitted (matching `LowVerifier::low_copy_compatible`), while non-zero integer
        // literals remain rejected.
        let raw_ptr_copy = function(
            "raw_ptr_copy",
            vec![TyKind::Int64],
            TyKind::Void,
            vec![
                local(0, "raw", TyKind::Int64),
                local(1, "node", TyKind::Class("Node".into())),
                local(2, "xs", TyKind::list_of(TyKind::Int64)),
                local(3, "null_node", TyKind::Class("Node".into())),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(1, MirRValue::Use(MirOperand::Local(0))),
                    MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(0))),
                    MirStmt::Assign(3, MirRValue::Use(MirOperand::ConstInt(0))),
                ],
                MirTerminator::ReturnVoid,
            )],
        );
        MidFunction::from_mir(&raw_ptr_copy).expect("Int64 handle copy into pointer must succeed");
        let nonzero_ptr_lit = function(
            "nonzero_ptr_lit",
            vec![],
            TyKind::Void,
            vec![local(0, "node", TyKind::Class("Node".into()))],
            vec![block(
                0,
                vec![MirStmt::Assign(0, MirRValue::Use(MirOperand::ConstInt(1)))],
                MirTerminator::ReturnVoid,
            )],
        );
        assert!(MidFunction::from_mir(&nonzero_ptr_lit).is_err());
    }

    #[test]
    fn trapping_int_div_mod_carry_control_effect_while_safe_ones_stay_pure() {
        let mir = function(
            "div_effects",
            vec![TyKind::Int64, TyKind::Int64],
            TyKind::Int64,
            vec![
                local(0, "x", TyKind::Int64),
                local(1, "y", TyKind::Int64),
                local(2, "trap_div", TyKind::Int64),
                local(3, "trap_mod", TyKind::Int64),
                local(4, "safe_div", TyKind::Int64),
                local(5, "safe_mod_neg1", TyKind::Int64),
                local(6, "safe_fdiv", TyKind::Float64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        2,
                        MirRValue::BinaryOp(
                            BinaryOp::Div,
                            MirOperand::Local(0),
                            MirOperand::Local(1),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Mod,
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::BinaryOp(
                            BinaryOp::Div,
                            MirOperand::Local(0),
                            MirOperand::ConstInt(2),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        5,
                        MirRValue::BinaryOp(
                            BinaryOp::Mod,
                            MirOperand::Local(0),
                            MirOperand::ConstInt(-1),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        6,
                        MirRValue::BinaryOp(
                            BinaryOp::Div,
                            MirOperand::ConstFloat(1.0),
                            MirOperand::ConstFloat(0.0),
                            TyKind::Float64,
                        ),
                    ),
                ],
                MirTerminator::Return(MirOperand::Local(4)),
            )],
        );
        let mid = MidFunction::from_mir(&mir).expect("valid MidMIR");
        let insns = &mid.blocks[0].instructions;
        assert_eq!(insns[0].effect, MidEffectKind::Control);
        assert!(insns[0].effect_flow.is_some());
        assert_eq!(insns[1].effect, MidEffectKind::Control);
        assert!(insns[1].effect_flow.is_some());
        assert_eq!(insns[2].effect, MidEffectKind::Pure);
        assert!(insns[2].effect_flow.is_none());
        assert_eq!(insns[3].effect, MidEffectKind::Pure);
        assert!(insns[3].effect_flow.is_none());
        assert_eq!(insns[4].effect, MidEffectKind::Pure);
        assert!(insns[4].effect_flow.is_none());
    }

    #[test]
    fn skips_void_locals_during_block_param_placement_across_merges() {
        let mir = MirFunction {
            name: "void_anchor_in_loop".into(),
            sig: MirFuncSig {
                params: vec![TyKind::Bool],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                local(0, "cond", TyKind::Bool),
                local(1, "void_anchor", TyKind::Void),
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
                    stmts: vec![MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_noop".into(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Void,
                        },
                    )],
                    terminator: Some(MirTerminator::Goto(2)),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::ConstInt(7))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let mid = MidFunction::from_mir(&mir).expect("Void anchor must not trigger phi error");
        assert!(mid.blocks.iter().all(|block| block.params.is_empty()));
        mid.verify().expect("valid MidMIR");
    }
}
