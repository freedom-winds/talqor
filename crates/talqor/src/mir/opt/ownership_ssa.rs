//! Per-value ownership facts for persistent SSA MidMIR.
//!
//! This analysis is deliberately conservative: `Immortal` is represented in
//! the lattice but is not inferred until the runtime has a non-allocating
//! static-string representation. That prevents an optimization fact from
//! getting ahead of the executable ABI.

use std::collections::HashMap;

use crate::hir::TyKind;
use crate::mir::mid::{
    MidFunction, MidOperand, MidOperandKind, MidRValue, MidTerminator, MidValueDefinition,
    MidValueId,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OwnershipState {
    Owned,
    Borrowed,
    Consumed,
    Immortal,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OwnershipValueFact {
    pub value: MidValueId,
    pub state: OwnershipState,
    pub consumed_at: Option<(u32, usize)>,
    pub escapes: bool,
    pub immortal_candidate: bool,
}

#[derive(Debug, Clone, Default)]
pub struct OwnershipSsa {
    pub facts: HashMap<MidValueId, OwnershipValueFact>,
}

impl OwnershipSsa {
    pub fn analyze(function: &MidFunction) -> Result<Self, String> {
        let mut analysis = Self::default();
        for value in &function.values {
            if !is_arc_pointer(&value.ty) {
                continue;
            }
            let state = match value.definition {
                // `ZeroInit` represents deterministic all-zero bits (null `0` for
                // pointers). Keep it conservatively `Borrowed` until 3B introduces
                // the full ADR 0014 product lattice with `Null`/`Leaf`.
                MidValueDefinition::Parameter { .. } | MidValueDefinition::ZeroInit => {
                    OwnershipState::Borrowed
                }
                MidValueDefinition::BlockParam { .. } => OwnershipState::Borrowed,
                MidValueDefinition::Instruction { block, index } => {
                    state_for_instruction(function, block, index, &analysis)
                }
            };
            let immortal_candidate = matches!(
                value.definition,
                MidValueDefinition::Instruction { block, index }
                    if matches!(function.blocks[block as usize].instructions[index].rvalue, MidRValue::ImmortalStringLit(_))
            );
            analysis.facts.insert(
                value.id,
                OwnershipValueFact {
                    value: value.id,
                    state,
                    consumed_at: None,
                    escapes: false,
                    immortal_candidate,
                },
            );
        }

        // Resolve phi ownership to a fixed point. Mixed ownership is borrowed:
        // consumers may not release it without an explicit retain on every edge.
        for _ in 0..function.values.len().max(1) {
            let mut changed = false;
            for block in &function.blocks {
                for param in &block.params {
                    if !is_arc_pointer(&param.ty) {
                        continue;
                    }
                    let joined = param
                        .incoming
                        .iter()
                        .filter_map(|(_, operand)| operand_value(operand))
                        .filter_map(|value| analysis.facts.get(&value).map(|fact| fact.state))
                        .reduce(join_state)
                        .unwrap_or(OwnershipState::Borrowed);
                    if let Some(fact) = analysis.facts.get_mut(&param.value) {
                        if fact.state != joined {
                            fact.state = joined;
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        analysis.scan_uses(function)?;
        Ok(analysis)
    }

    pub fn verify(&self, function: &MidFunction) -> Result<(), String> {
        for fact in self.facts.values() {
            if fact.state == OwnershipState::Consumed && fact.consumed_at.is_none() {
                return Err(format!(
                    "ownership SSA '{}': consumed value %{} has no consuming use",
                    function.name, fact.value
                ));
            }
            if fact.state == OwnershipState::Immortal && !fact.immortal_candidate {
                return Err(format!(
                    "ownership SSA '{}': value %{} is immortal without a static representation",
                    function.name, fact.value
                ));
            }
        }
        Ok(())
    }

    fn scan_uses(&mut self, function: &MidFunction) -> Result<(), String> {
        let mut last_use: HashMap<MidValueId, (u32, usize)> = HashMap::new();
        for block in &function.blocks {
            for (index, instruction) in block.instructions.iter().enumerate() {
                for operand in rvalue_operands(&instruction.rvalue) {
                    if let Some(value) = operand_value(operand) {
                        last_use.insert(value, (block.id, index));
                    }
                }
            }
            if let MidTerminator::Return(operand) = &block.terminator {
                if let Some(value) = operand_value(operand) {
                    last_use.insert(value, (block.id, block.instructions.len()));
                    if let Some(fact) = self.facts.get_mut(&value) {
                        fact.escapes = true;
                    }
                }
            }
        }

        // A retain promotes a borrowed SSA value to an owned reference unit.
        // It does not create a new pointer SSA value because the C ABI returns
        // void, so the ownership state is attached to the retained operand.
        for block in &function.blocks {
            for instruction in &block.instructions {
                let MidRValue::RuntimeCall { func, args, .. } = &instruction.rvalue else {
                    continue;
                };
                if func != "talqor_arc_retain" {
                    continue;
                }
                let Some(value) = args.get(1).and_then(operand_value) else {
                    continue;
                };
                if let Some(fact) = self.facts.get_mut(&value) {
                    if fact.state != OwnershipState::Immortal {
                        fact.state = OwnershipState::Owned;
                    }
                }
            }
        }

        for block in &function.blocks {
            for (index, instruction) in block.instructions.iter().enumerate() {
                let MidRValue::RuntimeCall { func, args, .. } = &instruction.rvalue else {
                    continue;
                };
                let Some(source) = consumed_operand(func, args) else {
                    continue;
                };
                let Some(value) = operand_value(source) else {
                    continue;
                };
                let location = (block.id, index);
                if last_use.get(&value).copied() != Some(location) {
                    return Err(format!(
                        "ownership SSA '{}': consumed value %{} is used after {:?}",
                        function.name, value, location
                    ));
                }
                let fact = self.facts.get_mut(&value).ok_or_else(|| {
                    format!(
                        "ownership SSA '{}': missing value %{}",
                        function.name, value
                    )
                })?;
                if matches!(
                    fact.state,
                    OwnershipState::Borrowed | OwnershipState::Immortal
                ) {
                    return Err(format!(
                        "ownership SSA '{}': {:?} value %{} cannot be consumed",
                        function.name, fact.state, value
                    ));
                }
                fact.state = OwnershipState::Consumed;
                fact.consumed_at = Some(location);
            }
        }
        self.verify(function)
    }
}

fn state_for_instruction(
    function: &MidFunction,
    block: u32,
    index: usize,
    analysis: &OwnershipSsa,
) -> OwnershipState {
    let instruction = &function.blocks[block as usize].instructions[index];
    match &instruction.rvalue {
        MidRValue::Use(operand) => operand_value(operand)
            .and_then(|value| analysis.facts.get(&value))
            .map(|fact| fact.state)
            .unwrap_or(OwnershipState::Borrowed),
        MidRValue::RuntimeCall { func, .. }
            if matches!(
                func.as_str(),
                "talqor_task_get_local_ptr" | "talqor_task_get_awaiting"
            ) =>
        {
            OwnershipState::Borrowed
        }
        MidRValue::Call { .. }
        | MidRValue::ClosureCall { .. }
        | MidRValue::RuntimeCall { .. }
        | MidRValue::StrFromInt(_)
        | MidRValue::StrFromFloat(_)
        | MidRValue::StrConcat(_, _) => OwnershipState::Owned,
        MidRValue::StringLit(_) => OwnershipState::Owned,
        MidRValue::ImmortalStringLit(_) => OwnershipState::Immortal,
        _ => OwnershipState::Borrowed,
    }
}

fn consumed_operand<'a>(func: &str, args: &'a [MidOperand]) -> Option<&'a MidOperand> {
    match (func, args) {
        ("talqor_iter_from_list", [source]) => Some(source),
        ("talqor_task_set_awaiting", [_, source]) => Some(source),
        ("talqor_arc_release", [_, source]) => Some(source),
        _ => None,
    }
}

fn join_state(left: OwnershipState, right: OwnershipState) -> OwnershipState {
    if left == right {
        return left;
    }
    match (left, right) {
        (OwnershipState::Consumed, _) | (_, OwnershipState::Consumed) => OwnershipState::Consumed,
        // Mixed ownership (including Immortal + Owned) falls back to Borrowed
        // until 3B introduces the `Shared` lattice state (ADR 0014 §1).
        _ => OwnershipState::Borrowed,
    }
}

fn operand_value(operand: &MidOperand) -> Option<MidValueId> {
    match operand.kind {
        MidOperandKind::Value(value) => Some(value),
        _ => None,
    }
}

fn rvalue_operands(rvalue: &MidRValue) -> Vec<&MidOperand> {
    match rvalue {
        MidRValue::Use(value)
        | MidRValue::UnaryOp(_, value, _)
        | MidRValue::PrintInt(value)
        | MidRValue::PrintFloat(value)
        | MidRValue::PrintBool(value)
        | MidRValue::PrintStr(value)
        | MidRValue::StrFromInt(value)
        | MidRValue::StrFromFloat(value)
        | MidRValue::StringBuilderAppendLiteral { builder: value, .. } => vec![value],
        MidRValue::BinaryOp(_, left, right, _)
        | MidRValue::StrConcat(left, right)
        | MidRValue::PowInt(left, right)
        | MidRValue::PowFloat(left, right) => vec![left, right],
        MidRValue::Call { args, .. } | MidRValue::RuntimeCall { args, .. } => args.iter().collect(),
        MidRValue::ClosureCall { closure, args, .. } => {
            std::iter::once(closure).chain(args).collect()
        }
        MidRValue::Memory(_)
        | MidRValue::FuncAddr(_)
        | MidRValue::StringLit(_)
        | MidRValue::ImmortalStringLit(_) => Vec::new(),
    }
}

fn is_arc_pointer(ty: &TyKind) -> bool {
    ty.is_pointer()
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::mir::{
        MirBlock, MirFuncSig, MirFunction, MirLocal, MirOperand, MirRValue, MirStmt, MirTerminator,
    };

    use super::*;

    fn string_parameter(stmts: Vec<MirStmt>) -> MidFunction {
        MidFunction::from_mir(&MirFunction {
            name: "ownership_ssa".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::String],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "text".to_string(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 1,
                    name: "dummy".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts,
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        })
        .expect("valid MidMIR")
    }

    fn arc_call(name: &str) -> MirStmt {
        MirStmt::Assign(
            1,
            MirRValue::RuntimeCall {
                func: name.to_string(),
                args: vec![
                    MirOperand::ConstInt(crate::runtime::TAG_STRING),
                    MirOperand::Local(0),
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        )
    }

    #[test]
    fn retained_parameter_reaches_consumed_state_at_release() {
        let mid = string_parameter(vec![
            arc_call("talqor_arc_retain"),
            arc_call("talqor_arc_release"),
        ]);
        let analysis = OwnershipSsa::analyze(&mid).expect("balanced ownership is valid");
        let parameter = mid
            .values
            .iter()
            .find(|value| matches!(value.definition, MidValueDefinition::Parameter { .. }))
            .unwrap();
        assert_eq!(
            analysis.facts[&parameter.id].state,
            OwnershipState::Consumed
        );
    }

    #[test]
    fn borrowed_parameter_cannot_be_released_without_retain() {
        let mid = string_parameter(vec![arc_call("talqor_arc_release")]);
        assert!(OwnershipSsa::analyze(&mid)
            .unwrap_err()
            .contains("Borrowed"));
    }

    #[test]
    fn copy_of_borrowed_parameter_remains_borrowed() {
        let mid = MidFunction::from_mir(&MirFunction {
            name: "copy_borrowed".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::String],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "text".to_string(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 1,
                    name: "alias".to_string(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 2,
                    name: "dummy".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(1, MirRValue::Use(MirOperand::Local(0))),
                    MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_release".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_STRING),
                                MirOperand::Local(1),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ),
                ],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        })
        .expect("valid MidMIR");
        let err = OwnershipSsa::analyze(&mid).expect_err("copy of borrowed param must not be releasable");
        assert!(err.contains("Borrowed"), "{err}");
    }

    #[test]
    fn join_immortal_and_owned_yields_borrowed_in_phase3a() {
        assert_eq!(
            join_state(OwnershipState::Immortal, OwnershipState::Owned),
            OwnershipState::Borrowed
        );
        assert_eq!(
            join_state(OwnershipState::Owned, OwnershipState::Immortal),
            OwnershipState::Borrowed
        );
    }
}
