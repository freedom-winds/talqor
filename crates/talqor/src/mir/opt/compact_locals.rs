use std::collections::{HashMap, HashSet};

use crate::mir::{LocalId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator};

use super::liveness::{locals_used_in_rvalue, locals_used_in_terminator};
use super::pass::{MirPass, PassContext, PassResult};

#[derive(Debug, Default)]
pub struct CompactLocalsPass;

impl MirPass for CompactLocalsPass {
    fn name(&self) -> &'static str {
        "compact_locals"
    }

    fn run(&self, module: &mut MirModule, _ctx: &mut PassContext) -> PassResult {
        let changed = module
            .functions
            .iter_mut()
            .fold(false, |changed, func| compact_function(func) || changed);
        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

fn compact_function(func: &mut MirFunction) -> bool {
    if func.locals.is_empty() {
        return false;
    }

    let mut kept = HashSet::new();
    for param_idx in 0..func.sig.params.len() {
        kept.insert(param_idx as LocalId);
    }

    for block in &func.blocks {
        for stmt in &block.stmts {
            match stmt {
                MirStmt::Assign(dst, rvalue) => {
                    kept.insert(*dst);
                    kept.extend(locals_used_in_rvalue(rvalue));
                }
            }
        }
        if let Some(term) = block.terminator.as_ref() {
            kept.extend(locals_used_in_terminator(term));
        }
    }

    if kept.len() == func.locals.len() {
        return false;
    }

    let mut local_map = HashMap::new();
    let mut new_locals = Vec::new();
    for local in &func.locals {
        if !kept.contains(&local.id) {
            continue;
        }
        let new_id = new_locals.len() as LocalId;
        local_map.insert(local.id, new_id);
        let mut updated = local.clone();
        updated.id = new_id;
        new_locals.push(updated);
    }

    for block in &mut func.blocks {
        for stmt in &mut block.stmts {
            *stmt = remap_stmt(stmt, &local_map);
        }
        if let Some(term) = block.terminator.as_mut() {
            *term = remap_terminator(term, &local_map);
        }
    }

    func.moved_locals = func
        .moved_locals
        .iter()
        .filter_map(|local| local_map.get(local).copied())
        .collect();
    func.locals = new_locals;
    true
}

fn remap_stmt(stmt: &MirStmt, local_map: &HashMap<LocalId, LocalId>) -> MirStmt {
    match stmt {
        MirStmt::Assign(dst, rvalue) => MirStmt::Assign(
            remap_local(*dst, local_map),
            remap_rvalue(rvalue, local_map),
        ),
    }
}

fn remap_rvalue(rvalue: &MirRValue, local_map: &HashMap<LocalId, LocalId>) -> MirRValue {
    match rvalue {
        MirRValue::Use(op) => MirRValue::Use(remap_operand(op, local_map)),
        MirRValue::BinaryOp(op, left, right, ty) => MirRValue::BinaryOp(
            *op,
            remap_operand(left, local_map),
            remap_operand(right, local_map),
            ty.clone(),
        ),
        MirRValue::UnaryOp(op, operand, ty) => {
            MirRValue::UnaryOp(*op, remap_operand(operand, local_map), ty.clone())
        }
        MirRValue::Call { func, args, ret_ty } => MirRValue::Call {
            func: func.clone(),
            args: args
                .iter()
                .map(|arg| remap_operand(arg, local_map))
                .collect(),
            ret_ty: ret_ty.clone(),
        },
        MirRValue::VirtualCall {
            receiver,
            base_class,
            vtable_slot,
            args,
            ret_ty,
        } => MirRValue::VirtualCall {
            receiver: remap_operand(receiver, local_map),
            base_class: base_class.clone(),
            vtable_slot: *vtable_slot,
            args: args
                .iter()
                .map(|arg| remap_operand(arg, local_map))
                .collect(),
            ret_ty: ret_ty.clone(),
        },
        MirRValue::RuntimeCall {
            func,
            args,
            arg_types,
            ret_ty,
        } => MirRValue::RuntimeCall {
            func: func.clone(),
            args: args
                .iter()
                .map(|arg| remap_operand(arg, local_map))
                .collect(),
            arg_types: arg_types.clone(),
            ret_ty: ret_ty.clone(),
        },
        MirRValue::FuncAddr(name) => MirRValue::FuncAddr(name.clone()),
        MirRValue::ClosureCall {
            closure,
            args,
            arg_types,
            ret_ty,
        } => MirRValue::ClosureCall {
            closure: remap_operand(closure, local_map),
            args: args
                .iter()
                .map(|arg| remap_operand(arg, local_map))
                .collect(),
            arg_types: arg_types.clone(),
            ret_ty: ret_ty.clone(),
        },
        MirRValue::PrintInt(op) => MirRValue::PrintInt(remap_operand(op, local_map)),
        MirRValue::PrintFloat(op) => MirRValue::PrintFloat(remap_operand(op, local_map)),
        MirRValue::PrintBool(op) => MirRValue::PrintBool(remap_operand(op, local_map)),
        MirRValue::PrintStr(op) => MirRValue::PrintStr(remap_operand(op, local_map)),
        MirRValue::StrFromInt(op) => MirRValue::StrFromInt(remap_operand(op, local_map)),
        MirRValue::StrFromFloat(op) => MirRValue::StrFromFloat(remap_operand(op, local_map)),
        MirRValue::StrConcat(left, right) => MirRValue::StrConcat(
            remap_operand(left, local_map),
            remap_operand(right, local_map),
        ),
        MirRValue::StringLit(text) => MirRValue::StringLit(text.clone()),
        MirRValue::ImmortalStringLit(text) => MirRValue::ImmortalStringLit(text.clone()),
        MirRValue::StringBuilderAppendLiteral { builder, text } => {
            MirRValue::StringBuilderAppendLiteral {
                builder: remap_operand(builder, local_map),
                text: text.clone(),
            }
        }
        MirRValue::PowInt(left, right) => MirRValue::PowInt(
            remap_operand(left, local_map),
            remap_operand(right, local_map),
        ),
        MirRValue::PowFloat(left, right) => MirRValue::PowFloat(
            remap_operand(left, local_map),
            remap_operand(right, local_map),
        ),
    }
}

fn remap_terminator(term: &MirTerminator, local_map: &HashMap<LocalId, LocalId>) -> MirTerminator {
    match term {
        MirTerminator::Return(op) => MirTerminator::Return(remap_operand(op, local_map)),
        MirTerminator::ReturnVoid => MirTerminator::ReturnVoid,
        MirTerminator::Goto(target) => MirTerminator::Goto(*target),
        MirTerminator::Branch {
            cond,
            then_block,
            else_block,
        } => MirTerminator::Branch {
            cond: remap_operand(cond, local_map),
            then_block: *then_block,
            else_block: *else_block,
        },
    }
}

fn remap_operand(op: &MirOperand, local_map: &HashMap<LocalId, LocalId>) -> MirOperand {
    match op {
        MirOperand::Local(local) => MirOperand::Local(remap_local(*local, local_map)),
        MirOperand::ConstInt(value) => MirOperand::ConstInt(*value),
        MirOperand::ConstFloat(value) => MirOperand::ConstFloat(*value),
        MirOperand::ConstBool(value) => MirOperand::ConstBool(*value),
    }
}

fn remap_local(local: LocalId, local_map: &HashMap<LocalId, LocalId>) -> LocalId {
    local_map
        .get(&local)
        .copied()
        .unwrap_or_else(|| panic!("missing local remap for {}", local))
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::TyKind;
    use crate::mir::{MirBlock, MirFuncSig, MirLocal};

    use super::*;
    use crate::mir::opt::{verify_function, OptLevel};

    #[test]
    fn compact_locals_remaps_operands_and_moved_locals() {
        let mut func = MirFunction {
            name: "compact".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "param".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 1,
                    name: "dead".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "task".to_string(),
                    ty: TyKind::Task,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(0)))],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::from([2]),
        };

        assert!(compact_function(&mut func));
        assert_eq!(func.locals.len(), 2);
        assert_eq!(func.locals[0].id, 0);
        assert_eq!(func.locals[1].id, 1);
        assert_eq!(func.locals[1].name, "task");
        assert!(func.moved_locals.contains(&1));
        assert!(!func.moved_locals.contains(&2));
        verify_function(&func).expect("compacted function should verify");
    }

    #[test]
    fn compact_locals_pass_reports_unchanged_when_no_dead_slots_exist() {
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "stable".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Int64,
                },
                locals: vec![MirLocal {
                    id: 0,
                    name: "value".to_string(),
                    ty: TyKind::Int64,
                }],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(0))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let mut ctx = PassContext::new(OptLevel::O2);
        let result = CompactLocalsPass.run(&mut module, &mut ctx);
        assert!(!result.changed);
    }
}
