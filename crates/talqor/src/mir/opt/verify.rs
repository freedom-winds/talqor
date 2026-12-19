use crate::mir::{MirBlock, MirFunction, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator};

use super::intrinsic::MirRuntimeIntrinsic;
use super::runtime_abi::{
    display_signature, intrinsic_arg_matches, intrinsic_ret_matches, signature_for_types,
    signature_matches_intrinsic,
};
use super::shape::{
    apply_shape_statement, initial_shape_analysis, operand_has_shape, ShapeAnalysis,
};

pub fn verify_module(module: &MirModule) -> Result<(), String> {
    for func in &module.functions {
        verify_function(func)?;
    }
    Ok(())
}

pub fn verify_function(func: &MirFunction) -> Result<(), String> {
    if func.blocks.is_empty() {
        return Err(format!(
            "MIR verify '{}': function has no basic blocks",
            func.name
        ));
    }

    for (local_idx, local) in func.locals.iter().enumerate() {
        if local.id as usize != local_idx {
            return Err(format!(
                "MIR verify '{}': local '{}' has id {} but lives at index {}",
                func.name, local.name, local.id, local_idx
            ));
        }
    }

    for (block_idx, block) in func.blocks.iter().enumerate() {
        if block.id as usize != block_idx {
            return Err(format!(
                "MIR verify '{}': block has id {} but lives at index {}",
                func.name, block.id, block_idx
            ));
        }
        if block.terminator.is_none() {
            return Err(format!(
                "MIR verify '{}': block b{} is missing a terminator",
                func.name, block.id
            ));
        }

        verify_block(func, block)?;
    }

    Ok(())
}

fn verify_block(func: &MirFunction, block: &MirBlock) -> Result<(), String> {
    let mut shapes = initial_shape_analysis(func);
    for stmt in &block.stmts {
        match stmt {
            MirStmt::Assign(dst, rvalue) => {
                if *dst as usize >= func.locals.len() {
                    return Err(format!(
                        "MIR verify '{}': block b{} assigns to invalid local {}",
                        func.name, block.id, dst
                    ));
                }
                verify_rvalue(func, block.id, rvalue, &shapes)?;
                apply_shape_statement(&mut shapes, stmt);
            }
        }
    }

    let term = block.terminator.as_ref().expect("terminator checked above");
    verify_terminator(func, block.id, term)
}

fn verify_rvalue(
    func: &MirFunction,
    block_id: u32,
    rvalue: &MirRValue,
    shapes: &ShapeAnalysis,
) -> Result<(), String> {
    match rvalue {
        MirRValue::Use(op)
        | MirRValue::PrintInt(op)
        | MirRValue::PrintFloat(op)
        | MirRValue::PrintBool(op)
        | MirRValue::PrintStr(op)
        | MirRValue::StrFromInt(op)
        | MirRValue::StrFromFloat(op) => verify_operand(func, block_id, op),
        MirRValue::StringBuilderAppendLiteral { builder, .. } => {
            verify_operand(func, block_id, builder)
        }
        MirRValue::BinaryOp(_, left, right, _)
        | MirRValue::StrConcat(left, right)
        | MirRValue::PowInt(left, right)
        | MirRValue::PowFloat(left, right) => {
            verify_operand(func, block_id, left)?;
            verify_operand(func, block_id, right)
        }
        MirRValue::UnaryOp(_, operand, _) => verify_operand(func, block_id, operand),
        MirRValue::Call { args, .. } => verify_operands(func, block_id, args),
        MirRValue::VirtualCall { receiver, args, .. } => {
            verify_operand(func, block_id, receiver)?;
            verify_operands(func, block_id, args)
        }
        MirRValue::RuntimeCall {
            func: callee,
            args,
            arg_types,
            ret_ty,
        } => {
            if args.len() != arg_types.len() {
                return Err(format!(
                    "MIR verify '{}': block b{} runtime call has {} args but {} arg types",
                    func.name,
                    block_id,
                    args.len(),
                    arg_types.len()
                ));
            }
            if let Some(intrinsic) = MirRuntimeIntrinsic::from_runtime_name(callee) {
                let expected_args = intrinsic.arg_types();
                let expected_ret = intrinsic.ret_ty();
                let args_match = arg_types.len() == expected_args.len()
                    && arg_types
                        .iter()
                        .zip(expected_args.iter())
                        .enumerate()
                        .all(|(idx, (a, b))| intrinsic_arg_matches(intrinsic, idx, a, b));
                if !args_match {
                    let actual = display_signature(&signature_for_types(arg_types, ret_ty));
                    let expected =
                        display_signature(&super::runtime_abi::intrinsic_signature(intrinsic));
                    return Err(format!(
                        "MIR verify '{}': block b{} intrinsic {} has arg types {:?}, expected {:?} (runtime ABI {} vs {})",
                        func.name,
                        block_id,
                        intrinsic.name(),
                        arg_types,
                        expected_args,
                        actual,
                        expected
                    ));
                }
                if !intrinsic_ret_matches(intrinsic, ret_ty, &expected_ret) {
                    return Err(format!(
                        "MIR verify '{}': block b{} intrinsic {} returns {:?}, expected {:?}",
                        func.name,
                        block_id,
                        intrinsic.name(),
                        ret_ty,
                        expected_ret
                    ));
                }
                if !signature_matches_intrinsic(intrinsic, arg_types, ret_ty) {
                    return Err(format!(
                        "MIR verify '{}': block b{} intrinsic {} has unstable runtime ABI metadata",
                        func.name,
                        block_id,
                        intrinsic.name()
                    ));
                }
                for (arg, expected) in args.iter().zip(expected_args.iter()) {
                    if !operand_has_shape(shapes, arg, expected) {
                        return Err(format!(
                            "MIR verify '{}': block b{} intrinsic {} has invalid argument shape for {:?}",
                            func.name,
                            block_id,
                            intrinsic.name(),
                            expected
                        ));
                    }
                }
            }
            verify_operands(func, block_id, args)
        }
        MirRValue::ClosureCall {
            closure,
            args,
            arg_types,
            ..
        } => {
            if args.len() != arg_types.len() {
                return Err(format!(
                    "MIR verify '{}': block b{} closure call has {} args but {} arg types",
                    func.name,
                    block_id,
                    args.len(),
                    arg_types.len()
                ));
            }
            verify_operand(func, block_id, closure)?;
            verify_operands(func, block_id, args)
        }
        MirRValue::FuncAddr(_) | MirRValue::StringLit(_) | MirRValue::ImmortalStringLit(_) => {
            Ok(())
        }
    }
}

fn verify_terminator(
    func: &MirFunction,
    block_id: u32,
    term: &MirTerminator,
) -> Result<(), String> {
    match term {
        MirTerminator::Return(op) => verify_operand(func, block_id, op),
        MirTerminator::ReturnVoid => Ok(()),
        MirTerminator::Goto(target) => verify_block_target(func, block_id, *target),
        MirTerminator::Branch {
            cond,
            then_block,
            else_block,
        } => {
            verify_operand(func, block_id, cond)?;
            verify_block_target(func, block_id, *then_block)?;
            verify_block_target(func, block_id, *else_block)
        }
    }
}

fn verify_operands(
    func: &MirFunction,
    block_id: u32,
    operands: &[MirOperand],
) -> Result<(), String> {
    for operand in operands {
        verify_operand(func, block_id, operand)?;
    }
    Ok(())
}

fn verify_operand(func: &MirFunction, block_id: u32, operand: &MirOperand) -> Result<(), String> {
    if let MirOperand::Local(local_id) = operand {
        if *local_id as usize >= func.locals.len() {
            return Err(format!(
                "MIR verify '{}': block b{} references invalid local {}",
                func.name, block_id, local_id
            ));
        }
    }
    Ok(())
}

fn verify_block_target(func: &MirFunction, block_id: u32, target: u32) -> Result<(), String> {
    if target as usize >= func.blocks.len() {
        return Err(format!(
            "MIR verify '{}': block b{} jumps to missing block b{}",
            func.name, block_id, target
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::TyKind;
    use crate::mir::{MirFuncSig, MirLocal};

    use super::*;

    fn test_function(blocks: Vec<MirBlock>) -> MirFunction {
        MirFunction {
            name: "bad".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Void,
            },
            locals: vec![MirLocal {
                id: 0,
                name: "_t0".to_string(),
                ty: TyKind::Int64,
            }],
            blocks,
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        }
    }

    #[test]
    fn verifier_rejects_missing_terminator() {
        let func = test_function(vec![MirBlock {
            id: 0,
            stmts: vec![],
            terminator: None,
        }]);
        let error = verify_function(&func).unwrap_err();
        assert!(error.contains("missing a terminator"));
    }

    #[test]
    fn verifier_rejects_invalid_local_use() {
        let func = test_function(vec![MirBlock {
            id: 0,
            stmts: vec![MirStmt::Assign(0, MirRValue::Use(MirOperand::Local(9)))],
            terminator: Some(MirTerminator::ReturnVoid),
        }]);
        let error = verify_function(&func).unwrap_err();
        assert!(error.contains("invalid local 9"));
    }

    #[test]
    fn verifier_accepts_unchecked_vector_load_runtime_abi() {
        let intrinsic = MirRuntimeIntrinsic::VectorLoadUnchecked;
        let mut func = test_function(vec![MirBlock {
            id: 0,
            stmts: vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: intrinsic.runtime_name().to_string(),
                    args: vec![MirOperand::Local(1), MirOperand::ConstInt(0)],
                    arg_types: intrinsic.arg_types(),
                    ret_ty: intrinsic.ret_ty(),
                },
            )],
            terminator: Some(MirTerminator::ReturnVoid),
        }]);
        func.locals.push(MirLocal {
            id: 1,
            name: "vector".to_string(),
            ty: TyKind::Vector,
        });
        func.locals[0].ty = TyKind::Float64;

        assert_eq!(verify_function(&func), Ok(()));
    }

    #[test]
    fn verifier_accepts_parameterized_list_arg_on_list_intrinsic() {
        let intrinsic = MirRuntimeIntrinsic::ListGetDataFusedI64;
        let mut func = test_function(vec![MirBlock {
            id: 0,
            stmts: vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: intrinsic.runtime_name().to_string(),
                    args: vec![MirOperand::Local(1), MirOperand::ConstInt(0)],
                    arg_types: vec![TyKind::list_of(TyKind::Int64), TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            )],
            terminator: Some(MirTerminator::ReturnVoid),
        }]);
        func.locals.push(MirLocal {
            id: 1,
            name: "xs".to_string(),
            ty: TyKind::list_of(TyKind::Int64),
        });

        assert_eq!(verify_function(&func), Ok(()));
    }
}
