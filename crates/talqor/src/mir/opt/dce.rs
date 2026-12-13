use std::sync::Arc;
use std::collections::HashSet;

use crate::mir::{LocalId, MirFunction, MirModule, MirRValue, MirStmt};

use super::analysis_manager::PreservedAnalyses;
use super::effect::{classify_runtime_call, RuntimeEffect};
use super::liveness::{locals_used_in_rvalue, locals_used_in_terminator, LivenessInfo};
use super::pass::{MirPass, PassContext, PassResult};

#[derive(Debug, Default)]
pub struct DeadAssignElimPass;

impl MirPass for DeadAssignElimPass {
    fn name(&self) -> &'static str {
        "dead_assign_elim"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        let mut changed = false;
        for function_index in 0..module.functions.len() {
            let liveness = ctx
                .analysis_manager_mut()
                .liveness(module, function_index);
            if eliminate_dead_assignments(&mut module.functions[function_index], &liveness) {
                ctx.analysis_manager_mut()
                    .invalidate_function(function_index, PreservedAnalyses::cfg_family());
                changed = true;
            }
        }
        if changed {
            PassResult::changed_with_preserved(PreservedAnalyses::cfg_family())
        } else {
            PassResult::unchanged()
        }
    }
}

fn eliminate_dead_assignments(func: &mut MirFunction, liveness: &Arc<LivenessInfo>) -> bool {
    let mut changed = false;

    for (block_idx, block) in func.blocks.iter_mut().enumerate() {
        let mut live = liveness.live_out[block_idx].clone();
        if let Some(term) = block.terminator.as_ref() {
            live.extend(locals_used_in_terminator(term));
        }
        let mut kept = Vec::with_capacity(block.stmts.len());

        for stmt in block.stmts.iter().rev() {
            match stmt {
                MirStmt::Assign(dst, rvalue) => {
                    if !live.contains(dst) && is_safe_to_delete_when_dead(rvalue) {
                        changed = true;
                        continue;
                    }

                    apply_liveness_transfer(*dst, rvalue, &mut live);
                    kept.push(stmt.clone());
                }
            }
        }

        kept.reverse();
        block.stmts = kept;
    }

    changed
}

fn apply_liveness_transfer(dst: LocalId, rvalue: &MirRValue, live: &mut HashSet<LocalId>) {
    live.remove(&dst);
    live.extend(locals_used_in_rvalue(rvalue));
}

fn is_safe_to_delete_when_dead(rvalue: &MirRValue) -> bool {
    match rvalue {
        MirRValue::Use(_)
        | MirRValue::BinaryOp(_, _, _, _)
        | MirRValue::UnaryOp(_, _, _)
        | MirRValue::FuncAddr(_)
        | MirRValue::StrFromInt(_)
        | MirRValue::StrFromFloat(_)
        | MirRValue::StrConcat(_, _)
        | MirRValue::StringLit(_)
        | MirRValue::ImmortalStringLit(_) => true,
        MirRValue::StringBuilderAppendLiteral { .. } => false,
        MirRValue::RuntimeCall { func, .. } => matches!(
            classify_runtime_call(func),
            RuntimeEffect::Pure | RuntimeEffect::ReadOnly | RuntimeEffect::AllocOnly
        ),
        MirRValue::Call { .. }
        | MirRValue::ClosureCall { .. }
        | MirRValue::PrintInt(_)
        | MirRValue::PrintFloat(_)
        | MirRValue::PrintBool(_)
        | MirRValue::PrintStr(_)
        | MirRValue::PowInt(_, _)
        | MirRValue::PowFloat(_, _) => false,
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::TyKind;
    use crate::mir::{MirBlock, MirFuncSig, MirLocal, MirOperand, MirTerminator};

    use super::*;
    use crate::mir::opt::{optimize_module, verify_module, OptLevel, OptimizeOptions};

    fn single_block_module(stmts: Vec<MirStmt>, locals: Vec<MirLocal>) -> MirModule {
        MirModule {
            functions: vec![MirFunction {
                name: "__talqor_main".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Int64,
                },
                locals,
                blocks: vec![MirBlock {
                    id: 0,
                    stmts,
                    terminator: Some(MirTerminator::Return(MirOperand::ConstInt(0))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: Vec::new(),
        }
    }

    #[test]
    fn dce_removes_dead_binary_assignments() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "_t0".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 1,
                name: "_t1".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::BinaryOp(
                        crate::ast::BinaryOp::Add,
                        MirOperand::ConstInt(1),
                        MirOperand::ConstInt(2),
                        TyKind::Int64,
                    ),
                ),
                MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(7))),
            ],
            locals,
        );

        DeadAssignElimPass.run(&mut module, &mut PassContext::new(OptLevel::O1));
        let main = &module.functions[0];
        assert_eq!(main.blocks[0].stmts.len(), 0);
    }

    #[test]
    fn dce_drops_dead_pure_runtime_calls_but_keeps_impure_ones() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "_t0".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 1,
                name: "_t1".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_math_abs_i64".to_string(),
                        args: vec![MirOperand::ConstInt(-4)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_io_read_line".to_string(),
                        args: vec![],
                        arg_types: vec![],
                        ret_ty: TyKind::String,
                    },
                ),
            ],
            locals,
        );

        DeadAssignElimPass.run(&mut module, &mut PassContext::new(OptLevel::O1));
        let stmts = &module.functions[0].blocks[0].stmts;
        assert_eq!(stmts.len(), 1);
        assert!(matches!(
            &stmts[0],
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) if func == "talqor_io_read_line"
        ));
    }

    #[test]
    fn pure_runtime_calls_fold_and_verify_under_pipeline() {
        let locals = vec![MirLocal {
            id: 0,
            name: "_t0".to_string(),
            ty: TyKind::Int64,
        }];
        let mut module = single_block_module(
            vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_math_abs_i64".to_string(),
                    args: vec![MirOperand::ConstInt(-9)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            )],
            locals,
        );

        optimize_module(&mut module, OptimizeOptions::new(OptLevel::O1))
            .expect("optimization should succeed");
        verify_module(&module).expect("optimized module should verify");
        let stmts = &module.functions[0].blocks[0].stmts;
        assert!(
            stmts.is_empty(),
            "folded pure runtime call should become dead and disappear"
        );
    }

    #[test]
    fn dce_removes_dead_read_only_vector_reductions() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "vec".to_string(),
                ty: TyKind::Vector,
            },
            MirLocal {
                id: 1,
                name: "_t0".to_string(),
                ty: TyKind::Float64,
            },
        ];
        let mut module = single_block_module(
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_vec_sum".to_string(),
                    args: vec![MirOperand::Local(0)],
                    arg_types: vec![TyKind::Vector],
                    ret_ty: TyKind::Float64,
                },
            )],
            locals,
        );

        DeadAssignElimPass.run(&mut module, &mut PassContext::new(OptLevel::O1));
        assert!(module.functions[0].blocks[0].stmts.is_empty());
    }

    #[test]
    fn dce_removes_dead_read_only_container_and_string_calls() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "list".to_string(),
                ty: TyKind::List,
            },
            MirLocal {
                id: 1,
                name: "text".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 2,
                name: "needle".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 3,
                name: "_len".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 4,
                name: "_contains".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_len".to_string(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::List],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    4,
                    MirRValue::RuntimeCall {
                        func: "talqor_str_contains".to_string(),
                        args: vec![MirOperand::Local(1), MirOperand::Local(2)],
                        arg_types: vec![TyKind::String, TyKind::String],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            locals,
        );

        DeadAssignElimPass.run(&mut module, &mut PassContext::new(OptLevel::O1));
        assert!(module.functions[0].blocks[0].stmts.is_empty());
    }

    #[test]
    fn dce_preserves_cfg_family_analyses_on_changed_functions() {
        let locals = vec![MirLocal {
            id: 0,
            name: "_t0".to_string(),
            ty: TyKind::Int64,
        }];
        let mut module = single_block_module(
            vec![MirStmt::Assign(0, MirRValue::Use(MirOperand::ConstInt(42)))],
            locals,
        );
        let mut ctx = PassContext::new(OptLevel::O1);
        let cfg = ctx.analysis_manager_mut().cfg(&module, 0);
        let dominators = ctx.analysis_manager_mut().dominators(&module, 0);
        let loops = ctx.analysis_manager_mut().loops(&module, 0);
        let liveness = ctx.analysis_manager_mut().liveness(&module, 0);

        let result = DeadAssignElimPass.run(&mut module, &mut ctx);
        assert_eq!(
            result,
            PassResult::changed_with_preserved(PreservedAnalyses::cfg_family())
        );
        assert!(Arc::ptr_eq(&cfg, &ctx.analysis_manager_mut().cfg(&module, 0)));
        assert!(Arc::ptr_eq(
            &dominators,
            &ctx.analysis_manager_mut().dominators(&module, 0)
        ));
        assert!(Arc::ptr_eq(
            &loops,
            &ctx.analysis_manager_mut().loops(&module, 0)
        ));
        assert!(!Arc::ptr_eq(
            &liveness,
            &ctx.analysis_manager_mut().liveness(&module, 0)
        ));
    }
}
