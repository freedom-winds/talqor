use std::collections::{BTreeMap, HashSet};
use std::sync::Arc;

use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::{LocalId, MirFunction, MirLocal, MirModule, MirOperand, MirRValue, MirStmt};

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
            let type_layouts = &module.type_layouts;
            let func = &mut module.functions[function_index];
            if eliminate_dead_assignments(func, type_layouts, &liveness) {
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

fn eliminate_dead_assignments(
    func: &mut MirFunction,
    type_layouts: &BTreeMap<String, crate::mir::MirTypeLayout>,
    liveness: &Arc<LivenessInfo>,
) -> bool {
    let mut changed = false;
    let arc_cleaned_locals = implicitly_arc_cleaned_locals(func, type_layouts);
    let released_locals = if arc_cleaned_locals.is_empty() {
        HashSet::new()
    } else {
        explicitly_released_locals(func)
    };
    let moved_locals = func.moved_locals.clone();

    for (block_idx, block) in func.blocks.iter_mut().enumerate() {
        let mut live = liveness.live_out[block_idx].clone();
        if let Some(term) = block.terminator.as_ref() {
            live.extend(locals_used_in_terminator(term));
        }
        let mut defined_later_in_block = HashSet::new();
        let mut kept = Vec::with_capacity(block.stmts.len());

        for (stmt_idx, stmt) in block.stmts.iter().enumerate().rev() {
            match stmt {
                MirStmt::Assign(dst, rvalue) => {
                    let prev_retains_src = stmt_idx > 0
                        && matches!(
                            rvalue,
                            MirRValue::Use(MirOperand::Local(src))
                                if is_arc_retain_of(&block.stmts[stmt_idx - 1], *src)
                        );
                    let keep_for_arc_cleanup = arc_cleaned_locals.contains(dst)
                        && !defined_later_in_block.contains(dst)
                        && matches!(
                            rvalue,
                            MirRValue::Use(op)
                                if released_locals.contains(dst)
                                    || prev_retains_src
                                    || matches!(op, MirOperand::Local(src) if moved_locals.contains(src))
                        );
                    if !live.contains(dst)
                        && !keep_for_arc_cleanup
                        && is_safe_to_delete_when_dead(rvalue, &func.locals)
                    {
                        changed = true;
                        continue;
                    }

                    defined_later_in_block.insert(*dst);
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

fn is_non_arc_value_struct(
    ty: &TyKind,
    type_layouts: &BTreeMap<String, crate::mir::MirTypeLayout>,
) -> bool {
    matches!(
        ty,
        TyKind::Class(name)
            if type_layouts
                .get(name)
                .is_some_and(|l| l.is_structure && !l.has_arc_or_dynamic_slots())
    )
}

fn implicitly_arc_cleaned_locals(
    func: &MirFunction,
    type_layouts: &BTreeMap<String, crate::mir::MirTypeLayout>,
) -> HashSet<LocalId> {
    if func.name == "__talqor_main" {
        return HashSet::new();
    }
    func.locals
        .iter()
        .filter(|local| {
            !func.moved_locals.contains(&local.id)
                && !is_non_arc_value_struct(&local.ty, type_layouts)
                && crate::codegen::arc_cleanup_tag(&local.ty).is_some()
        })
        .map(|local| local.id)
        .collect()
}

fn explicitly_released_locals(func: &MirFunction) -> HashSet<LocalId> {
    let mut released = HashSet::new();
    for block in &func.blocks {
        for MirStmt::Assign(_, rvalue) in &block.stmts {
            if let MirRValue::RuntimeCall {
                func: callee, args, ..
            } = rvalue
            {
                if callee == "talqor_arc_release" {
                    if let Some(MirOperand::Local(local)) = args.get(1) {
                        released.insert(*local);
                    }
                }
            }
        }
    }
    released
}

fn is_arc_retain_of(stmt: &MirStmt, local: LocalId) -> bool {
    matches!(
        stmt,
        MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
            if func == "talqor_arc_retain"
                && matches!(args.get(1), Some(MirOperand::Local(arg)) if *arg == local)
    )
}

fn apply_liveness_transfer(dst: LocalId, rvalue: &MirRValue, live: &mut HashSet<LocalId>) {
    live.remove(&dst);
    live.extend(locals_used_in_rvalue(rvalue));
}

fn is_float_operand(operand: &MirOperand, locals: &[MirLocal]) -> bool {
    match operand {
        MirOperand::ConstFloat(_) => true,
        MirOperand::Local(id) => locals
            .get(*id as usize)
            .is_some_and(|local| local.ty == TyKind::Float64),
        MirOperand::ConstInt(_) | MirOperand::ConstBool(_) => false,
    }
}

fn is_non_trapping_div_or_mod(
    op: BinaryOp,
    left: &MirOperand,
    right: &MirOperand,
    locals: &[MirLocal],
) -> bool {
    if is_float_operand(left, locals) || is_float_operand(right, locals) {
        return true;
    }
    match (op, right) {
        // Both Cranelift `srem` and LLVM `emit_checked_srem` trap only on `% 0`
        // and evaluate `i64::MIN % -1` to `0` (ADR 0014 §4.1.5).
        (BinaryOp::Mod, MirOperand::ConstInt(divisor)) => *divisor != 0,
        // Both backends trap on `/ 0` and `i64::MIN / -1`.
        (BinaryOp::Div, MirOperand::ConstInt(divisor)) => {
            *divisor != 0
                && (*divisor != -1 || matches!(left, MirOperand::ConstInt(lhs) if *lhs != i64::MIN))
        }
        _ => false,
    }
}

fn is_safe_to_delete_when_dead(rvalue: &MirRValue, locals: &[MirLocal]) -> bool {
    match rvalue {
        MirRValue::BinaryOp(op @ (BinaryOp::Div | BinaryOp::Mod), left, right, _) => {
            is_non_trapping_div_or_mod(*op, left, right, locals)
        }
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
        MirRValue::RuntimeCall { func, args, .. } => {
            if matches!(
                func.as_str(),
                "talqor_intrinsic_mem_load_i64" | "talqor_intrinsic_mem_load_f64"
            ) && args.get(2) != Some(&MirOperand::ConstInt(0))
            {
                return false;
            }
            if func == "talqor_intrinsic_obj_load_ptr"
                && args.get(3) != Some(&MirOperand::ConstInt(0))
            {
                return false;
            }
            matches!(
                classify_runtime_call(func),
                RuntimeEffect::Pure | RuntimeEffect::ReadOnly | RuntimeEffect::AllocOnly
            )
        }
        MirRValue::Call { .. }
        | MirRValue::VirtualCall { .. }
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
            type_layouts: Default::default(),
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
                ty: TyKind::untyped_list(),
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
                        arg_types: vec![TyKind::untyped_list()],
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

    #[test]
    fn dce_keeps_nulling_store_after_arc_release_before_branch_to_return() {
        let node_ty = TyKind::Class("Node".to_string());
        let mut module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "loop_exit_helper".to_string(),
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
                        name: "var_local".to_string(),
                        ty: node_ty,
                    },
                    MirLocal {
                        id: 2,
                        name: "_rel".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(
                                2,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                        MirOperand::Local(1),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(0))),
                        ],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(0),
                            then_block: 1,
                            else_block: 2,
                        }),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![],
                        terminator: Some(MirTerminator::Return(MirOperand::ConstInt(10))),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![],
                        terminator: Some(MirTerminator::Return(MirOperand::ConstInt(20))),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        };

        let result = DeadAssignElimPass.run(&mut module, &mut PassContext::new(OptLevel::O2));
        assert!(!result.changed);
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 2);
        assert_eq!(
            module.functions[0].blocks[0].stmts[1],
            MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(0)))
        );
    }

    #[test]
    fn dce_keeps_conditional_pointer_reassignment_before_return() {
        let node_ty = TyKind::Class("Node".to_string());
        let mut module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "cond_reassign".to_string(),
                sig: MirFuncSig {
                    params: vec![TyKind::Bool],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "cond".to_string(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 1,
                        name: "_t0".to_string(),
                        ty: node_ty.clone(),
                    },
                    MirLocal {
                        id: 2,
                        name: "p".to_string(),
                        ty: node_ty.clone(),
                    },
                    MirLocal {
                        id: 3,
                        name: "_t1".to_string(),
                        ty: node_ty,
                    },
                    MirLocal {
                        id: 4,
                        name: "_rel".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(
                                1,
                                MirRValue::RuntimeCall {
                                    func: "talqor_obj_new".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(1),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Object,
                                },
                            ),
                            MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(1))),
                        ],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(0),
                            then_block: 1,
                            else_block: 2,
                        }),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![
                            MirStmt::Assign(
                                3,
                                MirRValue::RuntimeCall {
                                    func: "talqor_obj_new".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(1),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Object,
                                },
                            ),
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                        MirOperand::Local(2),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(3))),
                        ],
                        terminator: Some(MirTerminator::Goto(2)),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![],
                        terminator: Some(MirTerminator::Return(MirOperand::ConstInt(0))),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::from([1, 3]),
            }],
        };

        let result = DeadAssignElimPass.run(&mut module, &mut PassContext::new(OptLevel::O2));
        assert!(!result.changed);
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 2);
        assert_eq!(module.functions[0].blocks[1].stmts.len(), 3);
        assert_eq!(
            module.functions[0].blocks[1].stmts[2],
            MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(3)))
        );
    }

    #[test]
    fn dce_keeps_unused_owned_local_from_moved_temp_but_drops_overwritten_store() {
        let node_ty = TyKind::Class("Node".to_string());
        let mut module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![
                MirFunction {
                    name: "unused_let".to_string(),
                    sig: MirFuncSig {
                        params: vec![],
                        return_ty: TyKind::Int64,
                    },
                    locals: vec![
                        MirLocal {
                            id: 0,
                            name: "_t0".to_string(),
                            ty: node_ty.clone(),
                        },
                        MirLocal {
                            id: 1,
                            name: "unused".to_string(),
                            ty: node_ty.clone(),
                        },
                    ],
                    blocks: vec![MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(
                                0,
                                MirRValue::RuntimeCall {
                                    func: "talqor_obj_new".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(1),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Object,
                                },
                            ),
                            MirStmt::Assign(1, MirRValue::Use(MirOperand::Local(0))),
                        ],
                        terminator: Some(MirTerminator::Return(MirOperand::ConstInt(42))),
                    }],
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals: HashSet::from([0]),
                },
                MirFunction {
                    name: "overwritten_store".to_string(),
                    sig: MirFuncSig {
                        params: vec![node_ty.clone(), node_ty.clone()],
                        return_ty: TyKind::Int64,
                    },
                    locals: vec![
                        MirLocal {
                            id: 0,
                            name: "a".to_string(),
                            ty: node_ty.clone(),
                        },
                        MirLocal {
                            id: 1,
                            name: "b".to_string(),
                            ty: node_ty.clone(),
                        },
                        MirLocal {
                            id: 2,
                            name: "p".to_string(),
                            ty: node_ty,
                        },
                    ],
                    blocks: vec![MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(0))),
                            MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(1))),
                        ],
                        terminator: Some(MirTerminator::Return(MirOperand::ConstInt(0))),
                    }],
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals: HashSet::from([0, 1]),
                },
            ],
        };

        let result = DeadAssignElimPass.run(&mut module, &mut PassContext::new(OptLevel::O2));
        assert!(result.changed);
        // `let unused = _t0; return 42` keeps both `_t0` allocation and `unused = _t0`.
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 2);
        // Overwritten intermediate store `p = a` before `p = b` is still eliminated.
        assert_eq!(
            module.functions[1].blocks[0].stmts,
            vec![MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(1)))]
        );
    }

    #[test]
    fn dce_preserves_null_checked_fixed_layout_loads_and_eliminates_unchecked_loads() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "base".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 1,
                name: "_checked_1".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 2,
                name: "_checked_2".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 3,
                name: "_unchecked_i64".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 4,
                name: "_checked_f64".to_string(),
                ty: TyKind::Float64,
            },
            MirLocal {
                id: 5,
                name: "_unchecked_f64".to_string(),
                ty: TyKind::Float64,
            },
            MirLocal {
                id: 6,
                name: "_checked_ptr".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 7,
                name: "_unchecked_ptr".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(24),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(24),
                            MirOperand::ConstInt(2),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(24),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    4,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_f64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(32),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_f64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(32),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ),
                MirStmt::Assign(
                    6,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_obj_load_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(40),
                            MirOperand::ConstInt(crate::runtime::TAG_STRING),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    7,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_obj_load_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(40),
                            MirOperand::ConstInt(crate::runtime::TAG_STRING),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            locals,
        );

        let result = DeadAssignElimPass.run(&mut module, &mut PassContext::new(OptLevel::O2));
        assert!(result.changed);
        let kept_dsts: Vec<LocalId> = module.functions[0].blocks[0]
            .stmts
            .iter()
            .map(|MirStmt::Assign(dst, _)| *dst)
            .collect();
        assert_eq!(kept_dsts, vec![1, 2, 4, 6]);
    }

    #[test]
    fn dce_eliminates_unused_typed_list_loads_and_preserves_stores_and_released_loads() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "xs".to_string(),
                ty: TyKind::list_of(TyKind::Int64),
            },
            MirLocal {
                id: 1,
                name: "_dead_i64".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 2,
                name: "_dead_f64".to_string(),
                ty: TyKind::Float64,
            },
            MirLocal {
                id: 3,
                name: "_dead_ptr".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 4,
                name: "live_ptr".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 5,
                name: "_rel".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 6,
                name: "_store_i64".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 7,
                name: "_store_f64".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 8,
                name: "_store_ptr".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_typed_list_load_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_typed_list_load_f64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_typed_list_load_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(crate::runtime::TAG_STRING),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    4,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_typed_list_load_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(1),
                            MirOperand::ConstInt(crate::runtime::TAG_STRING),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_release".to_string(),
                        args: vec![
                            MirOperand::ConstInt(crate::runtime::TAG_STRING),
                            MirOperand::Local(4),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    6,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_typed_list_store_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(99),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    7,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_typed_list_store_f64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstFloat(3.25),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![
                            TyKind::Int64,
                            TyKind::Int64,
                            TyKind::Float64,
                            TyKind::Int64,
                        ],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    8,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_typed_list_store_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(crate::runtime::TAG_STRING),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![
                            TyKind::Int64,
                            TyKind::Int64,
                            TyKind::Int64,
                            TyKind::Int64,
                            TyKind::Int64,
                            TyKind::Int64,
                        ],
                        ret_ty: TyKind::Void,
                    },
                ),
            ],
            locals,
        );

        let result = DeadAssignElimPass.run(&mut module, &mut PassContext::new(OptLevel::O2));
        assert!(result.changed);
        let kept_dsts: Vec<LocalId> = module.functions[0].blocks[0]
            .stmts
            .iter()
            .map(|MirStmt::Assign(dst, _)| *dst)
            .collect();
        assert_eq!(kept_dsts, vec![4, 5, 6, 7, 8]);
    }

    #[test]
    fn dce_preserves_unused_gc_collect_statement_and_weak_runtime_helpers() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "obj".to_string(),
                ty: TyKind::Object,
            },
            MirLocal {
                id: 1,
                name: "_gc_count_unused".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 2,
                name: "weak_cb".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 3,
                name: "_upgraded_unused".to_string(),
                ty: TyKind::Object,
            },
            MirLocal {
                id: 4,
                name: "_field_upgraded_unused".to_string(),
                ty: TyKind::Object,
            },
            MirLocal {
                id: 5,
                name: "_void_sink".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_obj_new".to_string(),
                        args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Object,
                    },
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_weak_downgrade".to_string(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::Object],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_weak_load".to_string(),
                        args: vec![MirOperand::Local(2)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Object,
                    },
                ),
                MirStmt::Assign(
                    5,
                    MirRValue::RuntimeCall {
                        func: "talqor_obj_store_weak".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(24),
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![
                            TyKind::Object,
                            TyKind::Int64,
                            TyKind::Object,
                            TyKind::Int64,
                        ],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    4,
                    MirRValue::RuntimeCall {
                        func: "talqor_obj_load_weak".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(24),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Object, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Object,
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_gc_collect".to_string(),
                        args: vec![],
                        arg_types: vec![],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            locals,
        );

        let result = DeadAssignElimPass.run(&mut module, &mut PassContext::new(OptLevel::O2));
        assert!(!result.changed);
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 6);

        optimize_module(&mut module, OptimizeOptions::new(OptLevel::O2))
            .expect("O2 optimization with weak and gc_collect calls should succeed");
        let callees: Vec<&str> = module.functions[0].blocks[0]
            .stmts
            .iter()
            .filter_map(|MirStmt::Assign(_, rv)| match rv {
                MirRValue::RuntimeCall { func, .. } => Some(func.as_str()),
                _ => None,
            })
            .collect();
        assert!(
            callees.contains(&"talqor_gc_collect"),
            "talqor_gc_collect() statement must never be eliminated by DCE: {callees:?}"
        );
        assert!(callees.contains(&"talqor_weak_downgrade"));
        assert!(callees.contains(&"talqor_weak_load"));
        assert!(callees.contains(&"talqor_obj_store_weak"));
        assert!(callees.contains(&"talqor_obj_load_weak"));
    }

    #[test]
    fn dce_preserves_potentially_trapping_int_div_and_mod_but_drops_safe_ones() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "x".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 1,
                name: "y".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 2,
                name: "dead_i".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 3,
                name: "dead_f".to_string(),
                ty: TyKind::Float64,
            },
        ];
        let mut module = single_block_module(
            vec![
                // Must be preserved (may trap):
                MirStmt::Assign(
                    2,
                    MirRValue::BinaryOp(
                        BinaryOp::Div,
                        MirOperand::ConstInt(1),
                        MirOperand::ConstInt(0),
                        TyKind::Int64,
                    ),
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::BinaryOp(
                        BinaryOp::Mod,
                        MirOperand::ConstInt(1),
                        MirOperand::ConstInt(0),
                        TyKind::Int64,
                    ),
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::BinaryOp(
                        BinaryOp::Div,
                        MirOperand::ConstInt(i64::MIN),
                        MirOperand::ConstInt(-1),
                        TyKind::Int64,
                    ),
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::BinaryOp(
                        BinaryOp::Div,
                        MirOperand::Local(0),
                        MirOperand::ConstInt(-1),
                        TyKind::Int64,
                    ),
                ),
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
                    2,
                    MirRValue::BinaryOp(
                        BinaryOp::Mod,
                        MirOperand::Local(0),
                        MirOperand::Local(1),
                        TyKind::Int64,
                    ),
                ),
                // Must be deleted (proven non-trapping):
                MirStmt::Assign(
                    2,
                    MirRValue::BinaryOp(
                        BinaryOp::Div,
                        MirOperand::Local(0),
                        MirOperand::ConstInt(2),
                        TyKind::Int64,
                    ),
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::BinaryOp(
                        BinaryOp::Mod,
                        MirOperand::Local(0),
                        MirOperand::ConstInt(2),
                        TyKind::Int64,
                    ),
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::BinaryOp(
                        BinaryOp::Mod,
                        MirOperand::Local(0),
                        MirOperand::ConstInt(-1),
                        TyKind::Int64,
                    ),
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::BinaryOp(
                        BinaryOp::Mod,
                        MirOperand::ConstInt(i64::MIN),
                        MirOperand::ConstInt(-1),
                        TyKind::Int64,
                    ),
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::BinaryOp(
                        BinaryOp::Div,
                        MirOperand::ConstInt(10),
                        MirOperand::ConstInt(-1),
                        TyKind::Int64,
                    ),
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::BinaryOp(
                        BinaryOp::Div,
                        MirOperand::ConstFloat(1.0),
                        MirOperand::ConstFloat(0.0),
                        TyKind::Float64,
                    ),
                ),
            ],
            locals,
        );

        let result = DeadAssignElimPass.run(&mut module, &mut PassContext::new(OptLevel::O1));
        assert!(result.changed);
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 6);
    }

    #[test]
    fn dce_keeps_unused_owned_arc_copy_immediately_after_retain() {
        let node_ty = TyKind::Nullable(Box::new(TyKind::Class("City".to_string())));
        let mut module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "unused_retained_alias".to_string(),
                sig: MirFuncSig {
                    params: vec![node_ty.clone()],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    MirLocal { id: 0, name: "node".to_string(), ty: node_ty.clone() },
                    MirLocal { id: 1, name: "_ret".to_string(), ty: TyKind::Void },
                    MirLocal { id: 2, name: "cur".to_string(), ty: node_ty },
                ],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                    MirOperand::Local(0),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(0))),
                    ],
                    terminator: Some(MirTerminator::ReturnVoid),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        };

        let result = DeadAssignElimPass.run(&mut module, &mut PassContext::new(OptLevel::O1));
        assert!(!result.changed);
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 2);
    }
}
