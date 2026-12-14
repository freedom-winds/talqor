use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::{LocalId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator};

use super::analysis::{analyze_control_flow, analyze_loops, DominatorTree};
use super::intrinsic::MirRuntimeIntrinsic;
use super::liveness::{locals_used_in_rvalue, locals_used_in_terminator};
use super::pass::{MirPass, OptLevel, PassContext, PassResult};

#[derive(Debug, Default)]
pub struct ListDirectIterationPass;

impl MirPass for ListDirectIterationPass {
    fn name(&self) -> &'static str {
        "list-direct-iteration"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_container_fusion {
            return PassResult::unchanged();
        }

        let mut changed = false;
        for func in &mut module.functions {
            changed |= rewrite_list_iteration(func);
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ListIterBodyKind {
    TaggedPair {
        tag_local: LocalId,
        data_local: LocalId,
    },
    TypedScalarI64 {
        dst: LocalId,
    },
    TypedFloat64 {
        dst: LocalId,
    },
}

#[derive(Debug, Clone, Copy)]
struct ListIterPattern {
    preheader: u32,
    header: u32,
    body: u32,
    exit: u32,
    iter_local: LocalId,
    list_local: LocalId,
    has_next_local: LocalId,
    body_kind: ListIterBodyKind,
}

fn rewrite_list_iteration(func: &mut MirFunction) -> bool {
    let cfg = analyze_control_flow(func);
    let dom = DominatorTree::compute(func, &cfg);
    let loops = analyze_loops(func, &cfg, &dom);
    let mut changed = false;

    for loop_info in loops {
        let Some(pattern) = match_list_iter_pattern(func, &loop_info) else {
            continue;
        };
        if list_mutated_in_loop(func, &loop_info.body, pattern.list_local) {
            continue;
        }
        apply_list_iter_pattern(func, pattern);
        changed = true;
    }

    changed
}

fn match_list_iter_pattern(
    func: &MirFunction,
    loop_info: &super::analysis::LoopInfo,
) -> Option<ListIterPattern> {
    let preheader = loop_info.preheader?;
    let header = loop_info.header;
    let header_block = &func.blocks[header as usize];
    let MirTerminator::Branch {
        cond,
        then_block,
        else_block,
    } = header_block.terminator.as_ref()?
    else {
        return None;
    };
    let body = if loop_info.body.contains(then_block) && !loop_info.body.contains(else_block) {
        *then_block
    } else if loop_info.body.contains(else_block) && !loop_info.body.contains(then_block) {
        *else_block
    } else {
        return None;
    };
    let exit = if body == *then_block {
        *else_block
    } else {
        *then_block
    };
    let has_next_local = local_operand(cond)?;
    let iter_local = match_iter_has_next(header_block, has_next_local)?;
    let list_local = match_iter_from_list(&func.blocks[preheader as usize], iter_local)?;
    let list_elem_ty = func
        .locals
        .get(list_local as usize)
        .and_then(|local| local.ty.list_elem());
    let (body_kind, body_prefix_len) =
        match_iter_body(func, body, iter_local, list_elem_ty)?;
    if !iter_local_only_used_by_pattern(
        func,
        preheader,
        header,
        has_next_local,
        body,
        body_prefix_len,
        iter_local,
    ) {
        return None;
    }

    Some(ListIterPattern {
        preheader,
        header,
        body,
        exit,
        iter_local,
        list_local,
        has_next_local,
        body_kind,
    })
}

fn match_iter_has_next(block: &crate::mir::MirBlock, cond_local: LocalId) -> Option<LocalId> {
    block.stmts.iter().find_map(|stmt| match stmt {
        MirStmt::Assign(
            dst,
            MirRValue::RuntimeCall {
                func, args, ret_ty, ..
            },
        ) if *dst == cond_local && func == "talqor_iter_has_next" && *ret_ty == TyKind::Int64 => {
            args.first().and_then(local_operand)
        }
        _ => None,
    })
}

fn match_iter_from_list(block: &crate::mir::MirBlock, iter_local: LocalId) -> Option<LocalId> {
    block.stmts.iter().find_map(|stmt| match stmt {
        MirStmt::Assign(
            dst,
            MirRValue::RuntimeCall {
                func, args, ret_ty, ..
            },
        ) if *dst == iter_local
            && func == "talqor_iter_from_list"
            && matches!(ret_ty, TyKind::Iterator | TyKind::Int64) =>
        {
            args.first().and_then(local_operand)
        }
        _ => None,
    })
}

fn is_iter_next_data_call(func: &str, args: &[MirOperand], iter_local: LocalId) -> bool {
    matches!(
        func,
        "talqor_iter_next_data" | "talqor_intrinsic_list_iter_next_fast"
    ) && matches!(args, [MirOperand::Local(local)] if *local == iter_local)
}

fn match_iter_body(
    func: &MirFunction,
    body_id: u32,
    iter_local: LocalId,
    list_elem_ty: Option<&TyKind>,
) -> Option<(ListIterBodyKind, usize)> {
    let block = &func.blocks[body_id as usize];
    if let Some((tag_local, data_local)) = match_iter_next_pair(block, iter_local) {
        return Some((
            ListIterBodyKind::TaggedPair {
                tag_local,
                data_local,
            },
            2,
        ));
    }

    match list_elem_ty? {
        TyKind::Int64 | TyKind::Bool => {
            let MirStmt::Assign(
                dst,
                MirRValue::RuntimeCall {
                    func: data_func,
                    args: data_args,
                    ..
                },
            ) = block.stmts.first()?
            else {
                return None;
            };
            if !is_iter_next_data_call(data_func, data_args, iter_local) {
                return None;
            }
            Some((ListIterBodyKind::TypedScalarI64 { dst: *dst }, 1))
        }
        TyKind::Float64 => {
            if block.stmts.len() < 2 {
                return None;
            }
            let MirStmt::Assign(
                raw,
                MirRValue::RuntimeCall {
                    func: data_func,
                    args: data_args,
                    ..
                },
            ) = &block.stmts[0]
            else {
                return None;
            };
            let MirStmt::Assign(
                dst,
                MirRValue::RuntimeCall {
                    func: cast_func,
                    args: cast_args,
                    ret_ty,
                    ..
                },
            ) = &block.stmts[1]
            else {
                return None;
            };
            if !is_iter_next_data_call(data_func, data_args, iter_local)
                || cast_func != "talqor_float_cast"
                || *ret_ty != TyKind::Float64
                || !matches!(
                    cast_args.as_slice(),
                    [MirOperand::ConstInt(tag), MirOperand::Local(src)]
                        if *tag == crate::runtime::TAG_FLOAT && *src == *raw
                )
                || *dst == *raw
                || !raw_temp_only_used_in_cast(func, body_id, *raw)
            {
                return None;
            }
            Some((ListIterBodyKind::TypedFloat64 { dst: *dst }, 2))
        }
        _ => None,
    }
}

fn match_iter_next_pair(
    block: &crate::mir::MirBlock,
    iter_local: LocalId,
) -> Option<(LocalId, LocalId)> {
    if block.stmts.len() < 2 {
        return None;
    }
    let MirStmt::Assign(
        tag_local,
        MirRValue::RuntimeCall {
            func: tag_func,
            args: tag_args,
            ..
        },
    ) = &block.stmts[0]
    else {
        return None;
    };
    let MirStmt::Assign(
        data_local,
        MirRValue::RuntimeCall {
            func: data_func,
            args: data_args,
            ..
        },
    ) = &block.stmts[1]
    else {
        return None;
    };
    if tag_func != "talqor_iter_next_tag"
        || !matches!(tag_args.as_slice(), [MirOperand::Local(local)] if *local == iter_local)
    {
        return None;
    }
    if !is_iter_next_data_call(data_func, data_args, iter_local) {
        return None;
    }
    Some((*tag_local, *data_local))
}

fn raw_temp_only_used_in_cast(func: &MirFunction, body_id: u32, raw: LocalId) -> bool {
    for block in &func.blocks {
        for (stmt_idx, MirStmt::Assign(dst, rvalue)) in block.stmts.iter().enumerate() {
            if block.id == body_id && stmt_idx == 0 {
                continue;
            }
            if *dst == raw {
                return false;
            }
            if !(block.id == body_id && stmt_idx == 1) && locals_used_in_rvalue(rvalue).contains(&raw)
            {
                return false;
            }
        }
        if block
            .terminator
            .as_ref()
            .is_some_and(|term| locals_used_in_terminator(term).contains(&raw))
        {
            return false;
        }
    }
    true
}

fn iter_local_only_used_by_pattern(
    func: &MirFunction,
    preheader_id: u32,
    header_id: u32,
    has_next_local: LocalId,
    body_id: u32,
    body_prefix_len: usize,
    iter_local: LocalId,
) -> bool {
    let mut preheader_defs = 0usize;
    let mut header_uses = 0usize;
    for block in &func.blocks {
        for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if *dst == iter_local {
                if block.id == preheader_id
                    && matches!(rvalue, MirRValue::RuntimeCall { func, .. } if func == "talqor_iter_from_list")
                {
                    preheader_defs += 1;
                    continue;
                }
                return false;
            }
            if !locals_used_in_rvalue(rvalue).contains(&iter_local) {
                continue;
            }
            if block.id == header_id
                && *dst == has_next_local
                && matches!(rvalue, MirRValue::RuntimeCall { func, .. } if func == "talqor_iter_has_next")
            {
                header_uses += 1;
                continue;
            }
            if block.id == body_id && stmt_idx < body_prefix_len {
                continue;
            }
            return false;
        }
        if block
            .terminator
            .as_ref()
            .is_some_and(|term| locals_used_in_terminator(term).contains(&iter_local))
        {
            return false;
        }
    }
    preheader_defs == 1 && header_uses == 1
}

fn apply_list_iter_pattern(func: &mut MirFunction, pattern: ListIterPattern) {
    let idx_local = add_local(func, "__list_iter_idx", TyKind::Int64);
    let len_local = add_local(func, "__list_iter_len", TyKind::Int64);
    if let Some(local) = func.locals.get_mut(pattern.has_next_local as usize) {
        local.ty = TyKind::Bool;
    }

    let preheader = &mut func.blocks[pattern.preheader as usize];
    let mut replacement = Vec::with_capacity(preheader.stmts.len() + 1);
    for stmt in std::mem::take(&mut preheader.stmts) {
        if matches!(
            &stmt,
            MirStmt::Assign(dst, MirRValue::RuntimeCall { func, .. })
                if *dst == pattern.iter_local && func == "talqor_iter_from_list"
        ) {
            if matches!(
                replacement.last(),
                Some(MirStmt::Assign(
                    _,
                    MirRValue::RuntimeCall {
                        func: prev_func,
                        args: prev_args,
                        ..
                    },
                )) if prev_func == "talqor_arc_retain"
                    && matches!(
                        prev_args.as_slice(),
                        [MirOperand::ConstInt(tag), MirOperand::Local(src)]
                            if *tag == crate::runtime::TAG_LIST && *src == pattern.list_local
                    )
            ) {
                replacement.pop();
            }
            replacement.push(MirStmt::Assign(
                idx_local,
                MirRValue::Use(MirOperand::ConstInt(0)),
            ));
            let intrinsic = MirRuntimeIntrinsic::ListLenKnown;
            replacement.push(MirStmt::Assign(
                len_local,
                MirRValue::RuntimeCall {
                    func: intrinsic.runtime_name().to_string(),
                    args: vec![MirOperand::Local(pattern.list_local)],
                    arg_types: intrinsic.arg_types(),
                    ret_ty: intrinsic.ret_ty(),
                },
            ));
        } else {
            replacement.push(stmt);
        }
    }
    preheader.stmts = replacement;

    for stmt in &mut func.blocks[pattern.header as usize].stmts {
        if matches!(stmt, MirStmt::Assign(dst, _) if *dst == pattern.has_next_local) {
            *stmt = MirStmt::Assign(
                pattern.has_next_local,
                MirRValue::BinaryOp(
                    BinaryOp::Lt,
                    MirOperand::Local(idx_local),
                    MirOperand::Local(len_local),
                    TyKind::Bool,
                ),
            );
        }
    }

    let list_ty = func
        .locals
        .get(pattern.list_local as usize)
        .map(|local| local.ty.clone())
        .filter(TyKind::is_list)
        .unwrap_or_else(TyKind::untyped_list);
    let body = &mut func.blocks[pattern.body as usize];
    match pattern.body_kind {
        ListIterBodyKind::TaggedPair {
            tag_local,
            data_local,
        } => {
            body.stmts[0] = MirStmt::Assign(
                tag_local,
                MirRValue::RuntimeCall {
                    func: "talqor_list_get_tag".to_string(),
                    args: vec![
                        MirOperand::Local(pattern.list_local),
                        MirOperand::Local(idx_local),
                    ],
                    arg_types: vec![list_ty.clone(), TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            );
            body.stmts[1] = MirStmt::Assign(
                data_local,
                MirRValue::RuntimeCall {
                    func: "talqor_list_get_data".to_string(),
                    args: vec![
                        MirOperand::Local(pattern.list_local),
                        MirOperand::Local(idx_local),
                    ],
                    arg_types: vec![list_ty, TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            );
        }
        ListIterBodyKind::TypedScalarI64 { dst } => {
            body.stmts[0] = MirStmt::Assign(
                dst,
                MirRValue::RuntimeCall {
                    func: "talqor_list_get_data".to_string(),
                    args: vec![
                        MirOperand::Local(pattern.list_local),
                        MirOperand::Local(idx_local),
                    ],
                    arg_types: vec![list_ty, TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            );
        }
        ListIterBodyKind::TypedFloat64 { dst } => {
            body.stmts.splice(
                0..2,
                [MirStmt::Assign(
                    dst,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_get_data_f64".to_string(),
                        args: vec![
                            MirOperand::Local(pattern.list_local),
                            MirOperand::Local(idx_local),
                        ],
                        arg_types: vec![list_ty, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                )],
            );
        }
    }
    body.stmts.push(MirStmt::Assign(
        idx_local,
        MirRValue::BinaryOp(
            BinaryOp::Add,
            MirOperand::Local(idx_local),
            MirOperand::ConstInt(1),
            TyKind::Int64,
        ),
    ));
    let _ = pattern.exit;
}

fn add_local(func: &mut MirFunction, prefix: &str, ty: TyKind) -> LocalId {
    let id = func.locals.len() as LocalId;
    func.locals.push(crate::mir::MirLocal {
        id,
        name: format!("{}_{}", prefix, id),
        ty,
    });
    id
}

fn list_mutated_in_loop(
    func: &MirFunction,
    body: &std::collections::BTreeSet<u32>,
    list_local: LocalId,
) -> bool {
    body.iter().any(|block_id| {
        func.blocks[*block_id as usize].stmts.iter().any(|stmt| {
            let MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. }) = stmt else {
                return false;
            };
            matches!(
                func.as_str(),
                "talqor_append"
                    | "talqor_list_push"
                    | "talqor_list_push_f64"
                    | "talqor_intrinsic_list_push_reserved"
                    | "talqor_list_set"
                    | "talqor_list_set_f64"
            ) && matches!(args.first(), Some(MirOperand::Local(local)) if *local == list_local)
        })
    })
}

fn local_operand(operand: &MirOperand) -> Option<LocalId> {
    match operand {
        MirOperand::Local(local) => Some(*local),
        MirOperand::ConstInt(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::mir::{MirBlock, MirFuncSig, MirLocal};

    use super::*;

    #[test]
    fn rewrites_simple_list_iterator_loop() {
        let mut module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "list_iter".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "list".to_string(),
                        ty: TyKind::untyped_list(),
                    },
                    MirLocal {
                        id: 1,
                        name: "iter".to_string(),
                        ty: TyKind::Iterator,
                    },
                    MirLocal {
                        id: 2,
                        name: "has_next".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "tag".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 4,
                        name: "data".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_iter_from_list".to_string(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![TyKind::untyped_list()],
                                ret_ty: TyKind::Iterator,
                            },
                        )],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_iter_has_next".to_string(),
                                args: vec![MirOperand::Local(1)],
                                arg_types: vec![TyKind::Iterator],
                                ret_ty: TyKind::Int64,
                            },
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
                                    func: "talqor_iter_next_tag".to_string(),
                                    args: vec![MirOperand::Local(1)],
                                    arg_types: vec![TyKind::Iterator],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_iter_next_data".to_string(),
                                    args: vec![MirOperand::Local(1)],
                                    arg_types: vec![TyKind::Iterator],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 3,
                        stmts: vec![],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        };

        let pass = ListDirectIterationPass;
        assert!(
            pass.run(&mut module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        let func = &module.functions[0];
        assert!(!func.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                        if func.starts_with("talqor_iter_")
                )
            })
        }));
    }

    #[test]
    fn rewrites_typed_int_list_direct_iteration_without_tag_load() {
        let list_int_ty = TyKind::list_of(TyKind::Int64);
        let mut module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "typed_int_iter".to_string(),
                sig: MirFuncSig {
                    params: vec![list_int_ty.clone()],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "xs".to_string(),
                        ty: list_int_ty.clone(),
                    },
                    MirLocal {
                        id: 1,
                        name: "iter".to_string(),
                        ty: TyKind::Iterator,
                    },
                    MirLocal {
                        id: 2,
                        name: "has_next".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "x".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 4,
                        name: "acc".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(4, MirRValue::Use(MirOperand::ConstInt(0))),
                            MirStmt::Assign(
                                1,
                                MirRValue::RuntimeCall {
                                    func: "talqor_iter_from_list".to_string(),
                                    args: vec![MirOperand::Local(0)],
                                    arg_types: vec![list_int_ty],
                                    ret_ty: TyKind::Iterator,
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_iter_has_next".to_string(),
                                args: vec![MirOperand::Local(1)],
                                arg_types: vec![TyKind::Iterator],
                                ret_ty: TyKind::Int64,
                            },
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
                                    func: "talqor_intrinsic_list_iter_next_fast".to_string(),
                                    args: vec![MirOperand::Local(1)],
                                    arg_types: vec![TyKind::Iterator],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                4,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(4),
                                    MirOperand::Local(3),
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
            }],
        };

        assert!(
            ListDirectIterationPass
                .run(&mut module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        crate::mir::opt::verify_module(&module).expect("rewritten list[int] MIR must verify");
        let func = &module.functions[0];
        assert!(matches!(
            &func.blocks[2].stmts[0],
            MirStmt::Assign(3, MirRValue::RuntimeCall { func, ret_ty: TyKind::Int64, .. })
                if func == "talqor_list_get_data"
        ));
        assert!(!func.blocks.iter().flat_map(|b| &b.stmts).any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func.starts_with("talqor_iter_")
                        || func == "talqor_intrinsic_list_iter_next_fast"
                        || func == "talqor_list_get_tag"
            )
        }));
    }

    #[test]
    fn rewrites_typed_float_list_direct_iteration_and_skips_pointer_element_lists() {
        let list_float_ty = TyKind::list_of(TyKind::Float64);
        let mut module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "typed_float_iter".to_string(),
                sig: MirFuncSig {
                    params: vec![list_float_ty.clone()],
                    return_ty: TyKind::Float64,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "xs".to_string(),
                        ty: list_float_ty.clone(),
                    },
                    MirLocal {
                        id: 1,
                        name: "iter".to_string(),
                        ty: TyKind::Iterator,
                    },
                    MirLocal {
                        id: 2,
                        name: "has_next".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "raw".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 4,
                        name: "x".to_string(),
                        ty: TyKind::Float64,
                    },
                    MirLocal {
                        id: 5,
                        name: "acc".to_string(),
                        ty: TyKind::Float64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(5, MirRValue::Use(MirOperand::ConstFloat(0.0))),
                            MirStmt::Assign(
                                1,
                                MirRValue::RuntimeCall {
                                    func: "talqor_iter_from_list".to_string(),
                                    args: vec![MirOperand::Local(0)],
                                    arg_types: vec![list_float_ty],
                                    ret_ty: TyKind::Iterator,
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_iter_has_next".to_string(),
                                args: vec![MirOperand::Local(1)],
                                arg_types: vec![TyKind::Iterator],
                                ret_ty: TyKind::Int64,
                            },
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
                                    func: "talqor_iter_next_data".to_string(),
                                    args: vec![MirOperand::Local(1)],
                                    arg_types: vec![TyKind::Iterator],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_float_cast".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                                        MirOperand::Local(3),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Float64,
                                },
                            ),
                            MirStmt::Assign(
                                5,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(5),
                                    MirOperand::Local(4),
                                    TyKind::Float64,
                                ),
                            ),
                        ],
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
            }],
        };

        assert!(
            ListDirectIterationPass
                .run(&mut module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        crate::mir::opt::verify_module(&module).expect("rewritten list[float] MIR must verify");
        let func = &module.functions[0];
        assert!(matches!(
            &func.blocks[2].stmts[0],
            MirStmt::Assign(4, MirRValue::RuntimeCall { func, ret_ty: TyKind::Float64, .. })
                if func == "talqor_list_get_data_f64"
        ));
        assert!(!func.blocks.iter().flat_map(|b| &b.stmts).any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func.starts_with("talqor_iter_") || func == "talqor_float_cast"
            )
        }));

        // Pointer-element `list[Node]` tagless body must NOT be rewritten to unretained `list_get_data`.
        let list_obj_ty = TyKind::list_of(TyKind::Class("Node".to_string()));
        let mut ptr_module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "typed_obj_iter".to_string(),
                sig: MirFuncSig {
                    params: vec![list_obj_ty.clone()],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "xs".to_string(),
                        ty: list_obj_ty.clone(),
                    },
                    MirLocal {
                        id: 1,
                        name: "iter".to_string(),
                        ty: TyKind::Iterator,
                    },
                    MirLocal {
                        id: 2,
                        name: "has_next".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "item".to_string(),
                        ty: TyKind::Class("Node".to_string()),
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_iter_from_list".to_string(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![list_obj_ty],
                                ret_ty: TyKind::Iterator,
                            },
                        )],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_iter_has_next".to_string(),
                                args: vec![MirOperand::Local(1)],
                                arg_types: vec![TyKind::Iterator],
                                ret_ty: TyKind::Int64,
                            },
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
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_iter_next_data".to_string(),
                                args: vec![MirOperand::Local(1)],
                                arg_types: vec![TyKind::Iterator],
                                ret_ty: TyKind::Int64,
                            },
                        )],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 3,
                        stmts: vec![],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        };

        assert!(
            !ListDirectIterationPass
                .run(&mut ptr_module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
    }
}
