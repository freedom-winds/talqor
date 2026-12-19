use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::{LocalId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator};

use super::analysis::{analyze_control_flow, analyze_loops, DominatorTree};
use super::effect::{classify_runtime_call, RuntimeEffect};
use super::escape_v2::{analyze_escape_v2, EscapeReason};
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
    TypedArcPtr {
        dst: LocalId,
        tag: i64,
    },
    TypedValueStruct {
        box_tmp: LocalId,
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
    check_mode: i64,
    has_early_non_exit_escape: bool,
}

fn rewrite_list_iteration(func: &mut MirFunction) -> bool {
    let cfg = analyze_control_flow(func);
    let dom = DominatorTree::compute(func, &cfg);
    let loops = analyze_loops(func, &cfg, &dom);
    let mut changed = false;

    for loop_info in loops {
        let Some(mut pattern) = match_list_iter_pattern(func, &loop_info) else {
            continue;
        };
        if list_mutated_in_loop(func, &loop_info.body, pattern.list_local) {
            continue;
        }
        pattern.check_mode = if can_use_unchecked_mode_in_iter_loop(
            func,
            &loop_info.body,
            pattern.list_local,
        ) {
            0
        } else {
            1
        };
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
        exit,
        iter_local,
    ) {
        return None;
    }

    let has_early_non_exit_escape = loop_has_non_exit_escape(func, &loop_info.body, exit);

    Some(ListIterPattern {
        preheader,
        header,
        body,
        exit,
        iter_local,
        list_local,
        has_next_local,
        body_kind,
        check_mode: 1,
        has_early_non_exit_escape,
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
        elem_ty => {
            if matches!(elem_ty, TyKind::Class(_) | TyKind::Object) && block.stmts.len() >= 3 {
                if let (
                    MirStmt::Assign(
                        box_tmp,
                        MirRValue::RuntimeCall {
                            func: data_func,
                            args: data_args,
                            ..
                        },
                    ),
                    MirStmt::Assign(
                        _,
                        MirRValue::RuntimeCall {
                            func: unbox_func,
                            args: unbox_args,
                            ..
                        },
                    ),
                    MirStmt::Assign(
                        _,
                        MirRValue::RuntimeCall {
                            func: rel_func,
                            args: rel_args,
                            ..
                        },
                    ),
                ) = (&block.stmts[0], &block.stmts[1], &block.stmts[2])
                {
                    if is_iter_next_data_call(data_func, data_args, iter_local)
                        && unbox_func == "talqor_intrinsic_struct_unbox"
                        && matches!(
                            unbox_args.as_slice(),
                            [MirOperand::Local(_), MirOperand::Local(src), MirOperand::ConstInt(_)]
                                if *src == *box_tmp
                        )
                        && rel_func == "talqor_arc_release"
                        && matches!(
                            rel_args.as_slice(),
                            [MirOperand::ConstInt(tag), MirOperand::Local(src)]
                                if *tag == crate::runtime::TAG_OBJECT && *src == *box_tmp
                        )
                    {
                        return Some((
                            ListIterBodyKind::TypedValueStruct { box_tmp: *box_tmp },
                            1,
                        ));
                    }
                }
            }
            if elem_ty.is_pointer() && block.stmts.len() >= 2 {
                if let (
                    MirStmt::Assign(
                        _,
                        MirRValue::RuntimeCall {
                            func: rel_func,
                            args: rel_args,
                            ..
                        },
                    ),
                    MirStmt::Assign(
                        dst,
                        MirRValue::RuntimeCall {
                            func: data_func,
                            args: data_args,
                            ..
                        },
                    ),
                ) = (&block.stmts[0], &block.stmts[1])
                {
                    if rel_func == "talqor_arc_release"
                        && is_iter_next_data_call(data_func, data_args, iter_local)
                    {
                        if let [MirOperand::ConstInt(tag), MirOperand::Local(var_local)] =
                            rel_args.as_slice()
                        {
                            if *var_local == *dst
                                && *tag == elem_ty.tag()
                                && crate::runtime::is_arc_tag(*tag)
                            {
                                return Some((
                                    ListIterBodyKind::TypedArcPtr {
                                        dst: *dst,
                                        tag: *tag,
                                    },
                                    2,
                                ));
                            }
                        }
                    }
                }
            }
            None
        }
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

fn is_iter_arc_release_stmt(stmt: &MirStmt, iter_local: LocalId) -> bool {
    matches!(
        stmt,
        MirStmt::Assign(
            _,
            MirRValue::RuntimeCall {
                func,
                args,
                ..
            },
        ) if func == "talqor_arc_release"
            && matches!(
                args.as_slice(),
                [MirOperand::ConstInt(tag), MirOperand::Local(src)]
                    if *tag == crate::runtime::TAG_ITERATOR && *src == iter_local
            )
    )
}

fn is_iter_zero_reset_stmt(stmt: &MirStmt, iter_local: LocalId) -> bool {
    matches!(
        stmt,
        MirStmt::Assign(dst, MirRValue::Use(MirOperand::ConstInt(0))) if *dst == iter_local
    )
}

fn is_paired_list_retain_stmt(stmt: &MirStmt, list_local: LocalId) -> bool {
    matches!(
        stmt,
        MirStmt::Assign(
            _,
            MirRValue::RuntimeCall {
                func,
                args,
                ..
            },
        ) if func == "talqor_arc_retain"
            && matches!(
                args.as_slice(),
                [MirOperand::ConstInt(tag), MirOperand::Local(src)]
                    if *tag == crate::runtime::TAG_LIST && *src == list_local
            )
    )
}

fn loop_has_non_exit_escape(
    func: &MirFunction,
    body: &std::collections::BTreeSet<u32>,
    exit_id: u32,
) -> bool {
    body.iter().any(|block_id| {
        match func.blocks[*block_id as usize].terminator.as_ref() {
            Some(MirTerminator::Return(_)) | Some(MirTerminator::ReturnVoid) => true,
            Some(MirTerminator::Goto(target)) => !body.contains(target) && *target != exit_id,
            Some(MirTerminator::Branch {
                then_block,
                else_block,
                ..
            }) => {
                (!body.contains(then_block) && *then_block != exit_id)
                    || (!body.contains(else_block) && *else_block != exit_id)
            }
            None => true,
        }
    })
}

fn iter_local_only_used_by_pattern(
    func: &MirFunction,
    preheader_id: u32,
    header_id: u32,
    has_next_local: LocalId,
    body_id: u32,
    body_prefix_len: usize,
    exit_id: u32,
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
                if block.id == exit_id && is_iter_zero_reset_stmt(stmt, iter_local) {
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
            if block.id == exit_id && is_iter_arc_release_stmt(stmt, iter_local) {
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

    let preheader_has_paired_retain = {
        let stmts = &func.blocks[pattern.preheader as usize].stmts;
        stmts.windows(2).any(|pair| {
            is_paired_list_retain_stmt(&pair[0], pattern.list_local)
                && matches!(
                    &pair[1],
                    MirStmt::Assign(dst, MirRValue::RuntimeCall { func, .. })
                        if *dst == pattern.iter_local && func == "talqor_iter_from_list"
                )
        })
    };
    let exit_has_iter_release = func.blocks[pattern.exit as usize]
        .stmts
        .iter()
        .any(|stmt| is_iter_arc_release_stmt(stmt, pattern.iter_local));
    let list_was_moved = func.moved_locals.contains(&pattern.list_local);
    let rewrite_exit_release_to_list = exit_has_iter_release
        && (preheader_has_paired_retain || list_was_moved)
        && !pattern.has_early_non_exit_escape;
    let pop_preheader_retain = preheader_has_paired_retain && !rewrite_exit_release_to_list;
    if list_was_moved && !preheader_has_paired_retain && !rewrite_exit_release_to_list {
        func.moved_locals.remove(&pattern.list_local);
    }

    let preheader = &mut func.blocks[pattern.preheader as usize];
    let mut replacement = Vec::with_capacity(preheader.stmts.len() + 1);
    for stmt in std::mem::take(&mut preheader.stmts) {
        if matches!(
            &stmt,
            MirStmt::Assign(dst, MirRValue::RuntimeCall { func, .. })
                if *dst == pattern.iter_local && func == "talqor_iter_from_list"
        ) {
            if pop_preheader_retain
                && replacement
                    .last()
                    .is_some_and(|prev| is_paired_list_retain_stmt(prev, pattern.list_local))
            {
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
            let intrinsic = MirRuntimeIntrinsic::TypedListLoadI64;
            body.stmts[0] = MirStmt::Assign(
                dst,
                MirRValue::RuntimeCall {
                    func: intrinsic.runtime_name().to_string(),
                    args: vec![
                        MirOperand::Local(pattern.list_local),
                        MirOperand::Local(idx_local),
                        MirOperand::ConstInt(pattern.check_mode),
                    ],
                    arg_types: intrinsic.arg_types(),
                    ret_ty: intrinsic.ret_ty(),
                },
            );
        }
        ListIterBodyKind::TypedFloat64 { dst } => {
            let intrinsic = MirRuntimeIntrinsic::TypedListLoadF64;
            body.stmts.splice(
                0..2,
                [MirStmt::Assign(
                    dst,
                    MirRValue::RuntimeCall {
                        func: intrinsic.runtime_name().to_string(),
                        args: vec![
                            MirOperand::Local(pattern.list_local),
                            MirOperand::Local(idx_local),
                            MirOperand::ConstInt(pattern.check_mode),
                        ],
                        arg_types: intrinsic.arg_types(),
                        ret_ty: intrinsic.ret_ty(),
                    },
                )],
            );
        }
        ListIterBodyKind::TypedArcPtr { dst, tag } => {
            let intrinsic = MirRuntimeIntrinsic::TypedListLoadPtr;
            body.stmts[1] = MirStmt::Assign(
                dst,
                MirRValue::RuntimeCall {
                    func: intrinsic.runtime_name().to_string(),
                    args: vec![
                        MirOperand::Local(pattern.list_local),
                        MirOperand::Local(idx_local),
                        MirOperand::ConstInt(tag),
                        MirOperand::ConstInt(pattern.check_mode),
                    ],
                    arg_types: intrinsic.arg_types(),
                    ret_ty: intrinsic.ret_ty(),
                },
            );
        }
        ListIterBodyKind::TypedValueStruct { box_tmp } => {
            let intrinsic = MirRuntimeIntrinsic::TypedListLoadPtr;
            body.stmts[0] = MirStmt::Assign(
                box_tmp,
                MirRValue::RuntimeCall {
                    func: intrinsic.runtime_name().to_string(),
                    args: vec![
                        MirOperand::Local(pattern.list_local),
                        MirOperand::Local(idx_local),
                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                        MirOperand::ConstInt(pattern.check_mode),
                    ],
                    arg_types: intrinsic.arg_types(),
                    ret_ty: intrinsic.ret_ty(),
                },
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

    let exit_block = &mut func.blocks[pattern.exit as usize];
    if !exit_block.stmts.is_empty() {
        let mut exit_stmts = Vec::with_capacity(exit_block.stmts.len());
        for stmt in std::mem::take(&mut exit_block.stmts) {
            if is_iter_zero_reset_stmt(&stmt, pattern.iter_local) {
                continue;
            }
            if is_iter_arc_release_stmt(&stmt, pattern.iter_local) {
                if rewrite_exit_release_to_list {
                    let MirStmt::Assign(rel_dst, _) = stmt;
                    exit_stmts.push(MirStmt::Assign(
                        rel_dst,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_release".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_LIST),
                                MirOperand::Local(pattern.list_local),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
                continue;
            }
            exit_stmts.push(stmt);
        }
        exit_block.stmts = exit_stmts;
    }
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

fn list_aliases_in_func(
    func: &MirFunction,
    list_local: LocalId,
) -> std::collections::BTreeSet<LocalId> {
    let mut aliases = std::collections::BTreeSet::from([list_local]);
    loop {
        let before = aliases.len();
        for block in &func.blocks {
            for stmt in &block.stmts {
                if let MirStmt::Assign(dst, MirRValue::Use(MirOperand::Local(src))) = stmt {
                    if aliases.contains(src) || aliases.contains(dst) {
                        aliases.insert(*dst);
                        aliases.insert(*src);
                    }
                }
            }
        }
        if aliases.len() == before {
            return aliases;
        }
    }
}

fn is_fresh_list_alloc_callee(callee: &str) -> bool {
    matches!(
        callee,
        "talqor_list_new"
            | "talqor_list_with_capacity"
            | "talqor_list_slice"
            | "talqor_typed_list_with_capacity"
            | "talqor_typed_list_fill_i64"
            | "talqor_typed_list_fill_f64"
            | "talqor_list_fill_dynamic"
            | "talqor_list_clone_to_dynamic"
            | "talqor_list_clone_to_typed"
            | "talqor_list_cast_from_tagged"
    )
}

fn aliases_come_from_fresh_list(
    func: &MirFunction,
    aliases: &std::collections::BTreeSet<LocalId>,
) -> bool {
    if aliases
        .iter()
        .any(|alias| (*alias as usize) < func.sig.params.len())
    {
        return false;
    }
    let mut ctors = 0usize;
    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if !aliases.contains(dst) {
                continue;
            }
            match rvalue {
                MirRValue::Use(MirOperand::Local(src)) if aliases.contains(src) => {}
                MirRValue::RuntimeCall { func: callee, .. }
                    if is_fresh_list_alloc_callee(callee) =>
                {
                    ctors += 1;
                }
                _ => return false,
            }
        }
    }
    ctors == 1
}

fn is_proven_non_escaping_fresh_list(
    func: &MirFunction,
    aliases: &std::collections::BTreeSet<LocalId>,
) -> bool {
    let escape = analyze_escape_v2(func);
    aliases_come_from_fresh_list(func, aliases)
        && aliases
            .iter()
            .all(|alias| escape.pointer_locals.contains(alias))
        && !aliases.iter().any(|alias| {
            let root = escape.canonical_local(*alias);
            escape
                .reasons
                .get(&root)
                .is_some_and(|reasons| reasons.iter().any(|r| *r != EscapeReason::Returned))
        })
}

fn can_use_unchecked_mode_in_iter_loop(
    func: &MirFunction,
    body: &std::collections::BTreeSet<u32>,
    list_local: LocalId,
) -> bool {
    let aliases = list_aliases_in_func(func, list_local);
    if is_proven_non_escaping_fresh_list(func, &aliases) {
        return true;
    }

    !body.iter().any(|block_id| {
        func.blocks[*block_id as usize].stmts.iter().any(|stmt| {
            let MirStmt::Assign(_, rvalue) = stmt;
            match rvalue {
                MirRValue::Call { .. }
                | MirRValue::VirtualCall { .. }
                | MirRValue::ClosureCall { .. } => true,
                MirRValue::RuntimeCall {
                    func: callee, args, ..
                } => {
                    if matches!(
                        classify_runtime_call(callee),
                        RuntimeEffect::Pure
                            | RuntimeEffect::ReadOnly
                            | RuntimeEffect::AllocOnly
                            | RuntimeEffect::RetainRelease
                    ) || callee.starts_with("talqor_print_")
                        || callee.starts_with("talqor_write_")
                        || matches!(
                            callee.as_str(),
                            "talqor_intrinsic_mem_store_i64"
                                | "talqor_intrinsic_mem_store_f64"
                                | "talqor_intrinsic_obj_store_ptr"
                                | "talqor_intrinsic_struct_unbox"
                                | "talqor_intrinsic_typed_list_store_i64"
                                | "talqor_intrinsic_typed_list_store_f64"
                                | "talqor_intrinsic_typed_list_store_ptr"
                                | "talqor_list_set"
                                | "talqor_list_set_f64"
                                | "talqor_vec_set"
                                | "talqor_iter_from_list"
                                | "talqor_iter_has_next"
                                | "talqor_iter_next_tag"
                                | "talqor_iter_next_data"
                                | "talqor_intrinsic_list_iter_next_fast"
                        )
                    {
                        return false;
                    }
                    if matches!(
                        callee.as_str(),
                        "talqor_typed_list_push_i64"
                            | "talqor_typed_list_push_f64"
                            | "talqor_typed_list_push_ptr"
                            | "talqor_list_push"
                            | "talqor_list_push_f64"
                            | "talqor_append"
                            | "talqor_intrinsic_list_push_reserved"
                    ) {
                        let target_is_fresh_non_aliasing =
                            args.first().and_then(local_operand).is_some_and(|target| {
                                let target_aliases = list_aliases_in_func(func, target);
                                target_aliases.is_disjoint(&aliases)
                                    && aliases_come_from_fresh_list(func, &target_aliases)
                            });
                        return !target_is_fresh_non_aliasing;
                    }
                    true
                }
                _ => false,
            }
        })
    })
}

fn list_mutated_in_loop(
    func: &MirFunction,
    body: &std::collections::BTreeSet<u32>,
    list_local: LocalId,
) -> bool {
    let aliases = list_aliases_in_func(func, list_local);
    let proven_non_escaping_fresh = is_proven_non_escaping_fresh_list(func, &aliases);
    body.iter().any(|block_id| {
        func.blocks[*block_id as usize].stmts.iter().any(|stmt| {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if aliases.contains(dst) {
                return true;
            }
            match rvalue {
                MirRValue::Call { args, .. } => {
                    !proven_non_escaping_fresh
                        || args
                            .iter()
                            .filter_map(local_operand)
                            .any(|local| aliases.contains(&local))
                }
                MirRValue::ClosureCall { closure, args, .. } => {
                    !proven_non_escaping_fresh
                        || local_operand(closure).is_some_and(|local| aliases.contains(&local))
                        || args
                            .iter()
                            .filter_map(local_operand)
                            .any(|local| aliases.contains(&local))
                }
                MirRValue::VirtualCall { receiver, args, .. } => {
                    !proven_non_escaping_fresh
                        || local_operand(receiver).is_some_and(|local| aliases.contains(&local))
                        || args
                            .iter()
                            .filter_map(local_operand)
                            .any(|local| aliases.contains(&local))
                }
                MirRValue::RuntimeCall { func, args, .. } => {
                    matches!(
                        func.as_str(),
                        "talqor_append"
                            | "talqor_list_push"
                            | "talqor_list_push_f64"
                            | "talqor_typed_list_push_i64"
                            | "talqor_typed_list_push_f64"
                            | "talqor_typed_list_push_ptr"
                            | "talqor_intrinsic_list_push_reserved"
                            | "talqor_intrinsic_buffer_i64_clear"
                            | "talqor_list_set"
                            | "talqor_list_set_f64"
                            | "talqor_intrinsic_typed_list_store_i64"
                            | "talqor_intrinsic_typed_list_store_f64"
                            | "talqor_intrinsic_typed_list_store_ptr"
                    ) && args
                        .first()
                        .and_then(local_operand)
                        .is_some_and(|local| aliases.contains(&local))
                }
                _ => false,
            }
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
            MirStmt::Assign(3, MirRValue::RuntimeCall { func, args, ret_ty: TyKind::Int64, .. })
                if func == "talqor_intrinsic_typed_list_load_i64"
                    && args.last() == Some(&MirOperand::ConstInt(0))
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
            MirStmt::Assign(4, MirRValue::RuntimeCall { func, args, ret_ty: TyKind::Float64, .. })
                if func == "talqor_intrinsic_typed_list_load_f64"
                    && args.last() == Some(&MirOperand::ConstInt(0))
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

    #[test]
    fn rewrites_typed_arc_ptr_and_value_struct_iteration_and_balances_exit_list_release() {
        let node_ty = TyKind::Class("Node".to_string());
        let list_node_ty = TyKind::list_of(node_ty.clone());

        // 1) `TypedArcPtr` (`list[Node]`) with paired preheader `talqor_arc_retain(TAG_LIST, xs)`
        // and `exit_block` `talqor_arc_release(TAG_ITERATOR, iter)` -> rewrites exit release to
        // `talqor_arc_release(TAG_LIST, xs)` and keeps pre-release of `item` in body.
        let mut arc_module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "typed_arc_ptr_iter".to_string(),
                sig: MirFuncSig {
                    params: vec![list_node_ty.clone()],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "xs".to_string(),
                        ty: list_node_ty.clone(),
                    },
                    MirLocal {
                        id: 1,
                        name: "iter".to_string(),
                        ty: TyKind::Iterator,
                    },
                    MirLocal {
                        id: 2,
                        name: "has_next".to_string(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 3,
                        name: "item".to_string(),
                        ty: node_ty.clone(),
                    },
                    MirLocal {
                        id: 4,
                        name: "sink".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_retain".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(crate::runtime::TAG_LIST),
                                        MirOperand::Local(0),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(
                                1,
                                MirRValue::RuntimeCall {
                                    func: "talqor_iter_from_list".to_string(),
                                    args: vec![MirOperand::Local(0)],
                                    arg_types: vec![TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(3, MirRValue::Use(MirOperand::ConstInt(0))),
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
                                arg_types: vec![TyKind::Int64],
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
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                        MirOperand::Local(3),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(
                                3,
                                MirRValue::RuntimeCall {
                                    func: "talqor_iter_next_data".to_string(),
                                    args: vec![MirOperand::Local(1)],
                                    arg_types: vec![TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 3,
                        stmts: vec![
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                        MirOperand::Local(3),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(3, MirRValue::Use(MirOperand::ConstInt(0))),
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(crate::runtime::TAG_ITERATOR),
                                        MirOperand::Local(1),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(0))),
                        ],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        };

        assert!(
            ListDirectIterationPass
                .run(&mut arc_module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        crate::mir::opt::verify_module(&arc_module)
            .expect("rewritten TypedArcPtr MIR must verify");
        let arc_fn = &arc_module.functions[0];
        // Preheader keeps paired `talqor_arc_retain(TAG_LIST, xs)`.
        assert!(arc_fn.blocks[0].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                    if func == "talqor_arc_retain"
                        && args
                            == &[
                                MirOperand::ConstInt(crate::runtime::TAG_LIST),
                                MirOperand::Local(0),
                            ]
            )
        }));
        // Body keeps `talqor_arc_release(TAG_OBJECT, item)` at stmts[0] and emits `TypedListLoadPtr` at stmts[1].
        assert!(matches!(
            &arc_fn.blocks[2].stmts[0],
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) if func == "talqor_arc_release"
        ));
        assert!(matches!(
            &arc_fn.blocks[2].stmts[1],
            MirStmt::Assign(3, MirRValue::RuntimeCall { func, args, .. })
                if func == "talqor_intrinsic_typed_list_load_ptr"
                    && args[2] == MirOperand::ConstInt(crate::runtime::TAG_OBJECT)
                    && args[3] == MirOperand::ConstInt(0)
        ));
        // Exit block rewrote `talqor_arc_release(TAG_ITERATOR, iter)` into `talqor_arc_release(TAG_LIST, xs)`.
        assert!(arc_fn.blocks[3].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                    if func == "talqor_arc_release"
                        && args
                            == &[
                                MirOperand::ConstInt(crate::runtime::TAG_LIST),
                                MirOperand::Local(0),
                            ]
            )
        }));
        assert!(!arc_fn.blocks[3].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                    if func == "talqor_arc_release"
                        && args.first() == Some(&MirOperand::ConstInt(crate::runtime::TAG_ITERATOR))
            )
        }));

        // 2) Synthetic test WITHOUT preceding `talqor_arc_retain` deletes `talqor_arc_release(TAG_ITERATOR, iter)`.
        // Also tests `TypedValueStruct` (`box_tmp = iter_next_data; struct_unbox; arc_release(TAG_OBJECT, box_tmp)`).
        let vec3_ty = TyKind::Class("Vec3".to_string());
        let list_vec3_ty = TyKind::list_of(vec3_ty.clone());
        let mut struct_module = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "typed_value_struct_iter".to_string(),
                sig: MirFuncSig {
                    params: vec![list_vec3_ty.clone()],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "xs".to_string(),
                        ty: list_vec3_ty,
                    },
                    MirLocal {
                        id: 1,
                        name: "iter".to_string(),
                        ty: TyKind::Iterator,
                    },
                    MirLocal {
                        id: 2,
                        name: "has_next".to_string(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 3,
                        name: "v_slot".to_string(),
                        ty: vec3_ty,
                    },
                    MirLocal {
                        id: 4,
                        name: "box_tmp".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 5,
                        name: "sink".to_string(),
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
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Int64,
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
                                arg_types: vec![TyKind::Int64],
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
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_iter_next_data".to_string(),
                                    args: vec![MirOperand::Local(1)],
                                    arg_types: vec![TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                5,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_struct_unbox".to_string(),
                                    args: vec![
                                        MirOperand::Local(3),
                                        MirOperand::Local(4),
                                        MirOperand::ConstInt(7),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(
                                5,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                        MirOperand::Local(4),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 3,
                        stmts: vec![MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_ITERATOR),
                                    MirOperand::Local(1),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        )],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        };

        assert!(
            ListDirectIterationPass
                .run(&mut struct_module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        crate::mir::opt::verify_module(&struct_module)
            .expect("rewritten TypedValueStruct MIR must verify");
        let struct_fn = &struct_module.functions[0];
        assert!(matches!(
            &struct_fn.blocks[2].stmts[0],
            MirStmt::Assign(4, MirRValue::RuntimeCall { func, args, .. })
                if func == "talqor_intrinsic_typed_list_load_ptr"
                    && args[2] == MirOperand::ConstInt(crate::runtime::TAG_OBJECT)
                    && args[3] == MirOperand::ConstInt(0)
        ));
        assert!(matches!(
            &struct_fn.blocks[2].stmts[1],
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                if func == "talqor_intrinsic_struct_unbox"
        ));
        assert!(matches!(
            &struct_fn.blocks[2].stmts[2],
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                if func == "talqor_arc_release"
        ));
        assert!(
            struct_fn.blocks[3].stmts.is_empty(),
            "synthetic test without preheader retain must delete TAG_ITERATOR release"
        );
    }

    #[test]
    fn p2_bce_3_skips_direct_iteration_when_user_call_in_loop_may_grow_list() {
        let list_int_ty = TyKind::list_of(TyKind::Int64);
        let make_iter_with_call = |fresh_local_list: bool, pass_list_arg: bool| -> MirModule {
            let mut preheader_stmts = Vec::new();
            let params = if fresh_local_list {
                preheader_stmts.push(MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_with_capacity".to_string(),
                        args: vec![MirOperand::ConstInt(4)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: list_int_ty.clone(),
                    },
                ));
                vec![]
            } else {
                vec![list_int_ty.clone()]
            };
            preheader_stmts.push(MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_iter_from_list".to_string(),
                    args: vec![MirOperand::Local(0)],
                    arg_types: vec![list_int_ty.clone()],
                    ret_ty: TyKind::Iterator,
                },
            ));
            let call_args = if pass_list_arg {
                vec![MirOperand::Local(0)]
            } else {
                vec![]
            };
            MirModule {
                externs: vec![],
                type_layouts: Default::default(),
                functions: vec![MirFunction {
                    name: "iter_with_user_call".to_string(),
                    sig: MirFuncSig {
                        params,
                        return_ty: TyKind::Void,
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
                            name: "sink".to_string(),
                            ty: TyKind::Void,
                        },
                    ],
                    blocks: vec![
                        MirBlock {
                            id: 0,
                            stmts: preheader_stmts,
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
                                    MirRValue::Call {
                                        func: "user_call".to_string(),
                                        args: call_args,
                                        ret_ty: TyKind::Void,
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
            }
        };

        // 1) `for x in xs { user_call(xs) }` (parameter `xs` passed to `user_call`)
        // 2) `for x in xs { user_call(xs) }` (fresh local `xs` passed to `user_call`)
        // 3) `for x in xs { user_call() }` (parameter `xs` that could alias state mutated by `user_call`)
        for (fresh_local, pass_list_arg) in [(false, true), (true, true), (false, false)] {
            let mut module = make_iter_with_call(fresh_local, pass_list_arg);
            crate::mir::opt::verify_module(&module).expect("input MIR must verify");
            assert!(
                !ListDirectIterationPass
                    .run(&mut module, &mut PassContext::new(OptLevel::O2))
                    .changed
            );
            let func = &module.functions[0];
            assert!(func.blocks[0].stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(1, MirRValue::RuntimeCall { func, .. })
                        if func == "talqor_iter_from_list"
                )
            }));
            assert!(func.blocks[1].stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(2, MirRValue::RuntimeCall { func, .. })
                        if func == "talqor_iter_has_next"
                )
            }));
        }
    }
}
