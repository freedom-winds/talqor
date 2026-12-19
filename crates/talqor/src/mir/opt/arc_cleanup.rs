use std::collections::{BTreeMap, HashMap, HashSet};

use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::{
    LocalId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator, MirTypeLayout,
};

use super::liveness::{
    live_after_each_statement, locals_used_in_rvalue, locals_used_in_terminator,
};
use super::pass::{MirPass, PassContext, PassResult};
use super::{classify_runtime_call, RuntimeEffect};

#[derive(Debug, Default)]
pub struct ArcCleanupPass;

impl MirPass for ArcCleanupPass {
    fn name(&self) -> &'static str {
        "arc_cleanup"
    }

    fn run(&self, module: &mut MirModule, _ctx: &mut PassContext) -> PassResult {
        let heap_ptr_immutable_funcs = compute_heap_ptr_immutable_funcs(module);
        let borrowed_params = compute_borrowed_params(module, &heap_ptr_immutable_funcs);
        let type_layouts = &module.type_layouts;

        let changed = module.functions.iter_mut().fold(false, |changed, func| {
            let fn_changed = if heap_ptr_immutable_funcs.contains(&func.name) {
                apply_heap_ptr_immutable_elision(func, type_layouts)
            } else {
                cleanup_function(
                    func,
                    &heap_ptr_immutable_funcs,
                    &borrowed_params,
                    type_layouts,
                )
            };
            fn_changed || changed
        });
        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

fn is_value_struct_ty(ty: &TyKind, type_layouts: &BTreeMap<String, MirTypeLayout>) -> bool {
    matches!(ty, TyKind::Class(name) if type_layouts.get(name).is_some_and(|l| l.is_structure))
}

fn arc_managed_local_tag(
    ty: &TyKind,
    type_layouts: &BTreeMap<String, MirTypeLayout>,
) -> Option<i64> {
    if is_value_struct_ty(ty, type_layouts) {
        return None;
    }
    crate::codegen::arc_cleanup_tag(ty)
}

fn function_references_local(func: &MirFunction, needle: LocalId) -> bool {
    for block in &func.blocks {
        for MirStmt::Assign(dst, rvalue) in &block.stmts {
            if *dst == needle || locals_used_in_rvalue(rvalue).contains(&needle) {
                return true;
            }
        }
        if let Some(term) = block.terminator.as_ref() {
            if locals_used_in_terminator(term).contains(&needle) {
                return true;
            }
        }
    }
    false
}

fn function_assigns_local(func: &MirFunction, needle: LocalId) -> bool {
    func.blocks.iter().any(|block| {
        block
            .stmts
            .iter()
            .any(|MirStmt::Assign(dst, _)| *dst == needle)
    })
}

fn compute_heap_ptr_immutable_funcs(module: &MirModule) -> HashSet<String> {
    let type_layouts = &module.type_layouts;
    let mut candidates = HashSet::new();

    for func in &module.functions {
        if func.name == "__talqor_main"
            || func.is_async_resume
            || func.is_closure_body
            || func.sig.return_ty.is_pointer()
            || func.sig.return_ty == TyKind::Any
            || func.locals.iter().any(|l| l.ty == TyKind::Any)
            || func.blocks.is_empty()
        {
            continue;
        }

        // Guard against synthetic unit-test MIR fixtures that omit entry parameter retains
        // or reference unassigned non-parameter pointer locals.
        let mut arc_fixture_valid = true;
        for param in 0..func.sig.params.len() as LocalId {
            let Some(expected_tag) =
                arc_managed_local_tag(&func.locals[param as usize].ty, type_layouts)
            else {
                continue;
            };
            let has_entry_retain = func.blocks[0]
                .stmts
                .iter()
                .any(|stmt| is_retain_of(stmt, param, expected_tag));
            if !func.moved_locals.contains(&param) && !has_entry_retain {
                arc_fixture_valid = false;
                break;
            }
        }
        if !arc_fixture_valid {
            continue;
        }

        for local in func.locals.iter().skip(func.sig.params.len()) {
            if arc_managed_local_tag(&local.ty, type_layouts).is_some()
                && function_references_local(func, local.id)
                && !function_assigns_local(func, local.id)
            {
                arc_fixture_valid = false;
                break;
            }
        }
        if !arc_fixture_valid {
            continue;
        }

        candidates.insert(func.name.clone());
    }

    let mut changed = true;
    while changed {
        changed = false;
        for func in &module.functions {
            if !candidates.contains(&func.name) {
                continue;
            }
            let all_ok = func.blocks.iter().all(|block| {
                block.stmts.iter().all(|MirStmt::Assign(dst, rvalue)| {
                    rvalue_preserves_heap_ptr_immutability(
                        func,
                        *dst,
                        rvalue,
                        &candidates,
                        type_layouts,
                    )
                })
            });
            if !all_ok {
                candidates.remove(&func.name);
                changed = true;
            }
        }
    }

    candidates
}

fn rvalue_preserves_heap_ptr_immutability(
    func: &MirFunction,
    dst: LocalId,
    rvalue: &MirRValue,
    immutable_funcs: &HashSet<String>,
    type_layouts: &BTreeMap<String, MirTypeLayout>,
) -> bool {
    match rvalue {
        MirRValue::Use(_)
        | MirRValue::BinaryOp(..)
        | MirRValue::UnaryOp(..)
        | MirRValue::PowInt(..)
        | MirRValue::PowFloat(..)
        | MirRValue::FuncAddr(_) => true,
        MirRValue::Call { func: callee, .. } => immutable_funcs.contains(callee),
        MirRValue::RuntimeCall {
            func: callee, args, ..
        } => {
            if callee == "talqor_arc_retain" || callee == "talqor_arc_release" {
                return matches!(
                    args.as_slice(),
                    [MirOperand::ConstInt(tag), MirOperand::Local(loc)]
                        if func
                            .locals
                            .get(*loc as usize)
                            .and_then(|l| arc_managed_local_tag(&l.ty, type_layouts))
                            == Some(*tag)
                );
            }
            if callee == "talqor_intrinsic_obj_load_ptr"
                || callee == "talqor_intrinsic_typed_list_load_ptr"
            {
                return args.len() == 4
                    && matches!(
                        args.get(2),
                        Some(MirOperand::ConstInt(tag))
                            if func
                                .locals
                                .get(dst as usize)
                                .and_then(|l| arc_managed_local_tag(&l.ty, type_layouts))
                                == Some(*tag)
                    );
            }
            if matches!(
                callee.as_str(),
                "talqor_intrinsic_mem_load_i64"
                    | "talqor_intrinsic_mem_load_f64"
                    | "talqor_intrinsic_mem_store_i64"
                    | "talqor_intrinsic_mem_store_f64"
                    | "talqor_intrinsic_typed_list_load_i64"
                    | "talqor_intrinsic_typed_list_load_f64"
                    | "talqor_intrinsic_typed_list_store_i64"
                    | "talqor_intrinsic_typed_list_store_f64"
                    | "talqor_intrinsic_list_len_known"
                    | "talqor_list_len"
                    | "talqor_intrinsic_vector_len_known"
                    | "talqor_vec_len"
                    | "talqor_str_len"
                    | "talqor_str_byte_len"
            ) {
                return true;
            }
            classify_runtime_call(callee) == RuntimeEffect::Pure
        }
        MirRValue::ClosureCall { .. }
        | MirRValue::VirtualCall { .. }
        | MirRValue::PrintInt(_)
        | MirRValue::PrintFloat(_)
        | MirRValue::PrintBool(_)
        | MirRValue::PrintStr(_)
        | MirRValue::StrFromInt(_)
        | MirRValue::StrFromFloat(_)
        | MirRValue::StrConcat(..)
        | MirRValue::StringLit(_)
        | MirRValue::ImmortalStringLit(_)
        | MirRValue::StringBuilderAppendLiteral { .. } => false,
    }
}

fn apply_heap_ptr_immutable_elision(
    func: &mut MirFunction,
    type_layouts: &BTreeMap<String, MirTypeLayout>,
) -> bool {
    let mut changed = false;

    for local in &func.locals {
        if arc_managed_local_tag(&local.ty, type_layouts).is_some() {
            changed |= func.moved_locals.insert(local.id);
        }
    }

    for block in &mut func.blocks {
        let mut kept = Vec::with_capacity(block.stmts.len());
        for mut stmt in std::mem::take(&mut block.stmts) {
            if matches!(
                &stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func: callee, .. })
                    if callee == "talqor_arc_retain" || callee == "talqor_arc_release"
            ) {
                changed = true;
                continue;
            }
            if let MirStmt::Assign(
                _,
                MirRValue::RuntimeCall {
                    func: callee,
                    args,
                    arg_types,
                    ret_ty,
                },
            ) = &mut stmt
            {
                if callee == "talqor_intrinsic_obj_load_ptr" && args.len() == 4 {
                    let base = args[0].clone();
                    let offset = args[1].clone();
                    let check_null = args[3].clone();
                    *callee = "talqor_intrinsic_mem_load_i64".to_string();
                    *args = vec![base, offset, check_null];
                    *arg_types = vec![TyKind::Int64, TyKind::Int64, TyKind::Int64];
                    *ret_ty = TyKind::Int64;
                    changed = true;
                } else if callee == "talqor_intrinsic_typed_list_load_ptr" && args.len() == 4 {
                    let list = args[0].clone();
                    let idx = args[1].clone();
                    let check_mode = args[3].clone();
                    *callee = "talqor_intrinsic_typed_list_load_i64".to_string();
                    *args = vec![list, idx, check_mode];
                    *arg_types = vec![TyKind::Int64, TyKind::Int64, TyKind::Int64];
                    *ret_ty = TyKind::Int64;
                    changed = true;
                }
            }
            kept.push(stmt);
        }
        block.stmts = kept;
    }

    changed
}

fn compute_borrowed_params(
    module: &MirModule,
    heap_ptr_immutable_funcs: &HashSet<String>,
) -> HashSet<(String, LocalId)> {
    let func_map: HashMap<String, usize> = module
        .functions
        .iter()
        .enumerate()
        .map(|(idx, f)| (f.name.clone(), idx))
        .collect();
    let type_layouts = &module.type_layouts;

    let mut borrowed_params = HashSet::new();
    for func in &module.functions {
        if func.is_async_resume || func.is_closure_body || func.name == "__talqor_main" {
            continue;
        }
        for param in 0..func.sig.params.len() as LocalId {
            if arc_managed_local_tag(&func.locals[param as usize].ty, type_layouts).is_some() {
                borrowed_params.insert((func.name.clone(), param));
            }
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        let snapshot: Vec<(String, LocalId)> = borrowed_params.iter().cloned().collect();
        for (func_name, param) in snapshot {
            if heap_ptr_immutable_funcs.contains(&func_name) {
                continue;
            }
            let Some(&func_idx) = func_map.get(&func_name) else {
                borrowed_params.remove(&(func_name, param));
                changed = true;
                continue;
            };
            if !parameter_is_borrow_only_ip(
                &module.functions[func_idx],
                param,
                &borrowed_params,
                &func_map,
            ) {
                borrowed_params.remove(&(func_name, param));
                changed = true;
            }
        }
    }

    borrowed_params
}

fn elide_intra_block_borrowed_ptr_loads(
    func: &mut MirFunction,
    heap_ptr_immutable_funcs: &HashSet<String>,
    borrowed_params: &HashSet<(String, LocalId)>,
    type_layouts: &BTreeMap<String, MirTypeLayout>,
) -> bool {
    if func.name == "__talqor_main" || func.is_async_resume {
        return false;
    }

    let mut any_changed = false;
    loop {
        let mut iter_changed = false;
        for local_idx in func.sig.params.len()..func.locals.len() {
            let t = local_idx as LocalId;
            if func.moved_locals.contains(&t) {
                continue;
            }
            let Some(expected_tag) = arc_managed_local_tag(&func.locals[local_idx].ty, type_layouts)
            else {
                continue;
            };
            if try_elide_single_block_borrowed_load(
                func,
                t,
                expected_tag,
                heap_ptr_immutable_funcs,
                borrowed_params,
            ) {
                iter_changed = true;
                any_changed = true;
            }
        }
        if !iter_changed {
            break;
        }
    }
    any_changed
}

fn try_elide_single_block_borrowed_load(
    func: &mut MirFunction,
    t: LocalId,
    expected_tag: i64,
    heap_ptr_immutable_funcs: &HashSet<String>,
    borrowed_params: &HashSet<(String, LocalId)>,
) -> bool {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum BorrowLoadKind {
        ObjField { offset: i64 },
        TypedList,
    }

    let mut real_def: Option<(usize, usize, LocalId, BorrowLoadKind)> = None;
    let mut zero_defs_in_block: Vec<(usize, usize)> = Vec::new();

    for (b_idx, block) in func.blocks.iter().enumerate() {
        for (s_idx, stmt) in block.stmts.iter().enumerate() {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if *dst != t {
                continue;
            }
            if matches!(rvalue, MirRValue::Use(MirOperand::ConstInt(0))) {
                zero_defs_in_block.push((b_idx, s_idx));
                continue;
            }
            if real_def.is_some() {
                return false;
            }
            let MirRValue::RuntimeCall {
                func: load_fn,
                args,
                ..
            } = rvalue
            else {
                return false;
            };
            match (load_fn.as_str(), args.as_slice()) {
                (
                    "talqor_intrinsic_obj_load_ptr",
                    [
                        MirOperand::Local(base_local),
                        MirOperand::ConstInt(offset),
                        MirOperand::ConstInt(tag),
                        MirOperand::ConstInt(_),
                    ],
                ) if *tag == expected_tag && *base_local != t => {
                    real_def = Some((
                        b_idx,
                        s_idx,
                        *base_local,
                        BorrowLoadKind::ObjField { offset: *offset },
                    ));
                }
                (
                    "talqor_intrinsic_typed_list_load_ptr",
                    [
                        MirOperand::Local(base_local),
                        idx_op,
                        MirOperand::ConstInt(tag),
                        MirOperand::ConstInt(_),
                    ],
                ) if *tag == expected_tag
                    && *base_local != t
                    && *idx_op != MirOperand::Local(t) =>
                {
                    real_def = Some((b_idx, s_idx, *base_local, BorrowLoadKind::TypedList));
                }
                _ => return false,
            }
        }
    }

    let Some((def_block, def_stmt_idx, base_local, load_kind)) = real_def else {
        return false;
    };

    if zero_defs_in_block
        .iter()
        .any(|&(b_idx, s_idx)| b_idx != def_block || s_idx <= def_stmt_idx)
    {
        return false;
    }

    // Outside `def_block`, `t` must never be referenced.
    for (b_idx, block) in func.blocks.iter().enumerate() {
        if b_idx == def_block {
            if block
                .terminator
                .as_ref()
                .is_some_and(|term| locals_used_in_terminator(term).contains(&t))
            {
                return false;
            }
            continue;
        }
        if block
            .stmts
            .iter()
            .any(|MirStmt::Assign(_, rvalue)| locals_used_in_rvalue(rvalue).contains(&t))
            || block
                .terminator
                .as_ref()
                .is_some_and(|term| locals_used_in_terminator(term).contains(&t))
        {
            return false;
        }
    }

    let stmts = &func.blocks[def_block].stmts;
    let mut pre_release_indices = HashSet::new();
    for s_idx in 0..def_stmt_idx {
        let stmt = &stmts[s_idx];
        let MirStmt::Assign(_, rvalue) = stmt;
        if !locals_used_in_rvalue(rvalue).contains(&t) {
            continue;
        }
        let Some((rel_dst, rel_tag, rel_local)) = arc_call(stmt, "talqor_arc_release") else {
            return false;
        };
        if rel_local != t || rel_tag != expected_tag || rel_dst == t {
            return false;
        }
        // Ensure the dummy destination of `talqor_arc_release` is never read.
        let rel_dst_used = func.blocks.iter().any(|b| {
            b.stmts
                .iter()
                .any(|MirStmt::Assign(_, rv)| locals_used_in_rvalue(rv).contains(&rel_dst))
                || b.terminator
                    .as_ref()
                    .is_some_and(|term| locals_used_in_terminator(term).contains(&rel_dst))
        });
        if rel_dst_used {
            return false;
        }
        pre_release_indices.insert(s_idx);
    }

    let mut last_use_idx = None;
    for s_idx in (def_stmt_idx + 1)..stmts.len() {
        let MirStmt::Assign(_, rvalue) = &stmts[s_idx];
        if locals_used_in_rvalue(rvalue).contains(&t) {
            last_use_idx = Some(s_idx);
        }
    }
    let Some(last_use_idx) = last_use_idx else {
        return false;
    };

    let base_has_independent_owner = ((base_local as usize) < func.sig.params.len()
        && !function_assigns_local(func, base_local))
        || !func.moved_locals.contains(&base_local);

    for s_idx in (def_stmt_idx + 1)..=last_use_idx {
        let stmt = &stmts[s_idx];
        let MirStmt::Assign(stmt_dst, stmt_rvalue) = stmt;
        if *stmt_dst == base_local || *stmt_dst == t {
            return false;
        }

        let uses_t = locals_used_in_rvalue(stmt_rvalue).contains(&t);
        if uses_t {
            let valid_borrow_use = match stmt_rvalue {
                MirRValue::BinaryOp(
                    BinaryOp::Eq | BinaryOp::Ne | BinaryOp::StrictEq,
                    _,
                    _,
                    _,
                ) => true,
                MirRValue::RuntimeCall {
                    func: callee, args, ..
                } => {
                    let is_sole_receiver = args.first() == Some(&MirOperand::Local(t))
                        && !args[1..].iter().any(|arg| *arg == MirOperand::Local(t));
                    is_sole_receiver
                        && (matches!(
                            callee.as_str(),
                            "talqor_intrinsic_mem_load_i64"
                                | "talqor_intrinsic_mem_load_f64"
                                | "talqor_intrinsic_mem_store_i64"
                                | "talqor_intrinsic_mem_store_f64"
                                | "talqor_intrinsic_typed_list_load_i64"
                                | "talqor_intrinsic_typed_list_load_f64"
                                | "talqor_intrinsic_typed_list_load_ptr"
                                | "talqor_intrinsic_typed_list_store_i64"
                                | "talqor_intrinsic_typed_list_store_f64"
                                | "talqor_intrinsic_obj_load_ptr"
                                | "talqor_intrinsic_list_len_known"
                                | "talqor_list_len"
                                | "talqor_intrinsic_vector_len_known"
                                | "talqor_vec_len"
                                | "talqor_str_len"
                                | "talqor_str_byte_len"
                        ) || (s_idx == last_use_idx
                            && matches!(load_kind, BorrowLoadKind::ObjField { .. })
                            && callee == "talqor_intrinsic_typed_list_store_ptr"))
                }
                MirRValue::Call {
                    func: callee, args, ..
                } => {
                    heap_ptr_immutable_funcs.contains(callee)
                        && args.iter().enumerate().all(|(arg_idx, arg)| {
                            *arg != MirOperand::Local(t)
                                || borrowed_params.contains(&(callee.clone(), arg_idx as LocalId))
                        })
                }
                _ => false,
            };
            if !valid_borrow_use {
                return false;
            }
        }

        // Verify that no intervening statement can overwrite or drop the backing slot holding `t`.
        let preserves_backing_owner = match stmt_rvalue {
            MirRValue::Use(_)
            | MirRValue::BinaryOp(..)
            | MirRValue::UnaryOp(..)
            | MirRValue::PowInt(..)
            | MirRValue::PowFloat(..)
            | MirRValue::FuncAddr(_)
            | MirRValue::StringLit(_)
            | MirRValue::ImmortalStringLit(_) => true,
            MirRValue::Call { func: callee, .. } => heap_ptr_immutable_funcs.contains(callee),
            MirRValue::RuntimeCall {
                func: callee, args, ..
            } => {
                if callee == "talqor_arc_retain" {
                    true
                } else if callee == "talqor_arc_release" {
                    matches!(
                        arc_call(stmt, "talqor_arc_release"),
                        Some((_, _, rel_local))
                            if rel_local != t
                                && rel_local != base_local
                                && base_has_independent_owner
                    )
                } else if matches!(
                    classify_runtime_call(callee),
                    RuntimeEffect::Pure | RuntimeEffect::ReadOnly
                ) {
                    true
                } else if matches!(
                    callee.as_str(),
                    "talqor_intrinsic_mem_store_i64" | "talqor_intrinsic_mem_store_f64"
                ) {
                    !matches!(
                        (load_kind, args.first(), args.get(1)),
                        (
                            BorrowLoadKind::ObjField { offset },
                            Some(MirOperand::Local(store_base)),
                            Some(MirOperand::ConstInt(store_off))
                        ) if *store_base == base_local && *store_off == offset
                    )
                } else if matches!(
                    callee.as_str(),
                    "talqor_intrinsic_typed_list_store_i64"
                        | "talqor_intrinsic_typed_list_store_f64"
                ) {
                    true
                } else {
                    s_idx == last_use_idx
                        && matches!(load_kind, BorrowLoadKind::ObjField { .. })
                        && callee == "talqor_intrinsic_typed_list_store_ptr"
                        && args.first() == Some(&MirOperand::Local(t))
                        && !args[1..].iter().any(|arg| *arg == MirOperand::Local(t))
                }
            }
            MirRValue::ClosureCall { .. }
            | MirRValue::VirtualCall { .. }
            | MirRValue::PrintInt(_)
            | MirRValue::PrintFloat(_)
            | MirRValue::PrintBool(_)
            | MirRValue::PrintStr(_)
            | MirRValue::StrFromInt(_)
            | MirRValue::StrFromFloat(_)
            | MirRValue::StrConcat(..)
            | MirRValue::StringBuilderAppendLiteral { .. } => false,
        };
        if !preserves_backing_owner {
            return false;
        }
    }

    // Rewrite `def_stmt_idx` to an unretained load, remove pre-releases and post-use zeroings,
    // and mark `t` in `func.moved_locals`.
    let zero_indices: HashSet<usize> = zero_defs_in_block
        .into_iter()
        .filter_map(|(b_idx, s_idx)| (b_idx == def_block && s_idx > last_use_idx).then_some(s_idx))
        .collect();

    if let MirStmt::Assign(
        _,
        MirRValue::RuntimeCall {
            func: callee,
            args,
            arg_types,
            ret_ty,
        },
    ) = &mut func.blocks[def_block].stmts[def_stmt_idx]
    {
        match load_kind {
            BorrowLoadKind::ObjField { .. } => {
                let base = args[0].clone();
                let offset = args[1].clone();
                let check_null = args[3].clone();
                *callee = "talqor_intrinsic_mem_load_i64".to_string();
                *args = vec![base, offset, check_null];
                *arg_types = vec![TyKind::Int64, TyKind::Int64, TyKind::Int64];
                *ret_ty = TyKind::Int64;
            }
            BorrowLoadKind::TypedList => {
                let list = args[0].clone();
                let idx = args[1].clone();
                let check_mode = args[3].clone();
                *callee = "talqor_intrinsic_typed_list_load_i64".to_string();
                *args = vec![list, idx, check_mode];
                *arg_types = vec![TyKind::Int64, TyKind::Int64, TyKind::Int64];
                *ret_ty = TyKind::Int64;
            }
        }
    }

    if !pre_release_indices.is_empty() || !zero_indices.is_empty() {
        let old_stmts = std::mem::take(&mut func.blocks[def_block].stmts);
        func.blocks[def_block].stmts = old_stmts
            .into_iter()
            .enumerate()
            .filter_map(|(idx, stmt)| {
                (!pre_release_indices.contains(&idx) && !zero_indices.contains(&idx))
                    .then_some(stmt)
            })
            .collect();
    }

    func.moved_locals.insert(t);
    true
}

fn cleanup_function(
    func: &mut MirFunction,
    heap_ptr_immutable_funcs: &HashSet<String>,
    borrowed_params: &HashSet<(String, LocalId)>,
    type_layouts: &BTreeMap<String, MirTypeLayout>,
) -> bool {
    let mut changed = elide_intra_block_borrowed_ptr_loads(
        func,
        heap_ptr_immutable_funcs,
        borrowed_params,
        type_layouts,
    );
    let live_after = live_after_each_statement(func);
    let predecessors = predecessor_indices(func);
    let entry_chain = unconditional_entry_chain(func);
    let mut removed_by_block: Vec<HashSet<usize>> = vec![HashSet::new(); func.blocks.len()];

    // Borrow-only pointer parameters do not need the conservative entry
    // retain/backend-exit release pair. Marking the local moved also suppresses
    // backend cleanup, so removing the retain cannot create an unmatched drop.
    if !func.is_async_resume {
        for parameter in 0..func.sig.params.len() as LocalId {
            let Some(expected_tag) =
                arc_managed_local_tag(&func.locals[parameter as usize].ty, type_layouts)
            else {
                continue;
            };
            let is_borrowed = borrowed_params.contains(&(func.name.clone(), parameter))
                || parameter_is_borrow_only(func, parameter);
            if func.moved_locals.contains(&parameter) || !is_borrowed {
                continue;
            }
            if let Some(stmt_idx) = func.blocks[0]
                .stmts
                .iter()
                .position(|stmt| is_retain_of(stmt, parameter, expected_tag))
            {
                removed_by_block[0].insert(stmt_idx);
                changed = true;
                func.moved_locals.insert(parameter);
            }
        }
    }

    for block_idx in 0..func.blocks.len() {
        let stmts = func.blocks[block_idx].stmts.clone();

        // Eliminate an exact balanced pair only inside one straight-line
        // ownership-SSA segment. No call, branch, aliasing use, or exception
        // edge is crossed.
        for stmt_idx in 0..stmts.len().saturating_sub(1) {
            let Some((retain_dst, tag, local)) = arc_call(&stmts[stmt_idx], "talqor_arc_retain")
            else {
                continue;
            };
            let Some((release_dst, release_tag, release_local)) =
                arc_call(&stmts[stmt_idx + 1], "talqor_arc_release")
            else {
                continue;
            };
            if tag == release_tag
                && local == release_local
                && !live_after[block_idx][stmt_idx].contains(&retain_dst)
                && !live_after[block_idx][stmt_idx + 1].contains(&release_dst)
            {
                removed_by_block[block_idx].insert(stmt_idx);
                removed_by_block[block_idx].insert(stmt_idx + 1);
                changed = true;
            }
        }

        for (stmt_idx, stmt) in stmts.iter().enumerate() {
            if let Some(borrowed_local) = borrowed_runtime_result(stmt) {
                changed |= func.moved_locals.insert(borrowed_local);
            }

            let Some(consumed_local) = ownership_transfer_source(stmt, &func.locals) else {
                continue;
            };
            if live_after[block_idx][stmt_idx].contains(&consumed_local)
                || !can_mark_consumed_local_moved(
                    func,
                    &entry_chain,
                    block_idx,
                    stmt_idx,
                    consumed_local,
                )
            {
                continue;
            }

            changed |= func.moved_locals.insert(consumed_local);

            if stmt_idx > 0 {
                if redundant_retain_before_transfer(
                    &stmts[stmt_idx - 1],
                    consumed_local,
                    &func.locals[consumed_local as usize].ty,
                    &live_after[block_idx][stmt_idx - 1],
                ) {
                    removed_by_block[block_idx].insert(stmt_idx - 1);
                    changed = true;
                }
            } else if let Some((pred_idx, pred_stmt_idx)) = redundant_retain_predecessor(
                func,
                &predecessors,
                block_idx,
                consumed_local,
                &live_after,
            ) {
                removed_by_block[pred_idx].insert(pred_stmt_idx);
                changed = true;
            }
        }
    }

    for (block_idx, removed) in removed_by_block.iter_mut().enumerate() {
        if func.name != "__talqor_main" {
            let block = &func.blocks[block_idx];
            let returns_without_local = |local: LocalId| match block.terminator.as_ref() {
                Some(crate::mir::MirTerminator::ReturnVoid) => true,
                Some(crate::mir::MirTerminator::Return(op)) => *op != MirOperand::Local(local),
                _ => false,
            };
            for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
                if removed.contains(&stmt_idx) {
                    continue;
                }
                let Some((release_dst, release_tag, local)) = arc_call(stmt, "talqor_arc_release")
                else {
                    continue;
                };
                if func.moved_locals.contains(&local)
                    || !func
                        .locals
                        .get(local as usize)
                        .is_some_and(|info| info.ty.is_pointer() && info.ty.tag() == release_tag)
                    || live_after[block_idx][stmt_idx].contains(&release_dst)
                    || live_after[block_idx][stmt_idx].contains(&local)
                    || !returns_without_local(local)
                {
                    continue;
                }
                let untouched_until_return = block.stmts[stmt_idx + 1..].iter().all(|tail| {
                    let MirStmt::Assign(dst, rvalue) = tail;
                    *dst != local && !super::liveness::locals_used_in_rvalue(rvalue).contains(&local)
                });
                if untouched_until_return {
                    // DCE deleted the overwriting `local = Use(new_val)` after
                    // `talqor_arc_release(tag, local)`, so backend function-exit
                    // cleanup will release `local` at this block's return.
                    // Drop the pre-return release to prevent double-freeing `local`.
                    removed.insert(stmt_idx);
                    changed = true;
                }
            }
        }
        if !removed.is_empty() {
            let stmts = func.blocks[block_idx].stmts.clone();
            func.blocks[block_idx].stmts = stmts
                .into_iter()
                .enumerate()
                .filter_map(|(stmt_idx, stmt)| (!removed.contains(&stmt_idx)).then_some(stmt))
                .collect();
        }
    }

    changed
}

fn arc_call(stmt: &MirStmt, expected: &str) -> Option<(LocalId, i64, LocalId)> {
    match stmt {
        MirStmt::Assign(dst, MirRValue::RuntimeCall { func, args, .. }) if func == expected => {
            match args.as_slice() {
                [MirOperand::ConstInt(tag), MirOperand::Local(local)] => Some((*dst, *tag, *local)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn is_retain_of(stmt: &MirStmt, local: LocalId, expected_tag: i64) -> bool {
    matches!(arc_call(stmt, "talqor_arc_retain"), Some((_, tag, source)) if tag == expected_tag && source == local)
}

fn parameter_is_borrow_only(func: &MirFunction, parameter: LocalId) -> bool {
    let empty_borrowed = HashSet::new();
    let empty_map = HashMap::new();
    parameter_is_borrow_only_ip(func, parameter, &empty_borrowed, &empty_map)
}

fn parameter_is_borrow_only_ip(
    func: &MirFunction,
    parameter: LocalId,
    borrowed_params: &HashSet<(String, LocalId)>,
    func_map: &HashMap<String, usize>,
) -> bool {
    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if *dst == parameter {
                return false;
            }
            if !rvalue_parameter_use_is_borrowed_ip(rvalue, parameter, borrowed_params, func_map) {
                return false;
            }
        }
        match block.terminator.as_ref() {
            Some(MirTerminator::Return(MirOperand::Local(local))) if *local == parameter => {
                return false;
            }
            Some(MirTerminator::Branch {
                cond: MirOperand::Local(local),
                ..
            }) if *local == parameter => return false,
            _ => {}
        }
    }
    true
}

fn rvalue_parameter_use_is_borrowed_ip(
    rvalue: &MirRValue,
    parameter: LocalId,
    borrowed_params: &HashSet<(String, LocalId)>,
    func_map: &HashMap<String, usize>,
) -> bool {
    let uses =
        |operand: &MirOperand| matches!(operand, MirOperand::Local(local) if *local == parameter);
    match rvalue {
        MirRValue::RuntimeCall { func, args, .. } => {
            if func == "talqor_arc_retain" {
                return true;
            }
            if !args.iter().any(uses) {
                return true;
            }
            // Soundness invariant (ADR 0011): mutating-method receiver borrow elision
            // relies on the caller holding an independent `+1` strong reference to the
            // receiver across the call, so releasing an overwritten pointer slot inside
            // `obj_store_ptr` cannot drop the receiver's refcount to zero mid-method.
            if matches!(
                func.as_str(),
                "talqor_intrinsic_mem_store_i64"
                    | "talqor_intrinsic_mem_store_f64"
                    | "talqor_intrinsic_obj_store_ptr"
                    | "talqor_intrinsic_typed_list_store_i64"
                    | "talqor_intrinsic_typed_list_store_f64"
                    | "talqor_intrinsic_typed_list_store_ptr"
                    | "talqor_typed_list_push_i64"
                    | "talqor_typed_list_push_f64"
                    | "talqor_typed_list_push_ptr"
                    | "talqor_str_byte_len"
                    | "talqor_str_byte_at"
                    | "talqor_str_byte_slice"
                    | "talqor_str_byte_slice_checked"
                    | "talqor_str_char_at"
                    | "talqor_weak_load"
                    | "talqor_obj_load_weak"
                    | "talqor_obj_store_weak"
            ) {
                return args.first().is_some_and(uses) && !args[1..].iter().any(uses);
            }
            matches!(
                classify_runtime_call(func),
                RuntimeEffect::Pure | RuntimeEffect::ReadOnly
            )
        }
        MirRValue::PrintStr(_) => true,
        MirRValue::PrintInt(operand)
        | MirRValue::PrintFloat(operand)
        | MirRValue::PrintBool(operand)
        | MirRValue::StrFromInt(operand)
        | MirRValue::StrFromFloat(operand)
        | MirRValue::UnaryOp(_, operand, _)
        | MirRValue::Use(operand) => !uses(operand),
        MirRValue::BinaryOp(BinaryOp::Eq | BinaryOp::Ne | BinaryOp::StrictEq, _, _, _) => true,
        MirRValue::BinaryOp(_, left, right, _)
        | MirRValue::StrConcat(left, right)
        | MirRValue::PowInt(left, right)
        | MirRValue::PowFloat(left, right) => !uses(left) && !uses(right),
        MirRValue::Call {
            func: callee, args, ..
        } => args.iter().enumerate().all(|(arg_idx, arg)| {
            !uses(arg)
                || (func_map.contains_key(callee)
                    && borrowed_params.contains(&(callee.clone(), arg_idx as LocalId)))
        }),
        MirRValue::ClosureCall { closure, args, .. } => !uses(closure) && !args.iter().any(uses),
        MirRValue::VirtualCall { receiver, args, .. } => !uses(receiver) && !args.iter().any(uses),
        MirRValue::StringBuilderAppendLiteral { builder, .. } => !uses(builder),
        MirRValue::FuncAddr(_) | MirRValue::StringLit(_) | MirRValue::ImmortalStringLit(_) => true,
    }
}

fn predecessor_indices(func: &MirFunction) -> HashMap<u32, Vec<usize>> {
    let mut predecessors: HashMap<u32, Vec<usize>> = HashMap::new();
    for (idx, block) in func.blocks.iter().enumerate() {
        if let Some(crate::mir::MirTerminator::Goto(target)) = block.terminator.as_ref() {
            predecessors.entry(*target).or_default().push(idx);
        }
    }
    predecessors
}

fn unconditional_entry_chain(func: &MirFunction) -> Vec<usize> {
    if func.blocks.is_empty() {
        return Vec::new();
    }
    let mut all_preds: HashMap<u32, Vec<usize>> = HashMap::new();
    for (idx, block) in func.blocks.iter().enumerate() {
        match block.terminator.as_ref() {
            Some(crate::mir::MirTerminator::Goto(target)) => {
                all_preds.entry(*target).or_default().push(idx);
            }
            Some(crate::mir::MirTerminator::Branch {
                then_block,
                else_block,
                ..
            }) => {
                all_preds.entry(*then_block).or_default().push(idx);
                if else_block != then_block {
                    all_preds.entry(*else_block).or_default().push(idx);
                }
            }
            _ => {}
        }
    }
    if all_preds
        .get(&func.blocks[0].id)
        .is_some_and(|preds| !preds.is_empty())
    {
        return Vec::new();
    }

    let mut chain = vec![0usize];
    let mut current = 0usize;
    while let Some(crate::mir::MirTerminator::Goto(target)) = func.blocks[current].terminator.as_ref()
    {
        let Some(next_idx) = func.blocks.iter().position(|b| b.id == *target) else {
            break;
        };
        if all_preds.get(target).map(Vec::as_slice) != Some(&[current])
            || chain.contains(&next_idx)
        {
            break;
        }
        chain.push(next_idx);
        current = next_idx;
    }
    chain
}

fn can_mark_consumed_local_moved(
    func: &MirFunction,
    _entry_chain: &[usize],
    block_idx: usize,
    stmt_idx: usize,
    consumed_local: LocalId,
) -> bool {
    let mut def_sites = Vec::new();
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for (s_idx, MirStmt::Assign(dst, _)) in block.stmts.iter().enumerate() {
            if *dst == consumed_local {
                def_sites.push((b_idx, s_idx));
            }
        }
    }

    let is_param_or_entry_implicit =
        (consumed_local as usize) < func.sig.params.len() || def_sites.is_empty();

    // Any definition at or after `stmt_idx` inside `block_idx` itself could reach a
    // function return after the transfer without being consumed.
    if def_sites
        .iter()
        .any(|&(def_b, def_s)| def_b == block_idx && def_s >= stmt_idx)
    {
        return false;
    }

    let block_id_to_idx: HashMap<u32, usize> = func
        .blocks
        .iter()
        .enumerate()
        .map(|(idx, b)| (b.id, idx))
        .collect();

    // Check whether any path from a definition of `consumed_local` (including function
    // entry block 0 for parameters / entry-implicit test fixtures) can reach
    // `Return`/`ReturnVoid` while bypassing `block_idx`. Entering `block_idx` from
    // predecessors always executes `0..=stmt_idx` before `block_idx`'s terminator,
    // so `block_idx` acts as a barrier.
    let mut visited = HashSet::new();
    let mut queue = std::collections::VecDeque::new();
    if is_param_or_entry_implicit && block_idx != 0 && visited.insert(0usize) {
        queue.push_back(0usize);
    }
    for &(def_b, _def_s) in &def_sites {
        if def_b != block_idx && visited.insert(def_b) {
            queue.push_back(def_b);
        }
    }

    while let Some(curr) = queue.pop_front() {
        if curr == block_idx {
            continue;
        }
        match func.blocks[curr].terminator.as_ref() {
            Some(crate::mir::MirTerminator::Return(_))
            | Some(crate::mir::MirTerminator::ReturnVoid) => {
                return false;
            }
            Some(crate::mir::MirTerminator::Goto(target)) => {
                if let Some(&next) = block_id_to_idx.get(target) {
                    if next != block_idx && visited.insert(next) {
                        queue.push_back(next);
                    }
                }
            }
            Some(crate::mir::MirTerminator::Branch {
                then_block,
                else_block,
                ..
            }) => {
                for target in [then_block, else_block] {
                    if let Some(&next) = block_id_to_idx.get(target) {
                        if next != block_idx && visited.insert(next) {
                            queue.push_back(next);
                        }
                    }
                }
            }
            None => {}
        }
    }

    true
}

fn redundant_retain_predecessor(
    func: &MirFunction,
    predecessors: &HashMap<u32, Vec<usize>>,
    block_idx: usize,
    consumed_local: LocalId,
    live_after: &[Vec<HashSet<LocalId>>],
) -> Option<(usize, usize)> {
    let block_id = func.blocks[block_idx].id;
    let preds = predecessors.get(&block_id)?;
    let [pred_idx] = preds.as_slice() else {
        return None;
    };
    let pred = &func.blocks[*pred_idx];
    let pred_stmt_idx = pred.stmts.len().checked_sub(1)?;
    let source_ty = &func.locals[consumed_local as usize].ty;
    redundant_retain_before_transfer(
        &pred.stmts[pred_stmt_idx],
        consumed_local,
        source_ty,
        &live_after[*pred_idx][pred_stmt_idx],
    )
    .then_some((*pred_idx, pred_stmt_idx))
}

fn ownership_transfer_source(stmt: &MirStmt, locals: &[crate::mir::MirLocal]) -> Option<LocalId> {
    match stmt {
        MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
            if func == "talqor_iter_from_list" =>
        {
            match args.as_slice() {
                [MirOperand::Local(local)] if locals[*local as usize].ty.is_list() => {
                    Some(*local)
                }
                _ => None,
            }
        }
        MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
            if func == "talqor_task_set_awaiting" =>
        {
            match args.as_slice() {
                [_, MirOperand::Local(local)] if locals[*local as usize].ty == TyKind::Task => {
                    Some(*local)
                }
                _ => None,
            }
        }
        MirStmt::Assign(dst, MirRValue::RuntimeCall { func, args, .. })
            if func == "talqor_intrinsic_string_builder_finish" =>
        {
            match args.as_slice() {
                [MirOperand::Local(local)]
                    if *local != *dst && locals[*local as usize].ty == TyKind::String =>
                {
                    Some(*local)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn borrowed_runtime_result(stmt: &MirStmt) -> Option<LocalId> {
    match stmt {
        MirStmt::Assign(dst, MirRValue::RuntimeCall { func, .. })
            if func == "talqor_task_get_awaiting" =>
        {
            Some(*dst)
        }
        _ => None,
    }
}

fn redundant_retain_before_transfer(
    stmt: &MirStmt,
    source: LocalId,
    source_ty: &TyKind,
    live_after: &HashSet<LocalId>,
) -> bool {
    match stmt {
        MirStmt::Assign(dst, MirRValue::RuntimeCall { func, args, .. })
            if func == "talqor_arc_retain" && !live_after.contains(dst) =>
        {
            matches!(
                args.as_slice(),
                [MirOperand::ConstInt(tag), MirOperand::Local(local)]
                    if *tag == source_ty.tag() && *local == source
            )
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::TyKind;
    use crate::mir::{MirBlock, MirFuncSig, MirLocal, MirModule, MirTerminator};
    use crate::runtime;

    use super::*;
    use crate::mir::opt::{verify_module, OptLevel};

    fn single_block_module(stmts: Vec<MirStmt>, locals: Vec<MirLocal>) -> MirModule {
        MirModule {
            functions: vec![MirFunction {
                name: "handoff".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
                },
                locals,
                blocks: vec![MirBlock {
                    id: 0,
                    stmts,
                    terminator: Some(MirTerminator::ReturnVoid),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        }
    }

    #[test]
    fn arc_cleanup_marks_iterator_handoff_as_moved_and_drops_retain() {
        let locals = vec![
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
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_LIST),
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
                        ret_ty: TyKind::Iterator,
                    },
                ),
            ],
            locals,
        );

        let mut ctx = PassContext::new(OptLevel::O2);
        let result = ArcCleanupPass.run(&mut module, &mut ctx);
        assert!(result.changed);

        let func = &module.functions[0];
        assert_eq!(func.blocks[0].stmts.len(), 1);
        assert!(func.moved_locals.contains(&0));
        verify_module(&module).expect("arc cleanup produced invalid MIR");
    }

    #[test]
    fn arc_cleanup_drops_retain_across_trivial_goto_boundary() {
        let locals = vec![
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
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "handoff".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
                },
                locals,
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_LIST),
                                    MirOperand::Local(0),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        )],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_iter_from_list".to_string(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Iterator,
                            },
                        )],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let mut ctx = PassContext::new(OptLevel::O2);
        let result = ArcCleanupPass.run(&mut module, &mut ctx);
        assert!(result.changed);
        assert!(module.functions[0].blocks[0].stmts.is_empty());
        assert_eq!(module.functions[0].blocks[1].stmts.len(), 1);
        verify_module(&module).expect("arc cleanup produced invalid MIR");
    }

    #[test]
    fn arc_cleanup_does_not_cross_branch_join_boundary() {
        let locals = vec![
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
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 3,
                name: "cond".to_string(),
                ty: TyKind::Bool,
            },
        ];
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "handoff".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
                },
                locals,
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_LIST),
                                    MirOperand::Local(0),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        )],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(3),
                            then_block: 1,
                            else_block: 2,
                        }),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_iter_from_list".to_string(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Iterator,
                            },
                        )],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let mut ctx = PassContext::new(OptLevel::O2);
        let result = ArcCleanupPass.run(&mut module, &mut ctx);
        assert!(!result.changed);
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 1);
        assert!(!module.functions[0].moved_locals.contains(&0));
    }

    #[test]
    fn arc_cleanup_conditional_branch_transfer_keeps_retain_and_preserves_entry_local() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "xs".to_string(),
                ty: TyKind::list_of(TyKind::Int64),
            },
            MirLocal {
                id: 1,
                name: "iter".to_string(),
                ty: TyKind::Iterator,
            },
            MirLocal {
                id: 2,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 3,
                name: "flag".to_string(),
                ty: TyKind::Bool,
            },
        ];
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "conditional_for".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Int64,
                },
                locals,
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(
                            0,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_new".to_string(),
                                args: vec![],
                                arg_types: vec![],
                                ret_ty: TyKind::list_of(TyKind::Int64),
                            },
                        )],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(3),
                            then_block: 1,
                            else_block: 2,
                        }),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![
                            MirStmt::Assign(
                                2,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_retain".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(runtime::TAG_LIST),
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
                                    ret_ty: TyKind::Iterator,
                                },
                            ),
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
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let mut ctx = PassContext::new(OptLevel::O2);
        let result = ArcCleanupPass.run(&mut module, &mut ctx);
        assert!(!result.changed);
        assert_eq!(module.functions[0].blocks[1].stmts.len(), 2);
        assert!(!module.functions[0].moved_locals.contains(&0));
        verify_module(&module).expect("conditional branch MIR must stay valid");
    }

    #[test]
    fn arc_cleanup_marks_task_handoff_and_borrowed_child() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "self".to_string(),
                ty: TyKind::Task,
            },
            MirLocal {
                id: 1,
                name: "child".to_string(),
                ty: TyKind::Task,
            },
            MirLocal {
                id: 2,
                name: "borrow".to_string(),
                ty: TyKind::Task,
            },
            MirLocal {
                id: 3,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_set_awaiting".to_string(),
                        args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_awaiting".to_string(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Task,
                    },
                ),
            ],
            locals,
        );

        let mut ctx = PassContext::new(OptLevel::O2);
        let result = ArcCleanupPass.run(&mut module, &mut ctx);
        assert!(result.changed);

        let moved = &module.functions[0].moved_locals;
        assert!(moved.contains(&1));
        assert!(moved.contains(&2));
    }

    #[test]
    fn arc_cleanup_leaves_closure_capture_handoffs_untouched() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "closure".to_string(),
                ty: TyKind::Closure,
            },
            MirLocal {
                id: 1,
                name: "captured".to_string(),
                ty: TyKind::untyped_list(),
            },
            MirLocal {
                id: 2,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_closure_set_env".to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::ConstInt(0),
                        MirOperand::Local(1),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            )],
            locals,
        );

        let mut ctx = PassContext::new(OptLevel::O2);
        let result = ArcCleanupPass.run(&mut module, &mut ctx);
        assert!(!result.changed);
        assert!(module.functions[0].moved_locals.is_empty());
    }

    #[test]
    fn arc_cleanup_elides_borrow_only_parameter_pair() {
        let locals = vec![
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
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_STRING),
                            MirOperand::Local(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_str_len".to_string(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            locals,
        );
        module.functions[0].sig.params = vec![TyKind::String];

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 1);
        assert!(module.functions[0].moved_locals.contains(&0));
    }

    #[test]
    fn arc_cleanup_keeps_parameter_pair_when_value_escapes() {
        let locals = vec![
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
        ];
        let mut module = single_block_module(
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_retain".to_string(),
                    args: vec![
                        MirOperand::ConstInt(runtime::TAG_STRING),
                        MirOperand::Local(0),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            )],
            locals,
        );
        module.functions[0].sig.params = vec![TyKind::String];
        module.functions[0].sig.return_ty = TyKind::String;
        module.functions[0].blocks[0].terminator =
            Some(MirTerminator::Return(MirOperand::Local(0)));

        let mut ctx = PassContext::new(OptLevel::O2);
        ArcCleanupPass.run(&mut module, &mut ctx);
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 1);
        assert!(!module.functions[0].moved_locals.contains(&0));
    }

    #[test]
    fn arc_cleanup_removes_adjacent_balanced_pair() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "text".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 1,
                name: "retain".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 2,
                name: "release".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_STRING),
                            MirOperand::Local(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_release".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_STRING),
                            MirOperand::Local(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
            ],
            locals,
        );
        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);
        assert!(module.functions[0].blocks[0].stmts.is_empty());
    }

    #[test]
    fn arc_cleanup_marks_string_builder_finish_source_moved() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "_sb_0".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 1,
                name: "out".to_string(),
                ty: TyKind::String,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_string_builder_new".to_string(),
                        args: vec![MirOperand::ConstInt(16)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::String,
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_string_builder_finish".to_string(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::String],
                        ret_ty: TyKind::String,
                    },
                ),
            ],
            locals,
        );
        module.functions[0].name = "helper_finish".to_string();
        module.functions[0].sig.return_ty = TyKind::String;
        module.functions[0].blocks[0].terminator =
            Some(MirTerminator::Return(MirOperand::Local(1)));

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);
        assert!(module.functions[0].moved_locals.contains(&0));
        assert!(!module.functions[0].moved_locals.contains(&1));
    }

    #[test]
    fn arc_cleanup_elides_mutating_method_receiver_retain_without_eliding_stored_param() {
        let node_ty = TyKind::Class("Node".to_string());
        let locals = vec![
            MirLocal {
                id: 0,
                name: "self".to_string(),
                ty: node_ty.clone(),
            },
            MirLocal {
                id: 1,
                name: "child".to_string(),
                ty: node_ty.clone(),
            },
            MirLocal {
                id: 2,
                name: "x".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 3,
                name: "dummy".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_OBJECT),
                            MirOperand::Local(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_OBJECT),
                            MirOperand::Local(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(16),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_store_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(16),
                            MirOperand::Local(2),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_store_f64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(24),
                            MirOperand::ConstFloat(3.5),
                            MirOperand::ConstInt(0),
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
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_obj_store_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(32),
                            MirOperand::ConstInt(40),
                            MirOperand::Local(1),
                            MirOperand::ConstInt(runtime::TAG_OBJECT),
                            MirOperand::ConstInt(0),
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
        module.functions[0].sig.params = vec![node_ty.clone(), node_ty];

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);
        assert!(module.functions[0].moved_locals.contains(&0));
        assert!(!module.functions[0].moved_locals.contains(&1));
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 5);
        verify_module(&module).expect("mutating receiver ARC cleanup MIR must verify");
    }

    #[test]
    fn elides_entry_retain_for_mutated_typed_list_parameters_but_retains_stored_elements() {
        let node_ty = TyKind::Class("Node".to_string());
        let list_bool_ty = TyKind::list_of(TyKind::Bool);
        let list_node_ty = TyKind::list_of(node_ty.clone());
        let locals = vec![
            MirLocal {
                id: 0,
                name: "flags".to_string(),
                ty: list_bool_ty.clone(),
            },
            MirLocal {
                id: 1,
                name: "nodes".to_string(),
                ty: list_node_ty.clone(),
            },
            MirLocal {
                id: 2,
                name: "elem".to_string(),
                ty: node_ty.clone(),
            },
            MirLocal {
                id: 3,
                name: "sink".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = single_block_module(
            vec![
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_LIST),
                            MirOperand::Local(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_LIST),
                            MirOperand::Local(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![
                            MirOperand::ConstInt(runtime::TAG_OBJECT),
                            MirOperand::Local(2),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_typed_list_store_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(2),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_typed_list_push_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(1),
                            MirOperand::ConstInt(runtime::TAG_OBJECT),
                            MirOperand::Local(2),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
            ],
            locals,
        );
        module.functions[0].sig.params = vec![list_bool_ty, list_node_ty, node_ty];

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);
        assert!(module.functions[0].moved_locals.contains(&0));
        assert!(module.functions[0].moved_locals.contains(&1));
        assert!(!module.functions[0].moved_locals.contains(&2));
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 3);
        verify_module(&module).expect("typed list receiver ARC cleanup MIR must verify");
    }

    #[test]
    fn elides_entry_retain_for_pointer_equality_and_nullable_none_comparisons() {
        for op in [BinaryOp::Eq, BinaryOp::Ne, BinaryOp::StrictEq] {
            let node_ty = TyKind::Class("Node".to_string());
            let nullable_node_ty = TyKind::nullable(node_ty.clone());
            let locals = vec![
                MirLocal {
                    id: 0,
                    name: "a".to_string(),
                    ty: node_ty.clone(),
                },
                MirLocal {
                    id: 1,
                    name: "b".to_string(),
                    ty: nullable_node_ty.clone(),
                },
                MirLocal {
                    id: 2,
                    name: "same".to_string(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 3,
                    name: "is_null".to_string(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 4,
                    name: "sink".to_string(),
                    ty: TyKind::Int64,
                },
            ];
            let mut module = MirModule {
                functions: vec![MirFunction {
                    name: "cmp_ptrs".to_string(),
                    sig: MirFuncSig {
                        params: vec![node_ty, nullable_node_ty],
                        return_ty: TyKind::Bool,
                    },
                    locals,
                    blocks: vec![MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_retain".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(runtime::TAG_OBJECT),
                                        MirOperand::Local(0),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_retain".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(runtime::TAG_OBJECT),
                                        MirOperand::Local(1),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(
                                2,
                                MirRValue::BinaryOp(
                                    op,
                                    MirOperand::Local(0),
                                    MirOperand::Local(1),
                                    TyKind::Bool,
                                ),
                            ),
                            MirStmt::Assign(
                                3,
                                MirRValue::BinaryOp(
                                    op,
                                    MirOperand::Local(1),
                                    MirOperand::ConstInt(0),
                                    TyKind::Bool,
                                ),
                            ),
                        ],
                        terminator: Some(MirTerminator::Return(MirOperand::Local(2))),
                    }],
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals: HashSet::new(),
                }],
                externs: vec![],
                type_layouts: Default::default(),
            };

            let mut ctx = PassContext::new(OptLevel::O2);
            assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);
            let func = &module.functions[0];
            assert!(func.moved_locals.contains(&0));
            assert!(func.moved_locals.contains(&1));
            assert_eq!(func.blocks[0].stmts.len(), 2);
            verify_module(&module).expect("pointer equality ARC cleanup MIR must verify");
        }
    }

    #[test]
    fn elides_entry_retain_for_string_byte_slice_and_char_borrow_only_parameters() {
        let locals = vec![
            MirLocal {
                id: 0,
                name: "s".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 1,
                name: "reassigned".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 2,
                name: "blen".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 3,
                name: "b0".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 4,
                name: "sliced".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 5,
                name: "checked".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 6,
                name: "ch".to_string(),
                ty: TyKind::String,
            },
            MirLocal {
                id: 7,
                name: "sink".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "inspect_str_bytes".to_string(),
                sig: MirFuncSig {
                    params: vec![TyKind::String, TyKind::String],
                    return_ty: TyKind::String,
                },
                locals,
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_STRING),
                                    MirOperand::Local(0),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_STRING),
                                    MirOperand::Local(1),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_str_byte_len".to_string(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![TyKind::String],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_str_byte_at".to_string(),
                                args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                                arg_types: vec![TyKind::String, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_str_byte_slice".to_string(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::ConstInt(0),
                                    MirOperand::Local(2),
                                ],
                                arg_types: vec![TyKind::String, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::String,
                            },
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_str_byte_slice_checked".to_string(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::ConstInt(0),
                                    MirOperand::ConstInt(1),
                                ],
                                arg_types: vec![TyKind::String, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::String,
                            },
                        ),
                        MirStmt::Assign(
                            6,
                            MirRValue::RuntimeCall {
                                func: "talqor_str_char_at".to_string(),
                                args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                                arg_types: vec![TyKind::String, TyKind::Int64],
                                ret_ty: TyKind::String,
                            },
                        ),
                        // Parameter 1 is reassigned, so its entry retain must NOT be elided.
                        MirStmt::Assign(1, MirRValue::StringLit("overwritten".to_string())),
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(5))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);
        let func = &module.functions[0];
        assert!(func.moved_locals.contains(&0));
        assert!(!func.moved_locals.contains(&1));
        assert_eq!(func.blocks[0].stmts.len(), 7);
        verify_module(&module).expect("string byte borrow ARC cleanup MIR must verify");
    }

    #[test]
    fn elides_entry_retain_for_weak_field_receiver_without_eliding_weak_targets() {
        let node_ty = TyKind::Class("Node".to_string());
        let nullable_node_ty = TyKind::nullable(node_ty.clone());
        let locals = vec![
            MirLocal {
                id: 0,
                name: "self".to_string(),
                ty: node_ty.clone(),
            },
            MirLocal {
                id: 1,
                name: "stored_target".to_string(),
                ty: node_ty.clone(),
            },
            MirLocal {
                id: 2,
                name: "downgraded_target".to_string(),
                ty: node_ty.clone(),
            },
            MirLocal {
                id: 3,
                name: "cb".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 4,
                name: "loaded".to_string(),
                ty: nullable_node_ty.clone(),
            },
            MirLocal {
                id: 5,
                name: "sink".to_string(),
                ty: TyKind::Int64,
            },
        ];
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "set_and_load_weak".to_string(),
                sig: MirFuncSig {
                    params: vec![node_ty.clone(), node_ty.clone(), node_ty],
                    return_ty: nullable_node_ty.clone(),
                },
                locals,
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::Local(0),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::Local(1),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::Local(2),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_obj_store_weak".to_string(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::ConstInt(24),
                                    MirOperand::Local(1),
                                    MirOperand::ConstInt(0),
                                ],
                                arg_types: vec![
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                ],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_weak_downgrade".to_string(),
                                args: vec![MirOperand::Local(2)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Int64,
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
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                ret_ty: nullable_node_ty,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(4))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);
        let func = &module.functions[0];
        // Receiver `self` (param 0) is borrow-only across `talqor_obj_store_weak` and `talqor_obj_load_weak`.
        assert!(func.moved_locals.contains(&0));
        // Targets `stored_target` (param 1) and `downgraded_target` (param 2) keep entry retains.
        assert!(!func.moved_locals.contains(&1));
        assert!(!func.moved_locals.contains(&2));
        verify_module(&module).expect("weak receiver ARC cleanup MIR must verify");
    }

    fn verify_all_ir_layers(module: &MirModule) {
        verify_module(module).expect("Semantic MIR must verify");
        for func in &module.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func)
                .unwrap_or_else(|e| panic!("MidMIR build failed for {}: {}", func.name, e));
            mid.verify()
                .unwrap_or_else(|e| panic!("MidMIR verify failed for {}: {}", func.name, e));
            let low = crate::mir::low::LowFunction::from_mid(&mid)
                .unwrap_or_else(|e| panic!("LowMIR build failed for {}: {}", func.name, e));
            low.verify()
                .unwrap_or_else(|e| panic!("LowMIR verify failed for {}: {}", func.name, e));
        }
    }

    #[test]
    fn interprocedural_gfp_elides_recursive_self_borrow_without_eliding_returned_param() {
        let builder_ty = TyKind::Class("Builder".to_string());
        let node_ty = TyKind::Class("Node".to_string());
        let nullable_node_ty = TyKind::nullable(node_ty.clone());

        // Recursive method `make_chain(self: Builder, n: int, tail: Node?) -> Node?`
        // `self` (%0) is passed recursively to `make_chain(%0, ...)` and never escapes.
        // `tail` (%2) is returned on the base branch, so `tail` MUST retain its entry retain.
        let func = MirFunction {
            name: "Builder_make_chain".to_string(),
            sig: MirFuncSig {
                params: vec![builder_ty.clone(), TyKind::Int64, nullable_node_ty.clone()],
                return_ty: nullable_node_ty.clone(),
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "self".to_string(),
                    ty: builder_ty,
                },
                MirLocal {
                    id: 1,
                    name: "n".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "tail".to_string(),
                    ty: nullable_node_ty.clone(),
                },
                MirLocal {
                    id: 3,
                    name: "sink".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 4,
                    name: "done".to_string(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 5,
                    name: "n1".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 6,
                    name: "fresh".to_string(),
                    ty: node_ty,
                },
                MirLocal {
                    id: 7,
                    name: "rec".to_string(),
                    ty: nullable_node_ty.clone(),
                },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::Local(0),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::Local(2),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            3,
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
                            4,
                            MirRValue::BinaryOp(
                                BinaryOp::Eq,
                                MirOperand::Local(1),
                                MirOperand::ConstInt(0),
                                TyKind::Bool,
                            ),
                        ),
                    ],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(4),
                        then_block: 1,
                        else_block: 2,
                    }),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(2))),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![
                        MirStmt::Assign(
                            6,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_obj_alloc_fixed".to_string(),
                                args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(2)],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_obj_store_ptr".to_string(),
                                args: vec![
                                    MirOperand::Local(6),
                                    MirOperand::ConstInt(24),
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::Local(2),
                                    MirOperand::ConstInt(1),
                                    MirOperand::ConstInt(0),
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
                        MirStmt::Assign(
                            5,
                            MirRValue::BinaryOp(
                                BinaryOp::Sub,
                                MirOperand::Local(1),
                                MirOperand::ConstInt(1),
                                TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(
                            7,
                            MirRValue::Call {
                                func: "Builder_make_chain".to_string(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::Local(5),
                                    MirOperand::Local(6),
                                ],
                                ret_ty: nullable_node_ty,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(7))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let mut module = MirModule {
            functions: vec![func],
            externs: vec![],
            type_layouts: Default::default(),
        };
        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);
        let cleaned = &module.functions[0];
        assert!(
            cleaned.moved_locals.contains(&0),
            "recursive borrow-only self must be marked moved"
        );
        assert!(
            !cleaned.moved_locals.contains(&2),
            "returned tail parameter must keep entry retain"
        );
        assert!(
            !cleaned.blocks[0]
                .stmts
                .iter()
                .any(|s| is_retain_of(s, 0, runtime::TAG_OBJECT)),
            "entry retain of recursive borrow-only self must be removed"
        );
        assert!(
            cleaned.blocks[0]
                .stmts
                .iter()
                .any(|s| is_retain_of(s, 2, runtime::TAG_OBJECT)),
            "entry retain of returned parameter must remain"
        );
        verify_all_ir_layers(&module);
    }

    #[test]
    fn heap_ptr_immutable_cursor_traversal_elides_all_arc_and_lowers_obj_load_ptr() {
        let elem_ty = TyKind::nullable(TyKind::Class("Element".to_string()));
        let cursor_fn = MirFunction {
            name: "cursor_shorter".to_string(),
            sig: MirFuncSig {
                params: vec![elem_ty.clone(), elem_ty.clone()],
                return_ty: TyKind::Bool,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "x".to_string(),
                    ty: elem_ty.clone(),
                },
                MirLocal {
                    id: 1,
                    name: "y".to_string(),
                    ty: elem_ty.clone(),
                },
                MirLocal {
                    id: 2,
                    name: "x_tail".to_string(),
                    ty: elem_ty.clone(),
                },
                MirLocal {
                    id: 3,
                    name: "y_tail".to_string(),
                    ty: elem_ty.clone(),
                },
                MirLocal {
                    id: 4,
                    name: "next_x".to_string(),
                    ty: elem_ty.clone(),
                },
                MirLocal {
                    id: 5,
                    name: "next_y".to_string(),
                    ty: elem_ty.clone(),
                },
                MirLocal {
                    id: 6,
                    name: "cond".to_string(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 7,
                    name: "sink".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::Local(0),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::Local(1),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::Local(0),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(0))),
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::Local(1),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(1))),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(
                        6,
                        MirRValue::BinaryOp(
                            BinaryOp::Ne,
                            MirOperand::Local(3),
                            MirOperand::ConstInt(0),
                            TyKind::Bool,
                        ),
                    )],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(6),
                        then_block: 2,
                        else_block: 3,
                    }),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::Local(4),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_obj_load_ptr".to_string(),
                                args: vec![
                                    MirOperand::Local(2),
                                    MirOperand::ConstInt(32),
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::ConstInt(1),
                                ],
                                arg_types: vec![
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                ],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::Local(2),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(4))),
                        MirStmt::Assign(4, MirRValue::Use(MirOperand::ConstInt(0))),
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::Local(5),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_obj_load_ptr".to_string(),
                                args: vec![
                                    MirOperand::Local(3),
                                    MirOperand::ConstInt(32),
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::ConstInt(1),
                                ],
                                arg_types: vec![
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                ],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::Local(3),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(5))),
                        MirStmt::Assign(5, MirRValue::Use(MirOperand::ConstInt(0))),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::ConstBool(false))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let mut module = MirModule {
            functions: vec![cursor_fn],
            externs: vec![],
            type_layouts: Default::default(),
        };
        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);

        let cleaned = &module.functions[0];
        for ptr_local in 0..=5 {
            assert!(
                cleaned.moved_locals.contains(&ptr_local),
                "pointer local %{} must be marked moved",
                ptr_local
            );
        }
        let has_any_arc_or_ptr_load = cleaned.blocks.iter().any(|b| {
            b.stmts.iter().any(|s| {
                matches!(
                    s,
                    MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                        if func == "talqor_arc_retain"
                            || func == "talqor_arc_release"
                            || func == "talqor_intrinsic_obj_load_ptr"
                )
            })
        });
        assert!(
            !has_any_arc_or_ptr_load,
            "all retains, releases, and obj_load_ptr calls must be elided/lowered"
        );
        let mem_load_count = cleaned
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .filter(|s| {
                matches!(
                    s,
                    MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                        if func == "talqor_intrinsic_mem_load_i64"
                )
            })
            .count();
        assert_eq!(mem_load_count, 2);
        assert!(
            !ArcCleanupPass.run(&mut module, &mut ctx).changed,
            "second ArcCleanupPass run must be idempotent"
        );
        verify_all_ir_layers(&module);
    }

    #[test]
    fn single_block_typed_list_load_ptr_borrows_into_immutable_callee() {
        let ball_ty = TyKind::Class("Ball".to_string());
        let list_ball_ty = TyKind::list_of(ball_ty.clone());

        // `Ball_step(self: Ball) -> Bool`: mutates only scalar i64 slot, returns Bool
        // -> qualifies for `heap_ptr_immutable_funcs`.
        let ball_step = MirFunction {
            name: "Ball_step".to_string(),
            sig: MirFuncSig {
                params: vec![ball_ty.clone()],
                return_ty: TyKind::Bool,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "self".to_string(),
                    ty: ball_ty.clone(),
                },
                MirLocal {
                    id: 1,
                    name: "x".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "nx".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "hit".to_string(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 4,
                    name: "sink".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_retain".to_string(),
                            args: vec![
                                MirOperand::ConstInt(runtime::TAG_OBJECT),
                                MirOperand::Local(0),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ),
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
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(1),
                            MirOperand::ConstInt(1),
                            TyKind::Int64,
                        ),
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_store_i64".to_string(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(24),
                                MirOperand::Local(2),
                                MirOperand::ConstInt(1),
                            ],
                            arg_types: vec![
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Gt,
                            MirOperand::Local(2),
                            MirOperand::ConstInt(500),
                            TyKind::Bool,
                        ),
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(3))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        // `run_sim() -> Int64`: allocates a `list[Ball]` (so NOT in `heap_ptr_immutable_funcs`),
        // then in loop block `b2` loads `%4 = typed_list_load_ptr(%0, %1, TAG_OBJECT, 2)`
        // and calls `Ball_step(%4)`.
        let run_sim = MirFunction {
            name: "run_sim".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "balls".to_string(),
                    ty: list_ball_ty,
                },
                MirLocal {
                    id: 1,
                    name: "i".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "count".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "cond".to_string(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 4,
                    name: "elem_tmp".to_string(),
                    ty: ball_ty,
                },
                MirLocal {
                    id: 5,
                    name: "stepped".to_string(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 6,
                    name: "rel_dummy".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            0,
                            MirRValue::RuntimeCall {
                                func: "talqor_typed_list_with_capacity".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::ConstInt(4),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(0))),
                        MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(0))),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(1),
                            MirOperand::ConstInt(4),
                            TyKind::Bool,
                        ),
                    )],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(3),
                        then_block: 2,
                        else_block: 3,
                    }),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![
                        MirStmt::Assign(
                            6,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::Local(4),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_typed_list_load_ptr".to_string(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::Local(1),
                                    MirOperand::ConstInt(runtime::TAG_OBJECT),
                                    MirOperand::ConstInt(2),
                                ],
                                arg_types: vec![
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                ],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::Call {
                                func: "Ball_step".to_string(),
                                args: vec![MirOperand::Local(4)],
                                ret_ty: TyKind::Bool,
                            },
                        ),
                        MirStmt::Assign(4, MirRValue::Use(MirOperand::ConstInt(0))),
                        MirStmt::Assign(
                            1,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(1),
                                MirOperand::ConstInt(1),
                                TyKind::Int64,
                            ),
                        ),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(2))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let mut module = MirModule {
            functions: vec![ball_step, run_sim],
            externs: vec![],
            type_layouts: Default::default(),
        };
        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ArcCleanupPass.run(&mut module, &mut ctx).changed);

        let sim = &module.functions[1];
        assert!(
            sim.moved_locals.contains(&4),
            "borrowed list element temp %4 must be marked moved"
        );
        assert!(
            !sim.moved_locals.contains(&0),
            "owning list %0 must stay owned for function-exit release"
        );
        let b2_stmts = &sim.blocks[2].stmts;
        assert_eq!(
            b2_stmts.len(),
            3,
            "pre-release and post-zeroing of %4 must be removed: {:?}",
            b2_stmts
        );
        assert!(matches!(
            &b2_stmts[0],
            MirStmt::Assign(4, MirRValue::RuntimeCall { func, args, .. })
                if func == "talqor_intrinsic_typed_list_load_i64" && args.len() == 3
        ));
        verify_all_ir_layers(&module);
    }
}
