use std::collections::{BTreeMap, BTreeSet};

use crate::hir::TyKind;
use crate::mir::{
    BlockId, LocalId, MirFunction, MirLocal, MirModule, MirOperand, MirRValue, MirStmt,
};

use super::analysis::{
    analyze_control_flow, analyze_induction_variables, analyze_loops, DominatorTree,
    InductionVariableInfo, LoopInfo,
};
use super::intrinsic::MirRuntimeIntrinsic;
use super::pass::{MirPass, OptLevel, PassContext, PassResult};

#[derive(Debug, Default)]
pub struct StringBuilderLoweringPass;

impl MirPass for StringBuilderLoweringPass {
    fn name(&self) -> &'static str {
        "string-builder-lowering"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_string_builder {
            return PassResult::unchanged();
        }

        let mut changed = false;
        for func in &mut module.functions {
            changed |= lower_function_string_builders(func);
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
enum StringPiece {
    Literal(String),
    StringValue(MirOperand),
    IntValue(MirOperand),
    FloatValue(MirOperand),
    BoolValue(MirOperand),
}

#[derive(Debug, Clone)]
struct LoopCarriedRewrite {
    preheader: BlockId,
    exit_blocks: Vec<BlockId>,
    body_block: BlockId,
    assignment_idx: usize,
    accumulator: LocalId,
    builder: LocalId,
    remove_locals: BTreeSet<LocalId>,
    pieces: Vec<StringPiece>,
    capacity: i64,
}

fn lower_function_string_builders(func: &mut MirFunction) -> bool {
    let mut changed = false;
    let mut next_local = func
        .locals
        .iter()
        .map(|local| local.id)
        .max()
        .unwrap_or(0)
        .saturating_add(1);

    changed |= lower_loop_carried_string_builders(func, &mut next_local);

    for block_idx in 0..func.blocks.len() {
        let original = std::mem::take(&mut func.blocks[block_idx].stmts);
        let mut defs = BTreeMap::<LocalId, MirRValue>::new();
        let mut rewritten = Vec::with_capacity(original.len());

        for stmt in original {
            let mut lowered = false;
            if let MirStmt::Assign(dst, MirRValue::StrConcat(left, right)) = &stmt {
                if local_ty(func, *dst) == Some(TyKind::String) {
                    let mut pieces = Vec::new();
                    flatten_operand(left, &defs, &mut pieces, 0);
                    flatten_operand(right, &defs, &mut pieces, 0);

                    if should_lower(func, &pieces) {
                        rewritten.extend(build_builder_sequence(
                            func,
                            &mut next_local,
                            *dst,
                            pieces,
                        ));
                        defs.remove(dst);
                        changed = true;
                        lowered = true;
                    }
                }
            }

            if !lowered {
                note_definition(&stmt, &mut defs);
                rewritten.push(stmt);
            }
        }

        func.blocks[block_idx].stmts = rewritten;
    }

    changed
}

fn flatten_operand(
    operand: &MirOperand,
    defs: &BTreeMap<LocalId, MirRValue>,
    pieces: &mut Vec<StringPiece>,
    depth: usize,
) {
    if depth > 8 {
        pieces.push(StringPiece::StringValue(operand.clone()));
        return;
    }

    let MirOperand::Local(local) = operand else {
        pieces.push(StringPiece::StringValue(operand.clone()));
        return;
    };

    match defs.get(local) {
        Some(MirRValue::Use(op)) => {
            flatten_operand(op, defs, pieces, depth + 1);
        }
        Some(MirRValue::StringLit(text)) => {
            pieces.push(StringPiece::Literal(text.clone()));
        }
        Some(MirRValue::StrFromInt(op)) => {
            pieces.push(StringPiece::IntValue(op.clone()));
        }
        Some(MirRValue::StrFromFloat(op)) => {
            pieces.push(StringPiece::FloatValue(op.clone()));
        }
        Some(MirRValue::RuntimeCall { func, args, .. })
            if func == "talqor_str_from_bool" && args.len() == 1 =>
        {
            pieces.push(StringPiece::BoolValue(args[0].clone()));
        }
        Some(MirRValue::StrConcat(left, right)) => {
            flatten_operand(left, defs, pieces, depth + 1);
            flatten_operand(right, defs, pieces, depth + 1);
        }
        _ => pieces.push(StringPiece::StringValue(operand.clone())),
    }
}

fn should_lower(func: &MirFunction, pieces: &[StringPiece]) -> bool {
    if pieces.len() < 3 {
        return false;
    }
    pieces.iter().all(|piece| match piece {
        StringPiece::Literal(_) => true,
        StringPiece::StringValue(operand) => operand_is_string(func, operand),
        StringPiece::IntValue(operand) => operand_ty(func, operand) == Some(TyKind::Int64),
        StringPiece::FloatValue(operand) => operand_ty(func, operand) == Some(TyKind::Float64),
        StringPiece::BoolValue(operand) => operand_ty(func, operand) == Some(TyKind::Bool),
    })
}

fn build_builder_sequence(
    func: &mut MirFunction,
    next_local: &mut LocalId,
    dst: LocalId,
    pieces: Vec<StringPiece>,
) -> Vec<MirStmt> {
    let builder = push_local(func, next_local, "_sb", TyKind::String);
    let estimated_capacity = estimated_capacity(&pieces);
    let mut stmts = Vec::with_capacity(pieces.len() + 2);
    stmts.push(MirStmt::Assign(
        builder,
        intrinsic_call(
            MirRuntimeIntrinsic::StringBuilderNew,
            vec![MirOperand::ConstInt(estimated_capacity)],
        ),
    ));

    for piece in pieces {
        stmts.push(build_append_stmt(builder, piece));
    }

    stmts.push(MirStmt::Assign(
        dst,
        intrinsic_call(
            MirRuntimeIntrinsic::StringBuilderFinish,
            vec![MirOperand::Local(builder)],
        ),
    ));
    stmts
}

fn push_local(
    func: &mut MirFunction,
    next_local: &mut LocalId,
    prefix: &str,
    ty: TyKind,
) -> LocalId {
    let id = *next_local;
    *next_local = (*next_local).saturating_add(1);
    func.locals.push(MirLocal {
        id,
        name: format!("{}_{}", prefix, id),
        ty,
    });
    id
}

fn intrinsic_call(intrinsic: MirRuntimeIntrinsic, args: Vec<MirOperand>) -> MirRValue {
    MirRValue::RuntimeCall {
        func: intrinsic.runtime_name().to_string(),
        args,
        arg_types: intrinsic.arg_types().to_vec(),
        ret_ty: intrinsic.ret_ty(),
    }
}

fn build_append_stmt(builder: LocalId, piece: StringPiece) -> MirStmt {
    let builder_op = MirOperand::Local(builder);
    let rvalue = match piece {
        StringPiece::Literal(text) => MirRValue::StringBuilderAppendLiteral {
            builder: builder_op,
            text,
        },
        StringPiece::StringValue(value) => intrinsic_call(
            MirRuntimeIntrinsic::StringBuilderAppendValue,
            vec![builder_op, value],
        ),
        StringPiece::IntValue(value) => intrinsic_call(
            MirRuntimeIntrinsic::StringBuilderAppendInt,
            vec![builder_op, value],
        ),
        StringPiece::FloatValue(value) => intrinsic_call(
            MirRuntimeIntrinsic::StringBuilderAppendFloat,
            vec![builder_op, value],
        ),
        StringPiece::BoolValue(value) => intrinsic_call(
            MirRuntimeIntrinsic::StringBuilderAppendBool,
            vec![builder_op, value],
        ),
    };
    MirStmt::Assign(builder, rvalue)
}

fn estimated_capacity(pieces: &[StringPiece]) -> i64 {
    let literal_bytes = pieces
        .iter()
        .map(|piece| match piece {
            StringPiece::Literal(text) => text.len(),
            StringPiece::StringValue(_) => 16,
            StringPiece::IntValue(_) => 20,
            StringPiece::FloatValue(_) => 24,
            StringPiece::BoolValue(_) => 5,
        })
        .sum::<usize>();
    literal_bytes.clamp(16, i64::MAX as usize) as i64
}

fn lower_loop_carried_string_builders(func: &mut MirFunction, next_local: &mut LocalId) -> bool {
    let mut changed = false;
    while let Some(mut rewrite) = find_loop_carried_rewrite(func) {
        let builder = push_local(func, next_local, "_text_sink", TyKind::String);
        rewrite.builder = builder;
        apply_loop_carried_rewrite(func, rewrite);
        changed = true;
    }
    changed
}

fn find_loop_carried_rewrite(func: &MirFunction) -> Option<LoopCarriedRewrite> {
    let cfg = analyze_control_flow(func);
    let dom = DominatorTree::compute(func, &cfg);
    let loops = analyze_loops(func, &cfg, &dom);
    let inductions = analyze_induction_variables(func, &loops);

    for loop_info in loops {
        let Some(preheader) = loop_info.preheader else {
            continue;
        };
        for block_id in loop_info.body.iter().copied() {
            let Some(rewrite) = find_loop_carried_rewrite_in_block(
                func,
                &loop_info,
                &inductions,
                preheader,
                block_id,
            ) else {
                continue;
            };
            return Some(rewrite);
        }
    }
    None
}

fn find_loop_carried_rewrite_in_block(
    func: &MirFunction,
    loop_info: &LoopInfo,
    inductions: &[InductionVariableInfo],
    preheader: BlockId,
    block_id: BlockId,
) -> Option<LoopCarriedRewrite> {
    let block = &func.blocks[block_id as usize];
    let mut defs = BTreeMap::<LocalId, MirRValue>::new();
    for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
        let MirStmt::Assign(accumulator, MirRValue::Use(MirOperand::Local(src))) = stmt else {
            note_definition(stmt, &mut defs);
            continue;
        };
        if local_ty(func, *accumulator) != Some(TyKind::String) {
            note_definition(stmt, &mut defs);
            continue;
        }

        let mut pieces = Vec::new();
        flatten_operand(&MirOperand::Local(*src), &defs, &mut pieces, 0);
        if !is_loop_carried_accumulator(*accumulator, &pieces) {
            note_definition(stmt, &mut defs);
            continue;
        }
        let append_pieces = pieces[1..].to_vec();
        if append_pieces.is_empty()
            || !append_pieces
                .iter()
                .all(|piece| loop_piece_is_supported(func, piece))
        {
            note_definition(stmt, &mut defs);
            continue;
        }

        let mut remove_locals = BTreeSet::new();
        collect_def_tree(*src, &defs, &mut remove_locals);
        remove_locals.remove(accumulator);

        if !accumulator_use_is_confined(func, loop_info, *accumulator, &remove_locals) {
            note_definition(stmt, &mut defs);
            continue;
        }
        if !accumulator_def_is_confined(func, loop_info, *accumulator, block_id, stmt_idx) {
            note_definition(stmt, &mut defs);
            continue;
        }

        let capacity = estimate_loop_capacity(func, loop_info, inductions, &append_pieces);
        return Some(LoopCarriedRewrite {
            preheader,
            exit_blocks: loop_info.exit_blocks.clone(),
            body_block: block_id,
            assignment_idx: stmt_idx,
            accumulator: *accumulator,
            builder: 0,
            remove_locals,
            pieces: append_pieces,
            capacity,
        });
    }
    None
}

fn is_loop_carried_accumulator(accumulator: LocalId, pieces: &[StringPiece]) -> bool {
    matches!(
        pieces.first(),
        Some(StringPiece::StringValue(MirOperand::Local(local))) if *local == accumulator
    )
}

fn loop_piece_is_supported(func: &MirFunction, piece: &StringPiece) -> bool {
    match piece {
        StringPiece::Literal(_) => true,
        StringPiece::StringValue(operand) => operand_is_string(func, operand),
        StringPiece::IntValue(operand) => operand_ty(func, operand) == Some(TyKind::Int64),
        StringPiece::FloatValue(operand) => operand_ty(func, operand) == Some(TyKind::Float64),
        StringPiece::BoolValue(operand) => operand_ty(func, operand) == Some(TyKind::Bool),
    }
}

fn collect_def_tree(
    local: LocalId,
    defs: &BTreeMap<LocalId, MirRValue>,
    remove_locals: &mut BTreeSet<LocalId>,
) {
    if !remove_locals.insert(local) {
        return;
    }
    let Some(rvalue) = defs.get(&local) else {
        return;
    };
    match rvalue {
        MirRValue::Use(operand)
        | MirRValue::StrFromInt(operand)
        | MirRValue::StrFromFloat(operand) => {
            collect_def_operand(operand, defs, remove_locals);
        }
        MirRValue::RuntimeCall { func, args, .. }
            if func == "talqor_str_from_bool" && args.len() == 1 =>
        {
            collect_def_operand(&args[0], defs, remove_locals);
        }
        MirRValue::StrConcat(left, right) => {
            collect_def_operand(left, defs, remove_locals);
            collect_def_operand(right, defs, remove_locals);
        }
        _ => {}
    }
}

fn collect_def_operand(
    operand: &MirOperand,
    defs: &BTreeMap<LocalId, MirRValue>,
    remove_locals: &mut BTreeSet<LocalId>,
) {
    if let MirOperand::Local(local) = operand {
        if defs.contains_key(local) {
            collect_def_tree(*local, defs, remove_locals);
        }
    }
}

fn accumulator_use_is_confined(
    func: &MirFunction,
    loop_info: &LoopInfo,
    accumulator: LocalId,
    remove_locals: &BTreeSet<LocalId>,
) -> bool {
    for block_id in &loop_info.body {
        for stmt in &func.blocks[*block_id as usize].stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if *dst == accumulator {
                continue;
            }
            if rvalue_uses_local(rvalue, accumulator) && !remove_locals.contains(dst) {
                return false;
            }
        }
        if func.blocks[*block_id as usize]
            .terminator
            .as_ref()
            .is_some_and(|term| terminator_uses_local(term, accumulator))
        {
            return false;
        }
    }
    true
}

fn accumulator_def_is_confined(
    func: &MirFunction,
    loop_info: &LoopInfo,
    accumulator: LocalId,
    rewrite_block: BlockId,
    rewrite_stmt_idx: usize,
) -> bool {
    for block_id in &loop_info.body {
        for (stmt_idx, stmt) in func.blocks[*block_id as usize].stmts.iter().enumerate() {
            let MirStmt::Assign(dst, _) = stmt;
            if *dst == accumulator && (*block_id != rewrite_block || stmt_idx != rewrite_stmt_idx) {
                return false;
            }
        }
    }
    true
}

fn rvalue_uses_local(rvalue: &MirRValue, needle: LocalId) -> bool {
    match rvalue {
        MirRValue::Use(operand)
        | MirRValue::PrintInt(operand)
        | MirRValue::PrintFloat(operand)
        | MirRValue::PrintBool(operand)
        | MirRValue::PrintStr(operand)
        | MirRValue::StrFromInt(operand)
        | MirRValue::StrFromFloat(operand)
        | MirRValue::UnaryOp(_, operand, _)
        | MirRValue::StringBuilderAppendLiteral {
            builder: operand, ..
        } => operand_uses_local(operand, needle),
        MirRValue::BinaryOp(_, left, right, _)
        | MirRValue::StrConcat(left, right)
        | MirRValue::PowInt(left, right)
        | MirRValue::PowFloat(left, right) => {
            operand_uses_local(left, needle) || operand_uses_local(right, needle)
        }
        MirRValue::Call { args, .. } | MirRValue::RuntimeCall { args, .. } => args
            .iter()
            .any(|operand| operand_uses_local(operand, needle)),
        MirRValue::ClosureCall { closure, args, .. } => {
            operand_uses_local(closure, needle)
                || args
                    .iter()
                    .any(|operand| operand_uses_local(operand, needle))
        }
        MirRValue::FuncAddr(_) | MirRValue::StringLit(_) => false,
    }
}

fn operand_uses_local(operand: &MirOperand, needle: LocalId) -> bool {
    matches!(operand, MirOperand::Local(local) if *local == needle)
}

fn terminator_uses_local(term: &crate::mir::MirTerminator, needle: LocalId) -> bool {
    match term {
        crate::mir::MirTerminator::Return(operand)
        | crate::mir::MirTerminator::Branch { cond: operand, .. } => {
            operand_uses_local(operand, needle)
        }
        crate::mir::MirTerminator::ReturnVoid | crate::mir::MirTerminator::Goto(_) => false,
    }
}

fn apply_loop_carried_rewrite(func: &mut MirFunction, rewrite: LoopCarriedRewrite) {
    func.blocks[rewrite.preheader as usize]
        .stmts
        .push(MirStmt::Assign(
            rewrite.builder,
            intrinsic_call(
                MirRuntimeIntrinsic::StringBuilderNew,
                vec![MirOperand::ConstInt(rewrite.capacity)],
            ),
        ));
    func.blocks[rewrite.preheader as usize]
        .stmts
        .push(MirStmt::Assign(
            rewrite.builder,
            intrinsic_call(
                MirRuntimeIntrinsic::StringBuilderAppendValue,
                vec![
                    MirOperand::Local(rewrite.builder),
                    MirOperand::Local(rewrite.accumulator),
                ],
            ),
        ));

    let original = std::mem::take(&mut func.blocks[rewrite.body_block as usize].stmts);
    let mut replacement = Vec::with_capacity(original.len() + rewrite.pieces.len());
    for (idx, stmt) in original.into_iter().enumerate() {
        if idx == rewrite.assignment_idx {
            replacement.extend(
                rewrite
                    .pieces
                    .iter()
                    .cloned()
                    .map(|piece| build_append_stmt(rewrite.builder, piece)),
            );
            continue;
        }
        let MirStmt::Assign(dst, _) = &stmt;
        if rewrite.remove_locals.contains(dst) {
            continue;
        }
        replacement.push(stmt);
    }
    func.blocks[rewrite.body_block as usize].stmts = replacement;

    for exit_block in rewrite.exit_blocks {
        func.blocks[exit_block as usize].stmts.insert(
            0,
            MirStmt::Assign(
                rewrite.accumulator,
                intrinsic_call(
                    MirRuntimeIntrinsic::StringBuilderFinish,
                    vec![MirOperand::Local(rewrite.builder)],
                ),
            ),
        );
    }
}

fn estimate_loop_capacity(
    func: &MirFunction,
    loop_info: &LoopInfo,
    inductions: &[InductionVariableInfo],
    pieces: &[StringPiece],
) -> i64 {
    let per_iter = estimated_capacity(pieces).max(1);
    let trip_count = loop_trip_count(func, loop_info, inductions).unwrap_or(64);
    per_iter
        .saturating_mul(trip_count.max(1))
        .saturating_add(16)
        .max(16)
}

fn loop_trip_count(
    func: &MirFunction,
    loop_info: &LoopInfo,
    inductions: &[InductionVariableInfo],
) -> Option<i64> {
    let preheader = loop_info.preheader?;
    let induction = inductions
        .iter()
        .find(|induction| induction.loop_header == loop_info.header)?;
    let index_name = &func.locals[induction.local as usize].name;
    let prefix = index_name.strip_suffix("_index")?;
    let stop_local = find_local_by_name(func, &format!("{}_stop", prefix))?;
    let step_local = find_local_by_name(func, &format!("{}_step", prefix))?;
    let start = assigned_const_int_in_block(func, preheader, induction.local)?;
    let stop = assigned_const_int_in_block(func, preheader, stop_local)?;
    let step = assigned_const_int_in_block(func, preheader, step_local)?;
    if step == 0 {
        return None;
    }
    let distance = if step > 0 {
        stop.saturating_sub(start)
    } else {
        start.saturating_sub(stop)
    };
    if distance <= 0 {
        return Some(0);
    }
    let step_abs = step.saturating_abs();
    Some((distance + step_abs - 1) / step_abs)
}

fn find_local_by_name(func: &MirFunction, name: &str) -> Option<LocalId> {
    func.locals
        .iter()
        .find(|local| local.name == name)
        .map(|local| local.id)
}

fn assigned_const_int_in_block(
    func: &MirFunction,
    block_id: BlockId,
    local: LocalId,
) -> Option<i64> {
    func.blocks[block_id as usize]
        .stmts
        .iter()
        .rev()
        .find_map(|stmt| match stmt {
            MirStmt::Assign(dst, MirRValue::Use(MirOperand::ConstInt(value))) if *dst == local => {
                Some(*value)
            }
            MirStmt::Assign(dst, _) if *dst == local => None,
            _ => None,
        })
}

fn note_definition(stmt: &MirStmt, defs: &mut BTreeMap<LocalId, MirRValue>) {
    match stmt {
        MirStmt::Assign(dst, rvalue) => {
            defs.insert(*dst, rvalue.clone());
        }
    }
}

fn operand_is_string(func: &MirFunction, operand: &MirOperand) -> bool {
    operand_ty(func, operand) == Some(TyKind::String)
}

fn operand_ty(func: &MirFunction, operand: &MirOperand) -> Option<TyKind> {
    match operand {
        MirOperand::Local(local) => local_ty(func, *local),
        MirOperand::ConstInt(_) => Some(TyKind::Int64),
        MirOperand::ConstFloat(_) => Some(TyKind::Float64),
        MirOperand::ConstBool(_) => Some(TyKind::Bool),
    }
}

fn local_ty(func: &MirFunction, local_id: LocalId) -> Option<TyKind> {
    func.locals
        .iter()
        .find(|local| local.id == local_id)
        .map(|local| local.ty.clone())
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::TyKind;
    use crate::mir::{MirBlock, MirFuncSig, MirLocal, MirTerminator};

    use super::*;

    fn test_function(stmts: Vec<MirStmt>) -> MirFunction {
        MirFunction {
            name: "__talqor_main".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::String,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "a".to_string(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 1,
                    name: "b".to_string(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 2,
                    name: "c".to_string(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 3,
                    name: "d".to_string(),
                    ty: TyKind::String,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts,
                terminator: Some(MirTerminator::Return(MirOperand::Local(3))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        }
    }

    #[test]
    fn lowers_flat_concat_chain_to_builder_intrinsics() {
        let mut module = MirModule {
            functions: vec![test_function(vec![
                MirStmt::Assign(0, MirRValue::StringLit("a".to_string())),
                MirStmt::Assign(1, MirRValue::StringLit("b".to_string())),
                MirStmt::Assign(
                    2,
                    MirRValue::StrConcat(MirOperand::Local(0), MirOperand::Local(1)),
                ),
                MirStmt::Assign(3, MirRValue::StringLit("c".to_string())),
                MirStmt::Assign(
                    3,
                    MirRValue::StrConcat(MirOperand::Local(2), MirOperand::Local(3)),
                ),
            ])],
            externs: Vec::new(),
        };
        let pass = StringBuilderLoweringPass;

        let result = pass.run(&mut module, &mut PassContext::new(OptLevel::O2));

        assert!(result.changed);
        let calls = module.functions[0].blocks[0]
            .stmts
            .iter()
            .filter_map(|stmt| match stmt {
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) => Some(func.as_str()),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert!(calls.contains(&MirRuntimeIntrinsic::StringBuilderNew.runtime_name()));
        assert!(calls.contains(&MirRuntimeIntrinsic::StringBuilderFinish.runtime_name()));
        assert_eq!(
            calls
                .iter()
                .filter(
                    |func| **func == MirRuntimeIntrinsic::StringBuilderAppendValue.runtime_name()
                )
                .count(),
            0
        );
        assert_eq!(
            module.functions[0].blocks[0]
                .stmts
                .iter()
                .filter(|stmt| matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::StringBuilderAppendLiteral { .. })
                ))
                .count(),
            3
        );
    }

    #[test]
    fn leaves_two_piece_concat_unchanged() {
        let mut module = MirModule {
            functions: vec![test_function(vec![MirStmt::Assign(
                2,
                MirRValue::StrConcat(MirOperand::Local(0), MirOperand::Local(1)),
            )])],
            externs: Vec::new(),
        };
        let pass = StringBuilderLoweringPass;

        let result = pass.run(&mut module, &mut PassContext::new(OptLevel::O2));

        assert!(!result.changed);
        assert!(matches!(
            module.functions[0].blocks[0].stmts[0],
            MirStmt::Assign(2, MirRValue::StrConcat(_, _))
        ));
    }

    #[test]
    fn lowers_numeric_string_piece_to_direct_append() {
        let mut module = MirModule {
            functions: vec![test_function(vec![
                MirStmt::Assign(0, MirRValue::StringLit("id=".to_string())),
                MirStmt::Assign(1, MirRValue::StrFromInt(MirOperand::ConstInt(7))),
                MirStmt::Assign(
                    2,
                    MirRValue::StrConcat(MirOperand::Local(0), MirOperand::Local(1)),
                ),
                MirStmt::Assign(3, MirRValue::StringLit(";".to_string())),
                MirStmt::Assign(
                    3,
                    MirRValue::StrConcat(MirOperand::Local(2), MirOperand::Local(3)),
                ),
            ])],
            externs: Vec::new(),
        };
        let pass = StringBuilderLoweringPass;

        let result = pass.run(&mut module, &mut PassContext::new(OptLevel::O2));

        assert!(result.changed);
        let calls = module.functions[0].blocks[0]
            .stmts
            .iter()
            .filter_map(|stmt| match stmt {
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) => Some(func.as_str()),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert!(calls.contains(&MirRuntimeIntrinsic::StringBuilderAppendInt.runtime_name()));
    }

    #[test]
    fn lowers_loop_carried_concat_to_persistent_builder() {
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "__talqor_main".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::String,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "text".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 1,
                        name: "empty".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 2,
                        name: "i_index".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "i_stop".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 4,
                        name: "i_step".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 5,
                        name: "cond".to_string(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 6,
                        name: "lit".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 7,
                        name: "c1".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 8,
                        name: "num".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 9,
                        name: "c2".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 10,
                        name: "next".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(1, MirRValue::StringLit(String::new())),
                            MirStmt::Assign(0, MirRValue::Use(MirOperand::Local(1))),
                            MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(0))),
                            MirStmt::Assign(3, MirRValue::Use(MirOperand::ConstInt(4))),
                            MirStmt::Assign(4, MirRValue::Use(MirOperand::ConstInt(1))),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            5,
                            MirRValue::BinaryOp(
                                crate::ast::BinaryOp::Lt,
                                MirOperand::Local(2),
                                MirOperand::Local(3),
                                TyKind::Bool,
                            ),
                        )],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(5),
                            then_block: 2,
                            else_block: 3,
                        }),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![
                            MirStmt::Assign(6, MirRValue::StringLit("a".to_string())),
                            MirStmt::Assign(
                                7,
                                MirRValue::StrConcat(MirOperand::Local(0), MirOperand::Local(6)),
                            ),
                            MirStmt::Assign(8, MirRValue::StrFromInt(MirOperand::Local(2))),
                            MirStmt::Assign(
                                9,
                                MirRValue::StrConcat(MirOperand::Local(7), MirOperand::Local(8)),
                            ),
                            MirStmt::Assign(0, MirRValue::Use(MirOperand::Local(9))),
                            MirStmt::Assign(
                                10,
                                MirRValue::BinaryOp(
                                    crate::ast::BinaryOp::Add,
                                    MirOperand::Local(2),
                                    MirOperand::Local(4),
                                    TyKind::Int64,
                                ),
                            ),
                            MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(10))),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 3,
                        stmts: vec![],
                        terminator: Some(MirTerminator::Return(MirOperand::Local(0))),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: Vec::new(),
        };
        let pass = StringBuilderLoweringPass;

        let result = pass.run(&mut module, &mut PassContext::new(OptLevel::O2));

        assert!(result.changed);
        assert!(module.functions[0].blocks[2]
            .stmts
            .iter()
            .all(|stmt| !matches!(stmt, MirStmt::Assign(_, MirRValue::StrConcat(_, _)))));
        assert!(module.functions[0].blocks[2]
            .stmts
            .iter()
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::StringBuilderAppendLiteral { .. })
            )));
        assert!(module.functions[0].blocks[2]
            .stmts
            .iter()
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(
                    _,
                    MirRValue::RuntimeCall { func, .. }
                ) if func == MirRuntimeIntrinsic::StringBuilderAppendInt.runtime_name()
            )));
        assert!(matches!(
            module.functions[0].blocks[3].stmts.first(),
            Some(MirStmt::Assign(
                0,
                MirRValue::RuntimeCall { func, .. }
            )) if func == MirRuntimeIntrinsic::StringBuilderFinish.runtime_name()
        ));
    }

    #[test]
    fn disabled_flag_leaves_concat_chain_unchanged() {
        let mut module = MirModule {
            functions: vec![test_function(vec![
                MirStmt::Assign(0, MirRValue::StringLit("a".to_string())),
                MirStmt::Assign(1, MirRValue::StringLit("b".to_string())),
                MirStmt::Assign(
                    2,
                    MirRValue::StrConcat(MirOperand::Local(0), MirOperand::Local(1)),
                ),
                MirStmt::Assign(3, MirRValue::StringLit("c".to_string())),
                MirStmt::Assign(
                    3,
                    MirRValue::StrConcat(MirOperand::Local(2), MirOperand::Local(3)),
                ),
            ])],
            externs: Vec::new(),
        };
        let pass = StringBuilderLoweringPass;
        let mut ctx = PassContext::new(OptLevel::O2).with_string_builder(false);

        let result = pass.run(&mut module, &mut ctx);

        assert!(!result.changed);
        assert!(module.functions[0].blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(stmt, MirStmt::Assign(_, MirRValue::StrConcat(_, _)))));
    }
}
