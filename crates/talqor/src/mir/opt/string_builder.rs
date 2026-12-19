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
use super::shape::{apply_shape_statement, initial_shape_analysis, operand_has_shape, ShapeAnalysis};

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
    append_sites: BTreeMap<(BlockId, usize), Vec<StringPiece>>,
    accumulator: LocalId,
    builder: LocalId,
    scalar_len: Option<LocalId>,
    length_only: bool,
    remove_stmts: BTreeSet<(BlockId, usize)>,
    len_sites: BTreeSet<(BlockId, usize)>,
    clear_sites: BTreeMap<(BlockId, usize), LocalId>,
    clear_temp_stmts: BTreeSet<(BlockId, usize)>,
    release_sites: BTreeSet<(BlockId, usize)>,
    initial_release: Option<MirStmt>,
    initially_empty: bool,
    capacity: i64,
}

type DefMap = BTreeMap<LocalId, (usize, MirRValue)>;

fn lower_function_string_builders(func: &mut MirFunction) -> bool {
    let mut changed = false;
    let mut next_local = func.locals.len() as LocalId;

    changed |= lower_loop_carried_string_builders(func, &mut next_local);
    let use_counts = local_use_counts(func);

    for block_idx in 0..func.blocks.len() {
        let mut shapes = initial_shape_analysis(func);
        let original = std::mem::take(&mut func.blocks[block_idx].stmts);
        let intermediate_concats = intermediate_concat_statements(&original);
        let mut defs = DefMap::new();
        let mut rewritten = Vec::<(Option<usize>, MirStmt)>::with_capacity(original.len());

        for (stmt_idx, stmt) in original.into_iter().enumerate() {
            let mut lowered = false;
            if let MirStmt::Assign(dst, MirRValue::StrConcat(left, right)) = &stmt {
                if !intermediate_concats.contains(&stmt_idx)
                    && local_ty(func, *dst) == Some(TyKind::String)
                {
                    let mut pieces = Vec::new();
                    flatten_operand(left, &defs, &mut pieces, 0);
                    flatten_operand(right, &defs, &mut pieces, 0);
                    let lower_chain = should_lower(func, &shapes, &pieces);
                    let pieces = canonicalize_pieces(pieces);

                    if lower_chain {
                        // MIR locals are not yet in SSA form: the concat result may
                        // overwrite one of its inputs. Stop at `*dst` so any kept
                        // prior definition retains its own inputs intact, and erase
                        // folded definitions strictly by statement index.
                        let mut visited = BTreeSet::new();
                        let mut removable_locals = BTreeSet::new();
                        let mut removable_stmts = BTreeSet::new();
                        collect_removable_string_defs(
                            left,
                            *dst,
                            &defs,
                            &mut visited,
                            &mut removable_locals,
                            &mut removable_stmts,
                            0,
                        );
                        collect_removable_string_defs(
                            right,
                            *dst,
                            &defs,
                            &mut visited,
                            &mut removable_locals,
                            &mut removable_stmts,
                            0,
                        );
                        let mut rel_uses_removed = BTreeMap::<LocalId, usize>::new();
                        for (orig_idx, prev_stmt) in &rewritten {
                            if let Some(idx) = orig_idx {
                                let MirStmt::Assign(_, prev_rvalue) = prev_stmt;
                                if let Some(released) = tagged_arc_release_local(prev_rvalue) {
                                    if removable_locals.contains(&released) {
                                        if removable_stmts.insert(*idx) {
                                            *rel_uses_removed.entry(released).or_insert(0) += 1;
                                        }
                                    }
                                }
                            }
                        }
                        if !removable_locals.iter().all(|local| {
                            use_counts.get(local).copied().unwrap_or(0)
                                == 1 + rel_uses_removed.get(local).copied().unwrap_or(0)
                        }) || pieces
                            .iter()
                            .any(|piece| piece_uses_any_local(piece, &removable_locals))
                        {
                            apply_shape_statement(&mut shapes, &stmt);
                            note_definition(stmt_idx, &stmt, &mut defs);
                            rewritten.push((Some(stmt_idx), stmt));
                            continue;
                        }
                        rewritten.retain(|(orig_idx, _)| {
                            !orig_idx.is_some_and(|idx| removable_stmts.contains(&idx))
                        });
                        let built_stmts =
                            build_builder_sequence(func, &mut next_local, *dst, pieces);
                        for built in &built_stmts {
                            apply_shape_statement(&mut shapes, built);
                        }
                        rewritten.extend(built_stmts.into_iter().map(|built| (None, built)));
                        evict_local_and_dependents(*dst, &mut defs);
                        changed = true;
                        lowered = true;
                    }
                }
            }

            if !lowered {
                apply_shape_statement(&mut shapes, &stmt);
                note_definition(stmt_idx, &stmt, &mut defs);
                rewritten.push((Some(stmt_idx), stmt));
            }
        }

        func.blocks[block_idx].stmts = rewritten.into_iter().map(|(_, stmt)| stmt).collect();
    }

    changed
}

/// Mark concat definitions that feed a later concat in the same block. Only
/// the root of a chain should be lowered; lowering an intermediate eagerly
/// hides the remaining definition tree and creates multiple heap builders for
/// one source expression.
fn intermediate_concat_statements(stmts: &[MirStmt]) -> BTreeSet<usize> {
    let mut future_concat_inputs = BTreeSet::<LocalId>::new();
    let mut intermediates = BTreeSet::new();
    for (idx, stmt) in stmts.iter().enumerate().rev() {
        let MirStmt::Assign(dst, rvalue) = stmt;
        if future_concat_inputs.contains(dst) {
            intermediates.insert(idx);
        }
        if let MirRValue::StrConcat(left, right) = rvalue {
            if let MirOperand::Local(local) = left {
                future_concat_inputs.insert(*local);
            }
            if let MirOperand::Local(local) = right {
                future_concat_inputs.insert(*local);
            }
        }
    }
    intermediates
}

/// Collect allocation-producing string temporaries that are replaced by
/// direct builder appends. Scalar inputs are deliberately kept: the builder
/// consumes their values directly.
fn collect_removable_string_defs(
    operand: &MirOperand,
    keep_dst: LocalId,
    defs: &DefMap,
    visited: &mut BTreeSet<LocalId>,
    removable_locals: &mut BTreeSet<LocalId>,
    removable_stmts: &mut BTreeSet<usize>,
    depth: usize,
) {
    if depth > 8 {
        return;
    }
    let MirOperand::Local(local) = operand else {
        return;
    };
    if *local == keep_dst || !visited.insert(*local) {
        return;
    }
    let Some((stmt_idx, rvalue)) = defs.get(local) else {
        return;
    };
    match rvalue {
        MirRValue::Use(source) => {
            removable_locals.insert(*local);
            removable_stmts.insert(*stmt_idx);
            collect_removable_string_defs(
                source,
                keep_dst,
                defs,
                visited,
                removable_locals,
                removable_stmts,
                depth + 1,
            );
        }
        MirRValue::StringLit(_) | MirRValue::StrFromInt(_) | MirRValue::StrFromFloat(_) => {
            removable_locals.insert(*local);
            removable_stmts.insert(*stmt_idx);
        }
        MirRValue::RuntimeCall { func, args, .. }
            if func == "talqor_str_from_bool" && args.len() == 1 =>
        {
            removable_locals.insert(*local);
            removable_stmts.insert(*stmt_idx);
        }
        MirRValue::StrConcat(left, right) => {
            removable_locals.insert(*local);
            removable_stmts.insert(*stmt_idx);
            collect_removable_string_defs(
                left,
                keep_dst,
                defs,
                visited,
                removable_locals,
                removable_stmts,
                depth + 1,
            );
            collect_removable_string_defs(
                right,
                keep_dst,
                defs,
                visited,
                removable_locals,
                removable_stmts,
                depth + 1,
            );
        }
        _ => {}
    }
}

fn piece_uses_any_local(piece: &StringPiece, locals: &BTreeSet<LocalId>) -> bool {
    match piece {
        StringPiece::Literal(_) => false,
        StringPiece::StringValue(op)
        | StringPiece::IntValue(op)
        | StringPiece::FloatValue(op)
        | StringPiece::BoolValue(op) => {
            matches!(op, MirOperand::Local(local) if locals.contains(local))
        }
    }
}

fn local_use_counts(func: &MirFunction) -> BTreeMap<LocalId, usize> {
    let mut counts = BTreeMap::new();
    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(_, rvalue) = stmt;
            count_rvalue_uses(rvalue, &mut counts);
        }
        if let Some(term) = &block.terminator {
            match term {
                crate::mir::MirTerminator::Return(operand)
                | crate::mir::MirTerminator::Branch { cond: operand, .. } => {
                    count_operand_use(operand, &mut counts)
                }
                crate::mir::MirTerminator::ReturnVoid | crate::mir::MirTerminator::Goto(_) => {}
            }
        }
    }
    counts
}

fn count_rvalue_uses(rvalue: &MirRValue, counts: &mut BTreeMap<LocalId, usize>) {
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
        } => count_operand_use(operand, counts),
        MirRValue::BinaryOp(_, left, right, _)
        | MirRValue::StrConcat(left, right)
        | MirRValue::PowInt(left, right)
        | MirRValue::PowFloat(left, right) => {
            count_operand_use(left, counts);
            count_operand_use(right, counts);
        }
        MirRValue::Call { args, .. } | MirRValue::RuntimeCall { args, .. } => {
            for operand in args {
                count_operand_use(operand, counts);
            }
        }
        MirRValue::ClosureCall { closure, args, .. } => {
            count_operand_use(closure, counts);
            for operand in args {
                count_operand_use(operand, counts);
            }
        }
        MirRValue::VirtualCall { receiver, args, .. } => {
            count_operand_use(receiver, counts);
            for operand in args {
                count_operand_use(operand, counts);
            }
        }
        MirRValue::FuncAddr(_) | MirRValue::StringLit(_) | MirRValue::ImmortalStringLit(_) => {}
    }
}

fn count_operand_use(operand: &MirOperand, counts: &mut BTreeMap<LocalId, usize>) {
    if let MirOperand::Local(local) = operand {
        *counts.entry(*local).or_insert(0) += 1;
    }
}

fn flatten_operand(
    operand: &MirOperand,
    defs: &DefMap,
    pieces: &mut Vec<StringPiece>,
    depth: usize,
) {
    flatten_operand_preserving(operand, defs, pieces, depth, &[]);
}

/// Expand a transient string expression into append pieces, optionally
/// treating loop-carried accumulator/alias locals as opaque leaves. A block can
/// contain several `text = text + suffix` updates; after an earlier update has
/// been noted in `defs`, following the accumulator or its pre-copy-prop alias
/// back through the map would either create a synthetic cycle or duplicate the
/// earlier append pieces.
fn flatten_operand_preserving(
    operand: &MirOperand,
    defs: &DefMap,
    pieces: &mut Vec<StringPiece>,
    depth: usize,
    preserved_locals: &[LocalId],
) {
    if depth > 8 {
        pieces.push(StringPiece::StringValue(operand.clone()));
        return;
    }

    let MirOperand::Local(local) = operand else {
        pieces.push(StringPiece::StringValue(operand.clone()));
        return;
    };

    if preserved_locals.contains(local) {
        pieces.push(StringPiece::StringValue(operand.clone()));
        return;
    }

    match defs.get(local).map(|(_, rvalue)| rvalue) {
        Some(MirRValue::Use(op)) => {
            flatten_operand_preserving(op, defs, pieces, depth + 1, preserved_locals);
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
            flatten_operand_preserving(left, defs, pieces, depth + 1, preserved_locals);
            flatten_operand_preserving(right, defs, pieces, depth + 1, preserved_locals);
        }
        _ => pieces.push(StringPiece::StringValue(operand.clone())),
    }
}

fn should_lower(func: &MirFunction, shapes: &ShapeAnalysis, pieces: &[StringPiece]) -> bool {
    if pieces.len() < 3 {
        return false;
    }
    pieces.iter().all(|piece| match piece {
        StringPiece::Literal(_) => true,
        StringPiece::StringValue(operand) => {
            operand_is_string(func, operand) && operand_has_shape(shapes, operand, &TyKind::String)
        }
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
    // `StringBuilderFinish` hands off `builder`'s sole heap reference directly
    // to `dst` without retaining, so `builder` must not be released again by
    // backend function-exit ARC cleanup.
    func.moved_locals.insert(builder);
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
        arg_types: intrinsic.arg_types(),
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
        if rewrite.length_only {
            rewrite.scalar_len = Some(push_local(func, next_local, "_text_len", TyKind::Int64));
        } else {
            rewrite.builder = push_local(func, next_local, "_text_sink", TyKind::String);
        }
        apply_loop_carried_rewrite(func, next_local, rewrite);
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
        if loop_info.exit_blocks.is_empty()
            || loop_info.body.iter().any(|&body_block| {
                matches!(
                    func.blocks[body_block as usize].terminator.as_ref(),
                    Some(
                        crate::mir::MirTerminator::Return(_)
                            | crate::mir::MirTerminator::ReturnVoid
                    )
                )
            })
            || !loop_info.exit_blocks.iter().all(|&exit_block| {
                let preds = cfg.predecessors(exit_block);
                !preds.is_empty() && preds.iter().all(|pred| loop_info.body.contains(pred))
            })
        {
            continue;
        }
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
    let mut defs = DefMap::new();
    let mut shapes = initial_shape_analysis(func);
    for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
        let MirStmt::Assign(accumulator, MirRValue::Use(MirOperand::Local(src))) = stmt else {
            apply_shape_statement(&mut shapes, stmt);
            note_definition(stmt_idx, stmt, &mut defs);
            continue;
        };
        if local_ty(func, *accumulator) != Some(TyKind::String) {
            apply_shape_statement(&mut shapes, stmt);
            note_definition(stmt_idx, stmt, &mut defs);
            continue;
        };

        let mut pieces = Vec::new();
        flatten_operand(&MirOperand::Local(*src), &defs, &mut pieces, 0);
        let pieces = canonicalize_pieces(pieces);
        if !is_loop_carried_accumulator(*accumulator, None, &pieces) {
            apply_shape_statement(&mut shapes, stmt);
            note_definition(stmt_idx, stmt, &mut defs);
            continue;
        }
        let primary_pieces = pieces[1..].to_vec();
        if primary_pieces.is_empty()
            || !primary_pieces
                .iter()
                .all(|piece| loop_piece_is_supported(func, &shapes, piece))
        {
            apply_shape_statement(&mut shapes, stmt);
            note_definition(stmt_idx, stmt, &mut defs);
            continue;
        }

        let mut visited = BTreeSet::new();
        let mut remove_locals = BTreeSet::new();
        let mut remove_stmts = BTreeSet::new();
        let primary_stops = [*accumulator];
        collect_def_tree(
            block_id,
            *src,
            &primary_stops,
            &defs,
            &mut visited,
            &mut remove_locals,
            &mut remove_stmts,
            0,
        );
        remove_locals.remove(accumulator);

        // A source-level `if` often puts a second `text = text + suffix`
        // into a successor block.  It is still the same loop-carried
        // accumulator, so recognize every direct update in the loop before
        // checking uses.  Otherwise the successor concat looks like an
        // unsupported escape and prevents the persistent TextSink rewrite.
        let mut append_sites = BTreeMap::new();
        append_sites.insert((block_id, stmt_idx), primary_pieces.clone());
        collect_additional_loop_append_sites(
            func,
            loop_info,
            *accumulator,
            (block_id, stmt_idx),
            &mut append_sites,
            &mut remove_locals,
            &mut remove_stmts,
        );

        let Some((len_sites, clear_sites, clear_temp_stmts, release_sites, initial_release)) =
            analyze_accumulator_loop_uses(
                func,
                loop_info,
                *accumulator,
                block_id,
                stmt_idx,
                &remove_locals,
                &remove_stmts,
                &append_sites,
            )
        else {
            apply_shape_statement(&mut shapes, stmt);
            note_definition(stmt_idx, stmt, &mut defs);
            continue;
        };

        let initially_empty = local_is_empty_string_in_block(func, preheader, *accumulator);
        if !initially_empty
            && (!release_sites.is_empty()
                && (release_sites.len() != 1
                    || !release_sites.contains(&(block_id, stmt_idx.saturating_sub(1)))))
        {
            apply_shape_statement(&mut shapes, stmt);
            note_definition(stmt_idx, stmt, &mut defs);
            continue;
        }
        let mut capacity = estimate_loop_capacity(func, loop_info, inductions, &primary_pieces);
        if !clear_sites.is_empty() {
            let per_iter = append_sites
                .values()
                .map(|pieces| estimated_capacity(pieces))
                .fold(0i64, i64::saturating_add)
                .max(1);
            capacity = reset_capacity_hint(func, &len_sites, per_iter)
                .unwrap_or_else(|| per_iter.saturating_mul(64).saturating_add(16))
                .max(16);
        }
        let all_exits_len_only = initially_empty
            && !loop_info.exit_blocks.is_empty()
            && loop_info.exit_blocks.iter().all(|exit_block| {
                sink_only_exit_len_sites(func, *exit_block, *accumulator).is_some()
            });
        let length_only = all_exits_len_only
            && append_sites
                .values()
                .flatten()
                .all(|piece| matches!(piece, StringPiece::Literal(_)));
        if !length_only
            && !loop_builder_shapes_are_valid(
                func,
                loop_info,
                *accumulator,
                all_exits_len_only,
                &append_sites,
                &remove_stmts,
                &len_sites,
                &clear_sites,
                &clear_temp_stmts,
                &release_sites,
            )
        {
            apply_shape_statement(&mut shapes, stmt);
            note_definition(stmt_idx, stmt, &mut defs);
            continue;
        }
        return Some(LoopCarriedRewrite {
            preheader,
            exit_blocks: loop_info.exit_blocks.clone(),
            append_sites,
            accumulator: *accumulator,
            builder: 0,
            scalar_len: None,
            length_only,
            remove_stmts,
            len_sites,
            clear_sites,
            clear_temp_stmts,
            release_sites,
            initial_release,
            initially_empty,
            capacity,
        });
    }
    None
}

/// Find direct accumulator updates that live in a different block from the
/// first update.  This admits structured conditional suffixes while still
/// requiring a simple `acc = use(concat(acc, ...))` dataflow shape in each
/// participating block.
fn collect_additional_loop_append_sites(
    func: &MirFunction,
    loop_info: &LoopInfo,
    accumulator: LocalId,
    primary_site: (BlockId, usize),
    append_sites: &mut BTreeMap<(BlockId, usize), Vec<StringPiece>>,
    remove_locals: &mut BTreeSet<LocalId>,
    remove_stmts: &mut BTreeSet<(BlockId, usize)>,
) {
    for block_id in &loop_info.body {
        let mut defs = DefMap::new();
        let mut shapes = initial_shape_analysis(func);
        for (stmt_idx, stmt) in func.blocks[*block_id as usize].stmts.iter().enumerate() {
            let MirStmt::Assign(dst, rvalue) = stmt;
            let site = (*block_id, stmt_idx);
            if site != primary_site {
                if let MirRValue::Use(MirOperand::Local(src)) = rvalue {
                    if local_ty(func, *dst) == Some(TyKind::String) && *dst == accumulator {
                        let current_acc_alias = match defs.get(&accumulator) {
                            Some((prev_idx, MirRValue::Use(MirOperand::Local(alias))))
                                if append_sites.contains_key(&(*block_id, *prev_idx)) =>
                            {
                                Some(*alias)
                            }
                            _ => None,
                        };
                        let mut stop_locals = vec![accumulator];
                        if let Some(alias) = current_acc_alias {
                            if alias != accumulator {
                                stop_locals.push(alias);
                            }
                        }
                        let mut pieces = Vec::new();
                        flatten_operand_preserving(
                            &MirOperand::Local(*src),
                            &defs,
                            &mut pieces,
                            0,
                            &stop_locals,
                        );
                        let pieces = canonicalize_pieces(pieces);
                        if is_loop_carried_accumulator(accumulator, current_acc_alias, &pieces) {
                            let append_pieces = pieces[1..].to_vec();
                            if !append_pieces.is_empty()
                                && append_pieces
                                    .iter()
                                    .all(|piece| loop_piece_is_supported(func, &shapes, piece))
                            {
                                let mut visited = BTreeSet::new();
                                let mut removable_locals = BTreeSet::new();
                                let mut removable_stmts = BTreeSet::new();
                                collect_def_tree(
                                    *block_id,
                                    *src,
                                    &stop_locals,
                                    &defs,
                                    &mut visited,
                                    &mut removable_locals,
                                    &mut removable_stmts,
                                    0,
                                );
                                for stop in &stop_locals {
                                    removable_locals.remove(stop);
                                }
                                append_sites.insert(site, append_pieces);
                                remove_locals.extend(removable_locals);
                                remove_stmts.extend(removable_stmts);
                            }
                        }
                    }
                }
            }
            apply_shape_statement(&mut shapes, stmt);
            note_definition(stmt_idx, stmt, &mut defs);
        }
    }
}

/// Fold formatting constants using the exact runtime spelling, then combine
/// adjacent byte literals so a hot loop emits one ABI append for the whole
/// constant suffix.
fn canonicalize_pieces(pieces: Vec<StringPiece>) -> Vec<StringPiece> {
    let mut canonical = Vec::<StringPiece>::with_capacity(pieces.len());
    for piece in pieces {
        let piece = match piece {
            StringPiece::FloatValue(MirOperand::ConstFloat(value)) => {
                StringPiece::Literal(format_float_constant(value))
            }
            StringPiece::BoolValue(MirOperand::ConstBool(value)) => {
                StringPiece::Literal(if value { "true" } else { "false" }.to_string())
            }
            other => other,
        };
        match (canonical.last_mut(), piece) {
            (Some(StringPiece::Literal(previous)), StringPiece::Literal(next)) => {
                previous.push_str(&next);
            }
            (_, piece) => canonical.push(piece),
        }
    }
    canonical
}

fn format_float_constant(value: f64) -> String {
    if value.fract() == 0.0 && value.is_finite() {
        format!("{value:.1}")
    } else {
        format!("{value}")
    }
}

fn local_is_empty_string_in_block(func: &MirFunction, block_id: BlockId, local: LocalId) -> bool {
    let mut empty_state = BTreeMap::<LocalId, bool>::new();
    for MirStmt::Assign(dst, value) in &func.blocks[block_id as usize].stmts {
        let is_empty = match value {
            MirRValue::StringLit(text) | MirRValue::ImmortalStringLit(text) => text.is_empty(),
            MirRValue::Use(MirOperand::Local(src)) => {
                empty_state.get(src).copied().unwrap_or(false)
            }
            _ => false,
        };
        empty_state.insert(*dst, is_empty);
    }
    empty_state.get(&local).copied().unwrap_or(false)
}

fn reset_capacity_hint(
    func: &MirFunction,
    len_sites: &BTreeSet<(BlockId, usize)>,
    per_iter: i64,
) -> Option<i64> {
    len_sites.iter().find_map(|(block_id, stmt_idx)| {
        let block = &func.blocks[*block_id as usize];
        let MirStmt::Assign(len_local, _) = block.stmts.get(*stmt_idx)?;
        block.stmts[*stmt_idx + 1..].iter().find_map(|stmt| {
            let MirStmt::Assign(_, MirRValue::BinaryOp(op, left, right, TyKind::Bool)) = stmt
            else {
                return None;
            };
            let threshold = match (left, right) {
                (MirOperand::Local(local), MirOperand::ConstInt(value))
                    if local == len_local
                        && matches!(op, crate::ast::BinaryOp::Gt | crate::ast::BinaryOp::Ge) =>
                {
                    *value
                }
                (MirOperand::ConstInt(value), MirOperand::Local(local))
                    if local == len_local
                        && matches!(op, crate::ast::BinaryOp::Lt | crate::ast::BinaryOp::Le) =>
                {
                    *value
                }
                _ => return None,
            };
            Some(threshold.max(0).saturating_add(per_iter))
        })
    })
}

fn is_loop_carried_accumulator(
    accumulator: LocalId,
    current_acc_alias: Option<LocalId>,
    pieces: &[StringPiece],
) -> bool {
    matches!(
        pieces.first(),
        Some(StringPiece::StringValue(MirOperand::Local(local)))
            if *local == accumulator || current_acc_alias == Some(*local)
    )
}

fn loop_piece_is_supported(
    func: &MirFunction,
    shapes: &ShapeAnalysis,
    piece: &StringPiece,
) -> bool {
    match piece {
        StringPiece::Literal(_) => true,
        StringPiece::StringValue(operand) => {
            operand_is_string(func, operand) && operand_has_shape(shapes, operand, &TyKind::String)
        }
        StringPiece::IntValue(operand) => operand_ty(func, operand) == Some(TyKind::Int64),
        StringPiece::FloatValue(operand) => operand_ty(func, operand) == Some(TyKind::Float64),
        StringPiece::BoolValue(operand) => operand_ty(func, operand) == Some(TyKind::Bool),
    }
}

fn loop_builder_shapes_are_valid(
    func: &MirFunction,
    loop_info: &LoopInfo,
    accumulator: LocalId,
    all_exits_len_only: bool,
    append_sites: &BTreeMap<(BlockId, usize), Vec<StringPiece>>,
    remove_stmts: &BTreeSet<(BlockId, usize)>,
    len_sites: &BTreeSet<(BlockId, usize)>,
    clear_sites: &BTreeMap<(BlockId, usize), LocalId>,
    clear_temp_stmts: &BTreeSet<(BlockId, usize)>,
    release_sites: &BTreeSet<(BlockId, usize)>,
) -> bool {
    // Simulate post-rewrite block-level shape verification using a probe local
    // (`builder_probe`) of type `TyKind::String` standing in for `rewrite.builder`.
    let mut probe_func = func.clone();
    let builder_probe = probe_func.locals.len() as LocalId;
    probe_func.locals.push(MirLocal {
        id: builder_probe,
        name: "_sb_probe".to_string(),
        ty: TyKind::String,
    });
    let builder_op = MirOperand::Local(builder_probe);

    for &block_id in &loop_info.body {
        let mut shapes = initial_shape_analysis(&probe_func);
        for (idx, stmt) in func.blocks[block_id as usize].stmts.iter().enumerate() {
            let site = (block_id, idx);
            if let Some(pieces) = append_sites.get(&site) {
                for piece in pieces {
                    let built = build_append_stmt(builder_probe, piece.clone());
                    let MirStmt::Assign(_, ref rvalue) = built;
                    if let MirRValue::RuntimeCall {
                        func: ref callee,
                        ref args,
                        ..
                    } = rvalue
                    {
                        if let Some(intrinsic) = MirRuntimeIntrinsic::from_runtime_name(callee) {
                            for (arg, expected) in args.iter().zip(intrinsic.arg_types()) {
                                if !operand_has_shape(&shapes, arg, &expected) {
                                    return false;
                                }
                            }
                        }
                    }
                    apply_shape_statement(&mut shapes, &built);
                }
                continue;
            }
            if len_sites.contains(&site) || clear_sites.contains_key(&site) {
                if !operand_has_shape(&shapes, &builder_op, &TyKind::String) {
                    return false;
                }
                continue;
            }
            if release_sites.contains(&site)
                || remove_stmts.contains(&site)
                || clear_temp_stmts.contains(&site)
            {
                continue;
            }
            apply_shape_statement(&mut shapes, stmt);
        }
    }

    if all_exits_len_only {
        for &exit_block in &loop_info.exit_blocks {
            if let Some(exit_len_sites) = sink_only_exit_len_sites(func, exit_block, accumulator) {
                let mut shapes = initial_shape_analysis(&probe_func);
                for (idx, stmt) in func.blocks[exit_block as usize].stmts.iter().enumerate() {
                    if exit_len_sites.contains(&idx) {
                        if !operand_has_shape(&shapes, &builder_op, &TyKind::String) {
                            return false;
                        }
                    } else {
                        apply_shape_statement(&mut shapes, stmt);
                    }
                }
            }
        }
    }

    true
}

fn collect_def_tree(
    block_id: BlockId,
    local: LocalId,
    stop_locals: &[LocalId],
    defs: &DefMap,
    visited: &mut BTreeSet<LocalId>,
    remove_locals: &mut BTreeSet<LocalId>,
    remove_stmts: &mut BTreeSet<(BlockId, usize)>,
    depth: usize,
) {
    if depth > 8 || stop_locals.contains(&local) || !visited.insert(local) {
        return;
    }
    let Some((stmt_idx, rvalue)) = defs.get(&local) else {
        return;
    };
    match rvalue {
        MirRValue::Use(operand) => {
            remove_locals.insert(local);
            remove_stmts.insert((block_id, *stmt_idx));
            collect_def_operand(
                block_id,
                operand,
                stop_locals,
                defs,
                visited,
                remove_locals,
                remove_stmts,
                depth + 1,
            );
        }
        // These nodes materialize a string from a literal or scalar. Remove
        // the string node, but keep any scalar producer: the direct builder
        // append still consumes that value after lowering.
        MirRValue::StringLit(_) | MirRValue::StrFromInt(_) | MirRValue::StrFromFloat(_) => {
            remove_locals.insert(local);
            remove_stmts.insert((block_id, *stmt_idx));
        }
        MirRValue::RuntimeCall { func, args, .. }
            if func == "talqor_str_from_bool" && args.len() == 1 =>
        {
            remove_locals.insert(local);
            remove_stmts.insert((block_id, *stmt_idx));
        }
        MirRValue::StrConcat(left, right) => {
            remove_locals.insert(local);
            remove_stmts.insert((block_id, *stmt_idx));
            collect_def_operand(
                block_id,
                left,
                stop_locals,
                defs,
                visited,
                remove_locals,
                remove_stmts,
                depth + 1,
            );
            collect_def_operand(
                block_id,
                right,
                stop_locals,
                defs,
                visited,
                remove_locals,
                remove_stmts,
                depth + 1,
            );
        }
        _ => {}
    }
}

fn collect_def_operand(
    block_id: BlockId,
    operand: &MirOperand,
    stop_locals: &[LocalId],
    defs: &DefMap,
    visited: &mut BTreeSet<LocalId>,
    remove_locals: &mut BTreeSet<LocalId>,
    remove_stmts: &mut BTreeSet<(BlockId, usize)>,
    depth: usize,
) {
    if let MirOperand::Local(local) = operand {
        if defs.contains_key(local) {
            collect_def_tree(
                block_id,
                *local,
                stop_locals,
                defs,
                visited,
                remove_locals,
                remove_stmts,
                depth,
            );
        }
    }
}

fn analyze_accumulator_loop_uses(
    func: &MirFunction,
    loop_info: &LoopInfo,
    accumulator: LocalId,
    rewrite_block: BlockId,
    rewrite_stmt_idx: usize,
    remove_locals: &BTreeSet<LocalId>,
    remove_stmts: &BTreeSet<(BlockId, usize)>,
    append_sites: &BTreeMap<(BlockId, usize), Vec<StringPiece>>,
) -> Option<(
    BTreeSet<(BlockId, usize)>,
    BTreeMap<(BlockId, usize), LocalId>,
    BTreeSet<(BlockId, usize)>,
    BTreeSet<(BlockId, usize)>,
    Option<MirStmt>,
)> {
    let mut forbidden_piece_locals = remove_locals.clone();
    forbidden_piece_locals.insert(accumulator);
    if append_sites
        .values()
        .flatten()
        .any(|piece| piece_uses_any_local(piece, &forbidden_piece_locals))
    {
        return None;
    }

    let uses = local_use_counts(func);
    let mut len_sites = BTreeSet::new();
    let mut clear_sites = BTreeMap::new();
    let mut clear_temp_stmts = BTreeSet::new();
    let mut release_sites = BTreeSet::new();
    let mut initial_release = None;
    for block_id in &loop_info.body {
        let mut defs = DefMap::new();
        for (stmt_idx, stmt) in func.blocks[*block_id as usize].stmts.iter().enumerate() {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if *dst == accumulator {
                if (*block_id == rewrite_block && stmt_idx == rewrite_stmt_idx)
                    || append_sites.contains_key(&(*block_id, stmt_idx))
                {
                    note_definition(stmt_idx, stmt, &mut defs);
                    continue;
                }
                let MirRValue::Use(MirOperand::Local(empty_local)) = rvalue else {
                    return None;
                };
                let Some((empty_stmt_idx, MirRValue::StringLit(text))) = defs.get(empty_local)
                else {
                    return None;
                };
                if !text.is_empty() {
                    return None;
                }
                clear_sites.insert((*block_id, stmt_idx), *empty_local);
                clear_temp_stmts.insert((*block_id, *empty_stmt_idx));
                note_definition(stmt_idx, stmt, &mut defs);
                continue;
            }
            if tagged_string_len_local(rvalue) == Some(accumulator) {
                len_sites.insert((*block_id, stmt_idx));
                note_definition(stmt_idx, stmt, &mut defs);
                continue;
            }
            if let Some(released) = tagged_arc_release_local(rvalue) {
                if released == accumulator || remove_locals.contains(&released) {
                    release_sites.insert((*block_id, stmt_idx));
                    if released == accumulator {
                        initial_release.get_or_insert_with(|| stmt.clone());
                    }
                    note_definition(stmt_idx, stmt, &mut defs);
                    continue;
                }
            }
            if (rvalue_uses_local(rvalue, accumulator)
                || remove_locals
                    .iter()
                    .any(|local| rvalue_uses_local(rvalue, *local)))
                && !remove_stmts.contains(&(*block_id, stmt_idx))
            {
                return None;
            }
            note_definition(stmt_idx, stmt, &mut defs);
        }
        if func.blocks[*block_id as usize]
            .terminator
            .as_ref()
            .is_some_and(|term| {
                terminator_uses_local(term, accumulator)
                    || remove_locals
                        .iter()
                        .any(|local| terminator_uses_local(term, *local))
            })
        {
            return None;
        }
    }

    let clear_empty_locals: BTreeSet<LocalId> = clear_sites.values().copied().collect();
    for block_id in &loop_info.body {
        for (stmt_idx, stmt) in func.blocks[*block_id as usize].stmts.iter().enumerate() {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if let Some(released) = tagged_arc_release_local(rvalue) {
                if clear_empty_locals.contains(&released) {
                    release_sites.insert((*block_id, stmt_idx));
                }
            }
            if matches!(rvalue, MirRValue::Use(MirOperand::ConstInt(0)))
                && (remove_locals.contains(dst) || clear_empty_locals.contains(dst))
            {
                clear_temp_stmts.insert((*block_id, stmt_idx));
            }
        }
    }

    // Verify every removed temporary local has zero surviving uses across the
    // entire function (including terminators and blocks outside the loop):
    // every non-ARC-release/non-append-chain use must be strictly 1 (or exact
    // 0 surviving uses after deleting `remove_stmts`, `release_sites`, and
    // replacing `append_sites` / `clear_sites`).
    let mut eliminated_uses = BTreeMap::<LocalId, usize>::new();
    for &(site_block, site_idx) in remove_stmts
        .iter()
        .chain(release_sites.iter())
        .chain(clear_temp_stmts.iter())
        .chain(clear_sites.keys())
        .chain(append_sites.keys())
    {
        if let Some(MirStmt::Assign(_, rvalue)) =
            func.blocks.get(site_block as usize).and_then(|b| b.stmts.get(site_idx))
        {
            count_rvalue_uses(rvalue, &mut eliminated_uses);
        }
    }
    for local in remove_locals.iter().chain(clear_empty_locals.iter()) {
        let total = uses.get(local).copied().unwrap_or(0);
        let eliminated = eliminated_uses.get(local).copied().unwrap_or(0);
        if total == 0 || total != eliminated {
            return None;
        }
    }

    Some((
        len_sites,
        clear_sites,
        clear_temp_stmts,
        release_sites,
        initial_release,
    ))
}

fn tagged_arc_release_local(rvalue: &MirRValue) -> Option<LocalId> {
    match rvalue {
        MirRValue::RuntimeCall {
            func,
            args,
            ret_ty: TyKind::Void,
            ..
        } if func == "talqor_arc_release" => match args.as_slice() {
            [MirOperand::ConstInt(tag), MirOperand::Local(local)]
                if *tag == crate::runtime::TAG_STRING =>
            {
                Some(*local)
            }
            _ => None,
        },
        _ => None,
    }
}

fn tagged_string_len_local(rvalue: &MirRValue) -> Option<LocalId> {
    match rvalue {
        MirRValue::RuntimeCall {
            func,
            args,
            arg_types,
            ret_ty: TyKind::Int64,
        } if func == "talqor_len" && arg_types.as_slice() == [TyKind::Int64, TyKind::Int64] => {
            match args.as_slice() {
                [MirOperand::ConstInt(tag), MirOperand::Local(local)]
                    if *tag == crate::runtime::TAG_STRING =>
                {
                    Some(*local)
                }
                _ => None,
            }
        }
        _ => None,
    }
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
        MirRValue::VirtualCall { receiver, args, .. } => {
            operand_uses_local(receiver, needle)
                || args
                    .iter()
                    .any(|operand| operand_uses_local(operand, needle))
        }
        MirRValue::FuncAddr(_) | MirRValue::StringLit(_) | MirRValue::ImmortalStringLit(_) => false,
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

fn apply_loop_carried_rewrite(
    func: &mut MirFunction,
    next_local: &mut LocalId,
    rewrite: LoopCarriedRewrite,
) {
    let all_exits_len_only = rewrite.initially_empty
        && !rewrite.exit_blocks.is_empty()
        && rewrite
            .exit_blocks
            .iter()
            .all(|exit_block| sink_only_exit_len_sites(func, *exit_block, rewrite.accumulator).is_some());

    if let Some(length) = rewrite.scalar_len {
        func.blocks[rewrite.preheader as usize]
            .stmts
            .push(MirStmt::Assign(
                length,
                MirRValue::Use(MirOperand::ConstInt(0)),
            ));
    } else {
        func.blocks[rewrite.preheader as usize]
            .stmts
            .push(MirStmt::Assign(
                rewrite.builder,
                intrinsic_call(
                    MirRuntimeIntrinsic::StringBuilderNew,
                    vec![MirOperand::ConstInt(rewrite.capacity)],
                ),
            ));
    }
    if rewrite.scalar_len.is_none() && !rewrite.initially_empty {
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
        if let Some(MirStmt::Assign(_, release_rvalue)) = rewrite.initial_release.clone() {
            let rel_dummy = push_local(func, next_local, "_sb_rel", TyKind::Int64);
            func.blocks[rewrite.preheader as usize]
                .stmts
                .push(MirStmt::Assign(rel_dummy, release_rvalue));
        }
    } else if rewrite.scalar_len.is_none() && !all_exits_len_only && rewrite.initially_empty {
        // Every exit block unconditionally overwrites `rewrite.accumulator`
        // with `StringBuilderFinish(rewrite.builder)` while the in-loop
        // `release_sites` are deleted; release `accumulator`'s preheader empty
        // string once before entering the loop so an owned empty literal or
        // retained empty alias never leaks.
        if let Some(MirStmt::Assign(_, release_rvalue)) = rewrite.initial_release.clone() {
            let rel_dummy = push_local(func, next_local, "_sb_rel", TyKind::Int64);
            func.blocks[rewrite.preheader as usize]
                .stmts
                .push(MirStmt::Assign(rel_dummy, release_rvalue));
        }
    }

    let touched_blocks = rewrite
        .append_sites
        .keys()
        .map(|(block, _)| *block)
        .chain(rewrite.remove_stmts.iter().map(|(block, _)| *block))
        .chain(rewrite.len_sites.iter().map(|(block, _)| *block))
        .chain(rewrite.clear_sites.keys().map(|(block, _)| *block))
        .chain(rewrite.clear_temp_stmts.iter().map(|(block, _)| *block))
        .chain(rewrite.release_sites.iter().map(|(block, _)| *block))
        .collect::<BTreeSet<_>>();
    for block_id in touched_blocks {
        let original = std::mem::take(&mut func.blocks[block_id as usize].stmts);
        let append_count = rewrite
            .append_sites
            .iter()
            .filter(|((site_block, _), _)| *site_block == block_id)
            .map(|(_, pieces)| pieces.len())
            .sum::<usize>();
        let mut replacement = Vec::with_capacity(original.len() + append_count);
        for (idx, stmt) in original.into_iter().enumerate() {
            if let Some(pieces) = rewrite.append_sites.get(&(block_id, idx)) {
                if let Some(length) = rewrite.scalar_len {
                    replacement.extend(build_scalar_len_append(length, pieces));
                } else {
                    replacement.extend(
                        pieces
                            .iter()
                            .cloned()
                            .map(|piece| build_append_stmt(rewrite.builder, piece)),
                    );
                }
                continue;
            }
            if rewrite.len_sites.contains(&(block_id, idx)) {
                let MirStmt::Assign(dst, _) = stmt;
                let value = if let Some(length) = rewrite.scalar_len {
                    MirRValue::Use(MirOperand::Local(length))
                } else {
                    intrinsic_call(
                        MirRuntimeIntrinsic::StringBuilderLen,
                        vec![MirOperand::Local(rewrite.builder)],
                    )
                };
                replacement.push(MirStmt::Assign(dst, value));
                continue;
            }
            if rewrite.clear_sites.contains_key(&(block_id, idx)) {
                let (dst, value) = if let Some(length) = rewrite.scalar_len {
                    (length, MirRValue::Use(MirOperand::ConstInt(0)))
                } else {
                    (
                        rewrite.builder,
                        intrinsic_call(
                            MirRuntimeIntrinsic::StringBuilderClear,
                            vec![MirOperand::Local(rewrite.builder)],
                        ),
                    )
                };
                replacement.push(MirStmt::Assign(dst, value));
                continue;
            }
            if rewrite.release_sites.contains(&(block_id, idx))
                || rewrite.remove_stmts.contains(&(block_id, idx))
                || rewrite.clear_temp_stmts.contains(&(block_id, idx))
            {
                continue;
            }
            replacement.push(stmt);
        }
        func.blocks[block_id as usize].stmts = replacement;
    }

    if all_exits_len_only {
        for exit_block in rewrite.exit_blocks {
            let len_sites = sink_only_exit_len_sites(func, exit_block, rewrite.accumulator)
                .expect("all exits verified as sink-only len sites");
            let original = std::mem::take(&mut func.blocks[exit_block as usize].stmts);
            func.blocks[exit_block as usize].stmts = original
                .into_iter()
                .enumerate()
                .map(|(idx, stmt)| {
                    if !len_sites.contains(&idx) {
                        return stmt;
                    }
                    let MirStmt::Assign(dst, _) = stmt;
                    if let Some(length) = rewrite.scalar_len {
                        MirStmt::Assign(dst, MirRValue::Use(MirOperand::Local(length)))
                    } else {
                        MirStmt::Assign(
                            dst,
                            intrinsic_call(
                                MirRuntimeIntrinsic::StringBuilderLen,
                                vec![MirOperand::Local(rewrite.builder)],
                            ),
                        )
                    }
                })
                .collect();
        }
    } else if rewrite.scalar_len.is_none() {
        func.moved_locals.insert(rewrite.builder);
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
}

/// For an initially-empty sink whose only observable values are byte lengths,
/// literal appends can be represented exactly as a scalar byte-count. This
/// avoids both heap traffic and one runtime ABI call per append; UTF-8 literal
/// byte length is the language-level `len` result.
fn build_scalar_len_append(length: LocalId, pieces: &[StringPiece]) -> Vec<MirStmt> {
    pieces
        .iter()
        .map(|piece| {
            let StringPiece::Literal(text) = piece else {
                unreachable!("length-only TextSink accepts literal pieces only");
            };
            MirStmt::Assign(
                length,
                MirRValue::BinaryOp(
                    crate::ast::BinaryOp::Add,
                    MirOperand::Local(length),
                    MirOperand::ConstInt(text.len() as i64),
                    TyKind::Int64,
                ),
            )
        })
        .collect()
}

fn sink_only_exit_len_sites(
    func: &MirFunction,
    exit_block: BlockId,
    accumulator: LocalId,
) -> Option<BTreeSet<usize>> {
    let block = &func.blocks[exit_block as usize];
    let mut len_sites = BTreeSet::new();
    for (idx, stmt) in block.stmts.iter().enumerate() {
        let MirStmt::Assign(_, rvalue) = stmt;
        if tagged_string_len_local(rvalue) == Some(accumulator) {
            len_sites.insert(idx);
        } else if rvalue_uses_local(rvalue, accumulator) {
            return None;
        }
    }
    if block
        .terminator
        .as_ref()
        .is_some_and(|term| terminator_uses_local(term, accumulator))
        || matches!(
            block.terminator.as_ref(),
            Some(crate::mir::MirTerminator::Goto(_) | crate::mir::MirTerminator::Branch { .. })
        )
    {
        return None;
    }
    (!len_sites.is_empty()).then_some(len_sites)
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
    let start = assigned_const_int_in_block(func, preheader, induction.local)?;
    let header = &func.blocks[loop_info.header as usize];
    let crate::mir::MirTerminator::Branch { cond, .. } = header.terminator.as_ref()? else {
        return None;
    };
    let MirOperand::Local(cond_local) = cond else {
        return None;
    };
    let condition = header.stmts.iter().rev().find_map(|stmt| match stmt {
        MirStmt::Assign(dst, rvalue) if dst == cond_local => Some(rvalue),
        _ => None,
    })?;
    let (ascending, bound) = match condition {
        MirRValue::BinaryOp(
            crate::ast::BinaryOp::Lt,
            MirOperand::Local(index),
            bound,
            TyKind::Bool,
        ) if *index == induction.local => (true, bound),
        MirRValue::BinaryOp(
            crate::ast::BinaryOp::Gt,
            MirOperand::Local(index),
            bound,
            TyKind::Bool,
        ) if *index == induction.local => (false, bound),
        _ => return None,
    };
    let stop = match bound {
        MirOperand::ConstInt(value) => *value,
        MirOperand::Local(local) => assigned_const_int_in_block(func, preheader, *local)?,
        MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => return None,
    };
    let raw_step = match &induction.step {
        MirOperand::ConstInt(value) => *value,
        MirOperand::Local(local) => assigned_const_int_in_block(func, preheader, *local)?,
        MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => return None,
    };
    let step = match induction.update_op {
        super::analysis::InductionUpdateOp::Add => i128::from(raw_step),
        super::analysis::InductionUpdateOp::Sub => -i128::from(raw_step),
    };
    if step == 0 {
        return None;
    }
    if ascending != (step > 0) {
        return None;
    }
    let distance = if ascending {
        i128::from(stop) - i128::from(start)
    } else {
        i128::from(start) - i128::from(stop)
    };
    if distance <= 0 {
        return Some(0);
    }
    let step_abs = step.abs();
    let trips = (distance + step_abs - 1) / step_abs;
    Some(trips.min(i128::from(i64::MAX)) as i64)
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

fn evict_local_and_dependents(local: LocalId, defs: &mut DefMap) {
    let mut evicted = BTreeSet::from([local]);
    defs.remove(&local);
    loop {
        let dependents = defs
            .iter()
            .filter_map(|(candidate, (_, rvalue))| {
                evicted
                    .iter()
                    .any(|gone| rvalue_uses_local(rvalue, *gone))
                    .then_some(*candidate)
            })
            .collect::<Vec<_>>();
        if dependents.is_empty() {
            break;
        }
        for dep in dependents {
            defs.remove(&dep);
            evicted.insert(dep);
        }
    }
}

fn note_definition(stmt_idx: usize, stmt: &MirStmt, defs: &mut DefMap) {
    match stmt {
        MirStmt::Assign(dst, rvalue) => {
            evict_local_and_dependents(*dst, defs);
            if !rvalue_uses_local(rvalue, *dst) {
                defs.insert(*dst, (stmt_idx, rvalue.clone()));
            }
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

    use crate::hir::{ModuleResolutionContext, TyKind};
    use crate::mir::opt::LocalConstCopyPropPass;
    use crate::mir::{MirBlock, MirBuilder, MirFuncSig, MirLocal, MirTerminator};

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

    fn source_to_mir(source: &str) -> MirModule {
        let (program, diagnostics) = crate::parser::parse(source);
        assert!(
            !diagnostics.has_errors(),
            "parse errors: {}",
            diagnostics.format(source, "<string-builder-test>")
        );
        let hir = crate::hir::HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None),
        )
        .lower(&program)
        .unwrap_or_else(|diagnostics| {
            panic!(
                "HIR errors: {}",
                diagnostics.format(source, "<string-builder-test>")
            )
        });
        MirBuilder::lower_module(&hir)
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
            type_layouts: Default::default(),
        };
        for local in &mut module.functions[0].locals {
            local.name = format!("opaque_{}", local.id);
        }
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
            1
        );
        assert!(module.functions[0].blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(
                    _,
                    MirRValue::StringBuilderAppendLiteral { text, .. }
                ) if text == "abc"
            )));
    }

    #[test]
    fn leaves_two_piece_concat_unchanged() {
        let mut module = MirModule {
            functions: vec![test_function(vec![MirStmt::Assign(
                2,
                MirRValue::StrConcat(MirOperand::Local(0), MirOperand::Local(1)),
            )])],
            externs: Vec::new(),
            type_layouts: Default::default(),
        };
        for local in &mut module.functions[0].locals {
            local.name = format!("opaque_{}", local.id);
        }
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
            type_layouts: Default::default(),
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
    fn folds_constant_float_and_bool_pieces_with_runtime_spelling() {
        let pieces = canonicalize_pieces(vec![
            StringPiece::Literal("f=".to_string()),
            StringPiece::FloatValue(MirOperand::ConstFloat(3.0)),
            StringPiece::Literal(",negzero=".to_string()),
            StringPiece::FloatValue(MirOperand::ConstFloat(-0.0)),
            StringPiece::Literal(",ok=".to_string()),
            StringPiece::BoolValue(MirOperand::ConstBool(true)),
            StringPiece::Literal(",bad=".to_string()),
            StringPiece::BoolValue(MirOperand::ConstBool(false)),
            StringPiece::Literal(",inf=".to_string()),
            StringPiece::FloatValue(MirOperand::ConstFloat(f64::INFINITY)),
        ]);

        assert_eq!(
            pieces,
            vec![StringPiece::Literal(
                "f=3.0,negzero=-0.0,ok=true,bad=false,inf=inf".to_string()
            )]
        );
        let appends = pieces
            .into_iter()
            .map(|piece| build_append_stmt(0, piece))
            .collect::<Vec<_>>();
        assert!(matches!(
            appends.as_slice(),
            [MirStmt::Assign(
                0,
                MirRValue::StringBuilderAppendLiteral { text, .. }
            )] if text == "f=3.0,negzero=-0.0,ok=true,bad=false,inf=inf"
        ));
    }

    #[test]
    fn lowers_only_concat_root_to_one_builder() {
        let string_local = |id: LocalId, name: &str| MirLocal {
            id,
            name: name.to_string(),
            ty: TyKind::String,
        };
        let mut locals = (0..=14)
            .map(|id| string_local(id, &format!("s{id}")))
            .collect::<Vec<_>>();
        locals.extend([
            MirLocal {
                id: 15,
                name: "i".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 16,
                name: "f".to_string(),
                ty: TyKind::Float64,
            },
            MirLocal {
                id: 17,
                name: "b".to_string(),
                ty: TyKind::Bool,
            },
        ]);
        let concat = |dst, left, right| {
            MirStmt::Assign(
                dst,
                MirRValue::StrConcat(MirOperand::Local(left), MirOperand::Local(right)),
            )
        };
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "numeric_chain".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::String,
                },
                locals,
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(1, MirRValue::StringLit("i=".to_string())),
                        concat(2, 0, 1),
                        MirStmt::Assign(3, MirRValue::StrFromInt(MirOperand::Local(15))),
                        concat(4, 2, 3),
                        MirStmt::Assign(5, MirRValue::StringLit(",f=".to_string())),
                        concat(6, 4, 5),
                        MirStmt::Assign(7, MirRValue::StrFromFloat(MirOperand::Local(16))),
                        concat(8, 6, 7),
                        MirStmt::Assign(9, MirRValue::StringLit(",ok=".to_string())),
                        concat(10, 8, 9),
                        MirStmt::Assign(
                            11,
                            MirRValue::RuntimeCall {
                                func: "talqor_str_from_bool".to_string(),
                                args: vec![MirOperand::Local(17)],
                                arg_types: vec![TyKind::Bool],
                                ret_ty: TyKind::String,
                            },
                        ),
                        concat(12, 10, 11),
                        MirStmt::Assign(13, MirRValue::StringLit(";".to_string())),
                        concat(14, 12, 13),
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(14))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: Vec::new(),
            type_layouts: Default::default(),
        };

        assert!(
            StringBuilderLoweringPass
                .run(&mut module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        let stmts = &module.functions[0].blocks[0].stmts;
        assert_eq!(
            stmts
                .iter()
                .filter(|stmt| matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::RuntimeCall { func, .. }
                    ) if func == MirRuntimeIntrinsic::StringBuilderNew.runtime_name()
                ))
                .count(),
            1
        );
        assert!(stmts.iter().all(|stmt| !matches!(
            stmt,
            MirStmt::Assign(
                _,
                MirRValue::StrConcat(_, _) | MirRValue::StrFromInt(_) | MirRValue::StrFromFloat(_)
            )
        )));
        assert!(stmts.iter().all(|stmt| !matches!(
            stmt,
            MirStmt::Assign(
                _,
                MirRValue::RuntimeCall { func, .. }
            ) if func == "talqor_str_from_bool"
        )));
    }

    #[test]
    fn keeps_shared_concat_definition_instead_of_duplicating_it() {
        let mut module = MirModule {
            functions: vec![test_function(vec![
                MirStmt::Assign(0, MirRValue::StringLit("a".to_string())),
                MirStmt::Assign(1, MirRValue::StringLit("b".to_string())),
                MirStmt::Assign(
                    2,
                    MirRValue::StrConcat(MirOperand::Local(0), MirOperand::Local(1)),
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::StrConcat(MirOperand::Local(2), MirOperand::Local(2)),
                ),
            ])],
            externs: Vec::new(),
            type_layouts: Default::default(),
        };

        assert!(
            !StringBuilderLoweringPass
                .run(&mut module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        assert_eq!(
            module.functions[0].blocks[0]
                .stmts
                .iter()
                .filter(|stmt| matches!(stmt, MirStmt::Assign(_, MirRValue::StrConcat(_, _))))
                .count(),
            2
        );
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
                    MirLocal {
                        id: 11,
                        name: "length".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 12,
                        name: "reset_empty".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 13,
                        name: "release".to_string(),
                        ty: TyKind::Void,
                    },
                    MirLocal {
                        id: 14,
                        name: "formatted_value".to_string(),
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
                            MirStmt::Assign(
                                14,
                                MirRValue::BinaryOp(
                                    crate::ast::BinaryOp::Mod,
                                    MirOperand::Local(2),
                                    MirOperand::ConstInt(997),
                                    TyKind::Int64,
                                ),
                            ),
                            MirStmt::Assign(8, MirRValue::StrFromInt(MirOperand::Local(14))),
                            MirStmt::Assign(
                                9,
                                MirRValue::StrConcat(MirOperand::Local(7), MirOperand::Local(8)),
                            ),
                            MirStmt::Assign(
                                13,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(crate::runtime::TAG_STRING),
                                        MirOperand::Local(0),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::String],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(0, MirRValue::Use(MirOperand::Local(9))),
                            MirStmt::Assign(
                                11,
                                MirRValue::RuntimeCall {
                                    func: "talqor_len".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(crate::runtime::TAG_STRING),
                                        MirOperand::Local(0),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(12, MirRValue::StringLit(String::new())),
                            MirStmt::Assign(0, MirRValue::Use(MirOperand::Local(12))),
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
            type_layouts: Default::default(),
        };
        for local in &mut module.functions[0].locals {
            local.name = format!("opaque_{}", local.id);
        }
        let mut escaping = module.functions[0].clone();
        escaping.name = "escaping_text".to_string();
        escaping.locals.push(MirLocal {
            id: 15,
            name: "observable".to_string(),
            ty: TyKind::Void,
        });
        escaping.blocks[2].stmts.insert(
            5,
            MirStmt::Assign(15, MirRValue::PrintStr(MirOperand::Local(0))),
        );
        module.functions.push(escaping);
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
            .all(|stmt| !matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_arc_release"
            )));
        assert!(module.functions[0].blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == MirRuntimeIntrinsic::StringBuilderNew.runtime_name()
            )));
        assert!(module.functions[0].blocks[2]
            .stmts
            .iter()
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(
                    14,
                    MirRValue::BinaryOp(crate::ast::BinaryOp::Mod, _, _, TyKind::Int64)
                )
            )));
        assert!(module.functions[0].blocks[2]
            .stmts
            .iter()
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == MirRuntimeIntrinsic::StringBuilderLen.runtime_name()
            )));
        assert!(module.functions[0].blocks[2]
            .stmts
            .iter()
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == MirRuntimeIntrinsic::StringBuilderClear.runtime_name()
            )));
        assert!(module.functions[0].blocks[2]
            .stmts
            .iter()
            .all(|stmt| !matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) if func == "talqor_len"
            )));
        assert!(module.functions[0].blocks[2]
            .stmts
            .iter()
            .all(|stmt| !matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::StringLit(text)) if text.is_empty()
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
        assert!(module.functions[1].blocks[2]
            .stmts
            .iter()
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::PrintStr(MirOperand::Local(0)))
            )));
        assert!(module.functions[1].blocks[2]
            .stmts
            .iter()
            .all(|stmt| !matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == MirRuntimeIntrinsic::StringBuilderClear.runtime_name()
                        || func == MirRuntimeIntrinsic::StringBuilderLen.runtime_name()
            )));
    }

    #[test]
    fn scalarizes_cross_block_literal_text_sink_when_only_lengths_escape() {
        let mut module = source_to_mir(
            r#"
let text = "";
let total = 0;
for i in range(64) run {
    text = text + "abc";
    if ((i % 3) == 0) {
        text = text + "-";
    }
    if (len(text) > 12) {
        total = total + len(text);
        text = "";
    }
}
print(total + len(text));
"#,
        );

        let result =
            StringBuilderLoweringPass.run(&mut module, &mut PassContext::new(OptLevel::O2));

        assert!(result.changed);
        let function = &module.functions[0];
        assert!(function
            .locals
            .iter()
            .any(|local| local.name.starts_with("_text_len")));
        assert!(function
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .all(|stmt| !matches!(stmt, MirStmt::Assign(_, MirRValue::StrConcat(_, _)))));
        assert!(function
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .all(|stmt| !matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == MirRuntimeIntrinsic::StringBuilderNew.runtime_name()
                        || func == MirRuntimeIntrinsic::StringBuilderLen.runtime_name()
                        || func == MirRuntimeIntrinsic::StringBuilderClear.runtime_name()
            )));
    }

    #[test]
    fn scalarizes_sequential_literal_appends_in_nested_loops() {
        let mut module = source_to_mir(
            r#"
let text = "";
let total = 0;
for block in range(32) run {
    for j in range(80) run {
        text = text + "talqor";
        text = text + ":";
        if ((j % 4) == 0) {
            text = text + "hot";
        }
        if (len(text) > 320) {
            total = total + len(text);
            text = "";
        }
    }
}
print(total + len(text));
"#,
        );

        // The production pipeline folds the two adjacent concat assignments
        // before this pass.  That leaves an ARC release of the eliminated
        // intermediate, which must be removed along with the concat tree.
        assert!(
            LocalConstCopyPropPass
                .run(&mut module, &mut PassContext::new(OptLevel::O2))
                .changed
        );

        let result =
            StringBuilderLoweringPass.run(&mut module, &mut PassContext::new(OptLevel::O2));

        assert!(result.changed);
        let function = &module.functions[0];
        assert!(function
            .locals
            .iter()
            .any(|local| local.name.starts_with("_text_len")));
        assert!(function
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .all(|stmt| !matches!(stmt, MirStmt::Assign(_, MirRValue::StrConcat(_, _)))));
        assert!(function
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .all(|stmt| !matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func.starts_with("talqor_intrinsic_string_builder_") || func == "talqor_len"
            )));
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
            type_layouts: Default::default(),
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

    #[test]
    fn evicts_stale_str_from_int_when_scalar_source_is_overwritten() {
        let mut func = test_function(vec![
            MirStmt::Assign(4, MirRValue::Use(MirOperand::ConstInt(1))),
            MirStmt::Assign(0, MirRValue::StrFromInt(MirOperand::Local(4))),
            MirStmt::Assign(4, MirRValue::Use(MirOperand::ConstInt(2))),
            MirStmt::Assign(1, MirRValue::StringLit(":".to_string())),
            MirStmt::Assign(
                2,
                MirRValue::StrConcat(MirOperand::Local(0), MirOperand::Local(1)),
            ),
            MirStmt::Assign(3, MirRValue::StringLit("!".to_string())),
            MirStmt::Assign(
                3,
                MirRValue::StrConcat(MirOperand::Local(2), MirOperand::Local(3)),
            ),
        ]);
        func.locals.push(MirLocal {
            id: 4,
            name: "x".to_string(),
            ty: TyKind::Int64,
        });
        let mut module = MirModule {
            functions: vec![func],
            externs: Vec::new(),
            type_layouts: Default::default(),
        };

        let result =
            StringBuilderLoweringPass.run(&mut module, &mut PassContext::new(OptLevel::O2));
        assert!(result.changed);
        let stmts = &module.functions[0].blocks[0].stmts;
        // `0 = StrFromInt(Local(4))` must NOT be folded into `StringBuilderAppendInt(Local(4))`
        // after `Local(4)` was overwritten with `2`; `0 = StrFromInt(Local(4))` must remain
        // materialized before `4 = 2` and appended via `StringBuilderAppendValue`.
        assert!(stmts.iter().any(|stmt| {
            matches!(stmt, MirStmt::Assign(0, MirRValue::StrFromInt(MirOperand::Local(4))))
        }));
        assert!(!stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == MirRuntimeIntrinsic::StringBuilderAppendInt.runtime_name()
            )
        }));
    }

    #[test]
    fn preserves_call_producing_string_piece_inside_loop_concat_and_checks_preheader_order() {
        let mut module = source_to_mir(
            r#"
def func make_str() -> Character.string {
    return "x";
}

let seed = "PREFIX:";
let text = seed;
seed = "";
for i in range(4) run {
    let part = make_str();
    text = text + part + ";";
}
print(text);
"#,
        );

        let _ = StringBuilderLoweringPass.run(&mut module, &mut PassContext::new(OptLevel::O2));
        crate::mir::opt::verify_module(&module).expect("MIR should verify");

        let main = module
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing __talqor_main");
        // `make_str()` call inside the loop body MUST survive (never deleted by `collect_def_tree`).
        let has_make_str_call = main.blocks.iter().flat_map(|b| &b.stmts).any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::Call { func, .. }) if func == "make_str"
            )
        });
        assert!(
            has_make_str_call,
            "loop string builder lowering must never delete Call producers"
        );
        // Also verify `collect_def_tree` directly never marks non-foldable `Call`
        // or `talqor_str_upper` producers removable, while marking foldable nodes.
        let mut sample_defs = DefMap::new();
        sample_defs.insert(
            1,
            (
                0,
                MirRValue::Call {
                    func: "make_str".to_string(),
                    args: vec![],
                    ret_ty: TyKind::String,
                },
            ),
        );
        sample_defs.insert(2, (1, MirRValue::StringLit(";".to_string())));
        sample_defs.insert(
            3,
            (
                2,
                MirRValue::StrConcat(MirOperand::Local(1), MirOperand::Local(2)),
            ),
        );
        let mut visited = BTreeSet::new();
        let mut remove_locals = BTreeSet::new();
        let mut remove_stmts = BTreeSet::new();
        collect_def_tree(
            0,
            3,
            &[0],
            &sample_defs,
            &mut visited,
            &mut remove_locals,
            &mut remove_stmts,
            0,
        );
        assert!(
            !remove_locals.contains(&1) && !remove_stmts.contains(&(0, 0)),
            "Call producer must never be marked removable by collect_def_tree"
        );
        assert!(remove_locals.contains(&2) && remove_stmts.contains(&(0, 1)));
        assert!(remove_locals.contains(&3) && remove_stmts.contains(&(0, 2)));

        // Because `text` received `"PREFIX:"` before `seed = ""` in the preheader,
        // `local_is_empty_string_in_block` must report `false` (preserving initial `text`).
        assert!(!local_is_empty_string_in_block(
            main,
            0,
            main.locals
                .iter()
                .find(|l| l.name == "text")
                .expect("missing text local")
                .id
        ));
    }

    #[test]
    fn loop_trip_count_handles_extreme_i64_bounds_without_overflow() {
        let func = MirFunction {
            name: "extreme_loop".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "idx".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 1,
                    name: "cond".to_string(),
                    ty: TyKind::Bool,
                },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(
                        0,
                        MirRValue::Use(MirOperand::ConstInt(i64::MIN)),
                    )],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(
                        1,
                        MirRValue::BinaryOp(
                            crate::ast::BinaryOp::Lt,
                            MirOperand::Local(0),
                            MirOperand::ConstInt(i64::MAX),
                            TyKind::Bool,
                        ),
                    )],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(1),
                        then_block: 2,
                        else_block: 3,
                    }),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![MirStmt::Assign(
                        0,
                        MirRValue::BinaryOp(
                            crate::ast::BinaryOp::Add,
                            MirOperand::Local(0),
                            MirOperand::ConstInt(i64::MAX),
                            TyKind::Int64,
                        ),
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
        };
        let cfg = analyze_control_flow(&func);
        let dom = DominatorTree::compute(&func, &cfg);
        let loops = analyze_loops(&func, &cfg, &dom);
        let inductions = analyze_induction_variables(&func, &loops);
        assert_eq!(loop_trip_count(&func, &loops[0], &inductions), Some(3));
    }

    #[test]
    fn jit_helper_flat_and_loop_string_builders_preserve_arc_ownership_at_o2() {
        let src = r#"
def func report_void(name: Character.string, x: Number.int32) {
    print("PASS " + name + " = " + str(x));
}

def func report_return(name: Character.string, x: Number.int32) -> Character.string {
    return "PASS " + name + " = " + str(x);
}

def func report_let_return(name: Character.string, x: Number.int32) -> Character.string {
    let msg = "PASS " + name + " = " + str(x);
    return msg;
}

def func loop_build_empty(name: Character.string, n: Number.int32) -> Character.string {
    let acc = "";
    for i in range(n) run {
        acc = acc + name + ":" + str(i) + ";";
    }
    return acc;
}

def func loop_build_seeded(name: Character.string, n: Number.int32) -> Character.string {
    let acc = "HEAD|";
    for i in range(n) run {
        acc = acc + name + str(i) + "|";
    }
    return acc;
}

def func driver(name: Character.string, sink: Dataset.list) -> Number.int32 {
    report_void(name, 191);
    append(sink, report_return(name, 191));
    append(sink, loop_build_empty(name, 3));
    append(sink, loop_build_seeded(name, 2));
    append(sink, loop_build_empty(name, 0));
    append(sink, report_let_return(name, 191));
    return len(sink);
}

print(driver("Mandelbrot", []));
"#;

        // Verify both default O2 and O2 with inlining disabled (so every non-main
        // helper executes its own function-exit `emit_arc_cleanup` epilogue).
        for enable_inlining in [true, false] {
            let mut mir = source_to_mir(src);
            let mut opts = crate::mir::opt::OptimizeOptions::new(OptLevel::O2);
            opts.enable_inlining = enable_inlining;
            let report = crate::mir::opt::optimize_module(&mut mir, opts)
                .expect("O2 optimization and Mid/LowMIR verification should succeed");

            let name_bytes = b"Mandelbrot";
            let name_ptr =
                crate::runtime::talqor_str_lit(name_bytes.as_ptr(), name_bytes.len() as i64);
            let sink_list = crate::runtime::talqor_list_new();

            let main = mir
                .functions
                .iter_mut()
                .find(|func| func.name == "__talqor_main")
                .expect("missing __talqor_main");
            let mut next_id = main.locals.len() as LocalId;
            let res_local = push_local(main, &mut next_id, "__jit_res", TyKind::Int64);
            main.blocks = vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(
                    res_local,
                    MirRValue::Call {
                        func: "driver".to_string(),
                        args: vec![
                            MirOperand::ConstInt(name_ptr),
                            MirOperand::ConstInt(sink_list),
                        ],
                        ret_ty: TyKind::Int64,
                    },
                )],
                terminator: Some(MirTerminator::ReturnVoid),
            }];
            crate::mir::opt::verify_module(&mir).expect("JIT harness MIR should verify");

            // Honor T1 `Move`/`MoveUnique` ABI when replacing `main.blocks` post-optimization.
            if let Some(abi) = report.call_abis.get("driver") {
                for (idx, (tag, ptr)) in [
                    (crate::runtime::TAG_STRING, name_ptr),
                    (crate::runtime::TAG_LIST, sink_list),
                ]
                .into_iter()
                .enumerate()
                {
                    if matches!(
                        abi.param_ownership.get(idx),
                        Some(
                            crate::mir::low::ParamOwnership::Move
                                | crate::mir::low::ParamOwnership::MoveUnique
                        )
                    ) {
                        crate::runtime::talqor_arc_retain(tag, ptr);
                    }
                }
            }

            let mut jit = crate::codegen::JitCompiler::new().expect("JIT init");
            jit.compile_and_run(&mir).expect("JIT execution failed");

            let raw_name = unsafe { &*(name_ptr as *const crate::runtime::TalqorString) };
            assert_eq!(raw_name.value, "Mandelbrot");
            assert_eq!(
                raw_name.ref_count, 1,
                "caller string argument ref_count must stay 1 (inlining={enable_inlining})"
            );

            assert_eq!(crate::runtime::talqor_list_len(sink_list), 5);
            let raw_sink = unsafe { &*(sink_list as *const crate::runtime::TalqorList) };
            let raw_sink_data = crate::runtime::talqor_list_data_slice(raw_sink);

            let s1 = unsafe { &*(raw_sink_data[0] as *const crate::runtime::TalqorString) };
            assert_eq!(s1.value, "PASS Mandelbrot = 191");
            assert_eq!(
                s1.ref_count, 1,
                "flat StringBuilderFinish return must have ref_count == 1"
            );

            let s2 = unsafe { &*(raw_sink_data[1] as *const crate::runtime::TalqorString) };
            assert_eq!(s2.value, "Mandelbrot:0;Mandelbrot:1;Mandelbrot:2;");
            assert_eq!(
                s2.ref_count, 1,
                "loop-carried initially-empty StringBuilderFinish return must have ref_count == 1"
            );

            let s3 = unsafe { &*(raw_sink_data[2] as *const crate::runtime::TalqorString) };
            assert_eq!(s3.value, "HEAD|Mandelbrot0|Mandelbrot1|");
            assert_eq!(
                s3.ref_count, 1,
                "loop-carried seeded StringBuilderFinish return must have ref_count == 1"
            );

            let s4 = unsafe { &*(raw_sink_data[3] as *const crate::runtime::TalqorString) };
            assert_eq!(s4.value, "");
            assert_eq!(
                s4.ref_count, 1,
                "0-trip loop-carried StringBuilderFinish return must have ref_count == 1"
            );

            let s5 = unsafe { &*(raw_sink_data[4] as *const crate::runtime::TalqorString) };
            assert_eq!(s5.value, "PASS Mandelbrot = 191");
            assert_eq!(
                s5.ref_count, 1,
                "let-bound StringBuilderFinish return must have ref_count == 1"
            );

            crate::runtime::talqor_arc_release(crate::runtime::TAG_LIST, sink_list);
            crate::runtime::talqor_arc_release(crate::runtime::TAG_STRING, name_ptr);
        }
    }

    #[test]
    fn jit_sequential_loop_appends_do_not_duplicate_earlier_pieces_at_o2() {
        let src = r#"
def func seq_two_len(iters: Number.int32) -> Number.int32 {
    let text = "";
    for i in range(iters) run {
        text = text + "talqor";
        text = text + ":";
    }
    return len(text);
}

def func seq_three_len(iters: Number.int32) -> Number.int32 {
    let text = "";
    for i in range(iters) run {
        text = text + "talqor";
        text = text + ":";
        text = text + "!";
    }
    return len(text);
}

def func seq_two_str(iters: Number.int32) -> Character.string {
    let text = "";
    for i in range(iters) run {
        text = text + "talqor";
        text = text + ":";
    }
    return text;
}

def func verify_all(sink: Dataset.list) -> Number.int32 {
    let a = seq_two_len(10);
    let b = seq_three_len(10);
    let s = seq_two_str(3);
    append(sink, a);
    append(sink, b);
    append(sink, len(s));
    return a + b;
}

print(verify_all([]));
"#;

        let mut mir = source_to_mir(src);
        let mut opts = crate::mir::opt::OptimizeOptions::new(OptLevel::O2);
        opts.enable_inlining = false;
        let report = crate::mir::opt::optimize_module(&mut mir, opts)
            .expect("O2 optimization should succeed");

        let sink_list = crate::runtime::talqor_list_new();
        let main = mir
            .functions
            .iter_mut()
            .find(|func| func.name == "__talqor_main")
            .expect("missing __talqor_main");
        let mut next_id = main.locals.len() as LocalId;
        let res_local = push_local(main, &mut next_id, "__jit_res", TyKind::Int64);
        main.blocks = vec![MirBlock {
            id: 0,
            stmts: vec![MirStmt::Assign(
                res_local,
                MirRValue::Call {
                    func: "verify_all".to_string(),
                    args: vec![MirOperand::ConstInt(sink_list)],
                    ret_ty: TyKind::Int64,
                },
            )],
            terminator: Some(MirTerminator::ReturnVoid),
        }];

        // Honor T1 `Move`/`MoveUnique` ABI when replacing `main.blocks` post-optimization.
        if let Some(abi) = report.call_abis.get("verify_all") {
            if matches!(
                abi.param_ownership.first(),
                Some(
                    crate::mir::low::ParamOwnership::Move
                        | crate::mir::low::ParamOwnership::MoveUnique
                )
            ) {
                crate::runtime::talqor_arc_retain(crate::runtime::TAG_LIST, sink_list);
            }
        }

        let mut jit = crate::codegen::JitCompiler::new().expect("JIT init");
        jit.compile_and_run(&mir).expect("JIT execution failed");

        assert_eq!(crate::runtime::talqor_list_len(sink_list), 3);
        assert_eq!(
            crate::runtime::talqor_list_get_data(sink_list, 0),
            70,
            "\"talqor\" (6) + \":\" (1) over 10 iterations must be 70, not 130"
        );
        assert_eq!(
            crate::runtime::talqor_list_get_data(sink_list, 1),
            80,
            "\"talqor\" (6) + \":\" (1) + \"!\" (1) over 10 iterations must be 80"
        );
        assert_eq!(
            crate::runtime::talqor_list_get_data(sink_list, 2),
            21,
            "materialized sequential loop append over 3 iterations must have length 21"
        );

        crate::runtime::talqor_arc_release(crate::runtime::TAG_LIST, sink_list);
    }
}
