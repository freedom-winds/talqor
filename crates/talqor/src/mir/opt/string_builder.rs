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
    append_sites: BTreeMap<(BlockId, usize), Vec<StringPiece>>,
    accumulator: LocalId,
    builder: LocalId,
    scalar_len: Option<LocalId>,
    length_only: bool,
    remove_locals: BTreeSet<LocalId>,
    len_sites: BTreeSet<(BlockId, usize)>,
    clear_sites: BTreeMap<(BlockId, usize), LocalId>,
    release_sites: BTreeSet<(BlockId, usize)>,
    initial_release: Option<MirStmt>,
    initially_empty: bool,
    capacity: i64,
}

fn lower_function_string_builders(func: &mut MirFunction) -> bool {
    let mut changed = false;
    let use_counts = local_use_counts(func);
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
        let intermediate_concats = intermediate_concat_statements(&original);
        let mut defs = BTreeMap::<LocalId, MirRValue>::new();
        let mut rewritten = Vec::with_capacity(original.len());

        for (stmt_idx, stmt) in original.into_iter().enumerate() {
            let mut lowered = false;
            if let MirStmt::Assign(dst, MirRValue::StrConcat(left, right)) = &stmt {
                if !intermediate_concats.contains(&stmt_idx)
                    && local_ty(func, *dst) == Some(TyKind::String)
                {
                    let mut pieces = Vec::new();
                    flatten_operand(left, &defs, &mut pieces, 0);
                    flatten_operand(right, &defs, &mut pieces, 0);
                    let lower_chain = should_lower(func, &pieces);
                    let pieces = canonicalize_pieces(pieces);

                    if lower_chain {
                        let mut removable = BTreeSet::new();
                        collect_removable_string_defs(left, &defs, &mut removable);
                        collect_removable_string_defs(right, &defs, &mut removable);
                        // MIR locals are not yet in SSA form: the concat result may
                        // overwrite one of its inputs. A local-wide use count then
                        // combines uses of the old and new versions. Keep that old
                        // definition until MidMIR gives us versioned def-use chains.
                        removable.remove(dst);
                        if !removable
                            .iter()
                            .all(|local| use_counts.get(local).copied().unwrap_or(0) == 1)
                        {
                            note_definition(&stmt, &mut defs);
                            rewritten.push(stmt);
                            continue;
                        }
                        rewritten.retain(|existing| {
                            let MirStmt::Assign(existing_dst, _) = existing;
                            !removable.contains(existing_dst)
                        });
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
    defs: &BTreeMap<LocalId, MirRValue>,
    removable: &mut BTreeSet<LocalId>,
) {
    let MirOperand::Local(local) = operand else {
        return;
    };
    let Some(rvalue) = defs.get(local) else {
        return;
    };
    match rvalue {
        MirRValue::Use(source) => {
            removable.insert(*local);
            collect_removable_string_defs(source, defs, removable);
        }
        MirRValue::StringLit(_) | MirRValue::StrFromInt(_) | MirRValue::StrFromFloat(_) => {
            removable.insert(*local);
        }
        MirRValue::RuntimeCall { func, .. } if func == "talqor_str_from_bool" => {
            removable.insert(*local);
        }
        MirRValue::StrConcat(left, right) => {
            removable.insert(*local);
            collect_removable_string_defs(left, defs, removable);
            collect_removable_string_defs(right, defs, removable);
        }
        _ => {}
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
    defs: &BTreeMap<LocalId, MirRValue>,
    pieces: &mut Vec<StringPiece>,
    depth: usize,
) {
    flatten_operand_preserving(operand, defs, pieces, depth, None);
}

/// Expand a transient string expression into append pieces, optionally
/// treating one loop-carried local as an opaque leaf.  A block can contain
/// several `text = text + suffix` updates; after the first update has been
/// noted in `defs`, following that local back through the map would otherwise
/// create a synthetic self-cycle and hide the later append site.
fn flatten_operand_preserving(
    operand: &MirOperand,
    defs: &BTreeMap<LocalId, MirRValue>,
    pieces: &mut Vec<StringPiece>,
    depth: usize,
    preserved_local: Option<LocalId>,
) {
    if depth > 8 {
        pieces.push(StringPiece::StringValue(operand.clone()));
        return;
    }

    let MirOperand::Local(local) = operand else {
        pieces.push(StringPiece::StringValue(operand.clone()));
        return;
    };

    if preserved_local == Some(*local) {
        pieces.push(StringPiece::StringValue(operand.clone()));
        return;
    }

    match defs.get(local) {
        Some(MirRValue::Use(op)) => {
            flatten_operand_preserving(op, defs, pieces, depth + 1, preserved_local);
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
            flatten_operand_preserving(left, defs, pieces, depth + 1, preserved_local);
            flatten_operand_preserving(right, defs, pieces, depth + 1, preserved_local);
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
        if rewrite.length_only {
            rewrite.scalar_len = Some(push_local(func, next_local, "_text_len", TyKind::Int64));
        } else {
            rewrite.builder = push_local(func, next_local, "_text_sink", TyKind::String);
        }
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
        let pieces = canonicalize_pieces(pieces);
        if !is_loop_carried_accumulator(*accumulator, &pieces) {
            note_definition(stmt, &mut defs);
            continue;
        }
        let primary_pieces = pieces[1..].to_vec();
        if primary_pieces.is_empty()
            || !primary_pieces
                .iter()
                .all(|piece| loop_piece_is_supported(func, piece))
        {
            note_definition(stmt, &mut defs);
            continue;
        }

        let mut remove_locals = BTreeSet::new();
        collect_def_tree(*src, &defs, &mut remove_locals);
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
        );

        let Some((len_sites, clear_sites, release_sites, initial_release)) =
            analyze_accumulator_loop_uses(
                func,
                loop_info,
                *accumulator,
                block_id,
                stmt_idx,
                &remove_locals,
                &append_sites,
            )
        else {
            note_definition(stmt, &mut defs);
            continue;
        };

        let initially_empty = local_is_empty_string_in_block(func, preheader, *accumulator);
        if !initially_empty
            && (!release_sites.is_empty()
                && (release_sites.len() != 1
                    || !release_sites.contains(&(block_id, stmt_idx.saturating_sub(1)))))
        {
            note_definition(stmt, &mut defs);
            continue;
        }
        let mut capacity = estimate_loop_capacity(func, loop_info, inductions, &primary_pieces);
        if !clear_sites.is_empty() {
            let per_iter = append_sites
                .values()
                .map(|pieces| estimated_capacity(pieces))
                .sum::<i64>()
                .max(1);
            capacity = reset_capacity_hint(func, &len_sites, per_iter)
                .unwrap_or_else(|| per_iter.saturating_mul(64).saturating_add(16))
                .max(16);
        }
        let length_only = initially_empty
            && append_sites
                .values()
                .flatten()
                .all(|piece| matches!(piece, StringPiece::Literal(_)))
            && loop_info.exit_blocks.iter().all(|exit_block| {
                sink_only_exit_len_sites(func, *exit_block, *accumulator).is_some()
            });
        return Some(LoopCarriedRewrite {
            preheader,
            exit_blocks: loop_info.exit_blocks.clone(),
            append_sites,
            accumulator: *accumulator,
            builder: 0,
            scalar_len: None,
            length_only,
            remove_locals,
            len_sites,
            clear_sites,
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
) {
    for block_id in &loop_info.body {
        let mut defs = BTreeMap::<LocalId, MirRValue>::new();
        for (stmt_idx, stmt) in func.blocks[*block_id as usize].stmts.iter().enumerate() {
            let MirStmt::Assign(dst, rvalue) = stmt;
            let site = (*block_id, stmt_idx);
            if site != primary_site {
                if let MirRValue::Use(MirOperand::Local(src)) = rvalue {
                    if local_ty(func, *dst) == Some(TyKind::String) && *dst == accumulator {
                        let mut pieces = Vec::new();
                        flatten_operand_preserving(
                            &MirOperand::Local(*src),
                            &defs,
                            &mut pieces,
                            0,
                            Some(accumulator),
                        );
                        let pieces = canonicalize_pieces(pieces);
                        if is_loop_carried_accumulator(accumulator, &pieces) {
                            let append_pieces = pieces[1..].to_vec();
                            if !append_pieces.is_empty()
                                && append_pieces
                                    .iter()
                                    .all(|piece| loop_piece_is_supported(func, piece))
                            {
                                let mut removable = BTreeSet::new();
                                collect_def_tree(*src, &defs, &mut removable);
                                removable.remove(&accumulator);
                                append_sites.insert(site, append_pieces);
                                remove_locals.extend(removable);
                            }
                        }
                    }
                }
            }
            note_definition(stmt, &mut defs);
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
    let defs = func.blocks[block_id as usize]
        .stmts
        .iter()
        .filter_map(|stmt| {
            let MirStmt::Assign(dst, value) = stmt;
            Some((*dst, value))
        })
        .collect::<BTreeMap<_, _>>();
    let mut current = local;
    for _ in 0..8 {
        match defs.get(&current) {
            Some(MirRValue::StringLit(text)) => return text.is_empty(),
            Some(MirRValue::Use(MirOperand::Local(next))) => current = *next,
            _ => return false,
        }
    }
    false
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
        MirRValue::Use(operand) => {
            collect_def_operand(operand, defs, remove_locals);
        }
        // These nodes materialize a string from a scalar. Remove the string
        // node, but keep the scalar producer: the direct builder append still
        // consumes that value after lowering.
        MirRValue::StrFromInt(_) | MirRValue::StrFromFloat(_) => {}
        MirRValue::RuntimeCall { func, args, .. }
            if func == "talqor_str_from_bool" && args.len() == 1 => {}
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

fn analyze_accumulator_loop_uses(
    func: &MirFunction,
    loop_info: &LoopInfo,
    accumulator: LocalId,
    rewrite_block: BlockId,
    rewrite_stmt_idx: usize,
    remove_locals: &BTreeSet<LocalId>,
    append_sites: &BTreeMap<(BlockId, usize), Vec<StringPiece>>,
) -> Option<(
    BTreeSet<(BlockId, usize)>,
    BTreeMap<(BlockId, usize), LocalId>,
    BTreeSet<(BlockId, usize)>,
    Option<MirStmt>,
)> {
    let uses = local_use_counts(func);
    let mut len_sites = BTreeSet::new();
    let mut clear_sites = BTreeMap::new();
    let mut release_sites = BTreeSet::new();
    let mut initial_release = None;
    for block_id in &loop_info.body {
        let mut defs = BTreeMap::<LocalId, MirRValue>::new();
        for (stmt_idx, stmt) in func.blocks[*block_id as usize].stmts.iter().enumerate() {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if *dst == accumulator {
                if (*block_id == rewrite_block && stmt_idx == rewrite_stmt_idx)
                    || append_sites.contains_key(&(*block_id, stmt_idx))
                {
                    note_definition(stmt, &mut defs);
                    continue;
                }
                let MirRValue::Use(MirOperand::Local(empty_local)) = rvalue else {
                    return None;
                };
                if !matches!(defs.get(empty_local), Some(MirRValue::StringLit(text)) if text.is_empty())
                    || uses.get(empty_local).copied().unwrap_or(0) != 1
                {
                    return None;
                }
                clear_sites.insert((*block_id, stmt_idx), *empty_local);
                note_definition(stmt, &mut defs);
                continue;
            }
            if tagged_string_len_local(rvalue)
                .is_some_and(|local| local == accumulator || remove_locals.contains(&local))
            {
                len_sites.insert((*block_id, stmt_idx));
                note_definition(stmt, &mut defs);
                continue;
            }
            if let Some(released) = tagged_arc_release_local(rvalue) {
                if released == accumulator || remove_locals.contains(&released) {
                    release_sites.insert((*block_id, stmt_idx));
                    if released == accumulator {
                        initial_release.get_or_insert_with(|| stmt.clone());
                    }
                    note_definition(stmt, &mut defs);
                    continue;
                }
            }
            if (rvalue_uses_local(rvalue, accumulator)
                || remove_locals
                    .iter()
                    .any(|local| rvalue_uses_local(rvalue, *local)))
                && !remove_locals.contains(dst)
            {
                return None;
            }
            note_definition(stmt, &mut defs);
        }
        if func.blocks[*block_id as usize]
            .terminator
            .as_ref()
            .is_some_and(|term| terminator_uses_local(term, accumulator))
        {
            return None;
        }
    }
    Some((len_sites, clear_sites, release_sites, initial_release))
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

fn apply_loop_carried_rewrite(func: &mut MirFunction, rewrite: LoopCarriedRewrite) {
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
        if let Some(release) = rewrite.initial_release.clone() {
            func.blocks[rewrite.preheader as usize].stmts.push(release);
        }
    }

    let touched_blocks = rewrite
        .append_sites
        .keys()
        .map(|(block, _)| *block)
        .chain(rewrite.len_sites.iter().map(|(block, _)| *block))
        .chain(rewrite.clear_sites.keys().map(|(block, _)| *block))
        .chain(rewrite.release_sites.iter().map(|(block, _)| *block))
        .collect::<BTreeSet<_>>();
    for block_id in touched_blocks {
        let original = std::mem::take(&mut func.blocks[block_id as usize].stmts);
        let clear_temporaries = rewrite
            .clear_sites
            .iter()
            .filter_map(|((site_block, _), local)| (*site_block == block_id).then_some(*local))
            .collect::<BTreeSet<_>>();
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
            if rewrite.release_sites.contains(&(block_id, idx)) {
                continue;
            }
            let MirStmt::Assign(dst, _) = &stmt;
            if rewrite.remove_locals.contains(dst) || clear_temporaries.contains(dst) {
                continue;
            }
            replacement.push(stmt);
        }
        func.blocks[block_id as usize].stmts = replacement;
    }

    for exit_block in rewrite.exit_blocks {
        if let Some(len_sites) = sink_only_exit_len_sites(func, exit_block, rewrite.accumulator) {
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
        } else if rewrite.scalar_len.is_none() {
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
        super::analysis::InductionUpdateOp::Add => raw_step,
        super::analysis::InductionUpdateOp::Sub => raw_step.checked_neg()?,
    };
    if step == 0 {
        return None;
    }
    if ascending != (step > 0) {
        return None;
    }
    let distance = if ascending {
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
