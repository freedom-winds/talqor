use std::collections::{BTreeMap, BTreeSet};

use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::{
    BlockId, LocalId, MirFunction, MirLocal, MirModule, MirOperand, MirRValue, MirStmt,
    MirTerminator,
};
use crate::runtime;

use super::analysis::{analyze_control_flow, DominatorTree};
use super::intrinsic::MirRuntimeIntrinsic;
use super::pass::{MirPass, OptLevel, PassContext, PassResult};

#[derive(Debug, Default)]
pub struct TextLenSpecializationPass;

impl MirPass for TextLenSpecializationPass {
    fn name(&self) -> &'static str {
        "text_len_specialization"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_string_builder {
            return PassResult::unchanged();
        }

        let mut changed = false;
        for func in &mut module.functions {
            changed |= specialize_function_text_len(func);
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

#[derive(Debug, Clone)]
pub(super) enum LenPiece {
    Const(i64),
    Int(MirOperand),
}

#[derive(Debug, Clone)]
enum ChainPiece {
    Const(i64),
    Int {
        append_key: StmtKey,
        operand: MirOperand,
    },
}

#[derive(Debug, Clone)]
struct BuilderChain {
    stmt_keys: Vec<StmtKey>,
    pieces: Vec<ChainPiece>,
    builder_append_counts: BTreeMap<LocalId, usize>,
    finish_dependencies: BTreeSet<LocalId>,
}

#[derive(Debug, Clone)]
struct FinishChain {
    finish_key: StmtKey,
    chain: BuilderChain,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct StmtKey {
    block_idx: usize,
    stmt_idx: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum UseKind {
    RuntimeArg { func: String, arg_idx: usize },
    BuilderAppend,
    BuilderFinish,
    Other,
}

#[derive(Debug, Clone)]
struct UseSite {
    key: Option<StmtKey>,
    kind: UseKind,
}

#[derive(Debug, Clone)]
struct LenRewrite {
    pieces: Vec<ChainPiece>,
}

fn specialize_function_text_len(func: &mut MirFunction) -> bool {
    let uses = collect_uses(func);
    let def_counts = collect_def_counts(func);
    let cfg = analyze_control_flow(func);
    let dom = DominatorTree::compute(func, &cfg);
    let reachable: BTreeSet<BlockId> = dom.preorder.iter().copied().collect();
    let finishes = collect_finish_chains(func, &dom, &reachable, &def_counts);
    if finishes.is_empty() {
        return false;
    }

    let mut placeholders = BTreeSet::<StmtKey>::new();
    let mut len_rewrites = BTreeMap::<StmtKey, LenRewrite>::new();

    for (finish_local, finish) in finishes {
        if !is_unique_non_param_def(func, &def_counts, finish_local) {
            continue;
        }
        let Some((len_key, alias_keys)) = sole_string_len_use(
            func,
            &dom,
            &reachable,
            &def_counts,
            &uses,
            finish_local,
            finish.finish_key,
        ) else {
            continue;
        };
        let mut dependency_uses_ok = true;
        for (builder, append_count) in &finish.chain.builder_append_counts {
            let expected_defs_and_uses = append_count.saturating_add(1);
            let builder_uses = uses.get(builder).map_or(0, Vec::len);
            let builder_defs = def_counts.get(builder).copied().unwrap_or(0);
            if (*builder as usize) < func.sig.params.len()
                || builder_uses != expected_defs_and_uses
                || builder_defs != expected_defs_and_uses
            {
                dependency_uses_ok = false;
                break;
            }
        }
        let mut dep_release_keys = Vec::new();
        if dependency_uses_ok {
            for dependency in &finish.chain.finish_dependencies {
                if !is_unique_non_param_def(func, &def_counts, *dependency) {
                    dependency_uses_ok = false;
                    break;
                }
                let Some(dep_sites) = uses.get(dependency) else {
                    dependency_uses_ok = false;
                    break;
                };
                let Some((rel_keys, non_rel)) =
                    partition_arc_release_sites(func, &uses, dep_sites, *dependency)
                else {
                    dependency_uses_ok = false;
                    break;
                };
                if non_rel.len() != 1 {
                    dependency_uses_ok = false;
                    break;
                }
                dep_release_keys.extend(rel_keys);
            }
        }
        if !dependency_uses_ok {
            continue;
        }

        placeholders.extend(finish.chain.stmt_keys.iter().copied());
        placeholders.extend(alias_keys);
        placeholders.extend(dep_release_keys);
        len_rewrites.insert(
            len_key,
            LenRewrite {
                pieces: finish.chain.pieces,
            },
        );
    }

    if placeholders.is_empty() || len_rewrites.is_empty() {
        return false;
    }

    apply_rewrites(func, placeholders, len_rewrites)
}

fn collect_def_counts(func: &MirFunction) -> BTreeMap<LocalId, usize> {
    let mut counts = BTreeMap::new();
    for block in &func.blocks {
        for MirStmt::Assign(dst, rvalue) in &block.stmts {
            if func.moved_locals.contains(dst)
                && matches!(rvalue, MirRValue::Use(MirOperand::ConstInt(0)))
            {
                continue;
            }
            *counts.entry(*dst).or_insert(0) += 1;
        }
    }
    counts
}

fn is_unique_non_param_def(
    func: &MirFunction,
    def_counts: &BTreeMap<LocalId, usize>,
    local: LocalId,
) -> bool {
    (local as usize) >= func.sig.params.len() && def_counts.get(&local).copied().unwrap_or(0) == 1
}

fn strictly_dominates(
    dom: &DominatorTree,
    reachable: &BTreeSet<BlockId>,
    def_key: StmtKey,
    use_key: StmtKey,
) -> bool {
    let def_block = def_key.block_idx as BlockId;
    let use_block = use_key.block_idx as BlockId;
    if !reachable.contains(&def_block) || !reachable.contains(&use_block) {
        return false;
    }
    if def_key.block_idx == use_key.block_idx {
        def_key.stmt_idx < use_key.stmt_idx
    } else {
        dom.dominates(def_block, use_block)
    }
}

fn collect_finish_chains(
    func: &MirFunction,
    dom: &DominatorTree,
    reachable: &BTreeSet<BlockId>,
    def_counts: &BTreeMap<LocalId, usize>,
) -> BTreeMap<LocalId, FinishChain> {
    let mut finishes = BTreeMap::<LocalId, FinishChain>::new();
    for &block_id in &dom.preorder {
        let block_idx = block_id as usize;
        let Some(block) = func.blocks.get(block_idx) else {
            continue;
        };
        let mut chains = BTreeMap::<LocalId, BuilderChain>::new();
        for (stmt_idx, MirStmt::Assign(dst, rvalue)) in block.stmts.iter().enumerate() {
            let key = StmtKey {
                block_idx,
                stmt_idx,
            };
            if is_builder_new(rvalue) {
                if (*dst as usize) >= func.sig.params.len() {
                    chains.insert(
                        *dst,
                        BuilderChain {
                            stmt_keys: vec![key],
                            pieces: Vec::new(),
                            builder_append_counts: BTreeMap::from([(*dst, 0)]),
                            finish_dependencies: BTreeSet::new(),
                        },
                    );
                } else {
                    chains.remove(dst);
                }
                continue;
            }

            if let Some((builder, piece)) = builder_append_piece(func, rvalue, key) {
                if *dst == builder {
                    if let Some(chain) = chains.get_mut(&builder) {
                        chain.stmt_keys.push(key);
                        chain.pieces.push(piece);
                        *chain.builder_append_counts.entry(builder).or_insert(0) += 1;
                        continue;
                    }
                }
                chains.remove(dst);
                continue;
            }

            if let Some((builder, value)) = builder_append_value(rvalue) {
                if *dst == builder && is_unique_non_param_def(func, def_counts, value) {
                    if let (Some(chain), Some(dependency)) =
                        (chains.get_mut(&builder), finishes.get(&value))
                    {
                        if strictly_dominates(dom, reachable, dependency.finish_key, key) {
                            chain
                                .stmt_keys
                                .extend(dependency.chain.stmt_keys.iter().copied());
                            chain.stmt_keys.push(key);
                            chain.pieces.extend(dependency.chain.pieces.iter().cloned());
                            for (dep_builder, append_count) in
                                &dependency.chain.builder_append_counts
                            {
                                chain
                                    .builder_append_counts
                                    .entry(*dep_builder)
                                    .and_modify(|count| *count += append_count)
                                    .or_insert(*append_count);
                            }
                            chain
                                .finish_dependencies
                                .extend(dependency.chain.finish_dependencies.iter().copied());
                            chain.finish_dependencies.insert(value);
                            *chain.builder_append_counts.entry(builder).or_insert(0) += 1;
                            continue;
                        }
                    }
                }
                chains.remove(dst);
                continue;
            }

            if let Some(builder) = builder_finish_source(rvalue) {
                if is_unique_non_param_def(func, def_counts, *dst) {
                    if let Some(mut chain) = chains.get(&builder).cloned() {
                        chain.stmt_keys.push(key);
                        finishes.insert(
                            *dst,
                            FinishChain {
                                finish_key: key,
                                chain,
                            },
                        );
                    }
                }
                continue;
            }

            chains.remove(dst);
        }
    }
    finishes
}

fn is_builder_new(rvalue: &MirRValue) -> bool {
    matches!(
        rvalue,
        MirRValue::RuntimeCall { func, .. }
            if func == MirRuntimeIntrinsic::StringBuilderNew.runtime_name()
    )
}

fn builder_append_piece(
    func: &MirFunction,
    rvalue: &MirRValue,
    append_key: StmtKey,
) -> Option<(LocalId, ChainPiece)> {
    match rvalue {
        MirRValue::StringBuilderAppendLiteral { builder, text } => {
            let MirOperand::Local(builder) = builder else {
                return None;
            };
            Some((*builder, ChainPiece::Const(text.len() as i64)))
        }
        MirRValue::RuntimeCall {
            func: callee, args, ..
        } if callee == MirRuntimeIntrinsic::StringBuilderAppendInt.runtime_name() => {
            let [MirOperand::Local(builder), value] = args.as_slice() else {
                return None;
            };
            let is_int64 = match value {
                MirOperand::ConstInt(_) => true,
                MirOperand::Local(src_local) => func
                    .locals
                    .get(*src_local as usize)
                    .is_some_and(|l| l.ty == TyKind::Int64),
                MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => false,
            };
            if !is_int64 {
                return None;
            }
            Some((
                *builder,
                ChainPiece::Int {
                    append_key,
                    operand: value.clone(),
                },
            ))
        }
        _ => None,
    }
}

fn builder_append_value(rvalue: &MirRValue) -> Option<(LocalId, LocalId)> {
    match rvalue {
        MirRValue::RuntimeCall { func, args, .. }
            if func == MirRuntimeIntrinsic::StringBuilderAppendValue.runtime_name() =>
        {
            let [MirOperand::Local(builder), MirOperand::Local(value)] = args.as_slice() else {
                return None;
            };
            Some((*builder, *value))
        }
        _ => None,
    }
}

fn builder_finish_source(rvalue: &MirRValue) -> Option<LocalId> {
    match rvalue {
        MirRValue::RuntimeCall { func, args, .. }
            if func == MirRuntimeIntrinsic::StringBuilderFinish.runtime_name() =>
        {
            let [MirOperand::Local(builder)] = args.as_slice() else {
                return None;
            };
            Some(*builder)
        }
        _ => None,
    }
}

fn collect_uses(func: &MirFunction) -> BTreeMap<LocalId, Vec<UseSite>> {
    let mut uses = BTreeMap::<LocalId, Vec<UseSite>>::new();
    for (block_idx, block) in func.blocks.iter().enumerate() {
        for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
            let key = Some(StmtKey {
                block_idx,
                stmt_idx,
            });
            let MirStmt::Assign(_, rvalue) = stmt;
            collect_rvalue_uses(rvalue, key, &mut uses);
        }
        if let Some(term) = block.terminator.as_ref() {
            collect_terminator_uses(term, &mut uses);
        }
    }
    uses
}

fn collect_rvalue_uses(
    rvalue: &MirRValue,
    key: Option<StmtKey>,
    uses: &mut BTreeMap<LocalId, Vec<UseSite>>,
) {
    match rvalue {
        MirRValue::Use(op)
        | MirRValue::PrintInt(op)
        | MirRValue::PrintFloat(op)
        | MirRValue::PrintBool(op)
        | MirRValue::PrintStr(op)
        | MirRValue::StrFromInt(op)
        | MirRValue::StrFromFloat(op) => collect_operand_use(op, key, UseKind::Other, uses),
        MirRValue::StringBuilderAppendLiteral { builder, .. } => {
            collect_operand_use(builder, key, UseKind::BuilderAppend, uses);
        }
        MirRValue::BinaryOp(_, left, right, _)
        | MirRValue::StrConcat(left, right)
        | MirRValue::PowInt(left, right)
        | MirRValue::PowFloat(left, right) => {
            collect_operand_use(left, key, UseKind::Other, uses);
            collect_operand_use(right, key, UseKind::Other, uses);
        }
        MirRValue::UnaryOp(_, operand, _) => {
            collect_operand_use(operand, key, UseKind::Other, uses);
        }
        MirRValue::Call { args, .. } => {
            for arg in args {
                collect_operand_use(arg, key, UseKind::Other, uses);
            }
        }
        MirRValue::ClosureCall { closure, args, .. } => {
            collect_operand_use(closure, key, UseKind::Other, uses);
            for arg in args {
                collect_operand_use(arg, key, UseKind::Other, uses);
            }
        }
        MirRValue::RuntimeCall { func, args, .. } => {
            let base_kind = if func == MirRuntimeIntrinsic::StringBuilderFinish.runtime_name() {
                UseKind::BuilderFinish
            } else {
                UseKind::RuntimeArg {
                    func: func.clone(),
                    arg_idx: usize::MAX,
                }
            };
            for (arg_idx, arg) in args.iter().enumerate() {
                let kind = match &base_kind {
                    UseKind::RuntimeArg { func, .. } => UseKind::RuntimeArg {
                        func: func.clone(),
                        arg_idx,
                    },
                    other => other.clone(),
                };
                collect_operand_use(arg, key, kind, uses);
            }
        }
        MirRValue::FuncAddr(_) | MirRValue::StringLit(_) | MirRValue::ImmortalStringLit(_) => {}
    }
}

fn collect_terminator_uses(term: &MirTerminator, uses: &mut BTreeMap<LocalId, Vec<UseSite>>) {
    match term {
        MirTerminator::Return(op) | MirTerminator::Branch { cond: op, .. } => {
            collect_operand_use(op, None, UseKind::Other, uses);
        }
        MirTerminator::ReturnVoid | MirTerminator::Goto(_) => {}
    }
}

fn collect_operand_use(
    operand: &MirOperand,
    key: Option<StmtKey>,
    kind: UseKind,
    uses: &mut BTreeMap<LocalId, Vec<UseSite>>,
) {
    if let MirOperand::Local(local) = operand {
        uses.entry(*local).or_default().push(UseSite { key, kind });
    }
}

fn sole_string_len_use(
    func: &MirFunction,
    dom: &DominatorTree,
    reachable: &BTreeSet<BlockId>,
    def_counts: &BTreeMap<LocalId, usize>,
    uses: &BTreeMap<LocalId, Vec<UseSite>>,
    local: LocalId,
    def_key: StmtKey,
) -> Option<(StmtKey, Vec<StmtKey>)> {
    let mut alias_keys = Vec::new();
    let len_key = sole_string_len_use_inner(
        func,
        dom,
        reachable,
        def_counts,
        uses,
        local,
        def_key,
        &mut BTreeSet::new(),
        &mut alias_keys,
    )?;
    Some((len_key, alias_keys))
}

fn partition_arc_release_sites<'a>(
    func: &MirFunction,
    uses: &BTreeMap<LocalId, Vec<UseSite>>,
    sites: &'a [UseSite],
    local: LocalId,
) -> Option<(Vec<StmtKey>, Vec<&'a UseSite>)> {
    let mut release_keys = Vec::new();
    let mut non_release_sites = Vec::new();
    for site in sites {
        let is_release_arg = matches!(
            &site.kind,
            UseKind::RuntimeArg {
                func: callee,
                arg_idx,
            } if callee == "talqor_arc_release" && *arg_idx == 1
        );
        if is_release_arg {
            let rel_key = site.key?;
            let MirStmt::Assign(
                rel_dst,
                MirRValue::RuntimeCall {
                    func: callee, args, ..
                },
            ) = stmt_at(func, rel_key)?
            else {
                return None;
            };
            if callee != "talqor_arc_release"
                || uses.contains_key(rel_dst)
                || !matches!(
                    args.as_slice(),
                    [tag_op, MirOperand::Local(l)]
                        if *l == local && !matches!(tag_op, MirOperand::Local(tl) if *tl == local)
                )
            {
                return None;
            }
            release_keys.push(rel_key);
        } else {
            non_release_sites.push(site);
        }
    }
    Some((release_keys, non_release_sites))
}

fn sole_string_len_use_inner(
    func: &MirFunction,
    dom: &DominatorTree,
    reachable: &BTreeSet<BlockId>,
    def_counts: &BTreeMap<LocalId, usize>,
    uses: &BTreeMap<LocalId, Vec<UseSite>>,
    local: LocalId,
    current_def_key: StmtKey,
    seen: &mut BTreeSet<LocalId>,
    alias_keys: &mut Vec<StmtKey>,
) -> Option<StmtKey> {
    if !seen.insert(local) || !is_unique_non_param_def(func, def_counts, local) {
        return None;
    }
    let sites = uses.get(&local)?;
    let (release_keys, non_release_sites) =
        partition_arc_release_sites(func, uses, sites, local)?;
    let [site] = non_release_sites.as_slice() else {
        return None;
    };
    let key = site.key?;
    if !strictly_dominates(dom, reachable, current_def_key, key) {
        return None;
    }
    alias_keys.extend(release_keys);
    match &site.kind {
        UseKind::RuntimeArg {
            func: callee,
            arg_idx,
        } if callee == "talqor_len" && *arg_idx == 1 => {
            let MirStmt::Assign(dst, rvalue) = stmt_at(func, key)?;
            (func
                .locals
                .get(*dst as usize)
                .is_some_and(|l| l.ty == TyKind::Int64)
                && is_string_len_call(rvalue))
            .then_some(key)
        }
        UseKind::Other => {
            let MirStmt::Assign(alias, MirRValue::Use(MirOperand::Local(source))) =
                stmt_at(func, key)?
            else {
                return None;
            };
            (*source == local && is_unique_non_param_def(func, def_counts, *alias)).then_some(())?;
            alias_keys.push(key);
            sole_string_len_use_inner(
                func,
                dom,
                reachable,
                def_counts,
                uses,
                *alias,
                key,
                seen,
                alias_keys,
            )
        }
        _ => None,
    }
}

fn is_string_len_call(rvalue: &MirRValue) -> bool {
    matches!(
        rvalue,
        MirRValue::RuntimeCall { func, args, .. }
            if func == "talqor_len"
                && matches!(args.as_slice(), [MirOperand::ConstInt(tag), MirOperand::Local(_)] if *tag == runtime::TAG_STRING)
    )
}

fn stmt_at(func: &MirFunction, key: StmtKey) -> Option<&MirStmt> {
    func.blocks.get(key.block_idx)?.stmts.get(key.stmt_idx)
}

fn apply_rewrites(
    func: &mut MirFunction,
    placeholders: BTreeSet<StmtKey>,
    len_rewrites: BTreeMap<StmtKey, LenRewrite>,
) -> bool {
    let mut next_local = func.locals.len() as LocalId;
    let mut extra_locals = Vec::new();
    let mut snapshots = BTreeMap::<StmtKey, Vec<(LocalId, LocalId)>>::new();
    let mut resolved_len_rewrites = BTreeMap::<StmtKey, Vec<LenPiece>>::new();

    for (len_key, rewrite) in len_rewrites {
        let mut resolved = Vec::with_capacity(rewrite.pieces.len());
        for piece in rewrite.pieces {
            match piece {
                ChainPiece::Const(value) => resolved.push(LenPiece::Const(value)),
                ChainPiece::Int {
                    append_key,
                    operand: MirOperand::Local(src_local),
                } => {
                    let snap =
                        push_local(&mut extra_locals, &mut next_local, "_text_len_snap", TyKind::Int64);
                    snapshots
                        .entry(append_key)
                        .or_default()
                        .push((snap, src_local));
                    resolved.push(LenPiece::Int(MirOperand::Local(snap)));
                }
                ChainPiece::Int { operand, .. } => {
                    resolved.push(LenPiece::Int(operand));
                }
            }
        }
        resolved_len_rewrites.insert(len_key, resolved);
    }

    let mut changed = false;

    for (block_idx, block) in func.blocks.iter_mut().enumerate() {
        let original = std::mem::take(&mut block.stmts);
        let mut rewritten = Vec::with_capacity(original.len());
        for (stmt_idx, stmt) in original.into_iter().enumerate() {
            let key = StmtKey {
                block_idx,
                stmt_idx,
            };
            if let Some(snaps) = snapshots.get(&key) {
                for &(snap_dst, src_local) in snaps {
                    rewritten.push(MirStmt::Assign(
                        snap_dst,
                        MirRValue::Use(MirOperand::Local(src_local)),
                    ));
                }
            }
            if placeholders.contains(&key) {
                changed = true;
                continue;
            }
            if let Some(pieces) = resolved_len_rewrites.get(&key) {
                let MirStmt::Assign(dst, _) = stmt;
                rewritten.extend(length_statements(
                    dst,
                    pieces,
                    &mut next_local,
                    &mut extra_locals,
                ));
                changed = true;
                continue;
            }
            rewritten.push(stmt);
        }
        block.stmts = rewritten;
    }

    func.locals.extend(extra_locals);
    changed
}

pub(super) fn length_statements(
    dst: LocalId,
    pieces: &[LenPiece],
    next_local: &mut LocalId,
    extra_locals: &mut Vec<MirLocal>,
) -> Vec<MirStmt> {
    let const_len = pieces
        .iter()
        .filter_map(|piece| match piece {
            LenPiece::Const(value) => Some(*value),
            LenPiece::Int(_) => None,
        })
        .fold(0i64, i64::wrapping_add);
    let mut stmts = Vec::new();
    let mut current = MirOperand::ConstInt(const_len);

    for piece in pieces {
        let LenPiece::Int(value) = piece else {
            continue;
        };
        let digits = push_local(extra_locals, next_local, "_text_len_digits", TyKind::Int64);
        stmts.push(MirStmt::Assign(
            digits,
            MirRValue::RuntimeCall {
                func: "talqor_int_decimal_len".to_string(),
                args: vec![value.clone()],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));
        let sum = push_local(extra_locals, next_local, "_text_len_sum", TyKind::Int64);
        stmts.push(MirStmt::Assign(
            sum,
            MirRValue::BinaryOp(
                BinaryOp::Add,
                current,
                MirOperand::Local(digits),
                TyKind::Int64,
            ),
        ));
        current = MirOperand::Local(sum);
    }

    stmts.push(MirStmt::Assign(dst, MirRValue::Use(current)));
    stmts
}

fn push_local(
    extra_locals: &mut Vec<MirLocal>,
    next_local: &mut LocalId,
    prefix: &str,
    ty: TyKind,
) -> LocalId {
    let id = *next_local;
    *next_local = (*next_local).saturating_add(1);
    extra_locals.push(MirLocal {
        id,
        name: format!("{}_{}", prefix, id),
        ty,
    });
    id
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::ModuleResolutionContext;
    use crate::mir::opt::{DeadAssignElimPass, PassContext};
    use crate::mir::{MirBlock, MirBuilder, MirFuncSig};

    use super::*;

    fn source_to_mir(src: &str) -> MirModule {
        let (program, diag) = crate::parser::parse(src);
        assert!(
            !diag.has_errors(),
            "parse errors: {}",
            diag.format(src, "<test>")
        );
        let hir = crate::hir::HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None),
        )
        .lower(&program)
        .unwrap_or_else(|d| panic!("HIR errors: {}", d.format(src, "<test>")));
        MirBuilder::lower_module(&hir)
    }

    fn module_with_builder_len() -> MirModule {
        MirModule {
            functions: vec![MirFunction {
                name: "__talqor_main".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "id".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 1,
                        name: "builder".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 2,
                        name: "text".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 3,
                        name: "len".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(0, MirRValue::Use(MirOperand::ConstInt(42))),
                        MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: MirRuntimeIntrinsic::StringBuilderNew
                                    .runtime_name()
                                    .to_string(),
                                args: vec![MirOperand::ConstInt(32)],
                                arg_types: MirRuntimeIntrinsic::StringBuilderNew.arg_types(),
                                ret_ty: MirRuntimeIntrinsic::StringBuilderNew.ret_ty(),
                            },
                        ),
                        MirStmt::Assign(
                            1,
                            MirRValue::StringBuilderAppendLiteral {
                                builder: MirOperand::Local(1),
                                text: "{\"id\":".to_string(),
                            },
                        ),
                        MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: MirRuntimeIntrinsic::StringBuilderAppendInt
                                    .runtime_name()
                                    .to_string(),
                                args: vec![MirOperand::Local(1), MirOperand::Local(0)],
                                arg_types: MirRuntimeIntrinsic::StringBuilderAppendInt.arg_types(),
                                ret_ty: MirRuntimeIntrinsic::StringBuilderAppendInt.ret_ty(),
                            },
                        ),
                        MirStmt::Assign(
                            1,
                            MirRValue::StringBuilderAppendLiteral {
                                builder: MirOperand::Local(1),
                                text: ",\"ok\":true}".to_string(),
                            },
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: MirRuntimeIntrinsic::StringBuilderFinish
                                    .runtime_name()
                                    .to_string(),
                                args: vec![MirOperand::Local(1)],
                                arg_types: MirRuntimeIntrinsic::StringBuilderFinish.arg_types(),
                                ret_ty: MirRuntimeIntrinsic::StringBuilderFinish.ret_ty(),
                            },
                        ),
                        MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_len".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_STRING),
                                    MirOperand::Local(2),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::String],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(3))),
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
    fn text_len_specialization_replaces_builder_materialization() {
        let mut module = module_with_builder_len();
        let mut ctx = PassContext::new(OptLevel::O2);
        TextLenSpecializationPass.run(&mut module, &mut ctx);
        DeadAssignElimPass.run(&mut module, &mut ctx);

        let stmts = &module.functions[0].blocks[0].stmts;
        assert!(stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_int_decimal_len"
            )
        }));
        assert!(!stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func.starts_with("talqor_intrinsic_string_builder_") || func == "talqor_len"
            ) || matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::StringBuilderAppendLiteral { .. })
            )
        }));
    }

    #[test]
    fn text_len_specialization_keeps_escaping_text() {
        let mut module = module_with_builder_len();
        module.functions[0].blocks[0].terminator =
            Some(MirTerminator::Return(MirOperand::Local(2)));
        let mut ctx = PassContext::new(OptLevel::O2);
        let result = TextLenSpecializationPass.run(&mut module, &mut ctx);
        assert!(!result.changed);
    }

    #[test]
    fn pipeline_replaces_nested_literal_response_lengths() {
        let src = r#"
            let total = 0;
            for i in range(2) run {
                let response_a = "GET" + ":" + "/health" + ":" + "ok";
                let response_b = "POST" + ":" + "/submit" + ":" + "accepted";
                total = total + len(response_a) + len(response_b);
            }
            print(total);
        "#;
        let mut module = source_to_mir(src);
        crate::mir::opt::optimize_module(
            &mut module,
            crate::mir::opt::OptimizeOptions::new(OptLevel::O2),
        )
        .expect("optimization should succeed");
        crate::mir::opt::verify_module(&module).expect("optimized MIR should verify");

        let main = module
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing main");
        let has_builder_or_len = main
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                        if func == "talqor_len"
                            || func.starts_with("talqor_intrinsic_string_builder_")
                ) || matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::StringBuilderAppendLiteral { .. })
                )
            });
        assert!(
            !has_builder_or_len,
            "nested literal response length should not materialize strings"
        );
    }

    #[test]
    fn text_len_snapshots_append_int_local_before_intervening_reassignment() {
        let mut module = module_with_builder_len();
        // Insert `id = 999999` between `append_int(builder, id)` and `len(text)`.
        module.functions[0].blocks[0].stmts.insert(
            4,
            MirStmt::Assign(0, MirRValue::Use(MirOperand::ConstInt(999_999))),
        );

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(TextLenSpecializationPass.run(&mut module, &mut ctx).changed);
        crate::mir::opt::verify_module(&module).expect("specialized MIR should verify");

        let stmts = &module.functions[0].blocks[0].stmts;
        let reassign_pos = stmts
            .iter()
            .position(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(0, MirRValue::Use(MirOperand::ConstInt(999_999)))
                )
            })
            .expect("missing reassignment to local 0");
        let (snap_pos, snap_local) = stmts
            .iter()
            .enumerate()
            .find_map(|(idx, stmt)| match stmt {
                MirStmt::Assign(dst, MirRValue::Use(MirOperand::Local(0))) => Some((idx, *dst)),
                _ => None,
            })
            .expect("missing snapshot of local 0 at append_int site");
        assert!(
            snap_pos < reassign_pos,
            "snapshot must execute at append_int site before local 0 is overwritten"
        );
        assert!(stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                    if func == "talqor_int_decimal_len"
                        && args.as_slice() == [MirOperand::Local(snap_local)]
            )
        }));
    }

    #[test]
    fn text_len_rejects_nondominated_len_and_closure_escaped_text() {
        let mut closure_mod = module_with_builder_len();
        closure_mod.functions[0].locals.push(MirLocal {
            id: 4,
            name: "closure_res".to_string(),
            ty: TyKind::Int64,
        });
        closure_mod.functions[0].blocks[0].stmts.insert(
            6,
            MirStmt::Assign(
                4,
                MirRValue::ClosureCall {
                    closure: MirOperand::Local(2),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Int64,
                },
            ),
        );
        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(!TextLenSpecializationPass.run(&mut closure_mod, &mut ctx).changed);

        // `length_statements` must wrap constant sums instead of panicking on i64 overflow.
        let mut next = 10;
        let mut extras = Vec::new();
        let stmts = length_statements(
            0,
            &[LenPiece::Const(i64::MAX), LenPiece::Const(1)],
            &mut next,
            &mut extras,
        );
        assert_eq!(
            stmts,
            vec![MirStmt::Assign(0, MirRValue::Use(MirOperand::ConstInt(i64::MIN)))]
        );
    }

    #[test]
    fn text_len_deletes_multihop_cross_block_aliases_and_passes_mid_verifier() {
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "cross_block_alias_len".to_string(),
                sig: MirFuncSig {
                    params: vec![TyKind::Int64],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "id".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 1,
                        name: "sb".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 2,
                        name: "finished".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 3,
                        name: "alias_a".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 4,
                        name: "alias_b".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 5,
                        name: "alias_c".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 6,
                        name: "out_len".to_string(),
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
                                    func: MirRuntimeIntrinsic::StringBuilderNew
                                        .runtime_name()
                                        .to_string(),
                                    args: vec![MirOperand::ConstInt(16)],
                                    arg_types: MirRuntimeIntrinsic::StringBuilderNew.arg_types(),
                                    ret_ty: MirRuntimeIntrinsic::StringBuilderNew.ret_ty(),
                                },
                            ),
                            MirStmt::Assign(
                                1,
                                MirRValue::StringBuilderAppendLiteral {
                                    builder: MirOperand::Local(1),
                                    text: "item=".to_string(),
                                },
                            ),
                            MirStmt::Assign(
                                1,
                                MirRValue::RuntimeCall {
                                    func: MirRuntimeIntrinsic::StringBuilderAppendInt
                                        .runtime_name()
                                        .to_string(),
                                    args: vec![MirOperand::Local(1), MirOperand::Local(0)],
                                    arg_types: MirRuntimeIntrinsic::StringBuilderAppendInt
                                        .arg_types(),
                                    ret_ty: MirRuntimeIntrinsic::StringBuilderAppendInt.ret_ty(),
                                },
                            ),
                            MirStmt::Assign(
                                2,
                                MirRValue::RuntimeCall {
                                    func: MirRuntimeIntrinsic::StringBuilderFinish
                                        .runtime_name()
                                        .to_string(),
                                    args: vec![MirOperand::Local(1)],
                                    arg_types: MirRuntimeIntrinsic::StringBuilderFinish.arg_types(),
                                    ret_ty: MirRuntimeIntrinsic::StringBuilderFinish.ret_ty(),
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(2)))],
                        terminator: Some(MirTerminator::Goto(2)),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![MirStmt::Assign(4, MirRValue::Use(MirOperand::Local(3)))],
                        terminator: Some(MirTerminator::Goto(3)),
                    },
                    MirBlock {
                        id: 3,
                        stmts: vec![
                            MirStmt::Assign(5, MirRValue::Use(MirOperand::Local(4))),
                            MirStmt::Assign(
                                6,
                                MirRValue::RuntimeCall {
                                    func: "talqor_len".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(runtime::TAG_STRING),
                                        MirOperand::Local(5),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::String],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::Return(MirOperand::Local(6))),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: Vec::new(),
            type_layouts: Default::default(),
        };

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(TextLenSpecializationPass.run(&mut module, &mut ctx).changed);

        // Must verify immediately in MidMIR and LowMIR even BEFORE any DCE sweep!
        let mid = crate::mir::mid::MidFunction::from_mir(&module.functions[0])
            .expect("MidMIR lowering must succeed without String <- Int64 placeholders");
        mid.verify()
            .expect("MidMIR verification must succeed immediately after text_len");
        let low =
            crate::mir::low::LowFunction::from_mid(&mid).expect("LowMIR lowering must succeed");
        low.verify().expect("LowMIR verification must succeed");
    }

    #[test]
    fn text_len_eliminates_loop_let_pre_assignment_arc_release() {
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "loop_let_len".to_string(),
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
                        name: "sb".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 2,
                        name: "finished".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 3,
                        name: "response_a".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 4,
                        name: "_rel".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 5,
                        name: "out_len".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(5, MirRValue::Use(MirOperand::ConstInt(0)))],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(0),
                            then_block: 2,
                            else_block: 3,
                        }),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![
                            MirStmt::Assign(
                                1,
                                MirRValue::RuntimeCall {
                                    func: MirRuntimeIntrinsic::StringBuilderNew
                                        .runtime_name()
                                        .to_string(),
                                    args: vec![MirOperand::ConstInt(16)],
                                    arg_types: MirRuntimeIntrinsic::StringBuilderNew.arg_types(),
                                    ret_ty: MirRuntimeIntrinsic::StringBuilderNew.ret_ty(),
                                },
                            ),
                            MirStmt::Assign(
                                1,
                                MirRValue::StringBuilderAppendLiteral {
                                    builder: MirOperand::Local(1),
                                    text: "GET:/health:ok".to_string(),
                                },
                            ),
                            MirStmt::Assign(
                                2,
                                MirRValue::RuntimeCall {
                                    func: MirRuntimeIntrinsic::StringBuilderFinish
                                        .runtime_name()
                                        .to_string(),
                                    args: vec![MirOperand::Local(1)],
                                    arg_types: MirRuntimeIntrinsic::StringBuilderFinish.arg_types(),
                                    ret_ty: MirRuntimeIntrinsic::StringBuilderFinish.ret_ty(),
                                },
                            ),
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(runtime::TAG_STRING),
                                        MirOperand::Local(3),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(2))),
                            MirStmt::Assign(
                                5,
                                MirRValue::RuntimeCall {
                                    func: "talqor_len".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(runtime::TAG_STRING),
                                        MirOperand::Local(3),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::String],
                                    ret_ty: TyKind::Int64,
                                },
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
                moved_locals: HashSet::from([1, 2]),
            }],
            externs: Vec::new(),
            type_layouts: Default::default(),
        };

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(TextLenSpecializationPass.run(&mut module, &mut ctx).changed);
        assert_eq!(
            module.functions[0].blocks[2].stmts,
            vec![MirStmt::Assign(5, MirRValue::Use(MirOperand::ConstInt(14)))]
        );
        crate::mir::opt::verify_module(&module).expect("loop-let specialized MIR must verify");
        let mid = crate::mir::mid::MidFunction::from_mir(&module.functions[0])
            .expect("MidMIR lowering must succeed");
        mid.verify().expect("MidMIR verification must succeed");
        let low =
            crate::mir::low::LowFunction::from_mid(&mid).expect("LowMIR lowering must succeed");
        low.verify().expect("LowMIR verification must succeed");
    }
}
