use std::collections::{BTreeMap, BTreeSet};

use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::{
    LocalId, MirFunction, MirLocal, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator,
};
use crate::runtime;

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
struct BuilderChain {
    stmt_keys: Vec<StmtKey>,
    pieces: Vec<LenPiece>,
    builder_append_counts: BTreeMap<LocalId, usize>,
    finish_dependencies: BTreeSet<LocalId>,
}

#[derive(Debug, Clone)]
struct FinishChain {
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
    pieces: Vec<LenPiece>,
}

fn specialize_function_text_len(func: &mut MirFunction) -> bool {
    let uses = collect_uses(func);
    let finishes = collect_finish_chains(func);
    if finishes.is_empty() {
        return false;
    }

    let mut placeholders = BTreeSet::<StmtKey>::new();
    let mut len_rewrites = BTreeMap::<StmtKey, LenRewrite>::new();

    for (finish_local, finish) in finishes {
        let Some(len_key) = sole_string_len_use(func, &uses, finish_local) else {
            continue;
        };
        let mut dependency_uses_ok = true;
        for (builder, append_count) in &finish.chain.builder_append_counts {
            let builder_uses = uses.get(builder).map_or(0, Vec::len);
            if builder_uses != append_count.saturating_add(1) {
                dependency_uses_ok = false;
                break;
            }
        }
        if dependency_uses_ok {
            for dependency in &finish.chain.finish_dependencies {
                if uses.get(dependency).map_or(0, Vec::len) != 1 {
                    dependency_uses_ok = false;
                    break;
                }
            }
        }
        if !dependency_uses_ok {
            continue;
        }

        placeholders.extend(finish.chain.stmt_keys.iter().copied());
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

fn collect_finish_chains(func: &MirFunction) -> BTreeMap<LocalId, FinishChain> {
    let mut finishes = BTreeMap::<LocalId, FinishChain>::new();
    for (block_idx, block) in func.blocks.iter().enumerate() {
        let mut chains = BTreeMap::<LocalId, BuilderChain>::new();
        for (stmt_idx, MirStmt::Assign(dst, rvalue)) in block.stmts.iter().enumerate() {
            let key = StmtKey {
                block_idx,
                stmt_idx,
            };
            if is_builder_new(rvalue) {
                chains.insert(
                    *dst,
                    BuilderChain {
                        stmt_keys: vec![key],
                        pieces: Vec::new(),
                        builder_append_counts: BTreeMap::from([(*dst, 0)]),
                        finish_dependencies: BTreeSet::new(),
                    },
                );
                continue;
            }

            if let Some((builder, piece)) = builder_append_piece(rvalue) {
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
                if *dst == builder {
                    if let (Some(chain), Some(dependency)) =
                        (chains.get_mut(&builder), finishes.get(&value))
                    {
                        chain
                            .stmt_keys
                            .extend(dependency.chain.stmt_keys.iter().copied());
                        chain.stmt_keys.push(key);
                        chain.pieces.extend(dependency.chain.pieces.iter().cloned());
                        for (dep_builder, append_count) in &dependency.chain.builder_append_counts {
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
                chains.remove(dst);
                continue;
            }

            if let Some(builder) = builder_finish_source(rvalue) {
                if let Some(mut chain) = chains.get(&builder).cloned() {
                    chain.stmt_keys.push(key);
                    finishes.insert(*dst, FinishChain { chain });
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

fn builder_append_piece(rvalue: &MirRValue) -> Option<(LocalId, LenPiece)> {
    match rvalue {
        MirRValue::StringBuilderAppendLiteral { builder, text } => {
            let MirOperand::Local(builder) = builder else {
                return None;
            };
            Some((*builder, LenPiece::Const(text.len() as i64)))
        }
        MirRValue::RuntimeCall { func, args, .. }
            if func == MirRuntimeIntrinsic::StringBuilderAppendInt.runtime_name() =>
        {
            let [MirOperand::Local(builder), value] = args.as_slice() else {
                return None;
            };
            Some((*builder, LenPiece::Int(value.clone())))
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
        MirRValue::Call { args, .. } | MirRValue::ClosureCall { args, .. } => {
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
    uses: &BTreeMap<LocalId, Vec<UseSite>>,
    local: LocalId,
) -> Option<StmtKey> {
    sole_string_len_use_inner(func, uses, local, &mut BTreeSet::new())
}

fn sole_string_len_use_inner(
    func: &MirFunction,
    uses: &BTreeMap<LocalId, Vec<UseSite>>,
    local: LocalId,
    seen: &mut BTreeSet<LocalId>,
) -> Option<StmtKey> {
    if !seen.insert(local) {
        return None;
    }
    let sites = uses.get(&local)?;
    let [site] = sites.as_slice() else {
        return None;
    };
    let key = site.key?;
    match &site.kind {
        UseKind::RuntimeArg {
            func: callee,
            arg_idx,
        } if callee == "talqor_len" && *arg_idx == 1 => {
            is_string_len_call(stmt_rvalue_at(func, key)?).then_some(key)
        }
        UseKind::Other => {
            let MirStmt::Assign(alias, MirRValue::Use(MirOperand::Local(source))) =
                stmt_at(func, key)?
            else {
                return None;
            };
            (*source == local).then_some(())?;
            sole_string_len_use_inner(func, uses, *alias, seen)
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

fn stmt_rvalue_at(func: &MirFunction, key: StmtKey) -> Option<&MirRValue> {
    let MirStmt::Assign(_, rvalue) = func.blocks.get(key.block_idx)?.stmts.get(key.stmt_idx)?;
    Some(rvalue)
}

fn stmt_at(func: &MirFunction, key: StmtKey) -> Option<&MirStmt> {
    func.blocks.get(key.block_idx)?.stmts.get(key.stmt_idx)
}

fn apply_rewrites(
    func: &mut MirFunction,
    placeholders: BTreeSet<StmtKey>,
    len_rewrites: BTreeMap<StmtKey, LenRewrite>,
) -> bool {
    let mut next_local = func
        .locals
        .iter()
        .map(|local| local.id)
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let mut extra_locals = Vec::new();
    let mut changed = false;

    for (block_idx, block) in func.blocks.iter_mut().enumerate() {
        let original = std::mem::take(&mut block.stmts);
        let mut rewritten = Vec::with_capacity(original.len());
        for (stmt_idx, stmt) in original.into_iter().enumerate() {
            let key = StmtKey {
                block_idx,
                stmt_idx,
            };
            if placeholders.contains(&key) {
                let MirStmt::Assign(dst, _) = stmt;
                rewritten.push(MirStmt::Assign(
                    dst,
                    MirRValue::Use(MirOperand::ConstInt(0)),
                ));
                changed = true;
                continue;
            }
            if let Some(rewrite) = len_rewrites.get(&key) {
                let MirStmt::Assign(dst, _) = stmt;
                rewritten.extend(length_statements(
                    dst,
                    &rewrite.pieces,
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
        .sum::<i64>();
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
                                arg_types: MirRuntimeIntrinsic::StringBuilderNew
                                    .arg_types()
                                    .to_vec(),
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
                                arg_types: MirRuntimeIntrinsic::StringBuilderAppendInt
                                    .arg_types()
                                    .to_vec(),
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
                                arg_types: MirRuntimeIntrinsic::StringBuilderFinish
                                    .arg_types()
                                    .to_vec(),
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
}
