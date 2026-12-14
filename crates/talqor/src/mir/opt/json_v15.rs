use std::collections::{BTreeMap, BTreeSet};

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
pub struct JsonLiteralSpecializationPass;

impl MirPass for JsonLiteralSpecializationPass {
    fn name(&self) -> &'static str {
        "json_literal_specialization"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_runtime_intrinsics {
            return PassResult::unchanged();
        }

        let mut changed = false;
        for func in &mut module.functions {
            changed |= specialize_function_json_literals(func);
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

#[derive(Debug, Clone)]
struct JsonObjectDef {
    canonical: String,
    source_string: LocalId,
}

#[derive(Debug, Clone)]
struct JsonTextDef {
    canonical: String,
    source_object: LocalId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct StmtKey {
    block_idx: usize,
    stmt_idx: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum UseKind {
    RuntimeArg { func: String, arg_idx: usize },
    Other,
}

#[derive(Debug, Clone)]
struct UseSite {
    key: Option<StmtKey>,
    kind: UseKind,
}

#[derive(Debug, Clone)]
enum RewriteKind {
    JsonObjectPlaceholder,
    JsonTextPlaceholder,
    JsonTextLiteral { canonical: String },
    LenConst { value: i64 },
}

fn specialize_function_json_literals(func: &mut MirFunction) -> bool {
    let string_literals = collect_string_literals(func);
    let json_objects = collect_json_objects(func, &string_literals);
    if json_objects.is_empty() {
        return false;
    }

    let json_texts = collect_json_texts(func, &json_objects);
    if json_texts.is_empty() {
        return false;
    }

    let uses = collect_uses(func);
    let cfg = analyze_control_flow(func);
    let dom = DominatorTree::compute(func, &cfg);
    let reachable: BTreeSet<BlockId> = dom.preorder.iter().copied().collect();
    let mut rewrites = BTreeMap::<StmtKey, RewriteKind>::new();

    for (text_local, text_def) in &json_texts {
        let Some(text_def_key) = unique_definition_key(func, *text_local) else {
            continue;
        };
        let Some(object_def) = json_objects.get(&text_def.source_object) else {
            continue;
        };
        let Some(object_key) = unique_definition_key(func, text_def.source_object) else {
            continue;
        };
        let Some(literal_key) = unique_definition_key(func, object_def.source_string) else {
            continue;
        };
        // This pass intentionally accepts only a strict, path-independent
        // literal chain. A mutable local selected by branches must stay on the
        // runtime JSON path even if every incoming value is itself a literal.
        if literal_key.block_idx != object_key.block_idx
            || object_key.block_idx != text_def_key.block_idx
            || !(literal_key.stmt_idx < object_key.stmt_idx
                && object_key.stmt_idx < text_def_key.stmt_idx)
        {
            continue;
        }
        // Require `source_object` to have no other uses (preventing dict
        // mutations, escaping calls/closures, or aliasing copies before dumps).
        if sole_runtime_arg_use(&uses, text_def.source_object, "talqor_json_dumps_dict", 0)
            != Some(text_def_key)
        {
            continue;
        }

        if let Some(len_key) =
            sole_string_len_use(func, &dom, &reachable, &uses, *text_local, text_def_key)
        {
            rewrites.insert(text_def_key, RewriteKind::JsonTextPlaceholder);
            rewrites.insert(
                len_key,
                RewriteKind::LenConst {
                    value: text_def.canonical.len() as i64,
                },
            );
        } else if func
            .locals
            .get(*text_local as usize)
            .is_some_and(|l| l.ty == TyKind::String)
            && can_replace_json_text_with_literal(&uses, *text_local)
        {
            rewrites.insert(
                text_def_key,
                RewriteKind::JsonTextLiteral {
                    canonical: text_def.canonical.clone(),
                },
            );
        } else {
            continue;
        }

        rewrites.insert(object_key, RewriteKind::JsonObjectPlaceholder);
    }

    if rewrites.is_empty() {
        return false;
    }

    apply_rewrites(func, rewrites)
}

fn collect_string_literals(func: &MirFunction) -> BTreeMap<LocalId, String> {
    let mut string_literals = BTreeMap::new();
    for block in &func.blocks {
        for MirStmt::Assign(dst, rvalue) in &block.stmts {
            match rvalue {
                MirRValue::StringLit(text) => {
                    string_literals.insert(*dst, text.clone());
                }
                _ => {}
            }
        }
    }
    string_literals
}

fn collect_json_objects(
    func: &MirFunction,
    string_literals: &BTreeMap<LocalId, String>,
) -> BTreeMap<LocalId, JsonObjectDef> {
    let mut json_objects = BTreeMap::new();
    for block in &func.blocks {
        for MirStmt::Assign(dst, rvalue) in &block.stmts {
            match rvalue {
                MirRValue::RuntimeCall { func, args, .. } if func == "talqor_json_loads_object" => {
                    let [MirOperand::Local(src)] = args.as_slice() else {
                        continue;
                    };
                    let Some(literal) = string_literals.get(src) else {
                        continue;
                    };
                    if let Some(canonical) = canonical_json_object_literal(literal) {
                        json_objects.insert(
                            *dst,
                            JsonObjectDef {
                                canonical,
                                source_string: *src,
                            },
                        );
                    }
                }
                _ => {}
            }
        }
    }
    json_objects
}

fn collect_json_texts(
    func: &MirFunction,
    json_objects: &BTreeMap<LocalId, JsonObjectDef>,
) -> BTreeMap<LocalId, JsonTextDef> {
    let mut json_texts = BTreeMap::new();
    for block in &func.blocks {
        for MirStmt::Assign(dst, rvalue) in &block.stmts {
            match rvalue {
                MirRValue::RuntimeCall { func, args, .. } if func == "talqor_json_dumps_dict" => {
                    let [MirOperand::Local(src)] = args.as_slice() else {
                        continue;
                    };
                    let Some(object) = json_objects.get(src) else {
                        continue;
                    };
                    json_texts.insert(
                        *dst,
                        JsonTextDef {
                            canonical: object.canonical.clone(),
                            source_object: *src,
                        },
                    );
                }
                _ => {}
            }
        }
    }
    json_texts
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
            collect_operand_use(builder, key, UseKind::Other, uses);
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
            for (arg_idx, arg) in args.iter().enumerate() {
                collect_operand_use(
                    arg,
                    key,
                    UseKind::RuntimeArg {
                        func: func.clone(),
                        arg_idx,
                    },
                    uses,
                );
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

fn unique_definition_key(func: &MirFunction, local: LocalId) -> Option<StmtKey> {
    if (local as usize) < func.sig.params.len() {
        return None;
    }
    let mut found = None;
    for (block_idx, block) in func.blocks.iter().enumerate() {
        for (stmt_idx, MirStmt::Assign(dst, _)) in block.stmts.iter().enumerate() {
            if *dst == local {
                if found.is_some() {
                    return None;
                }
                found = Some(StmtKey {
                    block_idx,
                    stmt_idx,
                });
            }
        }
    }
    found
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

fn sole_string_len_use(
    func: &MirFunction,
    dom: &DominatorTree,
    reachable: &BTreeSet<BlockId>,
    uses: &BTreeMap<LocalId, Vec<UseSite>>,
    local: LocalId,
    text_def_key: StmtKey,
) -> Option<StmtKey> {
    let key = sole_runtime_arg_use(uses, local, "talqor_len", 1)?;
    if !strictly_dominates(dom, reachable, text_def_key, key) {
        return None;
    }
    let MirStmt::Assign(dst, rvalue) = func.blocks.get(key.block_idx)?.stmts.get(key.stmt_idx)?;
    (func
        .locals
        .get(*dst as usize)
        .is_some_and(|l| l.ty == TyKind::Int64)
        && is_string_len_call(rvalue))
    .then_some(key)
}

fn sole_runtime_arg_use(
    uses: &BTreeMap<LocalId, Vec<UseSite>>,
    local: LocalId,
    func_name: &str,
    arg_index: usize,
) -> Option<StmtKey> {
    let sites = uses.get(&local)?;
    let [site] = sites.as_slice() else {
        return None;
    };
    match &site.kind {
        UseKind::RuntimeArg { func, arg_idx } if func == func_name && *arg_idx == arg_index => {
            site.key
        }
        _ => None,
    }
}

fn can_replace_json_text_with_literal(
    uses: &BTreeMap<LocalId, Vec<UseSite>>,
    local: LocalId,
) -> bool {
    let Some(sites) = uses.get(&local) else {
        return true;
    };
    sites
        .iter()
        .all(|site| matches!(site.kind, UseKind::RuntimeArg { .. } | UseKind::Other))
}

fn apply_rewrites(func: &mut MirFunction, rewrites: BTreeMap<StmtKey, RewriteKind>) -> bool {
    let mut next_local = func.locals.len() as LocalId;
    let mut extra_locals = Vec::new();
    let hit_sites: BTreeSet<StmtKey> = rewrites
        .iter()
        .filter_map(|(key, rewrite)| match rewrite {
            RewriteKind::JsonTextLiteral { .. } | RewriteKind::LenConst { .. } => Some(*key),
            RewriteKind::JsonObjectPlaceholder | RewriteKind::JsonTextPlaceholder => None,
        })
        .collect();

    let mut changed = false;
    for (block_idx, block) in func.blocks.iter_mut().enumerate() {
        let original = std::mem::take(&mut block.stmts);
        let mut rewritten = Vec::with_capacity(original.len() + 2);
        for (stmt_idx, stmt) in original.into_iter().enumerate() {
            let key = StmtKey {
                block_idx,
                stmt_idx,
            };
            if hit_sites.contains(&key) {
                rewritten.push(marker_stmt(&mut next_local, &mut extra_locals));
            }

            match rewrites.get(&key) {
                Some(RewriteKind::JsonObjectPlaceholder | RewriteKind::JsonTextPlaceholder) => {
                    changed = true;
                }
                Some(RewriteKind::JsonTextLiteral { canonical }) => {
                    let MirStmt::Assign(dst, _) = stmt;
                    rewritten.push(MirStmt::Assign(
                        dst,
                        MirRValue::StringLit(canonical.clone()),
                    ));
                    changed = true;
                }
                Some(RewriteKind::LenConst { value }) => {
                    let MirStmt::Assign(dst, _) = stmt;
                    rewritten.push(MirStmt::Assign(
                        dst,
                        MirRValue::Use(MirOperand::ConstInt(*value)),
                    ));
                    changed = true;
                }
                None => rewritten.push(stmt),
            }
        }
        block.stmts = rewritten;
    }
    func.locals.extend(extra_locals);
    changed
}

fn marker_stmt(next_local: &mut LocalId, extra_locals: &mut Vec<MirLocal>) -> MirStmt {
    let local = push_local(extra_locals, next_local, "_json_lit_hit", TyKind::Int64);
    MirStmt::Assign(
        local,
        MirRValue::RuntimeCall {
            func: MirRuntimeIntrinsic::JsonLiteralSpecializationHit
                .runtime_name()
                .to_string(),
            args: vec![MirOperand::ConstInt(1)],
            arg_types: MirRuntimeIntrinsic::JsonLiteralSpecializationHit.arg_types(),
            ret_ty: MirRuntimeIntrinsic::JsonLiteralSpecializationHit.ret_ty(),
        },
    )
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

fn canonical_json_object_literal(text: &str) -> Option<String> {
    match serde_json::from_str::<serde_json::Value>(text).ok()? {
        serde_json::Value::Object(map) => {
            serde_json::to_string(&serde_json::Value::Object(map)).ok()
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

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::TyKind;
    use crate::mir::opt::{DeadAssignElimPass, PassContext};
    use crate::mir::{MirBlock, MirFuncSig, MirModule};

    use super::*;

    fn module_with_json_len_chain() -> MirModule {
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
                        name: "literal".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 1,
                        name: "obj".to_string(),
                        ty: TyKind::Dict,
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
                        MirStmt::Assign(0, MirRValue::StringLit("{\"a\":1,\"b\":2}".to_string())),
                        MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_json_loads_object".to_string(),
                                args: vec![MirOperand::Local(0)],
                                arg_types: vec![TyKind::String],
                                ret_ty: TyKind::Dict,
                            },
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_json_dumps_dict".to_string(),
                                args: vec![MirOperand::Local(1)],
                                arg_types: vec![TyKind::Dict],
                                ret_ty: TyKind::String,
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
    fn json_literal_specialization_rewrites_dumps_len_chain() {
        let mut module = module_with_json_len_chain();
        let mut ctx = PassContext::new(OptLevel::O2);
        JsonLiteralSpecializationPass.run(&mut module, &mut ctx);

        let stmts = &module.functions[0].blocks[0].stmts;
        assert!(stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_intrinsic_json_literal_specialization_hit"
            )
        }));
        assert!(matches!(
            stmts.last(),
            Some(MirStmt::Assign(3, MirRValue::Use(MirOperand::ConstInt(13))))
        ));
        assert!(!stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_json_loads_object" || func == "talqor_json_dumps_dict"
            )
        }));
    }

    #[test]
    fn json_literal_specialization_keeps_dynamic_json_runtime_path() {
        let mut module = module_with_json_len_chain();
        module.functions[0].blocks[0].stmts[0] =
            MirStmt::Assign(0, MirRValue::Use(MirOperand::ConstInt(0)));
        let mut ctx = PassContext::new(OptLevel::O2);
        let result = JsonLiteralSpecializationPass.run(&mut module, &mut ctx);
        assert!(!result.changed);
    }

    #[test]
    fn json_literal_specialization_rejects_copy_fed_or_reassigned_literals() {
        let mut module = module_with_json_len_chain();
        let func = &mut module.functions[0];
        func.locals.push(MirLocal {
            id: 4,
            name: "incoming".to_string(),
            ty: TyKind::String,
        });
        func.blocks[0].stmts.insert(
            0,
            MirStmt::Assign(4, MirRValue::StringLit("{\"a\":9}".to_string())),
        );
        func.blocks[0].stmts[1] = MirStmt::Assign(0, MirRValue::Use(MirOperand::Local(4)));
        let _ = func;
        let mut ctx = PassContext::new(OptLevel::O2);
        let result = JsonLiteralSpecializationPass.run(&mut module, &mut ctx);
        assert!(!result.changed);
        assert!(module.functions[0].blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_json_loads_object"
            )));
    }

    #[test]
    fn json_literal_specialization_placeholders_become_dead() {
        let mut module = module_with_json_len_chain();
        let mut ctx = PassContext::new(OptLevel::O2);
        JsonLiteralSpecializationPass.run(&mut module, &mut ctx);
        DeadAssignElimPass.run(&mut module, &mut ctx);

        let stmts = &module.functions[0].blocks[0].stmts;
        assert_eq!(stmts.len(), 2);
        assert!(matches!(
            &stmts[0],
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                if func == "talqor_intrinsic_json_literal_specialization_hit"
        ));
        assert!(matches!(
            &stmts[1],
            MirStmt::Assign(3, MirRValue::Use(MirOperand::ConstInt(13)))
        ));
    }

    #[test]
    fn json_literal_specialization_rejects_mutated_dict_before_dumps() {
        let mut module = module_with_json_len_chain();
        let func = &mut module.functions[0];
        func.locals.push(MirLocal {
            id: 4,
            name: "key".to_string(),
            ty: TyKind::String,
        });
        func.locals.push(MirLocal {
            id: 5,
            name: "dummy".to_string(),
            ty: TyKind::Int64,
        });
        func.blocks[0].stmts.insert(
            2,
            MirStmt::Assign(4, MirRValue::StringLit("c".to_string())),
        );
        func.blocks[0].stmts.insert(
            3,
            MirStmt::Assign(
                5,
                MirRValue::RuntimeCall {
                    func: "talqor_dict_set".to_string(),
                    args: vec![
                        MirOperand::Local(1),
                        MirOperand::Local(4),
                        MirOperand::ConstInt(runtime::TAG_INT),
                        MirOperand::ConstInt(3),
                    ],
                    arg_types: vec![TyKind::Dict, TyKind::String, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ),
        );

        let mut ctx = PassContext::new(OptLevel::O2);
        let result = JsonLiteralSpecializationPass.run(&mut module, &mut ctx);
        assert!(!result.changed);
        assert!(module.functions[0].blocks[0].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_json_dumps_dict"
            )
        }));
    }

    #[test]
    fn json_literal_specialization_rejects_closure_callee_use_and_nondominated_len() {
        let mut closure_module = module_with_json_len_chain();
        {
            let func = &mut closure_module.functions[0];
            func.locals.push(MirLocal {
                id: 4,
                name: "call_out".to_string(),
                ty: TyKind::Int64,
            });
            func.blocks[0].stmts.insert(
                2,
                MirStmt::Assign(
                    4,
                    MirRValue::ClosureCall {
                        closure: MirOperand::Local(1),
                        args: vec![],
                        arg_types: vec![],
                        ret_ty: TyKind::Int64,
                    },
                ),
            );
        }
        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(!JsonLiteralSpecializationPass.run(&mut closure_module, &mut ctx).changed);

        // Non-dominated `talqor_len`: `len(text)` executes on the `else` branch
        // while `text = dumps_dict(obj)` only runs on the `then` branch.
        let mut nondom = MirModule {
            functions: vec![MirFunction {
                name: "__talqor_main".to_string(),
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
                        name: "literal".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 2,
                        name: "obj".to_string(),
                        ty: TyKind::Dict,
                    },
                    MirLocal {
                        id: 3,
                        name: "text".to_string(),
                        ty: TyKind::String,
                    },
                    MirLocal {
                        id: 4,
                        name: "len".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![],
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
                                1,
                                MirRValue::StringLit("{\"a\":1,\"b\":2}".to_string()),
                            ),
                            MirStmt::Assign(
                                2,
                                MirRValue::RuntimeCall {
                                    func: "talqor_json_loads_object".to_string(),
                                    args: vec![MirOperand::Local(1)],
                                    arg_types: vec![TyKind::String],
                                    ret_ty: TyKind::Dict,
                                },
                            ),
                            MirStmt::Assign(
                                3,
                                MirRValue::RuntimeCall {
                                    func: "talqor_json_dumps_dict".to_string(),
                                    args: vec![MirOperand::Local(2)],
                                    arg_types: vec![TyKind::Dict],
                                    ret_ty: TyKind::String,
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::Goto(2)),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_len".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(runtime::TAG_STRING),
                                    MirOperand::Local(3),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::String],
                                ret_ty: TyKind::Int64,
                            },
                        )],
                        terminator: Some(MirTerminator::Return(MirOperand::Local(4))),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: Vec::new(),
            type_layouts: Default::default(),
        };
        let _ = JsonLiteralSpecializationPass.run(&mut nondom, &mut ctx);
        // Block 2's `talqor_len` is NOT dominated by Block 1's `text_def_key`,
        // so it must NEVER be folded to `ConstInt(13)` (and `text` in Block 1
        // must not become a `ConstInt(0)` placeholder).
        assert!(nondom.functions[0].blocks[2].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(4, MirRValue::RuntimeCall { func, .. }) if func == "talqor_len"
            )
        }));
        assert!(!nondom.functions[0].blocks[1].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(3, MirRValue::Use(MirOperand::ConstInt(0)))
            )
        }));
    }

    #[test]
    fn json_literal_specialization_omits_typed_placeholders_and_passes_mid_verifier() {
        let mut module = module_with_json_len_chain();
        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(JsonLiteralSpecializationPass.run(&mut module, &mut ctx).changed);

        // Must pass MidMIR and LowMIR verification immediately without DCE
        // (zero `Dict <- Int64` or `String <- Int64` placeholder `Use(ConstInt(0))`).
        let mid = crate::mir::mid::MidFunction::from_mir(&module.functions[0])
            .expect("MidMIR lowering must succeed immediately after json_v15");
        mid.verify()
            .expect("MidMIR verification must succeed immediately after json_v15");
        let low =
            crate::mir::low::LowFunction::from_mid(&mid).expect("LowMIR lowering must succeed");
        low.verify().expect("LowMIR verification must succeed");
    }
}
