use std::collections::{BTreeMap, HashMap};

use crate::hir::TyKind;
use crate::mir::{
    BlockId, LocalId, MirBlock, MirFunction, MirLocal, MirModule, MirOperand, MirRValue, MirStmt,
    MirTerminator, MirTypeLayout,
};

use super::call_graph::{
    analyze_call_graph, function_direct_call_count, function_return_count,
    function_statement_count, is_non_raising_inline_runtime_call, FunctionCallGraphInfo,
};
use super::pass::{MirPass, OptLevel, PassContext, PassResult};

const DEFAULT_INLINE_STMT_LIMIT: usize = 48;
const DEFAULT_INLINE_BLOCK_LIMIT: usize = 10;
const DEFAULT_INLINE_BUDGET: usize = 256;

#[derive(Debug, Default)]
pub struct InlineSmallLeafPass;

impl MirPass for InlineSmallLeafPass {
    fn name(&self) -> &'static str {
        "inline_helpers"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_inlining {
            return PassResult::unchanged();
        }

        let changed = inline_helper_functions(
            module,
            InlineLimits {
                stmt_limit: DEFAULT_INLINE_STMT_LIMIT,
                block_limit: DEFAULT_INLINE_BLOCK_LIMIT,
                budget: DEFAULT_INLINE_BUDGET,
            },
        );
        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

#[derive(Debug, Clone, Copy)]
struct InlineLimits {
    stmt_limit: usize,
    block_limit: usize,
    budget: usize,
}

#[derive(Debug, Clone)]
struct InlineCandidate {
    function_idx: usize,
    function: MirFunction,
    cost: usize,
}

#[derive(Debug, Clone)]
struct InlineSite {
    caller_idx: usize,
    block_idx: usize,
    stmt_idx: usize,
    dst: LocalId,
    callee: MirFunction,
    args: Vec<MirOperand>,
    cost: usize,
}

fn inline_helper_functions(module: &mut MirModule, limits: InlineLimits) -> bool {
    let mut changed = false;
    let mut budget = limits.budget;

    while budget > 0 {
        let Some(site) = find_inline_site(module, limits, budget) else {
            break;
        };
        let cost = apply_inline_site(module, &site);
        if cost == 0 {
            break;
        }
        budget = budget.saturating_sub(cost);
        changed = true;
    }

    changed
}

fn find_inline_site(
    module: &MirModule,
    limits: InlineLimits,
    remaining_budget: usize,
) -> Option<InlineSite> {
    let candidates = build_inline_candidates(module, limits);
    let mut best = None::<InlineSite>;

    for (caller_idx, caller) in module.functions.iter().enumerate() {
        for (block_idx, block) in caller.blocks.iter().enumerate() {
            for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
                let MirStmt::Assign(dst, MirRValue::Call { func, args, .. }) = stmt else {
                    continue;
                };
                let Some(candidate) = candidates.get(func) else {
                    continue;
                };
                if candidate.function_idx == caller_idx || candidate.cost > remaining_budget {
                    continue;
                }
                if args.len() != candidate.function.sig.params.len()
                    || !callsite_types_compatible_for_inline(
                        caller,
                        *dst,
                        args,
                        &candidate.function,
                    )
                {
                    continue;
                }
                let site = InlineSite {
                    caller_idx,
                    block_idx,
                    stmt_idx,
                    dst: *dst,
                    callee: candidate.function.clone(),
                    args: args.clone(),
                    cost: candidate.cost,
                };
                // Spend the finite module budget on the cheapest leaves
                // first.  This exposes their callers as new leaf candidates
                // on the next iteration and naturally collapses generated
                // direct-entry chains without relying on function names.
                if best.as_ref().is_none_or(|current| site.cost < current.cost) {
                    best = Some(site);
                }
            }
        }
    }

    best
}

fn build_inline_candidates(
    module: &MirModule,
    limits: InlineLimits,
) -> HashMap<String, InlineCandidate> {
    let call_graph = analyze_call_graph(module);
    let mut candidates = HashMap::new();

    for (function_idx, func) in module.functions.iter().enumerate() {
        let Some(info) = call_graph.functions.get(&func.name) else {
            continue;
        };
        if !is_inline_candidate(func, info, limits, &module.type_layouts) {
            continue;
        }
        let cost = inline_cost(func, info);
        candidates.insert(
            func.name.clone(),
            InlineCandidate {
                function_idx,
                function: func.clone(),
                cost,
            },
        );
    }

    candidates
}

fn is_inline_candidate(
    func: &MirFunction,
    info: &FunctionCallGraphInfo,
    limits: InlineLimits,
    type_layouts: &BTreeMap<String, MirTypeLayout>,
) -> bool {
    if !info.eligibility.eligible || info.hints.noinline {
        return false;
    }
    if func.name == "__talqor_main"
        || func.sig.return_ty.is_pointer()
        || func.sig.return_ty == TyKind::Any
        || !has_zero_arc_obligations(func, type_layouts)
    {
        return false;
    }
    if function_direct_call_count(func) != 0 || function_return_count(func) != 1 {
        return false;
    }

    let stmt_limit = if info.hints.inline {
        limits.stmt_limit.saturating_mul(2)
    } else {
        limits.stmt_limit
    };
    let block_limit = if info.hints.inline {
        limits.block_limit.saturating_add(2)
    } else {
        limits.block_limit
    };

    if function_statement_count(func) > stmt_limit || func.blocks.len() > block_limit {
        return false;
    }
    if !func
        .blocks
        .iter()
        .all(|block| block.terminator.is_some() && block.stmts.iter().all(is_inline_stmt))
    {
        return false;
    }

    true
}

fn has_zero_arc_obligations(
    func: &MirFunction,
    type_layouts: &BTreeMap<String, MirTypeLayout>,
) -> bool {
    for local in &func.locals {
        if local.ty == TyKind::Any {
            return false;
        }
        if let TyKind::Class(name) = &local.ty {
            if let Some(layout) = type_layouts.get(name) {
                if layout.is_structure {
                    if layout.has_arc_or_dynamic_slots() {
                        return false;
                    }
                    continue;
                }
            }
        }
        if crate::codegen::arc_cleanup_tag(&local.ty).is_some()
            && !func.moved_locals.contains(&local.id)
        {
            return false;
        }
    }
    true
}

fn operand_ty(func: &MirFunction, operand: &MirOperand) -> Option<TyKind> {
    match operand {
        MirOperand::Local(local) => func.locals.get(*local as usize).map(|l| l.ty.clone()),
        MirOperand::ConstInt(_) => Some(TyKind::Int64),
        MirOperand::ConstFloat(_) => Some(TyKind::Float64),
        MirOperand::ConstBool(_) => Some(TyKind::Bool),
    }
}

fn inline_use_assign_compatible(
    func: &MirFunction,
    operand: &MirOperand,
    expected_ty: &TyKind,
) -> bool {
    if *expected_ty == TyKind::Any {
        return false;
    }
    if matches!(operand, MirOperand::ConstInt(0))
        && (expected_ty.is_nullable() || expected_ty.is_pointer())
    {
        return true;
    }
    let Some(actual_ty) = operand_ty(func, operand) else {
        return false;
    };
    if actual_ty == TyKind::Any {
        return false;
    }
    if actual_ty.is_nullable() && !expected_ty.is_nullable() {
        return false;
    }
    actual_ty == *expected_ty || actual_ty.same_runtime_rep(expected_ty)
}

fn callsite_types_compatible_for_inline(
    caller: &MirFunction,
    dst: LocalId,
    args: &[MirOperand],
    callee: &MirFunction,
) -> bool {
    if args.len() != callee.sig.params.len() || callee.locals.len() < args.len() {
        return false;
    }
    let Some(dst_local) = caller.locals.get(dst as usize) else {
        return false;
    };
    for (param_idx, arg) in args.iter().enumerate() {
        let param_ty = &callee.locals[param_idx].ty;
        if !inline_use_assign_compatible(caller, arg, param_ty) {
            return false;
        }
    }
    for block in &callee.blocks {
        match block.terminator.as_ref() {
            Some(MirTerminator::Return(op)) => {
                if !inline_use_assign_compatible(callee, op, &dst_local.ty) {
                    return false;
                }
            }
            Some(MirTerminator::ReturnVoid) => {
                if !matches!(dst_local.ty, TyKind::Int64 | TyKind::Void | TyKind::None) {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

fn is_inline_stmt(stmt: &MirStmt) -> bool {
    match stmt {
        MirStmt::Assign(_, rvalue) => is_inline_rvalue(rvalue),
    }
}

fn is_inline_rvalue(rvalue: &MirRValue) -> bool {
    match rvalue {
        MirRValue::Use(_)
        | MirRValue::BinaryOp(_, _, _, _)
        | MirRValue::UnaryOp(_, _, _)
        | MirRValue::FuncAddr(_)
        | MirRValue::PowInt(_, _)
        | MirRValue::PowFloat(_, _) => true,
        MirRValue::RuntimeCall { func, args, .. } => is_non_raising_inline_runtime_call(func, args),
        MirRValue::Call { .. }
        | MirRValue::VirtualCall { .. }
        | MirRValue::ClosureCall { .. }
        | MirRValue::PrintInt(_)
        | MirRValue::PrintFloat(_)
        | MirRValue::PrintBool(_)
        | MirRValue::PrintStr(_)
        | MirRValue::StrFromInt(_)
        | MirRValue::StrFromFloat(_)
        | MirRValue::StrConcat(_, _)
        | MirRValue::StringLit(_)
        | MirRValue::ImmortalStringLit(_)
        | MirRValue::StringBuilderAppendLiteral { .. } => false,
    }
}

fn apply_inline_site(module: &mut MirModule, site: &InlineSite) -> usize {
    let caller = &mut module.functions[site.caller_idx];
    if site.block_idx >= caller.blocks.len() || site.callee.blocks.is_empty() {
        return 0;
    }
    if site.args.len() != site.callee.sig.params.len() {
        return 0;
    }

    let original_block = caller.blocks[site.block_idx].clone();
    if site.stmt_idx >= original_block.stmts.len() {
        return 0;
    }

    let mut local_map = HashMap::<LocalId, LocalId>::new();
    let inline_seed = caller.locals.len();
    for local in &site.callee.locals {
        let new_id = caller.locals.len() as LocalId;
        caller.locals.push(MirLocal {
            id: new_id,
            name: format!("__inl{}_{}_{}", inline_seed, site.callee.name, local.name),
            ty: local.ty.clone(),
        });
        local_map.insert(local.id, new_id);
        if site.callee.moved_locals.contains(&local.id) {
            caller.moved_locals.insert(new_id);
        }
    }

    let old_block_count = caller.blocks.len();
    let mut block_map = HashMap::<BlockId, BlockId>::new();
    block_map.insert(0, site.block_idx as BlockId);
    for callee_block in site.callee.blocks.iter().skip(1) {
        let new_id = old_block_count as BlockId + callee_block.id - 1;
        block_map.insert(callee_block.id, new_id);
    }
    let continuation_id = old_block_count as BlockId + site.callee.blocks.len() as BlockId - 1;

    let mut entry_stmts = original_block.stmts[..site.stmt_idx].to_vec();
    for (param_idx, arg) in site.args.iter().enumerate() {
        let param_local = site.callee.locals[param_idx].id;
        let remapped_param = local_map[&param_local];
        entry_stmts.push(MirStmt::Assign(remapped_param, MirRValue::Use(arg.clone())));
    }
    entry_stmts.extend(
        site.callee.blocks[0]
            .stmts
            .iter()
            .map(|stmt| remap_stmt(stmt, &local_map)),
    );
    let dst_ty = caller.locals[site.dst as usize].ty.clone();
    let Some(entry_term) = inline_terminator(
        site.callee.blocks[0].terminator.as_ref(),
        &mut entry_stmts,
        site.dst,
        &dst_ty,
        continuation_id,
        &local_map,
        &block_map,
    ) else {
        return 0;
    };

    caller.blocks[site.block_idx].stmts = entry_stmts;
    caller.blocks[site.block_idx].terminator = Some(entry_term);

    let suffix = original_block.stmts[site.stmt_idx + 1..].to_vec();
    let continuation = MirBlock {
        id: continuation_id,
        stmts: suffix,
        terminator: original_block.terminator,
    };

    let mut appended_blocks = Vec::new();
    for callee_block in site.callee.blocks.iter().skip(1) {
        let new_id = block_map[&callee_block.id];
        let mut stmts = callee_block
            .stmts
            .iter()
            .map(|stmt| remap_stmt(stmt, &local_map))
            .collect::<Vec<_>>();
        let Some(term) = inline_terminator(
            callee_block.terminator.as_ref(),
            &mut stmts,
            site.dst,
            &dst_ty,
            continuation_id,
            &local_map,
            &block_map,
        ) else {
            return 0;
        };
        appended_blocks.push(MirBlock {
            id: new_id,
            stmts,
            terminator: Some(term),
        });
    }
    appended_blocks.push(continuation);
    caller.blocks.extend(appended_blocks);

    site.cost
}

fn inline_terminator(
    term: Option<&MirTerminator>,
    stmts: &mut Vec<MirStmt>,
    dst: LocalId,
    dst_ty: &TyKind,
    continuation_id: BlockId,
    local_map: &HashMap<LocalId, LocalId>,
    block_map: &HashMap<BlockId, BlockId>,
) -> Option<MirTerminator> {
    match term? {
        MirTerminator::Return(op) => {
            stmts.push(MirStmt::Assign(
                dst,
                MirRValue::Use(remap_operand(op, local_map)),
            ));
            Some(MirTerminator::Goto(continuation_id))
        }
        MirTerminator::ReturnVoid => {
            if !matches!(dst_ty, TyKind::Void | TyKind::None) {
                stmts.push(MirStmt::Assign(
                    dst,
                    MirRValue::Use(MirOperand::ConstInt(0)),
                ));
            }
            Some(MirTerminator::Goto(continuation_id))
        }
        MirTerminator::Goto(target) => Some(MirTerminator::Goto(*block_map.get(target)?)),
        MirTerminator::Branch {
            cond,
            then_block,
            else_block,
        } => Some(MirTerminator::Branch {
            cond: remap_operand(cond, local_map),
            then_block: *block_map.get(then_block)?,
            else_block: *block_map.get(else_block)?,
        }),
    }
}

fn inline_cost(func: &MirFunction, info: &FunctionCallGraphInfo) -> usize {
    let stmt_cost = function_statement_count(func);
    let block_cost = func.blocks.len().saturating_mul(3);
    let runtime_cost = func
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| matches!(stmt, MirStmt::Assign(_, MirRValue::RuntimeCall { .. })))
        .count()
        .saturating_mul(2);
    let mut cost = stmt_cost
        .saturating_add(block_cost)
        .saturating_add(runtime_cost)
        .saturating_add(func.sig.params.len())
        .saturating_add(1);
    if info.hints.inline {
        cost = (cost / 2).max(1);
    }
    cost
}

fn remap_stmt(stmt: &MirStmt, local_map: &HashMap<LocalId, LocalId>) -> MirStmt {
    match stmt {
        MirStmt::Assign(dst, rvalue) => {
            MirStmt::Assign(local_map[dst], remap_rvalue(rvalue, local_map))
        }
    }
}

fn remap_rvalue(rvalue: &MirRValue, local_map: &HashMap<LocalId, LocalId>) -> MirRValue {
    match rvalue {
        MirRValue::Use(op) => MirRValue::Use(remap_operand(op, local_map)),
        MirRValue::BinaryOp(op, left, right, ty) => MirRValue::BinaryOp(
            *op,
            remap_operand(left, local_map),
            remap_operand(right, local_map),
            ty.clone(),
        ),
        MirRValue::UnaryOp(op, operand, ty) => {
            MirRValue::UnaryOp(*op, remap_operand(operand, local_map), ty.clone())
        }
        MirRValue::Call { func, args, ret_ty } => MirRValue::Call {
            func: func.clone(),
            args: args
                .iter()
                .map(|arg| remap_operand(arg, local_map))
                .collect(),
            ret_ty: ret_ty.clone(),
        },
        MirRValue::VirtualCall {
            receiver,
            base_class,
            vtable_slot,
            args,
            ret_ty,
        } => MirRValue::VirtualCall {
            receiver: remap_operand(receiver, local_map),
            base_class: base_class.clone(),
            vtable_slot: *vtable_slot,
            args: args
                .iter()
                .map(|arg| remap_operand(arg, local_map))
                .collect(),
            ret_ty: ret_ty.clone(),
        },
        MirRValue::RuntimeCall {
            func,
            args,
            arg_types,
            ret_ty,
        } => MirRValue::RuntimeCall {
            func: func.clone(),
            args: args
                .iter()
                .map(|arg| remap_operand(arg, local_map))
                .collect(),
            arg_types: arg_types.clone(),
            ret_ty: ret_ty.clone(),
        },
        MirRValue::FuncAddr(name) => MirRValue::FuncAddr(name.clone()),
        MirRValue::ClosureCall {
            closure,
            args,
            arg_types,
            ret_ty,
        } => MirRValue::ClosureCall {
            closure: remap_operand(closure, local_map),
            args: args
                .iter()
                .map(|arg| remap_operand(arg, local_map))
                .collect(),
            arg_types: arg_types.clone(),
            ret_ty: ret_ty.clone(),
        },
        MirRValue::PrintInt(op) => MirRValue::PrintInt(remap_operand(op, local_map)),
        MirRValue::PrintFloat(op) => MirRValue::PrintFloat(remap_operand(op, local_map)),
        MirRValue::PrintBool(op) => MirRValue::PrintBool(remap_operand(op, local_map)),
        MirRValue::PrintStr(op) => MirRValue::PrintStr(remap_operand(op, local_map)),
        MirRValue::StrFromInt(op) => MirRValue::StrFromInt(remap_operand(op, local_map)),
        MirRValue::StrFromFloat(op) => MirRValue::StrFromFloat(remap_operand(op, local_map)),
        MirRValue::StrConcat(left, right) => MirRValue::StrConcat(
            remap_operand(left, local_map),
            remap_operand(right, local_map),
        ),
        MirRValue::StringLit(text) => MirRValue::StringLit(text.clone()),
        MirRValue::ImmortalStringLit(text) => MirRValue::ImmortalStringLit(text.clone()),
        MirRValue::StringBuilderAppendLiteral { builder, text } => {
            MirRValue::StringBuilderAppendLiteral {
                builder: remap_operand(builder, local_map),
                text: text.clone(),
            }
        }
        MirRValue::PowInt(left, right) => MirRValue::PowInt(
            remap_operand(left, local_map),
            remap_operand(right, local_map),
        ),
        MirRValue::PowFloat(left, right) => MirRValue::PowFloat(
            remap_operand(left, local_map),
            remap_operand(right, local_map),
        ),
    }
}

fn remap_operand(operand: &MirOperand, local_map: &HashMap<LocalId, LocalId>) -> MirOperand {
    match operand {
        MirOperand::Local(local) => MirOperand::Local(local_map[local]),
        MirOperand::ConstInt(value) => MirOperand::ConstInt(*value),
        MirOperand::ConstFloat(value) => MirOperand::ConstFloat(*value),
        MirOperand::ConstBool(value) => MirOperand::ConstBool(*value),
    }
}

#[cfg(test)]
mod tests {
    use crate::hir::ModuleResolutionContext;
    use crate::mir::opt::{optimize_module, verify_module, OptLevel, OptimizeOptions};
    use crate::mir::MirBuilder;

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

    fn optimize_o2(src: &str) -> MirModule {
        let mut mir = source_to_mir(src);
        optimize_module(&mut mir, OptimizeOptions::new(OptLevel::O2))
            .expect("optimization should succeed");
        verify_module(&mir).expect("optimized MIR should verify");
        mir
    }

    fn function_named<'a>(module: &'a MirModule, name: &str) -> &'a MirFunction {
        module
            .functions
            .iter()
            .find(|func| func.name == name)
            .unwrap_or_else(|| panic!("missing function {}", name))
    }

    fn contains_direct_call(func: &MirFunction, target: &str) -> bool {
        func.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::Call { func, .. }) if func == target
                )
            })
        })
    }

    #[test]
    fn inline_small_leaf_rewrites_arithmetic_helper_calls() {
        let src = r#"
            def func add1(x: Number.int32) -> Number.int32 {
                return x + 1;
            }

            print(add1(4));
        "#;

        let optimized = optimize_o2(src);
        let main = function_named(&optimized, "__talqor_main");
        assert!(!contains_direct_call(main, "add1"));
        let has_print_five = main.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::PrintInt(MirOperand::ConstInt(5)))
                )
            })
        });
        assert!(
            has_print_five,
            "expected call to inline and fold to print(5)"
        );
    }

    #[test]
    fn inline_helpers_handles_nested_helper_chains() {
        let src = r#"
            def func inc(x: Number.int32) -> Number.int32 {
                return x + 1;
            }

            def func add_two(x: Number.int32) -> Number.int32 {
                let a = inc(x);
                return inc(a);
            }

            print(add_two(1));
        "#;

        let optimized = optimize_o2(src);
        let main = function_named(&optimized, "__talqor_main");
        assert!(!contains_direct_call(main, "add_two"));
        let add_two = function_named(&optimized, "add_two");
        assert!(!contains_direct_call(add_two, "inc"));
        let has_print_three = main.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::PrintInt(MirOperand::ConstInt(3)))
                )
            })
        });
        assert!(
            has_print_three,
            "expected nested helper chain to inline down to 3"
        );
    }

    #[test]
    fn inline_helpers_supports_small_multiblock_single_return() {
        let src = r#"
            def func abs_plus_one(x: Number.int32) -> Number.int32 {
                let out = 0;
                if (x < 0) {
                    out = 0 - x;
                } else {
                    out = x;
                }
                return out + 1;
            }

            print(abs_plus_one(-4));
        "#;

        let optimized = optimize_o2(src);
        let main = function_named(&optimized, "__talqor_main");
        assert!(!contains_direct_call(main, "abs_plus_one"));
        let has_print_five = main.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::PrintInt(MirOperand::ConstInt(5)))
                )
            })
        });
        assert!(
            has_print_five,
            "expected multiblock helper to inline and fold to print(5)"
        );
    }

    #[test]
    fn inline_helpers_skips_recursive_functions() {
        let src = r#"
            def func fib(n: Number.int32) -> Number.int32 {
                if (n <= 1) {
                    return n;
                }
                return fib(n - 1) + fib(n - 2);
            }

            print(fib(3));
        "#;

        let optimized = optimize_o2(src);
        let main = function_named(&optimized, "__talqor_main");
        assert!(contains_direct_call(main, "fib"));
    }

    #[test]
    fn inlining_can_be_disabled_for_rollout_debugging() {
        let src = r#"
            def func add1(x: Number.int32) -> Number.int32 {
                return x + 1;
            }

            print(add1(4));
        "#;

        let mut mir = source_to_mir(src);
        let mut options = OptimizeOptions::new(OptLevel::O2);
        options.enable_inlining = false;
        options.enable_ip_specialization = false;
        optimize_module(&mut mir, options).expect("optimization should succeed");
        let main = function_named(&mir, "__talqor_main");
        assert!(contains_direct_call(main, "add1"));
    }

    #[test]
    fn inline_helpers_inlines_cleaned_fixed_layout_leaf_with_moved_pointer_locals() {
        use std::collections::HashSet;

        use crate::mir::MirFuncSig;

        let holder_ty = TyKind::Class("Holder".to_string());
        let list_i64_ty = TyKind::list_of(TyKind::Int64);

        // Cleaned leaf helper `Holder_write_slot(self: Holder, idx: int, val: int) -> void`
        // where pointer locals `%0` (`self`) and `%3` (`self.arr`) have already been marked
        // borrow-only in `moved_locals` by `ArcCleanupPass`.
        let callee = MirFunction {
            name: "Holder_write_slot".to_string(),
            sig: MirFuncSig {
                params: vec![holder_ty.clone(), TyKind::Int64, TyKind::Int64],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "self".to_string(),
                    ty: holder_ty.clone(),
                },
                MirLocal {
                    id: 1,
                    name: "idx".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "val".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "arr".to_string(),
                    ty: list_i64_ty,
                },
                MirLocal {
                    id: 4,
                    name: "sink".to_string(),
                    ty: TyKind::Void,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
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
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_typed_list_store_i64".to_string(),
                            args: vec![
                                MirOperand::Local(3),
                                MirOperand::Local(1),
                                MirOperand::Local(2),
                                MirOperand::ConstInt(2),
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
                ],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::from([0, 3]),
        };

        let caller = MirFunction {
            name: "Holder_driver".to_string(),
            sig: MirFuncSig {
                params: vec![holder_ty.clone()],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "self".to_string(),
                    ty: holder_ty,
                },
                MirLocal {
                    id: 1,
                    name: "call_res".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(
                    1,
                    MirRValue::Call {
                        func: "Holder_write_slot".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(42),
                        ],
                        ret_ty: TyKind::Void,
                    },
                )],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::from([0]),
        };

        let mut module = MirModule {
            functions: vec![callee, caller],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(InlineSmallLeafPass.run(&mut module, &mut ctx).changed);

        let driver = function_named(&module, "Holder_driver");
        assert!(!contains_direct_call(driver, "Holder_write_slot"));
        for local in &driver.locals {
            if crate::codegen::arc_cleanup_tag(&local.ty).is_some() {
                assert!(
                    driver.moved_locals.contains(&local.id),
                    "inlined pointer local %{} ({:?}) must preserve moved_locals ownership",
                    local.id,
                    local.ty
                );
            }
        }

        verify_module(&module).expect("inlined fixed-layout MIR must verify");
        for func in &module.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func)
                .expect("MidMIR lowering must succeed after fixed-layout inlining");
            mid.verify()
                .expect("MidMIR verification must succeed after fixed-layout inlining");
            let low = crate::mir::low::LowFunction::from_mid(&mid)
                .expect("LowMIR lowering must succeed after fixed-layout inlining");
            low.verify()
                .expect("LowMIR verification must succeed after fixed-layout inlining");
        }
    }
}
