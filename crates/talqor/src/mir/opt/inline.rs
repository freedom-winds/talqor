use std::collections::{HashMap, HashSet};

use crate::mir::{
    LocalId, MirFunction, MirLocal, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator,
};

use super::effect::{classify_runtime_call, RuntimeEffect};
use super::pass::{MirPass, PassContext, PassResult};

const DEFAULT_INLINE_STMT_LIMIT: usize = 8;
const DEFAULT_INLINE_BUDGET: usize = 96;

#[derive(Debug, Default)]
pub struct InlineSmallLeafPass;

impl MirPass for InlineSmallLeafPass {
    fn name(&self) -> &'static str {
        "inline_small_leaf"
    }

    fn run(&self, module: &mut MirModule, _ctx: &mut PassContext) -> PassResult {
        let changed =
            inline_small_leaf_functions(module, DEFAULT_INLINE_STMT_LIMIT, DEFAULT_INLINE_BUDGET);
        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

fn inline_small_leaf_functions(
    module: &mut MirModule,
    stmt_limit: usize,
    mut budget: usize,
) -> bool {
    let mut changed = false;

    while budget > 0 {
        let Some(site) = find_inline_site(module, stmt_limit, budget) else {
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

#[derive(Debug, Clone)]
struct InlineSite {
    caller_idx: usize,
    block_idx: usize,
    stmt_idx: usize,
    dst: LocalId,
    callee: MirFunction,
    args: Vec<MirOperand>,
}

fn find_inline_site(module: &MirModule, stmt_limit: usize, budget: usize) -> Option<InlineSite> {
    let candidates = build_inline_candidates(module, stmt_limit);

    for (caller_idx, caller) in module.functions.iter().enumerate() {
        for (block_idx, block) in caller.blocks.iter().enumerate() {
            for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
                let MirStmt::Assign(dst, MirRValue::Call { func, args, .. }) = stmt else {
                    continue;
                };
                let Some(callee) = candidates.get(func) else {
                    continue;
                };
                let cost = inline_cost(callee, args.len());
                if cost > budget {
                    continue;
                }
                return Some(InlineSite {
                    caller_idx,
                    block_idx,
                    stmt_idx,
                    dst: *dst,
                    callee: callee.clone(),
                    args: args.clone(),
                });
            }
        }
    }

    None
}

fn build_inline_candidates(module: &MirModule, stmt_limit: usize) -> HashMap<String, MirFunction> {
    let recursive = recursive_functions(module);
    let async_constructor_names = async_constructor_names(module);
    let mut candidates = HashMap::new();

    for func in &module.functions {
        if recursive.contains(&func.name) {
            continue;
        }
        if async_constructor_names.contains(&func.name) {
            continue;
        }
        if is_inline_candidate(func, stmt_limit) {
            candidates.insert(func.name.clone(), func.clone());
        }
    }

    candidates
}

fn apply_inline_site(module: &mut MirModule, site: &InlineSite) -> usize {
    let caller = &mut module.functions[site.caller_idx];
    let Some(callee_block) = site.callee.blocks.first() else {
        return 0;
    };

    let inline_seed = caller.locals.len();
    let mut local_map = HashMap::new();
    for local in &site.callee.locals {
        let new_id = caller.locals.len() as LocalId;
        caller.locals.push(MirLocal {
            id: new_id,
            name: format!("__inl{}_{}_{}", inline_seed, site.callee.name, local.name),
            ty: local.ty,
        });
        local_map.insert(local.id, new_id);
        if site.callee.moved_locals.contains(&local.id) {
            caller.moved_locals.insert(new_id);
        }
    }

    let mut replacement = Vec::new();
    for (param_idx, arg) in site.args.iter().enumerate() {
        let param_local = site.callee.locals[param_idx].id;
        let remapped_param = local_map[&param_local];
        replacement.push(MirStmt::Assign(remapped_param, MirRValue::Use(arg.clone())));
    }

    for stmt in &callee_block.stmts {
        replacement.push(remap_stmt(stmt, &local_map));
    }

    match callee_block.terminator.as_ref() {
        Some(MirTerminator::Return(op)) => {
            replacement.push(MirStmt::Assign(
                site.dst,
                MirRValue::Use(remap_operand(op, &local_map)),
            ));
        }
        Some(MirTerminator::ReturnVoid) | None => {
            replacement.push(MirStmt::Assign(
                site.dst,
                MirRValue::Use(MirOperand::ConstInt(0)),
            ));
        }
        Some(MirTerminator::Goto(_)) | Some(MirTerminator::Branch { .. }) => {
            return 0;
        }
    }

    caller.blocks[site.block_idx]
        .stmts
        .splice(site.stmt_idx..site.stmt_idx + 1, replacement);

    inline_cost(&site.callee, site.args.len())
}

fn is_inline_candidate(func: &MirFunction, stmt_limit: usize) -> bool {
    if func.name == "__talqor_main" || func.is_closure_body || func.is_async_resume {
        return false;
    }
    if func.blocks.len() != 1 {
        return false;
    }
    if func.blocks[0].stmts.len() > stmt_limit {
        return false;
    }
    if func.locals.iter().any(|local| local.ty.is_pointer()) {
        return false;
    }
    if !func.sig.params.iter().all(|ty| !ty.is_pointer()) {
        return false;
    }
    if func.sig.return_ty.is_pointer() {
        return false;
    }
    if !matches!(
        func.blocks[0].terminator,
        Some(MirTerminator::Return(_)) | Some(MirTerminator::ReturnVoid)
    ) {
        return false;
    }

    func.blocks[0]
        .stmts
        .iter()
        .all(|stmt| matches_supported_inline_stmt(stmt))
}

fn matches_supported_inline_stmt(stmt: &MirStmt) -> bool {
    match stmt {
        MirStmt::Assign(_, rvalue) => matches_supported_inline_rvalue(rvalue),
    }
}

fn matches_supported_inline_rvalue(rvalue: &MirRValue) -> bool {
    match rvalue {
        MirRValue::Use(_)
        | MirRValue::BinaryOp(_, _, _, _)
        | MirRValue::UnaryOp(_, _, _)
        | MirRValue::FuncAddr(_)
        | MirRValue::PowInt(_, _)
        | MirRValue::PowFloat(_, _) => true,
        MirRValue::RuntimeCall { func, .. } => classify_runtime_call(func) == RuntimeEffect::Pure,
        MirRValue::Call { .. }
        | MirRValue::ClosureCall { .. }
        | MirRValue::PrintInt(_)
        | MirRValue::PrintFloat(_)
        | MirRValue::PrintBool(_)
        | MirRValue::PrintStr(_)
        | MirRValue::StrFromInt(_)
        | MirRValue::StrFromFloat(_)
        | MirRValue::StrConcat(_, _)
        | MirRValue::StringLit(_) => false,
    }
}

fn recursive_functions(module: &MirModule) -> HashSet<String> {
    let name_to_idx = module
        .functions
        .iter()
        .enumerate()
        .map(|(idx, func)| (func.name.clone(), idx))
        .collect::<HashMap<_, _>>();

    let edges = module
        .functions
        .iter()
        .map(|func| function_calls(func, &name_to_idx))
        .collect::<Vec<_>>();

    let mut recursive = HashSet::new();
    for (idx, func) in module.functions.iter().enumerate() {
        let mut stack = edges[idx].clone();
        let mut seen = HashSet::new();
        while let Some(next) = stack.pop() {
            if !seen.insert(next) {
                continue;
            }
            if next == idx {
                recursive.insert(func.name.clone());
                break;
            }
            stack.extend(edges[next].iter().copied());
        }
    }

    recursive
}

fn function_calls(func: &MirFunction, name_to_idx: &HashMap<String, usize>) -> Vec<usize> {
    let mut calls = Vec::new();
    for block in &func.blocks {
        for stmt in &block.stmts {
            if let MirStmt::Assign(_, MirRValue::Call { func, .. }) = stmt {
                if let Some(idx) = name_to_idx.get(func) {
                    calls.push(*idx);
                }
            }
        }
    }
    calls
}

fn async_constructor_names(module: &MirModule) -> HashSet<String> {
    module
        .functions
        .iter()
        .filter_map(|func| func.name.strip_suffix("__resume").map(str::to_string))
        .collect()
}

fn inline_cost(callee: &MirFunction, arg_count: usize) -> usize {
    callee.blocks[0].stmts.len() + arg_count + 1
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
            *ty,
        ),
        MirRValue::UnaryOp(op, operand, ty) => {
            MirRValue::UnaryOp(*op, remap_operand(operand, local_map), *ty)
        }
        MirRValue::Call { func, args, ret_ty } => MirRValue::Call {
            func: func.clone(),
            args: args
                .iter()
                .map(|arg| remap_operand(arg, local_map))
                .collect(),
            ret_ty: *ret_ty,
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
            ret_ty: *ret_ty,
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
            ret_ty: *ret_ty,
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
    use crate::mir::MirBuilder;

    use super::*;
    use crate::mir::opt::{optimize_module, OptLevel, OptimizeOptions};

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
    fn inline_small_leaf_handles_nested_helper_chains() {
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
    fn inline_small_leaf_skips_recursive_functions() {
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
}
