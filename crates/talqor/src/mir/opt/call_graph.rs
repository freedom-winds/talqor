use std::collections::{BTreeMap, BTreeSet, HashSet};

use crate::mir::{BlockId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator};

use super::effect::{classify_runtime_call, RuntimeEffect};

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct FunctionOptHints {
    pub hot: bool,
    pub inline: bool,
    pub noinline: bool,
    pub pure: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionEligibility {
    pub eligible: bool,
    pub non_recursive: bool,
    pub non_async: bool,
    pub non_closure: bool,
    pub non_exception_heavy: bool,
    pub excluded_reason: Option<&'static str>,
}

#[derive(Debug, Clone)]
pub struct FunctionCallGraphInfo {
    pub name: String,
    pub direct_call_count: usize,
    pub runtime_call_count: usize,
    pub closure_call_count: usize,
    pub statement_count: usize,
    pub block_count: usize,
    pub return_count: usize,
    pub call_density_per_1000_stmts: usize,
    pub helper_shape: &'static str,
    pub eligibility: FunctionEligibility,
    pub hints: FunctionOptHints,
}

#[derive(Debug, Clone)]
pub struct CallsiteInfo {
    pub caller: String,
    pub callee: String,
    pub block: BlockId,
    pub stmt_idx: usize,
    pub arg_count: usize,
    pub constant_arg_count: usize,
    pub eligible: bool,
    pub excluded_reason: Option<&'static str>,
}

#[derive(Debug, Clone)]
pub struct CallGraph {
    pub functions: BTreeMap<String, FunctionCallGraphInfo>,
    pub edges: BTreeMap<String, BTreeSet<String>>,
    pub recursive_functions: BTreeSet<String>,
    pub callsites: Vec<CallsiteInfo>,
    pub inlineable_callsites_by_caller: BTreeMap<String, usize>,
}

pub fn analyze_call_graph(module: &MirModule) -> CallGraph {
    let function_names = module
        .functions
        .iter()
        .map(|func| func.name.clone())
        .collect::<BTreeSet<_>>();
    let async_constructors = async_constructor_names(module);
    let edges = collect_edges(module, &function_names);
    let recursive_functions = find_recursive_functions(&edges);

    let mut functions = BTreeMap::new();
    for func in &module.functions {
        let info = analyze_function_info(func, &recursive_functions, &async_constructors);
        functions.insert(func.name.clone(), info);
    }

    let mut callsites = Vec::new();
    let mut inlineable_callsites_by_caller = BTreeMap::new();
    for caller in &module.functions {
        for block in &caller.blocks {
            for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
                let MirStmt::Assign(_, MirRValue::Call { func, args, .. }) = stmt else {
                    continue;
                };
                let constant_arg_count = args.iter().filter(|arg| is_constant_arg(arg)).count();
                let (eligible, excluded_reason) = match functions.get(func) {
                    Some(callee) if callee.eligibility.eligible && !callee.hints.noinline => {
                        match callee.helper_shape {
                            "single_block_leaf" | "small_multi_block" => (true, None),
                            _ => (false, Some("callee is not a small helper")),
                        }
                    }
                    Some(callee) => (
                        false,
                        callee
                            .eligibility
                            .excluded_reason
                            .or(Some("callee is not eligible")),
                    ),
                    None => (false, Some("callee is external or missing")),
                };

                if eligible {
                    *inlineable_callsites_by_caller
                        .entry(caller.name.clone())
                        .or_insert(0) += 1;
                }

                callsites.push(CallsiteInfo {
                    caller: caller.name.clone(),
                    callee: func.clone(),
                    block: block.id,
                    stmt_idx,
                    arg_count: args.len(),
                    constant_arg_count,
                    eligible,
                    excluded_reason,
                });
            }
        }
    }

    CallGraph {
        functions,
        edges,
        recursive_functions,
        callsites,
        inlineable_callsites_by_caller,
    }
}

pub(crate) fn function_statement_count(func: &MirFunction) -> usize {
    func.blocks.iter().map(|block| block.stmts.len()).sum()
}

pub(crate) fn function_direct_call_count(func: &MirFunction) -> usize {
    func.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| matches!(stmt, MirStmt::Assign(_, MirRValue::Call { .. })))
        .count()
}

pub(crate) fn function_return_count(func: &MirFunction) -> usize {
    func.blocks
        .iter()
        .filter(|block| {
            matches!(
                block.terminator,
                Some(MirTerminator::Return(_)) | Some(MirTerminator::ReturnVoid)
            )
        })
        .count()
}

pub(crate) fn has_pointer_boundary(func: &MirFunction) -> bool {
    func.locals.iter().any(|local| local.ty.is_pointer())
        || func.sig.params.iter().any(|ty| ty.is_pointer())
        || func.sig.return_ty.is_pointer()
}

pub(crate) fn is_non_raising_inline_runtime_call(func: &str, args: &[MirOperand]) -> bool {
    if classify_runtime_call(func) == RuntimeEffect::Pure {
        return true;
    }
    match func {
        "talqor_intrinsic_list_len_known"
        | "talqor_intrinsic_vector_len_known"
        | "talqor_list_len"
        | "talqor_vec_len"
        | "talqor_str_len"
        | "talqor_str_byte_len" => true,
        "talqor_intrinsic_mem_load_i64" | "talqor_intrinsic_mem_load_f64" => {
            args.len() == 3 && matches!(args.last(), Some(MirOperand::ConstInt(0 | 1)))
        }
        "talqor_intrinsic_mem_store_i64" | "talqor_intrinsic_mem_store_f64" => {
            args.len() == 4 && matches!(args.last(), Some(MirOperand::ConstInt(0 | 1)))
        }
        "talqor_intrinsic_typed_list_load_i64" | "talqor_intrinsic_typed_list_load_f64" => {
            args.len() == 3 && matches!(args.last(), Some(MirOperand::ConstInt(0 | 1 | 2)))
        }
        "talqor_intrinsic_typed_list_store_i64" | "talqor_intrinsic_typed_list_store_f64" => {
            args.len() == 4 && matches!(args.last(), Some(MirOperand::ConstInt(0 | 1 | 2)))
        }
        _ => false,
    }
}

pub(crate) fn has_exception_heavy_path(func: &MirFunction) -> bool {
    func.blocks.iter().any(|block| {
        block.stmts.iter().any(|stmt| match stmt {
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. }) => {
                !is_non_raising_inline_runtime_call(func, args)
                    && matches!(
                        classify_runtime_call(func),
                        RuntimeEffect::MayRaise | RuntimeEffect::Impure
                    )
            }
            MirStmt::Assign(_, MirRValue::ClosureCall { .. } | MirRValue::VirtualCall { .. }) => {
                true
            }
            MirStmt::Assign(_, _) => false,
        })
    })
}

pub(crate) fn async_constructor_names(module: &MirModule) -> HashSet<String> {
    module
        .functions
        .iter()
        .filter_map(|func| func.name.strip_suffix("__resume").map(str::to_string))
        .collect()
}

fn analyze_function_info(
    func: &MirFunction,
    recursive_functions: &BTreeSet<String>,
    async_constructors: &HashSet<String>,
) -> FunctionCallGraphInfo {
    let statement_count = function_statement_count(func);
    let direct_call_count = function_direct_call_count(func);
    let runtime_call_count = func
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| matches!(stmt, MirStmt::Assign(_, MirRValue::RuntimeCall { .. })))
        .count();
    let closure_call_count = func
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| matches!(stmt, MirStmt::Assign(_, MirRValue::ClosureCall { .. })))
        .count();
    let return_count = function_return_count(func);
    let hints = optimizer_hints_for_function(func);
    let eligibility = classify_function_eligibility(
        func,
        recursive_functions.contains(&func.name),
        async_constructors.contains(&func.name),
        hints,
    );
    let helper_shape =
        classify_helper_shape(func, statement_count, direct_call_count, return_count);
    let call_density_per_1000_stmts =
        direct_call_count.saturating_mul(1000) / statement_count.max(1);

    FunctionCallGraphInfo {
        name: func.name.clone(),
        direct_call_count,
        runtime_call_count,
        closure_call_count,
        statement_count,
        block_count: func.blocks.len(),
        return_count,
        call_density_per_1000_stmts,
        helper_shape,
        eligibility,
        hints,
    }
}

fn classify_function_eligibility(
    func: &MirFunction,
    is_recursive: bool,
    is_async_constructor: bool,
    hints: FunctionOptHints,
) -> FunctionEligibility {
    let non_recursive = !is_recursive;
    let non_async = !func.is_async_resume && !is_async_constructor;
    let non_closure = !func.is_closure_body;
    let non_exception_heavy = !has_exception_heavy_path(func);

    let excluded_reason = if hints.noinline {
        Some("noinline internal hint")
    } else if !non_recursive {
        Some("recursive function")
    } else if !non_async {
        Some("async function")
    } else if !non_closure {
        Some("closure body")
    } else if !non_exception_heavy {
        Some("may-raise, impure, or closure-call path")
    } else {
        None
    };

    FunctionEligibility {
        eligible: excluded_reason.is_none(),
        non_recursive,
        non_async,
        non_closure,
        non_exception_heavy,
        excluded_reason,
    }
}

fn classify_helper_shape(
    func: &MirFunction,
    statements: usize,
    direct_calls: usize,
    returns: usize,
) -> &'static str {
    if returns != 1 || direct_calls != 0 {
        return "other";
    }
    if func.blocks.len() == 1 && statements <= 12 {
        return "single_block_leaf";
    }
    if func.blocks.len() <= 10 && statements <= 48 {
        return "small_multi_block";
    }
    "other"
}

fn optimizer_hints_for_function(func: &MirFunction) -> FunctionOptHints {
    let mut hints = FunctionOptHints {
        noinline: func.name == "__talqor_main" || func.is_async_resume || func.is_closure_body,
        inline: func.name.contains("__spec_"),
        hot: func.name == "__talqor_main" || func.name.contains("__spec_"),
        pure: is_pure_helper_body(func),
    };

    if hints.pure && function_statement_count(func) <= 8 && !has_pointer_boundary(func) {
        hints.inline = true;
    }

    hints
}

fn is_pure_helper_body(func: &MirFunction) -> bool {
    if has_pointer_boundary(func) {
        return false;
    }

    func.blocks.iter().all(|block| {
        block.stmts.iter().all(|stmt| match stmt {
            MirStmt::Assign(_, rvalue) => match rvalue {
                MirRValue::Use(_)
                | MirRValue::BinaryOp(_, _, _, _)
                | MirRValue::UnaryOp(_, _, _)
                | MirRValue::FuncAddr(_)
                | MirRValue::PowInt(_, _)
                | MirRValue::PowFloat(_, _) => true,
                MirRValue::RuntimeCall { func, .. } => {
                    classify_runtime_call(func) == RuntimeEffect::Pure
                }
                MirRValue::Call { .. }
                | MirRValue::ClosureCall { .. }
                | MirRValue::VirtualCall { .. }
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
            },
        })
    })
}

fn collect_edges(
    module: &MirModule,
    function_names: &BTreeSet<String>,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut edges = BTreeMap::new();

    for func in &module.functions {
        let mut callees = BTreeSet::new();
        for block in &func.blocks {
            for stmt in &block.stmts {
                if let MirStmt::Assign(_, MirRValue::Call { func, .. }) = stmt {
                    if function_names.contains(func) {
                        callees.insert(func.clone());
                    }
                }
            }
        }
        edges.insert(func.name.clone(), callees);
    }

    edges
}

fn find_recursive_functions(edges: &BTreeMap<String, BTreeSet<String>>) -> BTreeSet<String> {
    let mut recursive = BTreeSet::new();

    for name in edges.keys() {
        let mut stack = edges
            .get(name)
            .into_iter()
            .flat_map(|callees| callees.iter().cloned())
            .collect::<Vec<_>>();
        let mut seen = HashSet::new();
        while let Some(next) = stack.pop() {
            if next == *name {
                recursive.insert(name.clone());
                break;
            }
            if !seen.insert(next.clone()) {
                continue;
            }
            if let Some(callees) = edges.get(&next) {
                stack.extend(callees.iter().cloned());
            }
        }
    }

    recursive
}

fn is_constant_arg(arg: &MirOperand) -> bool {
    matches!(
        arg,
        MirOperand::ConstInt(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_)
    )
}
