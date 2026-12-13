use std::collections::{BTreeMap, BTreeSet};

use crate::mir::{MirFunction, MirModule, MirOperand, MirRValue, MirStmt};

use super::call_graph::{
    analyze_call_graph, function_statement_count, has_pointer_boundary, FunctionCallGraphInfo,
};
use super::pass::{MirPass, OptLevel, PassContext, PassResult};

const MAX_SPECIALIZED_CLONES_PER_MODULE: usize = 32;
const MAX_SPECIALIZED_BODY_STMTS: usize = 40;
const MAX_SPECIALIZED_BODY_BLOCKS: usize = 8;
const MAX_CONST_ARGS_PER_CLONE: usize = 2;

#[derive(Debug, Default)]
pub struct ArgSpecializationPass;

impl MirPass for ArgSpecializationPass {
    fn name(&self) -> &'static str {
        "arg_specialization"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_ip_specialization {
            return PassResult::unchanged();
        }

        if specialize_constant_args(module) {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum ConstArg {
    Int(i64),
    Bool(bool),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct SpecializationKey {
    callee: String,
    args: Vec<Option<ConstArg>>,
}

#[derive(Debug, Clone)]
struct RewriteSite {
    caller_idx: usize,
    block_idx: usize,
    stmt_idx: usize,
    key: SpecializationKey,
}

fn specialize_constant_args(module: &mut MirModule) -> bool {
    let call_graph = analyze_call_graph(module);
    let name_to_idx = module
        .functions
        .iter()
        .enumerate()
        .map(|(idx, func)| (func.name.clone(), idx))
        .collect::<BTreeMap<_, _>>();

    let mut rewrite_sites = Vec::new();
    let mut needed = BTreeSet::<SpecializationKey>::new();

    for (caller_idx, caller) in module.functions.iter().enumerate() {
        for (block_idx, block) in caller.blocks.iter().enumerate() {
            for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
                let MirStmt::Assign(_, MirRValue::Call { func, args, .. }) = stmt else {
                    continue;
                };
                if func.contains("__spec_") {
                    continue;
                }
                let Some(&callee_idx) = name_to_idx.get(func) else {
                    continue;
                };
                let callee = &module.functions[callee_idx];
                let Some(info) = call_graph.functions.get(func) else {
                    continue;
                };
                if !is_specializable(callee, info) {
                    continue;
                }
                let Some(key) = specialization_key(func, args) else {
                    continue;
                };
                if needed.len() >= MAX_SPECIALIZED_CLONES_PER_MODULE && !needed.contains(&key) {
                    continue;
                }
                needed.insert(key.clone());
                rewrite_sites.push(RewriteSite {
                    caller_idx,
                    block_idx,
                    stmt_idx,
                    key,
                });
            }
        }
    }

    if needed.is_empty() {
        return false;
    }

    let mut clone_names = BTreeMap::<SpecializationKey, String>::new();
    for key in needed {
        let Some(&callee_idx) = name_to_idx.get(&key.callee) else {
            continue;
        };
        let callee = module.functions[callee_idx].clone();
        let clone_name = clone_name_for_key(&key, clone_names.len());
        let clone = build_specialized_clone(&callee, &key, &clone_name);
        clone_names.insert(key, clone_name);
        module.functions.push(clone);
    }

    let mut changed = false;
    for site in rewrite_sites {
        let Some(clone_name) = clone_names.get(&site.key) else {
            continue;
        };
        let Some(caller) = module.functions.get_mut(site.caller_idx) else {
            continue;
        };
        let Some(block) = caller.blocks.get_mut(site.block_idx) else {
            continue;
        };
        let Some(MirStmt::Assign(_, MirRValue::Call { func, .. })) =
            block.stmts.get_mut(site.stmt_idx)
        else {
            continue;
        };
        if func == &site.key.callee {
            *func = clone_name.clone();
            changed = true;
        }
    }

    changed
}

fn is_specializable(func: &MirFunction, info: &FunctionCallGraphInfo) -> bool {
    info.eligibility.eligible
        && !info.hints.noinline
        && !has_pointer_boundary(func)
        && !func.name.contains("__spec_")
        && func.name != "__talqor_main"
        && func.blocks.len() <= MAX_SPECIALIZED_BODY_BLOCKS
        && function_statement_count(func) <= MAX_SPECIALIZED_BODY_STMTS
}

fn specialization_key(callee: &str, args: &[MirOperand]) -> Option<SpecializationKey> {
    let mut const_count = 0usize;
    let mut key_args = Vec::with_capacity(args.len());

    for arg in args {
        let const_arg = match arg {
            MirOperand::ConstBool(value) => Some(ConstArg::Bool(*value)),
            MirOperand::ConstInt(value) if (-16..=16).contains(value) => Some(ConstArg::Int(*value)),
            MirOperand::ConstInt(_) | MirOperand::ConstFloat(_) | MirOperand::Local(_) => None,
        };

        if const_arg.is_some() {
            const_count += 1;
        }
        if const_count > MAX_CONST_ARGS_PER_CLONE {
            return None;
        }
        key_args.push(const_arg);
    }

    if const_count == 0 {
        return None;
    }

    Some(SpecializationKey {
        callee: callee.to_string(),
        args: key_args,
    })
}

fn build_specialized_clone(
    callee: &MirFunction,
    key: &SpecializationKey,
    clone_name: &str,
) -> MirFunction {
    let mut clone = callee.clone();
    clone.name = clone_name.to_string();

    let mut prefix = Vec::new();
    for (param_idx, const_arg) in key.args.iter().enumerate() {
        let Some(const_arg) = const_arg else {
            continue;
        };
        let Some(local) = clone.locals.get(param_idx) else {
            continue;
        };
        prefix.push(MirStmt::Assign(
            local.id,
            MirRValue::Use(match const_arg {
                ConstArg::Int(value) => MirOperand::ConstInt(*value),
                ConstArg::Bool(value) => MirOperand::ConstBool(*value),
            }),
        ));
    }

    if let Some(entry) = clone.blocks.first_mut() {
        entry.stmts.splice(0..0, prefix);
    }

    clone
}

fn clone_name_for_key(key: &SpecializationKey, ordinal: usize) -> String {
    let mut name = format!("{}__spec_{}", key.callee, ordinal);
    for (idx, arg) in key.args.iter().enumerate() {
        match arg {
            Some(ConstArg::Int(value)) if *value < 0 => {
                name.push_str(&format!("_a{}_n{}", idx, value.unsigned_abs()));
            }
            Some(ConstArg::Int(value)) => {
                name.push_str(&format!("_a{}_i{}", idx, value));
            }
            Some(ConstArg::Bool(value)) => {
                name.push_str(&format!("_a{}_b{}", idx, if *value { 1 } else { 0 }));
            }
            None => {}
        }
    }
    name
}

#[cfg(test)]
mod tests {
    use crate::hir::ModuleResolutionContext;
    use crate::mir::opt::{optimize_module, verify_module, OptLevel, OptimizeOptions};
    use crate::mir::{MirBuilder, MirModule};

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

    #[test]
    fn constant_bool_callsite_gets_specialized_clone() {
        let src = r#"
            def func choose(x: Number.int32, flag: Const.bool) -> Number.int32 {
                let out = 0;
                if (flag) {
                    out = x + 1;
                } else {
                    out = x + 2;
                }
                return out;
            }

            print(choose(4, true));
        "#;

        let optimized = optimize_o2(src);
        assert!(optimized
            .functions
            .iter()
            .any(|func| func.name.starts_with("choose__spec_")));
    }

    #[test]
    fn specialization_can_be_disabled_for_rollout_debugging() {
        let src = r#"
            def func choose(x: Number.int32, flag: Const.bool) -> Number.int32 {
                if (flag) {
                    return x + 1;
                }
                return x + 2;
            }

            print(choose(4, true));
        "#;

        let mut mir = source_to_mir(src);
        let mut options = OptimizeOptions::new(OptLevel::O2);
        options.enable_ip_specialization = false;
        optimize_module(&mut mir, options).expect("optimization should succeed");
        assert!(!mir
            .functions
            .iter()
            .any(|func| func.name.starts_with("choose__spec_")));
    }

    #[test]
    fn specialization_handles_i64_min_argument_without_overflow() {
        use super::{clone_name_for_key, specialization_key, ConstArg, SpecializationKey};
        use crate::mir::MirOperand;

        assert_eq!(
            specialization_key("callee", &[MirOperand::ConstInt(i64::MIN)]),
            None
        );
        assert_eq!(
            specialization_key(
                "callee",
                &[MirOperand::ConstInt(i64::MIN), MirOperand::ConstBool(true)]
            ),
            Some(SpecializationKey {
                callee: "callee".to_string(),
                args: vec![None, Some(ConstArg::Bool(true))],
            })
        );
        let key = SpecializationKey {
            callee: "callee".to_string(),
            args: vec![Some(ConstArg::Int(i64::MIN))],
        };
        assert_eq!(
            clone_name_for_key(&key, 0),
            format!("callee__spec_0_a0_n{}", i64::MIN.unsigned_abs())
        );
    }
}
