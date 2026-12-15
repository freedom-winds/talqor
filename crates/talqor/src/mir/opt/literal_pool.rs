use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use crate::hir::TyKind;
use crate::mir::{BlockId, MirFunction, MirLocal, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator};

use super::pass::{MirPass, PassContext, PassResult};

/// Function-level immutable literal pool. Each distinct literal that either
/// executes inside a CFG loop or appears at multiple sites in the function is
/// created in the entry block and every original use becomes an opaque handle
/// load. Single-use literals in acyclic blocks (such as cold `raise "..."`
/// error guards) stay in place so normal calls pay zero entry cost.
#[derive(Debug, Default)]
pub struct LiteralPoolPass;

fn cyclic_blocks_in_function(function: &MirFunction) -> HashSet<BlockId> {
    let mut succs: HashMap<BlockId, Vec<BlockId>> = HashMap::with_capacity(function.blocks.len());
    for block in &function.blocks {
        let targets = match block.terminator.as_ref() {
            Some(MirTerminator::Goto(target)) => vec![*target],
            Some(MirTerminator::Branch {
                then_block,
                else_block,
                ..
            }) => {
                if then_block == else_block {
                    vec![*then_block]
                } else {
                    vec![*then_block, *else_block]
                }
            }
            Some(MirTerminator::Return(_)) | Some(MirTerminator::ReturnVoid) | None => Vec::new(),
        };
        succs.insert(block.id, targets);
    }

    let mut cyclic = HashSet::new();
    for block in &function.blocks {
        let start = block.id;
        let mut visited = HashSet::new();
        let mut queue = VecDeque::new();
        if let Some(first_step) = succs.get(&start) {
            for &next in first_step {
                if visited.insert(next) {
                    queue.push_back(next);
                }
            }
        }
        while let Some(curr) = queue.pop_front() {
            if curr == start {
                cyclic.insert(start);
                break;
            }
            if let Some(neighbors) = succs.get(&curr) {
                for &next in neighbors {
                    if visited.insert(next) {
                        queue.push_back(next);
                    }
                }
            }
        }
    }
    cyclic
}

impl MirPass for LiteralPoolPass {
    fn name(&self) -> &'static str {
        "literal_pool"
    }

    fn run(&self, module: &mut MirModule, _ctx: &mut PassContext) -> PassResult {
        let changed = module
            .functions
            .iter_mut()
            .fold(false, |changed, function| {
                if function.blocks.is_empty() {
                    return changed;
                }
                let cyclic_blocks = cyclic_blocks_in_function(function);
                let mut counts = HashMap::<String, usize>::new();
                let mut in_loop = HashSet::<String>::new();
                for block in &function.blocks {
                    let block_is_cyclic = cyclic_blocks.contains(&block.id);
                    for stmt in &block.stmts {
                        let MirStmt::Assign(_, MirRValue::StringLit(text)) = stmt else {
                            continue;
                        };
                        *counts.entry(text.clone()).or_insert(0) += 1;
                        if block_is_cyclic {
                            in_loop.insert(text.clone());
                        }
                    }
                }

                let mut literals = BTreeMap::<String, u32>::new();
                for block in &function.blocks {
                    for stmt in &block.stmts {
                        let MirStmt::Assign(_, MirRValue::StringLit(text)) = stmt else {
                            continue;
                        };
                        let should_pool =
                            in_loop.contains(text) || counts.get(text).copied().unwrap_or(0) >= 2;
                        if should_pool && !literals.contains_key(text) {
                            let local = function.locals.len() as u32 + literals.len() as u32;
                            literals.insert(text.clone(), local);
                        }
                    }
                }
                if literals.is_empty() {
                    return changed;
                }

                let mut pool_locals = literals.values().copied().collect::<Vec<_>>();
                pool_locals.sort_unstable();
                for local in pool_locals {
                    function.locals.push(MirLocal {
                        id: local,
                        name: format!("_immortal_lit_{}", local),
                        ty: TyKind::String,
                    });
                }
                for block in &mut function.blocks {
                    for stmt in &mut block.stmts {
                        let MirStmt::Assign(_, rvalue) = stmt;
                        let MirRValue::StringLit(text) = rvalue else {
                            continue;
                        };
                        if let Some(&pooled_local) = literals.get(text) {
                            *rvalue = MirRValue::Use(MirOperand::Local(pooled_local));
                        }
                    }
                }
                let prefix = literals
                    .into_iter()
                    .map(|(text, local)| MirStmt::Assign(local, MirRValue::ImmortalStringLit(text)))
                    .collect::<Vec<_>>();
                function.blocks[0].stmts.splice(0..0, prefix);
                true
            });
        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::mir::opt::{MirPass, OptLevel};
    use crate::mir::{MirBlock, MirFuncSig, MirFunction, MirTerminator};

    use super::*;

    #[test]
    fn hoists_and_deduplicates_literals_out_of_loop_blocks() {
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "literal_loop".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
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
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![
                            MirStmt::Assign(0, MirRValue::StringLit("hot".to_string())),
                            MirStmt::Assign(1, MirRValue::StringLit("hot".to_string())),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };
        let mut context = PassContext::new(OptLevel::O2);
        assert!(LiteralPoolPass.run(&mut module, &mut context).changed);
        assert_eq!(module.functions[0].blocks[0].stmts.len(), 1);
        assert!(module.functions[0].blocks[1].stmts.iter().all(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::Use(MirOperand::Local(2)))
            )
        }));
    }

    #[test]
    fn does_not_speculatively_hoist_single_use_acyclic_cold_branch_literal() {
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "cold_guard".to_string(),
                sig: MirFuncSig {
                    params: vec![TyKind::Bool],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "cond".to_string(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 1,
                        name: "err".to_string(),
                        ty: TyKind::String,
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
                        stmts: vec![MirStmt::Assign(
                            1,
                            MirRValue::StringLit("cold error message".to_string()),
                        )],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };
        let mut context = PassContext::new(OptLevel::O2);
        assert!(!LiteralPoolPass.run(&mut module, &mut context).changed);
        assert!(module.functions[0].blocks[0].stmts.is_empty());
        assert!(matches!(
            &module.functions[0].blocks[1].stmts[0],
            MirStmt::Assign(1, MirRValue::StringLit(s)) if s == "cold error message"
        ));
    }
}
