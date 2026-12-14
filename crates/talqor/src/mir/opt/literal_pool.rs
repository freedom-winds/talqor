use std::collections::BTreeMap;

use crate::hir::TyKind;
use crate::mir::{MirLocal, MirModule, MirOperand, MirRValue, MirStmt};

use super::pass::{MirPass, PassContext, PassResult};

/// Function-level immutable literal pool. Each distinct literal is created in
/// the entry block and every original use becomes an opaque handle load. This
/// guarantees zero literal construction calls in loop bodies in both backends.
#[derive(Debug, Default)]
pub struct LiteralPoolPass;

impl MirPass for LiteralPoolPass {
    fn name(&self) -> &'static str {
        "literal_pool"
    }

    fn run(&self, module: &mut MirModule, _ctx: &mut PassContext) -> PassResult {
        let changed = module
            .functions
            .iter_mut()
            .fold(false, |changed, function| {
                let mut literals = BTreeMap::<String, u32>::new();
                for block in &function.blocks {
                    for stmt in &block.stmts {
                        let MirStmt::Assign(_, MirRValue::StringLit(text)) = stmt else {
                            continue;
                        };
                        if !literals.contains_key(text) {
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
                        *rvalue = MirRValue::Use(MirOperand::Local(literals[text]));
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
}
