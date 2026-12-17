use std::collections::{HashSet, VecDeque};

use crate::mir::{BlockId, MirFunction, MirModule, MirOperand, MirTerminator};

use super::pass::{MirPass, PassContext, PassResult};

#[derive(Debug, Default)]
pub struct CfgSimplifyPass;

impl MirPass for CfgSimplifyPass {
    fn name(&self) -> &'static str {
        "cfg_simplify"
    }

    fn run(&self, module: &mut MirModule, _ctx: &mut PassContext) -> PassResult {
        let mut changed = false;
        for func in &mut module.functions {
            changed |= simplify_function(func);
        }
        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

fn simplify_function(func: &mut MirFunction) -> bool {
    let mut changed = false;

    loop {
        let mut round_changed = false;
        round_changed |= simplify_edges(func);
        round_changed |= merge_one_trivial_block(func);
        round_changed |= remove_unreachable_blocks(func);

        if !round_changed {
            break;
        }

        changed = true;
    }

    changed
}

fn simplify_edges(func: &mut MirFunction) -> bool {
    let mut changed = false;

    for idx in 0..func.blocks.len() {
        let Some(term) = func.blocks[idx].terminator.clone() else {
            continue;
        };

        let new_term = match term.clone() {
            MirTerminator::Goto(target) => {
                MirTerminator::Goto(resolve_passthrough_target(target, &func.blocks))
            }
            MirTerminator::Branch {
                cond,
                then_block,
                else_block,
            } => {
                let then_block = resolve_passthrough_target(then_block, &func.blocks);
                let else_block = resolve_passthrough_target(else_block, &func.blocks);

                if let Some(target) = fold_constant_branch(&cond, then_block, else_block) {
                    MirTerminator::Goto(target)
                } else if then_block == else_block {
                    MirTerminator::Goto(then_block)
                } else {
                    MirTerminator::Branch {
                        cond,
                        then_block,
                        else_block,
                    }
                }
            }
            other => other,
        };

        if new_term != term {
            func.blocks[idx].terminator = Some(new_term);
            changed = true;
        }
    }

    changed
}

fn merge_one_trivial_block(func: &mut MirFunction) -> bool {
    let predecessors = predecessor_lists(func);

    for source_idx in 0..func.blocks.len() {
        let Some(MirTerminator::Goto(target)) = func.blocks[source_idx].terminator.clone() else {
            continue;
        };
        let target_idx = target as usize;
        if source_idx == target_idx || target_idx >= func.blocks.len() {
            continue;
        }
        if predecessors[target_idx].len() != 1
            || predecessors[target_idx][0] != source_idx as BlockId
        {
            continue;
        }

        let target_block = func.blocks[target_idx].clone();
        func.blocks[source_idx].stmts.extend(target_block.stmts);
        func.blocks[source_idx].terminator = target_block.terminator;
        rebuild_without_block(func, target_idx);
        return true;
    }

    false
}

fn remove_unreachable_blocks(func: &mut MirFunction) -> bool {
    if func.blocks.is_empty() {
        return false;
    }

    let mut reachable = vec![false; func.blocks.len()];
    let mut queue = VecDeque::from([0usize]);

    while let Some(block_idx) = queue.pop_front() {
        if block_idx >= func.blocks.len() || reachable[block_idx] {
            continue;
        }
        reachable[block_idx] = true;

        let Some(term) = func.blocks[block_idx].terminator.as_ref() else {
            continue;
        };
        match term {
            MirTerminator::Goto(target) => queue.push_back(*target as usize),
            MirTerminator::Branch {
                then_block,
                else_block,
                ..
            } => {
                queue.push_back(*then_block as usize);
                queue.push_back(*else_block as usize);
            }
            MirTerminator::Return(_) | MirTerminator::ReturnVoid => {}
        }
    }

    if reachable.iter().all(|is_reachable| *is_reachable) {
        return false;
    }

    let mut remap = vec![None; func.blocks.len()];
    let mut new_blocks = Vec::with_capacity(func.blocks.len());
    for (old_idx, mut block) in std::mem::take(&mut func.blocks).into_iter().enumerate() {
        if !reachable[old_idx] {
            continue;
        }
        let new_id = new_blocks.len() as BlockId;
        remap[old_idx] = Some(new_id);
        block.id = new_id;
        new_blocks.push(block);
    }

    remap_block_targets(&mut new_blocks, &remap);
    func.blocks = new_blocks;
    true
}

fn predecessor_lists(func: &MirFunction) -> Vec<Vec<BlockId>> {
    let mut predecessors = vec![Vec::new(); func.blocks.len()];

    for block in &func.blocks {
        let Some(term) = block.terminator.as_ref() else {
            continue;
        };
        match term {
            MirTerminator::Goto(target) => {
                if let Some(preds) = predecessors.get_mut(*target as usize) {
                    preds.push(block.id);
                }
            }
            MirTerminator::Branch {
                then_block,
                else_block,
                ..
            } => {
                if let Some(preds) = predecessors.get_mut(*then_block as usize) {
                    preds.push(block.id);
                }
                if let Some(preds) = predecessors.get_mut(*else_block as usize) {
                    preds.push(block.id);
                }
            }
            MirTerminator::Return(_) | MirTerminator::ReturnVoid => {}
        }
    }

    predecessors
}

fn rebuild_without_block(func: &mut MirFunction, removed_idx: usize) {
    let mut remap = vec![None; func.blocks.len()];
    let mut new_blocks = Vec::with_capacity(func.blocks.len().saturating_sub(1));

    for (old_idx, mut block) in std::mem::take(&mut func.blocks).into_iter().enumerate() {
        if old_idx == removed_idx {
            continue;
        }
        let new_id = new_blocks.len() as BlockId;
        remap[old_idx] = Some(new_id);
        block.id = new_id;
        new_blocks.push(block);
    }

    remap_block_targets(&mut new_blocks, &remap);
    func.blocks = new_blocks;
}

fn remap_block_targets(blocks: &mut [crate::mir::MirBlock], remap: &[Option<BlockId>]) {
    for block in blocks {
        let Some(term) = block.terminator.as_mut() else {
            continue;
        };
        match term {
            MirTerminator::Goto(target) => {
                *target = remap[*target as usize].expect("missing goto target after CFG rewrite");
            }
            MirTerminator::Branch {
                then_block,
                else_block,
                ..
            } => {
                *then_block =
                    remap[*then_block as usize].expect("missing then target after CFG rewrite");
                *else_block =
                    remap[*else_block as usize].expect("missing else target after CFG rewrite");
            }
            MirTerminator::Return(_) | MirTerminator::ReturnVoid => {}
        }
    }
}

fn resolve_passthrough_target(start: BlockId, blocks: &[crate::mir::MirBlock]) -> BlockId {
    let mut current = start;
    let mut seen = HashSet::new();

    while seen.insert(current) {
        let Some(block) = blocks.get(current as usize) else {
            break;
        };
        if !block.stmts.is_empty() {
            break;
        }
        match block.terminator.as_ref() {
            Some(MirTerminator::Goto(next)) if *next != current => current = *next,
            _ => break,
        }
    }

    current
}

fn fold_constant_branch(
    cond: &MirOperand,
    then_block: BlockId,
    else_block: BlockId,
) -> Option<BlockId> {
    let take_then = match cond {
        MirOperand::ConstBool(value) => *value,
        MirOperand::ConstInt(value) => *value != 0,
        // Never fold float branch conditions (e.g. NaN != 0.0): backends expect
        // integer/boolean conditions and MidVerifier/LowVerifier reject floats.
        MirOperand::ConstFloat(_) | MirOperand::Local(_) => return None,
    };

    Some(if take_then { then_block } else { else_block })
}

#[cfg(test)]
mod tests {
    use crate::hir::ModuleResolutionContext;
    use crate::mir::MirBuilder;

    use super::*;
    use crate::mir::opt::verify_module;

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

    fn run_cfg_only(src: &str) -> MirModule {
        let mut mir = source_to_mir(src);
        let pass = CfgSimplifyPass;
        let mut ctx = PassContext::new(crate::mir::opt::OptLevel::O1);
        let _ = pass.run(&mut mir, &mut ctx);
        verify_module(&mir).expect("cfg_simplify produced invalid MIR");
        mir
    }

    fn main_block_count(module: &MirModule) -> usize {
        module
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .map(|func| func.blocks.len())
            .unwrap_or(0)
    }

    #[test]
    fn cfg_simplify_folds_constant_if_else() {
        let src = r#"
            if (true) {
                print(1);
            } else {
                print(2);
            }
        "#;
        let before = source_to_mir(src);
        let after = run_cfg_only(src);
        assert!(main_block_count(&after) < main_block_count(&before));
    }

    #[test]
    fn cfg_simplify_folds_constant_while() {
        let src = r#"
            while (false) {
                print(1);
            }
            print(2);
        "#;
        let before = source_to_mir(src);
        let after = run_cfg_only(src);
        assert!(main_block_count(&after) < main_block_count(&before));
    }

    #[test]
    fn cfg_simplify_handles_for_loops() {
        let src = r#"
            for i in range(5) run {
                print(i);
            }
        "#;
        let before = source_to_mir(src);
        let after = run_cfg_only(src);
        assert!(main_block_count(&after) <= main_block_count(&before));
    }

    #[test]
    fn cfg_simplify_handles_try_except() {
        let src = r#"
            try {
                raise("boom");
            } except (Exception.Exception e) {
                print(e);
            } finally {
                print("done");
            }
        "#;
        let before = source_to_mir(src);
        let after = run_cfg_only(src);
        assert!(main_block_count(&after) <= main_block_count(&before));
    }

    #[test]
    fn cfg_simplify_preserves_async_resume_dispatch() {
        let src = r#"
            async def func leaf(x: Number.int32) -> Number.int32 {
                return x + 1;
            }

            async def func pipeline() -> Number.int32 {
                let y = await leaf(4);
                return y;
            }
        "#;
        let before = source_to_mir(src);
        let before_resume_blocks = before
            .functions
            .iter()
            .find(|func| func.name == "pipeline__resume")
            .map(|func| func.blocks.len())
            .unwrap_or(0);
        let after = run_cfg_only(src);
        let after_resume = after
            .functions
            .iter()
            .find(|func| func.name == "pipeline__resume")
            .expect("missing optimized async resume");
        assert!(after_resume.blocks.len() <= before_resume_blocks);
        assert!(after_resume.is_async_resume);
    }

    #[test]
    fn cfg_simplify_does_not_fold_float_branch_conditions() {
        for value in [0.0, -0.0, 1.0, f64::NAN, f64::INFINITY] {
            assert_eq!(
                fold_constant_branch(&MirOperand::ConstFloat(value), 1, 2),
                None,
                "float branch condition {value:?} must not be folded"
            );
        }
        assert_eq!(fold_constant_branch(&MirOperand::ConstBool(true), 1, 2), Some(1));
        assert_eq!(fold_constant_branch(&MirOperand::ConstBool(false), 1, 2), Some(2));
    }
}
