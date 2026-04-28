use std::collections::BTreeMap;

use crate::hir::TyKind;
use crate::mir::{LocalId, MirFunction, MirLocal, MirModule, MirOperand, MirRValue, MirStmt};

use super::intrinsic::MirRuntimeIntrinsic;
use super::pass::{MirPass, OptLevel, PassContext, PassResult};

#[derive(Debug, Default)]
pub struct StringBuilderLoweringPass;

impl MirPass for StringBuilderLoweringPass {
    fn name(&self) -> &'static str {
        "string-builder-lowering"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_string_builder {
            return PassResult::unchanged();
        }

        let mut changed = false;
        for func in &mut module.functions {
            changed |= lower_function_string_builders(func);
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
enum StringPiece {
    Literal(String),
    Value(MirOperand),
}

fn lower_function_string_builders(func: &mut MirFunction) -> bool {
    let mut changed = false;
    let mut next_local = func
        .locals
        .iter()
        .map(|local| local.id)
        .max()
        .unwrap_or(0)
        .saturating_add(1);

    for block_idx in 0..func.blocks.len() {
        let original = std::mem::take(&mut func.blocks[block_idx].stmts);
        let mut defs = BTreeMap::<LocalId, MirRValue>::new();
        let mut rewritten = Vec::with_capacity(original.len());

        for stmt in original {
            let mut lowered = false;
            if let MirStmt::Assign(dst, MirRValue::StrConcat(left, right)) = &stmt {
                if local_ty(func, *dst) == Some(TyKind::String) {
                    let mut pieces = Vec::new();
                    flatten_operand(left, &defs, &mut pieces, 0);
                    flatten_operand(right, &defs, &mut pieces, 0);

                    if should_lower(func, &pieces) {
                        rewritten.extend(build_builder_sequence(
                            func,
                            &mut next_local,
                            *dst,
                            pieces,
                        ));
                        defs.remove(dst);
                        changed = true;
                        lowered = true;
                    }
                }
            }

            if !lowered {
                note_definition(&stmt, &mut defs);
                rewritten.push(stmt);
            }
        }

        func.blocks[block_idx].stmts = rewritten;
    }

    changed
}

fn flatten_operand(
    operand: &MirOperand,
    defs: &BTreeMap<LocalId, MirRValue>,
    pieces: &mut Vec<StringPiece>,
    depth: usize,
) {
    if depth > 8 {
        pieces.push(StringPiece::Value(operand.clone()));
        return;
    }

    let MirOperand::Local(local) = operand else {
        pieces.push(StringPiece::Value(operand.clone()));
        return;
    };

    match defs.get(local) {
        Some(MirRValue::StringLit(text)) => {
            pieces.push(StringPiece::Literal(text.clone()));
        }
        Some(MirRValue::StrConcat(left, right)) => {
            flatten_operand(left, defs, pieces, depth + 1);
            flatten_operand(right, defs, pieces, depth + 1);
        }
        _ => pieces.push(StringPiece::Value(operand.clone())),
    }
}

fn should_lower(func: &MirFunction, pieces: &[StringPiece]) -> bool {
    if pieces.len() < 3 {
        return false;
    }
    pieces.iter().all(|piece| match piece {
        StringPiece::Literal(_) => true,
        StringPiece::Value(operand) => operand_is_string(func, operand),
    })
}

fn build_builder_sequence(
    func: &mut MirFunction,
    next_local: &mut LocalId,
    dst: LocalId,
    pieces: Vec<StringPiece>,
) -> Vec<MirStmt> {
    let builder = push_local(func, next_local, "_sb", TyKind::String);
    let estimated_capacity = estimated_capacity(&pieces);
    let mut stmts = Vec::with_capacity(pieces.len() * 2 + 2);
    stmts.push(MirStmt::Assign(
        builder,
        intrinsic_call(
            MirRuntimeIntrinsic::StringBuilderNew,
            vec![MirOperand::ConstInt(estimated_capacity)],
        ),
    ));

    for piece in pieces {
        let value = match piece {
            StringPiece::Literal(text) => {
                let literal = push_local(func, next_local, "_sb_lit", TyKind::String);
                stmts.push(MirStmt::Assign(literal, MirRValue::StringLit(text)));
                MirOperand::Local(literal)
            }
            StringPiece::Value(operand) => operand,
        };

        stmts.push(MirStmt::Assign(
            builder,
            intrinsic_call(
                MirRuntimeIntrinsic::StringBuilderAppendValue,
                vec![MirOperand::Local(builder), value],
            ),
        ));
    }

    stmts.push(MirStmt::Assign(
        dst,
        intrinsic_call(
            MirRuntimeIntrinsic::StringBuilderFinish,
            vec![MirOperand::Local(builder)],
        ),
    ));
    stmts
}

fn push_local(
    func: &mut MirFunction,
    next_local: &mut LocalId,
    prefix: &str,
    ty: TyKind,
) -> LocalId {
    let id = *next_local;
    *next_local = (*next_local).saturating_add(1);
    func.locals.push(MirLocal {
        id,
        name: format!("{}_{}", prefix, id),
        ty,
    });
    id
}

fn intrinsic_call(intrinsic: MirRuntimeIntrinsic, args: Vec<MirOperand>) -> MirRValue {
    MirRValue::RuntimeCall {
        func: intrinsic.runtime_name().to_string(),
        args,
        arg_types: intrinsic.arg_types().to_vec(),
        ret_ty: intrinsic.ret_ty(),
    }
}

fn estimated_capacity(pieces: &[StringPiece]) -> i64 {
    let literal_bytes = pieces
        .iter()
        .map(|piece| match piece {
            StringPiece::Literal(text) => text.len(),
            StringPiece::Value(_) => 16,
        })
        .sum::<usize>();
    literal_bytes.clamp(16, i64::MAX as usize) as i64
}

fn note_definition(stmt: &MirStmt, defs: &mut BTreeMap<LocalId, MirRValue>) {
    match stmt {
        MirStmt::Assign(dst, rvalue) => {
            defs.insert(*dst, rvalue.clone());
        }
    }
}

fn operand_is_string(func: &MirFunction, operand: &MirOperand) -> bool {
    match operand {
        MirOperand::Local(local) => local_ty(func, *local) == Some(TyKind::String),
        MirOperand::ConstInt(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => false,
    }
}

fn local_ty(func: &MirFunction, local_id: LocalId) -> Option<TyKind> {
    func.locals
        .iter()
        .find(|local| local.id == local_id)
        .map(|local| local.ty.clone())
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::TyKind;
    use crate::mir::{MirBlock, MirFuncSig, MirLocal, MirTerminator};

    use super::*;

    fn test_function(stmts: Vec<MirStmt>) -> MirFunction {
        MirFunction {
            name: "__talqor_main".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::String,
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
                MirLocal {
                    id: 2,
                    name: "c".to_string(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 3,
                    name: "d".to_string(),
                    ty: TyKind::String,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts,
                terminator: Some(MirTerminator::Return(MirOperand::Local(3))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        }
    }

    #[test]
    fn lowers_flat_concat_chain_to_builder_intrinsics() {
        let mut module = MirModule {
            functions: vec![test_function(vec![
                MirStmt::Assign(0, MirRValue::StringLit("a".to_string())),
                MirStmt::Assign(1, MirRValue::StringLit("b".to_string())),
                MirStmt::Assign(
                    2,
                    MirRValue::StrConcat(MirOperand::Local(0), MirOperand::Local(1)),
                ),
                MirStmt::Assign(3, MirRValue::StringLit("c".to_string())),
                MirStmt::Assign(
                    3,
                    MirRValue::StrConcat(MirOperand::Local(2), MirOperand::Local(3)),
                ),
            ])],
            externs: Vec::new(),
        };
        let pass = StringBuilderLoweringPass;

        let result = pass.run(&mut module, &mut PassContext::new(OptLevel::O2));

        assert!(result.changed);
        let calls = module.functions[0].blocks[0]
            .stmts
            .iter()
            .filter_map(|stmt| match stmt {
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) => Some(func.as_str()),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert!(calls.contains(&MirRuntimeIntrinsic::StringBuilderNew.runtime_name()));
        assert!(calls.contains(&MirRuntimeIntrinsic::StringBuilderFinish.runtime_name()));
        assert_eq!(
            calls
                .iter()
                .filter(
                    |func| **func == MirRuntimeIntrinsic::StringBuilderAppendValue.runtime_name()
                )
                .count(),
            3
        );
    }

    #[test]
    fn leaves_two_piece_concat_unchanged() {
        let mut module = MirModule {
            functions: vec![test_function(vec![MirStmt::Assign(
                2,
                MirRValue::StrConcat(MirOperand::Local(0), MirOperand::Local(1)),
            )])],
            externs: Vec::new(),
        };
        let pass = StringBuilderLoweringPass;

        let result = pass.run(&mut module, &mut PassContext::new(OptLevel::O2));

        assert!(!result.changed);
        assert!(matches!(
            module.functions[0].blocks[0].stmts[0],
            MirStmt::Assign(2, MirRValue::StrConcat(_, _))
        ));
    }

    #[test]
    fn disabled_flag_leaves_concat_chain_unchanged() {
        let mut module = MirModule {
            functions: vec![test_function(vec![
                MirStmt::Assign(0, MirRValue::StringLit("a".to_string())),
                MirStmt::Assign(1, MirRValue::StringLit("b".to_string())),
                MirStmt::Assign(
                    2,
                    MirRValue::StrConcat(MirOperand::Local(0), MirOperand::Local(1)),
                ),
                MirStmt::Assign(3, MirRValue::StringLit("c".to_string())),
                MirStmt::Assign(
                    3,
                    MirRValue::StrConcat(MirOperand::Local(2), MirOperand::Local(3)),
                ),
            ])],
            externs: Vec::new(),
        };
        let pass = StringBuilderLoweringPass;
        let mut ctx = PassContext::new(OptLevel::O2).with_string_builder(false);

        let result = pass.run(&mut module, &mut ctx);

        assert!(!result.changed);
        assert!(module.functions[0].blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(stmt, MirStmt::Assign(_, MirRValue::StrConcat(_, _)))));
    }
}
