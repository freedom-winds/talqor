use std::collections::{BTreeMap, HashMap, HashSet};

use crate::ast::{BinaryOp, UnaryOp};
use crate::hir::TyKind;
use crate::mir::{LocalId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator};

use super::effect::try_fold_pure_runtime_call;
use super::pass::{MirPass, PassContext, PassResult};

#[derive(Debug, Default)]
pub struct LocalConstCopyPropPass;

impl MirPass for LocalConstCopyPropPass {
    fn name(&self) -> &'static str {
        "local_const_copy_prop"
    }

    fn run(&self, module: &mut MirModule, _ctx: &mut PassContext) -> PassResult {
        let mut changed = false;
        let type_layouts = &module.type_layouts;
        for func in &mut module.functions {
            changed |= propagate_function(func, type_layouts);
        }
        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

#[derive(Debug, Clone, Copy)]
enum KnownValue {
    ConstInt(i64),
    ConstFloat(f64),
    ConstBool(bool),
    Copy(LocalId),
}

type ValueEnv = HashMap<LocalId, KnownValue>;

fn is_non_arc_value_struct(
    ty: &TyKind,
    type_layouts: &BTreeMap<String, crate::mir::MirTypeLayout>,
) -> bool {
    matches!(
        ty,
        TyKind::Class(name)
            if type_layouts
                .get(name)
                .is_some_and(|l| l.is_structure && !l.has_arc_or_dynamic_slots())
    )
}

fn propagate_function(
    func: &mut MirFunction,
    type_layouts: &BTreeMap<String, crate::mir::MirTypeLayout>,
) -> bool {
    let mut changed = false;
    let arc_managed_locals: HashSet<LocalId> = func
        .locals
        .iter()
        .filter(|local| {
            !is_non_arc_value_struct(&local.ty, type_layouts)
                && crate::codegen::arc_cleanup_tag(&local.ty).is_some()
        })
        .map(|local| local.id)
        .collect();
    let moved_locals = &func.moved_locals;

    for block in &mut func.blocks {
        let mut env = ValueEnv::new();

        for stmt in &mut block.stmts {
            match stmt {
                MirStmt::Assign(dst, rvalue) => {
                    let rewritten = rewrite_rvalue(rvalue, &env);
                    if !rvalue_bits_eq(&rewritten, rvalue) {
                        *rvalue = rewritten.clone();
                        changed = true;
                    }

                    kill_local_and_dependents(&mut env, *dst);
                    if let MirRValue::RuntimeCall {
                        func: callee, args, ..
                    } = &rewritten
                    {
                        if callee == "talqor_arc_release" {
                            if let Some(MirOperand::Local(released)) = args.get(1) {
                                kill_local_and_dependents(&mut env, *released);
                            }
                        }
                    }
                    record_known_value(
                        &mut env,
                        *dst,
                        &rewritten,
                        &arc_managed_locals,
                        moved_locals,
                    );
                }
            }
        }

        if let Some(term) = block.terminator.as_mut() {
            let rewritten = rewrite_terminator(term, &env);
            if !terminator_bits_eq(&rewritten, term) {
                *term = rewritten;
                changed = true;
            }
        }
    }

    changed
}

fn rewrite_rvalue(rvalue: &MirRValue, env: &ValueEnv) -> MirRValue {
    match rvalue {
        MirRValue::Use(op) => MirRValue::Use(rewrite_operand(op, env)),
        MirRValue::BinaryOp(op, left, right, ty) => {
            let left = rewrite_operand(left, env);
            let right = rewrite_operand(right, env);
            fold_binary(*op, &left, &right)
                .unwrap_or_else(|| MirRValue::BinaryOp(*op, left, right, ty.clone()))
        }
        MirRValue::UnaryOp(op, operand, ty) => {
            let operand = rewrite_operand(operand, env);
            fold_unary(*op, &operand)
                .unwrap_or_else(|| MirRValue::UnaryOp(*op, operand, ty.clone()))
        }
        MirRValue::Call { func, args, ret_ty } => MirRValue::Call {
            func: func.clone(),
            args: rewrite_operands(args, env),
            ret_ty: ret_ty.clone(),
        },
        MirRValue::VirtualCall {
            receiver,
            base_class,
            vtable_slot,
            args,
            ret_ty,
        } => MirRValue::VirtualCall {
            receiver: rewrite_operand(receiver, env),
            base_class: base_class.clone(),
            vtable_slot: *vtable_slot,
            args: rewrite_operands(args, env),
            ret_ty: ret_ty.clone(),
        },
        MirRValue::RuntimeCall {
            func,
            args,
            arg_types,
            ret_ty,
        } => {
            let args = rewrite_operands(args, env);
            try_fold_pure_runtime_call(func, &args).unwrap_or_else(|| MirRValue::RuntimeCall {
                func: func.clone(),
                args,
                arg_types: arg_types.clone(),
                ret_ty: ret_ty.clone(),
            })
        }
        MirRValue::FuncAddr(name) => MirRValue::FuncAddr(name.clone()),
        MirRValue::ClosureCall {
            closure,
            args,
            arg_types,
            ret_ty,
        } => MirRValue::ClosureCall {
            closure: rewrite_operand(closure, env),
            args: rewrite_operands(args, env),
            arg_types: arg_types.clone(),
            ret_ty: ret_ty.clone(),
        },
        MirRValue::PrintInt(op) => MirRValue::PrintInt(rewrite_operand(op, env)),
        MirRValue::PrintFloat(op) => MirRValue::PrintFloat(rewrite_operand(op, env)),
        MirRValue::PrintBool(op) => MirRValue::PrintBool(rewrite_operand(op, env)),
        MirRValue::PrintStr(op) => MirRValue::PrintStr(rewrite_operand(op, env)),
        MirRValue::StrFromInt(op) => MirRValue::StrFromInt(rewrite_operand(op, env)),
        MirRValue::StrFromFloat(op) => MirRValue::StrFromFloat(rewrite_operand(op, env)),
        MirRValue::StrConcat(left, right) => {
            MirRValue::StrConcat(rewrite_operand(left, env), rewrite_operand(right, env))
        }
        MirRValue::StringLit(text) => MirRValue::StringLit(text.clone()),
        MirRValue::ImmortalStringLit(text) => MirRValue::ImmortalStringLit(text.clone()),
        MirRValue::StringBuilderAppendLiteral { builder, text } => {
            MirRValue::StringBuilderAppendLiteral {
                builder: rewrite_operand(builder, env),
                text: text.clone(),
            }
        }
        MirRValue::PowInt(left, right) => {
            let left = rewrite_operand(left, env);
            let right = rewrite_operand(right, env);
            fold_pow_int(&left, &right).unwrap_or(MirRValue::PowInt(left, right))
        }
        MirRValue::PowFloat(left, right) => {
            let left = rewrite_operand(left, env);
            let right = rewrite_operand(right, env);
            fold_pow_float(&left, &right).unwrap_or(MirRValue::PowFloat(left, right))
        }
    }
}

fn rewrite_terminator(term: &MirTerminator, env: &ValueEnv) -> MirTerminator {
    match term {
        MirTerminator::Return(op) => MirTerminator::Return(rewrite_operand(op, env)),
        MirTerminator::ReturnVoid => MirTerminator::ReturnVoid,
        MirTerminator::Goto(target) => MirTerminator::Goto(*target),
        MirTerminator::Branch {
            cond,
            then_block,
            else_block,
        } => MirTerminator::Branch {
            cond: rewrite_operand(cond, env),
            then_block: *then_block,
            else_block: *else_block,
        },
    }
}

fn rewrite_operands(operands: &[MirOperand], env: &ValueEnv) -> Vec<MirOperand> {
    operands
        .iter()
        .map(|operand| rewrite_operand(operand, env))
        .collect()
}

fn rewrite_operand(operand: &MirOperand, env: &ValueEnv) -> MirOperand {
    match operand {
        MirOperand::Local(local) => resolve_local(*local, env).unwrap_or(MirOperand::Local(*local)),
        MirOperand::ConstInt(value) => MirOperand::ConstInt(*value),
        MirOperand::ConstFloat(value) => MirOperand::ConstFloat(*value),
        MirOperand::ConstBool(value) => MirOperand::ConstBool(*value),
    }
}

fn resolve_local(local: LocalId, env: &ValueEnv) -> Option<MirOperand> {
    let mut current = local;
    let mut seen = HashSet::new();

    while seen.insert(current) {
        match env.get(&current).copied() {
            Some(KnownValue::ConstInt(value)) => return Some(MirOperand::ConstInt(value)),
            Some(KnownValue::ConstFloat(value)) => return Some(MirOperand::ConstFloat(value)),
            Some(KnownValue::ConstBool(value)) => return Some(MirOperand::ConstBool(value)),
            Some(KnownValue::Copy(next)) => current = next,
            None => {
                if current == local {
                    return None;
                }
                return Some(MirOperand::Local(current));
            }
        }
    }

    None
}

fn kill_local_and_dependents(env: &mut ValueEnv, local: LocalId) {
    let doomed = env
        .keys()
        .copied()
        .filter(|candidate| *candidate == local || depends_on(*candidate, local, env))
        .collect::<Vec<_>>();

    for doomed_local in doomed {
        env.remove(&doomed_local);
    }
}

fn depends_on(candidate: LocalId, changed: LocalId, env: &ValueEnv) -> bool {
    let mut current = candidate;
    let mut seen = HashSet::new();

    while seen.insert(current) {
        match env.get(&current).copied() {
            Some(KnownValue::Copy(next)) => {
                if next == changed {
                    return true;
                }
                current = next;
            }
            Some(KnownValue::ConstInt(_))
            | Some(KnownValue::ConstFloat(_))
            | Some(KnownValue::ConstBool(_))
            | None => return false,
        }
    }

    false
}

fn record_known_value(
    env: &mut ValueEnv,
    dst: LocalId,
    rvalue: &MirRValue,
    arc_managed_locals: &HashSet<LocalId>,
    moved_locals: &HashSet<LocalId>,
) {
    let value = match rvalue {
        MirRValue::Use(MirOperand::ConstInt(value)) => Some(KnownValue::ConstInt(*value)),
        MirRValue::Use(MirOperand::ConstFloat(value)) => Some(KnownValue::ConstFloat(*value)),
        MirRValue::Use(MirOperand::ConstBool(value)) => Some(KnownValue::ConstBool(*value)),
        MirRValue::Use(MirOperand::Local(src)) if *src != dst => {
            let involves_arc_ptr =
                arc_managed_locals.contains(&dst) || arc_managed_locals.contains(src);
            if involves_arc_ptr
                && (!moved_locals.contains(&dst) || !moved_locals.contains(src))
            {
                None
            } else {
                Some(KnownValue::Copy(*src))
            }
        }
        _ => None,
    };

    if let Some(value) = value {
        env.insert(dst, value);
    }
}

fn fold_binary(op: BinaryOp, left: &MirOperand, right: &MirOperand) -> Option<MirRValue> {
    if let (MirOperand::ConstInt(left), MirOperand::ConstInt(right)) = (left, right) {
        let folded = match op {
            BinaryOp::Add => MirOperand::ConstInt(left.wrapping_add(*right)),
            BinaryOp::Sub => MirOperand::ConstInt(left.wrapping_sub(*right)),
            BinaryOp::Mul => MirOperand::ConstInt(left.wrapping_mul(*right)),
            BinaryOp::Eq | BinaryOp::StrictEq => MirOperand::ConstBool(*left == *right),
            BinaryOp::Ne => MirOperand::ConstBool(*left != *right),
            BinaryOp::Lt => MirOperand::ConstBool(*left < *right),
            BinaryOp::Gt => MirOperand::ConstBool(*left > *right),
            BinaryOp::Le => MirOperand::ConstBool(*left <= *right),
            BinaryOp::Ge => MirOperand::ConstBool(*left >= *right),
            BinaryOp::Div
            | BinaryOp::Mod
            | BinaryOp::Pow
            | BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor
            | BinaryOp::Shl
            | BinaryOp::Shr
            | BinaryOp::And
            | BinaryOp::Or => return None,
        };
        return Some(MirRValue::Use(folded));
    }

    if let (MirOperand::ConstBool(left), MirOperand::ConstBool(right)) = (left, right) {
        let folded = match op {
            BinaryOp::Eq | BinaryOp::StrictEq => MirOperand::ConstBool(*left == *right),
            BinaryOp::Ne => MirOperand::ConstBool(*left != *right),
            BinaryOp::Lt => MirOperand::ConstBool((*left as u8) < (*right as u8)),
            BinaryOp::Gt => MirOperand::ConstBool((*left as u8) > (*right as u8)),
            BinaryOp::Le => MirOperand::ConstBool((*left as u8) <= (*right as u8)),
            BinaryOp::Ge => MirOperand::ConstBool((*left as u8) >= (*right as u8)),
            BinaryOp::Add
            | BinaryOp::Sub
            | BinaryOp::Mul
            | BinaryOp::Div
            | BinaryOp::Mod
            | BinaryOp::Pow
            | BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor
            | BinaryOp::Shl
            | BinaryOp::Shr
            | BinaryOp::And
            | BinaryOp::Or => return None,
        };
        return Some(MirRValue::Use(folded));
    }

    None
}

fn fold_unary(op: UnaryOp, operand: &MirOperand) -> Option<MirRValue> {
    let folded = match (op, operand) {
        (UnaryOp::Neg, MirOperand::ConstInt(value)) => MirOperand::ConstInt(value.wrapping_neg()),
        (UnaryOp::Neg, MirOperand::ConstFloat(value)) => MirOperand::ConstFloat(-value),
        (UnaryOp::Not, MirOperand::ConstBool(value)) => MirOperand::ConstBool(!value),
        (UnaryOp::Not, MirOperand::ConstInt(value)) => MirOperand::ConstBool(*value == 0),
        (UnaryOp::BitNot, MirOperand::ConstInt(value)) => MirOperand::ConstInt(!value),
        _ => return None,
    };

    Some(MirRValue::Use(folded))
}

fn fold_pow_int(left: &MirOperand, right: &MirOperand) -> Option<MirRValue> {
    match (left, right) {
        (MirOperand::ConstInt(base), MirOperand::ConstInt(exp)) if *exp >= 0 => {
            let mut result = 1i64;
            let mut b = *base;
            let mut e = *exp;
            while e > 0 {
                if e & 1 == 1 {
                    result = result.wrapping_mul(b);
                }
                b = b.wrapping_mul(b);
                e >>= 1;
            }
            Some(MirRValue::Use(MirOperand::ConstInt(result)))
        }
        _ => None,
    }
}

fn operand_bits_eq(left: &MirOperand, right: &MirOperand) -> bool {
    match (left, right) {
        (MirOperand::Local(a), MirOperand::Local(b)) => a == b,
        (MirOperand::ConstInt(a), MirOperand::ConstInt(b)) => a == b,
        (MirOperand::ConstFloat(a), MirOperand::ConstFloat(b)) => a.to_bits() == b.to_bits(),
        (MirOperand::ConstBool(a), MirOperand::ConstBool(b)) => a == b,
        _ => false,
    }
}

fn operands_bits_eq(left: &[MirOperand], right: &[MirOperand]) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .zip(right.iter())
            .all(|(a, b)| operand_bits_eq(a, b))
}

fn rvalue_bits_eq(left: &MirRValue, right: &MirRValue) -> bool {
    match (left, right) {
        (MirRValue::Use(a), MirRValue::Use(b))
        | (MirRValue::PrintInt(a), MirRValue::PrintInt(b))
        | (MirRValue::PrintFloat(a), MirRValue::PrintFloat(b))
        | (MirRValue::PrintBool(a), MirRValue::PrintBool(b))
        | (MirRValue::PrintStr(a), MirRValue::PrintStr(b))
        | (MirRValue::StrFromInt(a), MirRValue::StrFromInt(b))
        | (MirRValue::StrFromFloat(a), MirRValue::StrFromFloat(b)) => operand_bits_eq(a, b),
        (MirRValue::BinaryOp(op1, l1, r1, t1), MirRValue::BinaryOp(op2, l2, r2, t2)) => {
            op1 == op2 && operand_bits_eq(l1, l2) && operand_bits_eq(r1, r2) && t1 == t2
        }
        (MirRValue::UnaryOp(op1, a1, t1), MirRValue::UnaryOp(op2, a2, t2)) => {
            op1 == op2 && operand_bits_eq(a1, a2) && t1 == t2
        }
        (
            MirRValue::Call {
                func: f1,
                args: a1,
                ret_ty: r1,
            },
            MirRValue::Call {
                func: f2,
                args: a2,
                ret_ty: r2,
            },
        ) => f1 == f2 && operands_bits_eq(a1, a2) && r1 == r2,
        (
            MirRValue::RuntimeCall {
                func: f1,
                args: a1,
                arg_types: at1,
                ret_ty: r1,
            },
            MirRValue::RuntimeCall {
                func: f2,
                args: a2,
                arg_types: at2,
                ret_ty: r2,
            },
        ) => f1 == f2 && operands_bits_eq(a1, a2) && at1 == at2 && r1 == r2,
        (MirRValue::FuncAddr(a), MirRValue::FuncAddr(b))
        | (MirRValue::StringLit(a), MirRValue::StringLit(b))
        | (MirRValue::ImmortalStringLit(a), MirRValue::ImmortalStringLit(b)) => a == b,
        (
            MirRValue::ClosureCall {
                closure: c1,
                args: a1,
                arg_types: at1,
                ret_ty: r1,
            },
            MirRValue::ClosureCall {
                closure: c2,
                args: a2,
                arg_types: at2,
                ret_ty: r2,
            },
        ) => operand_bits_eq(c1, c2) && operands_bits_eq(a1, a2) && at1 == at2 && r1 == r2,
        (
            MirRValue::VirtualCall {
                receiver: rx1,
                base_class: b1,
                vtable_slot: s1,
                args: a1,
                ret_ty: r1,
            },
            MirRValue::VirtualCall {
                receiver: rx2,
                base_class: b2,
                vtable_slot: s2,
                args: a2,
                ret_ty: r2,
            },
        ) => {
            operand_bits_eq(rx1, rx2)
                && b1 == b2
                && s1 == s2
                && operands_bits_eq(a1, a2)
                && r1 == r2
        }
        (
            MirRValue::StringBuilderAppendLiteral {
                builder: b1,
                text: t1,
            },
            MirRValue::StringBuilderAppendLiteral {
                builder: b2,
                text: t2,
            },
        ) => operand_bits_eq(b1, b2) && t1 == t2,
        (MirRValue::StrConcat(l1, r1), MirRValue::StrConcat(l2, r2))
        | (MirRValue::PowInt(l1, r1), MirRValue::PowInt(l2, r2))
        | (MirRValue::PowFloat(l1, r1), MirRValue::PowFloat(l2, r2)) => {
            operand_bits_eq(l1, l2) && operand_bits_eq(r1, r2)
        }
        _ => false,
    }
}

fn terminator_bits_eq(left: &MirTerminator, right: &MirTerminator) -> bool {
    match (left, right) {
        (MirTerminator::Return(a), MirTerminator::Return(b)) => operand_bits_eq(a, b),
        (MirTerminator::ReturnVoid, MirTerminator::ReturnVoid) => true,
        (MirTerminator::Goto(a), MirTerminator::Goto(b)) => a == b,
        (
            MirTerminator::Branch {
                cond: c1,
                then_block: t1,
                else_block: e1,
            },
            MirTerminator::Branch {
                cond: c2,
                then_block: t2,
                else_block: e2,
            },
        ) => operand_bits_eq(c1, c2) && t1 == t2 && e1 == e2,
        _ => false,
    }
}

fn fold_pow_float(left: &MirOperand, right: &MirOperand) -> Option<MirRValue> {
    match (left, right) {
        (MirOperand::ConstFloat(base), MirOperand::ConstFloat(exp)) => {
            Some(MirRValue::Use(MirOperand::ConstFloat(base.powf(*exp))))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use crate::hir::ModuleResolutionContext;
    use crate::mir::{MirBlock, MirBuilder};

    use super::*;
    use crate::mir::opt::{optimize_module, verify_module, OptLevel, OptimizeOptions};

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

    fn optimize_source(src: &str, level: OptLevel) -> MirModule {
        let mut mir = source_to_mir(src);
        optimize_module(&mut mir, OptimizeOptions::new(level))
            .expect("optimization pipeline failed");
        verify_module(&mir).expect("optimized MIR is invalid");
        mir
    }

    fn main_function(module: &MirModule) -> &MirFunction {
        module
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing __talqor_main")
    }

    #[test]
    fn const_prop_folds_arithmetic_into_print_operand() {
        let src = r#"
            let x = 1 + 2;
            let y = x * 3;
            print(y);
        "#;
        let mir = optimize_source(src, OptLevel::O1);
        let has_print_nine = main_function(&mir).blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::PrintInt(MirOperand::ConstInt(9)))
                )
            })
        });
        assert!(has_print_nine, "optimized MIR did not fold arithmetic to 9");
    }

    #[test]
    fn const_prop_eliminates_nested_copy_chains() {
        let src = r#"
            let a = 41;
            let b = a;
            let c = b;
            print(c);
        "#;
        let mir = optimize_source(src, OptLevel::O1);
        let has_print_const = main_function(&mir).blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::PrintInt(MirOperand::ConstInt(41)))
                )
            })
        });
        assert!(has_print_const, "optimized MIR did not collapse copy chain");
    }

    #[test]
    fn const_prop_turns_compile_time_condition_into_cfg_cleanup() {
        let src = r#"
            let flag = true;
            if (flag) {
                print(1);
            } else {
                print(2);
            }
        "#;
        let before = source_to_mir(src);
        let before_blocks = main_function(&before).blocks.len();
        let mir = optimize_source(src, OptLevel::O1);
        let after_main = main_function(&mir);
        let has_dead_else_print = after_main.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::PrintInt(MirOperand::ConstInt(2)))
                )
            })
        });
        assert!(
            !has_dead_else_print,
            "dead else branch survived optimization"
        );
        assert!(after_main.blocks.len() < before_blocks);
    }

    #[test]
    fn const_prop_folds_pure_runtime_intrinsics() {
        let locals = vec![crate::mir::MirLocal {
            id: 0,
            name: "_t0".to_string(),
            ty: crate::hir::TyKind::Int64,
        }];
        let mut module = crate::mir::MirModule {
            functions: vec![crate::mir::MirFunction {
                name: "__talqor_main".to_string(),
                sig: crate::mir::MirFuncSig {
                    params: vec![],
                    return_ty: crate::hir::TyKind::Int64,
                },
                locals,
                blocks: vec![crate::mir::MirBlock {
                    id: 0,
                    stmts: vec![crate::mir::MirStmt::Assign(
                        0,
                        crate::mir::MirRValue::RuntimeCall {
                            func: "talqor_math_abs_i64".to_string(),
                            args: vec![crate::mir::MirOperand::ConstInt(-5)],
                            arg_types: vec![crate::hir::TyKind::Int64],
                            ret_ty: crate::hir::TyKind::Int64,
                        },
                    )],
                    terminator: Some(crate::mir::MirTerminator::Return(
                        crate::mir::MirOperand::Local(0),
                    )),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: std::collections::HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };

        optimize_module(&mut module, OptimizeOptions::new(OptLevel::O1))
            .expect("optimization should succeed");
        let term = module.functions[0].blocks[0].terminator.clone();
        assert!(matches!(
            term,
            Some(crate::mir::MirTerminator::Return(
                crate::mir::MirOperand::ConstInt(5)
            ))
        ));
    }

    #[test]
    fn const_prop_wraps_signed_i64_extremes_without_panicking() {
        let locals = (0..5)
            .map(|id| crate::mir::MirLocal {
                id,
                name: format!("_t{id}"),
                ty: crate::hir::TyKind::Int64,
            })
            .collect::<Vec<_>>();
        let mut module = crate::mir::MirModule {
            functions: vec![crate::mir::MirFunction {
                name: "__talqor_main".to_string(),
                sig: crate::mir::MirFuncSig {
                    params: vec![],
                    return_ty: crate::hir::TyKind::Int64,
                },
                locals,
                blocks: vec![crate::mir::MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            0,
                            MirRValue::UnaryOp(
                                UnaryOp::Neg,
                                MirOperand::ConstInt(i64::MIN),
                                crate::hir::TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(
                            1,
                            MirRValue::BinaryOp(
                                BinaryOp::Sub,
                                MirOperand::Local(0),
                                MirOperand::ConstInt(1),
                                crate::hir::TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(1),
                                MirOperand::ConstInt(1),
                                crate::hir::TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(
                            3,
                            MirRValue::BinaryOp(
                                BinaryOp::Mul,
                                MirOperand::Local(2),
                                MirOperand::ConstInt(-1),
                                crate::hir::TyKind::Int64,
                            ),
                        ),
                        MirStmt::Assign(4, MirRValue::Use(MirOperand::Local(3))),
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(4))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: std::collections::HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let mut ctx = PassContext::new(OptLevel::O1);
        assert!(LocalConstCopyPropPass.run(&mut module, &mut ctx).changed);
        assert_eq!(
            module.functions[0].blocks[0].terminator,
            Some(MirTerminator::Return(MirOperand::ConstInt(i64::MIN)))
        );
    }

    #[test]
    fn const_prop_reports_unchanged_for_nan_constants() {
        let mut module = crate::mir::MirModule {
            functions: vec![crate::mir::MirFunction {
                name: "nan_id".to_string(),
                sig: crate::mir::MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Float64,
                },
                locals: vec![crate::mir::MirLocal {
                    id: 0,
                    name: "_t0".to_string(),
                    ty: TyKind::Float64,
                }],
                blocks: vec![crate::mir::MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(
                        0,
                        MirRValue::Use(MirOperand::ConstFloat(f64::NAN)),
                    )],
                    terminator: Some(MirTerminator::Return(MirOperand::ConstFloat(f64::NAN))),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };
        let mut ctx = PassContext::new(OptLevel::O1);
        assert!(!LocalConstCopyPropPass.run(&mut module, &mut ctx).changed);
    }

    #[test]
    fn const_prop_does_not_alias_owning_arc_copy_or_survive_release() {
        let node_ty = TyKind::Nullable(Box::new(TyKind::Class("City".to_string())));
        let mut module = crate::mir::MirModule {
            functions: vec![MirFunction {
                name: "owning_alias".to_string(),
                sig: crate::mir::MirFuncSig {
                    params: vec![node_ty.clone()],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    crate::mir::MirLocal { id: 0, name: "node".to_string(), ty: node_ty.clone() },
                    crate::mir::MirLocal { id: 1, name: "_ret".to_string(), ty: TyKind::Void },
                    crate::mir::MirLocal { id: 2, name: "cur".to_string(), ty: node_ty.clone() },
                    crate::mir::MirLocal { id: 3, name: "_rel".to_string(), ty: TyKind::Void },
                    crate::mir::MirLocal { id: 4, name: "_use".to_string(), ty: TyKind::Int64 },
                    crate::mir::MirLocal { id: 5, name: "b_src".to_string(), ty: node_ty.clone() },
                    crate::mir::MirLocal { id: 6, name: "b_dst".to_string(), ty: node_ty },
                    crate::mir::MirLocal { id: 7, name: "_rel_b".to_string(), ty: TyKind::Void },
                    crate::mir::MirLocal { id: 8, name: "_use_b".to_string(), ty: TyKind::Int64 },
                ],
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                    MirOperand::Local(0),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(0))),
                        MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                    MirOperand::Local(0),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_mem_load_i64".to_string(),
                                args: vec![
                                    MirOperand::Local(2),
                                    MirOperand::ConstInt(24),
                                    MirOperand::ConstInt(1),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(6, MirRValue::Use(MirOperand::Local(5))),
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                                    MirOperand::Local(5),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            8,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_mem_load_i64".to_string(),
                                args: vec![
                                    MirOperand::Local(6),
                                    MirOperand::ConstInt(24),
                                    MirOperand::ConstInt(1),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::ReturnVoid),
                }],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::from([5, 6]),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let mut ctx = PassContext::new(OptLevel::O1);
        assert!(!LocalConstCopyPropPass.run(&mut module, &mut ctx).changed);
    }
}
