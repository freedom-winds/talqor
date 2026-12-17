use std::collections::{HashMap, HashSet};

use crate::ast::{BinaryOp, UnaryOp};
use crate::hir::TyKind;
use crate::mir::{
    BlockId, LocalId, MirFunction, MirLocal, MirModule, MirOperand, MirRValue, MirStmt,
    MirTerminator,
};

use super::analysis::{
    analyze_control_flow, analyze_induction_variables, analyze_loops, analyze_scalar_eligibility,
    DominatorTree, InductionUpdateOp, InductionVariableInfo, LoopInfo, ScalarEligibility,
};
use super::effect::{classify_runtime_call, RuntimeEffect};
use super::pass::{MirPass, OptLevel, PassContext, PassResult};
use super::ssa::ScalarSsaFunction;
use super::verify::verify_function;

#[derive(Debug, Default)]
pub struct ScalarSsaOptimizationPass;

impl MirPass for ScalarSsaOptimizationPass {
    fn name(&self) -> &'static str {
        "scalar_ssa_opt"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_scalar_ssa {
            return PassResult::unchanged();
        }

        let mut changed = false;
        for func in &mut module.functions {
            changed |= optimize_function(func);
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

fn optimize_function(func: &mut MirFunction) -> bool {
    // This reduction has its own structural proof and deliberately does not
    // depend on general scalar-SSA eligibility. Async direct-entry rewriting
    // can expose a pure numeric loop inside `__talqor_main`, which carries an
    // internal no-inline hint and is therefore excluded from the SSA track.
    let mut changed = fold_modular_sum_loops(func);
    let eligibility = analyze_scalar_eligibility(func);
    if !eligibility.function_eligible {
        return changed;
    }

    let mut ssa = match ScalarSsaFunction::build(func) {
        Ok(ssa) => ssa,
        Err(_) => return changed,
    };
    if ssa.verify().is_err() {
        return changed;
    }
    let ssa_changed = ssa.run_sccp() | ssa.run_gvn_cse();
    if ssa.verify().is_err() {
        return changed;
    }
    if ssa_changed {
        match ssa.to_mir() {
            Ok(lowered) if verify_function(&lowered).is_ok() => {
                *func = lowered;
                changed = true;
            }
            _ => return changed,
        }
    } else if !matches!(ssa.to_mir(), Ok(round_tripped) if verify_function(&round_tripped).is_ok())
    {
        return changed;
    }

    let cfg = analyze_control_flow(func);
    let dom = DominatorTree::compute(func, &cfg);
    let loops = analyze_loops(func, &cfg, &dom);

    if !loops.is_empty() {
        changed |= hoist_loop_invariants(func, &dom, &loops, &eligibility);
        let induction_vars = analyze_induction_variables(func, &loops);
        changed |= strength_reduce_induction_expressions(func, &loops, &induction_vars);
    } else {
        changed |= eliminate_redundant_scalar_exprs(func, &dom, &eligibility);
    }
    changed
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ModularSumForm {
    Other,
    Index,
    IndexPlus(i64),
    Sum,
    Const(i64),
    IndexMod(i64),
    ModPlus { divisor: i64, constant: i64 },
    SumModPlus { divisor: i64, constant: i64 },
}

#[derive(Debug, Clone)]
struct ModularSumMatch {
    body: BlockId,
    exit: BlockId,
    index: LocalId,
    sum: LocalId,
    stop: MirOperand,
    initial_sum: MirOperand,
    divisor: i64,
    constant: i64,
}

// `(divisor - 1) * (divisor - 2)` must fit in i64 because the generated MIR
// performs that multiplication before dividing by two. Keeping the selector
// within this conservative bound makes the closed form exact under Talqor's
// wrapping arithmetic as well as under the backends' signed division rules.
const MAX_SAFE_MODULAR_SUM_DIVISOR: i64 = 3_037_000_499;

/// Replace a canonical wrapping reduction
///
/// `sum += (i % divisor) + constant; i += 1`
///
/// with the exact periodic closed form.  This is valid modulo 2^64, so it
/// preserves Talqor's wrapping integer behavior without importing C/C++
/// signed-overflow assumptions.  The existing loop header remains as the
/// `stop > 0` guard; the former body computes the result once and exits.
fn fold_modular_sum_loops(func: &mut MirFunction) -> bool {
    let mut changed = false;
    loop {
        let Some(pattern) = find_modular_sum_loop(func) else {
            break;
        };
        apply_modular_sum_closed_form(func, pattern);
        changed = true;
    }
    changed
}

fn find_modular_sum_loop(func: &MirFunction) -> Option<ModularSumMatch> {
    for header_idx in 0..func.blocks.len() {
        let header = header_idx as BlockId;
        let Some(MirTerminator::Branch {
            cond: MirOperand::Local(cond),
            then_block: body,
            else_block: exit,
        }) = func.blocks[header_idx].terminator.as_ref()
        else {
            continue;
        };
        let [MirStmt::Assign(condition_dst, condition_value)] =
            func.blocks[header_idx].stmts.as_slice()
        else {
            continue;
        };
        if condition_dst != cond {
            continue;
        }
        let MirRValue::BinaryOp(BinaryOp::Lt, MirOperand::Local(index), stop, TyKind::Bool) =
            condition_value
        else {
            continue;
        };
        let index = *index;
        let stop = stop.clone();
        if local_used_outside_block(func, *cond, header) {
            continue;
        }
        let Some(body_block) = func.blocks.get(*body as usize) else {
            continue;
        };
        if !matches!(body_block.terminator, Some(MirTerminator::Goto(target)) if target == header) {
            continue;
        }
        if body_block.stmts.iter().any(|MirStmt::Assign(_, value)| {
            !matches!(
                value,
                MirRValue::Use(_) | MirRValue::BinaryOp(_, _, _, TyKind::Int64)
            )
        }) {
            continue;
        }

        let preheaders = func
            .blocks
            .iter()
            .filter(|block| {
                if block.id == *body {
                    return false;
                }
                match block.terminator.as_ref() {
                    Some(MirTerminator::Goto(target)) => *target == header,
                    Some(MirTerminator::Branch {
                        then_block,
                        else_block,
                        ..
                    }) => *then_block == header || *else_block == header,
                    Some(MirTerminator::Return(_) | MirTerminator::ReturnVoid) | None => false,
                }
            })
            .map(|block| block.id)
            .collect::<Vec<_>>();
        let [preheader] = preheaders.as_slice() else {
            continue;
        };
        let preheader_block = &func.blocks[*preheader as usize];
        if !matches!(
            preheader_block.terminator,
            Some(MirTerminator::Goto(target)) if target == header
        ) {
            continue;
        }
        let index_initial = last_assignment_operand_with_idx(preheader_block, index)
            .map(|(idx, operand)| resolve_block_copy_operand_before(preheader_block, operand, idx));
        if !matches!(index_initial, Some(MirOperand::ConstInt(0))) {
            continue;
        }

        let assigned = body_block
            .stmts
            .iter()
            .map(|MirStmt::Assign(dst, _)| *dst)
            .collect::<HashSet<_>>();
        if matches!(stop, MirOperand::Local(local) if assigned.contains(&local)) {
            continue;
        }
        let mut candidates = Vec::new();
        for sum in assigned.iter().copied().filter(|local| *local != index) {
            let Some((divisor, constant)) = analyze_modular_sum_body(body_block, index, sum) else {
                continue;
            };
            let Some((init_idx, initial_sum)) =
                last_assignment_operand_with_idx(&func.blocks[*preheader as usize], sum)
            else {
                continue;
            };
            if matches!(initial_sum, MirOperand::Local(local) if assigned.contains(&local)) {
                continue;
            }
            if let MirOperand::Local(init_local) = initial_sum {
                if func.blocks[*preheader as usize].stmts[init_idx + 1..]
                    .iter()
                    .any(|MirStmt::Assign(dst, _)| *dst == init_local)
                {
                    continue;
                }
            }
            if func.locals.get(sum as usize).map(|local| &local.ty) != Some(&TyKind::Int64) {
                continue;
            }
            let temporaries_escape = assigned.iter().copied().any(|local| {
                local != sum && local != index && local_used_outside_block(func, local, *body)
            });
            if temporaries_escape {
                continue;
            }
            candidates.push(ModularSumMatch {
                body: *body,
                exit: *exit,
                index,
                sum,
                stop: stop.clone(),
                initial_sum,
                divisor,
                constant,
            });
        }
        if let [pattern] = candidates.as_slice() {
            return Some(pattern.clone());
        }
    }
    None
}

fn analyze_modular_sum_body(
    body: &crate::mir::MirBlock,
    index: LocalId,
    sum: LocalId,
) -> Option<(i64, i64)> {
    let mut forms = HashMap::from([(index, ModularSumForm::Index), (sum, ModularSumForm::Sum)]);
    for MirStmt::Assign(dst, value) in &body.stmts {
        let form = match value {
            MirRValue::Use(operand) => modular_operand_form(operand, &forms),
            MirRValue::BinaryOp(op, left, right, TyKind::Int64) => modular_binary_form(
                *op,
                modular_operand_form(left, &forms),
                modular_operand_form(right, &forms),
            ),
            _ => return None,
        };
        forms.insert(*dst, form);
    }
    if forms.get(&index) != Some(&ModularSumForm::IndexPlus(1)) {
        return None;
    }
    match forms.get(&sum) {
        Some(ModularSumForm::SumModPlus { divisor, constant })
            if (1..=MAX_SAFE_MODULAR_SUM_DIVISOR).contains(divisor) =>
        {
            Some((*divisor, *constant))
        }
        _ => None,
    }
}

fn modular_operand_form(
    operand: &MirOperand,
    forms: &HashMap<LocalId, ModularSumForm>,
) -> ModularSumForm {
    match operand {
        MirOperand::Local(local) => forms.get(local).copied().unwrap_or(ModularSumForm::Other),
        MirOperand::ConstInt(value) => ModularSumForm::Const(*value),
        _ => ModularSumForm::Other,
    }
}

fn modular_binary_form(
    op: BinaryOp,
    left: ModularSumForm,
    right: ModularSumForm,
) -> ModularSumForm {
    match (op, left, right) {
        (BinaryOp::Mod, ModularSumForm::Index, ModularSumForm::Const(divisor)) if divisor > 0 => {
            ModularSumForm::IndexMod(divisor)
        }
        (BinaryOp::Add, ModularSumForm::Index, ModularSumForm::Const(value))
        | (BinaryOp::Add, ModularSumForm::Const(value), ModularSumForm::Index) => {
            ModularSumForm::IndexPlus(value)
        }
        (BinaryOp::Add, ModularSumForm::IndexMod(divisor), ModularSumForm::Const(value))
        | (BinaryOp::Add, ModularSumForm::Const(value), ModularSumForm::IndexMod(divisor)) => {
            ModularSumForm::ModPlus {
                divisor,
                constant: value,
            }
        }
        (
            BinaryOp::Add,
            ModularSumForm::ModPlus { divisor, constant },
            ModularSumForm::Const(value),
        )
        | (
            BinaryOp::Add,
            ModularSumForm::Const(value),
            ModularSumForm::ModPlus { divisor, constant },
        ) => ModularSumForm::ModPlus {
            divisor,
            constant: constant.wrapping_add(value),
        },
        (BinaryOp::Add, ModularSumForm::Sum, ModularSumForm::IndexMod(divisor))
        | (BinaryOp::Add, ModularSumForm::IndexMod(divisor), ModularSumForm::Sum) => {
            ModularSumForm::SumModPlus {
                divisor,
                constant: 0,
            }
        }
        (BinaryOp::Add, ModularSumForm::Sum, ModularSumForm::ModPlus { divisor, constant })
        | (BinaryOp::Add, ModularSumForm::ModPlus { divisor, constant }, ModularSumForm::Sum) => {
            ModularSumForm::SumModPlus { divisor, constant }
        }
        (
            BinaryOp::Add,
            ModularSumForm::SumModPlus { divisor, constant },
            ModularSumForm::Const(value),
        )
        | (
            BinaryOp::Add,
            ModularSumForm::Const(value),
            ModularSumForm::SumModPlus { divisor, constant },
        ) => ModularSumForm::SumModPlus {
            divisor,
            constant: constant.wrapping_add(value),
        },
        _ => ModularSumForm::Other,
    }
}

fn last_assignment_operand_with_idx(
    block: &crate::mir::MirBlock,
    local: LocalId,
) -> Option<(usize, MirOperand)> {
    last_assignment_operand_before(block, local, block.stmts.len())
}

fn last_assignment_operand_before(
    block: &crate::mir::MirBlock,
    local: LocalId,
    limit: usize,
) -> Option<(usize, MirOperand)> {
    block.stmts[..limit]
        .iter()
        .enumerate()
        .rev()
        .find(|(_, MirStmt::Assign(dst, _))| *dst == local)
        .and_then(|(idx, MirStmt::Assign(_, value))| match value {
            MirRValue::Use(operand) => Some((idx, operand.clone())),
            _ => None,
        })
}

fn resolve_block_copy_operand_before(
    block: &crate::mir::MirBlock,
    mut operand: MirOperand,
    mut limit: usize,
) -> MirOperand {
    let mut visited = HashSet::new();
    while let MirOperand::Local(local) = operand {
        if !visited.insert(local) {
            return MirOperand::Local(local);
        }
        let Some((next_idx, next)) = last_assignment_operand_before(block, local, limit) else {
            return MirOperand::Local(local);
        };
        operand = next;
        limit = next_idx;
    }
    operand
}

fn block_uses_local(block: &crate::mir::MirBlock, local: LocalId) -> bool {
    block.stmts.iter().any(|MirStmt::Assign(_, value)| {
        rvalue_operands(value)
            .into_iter()
            .any(|operand| operand == &MirOperand::Local(local))
    }) || match block.terminator.as_ref() {
        Some(MirTerminator::Return(MirOperand::Local(value))) => *value == local,
        Some(MirTerminator::Branch {
            cond: MirOperand::Local(value),
            ..
        }) => *value == local,
        _ => false,
    }
}

fn local_used_outside_block(func: &MirFunction, local: LocalId, excluded: BlockId) -> bool {
    func.blocks
        .iter()
        .filter(|block| block.id != excluded)
        .any(|block| block_uses_local(block, local))
}

fn rvalue_operands(value: &MirRValue) -> Vec<&MirOperand> {
    match value {
        MirRValue::Use(operand)
        | MirRValue::PrintInt(operand)
        | MirRValue::PrintFloat(operand)
        | MirRValue::PrintBool(operand)
        | MirRValue::PrintStr(operand)
        | MirRValue::StrFromInt(operand)
        | MirRValue::StrFromFloat(operand)
        | MirRValue::UnaryOp(_, operand, _) => vec![operand],
        MirRValue::BinaryOp(_, left, right, _)
        | MirRValue::StrConcat(left, right)
        | MirRValue::PowInt(left, right)
        | MirRValue::PowFloat(left, right) => vec![left, right],
        MirRValue::Call { args, .. }
        | MirRValue::ClosureCall { args, .. }
        | MirRValue::RuntimeCall { args, .. } => args.iter().collect(),
        MirRValue::StringBuilderAppendLiteral { builder, .. } => vec![builder],
        MirRValue::FuncAddr(_) | MirRValue::StringLit(_) | MirRValue::ImmortalStringLit(_) => {
            Vec::new()
        }
    }
}

fn apply_modular_sum_closed_form(func: &mut MirFunction, pattern: ModularSumMatch) {
    let period_sum = (pattern.divisor as i128 * (pattern.divisor as i128 - 1) / 2) as i64;
    let q = push_scalar_local(func, "__modsum_q");
    let r = push_scalar_local(func, "__modsum_r");
    let q_sum = push_scalar_local(func, "__modsum_periods");
    let r_minus_one = push_scalar_local(func, "__modsum_r_minus_one");
    let r_product = push_scalar_local(func, "__modsum_r_product");
    let r_sum = push_scalar_local(func, "__modsum_tail");
    let periodic = push_scalar_local(func, "__modsum_periodic");
    let constant_sum = push_scalar_local(func, "__modsum_constant");
    let delta = push_scalar_local(func, "__modsum_delta");
    let result = push_scalar_local(func, "__modsum_result");
    let stop = pattern.stop.clone();
    let binary = |op, left, right| MirRValue::BinaryOp(op, left, right, TyKind::Int64);
    func.blocks[pattern.body as usize].stmts = vec![
        MirStmt::Assign(
            q,
            binary(
                BinaryOp::Div,
                stop.clone(),
                MirOperand::ConstInt(pattern.divisor),
            ),
        ),
        MirStmt::Assign(
            r,
            binary(
                BinaryOp::Mod,
                stop.clone(),
                MirOperand::ConstInt(pattern.divisor),
            ),
        ),
        MirStmt::Assign(
            q_sum,
            binary(
                BinaryOp::Mul,
                MirOperand::Local(q),
                MirOperand::ConstInt(period_sum),
            ),
        ),
        MirStmt::Assign(
            r_minus_one,
            binary(BinaryOp::Sub, MirOperand::Local(r), MirOperand::ConstInt(1)),
        ),
        MirStmt::Assign(
            r_product,
            binary(
                BinaryOp::Mul,
                MirOperand::Local(r),
                MirOperand::Local(r_minus_one),
            ),
        ),
        MirStmt::Assign(
            r_sum,
            binary(
                BinaryOp::Div,
                MirOperand::Local(r_product),
                MirOperand::ConstInt(2),
            ),
        ),
        MirStmt::Assign(
            periodic,
            binary(
                BinaryOp::Add,
                MirOperand::Local(q_sum),
                MirOperand::Local(r_sum),
            ),
        ),
        MirStmt::Assign(
            constant_sum,
            binary(
                BinaryOp::Mul,
                stop.clone(),
                MirOperand::ConstInt(pattern.constant),
            ),
        ),
        MirStmt::Assign(
            delta,
            binary(
                BinaryOp::Add,
                MirOperand::Local(periodic),
                MirOperand::Local(constant_sum),
            ),
        ),
        MirStmt::Assign(
            result,
            binary(BinaryOp::Add, pattern.initial_sum, MirOperand::Local(delta)),
        ),
        MirStmt::Assign(pattern.sum, MirRValue::Use(MirOperand::Local(result))),
        MirStmt::Assign(pattern.index, MirRValue::Use(stop)),
    ];
    func.blocks[pattern.body as usize].terminator = Some(MirTerminator::Goto(pattern.exit));
}

fn push_scalar_local(func: &mut MirFunction, name: &str) -> LocalId {
    let id = func.locals.len() as LocalId;
    func.locals.push(MirLocal {
        id,
        name: format!("{name}_{id}"),
        ty: TyKind::Int64,
    });
    id
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum CanonicalOperand {
    Local(LocalId, u32),
    ConstInt(i64),
    ConstFloat(u64),
    ConstBool(bool),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum ScalarExprKey {
    Use(CanonicalOperand),
    Binary {
        op: BinaryOp,
        left: CanonicalOperand,
        right: CanonicalOperand,
        ty: TyKind,
    },
    Unary {
        op: UnaryOp,
        operand: CanonicalOperand,
        ty: TyKind,
    },
    RuntimeCall {
        func: String,
        args: Vec<CanonicalOperand>,
        ret_ty: TyKind,
    },
}

#[derive(Debug, Clone, Copy)]
struct AvailableValue {
    local: LocalId,
    generation: u32,
}

#[derive(Debug, Clone)]
struct ValueNumberingState {
    next_generation: u32,
    local_generations: HashMap<LocalId, u32>,
    available: HashMap<ScalarExprKey, AvailableValue>,
}

impl ValueNumberingState {
    fn new() -> Self {
        Self {
            next_generation: 1,
            local_generations: HashMap::new(),
            available: HashMap::new(),
        }
    }

    fn canonical_operand(&self, operand: &MirOperand) -> Option<CanonicalOperand> {
        match operand {
            MirOperand::Local(local) => Some(CanonicalOperand::Local(
                *local,
                *self.local_generations.get(local).unwrap_or(&0),
            )),
            MirOperand::ConstInt(value) => Some(CanonicalOperand::ConstInt(*value)),
            MirOperand::ConstFloat(value) => Some(CanonicalOperand::ConstFloat(value.to_bits())),
            MirOperand::ConstBool(value) => Some(CanonicalOperand::ConstBool(*value)),
        }
    }

    fn assign_generation(&mut self, local: LocalId) -> u32 {
        let generation = self.next_generation;
        self.next_generation += 1;
        self.local_generations.insert(local, generation);
        generation
    }
}

fn eliminate_redundant_scalar_exprs(
    func: &mut MirFunction,
    dom: &DominatorTree,
    eligibility: &ScalarEligibility,
) -> bool {
    let mut changed = false;
    let mut initial = ValueNumberingState::new();
    for param_idx in 0..func.sig.params.len() {
        initial.assign_generation(param_idx as LocalId);
    }

    walk_dom_tree_for_gvn(0, func, dom, eligibility, &initial, &mut changed);
    changed
}

fn walk_dom_tree_for_gvn(
    block_id: BlockId,
    func: &mut MirFunction,
    dom: &DominatorTree,
    eligibility: &ScalarEligibility,
    incoming: &ValueNumberingState,
    changed: &mut bool,
) {
    let mut state = incoming.clone();
    let block = &mut func.blocks[block_id as usize];

    for stmt in &mut block.stmts {
        let MirStmt::Assign(dst, rvalue) = stmt;
        let eligible_dst = eligibility.eligible_locals.contains(dst);
        let original_key = if eligible_dst {
            scalar_expr_key(rvalue, &state, eligibility)
        } else {
            None
        };

        if let Some(key) = original_key.as_ref() {
            if let Some(existing) = state.available.get(key).copied() {
                let current_generation = state
                    .local_generations
                    .get(&existing.local)
                    .copied()
                    .unwrap_or(0);
                if current_generation == existing.generation && existing.local != *dst {
                    *rvalue = MirRValue::Use(MirOperand::Local(existing.local));
                    *changed = true;
                }
            }
        }

        let updated_key = if eligible_dst {
            scalar_expr_key(rvalue, &state, eligibility)
        } else {
            None
        };
        let generation = state.assign_generation(*dst);
        if let Some(key) = updated_key {
            state.available.insert(
                key,
                AvailableValue {
                    local: *dst,
                    generation,
                },
            );
        }
    }

    for child in &dom.children[block_id as usize] {
        walk_dom_tree_for_gvn(*child, func, dom, eligibility, &state, changed);
    }
}

fn scalar_expr_key(
    rvalue: &MirRValue,
    state: &ValueNumberingState,
    eligibility: &ScalarEligibility,
) -> Option<ScalarExprKey> {
    match rvalue {
        MirRValue::Use(operand) => Some(ScalarExprKey::Use(state.canonical_operand(operand)?)),
        MirRValue::BinaryOp(op, left, right, ty)
            if eligibility_scalar_ty(ty) && is_scalar_safe_binary(*op) =>
        {
            Some(ScalarExprKey::Binary {
                op: *op,
                left: state.canonical_operand(left)?,
                right: state.canonical_operand(right)?,
                ty: ty.clone(),
            })
        }
        MirRValue::UnaryOp(op, operand, ty)
            if eligibility_scalar_ty(ty) && is_scalar_safe_unary(*op) =>
        {
            Some(ScalarExprKey::Unary {
                op: *op,
                operand: state.canonical_operand(operand)?,
                ty: ty.clone(),
            })
        }
        MirRValue::RuntimeCall {
            func, args, ret_ty, ..
        } if eligibility_scalar_ty(ret_ty)
            && classify_runtime_call(func) == RuntimeEffect::Pure
            && args
                .iter()
                .all(|operand| operand_is_scalar_eligible(operand, eligibility)) =>
        {
            Some(ScalarExprKey::RuntimeCall {
                func: func.clone(),
                args: args
                    .iter()
                    .map(|operand| state.canonical_operand(operand))
                    .collect::<Option<Vec<_>>>()?,
                ret_ty: ret_ty.clone(),
            })
        }
        _ => None,
    }
}

fn hoist_loop_invariants(
    func: &mut MirFunction,
    dom: &DominatorTree,
    loops: &[LoopInfo],
    eligibility: &ScalarEligibility,
) -> bool {
    let use_sites = collect_use_sites(func);
    let mut changed = false;
    let mut sorted_loops = loops.to_vec();
    sorted_loops.sort_by_key(|loop_info| loop_info.body.len());

    for loop_info in &sorted_loops {
        let Some(preheader) = loop_info.preheader else {
            continue;
        };

        let def_counts = count_loop_defs(func, loop_info);
        let mut invariant_locals =
            eligible_locals_defined_outside_loop(func, loop_info, &def_counts);
        let mut selections = Vec::<(BlockId, usize, MirStmt)>::new();

        loop {
            let mut progress = false;
            for block_id in &loop_info.body {
                if *block_id == preheader {
                    continue;
                }
                let block = &func.blocks[*block_id as usize];
                for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
                    if selections.iter().any(|(selected_block, selected_idx, _)| {
                        *selected_block == *block_id && *selected_idx == stmt_idx
                    }) {
                        continue;
                    }

                    let MirStmt::Assign(dst, rvalue) = stmt;
                    if !eligibility.eligible_locals.contains(dst)
                        || def_counts.get(dst).copied().unwrap_or(0) != 1
                        || local_used_outside_loop(*dst, loop_info, &use_sites)
                        || !loop_invariant_rvalue(rvalue, &invariant_locals, eligibility)
                        || !statement_dominates_all_loop_uses(
                            *dst, *block_id, stmt_idx, loop_info, dom, &use_sites,
                        )
                    {
                        continue;
                    }

                    selections.push((*block_id, stmt_idx, stmt.clone()));
                    invariant_locals.insert(*dst);
                    progress = true;
                }
            }

            if !progress {
                break;
            }
        }

        if selections.is_empty() {
            continue;
        }

        selections.sort_by_key(|(block_id, stmt_idx, _)| (*block_id, *stmt_idx));
        for (block_id, stmt_idx, _) in selections.iter().rev() {
            func.blocks[*block_id as usize].stmts.remove(*stmt_idx);
        }
        func.blocks[preheader as usize]
            .stmts
            .extend(selections.into_iter().map(|(_, _, stmt)| stmt));
        changed = true;
    }

    changed
}

fn collect_use_sites(func: &MirFunction) -> HashMap<LocalId, Vec<(BlockId, usize)>> {
    let mut uses = HashMap::<LocalId, Vec<(BlockId, usize)>>::new();

    for block in &func.blocks {
        for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
            let MirStmt::Assign(_, rvalue) = stmt;
            for local in locals_in_rvalue(rvalue) {
                uses.entry(local).or_default().push((block.id, stmt_idx));
            }
        }

        if let Some(term) = block.terminator.as_ref() {
            let term_index = block.stmts.len();
            for local in locals_in_terminator(term) {
                uses.entry(local).or_default().push((block.id, term_index));
            }
        }
    }

    uses
}

fn count_loop_defs(func: &MirFunction, loop_info: &LoopInfo) -> HashMap<LocalId, usize> {
    let mut counts = HashMap::<LocalId, usize>::new();
    for block_id in &loop_info.body {
        for stmt in &func.blocks[*block_id as usize].stmts {
            let MirStmt::Assign(dst, _) = stmt;
            *counts.entry(*dst).or_insert(0) += 1;
        }
    }
    counts
}

fn eligible_locals_defined_outside_loop(
    func: &MirFunction,
    _loop_info: &LoopInfo,
    def_counts: &HashMap<LocalId, usize>,
) -> HashSet<LocalId> {
    func.locals
        .iter()
        .filter(|local| eligibility_scalar_ty(&local.ty))
        .filter(|local| def_counts.get(&local.id).copied().unwrap_or(0) == 0)
        .map(|local| local.id)
        .collect()
}

fn loop_invariant_rvalue(
    rvalue: &MirRValue,
    invariant_locals: &HashSet<LocalId>,
    eligibility: &ScalarEligibility,
) -> bool {
    match rvalue {
        MirRValue::Use(operand) => operand_is_invariant(operand, invariant_locals, eligibility),
        MirRValue::BinaryOp(op, left, right, ty) => {
            eligibility_scalar_ty(ty)
                && is_scalar_safe_binary(*op)
                && operand_is_invariant(left, invariant_locals, eligibility)
                && operand_is_invariant(right, invariant_locals, eligibility)
        }
        MirRValue::UnaryOp(op, operand, ty) => {
            eligibility_scalar_ty(ty)
                && is_scalar_safe_unary(*op)
                && operand_is_invariant(operand, invariant_locals, eligibility)
        }
        MirRValue::RuntimeCall {
            func, args, ret_ty, ..
        } => {
            classify_runtime_call(func) == RuntimeEffect::Pure
                && eligibility_scalar_ty(ret_ty)
                && args
                    .iter()
                    .all(|operand| operand_is_invariant(operand, invariant_locals, eligibility))
        }
        _ => false,
    }
}

fn statement_dominates_all_loop_uses(
    local: LocalId,
    block_id: BlockId,
    stmt_idx: usize,
    loop_info: &LoopInfo,
    dom: &DominatorTree,
    use_sites: &HashMap<LocalId, Vec<(BlockId, usize)>>,
) -> bool {
    use_sites.get(&local).map_or(true, |sites| {
        sites.iter().all(|(use_block, use_idx)| {
            if !loop_info.body.contains(use_block) {
                return false;
            }
            if *use_block == block_id {
                *use_idx > stmt_idx
            } else {
                dom.dominates(block_id, *use_block)
            }
        })
    })
}

fn local_used_outside_loop(
    local: LocalId,
    loop_info: &LoopInfo,
    use_sites: &HashMap<LocalId, Vec<(BlockId, usize)>>,
) -> bool {
    use_sites.get(&local).is_some_and(|sites| {
        sites
            .iter()
            .any(|(block_id, _)| !loop_info.body.contains(block_id))
    })
}

fn locals_in_rvalue(rvalue: &MirRValue) -> Vec<LocalId> {
    let mut locals = Vec::new();
    match rvalue {
        MirRValue::Use(operand)
        | MirRValue::PrintInt(operand)
        | MirRValue::PrintFloat(operand)
        | MirRValue::PrintBool(operand)
        | MirRValue::PrintStr(operand)
        | MirRValue::StrFromInt(operand)
        | MirRValue::StrFromFloat(operand)
        | MirRValue::UnaryOp(_, operand, _) => collect_local(operand, &mut locals),
        MirRValue::StringBuilderAppendLiteral { builder, .. } => {
            collect_local(builder, &mut locals);
        }
        MirRValue::BinaryOp(_, left, right, _)
        | MirRValue::StrConcat(left, right)
        | MirRValue::PowInt(left, right)
        | MirRValue::PowFloat(left, right) => {
            collect_local(left, &mut locals);
            collect_local(right, &mut locals);
        }
        MirRValue::Call { args, .. } | MirRValue::RuntimeCall { args, .. } => {
            for operand in args {
                collect_local(operand, &mut locals);
            }
        }
        MirRValue::ClosureCall { closure, args, .. } => {
            collect_local(closure, &mut locals);
            for operand in args {
                collect_local(operand, &mut locals);
            }
        }
        MirRValue::FuncAddr(_) | MirRValue::StringLit(_) | MirRValue::ImmortalStringLit(_) => {}
    }
    locals
}

fn locals_in_terminator(term: &crate::mir::MirTerminator) -> Vec<LocalId> {
    let mut locals = Vec::new();
    match term {
        crate::mir::MirTerminator::Return(operand)
        | crate::mir::MirTerminator::Branch { cond: operand, .. } => {
            collect_local(operand, &mut locals);
        }
        crate::mir::MirTerminator::ReturnVoid | crate::mir::MirTerminator::Goto(_) => {}
    }
    locals
}

fn collect_local(operand: &MirOperand, locals: &mut Vec<LocalId>) {
    if let MirOperand::Local(local) = operand {
        locals.push(*local);
    }
}

fn operand_is_invariant(
    operand: &MirOperand,
    invariant_locals: &HashSet<LocalId>,
    eligibility: &ScalarEligibility,
) -> bool {
    match operand {
        MirOperand::Local(local) => {
            eligibility.eligible_locals.contains(local) && invariant_locals.contains(local)
        }
        MirOperand::ConstInt(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => true,
    }
}

fn operand_is_scalar_eligible(operand: &MirOperand, eligibility: &ScalarEligibility) -> bool {
    match operand {
        MirOperand::Local(local) => eligibility.eligible_locals.contains(local),
        MirOperand::ConstInt(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => true,
    }
}

fn eligibility_scalar_ty(ty: &TyKind) -> bool {
    matches!(ty, TyKind::Int64 | TyKind::Float64 | TyKind::Bool)
}

fn is_scalar_safe_binary(op: BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::Add
            | BinaryOp::Sub
            | BinaryOp::Mul
            | BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor
            | BinaryOp::Shl
            | BinaryOp::Shr
            | BinaryOp::And
            | BinaryOp::Or
            | BinaryOp::Eq
            | BinaryOp::Ne
            | BinaryOp::StrictEq
            | BinaryOp::Lt
            | BinaryOp::Gt
            | BinaryOp::Le
            | BinaryOp::Ge
    )
}

fn is_scalar_safe_unary(op: UnaryOp) -> bool {
    matches!(op, UnaryOp::Neg | UnaryOp::Not | UnaryOp::BitNot)
}

/// Affine strength reduction is strictly restricted to wrapping `i64` arithmetic
/// (exact modulo `2^64`). Floating-point induction variables are excluded because
/// repeated `fadd` accumulation and constant reassociation alter IEEE-754 rounding
/// and signed zeros (ADR 0014 §4.1.5, `paper/talqor_advice.md` #4).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum AffineConst {
    Int(i64),
}

impl AffineConst {
    fn zero(ty: &TyKind) -> Option<Self> {
        match ty {
            TyKind::Int64 => Some(Self::Int(0)),
            _ => None,
        }
    }

    fn one(ty: &TyKind) -> Option<Self> {
        match ty {
            TyKind::Int64 => Some(Self::Int(1)),
            _ => None,
        }
    }

    fn from_operand(operand: &MirOperand) -> Option<Self> {
        match operand {
            MirOperand::ConstInt(value) => Some(Self::Int(*value)),
            MirOperand::Local(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => None,
        }
    }

    fn to_operand(self) -> MirOperand {
        match self {
            Self::Int(value) => MirOperand::ConstInt(value),
        }
    }

    fn add(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Int(left), Self::Int(right)) => Some(Self::Int(left.wrapping_add(right))),
        }
    }

    fn mul(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Int(left), Self::Int(right)) => Some(Self::Int(left.wrapping_mul(right))),
        }
    }

    fn neg(self) -> Self {
        match self {
            Self::Int(value) => Self::Int(value.wrapping_neg()),
        }
    }

    fn is_zero(self, ty: &TyKind) -> bool {
        Self::zero(ty) == Some(self)
    }

    fn is_one(self, ty: &TyKind) -> bool {
        Self::one(ty) == Some(self)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct AffineExpr {
    induction_local: LocalId,
    scale: AffineConst,
    offset: AffineConst,
    ty: TyKind,
}

fn strength_reduce_induction_expressions(
    func: &mut MirFunction,
    loops: &[LoopInfo],
    induction_vars: &[InductionVariableInfo],
) -> bool {
    let loop_uses = collect_use_sites(func);
    let mut changed = false;
    let mut sorted_loops = loops.to_vec();
    sorted_loops.sort_by_key(|loop_info| loop_info.body.len());

    for loop_info in &sorted_loops {
        let Some(preheader) = loop_info.preheader else {
            continue;
        };
        let [latch] = loop_info.latches.as_slice() else {
            continue;
        };

        let induction_map = induction_vars
            .iter()
            .filter(|info| {
                info.loop_header == loop_info.header
                    && info.update_block == *latch
                    && info.ty == TyKind::Int64
            })
            .map(|info| (info.local, info.clone()))
            .collect::<HashMap<_, _>>();
        if induction_map.is_empty() {
            continue;
        }

        let defs_in_loop = collect_loop_def_sites(func, loop_info);
        let excluded_locals = induction_map
            .values()
            .flat_map(|info| {
                std::iter::once(info.local).chain(info.update_value_locals.iter().copied())
            })
            .collect::<HashSet<_>>();

        let mut candidate_sites = Vec::<(BlockId, usize, LocalId, AffineExpr)>::new();
        for block_id in &loop_info.body {
            let block = &func.blocks[*block_id as usize];
            for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
                let MirStmt::Assign(dst, rvalue) = stmt;
                if excluded_locals.contains(dst) {
                    continue;
                }

                let mut visiting = HashSet::new();
                let Some(affine) = resolve_affine_from_rvalue(
                    rvalue,
                    func,
                    loop_info,
                    &defs_in_loop,
                    &induction_map,
                    &mut visiting,
                ) else {
                    continue;
                };

                if affine.scale.is_zero(&affine.ty)
                    || (affine.scale.is_one(&affine.ty) && affine.offset.is_zero(&affine.ty))
                {
                    continue;
                }

                candidate_sites.push((*block_id, stmt_idx, *dst, affine));
            }
        }

        if candidate_sites.is_empty() {
            continue;
        }

        let candidate_blocks = candidate_sites
            .iter()
            .map(|(block_id, stmt_idx, _, _)| (*block_id, *stmt_idx))
            .collect::<HashSet<_>>();
        let mut grouped = HashMap::<AffineExpr, Vec<(BlockId, usize)>>::new();

        for (block_id, stmt_idx, dst, affine) in candidate_sites {
            let uses = loop_uses.get(&dst).cloned().unwrap_or_default();
            if uses.len() == 1 && candidate_blocks.contains(&uses[0]) {
                continue;
            }
            grouped
                .entry(affine)
                .or_default()
                .push((block_id, stmt_idx));
        }

        if grouped.is_empty() {
            continue;
        }

        for (expr, replacements) in grouped {
            let Some(induction) = induction_map.get(&expr.induction_local) else {
                continue;
            };
            if induction.update_stmt_idx + 1 != func.blocks[*latch as usize].stmts.len() {
                continue;
            }

            let derived_local = append_strength_reduction_init(func, preheader, induction, &expr);
            append_strength_reduction_update(
                func,
                preheader,
                *latch,
                induction,
                &expr,
                derived_local,
            );

            for (block_id, stmt_idx) in replacements {
                let MirStmt::Assign(_, rvalue) =
                    &mut func.blocks[block_id as usize].stmts[stmt_idx];
                *rvalue = MirRValue::Use(MirOperand::Local(derived_local));
            }
            changed = true;
        }
    }

    changed
}

fn append_strength_reduction_init(
    func: &mut MirFunction,
    preheader: BlockId,
    induction: &InductionVariableInfo,
    expr: &AffineExpr,
) -> LocalId {
    let derived_local = push_local(
        func,
        format!(
            "{}_sr{}_{}",
            func.locals[induction.local as usize].name,
            expr.induction_local,
            func.locals.len()
        ),
        expr.ty.clone(),
    );
    let block = &mut func.blocks[preheader as usize];

    if expr.scale.is_one(&expr.ty) {
        block.stmts.push(MirStmt::Assign(
            derived_local,
            MirRValue::Use(MirOperand::Local(induction.local)),
        ));
    } else {
        block.stmts.push(MirStmt::Assign(
            derived_local,
            MirRValue::BinaryOp(
                BinaryOp::Mul,
                MirOperand::Local(induction.local),
                expr.scale.to_operand(),
                expr.ty.clone(),
            ),
        ));
    }

    if !expr.offset.is_zero(&expr.ty) {
        block.stmts.push(MirStmt::Assign(
            derived_local,
            MirRValue::BinaryOp(
                BinaryOp::Add,
                MirOperand::Local(derived_local),
                expr.offset.to_operand(),
                expr.ty.clone(),
            ),
        ));
    }

    derived_local
}

fn append_strength_reduction_update(
    func: &mut MirFunction,
    preheader: BlockId,
    latch: BlockId,
    induction: &InductionVariableInfo,
    expr: &AffineExpr,
    derived_local: LocalId,
) {
    let update_scale = match induction.update_op {
        InductionUpdateOp::Add => expr.scale,
        InductionUpdateOp::Sub => expr.scale.neg(),
    };
    let delta_operand =
        materialize_delta_operand(func, preheader, induction, update_scale, &expr.ty);
    func.blocks[latch as usize].stmts.push(MirStmt::Assign(
        derived_local,
        MirRValue::BinaryOp(
            BinaryOp::Add,
            MirOperand::Local(derived_local),
            delta_operand,
            expr.ty.clone(),
        ),
    ));
}

fn materialize_delta_operand(
    func: &mut MirFunction,
    preheader: BlockId,
    induction: &InductionVariableInfo,
    update_scale: AffineConst,
    ty: &TyKind,
) -> MirOperand {
    match &induction.step {
        MirOperand::ConstInt(_) => {
            let step = AffineConst::from_operand(&induction.step)
                .expect("const int induction step should lower to affine const");
            step.mul(update_scale)
                .expect("matching i64 types for induction delta")
                .to_operand()
        }
        MirOperand::Local(step_local) => {
            if update_scale.is_one(ty) {
                MirOperand::Local(*step_local)
            } else {
                let delta_local = push_local(
                    func,
                    format!(
                        "{}_delta{}_{}",
                        func.locals[induction.local as usize].name,
                        induction.local,
                        func.locals.len()
                    ),
                    ty.clone(),
                );
                func.blocks[preheader as usize].stmts.push(MirStmt::Assign(
                    delta_local,
                    MirRValue::BinaryOp(
                        BinaryOp::Mul,
                        MirOperand::Local(*step_local),
                        update_scale.to_operand(),
                        ty.clone(),
                    ),
                ));
                MirOperand::Local(delta_local)
            }
        }
        MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => {
            unreachable!("non-int steps are excluded from strength reduction")
        }
    }
}

fn push_local(func: &mut MirFunction, name: String, ty: TyKind) -> LocalId {
    let local_id = func.locals.len() as LocalId;
    func.locals.push(crate::mir::MirLocal {
        id: local_id,
        name,
        ty,
    });
    local_id
}

fn collect_loop_def_sites(
    func: &MirFunction,
    loop_info: &LoopInfo,
) -> HashMap<LocalId, Vec<(BlockId, usize)>> {
    let mut defs = HashMap::<LocalId, Vec<(BlockId, usize)>>::new();
    for block_id in &loop_info.body {
        for (stmt_idx, stmt) in func.blocks[*block_id as usize].stmts.iter().enumerate() {
            let MirStmt::Assign(dst, _) = stmt;
            defs.entry(*dst).or_default().push((*block_id, stmt_idx));
        }
    }
    defs
}

fn resolve_affine_from_rvalue(
    rvalue: &MirRValue,
    func: &MirFunction,
    loop_info: &LoopInfo,
    defs_in_loop: &HashMap<LocalId, Vec<(BlockId, usize)>>,
    induction_map: &HashMap<LocalId, InductionVariableInfo>,
    visiting: &mut HashSet<LocalId>,
) -> Option<AffineExpr> {
    match rvalue {
        MirRValue::Use(MirOperand::Local(local)) => resolve_affine_for_local(
            *local,
            func,
            loop_info,
            defs_in_loop,
            induction_map,
            visiting,
        ),
        MirRValue::BinaryOp(BinaryOp::Mul, left, right, ty) if *ty == TyKind::Int64 => {
            let scale =
                AffineConst::from_operand(left).or_else(|| AffineConst::from_operand(right))?;
            let source = match (left, right) {
                (MirOperand::Local(local), _) if AffineConst::from_operand(right).is_some() => {
                    *local
                }
                (_, MirOperand::Local(local)) if AffineConst::from_operand(left).is_some() => {
                    *local
                }
                _ => return None,
            };
            let mut expr = resolve_affine_for_local(
                source,
                func,
                loop_info,
                defs_in_loop,
                induction_map,
                visiting,
            )?;
            expr.scale = expr.scale.mul(scale)?;
            expr.offset = expr.offset.mul(scale)?;
            Some(expr)
        }
        MirRValue::BinaryOp(BinaryOp::Add, left, right, ty) if *ty == TyKind::Int64 => {
            let offset =
                AffineConst::from_operand(left).or_else(|| AffineConst::from_operand(right))?;
            let source = match (left, right) {
                (MirOperand::Local(local), _) if AffineConst::from_operand(right).is_some() => {
                    *local
                }
                (_, MirOperand::Local(local)) if AffineConst::from_operand(left).is_some() => {
                    *local
                }
                _ => return None,
            };
            let mut expr = resolve_affine_for_local(
                source,
                func,
                loop_info,
                defs_in_loop,
                induction_map,
                visiting,
            )?;
            expr.offset = expr.offset.add(offset)?;
            Some(expr)
        }
        MirRValue::BinaryOp(BinaryOp::Sub, left, right, ty) if *ty == TyKind::Int64 => {
            let MirOperand::Local(source) = left else {
                return None;
            };
            let offset = AffineConst::from_operand(right)?;
            let mut expr = resolve_affine_for_local(
                *source,
                func,
                loop_info,
                defs_in_loop,
                induction_map,
                visiting,
            )?;
            expr.offset = expr.offset.add(offset.neg())?;
            Some(expr)
        }
        _ => None,
    }
}

fn resolve_affine_for_local(
    local: LocalId,
    func: &MirFunction,
    loop_info: &LoopInfo,
    defs_in_loop: &HashMap<LocalId, Vec<(BlockId, usize)>>,
    induction_map: &HashMap<LocalId, InductionVariableInfo>,
    visiting: &mut HashSet<LocalId>,
) -> Option<AffineExpr> {
    if let Some(induction) = induction_map.get(&local) {
        if induction.ty != TyKind::Int64 {
            return None;
        }
        return Some(AffineExpr {
            induction_local: induction.local,
            scale: AffineConst::one(&induction.ty)?,
            offset: AffineConst::zero(&induction.ty)?,
            ty: induction.ty.clone(),
        });
    }

    if !visiting.insert(local) {
        return None;
    }

    let resolved = defs_in_loop.get(&local).and_then(|defs| {
        let [site] = defs.as_slice() else {
            return None;
        };
        if !loop_info.body.contains(&site.0) {
            return None;
        }
        let MirStmt::Assign(_, rvalue) = &func.blocks[site.0 as usize].stmts[site.1];
        resolve_affine_from_rvalue(
            rvalue,
            func,
            loop_info,
            defs_in_loop,
            induction_map,
            visiting,
        )
    });

    visiting.remove(&local);
    resolved
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::ast::BinaryOp;
    use crate::hir::{ModuleResolutionContext, TyKind};
    use crate::mir::opt::{optimize_module, verify_module, OptLevel, OptimizeOptions, PassContext};
    use crate::mir::{MirBlock, MirBuilder, MirFuncSig, MirLocal, MirOperand, MirTerminator};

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

    fn optimize_source(
        src: &str,
        level: OptLevel,
    ) -> (MirModule, crate::mir::opt::OptimizationReport) {
        let mut mir = source_to_mir(src);
        let report = optimize_module(&mut mir, OptimizeOptions::new(level))
            .expect("optimization should succeed");
        verify_module(&mir).expect("optimized MIR should verify");
        (mir, report)
    }

    fn main_function(module: &MirModule) -> &MirFunction {
        module
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing __talqor_main")
    }

    #[test]
    fn scalar_gvn_reuses_dominated_expression_results() {
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "gvn".to_string(),
                sig: MirFuncSig {
                    params: vec![TyKind::Int64, TyKind::Int64],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "a".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 1,
                        name: "b".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 2,
                        name: "x".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "y".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(
                            2,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(0),
                                MirOperand::Local(1),
                                TyKind::Int64,
                            ),
                        )],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            3,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(0),
                                MirOperand::Local(1),
                                TyKind::Int64,
                            ),
                        )],
                        terminator: Some(MirTerminator::Return(MirOperand::Local(3))),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let result =
            ScalarSsaOptimizationPass.run(&mut module, &mut PassContext::new(OptLevel::O2));
        assert!(result.changed, "scalar pass should rewrite dominated add");
        verify_module(&module).expect("optimized MIR should verify");

        let has_reused_value = module.functions[0].blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(2)))
                )
            })
        });
        assert!(
            has_reused_value,
            "dominated scalar expression was not reused"
        );
    }

    #[test]
    fn scalar_licm_hoists_invariant_body_math_to_preheader() {
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "licm".to_string(),
                sig: MirFuncSig {
                    params: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "n".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 1,
                        name: "a".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 2,
                        name: "b".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "i".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 4,
                        name: "acc".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 5,
                        name: "cond".to_string(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 6,
                        name: "t".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 7,
                        name: "tmp".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(3, MirRValue::Use(MirOperand::ConstInt(0))),
                            MirStmt::Assign(4, MirRValue::Use(MirOperand::ConstInt(0))),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            5,
                            MirRValue::BinaryOp(
                                BinaryOp::Lt,
                                MirOperand::Local(3),
                                MirOperand::Local(0),
                                TyKind::Bool,
                            ),
                        )],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(5),
                            then_block: 2,
                            else_block: 3,
                        }),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![
                            MirStmt::Assign(
                                6,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(1),
                                    MirOperand::Local(2),
                                    TyKind::Int64,
                                ),
                            ),
                            MirStmt::Assign(
                                7,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(4),
                                    MirOperand::Local(6),
                                    TyKind::Int64,
                                ),
                            ),
                            MirStmt::Assign(4, MirRValue::Use(MirOperand::Local(7))),
                            MirStmt::Assign(
                                3,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(3),
                                    MirOperand::ConstInt(1),
                                    TyKind::Int64,
                                ),
                            ),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 3,
                        stmts: vec![],
                        terminator: Some(MirTerminator::Return(MirOperand::Local(4))),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let func = &mut module.functions[0];
        let cfg = analyze_control_flow(func);
        let dom = DominatorTree::compute(func, &cfg);
        let loops = analyze_loops(func, &cfg, &dom);
        let eligibility = analyze_scalar_eligibility(func);

        assert!(hoist_loop_invariants(func, &dom, &loops, &eligibility));
        verify_function(func).expect("licm MIR should verify");

        let is_ab_add = |stmt: &MirStmt| match stmt {
            MirStmt::Assign(
                _,
                MirRValue::BinaryOp(
                    BinaryOp::Add,
                    MirOperand::Local(left),
                    MirOperand::Local(right),
                    TyKind::Int64,
                ),
            ) => {
                let left_name = &func.locals[*left as usize].name;
                let right_name = &func.locals[*right as usize].name;
                left_name.starts_with("a") && right_name.starts_with("b")
            }
            _ => false,
        };

        assert!(func.blocks[0].stmts.iter().any(|stmt| { is_ab_add(stmt) }));
        assert!(!func.blocks[2].stmts.iter().any(|stmt| { is_ab_add(stmt) }));
    }

    #[test]
    fn scalar_track_can_be_disabled_for_rollout_debugging() {
        let mut options = OptimizeOptions::new(OptLevel::O2);
        options.enable_scalar_ssa = false;

        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "no_ssa".to_string(),
                sig: MirFuncSig {
                    params: vec![TyKind::Int64, TyKind::Int64],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "a".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 1,
                        name: "b".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 2,
                        name: "x".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "y".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(
                            2,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(0),
                                MirOperand::Local(1),
                                TyKind::Int64,
                            ),
                        )],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            3,
                            MirRValue::BinaryOp(
                                BinaryOp::Add,
                                MirOperand::Local(0),
                                MirOperand::Local(1),
                                TyKind::Int64,
                            ),
                        )],
                        terminator: Some(MirTerminator::Return(MirOperand::Local(3))),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let result = ScalarSsaOptimizationPass.run(
            &mut module,
            &mut PassContext::new(OptLevel::O2).with_scalar_ssa(options.enable_scalar_ssa),
        );
        assert!(
            !result.changed,
            "debug-disabled scalar track should report unchanged"
        );
        let still_has_add = module.functions[0].blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(3, MirRValue::BinaryOp(BinaryOp::Add, _, _, TyKind::Int64))
                )
            })
        });
        assert!(
            still_has_add,
            "debug-disabled scalar track should leave repeated add intact"
        );
    }

    #[test]
    fn scalar_ssa_pipeline_folds_cross_block_constants() {
        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "sccp_cross_block".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "flag".to_string(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 1,
                        name: "x".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(
                            0,
                            MirRValue::Use(MirOperand::ConstBool(true)),
                        )],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(0),
                            then_block: 2,
                            else_block: 3,
                        }),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(1)))],
                        terminator: Some(MirTerminator::Goto(4)),
                    },
                    MirBlock {
                        id: 3,
                        stmts: vec![MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(2)))],
                        terminator: Some(MirTerminator::Goto(4)),
                    },
                    MirBlock {
                        id: 4,
                        stmts: vec![],
                        terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
            externs: vec![],
            type_layouts: Default::default(),
        };

        optimize_module(&mut module, OptimizeOptions::new(OptLevel::O2))
            .expect("optimization should succeed");
        verify_module(&module).expect("optimized MIR should verify");

        let func = &module.functions[0];
        assert!(func.blocks.len() < 5, "dead branch should be removed");
        assert!(func.blocks.iter().any(|block| matches!(
            block.terminator,
            Some(MirTerminator::Return(MirOperand::ConstInt(1)))
        )));
        assert!(!func.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::Use(MirOperand::ConstInt(2)))
                )
            })
        }));
    }

    #[test]
    fn scalar_strength_reduction_rewrites_float_pi_style_affine_recurrence() {
        let src = r#"
            let sum = 0.0;
            let sign = 1.0;
            let i = 0;

            while (i < 64) {
                let denom = i * 2 + 1;
                sum = sum + sign / denom;
                sign = 0.0 - sign;
                i = i + 1;
            }

            print(sum * 4.0);
        "#;

        let (mir, report) = optimize_source(src, OptLevel::O2);
        let main = main_function(&mir);
        assert!(report
            .passes
            .iter()
            .any(|pass| pass.name == "scalar_ssa_opt" && pass.changed));
        assert!(!main.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::BinaryOp(
                            BinaryOp::Mul,
                            MirOperand::Local(_),
                            MirOperand::ConstInt(2),
                            TyKind::Int64
                        )
                    )
                )
            })
        }));
        assert!(main.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(_),
                            MirOperand::ConstInt(2),
                            TyKind::Int64
                        )
                    )
                )
            })
        }));
    }

    #[test]
    fn scalar_strength_reduction_handles_nested_numeric_loop_benchmark_shape() {
        let src = r#"
            let acc = 0;

            for outer in range(64) run {
                for inner in range(32) run {
                    acc = (acc + outer * 3 + inner * 5) % 2147483647;
                }
            }

            print(acc);
        "#;

        let (mir, report) = optimize_source(src, OptLevel::O2);
        let main = main_function(&mir);

        assert!(report
            .passes
            .iter()
            .any(|pass| pass.name == "scalar_ssa_opt" && pass.changed));
        assert!(main.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(_),
                            MirOperand::ConstInt(3),
                            TyKind::Int64
                        )
                    )
                )
            })
        }));
        assert!(main.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(_),
                            MirOperand::ConstInt(5),
                            TyKind::Int64
                        )
                    )
                )
            })
        }));
        assert!(main.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(_, MirRValue::BinaryOp(BinaryOp::Mod, _, _, TyKind::Int64))
                )
            }) && !block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::BinaryOp(
                            BinaryOp::Mul,
                            _,
                            MirOperand::ConstInt(3),
                            TyKind::Int64
                        )
                    ) | MirStmt::Assign(
                        _,
                        MirRValue::BinaryOp(
                            BinaryOp::Mul,
                            _,
                            MirOperand::ConstInt(5),
                            TyKind::Int64
                        )
                    )
                )
            })
        }));
    }

    #[test]
    fn scalar_track_folds_redundant_loop_bound_recomputation() {
        let src = r#"
            let limit = 100;
            let i = 0;

            while (i < limit + 4) {
                i = i + 1;
            }

            print(i);
        "#;

        let mut mir = source_to_mir(src);
        let report = optimize_module(
            &mut mir,
            OptimizeOptions::new(OptLevel::O2)
                .with_stats_mode(crate::mir::opt::MirStatsMode::Summary),
        )
        .expect("optimization should succeed");
        verify_module(&mir).expect("optimized MIR should verify");
        let main = main_function(&mir);
        assert!(report.after.statements < report.before.statements);
        assert!(main.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(_),
                            MirOperand::ConstInt(104),
                            TyKind::Bool
                        )
                    )
                )
            })
        }));
        assert!(!main.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::ConstInt(100),
                            MirOperand::ConstInt(4),
                            TyKind::Int64
                        )
                    ) | MirStmt::Assign(
                        _,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(_),
                            MirOperand::ConstInt(4),
                            TyKind::Int64
                        )
                    )
                )
            })
        }));
    }

    #[test]
    fn scalar_modular_sum_reduction_uses_periodic_closed_form() {
        let src = r#"
            let limit = 1000;
            let checksum = 7;
            for renamed_index in range(limit) run {
                checksum = checksum + (renamed_index % 29) + 2;
            }
            print(checksum);
        "#;

        // Disable `MidOptPass` first so `MidSCCP` does not constant-fold `1000 / 29` away
        // before we assert `scalar_ssa_opt`'s periodic closed-form division instruction.
        let mut mir = source_to_mir(src);
        let report = optimize_module(&mut mir, OptimizeOptions::new(OptLevel::O2).with_mid_opt(false))
            .expect("optimization should succeed");
        verify_module(&mir).expect("optimized MIR should verify");
        let main = main_function(&mir);
        let cfg = analyze_control_flow(main);
        let dom = DominatorTree::compute(main, &cfg);
        assert!(
            analyze_loops(main, &cfg, &dom).is_empty(),
            "modular reduction did not fold: {main:#?}"
        );
        assert!(report
            .passes
            .iter()
            .any(|pass| pass.name == "scalar_ssa_opt" && pass.changed));
        assert!(main
            .blocks
            .iter()
            .any(|block| block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::BinaryOp(
                            BinaryOp::Div,
                            _,
                            MirOperand::ConstInt(29),
                            TyKind::Int64
                        )
                    )
                )
            })));

        // With full O2 (`MidOptPass` enabled), the loop stays folded and evaluates cleanly
        // down to the exact constant `7 + sum_{i=0..1000} ((i % 29) + 2) = 15902`.
        let (mir_o2, _) = optimize_source(src, OptLevel::O2);
        let main_o2 = main_function(&mir_o2);
        let cfg_o2 = analyze_control_flow(main_o2);
        let dom_o2 = DominatorTree::compute(main_o2, &cfg_o2);
        assert!(analyze_loops(main_o2, &cfg_o2, &dom_o2).is_empty());
        assert!(main_o2.blocks.iter().any(|block| block.stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::Use(MirOperand::ConstInt(15902)))
                    | MirStmt::Assign(_, MirRValue::PrintInt(MirOperand::ConstInt(15902)))
                    | MirStmt::Assign(
                        _,
                        MirRValue::BinaryOp(BinaryOp::Div, _, MirOperand::ConstInt(29), TyKind::Int64)
                    )
            )
        })));
    }

    #[test]
    fn scalar_modular_sum_reduction_rejects_unsafe_tail_product() {
        let src = r#"
            let limit = 1000;
            let checksum = 7;
            for renamed_index in range(limit) run {
                checksum = checksum + (renamed_index % 3037000500) + 2;
            }
            print(checksum);
        "#;

        let (mir, _) = optimize_source(src, OptLevel::O2);
        let main = main_function(&mir);
        let cfg = analyze_control_flow(main);
        let dom = DominatorTree::compute(main, &cfg);
        assert!(
            !analyze_loops(main, &cfg, &dom).is_empty(),
            "unsafe modular reduction was folded: {main:#?}"
        );
    }

    #[test]
    fn scalar_modular_sum_reduction_accepts_runtime_bound_and_io_shell() {
        let src = r#"
            from sys import arg_at;
            let limit = int(arg_at(1));
            let checksum = 0;
            for index in range(limit) run {
                checksum = checksum + (index % 29) + 2;
            }
            print(checksum);
        "#;

        let (mir, _) = optimize_source(src, OptLevel::O2);
        let main = main_function(&mir);
        let cfg = analyze_control_flow(main);
        let dom = DominatorTree::compute(main, &cfg);
        assert!(
            analyze_loops(main, &cfg, &dom).is_empty(),
            "runtime-bound modular reduction did not fold: {main:#?}"
        );
    }

    #[test]
    fn branchy_numeric_counting_loop_stays_optimized_and_debuggable() {
        let src = r#"
            let acc = 0;

            for i in range(1024) run {
                if ((i % 2) == 0) {
                    acc = acc + (i % 17);
                } elif ((i % 3) == 0) {
                    acc = acc + (2147483647 - (i % 11));
                } else {
                    acc = acc + 3;
                }
                acc = acc % 2147483647;
            }

            print(acc);
        "#;

        let before = source_to_mir(src);
        let before_main = main_function(&before);
        let (mir, report) = optimize_source(src, OptLevel::O2);
        let main = main_function(&mir);

        assert!(report
            .passes
            .iter()
            .any(|pass| pass.name == "scalar_ssa_opt" && pass.changed));
        assert!(main.blocks.len() < before_main.blocks.len());
        assert!(
            main.blocks
                .iter()
                .filter(|block| matches!(block.terminator, Some(MirTerminator::Branch { .. })))
                .count()
                >= 2
        );
    }

    #[test]
    fn scalar_strength_reduction_skips_float_induction_variables() {
        let src = r#"
            let sum = 0.0;
            let f = 0.0;

            while (f < 10.0) {
                let y = f * 0.1 + 0.2;
                sum = sum + y;
                f = f + 0.3;
            }

            print(sum);
        "#;

        let (mir, _) = optimize_source(src, OptLevel::O2);
        let main = main_function(&mir);
        assert!(
            main.blocks.iter().any(|block| {
                block.stmts.iter().any(|stmt| {
                    matches!(
                        stmt,
                        MirStmt::Assign(
                            _,
                            MirRValue::BinaryOp(BinaryOp::Mul, _, _, TyKind::Float64)
                        )
                    )
                })
            }),
            "float induction-variable multiply must not be strength-reduced"
        );
    }
}
