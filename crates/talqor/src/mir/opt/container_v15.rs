use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{BinaryOp, UnaryOp};
use crate::hir::TyKind;
use crate::mir::{
    BlockId, LocalId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator,
};

use super::analysis::{
    analyze_control_flow, analyze_induction_variables, analyze_loops, ControlFlowInfo,
    DominatorTree, InductionUpdateOp, LoopInfo,
};
use super::effect::{classify_runtime_call, RuntimeEffect};
use super::escape_v2::{analyze_escape_v2, EscapeAnalysis, EscapeReason};
use super::intrinsic::MirRuntimeIntrinsic;
use super::pass::{MirPass, OptLevel, PassContext, PassResult};
use super::shape::{
    apply_shape_statement, initial_shape_analysis, operand_has_shape, ShapeAnalysis,
};

#[derive(Debug, Default)]
pub struct ListReservedPushPass;

impl MirPass for ListReservedPushPass {
    fn name(&self) -> &'static str {
        "list-reserved-push-v15"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_container_fusion {
            return PassResult::unchanged();
        }

        let mut changed = false;
        for func in &mut module.functions {
            changed |= rewrite_reserved_pushes(func);
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

#[derive(Debug, Default)]
pub struct ListFusedElementLoadPass;

impl MirPass for ListFusedElementLoadPass {
    fn name(&self) -> &'static str {
        "list-fused-element-load-v15"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_container_fusion {
            return PassResult::unchanged();
        }

        let mut changed = false;
        for func in &mut module.functions {
            changed |= rewrite_list_data_loads(func);
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

/// Specializes a local, non-escaping homogeneous numeric/bool list into the v1.7
/// typed-buffer data plane.  The accepted shape is deliberately narrow: a
/// freshly allocated list, one or more statically bounded canonical producer
/// loops, and read-only len/element consumers.  Anything with an unknown use,
/// mixed tags, mutation, alias escape, or insufficient capacity stays on the
/// generic list path.
#[derive(Debug, Default)]
pub struct TypedI64BufferPass;

impl MirPass for TypedI64BufferPass {
    fn name(&self) -> &'static str {
        "typed-buffer-v17"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_container_fusion {
            return PassResult::unchanged();
        }
        let mut changed = false;
        for function in &mut module.functions {
            changed |= rewrite_typed_i64_buffers(function);
        }
        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

fn rewrite_typed_i64_buffers(func: &mut MirFunction) -> bool {
    let cfg = analyze_control_flow(func);
    let dom = DominatorTree::compute(func, &cfg);
    let loops = analyze_loops(func, &cfg, &dom);
    let induction = analyze_induction_variables(func, &loops);
    let sources = func
        .blocks
        .iter()
        .flat_map(|block| {
            block.stmts.iter().filter_map(|stmt| match stmt {
                MirStmt::Assign(dst, MirRValue::RuntimeCall { func, args, .. })
                    if func == "talqor_list_with_capacity"
                        && matches!(args.as_slice(), [MirOperand::ConstInt(cap)] if *cap > 0) =>
                {
                    Some(*dst)
                }
                _ => None,
            })
        })
        .collect::<BTreeSet<_>>();

    let mut accepted = Vec::new();
    let mut claimed_locals = BTreeSet::new();
    for source in sources {
        if claimed_locals.contains(&source) {
            continue;
        }
        let aliases = list_aliases(func, source);
        if aliases.iter().any(|alias| claimed_locals.contains(alias)) {
            continue;
        }
        if let Some(proof) =
            prove_typed_buffer_candidate(func, &cfg, &dom, source, aliases, &loops, &induction)
        {
            claimed_locals.extend(proof.aliases.iter().copied());
            accepted.push(proof);
        }
    }

    for proof in &accepted {
        if let Some(preheader) = proof.hoist_preheader {
            let mut allocation = None;
            for stmt in &mut func.blocks[proof.source_block as usize].stmts {
                if matches!(stmt, MirStmt::Assign(dst, MirRValue::RuntimeCall { func, .. }) if *dst == proof.source && func == "talqor_list_with_capacity")
                {
                    allocation = Some(stmt.clone());
                    let intrinsic = MirRuntimeIntrinsic::BufferI64Clear;
                    *stmt = MirStmt::Assign(
                        proof.source,
                        MirRValue::RuntimeCall {
                            func: intrinsic.runtime_name().to_string(),
                            args: vec![MirOperand::Local(proof.source)],
                            arg_types: intrinsic.arg_types(),
                            ret_ty: intrinsic.ret_ty(),
                        },
                    );
                    break;
                }
            }
            if let Some(mut allocation) = allocation {
                if let MirStmt::Assign(
                    _,
                    MirRValue::RuntimeCall {
                        func,
                        arg_types,
                        ret_ty,
                        ..
                    },
                ) = &mut allocation
                {
                    let intrinsic = proof.kind.new_intrinsic();
                    *func = intrinsic.runtime_name().to_string();
                    *arg_types = intrinsic.arg_types();
                    *ret_ty = intrinsic.ret_ty();
                }
                func.blocks[preheader as usize].stmts.push(allocation);
            }
        }
        for block in &mut func.blocks {
            for stmt in &mut block.stmts {
                let MirStmt::Assign(
                    dst,
                    MirRValue::RuntimeCall {
                        func: callee,
                        args,
                        arg_types,
                        ret_ty,
                    },
                ) = stmt
                else {
                    continue;
                };
                if proof.hoist_preheader.is_none()
                    && callee == "talqor_list_with_capacity"
                    && proof.source == *dst
                {
                    let intrinsic = proof.kind.new_intrinsic();
                    *callee = intrinsic.runtime_name().to_string();
                    *arg_types = intrinsic.arg_types();
                    *ret_ty = intrinsic.ret_ty();
                } else if callee == "talqor_intrinsic_list_push_reserved"
                    && args
                        .first()
                        .and_then(local_operand)
                        .is_some_and(|l| proof.aliases.contains(&l))
                {
                    let intrinsic = proof.kind.push_intrinsic();
                    let value = args[2].clone();
                    *args = vec![args[0].clone(), value];
                    *callee = intrinsic.runtime_name().to_string();
                    *arg_types = intrinsic.arg_types();
                    *ret_ty = intrinsic.ret_ty();
                } else if callee == "talqor_intrinsic_list_get_data_fused_i64"
                    && args
                        .first()
                        .and_then(local_operand)
                        .is_some_and(|l| proof.aliases.contains(&l))
                {
                    let intrinsic = proof.kind.load_intrinsic();
                    func.locals[*dst as usize].ty = proof.kind.ty();
                    *callee = intrinsic.runtime_name().to_string();
                    *arg_types = intrinsic.arg_types();
                    *ret_ty = intrinsic.ret_ty();
                }
            }
        }
    }
    !accepted.is_empty()
}

#[derive(Debug)]
struct TypedI64Proof {
    source: LocalId,
    source_block: BlockId,
    aliases: BTreeSet<LocalId>,
    hoist_preheader: Option<BlockId>,
    kind: TypedBufferKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TypedBufferKind {
    I64,
    F64,
    Bool,
}

impl TypedBufferKind {
    fn from_tag(tag: i64) -> Option<Self> {
        match tag {
            crate::runtime::TAG_INT => Some(Self::I64),
            crate::runtime::TAG_FLOAT => Some(Self::F64),
            crate::runtime::TAG_BOOL => Some(Self::Bool),
            _ => None,
        }
    }

    const fn ty(self) -> TyKind {
        match self {
            Self::I64 => TyKind::Int64,
            Self::F64 => TyKind::Float64,
            Self::Bool => TyKind::Bool,
        }
    }

    const fn new_intrinsic(self) -> MirRuntimeIntrinsic {
        match self {
            Self::I64 => MirRuntimeIntrinsic::BufferI64New,
            Self::F64 => MirRuntimeIntrinsic::BufferF64New,
            Self::Bool => MirRuntimeIntrinsic::BufferBoolNew,
        }
    }

    const fn push_intrinsic(self) -> MirRuntimeIntrinsic {
        match self {
            Self::I64 => MirRuntimeIntrinsic::BufferI64PushUnchecked,
            Self::F64 => MirRuntimeIntrinsic::BufferF64PushUnchecked,
            Self::Bool => MirRuntimeIntrinsic::BufferBoolPushUnchecked,
        }
    }

    const fn load_intrinsic(self) -> MirRuntimeIntrinsic {
        match self {
            Self::I64 => MirRuntimeIntrinsic::BufferI64LoadUnchecked,
            Self::F64 => MirRuntimeIntrinsic::BufferF64LoadUnchecked,
            Self::Bool => MirRuntimeIntrinsic::BufferBoolLoadUnchecked,
        }
    }
}

fn prove_typed_buffer_candidate(
    func: &MirFunction,
    cfg: &ControlFlowInfo,
    dom: &DominatorTree,
    source: LocalId,
    aliases: BTreeSet<LocalId>,
    loops: &[LoopInfo],
    induction: &[super::analysis::InductionVariableInfo],
) -> Option<TypedI64Proof> {
    if aliases.iter().any(|alias| {
        (*alias as usize) < func.sig.params.len()
            || !local_ty(func, *alias).is_some_and(|ty| ty.is_list())
    }) {
        return None;
    }

    let mut alias_defs = BTreeMap::<LocalId, (BlockId, usize, &MirRValue)>::new();
    let mut constructors = Vec::new();
    for block in &func.blocks {
        for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if !aliases.contains(dst) {
                continue;
            }
            if alias_defs.insert(*dst, (block.id, stmt_idx, rvalue)).is_some() {
                return None;
            }
            match rvalue {
                MirRValue::RuntimeCall {
                    func: callee, args, ..
                } if *dst == source && callee == "talqor_list_with_capacity" => {
                    let [MirOperand::ConstInt(cap)] = args.as_slice() else {
                        return None;
                    };
                    if *cap <= 0 {
                        return None;
                    }
                    constructors.push((block.id, stmt_idx, *cap));
                }
                MirRValue::Use(MirOperand::Local(src))
                    if *dst != source && aliases.contains(src) => {}
                _ => return None,
            }
        }
    }
    if alias_defs.len() != aliases.len() {
        return None;
    }
    let [(source_block, ctor_idx, capacity)] = constructors.as_slice() else {
        return None;
    };
    let source_block = *source_block;
    let ctor_idx = *ctor_idx;
    let capacity = *capacity;

    for (&alias, &(def_block, def_idx, rvalue)) in &alias_defs {
        if alias == source {
            continue;
        }
        let MirRValue::Use(MirOperand::Local(src)) = rvalue else {
            return None;
        };
        let &(src_block, src_idx, _) = alias_defs.get(src)?;
        if !stmt_strictly_dominates(dom, (src_block, src_idx), (def_block, def_idx))
            || !stmt_strictly_dominates(dom, (source_block, ctor_idx), (def_block, def_idx))
        {
            return None;
        }
    }

    let mut pushes_by_loop = BTreeMap::<BlockId, i64>::new();
    let mut load_dsts = BTreeSet::<LocalId>::new();
    let mut saw_load = false;
    let mut kind = None;
    for block in &func.blocks {
        for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if !aliases
                .iter()
                .any(|local| rvalue_uses_local(rvalue, *local))
            {
                continue;
            }
            if !stmt_strictly_dominates(dom, (source_block, ctor_idx), (block.id, stmt_idx)) {
                return None;
            }
            for &used_alias in &aliases {
                if rvalue_uses_local(rvalue, used_alias) {
                    let &(def_block, def_idx, _) = alias_defs.get(&used_alias)?;
                    if !stmt_strictly_dominates(dom, (def_block, def_idx), (block.id, stmt_idx)) {
                        return None;
                    }
                }
            }
            match rvalue {
                MirRValue::Use(MirOperand::Local(local))
                    if aliases.contains(local) && aliases.contains(dst) => {}
                MirRValue::RuntimeCall {
                    func: callee, args, ..
                } if args
                    .first()
                    .and_then(local_operand)
                    .is_some_and(|l| aliases.contains(&l))
                    && !args
                        .iter()
                        .skip(1)
                        .any(|arg| aliases.iter().any(|local| operand_uses_local(arg, *local))) =>
                {
                    match callee.as_str() {
                        "talqor_intrinsic_list_push_reserved" => {
                            if args.len() != 3 {
                                return None;
                            }
                            let MirOperand::ConstInt(tag) = args.get(1)? else {
                                return None;
                            };
                            let pushed_kind = TypedBufferKind::from_tag(*tag)?;
                            let val_ty = operand_ty(func, args.get(2)?)?;
                            let val_ty_matches = match pushed_kind {
                                TypedBufferKind::I64 => val_ty == TyKind::Int64,
                                TypedBufferKind::F64 => val_ty == TyKind::Float64,
                                TypedBufferKind::Bool => {
                                    matches!(val_ty, TyKind::Bool | TyKind::Int64)
                                }
                            };
                            if !val_ty_matches {
                                return None;
                            }
                            if kind.is_some_and(|known| known != pushed_kind) {
                                return None;
                            }
                            kind = Some(pushed_kind);
                            let containing = loops
                                .iter()
                                .filter(|info| {
                                    info.body.contains(&block.id)
                                        && !info.body.contains(&source_block)
                                })
                                .collect::<Vec<_>>();
                            if containing.len() != 1 {
                                return None;
                            }
                            let push_loop = containing[0];
                            if block.id == push_loop.header
                                || blocks_reachable_after_update(cfg, push_loop, block.id)
                                    .contains(&block.id)
                            {
                                return None;
                            }
                            let entry = pushes_by_loop.entry(push_loop.header).or_insert(0);
                            *entry = entry.checked_add(1)?;
                        }
                        "talqor_intrinsic_list_get_data_fused_i64" => {
                            if args.len() != 2 || operand_ty(func, &args[1]) != Some(TyKind::Int64)
                            {
                                return None;
                            }
                            saw_load = true;
                            load_dsts.insert(*dst);
                        }
                        "talqor_intrinsic_list_len_known" => {
                            if args.len() != 1 {
                                return None;
                            }
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
        if block.terminator.as_ref().is_some_and(|term| match term {
            MirTerminator::Return(op) | MirTerminator::Branch { cond: op, .. } => {
                aliases.iter().any(|local| operand_uses_local(op, *local))
            }
            MirTerminator::ReturnVoid | MirTerminator::Goto(_) => false,
        }) {
            return None;
        }
    }

    let buffer_kind = kind?;
    let buffer_ty = buffer_kind.ty();
    for &load_dst in &load_dsts {
        if !load_dst_compatible_with_buffer_ty(
            func,
            load_dst,
            &buffer_ty,
            &aliases,
            &load_dsts,
        ) {
            return None;
        }
    }

    let used_blocks = func
        .blocks
        .iter()
        .filter(|block| {
            block.stmts.iter().any(|stmt| {
                let MirStmt::Assign(_, rvalue) = stmt;
                aliases
                    .iter()
                    .any(|local| rvalue_uses_local(rvalue, *local))
            })
        })
        .map(|block| block.id)
        .collect::<BTreeSet<_>>();
    let hoist_loop = loops
        .iter()
        .filter(|info| {
            info.body.contains(&source_block)
                && used_blocks.iter().all(|block| info.body.contains(block))
                && info.preheader.is_some()
        })
        .max_by_key(|info| info.body.len());
    let hoist_preheader = hoist_loop.and_then(|info| info.preheader);
    if let Some(outer_info) = hoist_loop {
        let outer_preheader = outer_info.preheader?;
        if can_reach_target_without_passing_barrier(
            cfg,
            outer_info.header,
            outer_preheader,
            source_block,
        ) {
            return None;
        }
    }

    let mut pushes = 0i64;
    for (header, pushes_per_iter) in pushes_by_loop {
        let loop_info = loops.iter().find(|info| info.header == header)?;
        let loop_preheader = loop_info.preheader?;
        if can_reach_target_without_passing_barrier(
            cfg,
            loop_info.header,
            loop_preheader,
            source_block,
        ) {
            return None;
        }
        let trips = prove_exact_loop_trip_upper_bound(func, loop_info, induction)?;
        let loop_pushes = trips.checked_mul(pushes_per_iter)?;
        pushes = pushes.checked_add(loop_pushes)?;
    }
    if pushes == 0 || pushes > capacity || !saw_load {
        return None;
    }

    Some(TypedI64Proof {
        source,
        source_block,
        aliases,
        hoist_preheader,
        kind: buffer_kind,
    })
}

fn stmt_strictly_dominates(
    dom: &DominatorTree,
    def_site: (BlockId, usize),
    use_site: (BlockId, usize),
) -> bool {
    if def_site.0 == use_site.0 {
        def_site.1 < use_site.1
    } else {
        dom.dominates(def_site.0, use_site.0)
    }
}

fn can_reach_target_without_passing_barrier(
    cfg: &ControlFlowInfo,
    from: BlockId,
    target: BlockId,
    barrier: BlockId,
) -> bool {
    if target == barrier {
        return false;
    }
    let mut visited = BTreeSet::new();
    let mut worklist = Vec::new();
    for &succ in cfg.successors(from) {
        if succ == barrier {
            continue;
        }
        if succ == target {
            return true;
        }
        if visited.insert(succ) {
            worklist.push(succ);
        }
    }
    while let Some(block) = worklist.pop() {
        for &succ in cfg.successors(block) {
            if succ == barrier {
                continue;
            }
            if succ == target {
                return true;
            }
            if visited.insert(succ) {
                worklist.push(succ);
            }
        }
    }
    false
}

fn load_dst_compatible_with_buffer_ty(
    func: &MirFunction,
    dst: LocalId,
    new_ty: &TyKind,
    aliases: &BTreeSet<LocalId>,
    retyped_dsts: &BTreeSet<LocalId>,
) -> bool {
    if local_ty(func, dst).as_ref() == Some(new_ty) {
        return true;
    }
    if (dst as usize) < func.sig.params.len() {
        return false;
    }

    let post_ty = |op: &MirOperand| -> Option<TyKind> {
        match op {
            MirOperand::Local(id) if retyped_dsts.contains(id) => Some(new_ty.clone()),
            _ => operand_ty(func, op),
        }
    };

    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(stmt_dst, rvalue) = stmt;
            if *stmt_dst == dst {
                let is_rewritten_load = matches!(
                    rvalue,
                    MirRValue::RuntimeCall { func: callee, args, .. }
                        if callee == "talqor_intrinsic_list_get_data_fused_i64"
                            && args
                                .first()
                                .and_then(local_operand)
                                .is_some_and(|local| aliases.contains(&local))
                );
                if !is_rewritten_load {
                    return false;
                }
            }
            if !rvalue_uses_local(rvalue, dst) {
                continue;
            }
            let use_compatible = match rvalue {
                MirRValue::Use(MirOperand::Local(src)) if *src == dst => {
                    let target_ty = if retyped_dsts.contains(stmt_dst) {
                        Some(new_ty.clone())
                    } else {
                        local_ty(func, *stmt_dst)
                    };
                    target_ty.as_ref() == Some(new_ty)
                }
                MirRValue::PrintInt(_) | MirRValue::StrFromInt(_) | MirRValue::PowInt(_, _) => {
                    *new_ty == TyKind::Int64
                }
                MirRValue::PrintFloat(_)
                | MirRValue::StrFromFloat(_)
                | MirRValue::PowFloat(_, _) => *new_ty == TyKind::Float64,
                MirRValue::PrintBool(_) => *new_ty == TyKind::Bool,
                MirRValue::UnaryOp(op, _, res_ty) => match op {
                    UnaryOp::Not => *new_ty == TyKind::Bool && *res_ty == TyKind::Bool,
                    UnaryOp::Neg => {
                        res_ty == new_ty && matches!(new_ty, TyKind::Int64 | TyKind::Float64)
                    }
                    _ => *new_ty == TyKind::Int64 && *res_ty == TyKind::Int64,
                },
                MirRValue::BinaryOp(op, left, right, res_ty) => {
                    post_ty(left).as_ref() == Some(new_ty)
                        && post_ty(right).as_ref() == Some(new_ty)
                        && match op {
                            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div => {
                                res_ty == new_ty
                                    && matches!(new_ty, TyKind::Int64 | TyKind::Float64)
                            }
                            BinaryOp::Mod => *new_ty == TyKind::Int64 && *res_ty == TyKind::Int64,
                            BinaryOp::Eq | BinaryOp::Ne | BinaryOp::StrictEq => {
                                *res_ty == TyKind::Bool
                            }
                            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                                *res_ty == TyKind::Bool
                                    && matches!(new_ty, TyKind::Int64 | TyKind::Float64)
                            }
                            BinaryOp::And | BinaryOp::Or => {
                                *new_ty == TyKind::Bool && *res_ty == TyKind::Bool
                            }
                            _ => false,
                        }
                }
                MirRValue::RuntimeCall {
                    args, arg_types, ..
                } => {
                    args.len() == arg_types.len()
                        && args
                            .iter()
                            .zip(arg_types.iter())
                            .all(|(arg, expected)| !operand_uses_local(arg, dst) || expected == new_ty)
                }
                MirRValue::ClosureCall {
                    closure,
                    args,
                    arg_types,
                    ..
                } => {
                    !operand_uses_local(closure, dst)
                        && args.len() == arg_types.len()
                        && args
                            .iter()
                            .zip(arg_types.iter())
                            .all(|(arg, expected)| !operand_uses_local(arg, dst) || expected == new_ty)
                }
                _ => false,
            };
            if !use_compatible {
                return false;
            }
        }
        if let Some(term) = &block.terminator {
            match term {
                MirTerminator::Return(op) if operand_uses_local(op, dst) => {
                    if &func.sig.return_ty != new_ty {
                        return false;
                    }
                }
                MirTerminator::Branch { cond: op, .. } if operand_uses_local(op, dst) => {
                    if *new_ty != TyKind::Bool {
                        return false;
                    }
                }
                _ => {}
            }
        }
    }
    true
}

fn list_aliases(func: &MirFunction, source: LocalId) -> BTreeSet<LocalId> {
    let mut aliases = BTreeSet::from([source]);
    loop {
        let before = aliases.len();
        for block in &func.blocks {
            for stmt in &block.stmts {
                if let MirStmt::Assign(dst, MirRValue::Use(MirOperand::Local(src))) = stmt {
                    if aliases.contains(src) || aliases.contains(dst) {
                        aliases.insert(*dst);
                        aliases.insert(*src);
                    }
                }
            }
        }
        if aliases.len() == before {
            return aliases;
        }
    }
}

fn local_ty(func: &MirFunction, local: LocalId) -> Option<TyKind> {
    func.locals.get(local as usize).map(|info| info.ty.clone())
}

fn operand_ty(func: &MirFunction, operand: &MirOperand) -> Option<TyKind> {
    match operand {
        MirOperand::Local(local) => local_ty(func, *local),
        MirOperand::ConstInt(_) => Some(TyKind::Int64),
        MirOperand::ConstFloat(_) => Some(TyKind::Float64),
        MirOperand::ConstBool(_) => Some(TyKind::Bool),
    }
}

#[derive(Debug, Default)]
pub struct ListPipelineFusionPass;

impl MirPass for ListPipelineFusionPass {
    fn name(&self) -> &'static str {
        "list-pipeline-fusion-v15"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_container_fusion {
            return PassResult::unchanged();
        }

        let mut changed = false;
        for func in &mut module.functions {
            changed |= fuse_list_pipelines(func);
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

fn rewrite_reserved_pushes(func: &mut MirFunction) -> bool {
    let cfg = analyze_control_flow(func);
    let dom = DominatorTree::compute(func, &cfg);
    let loops = analyze_loops(func, &cfg, &dom);
    let induction = analyze_induction_variables(func, &loops);
    let escape = analyze_escape_v2(func);
    let mut changed = false;

    for loop_info in &loops {
        let Some(trips_hint) = estimate_reservation_capacity_hint(func, loop_info, &induction)
        else {
            continue;
        };
        let mut candidate_sources = BTreeMap::<LocalId, BlockId>::new();
        for block_id in &loop_info.body {
            if block_in_nested_inner_loop(*block_id, loop_info, &loops) {
                continue;
            }
            for stmt in &func.blocks[*block_id as usize].stmts {
                if let Some(list) = append_target(stmt) {
                    if let Some((source, source_block)) = list_source_local(func, list) {
                        candidate_sources.entry(source).or_insert(source_block);
                    }
                }
            }
        }

        if candidate_sources.is_empty() {
            continue;
        }

        let mut reserved_aliases = BTreeSet::new();
        for (source, source_block) in candidate_sources {
            if loop_info.body.contains(&source_block)
                || !dom.dominates(source_block, loop_info.header)
            {
                continue;
            }
            let aliases = list_aliases(func, source);
            if !aliases_single_source_from(func, source, source_block, &aliases) {
                continue;
            }
            if aliases
                .iter()
                .any(|alias| local_defined_in_blocks(func, *alias, &loop_info.body))
            {
                continue;
            }
            let Some(pushes_per_iter) =
                validate_loop_list_pushes(func, loop_info, &loops, &aliases, &escape)
            else {
                continue;
            };
            if !loop_has_shape_valid_append_for_aliases(func, loop_info, &aliases) {
                continue;
            }
            let desired_capacity = trips_hint
                .saturating_mul(pushes_per_iter)
                .clamp(0, 1_000_000);
            if let Some(capacity_updated) =
                reserve_list_capacity_for_source(func, source, source_block, desired_capacity)
            {
                changed |= capacity_updated;
                reserved_aliases.extend(aliases);
            }
        }

        if reserved_aliases.is_empty() {
            continue;
        }

        for block_id in &loop_info.body {
            let mut shapes = initial_shape_analysis(func);
            for stmt in &mut func.blocks[*block_id as usize].stmts {
                if rewrite_append_stmt(stmt, &reserved_aliases, &shapes) {
                    changed = true;
                }
                apply_shape_statement(&mut shapes, stmt);
            }
        }
    }

    changed
}

fn block_in_nested_inner_loop(block_id: BlockId, outer: &LoopInfo, loops: &[LoopInfo]) -> bool {
    loops.iter().any(|inner| {
        inner.header != outer.header
            && outer.body.contains(&inner.header)
            && inner.body.contains(&block_id)
    })
}

fn aliases_single_source_from(
    func: &MirFunction,
    source: LocalId,
    source_block: BlockId,
    aliases: &BTreeSet<LocalId>,
) -> bool {
    if aliases
        .iter()
        .any(|alias| (*alias as usize) < func.sig.params.len())
    {
        return false;
    }
    let mut source_constructors = 0usize;
    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if !aliases.contains(dst) {
                continue;
            }
            match rvalue {
                MirRValue::Use(MirOperand::Local(src)) if aliases.contains(src) => {}
                MirRValue::RuntimeCall { func: callee, .. }
                    if *dst == source
                        && block.id == source_block
                        && callee == "talqor_list_with_capacity" =>
                {
                    source_constructors += 1;
                }
                _ => return false,
            }
        }
    }
    source_constructors == 1
}

fn escapes_during_execution(escape: &EscapeAnalysis, local: LocalId) -> bool {
    let root = escape.canonical_local(local);
    escape.reasons.get(&root).is_some_and(|reasons| {
        reasons
            .iter()
            .any(|reason| *reason != EscapeReason::Returned)
    })
}

fn validate_loop_list_pushes(
    func: &MirFunction,
    loop_info: &LoopInfo,
    loops: &[LoopInfo],
    aliases: &BTreeSet<LocalId>,
    escape: &EscapeAnalysis,
) -> Option<i64> {
    let list_escaped = aliases
        .iter()
        .any(|alias| escapes_during_execution(escape, *alias));
    let mut pushes_per_iter = 0i64;
    let mut saw_external_impure_call = false;

    for block_id in &loop_info.body {
        for stmt in &func.blocks[*block_id as usize].stmts {
            let MirStmt::Assign(_, rvalue) = stmt;
            let uses_alias = aliases
                .iter()
                .any(|alias| rvalue_uses_local(rvalue, *alias));
            if uses_alias {
                let MirRValue::RuntimeCall {
                    func: callee, args, ..
                } = rvalue
                else {
                    return None;
                };
                let first_is_alias = args
                    .first()
                    .and_then(local_operand)
                    .is_some_and(|local| aliases.contains(&local));
                let tail_uses_alias = args
                    .iter()
                    .skip(1)
                    .any(|arg| aliases.iter().any(|alias| operand_uses_local(arg, *alias)));
                if !first_is_alias || tail_uses_alias {
                    return None;
                }
                match callee.as_str() {
                    "talqor_append"
                    | "talqor_list_push"
                    | "talqor_intrinsic_list_push_reserved" => {
                        if block_in_nested_inner_loop(*block_id, loop_info, loops) {
                            return None;
                        }
                        pushes_per_iter = pushes_per_iter.checked_add(1)?;
                    }
                    "talqor_list_len"
                    | "talqor_intrinsic_list_len_known"
                    | "talqor_list_get_tag"
                    | "talqor_list_get_data"
                    | "talqor_list_get_data_f64"
                    | "talqor_intrinsic_list_get_data_fused_i64"
                    | "talqor_list_set"
                    | "talqor_list_set_f64"
                    | "talqor_list_slice"
                    | "talqor_arc_retain" => {}
                    _ => return None,
                }
            } else {
                match rvalue {
                    MirRValue::Call { .. } | MirRValue::ClosureCall { .. } => {
                        saw_external_impure_call = true;
                    }
                    MirRValue::RuntimeCall { func: callee, .. } => {
                        if !matches!(
                            classify_runtime_call(callee),
                            RuntimeEffect::Pure
                                | RuntimeEffect::ReadOnly
                                | RuntimeEffect::AllocOnly
                        ) && callee != "talqor_arc_retain"
                        {
                            saw_external_impure_call = true;
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    if list_escaped && saw_external_impure_call {
        return None;
    }
    (pushes_per_iter > 0).then_some(pushes_per_iter)
}

fn loop_has_shape_valid_append_for_aliases(
    func: &MirFunction,
    loop_info: &LoopInfo,
    aliases: &BTreeSet<LocalId>,
) -> bool {
    for block_id in &loop_info.body {
        let mut shapes = initial_shape_analysis(func);
        for stmt in &func.blocks[*block_id as usize].stmts {
            if let MirStmt::Assign(_, MirRValue::RuntimeCall { func: callee, args, .. }) = stmt {
                if matches!(
                    callee.as_str(),
                    "talqor_append"
                        | "talqor_list_push"
                        | "talqor_intrinsic_list_push_reserved"
                ) && args.len() == 3
                    && args
                        .first()
                        .and_then(local_operand)
                        .is_some_and(|local| aliases.contains(&local))
                    && operand_has_shape(&shapes, &args[0], TyKind::untyped_list())
                {
                    return true;
                }
            }
            apply_shape_statement(&mut shapes, stmt);
        }
    }
    false
}

fn rewrite_list_data_loads(func: &mut MirFunction) -> bool {
    let cfg = analyze_control_flow(func);
    let dom = DominatorTree::compute(func, &cfg);
    let loops = analyze_loops(func, &cfg, &dom);
    let induction = analyze_induction_variables(func, &loops);
    let escape = analyze_escape_v2(func);
    let mut changed = false;

    for loop_info in &loops {
        let Some(guard) = list_guard_for_loop(func, &cfg, &dom, loop_info, &induction, &escape)
        else {
            continue;
        };
        for block_id in &loop_info.body {
            if *block_id == loop_info.header || !dom.dominates(guard.then_block, *block_id) {
                continue;
            }
            if guard.after_update_blocks.contains(block_id) && Some(*block_id) != guard.update_block
            {
                continue;
            }
            let mut shapes = initial_shape_analysis(func);
            if let Some(preheader) = loop_info.preheader {
                if dom.dominates(preheader, *block_id) {
                    for pre_stmt in &func.blocks[preheader as usize].stmts {
                        apply_shape_statement(&mut shapes, pre_stmt);
                    }
                }
            }
            for (stmt_idx, stmt) in func.blocks[*block_id as usize].stmts.iter_mut().enumerate() {
                if Some(*block_id) == guard.update_block
                    && guard
                        .update_stmt_idx
                        .is_some_and(|update_idx| stmt_idx >= update_idx)
                {
                    apply_shape_statement(&mut shapes, stmt);
                    continue;
                }
                let use_site = (*block_id, stmt_idx);
                if let MirStmt::Assign(
                    _,
                    MirRValue::RuntimeCall {
                        func: callee,
                        args,
                        arg_types,
                        ret_ty,
                    },
                ) = stmt
                {
                    let matches_guarded_index = |op: &MirOperand| -> bool {
                        local_operand(op).is_some_and(|idx| {
                            idx == guard.index
                                || guard.index_copies.get(&idx).is_some_and(|&def_site| {
                                    stmt_strictly_dominates(&dom, def_site, use_site)
                                })
                        })
                    };
                    if callee == "talqor_list_get_data" && args.len() == 2 {
                        let list_ok = args
                            .first()
                            .and_then(local_operand)
                            .is_some_and(|list| guard.aliases.contains(&list));
                        let index_ok = args.get(1).is_some_and(matches_guarded_index);
                        if list_ok
                            && index_ok
                            && operand_has_shape(&shapes, &args[0], TyKind::untyped_list())
                        {
                            let intrinsic = MirRuntimeIntrinsic::ListGetDataFusedI64;
                            *callee = intrinsic.runtime_name().to_string();
                            *arg_types = intrinsic.arg_types();
                            *ret_ty = intrinsic.ret_ty();
                            changed = true;
                        }
                    } else if guard.proven_nonnegative
                        && typed_list_access_expected_arity(callee)
                            .is_some_and(|expected| args.len() == expected)
                    {
                        let list_ok = args
                            .first()
                            .and_then(local_operand)
                            .is_some_and(|list| guard.aliases.contains(&list));
                        let index_ok = args.get(1).is_some_and(matches_guarded_index);
                        if list_ok
                            && index_ok
                            && operand_has_shape(&shapes, &args[0], TyKind::untyped_list())
                            && args.last() != Some(&MirOperand::ConstInt(0))
                        {
                            if let Some(check_mode) = args.last_mut() {
                                *check_mode = MirOperand::ConstInt(0);
                                changed = true;
                            }
                        }
                    }
                }
                apply_shape_statement(&mut shapes, stmt);
            }
        }
    }

    changed
}

fn append_target(stmt: &MirStmt) -> Option<LocalId> {
    let MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. }) = stmt else {
        return None;
    };
    if !matches!(
        func.as_str(),
        "talqor_append" | "talqor_list_push" | "talqor_intrinsic_list_push_reserved"
    ) {
        return None;
    }
    args.first().and_then(local_operand)
}

fn rewrite_append_stmt(
    stmt: &mut MirStmt,
    reserved_lists: &BTreeSet<LocalId>,
    shapes: &ShapeAnalysis,
) -> bool {
    let MirStmt::Assign(
        _,
        MirRValue::RuntimeCall {
            func,
            args,
            arg_types,
            ret_ty,
            ..
        },
    ) = stmt
    else {
        return false;
    };
    if args.len() != 3 {
        return false;
    }
    let Some(list) = args.first().and_then(local_operand) else {
        return false;
    };
    if !reserved_lists.contains(&list)
        || !operand_has_shape(shapes, &args[0], TyKind::untyped_list())
    {
        return false;
    }
    if matches!(func.as_str(), "talqor_append" | "talqor_list_push") {
        let intrinsic = MirRuntimeIntrinsic::ListPushReserved;
        *func = intrinsic.runtime_name().to_string();
        *arg_types = intrinsic.arg_types();
        *ret_ty = intrinsic.ret_ty();
        true
    } else {
        false
    }
}

fn reserve_list_capacity_for_source(
    func: &mut MirFunction,
    source: LocalId,
    source_block: BlockId,
    capacity: i64,
) -> Option<bool> {
    for stmt in &mut func.blocks[source_block as usize].stmts {
        let MirStmt::Assign(
            dst,
            MirRValue::RuntimeCall {
                func: callee, args, ..
            },
        ) = stmt
        else {
            continue;
        };
        if *dst != source || callee != "talqor_list_with_capacity" {
            continue;
        }
        let Some(MirOperand::ConstInt(existing)) = args.first_mut() else {
            continue;
        };
        if *existing < capacity {
            *existing = capacity;
            return Some(true);
        }
        return Some(false);
    }
    None
}

fn fuse_list_pipelines(func: &mut MirFunction) -> bool {
    let mut changed = false;
    while let Some(pattern) = find_list_pipeline_pattern(func) {
        apply_list_pipeline_pattern(func, pattern);
        changed = true;
    }
    changed
}

#[derive(Debug, Clone)]
struct ListPipelinePattern {
    source_block: BlockId,
    append_block: BlockId,
    append_stmt_idx: usize,
    append_data: MirOperand,
    consumer: ListPipelineConsumer,
}

#[derive(Debug, Clone)]
struct ListPipelineConsumer {
    preheader: BlockId,
    header: BlockId,
    body: BlockId,
    exit: BlockId,
    value: LocalId,
    load_stmt_idx: usize,
    update_stmt_idx: usize,
    preheader_prefix: Vec<MirStmt>,
    mode: ListPipelineConsumerMode,
}

#[derive(Debug, Clone)]
enum ListPipelineConsumerMode {
    Straight,
    Filter {
        cond: MirOperand,
        then_block: BlockId,
        else_block: BlockId,
        reduce_block: BlockId,
    },
}

fn find_list_pipeline_pattern(func: &MirFunction) -> Option<ListPipelinePattern> {
    for block in &func.blocks {
        for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
            let Some((list, data)) = append_target_and_data(stmt) else {
                continue;
            };
            let Some((_, source_block)) = list_source_local(func, list) else {
                continue;
            };
            let Some(consumer) = find_list_pipeline_consumer(func, list) else {
                continue;
            };
            if !matches!(consumer.mode, ListPipelineConsumerMode::Filter { .. })
                && !append_block_is_filter_arm(func, block.id)
            {
                continue;
            }
            if !list_has_only_pipeline_uses(func, list, block.id, stmt_idx, &consumer) {
                continue;
            }
            return Some(ListPipelinePattern {
                source_block,
                append_block: block.id,
                append_stmt_idx: stmt_idx,
                append_data: data,
                consumer,
            });
        }
    }
    None
}

fn append_target_and_data(stmt: &MirStmt) -> Option<(LocalId, MirOperand)> {
    let MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. }) = stmt else {
        return None;
    };
    if !matches!(
        func.as_str(),
        "talqor_append" | "talqor_list_push" | "talqor_intrinsic_list_push_reserved"
    ) {
        return None;
    }
    let list = args.first().and_then(local_operand)?;
    let data = args.get(2)?.clone();
    Some((list, data))
}

fn find_list_pipeline_consumer(func: &MirFunction, list: LocalId) -> Option<ListPipelineConsumer> {
    for preheader in &func.blocks {
        let Some(MirTerminator::Goto(header)) = preheader.terminator.as_ref() else {
            continue;
        };
        let Some((idx, len, preheader_prefix)) =
            match_consumer_preheader(func, preheader, *header, list)
        else {
            continue;
        };
        let Some((body, exit)) = match_consumer_header(func, *header, idx, len, list) else {
            continue;
        };
        let Some((value, load_stmt_idx, update_stmt_idx, mode)) =
            match_consumer_body(func, body, *header, idx, list)
        else {
            continue;
        };
        return Some(ListPipelineConsumer {
            preheader: preheader.id,
            header: *header,
            body,
            exit,
            value,
            load_stmt_idx,
            update_stmt_idx,
            preheader_prefix,
            mode,
        });
    }
    None
}

fn match_consumer_preheader(
    func: &MirFunction,
    block: &crate::mir::MirBlock,
    header: BlockId,
    list: LocalId,
) -> Option<(LocalId, LocalId, Vec<MirStmt>)> {
    let (idx, len) = header_index_and_len(func, header)?;
    if !block.stmts.iter().any(|stmt| {
        matches!(
            stmt,
            MirStmt::Assign(dst, MirRValue::Use(MirOperand::ConstInt(0))) if *dst == idx
        )
    }) {
        return None;
    }
    let mut len_matches_list = false;
    for stmt in &block.stmts {
        let MirStmt::Assign(dst, rvalue) = stmt;
        match rvalue {
            MirRValue::RuntimeCall { func, args, .. }
                if *dst == len
                    && func == "talqor_intrinsic_list_len_known"
                    && matches!(args.as_slice(), [MirOperand::Local(local)] if *local == list) =>
            {
                len_matches_list = true;
            }
            _ => {}
        }
    }
    if !len_matches_list {
        return None;
    }
    let preheader_prefix = block
        .stmts
        .iter()
        .filter(|stmt| {
            let MirStmt::Assign(dst, _) = stmt;
            *dst != idx && *dst != len && !stmt_uses_local(stmt, list)
        })
        .cloned()
        .collect::<Vec<_>>();
    Some((idx, len, preheader_prefix))
}

fn header_index_and_len(func: &MirFunction, header: BlockId) -> Option<(LocalId, LocalId)> {
    let header_block = &func.blocks[header as usize];
    let MirTerminator::Branch { cond, .. } = header_block.terminator.as_ref()? else {
        return None;
    };
    let cond_local = local_operand(cond)?;
    let Some(MirRValue::BinaryOp(BinaryOp::Lt, left, right, TyKind::Bool)) =
        defining_rvalue_in_block(header_block, cond_local)
    else {
        return None;
    };
    Some((local_operand(left)?, local_operand(right)?))
}

fn match_consumer_header(
    func: &MirFunction,
    header: BlockId,
    idx: LocalId,
    len: LocalId,
    list: LocalId,
) -> Option<(BlockId, BlockId)> {
    let header_block = &func.blocks[header as usize];
    let MirTerminator::Branch {
        cond,
        then_block,
        else_block,
    } = header_block.terminator.as_ref()?
    else {
        return None;
    };
    let cond_local = local_operand(cond)?;
    let Some(MirRValue::BinaryOp(BinaryOp::Lt, left, right, TyKind::Bool)) =
        defining_rvalue_in_block(header_block, cond_local)
    else {
        return None;
    };
    if local_operand(left) != Some(idx) || local_operand(right) != Some(len) {
        return None;
    }
    if consumer_block_has_fused_load(func, *then_block, list, idx) {
        return Some((*then_block, *else_block));
    }
    if consumer_block_has_fused_load(func, *else_block, list, idx) {
        return Some((*else_block, *then_block));
    }
    None
}

fn match_consumer_body(
    func: &MirFunction,
    body: BlockId,
    header: BlockId,
    idx: LocalId,
    list: LocalId,
) -> Option<(LocalId, usize, usize, ListPipelineConsumerMode)> {
    let body_block = &func.blocks[body as usize];
    let (load_stmt_idx, value) = body_block
        .stmts
        .iter()
        .enumerate()
        .find_map(|(stmt_idx, stmt)| match stmt {
            MirStmt::Assign(
                dst,
                MirRValue::RuntimeCall {
                    func: callee, args, ..
                },
            ) if callee == "talqor_intrinsic_list_get_data_fused_i64"
                && matches!(args.as_slice(), [MirOperand::Local(call_list), MirOperand::Local(call_idx)] if *call_list == list && *call_idx == idx) =>
            {
                Some((stmt_idx, *dst))
            }
            _ => None,
        })?;
    let update_stmt_idx = body_block
        .stmts
        .iter()
        .enumerate()
        .skip(load_stmt_idx + 1)
        .find_map(|(stmt_idx, stmt)| {
            if stmt_assigns_index_update(stmt, idx) {
                Some(stmt_idx)
            } else {
                None
            }
        })?;
    let mode = match body_block.terminator.as_ref()? {
        MirTerminator::Goto(target) if *target == header => ListPipelineConsumerMode::Straight,
        MirTerminator::Branch {
            cond,
            then_block,
            else_block,
        } if *then_block == header || *else_block == header => {
            let reduce_block = if *then_block == header {
                *else_block
            } else {
                *then_block
            };
            if !matches!(
                func.blocks[reduce_block as usize].terminator.as_ref(),
                Some(MirTerminator::Goto(target)) if *target == header
            ) {
                return None;
            }
            ListPipelineConsumerMode::Filter {
                cond: cond.clone(),
                then_block: *then_block,
                else_block: *else_block,
                reduce_block,
            }
        }
        _ => return None,
    };
    Some((value, load_stmt_idx, update_stmt_idx, mode))
}

fn consumer_block_has_fused_load(
    func: &MirFunction,
    block: BlockId,
    list: LocalId,
    idx: LocalId,
) -> bool {
    func.blocks
        .get(block as usize)
        .map(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::RuntimeCall {
                            func,
                            args,
                            ..
                        },
                    ) if func == "talqor_intrinsic_list_get_data_fused_i64"
                        && matches!(args.as_slice(), [MirOperand::Local(call_list), MirOperand::Local(call_idx)] if *call_list == list && *call_idx == idx)
                )
            })
        })
        .unwrap_or(false)
}

fn append_block_is_filter_arm(func: &MirFunction, append_block: BlockId) -> bool {
    let cfg = analyze_control_flow(func);
    cfg.predecessors(append_block).iter().any(|pred| {
        let pred_block = &func.blocks[*pred as usize];
        matches!(
            pred_block.terminator.as_ref(),
            Some(MirTerminator::Branch {
                then_block,
                else_block,
                ..
            }) if *then_block == append_block || *else_block == append_block
        ) && pred_block.stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(
                    _,
                    MirRValue::RuntimeCall {
                        func,
                        ..
                    },
                ) if matches!(
                    func.as_str(),
                    "talqor_intrinsic_list_get_data_fused_i64"
                        | "talqor_intrinsic_typed_list_load_i64"
                        | "talqor_intrinsic_typed_list_load_f64"
                        | "talqor_intrinsic_typed_list_load_ptr"
                )
            )
        })
    })
}

fn list_has_only_pipeline_uses(
    func: &MirFunction,
    list: LocalId,
    append_block: BlockId,
    append_stmt_idx: usize,
    consumer: &ListPipelineConsumer,
) -> bool {
    let mut append_uses = 0usize;
    for block in &func.blocks {
        for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
            if !stmt_uses_local(stmt, list) {
                continue;
            }
            let MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. }) = stmt else {
                return false;
            };
            let first_arg_is_list =
                matches!(args.first(), Some(MirOperand::Local(local)) if *local == list);
            if !first_arg_is_list {
                return false;
            }
            let allowed_append = block.id == append_block
                && stmt_idx == append_stmt_idx
                && matches!(
                    func.as_str(),
                    "talqor_append" | "talqor_list_push" | "talqor_intrinsic_list_push_reserved"
                );
            if allowed_append {
                append_uses += 1;
                continue;
            }
            let allowed_consumer = match func.as_str() {
                "talqor_intrinsic_list_len_known" => block.id == consumer.preheader,
                "talqor_intrinsic_list_get_data_fused_i64" | "talqor_list_get_tag" => {
                    block.id == consumer.body
                }
                _ => false,
            };
            if !allowed_consumer {
                return false;
            }
        }
    }
    append_uses == 1
}

fn apply_list_pipeline_pattern(func: &mut MirFunction, pattern: ListPipelinePattern) {
    let replacement_value = pattern.append_data.clone();
    if !pattern.consumer.preheader_prefix.is_empty() {
        let source_block = &mut func.blocks[pattern.source_block as usize];
        source_block
            .stmts
            .extend(pattern.consumer.preheader_prefix.clone());
    }
    insert_pipeline_fusion_marker(func, pattern.source_block);

    match pattern.consumer.mode.clone() {
        ListPipelineConsumerMode::Straight => {
            let consumer_stmts = substituted_consumer_stmts(
                &func.blocks[pattern.consumer.body as usize].stmts,
                pattern.consumer.load_stmt_idx + 1,
                pattern.consumer.update_stmt_idx,
                pattern.consumer.value,
                &replacement_value,
            );
            let append_block = &mut func.blocks[pattern.append_block as usize];
            let mut replacement = Vec::with_capacity(
                append_block.stmts.len() + consumer_stmts.len().saturating_sub(1),
            );
            replacement.extend_from_slice(&append_block.stmts[..pattern.append_stmt_idx]);
            replacement.extend(consumer_stmts);
            replacement.extend_from_slice(&append_block.stmts[pattern.append_stmt_idx + 1..]);
            append_block.stmts = replacement;
        }
        ListPipelineConsumerMode::Filter {
            cond,
            then_block,
            else_block,
            reduce_block,
        } => {
            let update_block = func.blocks.len() as BlockId;
            let original_terminator = func.blocks[pattern.append_block as usize]
                .terminator
                .clone();
            let after_append = func.blocks[pattern.append_block as usize].stmts
                [pattern.append_stmt_idx + 1..]
                .to_vec();
            func.blocks.push(crate::mir::MirBlock {
                id: update_block,
                stmts: after_append,
                terminator: original_terminator,
            });

            let filter_stmts = substituted_consumer_stmts(
                &func.blocks[pattern.consumer.body as usize].stmts,
                pattern.consumer.load_stmt_idx + 1,
                pattern.consumer.update_stmt_idx,
                pattern.consumer.value,
                &replacement_value,
            );
            let append_block = &mut func.blocks[pattern.append_block as usize];
            let mut replacement = Vec::with_capacity(pattern.append_stmt_idx + filter_stmts.len());
            replacement.extend_from_slice(&append_block.stmts[..pattern.append_stmt_idx]);
            replacement.extend(filter_stmts);
            append_block.stmts = replacement;
            append_block.terminator = Some(MirTerminator::Branch {
                cond: substitute_operand(cond, pattern.consumer.value, &replacement_value),
                then_block: if then_block == pattern.consumer.header {
                    update_block
                } else {
                    reduce_block
                },
                else_block: if else_block == pattern.consumer.header {
                    update_block
                } else {
                    reduce_block
                },
            });

            let reduce = &mut func.blocks[reduce_block as usize];
            for stmt in &mut reduce.stmts {
                substitute_stmt_local(stmt, pattern.consumer.value, &replacement_value);
            }
            reduce.terminator = Some(MirTerminator::Goto(update_block));
        }
    }

    let preheader = &mut func.blocks[pattern.consumer.preheader as usize];
    preheader.stmts.clear();
    preheader.terminator = Some(MirTerminator::Goto(pattern.consumer.exit));
}

fn insert_pipeline_fusion_marker(func: &mut MirFunction, block: BlockId) {
    let intrinsic = MirRuntimeIntrinsic::ListPipelineFusionHit;
    let local = add_local(func, "__list_pipeline_fusion_hit", TyKind::Int64);
    func.blocks[block as usize].stmts.push(MirStmt::Assign(
        local,
        MirRValue::RuntimeCall {
            func: intrinsic.runtime_name().to_string(),
            args: vec![MirOperand::ConstInt(0)],
            arg_types: intrinsic.arg_types(),
            ret_ty: intrinsic.ret_ty(),
        },
    ));
}

fn substituted_consumer_stmts(
    stmts: &[MirStmt],
    start: usize,
    end: usize,
    value: LocalId,
    replacement: &MirOperand,
) -> Vec<MirStmt> {
    stmts[start..end]
        .iter()
        .cloned()
        .map(|mut stmt| {
            substitute_stmt_local(&mut stmt, value, replacement);
            stmt
        })
        .collect()
}

fn list_source_local(func: &MirFunction, list: LocalId) -> Option<(LocalId, BlockId)> {
    let mut current = list;
    let mut seen = BTreeSet::new();
    loop {
        if !seen.insert(current) {
            return None;
        }
        let mut source = None;
        for block in &func.blocks {
            for stmt in &block.stmts {
                let MirStmt::Assign(dst, rvalue) = stmt;
                if *dst != current {
                    continue;
                }
                match rvalue {
                    MirRValue::Use(MirOperand::Local(local)) => {
                        source = Some(*local);
                    }
                    MirRValue::RuntimeCall { func, .. }
                        if func == "talqor_list_with_capacity" || func == "talqor_list_new" =>
                    {
                        return Some((current, block.id));
                    }
                    _ => {}
                }
            }
        }
        current = source?;
    }
}

fn prove_exact_loop_trip_upper_bound(
    func: &MirFunction,
    loop_info: &LoopInfo,
    induction: &[super::analysis::InductionVariableInfo],
) -> Option<i64> {
    let preheader = loop_info.preheader?;
    let header = &func.blocks[loop_info.header as usize];
    let MirTerminator::Branch {
        cond,
        then_block,
        else_block,
    } = header.terminator.as_ref()?
    else {
        return None;
    };
    if !loop_info.body.contains(then_block) || loop_info.body.contains(else_block) {
        return None;
    }
    let cond_local = local_operand(cond)?;
    let (cond_stmt_idx, MirRValue::BinaryOp(cmp_op, left, right, TyKind::Bool)) =
        last_defining_rvalue_in_block(header, cond_local)?
    else {
        return None;
    };
    if !matches!(cmp_op, BinaryOp::Lt | BinaryOp::Gt) {
        return None;
    }

    let cfg = analyze_control_flow(func);
    let dom = DominatorTree::compute(func, &cfg);

    if let Some(info) = induction.iter().find(|info| {
        info.loop_header == loop_info.header
            && info.ty == TyKind::Int64
            && (Some(info.local) == local_operand(left)
                || Some(info.local) == local_operand(right))
    }) {
        if header
            .stmts
            .iter()
            .any(|stmt| matches!(stmt, MirStmt::Assign(dst, _) if *dst == info.local))
        {
            return None;
        }
        if loop_info.latches.is_empty()
            || info.update_block == loop_info.header
            || !loop_info
                .latches
                .iter()
                .all(|latch| dom.dominates(info.update_block, *latch))
            || blocks_reachable_after_update(&cfg, loop_info, info.update_block)
                .contains(&info.update_block)
        {
            return None;
        }

        let (expects_positive_step, stop_operand) = if local_operand(left) == Some(info.local) {
            (*cmp_op == BinaryOp::Lt, right)
        } else {
            (*cmp_op == BinaryOp::Gt, left)
        };

        let start = unique_assigned_const_int_in_block(func, preheader, info.local)?;
        let raw_step = resolve_loop_invariant_const_int(
            func,
            &dom,
            loop_info,
            preheader,
            &info.step,
            cond_stmt_idx,
        )?;
        let signed_step = match info.update_op {
            InductionUpdateOp::Add => i128::from(raw_step),
            InductionUpdateOp::Sub => -i128::from(raw_step),
        };
        if signed_step == 0 || (signed_step > 0) != expects_positive_step {
            return None;
        }
        let stop = resolve_loop_invariant_const_int(
            func,
            &dom,
            loop_info,
            preheader,
            stop_operand,
            cond_stmt_idx,
        )?;
        return exact_strided_trip_count(start, stop, signed_step);
    }

    estimate_named_trip_count(
        func,
        &cfg,
        loop_info,
        &dom,
        *cmp_op,
        left,
        right,
        cond_stmt_idx,
    )
}

fn estimate_reservation_capacity_hint(
    func: &MirFunction,
    loop_info: &LoopInfo,
    induction: &[super::analysis::InductionVariableInfo],
) -> Option<i64> {
    prove_exact_loop_trip_upper_bound(func, loop_info, induction)
        .map(|trips| trips.clamp(0, 1_000_000))
}

fn exact_strided_trip_count(start: i64, stop: i64, signed_step: i128) -> Option<i64> {
    if signed_step > 0 {
        if start >= stop {
            return Some(0);
        }
        let step128 = signed_step;
        let dist = i128::from(stop) - i128::from(start);
        let trips = (dist + step128 - 1) / step128;
        let final_index = i128::from(start).checked_add(trips.checked_mul(step128)?)?;
        let _ = i64::try_from(final_index).ok()?;
        i64::try_from(trips).ok()
    } else if signed_step < 0 {
        if start <= stop {
            return Some(0);
        }
        let step128 = -signed_step;
        let dist = i128::from(start) - i128::from(stop);
        let trips = (dist + step128 - 1) / step128;
        let final_index = i128::from(start).checked_sub(trips.checked_mul(step128)?)?;
        let _ = i64::try_from(final_index).ok()?;
        i64::try_from(trips).ok()
    } else {
        None
    }
}

fn estimate_named_trip_count(
    func: &MirFunction,
    cfg: &ControlFlowInfo,
    loop_info: &LoopInfo,
    dom: &DominatorTree,
    cmp_op: BinaryOp,
    left: &MirOperand,
    right: &MirOperand,
    cond_stmt_idx: usize,
) -> Option<i64> {
    let preheader = loop_info.preheader?;
    let header = &func.blocks[loop_info.header as usize];
    let (index_id, expects_positive_step, stop_operand) =
        if let Some(id) = local_operand(left).filter(|id| {
            func.locals
                .get(*id as usize)
                .is_some_and(|local| local.name.ends_with("_index"))
        }) {
            (id, cmp_op == BinaryOp::Lt, right)
        } else if let Some(id) = local_operand(right).filter(|id| {
            func.locals
                .get(*id as usize)
                .is_some_and(|local| local.name.ends_with("_index"))
        }) {
            (id, cmp_op == BinaryOp::Gt, left)
        } else {
            return None;
        };

    if header
        .stmts
        .iter()
        .any(|stmt| matches!(stmt, MirStmt::Assign(dst, _) if *dst == index_id))
    {
        return None;
    }

    let stem = func.locals.get(index_id as usize)?.name.strip_suffix("_index")?;
    let stop_local = func
        .locals
        .iter()
        .find(|candidate| candidate.name == format!("{stem}_stop"))
        .map(|candidate| candidate.id)?;
    let step_local = func
        .locals
        .iter()
        .find(|candidate| candidate.name == format!("{stem}_step"))
        .map(|candidate| candidate.id)?;

    if local_defined_in_blocks(func, stop_local, &loop_info.body)
        || local_defined_in_blocks(func, step_local, &loop_info.body)
    {
        return None;
    }

    let start = unique_assigned_const_int_in_block(func, preheader, index_id)?;
    let step = unique_assigned_const_int_in_block(func, preheader, step_local)?;
    if step == 0 || (step > 0) != expects_positive_step {
        return None;
    }

    let stop = match stop_operand {
        MirOperand::Local(local) if *local == stop_local => {
            unique_assigned_const_int_in_block(func, preheader, stop_local)?
        }
        _ => resolve_loop_invariant_const_int(
            func,
            dom,
            loop_info,
            preheader,
            stop_operand,
            cond_stmt_idx,
        )?,
    };

    if !named_index_has_dominating_step_update(
        func,
        cfg,
        loop_info,
        dom,
        index_id,
        step_local,
        step,
    ) {
        return None;
    }

    exact_strided_trip_count(start, stop, i128::from(step))
}

fn named_index_has_dominating_step_update(
    func: &MirFunction,
    cfg: &ControlFlowInfo,
    loop_info: &LoopInfo,
    dom: &DominatorTree,
    index_id: LocalId,
    step_local: LocalId,
    step: i64,
) -> bool {
    if loop_info.latches.is_empty() {
        return false;
    }
    let mut defs = Vec::new();
    for block_id in &loop_info.body {
        for (stmt_idx, stmt) in func.blocks[*block_id as usize].stmts.iter().enumerate() {
            let MirStmt::Assign(dst, _) = stmt;
            if *dst == index_id {
                defs.push((*block_id, stmt_idx));
            }
        }
    }
    let [(update_block, update_idx)] = defs.as_slice() else {
        return false;
    };
    if *update_block == loop_info.header
        || !loop_info
            .latches
            .iter()
            .all(|latch| dom.dominates(*update_block, *latch))
        || blocks_reachable_after_update(cfg, loop_info, *update_block).contains(update_block)
    {
        return false;
    }
    let block = &func.blocks[*update_block as usize];
    let MirStmt::Assign(_, rvalue) = &block.stmts[*update_idx];
    let matches_add = |rv: &MirRValue| -> bool {
        matches!(
            rv,
            MirRValue::BinaryOp(BinaryOp::Add, lhs, rhs, TyKind::Int64)
                if (*lhs == MirOperand::Local(index_id)
                    && (*rhs == MirOperand::Local(step_local) || *rhs == MirOperand::ConstInt(step)))
                || (*rhs == MirOperand::Local(index_id)
                    && (*lhs == MirOperand::Local(step_local) || *lhs == MirOperand::ConstInt(step)))
        )
    };
    if matches_add(rvalue) {
        return true;
    }
    if let MirRValue::Use(MirOperand::Local(temp)) = rvalue {
        let temp_defs = block.stmts[..*update_idx]
            .iter()
            .filter_map(|stmt| match stmt {
                MirStmt::Assign(dst, rv) if *dst == *temp => Some(rv),
                _ => None,
            })
            .collect::<Vec<_>>();
        return matches!(temp_defs.as_slice(), [only] if matches_add(only));
    }
    false
}

fn resolve_loop_invariant_const_int(
    func: &MirFunction,
    dom: &DominatorTree,
    loop_info: &LoopInfo,
    preheader: BlockId,
    operand: &MirOperand,
    cond_stmt_idx: usize,
) -> Option<i64> {
    match operand {
        MirOperand::ConstInt(value) => Some(*value),
        MirOperand::Local(local) => {
            if local_defined_in_blocks(func, *local, &loop_info.body) {
                return None;
            }
            if func.blocks[loop_info.header as usize].stmts[cond_stmt_idx..]
                .iter()
                .any(|stmt| matches!(stmt, MirStmt::Assign(dst, _) if *dst == *local))
            {
                return None;
            }
            unique_assigned_const_int_in_block(func, preheader, *local)
                .or_else(|| unique_dominating_const_int(func, dom, loop_info, *local))
        }
        MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => None,
    }
}

fn typed_list_access_expected_arity(callee: &str) -> Option<usize> {
    match callee {
        "talqor_intrinsic_typed_list_load_i64" | "talqor_intrinsic_typed_list_load_f64" => Some(3),
        "talqor_intrinsic_typed_list_load_ptr"
        | "talqor_intrinsic_typed_list_store_i64"
        | "talqor_intrinsic_typed_list_store_f64" => Some(4),
        "talqor_intrinsic_typed_list_store_ptr" => Some(6),
        _ => None,
    }
}

struct LoopListLoadGuard {
    aliases: BTreeSet<LocalId>,
    index: LocalId,
    index_copies: BTreeMap<LocalId, (BlockId, usize)>,
    proven_nonnegative: bool,
    then_block: BlockId,
    update_block: Option<BlockId>,
    update_stmt_idx: Option<usize>,
    after_update_blocks: BTreeSet<BlockId>,
}

fn list_guard_for_loop(
    func: &MirFunction,
    cfg: &ControlFlowInfo,
    dom: &DominatorTree,
    loop_info: &LoopInfo,
    induction: &[super::analysis::InductionVariableInfo],
    escape: &EscapeAnalysis,
) -> Option<LoopListLoadGuard> {
    let header = &func.blocks[loop_info.header as usize];
    let MirTerminator::Branch {
        cond,
        then_block,
        else_block,
    } = header.terminator.as_ref()?
    else {
        return None;
    };
    if !loop_info.body.contains(then_block) || loop_info.body.contains(else_block) {
        return None;
    };
    let cond_local = local_operand(cond)?;
    let (cond_stmt_idx, MirRValue::BinaryOp(BinaryOp::Lt, left, right, TyKind::Bool)) =
        last_defining_rvalue_in_block(header, cond_local)?
    else {
        return None;
    };
    let index = local_operand(left)?;
    if header
        .stmts
        .iter()
        .any(|stmt| matches!(stmt, MirStmt::Assign(dst, _) if *dst == index))
    {
        return None;
    }
    let len_local = local_operand(right)?;
    if header.stmts[cond_stmt_idx..]
        .iter()
        .any(|stmt| matches!(stmt, MirStmt::Assign(dst, _) if *dst == len_local))
    {
        return None;
    }
    let (list, len_block, len_stmt_idx) = length_local_source(
        func,
        len_local,
        loop_info,
        cond_stmt_idx,
        &TyKind::untyped_list(),
    )?;
    let aliases = must_equal_list_aliases(func, dom, list, (len_block, len_stmt_idx), loop_info)?;
    let may_aliases = list_aliases(func, list);
    if !preheader_tail_preserves_list_length(
        func,
        len_block,
        len_stmt_idx,
        &aliases,
        &may_aliases,
        escape,
    ) {
        return None;
    }
    if !list_aliases_stable_in_loop(func, loop_info, &aliases, &may_aliases, escape) {
        return None;
    }

    let mut index_defs = Vec::new();
    for block_id in &loop_info.body {
        for (stmt_idx, stmt) in func.blocks[*block_id as usize].stmts.iter().enumerate() {
            let MirStmt::Assign(dst, _) = stmt;
            if *dst == index {
                index_defs.push((*block_id, stmt_idx));
            }
        }
    }

    let start_const = loop_info
        .preheader
        .and_then(|ph| unique_assigned_const_int_in_block(func, ph, index))
        .or_else(|| unique_dominating_const_int(func, dom, loop_info, index));
    if start_const.is_some_and(|start| start < 0) {
        return None;
    }

    let (update_block, update_stmt_idx, after_update_blocks, proven_nonnegative) =
        match index_defs.as_slice() {
            [] => (
                None,
                None,
                BTreeSet::new(),
                start_const.is_some_and(|start| start >= 0),
            ),
            [(upd_block, upd_idx)] => {
                if *upd_block == loop_info.header {
                    return None;
                }
                let matched_ind = induction
                    .iter()
                    .find(|info| info.loop_header == loop_info.header && info.local == index);
                if let Some(ind) = matched_ind {
                    if ind.update_op != InductionUpdateOp::Add || ind.step != MirOperand::ConstInt(1)
                    {
                        return None;
                    }
                }
                let after = blocks_reachable_after_update(cfg, loop_info, *upd_block);
                if after.contains(upd_block) {
                    return None;
                }
                let step_is_unit_add = matched_ind.is_some_and(|ind| {
                    ind.update_op == InductionUpdateOp::Add && ind.step == MirOperand::ConstInt(1)
                });
                let nonneg = start_const.is_some_and(|start| start >= 0) && step_is_unit_add;
                (Some(*upd_block), Some(*upd_idx), after, nonneg)
            }
            _ => return None,
        };

    let mut index_copies = BTreeMap::new();
    for local in &func.locals {
        if local.id == index || (local.id as usize) < func.sig.params.len() {
            continue;
        }
        let mut defs = Vec::new();
        for block in &func.blocks {
            for (s_idx, stmt) in block.stmts.iter().enumerate() {
                let MirStmt::Assign(dst, rvalue) = stmt;
                if *dst == local.id {
                    defs.push((block.id, s_idx, rvalue));
                }
            }
        }
        let [(def_b, def_s, MirRValue::Use(MirOperand::Local(src)))] = defs.as_slice() else {
            continue;
        };
        if *src != index
            || *def_b == loop_info.header
            || !loop_info.body.contains(def_b)
            || !dom.dominates(*then_block, *def_b)
            || after_update_blocks.contains(def_b)
            || (Some(*def_b) == update_block
                && update_stmt_idx.is_some_and(|upd_s| *def_s >= upd_s))
        {
            continue;
        }
        index_copies.insert(local.id, (*def_b, *def_s));
    }

    Some(LoopListLoadGuard {
        aliases,
        index,
        index_copies,
        proven_nonnegative,
        then_block: *then_block,
        update_block,
        update_stmt_idx,
        after_update_blocks,
    })
}

fn blocks_reachable_after_update(
    cfg: &ControlFlowInfo,
    loop_info: &LoopInfo,
    update_block: BlockId,
) -> BTreeSet<BlockId> {
    let mut visited = BTreeSet::new();
    let mut worklist = Vec::new();
    for &succ in cfg.successors(update_block) {
        if succ != loop_info.header && loop_info.body.contains(&succ) && visited.insert(succ) {
            worklist.push(succ);
        }
    }
    while let Some(block) = worklist.pop() {
        for &succ in cfg.successors(block) {
            if succ != loop_info.header && loop_info.body.contains(&succ) && visited.insert(succ) {
                worklist.push(succ);
            }
        }
    }
    visited
}

fn must_equal_list_aliases(
    func: &MirFunction,
    dom: &DominatorTree,
    root_list: LocalId,
    len_site: (BlockId, usize),
    loop_info: &LoopInfo,
) -> Option<BTreeSet<LocalId>> {
    let mut loop_blocks = loop_info.body.clone();
    loop_blocks.insert(loop_info.header);
    if local_defined_in_blocks(func, root_list, &loop_blocks) {
        return None;
    }

    let mut stmt_def_counts = BTreeMap::<LocalId, usize>::new();
    let mut single_defs = BTreeMap::<LocalId, (BlockId, usize, &MirRValue)>::new();
    for block in &func.blocks {
        for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
            let MirStmt::Assign(dst, rvalue) = stmt;
            let count = stmt_def_counts.entry(*dst).or_insert(0);
            *count += 1;
            if *count == 1 {
                single_defs.insert(*dst, (block.id, stmt_idx, rvalue));
            } else {
                single_defs.remove(dst);
            }
        }
    }

    let param_count = func.sig.params.len();
    let is_single_def_outside_loop = |local: LocalId| -> bool {
        let defs = stmt_def_counts.get(&local).copied().unwrap_or(0);
        if (local as usize) < param_count {
            defs == 0
        } else {
            defs == 1
                && single_defs.get(&local).is_some_and(|&(def_block, _, _)| {
                    !loop_blocks.contains(&def_block)
                        && dom.dominates(def_block, loop_info.header)
                })
        }
    };
    let def_dominates_site = |local: LocalId, site: (BlockId, usize)| -> bool {
        if (local as usize) < param_count {
            stmt_def_counts.get(&local).copied().unwrap_or(0) == 0
        } else {
            single_defs
                .get(&local)
                .is_some_and(|&(def_b, def_idx, _)| {
                    stmt_strictly_dominates(dom, (def_b, def_idx), site)
                })
        }
    };

    let mut must_aliases = BTreeSet::from([root_list]);
    if !is_single_def_outside_loop(root_list) || !def_dominates_site(root_list, len_site) {
        return Some(must_aliases);
    }

    loop {
        let before = must_aliases.len();
        for (&dst, &(dst_block, dst_idx, rvalue)) in &single_defs {
            if !is_single_def_outside_loop(dst) || !def_dominates_site(dst, len_site) {
                continue;
            }
            let MirRValue::Use(MirOperand::Local(src)) = rvalue else {
                continue;
            };
            if !is_single_def_outside_loop(*src)
                || !def_dominates_site(*src, (dst_block, dst_idx))
                || !def_dominates_site(*src, len_site)
            {
                continue;
            }
            if must_aliases.contains(src) || must_aliases.contains(&dst) {
                must_aliases.insert(dst);
                must_aliases.insert(*src);
            }
        }
        if must_aliases.len() == before {
            return Some(must_aliases);
        }
    }
}

fn compute_proven_fresh_local_list(
    func: &MirFunction,
    may_aliases: &BTreeSet<LocalId>,
    escape: &EscapeAnalysis,
) -> bool {
    may_aliases.iter().all(|alias| {
        (*alias as usize) >= func.sig.params.len() && escape.pointer_locals.contains(alias)
    }) && list_source_local_for_aliases(func, may_aliases).is_some()
        && !may_aliases
            .iter()
            .any(|alias| escapes_during_execution(escape, *alias))
}

fn stmt_preserves_list_guard(
    func: &MirFunction,
    stmt: &MirStmt,
    must_aliases: &BTreeSet<LocalId>,
    may_aliases: &BTreeSet<LocalId>,
    proven_fresh_local: bool,
    escape: &EscapeAnalysis,
) -> bool {
    let MirStmt::Assign(dst, rvalue) = stmt;
    if must_aliases.contains(dst) {
        return false;
    }
    if matches!(rvalue, MirRValue::Call { .. } | MirRValue::ClosureCall { .. }) {
        return false;
    }
    let uses_may_alias = may_aliases
        .iter()
        .any(|alias| rvalue_uses_local(rvalue, *alias));
    if uses_may_alias {
        if matches!(rvalue, MirRValue::Use(MirOperand::Local(_))) {
            return true;
        }
        let MirRValue::RuntimeCall {
            func: callee, args, ..
        } = rvalue
        else {
            return false;
        };
        if callee == "talqor_arc_retain"
            && args.len() == 2
            && args
                .get(1)
                .and_then(local_operand)
                .is_some_and(|local| may_aliases.contains(&local))
        {
            return true;
        }
        let first_is_alias = args
            .first()
            .and_then(local_operand)
            .is_some_and(|local| may_aliases.contains(&local));
        let tail_uses_alias = args
            .iter()
            .skip(1)
            .any(|arg| may_aliases.iter().any(|alias| operand_uses_local(arg, *alias)));
        return first_is_alias
            && !tail_uses_alias
            && matches!(
                callee.as_str(),
                "talqor_list_len"
                    | "talqor_intrinsic_list_len_known"
                    | "talqor_list_get_tag"
                    | "talqor_list_get_data"
                    | "talqor_list_get_data_f64"
                    | "talqor_intrinsic_list_get_data_fused_i64"
                    | "talqor_intrinsic_typed_list_load_i64"
                    | "talqor_intrinsic_typed_list_load_f64"
                    | "talqor_intrinsic_typed_list_load_ptr"
                    | "talqor_intrinsic_typed_list_store_i64"
                    | "talqor_intrinsic_typed_list_store_f64"
                    | "talqor_intrinsic_typed_list_store_ptr"
                    | "talqor_list_set"
                    | "talqor_list_set_f64"
                    | "talqor_list_slice"
                    | "talqor_list_clone_to_dynamic"
                    | "talqor_list_clone_to_typed"
                    | "talqor_iter_from_list"
                    | "talqor_arc_retain"
            );
    }

    if let MirRValue::RuntimeCall {
        func: callee, args, ..
    } = rvalue
    {
        let is_fresh_non_aliasing_push = matches!(
            callee.as_str(),
            "talqor_typed_list_push_i64"
                | "talqor_typed_list_push_f64"
                | "talqor_typed_list_push_ptr"
                | "talqor_list_push"
                | "talqor_list_push_f64"
                | "talqor_append"
                | "talqor_intrinsic_list_push_reserved"
        ) && args.first().and_then(local_operand).is_some_and(|target| {
            let target_aliases = list_aliases(func, target);
            target_aliases.is_disjoint(may_aliases)
                && compute_proven_fresh_local_list(func, &target_aliases, escape)
        });
        let non_mutating = matches!(
            classify_runtime_call(callee),
            RuntimeEffect::Pure | RuntimeEffect::ReadOnly | RuntimeEffect::AllocOnly
        ) || matches!(
            callee.as_str(),
            "talqor_arc_retain"
                | "talqor_arc_release"
                | "talqor_intrinsic_typed_list_store_i64"
                | "talqor_intrinsic_typed_list_store_f64"
                | "talqor_intrinsic_typed_list_store_ptr"
                | "talqor_intrinsic_mem_store_i64"
                | "talqor_intrinsic_mem_store_f64"
                | "talqor_intrinsic_obj_store_ptr"
                | "talqor_intrinsic_struct_unbox"
                | "talqor_list_set"
                | "talqor_list_set_f64"
                | "talqor_vec_set"
        ) || is_fresh_non_aliasing_push;
        if !non_mutating && !proven_fresh_local {
            return false;
        }
    }
    true
}

fn preheader_tail_preserves_list_length(
    func: &MirFunction,
    preheader: BlockId,
    len_stmt_idx: usize,
    must_aliases: &BTreeSet<LocalId>,
    may_aliases: &BTreeSet<LocalId>,
    escape: &EscapeAnalysis,
) -> bool {
    let proven_fresh_local = compute_proven_fresh_local_list(func, may_aliases, escape);
    func.blocks[preheader as usize].stmts[len_stmt_idx + 1..]
        .iter()
        .all(|stmt| {
            stmt_preserves_list_guard(
                func,
                stmt,
                must_aliases,
                may_aliases,
                proven_fresh_local,
                escape,
            )
        })
}

fn list_aliases_stable_in_loop(
    func: &MirFunction,
    loop_info: &LoopInfo,
    must_aliases: &BTreeSet<LocalId>,
    may_aliases: &BTreeSet<LocalId>,
    escape: &EscapeAnalysis,
) -> bool {
    let mut loop_blocks = loop_info.body.clone();
    loop_blocks.insert(loop_info.header);
    if must_aliases
        .iter()
        .any(|alias| local_defined_in_blocks(func, *alias, &loop_blocks))
    {
        return false;
    }
    let proven_fresh_local = compute_proven_fresh_local_list(func, may_aliases, escape);
    for block_id in &loop_blocks {
        for stmt in &func.blocks[*block_id as usize].stmts {
            if !stmt_preserves_list_guard(
                func,
                stmt,
                must_aliases,
                may_aliases,
                proven_fresh_local,
                escape,
            ) {
                return false;
            }
        }
    }
    true
}

fn list_source_local_for_aliases(
    func: &MirFunction,
    aliases: &BTreeSet<LocalId>,
) -> Option<(LocalId, BlockId)> {
    let mut found = None;
    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if !aliases.contains(dst) {
                continue;
            }
            match rvalue {
                MirRValue::Use(MirOperand::Local(src)) if aliases.contains(src) => {}
                MirRValue::RuntimeCall { func: callee, .. }
                    if matches!(
                        callee.as_str(),
                        "talqor_list_new"
                            | "talqor_list_with_capacity"
                            | "talqor_list_slice"
                            | "talqor_typed_list_with_capacity"
                            | "talqor_typed_list_fill_i64"
                            | "talqor_typed_list_fill_f64"
                            | "talqor_list_fill_dynamic"
                            | "talqor_list_clone_to_dynamic"
                            | "talqor_list_clone_to_typed"
                            | "talqor_list_cast_from_tagged"
                    ) =>
                {
                    if found.is_some() {
                        return None;
                    }
                    found = Some((*dst, block.id));
                }
                _ => return None,
            }
        }
    }
    found
}

fn length_local_source(
    func: &MirFunction,
    len_local: LocalId,
    loop_info: &LoopInfo,
    cond_stmt_idx: usize,
    ty: &TyKind,
) -> Option<(LocalId, BlockId, usize)> {
    let preheader = loop_info.preheader?;
    let mut current = len_local;
    let mut current_upper_block = loop_info.header;
    let mut current_upper_idx = cond_stmt_idx;
    let mut seen = BTreeSet::new();
    while seen.insert(current) {
        if (current as usize) < func.sig.params.len() {
            return None;
        }
        let mut defs = Vec::new();
        for block in &func.blocks {
            for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
                let MirStmt::Assign(dst, rvalue) = stmt;
                if *dst == current {
                    defs.push((block.id, stmt_idx, rvalue));
                }
            }
        }
        let [(block_id, def_stmt_idx, rvalue)] = defs.as_slice() else {
            return None;
        };
        let valid_block = if current_upper_block == loop_info.header {
            (*block_id == loop_info.header && *def_stmt_idx < current_upper_idx)
                || *block_id == preheader
        } else {
            *block_id == preheader && *def_stmt_idx < current_upper_idx
        };
        if !valid_block {
            return None;
        }
        match rvalue {
            MirRValue::Use(MirOperand::Local(src)) => {
                current = *src;
                current_upper_block = *block_id;
                current_upper_idx = *def_stmt_idx;
            }
            MirRValue::RuntimeCall {
                func: callee, args, ..
            } => {
                if *block_id != preheader {
                    return None;
                }
                if ty.is_list()
                    && !matches!(
                        callee.as_str(),
                        "talqor_list_len" | "talqor_intrinsic_list_len_known"
                    )
                {
                    return None;
                }
                let list_src = args.first().and_then(local_operand)?;
                return Some((list_src, *block_id, *def_stmt_idx));
            }
            _ => return None,
        }
    }
    None
}

fn local_defined_in_blocks(func: &MirFunction, local: LocalId, blocks: &BTreeSet<BlockId>) -> bool {
    blocks.iter().any(|block_id| {
        func.blocks[*block_id as usize]
            .stmts
            .iter()
            .any(|stmt| matches!(stmt, MirStmt::Assign(dst, _) if *dst == local))
    })
}

fn unique_dominating_const_int(
    func: &MirFunction,
    dom: &DominatorTree,
    loop_info: &LoopInfo,
    local: LocalId,
) -> Option<i64> {
    if (local as usize) < func.sig.params.len() {
        return None;
    }
    let mut defs = Vec::new();
    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if *dst == local {
                defs.push((block.id, rvalue));
            }
        }
    }
    let [(def_block, MirRValue::Use(MirOperand::ConstInt(value)))] = defs.as_slice() else {
        return None;
    };
    if loop_info.body.contains(def_block) || !dom.dominates(*def_block, loop_info.header) {
        return None;
    }
    Some(*value)
}

fn unique_assigned_const_int_in_block(
    func: &MirFunction,
    block: BlockId,
    local: LocalId,
) -> Option<i64> {
    let mut seen = BTreeSet::new();
    resolve_unique_const_in_block(func, block, local, None, &mut seen)
}

fn resolve_unique_const_in_block(
    func: &MirFunction,
    block: BlockId,
    local: LocalId,
    before_stmt_idx: Option<usize>,
    seen: &mut BTreeSet<LocalId>,
) -> Option<i64> {
    if !seen.insert(local) {
        return None;
    }
    let defs = func.blocks[block as usize]
        .stmts
        .iter()
        .enumerate()
        .filter_map(|(stmt_idx, stmt)| match stmt {
            MirStmt::Assign(dst, rvalue) if *dst == local => Some((stmt_idx, rvalue)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [(def_idx, only)] = defs.as_slice() else {
        return None;
    };
    if before_stmt_idx.is_some_and(|limit| *def_idx >= limit) {
        return None;
    }
    match only {
        MirRValue::Use(MirOperand::ConstInt(value)) => Some(*value),
        MirRValue::Use(MirOperand::Local(source)) => {
            resolve_unique_const_in_block(func, block, *source, Some(*def_idx), seen)
        }
        _ => None,
    }
}

fn last_defining_rvalue_in_block(
    block: &crate::mir::MirBlock,
    local: LocalId,
) -> Option<(usize, &MirRValue)> {
    block
        .stmts
        .iter()
        .enumerate()
        .rev()
        .find_map(|(idx, stmt)| match stmt {
            MirStmt::Assign(dst, rvalue) if *dst == local => Some((idx, rvalue)),
            _ => None,
        })
}

fn defining_rvalue_in_block(block: &crate::mir::MirBlock, local: LocalId) -> Option<&MirRValue> {
    last_defining_rvalue_in_block(block, local).map(|(_, rvalue)| rvalue)
}

fn local_operand(operand: &MirOperand) -> Option<LocalId> {
    match operand {
        MirOperand::Local(local) => Some(*local),
        MirOperand::ConstInt(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => None,
    }
}

fn stmt_uses_local(stmt: &MirStmt, needle: LocalId) -> bool {
    let MirStmt::Assign(_, rvalue) = stmt;
    rvalue_uses_local(rvalue, needle)
}

fn rvalue_uses_local(rvalue: &MirRValue, needle: LocalId) -> bool {
    match rvalue {
        MirRValue::Use(op)
        | MirRValue::PrintInt(op)
        | MirRValue::PrintFloat(op)
        | MirRValue::PrintBool(op)
        | MirRValue::PrintStr(op)
        | MirRValue::StrFromInt(op)
        | MirRValue::StrFromFloat(op) => operand_uses_local(op, needle),
        MirRValue::BinaryOp(_, left, right, _)
        | MirRValue::StrConcat(left, right)
        | MirRValue::PowInt(left, right)
        | MirRValue::PowFloat(left, right) => {
            operand_uses_local(left, needle) || operand_uses_local(right, needle)
        }
        MirRValue::UnaryOp(_, operand, _) => operand_uses_local(operand, needle),
        MirRValue::Call { args, .. } | MirRValue::RuntimeCall { args, .. } => {
            args.iter().any(|arg| operand_uses_local(arg, needle))
        }
        MirRValue::ClosureCall { closure, args, .. } => {
            operand_uses_local(closure, needle)
                || args.iter().any(|arg| operand_uses_local(arg, needle))
        }
        MirRValue::StringBuilderAppendLiteral { builder, .. } => {
            operand_uses_local(builder, needle)
        }
        MirRValue::FuncAddr(_) | MirRValue::StringLit(_) | MirRValue::ImmortalStringLit(_) => false,
    }
}

fn operand_uses_local(operand: &MirOperand, needle: LocalId) -> bool {
    matches!(operand, MirOperand::Local(local) if *local == needle)
}

fn stmt_assigns_index_update(stmt: &MirStmt, index: LocalId) -> bool {
    matches!(
        stmt,
        MirStmt::Assign(
            dst,
            MirRValue::BinaryOp(
                BinaryOp::Add,
                MirOperand::Local(left),
                MirOperand::ConstInt(1),
                TyKind::Int64,
            ),
        ) if *dst == index && *left == index
    )
}

fn substitute_stmt_local(stmt: &mut MirStmt, local: LocalId, replacement: &MirOperand) {
    let MirStmt::Assign(_, rvalue) = stmt;
    substitute_rvalue_local(rvalue, local, replacement);
}

fn substitute_rvalue_local(rvalue: &mut MirRValue, local: LocalId, replacement: &MirOperand) {
    match rvalue {
        MirRValue::Use(op)
        | MirRValue::PrintInt(op)
        | MirRValue::PrintFloat(op)
        | MirRValue::PrintBool(op)
        | MirRValue::PrintStr(op)
        | MirRValue::StrFromInt(op)
        | MirRValue::StrFromFloat(op)
        | MirRValue::UnaryOp(_, op, _) => {
            *op = substitute_operand(op.clone(), local, replacement);
        }
        MirRValue::BinaryOp(_, left, right, _)
        | MirRValue::StrConcat(left, right)
        | MirRValue::PowInt(left, right)
        | MirRValue::PowFloat(left, right) => {
            *left = substitute_operand(left.clone(), local, replacement);
            *right = substitute_operand(right.clone(), local, replacement);
        }
        MirRValue::Call { args, .. } | MirRValue::RuntimeCall { args, .. } => {
            for arg in args {
                *arg = substitute_operand(arg.clone(), local, replacement);
            }
        }
        MirRValue::ClosureCall { closure, args, .. } => {
            *closure = substitute_operand(closure.clone(), local, replacement);
            for arg in args {
                *arg = substitute_operand(arg.clone(), local, replacement);
            }
        }
        MirRValue::StringBuilderAppendLiteral { builder, .. } => {
            *builder = substitute_operand(builder.clone(), local, replacement);
        }
        MirRValue::FuncAddr(_) | MirRValue::StringLit(_) | MirRValue::ImmortalStringLit(_) => {}
    }
}

fn substitute_operand(operand: MirOperand, local: LocalId, replacement: &MirOperand) -> MirOperand {
    if matches!(operand, MirOperand::Local(operand_local) if operand_local == local) {
        replacement.clone()
    } else {
        operand
    }
}

fn add_local(func: &mut MirFunction, prefix: &str, ty: TyKind) -> LocalId {
    let id = func.locals.len() as LocalId;
    func.locals.push(crate::mir::MirLocal {
        id,
        name: format!("{}_{}", prefix, id),
        ty,
    });
    id
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::mir::{MirBlock, MirFuncSig, MirLocal};

    use super::*;

    fn list_range_push_module() -> MirModule {
        MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "list_push".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "xs".to_string(),
                        ty: TyKind::untyped_list(),
                    },
                    MirLocal {
                        id: 1,
                        name: "tmp_list".to_string(),
                        ty: TyKind::untyped_list(),
                    },
                    MirLocal {
                        id: 2,
                        name: "i_index".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "i_stop".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 4,
                        name: "i_step".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 5,
                        name: "cond".to_string(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 6,
                        name: "dummy".to_string(),
                        ty: TyKind::Void,
                    },
                    MirLocal {
                        id: 7,
                        name: "next".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(
                                1,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_with_capacity".to_string(),
                                    args: vec![MirOperand::ConstInt(0)],
                                    arg_types: vec![TyKind::Int64],
                                    ret_ty: TyKind::untyped_list(),
                                },
                            ),
                            MirStmt::Assign(0, MirRValue::Use(MirOperand::Local(1))),
                            MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(0))),
                            MirStmt::Assign(3, MirRValue::Use(MirOperand::ConstInt(8))),
                            MirStmt::Assign(4, MirRValue::Use(MirOperand::ConstInt(1))),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            5,
                            MirRValue::BinaryOp(
                                BinaryOp::Lt,
                                MirOperand::Local(2),
                                MirOperand::Local(3),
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
                                MirRValue::RuntimeCall {
                                    func: "talqor_append".to_string(),
                                    args: vec![
                                        MirOperand::Local(0),
                                        MirOperand::ConstInt(0),
                                        MirOperand::Local(2),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(
                                7,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(2),
                                    MirOperand::ConstInt(1),
                                    TyKind::Int64,
                                ),
                            ),
                            MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(7))),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 3,
                        stmts: vec![],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        }
    }

    #[test]
    fn rewrites_append_to_reserved_push_and_preallocates_trip_count() {
        let mut module = list_range_push_module();
        let pass = ListReservedPushPass;
        assert!(
            pass.run(&mut module, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        let func = &module.functions[0];
        assert!(matches!(
            &func.blocks[0].stmts[0],
            MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. })
                if args == &[MirOperand::ConstInt(8)]
        ));
        assert!(func.blocks[2].stmts.iter().any(|stmt| matches!(
            stmt,
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                if func == "talqor_intrinsic_list_push_reserved"
        )));
    }

    fn add_typed_i64_consumer(module: &mut MirModule) {
        let function = &mut module.functions[0];
        function.locals.push(MirLocal {
            id: 8,
            name: "known_len".to_string(),
            ty: TyKind::Int64,
        });
        function.locals.push(MirLocal {
            id: 9,
            name: "element".to_string(),
            ty: TyKind::Int64,
        });
        function.blocks[3].stmts = vec![
            MirStmt::Assign(
                8,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_list_len_known".to_string(),
                    args: vec![MirOperand::Local(0)],
                    arg_types: vec![TyKind::untyped_list()],
                    ret_ty: TyKind::Int64,
                },
            ),
            MirStmt::Assign(
                9,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_list_get_data_fused_i64".to_string(),
                    args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                    arg_types: vec![TyKind::untyped_list(), TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ),
        ];
    }

    #[test]
    fn specializes_proven_local_homogeneous_i64_buffer() {
        let mut module = list_range_push_module();
        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ListReservedPushPass.run(&mut module, &mut ctx).changed);
        add_typed_i64_consumer(&mut module);
        assert!(TypedI64BufferPass.run(&mut module, &mut ctx).changed);
        let calls = module.functions[0]
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match stmt {
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) => Some(func.as_str()),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert!(calls.contains(&"talqor_intrinsic_buffer_i64_new"));
        assert!(calls.contains(&"talqor_intrinsic_buffer_i64_push_unchecked"));
        assert!(calls.contains(&"talqor_intrinsic_buffer_i64_load_unchecked"));
        assert!(!calls.contains(&"talqor_intrinsic_list_push_reserved"));
        assert!(!calls.contains(&"talqor_intrinsic_list_get_data_fused_i64"));
    }

    #[test]
    fn specializes_f64_and_bool_buffers_with_typed_results() {
        for (tag, value, new_name, push_name, load_name, result_ty) in [
            (
                crate::runtime::TAG_FLOAT,
                MirOperand::ConstFloat(f64::NAN),
                "talqor_intrinsic_buffer_f64_new",
                "talqor_intrinsic_buffer_f64_push_unchecked",
                "talqor_intrinsic_buffer_f64_load_unchecked",
                TyKind::Float64,
            ),
            (
                crate::runtime::TAG_BOOL,
                MirOperand::ConstBool(true),
                "talqor_intrinsic_buffer_bool_new",
                "talqor_intrinsic_buffer_bool_push_unchecked",
                "talqor_intrinsic_buffer_bool_load_unchecked",
                TyKind::Bool,
            ),
        ] {
            let mut module = list_range_push_module();
            let mut ctx = PassContext::new(OptLevel::O2);
            assert!(ListReservedPushPass.run(&mut module, &mut ctx).changed);
            add_typed_i64_consumer(&mut module);
            let MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. }) =
                &mut module.functions[0].blocks[2].stmts[0]
            else {
                panic!("expected push")
            };
            args[1] = MirOperand::ConstInt(tag);
            args[2] = value;
            assert!(TypedI64BufferPass.run(&mut module, &mut ctx).changed);
            let function = &module.functions[0];
            let calls = function
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .filter_map(|stmt| match stmt {
                    MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) => Some(func.as_str()),
                    _ => None,
                })
                .collect::<Vec<_>>();
            assert!(calls.contains(&new_name));
            assert!(calls.contains(&push_name));
            assert!(calls.contains(&load_name));
            assert_eq!(function.locals[9].ty, result_ty);
        }
    }

    #[test]
    fn rejects_mixed_tag_or_escaping_list() {
        let mut mixed = list_range_push_module();
        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ListReservedPushPass.run(&mut mixed, &mut ctx).changed);
        add_typed_i64_consumer(&mut mixed);
        let MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. }) =
            &mut mixed.functions[0].blocks[2].stmts[0]
        else {
            panic!("expected push")
        };
        args[1] = MirOperand::ConstInt(crate::runtime::TAG_FLOAT);
        let second_tag_push = mixed.functions[0].blocks[2].stmts[0].clone();
        let MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. }) =
            &mut mixed.functions[0].blocks[2].stmts[0]
        else {
            unreachable!()
        };
        args[1] = MirOperand::ConstInt(crate::runtime::TAG_INT);
        let MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. }) =
            &mut mixed.functions[0].blocks[0].stmts[0]
        else {
            unreachable!()
        };
        args[0] = MirOperand::ConstInt(16);
        mixed.functions[0].blocks[2]
            .stmts
            .insert(1, second_tag_push);
        assert!(!TypedI64BufferPass.run(&mut mixed, &mut ctx).changed);

        let mut escaping = list_range_push_module();
        assert!(ListReservedPushPass.run(&mut escaping, &mut ctx).changed);
        add_typed_i64_consumer(&mut escaping);
        escaping.functions[0].locals.push(MirLocal {
            id: 10,
            name: "escape".to_string(),
            ty: TyKind::Int64,
        });
        escaping.functions[0].blocks[3].stmts.push(MirStmt::Assign(
            10,
            MirRValue::RuntimeCall {
                func: "unknown_observer".to_string(),
                args: vec![MirOperand::Local(0)],
                arg_types: vec![TyKind::untyped_list()],
                ret_ty: TyKind::Int64,
            },
        ));
        assert!(!TypedI64BufferPass.run(&mut escaping, &mut ctx).changed);

        let mut mutated = list_range_push_module();
        assert!(ListReservedPushPass.run(&mut mutated, &mut ctx).changed);
        add_typed_i64_consumer(&mut mutated);
        mutated.functions[0].locals.push(MirLocal {
            id: 10,
            name: "mutation".to_string(),
            ty: TyKind::Void,
        });
        mutated.functions[0].blocks[3].stmts.push(MirStmt::Assign(
            10,
            MirRValue::RuntimeCall {
                func: "talqor_list_set".to_string(),
                args: vec![
                    MirOperand::Local(0),
                    MirOperand::ConstInt(0),
                    MirOperand::ConstInt(crate::runtime::TAG_INT),
                    MirOperand::ConstInt(3),
                ],
                arg_types: vec![
                    TyKind::untyped_list(),
                    TyKind::Int64,
                    TyKind::Int64,
                    TyKind::Int64,
                ],
                ret_ty: TyKind::Void,
            },
        ));
        assert!(!TypedI64BufferPass.run(&mut mutated, &mut ctx).changed);

        let mut mutated_f64 = list_range_push_module();
        assert!(ListReservedPushPass.run(&mut mutated_f64, &mut ctx).changed);
        add_typed_i64_consumer(&mut mutated_f64);
        mutated_f64.functions[0].locals.push(MirLocal {
            id: 10,
            name: "mutation_f64".to_string(),
            ty: TyKind::Void,
        });
        mutated_f64.functions[0].blocks[3].stmts.push(MirStmt::Assign(
            10,
            MirRValue::RuntimeCall {
                func: "talqor_list_set_f64".to_string(),
                args: vec![
                    MirOperand::Local(0),
                    MirOperand::ConstInt(0),
                    MirOperand::ConstFloat(3.5),
                ],
                arg_types: vec![TyKind::untyped_list(), TyKind::Int64, TyKind::Float64],
                ret_ty: TyKind::Void,
            },
        ));
        assert!(!TypedI64BufferPass.run(&mut mutated_f64, &mut ctx).changed);
    }

    #[test]
    fn loop_exceeding_reservation_cap_reserves_million_and_rejects_unchecked_typed_buffer() {
        let mut module = list_range_push_module();
        // Set stop bound to 2_000_000 (> 1_000_000 reservation cap).
        module.functions[0].blocks[0].stmts[3] =
            MirStmt::Assign(3, MirRValue::Use(MirOperand::ConstInt(2_000_000)));
        let mut ctx = PassContext::new(OptLevel::O2);

        assert!(ListReservedPushPass.run(&mut module, &mut ctx).changed);
        assert!(matches!(
            &module.functions[0].blocks[0].stmts[0],
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                if func == "talqor_list_with_capacity" && args == &[MirOperand::ConstInt(1_000_000)]
        ));
        assert!(module.functions[0].blocks[2].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_intrinsic_list_push_reserved"
            )
        }));

        add_typed_i64_consumer(&mut module);
        assert!(!TypedI64BufferPass.run(&mut module, &mut ctx).changed);

        let calls = module.functions[0]
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match stmt {
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) => Some(func.as_str()),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert!(!calls.contains(&"talqor_intrinsic_buffer_i64_push_unchecked"));
        assert!(!calls.contains(&"talqor_intrinsic_buffer_i64_new"));
        crate::mir::opt::verify_module(&module).expect("MIR verify must succeed");
    }

    #[test]
    fn for_range_with_direct_call_and_append_passes_reserved_push_and_verifier() {
        let mut module = list_range_push_module();
        module.functions[0].blocks[0].stmts[3] =
            MirStmt::Assign(3, MirRValue::Use(MirOperand::ConstInt(10)));
        module.functions[0].locals.push(MirLocal {
            id: 8,
            name: "v".to_string(),
            ty: TyKind::Int64,
        });
        module.functions[0].blocks[2].stmts.insert(
            0,
            MirStmt::Assign(
                8,
                MirRValue::Call {
                    func: "helper".to_string(),
                    args: vec![MirOperand::Local(2)],
                    ret_ty: TyKind::Int64,
                },
            ),
        );
        if let MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. }) =
            &mut module.functions[0].blocks[2].stmts[1]
        {
            args[2] = MirOperand::Local(8);
        }

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(ListReservedPushPass.run(&mut module, &mut ctx).changed);
        crate::mir::opt::verify_module(&module)
            .expect("ListReservedPushPass output after Call must pass verify_module");

        let func = &module.functions[0];
        assert!(matches!(
            &func.blocks[0].stmts[0],
            MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. })
                if args == &[MirOperand::ConstInt(10)]
        ));
        assert!(func.blocks[2].stmts.iter().any(|stmt| {
            matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                    if func == "talqor_intrinsic_list_push_reserved"
            )
        }));
    }

    #[test]
    fn exact_trip_bound_handles_i64_extremes_without_overflow_or_panic() {
        assert_eq!(exact_strided_trip_count(0, 10, 1), Some(10));
        assert_eq!(exact_strided_trip_count(10, 0, -2), Some(5));
        assert_eq!(
            exact_strided_trip_count(0, i64::MIN, i128::from(i64::MIN)),
            Some(1)
        );
        // Wrapping induction step (`(i64::MAX - 1) + 2` wraps `i64`) is soundly rejected.
        assert_eq!(
            exact_strided_trip_count(i64::MAX - 1, i64::MAX, 2),
            None
        );
        // Huge non-fitting trip count (`2 * i64::MAX` trips > `i64::MAX`) returns `None`.
        assert_eq!(
            exact_strided_trip_count(i64::MIN, i64::MAX, 1),
            None
        );
    }

    #[test]
    fn rejects_typed_buffer_on_incompatible_retype_duplicate_ctor_or_outer_reentry() {
        let mut ctx = PassContext::new(OptLevel::O2);

        // 1) F64 buffer whose loaded `Int64` temp is consumed by `talqor_float_cast` (expects `Int64` bits)
        // must NOT retype local 9 to `Float64`.
        let mut f64_int_consumer = list_range_push_module();
        assert!(ListReservedPushPass.run(&mut f64_int_consumer, &mut ctx).changed);
        add_typed_i64_consumer(&mut f64_int_consumer);
        if let MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. }) =
            &mut f64_int_consumer.functions[0].blocks[2].stmts[0]
        {
            args[1] = MirOperand::ConstInt(crate::runtime::TAG_FLOAT);
            args[2] = MirOperand::ConstFloat(3.5);
        }
        f64_int_consumer.functions[0].locals.push(MirLocal {
            id: 10,
            name: "cast_out".to_string(),
            ty: TyKind::Float64,
        });
        f64_int_consumer.functions[0].blocks[3].stmts.push(MirStmt::Assign(
            10,
            MirRValue::RuntimeCall {
                func: "talqor_float_cast".to_string(),
                args: vec![
                    MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                    MirOperand::Local(9),
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Float64,
            },
        ));
        assert!(!TypedI64BufferPass.run(&mut f64_int_consumer, &mut ctx).changed);
        assert_eq!(f64_int_consumer.functions[0].locals[9].ty, TyKind::Int64);

        // 2) Duplicate `talqor_list_with_capacity` constructor on `source` with smaller capacity must be rejected.
        let mut duplicate_ctor = list_range_push_module();
        assert!(ListReservedPushPass.run(&mut duplicate_ctor, &mut ctx).changed);
        add_typed_i64_consumer(&mut duplicate_ctor);
        duplicate_ctor.functions[0].blocks[0].stmts.insert(
            1,
            MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_list_with_capacity".to_string(),
                    args: vec![MirOperand::ConstInt(1)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::untyped_list(),
                },
            ),
        );
        assert!(!TypedI64BufferPass.run(&mut duplicate_ctor, &mut ctx).changed);

        // 3) Outer cycle re-entering push loop preheader without passing through `source_block` must be rejected.
        let mut outer_reentry = list_range_push_module();
        assert!(ListReservedPushPass.run(&mut outer_reentry, &mut ctx).changed);
        add_typed_i64_consumer(&mut outer_reentry);
        // Split preheader from source_block: b0 (source_block) -> b4 (loop preheader) -> b1 (header),
        // and add a back-branch from b3 back to b4 (skipping b0!).
        let init_stmts = outer_reentry.functions[0].blocks[0].stmts.split_off(2);
        outer_reentry.functions[0].blocks[0].terminator = Some(MirTerminator::Goto(4));
        outer_reentry.functions[0].locals.push(MirLocal {
            id: 10,
            name: "again".to_string(),
            ty: TyKind::Bool,
        });
        outer_reentry.functions[0].blocks[3].stmts.push(MirStmt::Assign(
            10,
            MirRValue::Use(MirOperand::ConstBool(false)),
        ));
        outer_reentry.functions[0].blocks[3].terminator = Some(MirTerminator::Branch {
            cond: MirOperand::Local(10),
            then_block: 4,
            else_block: 5,
        });
        outer_reentry.functions[0].blocks.push(MirBlock {
            id: 4,
            stmts: init_stmts,
            terminator: Some(MirTerminator::Goto(1)),
        });
        outer_reentry.functions[0].blocks.push(MirBlock {
            id: 5,
            stmts: vec![],
            terminator: Some(MirTerminator::ReturnVoid),
        });
        assert!(!TypedI64BufferPass.run(&mut outer_reentry, &mut ctx).changed);
    }

    #[test]
    fn specializes_typed_list_loads_and_stores_to_unchecked_check_mode_zero_in_proven_loops() {
        let node_ty = TyKind::Class("Node".to_string());
        let list_int_ty = TyKind::list_of(TyKind::Int64);
        let list_f64_ty = TyKind::list_of(TyKind::Float64);
        let list_node_ty = TyKind::list_of(node_ty.clone());

        let make_guarded_loop = |start: i64, push_in_loop: bool| -> MirModule {
            let mut body_stmts = vec![
                // ForRange body copy `i = i_index`
                MirStmt::Assign(4, MirRValue::Use(MirOperand::Local(1))),
                MirStmt::Assign(
                    6,
                    MirRValue::RuntimeCall {
                        func: MirRuntimeIntrinsic::TypedListLoadI64
                            .runtime_name()
                            .to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::Local(4),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: MirRuntimeIntrinsic::TypedListLoadI64.arg_types(),
                        ret_ty: MirRuntimeIntrinsic::TypedListLoadI64.ret_ty(),
                    },
                ),
                MirStmt::Assign(
                    7,
                    MirRValue::RuntimeCall {
                        func: MirRuntimeIntrinsic::TypedListStoreI64
                            .runtime_name()
                            .to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::Local(4),
                            MirOperand::Local(6),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: MirRuntimeIntrinsic::TypedListStoreI64.arg_types(),
                        ret_ty: MirRuntimeIntrinsic::TypedListStoreI64.ret_ty(),
                    },
                ),
            ];
            if push_in_loop {
                body_stmts.push(MirStmt::Assign(
                    7,
                    MirRValue::RuntimeCall {
                        func: "talqor_typed_list_push_i64".to_string(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(5)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
            MirModule {
                externs: vec![],
                type_layouts: Default::default(),
                functions: vec![MirFunction {
                    name: "typed_for_range".to_string(),
                    sig: MirFuncSig {
                        params: vec![list_int_ty.clone()],
                        return_ty: TyKind::Void,
                    },
                    locals: vec![
                        MirLocal {
                            id: 0,
                            name: "xs".to_string(),
                            ty: list_int_ty.clone(),
                        },
                        MirLocal {
                            id: 1,
                            name: "i_index".to_string(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 2,
                            name: "len_tmp".to_string(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 3,
                            name: "i_stop".to_string(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 4,
                            name: "i".to_string(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 5,
                            name: "cond".to_string(),
                            ty: TyKind::Bool,
                        },
                        MirLocal {
                            id: 6,
                            name: "val".to_string(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 7,
                            name: "sink".to_string(),
                            ty: TyKind::Int64,
                        },
                        MirLocal {
                            id: 8,
                            name: "next_i".to_string(),
                            ty: TyKind::Int64,
                        },
                    ],
                    blocks: vec![
                        MirBlock {
                            id: 0,
                            stmts: vec![
                                MirStmt::Assign(
                                    2,
                                    MirRValue::RuntimeCall {
                                        func: MirRuntimeIntrinsic::ListLenKnown
                                            .runtime_name()
                                            .to_string(),
                                        args: vec![MirOperand::Local(0)],
                                        arg_types: MirRuntimeIntrinsic::ListLenKnown.arg_types(),
                                        ret_ty: MirRuntimeIntrinsic::ListLenKnown.ret_ty(),
                                    },
                                ),
                                MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(start))),
                                MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(2))),
                            ],
                            terminator: Some(MirTerminator::Goto(1)),
                        },
                        MirBlock {
                            id: 1,
                            stmts: vec![MirStmt::Assign(
                                5,
                                MirRValue::BinaryOp(
                                    BinaryOp::Lt,
                                    MirOperand::Local(1),
                                    MirOperand::Local(3),
                                    TyKind::Bool,
                                ),
                            )],
                            terminator: Some(MirTerminator::Branch {
                                cond: MirOperand::Local(5),
                                then_block: 2,
                                else_block: 4,
                            }),
                        },
                        MirBlock {
                            id: 2,
                            stmts: body_stmts,
                            terminator: Some(MirTerminator::Goto(3)),
                        },
                        MirBlock {
                            id: 3,
                            stmts: vec![
                                MirStmt::Assign(
                                    8,
                                    MirRValue::BinaryOp(
                                        BinaryOp::Add,
                                        MirOperand::Local(1),
                                        MirOperand::ConstInt(1),
                                        TyKind::Int64,
                                    ),
                                ),
                                MirStmt::Assign(1, MirRValue::Use(MirOperand::Local(8))),
                            ],
                            terminator: Some(MirTerminator::Goto(1)),
                        },
                        MirBlock {
                            id: 4,
                            stmts: vec![],
                            terminator: Some(MirTerminator::ReturnVoid),
                        },
                    ],
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals: HashSet::new(),
                }],
            }
        };

        let mut ok_i64 = make_guarded_loop(0, false);
        assert!(
            ListFusedElementLoadPass
                .run(&mut ok_i64, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        crate::mir::opt::verify_module(&ok_i64).expect("specialized i64 loop MIR must verify");
        for stmt in &ok_i64.functions[0].blocks[2].stmts[1..=2] {
            let MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. }) = stmt else {
                panic!("expected typed list intrinsic");
            };
            assert_eq!(args.last(), Some(&MirOperand::ConstInt(0)));
        }

        // Also verify `TypedListLoadF64`, `TypedListStoreF64`, `TypedListLoadPtr`, and `TypedListStorePtr`.
        let mut ok_f64_ptr = make_guarded_loop(0, false);
        ok_f64_ptr.functions[0].sig.params = vec![list_f64_ty.clone(), list_node_ty.clone()];
        ok_f64_ptr.functions[0].locals[0].ty = list_f64_ty;
        ok_f64_ptr.functions[0].locals.push(MirLocal {
            id: 9,
            name: "fval".to_string(),
            ty: TyKind::Float64,
        });
        ok_f64_ptr.functions[0].blocks[2].stmts = vec![
            MirStmt::Assign(
                9,
                MirRValue::RuntimeCall {
                    func: MirRuntimeIntrinsic::TypedListLoadF64
                        .runtime_name()
                        .to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::Local(1),
                        MirOperand::ConstInt(1),
                    ],
                    arg_types: MirRuntimeIntrinsic::TypedListLoadF64.arg_types(),
                    ret_ty: MirRuntimeIntrinsic::TypedListLoadF64.ret_ty(),
                },
            ),
            MirStmt::Assign(
                7,
                MirRValue::RuntimeCall {
                    func: MirRuntimeIntrinsic::TypedListStoreF64
                        .runtime_name()
                        .to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::Local(1),
                        MirOperand::Local(9),
                        MirOperand::ConstInt(1),
                    ],
                    arg_types: MirRuntimeIntrinsic::TypedListStoreF64.arg_types(),
                    ret_ty: MirRuntimeIntrinsic::TypedListStoreF64.ret_ty(),
                },
            ),
            MirStmt::Assign(
                6,
                MirRValue::RuntimeCall {
                    func: MirRuntimeIntrinsic::TypedListLoadPtr
                        .runtime_name()
                        .to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::Local(1),
                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                        MirOperand::ConstInt(1),
                    ],
                    arg_types: MirRuntimeIntrinsic::TypedListLoadPtr.arg_types(),
                    ret_ty: MirRuntimeIntrinsic::TypedListLoadPtr.ret_ty(),
                },
            ),
            MirStmt::Assign(
                7,
                MirRValue::RuntimeCall {
                    func: MirRuntimeIntrinsic::TypedListStorePtr
                        .runtime_name()
                        .to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::Local(1),
                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                        MirOperand::Local(6),
                        MirOperand::ConstInt(0),
                        MirOperand::ConstInt(1),
                    ],
                    arg_types: MirRuntimeIntrinsic::TypedListStorePtr.arg_types(),
                    ret_ty: MirRuntimeIntrinsic::TypedListStorePtr.ret_ty(),
                },
            ),
        ];
        ok_f64_ptr.functions[0].sig.params = vec![list_node_ty];
        assert!(
            ListFusedElementLoadPass
                .run(&mut ok_f64_ptr, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        crate::mir::opt::verify_module(&ok_f64_ptr)
            .expect("specialized f64/ptr loop MIR must verify");
        for stmt in &ok_f64_ptr.functions[0].blocks[2].stmts {
            let MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. }) = stmt else {
                panic!("expected typed list intrinsic");
            };
            assert_eq!(args.last(), Some(&MirOperand::ConstInt(0)));
        }

        // Negative start (`-1`) or mutating push on `xs` in loop must NOT drop bounds check (`check_mode = 1` stays).
        let mut neg_start = make_guarded_loop(-1, false);
        assert!(
            !ListFusedElementLoadPass
                .run(&mut neg_start, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        let mut mutated_in_loop = make_guarded_loop(0, true);
        assert!(
            !ListFusedElementLoadPass
                .run(&mut mutated_in_loop, &mut PassContext::new(OptLevel::O2))
                .changed
        );
    }

    #[test]
    fn p0_bce_1_rejects_multi_assigned_branch_alias_while_specializing_must_equal_list() {
        let list_int_ty = TyKind::list_of(TyKind::Int64);

        // `chosen = big; if flag { chosen = small }; for i in 0..len(big) { chosen[i] = 0x41414141 }`
        // MUST keep `check_mode != 0` on `chosen[i]`.
        let mut branch_alias = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "p0_bce_1_branch_alias".to_string(),
                sig: MirFuncSig {
                    params: vec![list_int_ty.clone(), list_int_ty.clone(), TyKind::Bool],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "big".to_string(),
                        ty: list_int_ty.clone(),
                    },
                    MirLocal {
                        id: 1,
                        name: "small".to_string(),
                        ty: list_int_ty.clone(),
                    },
                    MirLocal {
                        id: 2,
                        name: "flag".to_string(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 3,
                        name: "chosen".to_string(),
                        ty: list_int_ty.clone(),
                    },
                    MirLocal {
                        id: 4,
                        name: "i_index".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 5,
                        name: "len_tmp".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 6,
                        name: "i_stop".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 7,
                        name: "i".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 8,
                        name: "cond".to_string(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 9,
                        name: "sink".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 10,
                        name: "next_i".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(0)))],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(2),
                            then_block: 1,
                            else_block: 2,
                        }),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(1)))],
                        terminator: Some(MirTerminator::Goto(2)),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![
                            MirStmt::Assign(
                                5,
                                MirRValue::RuntimeCall {
                                    func: MirRuntimeIntrinsic::ListLenKnown
                                        .runtime_name()
                                        .to_string(),
                                    args: vec![MirOperand::Local(0)],
                                    arg_types: MirRuntimeIntrinsic::ListLenKnown.arg_types(),
                                    ret_ty: MirRuntimeIntrinsic::ListLenKnown.ret_ty(),
                                },
                            ),
                            MirStmt::Assign(4, MirRValue::Use(MirOperand::ConstInt(0))),
                            MirStmt::Assign(6, MirRValue::Use(MirOperand::Local(5))),
                        ],
                        terminator: Some(MirTerminator::Goto(3)),
                    },
                    MirBlock {
                        id: 3,
                        stmts: vec![MirStmt::Assign(
                            8,
                            MirRValue::BinaryOp(
                                BinaryOp::Lt,
                                MirOperand::Local(4),
                                MirOperand::Local(6),
                                TyKind::Bool,
                            ),
                        )],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(8),
                            then_block: 4,
                            else_block: 6,
                        }),
                    },
                    MirBlock {
                        id: 4,
                        stmts: vec![
                            MirStmt::Assign(7, MirRValue::Use(MirOperand::Local(4))),
                            MirStmt::Assign(
                                9,
                                MirRValue::RuntimeCall {
                                    func: MirRuntimeIntrinsic::TypedListStoreI64
                                        .runtime_name()
                                        .to_string(),
                                    args: vec![
                                        MirOperand::Local(3),
                                        MirOperand::Local(7),
                                        MirOperand::ConstInt(0x41414141),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: MirRuntimeIntrinsic::TypedListStoreI64.arg_types(),
                                    ret_ty: MirRuntimeIntrinsic::TypedListStoreI64.ret_ty(),
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::Goto(5)),
                    },
                    MirBlock {
                        id: 5,
                        stmts: vec![
                            MirStmt::Assign(
                                10,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(4),
                                    MirOperand::ConstInt(1),
                                    TyKind::Int64,
                                ),
                            ),
                            MirStmt::Assign(4, MirRValue::Use(MirOperand::Local(10))),
                        ],
                        terminator: Some(MirTerminator::Goto(3)),
                    },
                    MirBlock {
                        id: 6,
                        stmts: vec![],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        };

        crate::mir::opt::verify_module(&branch_alias).expect("input MIR must verify");
        assert!(
            !ListFusedElementLoadPass
                .run(&mut branch_alias, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        crate::mir::opt::verify_module(&branch_alias).expect("post-pass MIR must verify");
        let MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. }) =
            &branch_alias.functions[0].blocks[4].stmts[1]
        else {
            panic!("expected TypedListStoreI64 on chosen[i]");
        };
        assert_ne!(args.last(), Some(&MirOperand::ConstInt(0)));

        // Meanwhile, canonical `for i in 0..len(xs) { xs[i] = xs[i] + 1 }` MUST still specialize to `check_mode == 0`.
        let mut update_in_place = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "in_place_increment".to_string(),
                sig: MirFuncSig {
                    params: vec![list_int_ty.clone()],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "xs".to_string(),
                        ty: list_int_ty,
                    },
                    MirLocal {
                        id: 1,
                        name: "i_index".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 2,
                        name: "len_tmp".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "i_stop".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 4,
                        name: "i".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 5,
                        name: "cond".to_string(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 6,
                        name: "val".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 7,
                        name: "inc".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 8,
                        name: "sink".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 9,
                        name: "next_i".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(
                                2,
                                MirRValue::RuntimeCall {
                                    func: MirRuntimeIntrinsic::ListLenKnown
                                        .runtime_name()
                                        .to_string(),
                                    args: vec![MirOperand::Local(0)],
                                    arg_types: MirRuntimeIntrinsic::ListLenKnown.arg_types(),
                                    ret_ty: MirRuntimeIntrinsic::ListLenKnown.ret_ty(),
                                },
                            ),
                            MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(0))),
                            MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(2))),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            5,
                            MirRValue::BinaryOp(
                                BinaryOp::Lt,
                                MirOperand::Local(1),
                                MirOperand::Local(3),
                                TyKind::Bool,
                            ),
                        )],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(5),
                            then_block: 2,
                            else_block: 4,
                        }),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![
                            MirStmt::Assign(4, MirRValue::Use(MirOperand::Local(1))),
                            MirStmt::Assign(
                                6,
                                MirRValue::RuntimeCall {
                                    func: MirRuntimeIntrinsic::TypedListLoadI64
                                        .runtime_name()
                                        .to_string(),
                                    args: vec![
                                        MirOperand::Local(0),
                                        MirOperand::Local(4),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: MirRuntimeIntrinsic::TypedListLoadI64.arg_types(),
                                    ret_ty: MirRuntimeIntrinsic::TypedListLoadI64.ret_ty(),
                                },
                            ),
                            MirStmt::Assign(
                                7,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(6),
                                    MirOperand::ConstInt(1),
                                    TyKind::Int64,
                                ),
                            ),
                            MirStmt::Assign(
                                8,
                                MirRValue::RuntimeCall {
                                    func: MirRuntimeIntrinsic::TypedListStoreI64
                                        .runtime_name()
                                        .to_string(),
                                    args: vec![
                                        MirOperand::Local(0),
                                        MirOperand::Local(4),
                                        MirOperand::Local(7),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: MirRuntimeIntrinsic::TypedListStoreI64.arg_types(),
                                    ret_ty: MirRuntimeIntrinsic::TypedListStoreI64.ret_ty(),
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::Goto(3)),
                    },
                    MirBlock {
                        id: 3,
                        stmts: vec![
                            MirStmt::Assign(
                                9,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(1),
                                    MirOperand::ConstInt(1),
                                    TyKind::Int64,
                                ),
                            ),
                            MirStmt::Assign(1, MirRValue::Use(MirOperand::Local(9))),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 4,
                        stmts: vec![],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        };

        assert!(
            ListFusedElementLoadPass
                .run(&mut update_in_place, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        crate::mir::opt::verify_module(&update_in_place)
            .expect("specialized in-place increment MIR must verify");
        for idx in [1usize, 3usize] {
            let MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. }) =
                &update_in_place.functions[0].blocks[2].stmts[idx]
            else {
                panic!("expected typed list load/store");
            };
            assert_eq!(args.last(), Some(&MirOperand::ConstInt(0)));
        }
    }

    #[test]
    fn p0_bce_2_rejects_stale_preheader_length_snapshot_and_in_loop_user_calls() {
        let list_int_ty = TyKind::list_of(TyKind::Int64);

        // `let xs = ...; let n = len(xs); xs = []; for i in 0..n { acc += xs[i] }`
        // MUST keep `check_mode != 0` on `xs[i]`.
        let mut stale_preheader = MirModule {
            externs: vec![],
            type_layouts: Default::default(),
            functions: vec![MirFunction {
                name: "p0_bce_2_stale_preheader".to_string(),
                sig: MirFuncSig {
                    params: vec![],
                    return_ty: TyKind::Int64,
                },
                locals: vec![
                    MirLocal {
                        id: 0,
                        name: "xs".to_string(),
                        ty: list_int_ty.clone(),
                    },
                    MirLocal {
                        id: 1,
                        name: "i_index".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 2,
                        name: "n".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 3,
                        name: "i_stop".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 4,
                        name: "i".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 5,
                        name: "cond".to_string(),
                        ty: TyKind::Bool,
                    },
                    MirLocal {
                        id: 6,
                        name: "val".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 7,
                        name: "acc".to_string(),
                        ty: TyKind::Int64,
                    },
                    MirLocal {
                        id: 8,
                        name: "next_i".to_string(),
                        ty: TyKind::Int64,
                    },
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(
                                0,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_with_capacity".to_string(),
                                    args: vec![MirOperand::ConstInt(4)],
                                    arg_types: vec![TyKind::Int64],
                                    ret_ty: list_int_ty.clone(),
                                },
                            ),
                            MirStmt::Assign(
                                2,
                                MirRValue::RuntimeCall {
                                    func: MirRuntimeIntrinsic::ListLenKnown
                                        .runtime_name()
                                        .to_string(),
                                    args: vec![MirOperand::Local(0)],
                                    arg_types: MirRuntimeIntrinsic::ListLenKnown.arg_types(),
                                    ret_ty: MirRuntimeIntrinsic::ListLenKnown.ret_ty(),
                                },
                            ),
                            MirStmt::Assign(
                                0,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_new".to_string(),
                                    args: vec![],
                                    arg_types: vec![],
                                    ret_ty: list_int_ty.clone(),
                                },
                            ),
                            MirStmt::Assign(7, MirRValue::Use(MirOperand::ConstInt(0))),
                            MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(0))),
                            MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(2))),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign(
                            5,
                            MirRValue::BinaryOp(
                                BinaryOp::Lt,
                                MirOperand::Local(1),
                                MirOperand::Local(3),
                                TyKind::Bool,
                            ),
                        )],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(5),
                            then_block: 2,
                            else_block: 4,
                        }),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![
                            MirStmt::Assign(4, MirRValue::Use(MirOperand::Local(1))),
                            MirStmt::Assign(
                                6,
                                MirRValue::RuntimeCall {
                                    func: MirRuntimeIntrinsic::TypedListLoadI64
                                        .runtime_name()
                                        .to_string(),
                                    args: vec![
                                        MirOperand::Local(0),
                                        MirOperand::Local(4),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: MirRuntimeIntrinsic::TypedListLoadI64.arg_types(),
                                    ret_ty: MirRuntimeIntrinsic::TypedListLoadI64.ret_ty(),
                                },
                            ),
                            MirStmt::Assign(
                                7,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(7),
                                    MirOperand::Local(6),
                                    TyKind::Int64,
                                ),
                            ),
                        ],
                        terminator: Some(MirTerminator::Goto(3)),
                    },
                    MirBlock {
                        id: 3,
                        stmts: vec![
                            MirStmt::Assign(
                                8,
                                MirRValue::BinaryOp(
                                    BinaryOp::Add,
                                    MirOperand::Local(1),
                                    MirOperand::ConstInt(1),
                                    TyKind::Int64,
                                ),
                            ),
                            MirStmt::Assign(1, MirRValue::Use(MirOperand::Local(8))),
                        ],
                        terminator: Some(MirTerminator::Goto(1)),
                    },
                    MirBlock {
                        id: 4,
                        stmts: vec![],
                        terminator: Some(MirTerminator::Return(MirOperand::Local(7))),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::new(),
            }],
        };

        crate::mir::opt::verify_module(&stale_preheader).expect("input MIR must verify");
        assert!(
            !ListFusedElementLoadPass
                .run(&mut stale_preheader, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        let MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. }) =
            &stale_preheader.functions[0].blocks[2].stmts[1]
        else {
            panic!("expected TypedListLoadI64");
        };
        assert_ne!(args.last(), Some(&MirOperand::ConstInt(0)));

        // Also verify a user `MirRValue::Call` inside `for i in 0..len(xs)` prevents `check_mode = 0`.
        let mut call_in_loop = stale_preheader;
        call_in_loop.functions[0].blocks[0].stmts.remove(2);
        call_in_loop.functions[0].locals.push(MirLocal {
            id: 9,
            name: "call_sink".to_string(),
            ty: TyKind::Void,
        });
        call_in_loop.functions[0].blocks[2].stmts.insert(
            0,
            MirStmt::Assign(
                9,
                MirRValue::Call {
                    func: "maybe_clear".to_string(),
                    args: vec![],
                    ret_ty: TyKind::Void,
                },
            ),
        );
        crate::mir::opt::verify_module(&call_in_loop).expect("call-in-loop MIR must verify");
        assert!(
            !ListFusedElementLoadPass
                .run(&mut call_in_loop, &mut PassContext::new(OptLevel::O2))
                .changed
        );
        let MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. }) =
            &call_in_loop.functions[0].blocks[2].stmts[2]
        else {
            panic!("expected TypedListLoadI64");
        };
        assert_ne!(args.last(), Some(&MirOperand::ConstInt(0)));
    }
}
