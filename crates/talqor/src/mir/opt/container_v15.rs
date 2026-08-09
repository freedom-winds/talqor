use std::collections::BTreeSet;

use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::{
    BlockId, LocalId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator,
};

use super::analysis::{
    analyze_control_flow, analyze_induction_variables, analyze_loops, DominatorTree,
    InductionUpdateOp, LoopInfo,
};
use super::intrinsic::MirRuntimeIntrinsic;
use super::pass::{MirPass, OptLevel, PassContext, PassResult};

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
            block.stmts.iter().filter_map(move |stmt| match stmt {
                MirStmt::Assign(dst, MirRValue::RuntimeCall { func, args, .. })
                    if func == "talqor_list_with_capacity"
                        && matches!(args.as_slice(), [MirOperand::ConstInt(cap)] if *cap > 0) =>
                {
                    Some((*dst, block.id))
                }
                _ => None,
            })
        })
        .collect::<Vec<_>>();

    let mut accepted = Vec::new();
    for (source, source_block) in sources {
        let aliases = list_aliases(func, source);
        let Some(capacity) = list_capacity(func, source) else {
            continue;
        };
        if let Some(proof) = prove_typed_buffer_candidate(
            func,
            source,
            source_block,
            capacity,
            aliases,
            &loops,
            &induction,
        ) {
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
                            arg_types: intrinsic.arg_types().to_vec(),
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
                    *arg_types = intrinsic.arg_types().to_vec();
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
                    *arg_types = intrinsic.arg_types().to_vec();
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
                    *arg_types = intrinsic.arg_types().to_vec();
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
                    *arg_types = intrinsic.arg_types().to_vec();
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
    source: LocalId,
    source_block: BlockId,
    capacity: i64,
    aliases: BTreeSet<LocalId>,
    loops: &[LoopInfo],
    induction: &[super::analysis::InductionVariableInfo],
) -> Option<TypedI64Proof> {
    let mut pushes = 0i64;
    let mut saw_load = false;
    let mut kind = None;
    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if aliases.contains(dst) {
                let valid_definition = (*dst == source
                    && block.id == source_block
                    && matches!(rvalue, MirRValue::RuntimeCall { func, .. } if func == "talqor_list_with_capacity"))
                    || matches!(rvalue, MirRValue::Use(MirOperand::Local(local)) if aliases.contains(local));
                if !valid_definition {
                    return None;
                }
            }
            if !aliases
                .iter()
                .any(|local| rvalue_uses_local(rvalue, *local))
            {
                continue;
            }
            match rvalue {
                MirRValue::Use(MirOperand::Local(local))
                    if aliases.contains(local) && aliases.contains(dst) => {}
                MirRValue::RuntimeCall {
                    func: callee, args, ..
                } if args
                    .first()
                    .and_then(local_operand)
                    .is_some_and(|l| aliases.contains(&l)) =>
                {
                    match callee.as_str() {
                        "talqor_intrinsic_list_push_reserved" => {
                            let MirOperand::ConstInt(tag) = args.get(1)? else {
                                return None;
                            };
                            let pushed_kind = TypedBufferKind::from_tag(*tag)?;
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
                            pushes = pushes.checked_add(estimate_loop_trip_count(
                                func,
                                containing[0],
                                induction,
                            )?)?;
                        }
                        "talqor_intrinsic_list_get_data_fused_i64" => saw_load = true,
                        "talqor_intrinsic_list_len_known" => {}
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
    if pushes == 0 || pushes > capacity || !saw_load {
        return None;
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
    let hoist_preheader = loops
        .iter()
        .filter(|info| {
            info.body.contains(&source_block)
                && used_blocks.iter().all(|block| info.body.contains(block))
                && info.preheader.is_some()
        })
        .max_by_key(|info| info.body.len())
        .and_then(|info| info.preheader);
    Some(TypedI64Proof {
        source,
        source_block,
        aliases,
        hoist_preheader,
        kind: kind?,
    })
}

fn list_aliases(func: &MirFunction, source: LocalId) -> BTreeSet<LocalId> {
    let mut aliases = BTreeSet::from([source]);
    loop {
        let before = aliases.len();
        for block in &func.blocks {
            for stmt in &block.stmts {
                if let MirStmt::Assign(dst, MirRValue::Use(MirOperand::Local(src))) = stmt {
                    if aliases.contains(src) {
                        aliases.insert(*dst);
                    }
                }
            }
        }
        if aliases.len() == before {
            return aliases;
        }
    }
}

fn list_capacity(func: &MirFunction, source: LocalId) -> Option<i64> {
    func.blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .find_map(|stmt| match stmt {
            MirStmt::Assign(dst, MirRValue::RuntimeCall { func, args, .. })
                if *dst == source && func == "talqor_list_with_capacity" =>
            {
                args.first().and_then(const_int_operand)
            }
            _ => None,
        })
}

#[derive(Debug, Default)]
pub struct BorrowedSliceLoopPass;

impl MirPass for BorrowedSliceLoopPass {
    fn name(&self) -> &'static str {
        "borrowed-slice-loop-v15"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if ctx.opt_level != OptLevel::O2 || !ctx.enable_bounds {
            return PassResult::unchanged();
        }

        let mut changed = false;
        for func in &mut module.functions {
            changed |= insert_borrowed_slice_markers(func);
        }

        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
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
    let mut changed = false;

    for loop_info in &loops {
        let trip_count = estimate_loop_trip_count(func, loop_info, &induction);
        let mut lists = BTreeSet::new();
        for block_id in &loop_info.body {
            for stmt in &func.blocks[*block_id as usize].stmts {
                if let Some(list) = append_target(stmt) {
                    lists.insert(list);
                }
            }
        }

        if lists.is_empty() {
            continue;
        }

        let mut reserved_lists = BTreeSet::new();
        for list in lists {
            if let Some(trips) = trip_count {
                if reserve_list_capacity_for_local(func, loop_info, list, trips) {
                    reserved_lists.insert(list);
                }
            }
        }

        for block_id in &loop_info.body {
            for stmt in &mut func.blocks[*block_id as usize].stmts {
                if rewrite_append_stmt(stmt, &reserved_lists) {
                    changed = true;
                }
            }
        }
    }

    changed
}

fn rewrite_list_data_loads(func: &mut MirFunction) -> bool {
    let cfg = analyze_control_flow(func);
    let dom = DominatorTree::compute(func, &cfg);
    let loops = analyze_loops(func, &cfg, &dom);
    let mut changed = false;

    for loop_info in &loops {
        let guards = list_guards_for_loop(func, loop_info);
        if guards.is_empty() {
            continue;
        }
        for block_id in &loop_info.body {
            for stmt in &mut func.blocks[*block_id as usize].stmts {
                let MirStmt::Assign(
                    _,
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
                if callee != "talqor_list_get_data" {
                    continue;
                }
                let Some(list) = args.first().and_then(local_operand) else {
                    continue;
                };
                let Some(index) = args.get(1).and_then(local_operand) else {
                    continue;
                };
                if !guards.contains(&(list, index)) {
                    continue;
                }
                let intrinsic = MirRuntimeIntrinsic::ListGetDataFusedI64;
                *callee = intrinsic.runtime_name().to_string();
                *arg_types = intrinsic.arg_types().to_vec();
                *ret_ty = intrinsic.ret_ty();
                changed = true;
            }
        }
    }

    changed
}

fn insert_borrowed_slice_markers(func: &mut MirFunction) -> bool {
    let cfg = analyze_control_flow(func);
    let dom = DominatorTree::compute(func, &cfg);
    let loops = analyze_loops(func, &cfg, &dom);
    let mut changed = false;

    for loop_info in &loops {
        let Some(preheader) = loop_info.preheader else {
            continue;
        };
        let mut vector_borrows = BTreeSet::new();
        let mut list_borrows = BTreeSet::new();

        for block_id in &loop_info.body {
            for stmt in &func.blocks[*block_id as usize].stmts {
                let MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. }) = stmt else {
                    continue;
                };
                match func.as_str() {
                    "talqor_intrinsic_vector_get_unchecked_guarded"
                    | "talqor_intrinsic_vector_load_unchecked" => {
                        if let Some(vector) = args.first().and_then(local_operand) {
                            vector_borrows.insert(vector);
                        }
                    }
                    "talqor_intrinsic_list_get_data_fused_i64" => {
                        if let Some(list) = args.first().and_then(local_operand) {
                            list_borrows.insert(list);
                        }
                    }
                    _ => {}
                }
            }
        }

        for vector in vector_borrows {
            if local_defined_in_blocks(func, vector, &loop_info.body) {
                continue;
            }
            changed |= insert_marker_if_missing(
                func,
                preheader,
                vector,
                MirRuntimeIntrinsic::VectorBorrowedSliceHit,
            );
        }
        for list in list_borrows {
            if local_defined_in_blocks(func, list, &loop_info.body) {
                continue;
            }
            changed |= insert_marker_if_missing(
                func,
                preheader,
                list,
                MirRuntimeIntrinsic::ListBorrowedSliceHit,
            );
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

fn rewrite_append_stmt(stmt: &mut MirStmt, reserved_lists: &BTreeSet<LocalId>) -> bool {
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
    let Some(list) = args.first().and_then(local_operand) else {
        return false;
    };
    if !reserved_lists.contains(&list) {
        return false;
    }
    if matches!(func.as_str(), "talqor_append" | "talqor_list_push") {
        let intrinsic = MirRuntimeIntrinsic::ListPushReserved;
        *func = intrinsic.runtime_name().to_string();
        *arg_types = intrinsic.arg_types().to_vec();
        *ret_ty = intrinsic.ret_ty();
        true
    } else {
        false
    }
}

fn reserve_list_capacity_for_local(
    func: &mut MirFunction,
    loop_info: &LoopInfo,
    list: LocalId,
    capacity: i64,
) -> bool {
    let Some((source, source_block)) = list_source_local(func, list) else {
        return false;
    };
    if loop_info.body.contains(&source_block) {
        return false;
    }
    for block in &mut func.blocks {
        for stmt in &mut block.stmts {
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
            }
            return true;
        }
    }
    false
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
                ) if func == "talqor_intrinsic_list_get_data_fused_i64"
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
                "talqor_intrinsic_list_len_known" | "talqor_intrinsic_list_borrowed_slice_hit" => {
                    block.id == consumer.preheader
                }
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
            arg_types: intrinsic.arg_types().to_vec(),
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

fn estimate_loop_trip_count(
    func: &MirFunction,
    loop_info: &LoopInfo,
    induction: &[super::analysis::InductionVariableInfo],
) -> Option<i64> {
    let info = induction
        .iter()
        .find(|info| info.loop_header == loop_info.header && info.ty == TyKind::Int64);
    let Some(info) = info else {
        return estimate_named_trip_count(func, loop_info);
    };
    let Some(preheader) = loop_info.preheader else {
        return None;
    };
    let Some(start) = assigned_const_int_in_block(func, preheader, info.local) else {
        return estimate_named_trip_count(func, loop_info);
    };
    let Some(step) = const_int_operand(&info.step) else {
        return estimate_named_trip_count(func, loop_info);
    };
    if step == 0 {
        return None;
    }
    let Some(stop) = stop_bound_for_induction(func, loop_info, info.local) else {
        return estimate_named_trip_count(func, loop_info);
    };
    let trips = match info.update_op {
        InductionUpdateOp::Add if step > 0 => {
            if start >= stop {
                0
            } else {
                (stop - start + step - 1) / step
            }
        }
        InductionUpdateOp::Add if step < 0 => {
            if start <= stop {
                0
            } else {
                (start - stop + (-step) - 1) / (-step)
            }
        }
        InductionUpdateOp::Sub if step > 0 => {
            if start <= stop {
                0
            } else {
                (start - stop + step - 1) / step
            }
        }
        _ => return None,
    };
    Some(trips.clamp(0, 1_000_000))
}

fn estimate_named_trip_count(func: &MirFunction, loop_info: &LoopInfo) -> Option<i64> {
    let preheader = loop_info.preheader?;
    for local in &func.locals {
        let Some(stem) = local.name.strip_suffix("_index") else {
            continue;
        };
        let Some(stop_local) = func
            .locals
            .iter()
            .find(|candidate| candidate.name == format!("{stem}_stop"))
            .map(|candidate| candidate.id)
        else {
            continue;
        };
        let Some(step_local) = func
            .locals
            .iter()
            .find(|candidate| candidate.name == format!("{stem}_step"))
            .map(|candidate| candidate.id)
        else {
            continue;
        };
        let Some(start) = assigned_const_int_in_block(func, preheader, local.id) else {
            continue;
        };
        let Some(stop) = assigned_const_int_in_block(func, preheader, stop_local) else {
            continue;
        };
        let Some(step) = assigned_const_int_in_block(func, preheader, step_local) else {
            continue;
        };
        if step > 0 {
            return Some(if start >= stop {
                0
            } else {
                ((stop - start + step - 1) / step).clamp(0, 1_000_000)
            });
        }
        if step < 0 {
            let width = -step;
            return Some(if start <= stop {
                0
            } else {
                ((start - stop + width - 1) / width).clamp(0, 1_000_000)
            });
        }
    }
    None
}

fn stop_bound_for_induction(
    func: &MirFunction,
    loop_info: &LoopInfo,
    index: LocalId,
) -> Option<i64> {
    let header = &func.blocks[loop_info.header as usize];
    let MirTerminator::Branch { cond, .. } = header.terminator.as_ref()? else {
        return fallback_stop_bound_by_name(func, loop_info.preheader?, index);
    };
    let cond_local = local_operand(cond)?;
    if let Some(MirRValue::BinaryOp(BinaryOp::Lt | BinaryOp::Gt, left, right, TyKind::Bool)) =
        defining_rvalue_in_block(header, cond_local)
    {
        if local_operand(left) == Some(index) {
            return const_int_operand(right).or_else(|| {
                local_operand(right).and_then(|local| assigned_const_int(func, local))
            });
        }
        if local_operand(right) == Some(index) {
            return const_int_operand(left)
                .or_else(|| local_operand(left).and_then(|local| assigned_const_int(func, local)));
        }
    }
    fallback_stop_bound_by_name(func, loop_info.preheader?, index)
}

fn fallback_stop_bound_by_name(
    func: &MirFunction,
    preheader: BlockId,
    index: LocalId,
) -> Option<i64> {
    let name = func.locals.get(index as usize)?.name.as_str();
    let stem = name.strip_suffix("_index")?;
    let stop_local = func
        .locals
        .iter()
        .find(|local| local.name == format!("{stem}_stop"))?
        .id;
    assigned_const_int_in_block(func, preheader, stop_local)
        .or_else(|| assigned_const_int(func, stop_local))
}

fn list_guards_for_loop(func: &MirFunction, loop_info: &LoopInfo) -> BTreeSet<(LocalId, LocalId)> {
    let mut guards = BTreeSet::new();
    let header = &func.blocks[loop_info.header as usize];
    let Some(MirTerminator::Branch { cond, .. }) = header.terminator.as_ref() else {
        return guards;
    };
    let Some(cond_local) = local_operand(cond) else {
        return guards;
    };
    let Some(MirRValue::BinaryOp(BinaryOp::Lt, left, right, TyKind::Bool)) =
        defining_rvalue_in_block(header, cond_local)
    else {
        return guards;
    };
    let Some(index) = local_operand(left) else {
        return guards;
    };
    let Some(len_local) = local_operand(right) else {
        return guards;
    };
    let Some(list) = length_local_source(func, len_local, loop_info, TyKind::List) else {
        return guards;
    };
    if list_mutated_in_loop(func, loop_info, list) {
        return guards;
    }
    guards.insert((list, index));
    guards
}

fn length_local_source(
    func: &MirFunction,
    len_local: LocalId,
    loop_info: &LoopInfo,
    ty: TyKind,
) -> Option<LocalId> {
    for block_id in std::iter::once(loop_info.preheader?)
        .chain(std::iter::once(loop_info.header))
        .chain(loop_info.body.iter().copied())
    {
        for stmt in &func.blocks[block_id as usize].stmts {
            let MirStmt::Assign(dst, MirRValue::RuntimeCall { func, args, .. }) = stmt else {
                continue;
            };
            if *dst != len_local {
                continue;
            }
            if ty == TyKind::List
                && !matches!(
                    func.as_str(),
                    "talqor_list_len" | "talqor_intrinsic_list_len_known"
                )
            {
                continue;
            }
            return args.first().and_then(local_operand);
        }
    }
    None
}

fn insert_marker_if_missing(
    func: &mut MirFunction,
    preheader: BlockId,
    container: LocalId,
    intrinsic: MirRuntimeIntrinsic,
) -> bool {
    let canonical_container = canonical_local(func, container);
    if func.blocks[preheader as usize].stmts.iter().any(|stmt| {
        matches!(
            stmt,
            MirStmt::Assign(_, MirRValue::RuntimeCall { func: callee, args, .. })
                if callee == intrinsic.runtime_name()
                    && matches!(args.as_slice(), [MirOperand::Local(local)] if canonical_local(func, *local) == canonical_container)
        )
    }) {
        return false;
    }

    let local = add_local(func, "__borrowed_slice_hit", TyKind::Int64);
    func.blocks[preheader as usize].stmts.push(MirStmt::Assign(
        local,
        MirRValue::RuntimeCall {
            func: intrinsic.runtime_name().to_string(),
            args: vec![MirOperand::Local(container)],
            arg_types: intrinsic.arg_types().to_vec(),
            ret_ty: intrinsic.ret_ty(),
        },
    ));
    true
}

fn canonical_local(func: &MirFunction, local: LocalId) -> LocalId {
    let mut current = local;
    let mut seen = BTreeSet::new();
    loop {
        if !seen.insert(current) {
            return current;
        }
        let mut next = None;
        for block in &func.blocks {
            for stmt in &block.stmts {
                let MirStmt::Assign(dst, MirRValue::Use(MirOperand::Local(source))) = stmt else {
                    continue;
                };
                if *dst == current {
                    next = Some(*source);
                    break;
                }
            }
            if next.is_some() {
                break;
            }
        }
        let Some(source) = next else {
            return current;
        };
        current = source;
    }
}

fn list_mutated_in_loop(func: &MirFunction, loop_info: &LoopInfo, list: LocalId) -> bool {
    loop_info.body.iter().any(|block_id| {
        func.blocks[*block_id as usize].stmts.iter().any(|stmt| {
            let MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. }) = stmt else {
                return false;
            };
            matches!(
                func.as_str(),
                "talqor_append"
                    | "talqor_list_push"
                    | "talqor_intrinsic_list_push_reserved"
                    | "talqor_list_set"
            ) && matches!(args.first(), Some(MirOperand::Local(local)) if *local == list)
        })
    })
}

fn local_defined_in_blocks(func: &MirFunction, local: LocalId, blocks: &BTreeSet<BlockId>) -> bool {
    blocks.iter().any(|block_id| {
        func.blocks[*block_id as usize]
            .stmts
            .iter()
            .any(|stmt| matches!(stmt, MirStmt::Assign(dst, _) if *dst == local))
    })
}

fn assigned_const_int(func: &MirFunction, local: LocalId) -> Option<i64> {
    for block in &func.blocks {
        if let Some(value) = assigned_const_int_in_block(func, block.id, local) {
            return Some(value);
        }
    }
    None
}

fn assigned_const_int_in_block(func: &MirFunction, block: BlockId, local: LocalId) -> Option<i64> {
    func.blocks[block as usize]
        .stmts
        .iter()
        .find_map(|stmt| match stmt {
            MirStmt::Assign(dst, MirRValue::Use(MirOperand::ConstInt(value))) if *dst == local => {
                Some(*value)
            }
            _ => None,
        })
}

fn defining_rvalue_in_block(block: &crate::mir::MirBlock, local: LocalId) -> Option<&MirRValue> {
    block.stmts.iter().find_map(|stmt| match stmt {
        MirStmt::Assign(dst, rvalue) if *dst == local => Some(rvalue),
        _ => None,
    })
}

fn const_int_operand(operand: &MirOperand) -> Option<i64> {
    match operand {
        MirOperand::ConstInt(value) => Some(*value),
        MirOperand::Local(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => None,
    }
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
                        ty: TyKind::List,
                    },
                    MirLocal {
                        id: 1,
                        name: "tmp_list".to_string(),
                        ty: TyKind::List,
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
                                    ret_ty: TyKind::List,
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
                    arg_types: vec![TyKind::List],
                    ret_ty: TyKind::Int64,
                },
            ),
            MirStmt::Assign(
                9,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_list_get_data_fused_i64".to_string(),
                    args: vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                    arg_types: vec![TyKind::List, TyKind::Int64],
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
                arg_types: vec![TyKind::List],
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
                arg_types: vec![TyKind::List, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
        assert!(!TypedI64BufferPass.run(&mut mutated, &mut ctx).changed);
    }
}
