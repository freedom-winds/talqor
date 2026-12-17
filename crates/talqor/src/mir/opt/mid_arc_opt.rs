//! Unified Layer 2 interprocedural and CFG-aware ARC ownership transforms (ADR 0014 §4.2).
//!
//! Gated on `ctx.enable_ownership_opt && ctx.opt_level != OptLevel::O0` so `--no-ownership-opt`
//! / `--no-layer2` cleanly disables these transforms for same-compiler `C1b` vs `C2` ablation.
//!
//! Pipeline order inside `MidArcOptPass`:
//! - **T1 (`Move` / `MoveUnique` ABI)**: For internal direct-only callees with `>= 1` direct
//!   callsite whose ARC parameter still retains its entry `talqor_arc_retain`, drop the entry
//!   retain and pass dead owned caller arguments without retaining (emitting `v = 0` after the
//!   call whenever a pre-overwrite `talqor_arc_release`, bypassing exit, or loop back-edge could
//!   observe `v`, and rejecting `f(x: Move, y: Borrowed)` when `y` is an unretained borrow from
//!   `x` or duplicate of `x`).
//! - **T2 (CFG-liveness last-use move forwarding)**: Flip `ARC_STORE_FLAG_RETAIN_NEW` off
//!   (`flags &= !1`, preserving bit 1) on `ObjStorePtr`, `TypedListStorePtr`, and
//!   `talqor_typed_list_push_ptr` when the stored owning local is dead (or only read by future
//!   `talqor_arc_release` statements) and disjoint from the receiver.
//! - **T3 (Post-dominating same-slot destructive take)**: Rewrite `ObjLoadPtr`/`TypedListLoadPtr`
//!   into `MemLoadI64`/`TypedListLoadI64` and set `ARC_STORE_FLAG_SKIP_RELEASE_OLD` (`flags |= 2`)
//!   on a dominating-load / later-same-slot-overwrite pair with no intervening clobber or length
//!   mutation. Enforces the GC-reentrancy and exception-exit locks from `#43` §1: the loaded value
//!   is `Borrowed (+0)` prior to the store `S` (no release on bypassing exits) and becomes
//!   `Owned (+1)` only at `S`; if moved into an earlier store `S_dst` in the same block, either
//!   `S` is hoisted ahead of non-trapping `S_dst` (when `S` cannot consume any operand of `S_dst`)
//!   or `S_dst`'s overwritten-value release is split after `S` behind a non-null guard on `S_dst`'s
//!   receiver so zero GC-triggering release can execute while two heap slots alias the same `+1`.
//!
//! **Pipeline placement requirement**: Must run *after* the final `DeadAssignElimPass` (which
//! only preserves `v = 0` on ARC locals with explicit `talqor_arc_release`s) and *after*
//! `ArcCleanupPass`, before `verify_persistent_ir`.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use crate::ast::BinaryOp;
use crate::codegen::arc_cleanup_tag;
use crate::hir::TyKind;
use crate::mir::low::{ModuleCallAbiMap, ParamOwnership, ReturnOwnership};
use crate::mir::mid::is_safe_const_int_div_mod;
use crate::mir::{
    BlockId, LocalId, MirBlock, MirFieldStorageKind, MirFunction, MirLocal, MirModule, MirOperand,
    MirRValue, MirStmt, MirTerminator, MirTypeLayout,
};
use crate::runtime::{ARC_STORE_FLAG_RETAIN_NEW, ARC_STORE_FLAG_SKIP_RELEASE_OLD};

use super::analysis::{analyze_control_flow, ControlFlowInfo, DominatorTree};
use super::call_summary::compute_module_call_abis;
use super::effect::{classify_runtime_call, RuntimeEffect};
use super::liveness::{
    live_after_each_statement, locals_used_in_rvalue, locals_used_in_terminator,
};
use super::pass::{MirPass, OptLevel, PassContext, PassResult};
use super::type_scc::compute_type_sccs;

const STORE_FLAG_RETAIN: i64 = ARC_STORE_FLAG_RETAIN_NEW;
const STORE_FLAG_SKIP_OLD: i64 = ARC_STORE_FLAG_SKIP_RELEASE_OLD;

/// Layer 2 unified ownership ARC optimization pass (T1–T3).
#[derive(Debug, Default)]
pub struct MidArcOptPass;

impl MirPass for MidArcOptPass {
    fn name(&self) -> &'static str {
        "mid_arc_opt"
    }

    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult {
        if !ctx.enable_ownership_opt || ctx.opt_level == OptLevel::O0 {
            ctx.set_call_abis(ModuleCallAbiMap::new());
            return PassResult::unchanged();
        }

        let prior_abis = ctx.call_abis().clone();
        let sccs = compute_type_sccs(&module.type_layouts);
        let mut call_abis = compute_module_call_abis(module, &sccs);

        // Preserve any previously promoted `Move` / `MoveUnique` parameter annotations
        // whose entry retain was already dropped on an earlier run (idempotence).
        let mut move_params: HashSet<(String, LocalId)> = HashSet::new();
        for func in &module.functions {
            if let (Some(prev), Some(curr)) =
                (prior_abis.get(&func.name), call_abis.get_mut(&func.name))
            {
                let count = prev
                    .param_ownership
                    .len()
                    .min(curr.param_ownership.len())
                    .min(func.sig.params.len());
                for i in 0..count {
                    let own = prev.param_ownership[i];
                    if matches!(own, ParamOwnership::Move | ParamOwnership::MoveUnique)
                        && !matches!(
                            curr.return_ownership,
                            ReturnOwnership::Borrowed { param_index: Some(ri) } if ri == i
                        )
                        && find_entry_param_retain(func, i as LocalId, &module.type_layouts)
                            .is_none()
                    {
                        curr.param_ownership[i] = own;
                        curr.param_no_header_writes[i] = false;
                        move_params.insert((func.name.clone(), i as LocalId));
                    }
                }
            }
        }

        let drop_obs = DropObserveInfo::compute(module);
        let mut changed = false;

        // T1: Cross-function Move / MoveUnique ABI promotion.
        if run_t1_move_abi(module, &mut call_abis, &mut move_params, &drop_obs) {
            changed = true;
        }

        // T2 & T3: Per-function last-use move forwarding and destructive takes.
        let type_layouts = module.type_layouts.clone();
        for func in &mut module.functions {
            if func.blocks.is_empty() || func.is_async_resume {
                continue;
            }
            if run_t2_last_use_move_forwarding(
                func,
                &type_layouts,
                &move_params,
                &call_abis,
                &drop_obs,
            ) {
                changed = true;
            }
            if run_t3_destructive_take(func, &type_layouts) {
                changed = true;
            }
        }

        ctx.set_call_abis(call_abis);
        if changed {
            PassResult::changed()
        } else {
            PassResult::unchanged()
        }
    }
}

// ---------------------------------------------------------------------------
// Shared ARC / local / CFG helpers
// ---------------------------------------------------------------------------

fn is_value_struct_ty(ty: &TyKind, layouts: &BTreeMap<String, MirTypeLayout>) -> bool {
    matches!(ty, TyKind::Class(name) if layouts.get(name).is_some_and(|l| l.is_structure))
}

fn is_sret_function(func: &MirFunction, layouts: &BTreeMap<String, MirTypeLayout>) -> bool {
    func.locals.first().is_some_and(|l| l.name == "__sret")
        || (!func.is_closure_body
            && !func.is_async_resume
            && is_value_struct_ty(&func.sig.return_ty, layouts))
}

fn managed_tag(ty: &TyKind, layouts: &BTreeMap<String, MirTypeLayout>) -> Option<i64> {
    if is_value_struct_ty(ty, layouts) {
        return None;
    }
    arc_cleanup_tag(ty)
}

fn arc_rt_call(stmt: &MirStmt, expected: &str) -> Option<(LocalId, i64, LocalId)> {
    match stmt {
        MirStmt::Assign(dst, MirRValue::RuntimeCall { func, args, .. }) if func == expected => {
            match args.as_slice() {
                [MirOperand::ConstInt(tag), MirOperand::Local(local)] => Some((*dst, *tag, *local)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn alloc_local(func: &mut MirFunction, prefix: &str, ty: TyKind) -> LocalId {
    let id = func.locals.len() as LocalId;
    func.locals.push(MirLocal {
        id,
        name: format!("__{prefix}_{id}"),
        ty,
    });
    id
}

fn make_arc_call_stmt(dst: LocalId, name: &str, tag: i64, operand: MirOperand) -> MirStmt {
    MirStmt::Assign(
        dst,
        MirRValue::RuntimeCall {
            func: name.to_string(),
            args: vec![MirOperand::ConstInt(tag), operand],
            arg_types: vec![TyKind::Int64, TyKind::Int64],
            ret_ty: TyKind::Void,
        },
    )
}

fn make_zero_assign(local: LocalId) -> MirStmt {
    MirStmt::Assign(local, MirRValue::Use(MirOperand::ConstInt(0)))
}

fn collect_stack_addr_locals(func: &MirFunction) -> HashSet<LocalId> {
    let mut out = HashSet::new();
    for block in &func.blocks {
        for MirStmt::Assign(dst, rvalue) in &block.stmts {
            if let MirRValue::RuntimeCall { func: name, .. } = rvalue {
                if matches!(
                    name.as_str(),
                    "talqor_intrinsic_struct_stack_alloc" | "talqor_intrinsic_ptr_offset"
                ) {
                    out.insert(*dst);
                }
            }
        }
    }
    out
}

/// Computes the transitive set of root locals from which each non-parameter
/// borrowed (`moved_locals`) local may be derived without retaining.
fn collect_borrowed_dependencies(
    func: &MirFunction,
    call_abis: &ModuleCallAbiMap,
) -> HashMap<LocalId, HashSet<LocalId>> {
    let num_params = func.sig.params.len() as LocalId;
    let mut direct: HashMap<LocalId, HashSet<LocalId>> = HashMap::new();
    for block in &func.blocks {
        for MirStmt::Assign(dst, rvalue) in &block.stmts {
            if *dst < num_params || !func.moved_locals.contains(dst) {
                continue;
            }
            let src = match rvalue {
                MirRValue::Use(MirOperand::Local(p)) => Some(*p),
                MirRValue::RuntimeCall { func: name, args, .. } => match name.as_str() {
                    "talqor_intrinsic_mem_load_i64"
                    | "talqor_intrinsic_typed_list_load_i64"
                    | "talqor_intrinsic_ptr_offset"
                    | "talqor_task_get_local_ptr"
                    | "talqor_task_get_awaiting" => match args.first() {
                        Some(MirOperand::Local(p)) => Some(*p),
                        _ => None,
                    },
                    _ => None,
                },
                MirRValue::Call { func: callee, args, .. } => {
                    match call_abis.get(callee).map(|s| s.return_ownership) {
                        Some(ReturnOwnership::Borrowed { param_index: Some(k) }) => {
                            match args.get(k) {
                                Some(MirOperand::Local(p)) => Some(*p),
                                _ => None,
                            }
                        }
                        _ => None,
                    }
                }
                _ => None,
            };
            if let Some(p) = src {
                direct.entry(*dst).or_default().insert(p);
            }
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        let keys: Vec<LocalId> = direct.keys().copied().collect();
        for k in keys {
            let parents: Vec<LocalId> = direct[&k].iter().copied().collect();
            let mut extra = Vec::new();
            for p in parents {
                if let Some(gp) = direct.get(&p) {
                    for &g in gp {
                        if !direct[&k].contains(&g) {
                            extra.push(g);
                        }
                    }
                }
            }
            if !extra.is_empty() {
                direct.entry(k).or_default().extend(extra);
                changed = true;
            }
        }
    }
    direct
}

fn find_entry_param_retain(
    func: &MirFunction,
    param: LocalId,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> Option<usize> {
    let tag = managed_tag(&func.locals.get(param as usize)?.ty, layouts)?;
    if func.moved_locals.contains(&param) || func.blocks.is_empty() {
        return None;
    }
    for (idx, stmt) in func.blocks[0].stmts.iter().enumerate() {
        if let Some((_, rtag, rlocal)) = arc_rt_call(stmt, "talqor_arc_retain") {
            if rtag == tag && rlocal == param {
                return Some(idx);
            }
        }
        let MirStmt::Assign(dst, rvalue) = stmt;
        if *dst == param || locals_used_in_rvalue(rvalue).contains(&param) {
            return None;
        }
    }
    None
}

fn is_local_owned_for_move(
    func: &MirFunction,
    local: LocalId,
    tag: i64,
    layouts: &BTreeMap<String, MirTypeLayout>,
    stack_addrs: &HashSet<LocalId>,
    move_params: &HashSet<(String, LocalId)>,
) -> bool {
    if func.moved_locals.contains(&local) || stack_addrs.contains(&local) {
        return false;
    }
    let Some(info) = func.locals.get(local as usize) else {
        return false;
    };
    if managed_tag(&info.ty, layouts) != Some(tag) {
        return false;
    }
    if (local as usize) < func.sig.params.len() {
        return move_params.contains(&(func.name.clone(), local))
            || find_entry_param_retain(func, local, layouts).is_some();
    }
    true
}

fn is_weak_runtime_op(name: &str) -> bool {
    matches!(
        name,
        "talqor_weak_downgrade"
            | "talqor_obj_store_weak"
            | "talqor_weak_store"
            | "talqor_weak_load"
            | "talqor_obj_load_weak"
    )
}

fn is_gc_or_rt_inspect_op(name: &str) -> bool {
    name == "talqor_gc_collect"
        || name.starts_with("talqor_gc_")
        || name.starts_with("talqor_runtime_counters_")
        || name.starts_with("talqor_rt_")
}

/// Whole-module summary of operations that can observe early ARC destruction
/// (via `weak` expiration or explicit `gc_collect()` / runtime inspection).
///
/// Modules with neither `weak` ops/fields nor GC/counter inspection short-circuit
/// cleanly so hot benchmarks without weak references incur zero restriction.
struct DropObserveInfo {
    module_has_weak_ops: bool,
    module_has_gc_or_rt_inspect: bool,
    weak_observing_funcs: HashSet<String>,
    gc_observing_funcs: HashSet<String>,
    defined_funcs: HashSet<String>,
}

impl DropObserveInfo {
    fn compute(module: &MirModule) -> Self {
        let mut module_has_weak_ops = module.type_layouts.values().any(|layout| {
            layout
                .fields
                .iter()
                .any(|f| matches!(f.storage, MirFieldStorageKind::WeakPtr))
        });
        let mut module_has_gc_or_rt_inspect = false;

        for func in &module.functions {
            for block in &func.blocks {
                for MirStmt::Assign(_, rv) in &block.stmts {
                    if let MirRValue::RuntimeCall { func: name, .. } = rv {
                        if is_weak_runtime_op(name) {
                            module_has_weak_ops = true;
                        }
                        if is_gc_or_rt_inspect_op(name) {
                            module_has_gc_or_rt_inspect = true;
                        }
                    }
                }
            }
        }

        if !module_has_weak_ops && !module_has_gc_or_rt_inspect {
            return Self {
                module_has_weak_ops: false,
                module_has_gc_or_rt_inspect: false,
                weak_observing_funcs: HashSet::new(),
                gc_observing_funcs: HashSet::new(),
                defined_funcs: HashSet::new(),
            };
        }

        let extern_names: HashSet<&str> = module.externs.iter().map(|e| e.name.as_str()).collect();
        let defined_funcs: HashSet<String> = module
            .functions
            .iter()
            .filter(|f| !extern_names.contains(f.name.as_str()))
            .map(|f| f.name.clone())
            .collect();

        let mut info = Self {
            module_has_weak_ops,
            module_has_gc_or_rt_inspect,
            weak_observing_funcs: HashSet::new(),
            gc_observing_funcs: HashSet::new(),
            defined_funcs,
        };

        let mut changed = true;
        while changed {
            changed = false;
            for func in &module.functions {
                let need_weak =
                    info.module_has_weak_ops && !info.weak_observing_funcs.contains(&func.name);
                let need_gc = info.module_has_gc_or_rt_inspect
                    && !info.gc_observing_funcs.contains(&func.name);
                if !need_weak && !need_gc {
                    continue;
                }
                let mut hits_weak = false;
                let mut hits_gc = false;
                'scan: for block in &func.blocks {
                    for MirStmt::Assign(_, rv) in &block.stmts {
                        if need_weak && !hits_weak && info.rvalue_observes_weak(rv) {
                            hits_weak = true;
                        }
                        if need_gc && !hits_gc && info.rvalue_observes_gc(rv) {
                            hits_gc = true;
                        }
                        if (!need_weak || hits_weak) && (!need_gc || hits_gc) {
                            break 'scan;
                        }
                    }
                }
                if hits_weak {
                    info.weak_observing_funcs.insert(func.name.clone());
                    changed = true;
                }
                if hits_gc {
                    info.gc_observing_funcs.insert(func.name.clone());
                    changed = true;
                }
            }
        }

        info
    }

    /// Objects and containers/closures/tasks can either be weak targets directly
    /// or transitively own a strong reference to a weak-referenced object.
    fn tag_may_pin_weak(&self, tag: i64) -> bool {
        self.module_has_weak_ops
            && !matches!(
                tag,
                crate::runtime::TAG_STRING
                    | crate::runtime::TAG_VECTOR
                    | crate::runtime::TAG_TENSOR
                    | crate::runtime::TAG_WEAK
            )
    }

    fn rvalue_observes_weak(&self, rvalue: &MirRValue) -> bool {
        if !self.module_has_weak_ops {
            return false;
        }
        match rvalue {
            MirRValue::ClosureCall { .. } => true,
            MirRValue::Call { func: callee, .. } => {
                !self.defined_funcs.contains(callee) || self.weak_observing_funcs.contains(callee)
            }
            MirRValue::RuntimeCall { func: name, .. } => {
                matches!(
                    name.as_str(),
                    "talqor_weak_load"
                        | "talqor_obj_load_weak"
                        | "talqor_task_run"
                        | "talqor_task_poll"
                ) || name.starts_with("talqor_closure_call")
                    || matches!(
                        classify_runtime_call(name),
                        RuntimeEffect::Impure | RuntimeEffect::MayRaise
                    )
            }
            _ => false,
        }
    }

    fn rvalue_observes_gc(&self, rvalue: &MirRValue) -> bool {
        if !self.module_has_gc_or_rt_inspect {
            return false;
        }
        match rvalue {
            MirRValue::ClosureCall { .. } => true,
            MirRValue::Call { func: callee, .. } => {
                !self.defined_funcs.contains(callee) || self.gc_observing_funcs.contains(callee)
            }
            MirRValue::RuntimeCall { func: name, .. } => {
                is_gc_or_rt_inspect_op(name)
                    || matches!(name.as_str(), "talqor_task_run" | "talqor_task_poll")
                    || name.starts_with("talqor_closure_call")
            }
            _ => false,
        }
    }

    fn rvalue_may_observe_early_drop(&self, rvalue: &MirRValue, tag: i64) -> bool {
        self.rvalue_observes_gc(rvalue)
            || (self.tag_may_pin_weak(tag) && self.rvalue_observes_weak(rvalue))
    }
}

/// Returns `true` iff along every path strictly after `(b_idx, s_idx)` until `local`
/// is overwritten or the function returns, every read of `local` is exclusively a
/// `talqor_arc_release(_, local)` call, and no statement prior to `local`'s release
/// can observe early destruction (e.g. `talqor_gc_collect` or a `weak` load).
fn dead_except_for_releases(
    func: &MirFunction,
    cfg: &ControlFlowInfo,
    local: LocalId,
    tag: i64,
    b_idx: usize,
    s_idx: usize,
    drop_obs: &DropObserveInfo,
) -> bool {
    let mut visited_blocks = HashSet::<(BlockId, bool)>::new();
    let mut queue = VecDeque::<(BlockId, bool)>::new();

    // Scan remainder of `b_idx` strictly after `s_idx`.
    let block = &func.blocks[b_idx];
    let mut released = false;
    for stmt in &block.stmts[s_idx + 1..] {
        let MirStmt::Assign(dst, rvalue) = stmt;
        if locals_used_in_rvalue(rvalue).contains(&local) {
            if matches!(arc_rt_call(stmt, "talqor_arc_release"), Some((_, _, rl)) if rl == local) {
                released = true;
            } else {
                return false;
            }
        } else if !released && drop_obs.rvalue_may_observe_early_drop(rvalue, tag) {
            return false;
        }
        if *dst == local {
            return true;
        }
    }
    if block
        .terminator
        .as_ref()
        .is_some_and(|t| locals_used_in_terminator(t).contains(&local))
    {
        return false;
    }
    for &succ in cfg.successors(block.id) {
        if visited_blocks.insert((succ, released)) {
            queue.push_back((succ, released));
        }
    }

    while let Some((bid, mut path_released)) = queue.pop_front() {
        let blk = &func.blocks[bid as usize];
        let mut killed = false;
        for stmt in &blk.stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            if locals_used_in_rvalue(rvalue).contains(&local) {
                if matches!(arc_rt_call(stmt, "talqor_arc_release"), Some((_, _, rl)) if rl == local)
                {
                    path_released = true;
                } else {
                    return false;
                }
            } else if !path_released && drop_obs.rvalue_may_observe_early_drop(rvalue, tag) {
                return false;
            }
            if *dst == local {
                killed = true;
                break;
            }
        }
        if killed {
            continue;
        }
        if blk
            .terminator
            .as_ref()
            .is_some_and(|t| locals_used_in_terminator(t).contains(&local))
        {
            return false;
        }
        for &succ in cfg.successors(bid) {
            if visited_blocks.insert((succ, path_released)) {
                queue.push_back((succ, path_released));
            }
        }
    }
    true
}

fn const_int_op(op: &MirOperand) -> Option<i64> {
    match *op {
        MirOperand::ConstInt(k) => Some(k),
        _ => None,
    }
}

fn all_defs(func: &MirFunction, local: LocalId) -> Vec<(usize, usize)> {
    let mut defs = Vec::new();
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for (s_idx, MirStmt::Assign(dst, _)) in block.stmts.iter().enumerate() {
            if *dst == local {
                defs.push((b_idx, s_idx));
            }
        }
    }
    defs
}

fn non_zero_defs(func: &MirFunction, local: LocalId) -> Vec<(usize, usize)> {
    let mut defs = Vec::new();
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for (s_idx, MirStmt::Assign(dst, rvalue)) in block.stmts.iter().enumerate() {
            if *dst == local && !matches!(rvalue, MirRValue::Use(MirOperand::ConstInt(0))) {
                defs.push((b_idx, s_idx));
            }
        }
    }
    defs
}

fn all_release_sites(func: &MirFunction, local: LocalId) -> Vec<(usize, usize, i64)> {
    let mut out = Vec::new();
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for (s_idx, stmt) in block.stmts.iter().enumerate() {
            if let Some((_, tag, rl)) = arc_rt_call(stmt, "talqor_arc_release") {
                if rl == local {
                    out.push((b_idx, s_idx, tag));
                }
            }
        }
    }
    out
}

fn has_live_borrowed_descendant(
    live_set: &HashSet<LocalId>,
    root: LocalId,
    deps: &HashMap<LocalId, HashSet<LocalId>>,
) -> bool {
    live_set
        .iter()
        .any(|u| deps.get(u).is_some_and(|set| set.contains(&root)))
}

fn can_reach_block_from_succs(
    cfg: &ControlFlowInfo,
    start: BlockId,
    target: BlockId,
) -> bool {
    let mut visited = HashSet::new();
    let mut queue = VecDeque::new();
    for &succ in cfg.successors(start) {
        if visited.insert(succ) {
            queue.push_back(succ);
        }
    }
    while let Some(cur) = queue.pop_front() {
        if cur == target {
            return true;
        }
        for &succ in cfg.successors(cur) {
            if visited.insert(succ) {
                queue.push_back(succ);
            }
        }
    }
    false
}

/// Returns `(bypassing_exits, post_site_exits)` for a single definition starting at
/// `def_block` (after its def) and a single consuming site `(site_block, site_idx)`.
fn classify_exits_around_site(
    func: &MirFunction,
    cfg: &ControlFlowInfo,
    def_block: BlockId,
    site_block: BlockId,
) -> (BTreeSet<BlockId>, BTreeSet<BlockId>) {
    let mut bypassing = BTreeSet::new();
    if def_block != site_block {
        let mut visited = HashSet::new();
        let mut queue = VecDeque::new();
        visited.insert(def_block);
        queue.push_back(def_block);
        while let Some(cur) = queue.pop_front() {
            if cur == site_block {
                continue;
            }
            match func.blocks[cur as usize].terminator.as_ref() {
                Some(MirTerminator::Return(_)) | Some(MirTerminator::ReturnVoid) => {
                    bypassing.insert(cur);
                }
                _ => {
                    for &succ in cfg.successors(cur) {
                        if succ != site_block && visited.insert(succ) {
                            queue.push_back(succ);
                        }
                    }
                }
            }
        }
    }

    let mut post_site = BTreeSet::new();
    let mut visited = HashSet::new();
    let mut queue = VecDeque::new();
    visited.insert(site_block);
    queue.push_back(site_block);
    while let Some(cur) = queue.pop_front() {
        match func.blocks[cur as usize].terminator.as_ref() {
            Some(MirTerminator::Return(_)) | Some(MirTerminator::ReturnVoid) => {
                post_site.insert(cur);
            }
            _ => {
                for &succ in cfg.successors(cur) {
                    if visited.insert(succ) {
                        queue.push_back(succ);
                    }
                }
            }
        }
    }

    (bypassing, post_site)
}

fn blocks_strictly_between(
    cfg: &ControlFlowInfo,
    start: BlockId,
    end: BlockId,
) -> (BTreeSet<BlockId>, bool /* end_loops_without_start */) {
    if start == end {
        return (BTreeSet::new(), false);
    }
    let mut forward = HashSet::new();
    let mut fq = VecDeque::new();
    for &succ in cfg.successors(start) {
        if succ != start && forward.insert(succ) {
            fq.push_back(succ);
        }
    }
    while let Some(cur) = fq.pop_front() {
        for &succ in cfg.successors(cur) {
            if succ != start && forward.insert(succ) {
                fq.push_back(succ);
            }
        }
    }

    let mut backward = HashSet::new();
    let mut bq = VecDeque::new();
    for &pred in cfg.predecessors(end) {
        if pred != start && backward.insert(pred) {
            bq.push_back(pred);
        }
    }
    while let Some(cur) = bq.pop_front() {
        for &pred in cfg.predecessors(cur) {
            if pred != start && backward.insert(pred) {
                bq.push_back(pred);
            }
        }
    }

    let between = forward
        .intersection(&backward)
        .copied()
        .filter(|&b| b != end)
        .collect();
    let end_loops = backward.contains(&end);
    (between, end_loops)
}

/// Checks whether a single-def owning local `local` can be inserted into `func.moved_locals`
/// directly (with zero `local = 0` overwrite) and returns `Some(bypassing_exits)` if clean.
fn clean_moved_locals_plan(
    func: &MirFunction,
    cfg: &ControlFlowInfo,
    dom: &DominatorTree,
    local: LocalId,
    site_block: usize,
    site_idx: usize,
) -> Option<BTreeSet<BlockId>> {
    if !all_release_sites(func, local).is_empty() {
        return None;
    }
    let defs = non_zero_defs(func, local);
    let is_param = (local as usize) < func.sig.params.len();
    let def_block = if is_param {
        if !defs.is_empty() {
            return None;
        }
        0 as BlockId
    } else {
        if defs.len() != 1 {
            return None;
        }
        let (db, di) = defs[0];
        if db == site_block {
            if di >= site_idx {
                return None;
            }
        } else if !dom.dominates(db as BlockId, site_block as BlockId) {
            return None;
        }
        db as BlockId
    };

    // If site can loop back to a block that exits via bypassing path, fall back to `local = 0`.
    let (_, end_loops) = blocks_strictly_between(cfg, def_block, site_block as BlockId);
    if end_loops {
        return None;
    }
    let (bypassing, post_site) =
        classify_exits_around_site(func, cfg, def_block, site_block as BlockId);
    if !bypassing.is_disjoint(&post_site) {
        return None;
    }
    if can_reach_block_from_succs(cfg, site_block as BlockId, def_block) && !bypassing.is_empty() {
        return None;
    }
    Some(bypassing)
}

// ---------------------------------------------------------------------------
// T1: Cross-function Move / MoveUnique ABI promotion
// ---------------------------------------------------------------------------

struct CallsiteRef {
    caller_idx: usize,
    block_idx: usize,
    stmt_idx: usize,
}

fn run_t1_move_abi(
    module: &mut MirModule,
    call_abis: &mut ModuleCallAbiMap,
    move_params: &mut HashSet<(String, LocalId)>,
    drop_obs: &DropObserveInfo,
) -> bool {
    let extern_names: HashSet<String> = module.externs.iter().map(|e| e.name.clone()).collect();
    let mut func_addr_targets: HashSet<String> = HashSet::new();
    let mut callsites_by_callee: HashMap<String, Vec<CallsiteRef>> = HashMap::new();

    for (caller_idx, func) in module.functions.iter().enumerate() {
        for (block_idx, block) in func.blocks.iter().enumerate() {
            for (stmt_idx, MirStmt::Assign(_, rvalue)) in block.stmts.iter().enumerate() {
                match rvalue {
                    MirRValue::FuncAddr(name) => {
                        func_addr_targets.insert(name.clone());
                    }
                    MirRValue::Call { func: callee, .. } => {
                        callsites_by_callee
                            .entry(callee.clone())
                            .or_default()
                            .push(CallsiteRef {
                                caller_idx,
                                block_idx,
                                stmt_idx,
                            });
                    }
                    _ => {}
                }
            }
        }
    }

    let func_cfgs: Vec<Option<ControlFlowInfo>> = module
        .functions
        .iter()
        .map(|f| (!f.blocks.is_empty()).then(|| analyze_control_flow(f)))
        .collect();
    let func_live: Vec<Option<Vec<Vec<HashSet<LocalId>>>>> = module
        .functions
        .iter()
        .map(|f| (!f.blocks.is_empty()).then(|| live_after_each_statement(f)))
        .collect();
    let func_stack_addrs: Vec<HashSet<LocalId>> = module
        .functions
        .iter()
        .map(collect_stack_addr_locals)
        .collect();
    let func_borrow_deps: Vec<HashMap<LocalId, HashSet<LocalId>>> = module
        .functions
        .iter()
        .map(|f| collect_borrowed_dependencies(f, call_abis))
        .collect();
    let all_fn_names: HashSet<String> = module.functions.iter().map(|f| f.name.clone()).collect();

    // Select `(callee_idx, param_idx, retain_stmt_idx, tag, ownership)` promotions.
    let mut promotions: Vec<(usize, usize, usize, i64, ParamOwnership)> = Vec::new();

    for (callee_idx, callee) in module.functions.iter().enumerate() {
        if callee.name == "__talqor_main"
            || callee.is_closure_body
            || callee.is_async_resume
            || callee.blocks.is_empty()
            || extern_names.contains(&callee.name)
            || func_addr_targets.contains(&callee.name)
            || all_fn_names.contains(&format!("{}__resume", callee.name))
            || is_sret_function(callee, &module.type_layouts)
            || !call_abis
                .get(&callee.name)
                .is_some_and(|s| s.is_internal_direct_only)
        {
            continue;
        }
        let Some(calls) = callsites_by_callee.get(&callee.name) else {
            continue;
        };
        if calls.is_empty() {
            continue;
        }
        // Require uniform arity across all direct callsites.
        let arity_ok = calls.iter().all(|c| {
            matches!(
                &module.functions[c.caller_idx].blocks[c.block_idx].stmts[c.stmt_idx],
                MirStmt::Assign(_, MirRValue::Call { args, .. })
                    if args.len() == callee.sig.params.len()
            )
        });
        if !arity_ok {
            continue;
        }
        let ret_ownership = call_abis
            .get(&callee.name)
            .map(|s| s.return_ownership)
            .unwrap_or(ReturnOwnership::Owned);

        for param_idx in 0..callee.sig.params.len() {
            if matches!(
                ret_ownership,
                ReturnOwnership::Borrowed { param_index: Some(ri) } if ri == param_idx
            ) {
                continue;
            }
            let param = param_idx as LocalId;
            let Some(tag) = managed_tag(&callee.locals[param_idx].ty, &module.type_layouts) else {
                continue;
            };
            let Some(retain_idx) =
                find_entry_param_retain(callee, param, &module.type_layouts)
            else {
                continue;
            };
            // Do not move ownership into a callee that can release/reassign `param`
            // before observing weak expiration or GC while the caller previously
            // pinned `param` for the duration of the call.
            let param_can_drop_early_in_callee = (!all_release_sites(callee, param).is_empty()
                || !all_defs(callee, param).is_empty())
                && ((drop_obs.tag_may_pin_weak(tag)
                    && drop_obs.weak_observing_funcs.contains(&callee.name))
                    || drop_obs.gc_observing_funcs.contains(&callee.name));
            if param_can_drop_early_in_callee {
                continue;
            }

            let mut dead_owned_count = 0usize;
            let mut retain_needed_count = 0usize;

            for c in calls {
                let caller = &module.functions[c.caller_idx];
                let MirStmt::Assign(call_dst, MirRValue::Call { args, .. }) =
                    &caller.blocks[c.block_idx].stmts[c.stmt_idx]
                else {
                    retain_needed_count += 1;
                    continue;
                };
                match &args[param_idx] {
                    MirOperand::ConstInt(0) => {
                        // Null requires neither retain nor move.
                    }
                    MirOperand::Local(v) => {
                        let Some(cfg) = func_cfgs[c.caller_idx].as_ref() else {
                            retain_needed_count += 1;
                            continue;
                        };
                        let Some(live) = func_live[c.caller_idx].as_ref() else {
                            retain_needed_count += 1;
                            continue;
                        };
                        if can_move_call_arg(
                            caller,
                            cfg,
                            &live[c.block_idx][c.stmt_idx],
                            &func_stack_addrs[c.caller_idx],
                            &func_borrow_deps[c.caller_idx],
                            &module.type_layouts,
                            move_params,
                            c.block_idx,
                            c.stmt_idx,
                            *call_dst,
                            args,
                            param_idx,
                            *v,
                            tag,
                            drop_obs,
                        ) {
                            dead_owned_count += 1;
                        } else {
                            retain_needed_count += 1;
                        }
                    }
                    _ => {
                        retain_needed_count += 1;
                    }
                }
            }

            if dead_owned_count >= 1 && dead_owned_count >= retain_needed_count {
                // Conservatively emit `Move` (`MoveUnique` additionally requires proving
                // every callsite value remains unescaped/unretained through the call).
                promotions.push((callee_idx, param_idx, retain_idx, tag, ParamOwnership::Move));
            }
        }
    }

    if promotions.is_empty() {
        return false;
    }

    // 1. Drop entry `talqor_arc_retain` on promoted callee parameters (reverse stmt index).
    let mut retains_to_remove: HashMap<usize, Vec<usize>> = HashMap::new();
    let mut promoted_by_name: HashMap<String, Vec<(usize, i64)>> = HashMap::new();
    for (callee_idx, param_idx, retain_idx, tag, ownership) in &promotions {
        retains_to_remove
            .entry(*callee_idx)
            .or_default()
            .push(*retain_idx);
        let name = module.functions[*callee_idx].name.clone();
        promoted_by_name
            .entry(name.clone())
            .or_default()
            .push((*param_idx, *tag));
        move_params.insert((name.clone(), *param_idx as LocalId));
        if let Some(summary) = call_abis.get_mut(&name) {
            if *param_idx < summary.param_ownership.len() {
                summary.param_ownership[*param_idx] = *ownership;
            }
            if *param_idx < summary.param_no_header_writes.len() {
                summary.param_no_header_writes[*param_idx] = false;
            }
        }
    }
    for (callee_idx, mut indices) in retains_to_remove {
        indices.sort_unstable();
        indices.dedup();
        for idx in indices.into_iter().rev() {
            module.functions[callee_idx].blocks[0].stmts.remove(idx);
        }
    }

    // 2. Rewrite every direct callsite of every promoted callee.
    let type_layouts = module.type_layouts.clone();
    for caller_idx in 0..module.functions.len() {
        if module.functions[caller_idx].blocks.is_empty() {
            continue;
        }
        let has_promoted_call = module.functions[caller_idx].blocks.iter().any(|b| {
            b.stmts.iter().any(|s| {
                matches!(
                    s,
                    MirStmt::Assign(_, MirRValue::Call { func, .. })
                        if promoted_by_name.contains_key(func)
                )
            })
        });
        if !has_promoted_call {
            continue;
        }

        let cfg = analyze_control_flow(&module.functions[caller_idx]);
        let dom = DominatorTree::compute(&module.functions[caller_idx], &cfg);
        let live = live_after_each_statement(&module.functions[caller_idx]);
        let stack_addrs = collect_stack_addr_locals(&module.functions[caller_idx]);
        let borrow_deps = collect_borrowed_dependencies(&module.functions[caller_idx], call_abis);

        let mut actions_per_block: Vec<Vec<(usize, Vec<MirStmt>, Vec<MirStmt>)>> =
            vec![Vec::new(); module.functions[caller_idx].blocks.len()];
        let mut locals_to_mark_moved: Vec<LocalId> = Vec::new();
        let mut pending_retains: Vec<(usize, usize, i64, MirOperand)> = Vec::new();
        let mut moved_once_in_caller: HashSet<LocalId> = HashSet::new();

        for (b_idx, block) in module.functions[caller_idx].blocks.iter().enumerate() {
            for (s_idx, stmt) in block.stmts.iter().enumerate() {
                let MirStmt::Assign(call_dst, MirRValue::Call { func: callee, args, .. }) = stmt
                else {
                    continue;
                };
                let Some(specs) = promoted_by_name.get(callee) else {
                    continue;
                };
                let mut after_stmts = Vec::new();
                for &(param_idx, tag) in specs {
                    let arg = &args[param_idx];
                    match arg {
                        MirOperand::ConstInt(0) => {}
                        MirOperand::Local(v)
                            if !moved_once_in_caller.contains(v)
                                && can_move_call_arg(
                                    &module.functions[caller_idx],
                                    &cfg,
                                    &live[b_idx][s_idx],
                                    &stack_addrs,
                                    &borrow_deps,
                                    &type_layouts,
                                    move_params,
                                    b_idx,
                                    s_idx,
                                    *call_dst,
                                    args,
                                    param_idx,
                                    *v,
                                    tag,
                                    drop_obs,
                                ) =>
                        {
                            moved_once_in_caller.insert(*v);
                            if let Some(bypassing) = clean_moved_locals_plan(
                                &module.functions[caller_idx],
                                &cfg,
                                &dom,
                                *v,
                                b_idx,
                                s_idx,
                            ) {
                                if bypassing.is_empty() {
                                    locals_to_mark_moved.push(*v);
                                } else {
                                    after_stmts.push(make_zero_assign(*v));
                                }
                            } else {
                                after_stmts.push(make_zero_assign(*v));
                            }
                        }
                        other => {
                            pending_retains.push((b_idx, s_idx, tag, other.clone()));
                        }
                    }
                }
                if !after_stmts.is_empty() {
                    actions_per_block[b_idx].push((s_idx, Vec::new(), after_stmts));
                }
            }
        }

        let caller = &mut module.functions[caller_idx];
        for (b_idx, s_idx, tag, operand) in pending_retains {
            let dummy = alloc_local(caller, "t1_ret", TyKind::Void);
            let stmt = make_arc_call_stmt(dummy, "talqor_arc_retain", tag, operand);
            if let Some(entry) = actions_per_block[b_idx].iter_mut().find(|e| e.0 == s_idx) {
                entry.1.push(stmt);
            } else {
                actions_per_block[b_idx].push((s_idx, vec![stmt], Vec::new()));
            }
        }
        for v in locals_to_mark_moved {
            caller.moved_locals.insert(v);
        }
        for (b_idx, mut edits) in actions_per_block.into_iter().enumerate() {
            if edits.is_empty() {
                continue;
            }
            edits.sort_by_key(|e| e.0);
            for (s_idx, before, after) in edits.into_iter().rev() {
                let stmts = &mut caller.blocks[b_idx].stmts;
                for stmt in after.into_iter().rev() {
                    stmts.insert(s_idx + 1, stmt);
                }
                for stmt in before.into_iter().rev() {
                    stmts.insert(s_idx, stmt);
                }
            }
        }
    }

    true
}

#[allow(clippy::too_many_arguments)]
fn can_move_call_arg(
    caller: &MirFunction,
    cfg: &ControlFlowInfo,
    live_after: &HashSet<LocalId>,
    stack_addrs: &HashSet<LocalId>,
    borrow_deps: &HashMap<LocalId, HashSet<LocalId>>,
    layouts: &BTreeMap<String, MirTypeLayout>,
    move_params: &HashSet<(String, LocalId)>,
    b_idx: usize,
    s_idx: usize,
    call_dst: LocalId,
    args: &[MirOperand],
    param_idx: usize,
    local: LocalId,
    tag: i64,
    drop_obs: &DropObserveInfo,
) -> bool {
    if call_dst == local {
        return false;
    }
    if !is_local_owned_for_move(caller, local, tag, layouts, stack_addrs, move_params) {
        return false;
    }
    // Reject duplicate operand `f(x, x)` and borrowed-from-`x` sibling `f(x, x.field)`.
    for (j, other) in args.iter().enumerate() {
        if j == param_idx {
            continue;
        }
        if let MirOperand::Local(u) = other {
            if *u == local || borrow_deps.get(u).is_some_and(|deps| deps.contains(&local)) {
                return false;
            }
        }
    }
    if has_live_borrowed_descendant(live_after, local, borrow_deps) {
        return false;
    }
    dead_except_for_releases(caller, cfg, local, tag, b_idx, s_idx, drop_obs)
}

// ---------------------------------------------------------------------------
// T2: CFG-liveness last-use move forwarding (`retain_new` bit 0 -> 0)
// ---------------------------------------------------------------------------

struct StoreMoveCandidate {
    block_idx: usize,
    stmt_idx: usize,
    flags_idx: usize,
    flags: i64,
    local: LocalId,
    tag: i64,
}

fn match_retaining_store(stmt: &MirStmt) -> Option<(MirOperand, Option<MirOperand>, i64, LocalId, usize, i64)> {
    let MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. }) = stmt else {
        return None;
    };
    match (func.as_str(), args.as_slice()) {
        (
            "talqor_intrinsic_obj_store_ptr",
            [recv, _off, MirOperand::ConstInt(tag), MirOperand::Local(val), MirOperand::ConstInt(flags), _chk],
        ) => Some((recv.clone(), None, *tag, *val, 4, *flags)),
        (
            "talqor_intrinsic_typed_list_store_ptr",
            [recv, idx, MirOperand::ConstInt(tag), MirOperand::Local(val), MirOperand::ConstInt(flags), _chk],
        ) => Some((recv.clone(), Some(idx.clone()), *tag, *val, 4, *flags)),
        (
            "talqor_typed_list_push_ptr",
            [recv, MirOperand::ConstInt(tag), MirOperand::Local(val), MirOperand::ConstInt(flags)],
        ) => Some((recv.clone(), None, *tag, *val, 3, *flags)),
        _ => None,
    }
}

fn run_t2_last_use_move_forwarding(
    func: &mut MirFunction,
    layouts: &BTreeMap<String, MirTypeLayout>,
    move_params: &HashSet<(String, LocalId)>,
    call_abis: &ModuleCallAbiMap,
    drop_obs: &DropObserveInfo,
) -> bool {
    let mut any_changed = false;
    loop {
        let cfg = analyze_control_flow(func);
        let dom = DominatorTree::compute(func, &cfg);
        let live = live_after_each_statement(func);
        let stack_addrs = collect_stack_addr_locals(func);
        let borrow_deps = collect_borrowed_dependencies(func, call_abis);

        let mut found: Option<StoreMoveCandidate> = None;
        'outer: for (b_idx, block) in func.blocks.iter().enumerate() {
            for (s_idx, stmt) in block.stmts.iter().enumerate() {
                let Some((recv, idx_op, tag, val, flags_idx, flags)) = match_retaining_store(stmt)
                else {
                    continue;
                };
                if (flags & STORE_FLAG_RETAIN) == 0 {
                    continue;
                }
                if recv == MirOperand::Local(val) || idx_op.as_ref() == Some(&MirOperand::Local(val))
                {
                    continue;
                }
                if !is_local_owned_for_move(func, val, tag, layouts, &stack_addrs, move_params) {
                    continue;
                }
                if let MirOperand::Local(r) = recv {
                    if borrow_deps.get(&r).is_some_and(|deps| deps.contains(&val)) {
                        continue;
                    }
                }
                if has_live_borrowed_descendant(&live[b_idx][s_idx], val, &borrow_deps) {
                    continue;
                }
                if !dead_except_for_releases(func, &cfg, val, tag, b_idx, s_idx, drop_obs) {
                    continue;
                }
                found = Some(StoreMoveCandidate {
                    block_idx: b_idx,
                    stmt_idx: s_idx,
                    flags_idx,
                    flags,
                    local: val,
                    tag,
                });
                break 'outer;
            }
        }

        let Some(cand) = found else {
            break;
        };

        // Clear bit 0 commutatively, preserving bit 1 (`SKIP_RELEASE_OLD`).
        if let MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. }) =
            &mut func.blocks[cand.block_idx].stmts[cand.stmt_idx]
        {
            args[cand.flags_idx] = MirOperand::ConstInt(cand.flags & !STORE_FLAG_RETAIN);
        }

        if let Some(bypassing) =
            clean_moved_locals_plan(func, &cfg, &dom, cand.local, cand.block_idx, cand.stmt_idx)
        {
            func.moved_locals.insert(cand.local);
            for exit_b in bypassing {
                let returns_val = matches!(
                    func.blocks[exit_b as usize].terminator.as_ref(),
                    Some(MirTerminator::Return(MirOperand::Local(r))) if *r == cand.local
                );
                if !returns_val {
                    let dummy = alloc_local(func, "t2_rel", TyKind::Void);
                    let rel = make_arc_call_stmt(
                        dummy,
                        "talqor_arc_release",
                        cand.tag,
                        MirOperand::Local(cand.local),
                    );
                    func.blocks[exit_b as usize].stmts.push(rel);
                }
            }
        } else {
            func.blocks[cand.block_idx]
                .stmts
                .insert(cand.stmt_idx + 1, make_zero_assign(cand.local));
        }

        any_changed = true;
    }
    any_changed
}

// ---------------------------------------------------------------------------
// T3: Post-dominating same-slot destructive take (`Load + Same-Slot Overwrite`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum BaseExpr {
    Local(LocalId),
    Field {
        owner: LocalId,
        offset: i64,
        owner_class: String,
    },
}

impl BaseExpr {
    fn root_local(&self) -> LocalId {
        match *self {
            Self::Local(id) | Self::Field { owner: id, .. } => id,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SlotKind {
    Obj {
        class_name: String,
        offset: i64,
    },
    ListElem {
        idx: SlotIndex,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SlotIndex {
    Const(i64),
    Local(LocalId),
}

impl SlotIndex {
    fn from_operand(op: &MirOperand) -> Option<Self> {
        match *op {
            MirOperand::ConstInt(k) => Some(Self::Const(k)),
            MirOperand::Local(id) => Some(Self::Local(id)),
            _ => None,
        }
    }

    fn local(&self) -> Option<LocalId> {
        match *self {
            Self::Local(id) => Some(id),
            Self::Const(_) => None,
        }
    }
}

struct LoadSite {
    block: usize,
    stmt: usize,
    /// The owning local holding the loaded pointer (`x == load_dst` or 1-hop `x = Use(load_dst)`).
    local: LocalId,
    load_dst: LocalId,
    base_local: LocalId,
    base: BaseExpr,
    base_load_check_nonnull: bool,
    slot: SlotKind,
    tag: i64,
    check_mode: i64,
}

struct StoreSite {
    block: usize,
    stmt: usize,
    base_local: LocalId,
    base: BaseExpr,
    slot: SlotKind,
    tag: i64,
    val: MirOperand,
    flags: i64,
    check_mode: i64,
}

fn concrete_heap_class<'a>(
    ty: &'a TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> Option<&'a str> {
    match ty {
        TyKind::Class(name) => {
            let layout = layouts.get(name)?;
            if layout.is_structure {
                None
            } else {
                Some(name.as_str())
            }
        }
        TyKind::Nullable(inner) => match inner.non_null() {
            TyKind::Class(name) => {
                let layout = layouts.get(name)?;
                if layout.is_structure {
                    None
                } else {
                    Some(name.as_str())
                }
            }
            _ => None,
        },
        _ => None,
    }
}

fn offset_in_inline_struct(class_name: &str, offset: i64, layouts: &BTreeMap<String, MirTypeLayout>) -> bool {
    let Some(layout) = layouts.get(class_name) else {
        return true;
    };
    layout.fields.iter().any(|f| {
        if let MirFieldStorageKind::InlineStruct { byte_size, .. } = f.storage {
            offset >= f.byte_offset && offset < f.byte_offset + byte_size as i64
        } else {
            false
        }
    })
}

fn resolve_base_expr(
    func: &MirFunction,
    local: LocalId,
    layouts: &BTreeMap<String, MirTypeLayout>,
    stack_addrs: &HashSet<LocalId>,
) -> (BaseExpr, bool) {
    if (local as usize) >= func.sig.params.len() {
        // Count ALL assignments (including `local = 0`) so a null overwrite cannot alias (`#71` #3).
        let defs = all_defs(func, local);
        if defs.len() == 1 {
            let (db, di) = defs[0];
            if let MirStmt::Assign(_, MirRValue::RuntimeCall { func: name, args, .. }) =
                &func.blocks[db].stmts[di]
            {
                let parsed = match (name.as_str(), args.as_slice()) {
                    (
                        "talqor_intrinsic_mem_load_i64",
                        [MirOperand::Local(owner), MirOperand::ConstInt(off), MirOperand::ConstInt(chk)],
                    ) => Some((*owner, *off, *chk)),
                    (
                        "talqor_intrinsic_obj_load_ptr",
                        [MirOperand::Local(owner), MirOperand::ConstInt(off), _, MirOperand::ConstInt(chk)],
                    ) => Some((*owner, *off, *chk)),
                    _ => None,
                };
                if let Some((owner, offset, chk)) = parsed {
                    if !stack_addrs.contains(&owner) {
                        if let Some(cls) =
                            concrete_heap_class(&func.locals[owner as usize].ty, layouts)
                        {
                            if !offset_in_inline_struct(cls, offset, layouts) {
                                return (
                                    BaseExpr::Field {
                                        owner,
                                        offset,
                                        owner_class: cls.to_string(),
                                    },
                                    matches!(chk, 0 | 1),
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    (BaseExpr::Local(local), false)
}

fn match_load_site(
    func: &MirFunction,
    b_idx: usize,
    s_idx: usize,
    layouts: &BTreeMap<String, MirTypeLayout>,
    stack_addrs: &HashSet<LocalId>,
) -> Option<LoadSite> {
    let MirStmt::Assign(dst, MirRValue::RuntimeCall { func: name, args, .. }) =
        &func.blocks[b_idx].stmts[s_idx]
    else {
        return None;
    };
    let (base_local, slot, tag, check_mode) = match (name.as_str(), args.as_slice()) {
        (
            "talqor_intrinsic_obj_load_ptr",
            [MirOperand::Local(base), MirOperand::ConstInt(off), MirOperand::ConstInt(tag), MirOperand::ConstInt(chk)],
        ) => {
            if stack_addrs.contains(base) {
                return None;
            }
            let cls = concrete_heap_class(&func.locals[*base as usize].ty, layouts)?;
            if offset_in_inline_struct(cls, *off, layouts) {
                return None;
            }
            (
                *base,
                SlotKind::Obj {
                    class_name: cls.to_string(),
                    offset: *off,
                },
                *tag,
                *chk,
            )
        }
        (
            "talqor_intrinsic_typed_list_load_ptr",
            [MirOperand::Local(base), idx_op, MirOperand::ConstInt(tag), MirOperand::ConstInt(chk)],
        ) => {
            if stack_addrs.contains(base) {
                return None;
            }
            let idx = SlotIndex::from_operand(idx_op)?;
            (*base, SlotKind::ListElem { idx }, *tag, *chk)
        }
        _ => return None,
    };

    // Allow direct `x = LoadPtr` or 1-hop `t = LoadPtr; x = Use(t)` where `t` is dead/moved.
    let mut local = *dst;
    if func.moved_locals.contains(dst) {
        if let Some(MirStmt::Assign(next_dst, MirRValue::Use(MirOperand::Local(src)))) =
            func.blocks[b_idx].stmts.get(s_idx + 1)
        {
            if src == dst && *next_dst != *dst && non_zero_defs(func, *dst).len() == 1 {
                let other_uses = count_local_uses(func, *dst);
                if other_uses == 1 {
                    local = *next_dst;
                }
            }
        }
    }

    if managed_tag(&func.locals.get(local as usize)?.ty, layouts) != Some(tag) {
        return None;
    }
    if stack_addrs.contains(&local) || local == base_local || slot_uses_local(&slot, local) {
        return None;
    }
    let (base, base_load_check_nonnull) = resolve_base_expr(func, base_local, layouts, stack_addrs);
    if base.root_local() == local {
        return None;
    }
    Some(LoadSite {
        block: b_idx,
        stmt: s_idx,
        local,
        load_dst: *dst,
        base_local,
        base,
        base_load_check_nonnull,
        slot,
        tag,
        check_mode,
    })
}

fn match_store_site(
    func: &MirFunction,
    b_idx: usize,
    s_idx: usize,
    layouts: &BTreeMap<String, MirTypeLayout>,
    stack_addrs: &HashSet<LocalId>,
) -> Option<StoreSite> {
    let MirStmt::Assign(_, MirRValue::RuntimeCall { func: name, args, .. }) =
        &func.blocks[b_idx].stmts[s_idx]
    else {
        return None;
    };
    let (base_local, slot, tag, val, flags, check_mode) = match (name.as_str(), args.as_slice()) {
        (
            "talqor_intrinsic_obj_store_ptr",
            [MirOperand::Local(base), MirOperand::ConstInt(off), MirOperand::ConstInt(tag), val, MirOperand::ConstInt(flags), MirOperand::ConstInt(chk)],
        ) => {
            if stack_addrs.contains(base) {
                return None;
            }
            let cls = concrete_heap_class(&func.locals[*base as usize].ty, layouts)?;
            if offset_in_inline_struct(cls, *off, layouts) {
                return None;
            }
            (
                *base,
                SlotKind::Obj {
                    class_name: cls.to_string(),
                    offset: *off,
                },
                *tag,
                val.clone(),
                *flags,
                *chk,
            )
        }
        (
            "talqor_intrinsic_typed_list_store_ptr",
            [MirOperand::Local(base), idx_op, MirOperand::ConstInt(tag), val, MirOperand::ConstInt(flags), MirOperand::ConstInt(chk)],
        ) => {
            if stack_addrs.contains(base) {
                return None;
            }
            let idx = SlotIndex::from_operand(idx_op)?;
            (*base, SlotKind::ListElem { idx }, *tag, val.clone(), *flags, *chk)
        }
        _ => return None,
    };
    if (flags & STORE_FLAG_SKIP_OLD) != 0 {
        return None;
    }
    let (base, _) = resolve_base_expr(func, base_local, layouts, stack_addrs);
    Some(StoreSite {
        block: b_idx,
        stmt: s_idx,
        base_local,
        base,
        slot,
        tag,
        val,
        flags,
        check_mode,
    })
}

fn slot_uses_local(slot: &SlotKind, local: LocalId) -> bool {
    match slot {
        SlotKind::Obj { .. } => false,
        SlotKind::ListElem { idx } => idx.local() == Some(local),
    }
}

fn count_local_uses(func: &MirFunction, local: LocalId) -> usize {
    let mut count = 0usize;
    for block in &func.blocks {
        for MirStmt::Assign(_, rvalue) in &block.stmts {
            if locals_used_in_rvalue(rvalue).contains(&local) {
                count += 1;
            }
        }
        if block
            .terminator
            .as_ref()
            .is_some_and(|t| locals_used_in_terminator(t).contains(&local))
        {
            count += 1;
        }
    }
    count
}

fn obj_write_may_alias_class_field(
    func: &MirFunction,
    store_base: &MirOperand,
    store_off: &MirOperand,
    target_class: &str,
    target_off: i64,
    layouts: &BTreeMap<String, MirTypeLayout>,
    stack_addrs: &HashSet<LocalId>,
) -> bool {
    let (MirOperand::Local(sb), MirOperand::ConstInt(so)) = (store_base, store_off) else {
        return true;
    };
    if stack_addrs.contains(sb) {
        return true;
    }
    let Some(scls) = concrete_heap_class(&func.locals[*sb as usize].ty, layouts) else {
        return true;
    };
    if offset_in_inline_struct(scls, *so, layouts) {
        return true;
    }
    scls == target_class && so.abs_diff(target_off) < 8
}

fn stmt_preserves_slot_and_base(
    func: &MirFunction,
    stmt: &MirStmt,
    load: &LoadSite,
    store: &StoreSite,
    layouts: &BTreeMap<String, MirTypeLayout>,
    stack_addrs: &HashSet<LocalId>,
) -> bool {
    let MirStmt::Assign(dst, rvalue) = stmt;
    if *dst == load.local
        && load.local != load.load_dst
        && matches!(rvalue, MirRValue::Use(MirOperand::Local(s)) if *s == load.load_dst)
    {
        return true;
    }
    if *dst == load.local || *dst == load.load_dst || *dst == load.base.root_local() {
        return false;
    }
    if let SlotKind::ListElem { idx } = &load.slot {
        if idx.local() == Some(*dst) {
            return false;
        }
    }
    if *dst == load.base_local {
        return false;
    }
    if *dst == store.base_local && store.base_local != load.base_local {
        // Allowed only when `store.base_local` is reloaded from the exact same `BaseExpr::Field`.
        if let BaseExpr::Field { owner, offset, .. } = &load.base {
            let is_same_reload = matches!(
                rvalue,
                MirRValue::RuntimeCall { func: name, args, .. }
                    if matches!(
                        (name.as_str(), args.as_slice()),
                        (
                            "talqor_intrinsic_mem_load_i64",
                            [MirOperand::Local(o), MirOperand::ConstInt(off), _]
                        ) | (
                            "talqor_intrinsic_obj_load_ptr",
                            [MirOperand::Local(o), MirOperand::ConstInt(off), _, _]
                        ) if *o == *owner && *off == *offset
                    )
            );
            if !is_same_reload {
                return false;
            }
        } else {
            return false;
        }
    }

    match rvalue {
        MirRValue::Use(_)
        | MirRValue::BinaryOp(..)
        | MirRValue::UnaryOp(..)
        | MirRValue::FuncAddr(_)
        | MirRValue::StringLit(_)
        | MirRValue::ImmortalStringLit(_) => true,
        MirRValue::RuntimeCall {
            func: name, args, ..
        } => {
            if name == "talqor_arc_retain" {
                return true;
            }
            if matches!(
                classify_runtime_call(name),
                RuntimeEffect::Pure | RuntimeEffect::ReadOnly
            ) {
                return true;
            }
            match name.as_str() {
                "talqor_intrinsic_obj_store_ptr"
                | "talqor_intrinsic_mem_store_i64"
                | "talqor_intrinsic_mem_store_f64"
                    if args.len() >= 2 =>
                {
                    if let BaseExpr::Field {
                        owner_class,
                        offset,
                        ..
                    } = &load.base
                    {
                        if obj_write_may_alias_class_field(
                            func,
                            &args[0],
                            &args[1],
                            owner_class,
                            *offset,
                            layouts,
                            stack_addrs,
                        ) {
                            return false;
                        }
                    }
                    match &load.slot {
                        SlotKind::ListElem { .. } => true,
                        SlotKind::Obj { class_name, offset } => !obj_write_may_alias_class_field(
                            func,
                            &args[0],
                            &args[1],
                            class_name,
                            *offset,
                            layouts,
                            stack_addrs,
                        ),
                    }
                }
                "talqor_intrinsic_typed_list_store_ptr"
                | "talqor_intrinsic_typed_list_store_i64"
                | "talqor_intrinsic_typed_list_store_f64" => matches!(load.slot, SlotKind::Obj { .. }),
                _ => false,
            }
        }
        _ => false,
    }
}

fn stmt_is_borrow_only_use_of(stmt: &MirStmt, local: LocalId) -> bool {
    let MirStmt::Assign(_, rvalue) = stmt;
    match rvalue {
        MirRValue::BinaryOp(BinaryOp::Eq | BinaryOp::Ne | BinaryOp::StrictEq, _, _, _) => true,
        MirRValue::RuntimeCall {
            func: name, args, ..
        } => {
            let sole_recv = args.first() == Some(&MirOperand::Local(local))
                && !args[1..].iter().any(|a| *a == MirOperand::Local(local));
            sole_recv
                && matches!(
                    name.as_str(),
                    "talqor_intrinsic_mem_load_i64"
                        | "talqor_intrinsic_mem_load_f64"
                        | "talqor_intrinsic_obj_load_ptr"
                        | "talqor_intrinsic_typed_list_load_i64"
                        | "talqor_intrinsic_typed_list_load_f64"
                        | "talqor_intrinsic_typed_list_load_ptr"
                        | "talqor_intrinsic_list_len_known"
                        | "talqor_list_len"
                        | "talqor_intrinsic_vector_len_known"
                        | "talqor_vec_len"
                        | "talqor_str_len"
                        | "talqor_str_byte_len"
                )
        }
        _ => false,
    }
}

fn is_consuming_store_of(stmt: &MirStmt, local: LocalId, expected_tag: i64) -> bool {
    let MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. }) = stmt else {
        return false;
    };
    matches!(
        (func.as_str(), args.as_slice()),
        (
            "talqor_intrinsic_obj_store_ptr" | "talqor_intrinsic_typed_list_store_ptr",
            [recv, _, MirOperand::ConstInt(tag), MirOperand::Local(v), MirOperand::ConstInt(flags), _]
        ) if *v == local && *tag == expected_tag && (*flags & STORE_FLAG_RETAIN) == 0 && *recv != MirOperand::Local(local)
    )
}

fn is_non_trapping_intervening_for_split(
    func: &MirFunction,
    stmt: &MirStmt,
    forbidden_locals: &[LocalId],
    live_after_store: &HashSet<LocalId>,
    already_deref_nonnull: &HashSet<LocalId>,
) -> bool {
    let MirStmt::Assign(dst, rvalue) = stmt;
    if forbidden_locals.contains(dst) {
        return false;
    }
    if live_after_store.contains(dst) {
        return false;
    }
    // Never duplicate a statement defining an unmoved ARC-managed local.
    let is_unmoved_ptr = func.locals[*dst as usize].ty.is_pointer() && !func.moved_locals.contains(dst);
    if is_unmoved_ptr {
        return false;
    }
    match rvalue {
        MirRValue::Use(_) | MirRValue::UnaryOp(..) => true,
        MirRValue::BinaryOp(op, left, right, ty) => match op {
            BinaryOp::Div | BinaryOp::Mod => {
                *ty == TyKind::Float64
                    || is_safe_const_int_div_mod(*op, const_int_op(left), const_int_op(right))
            }
            _ => true,
        },
        MirRValue::RuntimeCall {
            func: name, args, ..
        } => match (name.as_str(), args.as_slice()) {
            (
                "talqor_intrinsic_mem_load_i64" | "talqor_intrinsic_mem_load_f64",
                [MirOperand::Local(base), MirOperand::ConstInt(_), MirOperand::ConstInt(chk)],
            ) => *chk == 0 || already_deref_nonnull.contains(base),
            _ => false,
        },
        _ => false,
    }
}

fn rewrite_load_to_unretained(func: &mut MirFunction, load: &LoadSite) {
    if let MirStmt::Assign(
        _,
        MirRValue::RuntimeCall {
            func: callee,
            args,
            arg_types,
            ret_ty,
        },
    ) = &mut func.blocks[load.block].stmts[load.stmt]
    {
        if callee == "talqor_intrinsic_obj_load_ptr" && args.len() == 4 {
            let base = args[0].clone();
            let off = args[1].clone();
            let chk = args[3].clone();
            *callee = "talqor_intrinsic_mem_load_i64".to_string();
            *args = vec![base, off, chk];
            *arg_types = vec![TyKind::Int64, TyKind::Int64, TyKind::Int64];
            *ret_ty = TyKind::Int64;
        } else if callee == "talqor_intrinsic_typed_list_load_ptr" && args.len() == 4 {
            let list = args[0].clone();
            let idx = args[1].clone();
            let chk = args[3].clone();
            *callee = "talqor_intrinsic_typed_list_load_i64".to_string();
            *args = vec![list, idx, chk];
            *arg_types = vec![TyKind::Int64, TyKind::Int64, TyKind::Int64];
            *ret_ty = TyKind::Int64;
        }
    }
}

fn set_store_skip_old_flag(stmt: &mut MirStmt) {
    if let MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. }) = stmt {
        if let Some(MirOperand::ConstInt(flags)) = args.get_mut(4) {
            *flags |= STORE_FLAG_SKIP_OLD;
        }
    }
}

fn remove_bypassing_releases(func: &mut MirFunction, sites: &[(usize, usize)]) {
    let mut by_block: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for &(b, s) in sites {
        by_block.entry(b).or_default().push(s);
    }
    for (b, mut idxs) in by_block {
        idxs.sort_unstable();
        idxs.dedup();
        for s in idxs.into_iter().rev() {
            func.blocks[b].stmts.remove(s);
        }
    }
}

fn run_t3_destructive_take(
    func: &mut MirFunction,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> bool {
    let mut any_changed = false;
    // Locals promoted by `Case 3-A` remain pinned by their backing slot until their
    // overwriting store and transition directly to `+1` owned there (allowing chained
    // takes such as `pop_disk_from`'s `top` -> `top.next`, `#71` #2).
    let mut t3_pinned_locals: HashSet<LocalId> = HashSet::new();
    loop {
        let cfg = analyze_control_flow(func);
        let dom = DominatorTree::compute(func, &cfg);
        let live = live_after_each_statement(func);
        let stack_addrs = collect_stack_addr_locals(func);

        let mut loads = Vec::new();
        let mut stores = Vec::new();
        for b_idx in 0..func.blocks.len() {
            for s_idx in 0..func.blocks[b_idx].stmts.len() {
                if let Some(l) = match_load_site(func, b_idx, s_idx, layouts, &stack_addrs) {
                    loads.push(l);
                }
                if let Some(s) = match_store_site(func, b_idx, s_idx, layouts, &stack_addrs) {
                    stores.push(s);
                }
            }
        }

        let mut applied = false;
        'pairs: for load in &loads {
            // `load.local` must be a single-def non-parameter local (plus optional `= 0`).
            if (load.local as usize) < func.sig.params.len() {
                continue;
            }
            let defs = non_zero_defs(func, load.local);
            if defs.len() != 1 {
                continue;
            }
            let (def_b, def_s) = defs[0];
            if def_b != load.block {
                continue;
            }
            let expected_def_s = if load.local == load.load_dst {
                load.stmt
            } else {
                load.stmt + 1
            };
            if def_s != expected_def_s {
                continue;
            }

            // Root base must be pinned (unassigned param, non-moved local, or a single-def
            // `Case 3-A`-promoted local with zero explicit releases, `#71` #2).
            let root = load.base.root_local();
            let root_is_t3_pinned = t3_pinned_locals.contains(&root)
                && all_defs(func, root).len() == 1
                && all_release_sites(func, root).is_empty();
            let root_pinned = ((root as usize) < func.sig.params.len()
                && all_defs(func, root).is_empty())
                || !func.moved_locals.contains(&root)
                || root_is_t3_pinned;
            if !root_pinned {
                continue;
            }

            for store in &stores {
                if store.tag != load.tag || store.base != load.base || store.slot != load.slot {
                    continue;
                }
                if store.block == load.block {
                    if store.stmt <= def_s {
                        continue;
                    }
                } else if !dom.dominates(load.block as BlockId, store.block as BlockId) {
                    continue;
                }

                // Store cannot overwrite its own slot with the loaded local while consuming it
                // directly without an intervening move; reject `x` as `store.val` when moved.
                if store.val == MirOperand::Local(load.local) {
                    continue;
                }
                if root_is_t3_pinned
                    && (store.flags & STORE_FLAG_RETAIN) == 0
                    && store.val == MirOperand::Local(root)
                {
                    continue;
                }

                let (between, end_loops) =
                    blocks_strictly_between(&cfg, load.block as BlockId, store.block as BlockId);
                if end_loops {
                    continue;
                }

                // Verify every statement strictly between `L` and `S` preserves slot/base,
                // and collect any consuming store `S_dst` of `load.local` in `store.block`.
                let mut slot_ok = true;
                let mut consuming_in_store_block: Vec<usize> = Vec::new();
                let mut check_stmt = |b: usize, s: usize, in_store_blk: bool| -> bool {
                    let st = &func.blocks[b].stmts[s];
                    if !stmt_preserves_slot_and_base(func, st, load, store, layouts, &stack_addrs) {
                        return false;
                    }
                    let MirStmt::Assign(_, rv) = st;
                    if root_is_t3_pinned {
                        if let MirRValue::RuntimeCall { func: n, args, .. } = rv {
                            let consumes_root = matches!(
                                (n.as_str(), args.as_slice()),
                                (
                                    "talqor_intrinsic_obj_store_ptr"
                                        | "talqor_intrinsic_typed_list_store_ptr",
                                    [_, _, _, MirOperand::Local(v), MirOperand::ConstInt(f), _]
                                ) if *v == root && (*f & STORE_FLAG_RETAIN) == 0
                            );
                            if consumes_root {
                                return false;
                            }
                        }
                    }
                    if locals_used_in_rvalue(rv).contains(&load.local) {
                        if in_store_blk && is_consuming_store_of(st, load.local, load.tag) {
                            consuming_in_store_block.push(s);
                        } else if !stmt_is_borrow_only_use_of(st, load.local) {
                            return false;
                        }
                    }
                    true
                };

                if load.block == store.block {
                    for s in (load.stmt + 1)..store.stmt {
                        if !check_stmt(load.block, s, true) {
                            slot_ok = false;
                            break;
                        }
                    }
                } else {
                    for s in (load.stmt + 1)..func.blocks[load.block].stmts.len() {
                        if !check_stmt(load.block, s, false) {
                            slot_ok = false;
                            break;
                        }
                    }
                    if slot_ok {
                        'mid: for &mb in &between {
                            for s in 0..func.blocks[mb as usize].stmts.len() {
                                if !check_stmt(mb as usize, s, false) {
                                    slot_ok = false;
                                    break 'mid;
                                }
                            }
                        }
                    }
                    if slot_ok {
                        for s in 0..store.stmt {
                            if !check_stmt(store.block, s, true) {
                                slot_ok = false;
                                break;
                            }
                        }
                    }
                }
                if !slot_ok || consuming_in_store_block.len() > 1 {
                    continue;
                }

                // Collect bypassing blocks/exits (reachable from `load.block` without hitting `store.block`).
                let (bypassing_exits, post_s_exits) = classify_exits_around_site(
                    func,
                    &cfg,
                    load.block as BlockId,
                    store.block as BlockId,
                );
                if !bypassing_exits.is_disjoint(&post_s_exits) {
                    continue;
                }
                let bypassing_blocks =
                    collect_bypassing_blocks(&cfg, load.block as BlockId, store.block as BlockId);

                // Validate all uses of `load.local` on bypassing blocks (only borrow-only uses
                // plus, in Case 3-B, explicit `talqor_arc_release`s on bypassing exits).
                let mut bypassing_ok = true;
                for &bb in &bypassing_blocks {
                    let start_s = if bb as usize == load.block {
                        def_s + 1
                    } else {
                        0
                    };
                    let blk = &func.blocks[bb as usize];
                    for stmt in &blk.stmts[start_s..] {
                        let MirStmt::Assign(_, rv) = stmt;
                        if locals_used_in_rvalue(rv).contains(&load.local) {
                            let is_rel = matches!(
                                arc_rt_call(stmt, "talqor_arc_release"),
                                Some((_, t, rl)) if t == load.tag && rl == load.local
                            );
                            if !is_rel && !stmt_is_borrow_only_use_of(stmt, load.local) {
                                bypassing_ok = false;
                                break;
                            }
                        }
                    }
                    if !bypassing_ok {
                        break;
                    }
                    if blk
                        .terminator
                        .as_ref()
                        .is_some_and(|t| locals_used_in_terminator(t).contains(&load.local))
                    {
                        bypassing_ok = false;
                        break;
                    }
                }
                if !bypassing_ok {
                    continue;
                }

                let rel_sites = all_release_sites(func, load.local);

                // Case 3-A: zero consuming uses before `S`, `load.local` is unmoved and has 0 releases.
                if consuming_in_store_block.is_empty()
                    && !func.moved_locals.contains(&load.local)
                    && rel_sites.is_empty()
                {
                    rewrite_load_to_unretained(func, load);
                    set_store_skip_old_flag(&mut func.blocks[store.block].stmts[store.stmt]);
                    func.moved_locals.insert(load.local);
                    t3_pinned_locals.insert(load.local);
                    for exit_b in post_s_exits {
                        let returns_x = matches!(
                            func.blocks[exit_b as usize].terminator.as_ref(),
                            Some(MirTerminator::Return(MirOperand::Local(r))) if *r == load.local
                        );
                        if !returns_x {
                            let dummy = alloc_local(func, "t3_rel", TyKind::Void);
                            let rel = make_arc_call_stmt(
                                dummy,
                                "talqor_arc_release",
                                load.tag,
                                MirOperand::Local(load.local),
                            );
                            func.blocks[exit_b as usize].stmts.push(rel);
                        }
                    }
                    applied = true;
                    break 'pairs;
                }

                // Case 3-B: single move store `S_dst` in `store.block` before `S`.
                if consuming_in_store_block.len() == 1 && func.moved_locals.contains(&load.local) {
                    let i_dst = consuming_in_store_block[0];
                    if live[store.block][i_dst].contains(&load.local) {
                        continue;
                    }
                    // Every explicit release of `load.local` must live in a bypassing block
                    // (strictly distinct from `store.block`) with matching tag.
                    if rel_sites.iter().any(|&(rb, _, rt)| {
                        rt != load.tag
                            || rb == store.block
                            || rb == load.block
                            || !bypassing_blocks.contains(&(rb as BlockId))
                    }) {
                        continue;
                    }
                    let bypass_rel_pairs: Vec<(usize, usize)> =
                        rel_sites.iter().map(|&(rb, rs, _)| (rb, rs)).collect();

                    // Subcase 3-B1: hoist `S` ahead of non-trapping `TypedListStorePtr` `S_dst`.
                    let dst_is_typed_list = matches!(
                        &func.blocks[store.block].stmts[i_dst],
                        MirStmt::Assign(_, MirRValue::RuntimeCall { func: n, .. })
                            if n == "talqor_intrinsic_typed_list_store_ptr"
                    );
                    let store_is_obj = matches!(store.slot, SlotKind::Obj { .. });
                    if dst_is_typed_list
                        && store_is_obj
                        && store.base_local == load.base_local
                        && (store.check_mode == 0 || store.check_mode == load.check_mode)
                        && i_dst + 1 == store.stmt
                    {
                        let MirStmt::Assign(_, dst_rv) = &func.blocks[store.block].stmts[i_dst];
                        let dst_uses = locals_used_in_rvalue(dst_rv);
                        let store_consumes_dst_op = (store.flags & STORE_FLAG_RETAIN) == 0
                            && matches!(store.val, MirOperand::Local(v) if dst_uses.contains(&v));
                        let MirStmt::Assign(dst_target, _) = &func.blocks[store.block].stmts[i_dst];
                        let MirStmt::Assign(_, store_rv) =
                            &func.blocks[store.block].stmts[store.stmt];
                        let store_depends_on_dst =
                            locals_used_in_rvalue(store_rv).contains(dst_target);

                        if !store_consumes_dst_op && !store_depends_on_dst {
                            rewrite_load_to_unretained(func, load);
                            let mut s_stmt = func.blocks[store.block].stmts.remove(store.stmt);
                            set_store_skip_old_flag(&mut s_stmt);
                            func.blocks[store.block].stmts.insert(i_dst, s_stmt);
                            remove_bypassing_releases(func, &bypass_rel_pairs);
                            applied = true;
                            break 'pairs;
                        }
                    }

                    // Subcase 3-B2: split `old_dst` release of `ObjStorePtr` `S_dst` after `S`.
                    let parsed_dst_obj = match &func.blocks[store.block].stmts[i_dst] {
                        MirStmt::Assign(
                            dst_res,
                            MirRValue::RuntimeCall {
                                func: n, args, ..
                            },
                        ) if n == "talqor_intrinsic_obj_store_ptr" => match args.as_slice() {
                            [
                                MirOperand::Local(bd),
                                MirOperand::ConstInt(off_d),
                                MirOperand::ConstInt(tag_d),
                                MirOperand::Local(vx),
                                MirOperand::ConstInt(flags_d),
                                MirOperand::ConstInt(check_d),
                            ] if *vx == load.local
                                && *tag_d == load.tag
                                && (*flags_d & STORE_FLAG_RETAIN) == 0
                                && (*flags_d & STORE_FLAG_SKIP_OLD) == 0
                                && *check_d >= 0
                                && *bd != load.local =>
                            {
                                Some((*dst_res, *bd, *off_d, *tag_d, *flags_d, *check_d))
                            }
                            _ => None,
                        },
                        _ => None,
                    };

                    if let Some((dst_res, bd, off_d, tag_d, flags_d, check_d)) = parsed_dst_obj {
                        let mut already_deref = HashSet::new();
                        match &load.base {
                            BaseExpr::Field { .. } if load.base_load_check_nonnull => {
                                already_deref.insert(load.base.root_local());
                            }
                            BaseExpr::Local(_)
                                if matches!(load.slot, SlotKind::Obj { .. })
                                    && matches!(load.check_mode, 0 | 1) =>
                            {
                                already_deref.insert(load.base.root_local());
                            }
                            _ => {}
                        }
                        let forbidden = [load.local, load.load_dst, bd];
                        let intervening_ok = ((i_dst + 1)..store.stmt).all(|k| {
                            is_non_trapping_intervening_for_split(
                                func,
                                &func.blocks[store.block].stmts[k],
                                &forbidden,
                                &live[store.block][store.stmt],
                                &already_deref,
                            )
                        });
                        if intervening_ok {
                            rewrite_load_to_unretained(func, load);
                            apply_split_old_dst_release(
                                func,
                                store.block,
                                i_dst,
                                store.stmt,
                                dst_res,
                                bd,
                                off_d,
                                tag_d,
                                load.local,
                                flags_d,
                                check_d,
                            );
                            remove_bypassing_releases(func, &bypass_rel_pairs);
                            applied = true;
                            break 'pairs;
                        }
                    }
                }
            }
        }

        if !applied {
            break;
        }
        any_changed = true;
    }
    any_changed
}

fn collect_bypassing_blocks(
    cfg: &ControlFlowInfo,
    start: BlockId,
    barrier: BlockId,
) -> BTreeSet<BlockId> {
    let mut visited = BTreeSet::new();
    if start == barrier {
        return visited;
    }
    let mut queue = VecDeque::new();
    visited.insert(start);
    queue.push_back(start);
    while let Some(cur) = queue.pop_front() {
        for &succ in cfg.successors(cur) {
            if succ != barrier && visited.insert(succ) {
                queue.push_back(succ);
            }
        }
    }
    visited
}

#[allow(clippy::too_many_arguments)]
fn apply_split_old_dst_release(
    func: &mut MirFunction,
    sb: usize,
    i_dst: usize,
    si: usize,
    dst_res: LocalId,
    bd: LocalId,
    off_d: i64,
    tag_d: i64,
    x_local: LocalId,
    flags_d: i64,
    check_d: i64,
) {
    let orig_term = func.blocks[sb].terminator.take();
    let tail: Vec<MirStmt> = func.blocks[sb].stmts.drain((si + 1)..).collect();
    let orig_s = func.blocks[sb].stmts.pop().expect("store stmt at si");
    let intervening: Vec<MirStmt> = func.blocks[sb].stmts.drain((i_dst + 1)..).collect();
    let _orig_dst = func.blocks[sb].stmts.pop().expect("dst store stmt at i_dst");

    let mut skip_s = orig_s.clone();
    set_store_skip_old_flag(&mut skip_s);

    let old_dst = alloc_local(func, "t3_old", TyKind::Int64);
    let has_old = alloc_local(func, "t3_has_old", TyKind::Bool);
    let rel_dummy = alloc_local(func, "t3_rel_old", TyKind::Void);

    let load_old_stmt = MirStmt::Assign(
        old_dst,
        MirRValue::RuntimeCall {
            func: "talqor_intrinsic_mem_load_i64".to_string(),
            args: vec![
                MirOperand::Local(bd),
                MirOperand::ConstInt(off_d),
                // Preserve `check_d == 1` trap-on-null semantics before the store;
                // `check_d == 0` is already unchecked and `check_d >= 2` sits in `ok_bb`.
                MirOperand::ConstInt(if check_d == 1 { 1 } else { 0 }),
            ],
            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
            ret_ty: TyKind::Int64,
        },
    );
    let dst_store_no_rel = MirStmt::Assign(
        dst_res,
        MirRValue::RuntimeCall {
            func: "talqor_intrinsic_obj_store_ptr".to_string(),
            args: vec![
                MirOperand::Local(bd),
                MirOperand::ConstInt(off_d),
                MirOperand::ConstInt(tag_d),
                MirOperand::Local(x_local),
                MirOperand::ConstInt(flags_d | STORE_FLAG_SKIP_OLD),
                MirOperand::ConstInt(0),
            ],
            arg_types: vec![
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
            ],
            ret_ty: TyKind::Void,
        },
    );
    let cmp_old_stmt = MirStmt::Assign(
        has_old,
        MirRValue::BinaryOp(
            BinaryOp::Ne,
            MirOperand::Local(old_dst),
            MirOperand::ConstInt(0),
            TyKind::Bool,
        ),
    );
    let rel_old_stmt = make_arc_call_stmt(
        rel_dummy,
        "talqor_arc_release",
        tag_d,
        MirOperand::Local(old_dst),
    );

    if check_d == 0 || check_d == 1 {
        let rel_bb = func.blocks.len() as BlockId;
        let cont_bb = rel_bb + 1;
        func.blocks[sb].stmts.push(load_old_stmt);
        func.blocks[sb].stmts.push(dst_store_no_rel);
        func.blocks[sb].stmts.extend(intervening);
        func.blocks[sb].stmts.push(skip_s);
        func.blocks[sb].stmts.push(cmp_old_stmt);
        func.blocks[sb].terminator = Some(MirTerminator::Branch {
            cond: MirOperand::Local(has_old),
            then_block: rel_bb,
            else_block: cont_bb,
        });
        func.blocks.push(MirBlock {
            id: rel_bb,
            stmts: vec![rel_old_stmt],
            terminator: Some(MirTerminator::Goto(cont_bb)),
        });
        func.blocks.push(MirBlock {
            id: cont_bb,
            stmts: tail,
            terminator: orig_term,
        });
    } else {
        let is_null = alloc_local(func, "t3_is_null", TyKind::Bool);
        let err_dummy = alloc_local(func, "t3_null_err", TyKind::Void);
        let null_bb = func.blocks.len() as BlockId;
        let ok_bb = null_bb + 1;
        let rel_bb = null_bb + 2;
        let cont_bb = null_bb + 3;

        func.blocks[sb].stmts.push(MirStmt::Assign(
            is_null,
            MirRValue::BinaryOp(
                BinaryOp::Eq,
                MirOperand::Local(bd),
                MirOperand::ConstInt(0),
                TyKind::Bool,
            ),
        ));
        func.blocks[sb].terminator = Some(MirTerminator::Branch {
            cond: MirOperand::Local(is_null),
            then_block: null_bb,
            else_block: ok_bb,
        });

        let mut null_stmts = vec![MirStmt::Assign(
            err_dummy,
            MirRValue::RuntimeCall {
                func: "talqor_null_obj_error".to_string(),
                args: Vec::new(),
                arg_types: Vec::new(),
                ret_ty: TyKind::Void,
            },
        )];
        null_stmts.extend(intervening.iter().cloned());
        null_stmts.push(orig_s);
        func.blocks.push(MirBlock {
            id: null_bb,
            stmts: null_stmts,
            terminator: Some(MirTerminator::Goto(cont_bb)),
        });

        let mut ok_stmts = vec![load_old_stmt, dst_store_no_rel];
        ok_stmts.extend(intervening);
        ok_stmts.push(skip_s);
        ok_stmts.push(cmp_old_stmt);
        func.blocks.push(MirBlock {
            id: ok_bb,
            stmts: ok_stmts,
            terminator: Some(MirTerminator::Branch {
                cond: MirOperand::Local(has_old),
                then_block: rel_bb,
                else_block: cont_bb,
            }),
        });

        func.blocks.push(MirBlock {
            id: rel_bb,
            stmts: vec![rel_old_stmt],
            terminator: Some(MirTerminator::Goto(cont_bb)),
        });

        func.blocks.push(MirBlock {
            id: cont_bb,
            stmts: tail,
            terminator: orig_term,
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::mid::MidFunction;
    use crate::mir::opt::verify_module;
    use crate::mir::{MirFieldLayout, MirFuncSig};
    use crate::runtime::{META_MAY_CYCLE, TAG_INT, TAG_LIST, TAG_OBJECT};

    fn local(id: LocalId, name: &str, ty: TyKind) -> MirLocal {
        MirLocal {
            id,
            name: name.to_string(),
            ty,
        }
    }

    fn towers_layouts() -> BTreeMap<String, MirTypeLayout> {
        let disk_ty = TyKind::Class("TowersDisk".to_string());
        let piles_ty = TyKind::list_of(TyKind::nullable(disk_ty.clone()));
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "TowersDisk".to_string(),
            MirTypeLayout {
                name: "TowersDisk".to_string(),
                type_id: 1,
                is_structure: false,
                header_bytes: 24,
                num_slots: 2,
                byte_size: 40,
                flags: META_MAY_CYCLE,
                slot_tags: vec![TAG_INT, TAG_OBJECT],
                fields: vec![
                    MirFieldLayout {
                        name: "size".to_string(),
                        ty: TyKind::Int64,
                        field_idx: 0,
                        slot_offset: 0,
                        num_slots: 1,
                        byte_offset: 24,
                        storage: MirFieldStorageKind::ScalarI64,
                    },
                    MirFieldLayout {
                        name: "next".to_string(),
                        ty: TyKind::nullable(disk_ty),
                        field_idx: 1,
                        slot_offset: 1,
                        num_slots: 1,
                        byte_offset: 32,
                        storage: MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
                    },
                ],
            },
        );
        layouts.insert(
            "Towers".to_string(),
            MirTypeLayout {
                name: "Towers".to_string(),
                type_id: 2,
                is_structure: false,
                header_bytes: 24,
                num_slots: 1,
                byte_size: 32,
                flags: 0,
                slot_tags: vec![TAG_LIST],
                fields: vec![MirFieldLayout {
                    name: "piles".to_string(),
                    ty: piles_ty,
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 1,
                    byte_offset: 24,
                    storage: MirFieldStorageKind::ArcPtr { tag: TAG_LIST },
                }],
            },
        );
        layouts
    }

    #[test]
    fn towers_push_and_pop_eliminate_hot_retains_and_releases() {
        let disk_ty = TyKind::Class("TowersDisk".to_string());
        let opt_disk_ty = TyKind::nullable(disk_ty.clone());
        let towers_ty = TyKind::Class("Towers".to_string());
        let piles_ty = TyKind::list_of(opt_disk_ty.clone());

        let push_disk = MirFunction {
            name: "Towers__push_disk".to_string(),
            sig: MirFuncSig {
                params: vec![towers_ty.clone(), disk_ty.clone(), TyKind::Int64],
                return_ty: TyKind::Void,
            },
            locals: vec![
                local(0, "self", towers_ty.clone()),
                local(1, "disk", disk_ty.clone()),
                local(2, "pile", TyKind::Int64),
                local(3, "piles0", piles_ty.clone()),
                local(4, "top", opt_disk_ty.clone()),
                local(5, "cond", TyKind::Bool),
                local(6, "piles1", piles_ty.clone()),
                local(7, "tmp", TyKind::Void),
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![
                        make_arc_call_stmt(7, "talqor_arc_retain", TAG_OBJECT, MirOperand::Local(1)),
                        MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_mem_load_i64".to_string(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::ConstInt(24),
                                    MirOperand::ConstInt(0),
                                ],
                                arg_types: vec![TyKind::Int64; 3],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_typed_list_load_ptr".to_string(),
                                args: vec![
                                    MirOperand::Local(3),
                                    MirOperand::Local(2),
                                    MirOperand::ConstInt(TAG_OBJECT),
                                    MirOperand::ConstInt(2),
                                ],
                                arg_types: vec![TyKind::Int64; 4],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::BinaryOp(
                                BinaryOp::Ne,
                                MirOperand::Local(4),
                                MirOperand::ConstInt(0),
                                TyKind::Bool,
                            ),
                        ),
                    ],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(5),
                        then_block: 1,
                        else_block: 2,
                    }),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![],
                    terminator: Some(MirTerminator::ReturnVoid),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_obj_store_ptr".to_string(),
                                args: vec![
                                    MirOperand::Local(1),
                                    MirOperand::ConstInt(32),
                                    MirOperand::ConstInt(TAG_OBJECT),
                                    MirOperand::Local(4),
                                    MirOperand::ConstInt(1),
                                    MirOperand::ConstInt(2),
                                ],
                                arg_types: vec![TyKind::Int64; 6],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            6,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_mem_load_i64".to_string(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::ConstInt(24),
                                    MirOperand::ConstInt(0),
                                ],
                                arg_types: vec![TyKind::Int64; 3],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            7,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_typed_list_store_ptr".to_string(),
                                args: vec![
                                    MirOperand::Local(6),
                                    MirOperand::Local(2),
                                    MirOperand::ConstInt(TAG_OBJECT),
                                    MirOperand::Local(1),
                                    MirOperand::ConstInt(1),
                                    MirOperand::ConstInt(2),
                                ],
                                arg_types: vec![TyKind::Int64; 6],
                                ret_ty: TyKind::Void,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::ReturnVoid),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::from([0, 3, 6]),
        };

        let pop_disk = MirFunction {
            name: "Towers__pop_disk_from".to_string(),
            sig: MirFuncSig {
                params: vec![towers_ty.clone(), TyKind::Int64],
                return_ty: opt_disk_ty.clone(),
            },
            locals: vec![
                local(0, "self", towers_ty.clone()),
                local(1, "pile", TyKind::Int64),
                local(2, "piles0", piles_ty.clone()),
                local(3, "top", opt_disk_ty.clone()),
                local(4, "next", opt_disk_ty.clone()),
                local(5, "tmp", TyKind::Void),
                local(6, "is_null", TyKind::Bool),
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_mem_load_i64".to_string(),
                                args: vec![
                                    MirOperand::Local(0),
                                    MirOperand::ConstInt(24),
                                    MirOperand::ConstInt(0),
                                ],
                                arg_types: vec![TyKind::Int64; 3],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_typed_list_load_ptr".to_string(),
                                args: vec![
                                    MirOperand::Local(2),
                                    MirOperand::Local(1),
                                    MirOperand::ConstInt(TAG_OBJECT),
                                    MirOperand::ConstInt(2),
                                ],
                                arg_types: vec![TyKind::Int64; 4],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            6,
                            MirRValue::BinaryOp(
                                BinaryOp::Eq,
                                MirOperand::Local(3),
                                MirOperand::ConstInt(0),
                                TyKind::Bool,
                            ),
                        ),
                    ],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(6),
                        then_block: 1,
                        else_block: 2,
                    }),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::ConstInt(0))),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![
                        MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_obj_load_ptr".to_string(),
                                args: vec![
                                    MirOperand::Local(3),
                                    MirOperand::ConstInt(32),
                                    MirOperand::ConstInt(TAG_OBJECT),
                                    MirOperand::ConstInt(2),
                                ],
                                arg_types: vec![TyKind::Int64; 4],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_typed_list_store_ptr".to_string(),
                                args: vec![
                                    MirOperand::Local(2),
                                    MirOperand::Local(1),
                                    MirOperand::ConstInt(TAG_OBJECT),
                                    MirOperand::Local(4),
                                    MirOperand::ConstInt(1),
                                    MirOperand::ConstInt(2),
                                ],
                                arg_types: vec![TyKind::Int64; 6],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_obj_store_ptr".to_string(),
                                args: vec![
                                    MirOperand::Local(3),
                                    MirOperand::ConstInt(32),
                                    MirOperand::ConstInt(TAG_OBJECT),
                                    MirOperand::ConstInt(0),
                                    MirOperand::ConstInt(0),
                                    MirOperand::ConstInt(2),
                                ],
                                arg_types: vec![TyKind::Int64; 6],
                                ret_ty: TyKind::Void,
                            },
                        ),
                    ],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(3))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::from([0, 2]),
        };

        let caller = MirFunction {
            name: "Towers__move_top_disk".to_string(),
            sig: MirFuncSig {
                params: vec![towers_ty.clone(), TyKind::Int64, TyKind::Int64],
                return_ty: TyKind::Void,
            },
            locals: vec![
                local(0, "self", towers_ty),
                local(1, "from", TyKind::Int64),
                local(2, "to", TyKind::Int64),
                local(3, "disk", disk_ty.clone()),
                local(4, "tmp", TyKind::Void),
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        3,
                        MirRValue::Call {
                            func: "Towers__pop_disk_from".to_string(),
                            args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                            ret_ty: opt_disk_ty,
                        },
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::Call {
                            func: "Towers__push_disk".to_string(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::Local(3),
                                MirOperand::Local(2),
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ),
                ],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::from([0]),
        };

        let mut module = MirModule {
            functions: vec![push_disk, pop_disk, caller],
            externs: vec![],
            type_layouts: towers_layouts(),
        };
        let mut ctx = PassContext::new(OptLevel::O2);
        let res = MidArcOptPass.run(&mut module, &mut ctx);
        assert!(res.changed);
        verify_module(&module).expect("valid MIR after MidArcOptPass");
        for f in &module.functions {
            let mid = MidFunction::from_mir(f).expect("MidFunction::from_mir");
            mid.verify().expect("MidVerifier");
        }

        // T1: push_disk param 1 promoted to Move and entry retain removed.
        assert_eq!(
            ctx.call_abis()["Towers__push_disk"].param_ownership[1],
            ParamOwnership::Move
        );
        assert!(!ctx.call_abis()["Towers__push_disk"].param_no_header_writes[1]);
        assert!(find_entry_param_retain(&module.functions[0], 1, &module.type_layouts).is_none());
        assert!(module.functions[2].moved_locals.contains(&3));

        // T2+T3 on push_disk: load rewritten to TypedListLoadI64, bypassing exit releases disk only (not top).
        let push = &module.functions[0];
        assert!(push.blocks[0].stmts.iter().any(|s| matches!(
            s,
            MirStmt::Assign(4, MirRValue::RuntimeCall { func, .. })
                if func == "talqor_intrinsic_typed_list_load_i64"
        )));
        let b1_rels: Vec<LocalId> = push.blocks[1]
            .stmts
            .iter()
            .filter_map(|s| arc_rt_call(s, "talqor_arc_release").map(|(_, _, l)| l))
            .collect();
        assert_eq!(b1_rels, vec![1]);
        assert!(push.moved_locals.contains(&1));
        assert!(push.moved_locals.contains(&4));

        // T3 on pop_disk_from: both loads unretained, top moved, S (ObjStorePtr) hoisted before TypedListStorePtr.
        let pop = &module.functions[1];
        assert!(pop.moved_locals.contains(&3));
        assert!(pop.moved_locals.contains(&4));
        assert!(pop.blocks[0].stmts.iter().any(|s| matches!(
            s,
            MirStmt::Assign(3, MirRValue::RuntimeCall { func, .. })
                if func == "talqor_intrinsic_typed_list_load_i64"
        )));
        assert!(matches!(
            &pop.blocks[2].stmts[0],
            MirStmt::Assign(4, MirRValue::RuntimeCall { func, .. })
                if func == "talqor_intrinsic_mem_load_i64"
        ));
        assert!(matches!(
            &pop.blocks[2].stmts[1],
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                if func == "talqor_intrinsic_obj_store_ptr"
                    && args[4] == MirOperand::ConstInt(STORE_FLAG_SKIP_OLD)
        ));
        assert!(matches!(
            &pop.blocks[2].stmts[2],
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                if func == "talqor_intrinsic_typed_list_store_ptr"
                    && args[4] == MirOperand::ConstInt(STORE_FLAG_SKIP_OLD)
        ));
        // Second run must be strictly idempotent and preserve `Move` ownership metadata.
        assert!(!MidArcOptPass.run(&mut module, &mut ctx).changed);
        assert_eq!(
            ctx.call_abis()["Towers__push_disk"].param_ownership[1],
            ParamOwnership::Move
        );
    }

    #[test]
    fn t3_subcase_3b2_handles_trap_on_null_check_mode_1() {
        let disk_ty = TyKind::Class("TowersDisk".to_string());
        let opt_disk_ty = TyKind::nullable(disk_ty.clone());
        let towers_ty = TyKind::Class("Towers".to_string());
        let piles_ty = TyKind::list_of(opt_disk_ty.clone());

        let mut module = MirModule {
            functions: vec![MirFunction {
                name: "Towers_push_disk".to_string(),
                sig: MirFuncSig {
                    params: vec![towers_ty.clone(), disk_ty.clone(), TyKind::Int64],
                    return_ty: TyKind::Void,
                },
                locals: vec![
                    local(0, "self", towers_ty),
                    local(1, "disk", disk_ty),
                    local(2, "pile", TyKind::Int64),
                    local(3, "piles0", piles_ty.clone()),
                    local(4, "raw_top", opt_disk_ty.clone()),
                    local(5, "top", opt_disk_ty),
                    local(6, "cond", TyKind::Bool),
                    local(7, "piles1", piles_ty),
                    local(8, "tmp", TyKind::Void),
                ],
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![
                            make_arc_call_stmt(
                                8,
                                "talqor_arc_retain",
                                TAG_OBJECT,
                                MirOperand::Local(1),
                            ),
                            MirStmt::Assign(
                                3,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_mem_load_i64".to_string(),
                                    args: vec![
                                        MirOperand::Local(0),
                                        MirOperand::ConstInt(24),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: vec![TyKind::Int64; 3],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                4,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_typed_list_load_ptr".to_string(),
                                    args: vec![
                                        MirOperand::Local(3),
                                        MirOperand::Local(2),
                                        MirOperand::ConstInt(TAG_OBJECT),
                                        MirOperand::ConstInt(2),
                                    ],
                                    arg_types: vec![TyKind::Int64; 4],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(5, MirRValue::Use(MirOperand::Local(4))),
                            MirStmt::Assign(
                                6,
                                MirRValue::BinaryOp(
                                    BinaryOp::Ne,
                                    MirOperand::Local(5),
                                    MirOperand::ConstInt(0),
                                    TyKind::Bool,
                                ),
                            ),
                        ],
                        terminator: Some(MirTerminator::Branch {
                            cond: MirOperand::Local(6),
                            then_block: 1,
                            else_block: 2,
                        }),
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![
                            MirStmt::Assign(
                                8,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_obj_store_ptr".to_string(),
                                    args: vec![
                                        MirOperand::Local(1),
                                        MirOperand::ConstInt(32),
                                        MirOperand::ConstInt(TAG_OBJECT),
                                        MirOperand::Local(5),
                                        MirOperand::ConstInt(1),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: vec![TyKind::Int64; 6],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                            MirStmt::Assign(
                                7,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_mem_load_i64".to_string(),
                                    args: vec![
                                        MirOperand::Local(0),
                                        MirOperand::ConstInt(24),
                                        MirOperand::ConstInt(1),
                                    ],
                                    arg_types: vec![TyKind::Int64; 3],
                                    ret_ty: TyKind::Int64,
                                },
                            ),
                            MirStmt::Assign(
                                8,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_typed_list_store_ptr".to_string(),
                                    args: vec![
                                        MirOperand::Local(7),
                                        MirOperand::Local(2),
                                        MirOperand::ConstInt(TAG_OBJECT),
                                        MirOperand::Local(1),
                                        MirOperand::ConstInt(1),
                                        MirOperand::ConstInt(2),
                                    ],
                                    arg_types: vec![TyKind::Int64; 6],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::ReturnVoid),
                    },
                ],
                is_closure_body: false,
                is_async_resume: false,
                moved_locals: HashSet::from([0, 3, 4, 7]),
            }],
            externs: vec![],
            type_layouts: towers_layouts(),
        };

        let mut ctx = PassContext::new(OptLevel::O2);
        assert!(MidArcOptPass.run(&mut module, &mut ctx).changed);
        verify_module(&module).expect("valid MIR after T3 3-B2 check_d == 1");
        let mid = MidFunction::from_mir(&module.functions[0]).expect("MidFunction::from_mir");
        mid.verify().expect("MidVerifier");

        let push = &module.functions[0];
        assert!(push.blocks[0].stmts.iter().any(|s| matches!(
            s,
            MirStmt::Assign(4, MirRValue::RuntimeCall { func, .. })
                if func == "talqor_intrinsic_typed_list_load_i64"
        )));
        // `b2` splits inline with `check_null = 1` preserved on the pre-load of `disk.next`
        // (and `check_null = 0` + `SKIP_OLD` on `obj_store_ptr`, zero extra `null_bb`).
        assert!(matches!(
            &push.blocks[2].stmts[0],
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                if func == "talqor_intrinsic_mem_load_i64"
                    && args[2] == MirOperand::ConstInt(1)
        ));
        assert!(matches!(
            &push.blocks[2].stmts[1],
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                if func == "talqor_intrinsic_obj_store_ptr"
                    && args[4] == MirOperand::ConstInt(STORE_FLAG_SKIP_OLD)
                    && args[5] == MirOperand::ConstInt(0)
        ));
        assert!(matches!(
            &push.blocks[2].stmts[3],
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. })
                if func == "talqor_intrinsic_typed_list_store_ptr"
                    && args[4] == MirOperand::ConstInt(STORE_FLAG_SKIP_OLD)
        ));
        // Bypassing exit `b1` releases `disk` only (`top` was never retained).
        let b1_rels: Vec<LocalId> = push.blocks[1]
            .stmts
            .iter()
            .filter_map(|s| arc_rt_call(s, "talqor_arc_release").map(|(_, _, l)| l))
            .collect();
        assert_eq!(b1_rels, vec![1]);
        // Strictly idempotent on re-run.
        assert!(!MidArcOptPass.run(&mut module, &mut ctx).changed);
    }

    #[test]
    fn disabled_flag_and_func_addr_and_self_store_are_respected() {
        let disk_ty = TyKind::Class("TowersDisk".to_string());
        let mut module = MirModule {
            functions: vec![
                MirFunction {
                    name: "callee".to_string(),
                    sig: MirFuncSig {
                        params: vec![disk_ty.clone()],
                        return_ty: TyKind::Void,
                    },
                    locals: vec![local(0, "d", disk_ty.clone()), local(1, "t", TyKind::Void)],
                    blocks: vec![MirBlock {
                        id: 0,
                        stmts: vec![
                            make_arc_call_stmt(1, "talqor_arc_retain", TAG_OBJECT, MirOperand::Local(0)),
                            // Self-store `d.next = d` must NOT flip retain_new 1 -> 0.
                            MirStmt::Assign(
                                1,
                                MirRValue::RuntimeCall {
                                    func: "talqor_intrinsic_obj_store_ptr".to_string(),
                                    args: vec![
                                        MirOperand::Local(0),
                                        MirOperand::ConstInt(32),
                                        MirOperand::ConstInt(TAG_OBJECT),
                                        MirOperand::Local(0),
                                        MirOperand::ConstInt(1),
                                        MirOperand::ConstInt(2),
                                    ],
                                    arg_types: vec![TyKind::Int64; 6],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::ReturnVoid),
                    }],
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals: HashSet::new(),
                },
                MirFunction {
                    name: "__talqor_main".to_string(),
                    sig: MirFuncSig {
                        params: vec![],
                        return_ty: TyKind::Void,
                    },
                    locals: vec![
                        local(0, "d", disk_ty),
                        local(1, "fn_ptr", TyKind::Int64),
                        local(2, "t", TyKind::Void),
                    ],
                    blocks: vec![MirBlock {
                        id: 0,
                        stmts: vec![
                            MirStmt::Assign(1, MirRValue::FuncAddr("callee".to_string())),
                            MirStmt::Assign(
                                2,
                                MirRValue::Call {
                                    func: "callee".to_string(),
                                    args: vec![MirOperand::Local(0)],
                                    ret_ty: TyKind::Void,
                                },
                            ),
                        ],
                        terminator: Some(MirTerminator::ReturnVoid),
                    }],
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals: HashSet::new(),
                },
            ],
            externs: vec![],
            type_layouts: towers_layouts(),
        };

        let mut off_ctx = PassContext::new(OptLevel::O2).with_ownership_opt(false);
        assert!(!MidArcOptPass.run(&mut module, &mut off_ctx).changed);
        assert!(off_ctx.call_abis().is_empty());

        let mut on_ctx = PassContext::new(OptLevel::O2);
        let res = MidArcOptPass.run(&mut module, &mut on_ctx);
        assert!(!res.changed);
        assert!(find_entry_param_retain(&module.functions[0], 0, &module.type_layouts).is_some());
        assert!(matches!(
            &module.functions[0].blocks[0].stmts[1],
            MirStmt::Assign(_, MirRValue::RuntimeCall { args, .. })
                if args[4] == MirOperand::ConstInt(1)
        ));
    }

    #[test]
    fn t1_respects_weak_and_gc_drop_observability_before_release() {
        let disk_ty = TyKind::Class("TowersDisk".to_string());
        let make_holder_init = || MirFunction {
            name: "holder_init".to_string(),
            sig: MirFuncSig {
                params: vec![disk_ty.clone()],
                return_ty: TyKind::Void,
            },
            locals: vec![
                local(0, "link", disk_ty.clone()),
                local(1, "t", TyKind::Int64),
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    make_arc_call_stmt(1, "talqor_arc_retain", TAG_OBJECT, MirOperand::Local(0)),
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_weak_downgrade".to_string(),
                            args: vec![MirOperand::Local(0)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                ],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let weak_load_stmt = MirStmt::Assign(
            1,
            MirRValue::RuntimeCall {
                func: "talqor_obj_load_weak".to_string(),
                args: vec![
                    MirOperand::Local(1),
                    MirOperand::ConstInt(24),
                    MirOperand::ConstInt(2),
                ],
                arg_types: vec![TyKind::Int64; 3],
                ret_ty: TyKind::Int64,
            },
        );
        let closure_call_stmt = MirStmt::Assign(
            1,
            MirRValue::ClosureCall {
                closure: MirOperand::Local(1),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Int64,
            },
        );
        let gc_stmt = MirStmt::Assign(
            1,
            MirRValue::RuntimeCall {
                func: "talqor_gc_collect".to_string(),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Int64,
            },
        );
        let call_init = MirStmt::Assign(
            1,
            MirRValue::Call {
                func: "holder_init".to_string(),
                args: vec![MirOperand::Local(0)],
                ret_ty: TyKind::Void,
            },
        );

        let build_mod = |observer: MirStmt, release_before_observer: bool| MirModule {
            functions: vec![
                make_holder_init(),
                MirFunction {
                    name: "caller".to_string(),
                    sig: MirFuncSig {
                        params: vec![],
                        return_ty: TyKind::Void,
                    },
                    locals: vec![
                        local(0, "n", disk_ty.clone()),
                        local(1, "tmp", TyKind::Int64),
                        local(2, "rel", TyKind::Void),
                    ],
                    blocks: vec![MirBlock {
                        id: 0,
                        stmts: if release_before_observer {
                            vec![
                                call_init.clone(),
                                make_arc_call_stmt(
                                    2,
                                    "talqor_arc_release",
                                    TAG_OBJECT,
                                    MirOperand::Local(0),
                                ),
                                make_zero_assign(0),
                                observer,
                            ]
                        } else {
                            vec![
                                call_init.clone(),
                                observer,
                                make_arc_call_stmt(
                                    2,
                                    "talqor_arc_release",
                                    TAG_OBJECT,
                                    MirOperand::Local(0),
                                ),
                                make_zero_assign(0),
                            ]
                        },
                        terminator: Some(MirTerminator::ReturnVoid),
                    }],
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals: HashSet::new(),
                },
            ],
            externs: vec![],
            type_layouts: towers_layouts(),
        };

        // Weak load, closure call, and gc_collect between call and release must block T1.
        for obs in [weak_load_stmt.clone(), closure_call_stmt, gc_stmt] {
            let mut m = build_mod(obs, false);
            let mut ctx = PassContext::new(OptLevel::O1);
            assert!(!MidArcOptPass.run(&mut m, &mut ctx).changed);
            assert!(find_entry_param_retain(&m.functions[0], 0, &m.type_layouts).is_some());
        }

        // Explicit release before the weak load still permits T1 promotion.
        let mut ok_mod = build_mod(weak_load_stmt, true);
        let mut ctx = PassContext::new(OptLevel::O1);
        assert!(MidArcOptPass.run(&mut ok_mod, &mut ctx).changed);
        assert!(find_entry_param_retain(&ok_mod.functions[0], 0, &ok_mod.type_layouts).is_none());
    }
}
